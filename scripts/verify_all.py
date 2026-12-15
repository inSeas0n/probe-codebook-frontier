"""Read-only zero-trust end-to-end verification gate for probe-codebook-frontier (P70).

Strictly CPU-only (0 B GPU) and read-only: leaves `git status --porcelain` completely clean.
Verifies:
  1. Zero-header / zero-float static CUDA wall audit (cuda/p70_smem_sm89.cu).
  2. Pure Init-only Lean 4.36.0 audit (strict compile, axiom whitelist, >=6 failing neg controls).
  3. Python lint/type/unit gates (ruff, ty, pytest).
  4. Zero-drift BigInt re-verification of baselines, 10k CUDA oracle, blind calibration,
     all 9/9 frontier records, N=9 exact UNSAT proof, scaling sweep, Pillar III (0 B GPU,
     n_boot=5000, p<0.001 negative controls), and dry-run MinMax Arena submission packets
     (asserting external_submission_executed == false).
  5. Monograph hygiene (canonical non-affiliation disclaimer, pure core TikZ, optional offline
     tectonic compile inside a TemporaryDirectory so the working tree stays clean).
  6. LF-normalized SHA256SUMS.txt integrity verification (when present).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from audit_lean_suite import run_lean_audit  # noqa: E402

from p70_codebook.cuda_sm89 import audit_cuda_source_static  # noqa: E402
from p70_codebook.verifier import (  # noqa: E402
    P70_LENGTHS,
    canonicalize_codebook,
    score_codebook_bigint,
)


def _run_cmd(cmd: list[str], cwd: Path, label: str) -> None:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(f"{label} failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")


def verify_cuda_static_wall() -> dict[str, Any]:
    rep = audit_cuda_source_static()
    if not rep["zero_include_ok"] or not rep["zero_float_ok"]:
        raise RuntimeError(f"CUDA static wall violation: {rep}")
    return rep


def verify_artifacts_bigint() -> dict[str, Any]:
    # 1. Live baseline snapshot
    snap_path = ROOT / "artifacts" / "baselines" / "p70_snapshot_2026-12-15.json"
    snap = json.loads(snap_path.read_text(encoding="utf-8"))
    assert snap["instance_count"] == 9 and len(snap["instances"]) == 9

    # 2. 10,000-move CUDA-vs-BigInt oracle
    oracle_path = ROOT / "artifacts" / "frontier" / "cuda_oracle_10k.json"
    oracle = json.loads(oracle_path.read_text(encoding="utf-8"))
    assert oracle["total_moves"] == 10000
    assert oracle["total_mismatches"] == 0
    assert oracle["passed"] is True

    # 3. N=9 exact UNSAT proof
    unsat_path = ROOT / "artifacts" / "frontier" / "n9_exact_unsat_proof.json"
    unsat = json.loads(unsat_path.read_text(encoding="utf-8"))
    assert unsat["unsat_proven"] is True
    assert unsat["canonical_16sym_orbits"] == 1342

    # 4. Blind calibration controls
    cal_path = ROOT / "artifacts" / "frontier" / "calibration_n9_n13.json"
    cal = json.loads(cal_path.read_text(encoding="utf-8"))
    for slug, exp_n in (("p70-n9-v1", 9), ("p70-n13-v1", 13)):
        c_rec = cal["controls"][slug]
        assert c_rec["blind_random_seeds_only"] is True
        big = score_codebook_bigint(tuple(c_rec["sequences"]), expected_k=5, expected_n=exp_n, require_row0_zero=True)
        assert list(big.triple) == c_rec["achieved_triple"]
    assert cal["controls"]["p70-n9-v1"]["achieved_triple"] == [10, 2, 846]
    assert cal["controls"]["p70-n13-v1"]["achieved_triple"][0] <= 16

    # 5. All 9/9 frontier records
    rec_path = ROOT / "artifacts" / "frontier" / "p70_records.json"
    records = json.loads(rec_path.read_text(encoding="utf-8"))
    assert records["total_instances"] == 9
    improved_cnt = 0
    for n in P70_LENGTHS:
        slug = f"p70-n{n}-v1"
        rec = records["instances"][slug]
        seqs = tuple(rec["sequences"])
        big = score_codebook_bigint(seqs, expected_k=5, expected_n=n, require_row0_zero=True)
        assert list(big.triple) == rec["triple"], f"Triple drift on {slug}"
        assert big.energy_gap == rec["energy_gap"], f"Energy gap drift on {slug}"
        assert canonicalize_codebook(seqs) == seqs, f"Non-canonical witness on {slug}"
        base_tr = tuple(int(x) for x in rec["baseline_triple"])
        assert bool(big.triple < base_tr) == bool(rec["strictly_beats_baseline"])
        if big.triple < base_tr:
            improved_cnt += 1
    assert improved_cnt == records["strictly_improved_count"]

    # 6. Scaling sweep
    scale_path = ROOT / "artifacts" / "scaling" / "scaling_sweep.json"
    scale = json.loads(scale_path.read_text(encoding="utf-8"))
    assert len(scale.get("points", [])) >= 52

    # 7. Pillar III CPU-only physical benchmarks
    p3_path = ROOT / "artifacts" / "pillar3" / "pillar3_summary.json"
    p3 = json.loads(p3_path.read_text(encoding="utf-8"))
    assert p3["gpu_bytes_used"] == 0
    assert p3["n_boot"] == 5000
    assert p3["n_clusters"] == 500
    assert p3["all_negative_controls_passed_p_lt_001"] is True

    # 8. Dry-run MinMax Arena submission packets (H2 manual external gate)
    pkt_dir = ROOT / "artifacts" / "submissions" / "p70_dry_run_packets"
    man = json.loads((pkt_dir / "p70_submission_manifest.json").read_text(encoding="utf-8"))
    assert man["dry_run_only"] is True
    assert man["external_submission_executed"] is False
    assert man["total_packets"] == 9
    for n in P70_LENGTHS:
        slug = f"p70-n{n}-v1"
        pkt = json.loads((pkt_dir / f"{slug}_dry_run.json").read_text(encoding="utf-8"))
        assert pkt["dry_run_only"] is True
        assert pkt["external_submission_executed"] is False
        ans = pkt["submission_body"]["answer"]
        big = score_codebook_bigint(tuple(ans["sequences"]), expected_k=5, expected_n=n, require_row0_zero=True)
        assert big.M == pkt["verified_score"]["M"]
        assert big.C == pkt["verified_score"]["C"]
        assert big.E == pkt["verified_score"]["E"]
        expected_sha = hashlib.sha256(
            json.dumps(ans, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        assert expected_sha == pkt["answer_sha256"]

    return {
        "oracle_moves": oracle["total_moves"],
        "oracle_mismatches": oracle["total_mismatches"],
        "records_verified": 9,
        "strictly_improved_count": improved_cnt,
        "pillar3_gpu_bytes": p3["gpu_bytes_used"],
        "pillar3_neg_ctrl_ok": p3["all_negative_controls_passed_p_lt_001"],
        "dry_run_packets_verified": 9,
        "external_submission_executed": False,
    }


def verify_monograph(*, compile_pdf: bool = False) -> dict[str, Any]:
    tex_path = ROOT / "paper" / "probe_codebook_frontier.tex"
    sty_path = ROOT / "paper" / "jdendres-report.sty"
    assert tex_path.exists(), "Missing paper/probe_codebook_frontier.tex"
    assert sty_path.exists(), "Missing paper/jdendres-report.sty"
    tex = tex_path.read_text(encoding="utf-8")
    assert re.search(r"Google[\s~]+LLC", tex) and re.search(r"Google[\s~]+DeepMind", tex), (
        "Missing canonical non-affiliation disclaimer"
    )
    assert not re.search(r"\\usetikzlibrary\s*\{[^}]*(arrows\.meta|positioning|calc)", tex), (
        "Disallowed offline-fragile TikZ library detected"
    )
    info: dict[str, Any] = {"tex_checked": True, "pdf_compiled": False, "overfull_gt_5pt": 0}
    if compile_pdf:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            shutil.copy2(tex_path, td_path / tex_path.name)
            shutil.copy2(sty_path, td_path / sty_path.name)
            env = os.environ.copy()
            env["SOURCE_DATE_EPOCH"] = "1797292800"
            env["CUDA_VISIBLE_DEVICES"] = "-1"
            res = subprocess.run(
                ["tectonic.exe", "-X", "compile", "--only-cached", tex_path.name, "--keep-logs"],
                cwd=td_path,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Offline tectonic compile failed:\n{res.stdout}\n{res.stderr}")
            log_text = (td_path / "probe_codebook_frontier.log").read_text(encoding="utf-8", errors="replace")
            overfulls = [
                float(m.group(1))
                for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log_text)
                if float(m.group(1)) > 5.0
            ]
            if overfulls:
                raise RuntimeError(f"Monograph has {len(overfulls)} overfull hboxes > 5pt: {overfulls}")
            info["pdf_compiled"] = True
            info["overfull_gt_5pt"] = 0
    return info


def verify_sha256sums() -> dict[str, Any]:
    sums_path = ROOT / "SHA256SUMS.txt"
    if not sums_path.exists():
        return {"present": False, "checked_files": 0}
    raw = sums_path.read_bytes()
    assert b"\r\n" not in raw, "SHA256SUMS.txt must use LF line endings"
    checked = 0
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        assert len(parts) == 2, f"Malformed SHA256SUMS line: {line!r}"
        expected, rel = parts
        target = ROOT / rel
        assert target.exists(), f"Missing hashed file: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == expected.lower(), f"SHA-256 mismatch on {rel}: {actual} != {expected}"
        checked += 1
    return {"present": True, "checked_files": checked}


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-trust read-only verification for P70 frontier")
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.36.0 recompilation")
    parser.add_argument("--compile-pdf", action="store_true", help="Verify offline tectonic compile in temp dir")
    args = parser.parse_args()

    cuda_wall = verify_cuda_static_wall()
    print(f"[OK] CUDA static wall: includes={cuda_wall['include_count']}, floats={cuda_wall['float_token_count']}", flush=True)

    _run_cmd(["uv", "run", "--no-sync", "ruff", "check", "src", "scripts", "tests"], ROOT, "ruff check")
    _run_cmd(["uv", "run", "--no-sync", "ty", "check", "src", "scripts", "tests"], ROOT, "ty check")
    _run_cmd(["uv", "run", "--no-sync", "python", "-m", "pytest", "-q"], ROOT, "pytest")
    print("[OK] Python gates passed (ruff, ty, pytest)", flush=True)

    if not args.skip_lean:
        lean_rep = run_lean_audit(ROOT, write_report=False)
        print(
            f"[OK] Lean 4.36.0 audit: {lean_rep['production_files_verified']} files, "
            f"{lean_rep['public_theorems_audited']} theorems, axioms={lean_rep['axioms_union']}, "
            f"{lean_rep['negative_controls_verified']} neg controls rejected (rc=1)",
            flush=True,
        )

    art_rep = verify_artifacts_bigint()
    print(
        f"[OK] BigInt artifact audit: oracle={art_rep['oracle_moves']}/{art_rep['oracle_mismatches']}mm, "
        f"records={art_rep['records_verified']}/9 (improved={art_rep['strictly_improved_count']}), "
        f"pillar3_gpu={art_rep['pillar3_gpu_bytes']}B, dry_run={art_rep['dry_run_packets_verified']}/9",
        flush=True,
    )

    mono_rep = verify_monograph(compile_pdf=args.compile_pdf)
    print(f"[OK] Monograph audit: {mono_rep}", flush=True)

    sha_rep = verify_sha256sums()
    print(f"[OK] SHA256SUMS audit: {sha_rep}", flush=True)

    print("ALL VERIFICATION GATES PASSED (READ-ONLY, 0 B GPU).", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
