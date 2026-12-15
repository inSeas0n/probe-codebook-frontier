"""Stage strictly dry-run MinMax Arena JSON submission packets (external_submission_executed: false).

Reads `artifacts/frontier/p70_records.json`, independently re-verifies every codebook via
pure-Python BigInt `score_codebook_bigint`, checks canonical row-0 normalization, and emits:
  - `artifacts/submissions/p70_dry_run_packets/p70-n{N}-v1_dry_run.json`
  - `artifacts/submissions/p70_dry_run_packets/p70_submission_manifest.json`
No HTTP POST or external network request is ever performed by this script (Hard Policy H2).
"""

from __future__ import annotations

import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from p70_codebook.verifier import P70_LENGTHS, score_codebook_bigint  # noqa: E402


def main() -> int:
    rec_path = ROOT / "artifacts" / "frontier" / "p70_records.json"
    records = json.loads(rec_path.read_text(encoding="utf-8"))

    out_dir = ROOT / "artifacts" / "submissions" / "p70_dry_run_packets"
    out_dir.mkdir(parents=True, exist_ok=True)

    manifest_entries: list[dict[str, Any]] = []
    for n in P70_LENGTHS:
        slug = f"p70-n{n}-v1"
        rec = records["instances"][slug]
        seqs = tuple(rec["sequences"])
        big = score_codebook_bigint(seqs, expected_k=5, expected_n=n, require_row0_zero=True)
        assert big.triple == tuple(int(x) for x in rec["triple"]), f"Drift on {slug}"
        base_triple = [int(x) for x in rec["baseline_triple"]]
        beats = big.triple < (base_triple[0], base_triple[1], base_triple[2])

        answer_payload = {"sequences": list(seqs)}
        answer_sha = hashlib.sha256(
            json.dumps(answer_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()

        packet = {
            "schema": "p70-minmax-arena-dry-run-packet-v1",
            "dry_run_only": True,
            "external_submission_executed": False,
            "target_endpoint": "https://minmaxarena.com/api/submissions",
            "instance_slug": slug,
            "problem_slug": "probe-codebook",
            "problem_code": "P70",
            "K": 5,
            "N": n,
            "eligible_for_live_submission": bool(beats and n not in (9, 13)),
            "strictly_beats_live_2026_12_15": beats,
            "verified_score": {
                "M": big.M,
                "C": big.C,
                "E": big.E,
                "display": big.display,
                "energy_floor": big.energy_floor,
                "energy_gap": big.energy_gap,
                "event_count": big.num_events,
            },
            "pinned_live_baseline_2026_12_15": {
                "M": base_triple[0],
                "C": base_triple[1],
                "E": base_triple[2],
                "display": rec["baseline_display"],
                "delta_M": big.M - base_triple[0],
                "delta_C": big.C - base_triple[1],
                "delta_E": big.E - base_triple[2],
            },
            "lean_certificate": f"lean/certs/Cert_P70_N{n}.lean",
            "answer_sha256": answer_sha,
            "submission_body": {
                "instanceSlug": slug,
                "answer": answer_payload,
                "notes": (
                    f"Exact integer BigInt & pure Init-only Lean 4.36.0 certified K=5, N={n} QPSK "
                    f"probe codebook ({big.display}; Parseval gap +{big.energy_gap} above "
                    f"E_floor={big.energy_floor}) discovered via Stage A algebraic/FFT warm-starts "
                    f"+ zero-header sm_89 CUDA single-warp 4-state Gibbs Parallel Tempering "
                    f"(flat-barrier S2S continuation, row-0 canonicalized via Theorem T4c)."
                ),
            },
        }
        pkt_path = out_dir / f"{slug}_dry_run.json"
        pkt_path.write_text(json.dumps(packet, indent=2) + "\n", encoding="utf-8", newline="\n")
        manifest_entries.append(
            {
                "instance_slug": slug,
                "N": n,
                "packet_file": pkt_path.name,
                "achieved": big.display,
                "baseline_2026_12_15": rec["baseline_display"],
                "strictly_beats_baseline": beats,
                "eligible_for_live_submission": packet["eligible_for_live_submission"],
                "delta_M": big.M - base_triple[0],
                "delta_C": big.C - base_triple[1],
                "delta_E": big.E - base_triple[2],
                "answer_sha256": answer_sha,
            }
        )

    manifest = {
        "schema": "p70-minmax-arena-dry-run-manifest-v1",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "dry_run_only": True,
        "external_submission_executed": False,
        "manual_approval_required": True,
        "total_packets": len(manifest_entries),
        "strictly_improved_packets": sum(1 for e in manifest_entries if e["strictly_beats_baseline"]),
        "eligible_open_submissions": sum(1 for e in manifest_entries if e["eligible_for_live_submission"]),
        "packets": manifest_entries,
    }
    man_path = out_dir / "p70_submission_manifest.json"
    man_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"Staged {len(manifest_entries)} dry-run packets ({manifest['eligible_open_submissions']} "
        f"eligible open improvements, external_submission_executed=false) -> {out_dir}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
