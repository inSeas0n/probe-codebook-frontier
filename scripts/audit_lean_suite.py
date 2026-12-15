"""Zero-trust Lean 4.36.0 audit: strict compile, axiom whitelist <= {propext, Quot.sound}, and >=6 neg controls."""

from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS = {"propext", "Quot.sound"}
NEG_REGEX = re.compile(
    r"unsolved goals|omega could not prove|type mismatch|application type mismatch|"
    r"tactic 'decide' failed|Tactic `decide` proved that the proposition"
)
FORBIDDEN_PATTERNS = [
    (re.compile(r"^\s*import\s+Mathlib", re.MULTILINE), "Mathlib import forbidden"),
    (re.compile(r"\bnative_decide\b"), "native_decide forbidden"),
    (re.compile(r"\bgrind\b"), "grind tactic forbidden"),
    (re.compile(r"\bsorry\b"), "sorry forbidden"),
    (re.compile(r"\badmit\b"), "admit forbidden"),
    (re.compile(r"^\s*axiom\s+", re.MULTILINE), "custom axiom forbidden"),
]


def _extract_public_theorems(lean_file: Path) -> list[str]:
    text = lean_file.read_text(encoding="utf-8")
    ns_stack: list[str] = []
    names: list[str] = []
    for line in text.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s+([A-Za-z0-9_']+)", line)
        if m_thm:
            name = m_thm.group(2)
            prefix = ".".join(ns_stack)
            names.append(f"{prefix}.{name}" if prefix else name)
    return names


def _scan_forbidden(lean_files: list[Path]) -> list[str]:
    violations: list[str] = []
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        clean = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        clean = re.sub(r"--[^\n]*", "", clean)
        for rx, msg in FORBIDDEN_PATTERNS:
            if rx.search(clean):
                violations.append(f"{lf.name}: {msg}")
    return violations


def run_lean_audit(repo_root: Path, *, write_report: bool = True) -> dict[str, Any]:
    lean_dir = repo_root / "lean"
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"

    prod_files = [
        lean_dir / "P70Core.lean",
        lean_dir / "P70LevenshteinBounds.lean",
    ]
    certs_dir = lean_dir / "certs"
    if certs_dir.exists():
        prod_files.extend(sorted(certs_dir.glob("Cert_*.lean")))

    # 1. Static hygiene scan
    violations = _scan_forbidden(prod_files)
    if violations:
        raise RuntimeError(f"Lean forbidden token violations: {violations}")

    # 2. Build all targets via lake build + strict compile each file
    build = subprocess.run(
        ["lake", "build"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if build.returncode != 0:
        raise RuntimeError(f"lake build failed:\n{build.stdout}\n{build.stderr}")

    strict_results: list[dict[str, Any]] = []
    for pf in prod_files:
        rel = pf.relative_to(lean_dir)
        res = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(rel)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        strict_results.append(
            {
                "file": str(rel).replace("\\", "/"),
                "returncode": res.returncode,
                "stderr": res.stderr.strip(),
            }
        )
        if res.returncode != 0:
            raise RuntimeError(f"Strict lean failed on {rel}:\n{res.stdout}\n{res.stderr}")

    # 3. Exhaustive #print axioms audit on every public theorem
    theorem_imports = ["import P70Core", "import P70LevenshteinBounds"]
    all_theorems: list[str] = []
    all_theorems.extend(_extract_public_theorems(lean_dir / "P70Core.lean"))
    all_theorems.extend(_extract_public_theorems(lean_dir / "P70LevenshteinBounds.lean"))
    if certs_dir.exists():
        for cf in sorted(certs_dir.glob("Cert_*.lean")):
            theorem_imports.append(f"import certs.{cf.stem}")
            all_theorems.extend(_extract_public_theorems(cf))

    axiom_lines = theorem_imports + [""] + [f"#print axioms {t}" for t in all_theorems]
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=lean_dir, delete=False, encoding="utf-8", newline="\n"
    ) as tf:
        tf.write("\n".join(axiom_lines) + "\n")
        tmp_path = Path(tf.name)

    try:
        ax_run = subprocess.run(
            ["lake", "env", "lean", str(tmp_path.name)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    if ax_run.returncode != 0:
        raise RuntimeError(f"Axiom audit script failed:\n{ax_run.stdout}\n{ax_run.stderr}")

    axiom_report: dict[str, list[str]] = {}
    bad_axioms: list[str] = []
    for line in (ax_run.stdout + "\n" + ax_run.stderr).splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
        if m_none:
            axiom_report[m_none.group(1)] = []
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m_dep:
            thm = m_dep.group(1)
            axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            axiom_report[thm] = axs
            extra = set(axs) - ALLOWED_AXIOMS
            if extra:
                bad_axioms.append(f"{thm}: disallowed axioms {sorted(extra)}")

    if len(axiom_report) != len(all_theorems):
        missing = sorted(set(all_theorems) - set(axiom_report.keys()))
        raise RuntimeError(f"Axiom audit missed {len(missing)} theorems: {missing[:5]}")
    if bad_axioms:
        raise RuntimeError(f"Disallowed axioms detected: {bad_axioms}")

    # 4. Failing negative controls (>= 6)
    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    if len(neg_files) < 6:
        raise RuntimeError(f"Expected >= 6 negative controls, found {len(neg_files)}")

    neg_results: list[dict[str, Any]] = []
    for nf in neg_files:
        rel = nf.relative_to(lean_dir)
        res = subprocess.run(
            ["lake", "env", "lean", str(rel)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (res.stdout + "\n" + res.stderr).strip()
        if res.returncode != 1:
            raise RuntimeError(f"Negative control {rel} exited rc={res.returncode} (expected 1)!\n{combined}")
        if "unknown module" in combined or "unexpected token" in combined:
            raise RuntimeError(f"Negative control {rel} failed due to parse/import error:\n{combined}")
        m = NEG_REGEX.search(combined)
        if not m:
            raise RuntimeError(f"Negative control {rel} stderr did not match kernel-rejection regex:\n{combined}")
        neg_results.append(
            {
                "file": str(rel).replace("\\", "/"),
                "returncode": res.returncode,
                "matched_pattern": m.group(0),
            }
        )

    out: dict[str, Any] = {
        "lean_version": subprocess.check_output(
            ["lake", "env", "lean", "--version"], cwd=lean_dir, env=env, text=True
        ).strip(),
        "production_files_verified": len(strict_results),
        "public_theorems_audited": len(axiom_report),
        "axioms_union": sorted({a for axs in axiom_report.values() for a in axs}),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "negative_controls_verified": len(neg_results),
        "strict_results": strict_results,
        "negative_controls": neg_results,
        "passed": True,
    }
    if write_report:
        out_dir = repo_root / "artifacts" / "lean"
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "lean_audit.json").write_text(
            json.dumps(out, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    return out


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Audit Init-only Lean 4.36.0 suite and negative controls")
    parser.add_argument("--no-write", action="store_true", help="Do not overwrite artifacts/lean/lean_audit.json")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    report = run_lean_audit(root, write_report=not args.no_write)
    print(
        f"LEAN AUDIT PASSED: {report['production_files_verified']} files, "
        f"{report['public_theorems_audited']} public theorems, "
        f"axioms_union={report['axioms_union']}, "
        f"{report['negative_controls_verified']} negative controls rejected (rc=1)."
    )
