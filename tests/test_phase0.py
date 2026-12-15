"""Phase 0 CPU-only unit tests covering Stage A warm-starts, CUDA static audit, and N=9 UNSAT artifact."""

from __future__ import annotations

import json
from pathlib import Path

from p70_codebook.cuda_sm89 import (
    audit_cuda_source_static,
    compute_tabu_smem_bytes,
    compute_verify_smem_bytes,
)
from p70_codebook.verifier import score_codebook_bigint
from p70_codebook.warmstarts import generate_warmstart_portfolio

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_cuda_source_mechanical_walls_static() -> None:
    audit = audit_cuda_source_static()
    assert audit["zero_include_ok"], f"Found #include in CUDA kernel: {audit}"
    assert audit["zero_float_ok"], f"Found float token in CUDA kernel: {audit}"
    # Verify SMEM footprint fits comfortably inside 44 KiB default SMEM for all P70 lengths up to N=129
    for n in (9, 13, 17, 21, 25, 29, 33, 37, 73, 129):
        assert compute_verify_smem_bytes(5, n) < 32768
        assert compute_tabu_smem_bytes(5, n) < 32768


def test_warmstart_portfolio_all_families_valid() -> None:
    port = generate_warmstart_portfolio(5, 17, n_seeds=12, rng_seed=70, include_fft_lp=True)
    assert len(port) == 12
    families = {fam for fam, _, _ in port}
    assert {"golay4+1", "zadoff_chu", "alltop_cubic", "weil_char", "z4_kerdock", "fft_lp_mm"} <= families
    for _fam, cb, sc in port:
        big = score_codebook_bigint(cb, expected_k=5, expected_n=17, require_row0_zero=True)
        assert big.triple == sc


def test_n9_exact_unsat_artifact() -> None:
    p = REPO_ROOT / "artifacts" / "frontier" / "n9_exact_unsat_proof.json"
    assert p.exists()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["unsat_proven"] is True
    assert data["auto_survivors"] == 20536
    assert data["canonical_16sym_orbits"] == 1342
    assert data["surviving_3cores_count"] == 5
    assert data["all_surviving_3cores_3colorable"] is True
    assert data["k5_solutions_found"] == 0
