"""Unit tests for P70 exact BigInt verifier, 1,920x symmetry group, and algebraic identities."""

from __future__ import annotations

import json
import random
from pathlib import Path

import pytest

from p70_codebook.verifier import (
    aperiodic_corr,
    apply_symmetry_transform,
    binary_corr,
    canonicalize_codebook,
    enumerate_symmetry_orbit_size,
    is_sum_of_two_squares,
    levenshtein_exact_bound,
    levenshtein_sine_weights,
    normalize_row0,
    parse_sequences,
    parseval_energy_floor,
    planar_binary_decomposition,
    s2s_ladder_below,
    score_codebook_bigint,
)

REPO_ROOT = Path(__file__).resolve().parent.parent

# Proven optimal n=9 codebook from MinMax Arena p70-n9-v1
N9_OPTIMAL = (
    "000212332",
    "020030132",
    "022010310",
    "002232110",
    "010101210",
)


def test_n9_exact_score_and_parseval() -> None:
    res = score_codebook_bigint(N9_OPTIMAL, expected_k=5, expected_n=9)
    assert res.num_events == 210
    assert res.triple == (10, 2, 846)
    assert res.parseval_E == 846
    assert res.energy_floor == 814
    assert res.energy_gap == 32
    assert res.E % 2 == 0


def test_row0_normalization_enforcement() -> None:
    shifted = ("111323003",) + N9_OPTIMAL[1:]
    with pytest.raises(ValueError, match="must start with '0'"):
        score_codebook_bigint(shifted, expected_k=5, expected_n=9, require_row0_zero=True)
    norm = normalize_row0(shifted)
    assert norm == N9_OPTIMAL
    assert score_codebook_bigint(norm, expected_k=5, expected_n=9).triple == (10, 2, 846)


def test_symmetry_group_1920_invariance() -> None:
    rows = parse_sequences(N9_OPTIMAL)
    base_score = score_codebook_bigint(N9_OPTIMAL).triple
    canon = canonicalize_codebook(N9_OPTIMAL)
    assert score_codebook_bigint(canon).triple == base_score

    # Verify all 16 (reverse, conjugate, chirp) transforms preserve (M, C, E) and canonical form
    for rev in (False, True):
        for conj in (False, True):
            for chirp in range(4):
                img = apply_symmetry_transform(rows, chirp=chirp, conjugate=conj, reverse=rev)
                assert score_codebook_bigint(img).triple == base_score
                assert canonicalize_codebook(img) == canon

    # Generic asymmetric random codebook has exact orbit size 1,920 under K! * 16
    rng = random.Random(20261215)
    rand_cb = tuple("0" + "".join(str(rng.randrange(4)) for _ in range(12)) for _ in range(5))
    orbit_sz = enumerate_symmetry_orbit_size(rand_cb)
    assert orbit_sz == 1920


def test_planar_binary_decomposition_exact() -> None:
    rows = parse_sequences(N9_OPTIMAL)
    u_rows, v_rows = planar_binary_decomposition(N9_OPTIMAL)
    for a in range(5):
        for b in range(5):
            for s in range(-8, 9):
                re, im = aperiodic_corr(rows[a], rows[b], s)
                ruu = binary_corr(u_rows[a], u_rows[b], s)
                rvv = binary_corr(v_rows[a], v_rows[b], s)
                rvu = binary_corr(v_rows[a], u_rows[b], s)
                ruv = binary_corr(u_rows[a], v_rows[b], s)
                assert 2 * re == ruu + rvv
                assert 2 * im == rvu - ruv


def test_parseval_and_parity_across_random_dimensions() -> None:
    rng = random.Random(70)
    for k, n in ((5, 9), (5, 13), (5, 17), (3, 7), (4, 10), (6, 11)):
        cb = tuple("0" + "".join(str(rng.randrange(4)) for _ in range(n - 1)) for _ in range(k))
        res = score_codebook_bigint(cb, expected_k=k, expected_n=n)
        assert res.E == res.parseval_E
        assert res.E >= parseval_energy_floor(k, n)
        if k == 5 and n % 4 == 1:
            assert res.E % 2 == 0


def test_s2s_and_levenshtein_bounds() -> None:
    for forbidden in (3, 6, 7, 11, 12, 14, 15, 19, 21, 22, 23, 24, 28, 30, 31, 33, 35, 42, 43, 44, 46, 47, 48, 51):
        assert not is_sum_of_two_squares(forbidden)
    for valid in (0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52):
        assert is_sum_of_two_squares(valid)
    assert s2s_ladder_below(49, m_min=36) == [45, 41, 40, 37, 36]

    expected_s2s = {9: 5, 13: 8, 17: 9, 21: 13, 25: 13, 29: 16, 33: 17, 37: 20, 73: 37}
    for n, exp_floor in expected_s2s.items():
        m_win = 71 if n == 73 else n - 1
        w = levenshtein_sine_weights(m_win, scale=10_000)
        _, _, _, s2s_lb = levenshtein_exact_bound(5, n, w)
        assert s2s_lb == exp_floor


def test_snapshot_file_zero_drift() -> None:
    snap_path = REPO_ROOT / "artifacts" / "baselines" / "p70_snapshot_2026-12-15.json"
    if not snap_path.exists():
        pytest.skip("Baseline snapshot not generated yet")
    data = json.loads(snap_path.read_text(encoding="utf-8"))
    assert data["instance_count"] == 9
    for inst in data["instances"]:
        n = int(inst["n"])
        b_seqs = inst["baseline_answer"]["sequences"]
        sc = score_codebook_bigint(b_seqs, expected_k=5, expected_n=n)
        assert sc.triple == (
            int(inst["baseline_answer"]["M"]),
            int(inst["baseline_answer"]["C"]),
            int(inst["baseline_answer"]["E"]),
        )
        if n == 9:
            assert sc.triple == (10, 2, 846)
