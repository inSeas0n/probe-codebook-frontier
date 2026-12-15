"""CPU-only unit tests for Pillar III physical MIMO/Doppler/multipath benchmarks."""

from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from p70_codebook.pillar3_bench import (  # noqa: E402
    build_lfm_chirp_polyphase,
    compute_doppler_ambiguity_pslr_db,
    compute_mimo_aperiodic_corr_matrix,
    compute_papr_db,
    paired_cluster_bootstrap,
    qpsk_strings_to_complex,
    run_suite1_mimo_detection,
    run_suite2_doppler_boundary,
    run_suite3_async_multipath_pilot,
)
from p70_codebook.warmstarts import (  # noqa: E402
    golay4_plus_1_seed,
    random_qpsk_seed,
    zadoff_chu_qpsk_seed,
)

# Proven optimal N=9 P70 witness (10 · 2 · 846)
N9_OPT: tuple[str, ...] = (
    "000212332",
    "020030132",
    "022010310",
    "002232110",
    "010101210",
)


def test_constant_modulus_zero_db_papr() -> None:
    waves_qpsk = qpsk_strings_to_complex(N9_OPT)
    waves_lfm = build_lfm_chirp_polyphase(5, 17)
    assert abs(compute_papr_db(waves_qpsk)) < 1e-9
    assert abs(compute_papr_db(waves_lfm)) < 1e-9


def test_mimo_corr_matches_exact_n9_opt_pslr_isl() -> None:
    waves = qpsk_strings_to_complex(N9_OPT)
    _, pslr_db, isl_db = compute_mimo_aperiodic_corr_matrix(waves)
    expected_pslr = 10.0 * np.log10(10.0 / 81.0)
    expected_isl = 10.0 * np.log10(846.0 / (5.0 * 81.0))
    assert abs(pslr_db - expected_pslr) < 1e-9
    assert abs(isl_db - expected_isl) < 1e-9
    # Zero-Doppler ambiguity PSLR matches static PSLR exactly
    assert abs(compute_doppler_ambiguity_pslr_db(waves, 0.0) - expected_pslr) < 1e-9


def test_paired_cluster_bootstrap_detects_clear_separation() -> None:
    rng = np.random.default_rng(7)
    a = np.full(100, 0.90) + rng.normal(0.0, 0.02, size=100)
    b = np.full(100, 0.10) + rng.normal(0.0, 0.02, size=100)
    res = paired_cluster_bootstrap(a, b, higher_is_better=True, n_boot=2000, rng=rng)
    assert res["mean_diff_a_minus_b"] > 0.7
    assert res["p_lt_001"] is True


def test_all_three_suites_reject_degenerate_negative_control_cpu() -> None:
    rng = np.random.default_rng(123)
    n = 9
    bank = {
        "p70_opt": qpsk_strings_to_complex(N9_OPT),
        "quantized_zc": qpsk_strings_to_complex(zadoff_chu_qpsk_seed(5, n, rng)),
        "golay_frank": qpsk_strings_to_complex(golay4_plus_1_seed(5, n, rng)),
        "haar_random_qpsk": qpsk_strings_to_complex(random_qpsk_seed(5, n, rng)),
        "degenerate_coherent_ctrl": qpsk_strings_to_complex(("0" * n,) * 5),
    }
    s1 = run_suite1_mimo_detection(n, bank, n_clusters=80, trials_per_cluster=12, n_boot=1500)
    s2 = run_suite2_doppler_boundary(n, bank, n_clusters=80, n_boot=1500)
    s3 = run_suite3_async_multipath_pilot(n, bank, n_taps=3, max_delay=2, n_clusters=60, n_boot=1500)

    assert s1["negative_control_passed_p_lt_001"] is True
    assert s2["negative_control_passed_p_lt_001"] is True
    assert s3["negative_control_passed_p_lt_001"] is True
    assert s1["static_metrics"]["p70_opt"]["pslr_db"] < s1["static_metrics"]["degenerate_coherent_ctrl"]["pslr_db"]
