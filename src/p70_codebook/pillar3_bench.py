"""Pillar III — Strictly CPU-Only (0 B GPU) Physical MIMO Sensing & 6G Pilot Benchmarks.

Evaluates certified P70 four-phase codebooks across three physical domains with
seeded deterministic RNG and paired cluster bootstrap (n_boot = 5,000, 500 clusters):
  1. Suite 1: 5-TX MIMO Radar Masked Weak-Target Detection (PSLR, ISL, ROC P_d at P_fa = 1e-3).
  2. Suite 2: Range-Doppler Ambiguity Phase Boundary (nu*N in [0, 0.30], honest crossover vs LFM).
  3. Suite 3: Asynchronous 5-User 6G/UWB 5-Tap Rayleigh Multipath Pilot Estimation (LS & LMMSE MSE,
              Gram condition number, matched-filter interference floor, 0.00 dB constant-modulus PAPR).

Mandatory Negative Control: Degenerate coherent codebook (identical all-zero phase rows)
MUST fail all three suites against P70-Opt with paired cluster bootstrap p < 0.001.
"""

from __future__ import annotations

import csv
import json
import math
import os
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

# Hard Policy H1: Phase 2 executes strictly at 0 B GPU VRAM.
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

import numpy as np

from p70_codebook.verifier import score_codebook_bigint
from p70_codebook.warmstarts import (
    golay4_plus_1_seed,
    random_qpsk_seed,
    zadoff_chu_qpsk_seed,
)

QPSK_TABLE = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=np.complex128)


def qpsk_strings_to_complex(sequences: tuple[str, ...] | list[str]) -> np.ndarray:
    """Convert K x N QPSK strings ('0'..'3') to unit-modulus complex128 array (K, N)."""
    idx = np.array([[ord(c) - 48 for c in row] for row in sequences], dtype=np.int64)
    return QPSK_TABLE[idx]


def compute_papr_db(waves: np.ndarray) -> float:
    """Peak-to-Average Power Ratio in dB across all K waveforms and N chips."""
    pwr = np.abs(waves) ** 2
    peak = float(np.max(pwr))
    avg = float(np.mean(pwr))
    if avg <= 0.0:
        return 0.0
    return float(10.0 * math.log10(max(1.0, peak / avg)))


def build_lfm_chirp_polyphase(k: int, n: int) -> np.ndarray:
    """Constant-modulus (0 dB PAPR) continuous Zadoff-Chu / quadratic-chirp polyphase MIMO bank.

    Uses distinct coprime quadratic chirp roots u_k (not restricted to 2-bit QPSK) as an
    honest full-bandwidth continuous-phase chirp comparator for Suite 2.
    """
    t = np.arange(n, dtype=np.float64)
    coprime = [u for u in range(1, n) if math.gcd(u, n) == 1]
    roots = coprime[:k] if len(coprime) >= k else list(range(1, k + 1))
    out = np.empty((k, n), dtype=np.complex128)
    for ch in range(k):
        u = roots[ch]
        phase = -math.pi * float(u) * t * (t + 1.0) / float(n)
        out[ch] = np.exp(1j * phase)
        out[ch] *= np.conj(out[ch, 0])
    return out


def compute_mimo_aperiodic_corr_matrix(waves: np.ndarray) -> tuple[np.ndarray, float, float]:
    """Compute exact complex aperiodic correlation tensor R[j, k, tau + N - 1] (K, K, 2N-1).

    Returns (R, pslr_db, isl_db) where off-main-lobe excludes (j == k and tau == 0).
    """
    k, n = waves.shape
    n_lags = 2 * n - 1
    r_mat = np.zeros((k, k, n_lags), dtype=np.complex128)
    for j in range(k):
        for m in range(k):
            # np.correlate(a, b, mode='full') computes sum_n a[n + tau] * conj(b[n])
            r_mat[j, m] = np.correlate(waves[j], waves[m], mode="full")

    sq = (r_mat.real**2) + (r_mat.imag**2)
    mask = np.ones_like(sq, dtype=bool)
    for j in range(k):
        mask[j, j, n - 1] = False

    peak_sq = float(np.max(sq[mask]))
    # One-sided ISL energy: sum_{j} sum_{tau>0} |R_{j,j}|^2 + sum_{j<m} sum_{tau} |R_{j,m}|^2
    # equals 0.5 * sum_{all off-main} |R|^2
    one_sided_e = 0.5 * float(np.sum(sq[mask]))
    pslr_db = float(10.0 * math.log10(max(1e-12, peak_sq / float(n * n))))
    isl_db = float(10.0 * math.log10(max(1e-12, one_sided_e / float(k * n * n))))
    return r_mat, pslr_db, isl_db


def compute_doppler_ambiguity_pslr_db(waves: np.ndarray, nu_n: float) -> float:
    """Worst-case off-main-lobe MIMO ambiguity PSLR (dB) at normalized Doppler nu * N."""
    k, n = waves.shape
    t = np.arange(n, dtype=np.float64)
    doppler = np.exp(1j * 2.0 * math.pi * (nu_n / float(n)) * t)
    shifted = waves * doppler[None, :]
    max_sq = 0.0
    for j in range(k):
        for m in range(k):
            corr = np.correlate(shifted[j], waves[m], mode="full")
            sq = (corr.real**2) + (corr.imag**2)
            if j == m:
                sq[n - 1] = 0.0  # exclude main peak (j == m, tau == 0)
            cmax = float(np.max(sq))
            if cmax > max_sq:
                max_sq = cmax
    return float(10.0 * math.log10(max(1e-12, max_sq / float(n * n))))


def paired_cluster_bootstrap(
    vals_a: np.ndarray,
    vals_b: np.ndarray,
    *,
    higher_is_better: bool,
    n_boot: int = 5000,
    rng: np.random.Generator,
) -> dict[str, Any]:
    """Paired cluster bootstrap testing whether A beats B across C paired clusters.

    Returns mean_a, mean_b, mean_diff (A - B), 95% bootstrap CI of (A - B),
    and one-sided bootstrap p-value for H1: A strictly better than B.
    """
    a = np.asarray(vals_a, dtype=np.float64)
    b = np.asarray(vals_b, dtype=np.float64)
    if a.shape != b.shape or a.ndim != 1:
        raise ValueError(f"Expected matching 1-D cluster arrays, got {a.shape} vs {b.shape}")
    n_c = a.shape[0]
    diff = a - b
    obs_diff = float(np.mean(diff))

    # Vectorized bootstrap in batches to keep peak RAM < 16 MiB
    boot_means = np.empty(n_boot, dtype=np.float64)
    batch = 500
    for start in range(0, n_boot, batch):
        end = min(n_boot, start + batch)
        idx = rng.integers(0, n_c, size=(end - start, n_c))
        boot_means[start:end] = np.mean(diff[idx], axis=1)

    ci_lo, ci_hi = np.percentile(boot_means, [2.5, 97.5])
    if higher_is_better:
        n_fail = int(np.sum(boot_means <= 0.0))
    else:
        n_fail = int(np.sum(boot_means >= 0.0))
    p_val = float((n_fail + 1) / float(n_boot + 1))

    return {
        "n_clusters": int(n_c),
        "n_boot": int(n_boot),
        "mean_a": round(float(np.mean(a)), 6),
        "mean_b": round(float(np.mean(b)), 6),
        "mean_diff_a_minus_b": round(obs_diff, 6),
        "ci95_lo": round(float(ci_lo), 6),
        "ci95_hi": round(float(ci_hi), 6),
        "p_value": round(p_val, 6),
        "p_lt_001": bool(p_val < 0.001),
    }


def _build_codebook_bank(
    n: int,
    p70_opt_seqs: tuple[str, ...],
    minmax_base_seqs: tuple[str, ...] | None,
    rng: np.random.Generator,
) -> dict[str, np.ndarray]:
    k = 5
    bank: dict[str, np.ndarray] = {
        "p70_opt": qpsk_strings_to_complex(p70_opt_seqs),
    }
    if minmax_base_seqs is not None:
        bank["minmax_baseline"] = qpsk_strings_to_complex(minmax_base_seqs)

    zc_list = [zadoff_chu_qpsk_seed(k, n, rng) for _ in range(4)]
    # Pick the best quantized Zadoff-Chu codebook by exact BigInt (M, C, E)
    zc_best = min(zc_list, key=lambda cb: score_codebook_bigint(cb, expected_k=k, expected_n=n).triple)
    bank["quantized_zc"] = qpsk_strings_to_complex(zc_best)

    gf_cb = golay4_plus_1_seed(k, n, rng)
    bank["golay_frank"] = qpsk_strings_to_complex(gf_cb)

    # Fixed representative Haar-random QPSK seed (Suite 1-3 also draws per-cluster random QPSK)
    rand_cb = random_qpsk_seed(k, n, rng)
    bank["haar_random_qpsk"] = qpsk_strings_to_complex(rand_cb)

    # Mandatory negative control: degenerate coherent constant-phase codebook
    bank["degenerate_coherent_ctrl"] = qpsk_strings_to_complex(("0" * n,) * k)
    return bank


def run_suite1_mimo_detection(
    n: int,
    bank: dict[str, np.ndarray],
    *,
    n_clusters: int = 500,
    trials_per_cluster: int = 24,
    n_boot: int = 5000,
    rng_seed: int = 10001,
) -> dict[str, Any]:
    """Suite 1: 5-TX MIMO Radar Masked Weak-Target Detection at Neyman-Pearson P_fa = 1e-3.

    Common random numbers across all waveform families within every cluster:
      - Strong scatterer at amplitude 1.0 (0 dB), random phase, random TX j_s
      - Weak target at A_weak in {-10, -14, -18} dB, random phase, distinct range-TX bin
        probing the worst-band aperiodic sidelobe region around the strong scatterer
      - Complex AWGN at 20 dB SNR relative to strong target
      - Empirical H0 threshold calibrated per waveform to enforce exact P_fa = 1e-3 under
        strong-target sidelobe leakage + noise; evaluates exact weak-target P_d.
    """
    k = 5
    rng = np.random.default_rng(rng_seed + 37 * n)
    weak_dbs = (-10.0, -14.0, -18.0)
    sigma_mf = math.sqrt(float(n) * (10.0 ** (-20.0 / 10.0)))  # matched-filter noise std

    # Precompute static correlation tensors + exact PSLR / ISL / PAPR
    corrs: dict[str, np.ndarray] = {}
    static_metrics: dict[str, dict[str, float]] = {}
    for name, waves in bank.items():
        r_mat, pslr_db, isl_db = compute_mimo_aperiodic_corr_matrix(waves)
        corrs[name] = r_mat
        static_metrics[name] = {
            "pslr_db": round(pslr_db, 4),
            "isl_db": round(isl_db, 4),
            "papr_db": round(compute_papr_db(waves), 6),
        }

    # Build off-main-lobe flat sidelobe vectors per codebook (exact 2*(25N - 15) directed bins)
    def _off_main_sidelobes(r_mat: np.ndarray) -> np.ndarray:
        vals: list[np.ndarray] = []
        for j in range(k):
            for m in range(k):
                row = r_mat[j, m]
                if j == m:
                    vals.append(np.concatenate([row[: n - 1], row[n:]]))
                else:
                    vals.append(row)
        return np.concatenate(vals)

    sl_vecs = {name: _off_main_sidelobes(rm) for name, rm in corrs.items()}
    n_bins = sl_vecs["p70_opt"].shape[0]

    # Calibrate empirical Neyman-Pearson H0 threshold at P_fa = 1e-3 (20,000 H0 draws)
    # Using top-25% high-sidelobe range-TX resolution cells where masking occurs!
    n_h0 = 20000
    h0_noise = (rng.standard_normal(n_h0) + 1j * rng.standard_normal(n_h0)) * (sigma_mf / math.sqrt(2.0))
    h0_phase = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=n_h0))
    h0_rank_u = rng.integers(0, max(1, n_bins // 4), size=n_h0)  # top-quartile masking bins

    thresholds: dict[str, float] = {}
    for name, sl in sl_vecs.items():
        order = np.argsort(np.abs(sl))[::-1]
        top_sl = sl[order[: max(1, n_bins // 4)]]
        z_h0 = np.abs(h0_phase * top_sl[h0_rank_u] + h0_noise)
        thresholds[name] = float(np.quantile(z_h0, 1.0 - 1e-3))

    # Common random numbers across all 500 clusters x trials_per_cluster
    cluster_rank_u = rng.integers(0, max(1, n_bins // 4), size=(n_clusters, trials_per_cluster))
    cluster_phi_s = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=(n_clusters, trials_per_cluster)))
    cluster_phi_w = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=(n_clusters, trials_per_cluster)))
    cluster_noise = (
        rng.standard_normal((n_clusters, trials_per_cluster))
        + 1j * rng.standard_normal((n_clusters, trials_per_cluster))
    ) * (sigma_mf / math.sqrt(2.0))

    # Evaluate P_d per waveform and weak-target SNR level
    pd_by_db: dict[str, dict[str, Any]] = {}
    for w_db in weak_dbs:
        amp_w = 10.0 ** (w_db / 20.0)
        db_key = f"{int(w_db)}dB"
        cluster_pd: dict[str, np.ndarray] = {}
        for name, sl in sl_vecs.items():
            order = np.argsort(np.abs(sl))[::-1]
            top_sl = sl[order[: max(1, n_bins // 4)]]
            leakage = cluster_phi_s * top_sl[cluster_rank_u]
            z_h1 = np.abs(cluster_phi_w * (amp_w * float(n)) + leakage + cluster_noise)
            det = (z_h1 > thresholds[name]).astype(np.float64)
            cluster_pd[name] = np.mean(det, axis=1)

        # Paired cluster bootstrap: P70-Opt vs every comparator
        vs_stats: dict[str, Any] = {}
        for comp in bank:
            if comp == "p70_opt":
                continue
            vs_stats[comp] = paired_cluster_bootstrap(
                cluster_pd["p70_opt"],
                cluster_pd[comp],
                higher_is_better=True,
                n_boot=n_boot,
                rng=rng,
            )

        pd_by_db[db_key] = {
            "weak_target_db": w_db,
            "mean_pd": {name: round(float(np.mean(arr)), 5) for name, arr in cluster_pd.items()},
            "p70_opt_vs": vs_stats,
        }

    # Verify degenerate control fails at p < 0.001 on primary (-14 dB) and overall
    neg_ctrl_p = pd_by_db["-14dB"]["p70_opt_vs"]["degenerate_coherent_ctrl"]["p_value"]
    return {
        "N": n,
        "K": k,
        "p_fa_target": 1e-3,
        "n_clusters": n_clusters,
        "trials_per_cluster": trials_per_cluster,
        "n_boot": n_boot,
        "static_metrics": static_metrics,
        "thresholds_pfa_1e3": {name: round(val, 4) for name, val in thresholds.items()},
        "detection_by_weak_snr": pd_by_db,
        "negative_control_passed_p_lt_001": bool(neg_ctrl_p < 0.001),
    }


def run_suite2_doppler_boundary(
    n: int,
    bank: dict[str, np.ndarray],
    *,
    n_clusters: int = 500,
    n_boot: int = 5000,
    rng_seed: int = 20002,
) -> dict[str, Any]:
    """Suite 2: Range-Doppler Ambiguity Phase Boundary (nu * N in [0, 0.30]).

    Maps exact PSLR degradation under target Doppler and transparently identifies
    the crossover normalized Doppler (nu * N)* where zero-Doppler minimax P70-Opt
    loses its edge to continuous constant-modulus LFM/chirp-polyphase waveforms.
    """
    k = 5
    rng = np.random.default_rng(rng_seed + 41 * n)
    nu_grid = [0.00, 0.02, 0.04, 0.06, 0.08, 0.10, 0.12, 0.15, 0.18, 0.22, 0.26, 0.30]

    eval_bank = {
        "p70_opt": bank["p70_opt"],
        "lfm_chirp_polyphase": build_lfm_chirp_polyphase(k, n),
        "quantized_zc": bank["quantized_zc"],
        "haar_random_qpsk": bank["haar_random_qpsk"],
        "degenerate_coherent_ctrl": bank["degenerate_coherent_ctrl"],
    }
    if "minmax_baseline" in bank:
        eval_bank["minmax_baseline"] = bank["minmax_baseline"]

    sweep_rows: list[dict[str, Any]] = []
    t_idx = np.arange(n, dtype=np.float64)
    for nu_n in nu_grid:
        dopp = np.exp(1j * 2.0 * math.pi * (nu_n / float(n)) * t_idx)
        ml_gain_db = float(10.0 * math.log10(max(1e-12, (abs(np.sum(dopp)) / float(n)) ** 2)))
        row: dict[str, Any] = {
            "nu_N": nu_n,
            "zero_lag_mainlobe_gain_db": round(ml_gain_db, 4),
        }
        for name, waves in eval_bank.items():
            row[name] = round(compute_doppler_ambiguity_pslr_db(waves, nu_n), 4)
        sweep_rows.append(row)

    p70_pslr_degradation_db = round(
        float(sweep_rows[-1]["p70_opt"]) - float(sweep_rows[0]["p70_opt"]), 4
    )
    p70_effective_ssr_loss_db = round(
        p70_pslr_degradation_db - float(sweep_rows[-1]["zero_lag_mainlobe_gain_db"]), 4
    )

    # Locate honest crossover Doppler where lfm_chirp_polyphase beats p70_opt (lower PSLR is better)
    crossover_nu_n: float | None = None
    for idx in range(len(sweep_rows) - 1):
        d0 = float(sweep_rows[idx]["p70_opt"]) - float(sweep_rows[idx]["lfm_chirp_polyphase"])
        d1 = float(sweep_rows[idx + 1]["p70_opt"]) - float(sweep_rows[idx + 1]["lfm_chirp_polyphase"])
        if d0 <= 0.0 and d1 > 0.0:
            # Linear interpolation of exact zero-crossing
            frac = (-d0) / max(1e-12, d1 - d0)
            crossover_nu_n = round(nu_grid[idx] + frac * (nu_grid[idx + 1] - nu_grid[idx]), 4)
            break
    if crossover_nu_n is None and float(sweep_rows[0]["p70_opt"]) > float(sweep_rows[0]["lfm_chirp_polyphase"]):
        crossover_nu_n = 0.0

    # Paired cluster bootstrap over randomized target Doppler in Low-Doppler [0, 0.05]
    # and Full-Band [0, 0.30] regimes (500 clusters, lower PSLR dB is better)
    nu_low = rng.uniform(0.0, 0.05, size=n_clusters)
    nu_high = rng.uniform(0.15, 0.30, size=n_clusters)
    nu_full = rng.uniform(0.0, 0.30, size=n_clusters)

    def _interp_curve(name: str, nu_samples: np.ndarray) -> np.ndarray:
        ys = np.array([float(r[name]) for r in sweep_rows], dtype=np.float64)
        return np.interp(nu_samples, np.array(nu_grid, dtype=np.float64), ys)

    low_stats: dict[str, Any] = {}
    high_stats: dict[str, Any] = {}
    full_stats: dict[str, Any] = {}
    p70_low = _interp_curve("p70_opt", nu_low)
    p70_high = _interp_curve("p70_opt", nu_high)
    p70_full = _interp_curve("p70_opt", nu_full)
    for comp in ("lfm_chirp_polyphase", "quantized_zc", "haar_random_qpsk", "degenerate_coherent_ctrl"):
        low_stats[comp] = paired_cluster_bootstrap(
            p70_low, _interp_curve(comp, nu_low), higher_is_better=False, n_boot=n_boot, rng=rng
        )
        high_stats[comp] = paired_cluster_bootstrap(
            p70_high, _interp_curve(comp, nu_high), higher_is_better=False, n_boot=n_boot, rng=rng
        )
        full_stats[comp] = paired_cluster_bootstrap(
            p70_full, _interp_curve(comp, nu_full), higher_is_better=False, n_boot=n_boot, rng=rng
        )

    neg_ok = bool(
        low_stats["degenerate_coherent_ctrl"]["p_lt_001"]
        and full_stats["degenerate_coherent_ctrl"]["p_lt_001"]
    )
    return {
        "N": n,
        "K": k,
        "n_clusters": n_clusters,
        "n_boot": n_boot,
        "nu_N_grid": nu_grid,
        "pslr_db_sweep": sweep_rows,
        "zero_doppler_pslr_db": {name: sweep_rows[0][name] for name in eval_bank},
        "max_doppler_pslr_db": {name: sweep_rows[-1][name] for name in eval_bank},
        "p70_opt_pslr_degradation_0_to_030_db": p70_pslr_degradation_db,
        "p70_opt_total_effective_ssr_loss_0_to_030_db": p70_effective_ssr_loss_db,
        "honest_crossover_nu_N_vs_lfm": crossover_nu_n,
        "low_doppler_regime_0_to_005_p70_vs": low_stats,
        "high_doppler_regime_015_to_030_p70_vs": high_stats,
        "full_band_0_to_030_p70_vs": full_stats,
        "negative_control_passed_p_lt_001": neg_ok,
    }


def _build_async_pilot_matrix(waves: np.ndarray, delays: np.ndarray, n_taps: int, max_delay: int) -> np.ndarray:
    """Construct asynchronous multipath Toeplitz pilot matrix X of shape (L_rx, K * n_taps)."""
    k, n = waves.shape
    l_rx = n + n_taps + max_delay - 1
    x_mat = np.zeros((l_rx, k * n_taps), dtype=np.complex128)
    for u in range(k):
        d = int(delays[u])
        for tap in range(n_taps):
            start = d + tap
            x_mat[start : start + n, u * n_taps + tap] = waves[u]
    return x_mat


def run_suite3_async_multipath_pilot(
    n: int,
    bank: dict[str, np.ndarray],
    *,
    n_taps: int = 5,
    max_delay: int = 4,
    n_clusters: int = 500,
    n_boot: int = 5000,
    rng_seed: int = 30003,
) -> dict[str, Any]:
    """Suite 3: Asynchronous 5-User 6G/UWB 5-Tap Rayleigh Multipath Pilot Estimation.

    Constant-modulus 0 dB PAPR QPSK pilots transmitted asynchronously across 5-tap
    unit-variance Rayleigh fading channels at SNR in {0, 5, 10, 15, 20, 25} dB.
    Evaluates exact LS MSE, LMMSE MSE, Gram condition number, and matched-filter
    interference floor across 500 paired channel/delay clusters.
    """
    k = 5
    rng = np.random.default_rng(rng_seed + 53 * n)
    snr_dbs = (0.0, 5.0, 10.0, 15.0, 20.0, 25.0)
    n_params = k * n_taps
    l_rx = n + n_taps + max_delay - 1

    # Exponential power-delay profile normalized to sum_tap E[|h_{u,tap}|^2] = 1
    pdp = np.exp(-0.35 * np.arange(n_taps, dtype=np.float64))
    pdp /= float(np.sum(pdp))
    tap_std = np.tile(np.sqrt(pdp), k)
    sigma_h_inv_diag = np.tile(1.0 / pdp, k)  # exact diagonal of Sigma_h^{-1}

    # Common random numbers across 500 independent clusters
    # Delays: user 0 fixed at 0, users 1..4 asynchronous in {0..max_delay}
    delays_all = rng.integers(0, max_delay + 1, size=(n_clusters, k))
    delays_all[:, 0] = 0
    h_all = (
        rng.standard_normal((n_clusters, n_params)) + 1j * rng.standard_normal((n_clusters, n_params))
    ) * (tap_std[None, :] / math.sqrt(2.0))
    unit_noise_all = (
        rng.standard_normal((n_clusters, l_rx)) + 1j * rng.standard_normal((n_clusters, l_rx))
    ) / math.sqrt(2.0)

    # Pre-generate fresh per-cluster Haar-random QPSK codebooks for realistic random ensemble
    rand_cluster_waves = [
        qpsk_strings_to_complex(random_qpsk_seed(k, n, rng)) for _ in range(n_clusters)
    ]

    wave_names = list(bank.keys())
    cond_nums: dict[str, np.ndarray] = {nm: np.empty(n_clusters, dtype=np.float64) for nm in wave_names}
    mf_interf: dict[str, np.ndarray] = {nm: np.empty(n_clusters, dtype=np.float64) for nm in wave_names}
    ls_mse: dict[str, dict[float, np.ndarray]] = {
        nm: {s: np.empty(n_clusters, dtype=np.float64) for s in snr_dbs} for nm in wave_names
    }
    lmmse_mse: dict[str, dict[float, np.ndarray]] = {
        nm: {s: np.empty(n_clusters, dtype=np.float64) for s in snr_dbs} for nm in wave_names
    }

    eye_p = np.eye(n_params, dtype=np.complex128)
    sigma_h_inv = np.diag(sigma_h_inv_diag.astype(np.complex128))
    reg_ls = 1e-6 * eye_p

    for c_idx in range(n_clusters):
        delays = delays_all[c_idx]
        h_vec = h_all[c_idx]
        w_unit = unit_noise_all[c_idx]
        for nm in wave_names:
            waves = rand_cluster_waves[c_idx] if nm == "haar_random_qpsk" else bank[nm]
            x_mat = _build_async_pilot_matrix(waves, delays, n_taps, max_delay)
            gram = x_mat.conj().T @ x_mat  # (n_params, n_params)
            evals = np.linalg.eigvalsh(gram)
            min_ev = max(1e-9, float(evals[0]))
            cond_nums[nm][c_idx] = float(evals[-1]) / min_ev

            # Zero-noise matched-filter interference floor: ||(gram/N - I) h||^2 / K
            mf_err = ((gram / float(n)) - eye_p) @ h_vec
            mf_interf[nm][c_idx] = float(np.vdot(mf_err, mf_err).real) / float(k)

            y_clean = x_mat @ h_vec
            # Precompute LS pseudo-inverse operator once per cluster
            ls_op = np.linalg.solve(gram + reg_ls, x_mat.conj().T)

            for snr_db in snr_dbs:
                # Per-chip signal power per user is 1.0, sum power ~ K; SNR = E_user / N0 = 1 / sigma^2
                sigma2 = 10.0 ** (-snr_db / 10.0)
                y_rx = y_clean + math.sqrt(sigma2) * w_unit

                h_ls = ls_op @ y_rx
                err_ls = h_ls - h_vec
                ls_mse[nm][snr_db][c_idx] = float(np.vdot(err_ls, err_ls).real) / float(k)

                h_mmse = np.linalg.solve(gram + sigma2 * sigma_h_inv, x_mat.conj().T @ y_rx)
                err_mmse = h_mmse - h_vec
                lmmse_mse[nm][snr_db][c_idx] = float(np.vdot(err_mmse, err_mmse).real) / float(k)

    # Summarize per SNR + paired cluster bootstrap (lower MSE / condition / interference is better)
    snr_report: dict[str, Any] = {}
    for snr_db in snr_dbs:
        s_key = f"{int(snr_db)}dB"
        ls_vs: dict[str, Any] = {}
        mmse_vs: dict[str, Any] = {}
        for comp in wave_names:
            if comp == "p70_opt":
                continue
            ls_vs[comp] = paired_cluster_bootstrap(
                ls_mse["p70_opt"][snr_db],
                ls_mse[comp][snr_db],
                higher_is_better=False,
                n_boot=n_boot,
                rng=rng,
            )
            mmse_vs[comp] = paired_cluster_bootstrap(
                lmmse_mse["p70_opt"][snr_db],
                lmmse_mse[comp][snr_db],
                higher_is_better=False,
                n_boot=n_boot,
                rng=rng,
            )
        snr_report[s_key] = {
            "snr_db": snr_db,
            "mean_ls_mse": {nm: round(float(np.mean(ls_mse[nm][snr_db])), 6) for nm in wave_names},
            "mean_lmmse_mse": {nm: round(float(np.mean(lmmse_mse[nm][snr_db])), 6) for nm in wave_names},
            "ls_p70_opt_vs": ls_vs,
            "lmmse_p70_opt_vs": mmse_vs,
        }

    cond_vs: dict[str, Any] = {}
    interf_vs: dict[str, Any] = {}
    for comp in wave_names:
        if comp == "p70_opt":
            continue
        cond_vs[comp] = paired_cluster_bootstrap(
            cond_nums["p70_opt"], cond_nums[comp], higher_is_better=False, n_boot=n_boot, rng=rng
        )
        interf_vs[comp] = paired_cluster_bootstrap(
            mf_interf["p70_opt"], mf_interf[comp], higher_is_better=False, n_boot=n_boot, rng=rng
        )

    neg_ok = bool(
        snr_report["15dB"]["ls_p70_opt_vs"]["degenerate_coherent_ctrl"]["p_lt_001"]
        and snr_report["15dB"]["lmmse_p70_opt_vs"]["degenerate_coherent_ctrl"]["p_lt_001"]
        and interf_vs["degenerate_coherent_ctrl"]["p_lt_001"]
    )
    return {
        "N": n,
        "K": k,
        "n_taps": n_taps,
        "max_async_delay": max_delay,
        "n_clusters": n_clusters,
        "n_boot": n_boot,
        "papr_db": {nm: round(compute_papr_db(bank[nm]), 6) for nm in wave_names},
        "mean_gram_cond": {nm: round(float(np.mean(cond_nums[nm])), 4) for nm in wave_names},
        "mean_mf_interference_floor": {nm: round(float(np.mean(mf_interf[nm])), 6) for nm in wave_names},
        "gram_cond_p70_opt_vs": cond_vs,
        "mf_interference_p70_opt_vs": interf_vs,
        "by_snr": snr_report,
        "negative_control_passed_p_lt_001": neg_ok,
    }


def run_all_pillar3_benchmarks(
    repo_root: Path,
    *,
    n_clusters: int = 500,
    n_boot: int = 5000,
    write_outputs: bool = True,
) -> dict[str, Any]:
    """Execute full Pillar III CPU-only suite from certified Phase 1 records."""
    t0 = time.perf_counter()
    rec_data = json.loads((repo_root / "artifacts" / "frontier" / "p70_records.json").read_text(encoding="utf-8"))
    snap_data = json.loads(
        (repo_root / "artifacts" / "baselines" / "p70_snapshot_2026-12-15.json").read_text(encoding="utf-8")
    )
    snap_by_n: dict[int, dict[str, Any]] = {int(r["n"]): r for r in snap_data["instances"]}

    rng_bank = np.random.default_rng(20261215)

    def _get_bank(n: int) -> dict[str, np.ndarray]:
        slug = f"p70-n{n}-v1"
        opt_seqs = tuple(rec_data["instances"][slug]["sequences"])
        base_ans = snap_by_n[n].get("baseline_answer")
        live_m = int(snap_by_n[n]["live_record"]["M"])
        base_seqs = (
            tuple(base_ans["sequences"])
            if isinstance(base_ans, dict)
            and base_ans.get("sequences")
            and int(base_ans.get("M", -1)) == live_m
            else None
        )
        return _build_codebook_bank(n, opt_seqs, base_seqs, rng_bank)

    suite1_lengths = (9, 17, 33, 73)
    suite23_lengths = (33, 73)

    banks = {n: _get_bank(n) for n in suite1_lengths}

    suite1_out: dict[str, Any] = {}
    for n in suite1_lengths:
        print(f"[PILLAR III] Suite 1 (5-TX MIMO Detection) N={n}...", flush=True)
        suite1_out[f"N={n}"] = run_suite1_mimo_detection(
            n, banks[n], n_clusters=n_clusters, n_boot=n_boot
        )

    suite2_out: dict[str, Any] = {}
    for n in suite23_lengths:
        print(f"[PILLAR III] Suite 2 (Range-Doppler Boundary) N={n}...", flush=True)
        suite2_out[f"N={n}"] = run_suite2_doppler_boundary(
            n, banks[n], n_clusters=n_clusters, n_boot=n_boot
        )

    suite3_out: dict[str, Any] = {}
    for n in suite23_lengths:
        print(f"[PILLAR III] Suite 3 (Async 5-User Multipath Pilot) N={n}...", flush=True)
        suite3_out[f"N={n}"] = run_suite3_async_multipath_pilot(
            n, banks[n], n_clusters=n_clusters, n_boot=n_boot
        )

    all_neg_ok = (
        all(v["negative_control_passed_p_lt_001"] for v in suite1_out.values())
        and all(v["negative_control_passed_p_lt_001"] for v in suite2_out.values())
        and all(v["negative_control_passed_p_lt_001"] for v in suite3_out.values())
    )
    elapsed = time.perf_counter() - t0
    summary: dict[str, Any] = {
        "schema": "p70-pillar3-benchmarks-v1",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "gpu_bytes_used": 0,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", "-1"),
        "n_clusters": n_clusters,
        "n_boot": n_boot,
        "elapsed_sec": round(elapsed, 3),
        "all_negative_controls_passed_p_lt_001": all_neg_ok,
        "suite1_mimo_weak_target_detection": suite1_out,
        "suite2_range_doppler_phase_boundary": suite2_out,
        "suite3_async_5user_multipath_pilot": suite3_out,
    }

    if write_outputs:
        out_dir = repo_root / "artifacts" / "pillar3"
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "pillar3_summary.json").write_text(
            json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        _write_csv_tables(out_dir, summary)
    return summary


def _write_csv_tables(out_dir: Path, summary: dict[str, Any]) -> None:
    # CSV 1: Suite 1 MIMO detection summary
    with (out_dir / "suite1_mimo_detection.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["N", "waveform", "pslr_db", "isl_db", "papr_db", "pd_minus10dB", "pd_minus14dB", "pd_minus18dB"])
        for n_key, s1 in summary["suite1_mimo_weak_target_detection"].items():
            n_val = s1["N"]
            for wf, sm in s1["static_metrics"].items():
                w.writerow([
                    n_val,
                    wf,
                    sm["pslr_db"],
                    sm["isl_db"],
                    sm["papr_db"],
                    s1["detection_by_weak_snr"]["-10dB"]["mean_pd"][wf],
                    s1["detection_by_weak_snr"]["-14dB"]["mean_pd"][wf],
                    s1["detection_by_weak_snr"]["-18dB"]["mean_pd"][wf],
                ])

    # CSV 2: Suite 2 Range-Doppler sweep
    with (out_dir / "suite2_doppler_boundary.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["N", "nu_N", "p70_opt_db", "lfm_chirp_db", "quantized_zc_db", "haar_random_db", "degenerate_ctrl_db"])
        for _k, s2 in summary["suite2_range_doppler_phase_boundary"].items():
            n_val = s2["N"]
            for row in s2["pslr_db_sweep"]:
                w.writerow([
                    n_val,
                    row["nu_N"],
                    row["p70_opt"],
                    row["lfm_chirp_polyphase"],
                    row["quantized_zc"],
                    row["haar_random_qpsk"],
                    row["degenerate_coherent_ctrl"],
                ])

    # CSV 3: Suite 3 Async multipath pilot MSE
    with (out_dir / "suite3_async_multipath_pilot.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["N", "snr_db", "waveform", "ls_mse", "lmmse_mse", "mean_gram_cond", "mf_interf_floor", "papr_db"])
        for _k, s3 in summary["suite3_async_5user_multipath_pilot"].items():
            n_val = s3["N"]
            for _sk, srep in s3["by_snr"].items():
                for wf in srep["mean_ls_mse"]:
                    w.writerow([
                        n_val,
                        srep["snr_db"],
                        wf,
                        srep["mean_ls_mse"][wf],
                        srep["mean_lmmse_mse"][wf],
                        s3["mean_gram_cond"][wf],
                        s3["mean_mf_interference_floor"][wf],
                        s3["papr_db"][wf],
                    ])


def main() -> int:
    root = Path(__file__).resolve().parents[2]
    summary = run_all_pillar3_benchmarks(root, n_clusters=500, n_boot=5000, write_outputs=True)
    print(
        f"PILLAR III COMPLETE ({summary['elapsed_sec']}s, gpu_bytes_used={summary['gpu_bytes_used']}, "
        f"all_neg_ctrl_p_lt_001={summary['all_negative_controls_passed_p_lt_001']})",
        flush=True,
    )
    return 0 if summary["all_negative_controls_passed_p_lt_001"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
