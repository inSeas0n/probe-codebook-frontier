"""Phase 1 Discovery Campaign: Stage A Algebraic/FFT Warm-Starts + Clean Evolutionary Flat-Barrier PT.

Uses the verified zero-header sm_89 engine (cuda/p70_smem_sm89.cu, p70_pt_sa_kernel):
  - Low-barrier violation-count + gentle linear slope LUT (zero quartic glass walls)
  - Full t in [0, N-1] connectivity (row-0 normalized via Lean-proven Theorem T4c on extract)
  - 16-rung Parallel Tempering ladders with exact Metropolis-Hastings replica exchange
  - Non-destructive evolutionary ladder selection + immediate elite clone waves on new defect minima
  - Dynamic S2S-ladder stepping (w_e = 0 during M/C search; 10x-scaled E-polish in closing window)
  - Anytime-budgeted execution (--wall-budget-sec, --per-instance-sec, --stop-file -> clean rc=3)
  - Atomic checkpointing (.tmp -> os.replace) + zero-drift BigInt verification + 1,920x canonicalization
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from p70_codebook.cuda_sm89 import (  # noqa: E402
    CudaP70Engine,
    compute_gibbs_pt_smem_bytes,
    extract_verified_best,
    init_gpu_batch_state,
    pt_boltzmann_exchange,
)
from p70_codebook.verifier import (  # noqa: E402
    P70_LENGTHS,
    canonicalize_codebook,
    levenshtein_exact_bound,
    levenshtein_sine_weights,
    s2s_ladder_below,
    score_codebook_bigint,
)
from p70_codebook.warmstarts import (  # noqa: E402
    generate_warmstart_portfolio,
    random_qpsk_seed,
)

# Priority order by headroom anomaly (Spec Section 2.1 & 4.2)
DEFAULT_OPEN_ORDER: tuple[int, ...] = (33, 25, 29, 37, 73, 21, 17)


def atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    os.replace(tmp, path)


def _lev_summary(k: int, n: int) -> dict[str, Any]:
    weights = levenshtein_sine_weights(max(1, n - 1), scale=1000)
    num, den, frac, s2s_lb = levenshtein_exact_bound(k, n, weights)
    return {
        "num": num,
        "den": den,
        "exact_lower_bound_float": round(float(frac), 6),
        "s2s_lower_bound": s2s_lb,
    }


def _make_crack_lut(tm: int, slope: int = 8) -> np.ndarray:
    """Mode A (Crack M): low-barrier violation-count + gentle linear slope LUT."""
    lut = np.zeros(512, dtype=np.int64)
    for sq in range(tm + 1, 512):
        lut[sq] = 100 + slope * (sq - tm)
    return lut


def _adaptive_peq(cur_c: int) -> int:
    """Keep p_eq * cur_C in the non-freezing sweet spot so C squeezes down smoothly from 20 -> 1."""
    if cur_c >= 11:
        return 18
    if cur_c >= 7:
        return 24
    if cur_c >= 4:
        return 32
    return 42


def _make_midstep_lut(m_lock: int, p_eq: int = 30, p_gt: int = 125, slope: int = 8) -> np.ndarray:
    """Mode B/C (Mid-step continuous C-squeeze + M-drop LUT, zero hot-rung freezing!)."""
    lut = np.zeros(512, dtype=np.int64)
    if 0 <= m_lock < 512:
        lut[m_lock] = p_eq
    for sq in range(m_lock + 1, 512):
        lut[sq] = p_gt + slope * (sq - (m_lock + 1))
    return lut


def load_live_baselines() -> dict[int, dict[str, Any]]:
    snap_path = ROOT / "artifacts" / "baselines" / "p70_snapshot_2026-12-15.json"
    data = json.loads(snap_path.read_text(encoding="utf-8"))
    out: dict[int, dict[str, Any]] = {}
    for rec in data["instances"]:
        n = int(rec["n"])
        lr = rec["live_record"]
        out[n] = {
            "slug": str(rec["instanceId"]),
            "N": n,
            "K": int(rec["transmitters"]),
            "status": str(rec["status"]),
            "baseline_triple": [int(lr["M"]), int(lr["C"]), int(lr["E"])],
            "baseline_display": str(lr["display"]),
        }
    return out


def build_initial_replica_seeds(
    n: int,
    n_rep: int,
    rng_seed: int,
    *,
    prior_best: tuple[str, ...] | None = None,
) -> tuple[list[tuple[str, ...]], dict[str, Any]]:
    """Build Stage A diverse algebraic/FFT portfolio expanded to n_rep replicas."""
    k = 5
    t0 = time.perf_counter()
    n_port = 32 if n <= 37 else 18
    portfolio = generate_warmstart_portfolio(
        k, n, n_seeds=n_port, rng_seed=rng_seed, include_fft_lp=(n <= 37)
    )
    rng = np.random.default_rng(rng_seed + 31337 + 17 * n)

    best_by_family: dict[str, list[int]] = {}
    for fam, _cb, tr in portfolio:
        if fam not in best_by_family or list(tr) < best_by_family[fam]:
            best_by_family[fam] = list(tr)

    seeds: list[tuple[str, ...]] = []
    if prior_best is not None:
        # Seed 25% of replicas around prior checkpoint best (exact + small perturbations)
        n_prior = max(16, n_rep // 4)
        seeds.append(prior_best)
        arr0 = np.array([[int(c) for c in row] for row in prior_best], dtype=np.int64)
        for _ in range(n_prior - 1):
            arr = arr0.copy()
            n_mut = int(rng.integers(1, max(3, n // 5)))
            for _m in range(n_mut):
                rk = int(rng.integers(0, k))
                rt = int(rng.integers(0, n))
                arr[rk, rt] = (int(arr[rk, rt]) + int(rng.integers(1, 4))) & 3
            arr = (arr - arr[:, :1]) & 3
            seeds.append(tuple("".join(str(int(x)) for x in row) for row in arr))

    # Add Stage A algebraic/FFT seeds + lightly perturbed variants into ~30% of replicas
    for _fam, cb, _tr in portfolio:
        if len(seeds) < n_rep:
            seeds.append(cb)
    target_alg = min(n_rep, len(seeds) + n_rep // 4)
    while len(seeds) < target_alg:
        _fam, base_cb, _tr = portfolio[int(rng.integers(0, len(portfolio)))]
        arr = np.array([[int(c) for c in row] for row in base_cb], dtype=np.int64)
        n_mut = int(rng.integers(1, max(3, n // 5)))
        for _m in range(n_mut):
            rk = int(rng.integers(0, k))
            rt = int(rng.integers(0, n))
            arr[rk, rt] = (int(arr[rk, rt]) + int(rng.integers(1, 4))) & 3
        arr = (arr - arr[:, :1]) & 3
        seeds.append(tuple("".join(str(int(x)) for x in row) for row in arr))

    # Fill remainder with uniform random QPSK for global basin coverage
    while len(seeds) < n_rep:
        seeds.append(random_qpsk_seed(k, n, rng))

    summary = {
        "stage_a_elapsed_sec": round(time.perf_counter() - t0, 3),
        "portfolio_size": len(portfolio),
        "best_by_family": best_by_family,
        "best_stage_a_triple": list(portfolio[0][2]),
        "best_stage_a_family": portfolio[0][0],
    }
    return seeds[:n_rep], summary


def search_instance(
    engine: CudaP70Engine,
    *,
    n: int,
    baseline: dict[str, Any],
    budget_sec: float,
    n_rep: int,
    checkpoint_dir: Path,
    stop_file: Path | None,
    rng_seed: int,
) -> tuple[dict[str, Any], bool]:
    """Run Stage A + Clean Evolutionary Flat-Barrier PT on one P70 instance."""
    k = 5
    slug = f"p70-n{n}-v1"
    ckpt_path = checkpoint_dir / f"{slug}_best.json"
    base_triple = tuple(int(x) for x in baseline["baseline_triple"])
    lev = _lev_summary(k, n)

    # Hardware-wave-matched replica count for single-warp 4-state Gibbs PT (66 SMs on sm_89!)
    eff_rep = n_rep if n <= 37 else min(n_rep, 1024)
    ladder = 16
    eff_rep = max(ladder, (eff_rep // ladder) * ladder)
    n_ladders = eff_rep // ladder

    prior_cb: tuple[str, ...] | None = None
    best_cb: tuple[str, ...] | None = None
    best_tr: tuple[int, int, int] = (10**9, 10**9, 10**18)
    if ckpt_path.exists():
        prev = json.loads(ckpt_path.read_text(encoding="utf-8"))
        cand_seqs = tuple(prev["sequences"])
        sc_prev = score_codebook_bigint(cand_seqs, expected_k=k, expected_n=n, require_row0_zero=True)
        prior_cb = canonicalize_codebook(cand_seqs)
        best_cb = prior_cb
        best_tr = sc_prev.triple
        print(f"[{slug}] Resumed checkpoint: {best_tr[0]}·{best_tr[1]}·{best_tr[2]}", flush=True)

    t_start = time.perf_counter()
    seeds, stage_a_info = build_initial_replica_seeds(n, eff_rep, rng_seed, prior_best=prior_cb)
    for cb in seeds[: min(48, len(seeds))]:
        sc = score_codebook_bigint(cb, expected_k=k, expected_n=n, require_row0_zero=True)
        if sc.triple < best_tr:
            best_tr = sc.triple
            best_cb = canonicalize_codebook(cb)

    assert best_cb is not None
    print(
        f"[{slug}] Stage A ({stage_a_info['stage_a_elapsed_sec']}s): best={best_tr[0]}·{best_tr[1]}·{best_tr[2]} "
        f"(family={stage_a_info['best_stage_a_family']}) vs LIVE={base_triple[0]}·{base_triple[1]}·{base_triple[2]} "
        f"[Lev S2S>={lev['s2s_lower_bound']}]",
        flush=True,
    )

    # Target LIVE baseline M directly (or step down immediately if prior checkpoint already reached it)
    cur_tm = max(lev["s2s_lower_bound"], min(best_tr[0], base_triple[0]))
    slope = 8 if n <= 37 else 5

    # Tight critical-window temperature ladder matched to phase transition T_c
    t_lo = 14.0 if n <= 21 else (15.0 if n <= 37 else 18.0)
    t_hi = 96.0 if n <= 21 else (112.0 if n <= 37 else 118.0)
    rung_t = np.array([0.0] + list(np.geomspace(t_lo, t_hi, ladder - 1)), dtype=np.float64)
    temps = np.tile(rung_t, n_ladders)

    steps_per_round = 16000 if n <= 25 else (14000 if n <= 37 else 16000)

    state = init_gpu_batch_state(seeds, init_target_m=cur_tm, rng_seed=rng_seed + 101 * n)
    rng = np.random.default_rng(rng_seed + 7919 * n)

    # Start in adaptive midstep if already <= baseline_M (from checkpoint), else crack mode!
    if best_tr[0] <= base_triple[0]:
        mode = "midstep"
        m_lock = best_tr[0]
        plut = _make_midstep_lut(m_lock, p_eq=_adaptive_peq(best_tr[1]), p_gt=125, slope=slope)
        below0 = s2s_ladder_below(best_tr[0], m_min=lev["s2s_lower_bound"])
        cur_tm = below0[0] if below0 else max(lev["s2s_lower_bound"], best_tr[0] - 1)
    else:
        mode = "crack"
        m_lock = cur_tm
        plut = _make_crack_lut(cur_tm, slope=slope)
    w_e = 0
    best_pot_ever = 10**18
    best_pot_seqs: list[np.ndarray] = []
    seen_pot_hashes: set[bytes] = set()
    last_mc_improve_rnd = 0

    rounds = 0
    total_gpu_moves = 0
    stopped_early = False
    improvements: list[dict[str, Any]] = []

    def _flush_ckpt(cb_save: tuple[str, ...], tr_save: tuple[int, int, int]) -> None:
        big = score_codebook_bigint(cb_save, expected_k=k, expected_n=n, require_row0_zero=True)
        assert big.triple == tr_save
        payload = {
            "slug": slug,
            "K": k,
            "N": n,
            "triple": list(tr_save),
            "display": big.display,
            "baseline_triple": list(base_triple),
            "strictly_beats_baseline": tr_save < base_triple,
            "delta_M": tr_save[0] - base_triple[0],
            "delta_C": tr_save[1] - base_triple[1],
            "delta_E": tr_save[2] - base_triple[2],
            "energy_floor": big.energy_floor,
            "energy_gap": big.energy_gap,
            "levenshtein_s2s_floor": lev["s2s_lower_bound"],
            "rounds": rounds,
            "elapsed_sec": round(time.perf_counter() - t_start, 3),
            "sequences": list(cb_save),
        }
        atomic_write_json(ckpt_path, payload)

    _flush_ckpt(best_cb, best_tr)

    while True:
        elapsed = time.perf_counter() - t_start
        if elapsed >= budget_sec:
            break
        if stop_file is not None and stop_file.exists():
            stopped_early = True
            break

        rounds += 1
        state, pots = engine.run_gibbs_pt_round(
            state, n_steps=steps_per_round, pen_lut=plut, temperatures=temps, w_energy=w_e
        )
        total_gpu_moves += eff_rep * steps_per_round
        state, _ = pt_boltzmann_exchange(state, pots, temps, ladder_size=ladder, rng=rng)

        new_best_pot = False
        cur_min_idx = int(np.argmin(pots))
        cur_min_p = int(pots[cur_min_idx])
        if cur_min_p <= best_pot_ever:
            seq_b = state.cur_seqs[cur_min_idx].tobytes()
            if cur_min_p < best_pot_ever:
                best_pot_ever = cur_min_p
                best_pot_seqs = [state.cur_seqs[cur_min_idx].copy()]
                seen_pot_hashes = {seq_b}
                new_best_pot = True
            elif seq_b not in seen_pot_hashes and len(best_pot_seqs) < 16:
                best_pot_seqs.append(state.cur_seqs[cur_min_idx].copy())
                seen_pot_hashes.add(seq_b)

        # Check verified best every 25 rounds or immediately on zero/new defect minimum
        if rounds % 25 == 0 or cur_min_p == 0 or new_best_pot:
            cand_cb, cand_tr, _ = extract_verified_best(state)
            if cand_tr < best_tr:
                old_tr = best_tr
                if (cand_tr[0], cand_tr[1]) < (best_tr[0], best_tr[1]):
                    last_mc_improve_rnd = rounds
                best_cb, best_tr = cand_cb, cand_tr
                improvements.append(
                    {
                        "round": rounds,
                        "elapsed_sec": round(time.perf_counter() - t_start, 2),
                        "mode": mode,
                        "target_m": cur_tm,
                        "m_lock": m_lock,
                        "w_energy": w_e,
                        "old_triple": list(old_tr),
                        "new_triple": list(best_tr),
                    }
                )
                _flush_ckpt(best_cb, best_tr)
                beat_tag = "BEATS LIVE!" if best_tr < base_triple else "progress"
                print(
                    f"[{slug}] rnd {rounds:4d} ({time.perf_counter() - t_start:5.1f}s) {mode:7s} tm={cur_tm:3d}: "
                    f"{best_tr[0]}·{best_tr[1]}·{best_tr[2]} (vs LIVE {base_triple[0]}·{base_triple[1]}·{base_triple[2]}) "
                    f"[{beat_tag}] bp={best_pot_ever}",
                    flush=True,
                )

            # Gradual S2S ladder step-down whenever we solve cur_tm (or crack M < m_lock)!
            if best_tr[0] <= cur_tm or (mode == "midstep" and best_tr[0] < m_lock):
                below = s2s_ladder_below(best_tr[0], m_min=lev["s2s_lower_bound"])
                step_idx = 1 if (best_tr[0] > base_triple[0] + 4 and len(below) >= 2) else 0
                cur_tm = below[step_idx] if below else max(lev["s2s_lower_bound"], best_tr[0] - 1)
                w_e = 0
                last_mc_improve_rnd = rounds
                if best_tr[0] <= base_triple[0]:
                    # Switch to adaptive midstep continuous squeeze: drops C AND can drop M -> cur_tm!
                    mode = "midstep"
                    m_lock = best_tr[0]
                    plut = _make_midstep_lut(m_lock, p_eq=_adaptive_peq(best_tr[1]), p_gt=125, slope=slope)
                else:
                    mode = "crack"
                    m_lock = cur_tm
                    plut = _make_crack_lut(cur_tm, slope=slope)
                temps = np.tile(rung_t, n_ladders)
                best_pot_ever = 10**18
                best_pot_seqs = []
                seen_pot_hashes = set()
                print(
                    f"[{slug}] -> stepped to mode={mode} tm={cur_tm} m_lock={m_lock} at rnd {rounds} ({time.perf_counter() - t_start:.1f}s)",
                    flush=True,
                )
            elif mode == "midstep" and w_e == 0:
                # Adapt p_eq dynamically as C drops!
                want_peq = _adaptive_peq(best_tr[1])
                if int(plut[m_lock]) != want_peq:
                    plut = _make_midstep_lut(m_lock, p_eq=want_peq, p_gt=125, slope=slope)
                    best_pot_ever = 10**18
                    best_pot_seqs = []
                    seen_pot_hashes = set()
                    print(
                        f"[{slug}] -> adapted midstep p_eq={want_peq}/125 (m_lock={m_lock}, C={best_tr[1]}) at rnd {rounds}",
                        flush=True,
                    )
                if best_tr[1] <= 3 and (rounds - last_mc_improve_rnd) >= 120:
                    # Once C <= 3 at M <= baseline_M, switch to pure crack(cur_tm) to push for strict M drop!
                    frac_now = (time.perf_counter() - t_start) / max(1e-6, budget_sec)
                    if frac_now < 0.80:
                        mode = "crack"
                        plut = _make_crack_lut(cur_tm, slope=slope)
                        temps = np.tile(rung_t, n_ladders)
                        best_pot_ever = 10**18
                        best_pot_seqs = []
                        seen_pot_hashes = set()
                        print(
                            f"[{slug}] -> C<={best_tr[1]} achieved; pushing mode=crack tm={cur_tm} for strict M drop at rnd {rounds}",
                            flush=True,
                        )

            # In final 15% of budget, if M <= baseline_M, run 15x-scaled midstep (C, E) polish!
            frac = (time.perf_counter() - t_start) / max(1e-6, budget_sec)
            if frac >= 0.85 and w_e == 0 and best_tr[0] <= base_triple[0]:
                mode = "polish"
                m_lock = best_tr[0]
                plut = _make_midstep_lut(m_lock, p_eq=_adaptive_peq(best_tr[1]), p_gt=125, slope=slope) * 15
                rung_t_pol = np.array([0.0] + list(np.geomspace(10.0, t_hi * 15.0, ladder - 1)), dtype=np.float64)
                temps = np.tile(rung_t_pol, n_ladders)
                w_e = 1
                best_pot_ever = 10**18
                best_pot_seqs = []
                seen_pot_hashes = set()
                # Seed 25% of ladders from best_cb so E-polish starts right inside the best (M, C) basin
                best_arr = np.array([[int(c) for c in row] for row in best_cb], dtype=np.uint8)
                for lb in range(n_ladders // 4):
                    for r_i in range(ladder):
                        cand = best_arr.copy()
                        if r_i >= 3:
                            for _ in range(1 + (r_i // 4)):
                                rk = int(rng.integers(0, k))
                                rt = int(rng.integers(0, n))
                                cand[rk, rt] = np.uint8((int(cand[rk, rt]) + int(rng.integers(1, 4))) & 3)
                        state.cur_seqs[lb * ladder + r_i] = cand
                print(
                    f"[{slug}] -> final 15% E-polish (m_lock={m_lock}, 15x midstep LUT, w_e=1) at rnd {rounds}",
                    flush=True,
                )

            # Anti-collapse evolutionary ladder selection (every 50 rounds, 20% fresh random!)
            if rounds % 50 == 0 and best_pot_seqs:
                lad_min = np.array(
                    [int(np.min(pots[lad * ladder : (lad + 1) * ladder])) for lad in range(n_ladders)]
                )
                order = np.argsort(lad_min)
                n_keep = int(0.60 * n_ladders)
                n_clone = int(0.12 * n_ladders)
                n_elite = int(0.08 * n_ladders)
                top_lads = order[: max(8, n_ladders // 8)]
                for idx_b, lb in enumerate(order[n_keep : n_keep + n_clone]):
                    src_l = int(top_lads[idx_b % len(top_lads)])
                    state.cur_seqs[lb * ladder : (lb + 1) * ladder] = state.cur_seqs[
                        src_l * ladder : (src_l + 1) * ladder
                    ].copy()
                for idx_b, lb in enumerate(order[n_keep + n_clone : n_keep + n_clone + n_elite]):
                    elite = best_pot_seqs[idx_b % len(best_pot_seqs)]
                    for r_i in range(ladder):
                        cand = elite.copy()
                        if r_i >= 4:
                            for _ in range(1 + (r_i // 5)):
                                rk = int(rng.integers(0, k))
                                rt = int(rng.integers(0, n))
                                cand[rk, rt] = np.uint8((int(cand[rk, rt]) + int(rng.integers(1, 4))) & 3)
                        state.cur_seqs[lb * ladder + r_i] = cand
                for lb in order[n_keep + n_clone + n_elite :]:
                    for r_i in range(ladder):
                        fresh = random_qpsk_seed(k, n, rng)
                        state.cur_seqs[lb * ladder + r_i] = np.array(
                            [[int(c) for c in row] for row in fresh], dtype=np.uint8
                        )

    # Final extraction
    cand_cb, cand_tr, _ = extract_verified_best(state)
    if cand_tr < best_tr:
        best_cb, best_tr = cand_cb, cand_tr

    total_elapsed = time.perf_counter() - t_start
    final_big = score_codebook_bigint(best_cb, expected_k=k, expected_n=n, require_row0_zero=True)
    assert final_big.triple == best_tr
    _flush_ckpt(best_cb, best_tr)

    rec = {
        "slug": slug,
        "K": k,
        "N": n,
        "status": "improved" if best_tr < base_triple else "matched_or_open",
        "strictly_beats_baseline": best_tr < base_triple,
        "triple": list(best_tr),
        "display": final_big.display,
        "M": final_big.M,
        "C": final_big.C,
        "E": final_big.E,
        "M_over_N": round(final_big.M / float(n), 4),
        "baseline_triple": list(base_triple),
        "baseline_display": baseline["baseline_display"],
        "delta_M": final_big.M - base_triple[0],
        "delta_C": final_big.C - base_triple[1],
        "delta_E": final_big.E - base_triple[2],
        "energy_floor": final_big.energy_floor,
        "energy_gap": final_big.energy_gap,
        "levenshtein_exact_floor": lev["exact_lower_bound_float"],
        "levenshtein_s2s_floor": lev["s2s_lower_bound"],
        "smem_bytes": compute_gibbs_pt_smem_bytes(k, n),
        "n_replicas": eff_rep,
        "rounds": rounds,
        "total_gpu_moves": total_gpu_moves,
        "elapsed_sec": round(total_elapsed, 3),
        "stage_a": stage_a_info,
        "improvements": improvements,
        "sequences": list(best_cb),
    }
    print(
        f"[{slug}] FINAL: {final_big.display} (M/N={final_big.M / n:.3f}, E_gap=+{final_big.energy_gap}) "
        f"vs LIVE {baseline['baseline_display']} | dM={rec['delta_M']:+d} dC={rec['delta_C']:+d} dE={rec['delta_E']:+d} "
        f"| rounds={rounds} moves={total_gpu_moves:,} time={total_elapsed:.1f}s",
        flush=True,
    )
    return rec, stopped_early


def consolidate_all_9_records(
    baselines: dict[int, dict[str, Any]],
    discovered: dict[int, dict[str, Any]],
    device_name: str,
) -> dict[str, Any]:
    """Assemble verified 9/9 record ledger (N=9,13 from blind calibration + 7 open instances)."""
    cal_path = ROOT / "artifacts" / "frontier" / "calibration_n9_n13.json"
    cal = json.loads(cal_path.read_text(encoding="utf-8"))

    all_records: dict[str, dict[str, Any]] = {}
    for n in P70_LENGTHS:
        slug = f"p70-n{n}-v1"
        base = baselines[n]
        base_triple = tuple(int(x) for x in base["baseline_triple"])
        lev = _lev_summary(5, n)

        if n in discovered:
            rec = discovered[n]
            cb = canonicalize_codebook(rec["sequences"])
            big = score_codebook_bigint(cb, expected_k=5, expected_n=n, require_row0_zero=True)
            assert big.triple == tuple(rec["triple"])
            rec["sequences"] = list(cb)
            all_records[slug] = rec
        elif slug in cal["controls"]:
            c_rec = cal["controls"][slug]
            cb = canonicalize_codebook(c_rec["sequences"])
            big = score_codebook_bigint(cb, expected_k=5, expected_n=n, require_row0_zero=True)
            all_records[slug] = {
                "slug": slug,
                "K": 5,
                "N": n,
                "status": "proven_optimal" if n == 9 else "settled_calibration",
                "strictly_beats_baseline": big.triple < base_triple,
                "triple": list(big.triple),
                "display": big.display,
                "M": big.M,
                "C": big.C,
                "E": big.E,
                "M_over_N": round(big.M / float(n), 4),
                "baseline_triple": list(base_triple),
                "baseline_display": base["baseline_display"],
                "delta_M": big.M - base_triple[0],
                "delta_C": big.C - base_triple[1],
                "delta_E": big.E - base_triple[2],
                "energy_floor": big.energy_floor,
                "energy_gap": big.energy_gap,
                "levenshtein_exact_floor": lev["exact_lower_bound_float"],
                "levenshtein_s2s_floor": lev["s2s_lower_bound"],
                "smem_bytes": compute_gibbs_pt_smem_bytes(5, n),
                "n_replicas": c_rec["n_replicas"],
                "rounds": c_rec["rounds_executed"],
                "total_gpu_moves": c_rec["n_replicas"] * c_rec["steps_per_round"] * c_rec["rounds_executed"],
                "elapsed_sec": c_rec["elapsed_sec"],
                "blind_calibration_reproduced": True,
                "sequences": list(cb),
            }
        else:
            raise RuntimeError(f"Missing verified record for {slug}")

    n_improved = sum(1 for r in all_records.values() if r["strictly_beats_baseline"])
    n_m_improved = sum(1 for r in all_records.values() if r["delta_M"] < 0)
    return {
        "schema": "p70-frontier-records-v1",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "device_name": device_name,
        "total_instances": len(all_records),
        "strictly_improved_count": n_improved,
        "strict_peak_m_improved_count": n_m_improved,
        "instances": all_records,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run P70 Phase 1 GPU discovery campaign")
    parser.add_argument(
        "--instances",
        type=str,
        default=",".join(str(x) for x in DEFAULT_OPEN_ORDER),
        help="Comma-separated N values in priority order",
    )
    parser.add_argument(
        "--wall-budget-sec",
        type=float,
        default=420.0,
        help="Total wall-clock budget in seconds across all requested instances",
    )
    parser.add_argument(
        "--per-instance-sec",
        type=str,
        default="",
        help="Optional N:sec overrides, e.g. 33:65,25:55,29:60,37:65,73:95,21:45,17:45",
    )
    parser.add_argument("--n-replicas", type=int, default=1024, help="Parallel GPU replicas (multiple of 16)")
    parser.add_argument(
        "--checkpoint-dir",
        type=Path,
        default=ROOT / "artifacts" / "frontier" / "checkpoints",
    )
    parser.add_argument("--stop-file", type=Path, default=None)
    parser.add_argument("--rng-seed", type=int, default=20261215)
    args = parser.parse_args()

    n_list = [int(x.strip()) for x in args.instances.split(",") if x.strip()]
    overrides: dict[int, float] = {}
    if args.per_instance_sec.strip():
        for tok in args.per_instance_sec.split(","):
            k_s, v_s = tok.split(":")
            overrides[int(k_s.strip())] = float(v_s.strip())

    baselines = load_live_baselines()
    campaign_t0 = time.perf_counter()
    discovered: dict[int, dict[str, Any]] = {}
    stopped_early = False

    # Load any existing checkpoints for non-selected instances so p70_records.json stays complete
    for n_any in DEFAULT_OPEN_ORDER:
        cp = args.checkpoint_dir / f"p70-n{n_any}-v1_best.json"
        if n_any not in n_list and cp.exists():
            prev = json.loads(cp.read_text(encoding="utf-8"))
            cb = canonicalize_codebook(prev["sequences"])
            big = score_codebook_bigint(cb, expected_k=5, expected_n=n_any, require_row0_zero=True)
            base = baselines[n_any]
            base_triple = tuple(int(x) for x in base["baseline_triple"])
            lev = _lev_summary(5, n_any)
            discovered[n_any] = {
                "slug": f"p70-n{n_any}-v1",
                "K": 5,
                "N": n_any,
                "status": "improved" if big.triple < base_triple else "matched_or_open",
                "strictly_beats_baseline": big.triple < base_triple,
                "triple": list(big.triple),
                "display": big.display,
                "M": big.M,
                "C": big.C,
                "E": big.E,
                "M_over_N": round(big.M / float(n_any), 4),
                "baseline_triple": list(base_triple),
                "baseline_display": base["baseline_display"],
                "delta_M": big.M - base_triple[0],
                "delta_C": big.C - base_triple[1],
                "delta_E": big.E - base_triple[2],
                "energy_floor": big.energy_floor,
                "energy_gap": big.energy_gap,
                "levenshtein_exact_floor": lev["exact_lower_bound_float"],
                "levenshtein_s2s_floor": lev["s2s_lower_bound"],
                "smem_bytes": compute_gibbs_pt_smem_bytes(5, n_any),
                "n_replicas": args.n_replicas,
                "rounds": prev.get("rounds", 0),
                "total_gpu_moves": 0,
                "elapsed_sec": prev.get("elapsed_sec", 0.0),
                "sequences": list(cb),
            }

    with CudaP70Engine() as engine:
        device_name = engine.device_name
        print(
            f"=== P70 PHASE 1 DISCOVERY CAMPAIGN ({device_name}, {args.n_replicas} replicas) ===",
            flush=True,
        )
        for idx, n in enumerate(n_list):
            rem_wall = args.wall_budget_sec - (time.perf_counter() - campaign_t0)
            if rem_wall <= 2.0:
                stopped_early = True
                break
            if args.stop_file is not None and args.stop_file.exists():
                stopped_early = True
                break

            rem_count = len(n_list) - idx
            slice_sec = overrides.get(n, rem_wall / float(rem_count))
            slice_sec = min(slice_sec, rem_wall)

            rec, stop_hit = search_instance(
                engine,
                n=n,
                baseline=baselines[n],
                budget_sec=slice_sec,
                n_rep=args.n_replicas,
                checkpoint_dir=args.checkpoint_dir,
                stop_file=args.stop_file,
                rng_seed=args.rng_seed,
            )
            discovered[n] = rec
            if stop_hit:
                stopped_early = True
                break

        if all(n_open in discovered for n_open in DEFAULT_OPEN_ORDER):
            consolidated = consolidate_all_9_records(baselines, discovered, device_name)
            out_path = ROOT / "artifacts" / "frontier" / "p70_records.json"
            atomic_write_json(out_path, consolidated)
            print(
                f"\nCONSOLIDATED 9/9 RECORDS -> {out_path} "
                f"({consolidated['strictly_improved_count']}/7 open improved, "
                f"{consolidated['strict_peak_m_improved_count']} strict peak-M reductions)",
                flush=True,
            )

    if stopped_early:
        print("Graceful stop/budget exit (rc=3).", flush=True)
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
