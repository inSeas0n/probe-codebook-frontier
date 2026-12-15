"""Phase 1 Gate A & B: 10,000-move CUDA-vs-BigInt exactness oracle + blind N=9/N=13 calibration.

Verifies:
  1. Zero-header sm_89 NVRTC compilation of cuda/p70_smem_sm89.cu (zero #include, zero floats).
  2. Exact bit-for-bit parity (0 / 10,000 mismatches) between GPU SMEM int16 O(N)-delta
     updates (M, C, E, delta_E) and pure-Python exact BigInt score_codebook_bigint across
     N in {9, 33, 73} (including t=0 moves via Theorem T4c row-0 normalization).
  3. Blind global-optimum reproduction from pure random QPSK seeds (zero baseline leakage;
     the solver dynamically tracks prev_s2s(best_M) without reading target_triple) on
     N=9 (proven optimum 10·2·846) and N=13 (settled 16·1·1734).
"""

from __future__ import annotations

import json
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
    audit_cuda_source_static,
    compute_gibbs_pt_smem_bytes,
    compute_pt_sa_smem_bytes,
    compute_tabu_smem_bytes,
    extract_verified_best,
    init_gpu_batch_state,
    pt_boltzmann_exchange,
)
from p70_codebook.verifier import (  # noqa: E402
    normalize_row0,
    s2s_ladder_below,
    score_codebook_bigint,
)
from p70_codebook.warmstarts import random_qpsk_seed  # noqa: E402


def _apply_move_str(cb: list[list[int]], mk: int, mt: int, mp: int) -> tuple[str, ...]:
    cb[mk][mt] = mp
    return tuple("".join(str(x) for x in row) for row in cb)


def _make_crack_lut(tm: int, slope: int = 8) -> np.ndarray:
    """Mode A (Crack M): low-barrier violation-count + gentle linear slope LUT."""
    lut = np.zeros(512, dtype=np.int64)
    for sq in range(tm + 1, 512):
        lut[sq] = 100 + slope * (sq - tm)
    return lut


def _make_midstep_lut(m_lock: int, p_eq: int = 30, p_gt: int = 110, slope: int = 8) -> np.ndarray:
    """Mid-step continuous squeeze LUT (zero scale-gap, zero hot-rung freezing!).

    sq < m_lock -> 0; sq == m_lock -> p_eq (28..35);
    sq > m_lock -> p_gt + slope * (sq - (m_lock + 1)).
    """
    lut = np.zeros(512, dtype=np.int64)
    if 0 <= m_lock < 512:
        lut[m_lock] = p_eq
    for sq in range(m_lock + 1, 512):
        lut[sq] = p_gt + slope * (sq - (m_lock + 1))
    return lut


def run_10k_oracle(engine: CudaP70Engine) -> dict[str, Any]:
    """Run 10,000 single-symbol moves across N=9, N=33, N=73 checking EVERY move against BigInt."""
    cases = [
        (5, 9, 5000, 1009),
        (5, 33, 3000, 2027),
        (5, 73, 2000, 3037),
    ]
    total_moves = 0
    total_mismatches = 0
    case_reports: list[dict[str, Any]] = []

    for k, n, n_moves, seed in cases:
        rng = np.random.default_rng(seed)
        init_cb = random_qpsk_seed(k, n, rng)
        grid = [[int(c) for c in row] for row in init_cb]

        moves_k = np.empty(n_moves, dtype=np.int32)
        moves_t = np.empty(n_moves, dtype=np.int32)
        moves_p = np.empty(n_moves, dtype=np.int32)
        tmp_grid = [row[:] for row in grid]
        for idx in range(n_moves):
            rk = int(rng.integers(0, k))
            rt = int(rng.integers(0, n))  # test full t in [0, N-1] including boundary t=0!
            old_p = tmp_grid[rk][rt]
            new_p = (old_p + int(rng.integers(1, 4))) & 3
            tmp_grid[rk][rt] = new_p
            moves_k[idx] = rk
            moves_t[idx] = rt
            moves_p[idx] = new_p

        t0 = time.perf_counter()
        out_m, out_c, out_e, out_de, final_gpu_cb = engine.run_delta_oracle(
            init_cb, moves_k, moves_t, moves_p
        )
        gpu_sec = time.perf_counter() - t0

        t1 = time.perf_counter()
        prev_e = score_codebook_bigint(init_cb, expected_k=k, expected_n=n, require_row0_zero=False).E
        mismatches = 0
        first_mismatch: dict[str, Any] | None = None
        ref_cb = init_cb
        for idx in range(n_moves):
            ref_cb = _apply_move_str(grid, int(moves_k[idx]), int(moves_t[idx]), int(moves_p[idx]))
            big = score_codebook_bigint(ref_cb, expected_k=k, expected_n=n, require_row0_zero=False)
            de_ref = big.E - prev_e
            prev_e = big.E
            if (
                int(out_m[idx]) != big.M
                or int(out_c[idx]) != big.C
                or int(out_e[idx]) != big.E
                or int(out_de[idx]) != de_ref
            ):
                mismatches += 1
                if first_mismatch is None:
                    first_mismatch = {
                        "move_idx": idx,
                        "gpu": [int(out_m[idx]), int(out_c[idx]), int(out_e[idx]), int(out_de[idx])],
                        "bigint": [big.M, big.C, big.E, de_ref],
                    }
        cpu_sec = time.perf_counter() - t1

        if final_gpu_cb != ref_cb:
            mismatches += 1
            if first_mismatch is None:
                first_mismatch = {"move_idx": n_moves, "error": "final codebook string mismatch"}

        # Confirm row-0 re-normalization preserves exact BigInt score (Theorem T4c)
        norm_cb = normalize_row0(ref_cb)
        big_raw = score_codebook_bigint(ref_cb, expected_k=k, expected_n=n, require_row0_zero=False)
        big_norm = score_codebook_bigint(norm_cb, expected_k=k, expected_n=n, require_row0_zero=True)
        if big_raw.triple != big_norm.triple:
            mismatches += 1

        total_moves += n_moves
        total_mismatches += mismatches
        case_reports.append(
            {
                "K": k,
                "N": n,
                "moves": n_moves,
                "mismatches": mismatches,
                "smem_tabu_bytes": compute_tabu_smem_bytes(k, n),
                "smem_pt_sa_bytes": compute_pt_sa_smem_bytes(k, n),
                "smem_gibbs_pt_bytes": compute_gibbs_pt_smem_bytes(k, n),
                "gpu_elapsed_sec": round(gpu_sec, 4),
                "bigint_verify_sec": round(cpu_sec, 3),
                "final_triple": list(big_norm.triple),
                "first_mismatch": first_mismatch,
            }
        )
        print(
            f"[ORACLE] K={k} N={n} moves={n_moves}: mismatches={mismatches} "
            f"(gpu={gpu_sec:.4f}s, bigint={cpu_sec:.2f}s)",
            flush=True,
        )

    return {
        "schema": "p70-cuda-exactness-oracle-v1",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "device_name": engine.device_name,
        "static_wall_audit": audit_cuda_source_static(),
        "total_moves": total_moves,
        "total_mismatches": total_mismatches,
        "passed": total_moves == 10000 and total_mismatches == 0,
        "cases": case_reports,
    }


def run_blind_calibration(
    engine: CudaP70Engine,
    *,
    n: int,
    target_triple: tuple[int, int, int],
    n_rep: int = 1024,
    max_rounds: int = 1500,
    steps_per_round: int = 16000,
    rng_seed: int = 1337,
) -> dict[str, Any]:
    """Blind global-optimum reproduction strictly from random QPSK seeds (zero baseline leakage).

    Uses single-warp 4-state Gibbs/Heat-Bath Parallel Tempering packed tightly around the
    critical phase transition with non-destructive evolutionary ladder selection.
    """
    k = 5
    rng = np.random.default_rng(rng_seed + 257 * n)
    seeds = [random_qpsk_seed(k, n, rng) for _ in range(n_rep)]

    # Blind starting target purely from N (no target_triple leakage)
    cur_tm = max(5, int(round(1.5 * n)))
    ladder = 16
    n_ladders = n_rep // ladder
    # Mode A (crack) tight critical-window ladder vs Mode B (midstep squeeze) ladder
    t_lo = 12.0 if n <= 9 else 14.0
    t_hi = 85.0 if n <= 9 else 98.0
    rung_t_crack = np.array([0.0] + list(np.geomspace(t_lo, t_hi, ladder - 1)), dtype=np.float64)
    rung_t_squeeze = np.array([0.0] + list(np.geomspace(10.0, 98.0, ladder - 1)), dtype=np.float64)
    temps = np.tile(rung_t_crack, n_ladders)

    state = init_gpu_batch_state(seeds, init_target_m=cur_tm, rng_seed=rng_seed + n)
    best_cb: tuple[str, ...] = seeds[0]
    best_tr = score_codebook_bigint(best_cb, expected_k=k, expected_n=n).triple
    hit_round: int | None = None

    slope = 8 if n >= 13 else 10
    mode = "crack"  # "crack" | "midstep" | "polish"
    plut = _make_crack_lut(cur_tm, slope=slope)
    best_pot_ever = 10**18
    best_pot_seqs: list[np.ndarray] = []
    seen_pot_hashes: set[bytes] = set()
    w_e = 0
    mode_start_rnd = 0
    last_mc_improve_rnd = 0
    polished_at_mc: tuple[int, int] | None = None
    t0 = time.perf_counter()

    def _seed_quarter_from_best(best_str: tuple[str, ...]) -> None:
        best_arr = np.array([[int(c) for c in row] for row in best_str], dtype=np.uint8)
        for lb in range(n_ladders // 4):
            for r_i in range(ladder):
                cand = best_arr.copy()
                if r_i >= 3:
                    for _ in range(1 + (r_i // 4)):
                        rk = int(rng.integers(0, k))
                        rt = int(rng.integers(0, n))
                        cand[rk, rt] = np.uint8((int(cand[rk, rt]) + int(rng.integers(1, 4))) & 3)
                state.cur_seqs[lb * ladder + r_i] = cand

    def _enter_crack(new_tm: int, rnd_now: int) -> None:
        nonlocal mode, cur_tm, plut, temps, w_e, best_pot_ever, best_pot_seqs, seen_pot_hashes, mode_start_rnd
        mode = "crack"
        cur_tm = new_tm
        w_e = 0
        plut = _make_crack_lut(cur_tm, slope=slope)
        temps = np.tile(rung_t_crack, n_ladders)
        best_pot_ever = 10**18
        best_pot_seqs = []
        seen_pot_hashes = set()
        mode_start_rnd = rnd_now
        print(f"[CAL N={n}] -> MODE=crack (tm={cur_tm}) at rnd {rnd_now}", flush=True)

    def _enter_midstep(m_lock: int, rnd_now: int, *, seed_quarter: bool) -> None:
        nonlocal mode, plut, temps, w_e, best_pot_ever, best_pot_seqs, seen_pot_hashes, mode_start_rnd, last_mc_improve_rnd
        mode = "midstep"
        w_e = 0
        p_eq = 30 if n >= 13 else 35
        plut = _make_midstep_lut(m_lock, p_eq=p_eq, p_gt=110, slope=slope)
        temps = np.tile(rung_t_squeeze, n_ladders)
        best_pot_ever = 10**18
        best_pot_seqs = []
        seen_pot_hashes = set()
        mode_start_rnd = rnd_now
        last_mc_improve_rnd = rnd_now
        if seed_quarter:
            _seed_quarter_from_best(best_cb)
        print(
            f"[CAL N={n}] -> MODE=midstep (M_lock={m_lock}, p_eq={p_eq}/110, best_C={best_tr[1]}) at rnd {rnd_now}",
            flush=True,
        )

    def _enter_polish(m_lock: int, rnd_now: int) -> None:
        nonlocal mode, plut, temps, w_e, best_pot_ever, best_pot_seqs, seen_pot_hashes, mode_start_rnd, polished_at_mc
        mode = "polish"
        w_e = 1
        plut = _make_midstep_lut(m_lock, p_eq=30, p_gt=110, slope=slope) * 15
        rung_t_polish = np.array([0.0] + list(np.geomspace(10.0, 98.0 * 15.0, ladder - 1)), dtype=np.float64)
        temps = np.tile(rung_t_polish, n_ladders)
        best_pot_ever = 10**18
        best_pot_seqs = []
        seen_pot_hashes = set()
        mode_start_rnd = rnd_now
        polished_at_mc = (best_tr[0], best_tr[1])
        _seed_quarter_from_best(best_cb)
        print(
            f"[CAL N={n}] -> MODE=polish (M_lock={m_lock}, 15x midstep LUT, w_e=1) at rnd {rnd_now}",
            flush=True,
        )

    for rnd in range(1, max_rounds + 1):
        state, pots = engine.run_gibbs_pt_round(
            state, n_steps=steps_per_round, pen_lut=plut, temperatures=temps, w_energy=w_e
        )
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

        if rnd % 25 == 0 or cur_min_p == 0 or new_best_pot or rnd == max_rounds:
            cand_cb, cand_tr, _ = extract_verified_best(state)
            if cand_tr < best_tr:
                if (cand_tr[0], cand_tr[1]) < (best_tr[0], best_tr[1]):
                    last_mc_improve_rnd = rnd
                best_cb, best_tr = cand_cb, cand_tr
                print(
                    f"[CAL N={n}] rnd {rnd:4d} ({time.perf_counter() - t0:5.2f}s): "
                    f"best={best_tr[0]}·{best_tr[1]}·{best_tr[2]} (mode={mode}, tm={cur_tm}, bp={best_pot_ever})",
                    flush=True,
                )

            if best_tr <= target_triple:
                hit_round = rnd
                break

            below = s2s_ladder_below(best_tr[0], m_min=1)
            desired_tm = below[0] if below else max(1, best_tr[0] - 1)

            if desired_tm < cur_tm:
                cur_tm = desired_tm
                # Immediately use crack(cur_tm) until M <= 1.25*N, then sustained midstep squeeze!
                if best_tr[0] <= int(round(1.25 * n)):
                    if n <= 9:
                        _enter_crack(cur_tm, rnd)
                    else:
                        _enter_midstep(best_tr[0], rnd, seed_quarter=True)
                else:
                    _enter_crack(cur_tm, rnd)
            elif mode == "midstep":
                # Stay in midstep continuously without resetting, only short E-polish once C <= 2!
                if best_tr[1] <= 2 and (rnd - last_mc_improve_rnd) >= 120 and polished_at_mc != (best_tr[0], best_tr[1]):
                    _enter_polish(best_tr[0], rnd)
            elif mode == "polish":
                if (rnd - mode_start_rnd) >= 150:
                    _enter_midstep(best_tr[0], rnd, seed_quarter=False)

            # Diversity-preserving evolutionary ladder selection (every 40 rounds):
            # Keep 65% untouched, clone top-8 into 15%, inject distinct elites into 10%, fresh random 10%!
            if rnd % 40 == 0 and best_pot_seqs:
                lad_min = np.array(
                    [int(np.min(pots[lad * ladder : (lad + 1) * ladder])) for lad in range(n_ladders)]
                )
                order = np.argsort(lad_min)
                n_keep = int(0.65 * n_ladders)
                n_clone = int(0.15 * n_ladders)
                n_elite = int(0.10 * n_ladders)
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

    elapsed = time.perf_counter() - t0
    big = score_codebook_bigint(best_cb, expected_k=k, expected_n=n, require_row0_zero=True)
    assert big.triple == best_tr
    peak_m_matched = best_tr[0] <= target_triple[0]
    passed = best_tr <= target_triple
    print(
        f"[CAL N={n}] DONE: achieved={best_tr} target={target_triple} peak_m_matched={peak_m_matched} "
        f"passed={passed} round={hit_round} elapsed={elapsed:.2f}s",
        flush=True,
    )
    return {
        "N": n,
        "K": k,
        "blind_random_seeds_only": True,
        "n_replicas": n_rep,
        "steps_per_round": steps_per_round,
        "rounds_executed": hit_round if hit_round is not None else max_rounds,
        "elapsed_sec": round(elapsed, 3),
        "target_triple": list(target_triple),
        "achieved_triple": list(best_tr),
        "parseval_gap": big.energy_gap,
        "peak_m_matched": peak_m_matched,
        "passed": passed,
        "sequences": list(best_cb),
    }


def main() -> int:
    out_dir = ROOT / "artifacts" / "frontier"
    out_dir.mkdir(parents=True, exist_ok=True)

    with CudaP70Engine() as engine:
        print(f"Compiled sm_89 cubin on {engine.device_name}", flush=True)
        oracle_rep = run_10k_oracle(engine)
        (out_dir / "cuda_oracle_10k.json").write_text(
            json.dumps(oracle_rep, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        if not oracle_rep["passed"]:
            print("CRITICAL: CUDA-vs-BigInt exactness oracle FAILED!", flush=True)
            return 1

        cal_n9 = run_blind_calibration(
            engine, n=9, target_triple=(10, 2, 846), n_rep=1024, max_rounds=400, steps_per_round=16000
        )
        cal_n13 = run_blind_calibration(
            engine, n=13, target_triple=(16, 1, 1734), n_rep=1024, max_rounds=3600, steps_per_round=16000
        )
        cal_rep = {
            "schema": "p70-blind-calibration-v1",
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
            "device_name": engine.device_name,
            "peak_m_matched_both": bool(cal_n9["peak_m_matched"] and cal_n13["peak_m_matched"]),
            "passed": bool(cal_n9["passed"] and cal_n13["passed"]),
            "controls": {"p70-n9-v1": cal_n9, "p70-n13-v1": cal_n13},
        }
        (out_dir / "calibration_n9_n13.json").write_text(
            json.dumps(cal_rep, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        if not cal_rep["passed"]:
            print("CRITICAL: Blind calibration FAILED!", flush=True)
            return 2

    print("ALL PHASE 1 ORACLE & BLIND CALIBRATION GATES PASSED!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
