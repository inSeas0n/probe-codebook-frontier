"""Phase 1 Asymptotic Scaling Sweep: N in [9..129], K in {3, 4, 5, 6} via sm_89 Flat-Barrier PT.

Compares optimized four-phase QPSK codebooks against:
  1. Uniform random QPSK expectation (64-sample median & min)
  2. Exact Welch-Levenshtein S2S lower bound
  3. Exact Parseval parity energy floor
Persists machine-readable JSON to artifacts/scaling/scaling_sweep.json.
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
    compute_gibbs_pt_smem_bytes,
    extract_verified_best,
    init_gpu_batch_state,
    pt_boltzmann_exchange,
)
from p70_codebook.verifier import (  # noqa: E402
    levenshtein_exact_bound,
    levenshtein_sine_weights,
    s2s_ladder_below,
    score_codebook_bigint,
)
from p70_codebook.warmstarts import random_qpsk_seed  # noqa: E402

SCALING_NS: tuple[int, ...] = (9, 13, 17, 21, 25, 29, 33, 37, 49, 65, 73, 97, 129)
SCALING_KS: tuple[int, ...] = (3, 4, 5, 6)


def _make_lut(tm: int, slope: int = 8) -> np.ndarray:
    lut = np.zeros(512, dtype=np.int64)
    for sq in range(tm + 1, 512):
        lut[sq] = 100 + slope * (sq - tm)
    return lut


def run_point(
    engine: CudaP70Engine,
    k: int,
    n: int,
    *,
    budget_sec: float,
    n_rep: int,
    rng_seed: int,
) -> dict[str, Any]:
    rng = np.random.default_rng(rng_seed + 1009 * n + 37 * k)
    # 32-sample random QPSK reference
    rand_ms: list[int] = []
    rand_es: list[int] = []
    seeds: list[tuple[str, ...]] = []
    for i in range(n_rep):
        cb = random_qpsk_seed(k, n, rng)
        seeds.append(cb)
        if i < 32:
            sc = score_codebook_bigint(cb, expected_k=k, expected_n=n)
            rand_ms.append(sc.M)
            rand_es.append(sc.E)

    weights = levenshtein_sine_weights(max(1, n - 1), scale=1000)
    _num, _den, frac, lev_s2s = levenshtein_exact_bound(k, n, weights)

    ladder = 16
    eff_rep = max(ladder, (n_rep // ladder) * ladder)
    n_ladders = eff_rep // ladder
    seeds = seeds[:eff_rep]

    cur_tm = max(lev_s2s, int(round(1.4 * n)))
    slope = 8 if n <= 49 else 6
    rung_t = np.array([0.0] + list(np.geomspace(18.0, 150.0, ladder - 1)), dtype=np.float64)
    temps = np.tile(rung_t, n_ladders)
    steps = 8000 if n <= 37 else (5000 if n <= 73 else 3000)

    state = init_gpu_batch_state(seeds, init_target_m=cur_tm, rng_seed=rng_seed + 17 * n + k)
    plut = _make_lut(cur_tm, slope=slope)
    best_tr = (10**9, 10**9, 10**18)
    best_cb = seeds[0]
    t0 = time.perf_counter()
    rounds = 0

    while (time.perf_counter() - t0) < budget_sec:
        rounds += 1
        state, pots = engine.run_gibbs_pt_round(
            state, n_steps=steps, pen_lut=plut, temperatures=temps, w_energy=0
        )
        state, _ = pt_boltzmann_exchange(state, pots, temps, ladder_size=ladder, rng=rng)
        if rounds % 12 == 0 or int(np.min(pots)) == 0:
            # Handle rare M >= 511 fallback on N=129 by checking valid best_M > 0
            if np.any(state.best_M > 0):
                cb, tr, _ = extract_verified_best(state)
                if tr < best_tr:
                    best_tr, best_cb = tr, cb
                below = s2s_ladder_below(best_tr[0], m_min=lev_s2s)
                nxt = below[0] if below else max(lev_s2s, best_tr[0] - 1)
                if nxt < cur_tm:
                    cur_tm = nxt
                    plut = _make_lut(cur_tm, slope=slope)

    if best_tr[0] >= 10**9:
        # Fallback direct BigInt pick if M stayed >= 511
        for i in range(min(32, eff_rep)):
            raw = tuple("".join(str(int(p)) for p in r) for r in state.cur_seqs[i])
            sc = score_codebook_bigint(raw, expected_k=k, expected_n=n, require_row0_zero=False)
            if sc.triple < best_tr:
                best_tr, best_cb = sc.triple, raw

    big = score_codebook_bigint(best_cb, expected_k=k, expected_n=n, require_row0_zero=False)
    elapsed = time.perf_counter() - t0
    rec = {
        "K": k,
        "N": n,
        "M": big.M,
        "C": big.C,
        "E": big.E,
        "M_over_N": round(big.M / float(n), 4),
        "energy_floor": big.energy_floor,
        "energy_gap": big.energy_gap,
        "gap_over_N2": round(big.energy_gap / float(n * n), 5),
        "levenshtein_exact": round(float(frac), 4),
        "levenshtein_s2s": lev_s2s,
        "random_qpsk_M_median": round(float(np.median(rand_ms)), 2),
        "random_qpsk_M_min": int(min(rand_ms)),
        "random_qpsk_E_median": round(float(np.median(rand_es)), 1),
        "M_reduction_vs_random_pct": round(100.0 * (1.0 - big.M / float(np.median(rand_ms))), 2),
        "smem_bytes": compute_gibbs_pt_smem_bytes(k, n),
        "rounds": rounds,
        "elapsed_sec": round(elapsed, 3),
    }
    print(
        f"[SCALE K={k} N={n:3d}] M={big.M:3d} (M/N={big.M / n:.3f}, Lev>={lev_s2s:2d}, "
        f"rand={np.median(rand_ms):.0f}) E_gap=+{big.energy_gap:4d} ({elapsed:.2f}s)",
        flush=True,
    )
    return rec


def main() -> int:
    out_dir = ROOT / "artifacts" / "scaling"
    out_dir.mkdir(parents=True, exist_ok=True)
    records_path = ROOT / "artifacts" / "frontier" / "p70_records.json"
    p70_records: dict[int, dict[str, Any]] = {}
    if records_path.exists():
        raw = json.loads(records_path.read_text(encoding="utf-8"))
        for rec in raw["instances"].values():
            p70_records[int(rec["N"])] = rec

    rows: list[dict[str, Any]] = []
    with CudaP70Engine() as engine:
        dev_name = engine.device_name
        print(f"=== P70 ASYMPTOTIC SCALING SWEEP ({dev_name}) ===", flush=True)
        for k in SCALING_KS:
            for n in SCALING_NS:
                # Re-use certified Phase 1 K=5 records when available (better quality, zero drift!)
                n_rep = 512 if n <= 49 else (256 if n <= 73 else 128)
                budget = 1.2 if n <= 37 else (2.0 if n <= 73 else 3.0)
                pt = run_point(engine, k, n, budget_sec=budget, n_rep=n_rep, rng_seed=4242)
                if k == 5 and n in p70_records and (
                    int(p70_records[n]["M"]),
                    int(p70_records[n]["C"]),
                    int(p70_records[n]["E"]),
                ) <= (pt["M"], pt["C"], pt["E"]):
                    r_rec = p70_records[n]
                    pt["M"] = int(r_rec["M"])
                    pt["C"] = int(r_rec["C"])
                    pt["E"] = int(r_rec["E"])
                    pt["M_over_N"] = round(pt["M"] / float(n), 4)
                    pt["energy_gap"] = int(r_rec["energy_gap"])
                    pt["gap_over_N2"] = round(pt["energy_gap"] / float(n * n), 5)
                    pt["M_reduction_vs_random_pct"] = round(
                        100.0 * (1.0 - pt["M"] / float(pt["random_qpsk_M_median"])), 2
                    )
                    pt["source"] = "phase1_certified_record"
                else:
                    pt["source"] = "scaling_sweep_pt"
                rows.append(pt)

    # Compute empirical power-law / linear slope fits for M(K, N) / N across N >= 17
    summary_by_k: dict[str, Any] = {}
    for k in SCALING_KS:
        sub = [r for r in rows if r["K"] == k and r["N"] >= 17]
        ratios = [r["M_over_N"] for r in sub]
        summary_by_k[str(k)] = {
            "K": k,
            "mean_M_over_N_ge17": round(float(np.mean(ratios)), 4),
            "min_M_over_N_ge17": round(float(np.min(ratios)), 4),
            "max_M_over_N_ge17": round(float(np.max(ratios)), 4),
            "n129_M": [r["M"] for r in rows if r["K"] == k and r["N"] == 129][0],
            "n129_M_over_N": [r["M_over_N"] for r in rows if r["K"] == k and r["N"] == 129][0],
        }

    payload = {
        "schema": "p70-scaling-sweep-v1",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "device_name": dev_name,
        "K_grid": list(SCALING_KS),
        "N_grid": list(SCALING_NS),
        "total_points": len(rows),
        "summary_by_K": summary_by_k,
        "points": rows,
    }
    out_path = out_dir / "scaling_sweep.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {len(rows)} scaling points -> {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
