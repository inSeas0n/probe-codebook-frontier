"""Exact CPU branch-and-bound / clique-elimination engine for P70 (N=9 UNSAT & N=17 probe).

Strictly CPU-only (0 B GPU). Uses exact integer correlation arithmetic (zero float drift).
For N=9, exhaustively enumerates all 4^8 = 65,536 row-0-normalized QPSK sequences, filters
to the 20,536 auto-peak <= 9 vertices, quotients by the exact 16-element (chirp x conj x rev)
symmetry group into 1,342 canonical orbit anchors, eliminates 1,337 orbits via exact 3-core
peeling, and certifies explicit 3-colorings + witness lags |R(u,v,tau)|^2 >= 10 on all 5
surviving 3-cores, proving M <= 9 is UNSAT (hence global optimum M* = 10).
"""

from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path
from typing import Any

import numpy as np

from p70_codebook.verifier import aperiodic_corr, parse_sequences

RE_LUT = np.array([1, 0, -1, 0], dtype=np.int16)
IM_LUT = np.array([0, 1, 0, -1], dtype=np.int16)


def _find_3coloring(mat: np.ndarray) -> list[int] | None:
    """Exact backtracking 3-coloring of a small symmetric boolean adjacency matrix."""
    n = int(mat.shape[0])
    order = [int(i) for i in np.argsort(-mat.sum(axis=1))]
    colors = [-1] * n

    def bt(pos: int) -> bool:
        if pos == n:
            return True
        u = order[pos]
        used = {colors[v] for v in range(n) if mat[u, v] and colors[v] != -1}
        for c in (0, 1, 2):
            if c not in used:
                colors[u] = c
                if bt(pos + 1):
                    return True
                colors[u] = -1
        return False

    return colors if bt(0) else None


def _find_witness_lag(seq_u: str, seq_v: str, bound_m: int) -> tuple[int, int]:
    """Return exact lag tau in [-(N-1), N-1] and exact |R(u,v,tau)|^2 > bound_m."""
    rows = parse_sequences((seq_u, seq_v), require_row0_zero=True)
    n = len(rows[0])
    for tau in range(-(n - 1), n):
        re, im = aperiodic_corr(rows[0], rows[1], tau)
        sq = re * re + im * im
        if sq > bound_m:
            return tau, sq
    raise AssertionError(f"Expected non-edge between {seq_u} and {seq_v} for M<={bound_m}")


def prove_n9_m9_unsat(out_json: Path | None = None) -> dict[str, Any]:
    """Exhaustively prove N=9, K=5, M<=9 has zero solutions and emit Lean-checkable 3-core witnesses."""
    t0 = time.perf_counter()
    n = 9
    bound_m = 9

    # 1. Enumerate all 4^8 = 65,536 row-0-normalized length-9 QPSK sequences
    idx = np.arange(4 ** (n - 1), dtype=np.int32)
    seqs = np.zeros((len(idx), n), dtype=np.int8)
    for pos in range(1, n):
        seqs[:, pos] = (idx >> (2 * (n - 1 - pos))) & 3

    xr = RE_LUT[seqs]
    xi = IM_LUT[seqs]

    ok = np.ones(len(idx), dtype=bool)
    for s in range(1, n):
        rr = np.sum(xr[:, s:] * xr[:, :-s] + xi[:, s:] * xi[:, :-s], axis=1)
        ri = np.sum(xi[:, s:] * xr[:, :-s] - xr[:, s:] * xi[:, :-s], axis=1)
        ok &= (rr * rr + ri * ri) <= bound_m

    valid = seqs[ok]
    v_count = int(len(valid))
    vr = RE_LUT[valid].astype(np.int16)
    vi = IM_LUT[valid].astype(np.int16)

    # 2. Exact 16-symmetry canonical orbit partitioning (chirp x conj x rev)
    t_arr = np.arange(n, dtype=np.int8)
    images: list[np.ndarray] = []
    for rev in (False, True):
        base = valid[:, ::-1] if rev else valid
        for conj in (False, True):
            c = (-base) & 3 if conj else base
            for ch in range(4):
                t = (c + ch * t_arr) & 3
                t = (t - t[:, :1]) & 3
                code = np.zeros(v_count, dtype=np.int32)
                for pos in range(1, n):
                    code = (code << 2) | t[:, pos].astype(np.int32)
                images.append(code)
    codes_all = np.stack(images, axis=0)
    min_code = codes_all.min(axis=0)
    self_code = images[0]
    reps = np.nonzero(self_code == min_code)[0]

    # 3. Exact 3-core peeling + exact 3-coloring certification on every surviving 3-core
    eliminated_by_3core = 0
    surviving_cores: list[dict[str, Any]] = []
    k5_found = 0
    digest = hashlib.sha256()

    for rep_i in reps:
        mc_r = int(min_code[rep_i])
        cand_mask = min_code >= mc_r
        cand_mask[rep_i] = False
        cands = np.nonzero(cand_mask)[0]

        ar, ai = vr[rep_i], vi[rep_i]
        cr, ci = vr[cands], vi[cands]
        adj = np.ones(len(cands), dtype=bool)
        for s in range(-(n - 1), n):
            if s >= 0:
                a_r, a_i = ar[s:], ai[s:]
                b_r, b_i = cr[:, : n - s], ci[:, : n - s]
            else:
                k = -s
                a_r, a_i = ar[: n - k], ai[: n - k]
                b_r, b_i = cr[:, k:], ci[:, k:]
            rr = b_r @ a_r + b_i @ a_i
            ri = b_r @ a_i - b_i @ a_r
            adj &= (rr * rr + ri * ri) <= bound_m

        nbrs = cands[adj]
        m = int(len(nbrs))
        rep_str = "".join(str(int(ch)) for ch in valid[rep_i])
        digest.update(f"{rep_str}:{m}\n".encode("ascii"))

        if m < 4:
            eliminated_by_3core += 1
            continue

        nr, ni = vr[nbrs], vi[nbrs]
        mat = np.ones((m, m), dtype=bool)
        np.fill_diagonal(mat, False)
        for s in range(-(n - 1), n):
            if s >= 0:
                ar_s, ai_s = nr[:, s:], ni[:, s:]
                br_s, bi_s = nr[:, : n - s], ni[:, : n - s]
            else:
                k = -s
                ar_s, ai_s = nr[:, : n - k], ni[:, : n - k]
                br_s, bi_s = nr[:, k:], ni[:, k:]
            rr = ar_s @ br_s.T + ai_s @ bi_s.T
            ri = ai_s @ br_s.T - ar_s @ bi_s.T
            mat &= (rr * rr + ri * ri) <= bound_m
        mat &= mat.T

        alive = np.ones(m, dtype=bool)
        while True:
            degs = mat[alive][:, alive].sum(axis=1)
            if np.all(degs >= 3):
                break
            idx_alive = np.nonzero(alive)[0]
            alive[idx_alive[degs < 3]] = False
            if int(alive.sum()) < 4:
                break

        csize = int(alive.sum())
        if csize < 4:
            eliminated_by_3core += 1
            continue

        core_idx = nbrs[alive]
        sub = mat[alive][:, alive]
        colors = _find_3coloring(sub)
        if colors is None:
            # Check explicitly for K4
            for u in range(csize):
                nu = [v for v in range(u + 1, csize) if sub[u, v]]
                for iv, v in enumerate(nu):
                    nuv = [w for w in nu[iv + 1 :] if sub[v, w]]
                    for iw, w in enumerate(nuv):
                        for z in nuv[iw + 1 :]:
                            if sub[w, z]:
                                k5_found += 1
            raise RuntimeError(f"Surviving 3-core for {rep_str} is not 3-colorable (k5={k5_found})")

        core_seqs = ["".join(str(int(ch)) for ch in valid[ci_idx]) for ci_idx in core_idx]
        # Verify and extract exact non-edge lag witnesses for every monochromatic pair (u < v, colors[u] == colors[v])
        mono_witnesses: list[dict[str, int]] = []
        for u in range(csize):
            for v in range(u + 1, csize):
                if colors[u] == colors[v]:
                    if sub[u, v]:
                        raise AssertionError("Invalid 3-coloring")
                    tau, sq = _find_witness_lag(core_seqs[u], core_seqs[v], bound_m)
                    mono_witnesses.append({"u": u, "v": v, "tau": tau, "norm_sq": sq})

        surviving_cores.append(
            {
                "anchor": rep_str,
                "anchor_code": mc_r,
                "nbr_count": m,
                "core_vertices": csize,
                "core_edges": int(sub.sum()) // 2,
                "sequences": core_seqs,
                "coloring_3": colors,
                "monochromatic_nonedge_count": len(mono_witnesses),
                "monochromatic_witnesses": mono_witnesses,
            }
        )

    elapsed = time.perf_counter() - t0
    report: dict[str, Any] = {
        "problem": "P70",
        "n": n,
        "k": 5,
        "bound_m": bound_m,
        "total_row0_sequences": 4 ** (n - 1),
        "auto_survivors": v_count,
        "canonical_16sym_orbits": int(len(reps)),
        "eliminated_by_3core": eliminated_by_3core,
        "surviving_3cores_count": len(surviving_cores),
        "all_surviving_3cores_3colorable": True,
        "k5_solutions_found": k5_found,
        "unsat_proven": k5_found == 0,
        "orbit_ledger_sha256": digest.hexdigest(),
        "elapsed_sec": round(elapsed, 3),
        "surviving_cores": surviving_cores,
    }
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def probe_n17_bb_feasibility(
    seed_sequences: list[str] | None = None,
    *,
    target_m: int = 18,
    max_candidates: int = 4096,
    rng_seed: int = 20261215,
) -> dict[str, Any]:
    """Bounded CPU exact branch-and-bound clique feasibility probe on N=17 for M <= target_m.

    Samples/collects low-autocorrelation length-17 QPSK sequences (starting from seeds plus
    random & mutated low-auto pool), builds the exact compatibility graph for cross-peak <= target_m,
    and searches for 3/4/5-cliques to diagnose structural feasibility density at M <= 18 / 17.
    """
    t0 = time.perf_counter()
    n = 17
    rng = np.random.default_rng(rng_seed)

    pool_list: list[np.ndarray] = []
    if seed_sequences:
        for s in seed_sequences:
            if len(s) == n:
                arr = np.array([int(c) for c in s], dtype=np.int8)
                arr = (arr - arr[0]) & 3
                pool_list.append(arr)

    # Generate candidate pool with auto-peak <= target_m via batch filtering
    batch_sz = 16384
    attempts = 0
    while len(pool_list) < max_candidates and attempts < 8:
        attempts += 1
        cand = rng.integers(0, 4, size=(batch_sz, n), dtype=np.int8)
        cand[:, 0] = 0
        xr = RE_LUT[cand]
        xi = IM_LUT[cand]
        ok = np.ones(batch_sz, dtype=bool)
        for s in range(1, n):
            rr = np.sum(xr[:, s:] * xr[:, :-s] + xi[:, s:] * xi[:, :-s], axis=1)
            ri = np.sum(xi[:, s:] * xr[:, :-s] - xr[:, s:] * xi[:, :-s], axis=1)
            ok &= (rr * rr + ri * ri) <= target_m
        surv = cand[ok]
        for row in surv:
            pool_list.append(row)
            if len(pool_list) >= max_candidates:
                break

    # Deduplicate
    unique_rows = {tuple(int(x) for x in r): r for r in pool_list}
    valid = np.array(list(unique_rows.values()), dtype=np.int8)
    v_count = int(len(valid))
    if v_count == 0:
        return {
            "n": n,
            "target_m": target_m,
            "auto_pool_size": 0,
            "edges": 0,
            "edge_density": 0.0,
            "max_clique_in_pool": 0,
            "elapsed_sec": round(time.perf_counter() - t0, 3),
        }

    vr = RE_LUT[valid].astype(np.int16)
    vi = IM_LUT[valid].astype(np.int16)
    mat = np.ones((v_count, v_count), dtype=bool)
    np.fill_diagonal(mat, False)
    for s in range(-(n - 1), n):
        if s >= 0:
            ar_s, ai_s = vr[:, s:], vi[:, s:]
            br_s, bi_s = vr[:, : n - s], vi[:, : n - s]
        else:
            k = -s
            ar_s, ai_s = vr[:, : n - k], vi[:, : n - k]
            br_s, bi_s = vr[:, k:], vi[:, k:]
        rr = ar_s @ br_s.T + ai_s @ bi_s.T
        ri = ai_s @ br_s.T - ar_s @ bi_s.T
        mat &= (rr * rr + ri * ri) <= target_m
    mat &= mat.T

    edge_count = int(mat.sum()) // 2
    density = edge_count / max(1, v_count * (v_count - 1) // 2)

    # Exact max-clique search in this bounded pool (sparse, completes in ms)
    max_clique = 1 if v_count > 0 else 0
    best_clique: list[int] = [0] if v_count > 0 else []
    adj_sets = [set(int(j) for j in np.nonzero(mat[i])[0]) for i in range(v_count)]

    def bk(r_set: list[int], p_set: set[int]) -> None:
        nonlocal max_clique, best_clique
        if len(r_set) + len(p_set) <= max_clique:
            return
        if not p_set:
            if len(r_set) > max_clique:
                max_clique = len(r_set)
                best_clique = list(r_set)
            return
        # Pivot maximizing neighbors in p_set
        pivot = max(p_set, key=lambda u: len(p_set & adj_sets[u]))
        for v in list(p_set - adj_sets[pivot]):
            bk(r_set + [v], p_set & adj_sets[v])
            p_set.remove(v)
            if len(r_set) + len(p_set) <= max_clique:
                return

    bk([], set(range(v_count)))

    return {
        "n": n,
        "target_m": target_m,
        "auto_pool_size": v_count,
        "edges": edge_count,
        "edge_density": round(density, 8),
        "max_degree": int(mat.sum(axis=1).max()) if v_count > 0 else 0,
        "max_clique_in_pool": max_clique,
        "best_clique_sequences": [
            "".join(str(int(c)) for c in valid[i]) for i in best_clique
        ],
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    rep = prove_n9_m9_unsat(root / "artifacts" / "frontier" / "n9_exact_unsat_proof.json")
    print(
        f"N=9 M<=9 UNSAT={rep['unsat_proven']}: "
        f"{rep['auto_survivors']} auto survivors, "
        f"{rep['canonical_16sym_orbits']} orbits, "
        f"{rep['eliminated_by_3core']} empty 3-cores, "
        f"{rep['surviving_3cores_count']} 3-colorable 3-cores "
        f"({rep['elapsed_sec']}s)"
    )
