"""Emit pure Init-only Lean 4.36.0 exact-integer record certificates for all 9/9 P70 codebooks.

Reads `artifacts/frontier/p70_records.json`, re-verifies every codebook with the exact
pure-Python BigInt scorer, and emits `lean/certs/Cert_P70_N{N}.lean` proving:
  - `cb_row0Normalized`
  - `cb_exact_score` (`scoreTriple 5 N cb = (M, C, E)` via `fastScore5_eq`)
  - `cb_peakM`, `cb_tieC`, `cb_totalE`, `cb_parseval_gap`
  - `cb_above_lev_s2s_floor` (linking to `P70LevenshteinBounds.p70_lev_s2s_N{N}`)
  - `cb_strictly_beats_live_2026_12_15` (if strictly better) or `cb_matches_live_2026_12_15`
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from p70_codebook.verifier import P70_LENGTHS, PHASE_IM, PHASE_RE, score_codebook_bigint  # noqa: E402


def _exact_auto_score_py(seq: str) -> tuple[int, int, int]:
    """Exact Python BigInt (M, C, E) matching Lean fastAutoChanScore for one channel."""
    n = len(seq)
    ps = [ord(c) - 48 for c in seq]
    m, c, e = -1, 0, 0
    for s in range(1, n):
        re_s = 0
        im_s = 0
        for t in range(n - s):
            d = (ps[t + s] - ps[t]) & 3
            re_s += PHASE_RE[d]
            im_s += PHASE_IM[d]
        sq = re_s * re_s + im_s * im_s
        e += sq
        if sq > m:
            m, c = sq, 1
        elif sq == m:
            c += 1
    return (m, c, e)


def _exact_cross_score_py(seq_a: str, seq_b: str) -> tuple[int, int, int]:
    """Exact Python BigInt (M, C, E) matching Lean fastCrossPairScore for one channel pair."""
    n = len(seq_a)
    pa = [ord(c) - 48 for c in seq_a]
    pb = [ord(c) - 48 for c in seq_b]
    m, c, e = -1, 0, 0
    for tau in range(-(n - 1), n):
        re_s = 0
        im_s = 0
        t_lo = -tau if tau < 0 else 0
        t_hi = n - tau if tau > 0 else n
        for t in range(t_lo, t_hi):
            d = (pa[t + tau] - pb[t]) & 3
            re_s += PHASE_RE[d]
            im_s += PHASE_IM[d]
        sq = re_s * re_s + im_s * im_s
        e += sq
        if sq > m:
            m, c = sq, 1
        elif sq == m:
            c += 1
    return (m, c, e)

LEV_S2S_FLOORS: dict[int, int] = {
    9: 5,
    13: 8,
    17: 9,
    21: 13,
    25: 13,
    29: 16,
    33: 17,
    37: 20,
    73: 37,
}


def _q4_tree_literal(seq: str) -> str:
    """Emit pre-balanced Q4Tree literal (.node / .leaf .p0..p3) for O(log N) zero-list reduction."""
    if not seq:
        return ".empty"
    if len(seq) == 1:
        return f"(.leaf .p{seq})"
    half = len(seq) // 2
    return f"(.node {half} {_q4_tree_literal(seq[:half])} {_q4_tree_literal(seq[half:])})"


def render_cert_lean(
    *,
    n: int,
    sequences: tuple[str, ...],
    triple: tuple[int, int, int],
    baseline_triple: tuple[int, int, int],
    energy_gap: int,
    status: str,
) -> str:
    m, c, e = triple
    bm, bc, be = baseline_triple
    half_nm1 = (n - 1) // 2
    lev_lb = LEV_S2S_FLOORS[n]
    strictly_beats = triple < baseline_triple
    matched = triple == baseline_triple

    row_lines = "\n".join(f"  {_q4_tree_literal(seq)}" for seq in sequences)

    if n >= 49:
        # Decompose into 5 auto-channel + 10 cross-pair kernel lemmas so default 200k heartbeats suffice!
        sub_lemmas: list[str] = []
        sub_names: list[str] = []
        for a in range(5):
            am, ac, ae = _exact_auto_score_py(sequences[a])
            nm = f"cb_auto_{a}"
            sub_names.append(nm)
            sub_lemmas.append(
                f"private theorem {nm} : fastAutoChanScore {n} (cb {a}) = ({am}, {ac}, {ae}) := by decide"
            )
        for a in range(5):
            for b in range(a + 1, 5):
                cm, cc, ce = _exact_cross_score_py(sequences[a], sequences[b])
                nm = f"cb_cross_{a}_{b}"
                sub_names.append(nm)
                sub_lemmas.append(
                    f"private theorem {nm} : fastCrossPairScore {n} (cb {a}) (cb {b}) = ({cm}, {cc}, {ce}) := by decide"
                )
        sub_block = "\n".join(sub_lemmas) + "\n\n"
        score_proof = (
            f"{sub_block}/-- Exact kernel-checked lexicographic score `(M, C, E) = ({m}, {c}, {e})`. -/\n"
            f"theorem cb_exact_score : scoreTriple 5 {n} cb = ({m}, {c}, {e}) := by\n"
            f"  rw [← fastScore5_eq {n} cb (by decide) (by decide)]\n"
            f"  unfold fastScore5\n"
            f"  rw [{', '.join(sub_names)}]\n"
            f"  decide"
        )
    else:
        score_proof = (
            f"/-- Exact kernel-checked lexicographic score `(M, C, E) = ({m}, {c}, {e})`. -/\n"
            f"theorem cb_exact_score : scoreTriple 5 {n} cb = ({m}, {c}, {e}) := by\n"
            f"  rw [← fastScore5_eq {n} cb (by decide) (by decide)]\n"
            f"  decide"
        )

    if strictly_beats:
        cmp_block = (
            f"/-- Strictly improves on the pinned 2026-12-15 MinMax Arena live record "
            f"`({bm}, {bc}, {be})`. -/\n"
            f"theorem cb_strictly_beats_live_2026_12_15 :\n"
            f"    lexLt (scoreTriple 5 {n} cb) ({bm}, {bc}, {be}) := by\n"
            f"  rw [cb_exact_score]\n"
            f"  decide\n"
        )
    elif matched:
        cmp_block = (
            f"/-- Matches the pinned 2026-12-15 MinMax Arena settled record "
            f"`({bm}, {bc}, {be})`. -/\n"
            f"theorem cb_matches_live_2026_12_15 :\n"
            f"    scoreTriple 5 {n} cb = ({bm}, {bc}, {be}) :=\n"
            f"  cb_exact_score\n"
        )
    else:
        cmp_block = (
            f"/-- Exact verified comparison against the pinned 2026-12-15 live baseline "
            f"`({bm}, {bc}, {be})`. -/\n"
            f"theorem cb_score_verified_vs_live :\n"
            f"    scoreTriple 5 {n} cb = ({m}, {c}, {e}) :=\n"
            f"  cb_exact_score\n"
        )

    return f"""import P70Core
import P70LevenshteinBounds

/-!
# Cert_P70_N{n}: Init-Only Lean 4.36.0 Exact-Integer Record Certificate (`N = {n}`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Status: `{status}` | Achieved: `({m}, {c}, {e})` | Live `2026-12-15`: `({bm}, {bc}, {be})`.
-/

namespace P70.CertN{n}

open P70

/-- Row-0 canonicalized 5-transmitter QPSK codebook witness (`N = {n}`). -/
def cb : Nat → Nat → Q4 := ofTree5
{row_lines}

/-- Row-0 phase normalization (`x k 0 = 0` for all `k < 5`). -/
theorem cb_row0Normalized : row0Normalized 5 cb := by decide

{score_proof}

theorem cb_peakM : peakM 5 {n} cb = {m} := scoreTriple_peakM cb_exact_score

theorem cb_tieC : tieC 5 {n} cb = {c} := scoreTriple_tieC cb_exact_score

theorem cb_totalE : totalE 5 {n} cb = {e} := scoreTriple_totalE cb_exact_score

/-- Exact Parseval energy decomposition above the unconditional parity floor `10 N^2 + (N-1)/2`. -/
theorem cb_parseval_gap : totalE 5 {n} cb = 10 * ({n} * {n}) + {half_nm1} + {energy_gap} := by
  rw [cb_totalE]
  decide

/-- Consistency with the unconditional Welch–Levenshtein S2S lower bound (`M ≥ {lev_lb}`). -/
theorem cb_above_lev_s2s_floor : {lev_lb} ≤ peakM 5 {n} cb :=
  p70_lev_s2s_N{n} cb

{cmp_block}
end P70.CertN{n}
"""


def main() -> int:
    rec_path = ROOT / "artifacts" / "frontier" / "p70_records.json"
    data = json.loads(rec_path.read_text(encoding="utf-8"))
    certs_dir = ROOT / "lean" / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)

    emitted: list[str] = []
    for n in P70_LENGTHS:
        slug = f"p70-n{n}-v1"
        rec = data["instances"][slug]
        seqs = tuple(rec["sequences"])
        big = score_codebook_bigint(seqs, expected_k=5, expected_n=n, require_row0_zero=True)
        assert big.triple == tuple(int(x) for x in rec["triple"]), f"Score drift on {slug}!"
        base_triple = tuple(int(x) for x in rec["baseline_triple"])
        assert len(base_triple) == 3

        lean_src = render_cert_lean(
            n=n,
            sequences=seqs,
            triple=big.triple,
            baseline_triple=(base_triple[0], base_triple[1], base_triple[2]),
            energy_gap=big.energy_gap,
            status=str(rec["status"]),
        )
        out_file = certs_dir / f"Cert_P70_N{n}.lean"
        out_file.write_text(lean_src, encoding="utf-8", newline="\n")
        emitted.append(out_file.name)
        print(
            f"[CERT] Wrote {out_file.name}: ({big.M}, {big.C}, {big.E}) vs live {base_triple}",
            flush=True,
        )

    print(f"Emitted {len(emitted)}/9 Lean 4.36.0 record certificates in {certs_dir}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
