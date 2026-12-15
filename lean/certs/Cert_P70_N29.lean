import P70Core
import P70LevenshteinBounds

/-!
# Cert_P70_N29: Init-Only Lean 4.36.0 Exact-Integer Record Certificate (`N = 29`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Status: `improved` | Achieved: `(40, 5, 9070)` | Live `2026-12-15`: `(40, 8, 9010)`.
-/

namespace P70.CertN29

open P70

/-- Row-0 canonicalized 5-transmitter QPSK codebook witness (`N = 29`). -/
def cb : Nat → Nat → Q4 := ofTree5
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p1) (.leaf .p3)))) (.node 3 (.node 1 (.leaf .p1) (.node 1 (.leaf .p2) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p2) (.leaf .p1))))) (.node 7 (.node 3 (.node 1 (.leaf .p2) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p1) (.leaf .p1)))) (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p0)) (.node 1 (.leaf .p3) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p3)) (.node 1 (.leaf .p0) (.leaf .p2))))))
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p1)))) (.node 3 (.node 1 (.leaf .p3) (.node 1 (.leaf .p1) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p3))))) (.node 7 (.node 3 (.node 1 (.leaf .p3) (.node 1 (.leaf .p2) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p1)))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p3) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p2))))))
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p2) (.leaf .p1)))) (.node 3 (.node 1 (.leaf .p1) (.node 1 (.leaf .p2) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p1))))) (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p2) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p1)))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p3) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p0))))))
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p0)))) (.node 3 (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p2))))) (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p3) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p1) (.leaf .p3)))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p1) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p1) (.leaf .p1))))))
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p3) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p3)))) (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p3)) (.node 1 (.leaf .p1) (.leaf .p2))))) (.node 7 (.node 3 (.node 1 (.leaf .p3) (.node 1 (.leaf .p2) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p3)) (.node 1 (.leaf .p2) (.leaf .p3)))) (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p3)) (.node 1 (.leaf .p3) (.leaf .p2))))))

/-- Row-0 phase normalization (`x k 0 = 0` for all `k < 5`). -/
theorem cb_row0Normalized : row0Normalized 5 cb := by decide

/-- Exact kernel-checked lexicographic score `(M, C, E) = (40, 5, 9070)`. -/
theorem cb_exact_score : scoreTriple 5 29 cb = (40, 5, 9070) := by
  rw [← fastScore5_eq 29 cb (by decide) (by decide)]
  decide

theorem cb_peakM : peakM 5 29 cb = 40 := scoreTriple_peakM cb_exact_score

theorem cb_tieC : tieC 5 29 cb = 5 := scoreTriple_tieC cb_exact_score

theorem cb_totalE : totalE 5 29 cb = 9070 := scoreTriple_totalE cb_exact_score

/-- Exact Parseval energy decomposition above the unconditional parity floor `10 N^2 + (N-1)/2`. -/
theorem cb_parseval_gap : totalE 5 29 cb = 10 * (29 * 29) + 14 + 646 := by
  rw [cb_totalE]
  decide

/-- Consistency with the unconditional Welch–Levenshtein S2S lower bound (`M ≥ 16`). -/
theorem cb_above_lev_s2s_floor : 16 ≤ peakM 5 29 cb :=
  p70_lev_s2s_N29 cb

/-- Strictly improves on the pinned 2026-12-15 MinMax Arena live record `(40, 8, 9010)`. -/
theorem cb_strictly_beats_live_2026_12_15 :
    lexLt (scoreTriple 5 29 cb) (40, 8, 9010) := by
  rw [cb_exact_score]
  decide

end P70.CertN29
