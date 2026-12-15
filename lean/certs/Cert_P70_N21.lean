import P70Core
import P70LevenshteinBounds

/-!
# Cert_P70_N21: Init-Only Lean 4.36.0 Exact-Integer Record Certificate (`N = 21`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Status: `improved` | Achieved: `(26, 7, 4672)` | Live `2026-12-15`: `(26, 8, 4694)`.
-/

namespace P70.CertN21

open P70

/-- Row-0 canonicalized 5-transmitter QPSK codebook witness (`N = 21`). -/
def cb : Nat → Nat → Q4 := ofTree5
  (.node 10 (.node 5 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p2)))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p3) (.leaf .p3))))) (.node 5 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p2) (.leaf .p3)))) (.node 3 (.node 1 (.leaf .p2) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 1 (.leaf .p2) (.node 1 (.leaf .p0) (.leaf .p2))))))
  (.node 10 (.node 5 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p3) (.leaf .p2)))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p0) (.leaf .p3))))) (.node 5 (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p2)))) (.node 3 (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p0))) (.node 1 (.leaf .p3) (.node 1 (.leaf .p1) (.leaf .p2))))))
  (.node 10 (.node 5 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p1) (.leaf .p3)))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p1) (.leaf .p1))))) (.node 5 (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p3) (.leaf .p2)))) (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0))) (.node 1 (.leaf .p3) (.node 1 (.leaf .p3) (.leaf .p1))))))
  (.node 10 (.node 5 (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p1)))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p3) (.leaf .p3))))) (.node 5 (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0)))) (.node 3 (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 1 (.leaf .p2) (.node 1 (.leaf .p1) (.leaf .p1))))))
  (.node 10 (.node 5 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p1) (.leaf .p0)))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p2))))) (.node 5 (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p2) (.leaf .p2)))) (.node 3 (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p1))) (.node 1 (.leaf .p1) (.node 1 (.leaf .p3) (.leaf .p3))))))

/-- Row-0 phase normalization (`x k 0 = 0` for all `k < 5`). -/
theorem cb_row0Normalized : row0Normalized 5 cb := by decide

/-- Exact kernel-checked lexicographic score `(M, C, E) = (26, 7, 4672)`. -/
theorem cb_exact_score : scoreTriple 5 21 cb = (26, 7, 4672) := by
  rw [← fastScore5_eq 21 cb (by decide) (by decide)]
  decide

theorem cb_peakM : peakM 5 21 cb = 26 := scoreTriple_peakM cb_exact_score

theorem cb_tieC : tieC 5 21 cb = 7 := scoreTriple_tieC cb_exact_score

theorem cb_totalE : totalE 5 21 cb = 4672 := scoreTriple_totalE cb_exact_score

/-- Exact Parseval energy decomposition above the unconditional parity floor `10 N^2 + (N-1)/2`. -/
theorem cb_parseval_gap : totalE 5 21 cb = 10 * (21 * 21) + 10 + 252 := by
  rw [cb_totalE]
  decide

/-- Consistency with the unconditional Welch–Levenshtein S2S lower bound (`M ≥ 13`). -/
theorem cb_above_lev_s2s_floor : 13 ≤ peakM 5 21 cb :=
  p70_lev_s2s_N21 cb

/-- Strictly improves on the pinned 2026-12-15 MinMax Arena live record `(26, 8, 4694)`. -/
theorem cb_strictly_beats_live_2026_12_15 :
    lexLt (scoreTriple 5 21 cb) (26, 8, 4694) := by
  rw [cb_exact_score]
  decide

end P70.CertN21
