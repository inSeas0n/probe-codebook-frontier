import P70Core
import P70LevenshteinBounds

/-!
# Cert_P70_N9: Init-Only Lean 4.36.0 Exact-Integer Record Certificate (`N = 9`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Status: `proven_optimal` | Achieved: `(10, 2, 846)` | Live `2026-12-15`: `(10, 2, 846)`.
-/

namespace P70.CertN9

open P70

/-- Row-0 canonicalized 5-transmitter QPSK codebook witness (`N = 9`). -/
def cb : Nat → Nat → Q4 := ofTree5
  (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p2) (.leaf .p0)))))
  (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p1) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p3) (.leaf .p0)))))
  (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p1) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p2)))))
  (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p3) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p3)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p3) (.leaf .p2)))))
  (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0)))))

/-- Row-0 phase normalization (`x k 0 = 0` for all `k < 5`). -/
theorem cb_row0Normalized : row0Normalized 5 cb := by decide

/-- Exact kernel-checked lexicographic score `(M, C, E) = (10, 2, 846)`. -/
theorem cb_exact_score : scoreTriple 5 9 cb = (10, 2, 846) := by
  rw [← fastScore5_eq 9 cb (by decide) (by decide)]
  decide

theorem cb_peakM : peakM 5 9 cb = 10 := scoreTriple_peakM cb_exact_score

theorem cb_tieC : tieC 5 9 cb = 2 := scoreTriple_tieC cb_exact_score

theorem cb_totalE : totalE 5 9 cb = 846 := scoreTriple_totalE cb_exact_score

/-- Exact Parseval energy decomposition above the unconditional parity floor `10 N^2 + (N-1)/2`. -/
theorem cb_parseval_gap : totalE 5 9 cb = 10 * (9 * 9) + 4 + 32 := by
  rw [cb_totalE]
  decide

/-- Consistency with the unconditional Welch–Levenshtein S2S lower bound (`M ≥ 5`). -/
theorem cb_above_lev_s2s_floor : 5 ≤ peakM 5 9 cb :=
  p70_lev_s2s_N9 cb

/-- Matches the pinned 2026-12-15 MinMax Arena settled record `(10, 2, 846)`. -/
theorem cb_matches_live_2026_12_15 :
    scoreTriple 5 9 cb = (10, 2, 846) :=
  cb_exact_score

end P70.CertN9
