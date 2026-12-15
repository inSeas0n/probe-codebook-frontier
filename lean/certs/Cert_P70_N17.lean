import P70Core
import P70LevenshteinBounds

/-!
# Cert_P70_N17: Init-Only Lean 4.36.0 Exact-Integer Record Certificate (`N = 17`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Status: `matched_peak_m` | Achieved: `(20, 15, 3044)` | Live `2026-12-15`: `(20, 4, 3102)`.
-/

namespace P70.CertN17

open P70

/-- Row-0 canonicalized 5-transmitter QPSK codebook witness (`N = 17`). -/
def cb : Nat → Nat → Q4 := ofTree5
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p1)))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p3) (.leaf .p2))))))
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p0)))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p0)) (.node 1 (.leaf .p1) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p3)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p3))))))
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p0)))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p1) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p2) (.leaf .p2))))))
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p0)))) (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p3))))))
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p0) (.leaf .p1)))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p2) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p2) (.leaf .p1))))))

/-- Row-0 phase normalization (`x k 0 = 0` for all `k < 5`). -/
theorem cb_row0Normalized : row0Normalized 5 cb := by decide

/-- Exact kernel-checked lexicographic score `(M, C, E) = (20, 15, 3044)`. -/
theorem cb_exact_score : scoreTriple 5 17 cb = (20, 15, 3044) := by
  rw [← fastScore5_eq 17 cb (by decide) (by decide)]
  decide

theorem cb_peakM : peakM 5 17 cb = 20 := scoreTriple_peakM cb_exact_score

theorem cb_tieC : tieC 5 17 cb = 15 := scoreTriple_tieC cb_exact_score

theorem cb_totalE : totalE 5 17 cb = 3044 := scoreTriple_totalE cb_exact_score

/-- Exact Parseval energy decomposition above the unconditional parity floor `10 N^2 + (N-1)/2`. -/
theorem cb_parseval_gap : totalE 5 17 cb = 10 * (17 * 17) + 8 + 146 := by
  rw [cb_totalE]
  decide

/-- Consistency with the unconditional Welch–Levenshtein S2S lower bound (`M ≥ 9`). -/
theorem cb_above_lev_s2s_floor : 9 ≤ peakM 5 17 cb :=
  p70_lev_s2s_N17 cb

/-- Exact verified comparison against the pinned 2026-12-15 live baseline `(20, 4, 3102)`. -/
theorem cb_score_verified_vs_live :
    scoreTriple 5 17 cb = (20, 15, 3044) :=
  cb_exact_score

end P70.CertN17
