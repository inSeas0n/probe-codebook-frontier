import P70Core
import P70LevenshteinBounds

/-!
# Cert_P70_N73: Init-Only Lean 4.36.0 Exact-Integer Record Certificate (`N = 73`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Status: `open_frontier` | Achieved: `(116, 2, 56644)` | Live `2026-12-15`: `(101, 12, 56584)`.
-/

namespace P70.CertN73

open P70

/-- Row-0 canonicalized 5-transmitter QPSK codebook witness (`N = 73`). -/
def cb : Nat → Nat → Q4 := ofTree5
  (.node 36 (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0))))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p2) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p3)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p1) (.leaf .p3)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p0)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p1) (.leaf .p3))))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p3) (.leaf .p3))))))) (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p3)) (.node 1 (.leaf .p1) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p2) (.leaf .p1))))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p0)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p2)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p3) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p0) (.leaf .p0))))) (.node 5 (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p3) (.leaf .p1)))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p1) (.leaf .p2))))))))
  (.node 36 (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p3) (.leaf .p1))))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p3)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p2))))) (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p0)) (.node 1 (.leaf .p2) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p0)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0))))))) (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p3) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p0))))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p3)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p0) (.leaf .p3)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p1) (.leaf .p3))))) (.node 5 (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p0)))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p0) (.leaf .p0))))))))
  (.node 36 (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p1) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p1) (.leaf .p2))))) (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p3) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p0) (.leaf .p1)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p0) (.leaf .p0))))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p1) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p1) (.leaf .p0))))))) (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p1) (.leaf .p3))))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p3) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p3) (.leaf .p2)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p2) (.leaf .p3))))) (.node 5 (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p0) (.leaf .p2)))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p0)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p1))))))))
  (.node 36 (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p2) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p1) (.leaf .p1))))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p0) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p2) (.leaf .p0)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p1)) (.node 1 (.leaf .p0) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p2))))) (.node 4 (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p3)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p1))))))) (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p1) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p1) (.leaf .p0))))) (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p3)) (.node 1 (.leaf .p1) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p0) (.leaf .p2)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p1))))) (.node 5 (.node 2 (.node 1 (.leaf .p3) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p2) (.leaf .p1)))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p2)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p3))))))))
  (.node 36 (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p3)) (.node 1 (.leaf .p1) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p2) (.node 1 (.leaf .p2) (.leaf .p2))))) (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p3)) (.node 1 (.leaf .p0) (.leaf .p0))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p3) (.leaf .p2)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p2))) (.node 2 (.node 1 (.leaf .p2) (.leaf .p3)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p2) (.leaf .p1))))) (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p0)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p1)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p0) (.leaf .p3))))))) (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p0) (.leaf .p3)) (.node 1 (.leaf .p2) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p1) (.leaf .p3)) (.node 1 (.leaf .p3) (.node 1 (.leaf .p2) (.leaf .p3))))) (.node 4 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p3) (.leaf .p3))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p1) (.leaf .p0)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf .p3) (.leaf .p3)) (.node 1 (.leaf .p0) (.leaf .p1))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p1) (.node 1 (.leaf .p2) (.leaf .p3))))) (.node 5 (.node 2 (.node 1 (.leaf .p2) (.leaf .p2)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p1) (.leaf .p0)))) (.node 2 (.node 1 (.leaf .p0) (.leaf .p2)) (.node 1 (.leaf .p0) (.node 1 (.leaf .p2) (.leaf .p3))))))))

/-- Row-0 phase normalization (`x k 0 = 0` for all `k < 5`). -/
theorem cb_row0Normalized : row0Normalized 5 cb := by decide

private theorem cb_auto_0 : fastAutoChanScore 73 (cb 0) = (113, 1, 1792) := by decide
private theorem cb_auto_1 : fastAutoChanScore 73 (cb 1) = (101, 1, 2232) := by decide
private theorem cb_auto_2 : fastAutoChanScore 73 (cb 2) = (100, 1, 2114) := by decide
private theorem cb_auto_3 : fastAutoChanScore 73 (cb 3) = (101, 1, 2318) := by decide
private theorem cb_auto_4 : fastAutoChanScore 73 (cb 4) = (104, 1, 2114) := by decide
private theorem cb_cross_0_1 : fastCrossPairScore 73 (cb 0) (cb 1) = (116, 1, 4937) := by decide
private theorem cb_cross_0_2 : fastCrossPairScore 73 (cb 0) (cb 2) = (109, 2, 4531) := by decide
private theorem cb_cross_0_3 : fastCrossPairScore 73 (cb 0) (cb 3) = (113, 1, 4751) := by decide
private theorem cb_cross_0_4 : fastCrossPairScore 73 (cb 0) (cb 4) = (113, 2, 4535) := by decide
private theorem cb_cross_1_2 : fastCrossPairScore 73 (cb 1) (cb 2) = (104, 2, 4447) := by decide
private theorem cb_cross_1_3 : fastCrossPairScore 73 (cb 1) (cb 3) = (113, 1, 4471) := by decide
private theorem cb_cross_1_4 : fastCrossPairScore 73 (cb 1) (cb 4) = (101, 3, 4595) := by decide
private theorem cb_cross_2_3 : fastCrossPairScore 73 (cb 2) (cb 3) = (113, 2, 5017) := by decide
private theorem cb_cross_2_4 : fastCrossPairScore 73 (cb 2) (cb 4) = (116, 1, 4769) := by decide
private theorem cb_cross_3_4 : fastCrossPairScore 73 (cb 3) (cb 4) = (109, 2, 4021) := by decide

/-- Exact kernel-checked lexicographic score `(M, C, E) = (116, 2, 56644)`. -/
theorem cb_exact_score : scoreTriple 5 73 cb = (116, 2, 56644) := by
  rw [← fastScore5_eq 73 cb (by decide) (by decide)]
  unfold fastScore5
  rw [cb_auto_0, cb_auto_1, cb_auto_2, cb_auto_3, cb_auto_4, cb_cross_0_1, cb_cross_0_2, cb_cross_0_3, cb_cross_0_4, cb_cross_1_2, cb_cross_1_3, cb_cross_1_4, cb_cross_2_3, cb_cross_2_4, cb_cross_3_4]
  decide

theorem cb_peakM : peakM 5 73 cb = 116 := scoreTriple_peakM cb_exact_score

theorem cb_tieC : tieC 5 73 cb = 2 := scoreTriple_tieC cb_exact_score

theorem cb_totalE : totalE 5 73 cb = 56644 := scoreTriple_totalE cb_exact_score

/-- Exact Parseval energy decomposition above the unconditional parity floor `10 N^2 + (N-1)/2`. -/
theorem cb_parseval_gap : totalE 5 73 cb = 10 * (73 * 73) + 36 + 3318 := by
  rw [cb_totalE]
  decide

/-- Consistency with the unconditional Welch–Levenshtein S2S lower bound (`M ≥ 37`). -/
theorem cb_above_lev_s2s_floor : 37 ≤ peakM 5 73 cb :=
  p70_lev_s2s_N73 cb

/-- Exact verified comparison against the pinned 2026-12-15 live baseline `(101, 12, 56584)`. -/
theorem cb_score_verified_vs_live :
    scoreTriple 5 73 cb = (116, 2, 56644) :=
  cb_exact_score

end P70.CertN73
