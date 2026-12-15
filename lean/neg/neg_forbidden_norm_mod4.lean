import P70Core

/-! Negative control 2: falsely claims odd-overlap correlation can attain |R|^2 = 0 or |R|^2 = 15.
    MUST FAIL compilation (rc = 1) because odd_overlap_normSq_mod4 forces |R|^2 ≡ 1 (mod 4) ≥ 1. -/

open P70

theorem neg_forbidden_norm_mod4_impossible (x y : Nat → Q4) :
    (corrPos 9 x y 0).normSq = 0 ∨ (corrPos 9 x y 0).normSq = 15 := by
  have h := odd_overlap_normSq_mod4 9 x y 0 (by decide)
  omega
