import P70Core

/-! Negative control 3: falsely claims the verified N=9 optimal codebook beats its true M=10 by 1 (M=9).
    MUST FAIL compilation (rc = 1). -/

open P70

def negN9 : Nat → Nat → Q4 := ofTree5
  (Q4Tree.ofList [0, 0, 0, 2, 1, 2, 3, 3, 2])
  (Q4Tree.ofList [0, 2, 0, 0, 3, 0, 1, 3, 2])
  (Q4Tree.ofList [0, 2, 2, 0, 1, 0, 3, 1, 0])
  (Q4Tree.ofList [0, 0, 2, 2, 3, 2, 1, 1, 0])
  (Q4Tree.ofList [0, 1, 0, 1, 0, 1, 2, 1, 0])

theorem neg_fake_lower_peak_impossible : (scoreTriple 5 9 negN9).1 = 9 := by
  rw [← fastScore5_eq 9 negN9 (by decide) (by decide)]
  decide
