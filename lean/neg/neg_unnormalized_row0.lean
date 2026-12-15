import P70Core

/-! Negative control 4: falsely claims an unnormalized codebook (row 0 starting with '1') passes row0Normalized.
    MUST FAIL compilation (rc = 1). -/

open P70

def negUnnorm : Nat → Nat → Q4 := ofMatrix [
  [1, 0, 0, 2, 1, 2, 3, 3, 2],
  [0, 2, 0, 0, 3, 0, 1, 3, 2],
  [0, 2, 2, 0, 1, 0, 3, 1, 0],
  [0, 0, 2, 2, 3, 2, 1, 1, 0],
  [0, 1, 0, 1, 0, 1, 2, 1, 0]
]

theorem neg_unnormalized_row0_impossible : row0Normalized 5 negUnnorm := by
  decide
