import P70Core

/-! Negative control 1: falsely claims a 5-sequence odd-N QPSK codebook can attain E = 10 * N^2 = 810.
    MUST FAIL compilation (rc = 1) because k5_odd_energy_floor proves E ≥ 814. -/

open P70

def negCodebook : Nat → Nat → Q4 := ofMatrix [
  [0, 0, 0, 2, 1, 2, 3, 3, 2],
  [0, 2, 0, 0, 3, 0, 1, 3, 2],
  [0, 2, 2, 0, 1, 0, 3, 1, 0],
  [0, 0, 2, 2, 3, 2, 1, 1, 0],
  [0, 1, 0, 1, 0, 1, 2, 1, 0]
]

theorem neg_false_gcs_odd_impossible : totalE 5 9 negCodebook = 810 := by
  decide
