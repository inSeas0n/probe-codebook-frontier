import P70Core

/-! Negative control 5: falsely claims a nonlinear quadratic chirp x_{a,t} ↦ i^{t^2} x_{a,t} preserves
    aperiodic (M, C, E) on the N=9 optimal codebook.
    MUST FAIL compilation (rc = 1). -/

open P70

def negN9Base : Nat → Nat → Q4 := ofTree5
  (Q4Tree.ofList [0, 0, 0, 2, 1, 2, 3, 3, 2])
  (Q4Tree.ofList [0, 2, 0, 0, 3, 0, 1, 3, 2])
  (Q4Tree.ofList [0, 2, 2, 0, 1, 0, 3, 1, 0])
  (Q4Tree.ofList [0, 0, 2, 2, 3, 2, 1, 1, 0])
  (Q4Tree.ofList [0, 1, 0, 1, 0, 1, 2, 1, 0])

def quadChirp (x : Nat → Nat → Q4) : Nat → Nat → Q4 :=
  fun a t => Q4.add (x a t) (Q4.ofMod4 (t * t))

theorem neg_broken_chirp_nonlinear_impossible :
    scoreTriple 5 9 (quadChirp negN9Base) = scoreTriple 5 9 negN9Base := by
  rw [← fastScore5_eq 9 (quadChirp negN9Base) (by decide) (by decide)]
  rw [← fastScore5_eq 9 negN9Base (by decide) (by decide)]
  decide
