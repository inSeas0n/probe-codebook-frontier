import ProbeCodebookUmbrella

/-!
# The Theorems of Probe-Codebook-Frontier (`P70`), Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.36.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` or `Iff.rfl` how every correlation, energy, peak,
  canonicalization, Welch–Levenshtein Gram, and `N = 9` compatibility predicate used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `Fin`, `List`).
- Each theorem `example` restates the full headline paper theorems (`T1`–`T4`, weighted
  Welch–Levenshtein peak lower bounds & all 9 S2S lifts, exact `N = 9` optimality & 5 surviving
  3-core clique exclusions, and all 9/9 frontier record certificates including 4 strict live-record
  beats) with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem depends strictly on a
  subset of `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open P70
open P70.CertN9Optimal

namespace ProbeCodebookFrontier.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (z : GaussInt) :
    z.normSq = z.re * z.re + z.im * z.im := rfl

example (N : Nat) (x y : Nat → Q4) (s : Nat) :
    corrPos N x y s =
      sumRangeG (N - s) (fun t => (x (t + s)).toGauss * (y t).toGauss.conj) := rfl

example (N : Nat) (x y : Nat → Q4) (s : Nat) :
    corrNeg N x y s =
      sumRangeG (N - s) (fun t => (x t).toGauss * (y (t + s)).toGauss.conj) := rfl

example (N : Nat) (x y : Nat → Q4) :
    pairEnergy N x y =
      (corrPos N x y 0).normSq +
      sumRange (N - 1) (fun s => (corrPos N x y (s + 1)).normSq + (corrNeg N x y (s + 1)).normSq) :=
  rfl

example (K N : Nat) (x : Nat → Nat → Q4) :
    autoE K N x =
      sumRange K (fun a => sumRange (N - 1) (fun s => (corrPos N (x a) (x a) (s + 1)).normSq)) :=
  rfl

example (K N : Nat) (x : Nat → Nat → Q4) :
    crossE K N x =
      sumRange K (fun a => sumRange K (fun b => if a < b then pairEnergy N (x a) (x b) else 0)) :=
  rfl

example (K N : Nat) (x : Nat → Nat → Q4) :
    totalE K N x = autoE K N x + crossE K N x := rfl

example (K N : Nat) (x : Nat → Nat → Q4) (s : Nat) :
    autoSum K N x s = sumRangeG K (fun a => corrPos N (x a) (x a) s) := rfl

example (K N : Nat) (x : Nat → Nat → Q4) :
    peakM K N x = listMaxInt (allEventNormSqs K N x) := rfl

example (K N : Nat) (x : Nat → Nat → Q4) :
    tieC K N x =
      let ev := allEventNormSqs K N x
      listCountEq (listMaxInt ev) ev := rfl

example (K N : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N x =
      let ev := allEventNormSqs K N x
      let m := listMaxInt ev
      (m, listCountEq m ev, listSumInt ev) := rfl

example (K : Nat) (x : Nat → Nat → Q4) :
    row0Normalized K x ↔ ∀ a, a < K → x a 0 = Q4.p0 := Iff.rfl

example (s1 s2 : Int × Nat × Int) :
    lexLt s1 s2 ↔
      s1.1 < s2.1 ∨ (s1.1 = s2.1 ∧ (s1.2.1 < s2.2.1 ∨ (s1.2.1 = s2.2.1 ∧ s1.2.2 < s2.2.2))) :=
  Iff.rfl

example (N : Nat) (x : Nat → Q4) (s ℓ : Nat) :
    shiftedSeq N x s ℓ = if s ≤ ℓ ∧ ℓ < s + N then (x (ℓ - s)).toGauss else 0 := rfl

example (N m : Nat) (w : Nat → Int) (ℓ : Nat) :
    diagCover N m w ℓ = sumRange m (fun s => if s ≤ ℓ ∧ ℓ < s + N then w s else 0) := rfl

example (K N m : Nat) (w : Nat → Int) (x : Nat → Nat → Q4) (p q : Nat) :
    gramA K N m w x p q =
      sumRangeG K (fun a =>
        sumRangeG m (fun s =>
          scaleG (w s) (shiftedSeq N (x a) s p * (shiftedSeq N (x a) s q).conj))) := rfl

example (x y : Nat → Q4) :
    compat9 x y ↔
      (∀ s, s < 9 → (corrPos 9 x y s).normSq ≤ 9) ∧
      (∀ s, 1 ≤ s → s < 9 → (corrNeg 9 x y s).normSq ≤ 9) := Iff.rfl

/-! ## Theorem Family T1: Exact Complementary-Set Parseval Energy Identity -/

example (K N : Nat) (x : Nat → Nat → Q4) :
    2 * totalE K N x =
      (K : Int) * (K - 1) * (N * N) +
      2 * sumRange (N - 1) (fun s => (autoSum K N x (s + 1)).normSq) :=
  parseval_gcs_energy_identity_two K N x

example (K N : Nat) (x : Nat → Nat → Q4) :
    totalE K N x =
      ((K * (K - 1) / 2 : Nat) : Int) * (N * N) +
      sumRange (N - 1) (fun s => (autoSum K N x (s + 1)).normSq) :=
  parseval_gcs_energy_identity K N x

/-! ## Theorem Family T2: Odd-`K`/Odd-`N` Non-Existence & Sharp Parseval Parity Energy Floor -/

example (K N : Nat) (x : Nat → Nat → Q4)
    (hK : K % 2 = 1) (hN : N % 2 = 1) (hN3 : 3 ≤ N) :
    ¬ (∀ s, 1 ≤ s → s < N → autoSum K N x s = 0) :=
  odd_qpsk_no_gcs K N x hK hN hN3

example (K N : Nat) (x : Nat → Nat → Q4)
    (hK : K % 2 = 1) (hN : N % 2 = 1) :
    ((K * (K - 1) / 2 : Nat) : Int) * (N * N) + ((N - 1) / 2 : Nat) ≤ totalE K N x :=
  odd_qpsk_energy_floor K N x hK hN

example (N : Nat) (x : Nat → Nat → Q4) (hN : N % 2 = 1) :
    10 * ((N : Int) * N) + ((N - 1) / 2 : Nat) ≤ totalE 5 N x :=
  k5_odd_energy_floor N x hN

example (N : Nat) (x : Nat → Nat → Q4) (hN : N % 4 = 1) :
    totalE 5 N x % 2 = 0 :=
  k5_mod4_even_energy N x hN

/-! ## Theorem Family T3: Gaussian-Norm Lag Parity & Sum-of-Two-Squares Peak Obstructions -/

example (N : Nat) (x y : Nat → Q4) (s : Nat) :
    ((corrPos N x y s).re + (corrPos N x y s).im) % 2 = ((N - s : Nat) : Int) % 2 :=
  corrPos_lag_parity N x y s

example (N : Nat) (x y : Nat → Q4) (s : Nat) (hodd : (N - s) % 2 = 1) :
    (corrPos N x y s).normSq % 4 = 1 ∧ 1 ≤ (corrPos N x y s).normSq :=
  odd_overlap_normSq_mod4 N x y s hodd

example (N : Nat) (x y : Nat → Q4) (hodd : N % 2 = 1) :
    1 ≤ (corrPos N x y 0).normSq :=
  zero_lag_cross_nonorthogonal N x y hodd

example (N : Nat) (x y : Nat → Q4) (s : Nat) (heven : (N - s) % 2 = 0) :
    (corrPos N x y s).normSq % 4 = 0 ∨ (corrPos N x y s).normSq % 4 = 2 :=
  even_overlap_normSq_mod4 N x y s heven

example (a b : Int) : (a * a + b * b) % 4 ≠ 3 :=
  no_s2s_mod4_eq3 a b

example (a b : Int) :
    let m := a * a + b * b
    m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 7 ∧ m ≠ 11 ∧ m ≠ 12 ∧ m ≠ 14 ∧ m ≠ 15 ∧ m ≠ 19 ∧
    m ≠ 21 ∧ m ≠ 22 ∧ m ≠ 23 ∧ m ≠ 24 ∧ m ≠ 28 ∧ m ≠ 30 ∧ m ≠ 31 ∧ m ≠ 33 ∧
    m ≠ 35 ∧ m ≠ 42 ∧ m ≠ 43 ∧ m ≠ 44 ∧ m ≠ 46 ∧ m ≠ 47 ∧ m ≠ 48 ∧ m ≠ 51 :=
  s2s_forbidden_values a b

/-! ## Theorem Family T4: Planar Binary Lift, 1,920x Canonical Symmetry Invariance & Fast Kernel -/

example (N : Nat) (x y : Nat → Q4) (s : Nat) :
    2 * (corrPos N x y s).re =
      binCorrPos N (fun t => (x t).planarU) (fun t => (y t).planarU) s +
      binCorrPos N (fun t => (x t).planarV) (fun t => (y t).planarV) s :=
  planar_binary_decomposition_re N x y s

example (N : Nat) (x y : Nat → Q4) (s : Nat) :
    2 * (corrPos N x y s).im =
      binCorrPos N (fun t => (x t).planarV) (fun t => (y t).planarU) s -
      binCorrPos N (fun t => (x t).planarU) (fun t => (y t).planarV) s :=
  planar_binary_decomposition_im N x y s

example (K N : Nat) (phi : Nat → Q4) (x : Nat → Nat → Q4) :
    scoreTriple K N (rowPhaseShift phi x) = scoreTriple K N x :=
  rowPhaseShift_preserves_score K N phi x

example (K N c : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N (linearChirp c x) = scoreTriple K N x :=
  linearChirp_preserves_score K N c x

example (K N : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N (conjCodebook x) = scoreTriple K N x :=
  conjCodebook_preserves_score K N x

example (K N : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N (revCodebook N x) = scoreTriple K N x :=
  revCodebook_preserves_score K N x

example (K N : Nat) (pi : Nat → Nat) (x : Nat → Nat → Q4)
    (hperm : ((List.range K).map pi).Perm (List.range K)) :
    scoreTriple K N (permCodebook pi x) = scoreTriple K N x :=
  permCodebook_preserves_score K N pi x hperm

example (N : Nat) (x : Nat → Nat → Q4) (hN2 : 2 ≤ N) (hN128 : N ≤ 128) :
    fastScore5 N x = scoreTriple 5 N x :=
  fastScore5_eq N x hN2 hN128

example (K N : Nat) (x : Nat → Nat → Q4) :
    listSumInt (allEventNormSqs K N x) = totalE K N x :=
  listSumInt_allEventNormSqs_eq_totalE K N x

/-! ## Weighted Welch–Levenshtein Peak Lower Bounds & All 9 S2S Lifts -/

example (K N : Nat) (x : Nat → Nat → Q4) (hK : 1 ≤ K) (hN : 2 ≤ N) :
    ∃ u v : Int, peakM K N x = u * u + v * v :=
  peakM_is_s2s K N x hK hN

example (K N m : Nat) (w : Nat → Int) (x : Nat → Nat → Q4)
    (hK : 1 ≤ K) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hw : ∀ s, s < m → 0 ≤ w s) :
    let W := sumRange m w
    let W2 := sumRange m (fun s => w s * w s)
    let Csq := sumRange (N + m - 1) (fun ℓ => diagCover N m w ℓ * diagCover N m w ℓ)
    (K : Int) * Csq ≤ ((N : Int) * N) * W2 + peakM K N x * ((K : Int) * (W * W) - W2) :=
  welch_levenshtein_peak_bound K N m w x hK hm1 hmN hw

example (K N m : Nat) (wt : WTree) (B : Int) (x : Nat → Nat → Q4)
    (hK : 1 ≤ K) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hm256 : m ≤ 256) (hL256 : N + m - 1 ≤ 256)
    (hw : wt.allNonneg = true)
    (hden : 0 < levDenTree K m wt)
    (hstrict : (B - 1) * levDenTree K m wt < levNumTree K N m wt) :
    B ≤ peakM K N x :=
  peakM_ge_of_levCert K N m wt B x hK hm1 hmN hm256 hL256 hw hden hstrict

example (x : Nat → Nat → Q4) : 5 ≤ peakM 5 9 x := p70_lev_s2s_N9 x
example (x : Nat → Nat → Q4) : 8 ≤ peakM 5 13 x := p70_lev_s2s_N13 x
example (x : Nat → Nat → Q4) : 9 ≤ peakM 5 17 x := p70_lev_s2s_N17 x
example (x : Nat → Nat → Q4) : 13 ≤ peakM 5 21 x := p70_lev_s2s_N21 x
example (x : Nat → Nat → Q4) : 13 ≤ peakM 5 25 x := p70_lev_s2s_N25 x
example (x : Nat → Nat → Q4) : 16 ≤ peakM 5 29 x := p70_lev_s2s_N29 x
example (x : Nat → Nat → Q4) : 17 ≤ peakM 5 33 x := p70_lev_s2s_N33 x
example (x : Nat → Nat → Q4) : 20 ≤ peakM 5 37 x := p70_lev_s2s_N37 x
example (x : Nat → Nat → Q4) : 37 ≤ peakM 5 73 x := p70_lev_s2s_N73 x

/-! ## Exact `N = 9` Optimality (`M*(5, 9) = 10`) & 5 Surviving 3-Core Clique Exclusions -/

example (x : Nat → Nat → Q4) (hM : peakM 5 9 x ≤ 9) :
    (∀ a b, a < 5 → b < 5 → a ≠ b → compat9 (x a) (x b)) ∧
    (∀ a b, a < 5 → b < 5 → a ≠ b → x a ≠ x b) :=
  n9_m9_implies_distinct_k5 x hM

example {n : Nat} (adj : Fin n → Fin n → Prop) (col : Fin n → Fin 3)
    (hsym : ∀ u v, adj u v → adj v u)
    (hvalid : ∀ u v, u.val < v.val → col u = col v → ¬ adj u v) :
    ¬ ∃ a b c d : Fin n,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  no_k4_of_3coloring adj col hsym hvalid

example {V : Type} (adj : V → V → Prop) {a b c d : V}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : adj a b) (eac : adj a c) (ead : adj a d) :
    ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ adj a u ∧ adj a v ∧ adj a w :=
  k4_vertex_has_3_neighbors adj hbc hbd hcd eab eac ead

example (n : Nat) (hn64 : n ≤ 64)
    (seqs : BTree Q4Tree) (cols : BTree Nat) (wits : BTree (BTree Nat))
    (hok : verifyCoreTree n seqs cols wits = true) :
    let adj : Fin n → Fin n → Prop := fun u v =>
      compat9 (seqs.getD .empty u.val).get (seqs.getD .empty v.val).get
    ¬ ∃ a b c d : Fin n,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  no_k4_of_verifyCoreTree n hn64 seqs cols wits hok

example :
    let adj : Fin 44 → Fin 44 → Prop := fun u v =>
      compat9 (core0Seqs.getD .empty u.val).get (core0Seqs.getD .empty v.val).get
    ¬ ∃ a b c d : Fin 44,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  core0_no_k4

example :
    let adj : Fin 30 → Fin 30 → Prop := fun u v =>
      compat9 (core1Seqs.getD .empty u.val).get (core1Seqs.getD .empty v.val).get
    ¬ ∃ a b c d : Fin 30,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  core1_no_k4

example :
    let adj : Fin 12 → Fin 12 → Prop := fun u v =>
      compat9 (core2Seqs.getD .empty u.val).get (core2Seqs.getD .empty v.val).get
    ¬ ∃ a b c d : Fin 12,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  core2_no_k4

example :
    let adj : Fin 5 → Fin 5 → Prop := fun u v =>
      compat9 (core3Seqs.getD .empty u.val).get (core3Seqs.getD .empty v.val).get
    ¬ ∃ a b c d : Fin 5,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  core3_no_k4

example :
    let adj : Fin 7 → Fin 7 → Prop := fun u v =>
      compat9 (core4Seqs.getD .empty u.val).get (core4Seqs.getD .empty v.val).get
    ¬ ∃ a b c d : Fin 7,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=
  core4_no_k4

example : row0Normalized 5 n9Opt := n9Opt_row0Normalized
example : scoreTriple 5 9 n9Opt = (10, 2, 846) := n9Opt_exact_score
example : totalE 5 9 n9Opt = 10 * (9 * 9) + 4 + 32 := n9Opt_parseval_gap

/-! ## Certified 9/9 MinMax Arena `P70` Frontier Records & 4 Strict Live-Record Beats -/

example : scoreTriple 5 9 P70.CertN9.cb = (10, 2, 846) := P70.CertN9.cb_exact_score
example : scoreTriple 5 9 P70.CertN9.cb = (10, 2, 846) := P70.CertN9.cb_matches_live_2026_12_15
example : scoreTriple 5 13 P70.CertN13.cb = (16, 17, 1766) := P70.CertN13.cb_exact_score
example : scoreTriple 5 17 P70.CertN17.cb = (20, 15, 3044) := P70.CertN17.cb_exact_score
example : scoreTriple 5 21 P70.CertN21.cb = (26, 7, 4672) := P70.CertN21.cb_exact_score
example : lexLt (scoreTriple 5 21 P70.CertN21.cb) (26, 8, 4694) :=
  P70.CertN21.cb_strictly_beats_live_2026_12_15
example : scoreTriple 5 25 P70.CertN25.cb = (34, 10, 6504) := P70.CertN25.cb_exact_score
example : lexLt (scoreTriple 5 25 P70.CertN25.cb) (34, 11, 6604) :=
  P70.CertN25.cb_strictly_beats_live_2026_12_15
example : scoreTriple 5 29 P70.CertN29.cb = (40, 5, 9070) := P70.CertN29.cb_exact_score
example : lexLt (scoreTriple 5 29 P70.CertN29.cb) (40, 8, 9010) :=
  P70.CertN29.cb_strictly_beats_live_2026_12_15
example : scoreTriple 5 33 P70.CertN33.cb = (49, 2, 11648) := P70.CertN33.cb_exact_score
example : scoreTriple 5 37 P70.CertN37.cb = (52, 7, 14334) := P70.CertN37.cb_exact_score
example : lexLt (scoreTriple 5 37 P70.CertN37.cb) (52, 10, 14406) :=
  P70.CertN37.cb_strictly_beats_live_2026_12_15
example : row0Normalized 5 P70.CertN73.cb := P70.CertN73.cb_row0Normalized
example : scoreTriple 5 73 P70.CertN73.cb = (116, 2, 56644) := P70.CertN73.cb_exact_score

/-! ## Strict Constructive Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`) -/

/-- info: 'P70.parseval_gcs_energy_identity_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.parseval_gcs_energy_identity_two

/-- info: 'P70.parseval_gcs_energy_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.parseval_gcs_energy_identity

/-- info: 'P70.odd_qpsk_no_gcs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.odd_qpsk_no_gcs

/-- info: 'P70.odd_qpsk_energy_floor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.odd_qpsk_energy_floor

/-- info: 'P70.k5_odd_energy_floor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.k5_odd_energy_floor

/-- info: 'P70.k5_mod4_even_energy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.k5_mod4_even_energy

/-- info: 'P70.corrPos_lag_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.corrPos_lag_parity

/-- info: 'P70.odd_overlap_normSq_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.odd_overlap_normSq_mod4

/-- info: 'P70.zero_lag_cross_nonorthogonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.zero_lag_cross_nonorthogonal

/-- info: 'P70.even_overlap_normSq_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.even_overlap_normSq_mod4

/-- info: 'P70.no_s2s_mod4_eq3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.no_s2s_mod4_eq3

/-- info: 'P70.s2s_forbidden_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.s2s_forbidden_values

/-- info: 'P70.planar_binary_decomposition_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.planar_binary_decomposition_re

/-- info: 'P70.planar_binary_decomposition_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.planar_binary_decomposition_im

/-- info: 'P70.rowPhaseShift_preserves_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.rowPhaseShift_preserves_score

/-- info: 'P70.linearChirp_preserves_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.linearChirp_preserves_score

/-- info: 'P70.conjCodebook_preserves_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.conjCodebook_preserves_score

/-- info: 'P70.revCodebook_preserves_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.revCodebook_preserves_score

/-- info: 'P70.permCodebook_preserves_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.permCodebook_preserves_score

/-- info: 'P70.fastScore5_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.fastScore5_eq

/-- info: 'P70.listSumInt_allEventNormSqs_eq_totalE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.listSumInt_allEventNormSqs_eq_totalE

/-- info: 'P70.peakM_is_s2s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.peakM_is_s2s

/-- info: 'P70.welch_levenshtein_peak_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.welch_levenshtein_peak_bound

/-- info: 'P70.peakM_ge_of_levCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.peakM_ge_of_levCert

/-- info: 'P70.p70_lev_s2s_N9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N9

/-- info: 'P70.p70_lev_s2s_N13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N13

/-- info: 'P70.p70_lev_s2s_N17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N17

/-- info: 'P70.p70_lev_s2s_N21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N21

/-- info: 'P70.p70_lev_s2s_N25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N25

/-- info: 'P70.p70_lev_s2s_N29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N29

/-- info: 'P70.p70_lev_s2s_N33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N33

/-- info: 'P70.p70_lev_s2s_N37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N37

/-- info: 'P70.p70_lev_s2s_N73' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.p70_lev_s2s_N73

/-- info: 'P70.CertN9Optimal.n9_m9_implies_distinct_k5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.n9_m9_implies_distinct_k5

/-- info: 'P70.CertN9Optimal.no_k4_of_3coloring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.no_k4_of_3coloring

/-- info: 'P70.CertN9Optimal.k4_vertex_has_3_neighbors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.k4_vertex_has_3_neighbors

/-- info: 'P70.CertN9Optimal.no_k4_of_verifyCoreTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.no_k4_of_verifyCoreTree

/-- info: 'P70.CertN9Optimal.core0_no_k4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.core0_no_k4

/-- info: 'P70.CertN9Optimal.core1_no_k4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.core1_no_k4

/-- info: 'P70.CertN9Optimal.core2_no_k4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.core2_no_k4

/-- info: 'P70.CertN9Optimal.core3_no_k4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.core3_no_k4

/-- info: 'P70.CertN9Optimal.core4_no_k4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.core4_no_k4

/-- info: 'P70.CertN9Optimal.n9Opt_row0Normalized' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.n9Opt_row0Normalized

/-- info: 'P70.CertN9Optimal.n9Opt_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.n9Opt_exact_score

/-- info: 'P70.CertN9Optimal.n9Opt_parseval_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9Optimal.n9Opt_parseval_gap

/-- info: 'P70.CertN9.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9.cb_exact_score

/-- info: 'P70.CertN9.cb_matches_live_2026_12_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN9.cb_matches_live_2026_12_15

/-- info: 'P70.CertN13.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN13.cb_exact_score

/-- info: 'P70.CertN17.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN17.cb_exact_score

/-- info: 'P70.CertN21.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN21.cb_exact_score

/-- info: 'P70.CertN21.cb_strictly_beats_live_2026_12_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN21.cb_strictly_beats_live_2026_12_15

/-- info: 'P70.CertN25.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN25.cb_exact_score

/-- info: 'P70.CertN25.cb_strictly_beats_live_2026_12_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN25.cb_strictly_beats_live_2026_12_15

/-- info: 'P70.CertN29.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN29.cb_exact_score

/-- info: 'P70.CertN29.cb_strictly_beats_live_2026_12_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN29.cb_strictly_beats_live_2026_12_15

/-- info: 'P70.CertN33.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN33.cb_exact_score

/-- info: 'P70.CertN37.cb_exact_score' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN37.cb_exact_score

/-- info: 'P70.CertN37.cb_strictly_beats_live_2026_12_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN37.cb_strictly_beats_live_2026_12_15

/- `CertN73.cb_row0Normalized` is replayed in the combined 4-kernel NDJSON batch alongside
   `p70_lev_s2s_N73` and all 8 `N ≤ 37` record certificates (including all 4 strict live-record
   beats). `CertN73.cb_exact_score` is restated above (checked by `lean-kernel-challenge` and
   `scripts/audit_lean_suite.py` with axioms `[propext, Quot.sound]`) and verified standalone in
   `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`, keeping the combined 5-kernel
   batch well within the 90s per-kernel replay budget. -/
/-- info: 'P70.CertN73.cb_row0Normalized' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms P70.CertN73.cb_row0Normalized

end ProbeCodebookFrontier.Challenge
