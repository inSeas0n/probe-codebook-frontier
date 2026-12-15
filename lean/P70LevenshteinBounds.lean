import P70Core

/-!
# P70LevenshteinBounds: Exact Division-Free Integer Welch–Levenshtein Peak Lower Bounds

Pure `Init`-only Lean 4.36.0 (zero Mathlib, zero `sorry`, zero `Classical.choice`,
zero `native_decide`, zero `grind`).

Proves the unconditional division-free positive-semidefinite Gram diagonal bound
  `peakM K N x * (K * W^2 - W_2) ≥ K * ∑_{ℓ=0}^{N+m-2} c_ℓ(w)^2 - N^2 * W_2`
for any `K ≥ 1`, `1 ≤ m ≤ N`, and nonnegative integer weights `w : Nat → Int`,
then instantiates exact integer sine-window weights for all 9 `P70` lengths
`N ∈ {9, 13, 17, 21, 25, 29, 33, 37, 73}` and composes with Theorem T3
(`no_s2s_mod4_eq3`, `s2s_dvd3_imp_dvd9`) to certify the exact `S2S` peak lower bounds:
  `M ≥ 5, 8, 9, 13, 13, 16, 17, 20, 37`.
-/

namespace P70

/-! ## 1. Connecting `peakM` to Every Sidelobe Event & Sum-of-Two-Squares Structure -/

private theorem foldl_max_ge_init (l : List Int) (init : Int) :
    init ≤ l.foldl (fun acc v => if v > acc then v else acc) init := by
  induction l generalizing init with
  | nil => exact Int.le_refl init
  | cons h t ih =>
    simp only [List.foldl_cons]
    have hstep : init ≤ (if h > init then h else init) := by
      by_cases hg : h > init
      · simp only [hg, ↓reduceIte]; omega
      · simp only [hg, ↓reduceIte]; exact Int.le_refl init
    exact Int.le_trans hstep (ih _)

private theorem foldl_max_ge_mem (l : List Int) (init : Int) :
    ∀ v, v ∈ l → v ≤ l.foldl (fun acc v => if v > acc then v else acc) init := by
  induction l generalizing init with
  | nil => intro v hv; cases hv
  | cons h t ih =>
    intro v hv
    simp only [List.foldl_cons]
    rw [List.mem_cons] at hv
    rcases hv with rfl | ht
    · have h1 : v ≤ (if v > init then v else init) := by
        by_cases hg : v > init
        · simp only [hg, ↓reduceIte]; exact Int.le_refl v
        · simp only [hg, ↓reduceIte]; omega
      exact Int.le_trans h1 (foldl_max_ge_init t _)
    · exact ih _ v ht

private theorem foldl_max_mem (l : List Int) (init : Int) :
    l.foldl (fun acc v => if v > acc then v else acc) init = init ∨
    l.foldl (fun acc v => if v > acc then v else acc) init ∈ l := by
  induction l generalizing init with
  | nil => left; rfl
  | cons h t ih =>
    simp only [List.foldl_cons]
    rcases ih (if h > init then h else init) with heq | hmem
    · rw [heq]
      by_cases hg : h > init
      · right; simp only [hg, ↓reduceIte]; exact List.Mem.head t
      · left; simp only [hg, ↓reduceIte]
    · right; exact List.Mem.tail h hmem

theorem listMaxInt_ge_mem {l : List Int} {v : Int} (hv : v ∈ l) : v ≤ listMaxInt l := by
  cases l with
  | nil => cases hv
  | cons h t =>
    unfold listMaxInt
    rw [List.mem_cons] at hv
    rcases hv with rfl | ht
    · exact foldl_max_ge_init t v
    · exact foldl_max_ge_mem t h v ht

theorem listMaxInt_mem {l : List Int} (hne : l ≠ []) : listMaxInt l ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons h t =>
    change t.foldl (fun acc v => if v > acc then v else acc) h ∈ h :: t
    rcases foldl_max_mem t h with heq | hm
    · rw [heq]; exact List.Mem.head t
    · exact List.Mem.tail h hm

theorem peakM_ge_auto (K N : Nat) (x : Nat → Nat → Q4) (a s : Nat)
    (ha : a < K) (hs1 : 1 ≤ s) (hsN : s < N) :
    (corrPos N (x a) (x a) s).normSq ≤ peakM K N x := by
  apply listMaxInt_ge_mem
  unfold allEventNormSqs
  rw [List.mem_append]; left
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_map]
  refine ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩
  have hs : s - 1 + 1 = s := by omega
  rw [hs]

theorem peakM_ge_cross_pos (K N : Nat) (x : Nat → Nat → Q4) (a b s : Nat)
    (ha : a < K) (hb : b < K) (hab : a < b) (hsN : s < N) :
    (corrPos N (x a) (x b) s).normSq ≤ peakM K N x := by
  apply listMaxInt_ge_mem
  unfold allEventNormSqs
  rw [List.mem_append]; right
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  simp only [hab, ↓reduceIte, List.mem_append, List.mem_singleton, List.mem_flatMap]
  cases s with
  | zero => left; rfl
  | succ s' =>
    right
    refine ⟨s', List.mem_range.mpr (by omega), ?_⟩
    simp

theorem peakM_ge_cross_neg (K N : Nat) (x : Nat → Nat → Q4) (a b s : Nat)
    (ha : a < K) (hb : b < K) (hab : a < b) (hs1 : 1 ≤ s) (hsN : s < N) :
    (corrNeg N (x a) (x b) s).normSq ≤ peakM K N x := by
  apply listMaxInt_ge_mem
  unfold allEventNormSqs
  rw [List.mem_append]; right
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  simp only [hab, ↓reduceIte, List.mem_append, List.mem_singleton, List.mem_flatMap]
  right
  refine ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩
  have hs : s - 1 + 1 = s := by omega
  rw [hs]
  simp

/-- Every non-main-peak correlation `|R(a, b, ±s)|^2` (with `a ≠ b` or `s ≥ 1`) is `≤ peakM K N x`. -/
theorem peakM_ge_off_main_pos (K N : Nat) (x : Nat → Nat → Q4) (a b s : Nat)
    (ha : a < K) (hb : b < K) (hsN : s < N) (hne : a ≠ b ∨ 1 ≤ s) :
    (corrPos N (x a) (x b) s).normSq ≤ peakM K N x := by
  by_cases hab : a = b
  · subst hab
    have hs1 : 1 ≤ s := by rcases hne with h | h; exact absurd rfl h; exact h
    exact peakM_ge_auto K N x a s ha hs1 hsN
  · by_cases hlt : a < b
    · exact peakM_ge_cross_pos K N x a b s ha hb hlt hsN
    · have hgt : b < a := by omega
      cases s with
      | zero =>
        have h0 : (corrPos N (x a) (x b) 0).normSq = (corrPos N (x b) (x a) 0).normSq := by
          have h := corrNeg_normSq N (x a) (x b) 0
          unfold corrNeg corrPos at h
          unfold corrPos
          simpa using h
        rw [h0]
        exact peakM_ge_cross_pos K N x b a 0 hb ha hgt hsN
      | succ s' =>
        rw [← corrNeg_normSq N (x b) (x a) (s' + 1)]
        exact peakM_ge_cross_neg K N x b a (s' + 1) hb ha hgt (by omega) hsN

theorem peakM_ge_off_main_neg (K N : Nat) (x : Nat → Nat → Q4) (a b s : Nat)
    (ha : a < K) (hb : b < K) (hsN : s < N) (hne : a ≠ b ∨ 1 ≤ s) :
    (corrNeg N (x a) (x b) s).normSq ≤ peakM K N x := by
  rw [corrNeg_normSq]
  have hne' : b ≠ a ∨ 1 ≤ s := by
    rcases hne with h | h
    · left; exact fun e => h e.symm
    · right; exact h
  exact peakM_ge_off_main_pos K N x b a s hb ha hsN hne'

/-- Unconditional sum-of-two-squares theorem: for `K ≥ 1` and `N ≥ 2`, `peakM K N x = u^2 + v^2`
    for some integers `u, v : Int`. -/
theorem peakM_is_s2s (K N : Nat) (x : Nat → Nat → Q4) (hK : 1 ≤ K) (hN : 2 ≤ N) :
    ∃ u v : Int, peakM K N x = u * u + v * v := by
  have hne : allEventNormSqs K N x ≠ [] := by
    intro hemp
    have hmem : (corrPos N (x 0) (x 0) 1).normSq ∈ allEventNormSqs K N x := by
      unfold allEventNormSqs
      rw [List.mem_append]; left
      rw [List.mem_flatMap]
      refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_map]
      exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
    rw [hemp] at hmem
    cases hmem
  have hmem := listMaxInt_mem hne
  change peakM K N x ∈ allEventNormSqs K N x at hmem
  unfold allEventNormSqs at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hauto | hcross
  · rw [List.mem_flatMap] at hauto
    rcases hauto with ⟨a, _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨s, _, heq⟩
    exact ⟨(corrPos N (x a) (x a) (s + 1)).re, (corrPos N (x a) (x a) (s + 1)).im, heq.symm⟩
  · rw [List.mem_flatMap] at hcross
    rcases hcross with ⟨a, _, hb⟩
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨b, _, hif⟩
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, List.mem_append, List.mem_singleton, List.mem_flatMap] at hif
      rcases hif with heq | ⟨s, _, hpair⟩
      · exact ⟨(corrPos N (x a) (x b) 0).re, (corrPos N (x a) (x b) 0).im, heq⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with heq | heq
        · exact ⟨(corrPos N (x a) (x b) (s + 1)).re, (corrPos N (x a) (x b) (s + 1)).im, heq⟩
        · exact ⟨(corrNeg N (x a) (x b) (s + 1)).re, (corrNeg N (x a) (x b) (s + 1)).im, heq⟩
    · simp [hab] at hif

/-! ## 2. Exact Positive-Semidefinite Gram Matrix Inequality over `ℤ[i]` -/

/-- Zero-padded shifted sequence `S^s x_a` at coordinate `ℓ ∈ [0, N + m - 1)`. -/
def shiftedSeq (N : Nat) (x : Nat → Q4) (s ℓ : Nat) : GaussInt :=
  if s ≤ ℓ ∧ ℓ < s + N then (x (ℓ - s)).toGauss else 0

/-- Integer scalar multiplication on `GaussInt`. -/
def scaleG (c : Int) (z : GaussInt) : GaussInt := ⟨c * z.re, c * z.im⟩

theorem scaleG_mul_left (c : Int) (z w : GaussInt) :
    scaleG c z * w = scaleG c (z * w) := by
  apply GaussInt.ext
  · simp [scaleG, Int.mul_sub, Int.mul_assoc]
  · simp [scaleG, Int.mul_add, Int.mul_assoc]

theorem scaleG_conj (c : Int) (z : GaussInt) :
    (scaleG c z).conj = scaleG c z.conj := by
  apply GaussInt.ext <;> simp [scaleG, Int.mul_neg]

theorem scaleG_re (c : Int) (z : GaussInt) : (scaleG c z).re = c * z.re := rfl
theorem scaleG_im (c : Int) (z : GaussInt) : (scaleG c z).im = c * z.im := rfl

/-- Weighted Hermitian Gram matrix `A_{p, q} = ∑_{a<K} ∑_{s<m} w(s) * (S^s x_a)_p * conj((S^s x_a)_q)`. -/
def gramA (K N m : Nat) (w : Nat → Int) (x : Nat → Nat → Q4) (p q : Nat) : GaussInt :=
  sumRangeG K (fun a =>
    sumRangeG m (fun s =>
      scaleG (w s) (shiftedSeq N (x a) s p * (shiftedSeq N (x a) s q).conj)))

/-- Diagonal weight coverage profile `c_ℓ(w) = ∑_{s<m} 1_{s ≤ ℓ < s + N} * w(s)`. -/
def diagCover (N m : Nat) (w : Nat → Int) (ℓ : Nat) : Int :=
  sumRange m (fun s => if s ≤ ℓ ∧ ℓ < s + N then w s else 0)

theorem gramA_diag (K N m : Nat) (w : Nat → Int) (x : Nat → Nat → Q4) (ℓ : Nat) :
    gramA K N m w x ℓ ℓ = ⟨(K : Int) * diagCover N m w ℓ, 0⟩ := by
  unfold gramA diagCover
  apply GaussInt.ext
  · rw [sumRangeG_re]
    have hrow : sumRange K (fun a =>
        (sumRangeG m (fun s => scaleG (w s) (shiftedSeq N (x a) s ℓ * (shiftedSeq N (x a) s ℓ).conj))).re) =
        sumRange K (fun _ => sumRange m (fun s => if s ≤ ℓ ∧ ℓ < s + N then w s else 0)) := by
      apply sumRange_congr; intro a _
      rw [sumRangeG_re]
      apply sumRange_congr; intro s _
      unfold shiftedSeq
      by_cases h : s ≤ ℓ ∧ ℓ < s + N
      · simp only [h, and_self, ↓reduceIte, scaleG_re]
        rw [Q4.mul_conj_self]
        change w s * 1 = w s
        exact Int.mul_one _
      · simp only [h, ↓reduceIte, scaleG_re, GaussInt.zero_mul, GaussInt.zero_re, Int.mul_zero]
    rw [hrow, sumRange_const]
  · rw [sumRangeG_im]
    have hrow : sumRange K (fun a =>
        (sumRangeG m (fun s => scaleG (w s) (shiftedSeq N (x a) s ℓ * (shiftedSeq N (x a) s ℓ).conj))).im) =
        sumRange K (fun _ => 0) := by
      apply sumRange_congr; intro a _
      rw [sumRangeG_im]
      calc sumRange m (fun s => (scaleG (w s) (shiftedSeq N (x a) s ℓ * (shiftedSeq N (x a) s ℓ).conj)).im)
          = sumRange m (fun _ => 0) := by
              apply sumRange_congr; intro s _
              unfold shiftedSeq
              by_cases h : s ≤ ℓ ∧ ℓ < s + N
              · simp only [h, and_self, ↓reduceIte, scaleG_im]
                rw [Q4.mul_conj_self]
                change w s * 0 = 0
                exact Int.mul_zero _
              · simp only [h, ↓reduceIte, scaleG_im, GaussInt.zero_mul, GaussInt.zero_im, Int.mul_zero]
        _ = 0 := sumRange_zero m
    rw [hrow, sumRange_zero]

/-- Trace of `A^2` is at least the sum of squared diagonal entries: `∑_{p,q<L} |A_{p,q}|^2 ≥ ∑_{ℓ<L} |A_{ℓ,ℓ}|^2`. -/
theorem trace_ge_diag_sq (L : Nat) (A : Nat → Nat → GaussInt) :
    sumRange L (fun ℓ => (A ℓ ℓ).normSq) ≤
    sumRange L (fun p => sumRange L (fun q => (A p q).normSq)) := by
  apply sumRange_le
  intro p hp
  have hsingle : (A p p).normSq = sumRange L (fun q => if q = p then (A p p).normSq else 0) :=
    (sumRange_ite_single L p (A p p).normSq hp).symm
  rw [hsingle]
  apply sumRange_le
  intro q _
  by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte]; exact Int.le_refl _
  · simp only [hqp, ↓reduceIte]
    exact GaussInt.normSq_nonneg _

/-- Exact shifted inner product equals `corrPos` (when `s ≤ t`) or `corrNeg` (when `t < s`). -/
private theorem shifted_inner_eq_corr (N m : Nat) (hm : m ≤ N) (x y : Nat → Q4) (s t : Nat)
    (hs : s < m) (ht : t < m) :
    sumRangeG (N + m - 1) (fun ℓ => shiftedSeq N x s ℓ * (shiftedSeq N y t ℓ).conj) =
    if s ≤ t then corrPos N x y (t - s) else corrNeg N x y (s - t) := by
  have hL : N + m - 1 = N + (m - 1) := by omega
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte]
    unfold corrPos
    -- Nonzero terms are ℓ ∈ [t, s + N), which has length N - (t - s) and maps ℓ = u + t
    have hshift : ∀ (D : Nat) (f : Nat → GaussInt),
        (∀ ℓ, ℓ < D → (ℓ < t ∨ s + N ≤ ℓ) → f ℓ = 0) →
        s + N ≤ D →
        sumRangeG D f = sumRangeG (N - (t - s)) (fun u => f (u + t)) := by
      intro D f hzero hD
      have hcut : sumRangeG D f = sumRangeG (s + N) f := by
        induction D with
        | zero =>
          have : s + N = 0 := by omega
          rw [this]
        | succ d ihd =>
          by_cases hle : s + N ≤ d
          · simp only [sumRangeG]
            rw [ihd (fun ℓ hℓ => hzero ℓ (by omega)) hle, hzero d (Nat.lt_succ_self d) (Or.inr hle)]
            apply GaussInt.ext <;> simp
          · have heq : s + N = d + 1 := by omega
            rw [heq]
      rw [hcut]
      have hlen : s + N = t + (N - (t - s)) := by omega
      rw [hlen]
      generalize hR : N - (t - s) = R
      have hzero_t : ∀ ℓ, ℓ < t → f ℓ = 0 := fun ℓ hℓ => hzero ℓ (by omega) (Or.inl hℓ)
      clear hzero hD hcut hlen hR
      induction R with
      | zero =>
        simp only [Nat.add_zero, sumRangeG]
        have hzero_sum : ∀ k, k ≤ t → sumRangeG k f = 0 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [sumRangeG]
            rw [ihk (by omega), hzero_t k (by omega)]
            rfl
        exact hzero_sum t (Nat.le_refl t)
      | succ r ihr =>
        have ha : t + (r + 1) = (t + r) + 1 := by omega
        rw [ha]
        simp only [sumRangeG]
        rw [ihr, Nat.add_comm r t]
    rw [hshift (N + m - 1) _ (by
      intro ℓ _ hor
      unfold shiftedSeq
      rcases hor with hlt | hge
      · have hnot : ¬(t ≤ ℓ ∧ ℓ < t + N) := fun ⟨h1, _⟩ => by omega
        simp only [hnot, ↓reduceIte, GaussInt.conj_zero, GaussInt.mul_zero]
      · have hnot : ¬(s ≤ ℓ ∧ ℓ < s + N) := fun ⟨_, h2⟩ => by omega
        simp only [hnot, ↓reduceIte, GaussInt.zero_mul]) (by omega)]
    apply sumRangeG_congr
    intro u hu
    unfold shiftedSeq
    have h1 : s ≤ u + t ∧ u + t < s + N := ⟨by omega, by omega⟩
    have h2 : t ≤ u + t ∧ u + t < t + N := ⟨by omega, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    have hi1 : u + t - s = u + (t - s) := by omega
    have hi2 : u + t - t = u := by omega
    rw [hi1, hi2]
  · simp only [hst, ↓reduceIte]
    unfold corrNeg
    have hshift : ∀ (D : Nat) (f : Nat → GaussInt),
        (∀ ℓ, ℓ < D → (ℓ < s ∨ t + N ≤ ℓ) → f ℓ = 0) →
        t + N ≤ D →
        sumRangeG D f = sumRangeG (N - (s - t)) (fun u => f (u + s)) := by
      intro D f hzero hD
      have hcut : sumRangeG D f = sumRangeG (t + N) f := by
        induction D with
        | zero =>
          have : t + N = 0 := by omega
          rw [this]
        | succ d ihd =>
          by_cases hle : t + N ≤ d
          · simp only [sumRangeG]
            rw [ihd (fun ℓ hℓ => hzero ℓ (by omega)) hle, hzero d (Nat.lt_succ_self d) (Or.inr hle)]
            apply GaussInt.ext <;> simp
          · have heq : t + N = d + 1 := by omega
            rw [heq]
      rw [hcut]
      have hlen : t + N = s + (N - (s - t)) := by omega
      rw [hlen]
      generalize hR : N - (s - t) = R
      have hzero_s : ∀ ℓ, ℓ < s → f ℓ = 0 := fun ℓ hℓ => hzero ℓ (by omega) (Or.inl hℓ)
      clear hzero hD hcut hlen hR
      induction R with
      | zero =>
        simp only [Nat.add_zero, sumRangeG]
        have hzero_sum : ∀ k, k ≤ s → sumRangeG k f = 0 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [sumRangeG]
            rw [ihk (by omega), hzero_s k (by omega)]
            rfl
        exact hzero_sum s (Nat.le_refl s)
      | succ r ihr =>
        have ha : s + (r + 1) = (s + r) + 1 := by omega
        rw [ha]
        simp only [sumRangeG]
        rw [ihr, Nat.add_comm r s]
    rw [hshift (N + m - 1) _ (by
      intro ℓ _ hor
      unfold shiftedSeq
      rcases hor with hlt | hge
      · have hnot : ¬(s ≤ ℓ ∧ ℓ < s + N) := fun ⟨h1, _⟩ => by omega
        simp only [hnot, ↓reduceIte, GaussInt.zero_mul]
      · have hnot : ¬(t ≤ ℓ ∧ ℓ < t + N) := fun ⟨_, h2⟩ => by omega
        simp only [hnot, ↓reduceIte, GaussInt.conj_zero, GaussInt.mul_zero]) (by omega)]
    apply sumRangeG_congr
    intro u hu
    unfold shiftedSeq
    have h1 : s ≤ u + s ∧ u + s < s + N := ⟨by omega, by omega⟩
    have h2 : t ≤ u + s ∧ u + s < t + N := ⟨by omega, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    have hi1 : u + s - s = u := by omega
    have hi2 : u + s - t = u + (s - t) := by omega
    rw [hi1, hi2]

/-- Exact Frobenius-norm expansion of `gramA`:
    `∑_{p,q<L} |A_{p,q}|^2 = ∑_{a,b<K} ∑_{s,t<m} w(s) w(t) |⟨S^s x_a, S^t x_b⟩|^2`. -/
private theorem gramA_frob_expand (K N m : Nat) (w : Nat → Int) (x : Nat → Nat → Q4) :
    sumRange (N + m - 1) (fun p => sumRange (N + m - 1) (fun q => (gramA K N m w x p q).normSq)) =
    sumRange K (fun a => sumRange K (fun b =>
      sumRange m (fun s => sumRange m (fun t =>
        w s * w t *
        (sumRangeG (N + m - 1) (fun ℓ => shiftedSeq N (x a) s ℓ * (shiftedSeq N (x b) t ℓ).conj)).normSq)))) := by
  let L := N + m - 1
  -- Expand each |gramA p q|^2 via sumRangeG_normSq_expand
  have hterm : ∀ p q, (gramA K N m w x p q).normSq =
      sumRange K (fun a => sumRange K (fun b =>
        sumRange m (fun s => sumRange m (fun t =>
          w s * w t *
          ((shiftedSeq N (x a) s p * (shiftedSeq N (x b) t p).conj) *
           (shiftedSeq N (x a) s q * (shiftedSeq N (x b) t q).conj).conj).re)))) := by
    intro p q
    unfold gramA
    rw [← GaussInt.mul_conj_re, sumRangeG_conj, sumRangeG_mul_right]
    have h1 : sumRangeG K (fun a =>
        sumRangeG m (fun s => scaleG (w s) (shiftedSeq N (x a) s p * (shiftedSeq N (x a) s q).conj)) *
        sumRangeG K (fun b => (sumRangeG m (fun t =>
          scaleG (w t) (shiftedSeq N (x b) t p * (shiftedSeq N (x b) t q).conj))).conj)) =
        sumRangeG K (fun a => sumRangeG K (fun b =>
          sumRangeG m (fun s => sumRangeG m (fun t =>
            scaleG (w s * w t)
              ((shiftedSeq N (x a) s p * (shiftedSeq N (x b) t p).conj) *
               (shiftedSeq N (x a) s q * (shiftedSeq N (x b) t q).conj).conj))))) := by
      apply sumRangeG_congr; intro a _
      rw [sumRangeG_mul_left]
      apply sumRangeG_congr; intro b _
      rw [sumRangeG_conj, sumRangeG_mul_right]
      apply sumRangeG_congr; intro s _
      rw [sumRangeG_mul_left]
      apply sumRangeG_congr; intro t _
      rw [scaleG_conj, scaleG_mul_left, GaussInt.mul_comm (shiftedSeq N (x a) s p * (shiftedSeq N (x a) s q).conj)]
      rw [scaleG_mul_left]
      -- Simplify scaleG (w s) (scaleG (w t) z) = scaleG (w s * w t) z and rearrange GaussInt factors
      have hsc : ∀ (c1 c2 : Int) (z : GaussInt), scaleG c1 (scaleG c2 z) = scaleG (c1 * c2) z := by
        intro c1 c2 z; apply GaussInt.ext <;> simp [scaleG, Int.mul_assoc]
      rw [hsc]
      congr 1
      have hcc : ∀ z : GaussInt, z.conj.conj = z := fun z => by
        apply GaussInt.ext <;> simp [Int.neg_neg]
      rw [GaussInt.conj_mul, GaussInt.conj_mul, hcc]
      -- Both sides equal (x_a p) * (x_a q)* * (x_b p)* * (x_b q)
      rw [GaussInt.mul_comm ((shiftedSeq N (x b) t p).conj * shiftedSeq N (x b) t q)]
      rw [GaussInt.mul_assoc, GaussInt.mul_assoc]
      congr 1
      rw [← GaussInt.mul_assoc, GaussInt.mul_comm (shiftedSeq N (x a) s q).conj, GaussInt.mul_assoc]
    rw [h1, sumRangeG_re]
    apply sumRange_congr; intro a _
    rw [sumRangeG_re]
    apply sumRange_congr; intro b _
    rw [sumRangeG_re]
    apply sumRange_congr; intro s _
    rw [sumRangeG_re]
    apply sumRange_congr; intro t _
    rfl
  simp only [hterm]
  -- Swap (L, L) inside (K, K, m, m)
  have hswap_outer : ∀ (f : Nat → Nat → Nat → Nat → Nat → Nat → Int),
      sumRange L (fun p => sumRange L (fun q =>
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t => f p q a b s t)))))) =
      sumRange K (fun a => sumRange K (fun b =>
        sumRange m (fun s => sumRange m (fun t =>
          sumRange L (fun p => sumRange L (fun q => f p q a b s t)))))) := by
    intro f
    -- Pull L q inside (K, K, m, m) first, then L p
    have hpull1 : ∀ (g : Nat → Nat → Nat → Nat → Nat → Int),
        sumRange L (fun q => sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t => g q a b s t))))) =
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t => sumRange L (fun q => g q a b s t))))) := by
      intro g
      calc _ = sumRange K (fun a => sumRange L (fun q => sumRange K (fun b =>
                  sumRange m (fun s => sumRange m (fun t => g q a b s t))))) := sumRange_swap L K _
           _ = sumRange K (fun a => sumRange K (fun b => sumRange L (fun q =>
                  sumRange m (fun s => sumRange m (fun t => g q a b s t))))) := by
                apply sumRange_congr; intro a _; exact sumRange_swap L K _
           _ = sumRange K (fun a => sumRange K (fun b => sumRange m (fun s =>
                  sumRange L (fun q => sumRange m (fun t => g q a b s t))))) := by
                apply sumRange_congr; intro a _; apply sumRange_congr; intro b _; exact sumRange_swap L m _
           _ = sumRange K (fun a => sumRange K (fun b => sumRange m (fun s =>
                  sumRange m (fun t => sumRange L (fun q => g q a b s t))))) := by
                apply sumRange_congr; intro a _; apply sumRange_congr; intro b _
                apply sumRange_congr; intro s _; exact sumRange_swap L m _
    calc sumRange L (fun p => sumRange L (fun q => sumRange K (fun a => sumRange K (fun b =>
            sumRange m (fun s => sumRange m (fun t => f p q a b s t))))))
        = sumRange L (fun p => sumRange K (fun a => sumRange K (fun b =>
            sumRange m (fun s => sumRange m (fun t => sumRange L (fun q => f p q a b s t)))))) := by
          apply sumRange_congr; intro p _; exact hpull1 (f p)
      _ = sumRange K (fun a => sumRange K (fun b =>
            sumRange m (fun s => sumRange m (fun t =>
              sumRange L (fun p => sumRange L (fun q => f p q a b s t)))))) :=
          hpull1 (fun p a b s t => sumRange L (fun q => f p q a b s t))
  rw [hswap_outer]
  apply sumRange_congr; intro a _
  apply sumRange_congr; intro b _
  apply sumRange_congr; intro s _
  apply sumRange_congr; intro t _
  rw [sumRangeG_normSq_expand]
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro p _
  rw [← sumRange_mul_left]

/-- **Universal Division-Free Integer Welch–Levenshtein Peak Lower Bound**:
    For any `K ≥ 1`, `1 ≤ m ≤ N`, nonnegative integer weights `w : Nat → Int`, and QPSK codebook `x`:
      `K * ∑_{ℓ=0}^{N+m-2} c_ℓ(w)^2 ≤ N^2 * W_2 + peakM K N x * (K * W^2 - W_2)`. -/
theorem welch_levenshtein_peak_bound (K N m : Nat) (w : Nat → Int) (x : Nat → Nat → Q4)
    (hK : 1 ≤ K) (_hm1 : 1 ≤ m) (hmN : m ≤ N) (hw : ∀ s, s < m → 0 ≤ w s) :
    let W := sumRange m w
    let W2 := sumRange m (fun s => w s * w s)
    let Csq := sumRange (N + m - 1) (fun ℓ => diagCover N m w ℓ * diagCover N m w ℓ)
    (K : Int) * Csq ≤ ((N : Int) * N) * W2 + peakM K N x * ((K : Int) * (W * W) - W2) := by
  dsimp only
  let W := sumRange m w
  let W2 := sumRange m (fun s => w s * w s)
  let M := peakM K N x
  have hM_nn : 0 ≤ M := by
    have hgen : ∀ l : List Int, (∀ v, v ∈ l → 0 ≤ v) → 0 ≤ listMaxInt l := by
      intro l hl
      cases l with
      | nil => exact Int.le_refl 0
      | cons h t =>
        unfold listMaxInt
        exact Int.le_trans (hl h (List.Mem.head t)) (foldl_max_ge_init t h)
    exact hgen (allEventNormSqs K N x) (by
      intro v hv
      unfold allEventNormSqs at hv
      rw [List.mem_append] at hv
      rcases hv with ha | hc
      · rw [List.mem_flatMap] at ha; rcases ha with ⟨a, _, hm'⟩
        rw [List.mem_map] at hm'; rcases hm' with ⟨s, _, rfl⟩
        exact GaussInt.normSq_nonneg _
      · rw [List.mem_flatMap] at hc; rcases hc with ⟨a, _, hb⟩
        rw [List.mem_flatMap] at hb; rcases hb with ⟨b, _, hif⟩
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte, List.mem_append, List.mem_singleton, List.mem_flatMap] at hif
          rcases hif with rfl | ⟨s, _, hp⟩
          · exact GaussInt.normSq_nonneg _
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> exact GaussInt.normSq_nonneg _
        · simp [hab] at hif)
  -- Step 1: LHS * K = ∑_{ℓ<L} |A_{ℓ,ℓ}|^2 ≤ ∑_{p,q<L} |A_{p,q}|^2
  have hdiag :
      ((K : Int) * K) * sumRange (N + m - 1) (fun ℓ => diagCover N m w ℓ * diagCover N m w ℓ) =
      sumRange (N + m - 1) (fun ℓ => (gramA K N m w x ℓ ℓ).normSq) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro ℓ _
    rw [gramA_diag]
    unfold GaussInt.normSq
    simp only [Int.mul_zero, Int.add_zero]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (K : Int) (diagCover N m w ℓ), ← Int.mul_assoc]
  -- Step 2: Upper bound every term in gramA_frob_expand by main-peak (N^2) or sidelobe peak (M)
  have hub :
      sumRange K (fun a => sumRange K (fun b =>
        sumRange m (fun s => sumRange m (fun t =>
          w s * w t *
          (sumRangeG (N + m - 1) (fun ℓ => shiftedSeq N (x a) s ℓ * (shiftedSeq N (x b) t ℓ).conj)).normSq)))) ≤
      sumRange K (fun a => sumRange K (fun b =>
        sumRange m (fun s => sumRange m (fun t =>
          if a = b ∧ s = t then w s * w t * ((N : Int) * N) else w s * w t * M)))) := by
    apply sumRange_le; intro a ha
    apply sumRange_le; intro b hb
    apply sumRange_le; intro s hs
    apply sumRange_le; intro t ht
    rw [shifted_inner_eq_corr N m hmN (x a) (x b) s t hs ht]
    have hws : 0 ≤ w s := hw s hs
    have hwt : 0 ≤ w t := hw t ht
    have hprod_nn : 0 ≤ w s * w t := Int.mul_nonneg hws hwt
    by_cases hmain : a = b ∧ s = t
    · rcases hmain with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Nat.le_refl, Nat.sub_self]
      rw [corrPos_auto_zero]
      unfold GaussInt.normSq
      simp only [Int.mul_zero, Int.add_zero]
      exact Int.le_refl _
    · simp only [hmain, ↓reduceIte]
      have hleM : (if s ≤ t then corrPos N (x a) (x b) (t - s) else corrNeg N (x a) (x b) (s - t)).normSq ≤ M := by
        by_cases hst : s ≤ t
        · simp only [hst, ↓reduceIte]
          have hne : a ≠ b ∨ 1 ≤ t - s := by
            by_cases hab : a = b
            · right; have : s ≠ t := fun e => hmain ⟨hab, e⟩; omega
            · left; exact hab
          exact peakM_ge_off_main_pos K N x a b (t - s) ha hb (by omega) hne
        · simp only [hst, ↓reduceIte]
          have hne : a ≠ b ∨ 1 ≤ s - t := Or.inr (by omega)
          exact peakM_ge_off_main_neg K N x a b (s - t) ha hb (by omega) hne
      exact Int.mul_le_mul_of_nonneg_left hleM hprod_nn
  -- Step 3: Evaluate the exact closed-form upper bound sum = K * (N^2 * W2 + M * (K * W^2 - W2))
  have hclosed :
      sumRange K (fun a => sumRange K (fun b =>
        sumRange m (fun s => sumRange m (fun t =>
          if a = b ∧ s = t then w s * w t * ((N : Int) * N) else w s * w t * M)))) =
      (K : Int) * (((N : Int) * N) * W2 + M * ((K : Int) * (W * W) - W2)) := by
    have hrewrite :
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t =>
            if a = b ∧ s = t then w s * w t * ((N : Int) * N) else w s * w t * M)))) =
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t =>
            w s * w t * M + if a = b ∧ s = t then w s * w t * ((N : Int) * N - M) else 0)))) := by
      apply sumRange_congr; intro a _
      apply sumRange_congr; intro b _
      apply sumRange_congr; intro s _
      apply sumRange_congr; intro t _
      by_cases h : a = b ∧ s = t
      · simp only [h, and_self, ↓reduceIte, Int.mul_sub]; omega
      · simp only [h, ↓reduceIte, Int.add_zero]
    rw [hrewrite]
    -- Split sum into constant M part and diagonal (a = b ∧ s = t) part
    have hsplit : ∀ (f g : Nat → Nat → Nat → Nat → Int),
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t => f a b s t + g a b s t)))) =
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t => f a b s t)))) +
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t => g a b s t)))) := by
      intro f g
      simp only [sumRange_add]
    rw [hsplit]
    have hpart1 :
        sumRange K (fun _ => sumRange K (fun _ =>
          sumRange m (fun s => sumRange m (fun t => w s * w t * M)))) =
        (K : Int) * (K : Int) * (W * W * M) := by
      have hst : sumRange m (fun s => sumRange m (fun t => w s * w t * M)) = W * W * M := by
        have hinner : ∀ s, sumRange m (fun t => w s * w t * M) = w s * M * W := by
          intro s
          have hr : sumRange m (fun t => w s * w t * M) = sumRange m (fun t => (w s * M) * w t) := by
            apply sumRange_congr; intro t _
            rw [Int.mul_assoc, Int.mul_comm (w t) M, ← Int.mul_assoc]
          rw [hr, sumRange_mul_left]
        rw [sumRange_congr (fun s _ => hinner s)]
        have hr2 : sumRange m (fun s => w s * M * W) = sumRange m (fun s => (M * W) * w s) := by
          apply sumRange_congr; intro s _
          rw [Int.mul_assoc, Int.mul_comm (w s) (M * W)]
        rw [hr2, sumRange_mul_left]
        rw [Int.mul_comm (M * W) W, Int.mul_comm M W, ← Int.mul_assoc]
      rw [sumRange_congr (fun _ _ => sumRange_congr (fun _ _ => hst))]
      rw [sumRange_congr (fun _ _ => sumRange_const K _), sumRange_const K _]
      rw [← Int.mul_assoc]
    have hpart2 :
        sumRange K (fun a => sumRange K (fun b =>
          sumRange m (fun s => sumRange m (fun t =>
            if a = b ∧ s = t then w s * w t * ((N : Int) * N - M) else 0)))) =
        (K : Int) * (W2 * ((N : Int) * N - M)) := by
      have hinner : ∀ a, a < K →
          sumRange K (fun b => sumRange m (fun s => sumRange m (fun t =>
            if a = b ∧ s = t then w s * w t * ((N : Int) * N - M) else 0))) =
          W2 * ((N : Int) * N - M) := by
        intro a ha
        have hb : sumRange K (fun b => sumRange m (fun s => sumRange m (fun t =>
            if a = b ∧ s = t then w s * w t * ((N : Int) * N - M) else 0))) =
            sumRange K (fun b => if b = a then W2 * ((N : Int) * N - M) else 0) := by
          apply sumRange_congr; intro b _
          by_cases hba : b = a
          · subst hba
            simp only [↓reduceIte, true_and]
            have hs : sumRange m (fun s => sumRange m (fun t =>
                if s = t then w s * w t * ((N : Int) * N - M) else 0)) =
                sumRange m (fun s => ((N : Int) * N - M) * (w s * w s)) := by
              apply sumRange_congr; intro s hs
              have ht : sumRange m (fun t => if s = t then w s * w t * ((N : Int) * N - M) else 0) =
                  sumRange m (fun t => if t = s then w s * w s * ((N : Int) * N - M) else 0) := by
                apply sumRange_congr; intro t _
                by_cases hts : t = s
                · subst hts; simp
                · have hst : ¬(s = t) := fun e => hts e.symm
                  simp [hts, hst]
              rw [ht, sumRange_ite_single m s _ hs, Int.mul_comm]
            rw [hs, sumRange_mul_left, Int.mul_comm]
          · have hab : ¬(a = b) := fun e => hba e.symm
            simp only [hba, hab, false_and, ↓reduceIte]
            calc sumRange m (fun _ => sumRange m (fun _ => (0 : Int)))
                = sumRange m (fun _ => (0 : Int)) := sumRange_congr (fun _ _ => sumRange_zero m)
              _ = 0 := sumRange_zero m
        rw [hb, sumRange_ite_single K a _ ha]
      rw [sumRange_congr hinner, sumRange_const]
    rw [hpart1, hpart2]
    -- Algebraic identity: K*K*(W*W*M) + K*(W2*(N^2 - M)) = K*(N^2*W2 + M*(K*W^2 - W2))
    have h1 : (K : Int) * (K : Int) * (W * W * M) = (K : Int) * (M * ((K : Int) * (W * W))) := by
      rw [Int.mul_assoc (K : Int) (K : Int), Int.mul_comm (K : Int) (W * W * M)]
      rw [Int.mul_comm (W * W) M, Int.mul_assoc M (W * W), Int.mul_comm (W * W) (K : Int)]
    have h2 : W2 * ((N : Int) * N - M) = ((N : Int) * N) * W2 - M * W2 := by
      rw [Int.mul_sub, Int.mul_comm W2 ((N : Int) * N), Int.mul_comm W2 M]
    rw [h1, h2, ← Int.mul_add, Int.mul_sub]
    congr 1
    omega
  -- Combine Step 1 + trace_ge_diag_sq + gramA_frob_expand + Step 2 + Step 3, then cancel K > 0
  have hineqK :
      (K : Int) * ((K : Int) * sumRange (N + m - 1) (fun ℓ => diagCover N m w ℓ * diagCover N m w ℓ)) ≤
      (K : Int) * (((N : Int) * N) * W2 + M * ((K : Int) * (W * W) - W2)) := by
    rw [← Int.mul_assoc, hdiag]
    exact Int.le_trans (trace_ge_diag_sq _ _) (by rw [gramA_frob_expand]; exact Int.le_trans hub (Int.le_of_eq hclosed))
  have hKpos : (0 : Int) < (K : Int) := Int.natCast_pos.mpr hK
  exact Int.le_of_mul_le_mul_left hineqK hKpos

/-! ## 3. Computable Integer Certificate Evaluator & All 9 `P70` S2S Lower Bounds -/

/-- Structurally recursive `O(log n)`-depth binary sum over `[lo, min(hi, lo + 2^d))`.
    Zero well-founded recursion: reduces directly in Lean's kernel at depth `≤ d + 1`. -/
def sumRangeBin (f : Nat → Int) (hi : Nat) : Nat → Nat → Int
  | 0, lo => if lo < hi then f lo else 0
  | d + 1, lo =>
    if hi ≤ lo then 0
    else sumRangeBin f hi d lo + sumRangeBin f hi d (lo + Nat.pow 2 d)

private theorem sumRange_add_split (f : Nat → Int) (lo a b : Nat) :
    sumRange (a + b) (fun i => f (lo + i)) =
    sumRange a (fun i => f (lo + i)) + sumRange b (fun i => f (lo + a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumRange]
    rw [ih]
    have h2 : lo + (a + b) = lo + a + b := by omega
    rw [h2]
    omega

private theorem sumRangeBin_eq_aux (f : Nat → Int) (hi : Nat) (d : Nat) :
    ∀ lo, sumRangeBin f hi d lo = sumRange (Nat.pow 2 d) (fun i => if lo + i < hi then f (lo + i) else 0) := by
  induction d with
  | zero =>
    intro lo
    simp [sumRangeBin, sumRange]
  | succ d ih =>
    intro lo
    unfold sumRangeBin
    have hpow : Nat.pow 2 (d + 1) = Nat.pow 2 d + Nat.pow 2 d := by
      change 2 ^ (d + 1) = 2 ^ d + 2 ^ d
      rw [Nat.pow_succ]; omega
    rw [hpow]
    have hsp := sumRange_add_split (fun j => if j < hi then f j else 0) lo (Nat.pow 2 d) (Nat.pow 2 d)
    by_cases hge : hi ≤ lo
    · simp only [hge, ↓reduceIte]
      symm
      calc sumRange (Nat.pow 2 d + Nat.pow 2 d) (fun i => if lo + i < hi then f (lo + i) else 0)
          = sumRange (Nat.pow 2 d + Nat.pow 2 d) (fun _ => 0) := by
              apply sumRange_congr; intro i _
              have hnot : ¬(lo + i < hi) := by omega
              simp only [hnot, ↓reduceIte]
        _ = 0 := sumRange_zero _
    · simp only [hge, ↓reduceIte]
      rw [ih lo, ih (lo + Nat.pow 2 d), ← hsp]

theorem sumRangeBin_eq (f : Nat → Int) (hi d : Nat) (hle : hi ≤ Nat.pow 2 d) :
    sumRangeBin f hi d 0 = sumRange hi f := by
  rw [sumRangeBin_eq_aux]
  have h1 : sumRange (Nat.pow 2 d) (fun i => if 0 + i < hi then f (0 + i) else 0) =
      sumRange (Nat.pow 2 d) (fun i => if i < hi then f i else 0) := by
    apply sumRange_congr; intro i _; simp
  rw [h1]
  have htrunc : ∀ (K : Nat), hi ≤ K →
      sumRange K (fun i => if i < hi then f i else 0) = sumRange hi f := by
    intro K hK
    induction K with
    | zero =>
      have hz : hi = 0 := by omega
      subst hz; rfl
    | succ k ihk =>
      by_cases hk : hi ≤ k
      · simp only [sumRange]
        have hnot : ¬(k < hi) := by omega
        simp only [hnot, ↓reduceIte, Int.add_zero]
        exact ihk hk
      · have heq : hi = k + 1 := by omega
        subst heq
        apply sumRange_congr; intro i hi'; simp only [hi', ↓reduceIte]
  exact htrunc (Nat.pow 2 d) hle

/-- Balanced binary tree for `O(log m)` kernel weight lookup (pure structural recursion). -/
inductive WTree where
  | empty : WTree
  | leaf (v : Int) : WTree
  | node (leftSz : Nat) (l r : WTree) : WTree

def WTree.get : WTree → Nat → Int
  | .empty, _ => 0
  | .leaf v, 0 => v
  | .leaf _, _ + 1 => 0
  | .node lsz l r, i => if i < lsz then l.get i else r.get (i - lsz)

def WTree.allNonneg : WTree → Bool
  | .empty => true
  | .leaf v => decide (0 ≤ v)
  | .node _ l r => l.allNonneg && r.allNonneg

theorem WTree.get_nonneg_of_allNonneg (t : WTree) (h : t.allNonneg = true) :
    ∀ s, 0 ≤ t.get s := by
  induction t with
  | empty => intro _; exact Int.le_refl 0
  | leaf v =>
    intro s
    cases s with
    | zero => exact of_decide_eq_true h
    | succ _ => exact Int.le_refl 0
  | node lsz l r ihl ihr =>
    intro s
    unfold WTree.allNonneg at h
    have ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    unfold WTree.get
    by_cases hs : s < lsz
    · simp only [hs, ↓reduceIte]; exact ihl hl s
    · simp only [hs, ↓reduceIte]; exact ihr hr (s - lsz)

/-- Structurally recursive balanced tree builder on depth `d` (zero well-founded recursion). -/
def WTree.ofListFuel : Nat → List Int → WTree
  | _, [] => .empty
  | _, [v] => .leaf v
  | 0, v :: _ => .leaf v
  | fuel + 1, l =>
    let half := l.length / 2
    .node half (WTree.ofListFuel fuel (l.take half)) (WTree.ofListFuel fuel (l.drop half))

def WTree.ofList (l : List Int) : WTree := WTree.ofListFuel 8 l

def levDenTree (K m : Nat) (wt : WTree) : Int :=
  let W := sumRangeBin wt.get m 8 0
  let W2 := sumRangeBin (fun s => wt.get s * wt.get s) m 8 0
  (K : Int) * (W * W) - W2

def levNumTree (K N m : Nat) (wt : WTree) : Int :=
  let W2 := sumRangeBin (fun s => wt.get s * wt.get s) m 8 0
  let Csq := sumRangeBin (fun ℓ =>
    let c := sumRangeBin (fun s => if s ≤ ℓ ∧ ℓ < s + N then wt.get s else 0) m 8 0
    c * c) (N + m - 1) 8 0
  (K : Int) * Csq - ((N : Int) * N) * W2

/-- Division-free certificate bridge using balanced `WTree` + `sumRangeBin` (`≤ 8` kernel depth). -/
theorem peakM_ge_of_levCert (K N m : Nat) (wt : WTree) (B : Int) (x : Nat → Nat → Q4)
    (hK : 1 ≤ K) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hm256 : m ≤ 256) (hL256 : N + m - 1 ≤ 256)
    (hw : wt.allNonneg = true)
    (hden : 0 < levDenTree K m wt)
    (hstrict : (B - 1) * levDenTree K m wt < levNumTree K N m wt) :
    B ≤ peakM K N x := by
  have hbound := welch_levenshtein_peak_bound K N m wt.get x hK hm1 hmN (fun s _ => wt.get_nonneg_of_allNonneg hw s)
  have hden_eq : levDenTree K m wt =
      (K : Int) * (sumRange m wt.get * sumRange m wt.get) -
      sumRange m (fun s => wt.get s * wt.get s) := by
    unfold levDenTree
    rw [sumRangeBin_eq wt.get m 8 hm256, sumRangeBin_eq (fun s => wt.get s * wt.get s) m 8 hm256]
  have hnum_eq : levNumTree K N m wt =
      (K : Int) * sumRange (N + m - 1) (fun ℓ => diagCover N m wt.get ℓ * diagCover N m wt.get ℓ) -
      ((N : Int) * N) * sumRange m (fun s => wt.get s * wt.get s) := by
    unfold levNumTree diagCover
    dsimp only
    rw [sumRangeBin_eq (fun s => wt.get s * wt.get s) m 8 hm256]
    rw [sumRangeBin_eq _ (N + m - 1) 8 hL256]
    congr 2
    apply sumRange_congr; intro ℓ _
    rw [sumRangeBin_eq (fun s => if s ≤ ℓ ∧ ℓ < s + N then wt.get s else 0) m 8 hm256]
  rw [hden_eq] at hden hstrict
  rw [hnum_eq] at hstrict
  have hlt : (B - 1) * ((K : Int) * (sumRange m wt.get * sumRange m wt.get) -
      sumRange m (fun s => wt.get s * wt.get s)) <
      peakM K N x * ((K : Int) * (sumRange m wt.get * sumRange m wt.get) -
      sumRange m (fun s => wt.get s * wt.get s)) := by
    dsimp only at hbound
    omega
  have hB1 : B - 1 < peakM K N x := Decidable.byContradiction fun hge => by
    have hle : peakM K N x ≤ B - 1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hden)
    omega
  omega

-- Exact compact sine-window integer weights (scale = 100) compiled to balanced WTree for all 9 P70 lengths:
def weightsN9  : WTree := WTree.ofList [34, 64, 87, 98, 98, 87, 64, 34]
def weightsN13 : WTree := WTree.ofList [24, 46, 66, 82, 94, 99, 99, 94, 82, 66, 46, 24]
def weightsN17 : WTree := WTree.ofList [18, 36, 53, 67, 80, 90, 96, 100, 100, 96, 90, 80, 67, 53, 36, 18]
def weightsN21 : WTree := WTree.ofList [15, 29, 43, 56, 68, 78, 87, 93, 97, 100, 100, 97, 93, 87, 78, 68, 56, 43, 29, 15]
def weightsN25 : WTree := WTree.ofList [13, 25, 37, 48, 59, 68, 77, 84, 90, 95, 98, 100, 100, 98, 95, 90, 84, 77, 68, 59, 48, 37, 25, 13]
def weightsN29 : WTree := WTree.ofList [11, 21, 32, 42, 52, 61, 69, 76, 83, 88, 93, 96, 99, 100, 100, 99, 96, 93, 88, 83, 76, 69, 61, 52, 42, 32, 21, 11]
def weightsN33 : WTree := WTree.ofList [10, 19, 28, 37, 46, 54, 62, 69, 76, 81, 87, 91, 95, 97, 99, 100, 100, 99, 97, 95, 91, 87, 81, 76, 69, 62, 54, 46, 37, 28, 19, 10]
def weightsN37 : WTree := WTree.ofList [8, 17, 25, 33, 41, 49, 56, 63, 69, 75, 80, 85, 89, 93, 96, 98, 99, 100, 100, 99, 98, 96, 93, 89, 85, 80, 75, 69, 63, 56, 49, 41, 33, 25, 17, 8]
def weightsN73 : WTree := WTree.ofList [4, 9, 13, 17, 22, 26, 30, 34, 38, 42, 46, 50, 54, 57, 61, 64, 68, 71, 74, 77, 79, 82, 84, 87, 89, 91, 92, 94, 95, 97, 98, 98, 99, 100, 100, 100, 100, 100, 99, 98, 98, 97, 95, 94, 92, 91, 89, 87, 84, 82, 79, 77, 74, 71, 68, 64, 61, 57, 54, 50, 46, 42, 38, 34, 30, 26, 22, 17, 13, 9, 4]

/-- Exact S2S lower bound for `N = 9`: `peakM 5 9 x ≥ 5` (Levenshtein `4.6846`). -/
theorem p70_lev_s2s_N9 (x : Nat → Nat → Q4) : 5 ≤ peakM 5 9 x :=
  peakM_ge_of_levCert 5 9 8 weightsN9 5 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact S2S lower bound for `N = 13`: `peakM 5 13 x ≥ 8` (Levenshtein `6.6871`, skipping `7 ≡ 3 mod 4`). -/
theorem p70_lev_s2s_N13 (x : Nat → Nat → Q4) : 8 ≤ peakM 5 13 x := by
  have h7 : 7 ≤ peakM 5 13 x :=
    peakM_ge_of_levCert 5 13 12 weightsN13 7 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases peakM_is_s2s 5 13 x (by decide) (by decide) with ⟨u, v, huv⟩
  have hmod := no_s2s_mod4_eq3 u v
  omega

/-- Exact S2S lower bound for `N = 17`: `peakM 5 17 x ≥ 9` (Levenshtein `8.6951`). -/
theorem p70_lev_s2s_N17 (x : Nat → Nat → Q4) : 9 ≤ peakM 5 17 x :=
  peakM_ge_of_levCert 5 17 16 weightsN17 9 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact S2S lower bound for `N = 21`: `peakM 5 21 x ≥ 13` (Levenshtein `10.7050`, skipping `11` and `12`). -/
theorem p70_lev_s2s_N21 (x : Nat → Nat → Q4) : 13 ≤ peakM 5 21 x := by
  have h11 : 11 ≤ peakM 5 21 x :=
    peakM_ge_of_levCert 5 21 20 weightsN21 11 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases peakM_is_s2s 5 21 x (by decide) (by decide) with ⟨u, v, huv⟩
  have hforb := s2s_forbidden_values u v
  omega

/-- Exact S2S lower bound for `N = 25`: `peakM 5 25 x ≥ 13` (Levenshtein `12.7154`). -/
theorem p70_lev_s2s_N25 (x : Nat → Nat → Q4) : 13 ≤ peakM 5 25 x :=
  peakM_ge_of_levCert 5 25 24 weightsN25 13 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact S2S lower bound for `N = 29`: `peakM 5 29 x ≥ 16` (Levenshtein `14.7272`, skipping `15 ≡ 3 mod 4`). -/
theorem p70_lev_s2s_N29 (x : Nat → Nat → Q4) : 16 ≤ peakM 5 29 x := by
  have h15 : 15 ≤ peakM 5 29 x :=
    peakM_ge_of_levCert 5 29 28 weightsN29 15 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases peakM_is_s2s 5 29 x (by decide) (by decide) with ⟨u, v, huv⟩
  have hmod := no_s2s_mod4_eq3 u v
  omega

/-- Exact S2S lower bound for `N = 33`: `peakM 5 33 x ≥ 17` (Levenshtein `16.7391`). -/
theorem p70_lev_s2s_N33 (x : Nat → Nat → Q4) : 17 ≤ peakM 5 33 x :=
  peakM_ge_of_levCert 5 33 32 weightsN33 17 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact S2S lower bound for `N = 37`: `peakM 5 37 x ≥ 20` (Levenshtein `18.7517`, skipping `19 ≡ 3 mod 4`). -/
theorem p70_lev_s2s_N37 (x : Nat → Nat → Q4) : 20 ≤ peakM 5 37 x := by
  have h19 : 19 ≤ peakM 5 37 x :=
    peakM_ge_of_levCert 5 37 36 weightsN37 19 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases peakM_is_s2s 5 37 x (by decide) (by decide) with ⟨u, v, huv⟩
  have hmod := no_s2s_mod4_eq3 u v
  omega

/-- Exact S2S lower bound for `N = 73`: `peakM 5 73 x ≥ 37` (Levenshtein `36.8666`). -/
theorem p70_lev_s2s_N73 (x : Nat → Nat → Q4) : 37 ≤ peakM 5 73 x :=
  peakM_ge_of_levCert 5 73 71 weightsN73 37 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end P70
