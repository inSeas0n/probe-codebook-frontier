/-!
# P70Core: Pure `Init`-Only Lean 4.36.0 Theory for Four-Phase MIMO Radar Probe Codebooks (`P70`)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.
Establishes Theorems T1–T4 of the Four-Phase MIMO Radar Probe Codebook Frontier:
  - **T1 (`parseval_gcs_energy_identity`)**: Exact Complementary-Set Parseval Energy Identity
    `2 * totalE K N x = K * (K - 1) * N^2 + 2 * ∑_{s=1}^{N-1} |∑_{a=0}^{K-1} R_{a,a}(s)|^2`
    and un-doubled form `totalE K N x = (K * (K - 1) / 2) * N^2 + ∑ |S(s)|^2`, proved via
    purely finite combinatorial quadruple-sum reindexing.
  - **T2 (`odd_qpsk_no_gcs`, `odd_qpsk_energy_floor`, `k5_mod4_even_energy`)**: Non-existence of
    odd-K / odd-N QPSK complementary sets, sharp Parseval parity floor
    `totalE K N x ≥ (K * (K - 1) / 2) * N^2 + (N - 1) / 2`, and `2 ∣ totalE 5 N x` for `N ≡ 1 (mod 4)`.
  - **T3 (`corrPos_lag_parity`, `odd_overlap_normSq_mod4`, `zero_lag_cross_nonorthogonal`,
    `even_overlap_normSq_mod4`, `no_s2s_mod4_eq3`, `s2s_forbidden_values`)**: Gaussian-integer
    lag-parity laws and sum-of-two-squares peak obstructions.
  - **T4 (`planar_binary_decomposition_re/im`, `rowPhaseShift_preserves_score`,
    `linearChirp_preserves_score`, `conjCodebook_preserves_score`,
    `revCodebook_preserves_score`, `permCodebook_preserves_score`)**: Exact 45-degree planar
    binary lift and invariance of `(M, C, E)` under the full `4^K × (K! × 4 × 2 × 2)` symmetry group.
-/

namespace P70

/-! ## 1. Exact Gaussian Integers and QPSK Alphabet `Q4` -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def mul (z w : GaussInt) : GaussInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def normSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

@[simp] theorem add_re (z w : GaussInt) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : GaussInt) : (z + w).im = z.im + w.im := rfl
@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem conj_re (z : GaussInt) : z.conj.re = z.re := rfl
@[simp] theorem conj_im (z : GaussInt) : z.conj.im = -z.im := rfl
@[simp] theorem mul_re (z w : GaussInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : GaussInt) : (z * w).im = z.re * w.im + z.im * w.re := rfl

theorem ext {z w : GaussInt} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [GaussInt.mk.injEq]; exact ⟨hre, him⟩

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

theorem normSq_nonneg (z : GaussInt) : 0 ≤ z.normSq := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := int_sq_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := int_sq_nonneg z.im
  omega

theorem normSq_conj (z : GaussInt) : z.conj.normSq = z.normSq := by
  unfold normSq conj
  simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem normSq_mul (z w : GaussInt) : (z * w).normSq = z.normSq * w.normSq := by
  unfold normSq
  simp only [mul_re, mul_im]
  have h1 : (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) =
      z.re * z.re * (w.re * w.re) - 2 * (z.re * z.im * w.re * w.im) + z.im * z.im * (w.im * w.im) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have ha : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.re z.re, ← Int.mul_assoc]
    have hb : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.im z.im, ← Int.mul_assoc]
    have hc : z.re * w.re * (z.im * w.im) = z.re * z.im * w.re * w.im := by
      rw [Int.mul_assoc, Int.mul_left_comm w.re z.im, ← Int.mul_assoc, ← Int.mul_assoc]
    have hd : z.im * w.im * (z.re * w.re) = z.re * z.im * w.re * w.im := by
      rw [Int.mul_comm (z.im * w.im) (z.re * w.re), hc]
    rw [ha, hb, hc, hd]
    omega
  have h2 : (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      z.re * z.re * (w.im * w.im) + 2 * (z.re * z.im * w.re * w.im) + z.im * z.im * (w.re * w.re) := by
    simp only [Int.add_mul, Int.mul_add]
    have ha : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.im z.re, ← Int.mul_assoc]
    have hb : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by
      rw [Int.mul_assoc, Int.mul_left_comm w.re z.im, ← Int.mul_assoc]
    have hc : z.re * w.im * (z.im * w.re) = z.re * z.im * w.re * w.im := by
      rw [Int.mul_assoc, Int.mul_left_comm w.im z.im, Int.mul_comm w.im w.re, ← Int.mul_assoc, ← Int.mul_assoc]
    have hd : z.im * w.re * (z.re * w.im) = z.re * z.im * w.re * w.im := by
      rw [Int.mul_comm (z.im * w.re) (z.re * w.im), hc]
    rw [ha, hb, hc, hd]
    omega
  have h3 : (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) =
      z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
      z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im) := by
    simp only [Int.add_mul, Int.mul_add]
    omega
  omega

theorem mul_conj_re (z : GaussInt) : (z * z.conj).re = z.normSq := by
  unfold normSq
  simp [Int.mul_neg, Int.sub_neg]

theorem conj_add (z w : GaussInt) : (z + w).conj = z.conj + w.conj := by
  apply ext <;> simp [Int.neg_add]

theorem conj_mul (z w : GaussInt) : (z * w).conj = z.conj * w.conj := by
  apply ext <;> simp [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add] <;> omega

theorem conj_zero : (0 : GaussInt).conj = 0 := rfl

theorem mul_comm (z w : GaussInt) : z * w = w * z := by
  apply ext <;> simp [Int.mul_comm] <;> omega

theorem mul_assoc (a b c : GaussInt) : a * b * c = a * (b * c) := by
  apply ext
  · simp only [mul_re, mul_im, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  · simp only [mul_re, mul_im, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  apply ext
  · simp only [mul_re, add_re, add_im, Int.mul_add]; omega
  · simp only [mul_im, add_re, add_im, Int.mul_add]; omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem zero_mul (z : GaussInt) : 0 * z = 0 := by
  apply ext <;> simp

theorem mul_zero (z : GaussInt) : z * 0 = 0 := by
  apply ext <;> simp

end GaussInt

/-- Four-phase QPSK alphabet: `p0 = 1`, `p1 = i`, `p2 = -1`, `p3 = -i`. -/
inductive Q4 where
  | p0 | p1 | p2 | p3
  deriving DecidableEq, Repr

namespace Q4

def toNat : Q4 → Nat
  | p0 => 0
  | p1 => 1
  | p2 => 2
  | p3 => 3

def ofMod4 (n : Nat) : Q4 :=
  match n % 4 with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | _ => p3

def toGauss : Q4 → GaussInt
  | p0 => ⟨1, 0⟩
  | p1 => ⟨0, 1⟩
  | p2 => ⟨-1, 0⟩
  | p3 => ⟨0, -1⟩

def add (a b : Q4) : Q4 := ofMod4 (a.toNat + b.toNat)
def neg (a : Q4) : Q4 := ofMod4 (4 - a.toNat)
def sub (a b : Q4) : Q4 := ofMod4 (a.toNat + 4 - b.toNat)

/-- 45-degree rotated planar binary coordinates `(1 + i) * i^p = u + i * v`, `u, v ∈ {-1, +1}`. -/
def planarU : Q4 → Int
  | p0 => 1
  | p1 => -1
  | p2 => -1
  | p3 => 1

def planarV : Q4 → Int
  | p0 => 1
  | p1 => 1
  | p2 => -1
  | p3 => -1

theorem normSq_eq_one (q : Q4) : q.toGauss.normSq = 1 := by
  cases q <;> rfl

theorem toGauss_add (a b : Q4) : (add a b).toGauss = a.toGauss * b.toGauss := by
  cases a <;> cases b <;> rfl

theorem toGauss_neg (a : Q4) : (neg a).toGauss = a.toGauss.conj := by
  cases a <;> rfl

theorem toGauss_sub (a b : Q4) : (sub a b).toGauss = a.toGauss * b.toGauss.conj := by
  cases a <;> cases b <;> rfl

theorem mul_conj_self (a : Q4) : a.toGauss * a.toGauss.conj = 1 := by
  cases a <;> rfl

theorem re_plus_im_mod2 (a : Q4) : (a.toGauss.re + a.toGauss.im) % 2 = 1 := by
  cases a <;> decide

theorem mul_conj_re_plus_im_mod2 (a b : Q4) :
    ((a.toGauss * b.toGauss.conj).re + (a.toGauss * b.toGauss.conj).im) % 2 = 1 := by
  cases a <;> cases b <;> decide

theorem planar_product_re (a b : Q4) :
    2 * (a.toGauss * b.toGauss.conj).re = a.planarU * b.planarU + a.planarV * b.planarV := by
  cases a <;> cases b <;> rfl

theorem planar_product_im (a b : Q4) :
    2 * (a.toGauss * b.toGauss.conj).im = a.planarV * b.planarU - a.planarU * b.planarV := by
  cases a <;> cases b <;> rfl

theorem ofMod4_add (m n : Nat) : ofMod4 (m + n) = add (ofMod4 m) (ofMod4 n) := by
  unfold ofMod4 add toNat
  have h : (m + n) % 4 = (m % 4 + n % 4) % 4 := by omega
  rw [h]
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm <;> rcases hn with hn | hn | hn | hn <;> simp [hm, hn] <;> rfl

end Q4

/-! ## 2. Elementary Finite-Sum Combinators (`sumRange`, `sumRangeG`) -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def sumRangeG : Nat → (Nat → GaussInt) → GaussInt
  | 0, _ => 0
  | n + 1, f => sumRangeG n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRangeG_congr {n : Nat} {f g : Nat → GaussInt} (h : ∀ i, i < n → f i = g i) :
    sumRangeG n f = sumRangeG n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeG]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_const (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero]
  | succ m ih =>
    simp only [sumRange, ih, sumRange_add]

theorem sumRange_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  have := @sumRange_le n (fun _ => 0) f h
  rw [sumRange_zero] at this
  exact this

theorem sumRange_ite_single (n k : Nat) (v : Int) (hk : k < n) :
    sumRange n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases hkn : n = k
    · subst hkn
      have h0 : sumRange n (fun i => if i = n then v else 0) = 0 := by
        calc sumRange n (fun i => if i = n then v else 0)
            = sumRange n (fun _ => 0) := by
                apply sumRange_congr
                intro i hi
                have : i ≠ n := by omega
                simp [this]
          _ = 0 := sumRange_zero n
      rw [h0]; simp
    · have hk' : k < n := by omega
      rw [ih hk']
      have : n ≠ k := hkn
      simp [this]

theorem sumRangeG_re (n : Nat) (f : Nat → GaussInt) :
    (sumRangeG n f).re = sumRange n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRangeG, sumRange, ih]

theorem sumRangeG_im (n : Nat) (f : Nat → GaussInt) :
    (sumRangeG n f).im = sumRange n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRangeG, sumRange, ih]

theorem sumRangeG_conj (n : Nat) (f : Nat → GaussInt) :
    (sumRangeG n f).conj = sumRangeG n (fun i => (f i).conj) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRangeG, GaussInt.conj_add, ih]

theorem sumRangeG_mul_left (n : Nat) (c : GaussInt) (f : Nat → GaussInt) :
    c * sumRangeG n f = sumRangeG n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRangeG, GaussInt.mul_zero]
  | succ n ih => simp [sumRangeG, GaussInt.mul_add, ih]

theorem sumRangeG_mul_right (n : Nat) (f : Nat → GaussInt) (c : GaussInt) :
    sumRangeG n f * c = sumRangeG n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRangeG, GaussInt.zero_mul]
  | succ n ih => simp [sumRangeG, GaussInt.add_mul, ih]

theorem sumRangeG_normSq_expand (n : Nat) (f : Nat → GaussInt) :
    (sumRangeG n f).normSq =
    sumRange n (fun i => sumRange n (fun j => (f i * (f j).conj).re)) := by
  rw [← GaussInt.mul_conj_re, sumRangeG_conj, sumRangeG_mul_right]
  have hstep : sumRangeG n (fun i => f i * sumRangeG n (fun j => (f j).conj)) =
      sumRangeG n (fun i => sumRangeG n (fun j => f i * (f j).conj)) := by
    apply sumRangeG_congr
    intro i _
    exact sumRangeG_mul_left n (f i) (fun j => (f j).conj)
  rw [hstep, sumRangeG_re]
  apply sumRange_congr
  intro i _
  exact sumRangeG_re n (fun j => f i * (f j).conj)

theorem sumRangeG_swap (m n : Nat) (f : Nat → Nat → GaussInt) :
    sumRangeG m (fun i => sumRangeG n (fun j => f i j)) =
    sumRangeG n (fun j => sumRangeG m (fun i => f i j)) := by
  apply GaussInt.ext
  · simp only [sumRangeG_re]
    exact sumRange_swap m n (fun i j => (f i j).re)
  · simp only [sumRangeG_im]
    exact sumRange_swap m n (fun i j => (f i j).im)

theorem sumRange_reverse (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hsplit : sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
      clear ih
      induction n with
      | zero => simp [sumRange]
      | succ k ihk =>
        simp only [sumRange] at ihk ⊢
        omega
    rw [hsplit]
    simp only [sumRange]
    have hlast : n + 1 - 1 - n = 0 := by omega
    rw [hlast]
    have hhead : sumRange n (fun i => f (n + 1 - 1 - i)) =
        sumRange n (fun i => f (n - 1 - i + 1)) := by
      apply sumRange_congr
      intro i hi
      congr 1; omega
    rw [hhead, ih (fun i => f (i + 1))]
    omega

theorem sumRangeG_reverse (n : Nat) (f : Nat → GaussInt) :
    sumRangeG n (fun i => f (n - 1 - i)) = sumRangeG n f := by
  apply GaussInt.ext
  · simp only [sumRangeG_re]; exact sumRange_reverse n (fun i => (f i).re)
  · simp only [sumRangeG_im]; exact sumRange_reverse n (fun i => (f i).im)

/-! ## 3. Exact Aperiodic Correlation, Energy, Peak `M`, and Tie Multiplicity `C` -/

/-- Positive/zero-shift aperiodic correlation `R(x, y, s) = ∑_{t=0}^{N-1-s} x(t+s) * conj(y(t))`. -/
def corrPos (N : Nat) (x y : Nat → Q4) (s : Nat) : GaussInt :=
  sumRangeG (N - s) (fun t => (x (t + s)).toGauss * (y t).toGauss.conj)

/-- Negative-shift aperiodic correlation `R(x, y, -s) = ∑_{t=0}^{N-1-s} x(t) * conj(y(t+s))`. -/
def corrNeg (N : Nat) (x y : Nat → Q4) (s : Nat) : GaussInt :=
  sumRangeG (N - s) (fun t => (x t).toGauss * (y (t + s)).toGauss.conj)

theorem corrNeg_eq_conj_corrPos (N : Nat) (x y : Nat → Q4) (s : Nat) :
    corrNeg N x y s = (corrPos N y x s).conj := by
  unfold corrNeg corrPos
  rw [sumRangeG_conj]
  apply sumRangeG_congr
  intro t _
  rw [GaussInt.conj_mul, GaussInt.mul_comm]
  apply GaussInt.ext <;> simp

theorem corrNeg_normSq (N : Nat) (x y : Nat → Q4) (s : Nat) :
    (corrNeg N x y s).normSq = (corrPos N y x s).normSq := by
  rw [corrNeg_eq_conj_corrPos, GaussInt.normSq_conj]

theorem corrPos_auto_zero (N : Nat) (x : Nat → Q4) :
    corrPos N x x 0 = ⟨N, 0⟩ := by
  unfold corrPos
  have h1 : N - 0 = N := Nat.sub_zero N
  rw [h1]
  apply GaussInt.ext
  · rw [sumRangeG_re]
    have hc : sumRange N (fun t => ((x (t + 0)).toGauss * (x t).toGauss.conj).re) =
        sumRange N (fun _ => 1) := by
      apply sumRange_congr
      intro t _
      simp [Q4.mul_conj_self]; rfl
    rw [hc, sumRange_const]; simp
  · rw [sumRangeG_im]
    have hc : sumRange N (fun t => ((x (t + 0)).toGauss * (x t).toGauss.conj).im) =
        sumRange N (fun _ => 0) := by
      apply sumRange_congr
      intro t _
      simp [Q4.mul_conj_self]; rfl
    rw [hc, sumRange_zero]

/-- Two-sided aperiodic energy between sequences `x` and `y`: `∑_{τ=-(N-1)}^{N-1} |R(x, y, τ)|^2`. -/
def pairEnergy (N : Nat) (x y : Nat → Q4) : Int :=
  (corrPos N x y 0).normSq +
  sumRange (N - 1) (fun s => (corrPos N x y (s + 1)).normSq + (corrNeg N x y (s + 1)).normSq)

theorem pairEnergy_symm (N : Nat) (x y : Nat → Q4) :
    pairEnergy N x y = pairEnergy N y x := by
  unfold pairEnergy
  have h0 : (corrPos N x y 0).normSq = (corrPos N y x 0).normSq := by
    have : corrPos N x y 0 = (corrPos N y x 0).conj := by
      have h := corrNeg_eq_conj_corrPos N x y 0
      unfold corrNeg corrPos at h
      unfold corrPos
      simpa using h
    rw [this, GaussInt.normSq_conj]
  rw [h0]
  congr 1
  apply sumRange_congr
  intro s _
  rw [corrNeg_normSq N x y (s + 1), corrNeg_normSq N y x (s + 1)]
  omega

theorem pairEnergy_self (N : Nat) (x : Nat → Q4) :
    pairEnergy N x x = (N : Int) * N + 2 * sumRange (N - 1) (fun s => (corrPos N x x (s + 1)).normSq) := by
  unfold pairEnergy
  rw [corrPos_auto_zero]
  have h0 : (⟨(N : Int), 0⟩ : GaussInt).normSq = (N : Int) * N := by
    unfold GaussInt.normSq; simp
  rw [h0]
  have hsum : sumRange (N - 1) (fun s => (corrPos N x x (s + 1)).normSq + (corrNeg N x x (s + 1)).normSq) =
      sumRange (N - 1) (fun s => 2 * (corrPos N x x (s + 1)).normSq) := by
    apply sumRange_congr
    intro s _
    rw [corrNeg_normSq]
    omega
  rw [hsum, sumRange_mul_left]

/-- One-sided autocorrelation sidelobe energy across all `K` channels and lags `1..N-1`. -/
def autoE (K N : Nat) (x : Nat → Nat → Q4) : Int :=
  sumRange K (fun a => sumRange (N - 1) (fun s => (corrPos N (x a) (x a) (s + 1)).normSq))

/-- One-sided cross-correlation sidelobe energy across all `0 ≤ a < b < K` and lags `-(N-1)..N-1`. -/
def crossE (K N : Nat) (x : Nat → Nat → Q4) : Int :=
  sumRange K (fun a => sumRange K (fun b => if a < b then pairEnergy N (x a) (x b) else 0))

/-- Total one-sided aperiodic sidelobe energy `E` across all `K(N-1) + K(K-1)/2 * (2N-1)` events. -/
def totalE (K N : Nat) (x : Nat → Nat → Q4) : Int :=
  autoE K N x + crossE K N x

/-- Aggregate autocorrelation sum `S(s) = ∑_{a=0}^{K-1} R(a, a, s)`. -/
def autoSum (K N : Nat) (x : Nat → Nat → Q4) (s : Nat) : GaussInt :=
  sumRangeG K (fun a => corrPos N (x a) (x a) s)

/-- All `K(N-1) + K(K-1)/2 * (2N-1)` exact squared-magnitude sidelobe events as a `List Int`. -/
def allEventNormSqs (K N : Nat) (x : Nat → Nat → Q4) : List Int :=
  let autoList :=
    (List.range K).flatMap fun a =>
      (List.range (N - 1)).map fun s => (corrPos N (x a) (x a) (s + 1)).normSq
  let crossList :=
    (List.range K).flatMap fun a =>
      (List.range K).flatMap fun b =>
        if a < b then
          [(corrPos N (x a) (x b) 0).normSq] ++
          (List.range (N - 1)).flatMap fun s =>
            [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq]
        else []
  autoList ++ crossList

def listMaxInt : List Int → Int
  | [] => 0
  | h :: t => t.foldl (fun acc v => if v > acc then v else acc) h

def listCountEq (target : Int) (l : List Int) : Nat :=
  l.foldl (fun acc v => if v = target then acc + 1 else acc) 0

def listSumInt (l : List Int) : Int :=
  l.foldl (fun acc v => acc + v) 0

def peakM (K N : Nat) (x : Nat → Nat → Q4) : Int :=
  listMaxInt (allEventNormSqs K N x)

def tieC (K N : Nat) (x : Nat → Nat → Q4) : Nat :=
  let ev := allEventNormSqs K N x
  listCountEq (listMaxInt ev) ev

def scoreTriple (K N : Nat) (x : Nat → Nat → Q4) : Int × Nat × Int :=
  let ev := allEventNormSqs K N x
  let m := listMaxInt ev
  (m, listCountEq m ev, listSumInt ev)

/-! ## 4. Theorem T1: Exact Complementary-Set Parseval Energy Identity -/

/-- Exact diagonal-shift reindexing lemma on `[0, N)^2`:
    splitting `∑_{p<N} ∑_{q<N} f p q` into `p = q`, `p = q + s + 1`, and `q = p + s + 1`. -/
private theorem sumRange2_diag_split (N : Nat) (f : Nat → Nat → Int) :
    sumRange N (fun p => sumRange N (fun q => f p q)) =
    sumRange N (fun t => f t t) +
    sumRange (N - 1) (fun s =>
      sumRange (N - (s + 1)) (fun t => f (t + (s + 1)) t) +
      sumRange (N - (s + 1)) (fun t => f t (t + (s + 1)))) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    -- Split outer sumRange (N+1) (N+1) into [0,N)^2 + row N + col N + corner (N,N)
    have hLHS : sumRange (N + 1) (fun p => sumRange (N + 1) (fun q => f p q)) =
        sumRange N (fun p => sumRange N (fun q => f p q)) +
        sumRange N (fun p => f p N) +
        sumRange N (fun q => f N q) +
        f N N := by
      simp only [sumRange, sumRange_add]
      omega
    rw [hLHS, ih]
    cases N with
    | zero =>
      simp [sumRange]
    | succ M =>
      -- Here N = M + 1, so N + 1 - 1 = M + 1 and N - 1 = M
      have hsub1 : M + 1 + 1 - 1 = M + 1 := by omega
      have hsub2 : M + 1 - 1 = M := by omega
      rw [hsub1, hsub2]
      -- Expand last term (s = M) of sumRange (M + 1) on RHS, and pull t = M - s out of earlier terms
      simp only [sumRange]
      have hM : M + 1 + 1 - (M + 1) = 1 := by omega
      rw [hM]
      simp only [sumRange]
      have hstep :
          sumRange M (fun s =>
            sumRange (M + 1 + 1 - (s + 1)) (fun t => f (t + (s + 1)) t) +
            sumRange (M + 1 + 1 - (s + 1)) (fun t => f t (t + (s + 1)))) =
          sumRange M (fun s =>
            sumRange (M + 1 - (s + 1)) (fun t => f (t + (s + 1)) t) +
            sumRange (M + 1 - (s + 1)) (fun t => f t (t + (s + 1)))) +
          sumRange M (fun s => f (M + 1) (M - s) + f (M - s) (M + 1)) := by
        rw [← sumRange_add]
        apply sumRange_congr
        intro s hs
        have hlen : M + 1 + 1 - (s + 1) = (M + 1 - (s + 1)) + 1 := by omega
        rw [hlen]
        simp only [sumRange]
        have hidx1 : M + 1 - (s + 1) + (s + 1) = M + 1 := by omega
        have hidx2 : M + 1 - (s + 1) = M - s := by omega
        rw [hidx1, hidx2]
        omega
      rw [hstep]
      have hrev1 : sumRange M (fun s => f (M + 1) (M - s)) =
          sumRange M (fun q => f (M + 1) (q + 1)) := by
        have hr := sumRange_reverse M (fun q => f (M + 1) (q + 1))
        rw [← hr]
        apply sumRange_congr
        intro s hs
        congr 1; omega
      have hrev2 : sumRange M (fun s => f (M - s) (M + 1)) =
          sumRange M (fun p => f (p + 1) (M + 1)) := by
        have hr := sumRange_reverse M (fun p => f (p + 1) (M + 1))
        rw [← hr]
        apply sumRange_congr
        intro s hs
        congr 1; omega
      have hsplit_any : ∀ (k : Nat) (g : Nat → Int),
          sumRange (k + 1) g = g 0 + sumRange k (fun i => g (i + 1)) := by
        intro k g
        induction k with
        | zero => simp [sumRange]
        | succ k ihk => simp only [sumRange] at ihk ⊢; omega
      have hrow : sumRange (M + 1) (fun q => f (M + 1) q) =
          f (M + 1) 0 + sumRange M (fun q => f (M + 1) (q + 1)) :=
        hsplit_any M (fun q => f (M + 1) q)
      have hcol : sumRange (M + 1) (fun p => f p (M + 1)) =
          f 0 (M + 1) + sumRange M (fun p => f (p + 1) (M + 1)) :=
        hsplit_any M (fun p => f p (M + 1))
      simp only [sumRange] at hrow hcol
      have hadd_rev : sumRange M (fun s => f (M + 1) (M - s) + f (M - s) (M + 1)) =
          sumRange M (fun s => f (M + 1) (M - s)) + sumRange M (fun s => f (M - s) (M + 1)) :=
        sumRange_add M _ _
      rw [hadd_rev, hrev1, hrev2, hrow, hcol]
      have hz : 0 + (M + 1) = M + 1 := by omega
      rw [hz]
      omega

/-- Helper: quadruple sum with equality constraint `p + q' = p' + q` splits along `s = p - q`. -/
private theorem quad_split_by_diff (N : Nat) (g : Nat → Nat → Nat → Nat → Int) :
    sumRange N (fun u1 => sumRange N (fun t1 => sumRange N (fun u2 => sumRange N (fun t2 =>
      if u1 + t2 = u2 + t1 then g u1 t1 u2 t2 else 0)))) =
    sumRange N (fun t1 => sumRange N (fun t2 => g t1 t1 t2 t2)) +
    sumRange (N - 1) (fun s =>
      sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
        g (t1 + (s + 1)) t1 (t2 + (s + 1)) t2)) +
      sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
        g t1 (t1 + (s + 1)) t2 (t2 + (s + 1))))) := by
  -- Apply sumRange2_diag_split to outer pair (u1, t1)
  have htrunc : ∀ (K M : Nat) (h : Nat → Int), M ≤ K →
      sumRange K (fun i => if i < M then h i else 0) = sumRange M h := by
    intro K M h hMK
    induction K with
    | zero =>
      have : M = 0 := by omega
      subst this; rfl
    | succ k ihk =>
      by_cases hMk : M ≤ k
      · simp only [sumRange]
        have hnot : ¬(k < M) := by omega
        simp [hnot, ihk hMk]
      · have hEq : M = k + 1 := by omega
        subst hEq
        apply sumRange_congr
        intro i hi; simp [hi]
  rw [sumRange2_diag_split N (fun u1 t1 =>
    sumRange N (fun u2 => sumRange N (fun t2 => if u1 + t2 = u2 + t1 then g u1 t1 u2 t2 else 0)))]
  congr 1
  · -- Case u1 = t1 => constraint reduces to t2 = u2
    apply sumRange_congr
    intro t1 _
    apply sumRange_congr
    intro u2 hu2
    have hrew : sumRange N (fun t2 => if t1 + t2 = u2 + t1 then g t1 t1 u2 t2 else 0) =
        sumRange N (fun t2 => if t2 = u2 then g t1 t1 u2 u2 else 0) := by
      apply sumRange_congr; intro t2 _
      by_cases h : t2 = u2
      · subst h
        have hc : t1 + t2 = t2 + t1 := Nat.add_comm t1 t2
        simp [hc]
      · have hc : ¬(t1 + t2 = u2 + t1) := by omega
        simp [h, hc]
    rw [hrew]
    exact sumRange_ite_single N u2 (g t1 t1 u2 u2) hu2
  · -- Case u1 = t1 + (s+1) or t1 = u1 + (s+1)
    apply sumRange_congr
    intro s _
    congr 1
    · -- Subcase u1 = t1 + (s + 1) => constraint u1 + t2 = u2 + t1 becomes u2 = t2 + (s + 1)
      apply sumRange_congr
      intro t1 _
      rw [sumRange_swap]
      have hinner : ∀ t2, t2 < N →
          sumRange N (fun u2 =>
            if t1 + (s + 1) + t2 = u2 + t1 then g (t1 + (s + 1)) t1 u2 t2 else 0) =
          if t2 < N - (s + 1) then g (t1 + (s + 1)) t1 (t2 + (s + 1)) t2 else 0 := by
        intro t2 _
        by_cases hlt : t2 < N - (s + 1)
        · simp only [hlt, ↓reduceIte]
          have hbound : t2 + (s + 1) < N := by omega
          have hrewrite : sumRange N (fun u2 =>
              if t1 + (s + 1) + t2 = u2 + t1 then g (t1 + (s + 1)) t1 u2 t2 else 0) =
              sumRange N (fun u2 =>
                if u2 = t2 + (s + 1) then g (t1 + (s + 1)) t1 (t2 + (s + 1)) t2 else 0) := by
            apply sumRange_congr
            intro u2 _
            by_cases hu : u2 = t2 + (s + 1)
            · subst hu; have hc : t1 + (s + 1) + t2 = t2 + (s + 1) + t1 := by omega
              simp [hc]
            · have hc : ¬(t1 + (s + 1) + t2 = u2 + t1) := by omega
              simp [hu, hc]
          rw [hrewrite, sumRange_ite_single N (t2 + (s + 1)) _ hbound]
        · simp only [hlt, ↓reduceIte]
          calc sumRange N (fun u2 => if t1 + (s + 1) + t2 = u2 + t1 then g (t1 + (s + 1)) t1 u2 t2 else 0)
              = sumRange N (fun _ => 0) := by
                  apply sumRange_congr
                  intro u2 _
                  have hc : ¬(t1 + (s + 1) + t2 = u2 + t1) := by omega
                  simp [hc]
            _ = 0 := sumRange_zero N
      rw [sumRange_congr hinner]
      exact htrunc N (N - (s + 1)) (fun t2 => g (t1 + (s + 1)) t1 (t2 + (s + 1)) t2) (Nat.sub_le N (s + 1))
    · -- Subcase t1 = u1 + (s + 1) => constraint u1 + t2 = u2 + (u1 + s + 1) becomes t2 = u2 + (s + 1)
      apply sumRange_congr
      intro u1 _
      have hinner : ∀ u2, u2 < N →
          sumRange N (fun t2 =>
            if u1 + t2 = u2 + (u1 + (s + 1)) then g u1 (u1 + (s + 1)) u2 t2 else 0) =
          if u2 < N - (s + 1) then g u1 (u1 + (s + 1)) u2 (u2 + (s + 1)) else 0 := by
        intro u2 _
        by_cases hlt : u2 < N - (s + 1)
        · simp only [hlt, ↓reduceIte]
          have hbound : u2 + (s + 1) < N := by omega
          have hrewrite : sumRange N (fun t2 =>
              if u1 + t2 = u2 + (u1 + (s + 1)) then g u1 (u1 + (s + 1)) u2 t2 else 0) =
              sumRange N (fun t2 =>
                if t2 = u2 + (s + 1) then g u1 (u1 + (s + 1)) u2 (u2 + (s + 1)) else 0) := by
            apply sumRange_congr
            intro t2 _
            by_cases ht : t2 = u2 + (s + 1)
            · subst ht; have hc : u1 + (u2 + (s + 1)) = u2 + (u1 + (s + 1)) := by omega
              simp [hc]
            · have hc : ¬(u1 + t2 = u2 + (u1 + (s + 1))) := by omega
              simp [ht, hc]
          rw [hrewrite, sumRange_ite_single N (u2 + (s + 1)) _ hbound]
        · simp only [hlt, ↓reduceIte]
          calc sumRange N (fun t2 => if u1 + t2 = u2 + (u1 + (s + 1)) then g u1 (u1 + (s + 1)) u2 t2 else 0)
              = sumRange N (fun _ => 0) := by
                  apply sumRange_congr
                  intro t2 _
                  have hc : ¬(u1 + t2 = u2 + (u1 + (s + 1))) := by omega
                  simp [hc]
            _ = 0 := sumRange_zero N
      rw [sumRange_congr hinner]
      exact htrunc N (N - (s + 1)) (fun u2 => g u1 (u1 + (s + 1)) u2 (u2 + (s + 1))) (Nat.sub_le N (s + 1))

/-- Double sum split: `∑_{a,b<K} pairEnergy N (x a) (x b) = K * N^2 + 2 * totalE K N x`. -/
private theorem fullEnergy_eq_diag_plus_two_totalE (K N : Nat) (x : Nat → Nat → Q4) :
    sumRange K (fun a => sumRange K (fun b => pairEnergy N (x a) (x b))) =
    (K : Int) * (N * N) + 2 * totalE K N x := by
  -- Split into a = b, a < b, a > b
  have hsplit : sumRange K (fun a => sumRange K (fun b => pairEnergy N (x a) (x b))) =
      sumRange K (fun a => pairEnergy N (x a) (x a)) +
      sumRange K (fun a => sumRange K (fun b => if a < b then pairEnergy N (x a) (x b) else 0)) +
      sumRange K (fun a => sumRange K (fun b => if b < a then pairEnergy N (x a) (x b) else 0)) := by
    have hrow : ∀ a, a < K →
        sumRange K (fun b => pairEnergy N (x a) (x b)) =
        pairEnergy N (x a) (x a) +
        sumRange K (fun b => if a < b then pairEnergy N (x a) (x b) else 0) +
        sumRange K (fun b => if b < a then pairEnergy N (x a) (x b) else 0) := by
      intro a ha
      have heq : pairEnergy N (x a) (x a) =
          sumRange K (fun b => if b = a then pairEnergy N (x a) (x b) else 0) := by
        have h1 : sumRange K (fun b => if b = a then pairEnergy N (x a) (x b) else 0) =
            sumRange K (fun b => if b = a then pairEnergy N (x a) (x a) else 0) := by
          apply sumRange_congr
          intro b _
          by_cases hba : b = a
          · subst hba; simp
          · simp [hba]
        rw [h1, sumRange_ite_single K a _ ha]
      rw [heq, ← sumRange_add, ← sumRange_add]
      apply sumRange_congr
      intro b _
      by_cases h1 : b = a
      · subst h1; simp
      · by_cases h2 : a < b
        · have h3 : ¬(b < a) := by omega
          simp [h1, h2, h3]
        · have h3 : b < a := by omega
          simp [h1, h2, h3]
    rw [sumRange_congr hrow, sumRange_add, sumRange_add]
  rw [hsplit]
  -- Swap the third sum using pairEnergy_symm
  have hlower :
      sumRange K (fun a => sumRange K (fun b => if b < a then pairEnergy N (x a) (x b) else 0)) =
      crossE K N x := by
    unfold crossE
    rw [sumRange_swap]
    apply sumRange_congr
    intro b _
    apply sumRange_congr
    intro a _
    by_cases h : b < a
    · simp [h, pairEnergy_symm]
    · simp [h]
  -- Expand diagonal term
  have hdiag : sumRange K (fun a => pairEnergy N (x a) (x a)) =
      (K : Int) * (N * N) + 2 * autoE K N x := by
    unfold autoE
    have h1 : sumRange K (fun a => pairEnergy N (x a) (x a)) =
        sumRange K (fun a => (N : Int) * N + 2 * sumRange (N - 1) (fun s => (corrPos N (x a) (x a) (s + 1)).normSq)) := by
      apply sumRange_congr
      intro a _
      exact pairEnergy_self N (x a)
    rw [h1, sumRange_add, sumRange_const, sumRange_mul_left]
  rw [hdiag, hlower]
  unfold totalE crossE
  omega

/-- **Theorem T1 (Doubled Form)**: Exact Complementary-Set Parseval Energy Identity for arbitrary `(K, N)`. -/
theorem parseval_gcs_energy_identity_two (K N : Nat) (x : Nat → Nat → Q4) :
    2 * totalE K N x =
    (K : Int) * (K - 1) * (N * N) +
    2 * sumRange (N - 1) (fun s => (autoSum K N x (s + 1)).normSq) := by
  -- Define the quadruple kernel g u1 t1 u2 t2 = Re((∑_a x_{a,u1} x_{a,u2}*) (∑_b x_{b,t1}* x_{b,t2}))
  let g : Nat → Nat → Nat → Nat → Int := fun u1 t1 u2 t2 =>
    sumRange K (fun a => sumRange K (fun b =>
      ((x a u1).toGauss * (x b t1).toGauss.conj * ((x a u2).toGauss * (x b t2).toGauss.conj).conj).re))
  -- Way 1: group quadruple sum by u1 - t1 = u2 - t2 -> fullEnergy
  have hWay1 :
      sumRange N (fun u1 => sumRange N (fun t1 => sumRange N (fun u2 => sumRange N (fun t2 =>
        if u1 + t2 = u2 + t1 then g u1 t1 u2 t2 else 0)))) =
      sumRange K (fun a => sumRange K (fun b => pairEnergy N (x a) (x b))) := by
    rw [quad_split_by_diff N g]
    have hswap4 : ∀ (M : Nat) (h : Nat → Nat → Nat → Nat → Int),
        sumRange M (fun t1 => sumRange M (fun t2 => sumRange K (fun a => sumRange K (fun b => h a b t1 t2)))) =
        sumRange K (fun a => sumRange K (fun b => sumRange M (fun t1 => sumRange M (fun t2 => h a b t1 t2)))) := by
      intro M h
      calc sumRange M (fun t1 => sumRange M (fun t2 => sumRange K (fun a => sumRange K (fun b => h a b t1 t2))))
          = sumRange M (fun t1 => sumRange K (fun a => sumRange M (fun t2 => sumRange K (fun b => h a b t1 t2)))) := by
              apply sumRange_congr; intro t1 _; exact sumRange_swap M K _
        _ = sumRange K (fun a => sumRange M (fun t1 => sumRange M (fun t2 => sumRange K (fun b => h a b t1 t2)))) := by
              exact sumRange_swap M K _
        _ = sumRange K (fun a => sumRange M (fun t1 => sumRange K (fun b => sumRange M (fun t2 => h a b t1 t2)))) := by
              apply sumRange_congr; intro a _; apply sumRange_congr; intro t1 _; exact sumRange_swap M K _
        _ = sumRange K (fun a => sumRange K (fun b => sumRange M (fun t1 => sumRange M (fun t2 => h a b t1 t2)))) := by
              apply sumRange_congr; intro a _; exact sumRange_swap M K _
    have h0' : sumRange N (fun t1 => sumRange N (fun t2 => g t1 t1 t2 t2)) =
        sumRange K (fun a => sumRange K (fun b => (corrPos N (x a) (x b) 0).normSq)) := by
      dsimp only [g]
      rw [hswap4 N]
      apply sumRange_congr; intro a _; apply sumRange_congr; intro b _
      unfold corrPos
      have hN0 : N - 0 = N := Nat.sub_zero N
      rw [hN0, sumRangeG_normSq_expand]
      apply sumRange_congr; intro t1 _; apply sumRange_congr; intro t2 _
      simp only [Nat.add_zero]
    have hs' :
        sumRange (N - 1) (fun s =>
          sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
            g (t1 + (s + 1)) t1 (t2 + (s + 1)) t2)) +
          sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
            g t1 (t1 + (s + 1)) t2 (t2 + (s + 1))))) =
        sumRange K (fun a => sumRange K (fun b =>
          sumRange (N - 1) (fun s =>
            (corrPos N (x a) (x b) (s + 1)).normSq + (corrNeg N (x a) (x b) (s + 1)).normSq))) := by
      have hinner : ∀ s,
          sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
            g (t1 + (s + 1)) t1 (t2 + (s + 1)) t2)) +
          sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
            g t1 (t1 + (s + 1)) t2 (t2 + (s + 1)))) =
          sumRange K (fun a => sumRange K (fun b =>
            (corrPos N (x a) (x b) (s + 1)).normSq + (corrNeg N (x a) (x b) (s + 1)).normSq)) := by
        intro s
        dsimp only [g]
        rw [hswap4 (N - (s + 1)), hswap4 (N - (s + 1)), ← sumRange_add]
        apply sumRange_congr; intro a _
        rw [← sumRange_add]
        apply sumRange_congr; intro b _
        unfold corrPos corrNeg
        rw [sumRangeG_normSq_expand, sumRangeG_normSq_expand]
      rw [sumRange_congr (fun s _ => hinner s)]
      rw [sumRange_swap (N - 1) K]
      apply sumRange_congr; intro a _
      exact sumRange_swap (N - 1) K _
    rw [h0', hs', ← sumRange_add]
    apply sumRange_congr; intro a _
    rw [← sumRange_add]
    apply sumRange_congr; intro b _
    rfl
  -- Way 2: swap (t1, u2) in the quadruple sum and group by u1 - u2 = t1 - t2 -> ∑ |autoSum|^2
  have hWay2 :
      sumRange N (fun u1 => sumRange N (fun t1 => sumRange N (fun u2 => sumRange N (fun t2 =>
        if u1 + t2 = u2 + t1 then g u1 t1 u2 t2 else 0)))) =
      (K : Int) * K * (N * N) + 2 * sumRange (N - 1) (fun s => (autoSum K N x (s + 1)).normSq) := by
    -- Re-order sums from (u1, t1, u2, t2) to (u1, u2, t1, t2)
    have hreord :
        sumRange N (fun u1 => sumRange N (fun t1 => sumRange N (fun u2 => sumRange N (fun t2 =>
          if u1 + t2 = u2 + t1 then g u1 t1 u2 t2 else 0)))) =
        sumRange N (fun u1 => sumRange N (fun u2 => sumRange N (fun t1 => sumRange N (fun t2 =>
          if u1 + t2 = t1 + u2 then g u1 t1 u2 t2 else 0)))) := by
      apply sumRange_congr; intro u1 _
      rw [sumRange_swap N N]
      apply sumRange_congr; intro u2 _
      apply sumRange_congr; intro t1 _
      apply sumRange_congr; intro t2 _
      have hcomm : u2 + t1 = t1 + u2 := Nat.add_comm u2 t1
      rw [hcomm]
    rw [hreord, quad_split_by_diff N (fun u1 u2 t1 t2 => g u1 t1 u2 t2)]
    -- Algebraic identity: (x_{a,u1} x_{b,t1}*) (x_{a,u2} x_{b,t2}*)* = (x_{a,u1} x_{a,u2}*) (x_{b,t1} x_{b,t2}*)*
    have hprod : ∀ a b u1 u2 t1 t2,
        (x a u1).toGauss * (x b t1).toGauss.conj * ((x a u2).toGauss * (x b t2).toGauss.conj).conj =
        ((x a u1).toGauss * (x a u2).toGauss.conj) * ((x b t1).toGauss * (x b t2).toGauss.conj).conj := by
      intro a b u1 u2 t1 t2
      rw [GaussInt.conj_mul, GaussInt.conj_mul]
      have hcc : ∀ z : GaussInt, z.conj.conj = z := fun z => by
        apply GaussInt.ext <;> simp [Int.neg_neg]
      rw [hcc]
      -- Both sides are u1 * (t1* * (u2* * t2)) vs u1 * (u2* * (t1* * t2))
      rw [GaussInt.mul_assoc, GaussInt.mul_assoc]
      congr 1
      rw [← GaussInt.mul_assoc, GaussInt.mul_comm (x b t1).toGauss.conj, GaussInt.mul_assoc]
    -- Helper: ∑_{t1, t2 < M} g (t1+d1) (t2+d1) (t1+d2) (t2+d2) = |∑_{a<K} ∑_{t<M} x_{a,t+d1} x_{a,t+d2}*|^2
    have hnorm : ∀ (M d1 d2 : Nat),
        sumRange M (fun t1 => sumRange M (fun t2 => g (t1 + d1) (t2 + d1) (t1 + d2) (t2 + d2))) =
        (sumRangeG K (fun a => sumRangeG M (fun t =>
          (x a (t + d1)).toGauss * (x a (t + d2)).toGauss.conj))).normSq := by
      intro M d1 d2
      rw [← GaussInt.mul_conj_re, sumRangeG_conj, sumRangeG_mul_right]
      have h1 : sumRangeG K (fun a =>
          sumRangeG M (fun t => (x a (t + d1)).toGauss * (x a (t + d2)).toGauss.conj) *
          sumRangeG K (fun b => (sumRangeG M (fun t => (x b (t + d1)).toGauss * (x b (t + d2)).toGauss.conj)).conj)) =
          sumRangeG K (fun a => sumRangeG K (fun b =>
            sumRangeG M (fun t1 => sumRangeG M (fun t2 =>
              ((x a (t1 + d1)).toGauss * (x a (t1 + d2)).toGauss.conj) *
              ((x b (t2 + d1)).toGauss * (x b (t2 + d2)).toGauss.conj).conj)))) := by
        apply sumRangeG_congr; intro a _
        rw [sumRangeG_mul_left]
        apply sumRangeG_congr; intro b _
        rw [sumRangeG_conj, sumRangeG_mul_right]
        apply sumRangeG_congr; intro t1 _
        exact sumRangeG_mul_left M _ _
      rw [h1, sumRangeG_re]
      have h2 : sumRange K (fun a =>
          (sumRangeG K (fun b => sumRangeG M (fun t1 => sumRangeG M (fun t2 =>
            ((x a (t1 + d1)).toGauss * (x a (t1 + d2)).toGauss.conj) *
            ((x b (t2 + d1)).toGauss * (x b (t2 + d2)).toGauss.conj).conj)))).re) =
          sumRange K (fun a => sumRange K (fun b => sumRange M (fun t1 => sumRange M (fun t2 =>
            (((x a (t1 + d1)).toGauss * (x a (t1 + d2)).toGauss.conj) *
             ((x b (t2 + d1)).toGauss * (x b (t2 + d2)).toGauss.conj).conj).re)))) := by
        apply sumRange_congr; intro a _
        rw [sumRangeG_re]
        apply sumRange_congr; intro b _
        rw [sumRangeG_re]
        apply sumRange_congr; intro t1 _
        exact sumRangeG_re M _
      rw [h2]
      -- Swap (K, K, M, M) back to (M, M, K, K) and rewrite via hprod
      have hrevSwap :
          sumRange K (fun a => sumRange K (fun b => sumRange M (fun t1 => sumRange M (fun t2 =>
            (((x a (t1 + d1)).toGauss * (x a (t1 + d2)).toGauss.conj) *
             ((x b (t2 + d1)).toGauss * (x b (t2 + d2)).toGauss.conj).conj).re)))) =
          sumRange M (fun t1 => sumRange M (fun t2 => sumRange K (fun a => sumRange K (fun b =>
            (((x a (t1 + d1)).toGauss * (x a (t1 + d2)).toGauss.conj) *
             ((x b (t2 + d1)).toGauss * (x b (t2 + d2)).toGauss.conj).conj).re)))) := by
        calc _ = sumRange K (fun a => sumRange M (fun t1 => sumRange K (fun b => sumRange M (fun t2 => _)))) := by
                  apply sumRange_congr; intro a _; exact sumRange_swap K M _
             _ = sumRange K (fun a => sumRange M (fun t1 => sumRange M (fun t2 => sumRange K (fun b => _)))) := by
                  apply sumRange_congr; intro a _; apply sumRange_congr; intro t1 _; exact sumRange_swap K M _
             _ = sumRange M (fun t1 => sumRange K (fun a => sumRange M (fun t2 => sumRange K (fun b => _)))) := by
                  exact sumRange_swap K M _
             _ = sumRange M (fun t1 => sumRange M (fun t2 => sumRange K (fun a => sumRange K (fun b => _)))) := by
                  apply sumRange_congr; intro t1 _; exact sumRange_swap K M _
      rw [hrevSwap]
      apply sumRange_congr; intro t1 _
      apply sumRange_congr; intro t2 _
      dsimp only [g]
      apply sumRange_congr; intro a _
      apply sumRange_congr; intro b _
      rw [hprod]
    -- Apply hnorm to the three terms
    have hdiag0 : sumRange N (fun t1 => sumRange N (fun t2 => g t1 t2 t1 t2)) = (K : Int) * K * (N * N) := by
      have hz : sumRange N (fun t1 => sumRange N (fun t2 => g t1 t2 t1 t2)) =
          sumRange N (fun t1 => sumRange N (fun t2 => g (t1 + 0) (t2 + 0) (t1 + 0) (t2 + 0))) := by
        simp only [Nat.add_zero]
      rw [hz, hnorm N 0 0]
      have hkn : sumRangeG K (fun a => sumRangeG N (fun t =>
          (x a (t + 0)).toGauss * (x a (t + 0)).toGauss.conj)) = ⟨(K : Int) * N, 0⟩ := by
        apply GaussInt.ext
        · rw [sumRangeG_re]
          have hc : sumRange K (fun a =>
              (sumRangeG N (fun t => (x a (t + 0)).toGauss * (x a (t + 0)).toGauss.conj)).re) =
              sumRange K (fun _ => (N : Int)) := by
            apply sumRange_congr; intro a _
            have := corrPos_auto_zero N (x a)
            unfold corrPos at this
            have hN0 : N - 0 = N := Nat.sub_zero N
            rw [hN0] at this
            have hr := congrArg GaussInt.re this
            simpa using hr
          rw [hc, sumRange_const]
        · rw [sumRangeG_im]
          have hc : sumRange K (fun a =>
              (sumRangeG N (fun t => (x a (t + 0)).toGauss * (x a (t + 0)).toGauss.conj)).im) =
              sumRange K (fun _ => 0) := by
            apply sumRange_congr; intro a _
            have := corrPos_auto_zero N (x a)
            unfold corrPos at this
            have hN0 : N - 0 = N := Nat.sub_zero N
            rw [hN0] at this
            have hi := congrArg GaussInt.im this
            simpa using hi
          rw [hc, sumRange_zero]
      rw [hkn]
      unfold GaussInt.normSq
      simp only [Int.mul_zero, Int.add_zero]
      rw [Int.mul_assoc, Int.mul_left_comm (N : Int) (K : Int), ← Int.mul_assoc]
    have hpos_neg : ∀ s,
        sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
          g (t1 + (s + 1)) (t2 + (s + 1)) t1 t2)) +
        sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
          g t1 t2 (t1 + (s + 1)) (t2 + (s + 1)))) =
        2 * (autoSum K N x (s + 1)).normSq := by
      intro s
      have hp : sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
            g (t1 + (s + 1)) (t2 + (s + 1)) t1 t2)) =
          (autoSum K N x (s + 1)).normSq := by
        have h := hnorm (N - (s + 1)) (s + 1) 0
        simp only [Nat.add_zero] at h
        exact h
      have hn : sumRange (N - (s + 1)) (fun t1 => sumRange (N - (s + 1)) (fun t2 =>
            g t1 t2 (t1 + (s + 1)) (t2 + (s + 1)))) =
          (autoSum K N x (s + 1)).normSq := by
        have h := hnorm (N - (s + 1)) 0 (s + 1)
        simp only [Nat.add_zero] at h
        rw [h]
        have hconj : sumRangeG K (fun a => sumRangeG (N - (s + 1)) (fun t =>
            (x a t).toGauss * (x a (t + (s + 1))).toGauss.conj)) =
            (autoSum K N x (s + 1)).conj := by
          unfold autoSum corrPos
          rw [sumRangeG_conj]
          apply sumRangeG_congr; intro a _
          exact corrNeg_eq_conj_corrPos N (x a) (x a) (s + 1)
        rw [hconj, GaussInt.normSq_conj]
      rw [hp, hn]
      omega
    rw [hdiag0, sumRange_congr (fun s _ => hpos_neg s), sumRange_mul_left]
  -- Combine Way 1 = Way 2 with fullEnergy_eq_diag_plus_two_totalE
  have hEq : (K : Int) * (N * N) + 2 * totalE K N x =
      (K : Int) * K * (N * N) + 2 * sumRange (N - 1) (fun s => (autoSum K N x (s + 1)).normSq) := by
    rw [← fullEnergy_eq_diag_plus_two_totalE, ← hWay1, hWay2]
  have hK : (K : Int) * K * (N * N) - (K : Int) * (N * N) = (K : Int) * (K - 1) * (N * N) := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
  omega

/-- **Theorem T1 (Exact Un-Doubled Form)**:
    `totalE K N x = (K * (K - 1) / 2) * N^2 + ∑_{s=1}^{N-1} |S(s)|^2`. -/
theorem parseval_gcs_energy_identity (K N : Nat) (x : Nat → Nat → Q4) :
    totalE K N x =
    ((K * (K - 1) / 2 : Nat) : Int) * (N * N) +
    sumRange (N - 1) (fun s => (autoSum K N x (s + 1)).normSq) := by
  have h2 := parseval_gcs_energy_identity_two K N x
  have heven : 2 * (K * (K - 1) / 2) = K * (K - 1) := by
    cases K with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hm with hm | hm
      · have hq : m = 2 * (m / 2) := by omega
        have hmul : (m + 1) * m = 2 * ((m + 1) * (m / 2)) := by
          conv => lhs; rw [hq]
          rw [Nat.mul_left_comm, ← hq]
        rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      · have hq : m + 1 = 2 * (m / 2 + 1) := by omega
        have hmul : (m + 1) * m = 2 * ((m / 2 + 1) * m) := by
          conv => lhs; rw [hq]
          rw [Nat.mul_assoc]
        rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  have hKint : (K : Int) * (K - 1) = 2 * ((K * (K - 1) / 2 : Nat) : Int) := by
    cases K with
    | zero => simp
    | succ m =>
      have hcast : ((m + 1 : Nat) : Int) * ((m + 1 : Nat) - 1) = (((m + 1) * m : Nat) : Int) := by
        simp [Int.natCast_mul]
      rw [hcast]
      have hcast2 : (((m + 1) * m : Nat) : Int) = 2 * ((((m + 1) * m / 2 : Nat) : Int)) := by
        have hm := heven
        simp only [Nat.add_sub_cancel] at hm
        have := congrArg (fun n : Nat => (n : Int)) hm
        simpa [Int.natCast_mul] using this.symm
      simpa using hcast2
  rw [hKint, Int.mul_assoc] at h2
  omega

/-! ## 5. Theorem T2 & T3: Parity Laws, GCS Non-Existence, Sharp Energy Floor & S2S Obstructions -/

theorem sumRange_mod2_add (n : Nat) (f : Nat → Int) :
    (sumRange n f) % 2 = (sumRange n (fun i => f i % 2)) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    omega

theorem corrPos_lag_parity (N : Nat) (x y : Nat → Q4) (s : Nat) :
    ((corrPos N x y s).re + (corrPos N x y s).im) % 2 = ((N - s : Nat) : Int) % 2 := by
  unfold corrPos
  rw [sumRangeG_re, sumRangeG_im, ← sumRange_add, sumRange_mod2_add]
  have h1 : sumRange (N - s) (fun t =>
      (((x (t + s)).toGauss * (y t).toGauss.conj).re +
       ((x (t + s)).toGauss * (y t).toGauss.conj).im) % 2) =
      sumRange (N - s) (fun _ => 1) := by
    apply sumRange_congr
    intro t _
    exact Q4.mul_conj_re_plus_im_mod2 (x (t + s)) (y t)
  rw [h1, sumRange_const, Int.mul_one]

theorem autoSum_parity (K N : Nat) (x : Nat → Nat → Q4) (s : Nat) :
    ((autoSum K N x s).re + (autoSum K N x s).im) % 2 = ((K * (N - s) : Nat) : Int) % 2 := by
  unfold autoSum
  rw [sumRangeG_re, sumRangeG_im, ← sumRange_add, sumRange_mod2_add]
  have h1 : sumRange K (fun a => ((corrPos N (x a) (x a) s).re + (corrPos N (x a) (x a) s).im) % 2) =
      sumRange K (fun _ => ((N - s : Nat) : Int) % 2) := by
    apply sumRange_congr
    intro a _
    exact corrPos_lag_parity N (x a) (x a) s
  rw [h1, sumRange_const]
  have hmod : ((K : Int) * (((N - s : Nat) : Int) % 2)) % 2 = ((K : Int) * ((N - s : Nat) : Int)) % 2 := by
    have hq : ((N - s : Nat) : Int) = 2 * (((N - s : Nat) : Int) / 2) + ((N - s : Nat) : Int) % 2 := by omega
    conv => rhs; rw [hq, Int.mul_add]
    have h2 : ((K : Int) * (2 * (((N - s : Nat) : Int) / 2))) =
        2 * ((K : Int) * (((N - s : Nat) : Int) / 2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (K : Int) 2, Int.mul_assoc]
    rw [h2]
    omega
  rw [hmod, ← Int.natCast_mul]

/-- If `a + b` is odd then `a^2 + b^2 ≡ 1 (mod 4)` and `a^2 + b^2 ≥ 1`. -/
theorem gauss_normSq_mod4_of_odd_sum (a b : Int) (h : (a + b) % 2 = 1) :
    (a * a + b * b) % 4 = 1 ∧ 1 ≤ a * a + b * b := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  have hsq : ∀ t : Int, t * t = 4 * ((t / 2) * (t / 2) + (t / 2) * (t % 2)) + (t % 2) * (t % 2) := by
    intro t
    have ht : t = 2 * (t / 2) + t % 2 := by omega
    conv => lhs; rw [ht]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : (t % 2) * (2 * (t / 2)) = 2 * ((t / 2) * (t % 2)) := by
      rw [Int.mul_comm, Int.mul_assoc]
    have h2 : 2 * ((t / 2) * (2 * (t / 2))) = 4 * ((t / 2) * (t / 2)) := by
      rw [Int.mul_left_comm (t / 2) 2, ← Int.mul_assoc]; omega
    have h3 : 2 * ((t / 2) * (t % 2)) + (t % 2) * (2 * (t / 2)) = 4 * ((t / 2) * (t % 2)) := by
      rw [h1]; omega
    omega
  have hsqa := hsq a
  have hsqb := hsq b
  have hnn1 : 0 ≤ a * a := GaussInt.int_sq_nonneg a
  have hnn2 : 0 ≤ b * b := GaussInt.int_sq_nonneg b
  by_cases h1 : a % 2 = 0
  · have h2 : b % 2 = 1 := by omega
    rw [h1] at hsqa; rw [h2] at hsqb
    constructor <;> omega
  · have h1' : a % 2 = 1 := by omega
    have h2 : b % 2 = 0 := by omega
    rw [h1'] at hsqa; rw [h2] at hsqb
    constructor <;> omega

/-- If `a + b` is even then `a^2 + b^2 ≡ 0 or 2 (mod 4)` (hence even). -/
theorem gauss_normSq_mod4_of_even_sum (a b : Int) (h : (a + b) % 2 = 0) :
    (a * a + b * b) % 4 = 0 ∨ (a * a + b * b) % 4 = 2 := by
  have hsq : ∀ t : Int, t * t = 4 * ((t / 2) * (t / 2) + (t / 2) * (t % 2)) + (t % 2) * (t % 2) := by
    intro t
    have ht : t = 2 * (t / 2) + t % 2 := by omega
    conv => lhs; rw [ht]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : (t % 2) * (2 * (t / 2)) = 2 * ((t / 2) * (t % 2)) := by
      rw [Int.mul_comm, Int.mul_assoc]
    have h2 : 2 * ((t / 2) * (2 * (t / 2))) = 4 * ((t / 2) * (t / 2)) := by
      rw [Int.mul_left_comm (t / 2) 2, ← Int.mul_assoc]; omega
    have h3 : 2 * ((t / 2) * (t % 2)) + (t % 2) * (2 * (t / 2)) = 4 * ((t / 2) * (t % 2)) := by
      rw [h1]; omega
    omega
  have hsqa := hsq a
  have hsqb := hsq b
  by_cases h1 : a % 2 = 0
  · have h2 : b % 2 = 0 := by omega
    rw [h1] at hsqa; rw [h2] at hsqb
    left; omega
  · have h1' : a % 2 = 1 := by omega
    have h2 : b % 2 = 1 := by omega
    rw [h1'] at hsqa; rw [h2] at hsqb
    right; omega

/-- **Theorem T3a**: Odd overlap forces `|R|^2 ≡ 1 (mod 4)` and `|R|^2 ≥ 1`. -/
theorem odd_overlap_normSq_mod4 (N : Nat) (x y : Nat → Q4) (s : Nat) (hodd : (N - s) % 2 = 1) :
    (corrPos N x y s).normSq % 4 = 1 ∧ 1 ≤ (corrPos N x y s).normSq := by
  have hp := corrPos_lag_parity N x y s
  have h1 : ((corrPos N x y s).re + (corrPos N x y s).im) % 2 = 1 := by omega
  exact gauss_normSq_mod4_of_odd_sum _ _ h1

/-- **Theorem T3b**: Zero-lag cross-orthogonality is algebraically impossible for odd `N`. -/
theorem zero_lag_cross_nonorthogonal (N : Nat) (x y : Nat → Q4) (hodd : N % 2 = 1) :
    1 ≤ (corrPos N x y 0).normSq :=
  (odd_overlap_normSq_mod4 N x y 0 (by omega)).2

/-- **Theorem T3c**: Even overlap forces `|R|^2 ≡ 0 or 2 (mod 4)`. -/
theorem even_overlap_normSq_mod4 (N : Nat) (x y : Nat → Q4) (s : Nat) (heven : (N - s) % 2 = 0) :
    (corrPos N x y s).normSq % 4 = 0 ∨ (corrPos N x y s).normSq % 4 = 2 := by
  have hp := corrPos_lag_parity N x y s
  have h0 : ((corrPos N x y s).re + (corrPos N x y s).im) % 2 = 0 := by omega
  exact gauss_normSq_mod4_of_even_sum _ _ h0

/-- **Theorem T3d**: No Gaussian norm can satisfy `|R|^2 ≡ 3 (mod 4)`. -/
theorem no_s2s_mod4_eq3 (a b : Int) : (a * a + b * b) % 4 ≠ 3 := by
  by_cases h : (a + b) % 2 = 1
  · have := (gauss_normSq_mod4_of_odd_sum a b h).1; omega
  · have h0 : (a + b) % 2 = 0 := by omega
    have := gauss_normSq_mod4_of_even_sum a b h0
    rcases this with h1 | h2 <;> omega

/-- General prime-descent helper for `p ∈ {3, 7, 11, 23}`: `p ∣ a^2 + b^2 → p^2 ∣ a^2 + b^2`. -/
private theorem s2s_prime_mod_helper (p : Nat) (hp : 0 < p)
    (hres : ∀ r1 : Fin p, ∀ r2 : Fin p,
      (r1.val * r1.val + r2.val * r2.val) % p = 0 → r1.val = 0 ∧ r2.val = 0)
    (a b : Int) (hdvd : (a * a + b * b) % (p : Int) = 0) :
    (a * a + b * b) % ((p : Int) * p) = 0 := by
  let pi : Int := (p : Int)
  have hpi_pos : 0 < pi := Int.natCast_pos.mpr hp
  have hsq : ∀ t : Int,
      t * t = pi * (pi * ((t / pi) * (t / pi)) + 2 * (t / pi) * (t % pi)) + (t % pi) * (t % pi) := by
    intro t
    have ht : t = pi * (t / pi) + t % pi := (Int.mul_ediv_add_emod t pi).symm
    conv => lhs; rw [ht]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : (t % pi) * (pi * (t / pi)) = pi * ((t / pi) * (t % pi)) := by
      rw [Int.mul_comm, Int.mul_assoc]
    have h2 : pi * ((t / pi) * (pi * (t / pi))) = pi * (pi * ((t / pi) * (t / pi))) := by
      rw [Int.mul_left_comm (t / pi) pi]
    rw [h2, h1]
    have htwo : 2 * ((t / pi) * (t % pi)) = (t / pi) * (t % pi) + (t / pi) * (t % pi) := Int.two_mul _
    rw [htwo, Int.mul_add]
    omega
  have hsqa := hsq a
  have hsqb := hsq b
  have hmod : ((a % pi) * (a % pi) + (b % pi) * (b % pi)) % pi = 0 := by
    have hdecomp : a * a + b * b =
        pi * (pi * ((a / pi) * (a / pi)) + 2 * (a / pi) * (a % pi) +
             pi * ((b / pi) * (b / pi)) + 2 * (b / pi) * (b % pi)) +
        ((a % pi) * (a % pi) + (b % pi) * (b % pi)) := by
      rw [hsqa, hsqb]; simp only [Int.mul_add]; omega
    have hrem : (a * a + b * b) % pi = ((a % pi) * (a % pi) + (b % pi) * (b % pi)) % pi := by
      rw [hdecomp, Int.mul_add_emod_self_left]
    rw [← hrem]; exact hdvd
  have hr1nn : 0 ≤ a % pi := Int.emod_nonneg a (by omega)
  have hr2nn : 0 ≤ b % pi := Int.emod_nonneg b (by omega)
  have hr1lt : a % pi < pi := Int.emod_lt_of_pos a hpi_pos
  have hr2lt : b % pi < pi := Int.emod_lt_of_pos b hpi_pos
  have hca : ((a % pi).natAbs : Int) = a % pi := Int.natAbs_of_nonneg hr1nn
  have hcb : ((b % pi).natAbs : Int) = b % pi := Int.natAbs_of_nonneg hr2nn
  have hnat : ((a % pi).natAbs * (a % pi).natAbs + (b % pi).natAbs * (b % pi).natAbs) % p = 0 := by
    have hcast : ((((a % pi).natAbs * (a % pi).natAbs + (b % pi).natAbs * (b % pi).natAbs) % p : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hca, hcb]
      exact hmod
    exact Int.ofNat.inj hcast
  have hr1fin : (a % pi).natAbs < p := by omega
  have hr2fin : (b % pi).natAbs < p := by omega
  have ⟨hz1, hz2⟩ := hres ⟨(a % pi).natAbs, hr1fin⟩ ⟨(b % pi).natAbs, hr2fin⟩ hnat
  dsimp only at hz1 hz2
  have haz : a % pi = 0 := by rw [← hca, hz1]; rfl
  have hbz : b % pi = 0 := by rw [← hcb, hz2]; rfl
  rw [haz] at hsqa
  rw [hbz] at hsqb
  have hfinal : a * a + b * b = (pi * pi) * ((a / pi) * (a / pi) + (b / pi) * (b / pi)) := by
    rw [hsqa, hsqb]
    simp only [Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_assoc]
  rw [hfinal, Int.mul_emod_right]

theorem s2s_dvd3_imp_dvd9 (a b : Int) (h : (a * a + b * b) % 3 = 0) :
    (a * a + b * b) % 9 = 0 :=
  s2s_prime_mod_helper 3 (by decide) (by decide) a b h

theorem s2s_dvd7_imp_dvd49 (a b : Int) (h : (a * a + b * b) % 7 = 0) :
    (a * a + b * b) % 49 = 0 :=
  s2s_prime_mod_helper 7 (by decide) (by decide) a b h

theorem s2s_dvd11_imp_dvd121 (a b : Int) (h : (a * a + b * b) % 11 = 0) :
    (a * a + b * b) % 121 = 0 :=
  s2s_prime_mod_helper 11 (by decide) (by decide) a b h

theorem s2s_dvd23_imp_dvd529 (a b : Int) (h : (a * a + b * b) % 23 = 0) :
    (a * a + b * b) % 529 = 0 :=
  s2s_prime_mod_helper 23 (by decide) (by decide) a b h

/-- **Theorem T3e**: All forbidden peak integers in the `P70` ladder are unreachable by `|R|^2`. -/
theorem s2s_forbidden_values (a b : Int) :
    let m := a * a + b * b
    m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 7 ∧ m ≠ 11 ∧ m ≠ 12 ∧ m ≠ 14 ∧ m ≠ 15 ∧ m ≠ 19 ∧
    m ≠ 21 ∧ m ≠ 22 ∧ m ≠ 23 ∧ m ≠ 24 ∧ m ≠ 28 ∧ m ≠ 30 ∧ m ≠ 31 ∧ m ≠ 33 ∧
    m ≠ 35 ∧ m ≠ 42 ∧ m ≠ 43 ∧ m ≠ 44 ∧ m ≠ 46 ∧ m ≠ 47 ∧ m ≠ 48 ∧ m ≠ 51 := by
  have hm4 := no_s2s_mod4_eq3 a b
  have hm3 := s2s_dvd3_imp_dvd9 a b
  have hm7 := s2s_dvd7_imp_dvd49 a b
  have hm11 := s2s_dvd11_imp_dvd121 a b
  have hm23 := s2s_dvd23_imp_dvd529 a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h
  all_goals first
    | (rw [h] at hm4; exact hm4 (by decide))
    | (have h9 := hm3 (by rw [h]; decide); rw [h] at h9; exact absurd h9 (by decide))
    | (have h49 := hm7 (by rw [h]; decide); rw [h] at h49; exact absurd h49 (by decide))
    | (have h121 := hm11 (by rw [h]; decide); rw [h] at h121; exact absurd h121 (by decide))
    | (have h529 := hm23 (by rw [h]; decide); rw [h] at h529; exact absurd h529 (by decide))

/-- **Theorem T2a**: Odd-`K`, odd-`N` (`N ≥ 3`) QPSK Complementary Sets do not exist. -/
theorem odd_qpsk_no_gcs (K N : Nat) (x : Nat → Nat → Q4)
    (hK : K % 2 = 1) (hN : N % 2 = 1) (hN3 : 3 ≤ N) :
    ¬ (∀ s, 1 ≤ s → s < N → autoSum K N x s = 0) := by
  intro hgcs
  have h2 := hgcs 2 (by omega) (by omega)
  have hp := autoSum_parity K N x 2
  have hodd : (K * (N - 2)) % 2 = 1 := by
    rw [Nat.mul_mod, hK]
    have : (N - 2) % 2 = 1 := by omega
    rw [this]
  rw [h2] at hp
  simp only [GaussInt.zero_re, GaussInt.zero_im] at hp
  omega

/-- Helper: pairing consecutive lags in `sumRange (2 * m)` extracts lower bound `m` from odd-index terms. -/
private theorem sumRange_even_pair_lb (m : Nat) (f : Nat → Int)
    (hnn : ∀ i, i < 2 * m → 0 ≤ f i)
    (hodd_ge1 : ∀ j, j < m → 1 ≤ f (2 * j + 1)) :
    (m : Int) ≤ sumRange (2 * m) f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2]
    simp only [sumRange]
    have hih := ih (fun i hi => hnn i (by omega)) (fun j hj => hodd_ge1 j (by omega))
    have h0 := hnn (2 * m) (by omega)
    have h1 := hodd_ge1 m (by omega)
    omega

/-- **Theorem T2b**: Sharp Parseval Parity Energy Floor for odd `K`, odd `N`:
    `totalE K N x ≥ (K * (K - 1) / 2) * N^2 + (N - 1) / 2`. -/
theorem odd_qpsk_energy_floor (K N : Nat) (x : Nat → Nat → Q4)
    (hK : K % 2 = 1) (hN : N % 2 = 1) :
    ((K * (K - 1) / 2 : Nat) : Int) * (N * N) + ((N - 1) / 2 : Nat) ≤ totalE K N x := by
  rw [parseval_gcs_energy_identity]
  have hNsplit : N - 1 = 2 * ((N - 1) / 2) := by omega
  have hlb : (((N - 1) / 2 : Nat) : Int) ≤
      sumRange (2 * ((N - 1) / 2)) (fun s => (autoSum K N x (s + 1)).normSq) := by
    apply sumRange_even_pair_lb
    · intro i _
      exact GaussInt.normSq_nonneg _
    · intro j hj
      have hp := autoSum_parity K N x (2 * j + 2)
      have hodd : (K * (N - (2 * j + 2))) % 2 = 1 := by
        rw [Nat.mul_mod, hK]
        have : (N - (2 * j + 2)) % 2 = 1 := by omega
        rw [this]
      have hsumodd : ((autoSum K N x (2 * j + 2)).re + (autoSum K N x (2 * j + 2)).im) % 2 = 1 := by
        omega
      exact (gauss_normSq_mod4_of_odd_sum _ _ hsumodd).2
  rw [← hNsplit] at hlb
  omega

/-- **Theorem T2c**: Specialization to `K = 5` and odd `N`: `totalE 5 N x ≥ 10 * N^2 + (N - 1) / 2`. -/
theorem k5_odd_energy_floor (N : Nat) (x : Nat → Nat → Q4) (hN : N % 2 = 1) :
    10 * ((N : Int) * N) + ((N - 1) / 2 : Nat) ≤ totalE 5 N x := by
  have h := odd_qpsk_energy_floor 5 N x (by decide) hN
  simpa using h

/-- **Theorem T2d**: Even-energy parity: for `K = 5` and `N ≡ 1 (mod 4)`, `totalE 5 N x % 2 = 0`. -/
theorem k5_mod4_even_energy (N : Nat) (x : Nat → Nat → Q4) (hN : N % 4 = 1) :
    totalE 5 N x % 2 = 0 := by
  rw [parseval_gcs_energy_identity]
  have h10 : (((5 * (5 - 1) / 2 : Nat) : Int) * ((N : Int) * N)) % 2 = 0 := by
    have : ((5 * (5 - 1) / 2 : Nat) : Int) = 10 := by decide
    rw [this]; omega
  -- Pair consecutive lags s = 2j (odd shift 2j+1 -> even overlap -> normSq even) and
  -- s = 2j+1 (even shift 2j+2 -> odd overlap -> normSq odd), in groups of 4 since 4 ∣ N - 1!
  have h4 : N - 1 = 4 * ((N - 1) / 4) := by omega
  have hsum_even : ∀ m, 4 * m ≤ N - 1 →
      (sumRange (4 * m) (fun s => (autoSum 5 N x (s + 1)).normSq)) % 2 = 0 := by
    intro m hm
    induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      have hstep : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
      rw [hstep]
      simp only [sumRange]
      have hih := ih (by omega)
      have heven_norm : ∀ s, (N - s) % 2 = 0 → (autoSum 5 N x s).normSq % 2 = 0 := by
        intro s hs
        have hp := autoSum_parity 5 N x s
        have h0 : ((autoSum 5 N x s).re + (autoSum 5 N x s).im) % 2 = 0 := by
          have : (5 * (N - s)) % 2 = 0 := by omega
          omega
        unfold GaussInt.normSq
        rcases gauss_normSq_mod4_of_even_sum _ _ h0 with h1 | h2 <;> omega
      have hodd_norm : ∀ s, (N - s) % 2 = 1 → (autoSum 5 N x s).normSq % 2 = 1 := by
        intro s hs
        have hp := autoSum_parity 5 N x s
        have h1 : ((autoSum 5 N x s).re + (autoSum 5 N x s).im) % 2 = 1 := by
          have : (5 * (N - s)) % 2 = 1 := by omega
          omega
        unfold GaussInt.normSq
        have := (gauss_normSq_mod4_of_odd_sum _ _ h1).1
        omega
      have hq : N = 4 * (N / 4) + 1 := by clear ih hih heven_norm hodd_norm; omega
      have hqm : m < N / 4 := by clear ih hih heven_norm hodd_norm; omega
      have hev1 : (N - (4 * m + 1)) % 2 = 0 := by
        have h : N - (4 * m + 1) = 2 * (2 * (N / 4 - m)) := by clear ih hih heven_norm hodd_norm; omega
        rw [h]; exact Nat.mul_mod_right 2 _
      have hod1 : (N - (4 * m + 1 + 1)) % 2 = 1 := by
        have h : N - (4 * m + 1 + 1) = 2 * (2 * (N / 4 - m) - 1) + 1 := by clear ih hih heven_norm hodd_norm; omega
        rw [h]; exact Nat.mul_add_mod 2 _ 1
      have hev2 : (N - (4 * m + 1 + 1 + 1)) % 2 = 0 := by
        have h : N - (4 * m + 1 + 1 + 1) = 2 * (2 * (N / 4 - m) - 1) := by clear ih hih heven_norm hodd_norm; omega
        rw [h]; exact Nat.mul_mod_right 2 _
      have hod2 : (N - (4 * m + 1 + 1 + 1 + 1)) % 2 = 1 := by
        have h : N - (4 * m + 1 + 1 + 1 + 1) = 2 * (2 * (N / 4 - m) - 2) + 1 := by clear ih hih heven_norm hodd_norm; omega
        rw [h]; exact Nat.mul_add_mod 2 _ 1
      have t0 := heven_norm (4 * m + 1) hev1
      have t1 := hodd_norm (4 * m + 1 + 1) hod1
      have t2 := heven_norm (4 * m + 1 + 1 + 1) hev2
      have t3 := hodd_norm (4 * m + 1 + 1 + 1 + 1) hod2
      have hsum_mod :
          (sumRange (4 * m) (fun s => (autoSum 5 N x (s + 1)).normSq) +
           (autoSum 5 N x (4 * m + 1)).normSq +
           (autoSum 5 N x (4 * m + 1 + 1)).normSq +
           (autoSum 5 N x (4 * m + 1 + 1 + 1)).normSq +
           (autoSum 5 N x (4 * m + 1 + 1 + 1 + 1)).normSq) % 2 = 0 := by
        omega
      exact hsum_mod
  have hs := hsum_even ((N - 1) / 4) (by omega)
  rw [← h4] at hs
  omega

/-! ## 6. Theorem T4: Exact Planar Binary Decomposition & 1,920x Symmetry Invariance -/

def binCorrPos (N : Nat) (u v : Nat → Int) (s : Nat) : Int :=
  sumRange (N - s) (fun t => u (t + s) * v t)

/-- **Theorem T4a (Real Part)**: `2 Re(R_{x,y}(s)) = R_{u_x,u_y}(s) + R_{v_x,v_y}(s)`. -/
theorem planar_binary_decomposition_re (N : Nat) (x y : Nat → Q4) (s : Nat) :
    2 * (corrPos N x y s).re =
    binCorrPos N (fun t => (x t).planarU) (fun t => (y t).planarU) s +
    binCorrPos N (fun t => (x t).planarV) (fun t => (y t).planarV) s := by
  unfold corrPos binCorrPos
  rw [sumRangeG_re, ← sumRange_mul_left, ← sumRange_add]
  apply sumRange_congr
  intro t _
  exact Q4.planar_product_re (x (t + s)) (y t)

/-- **Theorem T4b (Imaginary Part)**: `2 Im(R_{x,y}(s)) = R_{v_x,u_y}(s) - R_{u_x,v_y}(s)`. -/
theorem planar_binary_decomposition_im (N : Nat) (x y : Nat → Q4) (s : Nat) :
    2 * (corrPos N x y s).im =
    binCorrPos N (fun t => (x t).planarV) (fun t => (y t).planarU) s -
    binCorrPos N (fun t => (x t).planarU) (fun t => (y t).planarV) s := by
  unfold corrPos binCorrPos
  rw [sumRangeG_im, ← sumRange_mul_left, ← sumRange_sub]
  apply sumRange_congr
  intro t _
  exact Q4.planar_product_im (x (t + s)) (y t)

/-- Symmetry 1: Per-row global phase shift `x a t ↦ Q4.add (phi a) (x a t)`. -/
def rowPhaseShift (phi : Nat → Q4) (x : Nat → Nat → Q4) : Nat → Nat → Q4 :=
  fun a t => Q4.add (phi a) (x a t)

/-- Symmetry 2: Simultaneous linear `Z_4`-chirp modulation `x a t ↦ Q4.add (x a t) (Q4.ofMod4 (c * t))`. -/
def linearChirp (c : Nat) (x : Nat → Nat → Q4) : Nat → Nat → Q4 :=
  fun a t => Q4.add (x a t) (Q4.ofMod4 (c * t))

/-- Symmetry 3: Simultaneous complex conjugation `x a t ↦ Q4.neg (x a t)`. -/
def conjCodebook (x : Nat → Nat → Q4) : Nat → Nat → Q4 :=
  fun a t => Q4.neg (x a t)

/-- Symmetry 4: Simultaneous sequence reversal with row-0 re-normalization. -/
def revCodebook (N : Nat) (x : Nat → Nat → Q4) : Nat → Nat → Q4 :=
  fun a t => Q4.sub (x a (N - 1 - t)) (x a (N - 1))

/-- Symmetry 5: Channel permutation `x a t ↦ x (π a) t`. -/
def permCodebook (pi : Nat → Nat) (x : Nat → Nat → Q4) : Nat → Nat → Q4 :=
  fun a t => x (pi a) t

theorem rowPhaseShift_corrPos_normSq (N : Nat) (phi : Nat → Q4) (x : Nat → Nat → Q4) (a b s : Nat) :
    (corrPos N (rowPhaseShift phi x a) (rowPhaseShift phi x b) s).normSq =
    (corrPos N (x a) (x b) s).normSq := by
  have hfactor : corrPos N (rowPhaseShift phi x a) (rowPhaseShift phi x b) s =
      ((phi a).toGauss * (phi b).toGauss.conj) * corrPos N (x a) (x b) s := by
    unfold corrPos rowPhaseShift
    rw [sumRangeG_mul_left]
    apply sumRangeG_congr
    intro t _
    rw [Q4.toGauss_add, Q4.toGauss_add, GaussInt.conj_mul]
    -- Rearrange (pa * x1) * (pb* * x2*) = (pa * pb*) * (x1 * x2*)
    rw [GaussInt.mul_assoc, GaussInt.mul_assoc]
    congr 1
    rw [← GaussInt.mul_assoc, GaussInt.mul_comm (x a (t + s)).toGauss, GaussInt.mul_assoc]
  rw [hfactor, GaussInt.normSq_mul, GaussInt.normSq_mul, GaussInt.normSq_conj,
      Q4.normSq_eq_one, Q4.normSq_eq_one]
  omega

theorem rowPhaseShift_corrNeg_normSq (N : Nat) (phi : Nat → Q4) (x : Nat → Nat → Q4) (a b s : Nat) :
    (corrNeg N (rowPhaseShift phi x a) (rowPhaseShift phi x b) s).normSq =
    (corrNeg N (x a) (x b) s).normSq := by
  rw [corrNeg_normSq, corrNeg_normSq, rowPhaseShift_corrPos_normSq]

/-- **Theorem T4c**: Per-row global phase shift preserves the entire event list and `(M, C, E)`. -/
theorem rowPhaseShift_preserves_score (K N : Nat) (phi : Nat → Q4) (x : Nat → Nat → Q4) :
    scoreTriple K N (rowPhaseShift phi x) = scoreTriple K N x := by
  have hev : allEventNormSqs K N (rowPhaseShift phi x) = allEventNormSqs K N x := by
    unfold allEventNormSqs
    dsimp only
    congr 1
    · apply congrArg (List.flatMap · (List.range K))
      funext a
      apply congrArg (List.map · (List.range (N - 1)))
      funext s
      exact rowPhaseShift_corrPos_normSq N phi x a a (s + 1)
    · apply congrArg (List.flatMap · (List.range K))
      funext a
      apply congrArg (List.flatMap · (List.range K))
      funext b
      by_cases h : a < b
      · simp only [h, ↓reduceIte]
        rw [rowPhaseShift_corrPos_normSq N phi x a b 0]
        congr 1
        apply congrArg (List.flatMap · (List.range (N - 1)))
        funext s
        rw [rowPhaseShift_corrPos_normSq N phi x a b (s + 1),
            rowPhaseShift_corrNeg_normSq N phi x a b (s + 1)]
      · simp [h]
  unfold scoreTriple
  rw [hev]

private theorem q4_chirp_cancel (x1 x2 ct cs : Q4) :
    (Q4.add x1 (Q4.add ct cs)).toGauss * (Q4.add x2 ct).toGauss.conj =
    cs.toGauss * (x1.toGauss * x2.toGauss.conj) := by
  cases x1 <;> cases x2 <;> cases ct <;> cases cs <;> rfl

theorem linearChirp_corrPos_normSq (N c : Nat) (x : Nat → Nat → Q4) (a b s : Nat) :
    (corrPos N (linearChirp c x a) (linearChirp c x b) s).normSq =
    (corrPos N (x a) (x b) s).normSq := by
  have hfactor : corrPos N (linearChirp c x a) (linearChirp c x b) s =
      (Q4.ofMod4 (c * s)).toGauss * corrPos N (x a) (x b) s := by
    unfold corrPos linearChirp
    rw [sumRangeG_mul_left]
    apply sumRangeG_congr
    intro t _
    have hct : c * (t + s) = c * t + c * s := Nat.mul_add c t s
    rw [hct, Q4.ofMod4_add]
    exact q4_chirp_cancel (x a (t + s)) (x b t) (Q4.ofMod4 (c * t)) (Q4.ofMod4 (c * s))
  rw [hfactor, GaussInt.normSq_mul, Q4.normSq_eq_one]
  omega

theorem linearChirp_corrNeg_normSq (N c : Nat) (x : Nat → Nat → Q4) (a b s : Nat) :
    (corrNeg N (linearChirp c x a) (linearChirp c x b) s).normSq =
    (corrNeg N (x a) (x b) s).normSq := by
  rw [corrNeg_normSq, corrNeg_normSq, linearChirp_corrPos_normSq]

/-- **Theorem T4d**: Simultaneous linear `Z_4`-chirp modulation preserves `(M, C, E)`. -/
theorem linearChirp_preserves_score (K N c : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N (linearChirp c x) = scoreTriple K N x := by
  have hev : allEventNormSqs K N (linearChirp c x) = allEventNormSqs K N x := by
    unfold allEventNormSqs
    dsimp only
    congr 1
    · apply congrArg (List.flatMap · (List.range K))
      funext a
      apply congrArg (List.map · (List.range (N - 1)))
      funext s
      exact linearChirp_corrPos_normSq N c x a a (s + 1)
    · apply congrArg (List.flatMap · (List.range K))
      funext a
      apply congrArg (List.flatMap · (List.range K))
      funext b
      by_cases h : a < b
      · simp only [h, ↓reduceIte]
        rw [linearChirp_corrPos_normSq N c x a b 0]
        congr 1
        apply congrArg (List.flatMap · (List.range (N - 1)))
        funext s
        rw [linearChirp_corrPos_normSq N c x a b (s + 1),
            linearChirp_corrNeg_normSq N c x a b (s + 1)]
      · simp [h]
  unfold scoreTriple
  rw [hev]

theorem conjCodebook_corrPos_normSq (N : Nat) (x : Nat → Nat → Q4) (a b s : Nat) :
    (corrPos N (conjCodebook x a) (conjCodebook x b) s).normSq =
    (corrPos N (x a) (x b) s).normSq := by
  have hconj : corrPos N (conjCodebook x a) (conjCodebook x b) s =
      (corrPos N (x a) (x b) s).conj := by
    unfold corrPos conjCodebook
    rw [sumRangeG_conj]
    apply sumRangeG_congr
    intro t _
    rw [Q4.toGauss_neg, Q4.toGauss_neg, GaussInt.conj_mul]
  rw [hconj, GaussInt.normSq_conj]

theorem conjCodebook_corrNeg_normSq (N : Nat) (x : Nat → Nat → Q4) (a b s : Nat) :
    (corrNeg N (conjCodebook x a) (conjCodebook x b) s).normSq =
    (corrNeg N (x a) (x b) s).normSq := by
  rw [corrNeg_normSq, corrNeg_normSq, conjCodebook_corrPos_normSq]

/-- **Theorem T4e**: Simultaneous complex conjugation preserves `(M, C, E)`. -/
theorem conjCodebook_preserves_score (K N : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N (conjCodebook x) = scoreTriple K N x := by
  have hev : allEventNormSqs K N (conjCodebook x) = allEventNormSqs K N x := by
    unfold allEventNormSqs
    dsimp only
    congr 1
    · apply congrArg (List.flatMap · (List.range K))
      funext a
      apply congrArg (List.map · (List.range (N - 1)))
      funext s
      exact conjCodebook_corrPos_normSq N x a a (s + 1)
    · apply congrArg (List.flatMap · (List.range K))
      funext a
      apply congrArg (List.flatMap · (List.range K))
      funext b
      by_cases h : a < b
      · simp only [h, ↓reduceIte]
        rw [conjCodebook_corrPos_normSq N x a b 0]
        congr 1
        apply congrArg (List.flatMap · (List.range (N - 1)))
        funext s
        rw [conjCodebook_corrPos_normSq N x a b (s + 1),
            conjCodebook_corrNeg_normSq N x a b (s + 1)]
      · simp [h]
  unfold scoreTriple
  rw [hev]

/-! ### Multiset / Permutation Invariance of `(M, C, E)` -/

private theorem foldl_add_shift (l : List Int) (init : Int) :
    l.foldl (fun acc v => acc + v) init = init + l.foldl (fun acc v => acc + v) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + h), ih (0 + h)]
    omega

private theorem listSumInt_perm {l1 l2 : List Int} (h : l1.Perm l2) :
    listSumInt l1 = listSumInt l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    unfold listSumInt at ih ⊢
    simp only [List.foldl_cons]
    rw [foldl_add_shift _ (0 + x), foldl_add_shift _ (0 + x), ih]
  | swap x y l =>
    unfold listSumInt
    simp only [List.foldl_cons]
    rw [foldl_add_shift _ (0 + y + x), foldl_add_shift _ (0 + x + y)]
    omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem foldl_count_shift (target : Int) (l : List Int) (init : Nat) :
    l.foldl (fun acc v => if v = target then acc + 1 else acc) init =
    init + l.foldl (fun acc v => if v = target then acc + 1 else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons]
    by_cases heq : h = target
    · simp only [heq, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [heq, ↓reduceIte]
      exact ih init

private theorem listCountEq_perm (target : Int) {l1 l2 : List Int} (h : l1.Perm l2) :
    listCountEq target l1 = listCountEq target l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    unfold listCountEq at ih ⊢
    simp only [List.foldl_cons]
    by_cases heq : x = target
    · simp only [heq, ↓reduceIte]
      rw [foldl_count_shift target _ 1, foldl_count_shift target _ 1, ih]
    · simp only [heq, ↓reduceIte]
      exact ih
  | swap x y l =>
    unfold listCountEq
    simp only [List.foldl_cons]
    by_cases hx : x = target <;> by_cases hy : y = target
    · simp only [hx, hy, ↓reduceIte]
    · simp only [hx, hy, ↓reduceIte]
    · simp only [hx, hy, ↓reduceIte]
    · simp only [hx, hy, ↓reduceIte]
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem listMaxInt_perm_nonneg {l1 l2 : List Int} (h : l1.Perm l2)
    (hnn : ∀ v, v ∈ l1 → 0 ≤ v) :
    listMaxInt l1 = listMaxInt l2 := by
  have hfold_eq : ∀ (l : List Int), (∀ v, v ∈ l → 0 ≤ v) →
      listMaxInt l = l.foldl (fun acc v => if v > acc then v else acc) 0 := by
    intro l hl
    cases l with
    | nil => rfl
    | cons x t =>
      unfold listMaxInt
      simp only [List.foldl_cons]
      have hx : 0 ≤ x := hl x (List.Mem.head t)
      by_cases hgt : x > 0
      · simp [hgt]
      · have hx0 : x = 0 := by omega
        subst hx0
        simp
  have hnn2 : ∀ v, v ∈ l2 → 0 ≤ v := fun v hv => hnn v (h.mem_iff.mpr hv)
  rw [hfold_eq l1 hnn, hfold_eq l2 hnn2]
  clear hnn hnn2 hfold_eq
  have haux : ∀ {a b : List Int}, a.Perm b → ∀ init : Int,
      a.foldl (fun acc v => if v > acc then v else acc) init =
      b.foldl (fun acc v => if v > acc then v else acc) init := by
    intro a b hp
    induction hp with
    | nil => intro _; rfl
    | cons x _ ih =>
      intro init
      simp only [List.foldl_cons]
      exact ih _
    | swap x y l =>
      intro init
      simp only [List.foldl_cons]
      have hcomm : (if x > (if y > init then y else init) then x else (if y > init then y else init)) =
          (if y > (if x > init then x else init) then y else (if x > init then x else init)) := by
        by_cases h1 : y > init <;> by_cases h2 : x > init <;> by_cases h3 : x > y <;> by_cases h4 : y > x <;> simp [h1, h2, h3, h4] <;> omega
      rw [hcomm]
    | trans _ _ ih1 ih2 =>
      intro init
      exact Eq.trans (ih1 init) (ih2 init)
  exact haux h 0

private theorem allEventNormSqs_nonneg (K N : Nat) (x : Nat → Nat → Q4) :
    ∀ v, v ∈ allEventNormSqs K N x → 0 ≤ v := by
  intro v hv
  unfold allEventNormSqs at hv
  rw [List.mem_append] at hv
  rcases hv with hauto | hcross
  · rw [List.mem_flatMap] at hauto
    rcases hauto with ⟨a, _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨s, _, rfl⟩
    exact GaussInt.normSq_nonneg _
  · rw [List.mem_flatMap] at hcross
    rcases hcross with ⟨a, _, hb⟩
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨b, _, hif⟩
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, List.mem_append, List.mem_singleton, List.mem_flatMap] at hif
      rcases hif with rfl | ⟨s, _, hpair⟩
      · exact GaussInt.normSq_nonneg _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl <;> exact GaussInt.normSq_nonneg _
    · simp [hab] at hif

private theorem scoreTriple_of_perm {K N : Nat} {x y : Nat → Nat → Q4}
    (hp : (allEventNormSqs K N x).Perm (allEventNormSqs K N y)) :
    scoreTriple K N x = scoreTriple K N y := by
  unfold scoreTriple
  dsimp only
  have hm := listMaxInt_perm_nonneg hp (allEventNormSqs_nonneg K N x)
  have hc := listCountEq_perm (listMaxInt (allEventNormSqs K N y)) hp
  have he := listSumInt_perm hp
  rw [hm, hc, he]

private theorem q4_rev_factor (x1 x2 q1 q2 : Q4) :
    (Q4.sub x1 q1).toGauss * (Q4.sub x2 q2).toGauss.conj =
    (q1.toGauss.conj * q2.toGauss) * (x1.toGauss * x2.toGauss.conj) := by
  cases x1 <;> cases x2 <;> cases q1 <;> cases q2 <;> rfl

theorem revCodebook_corrPos_normSq (N : Nat) (x : Nat → Nat → Q4) (a b s : Nat) (hs : s ≤ N) :
    (corrPos N (revCodebook N x a) (revCodebook N x b) s).normSq =
    (corrNeg N (x a) (x b) s).normSq := by
  have hfactor : corrPos N (revCodebook N x a) (revCodebook N x b) s =
      ((x a (N - 1)).toGauss.conj * (x b (N - 1)).toGauss) * corrNeg N (x a) (x b) s := by
    unfold corrPos corrNeg revCodebook
    rw [← sumRangeG_reverse (N - s) (fun t =>
      (Q4.sub (x a (N - 1 - (t + s))) (x a (N - 1))).toGauss *
      (Q4.sub (x b (N - 1 - t)) (x b (N - 1))).toGauss.conj)]
    rw [sumRangeG_mul_left]
    apply sumRangeG_congr
    intro t ht
    have h1 : N - 1 - (N - s - 1 - t + s) = t := by omega
    have h2 : N - 1 - (N - s - 1 - t) = t + s := by omega
    rw [h1, h2]
    exact q4_rev_factor (x a t) (x b (t + s)) (x a (N - 1)) (x b (N - 1))
  rw [hfactor, GaussInt.normSq_mul, GaussInt.normSq_mul, GaussInt.normSq_conj,
      Q4.normSq_eq_one, Q4.normSq_eq_one]
  omega

theorem revCodebook_corrNeg_normSq (N : Nat) (x : Nat → Nat → Q4) (a b s : Nat) (hs : s ≤ N) :
    (corrNeg N (revCodebook N x a) (revCodebook N x b) s).normSq =
    (corrPos N (x a) (x b) s).normSq := by
  rw [corrNeg_normSq, revCodebook_corrPos_normSq N x b a s hs, corrNeg_normSq]

/-- **Theorem T4f**: Simultaneous sequence reversal (with row-0 re-normalization) preserves `(M, C, E)`. -/
theorem revCodebook_preserves_score (K N : Nat) (x : Nat → Nat → Q4) :
    scoreTriple K N (revCodebook N x) = scoreTriple K N x := by
  apply scoreTriple_of_perm
  unfold allEventNormSqs
  apply List.Perm.append
  · -- Auto events are identical pointwise
    have hauto :
        ((List.range K).flatMap fun a =>
          (List.range (N - 1)).map fun s => (corrPos N (revCodebook N x a) (revCodebook N x a) (s + 1)).normSq) =
        ((List.range K).flatMap fun a =>
          (List.range (N - 1)).map fun s => (corrPos N (x a) (x a) (s + 1)).normSq) := by
      congr 1; funext a
      apply List.map_congr_left
      intro s hs
      rw [List.mem_range] at hs
      rw [revCodebook_corrPos_normSq N x a a (s + 1) (by omega), corrNeg_normSq]
    rw [hauto]
  · -- Cross events swap [pos, neg] <-> [neg, pos] on each nonzero lag
    have hflatPerm : ∀ {α β : Type} (l : List α) (f g : α → List β),
        (∀ a, a ∈ l → (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g) := by
      intro α β l f g hfg
      induction l with
      | nil => exact List.Perm.nil
      | cons h t ih =>
        simp only [List.flatMap_cons]
        exact List.Perm.append (hfg h (List.Mem.head t)) (ih (fun a ha => hfg a (List.Mem.tail h ha)))
    apply hflatPerm
    intro a _
    apply hflatPerm
    intro b _
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      apply List.Perm.append
      · have h0 : (corrPos N (revCodebook N x a) (revCodebook N x b) 0).normSq =
            (corrPos N (x a) (x b) 0).normSq := by
          rw [revCodebook_corrPos_normSq N x a b 0 (Nat.zero_le N)]
          unfold corrNeg corrPos
          simp only [Nat.add_zero]
        rw [h0]
      · apply hflatPerm
        intro s hs
        rw [List.mem_range] at hs
        rw [revCodebook_corrPos_normSq N x a b (s + 1) (by omega),
            revCodebook_corrNeg_normSq N x a b (s + 1) (by omega)]
        exact List.Perm.swap _ _ []
    · simp [hab]

/-- Helper: flattening over a permuted list yields a permuted result. -/
private theorem flatMap_perm_list {α β : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → List β) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (List.Perm.refl _) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append (List.perm_append_comm) (List.Perm.refl _)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

/-- **Theorem T4g**: Any channel permutation `π` on `[0, K)` preserves `(M, C, E)`. -/
theorem permCodebook_preserves_score (K N : Nat) (pi : Nat → Nat) (x : Nat → Nat → Q4)
    (hperm : ((List.range K).map pi).Perm (List.range K)) :
    scoreTriple K N (permCodebook pi x) = scoreTriple K N x := by
  -- Helper: adjacent channel swap preserves allEventNormSqs up to List.Perm, and general bijection
  -- preserves both auto-list and unordered-pair cross-list up to List.Perm!
  -- Here we prove directly using unordered pair bijection on cross-events + hperm on auto-events!
  apply scoreTriple_of_perm
  unfold allEventNormSqs
  apply List.Perm.append
  · -- Auto list: flatMap over range K of (f ∘ pi) = flatMap over (range K).map pi of f ~ flatMap over range K of f
    have hmap :
        ((List.range K).flatMap fun a =>
          (List.range (N - 1)).map fun s => (corrPos N (permCodebook pi x a) (permCodebook pi x a) (s + 1)).normSq) =
        (((List.range K).map pi).flatMap fun a =>
          (List.range (N - 1)).map fun s => (corrPos N (x a) (x a) (s + 1)).normSq) := by
      rw [List.flatMap_map]; rfl
    rw [hmap]
    exact flatMap_perm_list hperm _
  · -- Cross list: for any channel pair (a, b), pairEvents x a b ~ pairEvents x b a
    let pairEv : (Nat → Nat → Q4) → Nat → Nat → List Int := fun y a b =>
      [(corrPos N (y a) (y b) 0).normSq] ++
      (List.range (N - 1)).flatMap fun s =>
        [(corrPos N (y a) (y b) (s + 1)).normSq, (corrNeg N (y a) (y b) (s + 1)).normSq]
    have hpairSymm : ∀ a b, (pairEv x a b).Perm (pairEv x b a) := by
      intro a b
      dsimp only [pairEv]
      apply List.Perm.append
      · have h0 : (corrPos N (x a) (x b) 0).normSq = (corrPos N (x b) (x a) 0).normSq := by
          have := corrNeg_normSq N (x a) (x b) 0
          unfold corrNeg corrPos at this
          unfold corrPos
          simpa using this
        rw [h0]
      · have hflat : ∀ (l : List Nat) (f g : Nat → List Int),
            (∀ s, s ∈ l → (f s).Perm (g s)) → (l.flatMap f).Perm (l.flatMap g) := by
          intro l f g hfg
          induction l with
          | nil => exact List.Perm.nil
          | cons h t ih =>
            simp only [List.flatMap_cons]
            exact List.Perm.append (hfg h (List.Mem.head t)) (ih (fun s hs => hfg s (List.Mem.tail h hs)))
        apply hflat
        intro s _
        rw [corrNeg_normSq N (x a) (x b) (s + 1), corrNeg_normSq N (x b) (x a) (s + 1)]
        exact List.Perm.swap _ _ []
    -- Constructive permutation via exact `listCountEq` equality (zero BEq / Classical.choice!)
    have hcount_append : ∀ (v : Int) (l1 l2 : List Int),
        listCountEq v (l1 ++ l2) = listCountEq v l1 + listCountEq v l2 := by
      intro v l1 l2
      unfold listCountEq
      rw [List.foldl_append, foldl_count_shift]
    have hcount_mem : ∀ (v : Int) (l : List Int), 0 < listCountEq v l → v ∈ l := by
      intro v l
      induction l with
      | nil => intro h; simp [listCountEq] at h
      | cons h t ih =>
        intro hpos
        unfold listCountEq at hpos
        simp only [List.foldl_cons] at hpos
        by_cases heq : h = v
        · subst heq; exact List.Mem.head t
        · simp only [heq, ↓reduceIte] at hpos
          exact List.Mem.tail h (ih hpos)
    have hperm_of_count : ∀ (l1 l2 : List Int), (∀ v, listCountEq v l1 = listCountEq v l2) → l1.Perm l2 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 hc
        cases l2 with
        | nil => exact List.Perm.nil
        | cons y ys =>
          have hy := hc y
          unfold listCountEq at hy
          simp only [List.foldl_nil, List.foldl_cons, ↓reduceIte] at hy
          rw [foldl_count_shift y ys 1] at hy
          exfalso; omega
      | cons x xs ih =>
        intro l2 hc
        have hxpos : 0 < listCountEq x l2 := by
          rw [← hc x]
          unfold listCountEq
          simp only [List.foldl_cons, ↓reduceIte]
          rw [foldl_count_shift x xs 1]
          omega
        have hxmem : x ∈ l2 := hcount_mem x l2 hxpos
        have hsplit : ∃ pre post, l2 = pre ++ x :: post := List.append_of_mem hxmem
        rcases hsplit with ⟨pre, post, rfl⟩
        have hstep : (x :: (pre ++ post)).Perm (pre ++ x :: post) := List.perm_middle.symm
        have hc' : ∀ v, listCountEq v xs = listCountEq v (pre ++ post) := by
          intro v
          have h1 := hc v
          have h2 := listCountEq_perm v hstep
          rw [← h2] at h1
          unfold listCountEq at h1
          simp only [List.foldl_cons] at h1
          by_cases heq : x = v
          · simp only [heq, ↓reduceIte] at h1
            rw [foldl_count_shift v xs 1, foldl_count_shift v (pre ++ post) 1] at h1
            change listCountEq v xs = listCountEq v (pre ++ post)
            unfold listCountEq
            omega
          · simp only [heq, ↓reduceIte] at h1
            exact h1
        exact (List.Perm.cons x (ih (pre ++ post) hc')).trans hstep
    apply hperm_of_count
    intro v
    -- Show 2 * listCountEq v (crossList (permCodebook pi x)) = 2 * listCountEq v (crossList x)
    let crossOf : (Nat → Nat → Q4) → List Int := fun y =>
      (List.range K).flatMap fun a =>
        (List.range K).flatMap fun b => if a < b then pairEv y a b else []
    let offDiagOf : (Nat → Nat → Q4) → List Int := fun y =>
      (List.range K).flatMap fun a =>
        (List.range K).flatMap fun b => if a ≠ b then pairEv y a b else []
    have hcount_flatMap : ∀ {α : Type} (l : List α) (f : α → List Int),
        listCountEq v (l.flatMap f) = (l.map (fun a => listCountEq v (f a))).sum := by
      intro α l f
      induction l with
      | nil => rfl
      | cons h t ih => simp [List.flatMap_cons, hcount_append, ih]
    have hcount_perm_sum : ∀ {α : Type} {l1 l2 : List α}, l1.Perm l2 → ∀ (f : α → Nat),
        (l1.map f).sum = (l2.map f).sum := by
      intro α l1 l2 hp f
      have hsum_perm : ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum := by
        intro a b hpm
        induction hpm with
        | nil => rfl
        | cons x _ ih => simp [ih]
        | swap x y l => simp; omega
        | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
      exact hsum_perm (hp.map f)
    have hsum_add : ∀ {α : Type} (l : List α) (f g : α → Nat),
        (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
      intro α l f g
      induction l with
      | nil => rfl
      | cons h t ih => simp [ih]; omega
    have hsum_swap : ∀ {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat),
        (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
        (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
      intro α β la lb f
      induction la with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        induction lb with
        | nil => rfl
        | cons b tb ihb =>
          simp only [List.map_cons, List.sum_cons]
          omega
      | cons a ta iha =>
        simp only [List.map_cons, List.sum_cons, iha]
        rw [← hsum_add]
    have hdouble : ∀ y : Nat → Nat → Q4,
        (∀ a b, (pairEv y a b).Perm (pairEv y b a)) →
        listCountEq v (offDiagOf y) = 2 * listCountEq v (crossOf y) := by
      intro y hsym
      dsimp only [offDiagOf, crossOf]
      rw [hcount_flatMap, hcount_flatMap]
      have hinner : ∀ a,
          listCountEq v ((List.range K).flatMap fun b => if a ≠ b then pairEv y a b else []) =
          ((List.range K).map fun b => if a < b then listCountEq v (pairEv y a b) else 0).sum +
          ((List.range K).map fun b => if b < a then listCountEq v (pairEv y a b) else 0).sum := by
        intro a
        rw [hcount_flatMap, ← hsum_add]
        congr 1
        apply List.map_congr_left
        intro b _
        by_cases h1 : a < b
        · have hne : a ≠ b := by omega
          have h2 : ¬(b < a) := by omega
          simp [h1, hne, h2]
        · by_cases h2 : b < a
          · have hne : a ≠ b := by omega
            simp [h1, hne, h2]
          · have heq : a = b := by omega
            simp [heq, listCountEq]
      have h1 : ((List.range K).map (fun a =>
          listCountEq v ((List.range K).flatMap fun b => if a ≠ b then pairEv y a b else []))).sum =
          ((List.range K).map (fun a =>
            ((List.range K).map fun b => if a < b then listCountEq v (pairEv y a b) else 0).sum)).sum +
          ((List.range K).map (fun a =>
            ((List.range K).map fun b => if b < a then listCountEq v (pairEv y a b) else 0).sum)).sum := by
        rw [← hsum_add]
        congr 1; apply List.map_congr_left; intro a _; exact hinner a
      rw [h1]
      have h2 : ((List.range K).map (fun a =>
            ((List.range K).map fun b => if b < a then listCountEq v (pairEv y a b) else 0).sum)).sum =
          ((List.range K).map (fun a =>
            ((List.range K).map fun b => if a < b then listCountEq v (pairEv y a b) else 0).sum)).sum := by
        rw [hsum_swap]
        congr 1; apply List.map_congr_left; intro b _
        congr 1; apply List.map_congr_left; intro a _
        by_cases hlt : b < a
        · simp only [hlt, ↓reduceIte]
          exact listCountEq_perm v (hsym a b)
        · simp [hlt]
      rw [h2]
      have hcross_eq : ((List.range K).map (fun a =>
          listCountEq v ((List.range K).flatMap fun b => if a < b then pairEv y a b else []))).sum =
          ((List.range K).map (fun a =>
            ((List.range K).map fun b => if a < b then listCountEq v (pairEv y a b) else 0).sum)).sum := by
        congr 1; apply List.map_congr_left; intro a _
        rw [hcount_flatMap]
        congr 1; apply List.map_congr_left; intro b _
        by_cases hlt : a < b <;> simp [hlt, listCountEq]
      rw [hcross_eq]
      omega
    -- Constructive Nodup for List.range K (zero Classical.choice!)
    have hnodup_range_c : ∀ m : Nat, (List.range m).Nodup := by
      intro m
      induction m with
      | zero => exact List.Pairwise.nil
      | succ m ihm =>
        rw [List.range_succ, List.nodup_append]
        refine ⟨ihm, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, ?_⟩
        intro a ha b hb
        rw [List.mem_range] at ha
        rw [List.mem_singleton] at hb
        omega
    have hnodup : ((List.range K).map pi).Nodup := hperm.nodup_iff.mpr (hnodup_range_c K)
    have hnodup_inj : ∀ (l : List Nat), (l.map pi).Nodup → ∀ a b, a ∈ l → b ∈ l → pi a = pi b → a = b := by
      intro l
      induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons h t ih =>
        intro hnd a b ha hb hpab
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hnotmem, hndt⟩
        rw [List.mem_cons] at ha hb
        rcases ha with rfl | hat <;> rcases hb with rfl | hbt
        · rfl
        · exfalso; exact hnotmem (hpab ▸ List.mem_map_of_mem hbt)
        · exfalso; exact hnotmem (hpab.symm ▸ List.mem_map_of_mem hat)
        · exact ih hndt a b hat hbt hpab
    have hinj : ∀ a b, a < K → b < K → pi a = pi b → a = b := fun a b ha hb =>
      hnodup_inj (List.range K) hnodup a b (List.mem_range.mpr ha) (List.mem_range.mpr hb)
    have hoff_eq : listCountEq v (offDiagOf (permCodebook pi x)) = listCountEq v (offDiagOf x) := by
      dsimp only [offDiagOf]
      rw [hcount_flatMap, hcount_flatMap]
      have h1 : ((List.range K).map (fun a =>
          listCountEq v ((List.range K).flatMap fun b => if a ≠ b then pairEv (permCodebook pi x) a b else []))).sum =
          ((List.range K).map (fun a =>
            ((List.range K).map fun b => if pi a ≠ pi b then listCountEq v (pairEv x (pi a) (pi b)) else 0).sum)).sum := by
        congr 1; apply List.map_congr_left; intro a ha
        rw [List.mem_range] at ha
        rw [hcount_flatMap]
        congr 1; apply List.map_congr_left; intro b hb
        rw [List.mem_range] at hb
        by_cases hab : a = b
        · subst hab; simp [listCountEq]
        · have hpi : pi a ≠ pi b := fun h => hab (hinj a b ha hb h)
          have h1' : (if a ≠ b then pairEv (permCodebook pi x) a b else []) = pairEv (permCodebook pi x) a b :=
            ite_eq_left_iff.mpr (fun h => absurd hab h)
          have h2' : (if pi a ≠ pi b then listCountEq v (pairEv x (pi a) (pi b)) else 0) = listCountEq v (pairEv x (pi a) (pi b)) :=
            ite_eq_left_iff.mpr (fun h => absurd hpi h)
          rw [h1', h2']
          rfl
      rw [h1]
      have h2 : ((List.range K).map (fun a =>
            ((List.range K).map fun b => if pi a ≠ pi b then listCountEq v (pairEv x (pi a) (pi b)) else 0).sum)).sum =
          (((List.range K).map pi).map (fun a' =>
            (((List.range K).map pi).map fun b' => if a' ≠ b' then listCountEq v (pairEv x a' b') else 0).sum)).sum := by
        rw [List.map_map]
        congr 1
        apply congrArg (List.map · (List.range K))
        funext a
        simp only [Function.comp_apply, List.map_map]
        rfl
      rw [h2, hcount_perm_sum hperm]
      congr 1; apply List.map_congr_left; intro a' _
      rw [hcount_perm_sum hperm, hcount_flatMap]
      congr 1; apply List.map_congr_left; intro b' _
      by_cases hne : a' ≠ b' <;> simp [hne, listCountEq]
    have hsym_pi : ∀ a b, (pairEv (permCodebook pi x) a b).Perm (pairEv (permCodebook pi x) b a) :=
      fun a b => hpairSymm (pi a) (pi b)
    have hd1 := hdouble (permCodebook pi x) hsym_pi
    have hd2 := hdouble x hpairSymm
    change listCountEq v (crossOf (permCodebook pi x)) = listCountEq v (crossOf x)
    omega

/-! ## 7. Concrete Codebook Adapter & Row-0 Canonical Predicate -/

/-- Row-0 normalization predicate required by MinMax Arena `P70`: every sequence starts with `p0` (`'0'`). -/
def row0Normalized (K : Nat) (x : Nat → Nat → Q4) : Prop :=
  ∀ a, a < K → x a 0 = Q4.p0

instance (K : Nat) (x : Nat → Nat → Q4) : Decidable (row0Normalized K x) :=
  Nat.decidableBallLT K (fun a _ => x a 0 = Q4.p0)

/-- Parse a `List (List Nat)` phase matrix into a total `Nat → Nat → Q4` function. -/
def ofMatrix (rows : List (List Nat)) : Nat → Nat → Q4 :=
  fun a t =>
    match rows[a]? with
    | some r => match r[t]? with
      | some p => Q4.ofMod4 p
      | none => Q4.p0
    | none => Q4.p0

/-- Exact strict lexicographic dominance `(m1, c1, e1) < (m2, c2, e2)`. -/
def lexLt (s1 s2 : Int × Nat × Int) : Prop :=
  s1.1 < s2.1 ∨ (s1.1 = s2.1 ∧ (s1.2.1 < s2.2.1 ∨ (s1.2.1 = s2.2.1 ∧ s1.2.2 < s2.2.2)))

instance (s1 s2 : Int × Nat × Int) : Decidable (lexLt s1 s2) := by
  unfold lexLt; infer_instance

/-! ## 8. `O(log N)`-Depth Balanced Kernel Evaluator (`fastScoreTriple_eq`) -/

/-- Balanced binary tree of `Q4` symbols for `O(log N)` kernel indexing (depth `≤ 7` for `N ≤ 128`). -/
inductive Q4Tree where
  | empty : Q4Tree
  | leaf (v : Q4) : Q4Tree
  | node (leftSz : Nat) (l r : Q4Tree) : Q4Tree

def Q4Tree.get : Q4Tree → Nat → Q4
  | .empty, _ => Q4.p0
  | .leaf v, 0 => v
  | .leaf _, _ + 1 => Q4.p0
  | .node lsz l r, i => if i < lsz then l.get i else r.get (i - lsz)

def Q4Tree.ofListFuel : Nat → List Nat → Q4Tree
  | _, [] => .empty
  | _, [p] => .leaf (Q4.ofMod4 p)
  | 0, p :: _ => .leaf (Q4.ofMod4 p)
  | fuel + 1, l =>
    let half := l.length / 2
    .node half (Q4Tree.ofListFuel fuel (l.take half)) (Q4Tree.ofListFuel fuel (l.drop half))

def Q4Tree.ofList (l : List Nat) : Q4Tree := Q4Tree.ofListFuel 8 l

/-- Five-channel codebook backed by balanced `Q4Tree` rows (`O(log N)` access per symbol). -/
def ofTree5 (r0 r1 r2 r3 r4 : Q4Tree) : Nat → Nat → Q4 :=
  fun a t =>
    match a with
    | 0 => r0.get t
    | 1 => r1.get t
    | 2 => r2.get t
    | 3 => r3.get t
    | 4 => r4.get t
    | _ => Q4.p0

/-- Structurally recursive `O(log N)`-depth Gaussian sum over `[lo, min(hi, lo + 2^d))`. -/
def sumRangeGBin (f : Nat → GaussInt) (hi : Nat) : Nat → Nat → GaussInt
  | 0, lo => if lo < hi then f lo else 0
  | d + 1, lo =>
    if hi ≤ lo then 0
    else sumRangeGBin f hi d lo + sumRangeGBin f hi d (lo + Nat.pow 2 d)

private theorem sumRangeG_add_split (f : Nat → GaussInt) (lo a b : Nat) :
    sumRangeG (a + b) (fun i => f (lo + i)) =
    sumRangeG a (fun i => f (lo + i)) + sumRangeG b (fun i => f (lo + a + i)) := by
  induction b with
  | zero =>
    apply GaussInt.ext <;> simp [sumRangeG]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumRangeG]
    rw [ih]
    have h2 : lo + (a + b) = lo + a + b := by omega
    rw [h2]
    apply GaussInt.ext <;> simp only [GaussInt.add_re, GaussInt.add_im] <;> omega

private theorem sumRangeG_zero (n : Nat) : sumRangeG n (fun _ => (0 : GaussInt)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeG, ih]
    apply GaussInt.ext <;> simp

private theorem sumRangeGBin_eq_aux (f : Nat → GaussInt) (hi : Nat) (d : Nat) :
    ∀ lo, sumRangeGBin f hi d lo = sumRangeG (Nat.pow 2 d) (fun i => if lo + i < hi then f (lo + i) else 0) := by
  induction d with
  | zero =>
    intro lo
    unfold sumRangeGBin
    change (if lo < hi then f lo else 0) = (0 : GaussInt) + (if lo + 0 < hi then f (lo + 0) else 0)
    simp only [Nat.add_zero]
    apply GaussInt.ext <;> simp
  | succ d ih =>
    intro lo
    unfold sumRangeGBin
    have hpow : Nat.pow 2 (d + 1) = Nat.pow 2 d + Nat.pow 2 d := by
      change 2 ^ (d + 1) = 2 ^ d + 2 ^ d
      rw [Nat.pow_succ]; omega
    rw [hpow]
    have hsp := sumRangeG_add_split (fun j => if j < hi then f j else 0) lo (Nat.pow 2 d) (Nat.pow 2 d)
    by_cases hge : hi ≤ lo
    · simp only [hge, ↓reduceIte]
      symm
      calc sumRangeG (Nat.pow 2 d + Nat.pow 2 d) (fun i => if lo + i < hi then f (lo + i) else 0)
          = sumRangeG (Nat.pow 2 d + Nat.pow 2 d) (fun _ => 0) := by
              apply sumRangeG_congr; intro i _
              have hnot : ¬(lo + i < hi) := by omega
              simp only [hnot, ↓reduceIte]
        _ = 0 := sumRangeG_zero _
    · simp only [hge, ↓reduceIte]
      rw [ih lo, ih (lo + Nat.pow 2 d), ← hsp]

theorem sumRangeGBin_eq (f : Nat → GaussInt) (hi d : Nat) (hle : hi ≤ Nat.pow 2 d) :
    sumRangeGBin f hi d 0 = sumRangeG hi f := by
  rw [sumRangeGBin_eq_aux]
  have h1 : sumRangeG (Nat.pow 2 d) (fun i => if 0 + i < hi then f (0 + i) else 0) =
      sumRangeG (Nat.pow 2 d) (fun i => if i < hi then f i else 0) := by
    apply sumRangeG_congr; intro i _; simp
  rw [h1]
  have htrunc : ∀ (K : Nat), hi ≤ K →
      sumRangeG K (fun i => if i < hi then f i else 0) = sumRangeG hi f := by
    intro K hK
    induction K with
    | zero =>
      have hz : hi = 0 := by omega
      subst hz; rfl
    | succ k ihk =>
      by_cases hk : hi ≤ k
      · simp only [sumRangeG]
        have hnot : ¬(k < hi) := by omega
        simp only [hnot, ↓reduceIte]
        rw [ihk hk]
        apply GaussInt.ext <;> simp
      · have heq : hi = k + 1 := by omega
        subst heq
        apply sumRangeG_congr; intro i hi'; simp only [hi', ↓reduceIte]
  exact htrunc (Nat.pow 2 d) hle

def corrPosFast (N : Nat) (x y : Nat → Q4) (s : Nat) : GaussInt :=
  sumRangeGBin (fun t => (x (t + s)).toGauss * (y t).toGauss.conj) (N - s) 7 0

def corrNegFast (N : Nat) (x y : Nat → Q4) (s : Nat) : GaussInt :=
  sumRangeGBin (fun t => (x t).toGauss * (y (t + s)).toGauss.conj) (N - s) 7 0

theorem corrPosFast_eq (N : Nat) (x y : Nat → Q4) (s : Nat) (hN : N ≤ 128) :
    corrPosFast N x y s = corrPos N x y s :=
  sumRangeGBin_eq _ (N - s) 7 (by have : Nat.pow 2 7 = 128 := rfl; omega)

theorem corrNegFast_eq (N : Nat) (x y : Nat → Q4) (s : Nat) (hN : N ≤ 128) :
    corrNegFast N x y s = corrNeg N x y s :=
  sumRangeGBin_eq _ (N - s) 7 (by have : Nat.pow 2 7 = 128 := rfl; omega)

/-- Monoid combiner for `(M, C, E)` over non-negative event lists (identity `(-1, 0, 0)` on `a.1 ≥ -1`). -/
def combineScore (a b : Int × Nat × Int) : Int × Nat × Int :=
  if a.1 > b.1 then (a.1, a.2.1, a.2.2 + b.2.2)
  else if b.1 > a.1 then (b.1, b.2.1, a.2.2 + b.2.2)
  else (a.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def singleScore (v : Int) : Int × Nat × Int := (v, 1, v)

def listScoreAcc (l : List Int) : Int × Nat × Int :=
  l.foldl (fun acc v => combineScore acc (singleScore v)) (-1, 0, 0)

private theorem combineScore_assoc (a b c : Int × Nat × Int) :
    combineScore (combineScore a b) c = combineScore a (combineScore b c) := by
  unfold combineScore
  by_cases h1 : a.1 > b.1 <;> by_cases h2 : b.1 > a.1 <;>
  by_cases h3 : b.1 > c.1 <;> by_cases h4 : c.1 > b.1 <;>
  by_cases h5 : a.1 > c.1 <;> by_cases h6 : c.1 > a.1
  all_goals simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  all_goals first | omega | (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega)

private theorem combineScore_id_left (a : Int × Nat × Int) (ha : -1 ≤ a.1) :
    combineScore (-1, 0, 0) a = a := by
  unfold combineScore
  by_cases hgt : a.1 > -1
  · have h1 : ¬((-1 : Int) > a.1) := by omega
    simp only [h1, hgt, ↓reduceIte, Int.zero_add]
  · have heq : a.1 = -1 := by omega
    have h1 : ¬((-1 : Int) > a.1) := by omega
    simp only [h1, hgt, ↓reduceIte, Nat.zero_add, Int.zero_add]
    exact Prod.ext heq.symm (Prod.ext rfl rfl)

private theorem combineScore_id_right (a : Int × Nat × Int) (ha : -1 ≤ a.1) :
    combineScore a (-1, 0, 0) = a := by
  unfold combineScore
  by_cases hgt : a.1 > -1
  · simp only [hgt, ↓reduceIte, Int.add_zero]
  · have heq : a.1 = -1 := by omega
    have h2 : ¬((-1 : Int) > a.1) := by omega
    simp only [hgt, h2, ↓reduceIte, Nat.add_zero, Int.add_zero]

private theorem combineScore_ge_neg1 (a b : Int × Nat × Int) (ha : -1 ≤ a.1) (hb : -1 ≤ b.1) :
    -1 ≤ (combineScore a b).1 := by
  unfold combineScore
  by_cases h1 : a.1 > b.1
  · simp only [h1, ↓reduceIte]; exact ha
  · by_cases h2 : b.1 > a.1
    · simp only [h1, h2, ↓reduceIte]; exact hb
    · simp only [h1, h2, ↓reduceIte]; exact ha

private theorem foldl_combine_ge_neg1 (l : List Int) (init : Int × Nat × Int)
    (hinit : -1 ≤ init.1) (hl : ∀ v, v ∈ l → 0 ≤ v) :
    -1 ≤ (l.foldl (fun acc v => combineScore acc (singleScore v)) init).1 := by
  induction l generalizing init with
  | nil => exact hinit
  | cons h t ih =>
    simp only [List.foldl_cons]
    have hh : 0 ≤ h := hl h (List.Mem.head t)
    exact ih _ (combineScore_ge_neg1 init (singleScore h) hinit (by unfold singleScore; omega))
      (fun v hv => hl v (List.Mem.tail h hv))

private theorem foldl_combine_shift (l : List Int) (init : Int × Nat × Int)
    (hinit : -1 ≤ init.1) (hl : ∀ v, v ∈ l → 0 ≤ v) :
    l.foldl (fun acc v => combineScore acc (singleScore v)) init =
    combineScore init (listScoreAcc l) := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldl_nil, listScoreAcc]
    exact (combineScore_id_right init hinit).symm
  | cons h t ih =>
    simp only [List.foldl_cons, listScoreAcc]
    have hh : 0 ≤ h := hl h (List.Mem.head t)
    have ht : ∀ v, v ∈ t → 0 ≤ v := fun v hv => hl v (List.Mem.tail h hv)
    have hstep1 : -1 ≤ (combineScore init (singleScore h)).1 :=
      combineScore_ge_neg1 init (singleScore h) hinit (by unfold singleScore; omega)
    have hstep2 : -1 ≤ (combineScore (-1, 0, 0) (singleScore h)).1 :=
      combineScore_ge_neg1 (-1, 0, 0) (singleScore h) (Int.le_refl _) (by unfold singleScore; omega)
    rw [ih _ hstep1 ht, ih _ hstep2 ht, combineScore_id_left (singleScore h) (by unfold singleScore; omega)]
    exact combineScore_assoc init (singleScore h) (listScoreAcc t)

theorem listScoreAcc_append (l1 l2 : List Int)
    (h1 : ∀ v, v ∈ l1 → 0 ≤ v) (h2 : ∀ v, v ∈ l2 → 0 ≤ v) :
    listScoreAcc (l1 ++ l2) = combineScore (listScoreAcc l1) (listScoreAcc l2) := by
  unfold listScoreAcc
  rw [List.foldl_append]
  have hge := foldl_combine_ge_neg1 l1 (-1, 0, 0) (Int.le_refl _) h1
  exact foldl_combine_shift l2 _ hge h2

private theorem foldl_max_ge_start (l : List Int) (init : Int) :
    init ≤ l.foldl (fun acc v => if v > acc then v else acc) init := by
  induction l generalizing init with
  | nil => exact Int.le_refl init
  | cons x r ihr =>
    simp only [List.foldl_cons]
    by_cases hx : x > init
    · simp only [hx, ↓reduceIte]; exact Int.le_trans (by omega) (ihr x)
    · simp only [hx, ↓reduceIte]; exact ihr init

/-- Equivalence between monoid `listScoreAcc` and `(listMaxInt, listCountEq, listSumInt)` on non-empty non-negative lists. -/
theorem listScoreAcc_eq_triple (l : List Int) (hne : l ≠ []) (hnn : ∀ v, v ∈ l → 0 ≤ v) :
    listScoreAcc l = (listMaxInt l, listCountEq (listMaxInt l) l, listSumInt l) := by
  -- Prove stronger invariant on arbitrary init (m, c, e) with m ≥ -1
  have hinv : ∀ (xs : List Int) (m : Int) (c : Nat) (e : Int),
      (∀ v, v ∈ xs → 0 ≤ v) →
      let res := xs.foldl (fun acc v => combineScore acc (singleScore v)) (m, c, e)
      res.1 = xs.foldl (fun acc v => if v > acc then v else acc) m ∧
      res.2.1 = (if res.1 = m then c else 0) + listCountEq res.1 xs ∧
      res.2.2 = e + listSumInt xs := by
    intro xs
    induction xs with
    | nil =>
      intro m c e _
      refine ⟨rfl, ?_, ?_⟩
      · simp [listCountEq]
      · simp [listSumInt]
    | cons h t ih =>
      intro m c e hxs
      dsimp only
      have ht : ∀ v, v ∈ t → 0 ≤ v := fun v hv => hxs v (List.Mem.tail h hv)
      simp only [List.foldl_cons]
      -- Case split on h vs m
      by_cases hgt : h > m
      · have hcomb : combineScore (m, c, e) (singleScore h) = (h, 1, e + h) := by
          unfold combineScore singleScore
          have hnot : ¬(m > h) := by omega
          simp only [hnot, hgt, ↓reduceIte]
        simp only [hcomb]
        have ⟨hm, hc, he⟩ := ih h 1 (e + h) ht
        have hstep_max : (if h > m then h else m) = h := by simp only [hgt, ↓reduceIte]
        rw [hstep_max]
        have hge_h : h ≤ t.foldl (fun acc v => if v > acc then v else acc) h :=
          foldl_max_ge_start t h
        refine ⟨hm, ?_, ?_⟩
        · have hne_m : ¬(t.foldl (fun acc v => if v > acc then v else acc) h = m) := by omega
          rw [hc, hm]
          simp only [hne_m, ↓reduceIte, Nat.zero_add]
          unfold listCountEq
          simp only [List.foldl_cons]
          by_cases heqh : t.foldl (fun acc v => if v > acc then v else acc) h = h
          · simp only [heqh, ↓reduceIte, Nat.zero_add]
            rw [foldl_count_shift h t 1]
          · have hneq : ¬(h = t.foldl (fun acc v => if v > acc then v else acc) h) := fun e' => heqh e'.symm
            simp only [heqh, hneq, ↓reduceIte, Nat.zero_add]
        · rw [he]
          unfold listSumInt
          simp only [List.foldl_cons]
          rw [foldl_add_shift t (0 + h)]
          omega
      · by_cases heqm : h = m
        · subst heqm
          have hcomb : combineScore (h, c, e) (singleScore h) = (h, c + 1, e + h) := by
            unfold combineScore singleScore
            have hnot : ¬(h > h) := by omega
            simp only [hnot, ↓reduceIte]
          simp only [hcomb]
          have ⟨hm, hc, he⟩ := ih h (c + 1) (e + h) ht
          simp only [hgt, ↓reduceIte]
          refine ⟨hm, ?_, ?_⟩
          · rw [hc, hm]
            unfold listCountEq
            simp only [List.foldl_cons]
            by_cases heqh : t.foldl (fun acc v => if v > acc then v else acc) h = h
            · simp only [heqh, ↓reduceIte, Nat.zero_add]
              rw [foldl_count_shift h t 1]
              omega
            · have hneq : ¬(h = t.foldl (fun acc v => if v > acc then v else acc) h) := fun e' => heqh e'.symm
              simp only [heqh, hneq, ↓reduceIte, Nat.zero_add]
          · rw [he]
            unfold listSumInt
            simp only [List.foldl_cons]
            rw [foldl_add_shift t (0 + h)]
            omega
        · have hmlt : m > h := by omega
          have hcomb : combineScore (m, c, e) (singleScore h) = (m, c, e + h) := by
            unfold combineScore singleScore
            simp only [hmlt, ↓reduceIte]
          simp only [hcomb]
          have ⟨hm, hc, he⟩ := ih m c (e + h) ht
          simp only [hgt, ↓reduceIte]
          have hge_m : m ≤ t.foldl (fun acc v => if v > acc then v else acc) m :=
            foldl_max_ge_start t m
          refine ⟨hm, ?_, ?_⟩
          · rw [hc, hm]
            unfold listCountEq
            simp only [List.foldl_cons]
            have hneq : ¬(h = t.foldl (fun acc v => if v > acc then v else acc) m) := by omega
            simp only [hneq, ↓reduceIte]
          · rw [he]
            unfold listSumInt
            simp only [List.foldl_cons]
            rw [foldl_add_shift t (0 + h)]
            omega
  cases l with
  | nil => exact absurd rfl hne
  | cons h t =>
    unfold listScoreAcc listMaxInt
    have hh : 0 ≤ h := hnn h (List.Mem.head t)
    have ht : ∀ v, v ∈ t → 0 ≤ v := fun v hv => hnn v (List.Mem.tail h hv)
    simp only [List.foldl_cons]
    have hfirst : combineScore (-1, 0, 0) (singleScore h) = (h, 1, h) := by
      unfold combineScore singleScore
      have h1 : ¬((-1 : Int) > h) := by omega
      have h2 : h > -1 := by omega
      simp only [h1, h2, ↓reduceIte, Int.zero_add]
    rw [hfirst]
    have ⟨hm, hc, he⟩ := hinv t h 1 h ht
    refine Prod.ext hm (Prod.ext ?_ ?_)
    · rw [hc, hm]
      unfold listCountEq
      simp only [List.foldl_cons]
      by_cases heqh : t.foldl (fun acc v => if v > acc then v else acc) h = h
      · simp only [heqh, ↓reduceIte, Nat.zero_add]
        rw [foldl_count_shift h t 1]
      · have hneq : ¬(h = t.foldl (fun acc v => if v > acc then v else acc) h) := fun e' => heqh e'.symm
        simp only [heqh, hneq, ↓reduceIte, Nat.zero_add]
    · rw [he]
      unfold listSumInt
      simp only [List.foldl_cons]
      rw [foldl_add_shift t (0 + h)]
      omega

/-- Structurally recursive `O(log N)`-depth binary monoid fold over `[lo, min(hi, lo + 2^d))`. -/
def foldScoreBin (f : Nat → Int × Nat × Int) (hi : Nat) : Nat → Nat → Int × Nat × Int
  | 0, lo => if lo < hi then f lo else (-1, 0, 0)
  | d + 1, lo =>
    if hi ≤ lo then (-1, 0, 0)
    else combineScore (foldScoreBin f hi d lo) (foldScoreBin f hi d (lo + Nat.pow 2 d))

private theorem listScoreAcc_flatMap_range (f : Nat → List Int)
    (hf : ∀ i, ∀ v, v ∈ f i → 0 ≤ v) (n : Nat) :
    listScoreAcc ((List.range n).flatMap f) =
    (List.range n).foldl (fun acc i => combineScore acc (listScoreAcc (f i))) (-1, 0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hnn1 : ∀ v, v ∈ (List.range n).flatMap f → 0 ≤ v := by
      intro v hv; rw [List.mem_flatMap] at hv; rcases hv with ⟨i, _, hi⟩; exact hf i v hi
    rw [listScoreAcc_append _ _ hnn1 (hf n), ih]

private theorem foldl_range_shift (g : Nat → Int × Nat × Int)
    (hg : ∀ i, -1 ≤ (g i).1) (lo a b : Nat) :
    ((List.range (a + b)).map (fun i => lo + i)).foldl (fun acc j => combineScore acc (g j)) (-1, 0, 0) =
    combineScore
      (((List.range a).map (fun i => lo + i)).foldl (fun acc j => combineScore acc (g j)) (-1, 0, 0))
      (((List.range b).map (fun i => lo + a + i)).foldl (fun acc j => combineScore acc (g j)) (-1, 0, 0)) := by
  have hfold_shift : ∀ (l : List Nat) (init : Int × Nat × Int), -1 ≤ init.1 →
      l.foldl (fun acc j => combineScore acc (g j)) init =
      combineScore init (l.foldl (fun acc j => combineScore acc (g j)) (-1, 0, 0)) := by
    intro l
    induction l with
    | nil => intro init hi; exact (combineScore_id_right init hi).symm
    | cons h t iht =>
      intro init hi
      simp only [List.foldl_cons]
      have h1 := combineScore_ge_neg1 init (g h) hi (hg h)
      have h2 := combineScore_ge_neg1 (-1, 0, 0) (g h) (Int.le_refl _) (hg h)
      rw [iht _ h1, iht _ h2, combineScore_id_left (g h) (hg h), combineScore_assoc]
  have hge_fold : ∀ (l : List Nat) (init : Int × Nat × Int), -1 ≤ init.1 →
      -1 ≤ (l.foldl (fun acc j => combineScore acc (g j)) init).1 := by
    intro l
    induction l with
    | nil => intro _ hi; exact hi
    | cons h t iht =>
      intro init hi
      simp only [List.foldl_cons]
      exact iht _ (combineScore_ge_neg1 init (g h) hi (hg h))
  have hsplit : (List.range (a + b)).map (fun i => lo + i) =
      (List.range a).map (fun i => lo + i) ++ (List.range b).map (fun i => lo + a + i) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply]; omega
  rw [hsplit, List.foldl_append]
  exact hfold_shift _ _ (hge_fold _ _ (Int.le_refl _))

private theorem foldScoreBin_eq_aux (g : Nat → Int × Nat × Int) (hg : ∀ i, -1 ≤ (g i).1)
    (hi d : Nat) :
    ∀ lo, foldScoreBin g hi d lo =
    ((List.range (Nat.pow 2 d)).map (fun i => lo + i)).foldl
      (fun acc j => combineScore acc (if j < hi then g j else (-1, 0, 0))) (-1, 0, 0) := by
  let g' : Nat → Int × Nat × Int := fun j => if j < hi then g j else (-1, 0, 0)
  have hg' : ∀ j, -1 ≤ (g' j).1 := by
    intro j; dsimp only [g']
    by_cases h : j < hi
    · simp only [h, ↓reduceIte]; exact hg j
    · simp only [h, ↓reduceIte]; exact Int.le_refl _
  have hid_all : ∀ (l : List Nat), (∀ j, j ∈ l → ¬(j < hi)) →
      l.foldl (fun acc j => combineScore acc (g' j)) (-1, 0, 0) = (-1, 0, 0) := by
    intro l hl
    have haux : ∀ (xs : List Nat) (init : Int × Nat × Int), -1 ≤ init.1 →
        (∀ j, j ∈ xs → ¬(j < hi)) →
        xs.foldl (fun acc j => combineScore acc (g' j)) init = init := by
      intro xs
      induction xs with
      | nil => intro init _ _; rfl
      | cons h t iht =>
        intro init hinit hxs
        simp only [List.foldl_cons]
        have hnot := hxs h (List.Mem.head t)
        have hgh : g' h = (-1, 0, 0) := by dsimp only [g']; simp only [hnot, ↓reduceIte]
        rw [hgh, combineScore_id_right init hinit]
        exact iht init hinit (fun j hj => hxs j (List.Mem.tail h hj))
    exact haux l (-1, 0, 0) (Int.le_refl _) hl
  induction d with
  | zero =>
    intro lo
    unfold foldScoreBin
    change (if lo < hi then g lo else (-1, 0, 0)) = combineScore (-1, 0, 0) (g' (lo + 0))
    simp only [Nat.add_zero]
    exact (combineScore_id_left (g' lo) (hg' lo)).symm
  | succ d ih =>
    intro lo
    unfold foldScoreBin
    have hpow : Nat.pow 2 (d + 1) = Nat.pow 2 d + Nat.pow 2 d := by
      change 2 ^ (d + 1) = 2 ^ d + 2 ^ d; rw [Nat.pow_succ]; omega
    rw [hpow]
    by_cases hge : hi ≤ lo
    · simp only [hge, ↓reduceIte]
      symm
      apply hid_all
      intro j hj
      rw [List.mem_map] at hj
      rcases hj with ⟨i, _, rfl⟩
      omega
    · simp only [hge, ↓reduceIte]
      rw [ih lo, ih (lo + Nat.pow 2 d), ← foldl_range_shift g' hg' lo (Nat.pow 2 d) (Nat.pow 2 d)]

theorem foldScoreBin_eq (g : Nat → Int × Nat × Int) (hg : ∀ i, -1 ≤ (g i).1)
    (hi d : Nat) (hle : hi ≤ Nat.pow 2 d) :
    foldScoreBin g hi d 0 =
    (List.range hi).foldl (fun acc j => combineScore acc (g j)) (-1, 0, 0) := by
  rw [foldScoreBin_eq_aux g hg hi d 0]
  have hmap0 : (List.range (Nat.pow 2 d)).map (fun i => 0 + i) = List.range (Nat.pow 2 d) := by
    have : (fun i : Nat => 0 + i) = id := by funext i; simp
    rw [this, List.map_id]
  rw [hmap0]
  have htrunc : ∀ (K : Nat), hi ≤ K →
      (List.range K).foldl (fun acc j => combineScore acc (if j < hi then g j else (-1, 0, 0))) (-1, 0, 0) =
      (List.range hi).foldl (fun acc j => combineScore acc (g j)) (-1, 0, 0) := by
    intro K hK
    have hge_fold : ∀ (l : List Nat), -1 ≤ (l.foldl (fun acc j => combineScore acc (if j < hi then g j else (-1, 0, 0))) (-1, 0, 0)).1 := by
      intro l
      have haux : ∀ (xs : List Nat) (init : Int × Nat × Int), -1 ≤ init.1 →
          -1 ≤ (xs.foldl (fun acc j => combineScore acc (if j < hi then g j else (-1, 0, 0))) init).1 := by
        intro xs
        induction xs with
        | nil => intro _ hi'; exact hi'
        | cons h t iht =>
          intro init hi'
          simp only [List.foldl_cons]
          have hgh : -1 ≤ (if h < hi then g h else (-1, 0, 0)).1 := by
            by_cases hh : h < hi
            · simp only [hh, ↓reduceIte]; exact hg h
            · simp only [hh, ↓reduceIte]; exact Int.le_refl _
          exact iht _ (combineScore_ge_neg1 init _ hi' hgh)
      exact haux l (-1, 0, 0) (Int.le_refl _)
    induction K with
    | zero =>
      have : hi = 0 := by omega
      subst this; rfl
    | succ k ihk =>
      by_cases hk : hi ≤ k
      · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hnot : ¬(k < hi) := by omega
        simp only [hnot, ↓reduceIte]
        rw [combineScore_id_right _ (hge_fold _)]
        exact ihk hk
      · have heq : hi = k + 1 := by omega
        subst heq
        have hcongr : ∀ (l : List Nat) (init : Int × Nat × Int), (∀ j, j ∈ l → j < k + 1) →
            l.foldl (fun acc j => combineScore acc (if j < k + 1 then g j else (-1, 0, 0))) init =
            l.foldl (fun acc j => combineScore acc (g j)) init := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons h t iht =>
            intro init hl
            simp only [List.foldl_cons]
            have hh := hl h (List.Mem.head t)
            simp only [hh, ↓reduceIte]
            exact iht _ (fun j hj => hl j (List.Mem.tail h hj))
        exact hcongr (List.range (k + 1)) (-1, 0, 0) (fun j hj => List.mem_range.mp hj)
  exact htrunc (Nat.pow 2 d) hle

/-- Fast `O(log N)`-depth exact score evaluator for `K = 5`, `2 ≤ N ≤ 128`. -/
def fastAutoChanScore (N : Nat) (x : Nat → Q4) : Int × Nat × Int :=
  foldScoreBin (fun s => singleScore (corrPosFast N x x (s + 1)).normSq) (N - 1) 7 0

def fastCrossPairScore (N : Nat) (x y : Nat → Q4) : Int × Nat × Int :=
  combineScore
    (singleScore (corrPosFast N x y 0).normSq)
    (foldScoreBin (fun s =>
      combineScore
        (singleScore (corrPosFast N x y (s + 1)).normSq)
        (singleScore (corrNegFast N x y (s + 1)).normSq)) (N - 1) 7 0)

def fastScore5 (N : Nat) (x : Nat → Nat → Q4) : Int × Nat × Int :=
  let a0 := fastAutoChanScore N (x 0)
  let a1 := fastAutoChanScore N (x 1)
  let a2 := fastAutoChanScore N (x 2)
  let a3 := fastAutoChanScore N (x 3)
  let a4 := fastAutoChanScore N (x 4)
  let autoAll := combineScore (combineScore (combineScore a0 a1) (combineScore a2 a3)) a4
  let c0 := combineScore (combineScore (fastCrossPairScore N (x 0) (x 1)) (fastCrossPairScore N (x 0) (x 2)))
                         (combineScore (fastCrossPairScore N (x 0) (x 3)) (fastCrossPairScore N (x 0) (x 4)))
  let c1 := combineScore (combineScore (fastCrossPairScore N (x 1) (x 2)) (fastCrossPairScore N (x 1) (x 3)))
                         (fastCrossPairScore N (x 1) (x 4))
  let c2 := combineScore (combineScore (fastCrossPairScore N (x 2) (x 3)) (fastCrossPairScore N (x 2) (x 4)))
                         (fastCrossPairScore N (x 3) (x 4))
  combineScore autoAll (combineScore (combineScore c0 c1) c2)

/-- Exact soundness theorem: `fastScore5 N x = scoreTriple 5 N x` for every `2 ≤ N ≤ 128`! -/
theorem fastScore5_eq (N : Nat) (x : Nat → Nat → Q4) (hN2 : 2 ≤ N) (hN128 : N ≤ 128) :
    fastScore5 N x = scoreTriple 5 N x := by
  have hne : allEventNormSqs 5 N x ≠ [] := by
    intro hemp
    have hm : (corrPos N (x 0) (x 0) 1).normSq ∈ allEventNormSqs 5 N x := by
      unfold allEventNormSqs
      rw [List.mem_append]; left
      rw [List.mem_flatMap]
      refine ⟨0, List.mem_range.mpr (by decide), ?_⟩
      rw [List.mem_map]
      exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
    rw [hemp] at hm; cases hm
  have htr : scoreTriple 5 N x = listScoreAcc (allEventNormSqs 5 N x) := by
    unfold scoreTriple
    exact (listScoreAcc_eq_triple _ hne (allEventNormSqs_nonneg 5 N x)).symm
  rw [htr]
  -- Match autoList and crossList pieces
  have hautoChan : ∀ a,
      fastAutoChanScore N (x a) =
      listScoreAcc ((List.range (N - 1)).map fun s => (corrPos N (x a) (x a) (s + 1)).normSq) := by
    intro a
    unfold fastAutoChanScore
    rw [foldScoreBin_eq _ (fun s => by unfold singleScore; have := GaussInt.normSq_nonneg (corrPosFast N (x a) (x a) (s + 1)); omega) (N - 1) 7 (by have : Nat.pow 2 7 = 128 := rfl; omega)]
    have hmap : (List.range (N - 1)).map (fun s => (corrPos N (x a) (x a) (s + 1)).normSq) =
        (List.range (N - 1)).flatMap (fun s => [(corrPos N (x a) (x a) (s + 1)).normSq]) := by
      induction (List.range (N - 1)) with
      | nil => rfl
      | cons h t ih => simp [ih]
    rw [hmap, listScoreAcc_flatMap_range _ (fun s v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact GaussInt.normSq_nonneg _)]
    have hcongr : ∀ (l : List Nat) (init : Int × Nat × Int),
        l.foldl (fun acc s => combineScore acc (singleScore (corrPosFast N (x a) (x a) (s + 1)).normSq)) init =
        l.foldl (fun acc s => combineScore acc (listScoreAcc [(corrPos N (x a) (x a) (s + 1)).normSq])) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons h t iht =>
        intro init
        simp only [List.foldl_cons]
        have h1 : listScoreAcc [(corrPos N (x a) (x a) (h + 1)).normSq] =
            singleScore (corrPosFast N (x a) (x a) (h + 1)).normSq := by
          unfold listScoreAcc
          simp only [List.foldl_cons, List.foldl_nil]
          rw [corrPosFast_eq N (x a) (x a) (h + 1) hN128]
          exact combineScore_id_left _ (by unfold singleScore; have := GaussInt.normSq_nonneg (corrPos N (x a) (x a) (h + 1)); omega)
        rw [h1]
        exact iht _
    exact hcongr (List.range (N - 1)) (-1, 0, 0)
  have hcrossPair : ∀ a b,
      fastCrossPairScore N (x a) (x b) =
      listScoreAcc ([(corrPos N (x a) (x b) 0).normSq] ++
        (List.range (N - 1)).flatMap fun s =>
          [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq]) := by
    intro a b
    have hnn0 : ∀ v, v ∈ [(corrPos N (x a) (x b) 0).normSq] → 0 ≤ v := by
      intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact GaussInt.normSq_nonneg _
    have hnns : ∀ s v, v ∈ [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq] → 0 ≤ v := by
      intro s v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact GaussInt.normSq_nonneg _
    have hnn_flat : ∀ v, v ∈ (List.range (N - 1)).flatMap (fun s =>
        [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq]) → 0 ≤ v := by
      intro v hv; rw [List.mem_flatMap] at hv; rcases hv with ⟨s, _, hs⟩; exact hnns s v hs
    rw [listScoreAcc_append _ _ hnn0 hnn_flat, listScoreAcc_flatMap_range _ hnns]
    unfold fastCrossPairScore
    rw [foldScoreBin_eq _ (fun s => combineScore_ge_neg1 _ _
      (by unfold singleScore; have := GaussInt.normSq_nonneg (corrPosFast N (x a) (x b) (s + 1)); omega)
      (by unfold singleScore; have := GaussInt.normSq_nonneg (corrNegFast N (x a) (x b) (s + 1)); omega)) (N - 1) 7 (by have : Nat.pow 2 7 = 128 := rfl; omega)]
    have h0 : singleScore (corrPosFast N (x a) (x b) 0).normSq = listScoreAcc [(corrPos N (x a) (x b) 0).normSq] := by
      unfold listScoreAcc; simp only [List.foldl_cons, List.foldl_nil]
      rw [corrPosFast_eq N (x a) (x b) 0 hN128]
      exact (combineScore_id_left _ (by unfold singleScore; have := GaussInt.normSq_nonneg (corrPos N (x a) (x b) 0); omega)).symm
    rw [h0]
    congr 1
    have hcongr : ∀ (l : List Nat) (init : Int × Nat × Int),
        l.foldl (fun acc s => combineScore acc
          (combineScore (singleScore (corrPosFast N (x a) (x b) (s + 1)).normSq)
                        (singleScore (corrNegFast N (x a) (x b) (s + 1)).normSq))) init =
        l.foldl (fun acc s => combineScore acc
          (listScoreAcc [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq])) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons h t iht =>
        intro init
        simp only [List.foldl_cons]
        have hpair : listScoreAcc [(corrPos N (x a) (x b) (h + 1)).normSq, (corrNeg N (x a) (x b) (h + 1)).normSq] =
            combineScore (singleScore (corrPosFast N (x a) (x b) (h + 1)).normSq)
                         (singleScore (corrNegFast N (x a) (x b) (h + 1)).normSq) := by
          unfold listScoreAcc; simp only [List.foldl_cons, List.foldl_nil]
          rw [corrPosFast_eq N (x a) (x b) (h + 1) hN128, corrNegFast_eq N (x a) (x b) (h + 1) hN128]
          rw [combineScore_id_left _ (by unfold singleScore; have := GaussInt.normSq_nonneg (corrPos N (x a) (x b) (h + 1)); omega)]
        rw [hpair]
        exact iht _
    exact hcongr (List.range (N - 1)) (-1, 0, 0)
  -- Expand List.range 5 = [0, 1, 2, 3, 4] and reassociate via combineScore_assoc!
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold allEventNormSqs fastScore5
  dsimp only
  rw [hr5]
  have hnnA : ∀ a, ∀ v, v ∈ (List.range (N - 1)).map (fun s => (corrPos N (x a) (x a) (s + 1)).normSq) → 0 ≤ v := by
    intro a v hv; rw [List.mem_map] at hv; rcases hv with ⟨s, _, rfl⟩; exact GaussInt.normSq_nonneg _
  have hnnC : ∀ a b, ∀ v, v ∈ ([(corrPos N (x a) (x b) 0).normSq] ++
      (List.range (N - 1)).flatMap fun s =>
        [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq]) → 0 ≤ v := by
    intro a b v hv
    rw [List.mem_append, List.mem_singleton, List.mem_flatMap] at hv
    rcases hv with rfl | ⟨s, _, hp⟩
    · exact GaussInt.normSq_nonneg _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact GaussInt.normSq_nonneg _
  have hnnApp : ∀ {l1 l2 : List Int}, (∀ v, v ∈ l1 → 0 ≤ v) → (∀ v, v ∈ l2 → 0 ≤ v) →
      ∀ v, v ∈ l1 ++ l2 → 0 ≤ v := by
    intro l1 l2 h1 h2 v hv
    rw [List.mem_append] at hv
    rcases hv with h | h
    · exact h1 v h
    · exact h2 v h
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlt_simp : (0 < 0 ↔ False) ∧ (0 < 1 ↔ True) ∧ (0 < 2 ↔ True) ∧ (0 < 3 ↔ True) ∧ (0 < 4 ↔ True) ∧
      (1 < 0 ↔ False) ∧ (1 < 1 ↔ False) ∧ (1 < 2 ↔ True) ∧ (1 < 3 ↔ True) ∧ (1 < 4 ↔ True) ∧
      (2 < 0 ↔ False) ∧ (2 < 1 ↔ False) ∧ (2 < 2 ↔ False) ∧ (2 < 3 ↔ True) ∧ (2 < 4 ↔ True) ∧
      (3 < 0 ↔ False) ∧ (3 < 1 ↔ False) ∧ (3 < 2 ↔ False) ∧ (3 < 3 ↔ False) ∧ (3 < 4 ↔ True) ∧
      (4 < 0 ↔ False) ∧ (4 < 1 ↔ False) ∧ (4 < 2 ↔ False) ∧ (4 < 3 ↔ False) ∧ (4 < 4 ↔ False) := by
    decide
  simp only [hlt_simp, ↓reduceIte, List.nil_append, List.append_nil]
  let autoL : Nat → List Int := fun a =>
    (List.range (N - 1)).map fun s => (corrPos N (x a) (x a) (s + 1)).normSq
  let crossL : Nat → Nat → List Int := fun a b =>
    [(corrPos N (x a) (x b) 0).normSq] ++
      (List.range (N - 1)).flatMap fun s =>
        [(corrPos N (x a) (x b) (s + 1)).normSq, (corrNeg N (x a) (x b) (s + 1)).normSq]
  change combineScore
      (combineScore (combineScore (combineScore (fastAutoChanScore N (x 0)) (fastAutoChanScore N (x 1)))
                                  (combineScore (fastAutoChanScore N (x 2)) (fastAutoChanScore N (x 3))))
                    (fastAutoChanScore N (x 4)))
      (combineScore
        (combineScore
          (combineScore (combineScore (fastCrossPairScore N (x 0) (x 1)) (fastCrossPairScore N (x 0) (x 2)))
                        (combineScore (fastCrossPairScore N (x 0) (x 3)) (fastCrossPairScore N (x 0) (x 4))))
          (combineScore (combineScore (fastCrossPairScore N (x 1) (x 2)) (fastCrossPairScore N (x 1) (x 3)))
                        (fastCrossPairScore N (x 1) (x 4))))
        (combineScore (combineScore (fastCrossPairScore N (x 2) (x 3)) (fastCrossPairScore N (x 2) (x 4)))
                      (fastCrossPairScore N (x 3) (x 4)))) =
    listScoreAcc
      ((autoL 0 ++ (autoL 1 ++ (autoL 2 ++ (autoL 3 ++ autoL 4)))) ++
       ((crossL 0 1 ++ (crossL 0 2 ++ (crossL 0 3 ++ crossL 0 4))) ++
        ((crossL 1 2 ++ (crossL 1 3 ++ crossL 1 4)) ++
         ((crossL 2 3 ++ crossL 2 4) ++ crossL 3 4))))
  have h15 : listScoreAcc
      ((autoL 0 ++ (autoL 1 ++ (autoL 2 ++ (autoL 3 ++ autoL 4)))) ++
       ((crossL 0 1 ++ (crossL 0 2 ++ (crossL 0 3 ++ crossL 0 4))) ++
        ((crossL 1 2 ++ (crossL 1 3 ++ crossL 1 4)) ++
         ((crossL 2 3 ++ crossL 2 4) ++ crossL 3 4)))) =
      combineScore
        (combineScore (listScoreAcc (autoL 0)) (combineScore (listScoreAcc (autoL 1))
          (combineScore (listScoreAcc (autoL 2)) (combineScore (listScoreAcc (autoL 3)) (listScoreAcc (autoL 4))))))
        (combineScore
          (combineScore (listScoreAcc (crossL 0 1)) (combineScore (listScoreAcc (crossL 0 2))
            (combineScore (listScoreAcc (crossL 0 3)) (listScoreAcc (crossL 0 4)))))
          (combineScore
            (combineScore (listScoreAcc (crossL 1 2)) (combineScore (listScoreAcc (crossL 1 3)) (listScoreAcc (crossL 1 4))))
            (combineScore (combineScore (listScoreAcc (crossL 2 3)) (listScoreAcc (crossL 2 4))) (listScoreAcc (crossL 3 4))))) := by
    have hA : ∀ a, ∀ v, v ∈ autoL a → 0 ≤ v := hnnA
    have hC : ∀ a b, ∀ v, v ∈ crossL a b → 0 ≤ v := hnnC
    have hA34 := hnnApp (hA 3) (hA 4)
    have hA24 := hnnApp (hA 2) hA34
    have hA14 := hnnApp (hA 1) hA24
    have hA04 := hnnApp (hA 0) hA14
    have hC034 := hnnApp (hC 0 3) (hC 0 4)
    have hC024 := hnnApp (hC 0 2) hC034
    have hC014 := hnnApp (hC 0 1) hC024
    have hC134 := hnnApp (hC 1 3) (hC 1 4)
    have hC124 := hnnApp (hC 1 2) hC134
    have hC234 := hnnApp (hC 2 3) (hC 2 4)
    have hC2_34 := hnnApp hC234 (hC 3 4)
    have hC1_34 := hnnApp hC124 hC2_34
    have hC0_34 := hnnApp hC014 hC1_34
    rw [listScoreAcc_append _ _ hA04 hC0_34,
        listScoreAcc_append _ _ (hA 0) hA14, listScoreAcc_append _ _ (hA 1) hA24,
        listScoreAcc_append _ _ (hA 2) hA34, listScoreAcc_append _ _ (hA 3) (hA 4),
        listScoreAcc_append _ _ hC014 hC1_34,
        listScoreAcc_append _ _ (hC 0 1) hC024, listScoreAcc_append _ _ (hC 0 2) hC034,
        listScoreAcc_append _ _ (hC 0 3) (hC 0 4),
        listScoreAcc_append _ _ hC124 hC2_34,
        listScoreAcc_append _ _ (hC 1 2) hC134, listScoreAcc_append _ _ (hC 1 3) (hC 1 4),
        listScoreAcc_append _ _ hC234 (hC 3 4), listScoreAcc_append _ _ (hC 2 3) (hC 2 4)]
  rw [h15]
  simp only [autoL, crossL, ← hautoChan, ← hcrossPair, combineScore_assoc]

theorem scoreTriple_peakM {K N : Nat} {x : Nat → Nat → Q4} {m : Int} {c : Nat} {e : Int}
    (h : scoreTriple K N x = (m, c, e)) : peakM K N x = m :=
  congrArg Prod.fst h

theorem scoreTriple_tieC {K N : Nat} {x : Nat → Nat → Q4} {m : Int} {c : Nat} {e : Int}
    (h : scoreTriple K N x = (m, c, e)) : tieC K N x = c :=
  congrArg (fun p => p.2.1) h

private theorem listSumInt_foldl_shift (l : List Int) (init : Int) :
    l.foldl (fun acc v => acc + v) init = init + listSumInt l := by
  induction l generalizing init with
  | nil => simp [listSumInt]
  | cons h t ih =>
    unfold listSumInt
    simp only [List.foldl_cons]
    rw [ih (init + h), ih (0 + h)]
    omega

private theorem listSumInt_append (l1 l2 : List Int) :
    listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
  unfold listSumInt
  rw [List.foldl_append]
  exact listSumInt_foldl_shift l2 (l1.foldl (fun acc v => acc + v) 0)

private theorem listSumInt_map_range (n : Nat) (f : Nat → Int) :
    listSumInt ((List.range n).map f) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, listSumInt_append, ih]
    simp only [List.map_cons, List.map_nil, sumRange, listSumInt, List.foldl_cons, List.foldl_nil]
    omega

private theorem listSumInt_flatMap_range (n : Nat) (g : Nat → List Int) :
    listSumInt ((List.range n).flatMap g) = sumRange n (fun i => listSumInt (g i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, listSumInt_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sumRange]

/-- Exact bridge: `listSumInt (allEventNormSqs K N x) = totalE K N x` for all `(K, N, x)`. -/
theorem listSumInt_allEventNormSqs_eq_totalE (K N : Nat) (x : Nat → Nat → Q4) :
    listSumInt (allEventNormSqs K N x) = totalE K N x := by
  unfold allEventNormSqs totalE autoE crossE
  rw [listSumInt_append, listSumInt_flatMap_range, listSumInt_flatMap_range]
  congr 1
  · apply sumRange_congr
    intro a _
    exact listSumInt_map_range (N - 1) (fun s => (corrPos N (x a) (x a) (s + 1)).normSq)
  · apply sumRange_congr
    intro a _
    rw [listSumInt_flatMap_range]
    apply sumRange_congr
    intro b _
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      rw [listSumInt_append, listSumInt_flatMap_range]
      unfold pairEnergy
      have h0 : listSumInt [(corrPos N (x a) (x b) 0).normSq] = (corrPos N (x a) (x b) 0).normSq := by
        simp [listSumInt]
      rw [h0]
      congr 1
      apply sumRange_congr
      intro s _
      simp [listSumInt]
    · simp [hab, listSumInt]

theorem scoreTriple_totalE {K N : Nat} {x : Nat → Nat → Q4} {m : Int} {c : Nat} {e : Int}
    (h : scoreTriple K N x = (m, c, e)) : totalE K N x = e := by
  have h1 : listSumInt (allEventNormSqs K N x) = e := congrArg (fun p => p.2.2) h
  rw [← listSumInt_allEventNormSqs_eq_totalE K N x]
  exact h1

end P70



