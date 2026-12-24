module

public import FejesToth.Identities
public import FejesToth.TrigMonotone
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-point dyadic intervals over `ℤ`

`DIv` is a pair of integers.  With the bit shift `B` it denotes `[lo / 2 ^ B, hi / 2 ^ B]`, and
`I.Mem B x` says that `x` lies in it.  All operations are pure integer arithmetic, hence evaluate
quickly in the kernel, and each has a soundness theorem.

* arithmetic: `add`, `sub`, `mul`, `div`, `sqrt`, `min`, `max`, `abs`, …;
* `sinT`, `cosT`: Taylor enclosures of `sin` and `cos`;
* `Entry`, `checkEntry`, `evalTable`, `evalTable_sound`: piecewise linear lookup tables, with an
  integer check of the Taylor remainder for `sin`, `cos`, `arctan`, `arcsin`, `√`;
* `evalKernelDIv`: the three-point kernel, in units of `π / 6000`.
-/

@[expose] public section

namespace FejesToth

/-- A pair of integers, read as the interval `[lo / 2 ^ B, hi / 2 ^ B]`. -/
structure DIv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

namespace DIv

/-- Membership of a real number in a dyadic interval. -/
def Mem (B : ℕ) (I : DIv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * 2 ^ B ∧ x * 2 ^ B ≤ (I.hi : ℝ)

/-- The unit of the fixed-point scale. -/
def one (B : ℕ) : ℤ := 2 ^ B

/-- Division by `2 ^ B`, rounded down. -/
def shr (B : ℕ) (n : ℤ) : ℤ := n / one B

/-- Division by `2 ^ B`, rounded up. -/
def shrU (B : ℕ) (n : ℤ) : ℤ := -(-n / one B)

/-- Quotient rounded up. -/
def cdiv (n m : ℤ) : ℤ := -(-n / m)

/-- The interval of one dyadic number. -/
def pt (n : ℤ) : DIv := ⟨n, n⟩

/-- The interval of an integer. -/
def ofInt (B : ℕ) (n : ℤ) : DIv := pt (n * one B)

/-- Sum. -/
def add (I J : DIv) : DIv := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Negative. -/
def neg (I : DIv) : DIv := ⟨-I.hi, -I.lo⟩

/-- Difference. -/
def sub (I J : DIv) : DIv := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Product with an integer. -/
def smul (n : ℤ) (I : DIv) : DIv := if 0 ≤ n then ⟨n * I.lo, n * I.hi⟩ else ⟨n * I.hi, n * I.lo⟩

/-- Product; two integer products when both factors are nonnegative. -/
def mul (B : ℕ) (I J : DIv) : DIv :=
  if 0 ≤ I.lo ∧ 0 ≤ J.lo then ⟨shr B (I.lo * J.lo), shrU B (I.hi * J.hi)⟩
  else
    ⟨shr B (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))),
      shrU B (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))⟩

/-- Quotient by an interval of positive numbers. -/
def div (B : ℕ) (I J : DIv) : DIv :=
  ⟨I.lo * one B / (if 0 ≤ I.lo then J.hi else J.lo),
    cdiv (I.hi * one B) (if 0 ≤ I.hi then J.lo else J.hi)⟩

/-- Square root of a nonnegative interval. -/
def sqrt (B : ℕ) (I : DIv) : DIv :=
  ⟨(Nat.sqrt (I.lo * one B).toNat : ℤ), (Nat.sqrt (I.hi * one B).toNat : ℤ) + 1⟩

/-- Pointwise minimum. -/
def min (I J : DIv) : DIv := ⟨Min.min I.lo J.lo, Min.min I.hi J.hi⟩

/-- Pointwise maximum. -/
def max (I J : DIv) : DIv := ⟨Max.max I.lo J.lo, Max.max I.hi J.hi⟩

/-- Absolute value. -/
def abs (I : DIv) : DIv := ⟨Max.max 0 (Max.max I.lo (-I.hi)), Max.max (-I.lo) I.hi⟩

/-- Convex hull. -/
def hull (I J : DIv) : DIv := ⟨Min.min I.lo J.lo, Max.max I.hi J.hi⟩

/-- Intersection. -/
def inter (I J : DIv) : DIv := ⟨Max.max I.lo J.lo, Min.min I.hi J.hi⟩

/-- Symmetric enlargement by `e` units in the last place. -/
def widen (I : DIv) (e : ℤ) : DIv := ⟨I.lo - e, I.hi + e⟩

/-! ### Soundness of the arithmetic -/

section Sound

variable {B : ℕ} {I J : DIv} {x y : ℝ}

lemma pow_pos' (B : ℕ) : (0 : ℝ) < 2 ^ B := by positivity

lemma one_pos (B : ℕ) : 0 < one B := by unfold one; positivity

lemma cast_one (B : ℕ) : ((one B : ℤ) : ℝ) = 2 ^ B := by simp [one]

lemma div_floor_le {n m : ℤ} (hm : 0 < m) : ((n / m : ℤ) : ℝ) * m ≤ n := by
  exact_mod_cast Int.ediv_mul_le n hm.ne'

lemma le_cdiv_mul {n m : ℤ} (hm : 0 < m) : (n : ℝ) ≤ (cdiv n m : ℝ) * m := by
  have := div_floor_le (n := -n) hm
  unfold cdiv
  push_cast at this ⊢
  linarith

lemma shr_mul_le (n : ℤ) : (shr B n : ℝ) * 2 ^ B ≤ n := by
  rw [← cast_one]; exact div_floor_le (one_pos B)

lemma le_shrU_mul (n : ℤ) : (n : ℝ) ≤ (shrU B n : ℝ) * 2 ^ B := by
  rw [← cast_one]; exact le_cdiv_mul (one_pos B)

lemma mem_mono (h : I.Mem B x) (h1 : J.lo ≤ I.lo) (h2 : I.hi ≤ J.hi) : J.Mem B x :=
  ⟨(Int.cast_le.2 h1).trans h.1, h.2.trans (Int.cast_le.2 h2)⟩

/-- A nonnegative lower end point proves nonnegativity. -/
theorem nonneg_of_mem (h : I.Mem B x) (h0 : 0 ≤ I.lo) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ x * 2 ^ B := (Int.cast_nonneg h0).trans h.1
  exact nonneg_of_mul_nonneg_left h1 (pow_pos' B)

/-- A positive lower end point proves positivity. -/
theorem pos_of_mem (h : I.Mem B x) (h0 : 0 < I.lo) : 0 < x := by
  have h1 : (0 : ℝ) < x * 2 ^ B := (Int.cast_pos.2 h0).trans_le h.1
  exact pos_of_mul_pos_left h1 (pow_pos' B).le

theorem pt_sound (n : ℤ) : (pt n).Mem B (n / 2 ^ B) := by
  have := (pow_pos' B).ne'
  constructor <;> simp [pt, this]

theorem ofInt_sound (n : ℤ) : (ofInt B n).Mem B n := by
  constructor <;> simp [ofInt, pt, cast_one]

theorem add_sound (hx : I.Mem B x) (hy : J.Mem B y) : (I.add J).Mem B (x + y) := by
  constructor <;> simp only [add, Int.cast_add, add_mul] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem neg_sound (hx : I.Mem B x) : I.neg.Mem B (-x) := by
  constructor <;> simp only [neg, Int.cast_neg, neg_mul] <;> linarith [hx.1, hx.2]

theorem sub_sound (hx : I.Mem B x) (hy : J.Mem B y) : (I.sub J).Mem B (x - y) := by
  constructor <;> simp only [sub, Int.cast_sub, sub_mul] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem smul_sound (n : ℤ) (hx : I.Mem B x) : (I.smul n).Mem B (n * x) := by
  unfold smul
  split_ifs with h
  · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
    constructor <;> push_cast <;> rw [mul_assoc]
    exacts [mul_le_mul_of_nonneg_left hx.1 h', mul_le_mul_of_nonneg_left hx.2 h']
  · have h' : (n : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    constructor <;> push_cast <;> rw [mul_assoc]
    exacts [mul_le_mul_of_nonpos_left hx.2 h', mul_le_mul_of_nonpos_left hx.1 h']

private lemma mul_bounds {a b c d u v : ℝ} (h1 : a ≤ u) (h2 : u ≤ b) (h3 : c ≤ v) (h4 : v ≤ d) :
    Min.min (Min.min (a * c) (a * d)) (Min.min (b * c) (b * d)) ≤ u * v ∧
      u * v ≤ Max.max (Max.max (a * c) (a * d)) (Max.max (b * c) (b * d)) := by
  constructor
  · rcases le_total 0 v with hv | hv
    · have h5 : a * v ≤ u * v := mul_le_mul_of_nonneg_right h1 hv
      rcases le_total 0 a with ha | ha
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonneg_left h3 ha).trans h5)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonpos_left h4 ha).trans h5)
    · have h5 : b * v ≤ u * v := mul_le_mul_of_nonpos_right h2 hv
      rcases le_total 0 b with ha | ha
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonneg_left h3 ha).trans h5)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonpos_left h4 ha).trans h5)
  · rcases le_total 0 v with hv | hv
    · have h5 : u * v ≤ b * v := mul_le_mul_of_nonneg_right h2 hv
      rcases le_total 0 b with ha | ha
      · exact (h5.trans (mul_le_mul_of_nonneg_left h4 ha)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (h5.trans (mul_le_mul_of_nonpos_left h3 ha)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    · have h5 : u * v ≤ a * v := mul_le_mul_of_nonpos_right h1 hv
      rcases le_total 0 a with ha | ha
      · exact (h5.trans (mul_le_mul_of_nonneg_left h4 ha)).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · exact (h5.trans (mul_le_mul_of_nonpos_left h3 ha)).trans
          ((le_max_left _ _).trans (le_max_left _ _))

theorem mul_sound (hx : I.Mem B x) (hy : J.Mem B y) : (I.mul B J).Mem B (x * y) := by
  have p := pow_pos' B
  have e : x * y * 2 ^ B * 2 ^ B = (x * 2 ^ B) * (y * 2 ^ B) := by ring
  unfold mul
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ I.lo := by exact_mod_cast h.1
    have h2 : (0 : ℝ) ≤ J.lo := by exact_mod_cast h.2
    constructor
    · refine le_of_mul_le_mul_right ((shr_mul_le _).trans ?_) p
      rw [e]; push_cast
      exact mul_le_mul hx.1 hy.1 h2 (h1.trans hx.1)
    · refine le_of_mul_le_mul_right (le_trans ?_ (le_shrU_mul _)) p
      rw [e]; push_cast
      exact mul_le_mul hx.2 hy.2 (h2.trans hy.1) (h1.trans (hx.1.trans hx.2))
  · have hb := mul_bounds hx.1 hx.2 hy.1 hy.2
    constructor
    · refine le_of_mul_le_mul_right ((shr_mul_le _).trans ?_) p
      rw [e]; push_cast; exact hb.1
    · refine le_of_mul_le_mul_right (le_trans ?_ (le_shrU_mul _)) p
      rw [e]; push_cast; exact hb.2

theorem div_sound (hx : I.Mem B x) (hy : J.Mem B y) (hJ : 0 < J.lo) :
    (I.div B J).Mem B (x / y) := by
  have p := pow_pos' B
  have h1 : (0 : ℝ) < J.lo := by exact_mod_cast hJ
  have hv := h1.trans_le hy.1
  have hy0 : 0 < y := pos_of_mem hy hJ
  have h2 : (0 : ℝ) < J.hi := hv.trans_le hy.2
  have hJ' : 0 < J.hi := by exact_mod_cast h2
  have e : x / y * 2 ^ B * (y * 2 ^ B) = (x * 2 ^ B) * 2 ^ B := by field_simp
  constructor
  · refine le_of_mul_le_mul_right ?_ hv
    rw [e]
    simp only [div]
    split_ifs with h
    · have h3 := div_floor_le (n := I.lo * one B) hJ'
      have h4 : (0 : ℝ) ≤ ((I.lo * one B / J.hi : ℤ) : ℝ) :=
        Int.cast_nonneg (Int.ediv_nonneg (mul_nonneg h (one_pos B).le) hJ'.le)
      push_cast [cast_one] at h3
      calc _ ≤ ((I.lo * one B / J.hi : ℤ) : ℝ) * J.hi := mul_le_mul_of_nonneg_left hy.2 h4
        _ ≤ I.lo * 2 ^ B := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right hx.1 p.le
    · have h3 := div_floor_le (n := I.lo * one B) hJ
      have h4 : ((I.lo * one B / J.lo : ℤ) : ℝ) ≤ 0 := by
        have : I.lo * one B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (one_pos B).le
        exact_mod_cast Int.ediv_nonpos_of_nonpos_of_neg this hJ
      push_cast [cast_one] at h3
      calc _ ≤ ((I.lo * one B / J.lo : ℤ) : ℝ) * J.lo := mul_le_mul_of_nonpos_left hy.1 h4
        _ ≤ I.lo * 2 ^ B := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right hx.1 p.le
  · refine le_of_mul_le_mul_right ?_ hv
    rw [e]
    simp only [div]
    split_ifs with h
    · have h3 := le_cdiv_mul (n := I.hi * one B) hJ
      have h4 : (0 : ℝ) ≤ (cdiv (I.hi * one B) J.lo : ℝ) := by
        have : 0 ≤ I.hi * one B := mul_nonneg h (one_pos B).le
        have := Int.ediv_nonpos_of_nonpos_of_neg (neg_nonpos.2 this) hJ
        unfold cdiv
        exact_mod_cast neg_nonneg.2 this
      push_cast [cast_one] at h3
      calc _ ≤ (I.hi : ℝ) * 2 ^ B := mul_le_mul_of_nonneg_right hx.2 p.le
        _ ≤ _ := h3
        _ ≤ _ := mul_le_mul_of_nonneg_left hy.1 h4
    · have h3 := le_cdiv_mul (n := I.hi * one B) hJ'
      have h4 : (cdiv (I.hi * one B) J.hi : ℝ) ≤ 0 := by
        have : 0 ≤ -(I.hi * one B) := by
          have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (one_pos B).le
          linarith
        have := Int.ediv_nonneg this hJ'.le
        unfold cdiv
        exact_mod_cast neg_nonpos.2 this
      push_cast [cast_one] at h3
      calc _ ≤ (I.hi : ℝ) * 2 ^ B := mul_le_mul_of_nonneg_right hx.2 p.le
        _ ≤ _ := h3
        _ ≤ _ := mul_le_mul_of_nonpos_left hy.2 h4

theorem sqrt_sound (hx : I.Mem B x) (hx0 : 0 ≤ x) : (I.sqrt B).Mem B (√x) := by
  have p := pow_pos' B
  have hs : √x * 2 ^ B = √(x * 2 ^ B * 2 ^ B) := by
    rw [mul_assoc, Real.sqrt_mul hx0, Real.sqrt_mul_self p.le]
  have u0 : 0 ≤ x * 2 ^ B := by positivity
  have hhi : (0 : ℝ) ≤ I.hi := u0.trans hx.2
  constructor
  · rw [hs]
    refine Real.le_sqrt_of_sq_le ?_
    rcases le_or_gt I.lo 0 with h | h
    · have : (I.lo * one B).toNat = 0 :=
        Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (one_pos B).le)
      simp only [sqrt, this, Nat.sqrt_zero]
      norm_num
      positivity
    · have h0 : 0 ≤ I.lo * one B := mul_nonneg h.le (one_pos B).le
      have h1 : ((Nat.sqrt (I.lo * one B).toNat : ℤ) : ℝ) ^ 2 ≤ (I.lo * one B : ℤ) := by
        have h2 := Nat.sqrt_le' (I.lo * one B).toNat
        have h3 : ((Nat.sqrt (I.lo * one B).toNat ^ 2 : ℕ) : ℤ) ≤ I.lo * one B := by
          rw [← Int.toNat_of_nonneg h0]; exact_mod_cast h2
        exact_mod_cast h3
      refine h1.trans ?_
      push_cast [cast_one]
      exact mul_le_mul_of_nonneg_right hx.1 p.le
  · rw [hs]
    refine Real.sqrt_le_iff.2 ⟨by simp only [sqrt]; positivity, ?_⟩
    have h0 : 0 ≤ I.hi * one B := mul_nonneg (by exact_mod_cast hhi) (one_pos B).le
    have h1 : ((I.hi * one B : ℤ) : ℝ) ≤ ((Nat.sqrt (I.hi * one B).toNat : ℤ) + 1 : ℝ) ^ 2 := by
      have h2 := (Nat.lt_succ_sqrt' (I.hi * one B).toNat).le
      have h3 : I.hi * one B ≤ (((Nat.sqrt (I.hi * one B).toNat + 1) ^ 2 : ℕ) : ℤ) := by
        conv_lhs => rw [← Int.toNat_of_nonneg h0]
        exact_mod_cast h2
      exact_mod_cast h3
    simp only [sqrt]
    push_cast [cast_one] at h1 ⊢
    exact (mul_le_mul_of_nonneg_right hx.2 p.le).trans h1

theorem min_sound (hx : I.Mem B x) (hy : J.Mem B y) : (I.min J).Mem B (Min.min x y) := by
  rw [Mem, min_mul_of_nonneg _ _ (pow_pos' B).le]
  simp only [min, Int.cast_min]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem max_sound (hx : I.Mem B x) (hy : J.Mem B y) : (I.max J).Mem B (Max.max x y) := by
  rw [Mem, max_mul_of_nonneg _ _ (pow_pos' B).le]
  simp only [max, Int.cast_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem abs_sound (hx : I.Mem B x) : I.abs.Mem B |x| := by
  have e : |x| * 2 ^ B = |x * 2 ^ B| := by rw [abs_mul, abs_of_pos (pow_pos' B)]
  rw [Mem, e]
  simp only [abs, Int.cast_max, Int.cast_neg, Int.cast_zero]
  refine ⟨max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _)) ?_), ?_⟩
  · exact (neg_le_neg hx.2).trans (neg_le_abs _)
  · rw [abs_le']
    exact ⟨hx.2.trans (le_max_right _ _), (neg_le_neg hx.1).trans (le_max_left _ _)⟩

theorem hull_left (h : I.Mem B x) : (I.hull J).Mem B x :=
  mem_mono h (min_le_left _ _) (le_max_left _ _)

theorem hull_right (h : J.Mem B x) : (I.hull J).Mem B x :=
  mem_mono h (min_le_right _ _) (le_max_right _ _)

theorem inter_sound (h : I.Mem B x) (h' : J.Mem B x) : (I.inter J).Mem B x := by
  simp only [Mem, inter, Int.cast_max, Int.cast_min]
  exact ⟨max_le h.1 h'.1, le_min h.2 h'.2⟩

theorem widen_sound {e : ℤ} (h : I.Mem B x) (hxy : |y - x| * 2 ^ B ≤ e) :
    (I.widen e).Mem B y := by
  have h1 : |(y - x) * 2 ^ B| ≤ e := by rwa [abs_mul, abs_of_pos (pow_pos' B)]
  have h2 := abs_le.1 h1
  simp only [Mem, widen, Int.cast_sub, Int.cast_add]
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

end Sound

/-! ### Division by a natural number, `sin` and `cos` -/

section Taylor

variable {B : ℕ} {I J X : DIv} {x : ℝ}

/-- Division by a positive integer. -/
def divNat (I : DIv) (k : ℕ) : DIv := ⟨I.lo / k, cdiv I.hi k⟩

theorem divNat_sound {k : ℕ} (hk : 0 < k) (hx : I.Mem B x) : (I.divNat k).Mem B (x / k) := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hr : (0 : ℝ) < k := by exact_mod_cast hk
  have e : x / k * 2 ^ B * k = x * 2 ^ B := by field_simp
  constructor
  · refine le_of_mul_le_mul_right ?_ hr
    rw [e]
    exact (div_floor_le (n := I.lo) hk').trans hx.1
  · refine le_of_mul_le_mul_right ?_ hr
    rw [e]
    exact hx.2.trans (le_cdiv_mul (n := I.hi) hk')

/-- The alternating factorial series in Horner form. -/
noncomputable def horner : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, m, s => 1 - s * horner n (m + 2) s / ((m + 1) * (m + 2) : ℕ)

/-- Integer evaluation of `horner`. -/
def hornerD (B : ℕ) (S : DIv) : ℕ → ℕ → DIv
  | 0, _ => pt 0
  | n + 1, m => (ofInt B 1).sub ((mul B S (hornerD B S n (m + 2))).divNat ((m + 1) * (m + 2)))

theorem hornerD_sound {S : DIv} {s : ℝ} (hs : S.Mem B s) (n : ℕ) :
    ∀ m, (hornerD B S n m).Mem B (horner n m s) := by
  induction n with
  | zero => intro m; simpa [hornerD, horner] using pt_sound (B := B) 0
  | succ n ih =>
    intro m
    have h := ofInt_sound (B := B) 1
    rw [Int.cast_one] at h
    exact sub_sound h (divNat_sound (by positivity) (mul_sound hs (ih (m + 2))))

lemma horner_eq (x : ℝ) (n : ℕ) : ∀ m : ℕ, horner n m (x ^ 2) =
    ∑ i ∈ Finset.range n, (-1) ^ i * x ^ (2 * i) * m.factorial / (m + 2 * i).factorial := by
  induction n with
  | zero => intro m; simp [horner]
  | succ n ih =>
    intro m
    rw [horner, ih, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_div, sub_eq_neg_add,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have e : m + 2 * (i + 1) = m + 2 + 2 * i := by ring
      have h1 : ((m + 2).factorial : ℝ) = (m + 2) * (m + 1) * m.factorial := by
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
      rw [e, h1]
      push_cast
      field_simp
      ring
    · have : (m.factorial : ℝ) ≠ 0 := by positivity
      simp [this]

lemma sinP_eq (n : ℕ) (x : ℝ) : sinP n x = x * horner n 1 (x * x) := by
  rw [← sq, horner_eq, sinP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.factorial_one, add_comm 1]; push_cast; ring

lemma cosP_eq (n : ℕ) (x : ℝ) : cosP n x = horner n 0 (x * x) := by
  rw [← sq, horner_eq, cosP]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.factorial_zero, zero_add]; push_cast; ring

/-- Bound for `4 ^ k / k!` in units of the last place. -/
def tailBound (B k : ℕ) : ℤ := ((4 ^ k * 2 ^ B / k.factorial + 1 : ℕ) : ℤ)

lemma le_tailBound {k : ℕ} (hx : |x| ≤ 4) : |x| ^ k / k.factorial * 2 ^ B ≤ tailBound B k := by
  have h1 : |x| ^ k ≤ 4 ^ k := by gcongr
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h2 : (4 : ℝ) ^ k * 2 ^ B / k.factorial ≤ tailBound B k := by
    have h3 : 4 ^ k * 2 ^ B < (4 ^ k * 2 ^ B / k.factorial + 1) * k.factorial := by
      exact (Nat.lt_mul_div_succ _ k.factorial_pos).trans_eq (mul_comm _ _)
    rw [div_le_iff₀ hf, tailBound]
    exact_mod_cast h3.le
  refine le_trans ?_ h2
  rw [div_mul_eq_mul_div]
  gcongr

/-- Enclosure of `sin` on an interval inside `[-4, 4]` from `n` Taylor terms. -/
def sinT (B n : ℕ) (X : DIv) : DIv :=
  (mul B X (hornerD B (mul B X X) n 1)).widen (tailBound B (2 * n + 1))

/-- Enclosure of `cos` on an interval inside `[-4, 4]` from `n` Taylor terms. -/
def cosT (B n : ℕ) (X : DIv) : DIv :=
  (hornerD B (mul B X X) n 0).widen (tailBound B (2 * n))

/-- The interval lies in `[-4, 4]`. -/
def small (B : ℕ) (X : DIv) : Bool := -(4 * one B) ≤ X.lo && X.hi ≤ 4 * one B

lemma abs_le_four (hX : X.small B) (hx : X.Mem B x) : |x| ≤ 4 := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hX
  have h1 : ((-(4 * one B) : ℤ) : ℝ) ≤ X.lo := Int.cast_le.2 hX.1
  have h2 : (X.hi : ℝ) ≤ ((4 * one B : ℤ) : ℝ) := Int.cast_le.2 hX.2
  push_cast [cast_one] at h1 h2
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (pow_pos' B) <;> linarith [hx.1, hx.2]

theorem sinT_sound (n : ℕ) (hX : X.small B) (hx : X.Mem B x) :
    (sinT B n X).Mem B (Real.sin x) := by
  refine widen_sound (x := sinP n x) ?_ ?_
  · rw [sinP_eq]
    exact mul_sound hx (hornerD_sound (mul_sound hx hx) n 1)
  · exact (mul_le_mul_of_nonneg_right (abs_sin_sub_sinP_le n x) (pow_pos' B).le).trans
      (le_tailBound (abs_le_four hX hx))

theorem cosT_sound (n : ℕ) (hX : X.small B) (hx : X.Mem B x) :
    (cosT B n X).Mem B (Real.cos x) := by
  refine widen_sound (x := cosP n x) ?_ ?_
  · rw [cosP_eq]
    exact hornerD_sound (mul_sound hx hx) n 0
  · exact (mul_le_mul_of_nonneg_right (abs_cos_sub_cosP_le n x) (pow_pos' B).le).trans
      (le_tailBound (abs_le_four hX hx))

/-- Enclosure of `π` from twenty decimals. -/
def piD (B : ℕ) : DIv :=
  ⟨314159265358979323846 * one B / 10 ^ 20, cdiv (314159265358979323847 * one B) (10 ^ 20)⟩

theorem piD_sound : (piD B).Mem B Real.pi := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have p := pow_pos' B
  constructor
  · refine le_of_mul_le_mul_right ((div_floor_le (by norm_num : (0 : ℤ) < 10 ^ 20)).trans ?_)
      (by norm_num : (0 : ℝ) < ((10 ^ 20 : ℤ) : ℝ))
    push_cast [cast_one]
    nlinarith
  · refine le_of_mul_le_mul_right (le_trans ?_ (le_cdiv_mul (by norm_num : (0 : ℤ) < 10 ^ 20)))
      (by norm_num : (0 : ℝ) < ((10 ^ 20 : ℤ) : ℝ))
    push_cast [cast_one]
    nlinarith

/-- Enclosure of `π / 8`. -/
def hD (B : ℕ) : DIv := (piD B).divNat 8

theorem hD_sound : (hD B).Mem B (Real.pi / 8) := by
  simpa [hD] using divNat_sound (k := 8) (by norm_num) (piD_sound (B := B))

end Taylor

/-! ### Hulls over a range of cells -/

section Range

/-- The hull of `f k, …, f (k + n)`. -/
def hullFrom (f : ℕ → DIv) : ℕ → ℕ → DIv
  | 0, k => f k
  | n + 1, k => (f k).hull (hullFrom f n (k + 1))

theorem hullFrom_sound {B : ℕ} {x : ℝ} {f : ℕ → DIv} (n : ℕ) : ∀ {k m : ℕ}, k ≤ m → m ≤ k + n →
    (f m).Mem B x → (hullFrom f n k).Mem B x := by
  induction n with
  | zero => intro k m h1 h2 h; rwa [hullFrom, show k = m by omega]
  | succ n ih =>
    intro k m h1 h2 h
    rcases h1.eq_or_lt with rfl | h3
    · exact hull_left h
    · exact hull_right (ih h3 (by omega) h)

/-- The index in `{0, …, n}` of the cell of width `w` containing the integer `z`. -/
def cellIx (n : ℕ) (w z : ℤ) : ℕ := Min.min n (z / w).toNat

/-- The hull of `f` over all cells of width `w` which meet the interval. -/
def overCells (n : ℕ) (w : ℤ) (I : DIv) (f : ℕ → DIv) : DIv :=
  hullFrom f (cellIx n w I.hi - cellIx n w I.lo) (cellIx n w I.lo)

/-- Soundness of the cell loop: it is enough to treat the cell `min n ⌊X / w⌋` of the point. -/
theorem overCells_sound {B n : ℕ} {w : ℤ} (hw : 0 < w) {I : DIv} {f : ℕ → DIv} {X x : ℝ}
    (hX0 : 0 ≤ X) (h1 : (I.lo : ℝ) ≤ X) (h2 : X ≤ I.hi)
    (hf : ∀ m, cellIx n w I.lo ≤ m → m ≤ cellIx n w I.hi → m = Min.min n ⌊X / w⌋₊ →
      (f m).Mem B x) : (overCells n w I f).Mem B x := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hXw : 0 ≤ X / w := by positivity
  have l1 : cellIx n w I.lo ≤ Min.min n ⌊X / w⌋₊ := by
    refine min_le_min le_rfl (Nat.le_floor ?_)
    rcases le_total 0 (I.lo / w) with h | h
    · have h3 : (((I.lo / w).toNat : ℤ) : ℝ) = ((I.lo / w : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      rw [Int.cast_natCast] at h3
      rw [h3, le_div_iff₀ hw']
      exact (div_floor_le hw).trans h1
    · rw [Int.toNat_of_nonpos h]
      simpa using hXw
  have l2 : Min.min n ⌊X / w⌋₊ ≤ cellIx n w I.hi := by
    refine min_le_min le_rfl ?_
    have h3 : ((⌊X / w⌋₊ : ℕ) : ℝ) * w ≤ X := by
      rw [← le_div_iff₀ hw']; exact Nat.floor_le hXw
    have h4 : ((⌊X / w⌋₊ : ℕ) : ℤ) * w ≤ I.hi := by exact_mod_cast h3.trans h2
    have h5 := (Int.le_ediv_iff_mul_le hw).2 h4
    omega
  exact hullFrom_sound _ l1 (by omega) (hf _ l1 l2 rfl)

end Range

/-! ### Lookup tables -/

/-- One cell of a piecewise linear table: `f x ≈ (c0 + c1 (x - xₖ)) / 2 ^ B` up to `err / 2 ^ B`. -/
structure Entry where
  c0 : ℤ
  c1 : ℤ
  err : ℤ
deriving DecidableEq, Repr

section Tables

variable {B sh n : ℕ} {f : ℝ → ℝ} {T : ℕ → Entry} {I : DIv} {x : ℝ}

/-- Correctness of an entry on the cell `[k / 2 ^ sh, (k + 1) / 2 ^ sh]`. -/
def ValidEntry (f : ℝ → ℝ) (B sh k : ℕ) (e : Entry) : Prop :=
  ∀ x : ℝ, (k : ℝ) / 2 ^ sh ≤ x → x ≤ ((k : ℝ) + 1) / 2 ^ sh →
    |f x * 2 ^ B - (e.c0 + e.c1 * (x - k / 2 ^ sh))| ≤ e.err

/-- Evaluation of one entry on an interval of its cell; `d` is the offset of an end point. -/
def evalEntry (B sh k : ℕ) (e : Entry) (I : DIv) : DIv :=
  let z : ℤ := k * one (B - sh)
  let dl := Max.max 0 (I.lo - z)
  let dh := Min.min (one (B - sh)) (I.hi - z)
  if 0 ≤ e.c1 then ⟨e.c0 + shr B (e.c1 * dl) - e.err, e.c0 + shrU B (e.c1 * dh) + e.err⟩
  else ⟨e.c0 + shr B (e.c1 * dh) - e.err, e.c0 + shrU B (e.c1 * dl) + e.err⟩

theorem evalEntry_sound (hsh : sh ≤ B) {k : ℕ} {e : Entry} (he : ValidEntry f B sh k e)
    (hx : I.Mem B x) (h1 : (k : ℝ) / 2 ^ sh ≤ x) (h2 : x ≤ ((k : ℝ) + 1) / 2 ^ sh) :
    (evalEntry B sh k e I).Mem B (f x) := by
  have p := pow_pos' B
  have hq : (0 : ℝ) < 2 ^ sh := by positivity
  have hB : (2 : ℝ) ^ B = 2 ^ (B - sh) * 2 ^ sh := by rw [← pow_add, Nat.sub_add_cancel hsh]
  have hv := abs_le.1 (he x h1 h2)
  obtain ⟨d, hd⟩ : ∃ d, d = (x - k / 2 ^ sh) * 2 ^ B := ⟨_, rfl⟩
  have ed : d = x * 2 ^ B - ((k * one (B - sh) : ℤ) : ℝ) := by
    rw [hd]; push_cast [cast_one]; rw [sub_mul, hB]; field_simp
  have d0 : 0 ≤ d := by rw [hd]; exact mul_nonneg (sub_nonneg.2 h1) p.le
  have d1 : d ≤ 2 ^ (B - sh) := by
    have h3 : x - k / 2 ^ sh ≤ 1 / 2 ^ sh := by rw [add_div] at h2; linarith
    calc d ≤ 1 / 2 ^ sh * 2 ^ B := by rw [hd]; gcongr
      _ = _ := by rw [hB]; field_simp
  have e1 : (e.c1 : ℝ) * (x - k / 2 ^ sh) * 2 ^ B = e.c1 * d := by rw [hd]; ring
  have dl : ((Max.max 0 (I.lo - k * one (B - sh)) : ℤ) : ℝ) ≤ d := by
    rw [Int.cast_max]
    refine max_le (by simpa using d0) ?_
    rw [Int.cast_sub, ed]; linarith [hx.1]
  have dh : d ≤ ((Min.min (one (B - sh)) (I.hi - k * one (B - sh)) : ℤ) : ℝ) := by
    rw [Int.cast_min]
    refine le_min (by rwa [cast_one]) ?_
    rw [Int.cast_sub, ed]; linarith [hx.2]
  have lower {t : ℤ} (h : ((e.c1 * t : ℤ) : ℝ) ≤ e.c1 * d) :
      ((e.c0 + shr B (e.c1 * t) - e.err : ℤ) : ℝ) ≤ f x * 2 ^ B := by
    have h3 : (shr B (e.c1 * t) : ℝ) ≤ e.c1 * (x - k / 2 ^ sh) := by
      refine le_of_mul_le_mul_right ((shr_mul_le _).trans ?_) p
      rwa [e1]
    push_cast
    linarith [hv.1]
  have upper {t : ℤ} (h : (e.c1 : ℝ) * d ≤ ((e.c1 * t : ℤ) : ℝ)) :
      f x * 2 ^ B ≤ ((e.c0 + shrU B (e.c1 * t) + e.err : ℤ) : ℝ) := by
    have h3 : (e.c1 : ℝ) * (x - k / 2 ^ sh) ≤ (shrU B (e.c1 * t) : ℝ) := by
      refine le_of_mul_le_mul_right (le_trans ?_ (le_shrU_mul _)) p
      rwa [e1]
    push_cast
    linarith [hv.2]
  simp only [evalEntry]
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ e.c1 := by exact_mod_cast hc
    constructor
    · refine lower ?_
      rw [Int.cast_mul]; exact mul_le_mul_of_nonneg_left dl hc'
    · refine upper ?_
      rw [Int.cast_mul]; exact mul_le_mul_of_nonneg_left dh hc'
  · have hc' : (e.c1 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hc).le
    constructor
    · refine lower ?_
      rw [Int.cast_mul]; exact mul_le_mul_of_nonpos_left dh hc'
    · refine upper ?_
      rw [Int.cast_mul]; exact mul_le_mul_of_nonpos_left dl hc'

/-- Table evaluation on `[0, (n + 1) / 2 ^ sh]`: the hull over the cells which meet the interval.
On an interval inside one cell this costs two integer products. -/
def evalTable (B sh n : ℕ) (T : ℕ → Entry) (I : DIv) : DIv :=
  overCells n (one (B - sh)) I fun k => evalEntry B sh k (T k) I

/-- **Soundness of table lookup.** -/
theorem evalTable_sound (hsh : sh ≤ B) (hT : ∀ k ≤ n, ValidEntry f B sh k (T k))
    (hx : I.Mem B x) (hx0 : 0 ≤ x) (hx1 : x ≤ ((n : ℝ) + 1) / 2 ^ sh) :
    (evalTable B sh n T I).Mem B (f x) := by
  have hq : (0 : ℝ) < 2 ^ sh := by positivity
  have hB : (2 : ℝ) ^ B = 2 ^ (B - sh) * 2 ^ sh := by rw [← pow_add, Nat.sub_add_cancel hsh]
  have p' : (0 : ℝ) < 2 ^ (B - sh) := by positivity
  have hX : x * 2 ^ B / (one (B - sh) : ℤ) = x * 2 ^ sh := by
    rw [cast_one, hB]; field_simp
  refine overCells_sound (X := x * 2 ^ B) (one_pos _) (by positivity) hx.1 hx.2 ?_
  intro m _ _ hm
  rw [hX] at hm
  have hxs : 0 ≤ x * 2 ^ sh := by positivity
  refine evalEntry_sound hsh (hT m (hm ▸ min_le_left _ _)) hx ?_ ?_
  · rw [div_le_iff₀ hq]
    refine le_trans ?_ (Nat.floor_le hxs)
    exact_mod_cast hm ▸ min_le_right _ _
  · rw [le_div_iff₀ hq] at hx1 ⊢
    rcases le_total n ⌊x * 2 ^ sh⌋₊ with h | h
    · rw [hm, min_eq_left h]; exact hx1
    · rw [hm, min_eq_right h]; exact (Nat.lt_floor_add_one _).le

/-- Evaluation of a table of a monotone function: one lookup per end point. -/
def evalMono (B sh n : ℕ) (T : ℕ → Entry) (I : DIv) : DIv :=
  ⟨(evalTable B sh n T (pt I.lo)).lo, (evalTable B sh n T (pt I.hi)).hi⟩

/-- Evaluation of a table of an antitone function: one lookup per end point. -/
def evalAnti (B sh n : ℕ) (T : ℕ → Entry) (I : DIv) : DIv :=
  ⟨(evalTable B sh n T (pt I.hi)).lo, (evalTable B sh n T (pt I.lo)).hi⟩

private lemma endpoint (hsh : sh ≤ B) (hT : ∀ k ≤ n, ValidEntry f B sh k (T k)) {z : ℤ}
    (h0 : 0 ≤ z) (h1 : z ≤ (n + 1) * one (B - sh)) :
    (z : ℝ) / 2 ^ B ∈ Set.Icc (0 : ℝ) ((n + 1) / 2 ^ sh) ∧
      (evalTable B sh n T (pt z)).Mem B (f (z / 2 ^ B)) := by
  have hB : (2 : ℝ) ^ B = 2 ^ (B - sh) * 2 ^ sh := by rw [← pow_add, Nat.sub_add_cancel hsh]
  have h0' : (0 : ℝ) ≤ z := by exact_mod_cast h0
  have h1' : (z : ℝ) ≤ (n + 1) * 2 ^ (B - sh) := by
    have := (Int.cast_le (R := ℝ)).2 h1
    push_cast [cast_one] at this
    exact this
  have m0 : (0 : ℝ) ≤ z / 2 ^ B := by positivity
  have m1 : (z : ℝ) / 2 ^ B ≤ (n + 1) / 2 ^ sh := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hB, ← mul_assoc]
    gcongr
  exact ⟨⟨m0, m1⟩, evalTable_sound hsh hT (pt_sound z) m0 m1⟩

theorem evalMono_sound (hsh : sh ≤ B) (hT : ∀ k ≤ n, ValidEntry f B sh k (T k))
    (hf : MonotoneOn f (Set.Icc 0 ((n + 1) / 2 ^ sh))) (hx : I.Mem B x) (h0 : 0 ≤ I.lo)
    (h1 : I.hi ≤ (n + 1) * one (B - sh)) : (evalMono B sh n T I).Mem B (f x) := by
  have p := pow_pos' B
  have hlh : I.lo ≤ I.hi := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨a1, a2⟩ := endpoint hsh hT h0 (hlh.trans h1)
  obtain ⟨b1, b2⟩ := endpoint hsh hT (h0.trans hlh) h1
  have l : (I.lo : ℝ) / 2 ^ B ≤ x := (div_le_iff₀ p).2 hx.1
  have u : x ≤ (I.hi : ℝ) / 2 ^ B := (le_div_iff₀ p).2 hx.2
  have hxm : x ∈ Set.Icc (0 : ℝ) ((n + 1) / 2 ^ sh) := ⟨a1.1.trans l, u.trans b1.2⟩
  exact ⟨a2.1.trans (mul_le_mul_of_nonneg_right (hf a1 hxm l) p.le),
    (mul_le_mul_of_nonneg_right (hf hxm b1 u) p.le).trans b2.2⟩

theorem evalAnti_sound (hsh : sh ≤ B) (hT : ∀ k ≤ n, ValidEntry f B sh k (T k))
    (hf : AntitoneOn f (Set.Icc 0 ((n + 1) / 2 ^ sh))) (hx : I.Mem B x) (h0 : 0 ≤ I.lo)
    (h1 : I.hi ≤ (n + 1) * one (B - sh)) : (evalAnti B sh n T I).Mem B (f x) := by
  have p := pow_pos' B
  have hlh : I.lo ≤ I.hi := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨a1, a2⟩ := endpoint hsh hT h0 (hlh.trans h1)
  obtain ⟨b1, b2⟩ := endpoint hsh hT (h0.trans hlh) h1
  have l : (I.lo : ℝ) / 2 ^ B ≤ x := (div_le_iff₀ p).2 hx.1
  have u : x ≤ (I.hi : ℝ) / 2 ^ B := (le_div_iff₀ p).2 hx.2
  have hxm : x ∈ Set.Icc (0 : ℝ) ((n + 1) / 2 ^ sh) := ⟨a1.1.trans l, u.trans b1.2⟩
  exact ⟨b2.1.trans (mul_le_mul_of_nonneg_right (hf hxm b1 u) p.le),
    (mul_le_mul_of_nonneg_right (hf a1 hxm l) p.le).trans a2.2⟩

/-- Binary trees of entries: lookup costs one comparison per level. -/
inductive ETree where
  | leaf (e : Entry)
  | node (l r : ETree)

/-- Lookup in a tree of depth `d`. -/
def ETree.get : ETree → ℕ → ℕ → Entry
  | .leaf e, _, _ => e
  | .node l _, 0, _ => l.get 0 0
  | .node l r, d + 1, k => if k < 2 ^ d then l.get d k else r.get d (k - 2 ^ d)

/-- Check of all entries of a tree of depth `d` whose first index is `k`. -/
def ETree.all (p : ℕ → Entry → Bool) : ETree → ℕ → ℕ → Bool
  | .leaf e, 0, k => p k e
  | .node l r, d + 1, k => l.all p d k && r.all p d (k + 2 ^ d)
  | _, _, _ => false

theorem ETree.get_of_all {p : ℕ → Entry → Bool} : ∀ {t : ETree} {d s : ℕ}, t.all p d s = true →
    ∀ k < 2 ^ d, p (s + k) (t.get d k) = true
  | .leaf e, 0, s, h, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simpa [ETree.all, ETree.get] using h
  | .node l r, d + 1, s, h, k, hk => by
    simp only [ETree.all, Bool.and_eq_true] at h
    simp only [ETree.get]
    split_ifs with hd
    · exact ETree.get_of_all h.1 k hd
    · have h1 := ETree.get_of_all h.2 (k - 2 ^ d) (by rw [pow_succ] at hk; omega)
      rwa [show s + 2 ^ d + (k - 2 ^ d) = s + k by omega] at h1
  | .leaf _, _ + 1, _, h, _, _ => by simp [ETree.all] at h
  | .node _ _, 0, _, h, _, _ => by simp [ETree.all] at h

/-! ### Integer check of the entries -/

/-- Distance of the farther end point of an interval from an integer. -/
def farDist (I : DIv) (c : ℤ) : ℤ := Max.max (I.hi - c) (c - I.lo)

lemma abs_sub_le_farDist (hx : I.Mem B x) (c : ℤ) : |x * 2 ^ B - c| ≤ farDist I c := by
  rw [farDist, Int.cast_max, abs_le']
  constructor
  · refine le_trans ?_ (le_max_left _ _); push_cast; linarith [hx.2]
  · refine le_trans ?_ (le_max_right _ _); push_cast; linarith [hx.1]

/-- The Taylor remainder check of an entry: `I₀`, `I₁` enclose value and slope at the left end
point and `m / 2 ^ B` bounds the second derivative on the cell. -/
def checkEntry (sh : ℕ) (I₀ I₁ : DIv) (m : ℤ) (e : Entry) : Bool :=
  0 ≤ m &&
    farDist I₀ e.c0 * (2 * 4 ^ sh) + farDist I₁ e.c1 * (2 * 2 ^ sh) + m ≤ e.err * (2 * 4 ^ sh)

theorem checkEntry_sound {k : ℕ} {e : Entry} {I₀ I₁ : DIv} {m : ℤ} {y₀ y₁ : ℝ}
    (hc : checkEntry sh I₀ I₁ m e = true) (h₀ : I₀.Mem B y₀) (h₁ : I₁.Mem B y₁)
    (hf : ∀ x : ℝ, (k : ℝ) / 2 ^ sh ≤ x → x ≤ ((k : ℝ) + 1) / 2 ^ sh →
      |f x - (y₀ + y₁ * (x - k / 2 ^ sh))| ≤ m / 2 ^ B * (x - k / 2 ^ sh) ^ 2 / 2) :
    ValidEntry f B sh k e := by
  intro x hx1 hx2
  have p := pow_pos' B
  have hq : (0 : ℝ) < 2 ^ sh := by positivity
  have h1 := hf x hx1 hx2
  obtain ⟨d, hd⟩ : ∃ d, d = x - k / 2 ^ sh := ⟨_, rfl⟩
  rw [← hd] at h1 ⊢
  have d0 : 0 ≤ d := by rw [hd]; exact sub_nonneg.2 hx1
  have d1 : d * 2 ^ sh ≤ 1 := by
    rw [← le_div_iff₀ hq, hd]; rw [add_div] at hx2; linarith
  have a0 := abs_sub_le_farDist h₀ e.c0
  have a1 := abs_sub_le_farDist h₁ e.c1
  have f1 : (0 : ℝ) ≤ farDist I₁ e.c1 := (abs_nonneg _).trans a1
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast hc.1
  have hc' : (farDist I₀ e.c0 : ℝ) * (2 * 4 ^ sh) + farDist I₁ e.c1 * (2 * 2 ^ sh) + m ≤
      e.err * (2 * 4 ^ sh) := by exact_mod_cast hc.2
  have h4 : (4 : ℝ) ^ sh = 2 ^ sh * 2 ^ sh := by rw [← mul_pow]; norm_num
  -- the total error in units of the last place
  have key : |f x * 2 ^ B - (e.c0 + e.c1 * d)| ≤
      farDist I₀ e.c0 + farDist I₁ e.c1 * d + m * d ^ 2 / 2 := by
    have e1 : f x * 2 ^ B - (e.c0 + e.c1 * d) = (f x - (y₀ + y₁ * d)) * 2 ^ B +
        (y₀ * 2 ^ B - e.c0) + (y₁ * 2 ^ B - e.c1) * d := by ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos p, abs_of_nonneg d0]
    have h5 : |f x - (y₀ + y₁ * d)| * 2 ^ B ≤ m * d ^ 2 / 2 := by
      calc _ ≤ (m : ℝ) / 2 ^ B * d ^ 2 / 2 * 2 ^ B := by gcongr
        _ = _ := by field_simp
    have h6 := mul_le_mul_of_nonneg_right a1 d0
    linarith
  have hq2 : (0 : ℝ) < 2 * 4 ^ sh := by positivity
  refine key.trans (le_of_mul_le_mul_right (le_trans ?_ hc') hq2)
  have b1 : (farDist I₁ e.c1 : ℝ) * d * (2 * 4 ^ sh) ≤ farDist I₁ e.c1 * (2 * 2 ^ sh) := by
    calc _ = (farDist I₁ e.c1 : ℝ) * (2 * 2 ^ sh) * (d * 2 ^ sh) := by rw [h4]; ring
      _ ≤ (farDist I₁ e.c1 : ℝ) * (2 * 2 ^ sh) * 1 := by gcongr
      _ = _ := mul_one _
  have b2 : (m : ℝ) * d ^ 2 / 2 * (2 * 4 ^ sh) ≤ m := by
    have h7 : (d * 2 ^ sh) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) d1
    calc _ = (m : ℝ) * (d * 2 ^ sh) ^ 2 := by rw [h4]; ring
      _ ≤ m * 1 := by gcongr
      _ = m := mul_one _
  rw [add_mul, add_mul]
  linarith

/-- The left end point of the cell `k`. -/
def nodeD (B sh k : ℕ) : DIv := pt (k * one (B - sh))

lemma nodeD_sound (hsh : sh ≤ B) (k : ℕ) : (nodeD B sh k).Mem B ((k : ℝ) / 2 ^ sh) := by
  have hB : (2 : ℝ) ^ B = 2 ^ (B - sh) * 2 ^ sh := by rw [← pow_add, Nat.sub_add_cancel hsh]
  have h := pt_sound (B := B) (k * one (B - sh))
  have e : ((k * one (B - sh) : ℤ) : ℝ) / 2 ^ B = k / 2 ^ sh := by
    push_cast [cast_one]; rw [hB]; field_simp
  rwa [e] at h

/-- Check of an entry for `x ↦ sin (θ x)`, `θ ∈ Θ`, with `n` Taylor terms. -/
def checkSin (B sh n : ℕ) (Θ : DIv) (k : ℕ) (e : Entry) : Bool :=
  (mul B Θ (nodeD B sh k)).small B &&
    checkEntry sh (sinT B n (mul B Θ (nodeD B sh k)))
      (mul B Θ (cosT B n (mul B Θ (nodeD B sh k)))) (mul B Θ Θ).hi e

/-- Check of an entry for `x ↦ cos (θ x)`, `θ ∈ Θ`, with `n` Taylor terms. -/
def checkCos (B sh n : ℕ) (Θ : DIv) (k : ℕ) (e : Entry) : Bool :=
  (mul B Θ (nodeD B sh k)).small B &&
    checkEntry sh (cosT B n (mul B Θ (nodeD B sh k)))
      (mul B Θ (sinT B n (mul B Θ (nodeD B sh k)))).neg (mul B Θ Θ).hi e

private lemma scaled_remainder {Θ : DIv} {θ : ℝ} (hΘ : Θ.Mem B θ) (u : ℝ) :
    (θ * u) ^ 2 / 2 ≤ ((mul B Θ Θ).hi : ℝ) / 2 ^ B * u ^ 2 / 2 := by
  have h : θ * θ ≤ ((mul B Θ Θ).hi : ℝ) / 2 ^ B := (le_div_iff₀ (pow_pos' B)).2 (mul_sound hΘ hΘ).2
  rw [mul_pow, sq θ]
  gcongr

theorem checkSin_sound (hsh : sh ≤ B) {Θ : DIv} {θ : ℝ} (hΘ : Θ.Mem B θ) {k : ℕ} {e : Entry}
    (hc : checkSin B sh n Θ k e = true) : ValidEntry (fun x => Real.sin (θ * x)) B sh k e := by
  simp only [checkSin, Bool.and_eq_true] at hc
  have hY := mul_sound hΘ (nodeD_sound hsh k)
  refine checkEntry_sound hc.2 (sinT_sound n hc.1 hY) (mul_sound hΘ (cosT_sound n hc.1 hY)) ?_
  intro x _ _
  have h := sin_taylor_one (θ * (k / 2 ^ sh)) (θ * x)
  rw [← mul_sub] at h
  convert h.trans (scaled_remainder hΘ _) using 3
  ring

theorem checkCos_sound (hsh : sh ≤ B) {Θ : DIv} {θ : ℝ} (hΘ : Θ.Mem B θ) {k : ℕ} {e : Entry}
    (hc : checkCos B sh n Θ k e = true) : ValidEntry (fun x => Real.cos (θ * x)) B sh k e := by
  simp only [checkCos, Bool.and_eq_true] at hc
  have hY := mul_sound hΘ (nodeD_sound hsh k)
  refine checkEntry_sound hc.2 (cosT_sound n hc.1 hY)
    (neg_sound (mul_sound hΘ (sinT_sound n hc.1 hY))) ?_
  intro x _ _
  have h := cos_taylor_one (θ * (k / 2 ^ sh)) (θ * x)
  rw [← mul_sub] at h
  convert h.trans (scaled_remainder hΘ _) using 3
  ring

/-- Both end points lie in `[-3 / 2, 3 / 2]`. -/
def acute (B : ℕ) (z : ℤ) : Bool := -(3 * one B) ≤ 2 * z && 2 * z ≤ 3 * one B

private lemma acute_sound {z : ℤ} (h : acute B z = true) :
    -(3 / 2) ≤ (z : ℝ) / 2 ^ B ∧ (z : ℝ) / 2 ^ B ≤ 3 / 2 := by
  simp only [acute, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ((-(3 * one B) : ℤ) : ℝ) ≤ ((2 * z : ℤ) : ℝ) := Int.cast_le.2 h.1
  have h2 : ((2 * z : ℤ) : ℝ) ≤ ((3 * one B : ℤ) : ℝ) := Int.cast_le.2 h.2
  push_cast [cast_one] at h1 h2
  have p := pow_pos' B
  constructor
  · rw [le_div_iff₀ p]; linarith
  · rw [div_le_iff₀ p]; linarith

private lemma acute_small {z : ℤ} (h : acute B z = true) : (pt z).small B = true := by
  have := one_pos B
  simp only [acute, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : -(4 * one B) ≤ z := by linarith [h.1]
  have h2 : z ≤ 4 * one B := by linarith [h.2]
  simp [small, pt, h1, h2]

private lemma le_of_hi_le_lo {y : ℝ} (hx : I.Mem B x) {J : DIv} (hy : J.Mem B y)
    (h : I.hi ≤ J.lo) : x ≤ y :=
  le_of_mul_le_mul_right ((hx.2.trans (Int.cast_le.2 h)).trans hy.1) (pow_pos' B)

private lemma mem_of_bounds {l u : ℤ} (h1 : (l : ℝ) / 2 ^ B ≤ x) (h2 : x ≤ (u : ℝ) / 2 ^ B) :
    (⟨l, u⟩ : DIv).Mem B x :=
  ⟨(div_le_iff₀ (pow_pos' B)).1 h1, (le_div_iff₀ (pow_pos' B)).1 h2⟩

/-- Check of an entry for `arctan`; the value at the node is certified by `tan`. -/
def checkArctan (B sh n : ℕ) (w : ℤ) (k : ℕ) (e : Entry) : Bool :=
  let X := nodeD B sh k
  let l := pt (e.c0 - w)
  let u := pt (e.c0 + w)
  let D := (ofInt B 1).add (mul B X X)
  acute B (e.c0 - w) && acute B (e.c0 + w) &&
    (sinT B n l).hi ≤ (mul B X (cosT B n l)).lo && (mul B X (cosT B n u)).hi ≤ (sinT B n u).lo &&
    0 < D.lo && checkEntry sh ⟨e.c0 - w, e.c0 + w⟩ ((ofInt B 1).div B D) (one B) e

theorem checkArctan_sound (hsh : sh ≤ B) {w : ℤ} {k : ℕ} {e : Entry}
    (hc : checkArctan B sh n w k e = true) : ValidEntry Real.arctan B sh k e := by
  simp only [checkArctan, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  have hX := nodeD_sound hsh k
  have hp := Real.pi_gt_three
  have b1 := acute_sound h1
  have b2 := acute_sound h2
  have tan_eq {t : ℝ} (ht : -(3 / 2) ≤ t ∧ t ≤ 3 / 2) :
      0 < Real.cos t ∧ Real.arctan (Real.tan t) = t :=
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Real.arctan_tan (by linarith [ht.1]) (by linarith [ht.2])⟩
  have l1 := le_of_hi_le_lo (sinT_sound n (acute_small h1) (pt_sound _))
    (mul_sound hX (cosT_sound n (acute_small h1) (pt_sound _))) h3
  have l2 := le_of_hi_le_lo (mul_sound hX (cosT_sound n (acute_small h2) (pt_sound _)))
    (sinT_sound n (acute_small h2) (pt_sound _)) h4
  have m0 : (⟨e.c0 - w, e.c0 + w⟩ : DIv).Mem B (Real.arctan (k / 2 ^ sh)) := by
    refine mem_of_bounds ?_ ?_
    · rw [← (tan_eq b1).2]
      refine Real.arctan_mono ?_
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (tan_eq b1).1]
      exact l1
    · rw [← (tan_eq b2).2]
      refine Real.arctan_mono ?_
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (tan_eq b2).1]
      exact l2
  have one' := ofInt_sound (B := B) 1
  rw [Int.cast_one] at one'
  refine checkEntry_sound h6 m0 (div_sound one' (add_sound one' (mul_sound hX hX)) h5) ?_
  intro x _ _
  have h := arctan_taylor_one (k / 2 ^ sh) x
  rw [cast_one, div_self (pow_pos' B).ne', one_mul, ← sq]
  exact h

/-- Check of an entry for `arcsin`; `m / 2 ^ B` has to bound the second derivative on the cell. -/
def checkArcsin (B sh n : ℕ) (w m : ℤ) (k : ℕ) (e : Entry) : Bool :=
  let X := nodeD B sh k
  let D := sqrt B ((ofInt B 1).sub (mul B X X))
  let N : ℤ := 4 ^ sh
  acute B (e.c0 - w) && acute B (e.c0 + w) &&
    (sinT B n (pt (e.c0 - w))).hi ≤ X.lo && X.hi ≤ (sinT B n (pt (e.c0 + w))).lo &&
    k + 1 < 2 ^ sh && 0 ≤ m &&
    ((k : ℤ) + 1) ^ 2 * N ^ 2 * 4 ^ B ≤ m ^ 2 * (N - ((k : ℤ) + 1) ^ 2) ^ 3 &&
    0 < D.lo && checkEntry sh ⟨e.c0 - w, e.c0 + w⟩ ((ofInt B 1).div B D) m e

theorem checkArcsin_sound (hsh : sh ≤ B) {w m : ℤ} {k : ℕ} {e : Entry}
    (hc : checkArcsin B sh n w m k e = true) : ValidEntry Real.arcsin B sh k e := by
  simp only [checkArcsin, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  have hX := nodeD_sound hsh k
  have hp := Real.pi_gt_three
  have p := pow_pos' B
  have hq : (0 : ℝ) < 2 ^ sh := by positivity
  have b1 := acute_sound h1
  have b2 := acute_sound h2
  have k1 : ((k : ℝ) + 1) / 2 ^ sh < 1 := by
    rw [div_lt_one hq]; exact_mod_cast h5
  have k0 : (k : ℝ) / 2 ^ sh ≤ (k + 1) / 2 ^ sh := by gcongr; linarith
  have kn : (0 : ℝ) ≤ k / 2 ^ sh := by positivity
  have hk : (k : ℝ) / 2 ^ sh ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have l1 := le_of_hi_le_lo (sinT_sound n (acute_small h1) (pt_sound _)) hX h3
  have l2 := le_of_hi_le_lo hX (sinT_sound n (acute_small h2) (pt_sound _)) h4
  have m0 : (⟨e.c0 - w, e.c0 + w⟩ : DIv).Mem B (Real.arcsin (k / 2 ^ sh)) :=
    mem_of_bounds
      ((Real.le_arcsin_iff_sin_le ⟨by linarith [b1.1], by linarith [b1.2]⟩ hk).2 l1)
      ((Real.arcsin_le_iff_le_sin hk ⟨by linarith [b2.1], by linarith [b2.2]⟩).2 l2)
  have one' := ofInt_sound (B := B) 1
  rw [Int.cast_one] at one'
  have hs : 0 ≤ 1 - (k : ℝ) / 2 ^ sh * (k / 2 ^ sh) := by nlinarith
  refine checkEntry_sound h9 m0
    (div_sound one' (sqrt_sound (sub_sound one' (mul_sound hX hX)) hs) h8) ?_
  intro x hx1 hx2
  rw [← sq]
  have m1 : (0 : ℝ) ≤ m := by exact_mod_cast h6
  refine arcsin_taylor_one k1 (div_nonneg m1 p.le) ?_ (by rw [abs_of_nonneg kn]; exact k0)
    (by rw [abs_of_nonneg (kn.trans hx1)]; exact hx2)
  have h7' : ((k : ℝ) + 1) ^ 2 * (4 ^ sh) ^ 2 * 4 ^ B ≤
      m ^ 2 * (4 ^ sh - ((k : ℝ) + 1) ^ 2) ^ 3 := by exact_mod_cast h7
  have f1 : (4 : ℝ) ^ sh = (2 ^ sh) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have f2 : (4 : ℝ) ^ B = (2 ^ B) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [f1, f2] at h7'
  generalize (2 : ℝ) ^ sh = Q at *
  generalize (2 : ℝ) ^ B = P at *
  have e1 : ((m : ℝ) / P) ^ 2 * (1 - (((k : ℝ) + 1) / Q) ^ 2) ^ 3 =
      m ^ 2 * (Q ^ 2 - ((k : ℝ) + 1) ^ 2) ^ 3 / (P ^ 2 * Q ^ 6) := by field_simp
  rw [e1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((k : ℝ) + 1) ^ 2 * (P ^ 2 * Q ^ 6) =
        ((k : ℝ) + 1) ^ 2 * (Q ^ 2) ^ 2 * P ^ 2 * Q ^ 2 := by ring
    _ ≤ m ^ 2 * (Q ^ 2 - ((k : ℝ) + 1) ^ 2) ^ 3 * Q ^ 2 := by gcongr

/-- Check of an entry for `√`; `m / 2 ^ B` has to bound the second derivative on the cell. -/
def checkSqrt (B sh : ℕ) (m : ℤ) (k : ℕ) (e : Entry) : Bool :=
  let R := sqrt B (nodeD B sh k)
  0 < k && 0 ≤ m && 8 ^ sh * 4 ^ B ≤ 16 * m ^ 2 * (k : ℤ) ^ 3 && 0 < (smul 2 R).lo &&
    checkEntry sh R ((ofInt B 1).div B (smul 2 R)) m e

theorem checkSqrt_sound (hsh : sh ≤ B) {m : ℤ} {k : ℕ} {e : Entry}
    (hc : checkSqrt B sh m k e = true) : ValidEntry Real.sqrt B sh k e := by
  simp only [checkSqrt, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have p := pow_pos' B
  have hk : (0 : ℝ) < k := by exact_mod_cast h1
  have kn : (0 : ℝ) < k / 2 ^ sh := by positivity
  have hR := sqrt_sound (nodeD_sound hsh k) kn.le
  have one' := ofInt_sound (B := B) 1
  rw [Int.cast_one] at one'
  refine checkEntry_sound h5 hR (div_sound one' (smul_sound 2 hR) h4) ?_
  intro x hx1 _
  have m1 : (0 : ℝ) ≤ m := by exact_mod_cast h2
  rw [Int.cast_ofNat]
  refine sqrt_taylor_one kn (div_nonneg m1 p.le) ?_ le_rfl hx1
  have h3' : (8 : ℝ) ^ sh * 4 ^ B ≤ 16 * m ^ 2 * k ^ 3 := by exact_mod_cast h3
  have f1 : (8 : ℝ) ^ sh = (2 ^ sh) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have f2 : (4 : ℝ) ^ B = (2 ^ B) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [f1, f2] at h3'
  have e1 : 16 * ((m : ℝ) / 2 ^ B) ^ 2 * (k / 2 ^ sh) ^ 3 =
      16 * m ^ 2 * k ^ 3 / ((2 ^ sh) ^ 3 * (2 ^ B) ^ 2) := by field_simp
  rw [e1, le_div_iff₀ (by positivity), one_mul]
  exact h3'

end Tables

/-! ### The kernel -/

section Kernel

variable {B : ℕ} {U V W : DIv} {u v w : ℝ}

/-- Linear interpolation between two integer nodes: one integer product, no rounding. -/
def linD (B : ℕ) (p q : ℤ) (W : DIv) : DIv := (ofInt B p).add (smul (q - p) W)

lemma linD_sound {T : ℕ → ℤ} {k : ℕ} (hk : k < 8) (hW : W.Mem B w) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    (linD B (T k) (T (k + 1)) W).Mem B (lin T (k + w)) := by
  have h := add_sound (ofInt_sound (T k)) (smul_sound (T (k + 1) - T k) hW)
  have e : (1 - w) * (T k : ℝ) + w * T (k + 1) = T k + ((T (k + 1) - T k : ℤ) : ℝ) * w := by
    push_cast; ring
  rw [lin_cell T hk h0 h1, e]
  exact h

/-- `1 - x`. -/
def compl (B : ℕ) (I : DIv) : DIv := (ofInt B 1).sub I

lemma compl_sound (h : U.Mem B u) : (compl B U).Mem B (1 - u) := by
  have := sub_sound (ofInt_sound (B := B) 1) h
  rwa [Int.cast_one] at this

/-- The bridge covariance as `min (p (1 - q)) (q (1 - p))`. -/
def brD (B : ℕ) (P Q : DIv) : DIv :=
  (mul B P (compl B Q)).min (mul B Q (compl B P))

lemma brD_sound (hu : U.Mem B u) (hv : V.Mem B v) : (brD B U V).Mem B (br u v) := by
  have h := min_sound (mul_sound hu (compl_sound hv)) (mul_sound hv (compl_sound hu))
  have e : br u v = Min.min (u * (1 - v)) (v * (1 - u)) := by
    rw [br, ← min_sub_sub_right]
    congr 1 <;> ring
  rw [e]
  exact h

/-- Bilinear interpolation. -/
def bilin (B : ℕ) (U V X₀₀ X₀₁ X₁₀ X₁₁ : DIv) : DIv :=
  (mul B (compl B U) ((mul B (compl B V) X₀₀).add (mul B V X₀₁))).add
    (mul B U ((mul B (compl B V) X₁₀).add (mul B V X₁₁)))

/-- The kernel on the cell `(i, j, k)` with local coordinates in `U`, `V`, `W`, times
`6000 / π`. -/
def evalCell (B i j k : ℕ) (U V W : DIv) : DIv :=
  let V' := fun a b => linD B (tabV a b k) (tabV a b (k + 1)) W
  let U' := if i ≤ 1 then U else compl B U
  let S' := if j ≤ 1 then V else compl B V
  let same : Bool := (i ≤ 1) = (j ≤ 1)
  let k' := if same then k else 7 - k
  let W' := if same then W else compl B W
  let C := linD B (tabC (lay i) (lay j) k') (tabC (lay i) (lay j) (k' + 1)) W'
  let R := linD B (tabR (lay i) (lay j) k') (tabR (lay i) (lay j) (k' + 1)) W'
  let E := ((mul B (brD B U' S') C).add (mul B (brD B U' (compl B S')) R)).divNat 4
  (bilin B U V (V' i j) (V' i (j + 1)) (V' (i + 1) j) (V' (i + 1) (j + 1))).add
    (if same then E else E.neg)

theorem evalCell_sound {i j k : ℕ} (hi : i < 4) (hj : j < 4) (hk : k < 8) (hU : U.Mem B u)
    (hV : V.Mem B v) (hW : W.Mem B w) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (evalCell B i j k U V W).Mem B (6000 / Real.pi * cellK (i + u) (j + v) (k + w)) := by
  have hpi := Real.pi_ne_zero
  have e0 (t : ℝ) : 6000 / Real.pi * (Real.pi / 6000 * t) = t := by field_simp
  rw [cellK_cell hi hj hu0 hu1 hv0 hv1, e0]
  have fold {i : ℕ} {U : DIv} {u : ℝ} (h : U.Mem B u) :
      (if i ≤ 1 then U else compl B U).Mem B (foldU i u) := by
    unfold foldU
    split_ifs
    exacts [h, compl_sound h]
  have hU' := fold (i := i) hU
  have hS' := fold (i := j) hV
  have lv (a b : ℕ) := linD_sound (T := tabV a b) hk hW hw0 hw1
  have hbi := add_sound
    (mul_sound (compl_sound hU) (add_sound (mul_sound (compl_sound hV) (lv i j))
      (mul_sound hV (lv i (j + 1)))))
    (mul_sound hU (add_sound (mul_sound (compl_sound hV) (lv (i + 1) j))
      (mul_sound hV (lv (i + 1) (j + 1)))))
  unfold evalCell
  refine add_sound hbi ?_
  have bridge {T T' : ℕ → ℤ} {k' : ℕ} {W' : DIv} {w' : ℝ} (hk' : k' < 8) (hW' : W'.Mem B w')
      (h0 : 0 ≤ w') (h1 : w' ≤ 1) :
      (((mul B (brD B (if i ≤ 1 then U else compl B U) (if j ≤ 1 then V else compl B V))
        (linD B (T k') (T (k' + 1)) W')).add
          (mul B (brD B (if i ≤ 1 then U else compl B U) (compl B (if j ≤ 1 then V else compl B V)))
            (linD B (T' k') (T' (k' + 1)) W'))).divNat 4).Mem B
        ((br (foldU i u) (foldU j v) * lin T (k' + w') +
          br (foldU i u) (1 - foldU j v) * lin T' (k' + w')) / (4 : ℕ)) :=
    divNat_sound (by norm_num)
      (add_sound (mul_sound (brD_sound hU' hS') (linD_sound hk' hW' h0 h1))
        (mul_sound (brD_sound hU' (compl_sound hS')) (linD_sound hk' hW' h0 h1)))
  by_cases hs : (i ≤ 1 ↔ j ≤ 1)
  · have hs' : decide ((i ≤ 1) = (j ≤ 1)) = true := decide_eq_true (propext hs)
    have hsg : sgnL i * sgnL j = 1 := by
      unfold sgnL
      by_cases h : i ≤ 1
      · simp [h, hs.1 h]
      · simp [h, mt hs.2 h]
    have b := bridge (T := tabC (lay i) (lay j)) (T' := tabR (lay i) (lay j)) hk hW hw0 hw1
    have ht : turn i j ((k : ℝ) + w) = k + w := by rw [turn, ite_eq_left hs]
    rw [ht, hsg]
    simp only [hs', ite_true]
    refine (congrArg _ ?_).mp b
    push_cast; ring
  · have hs' : decide ((i ≤ 1) = (j ≤ 1)) = false :=
      decide_eq_false fun h => hs (iff_of_eq h)
    have hsg : sgnL i * sgnL j = -1 := by
      unfold sgnL
      by_cases h : i ≤ 1
      · have h' : ¬j ≤ 1 := fun h' => hs ⟨fun _ => h', fun _ => h⟩
        simp [h, h']
      · have h' : j ≤ 1 := by
          by_contra h'
          exact hs ⟨fun a => absurd a h, fun a => absurd a h'⟩
        simp [h, h']
    have ht : turn i j ((k : ℝ) + w) = ((7 - k : ℕ) : ℝ) + (1 - w) := by
      rw [turn, ite_eq_right hs, Nat.cast_sub (by omega)]; push_cast; ring
    have b := neg_sound (bridge (T := tabC (lay i) (lay j)) (T' := tabR (lay i) (lay j))
      (by omega : 7 - k < 8) (compl_sound hW) (by linarith) (by linarith))
    rw [ht, hsg]
    simp only [hs', Bool.false_eq_true, ite_false]
    refine (congrArg _ ?_).mp b
    push_cast; ring

/-- The local coordinate of an interval in cell `i`, cut to `[0, 1]`. -/
def localD (B : ℕ) (I : DIv) (i : ℕ) : DIv := (I.sub (ofInt B i)).inter ⟨0, one B⟩

lemma localD_sound {I : DIv} {i : ℕ} (h : I.Mem B (i + u)) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (localD B I i).Mem B u := by
  have h2 := sub_sound h (ofInt_sound (B := B) i)
  rw [Int.cast_natCast, add_sub_cancel_left] at h2
  refine inter_sound h2 ⟨?_, ?_⟩
  · rw [Int.cast_zero]; exact mul_nonneg h0 (pow_pos' B).le
  · rw [cast_one]; exact mul_le_of_le_one_left (pow_pos' B).le h1

/-- **Integer kernel evaluator**: an enclosure of `6000 / π` times the kernel, from enclosures of
the two sides and of the angle in cell units.  All cells which meet the box are visited. -/
def evalKernelDIv (B : ℕ) (I J D : DIv) : DIv :=
  overCells 3 (one B) I fun i => overCells 3 (one B) J fun j => overCells 7 (one B) D fun k =>
    evalCell B i j k (localD B I i) (localD B J j) (localD B D k)

private lemma cell_split {n : ℕ} {x : ℝ} {m : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ (n : ℝ) + 1)
    (hm : m = Min.min n ⌊x * 2 ^ B / (one B : ℤ)⌋₊) :
    m < n + 1 ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ x = m + u := by
  rw [cast_one, mul_div_cancel_right₀ _ (pow_pos' B).ne'] at hm
  refine ⟨by omega, x - m, ?_, ?_, by ring⟩
  · have h2 : (m : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hm ▸ min_le_right _ _
    linarith [Nat.floor_le h0]
  · rcases le_total n ⌊x⌋₊ with h | h
    · rw [hm, min_eq_left h]; linarith
    · rw [hm, min_eq_right h]; linarith [Nat.lt_floor_add_one x]

/-- **Soundness of the kernel evaluator** in cell units. -/
theorem evalKernelDIv_sound {I J D : DIv} {a b d : ℝ} (hI : I.Mem B a) (hJ : J.Mem B b)
    (hD : D.Mem B d) (ha0 : 0 ≤ a) (ha1 : a ≤ 4) (hb0 : 0 ≤ b) (hb1 : b ≤ 4) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 8) : (evalKernelDIv B I J D).Mem B (6000 / Real.pi * cellK a b d) := by
  have p := (pow_pos' B).le
  refine overCells_sound (one_pos B) (mul_nonneg ha0 p) hI.1 hI.2 fun i _ _ hi => ?_
  refine overCells_sound (one_pos B) (mul_nonneg hb0 p) hJ.1 hJ.2 fun j _ _ hj => ?_
  refine overCells_sound (one_pos B) (mul_nonneg hd0 p) hD.1 hD.2 fun k _ _ hk => ?_
  obtain ⟨i4, u, u0, u1, rfl⟩ := cell_split ha0 (by push_cast; linarith) hi
  obtain ⟨j4, v, v0, v1, rfl⟩ := cell_split hb0 (by push_cast; linarith) hj
  obtain ⟨k8, w, w0, w1, rfl⟩ := cell_split hd0 (by push_cast; linarith) hk
  exact evalCell_sound i4 j4 k8 (localD_sound hI u0 u1) (localD_sound hJ v0 v1)
    (localD_sound hD w0 w1) u0 u1 v0 v1 w0 w1

/-- **Soundness against `FejesToth.kernel`**, in units of `π / 6000`. -/
theorem evalKernelDIv_kernel {I J D : DIv} {x y z : E3} (hI : I.Mem B (side x y))
    (hJ : J.Mem B (side x z)) (hD : D.Mem B (dihedral x y z / (Real.pi / 8))) :
    (evalKernelDIv B I J D).Mem B (6000 / Real.pi * kernel x y z) :=
  evalKernelDIv_sound hI hJ hD (side_nonneg _ _) (side_le _ _) (side_nonneg _ _) (side_le _ _)
    (dihedral_mem _ _ _).1 (dihedral_mem _ _ _).2

/-- Enclosure of the kernel itself. -/
def evalKernelPi (B : ℕ) (I J D : DIv) : DIv :=
  (mul B (piD B) (evalKernelDIv B I J D)).divNat 6000

theorem evalKernelPi_kernel {I J D : DIv} {x y z : E3} (hI : I.Mem B (side x y))
    (hJ : J.Mem B (side x z)) (hD : D.Mem B (dihedral x y z / (Real.pi / 8))) :
    (evalKernelPi B I J D).Mem B (kernel x y z) := by
  have h := divNat_sound (k := 6000) (by norm_num) (mul_sound piD_sound
    (evalKernelDIv_kernel hI hJ hD))
  have hpi := Real.pi_ne_zero
  have e : kernel x y z =
      Real.pi * (6000 / Real.pi * kernel x y z) / ((6000 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [e]
  exact h

end Kernel

end DIv

end FejesToth
