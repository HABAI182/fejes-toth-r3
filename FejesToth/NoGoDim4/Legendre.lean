module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Legendre polynomials through Laplace's integral

`lgP m` is defined by Bonnet's recurrence.  Everything else follows from one computation,
`circ_avg`: the average of `(p + A cos φ + B sin φ) ^ m` over the circle depends only on `p` and
`A ^ 2 + B ^ 2`, and satisfies a three-term recurrence.

* `lgP_product`: the product formula (circle averages of `lgP m` are multiples of `lgP m`);
* `abs_lgP_le_laplace`: `|lgP m t| ≤ √(π / (2 m)) / √(1 - t ^ 2)`, with no citation needed;
* `recurrence_stable`: Bonnet's recurrence does not amplify errors.
-/

@[expose] public section

open MeasureTheory intervalIntegral Real

namespace FejesToth.NoGo

/-- Homogeneous Legendre functions: circle averages of `(p + A cos φ + B sin φ) ^ m`, with
`D = A ^ 2 + B ^ 2`. -/
noncomputable def lgH (p D : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => p
  | m + 2 => ((2 * m + 3) * p * lgH p D (m + 1) - (m + 1) * (p ^ 2 - D) * lgH p D m) / (m + 2)

/-- The Legendre polynomials, by Bonnet's recurrence. -/
noncomputable def lgP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | m + 2, t => ((2 * m + 3) * t * lgP (m + 1) t - (m + 1) * lgP m t) / (m + 2)

@[simp] lemma lgP_zero (t : ℝ) : lgP 0 t = 1 := rfl
@[simp] lemma lgP_one (t : ℝ) : lgP 1 t = t := rfl

lemma lgP_rec (m : ℕ) (t : ℝ) :
    lgP (m + 2) t = ((2 * m + 3) * t * lgP (m + 1) t - (m + 1) * lgP m t) / (m + 2) := rfl

lemma ofReal_lgP (t : ℝ) : ∀ m, ((lgP m t : ℝ) : ℂ) = lgH t (t ^ 2 - 1) m
  | 0 => by simp [lgH]
  | 1 => by simp [lgH]
  | m + 2 => by
    rw [lgP_rec, lgH, ← ofReal_lgP t (m + 1), ← ofReal_lgP t m]
    push_cast
    ring

lemma lgH_mul (c p D : ℂ) : ∀ m, lgH (c * p) (c ^ 2 * D) m = c ^ m * lgH p D m
  | 0 => by simp [lgH]
  | 1 => by simp [lgH]
  | m + 2 => by
    rw [lgH, lgH, lgH_mul c p D (m + 1), lgH_mul c p D m]
    ring

@[fun_prop] lemma continuous_lgP : ∀ m, Continuous (lgP m)
  | 0 => by simpa only [funext lgP_zero] using continuous_const
  | 1 => by simpa only [funext lgP_one] using continuous_id'
  | m + 2 => by
    have h1 := continuous_lgP (m + 1)
    have h0 := continuous_lgP m
    simp only [funext (lgP_rec m)]
    fun_prop

lemma lgP_at_one : ∀ m, lgP m 1 = 1
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [lgP_rec, lgP_at_one (m + 1), lgP_at_one m]
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

lemma lgP_neg (t : ℝ) : ∀ m, lgP m (-t) = (-1) ^ m * lgP m t
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [lgP_rec, lgP_rec, lgP_neg t (m + 1), lgP_neg t m]
    ring

lemma lgP_at_neg_one (m : ℕ) : lgP m (-1) = (-1) ^ m := by rw [lgP_neg, lgP_at_one, mul_one]

lemma hasDerivAt_lgP_one : ∀ m : ℕ, HasDerivAt (lgP m) ((m : ℝ) * (m + 1) / 2) 1
  | 0 => by simpa [funext lgP_zero] using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  | 1 => by
    have e : lgP 1 = fun t => t := funext lgP_one
    rw [e]
    exact (hasDerivAt_id' (1 : ℝ)).congr_deriv (by norm_num)
  | m + 2 => by
    have h1 := hasDerivAt_lgP_one (m + 1)
    have h0 := hasDerivAt_lgP_one m
    have h := ((((hasDerivAt_id' (1 : ℝ)).const_mul ((2 : ℝ) * m + 3)).mul h1).sub
      (h0.const_mul ((m : ℝ) + 1))).div_const ((m : ℝ) + 2)
    refine HasDerivAt.congr_deriv (f := lgP (m + 2)) h ?_
    simp only [lgP_at_one]
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ### Circle averages -/

lemma hasDerivAt_trig (p A B : ℂ) (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => p + A * (cos φ : ℂ) + B * (sin φ : ℂ))
      (-A * (sin φ : ℂ) + B * (cos φ : ℂ)) φ := by
  have h1 := (Real.hasDerivAt_cos φ).ofReal_comp.const_mul A
  have h2 := (Real.hasDerivAt_sin φ).ofReal_comp.const_mul B
  have := (h1.const_add p).add h2
  convert this using 1
  push_cast
  ring

lemma hasDerivAt_trig' (A B : ℂ) (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => -A * (sin φ : ℂ) + B * (cos φ : ℂ))
      (-A * (cos φ : ℂ) - B * (sin φ : ℂ)) φ := by
  have h1 := (Real.hasDerivAt_sin φ).ofReal_comp.const_mul (-A)
  have h2 := (Real.hasDerivAt_cos φ).ofReal_comp.const_mul B
  have := h1.add h2
  convert this using 1
  push_cast
  ring

/-- Circle averages of powers of an affine function. -/
theorem circ_avg (p A B : ℂ) : ∀ m : ℕ,
    ∫ φ in (0 : ℝ)..(2 * π), (p + A * (cos φ : ℂ) + B * (sin φ : ℂ)) ^ m =
      2 * π * lgH p (A ^ 2 + B ^ 2) m
  | 0 => by simp [lgH]
  | 1 => by
    have hc : ∫ φ in (0 : ℝ)..(2 * π), A * (cos φ : ℂ) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; simp
    have hs : ∫ φ in (0 : ℝ)..(2 * π), B * (sin φ : ℂ) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; simp
    simp only [pow_one, lgH]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hc, hs]
    simp
  | m + 2 => by
    set q : ℝ → ℂ := fun φ => p + A * (cos φ : ℂ) + B * (sin φ : ℂ) with hq
    set r : ℝ → ℂ := fun φ => -A * (sin φ : ℂ) + B * (cos φ : ℂ) with hr
    have hqc : Continuous q := by rw [hq]; fun_prop
    set D := A ^ 2 + B ^ 2 with hD
    have hder (φ : ℝ) : HasDerivAt (fun φ => r φ * q φ ^ (m + 1))
        ((2 * m + 3) * p * q φ ^ (m + 1) - (m + 1) * (p ^ 2 - D) * q φ ^ m -
          (m + 2) * q φ ^ (m + 2)) φ := by
      have h := (hasDerivAt_trig' A B φ).mul ((hasDerivAt_trig p A B φ).pow (m + 1))
      refine HasDerivAt.congr_deriv (f := fun φ => r φ * q φ ^ (m + 1)) h ?_
      have hcs : (cos φ : ℂ) ^ 2 + (sin φ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq φ
      simp only [hq, hD, Nat.add_sub_cancel, Pi.pow_apply, Nat.cast_add, Nat.cast_one]
      set Q := p + A * (cos φ : ℂ) + B * (sin φ : ℂ) with hQ
      have e1 : -A * (cos φ : ℂ) - B * (sin φ : ℂ) = p - Q := by rw [hQ]; ring
      have e2 : (-A * (sin φ : ℂ) + B * (cos φ : ℂ)) * (-A * (sin φ : ℂ) + B * (cos φ : ℂ)) =
          A ^ 2 + B ^ 2 - (Q - p) ^ 2 := by
        rw [hQ]; linear_combination (A ^ 2 + B ^ 2) * hcs
      rw [e1]
      linear_combination ((m + 1 : ℂ) * Q ^ m) * e2
    have h0 := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π) (fun φ _ => hder φ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hper : r (2 * π) * q (2 * π) ^ (m + 1) - r 0 * q 0 ^ (m + 1) = 0 := by
      simp [hq, hr]
    rw [hper, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      circ_avg p A B (m + 1), circ_avg p A B m] at h0
    have hm : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (m : ℝ) + 2 ≠ 0)
    rw [lgH, ← mul_right_inj' hm]
    field_simp
    simp only [← hD, hq] at h0
    linear_combination -h0

/-- Laplace's first integral. -/
lemma laplace (m : ℕ) {t a b : ℝ} (h : a ^ 2 + b ^ 2 = 1 - t ^ 2) :
    ∫ φ in (0 : ℝ)..(2 * π), ((t : ℂ) + (Complex.I * a) * (cos φ : ℂ) +
      (Complex.I * b) * (sin φ : ℂ)) ^ m = ((2 * π * lgP m t : ℝ) : ℂ) := by
  rw [circ_avg]
  push_cast
  rw [ofReal_lgP]
  congr 2
  have : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast h
  linear_combination (a ^ 2 + b ^ 2 : ℂ) * Complex.I_sq - this

/-- Fubini for continuous functions on a rectangle. -/
lemma interval_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F)) (a b : ℝ) :
    ∫ x in a..b, ∫ y in a..b, F x y = ∫ y in a..b, ∫ x in a..b, F x y := by
  have h : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [MeasureTheory.integral_smul]
  rw [integral_integral_swap h]

/-- **Product formula.**  Averaging `lgP m` over a circle multiplies it by a constant. -/
theorem lgP_product (m : ℕ) {s t A B : ℝ} (hs : s ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1)
    (hAB : A ^ 2 + B ^ 2 = (1 - s ^ 2) * (1 - t ^ 2)) :
    ∫ φ in (0 : ℝ)..(2 * π), lgP m (s * t + A * cos φ + B * sin φ) =
      2 * π * (lgP m s * lgP m t) := by
  set b := √(1 - s ^ 2) with hb
  set a := √(1 - t ^ 2) with ha
  have hb2 : b ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have ha2 : a ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨C, S, hCS, hA, hB⟩ : ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ A = a * b * C ∧ B = a * b * S := by
    by_cases h : a * b = 0
    · have : A ^ 2 + B ^ 2 = 0 := by
        rw [hAB, ← ha2, ← hb2]; linear_combination (a * b) * h
      exact ⟨1, 0, by norm_num, by nlinarith [sq_nonneg A, sq_nonneg B],
        by nlinarith [sq_nonneg A, sq_nonneg B]⟩
    · refine ⟨A / (a * b), B / (a * b), ?_, (mul_div_cancel₀ _ h).symm,
        (mul_div_cancel₀ _ h).symm⟩
      rw [div_pow, div_pow, ← add_div, hAB, ← ha2, ← hb2, div_eq_one_iff_eq (pow_ne_zero 2 h)]
      ring
  -- the null vector representation
  let F : ℝ → ℝ → ℂ := fun φ ψ =>
    (((s * t + A * cos φ + B * sin φ : ℝ) : ℂ) +
      (Complex.I * ((-b * t + s * a * (C * cos φ + S * sin φ) : ℝ) : ℂ)) * (cos ψ : ℂ) +
      (Complex.I * ((a * (-S * cos φ + C * sin φ) : ℝ) : ℂ)) * (sin ψ : ℂ)) ^ m
  have hF : Continuous (Function.uncurry F) := by
    simp only [F, Function.uncurry_def]; fun_prop
  have h1 (φ : ℝ) : ∫ ψ in (0 : ℝ)..(2 * π), F φ ψ =
      ((2 * π * lgP m (s * t + A * cos φ + B * sin φ) : ℝ) : ℂ) := by
    refine laplace m ?_
    rw [hA, hB]
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination (t ^ 2 + (a * (C * cos φ + S * sin φ)) ^ 2) * hb2 + (C ^ 2 + S ^ 2) * ha2 +
      (1 - t ^ 2) * hCS + a ^ 2 * (C ^ 2 + S ^ 2) * hcs
  have h2 (ψ : ℝ) : ∫ φ in (0 : ℝ)..(2 * π), F φ ψ =
      (2 * π * lgP m t : ℂ) * ((s : ℂ) + (Complex.I * ((-b : ℝ) : ℂ)) * (cos ψ : ℂ) +
        (Complex.I * ((0 : ℝ) : ℂ)) * (sin ψ : ℂ)) ^ m := by
    set ζ : ℂ := (s : ℂ) + (Complex.I * ((-b : ℝ) : ℂ)) * (cos ψ : ℂ) +
        (Complex.I * ((0 : ℝ) : ℂ)) * (sin ψ : ℂ) with hζ
    set X : ℂ := a * (b * C + Complex.I * cos ψ * s * C - Complex.I * sin ψ * S) with hX
    set Y : ℂ := a * (b * S + Complex.I * cos ψ * s * S + Complex.I * sin ψ * C) with hY
    have e : ∀ φ : ℝ, F φ ψ = (ζ * t + X * (cos φ : ℂ) + Y * (sin φ : ℂ)) ^ m := by
      intro φ
      simp only [F, hζ, hX, hY, hA, hB]
      push_cast
      ring
    simp only [e]
    rw [circ_avg]
    have hcs : (cos ψ : ℂ) ^ 2 + (sin ψ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq ψ
    have hCS' : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast hCS
    have ha2' : (a : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast ha2
    have hb2' : (b : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by exact_mod_cast hb2
    have hXY : X ^ 2 + Y ^ 2 = ζ ^ 2 * ((t : ℂ) ^ 2 - 1) := by
      have h3 : X ^ 2 + Y ^ 2 = a ^ 2 * (C ^ 2 + S ^ 2) *
          ((b + Complex.I * cos ψ * s) ^ 2 + (Complex.I * sin ψ) ^ 2) := by
        rw [hX, hY]; ring
      have h4 : (b + Complex.I * cos ψ * s) ^ 2 + (Complex.I * sin ψ) ^ 2 = -ζ ^ 2 := by
        rw [hζ]
        simp only [Complex.ofReal_neg, Complex.ofReal_zero]
        linear_combination ((s ^ 2 + b ^ 2) * (cos ψ : ℂ) ^ 2 + (sin ψ : ℂ) ^ 2) * Complex.I_sq +
          (1 - (cos ψ : ℂ) ^ 2) * hb2' - hcs
      rw [h3, h4, hCS', ha2']; ring
    rw [hXY, lgH_mul, ← ofReal_lgP]
    ring
  have hswap : ∫ φ in (0 : ℝ)..(2 * π), ∫ ψ in (0 : ℝ)..(2 * π), F φ ψ =
      ∫ ψ in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..(2 * π), F φ ψ :=
    interval_swap hF _ _
  simp only [h1, h2] at hswap
  rw [intervalIntegral.integral_const_mul, laplace m (by linarith : (-b) ^ 2 + 0 ^ 2 = 1 - s ^ 2),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at hswap
  have h5 : 2 * π * ∫ φ in (0 : ℝ)..(2 * π), lgP m (s * t + A * cos φ + B * sin φ) =
      2 * π * lgP m t * (2 * π * lgP m s) := by exact_mod_cast hswap
  have h6 : (2 * π) ≠ 0 := by positivity
  apply mul_left_cancel₀ h6
  rw [h5]; ring

end FejesToth.NoGo
