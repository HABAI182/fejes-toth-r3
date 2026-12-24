module

public import FejesToth.NoGoDim4.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Bounds for Legendre polynomials

* `abs_lgP_le_one`: `|lgP m t| ≤ 1` on `[-1, 1]`;
* `abs_lgP_le_laplace`: `|lgP m t| ≤ √(π / (2 m)) / √(1 - t ^ 2)`, from Laplace's integral and
  Jordan's inequality `sin φ ≥ 2 φ / π`;
* `recurrence_stable`: perturbations of Bonnet's recurrence grow at most linearly.
-/

@[expose] public section

open MeasureTheory intervalIntegral Real

namespace FejesToth.NoGo

lemma laplace_norm {t : ℝ} (ht : t ^ 2 ≤ 1) (φ : ℝ) :
    ‖(t : ℂ) + (Complex.I * (√(1 - t ^ 2) : ℝ)) * (cos φ : ℂ) +
      (Complex.I * (0 : ℝ)) * (sin φ : ℂ)‖ = √(1 - (1 - t ^ 2) * sin φ ^ 2) := by
  have e : (t : ℂ) + (Complex.I * (√(1 - t ^ 2) : ℝ)) * (cos φ : ℂ) +
      (Complex.I * (0 : ℝ)) * (sin φ : ℂ) =
        (t : ℂ) + ((√(1 - t ^ 2) * cos φ : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_zero]; ring
  rw [e, Complex.norm_add_mul_I, mul_pow, Real.sq_sqrt (by linarith)]
  congr 1
  linear_combination (1 - t ^ 2) * Real.cos_sq_add_sin_sq φ

lemma abs_lgP_le_integral (m : ℕ) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    2 * π * |lgP m t| ≤ ∫ φ in (0 : ℝ)..(2 * π), √(1 - (1 - t ^ 2) * sin φ ^ 2) ^ m := by
  have h := laplace m (t := t) (a := √(1 - t ^ 2)) (b := 0)
    (by rw [Real.sq_sqrt (by linarith)]; ring)
  have h2 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun φ : ℝ => ((t : ℂ) + (Complex.I * (√(1 - t ^ 2) : ℝ)) * (cos φ : ℂ) +
      (Complex.I * (0 : ℝ)) * (sin φ : ℂ)) ^ m) (by positivity : (0 : ℝ) ≤ 2 * π)
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h2
  simpa only [norm_pow, laplace_norm ht] using h2

lemma abs_lgP_le_one (m : ℕ) {t : ℝ} (ht : t ^ 2 ≤ 1) : |lgP m t| ≤ 1 := by
  have h := abs_lgP_le_integral m ht
  have h2 : ∫ φ in (0 : ℝ)..(2 * π), √(1 - (1 - t ^ 2) * sin φ ^ 2) ^ m ≤
      ∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun φ _ => ?_
    refine pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 ?_)
    nlinarith [sq_nonneg (sin φ), mul_nonneg (sub_nonneg.2 ht) (sq_nonneg (sin φ))]
  have h3 := h.trans h2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h3
  have : 0 < 2 * π := by positivity
  exact le_of_mul_le_mul_left (by linarith) this

/-- The elementary (citation-free) Legendre bound. -/
theorem abs_lgP_le_laplace {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ^ 2 < 1) :
    |lgP m t| ≤ √(π / (2 * m)) / √(1 - t ^ 2) := by
  set a2 := 1 - t ^ 2 with ha2
  have ha : 0 < a2 := by rw [ha2]; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set g : ℝ → ℝ := fun φ => exp (-(m * a2 / 2) * sin φ ^ 2) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hper : Function.Periodic g π := fun φ => by simp [hg]
  have h1 := abs_lgP_le_integral m ht.le
  have h2 : ∫ φ in (0 : ℝ)..(2 * π), √(1 - (1 - t ^ 2) * sin φ ^ 2) ^ m ≤
      ∫ φ in (0 : ℝ)..(2 * π), g φ := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hgc.intervalIntegrable _ _) fun φ _ => ?_
    have h3 : √(1 - (1 - t ^ 2) * sin φ ^ 2) ≤ exp (-(a2 / 2) * sin φ ^ 2) := by
      refine Real.sqrt_le_iff.2 ⟨(exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul]
      have := Real.add_one_le_exp (-(a2 * sin φ ^ 2))
      have e : ((2 : ℕ) : ℝ) * (-(a2 / 2) * sin φ ^ 2) = -(a2 * sin φ ^ 2) := by push_cast; ring
      rw [e]; linarith
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 m).trans_eq ?_
    rw [← Real.exp_nat_mul]
    simp only [hg]
    congr 1; ring
  have h4 : ∫ φ in (0 : ℝ)..(2 * π), g φ = 2 * ∫ φ in (-(π / 2))..(π / 2), g φ := by
    have e1 := Function.Periodic.intervalIntegral_add_eq hper 0 (-(π / 2))
    have e2 := Function.Periodic.intervalIntegral_add_eq hper π (-(π / 2))
    rw [show -(π / 2) + π = π / 2 by ring] at e1 e2
    rw [zero_add] at e1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _), show 2 * π = π + π by ring, e1, e2]
    ring
  set b := 2 * m * a2 / π ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have h5 : ∫ φ in (-(π / 2))..(π / 2), g φ ≤ √(π / b) := by
    rw [← integral_gaussian b]
    calc ∫ φ in (-(π / 2))..(π / 2), g φ ≤ ∫ φ in (-(π / 2))..(π / 2), exp (-b * φ ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
            (hgc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun φ hφ => ?_
          have h6 := Real.mul_abs_le_abs_sin (abs_le.2 hφ)
          have h7 : (2 / π * |φ|) ^ 2 ≤ sin φ ^ 2 := by
            rw [← sq_abs (sin φ)]
            exact pow_le_pow_left₀ (by positivity) h6 2
          rw [mul_pow, sq_abs] at h7
          simp only [hg]
          refine exp_le_exp.2 ?_
          have h8 : b * φ ^ 2 = m * a2 / 2 * ((2 / π) ^ 2 * φ ^ 2) := by
            rw [hb]; field_simp
          have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ m * a2 / 2)
          linarith
      _ ≤ ∫ φ, exp (-b * φ ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
          exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb0)
            (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
  have h9 : √(π / b) = π * (√(π / (2 * m)) / √a2) := by
    rw [← Real.sqrt_div' _ ha.le, ← Real.sqrt_sq pi_pos.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq pi_pos.le]
    congr 1
    rw [hb]; field_simp
  have hπ : 0 < 2 * π := by positivity
  refine le_of_mul_le_mul_left ?_ hπ
  calc 2 * π * |lgP m t| ≤ 2 * √(π / b) := by linarith
    _ = 2 * π * (√(π / (2 * m)) / √a2) := by rw [h9]; ring

/-! ### Stability of the recurrence -/

/-- If `e` satisfies Bonnet's recurrence up to errors at most `ε`, and starts at zero up to `ε`,
then `|e m| ≤ m ε / √(1 - c ^ 2)`: the quadratic form `x ^ 2 + y ^ 2 - 2 c x y` of consecutive
terms never increases under the exact recurrence. -/
theorem recurrence_stable {c ε : ℝ} (hc : c ^ 2 < 1) (e : ℕ → ℝ) (h0 : e 0 = 0) (h1 : |e 1| ≤ ε)
    {M : ℕ} (hr : ∀ m, m + 2 ≤ M →
      |e (m + 2) - ((2 * m + 3) * c * e (m + 1) - (m + 1) * e m) / (m + 2)| ≤ ε) :
    ∀ m ≤ M, |e m| * √(1 - c ^ 2) ≤ m * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have key : ∀ m, m + 1 ≤ M →
      √(e (m + 1) ^ 2 + e m ^ 2 - 2 * c * e (m + 1) * e m) ≤ (m + 1) * ε := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
        sub_zero, zero_add, Real.sqrt_sq_eq_abs, Nat.cast_zero, one_mul]
      exact h1
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hρ := hr m hm
      set x := e (m + 1)
      set y := e m
      set z := e (m + 2)
      set δ := (y - c * x) / (m + 2) with hδ
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      set F := ((2 * m + 3) * c * x - (m + 1) * y) / (m + 2) with hF
      have hFx : F - c * x = -(m + 1) * δ := by
        rw [hF, hδ]; field_simp; ring
      have hyx : y - c * x = (m + 2) * δ := by rw [hδ]; field_simp
      set N := x ^ 2 + y ^ 2 - 2 * c * x * y with hN
      have hN0 : N = ((m + 2) * δ) ^ 2 + (1 - c ^ 2) * x ^ 2 := by rw [← hyx, hN]; ring
      have hNn : 0 ≤ N := by
        rw [hN0]; have := mul_nonneg (sub_nonneg.2 hc.le) (sq_nonneg x); positivity
      have hFN : (F - c * x) ^ 2 + (1 - c ^ 2) * x ^ 2 ≤ N := by
        rw [hN0, hFx]; nlinarith [sq_nonneg δ, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hFs : |F - c * x| ≤ √N := by
        refine Real.abs_le_sqrt ?_
        have := mul_nonneg (sub_nonneg.2 hc.le) (sq_nonneg x)
        linarith
      have hz : z ^ 2 + x ^ 2 - 2 * c * z * x ≤ (√N + ε) ^ 2 := by
        have e1 : z ^ 2 + x ^ 2 - 2 * c * z * x = ((F - c * x) ^ 2 + (1 - c ^ 2) * x ^ 2) +
            2 * (z - F) * (F - c * x) + (z - F) ^ 2 := by ring
        have e2 : (z - F) * (F - c * x) ≤ ε * √N := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hρ hFs (abs_nonneg _) hε
        have e3 : (z - F) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
        have e4 := Real.sq_sqrt hNn
        nlinarith
      calc √(z ^ 2 + x ^ 2 - 2 * c * z * x) ≤ √N + ε :=
            Real.sqrt_le_iff.2 ⟨by positivity, hz⟩
        _ ≤ (m + 1) * ε + ε := by linarith
        _ = ((m + 1 : ℕ) + 1) * ε := by push_cast; ring
  intro m hm
  rcases m with _ | m
  · simp [h0]
  · refine le_trans ?_ ((key m hm).trans_eq (by push_cast; ring))
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (e m - c * e (m + 1))]

end FejesToth.NoGo
