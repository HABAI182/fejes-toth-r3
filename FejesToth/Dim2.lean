module

public import FejesToth.Reduction
public import FejesToth.Rounding
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Isometry

/-!
# The planar case

`π / 4 - θ` is, up to the factor `π / 4`, the interpolation of the character `1, -1` of `ZMod 2`,
hence an average of rank-one kernels.  This gives `∬ θ dμ dμ ≤ π / 4` on the unit circle.
-/

@[expose] public section

open MeasureTheory Finset

namespace FejesToth

/-- The nontrivial character of `ZMod 2`. -/
def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma chi_sub : ∀ a b : ZMod 2, chi (a - b) = chi a * chi b := by decide

lemma chi_neg : ∀ a : ZMod 2, chi (-a) = chi a := by decide

/-- The character as a real function. -/
noncomputable def chiR (z : ZMod 2) : ℝ := chi z

/-- Quarter-turn coordinate of a point of the plane. -/
noncomputable def quarter (p : ℂ) : ℝ := p.arg / (Real.pi / 2)

lemma linZ_chi {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : linZ chiR u = 1 - 2 * min u (2 - u) := by
  rcases le_total u 1 with h | h
  · have := linZ_int_add chiR 0 h0 h
    simp only [Int.cast_zero, zero_add] at this
    rw [this, min_eq_left (by linarith)]
    simp [chiR, chi]; ring
  · have := linZ_int_add chiR 1 (w := u - 1) (by linarith) (by linarith)
    have e : (1 + 1 : ZMod 2) = 0 := by decide
    simp only [Int.cast_one, add_sub_cancel, e] at this
    rw [this, min_eq_right (by linarith)]
    simp [chiR, chi]; ring

/-- The line angle is the folded angle between vectors. -/
lemma lineAngle_eq_min {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} {p q : ℂ} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (h : (inner ℝ y z : ℝ) = inner ℝ p q) :
    lineAngle y z = min (InnerProductGeometry.angle p q)
      (Real.pi - InnerProductGeometry.angle p q) := by
  have e : InnerProductGeometry.angle p q = Real.arccos (inner ℝ p q) := by
    simp [InnerProductGeometry.angle, hp, hq]
  rw [lineAngle, h, e, ← Real.arccos_neg]
  set c := (inner ℝ p q : ℝ)
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, min_eq_left]
    exact Real.antitone_arccos (by linarith)
  · rw [abs_of_nonpos hc, min_eq_right]
    exact Real.antitone_arccos (by linarith)

/-- **Planar feature formula**, the exact form of `π/4 - θ(t) = ∑ (2 / (π k²)) cos (2 k t)`. -/
theorem planar_formula {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} {p q : ℂ} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (h : (inner ℝ y z : ℝ) = inner ℝ p q) :
    Real.pi / 4 - lineAngle y z = Real.pi / 4 * ∫ t in (0 : ℝ)..1,
      chiR (⌊quarter p + t⌋ : ℤ) * chiR (⌊quarter q + t⌋ : ℤ) := by
  have hpi := Real.pi_pos
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)
  have h1 : ∫ t in (0 : ℝ)..1, chiR (⌊quarter p + t⌋ : ℤ) * chiR (⌊quarter q + t⌋ : ℤ) =
      linZ chiR (quarter p - quarter q) := by
    rw [← integral_rounded]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [rounded, chiR, chi_sub]
    push_cast; ring
  set α := InnerProductGeometry.angle p q with hα
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
  have hαpi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have h2 : linZ chiR (quarter p - quarter q) = linZ chiR (α / (Real.pi / 2)) := by
    have hk := Complex.arg_div_coe_angle hp0 hq0
    rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hk
    obtain ⟨k, hk⟩ := hk
    have hk' : p.arg - q.arg = (p / q).arg - 2 * Real.pi * k := by linarith
    have hper := linZ_add_period chiR ((p / q).arg / (Real.pi / 2)) (-2 * k)
    have e : quarter p - quarter q =
        (p / q).arg / (Real.pi / 2) + ((-2 * k : ℤ) : ℝ) * ((2 : ℕ) : ℝ) := by
      rw [quarter, quarter, ← sub_div, hk']; push_cast; field_simp; ring
    rw [e, hper, hα, Complex.angle_eq_abs_arg hp0 hq0]
    rcases abs_choice (p / q).arg with h | h <;> rw [h]
    rw [neg_div, linZ_neg fun z => by rw [chiR, chi_neg, chiR]]
  have hu : α / (Real.pi / 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [h1, h2, linZ_chi (by positivity) hu, lineAngle_eq_min hp hq h, ← hα]
  have e2 : (2 : ℝ) - α / (Real.pi / 2) = (Real.pi - α) / (Real.pi / 2) := by field_simp
  rw [e2, min_div_div_right (by positivity)]
  field_simp
  ring

lemma intervalIntegrable_chi (φ ψ a b : ℝ) : IntervalIntegrable
    (fun t => chiR (⌊φ + t⌋ : ℤ) * chiR (⌊ψ + t⌋ : ℤ)) volume a b := by
  convert intervalIntegrable_rounded chiR φ ψ a b using 1
  ext t
  simp only [rounded, chiR, chi_sub]
  push_cast; ring

/-- `π / 4 - θ` is positive semidefinite on any set of unit vectors lying in a plane. -/
theorem planar_psd {X : Type*} {d : ℕ} (y : X → EuclideanSpace ℝ (Fin d)) (p : X → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (h : ∀ i j, (inner ℝ (y i) (y j) : ℝ) = inner ℝ (p i) (p j)) :
    IsPSDKernel fun i j => Real.pi / 4 - lineAngle (y i) (y j) := by
  have hr := (IsPSDKernel.intervalIntegral
    (fun t => IsPSDKernel.rankOne fun i => chiR (⌊quarter (p i) + t⌋ : ℤ))
    fun i j => intervalIntegrable_chi (quarter (p i)) (quarter (p j)) 0 1).const_mul
      (a := Real.pi / 4) (by positivity)
  exact hr.congr fun i j => planar_formula (hp i) (hp j) (h i j)

/-- Mean angle bound from positivity of `c - θ`. -/
theorem integral_le_of_psd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {θ : X → X → ℝ} {c : ℝ} (hθ : Measurable (Function.uncurry θ))
    {C : ℝ} (hC : ∀ x y, |θ x y| ≤ C) (h : IsPSDKernel fun x y => c - θ x y) :
    ∫ x, ∫ y, θ x y ∂μ ∂μ ≤ c := by
  have hm : Measurable (Function.uncurry fun x y => c - θ x y) := by
    have := hθ.const_sub c
    exact this
  have hb : ∀ x y, |c - θ x y| ≤ |c| + C := fun x y =>
    (abs_sub _ _).trans (by linarith [hC x y])
  have h1 := integral_nonneg_of_psd μ hm hb h
  have hi (x : X) : Integrable (θ x) μ :=
    integrable_of_bdd (hθ.comp measurable_prodMk_left) (hC x)
  have hi2 : Integrable (fun x => ∫ y, θ x y ∂μ) μ :=
    (integrable_of_bdd (ν := μ.prod μ) hθ fun p => hC _ _).integral_prod_left
  have e : ∫ x, ∫ y, (c - θ x y) ∂μ ∂μ = c - ∫ x, ∫ y, θ x y ∂μ ∂μ := by
    have : ∀ x, ∫ y, (c - θ x y) ∂μ = c - ∫ y, θ x y ∂μ := fun x => by
      rw [integral_sub (integrable_const _) (hi x)]; simp
    simp only [this]
    rw [integral_sub (integrable_const _) hi2]; simp
  linarith

/-- **The planar integral bound.** -/
theorem integral_bound_dim2 : TargetIntegralDim2 := by
  intro μ _
  refine integral_le_of_psd (θ := fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    lineAngle (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))) μ
    measurable_lineAngle_sphere (fun x y => abs_lineAngle_le _ _) ?_
  refine planar_psd (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    (y : EuclideanSpace ℝ (Fin 2)))
    (fun y => ⟨(y : EuclideanSpace ℝ (Fin 2)) 0, (y : EuclideanSpace ℝ (Fin 2)) 1⟩) ?_ ?_
  · intro y
    have h : ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    refine Eq.trans ?_ h
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp
  · intro y z
    simp [PiLp.inner_apply, Complex.inner, Fin.sum_univ_two]

/-- The planar discrete bound for any number of lines. -/
theorem discrete_bound_dim2 (M : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i, ‖x i‖ = 1) :
    ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) ≤ Real.pi / 4 * (M : ℝ) ^ 2 :=
  discrete_of_integral integral_bound_dim2 M x hx

/-- The planar bound is attained by two orthogonal lines. -/
theorem equality_dim2 : ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖x i‖ = 1) ∧
    ∑ i, ∑ j, lineAngle (x i) (x j) = Real.pi / 4 * ((2 : ℕ) : ℝ) ^ 2 := by
  refine ⟨fun i => EuclideanSpace.single i 1, fun i => by simp, ?_⟩
  simp [Fin.sum_univ_two, lineAngle, EuclideanSpace.inner_single_left]
  ring

end FejesToth
