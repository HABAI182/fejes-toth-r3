module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fejes Tóth's 1959 angle-sum conjecture in `ℝ³`: frozen statements

A line through the origin is represented by a unit vector, and the angle between two lines is
`lineAngle x y = arccos |⟪x, y⟫| ∈ [0, π / 2]`.
-/

@[expose] public section

open MeasureTheory

namespace FejesToth

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of Euclidean three-space. -/
noncomputable abbrev S2 := Metric.sphere (0 : E3) 1

/-- The non-obtuse angle between the lines spanned by the unit vectors `x` and `y`. -/
noncomputable def lineAngle {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- Integral form: every Borel probability measure on the unit sphere of `ℝ³` has mean pairwise
line angle at most `π / 3`. -/
def TargetIntegralBound : Prop :=
  ∀ μ : Measure S2, IsProbabilityMeasure μ →
    ∫ x, ∫ y, lineAngle (x : E3) (y : E3) ∂μ ∂μ ≤ Real.pi / 3

/-- Discrete form over ordered pairs, for a number of lines divisible by three. -/
def TargetDiscrete : Prop :=
  ∀ M : ℕ, 3 ∣ M → ∀ x : Fin M → E3, (∀ i, ‖x i‖ = 1) →
    ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) ≤ Real.pi / 3 * (M : ℝ) ^ 2

/-- Discrete form over unordered pairs, for a number of lines divisible by three. -/
def TargetDiscretePairs : Prop :=
  ∀ M : ℕ, 3 ∣ M → ∀ x : Fin M → E3, (∀ i, ‖x i‖ = 1) →
    ∑ p : Fin M × Fin M with p.1 < p.2, lineAngle (x p.1) (x p.2) ≤ Real.pi * (M : ℝ) ^ 2 / 6

/-- The full target in `ℝ³`. -/
def TargetProp : Prop :=
  TargetIntegralBound ∧ TargetDiscrete ∧ TargetDiscretePairs

/-- The planar integral bound. -/
def TargetIntegralDim2 : Prop :=
  ∀ μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), IsProbabilityMeasure μ →
    ∫ x, ∫ y, lineAngle (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) ∂μ ∂μ
      ≤ Real.pi / 4

/-- The standard basis vector `e i` of `ℝ³`. -/
noncomputable def frame (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma norm_frame (i : Fin 3) : ‖frame i‖ = 1 := by simp [frame]

lemma lineAngle_frame (i j : Fin 3) :
    lineAngle (frame i) (frame j) = if i = j then 0 else Real.pi / 2 := by
  rcases eq_or_ne i j with rfl | h
  · simp [lineAngle, frame]
  · simp [lineAngle, frame, h, EuclideanSpace.inner_single_left]

/-- The standard basis vector as a point of the unit sphere. -/
noncomputable def frameS (i : Fin 3) : S2 := ⟨frame i, by simp [norm_frame]⟩

/-- The uniform probability measure on the standard orthonormal frame. -/
noncomputable def frameMeasure : Measure S2 :=
  (3⁻¹ : ENNReal) • ∑ i : Fin 3, Measure.dirac (frameS i)

instance : IsProbabilityMeasure frameMeasure := by
  constructor
  simp [frameMeasure, ENNReal.inv_mul_cancel]

lemma integral_frameMeasure (f : S2 → ℝ) :
    ∫ x, f x ∂frameMeasure = 3⁻¹ * ∑ i : Fin 3, f (frameS i) := by
  rw [frameMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp
  · intro i _
    exact integrable_dirac (by simp)

/-- The hypotheses of the targets are satisfiable, with equality in both bounds: the standard
orthonormal frame is a unit triple attaining the discrete bound, and its uniform measure is a
probability measure attaining the integral bound. -/
theorem hypotheses_nonvacuous :
    (∃ x : Fin 3 → E3, (∀ i, ‖x i‖ = 1) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, lineAngle (x i) (x j) = Real.pi / 3 * ((3 : ℕ) : ℝ) ^ 2) ∧
    ∃ μ : Measure S2, IsProbabilityMeasure μ ∧
      ∫ x, ∫ y, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3 := by
  refine ⟨⟨frame, norm_frame, ?_⟩, frameMeasure, inferInstance, ?_⟩
  · simp [lineAngle_frame, Fin.sum_univ_three]
    ring
  · simp only [integral_frameMeasure, frameS, lineAngle_frame]
    simp [Fin.sum_univ_three]
    ring

end FejesToth
