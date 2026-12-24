module

public import FejesToth.Statement
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform convergence of potentials

Weak convergence of probability measures on a compact space gives convergence of the integrals of a
continuous kernel that is uniform in the parameter.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

variable {P X ι : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

lemma tendsto_integral_cont {l : Filter ι} {μ : ι → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν)) (f : C(X, ℝ)) :
    Tendsto (fun n => ∫ y, f y ∂(μ n : Measure X)) l (𝓝 (∫ y, f y ∂(ν : Measure X))) := by
  simpa using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h)
    (BoundedContinuousFunction.mkOfCompact f)

lemma integral_sub_le (μ : ProbabilityMeasure X) (f g : C(X, ℝ)) :
    |∫ y, f y ∂(μ : Measure X) - ∫ y, g y ∂(μ : Measure X)| ≤ ‖f - g‖ := by
  have hi (f : C(X, ℝ)) : Integrable f (μ : Measure X) :=
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  rw [← integral_sub (hi f) (hi g), ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure X)) (f := fun y => f y - g y)
    (C := ‖f - g‖) (.of_forall fun y => (f - g).norm_coe_le_norm y)
  simpa using this

omit [CompactSpace P] in
/-- The integral of a continuous kernel is continuous in the parameter. -/
lemma continuous_integral_kernel (ν : ProbabilityMeasure X) (F : C(P × X, ℝ)) :
    Continuous fun p => ∫ y, F (p, y) ∂(ν : Measure X) := by
  let G : C(P, C(X, ℝ)) := F.curry
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun q => ‖G q - G p‖ := (G.continuous.sub continuous_const).norm
  have h0 : Tendsto (fun q => ‖G q - G p‖) (𝓝 p) (𝓝 0) := by simpa using hc.tendsto p
  exact squeeze_zero (fun _ => norm_nonneg _) (fun q => integral_sub_le ν (G q) (G p)) h0

/-- Uniform convergence of the integrals of a continuous kernel. -/
theorem tendsto_uniform {l : Filter ι} {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μ l (𝓝 ν)) (F : C(P × X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ p, |∫ y, F (p, y) ∂(μ n : Measure X) - ∫ y, F (p, y) ∂(ν : Measure X)| < ε := by
  let G : C(P, C(X, ℝ)) := F.curry
  have hn (p : P) : {q | ‖G q - G p‖ < ε / 3} ∈ 𝓝 p := by
    have hc : Continuous fun q => ‖G q - G p‖ := (G.continuous.sub continuous_const).norm
    exact hc.continuousAt.eventually_lt_const (by simpa using by positivity)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hn
  have h1 : ∀ᶠ n in l, ∀ p ∈ t,
      |∫ y, G p y ∂(μ n : Measure X) - ∫ y, G p y ∂(ν : Measure X)| < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro p _
    have := (tendsto_integral_cont h (G p)).sub_const (∫ y, G p y ∂(ν : Measure X)) |>.abs
    rw [sub_self, abs_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [h1] with n hn' q
  have hq : q ∈ ⋃ p ∈ t, {q | ‖G q - G p‖ < ε / 3} := by rw [ht]; trivial
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
  have h2 := integral_sub_le (μ n) (G q) (G p)
  have h3 := integral_sub_le ν (G q) (G p)
  have h4 := hn' p hp
  have h5 : ‖G q - G p‖ < ε / 3 := hqp
  change |∫ y, G q y ∂(μ n : Measure X) - ∫ y, G q y ∂(ν : Measure X)| < ε
  rw [abs_lt] at h4 ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end FejesToth.Discrete
