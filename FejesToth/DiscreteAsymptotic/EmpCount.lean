module

public import FejesToth.DiscreteAsymptotic.NearSet
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Counting points of convergent families

If the empirical measures converge to `μ`, the number of points in a closed set `F` is eventually
at most `a M` for every `a > μ F`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

open Classical in
lemma emp_real {M : ℕ} (hM : 0 < M) (x : Fin M → Sphere2) {F : Set Sphere2}
    (hF : MeasurableSet F) :
    (emp hM x : Measure Sphere2).real F =
      (M : ℝ)⁻¹ * (Finset.univ.filter fun b => x b ∈ F).card := by
  rw [← integral_indicator_one hF, integral_emp, ← Finset.sum_boole]
  simp [Set.indicator_apply]

section

variable {ι : Type*} {l : Filter ι} {M : ι → ℕ} {hM : ∀ n, 0 < M n}
  {x : ∀ n, Fin (M n) → Sphere2} {μ : ProbabilityMeasure Sphere2}

open Classical in
/-- Closed sets carry eventually at most their limit share of the points. -/
lemma eventually_card_le (h : Tendsto (fun n => emp (hM n) (x n)) l (𝓝 μ)) {F : Set Sphere2}
    (hF : IsClosed F) {a : ℝ} (ha : (μ : Measure Sphere2).real F < a) :
    ∀ᶠ n in l, ((Finset.univ.filter fun b => x n b ∈ F).card : ℝ) ≤ a * M n := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  have ha0 : 0 < a := measureReal_nonneg.trans_lt ha
  have h2 : (μ : Measure Sphere2) F < ENNReal.ofReal a :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 ha
  filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2)] with n hn
  have h3 : (emp (hM n) (x n) : Measure Sphere2).real F < a :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn
  have hR : (0 : ℝ) < M n := by exact_mod_cast hM n
  rw [emp_real _ _ hF.measurableSet, inv_mul_lt_iff₀ hR] at h3
  linarith

end

/-- The absolute inner product as a continuous kernel. -/
noncomputable def innerC : C(Sphere2 × Sphere2, ℝ) :=
  ⟨fun p => |(inner ℝ (p.1 : E3) (p.2 : E3) : ℝ)|,
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).abs⟩

lemma inner_abs_le_one {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |(inner ℝ v w : ℝ)| ≤ 1 := by
  have := abs_real_inner_le_norm v w; rwa [hv, hw, one_mul] at this

lemma integrable_inner (μ : Measure S2) [IsFiniteMeasure μ] {f : S2 → E3} (hf : Continuous f)
    (v : E3) (hn : ∀ y, ‖f y‖ = 1) : Integrable (fun y : S2 => |(inner ℝ v (f y) : ℝ)|) μ :=
  Integrable.of_bound ((continuous_const.inner hf).abs.measurable.aestronglyMeasurable) ‖v‖
    (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_abs]
      have := abs_real_inner_le_norm v (f y); rwa [hn, mul_one] at this)

/-- The spread of the points in a direction, uniformly in the direction. -/
lemma eventually_spread {ι : Type*} {l : Filter ι} {M : ι → ℕ} {hM : ∀ n, 0 < M n}
    {x : ∀ n, Fin (M n) → Sphere2} {μ : ProbabilityMeasure Sphere2}
    (h : Tendsto (fun n => emp (hM n) (x n)) l (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ v : E3, (∫ y : S2, |(inner ℝ v (y : E3) : ℝ)| ∂(μ : Measure Sphere2) - ε * ‖v‖) *
      M n ≤ ∑ b, |(inner ℝ v (x n b : E3) : ℝ)| := by
  filter_upwards [tendsto_uniform h innerC hε] with n hn v
  have hR : (0 : ℝ) < M n := by exact_mod_cast hM n
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  let w : S2 := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0.ne']⟩
  have hw (z : E3) : |(inner ℝ v z : ℝ)| = ‖v‖ * |(inner ℝ (w : E3) z : ℝ)| := by
    change _ = ‖v‖ * |(inner ℝ (‖v‖⁻¹ • v) z : ℝ)|
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hv0), ← mul_assoc,
      mul_inv_cancel₀ hv0.ne', one_mul]
  have h1 := (abs_lt.1 (hn w)).1
  change -ε < ∫ y : S2, |(inner ℝ (w : E3) (y : E3) : ℝ)| ∂(emp (hM n) (x n) : Measure Sphere2) -
    ∫ y : S2, |(inner ℝ (w : E3) (y : E3) : ℝ)| ∂(μ : Measure Sphere2) at h1
  rw [integral_emp] at h1
  simp_rw [hw]
  rw [integral_const_mul, ← Finset.mul_sum]
  have h2 : (∫ y : S2, |(inner ℝ (w : E3) (y : E3) : ℝ)| ∂(μ : Measure Sphere2) - ε) * M n ≤
      ∑ b, |(inner ℝ (w : E3) (x n b : E3) : ℝ)| := by
    rw [← le_div_iff₀ hR, div_eq_inv_mul]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hv0.le
  linarith

end FejesToth.Discrete
