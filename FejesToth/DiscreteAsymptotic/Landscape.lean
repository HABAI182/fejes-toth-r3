module

public import FejesToth.EqualityMeasures

/-!
# The potential of an optimal measure

For an orthonormal frame the three line angles to a unit vector add up to at most `π`, with equality
exactly when some coordinate vanishes. Averaging over the quarter turn, the potential of a frame
mixture is at most `π / 3`; off the axis and its equator equality forces the mixture to be carried
by three orthogonal lines.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma arccos_abs_nonneg (t : ℝ) : 0 ≤ Real.arccos |t| := Real.arccos_nonneg _

lemma arccos_abs_le (t : ℝ) : Real.arccos |t| ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.2 (abs_nonneg t)

lemma frame_aux {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    √(1 - |a| ^ 2) * √(1 - |b| ^ 2) ≤ |c| + |a| * |b| ∧
      (a ≠ 0 → b ≠ 0 → c ≠ 0 → √(1 - |a| ^ 2) * √(1 - |b| ^ 2) < |c| + |a| * |b|) := by
  have ha := sq_abs a; have hb := sq_abs b; have hc := sq_abs c
  have h1 : 0 ≤ 1 - |a| ^ 2 := by linarith [sq_nonneg b, sq_nonneg c]
  have e : (1 - |a| ^ 2) * (1 - |b| ^ 2) = |c| ^ 2 + (|a| * |b|) ^ 2 := by
    rw [mul_pow, ha, hb, hc]; linear_combination -h
  rw [← Real.sqrt_mul h1, e]
  have h0 : 0 ≤ |c| + |a| * |b| := by positivity
  constructor
  · rw [Real.sqrt_le_left h0]
    have : 0 ≤ |c| * (|a| * |b|) := by positivity
    linarith [add_sq |c| (|a| * |b|)]
  · intro a0 b0 c0
    have : 0 < |c| * (|a| * |b|) := by positivity
    rw [Real.sqrt_lt' (by positivity)]
    linarith [add_sq |c| (|a| * |b|)]

/-- The three angles to an orthonormal frame add up to at most `π`. -/
lemma frame_sum_le {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    Real.arccos |a| + Real.arccos |b| + Real.arccos |c| ≤ Real.pi := by
  have h1 := (frame_aux h).1
  have e : Real.cos (Real.pi - (Real.arccos |a| + Real.arccos |b|)) =
      √(1 - |a| ^ 2) * √(1 - |b| ^ 2) - |a| * |b| := by
    have ha : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg b, sq_nonneg c])
    have hb : |b| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg a, sq_nonneg c])
    rw [Real.cos_pi_sub, Real.cos_add, Real.sin_arccos, Real.sin_arccos,
      Real.cos_arccos (by linarith [abs_nonneg a]) ha,
      Real.cos_arccos (by linarith [abs_nonneg b]) hb]
    ring
  have h2 := Real.arccos_le_arccos (x := Real.cos (Real.pi - (Real.arccos |a| + Real.arccos |b|)))
    (y := |c|) (by rw [e]; linarith)
  rw [Real.arccos_cos (by linarith [arccos_abs_le a, arccos_abs_le b])
    (by linarith [arccos_abs_nonneg a, arccos_abs_nonneg b])] at h2
  linarith

/-- Equality in `frame_sum_le` forces a vanishing coordinate. -/
lemma frame_sum_eq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (he : Real.arccos |a| + Real.arccos |b| + Real.arccos |c| = Real.pi) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra! h0
  have h1 := (frame_aux h).2 h0.1 h0.2.1 h0.2.2
  have ha : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg b, sq_nonneg c])
  have hb : |b| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg a, sq_nonneg c])
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg a, sq_nonneg b])
  have h2 : Real.cos (Real.arccos |c|) =
      Real.cos (Real.pi - (Real.arccos |a| + Real.arccos |b|)) := by congr 1; linarith
  rw [Real.cos_pi_sub, Real.cos_add, Real.sin_arccos, Real.sin_arccos,
    Real.cos_arccos (by linarith [abs_nonneg a]) ha,
    Real.cos_arccos (by linarith [abs_nonneg b]) hb,
    Real.cos_arccos (by linarith [abs_nonneg c]) hc] at h2
  linarith

/-- Parseval for an orthonormal triple. -/
lemma parseval3 {e y w : E3} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (h1 : (inner ℝ e y : ℝ) = 0) (h2 : (inner ℝ e w : ℝ) = 0) (h3 : (inner ℝ y w : ℝ) = 0)
    (x : E3) : (inner ℝ x e : ℝ) ^ 2 + (inner ℝ x y : ℝ) ^ 2 + (inner ℝ x w : ℝ) ^ 2 = ‖x‖ ^ 2 := by
  have hon : Orthonormal ℝ ![e, y, w] := by
    constructor
    · intro i; fin_cases i <;> simp [he, hy, hw]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  let B := basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hB : ⇑B = ![e, y, w] := coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
  let b := B.toOrthonormalBasis (by rw [hB]; exact hon)
  have hb : ⇑b = ![e, y, w] := by simp [b, hB]
  have h := b.sum_sq_norm_inner_left x
  rw [Fin.sum_univ_three, hb] at h
  simpa using h

/-- The potential of a measure. -/
noncomputable def potential (μ : Measure S2) (x : E3) : ℝ := ∫ y : S2, lineAngle x (y : E3) ∂μ

lemma continuous_angle {X : Type*} [TopologicalSpace X] {f g : X → E3} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun y => lineAngle (f y) (g y) := by
  unfold lineAngle
  exact Real.continuous_arccos.comp (hf.inner hg).abs

lemma continuous_angle_right (x : E3) : Continuous fun y : S2 => lineAngle x (y : E3) :=
  continuous_angle continuous_const continuous_subtype_val

lemma integrable_angle (μ : Measure S2) [IsFiniteMeasure μ] {f : S2 → E3} (hf : Continuous f)
    (x : E3) : Integrable (fun y : S2 => lineAngle x (f y)) μ :=
  Integrable.of_bound (continuous_angle continuous_const hf).measurable.aestronglyMeasurable
    (Real.pi / 2)
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_lineAngle_le _ _)

section Mixture

variable {μ : Measure S2} [IsProbabilityMeasure μ] {e : E3} {J : E3 ≃ₗᵢ[ℝ] E3}

omit [IsProbabilityMeasure μ] in
/-- Quarter-turn invariance for the angle function. -/
lemma integral_turn (hinv : ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
      μ (equator e ∩ {v | J (v : E3) ∈ A}) = μ (equator e ∩ {v | (v : E3) ∈ A})) (x : E3) :
    ∫ y : S2 in equator e, lineAngle x (J (y : E3)) ∂μ =
      ∫ y : S2 in equator e, lineAngle x (y : E3) ∂μ := by
  have cJ : Continuous fun y : S2 => J (y : E3) := J.continuous.comp continuous_subtype_val
  have m1 : Measurable fun y : S2 => lineAngle x (J (y : E3)) :=
    (continuous_angle continuous_const cJ).measurable
  have m2 : Measurable fun y : S2 => lineAngle x (y : E3) := (continuous_angle_right x).measurable
  have m3 : Measurable fun v : E3 => lineAngle x v :=
    (continuous_angle continuous_const continuous_id).measurable
  have key : (μ.restrict (equator e)).map (fun y : S2 => lineAngle x (J (y : E3))) =
      (μ.restrict (equator e)).map fun y : S2 => lineAngle x (y : E3) := by
    ext s hs
    rw [Measure.map_apply m1 hs, Measure.map_apply m2 hs, Measure.restrict_apply (m1 hs),
      Measure.restrict_apply (m2 hs), inter_comm, inter_comm _ (equator e)]
    refine hinv ((fun v : E3 => lineAngle x v) ⁻¹' s) (m3 hs) fun v hv => ?_
    simpa using hv
  have h1 := integral_map m1.aemeasurable (μ := μ.restrict (equator e)) (f := id)
    measurable_id.aestronglyMeasurable
  have h2 := integral_map m2.aemeasurable (μ := μ.restrict (equator e)) (f := id)
    measurable_id.aestronglyMeasurable
  simp only [id] at h1 h2
  rw [← h1, ← h2, key]

/-- The potential of a frame mixture as an average over orthonormal frames. -/
lemma potential_eq (he : ‖e‖ = 1) (hp : μ.real (poles e) = 1 / 3)
    (hq : μ.real (equator e) = 2 / 3)
    (hinv : ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
      μ (equator e ∩ {v | J (v : E3) ∈ A}) = μ (equator e ∩ {v | (v : E3) ∈ A})) (x : E3) :
    potential μ x = 1 / 2 * ∫ y : S2 in equator e,
      (lineAngle x e + lineAngle x (y : E3) + lineAngle x (J (y : E3))) ∂μ := by
  have cJ : Continuous fun y : S2 => J (y : E3) := J.continuous.comp continuous_subtype_val
  have hae := ae_poles_or_equator he (μ := μ) (by rw [hp, hq]; norm_num)
  have hu : ∀ᵐ v ∂μ, v ∈ poles e ∪ equator e := hae
  have i0 := integrable_angle μ continuous_subtype_val x
  have h1 : potential μ x = ∫ y : S2 in poles e, lineAngle x (y : E3) ∂μ +
      ∫ y : S2 in equator e, lineAngle x (y : E3) ∂μ := by
    rw [← setIntegral_union (disjoint_poles_equator he) (measurableSet_equator e)
      i0.integrableOn i0.integrableOn, Measure.restrict_eq_self_of_ae_mem hu, potential]
  have h2 : ∫ y : S2 in poles e, lineAngle x (y : E3) ∂μ = 1 / 3 * lineAngle x e := by
    rw [setIntegral_congr_fun (g := fun _ => lineAngle x e) (measurableSet_poles e)
      fun y hy => by rcases hy with h | h <;> simp [h]]
    rw [setIntegral_const, hp, smul_eq_mul]
  have i1 := (integrable_angle μ continuous_subtype_val x).integrableOn (s := equator e)
  have i2 := (integrable_angle μ cJ x).integrableOn (s := equator e)
  have i3 : IntegrableOn (fun _ : S2 => lineAngle x e) (equator e) μ :=
    (integrable_const _).integrableOn
  have i4 : IntegrableOn (fun y : S2 => lineAngle x e + lineAngle x (y : E3)) (equator e) μ :=
    i3.add i1
  rw [integral_add i4 i2, integral_add i3 i1, integral_turn hinv, setIntegral_const, hq,
    smul_eq_mul, h1, h2]
  ring

lemma frame_triple (hJ : IsQuarterTurn e J) (he : ‖e‖ = 1) {x : E3} (hx : ‖x‖ = 1) {y : S2}
    (hy : y ∈ equator e) :
    (inner ℝ x e : ℝ) ^ 2 + (inner ℝ x (y : E3) : ℝ) ^ 2 + (inner ℝ x (J y) : ℝ) ^ 2 = 1 := by
  have h0 : (inner ℝ e (y : E3) : ℝ) = 0 := hy
  have h1 : (inner ℝ e (J y) : ℝ) = 0 := by
    have := J.inner_map_map e y
    rwa [hJ.1, h0] at this
  rw [parseval3 he (by simp) (by simp) h0 h1 (hJ.2 _ h0), hx, one_pow]

/-- The potential of a frame mixture is at most `π / 3`. -/
theorem potential_le (he : ‖e‖ = 1) (hp : μ.real (poles e) = 1 / 3)
    (hq : μ.real (equator e) = 2 / 3) (hJ : IsQuarterTurn e J)
    (hinv : ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
      μ (equator e ∩ {v | J (v : E3) ∈ A}) = μ (equator e ∩ {v | (v : E3) ∈ A}))
    {x : E3} (hx : ‖x‖ = 1) : potential μ x ≤ Real.pi / 3 ∧ (potential μ x = Real.pi / 3 →
      ∀ᵐ y : S2 ∂μ.restrict (equator e), (inner ℝ x e : ℝ) = 0 ∨ (inner ℝ x (y : E3) : ℝ) = 0 ∨
        (inner ℝ x (J (y : E3)) : ℝ) = 0) := by
  have cJ : Continuous fun y : S2 => J (y : E3) := J.continuous.comp continuous_subtype_val
  have i1 := (integrable_angle μ continuous_subtype_val x).integrableOn (s := equator e)
  have i2 := (integrable_angle μ cJ x).integrableOn (s := equator e)
  have i3 : IntegrableOn (fun _ : S2 => lineAngle x e) (equator e) μ :=
    (integrable_const _).integrableOn
  have i4 : IntegrableOn (fun _ : S2 => Real.pi) (equator e) μ := (integrable_const _).integrableOn
  have i5 : IntegrableOn (fun y : S2 =>
      lineAngle x e + lineAngle x (y : E3) + lineAngle x (J (y : E3))) (equator e) μ :=
    (i3.add i1).add i2
  have hle : ∀ᵐ y : S2 ∂μ.restrict (equator e),
      lineAngle x e + lineAngle x (y : E3) + lineAngle x (J (y : E3)) ≤ Real.pi := by
    filter_upwards [ae_restrict_mem (measurableSet_equator e)] with y hy
    exact frame_sum_le (frame_triple hJ he hx hy)
  have hc : ∫ _ : S2 in equator e, Real.pi ∂μ = 2 / 3 * Real.pi := by
    rw [setIntegral_const, hq, smul_eq_mul]
  have hP := potential_eq he hp hq hinv x
  have hm := integral_mono_ae i5 i4 hle
  refine ⟨?_, fun heq => ?_⟩
  · rw [hc] at hm
    linarith
  · have h0 : ∫ y : S2 in equator e,
        (Real.pi - (lineAngle x e + lineAngle x (y : E3) + lineAngle x (J (y : E3)))) ∂μ = 0 := by
      rw [integral_sub i4 i5, hc]
      linarith
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun y hy => sub_nonneg.2 hy)
      (i4.sub i5)).1 h0
    filter_upwards [h1, ae_restrict_mem (measurableSet_equator e)] with y h2 hy
    exact frame_sum_eq (frame_triple hJ he hx hy) (sub_eq_zero.1 h2).symm

end Mixture

end FejesToth.Discrete
