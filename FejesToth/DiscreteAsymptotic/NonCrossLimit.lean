module

public import FejesToth.DiscreteAsymptotic.EmpCount
public import FejesToth.DiscreteAsymptotic.Angles
public import FejesToth.DiscreteAsymptotic.Cells
public import Mathlib.Analysis.Real.Cardinality

/-!
# Frame mixtures that are not crosses

`NonCross μ e`: the mixture `μ` has axis `e` and its potential is `π / 3` only on the axis and its
equator. Then no line of the equator has mass `1 / 3` or more (`NonCross.atom`) and the mean of
`|⟪v, ·⟫|` exceeds `1 / 3` uniformly for unit vectors `v` of the equator (`NonCross.spread`).
`NonCross.cells` provides small balls with these properties covering the equator.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

/-- A frame mixture with axis `e` that is not a cross. -/
structure NonCross (μ : Measure S2) (e : E3) (J : E3 ≃ₗᵢ[ℝ] E3) : Prop where
  norm : ‖e‖ = 1
  poles : μ.real (poles e) = 1 / 3
  equator : μ.real (equator e) = 2 / 3
  turn : IsQuarterTurn e J
  inv : ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
    μ (FejesToth.equator e ∩ {v | J (v : E3) ∈ A}) = μ (FejesToth.equator e ∩ {v | (v : E3) ∈ A})
  max : ∀ v : E3, ‖v‖ = 1 → potential μ v = Real.pi / 3 → v = e ∨ v = -e ∨ (inner ℝ e v : ℝ) = 0

namespace NonCross

variable {μ : Measure S2} [IsProbabilityMeasure μ] {e : E3} {J : E3 ≃ₗᵢ[ℝ] E3}

lemma arccos_half_sqrt : Real.arccos (√2 / 2) = Real.pi / 4 := by
  rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- The equatorial part is not carried by `v^⊥` and its quarter turn. -/
lemma not_ae (h : NonCross μ e J) {v : E3} (hv : ‖v‖ = 1) (hev : (inner ℝ e v : ℝ) = 0) :
    ¬∀ᵐ y : S2 ∂μ.restrict (FejesToth.equator e),
      (inner ℝ v (y : E3) : ℝ) = 0 ∨ (inner ℝ v (J (y : E3)) : ℝ) = 0 := by
  intro hae
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, h.norm, one_pow]
  have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hs : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < √2 / 2 := by positivity
  set r := √2 / 2 with hr
  set x : E3 := r • (e + v) with hx
  have hxn : ‖x‖ = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hx, real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, inner_add_right, hee, hvv, hev, real_inner_comm, hev]
      linear_combination 2 * hs
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hxe : (inner ℝ x e : ℝ) = r := by
    rw [hx, real_inner_smul_left, inner_add_left, hee, real_inner_comm, hev]; ring
  have hxy {z : E3} (hz : (inner ℝ e z : ℝ) = 0) : (inner ℝ x z : ℝ) = r * inner ℝ v z := by
    rw [hx, real_inner_smul_left, inner_add_left, hz, zero_add]
  have hJe {y : E3} (hy : (inner ℝ e y : ℝ) = 0) : (inner ℝ e (J y) : ℝ) = 0 := by
    have := J.inner_map_map e y
    rwa [h.turn.1, hy] at this
  have hang {t : ℝ} (ht : t ^ 2 = 1 / 2) : Real.arccos |t| = Real.pi / 4 := by
    rw [show |t| = r from (sq_eq_sq₀ (abs_nonneg _) hs0.le).1 (by rw [sq_abs, ht, hs]),
      arccos_half_sqrt]
  have hP := potential_eq h.norm h.poles h.equator h.inv x
  have h1 : ∫ y : S2 in FejesToth.equator e,
      (lineAngle x e + lineAngle x (y : E3) + lineAngle x (J (y : E3))) ∂μ =
      ∫ _ : S2 in FejesToth.equator e, Real.pi ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae, ae_restrict_mem (measurableSet_equator e)] with y hy hye
    have h2 := frame_triple h.turn h.norm hxn hye
    have h3 : lineAngle x e = Real.pi / 4 := by rw [lineAngle, hang (by rw [hxe, hs])]
    rw [hxe] at h2
    rcases hy with h0 | h0
    · have h4 : (inner ℝ x (y : E3) : ℝ) = 0 := by rw [hxy hye, h0, mul_zero]
      rw [h4] at h2
      have h5 : lineAngle x (J (y : E3)) = Real.pi / 4 := by rw [lineAngle, hang (by linarith)]
      have h6 : lineAngle x (y : E3) = Real.pi / 2 := by
        rw [lineAngle, h4, abs_zero, Real.arccos_zero]
      rw [h3, h5, h6]; ring
    · have h4 : (inner ℝ x (J (y : E3)) : ℝ) = 0 := by rw [hxy (hJe hye), h0, mul_zero]
      rw [h4] at h2
      have h5 : lineAngle x (y : E3) = Real.pi / 4 := by rw [lineAngle, hang (by linarith)]
      have h6 : lineAngle x (J (y : E3)) = Real.pi / 2 := by
        rw [lineAngle, h4, abs_zero, Real.arccos_zero]
      rw [h3, h5, h6]; ring
  rw [h1, setIntegral_const, h.equator, smul_eq_mul] at hP
  have hr1 : r < 1 := by nlinarith
  rcases h.max x hxn (by rw [hP]; ring) with h2 | h2 | h2
  · rw [h2, hee] at hxe; linarith
  · rw [h2, inner_neg_left, hee] at hxe; linarith
  · rw [real_inner_comm, hxe] at h2; linarith

omit [IsProbabilityMeasure μ] in
/-- Quarter-turn invariance for even functions. -/
lemma integral_turn (h : NonCross μ e J) {f : E3 → ℝ} (hf : Continuous f)
    (hev : ∀ v, f (-v) = f v) : ∫ y : S2 in FejesToth.equator e, f (J (y : E3)) ∂μ =
      ∫ y : S2 in FejesToth.equator e, f (y : E3) ∂μ := by
  have m1 : Measurable fun y : S2 => f (J (y : E3)) :=
    (hf.comp (J.continuous.comp continuous_subtype_val)).measurable
  have m2 : Measurable fun y : S2 => f (y : E3) := (hf.comp continuous_subtype_val).measurable
  have key : (μ.restrict (FejesToth.equator e)).map (fun y : S2 => f (J (y : E3))) =
      (μ.restrict (FejesToth.equator e)).map fun y : S2 => f (y : E3) := by
    ext s hs
    rw [Measure.map_apply m1 hs, Measure.map_apply m2 hs, Measure.restrict_apply (m1 hs),
      Measure.restrict_apply (m2 hs), inter_comm, inter_comm _ (FejesToth.equator e)]
    refine h.inv (f ⁻¹' s) (hf.measurable hs) fun v hv => ?_
    change f (-v) ∈ s
    rw [hev]; exact hv
  have h1 := integral_map m1.aemeasurable (μ := μ.restrict (FejesToth.equator e)) (f := id)
    measurable_id.aestronglyMeasurable
  have h2 := integral_map m2.aemeasurable (μ := μ.restrict (FejesToth.equator e)) (f := id)
    measurable_id.aestronglyMeasurable
  simp only [id] at h1 h2
  rw [← h1, ← h2, key]

/-- The mean of `|⟪v, ·⟫|` exceeds `1 / 3` for unit vectors `v` of the equator. -/
lemma mean_gt (h : NonCross μ e J) {v : E3} (hv : ‖v‖ = 1) (hev : (inner ℝ e v : ℝ) = 0) :
    1 / 3 < ∫ y : S2, |(inner ℝ v (y : E3) : ℝ)| ∂μ := by
  have cJ : Continuous fun y : S2 => J (y : E3) := J.continuous.comp continuous_subtype_val
  have i1 := integrable_inner μ continuous_subtype_val v fun y => norm_coe y
  have i2 := integrable_inner μ cJ v fun y => by rw [J.norm_map, norm_coe]
  have h1 : ∫ y : S2 in FejesToth.equator e, |(inner ℝ v (y : E3) : ℝ)| ∂μ ≤
      ∫ y : S2, |(inner ℝ v (y : E3) : ℝ)| ∂μ :=
    setIntegral_le_integral i1 (.of_forall fun _ => abs_nonneg _)
  have h2 := h.integral_turn (f := fun z => |(inner ℝ v z : ℝ)|)
    (continuous_const.inner continuous_id).abs (by simp)
  let g : S2 → ℝ := fun y => |(inner ℝ v (y : E3) : ℝ)| + |(inner ℝ v (J (y : E3)) : ℝ)| - 1
  have ig : IntegrableOn g (FejesToth.equator e) μ :=
    ((i1.add i2).sub (integrable_const _)).integrableOn
  have h3 : ∫ y in FejesToth.equator e, g y ∂μ =
      2 * ∫ y : S2 in FejesToth.equator e, |(inner ℝ v (y : E3) : ℝ)| ∂μ - 2 / 3 := by
    change ∫ y : S2 in FejesToth.equator e,
      (|(inner ℝ v (y : E3) : ℝ)| + |(inner ℝ v (J (y : E3)) : ℝ)| - 1) ∂μ = _
    have i12 : Integrable (fun y : S2 => |(inner ℝ v (y : E3) : ℝ)| +
      |(inner ℝ v (J (y : E3)) : ℝ)|) μ := i1.add i2
    rw [integral_sub i12.integrableOn (integrable_const _).integrableOn,
      integral_add i1.integrableOn i2.integrableOn, h2, setIntegral_const, h.equator]
    simp; ring
  have hsq : ∀ y ∈ FejesToth.equator e, (inner ℝ v (y : E3) : ℝ) ^ 2 +
      (inner ℝ v (J (y : E3)) : ℝ) ^ 2 = 1 := fun y hy => by
    have := frame_triple h.turn h.norm hv hy
    rw [real_inner_comm, hev] at this; linarith
  have hsq' : ∀ y ∈ FejesToth.equator e, g y ^ 2 + 2 * g y =
      2 * (|(inner ℝ v (y : E3) : ℝ)| * |(inner ℝ v (J (y : E3)) : ℝ)|) := fun y hy => by
    have h4 := hsq y hy
    rw [← sq_abs, ← sq_abs (inner ℝ v (J (y : E3)) : ℝ)] at h4
    simp only [g]; linear_combination h4
  have hg0 : ∀ y ∈ FejesToth.equator e, 0 ≤ g y := fun y hy => by
    have h4 := hsq' y hy
    have h5 : 0 ≤ g y + 1 := by simp only [g]; ring_nf; positivity
    by_contra! h6
    nlinarith [mul_nonneg (abs_nonneg (inner ℝ v (y : E3) : ℝ))
      (abs_nonneg (inner ℝ v (J (y : E3)) : ℝ))]
  have hg1 : 0 ≤ᵐ[μ.restrict (FejesToth.equator e)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_equator e)] with y hy using hg0 y hy
  have h4 : 0 < ∫ y in FejesToth.equator e, g y ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hg1) fun h0 => ?_
    refine h.not_ae hv hev ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hg1 ig).1 h0.symm,
      ae_restrict_mem (measurableSet_equator e)] with y h5 hy
    have h6 := hsq' y hy
    rw [h5] at h6
    simpa using h6.symm
  linarith

/-- The uniform form of `mean_gt`, for all vectors. -/
lemma spread (h : NonCross μ e J) : ∃ c : ℝ, 0 < c ∧ c ≤ 2 / 3 ∧ ∀ v : E3,
    (1 / 3 + c) * ‖v‖ - 2 * |(inner ℝ e v : ℝ)| ≤ ∫ y : S2, |(inner ℝ v (y : E3) : ℝ)| ∂μ := by
  let K : Set S2 := FejesToth.equator e
  have hK : IsCompact K := (isClosed_eq (continuous_const.inner continuous_subtype_val)
    continuous_const).isCompact
  have hKn : K.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h0
    have := h.equator
    rw [show FejesToth.equator e = ∅ from h0, measureReal_empty] at this
    norm_num at this
  let μ' : ProbabilityMeasure S2 := ⟨μ, inferInstance⟩
  have hc : Continuous fun v : S2 => ∫ y : S2, |(inner ℝ (v : E3) (y : E3) : ℝ)| ∂μ :=
    continuous_integral_kernel μ' innerC
  obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn hKn hc.continuousOn
  have h1 := h.mean_gt (norm_coe v0) hv0
  have h2 : ∫ y : S2, |(inner ℝ (v0 : E3) (y : E3) : ℝ)| ∂μ ≤ 1 := by
    have := integral_mono (integrable_inner μ continuous_subtype_val (v0 : E3) fun y => norm_coe y)
      (integrable_const (1 : ℝ)) fun y => inner_abs_le_one (norm_coe v0) (norm_coe y)
    simpa using this
  set m := ∫ y : S2, |(inner ℝ (v0 : E3) (y : E3) : ℝ)| ∂μ
  refine ⟨m - 1 / 3, by linarith, by linarith, fun v => ?_⟩
  rw [show 1 / 3 + (m - 1 / 3) = m by ring]
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, h.norm, one_pow]
  set t : ℝ := inner ℝ e v with ht
  set p : E3 := v - t • e with hp
  have hep : (inner ℝ e p : ℝ) = 0 := by
    rw [hp, inner_sub_right, real_inner_smul_right, hee, ← ht]; ring
  have ip (z : E3) := integrable_inner μ continuous_subtype_val z fun y => norm_coe y
  have h3 : m * ‖p‖ ≤ ∫ y : S2, |(inner ℝ p (y : E3) : ℝ)| ∂μ := by
    rcases eq_or_ne p 0 with h0 | h0
    · rw [h0]; simp
    have hp0 : 0 < ‖p‖ := norm_pos_iff.2 h0
    let w : S2 := ⟨‖p‖⁻¹ • p, by simp [norm_smul, hp0.ne']⟩
    have hw : w ∈ K := by
      change (inner ℝ e (‖p‖⁻¹ • p) : ℝ) = 0
      rw [real_inner_smul_right, hep, mul_zero]
    have h4 : m ≤ ∫ y : S2, |(inner ℝ (‖p‖⁻¹ • p) (y : E3) : ℝ)| ∂μ := hmin hw
    simp_rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hp0)] at h4
    rw [integral_const_mul, ← div_eq_inv_mul, le_div_iff₀ hp0] at h4
    exact h4
  have h4 : ∫ y : S2, |(inner ℝ p (y : E3) : ℝ)| ∂μ ≤
      ∫ y : S2, (|(inner ℝ v (y : E3) : ℝ)| + |t|) ∂μ := by
    refine integral_mono (ip p) ((ip v).add (integrable_const _)) fun y => ?_
    change |(inner ℝ p (y : E3) : ℝ)| ≤ |(inner ℝ v (y : E3) : ℝ)| + |t|
    rw [hp, inner_sub_left, real_inner_smul_left]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (inner_abs_le_one h.norm (norm_coe y))
  rw [integral_add (ip v) (integrable_const _)] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  have h5 : ‖v‖ ≤ ‖p‖ + |t| := by
    have := norm_add_le p (t • e)
    rwa [hp, sub_add_cancel, norm_smul, h.norm, mul_one, Real.norm_eq_abs, ← hp] at this
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ m)
  have h7 := mul_le_mul_of_nonneg_right h2 (abs_nonneg t)
  linarith

/-- No line of the equator has mass `1 / 3`. -/
lemma atom (h : NonCross μ e J) {v : E3} (hv : ‖v‖ = 1) (hev : (inner ℝ e v : ℝ) = 0) :
    μ.real (FejesToth.poles v) < 1 / 3 := by
  by_contra! hge
  let A : Set E3 := {v, -v}
  have mA : MeasurableSet A := (measurableSet_singleton _).insert _
  have hA : ∀ z ∈ A, -z ∈ A := by
    rintro z (rfl | hz)
    · exact Or.inr rfl
    · rw [mem_singleton_iff.1 hz, neg_neg]; exact Or.inl rfl
  let E1 : Set S2 := FejesToth.equator e ∩ {y | (y : E3) ∈ A}
  let E2 : Set S2 := FejesToth.equator e ∩ {y | J (y : E3) ∈ A}
  have m1 : MeasurableSet E1 := (measurableSet_equator e).inter (measurable_subtype_coe mA)
  have m2 : MeasurableSet E2 := (measurableSet_equator e).inter
    ((J.continuous.comp continuous_subtype_val).measurable mA)
  have p1 {y : S2} (hy : y ∈ E1) : (inner ℝ v (J (y : E3)) : ℝ) = 0 := by
    have h3 := h.turn.2 (y : E3) hy.1
    rcases hy.2 with h1 | h1
    · rw [h1] at h3 ⊢; exact h3
    · rw [mem_singleton_iff.1 h1] at h3 ⊢
      rwa [inner_neg_left, neg_eq_zero] at h3
  have p2 {y : S2} (hy : y ∈ E2) : (inner ℝ v (y : E3) : ℝ) = 0 := by
    have h3 := h.turn.2 (y : E3) hy.1
    rw [real_inner_comm]
    rcases hy.2 with h1 | h1
    · rwa [h1] at h3
    · rwa [mem_singleton_iff.1 h1, inner_neg_right, neg_eq_zero] at h3
  have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hdis : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    intro y h1 h2
    have h3 := p2 h2
    rcases h1.2 with h4 | h4
    · rw [h4, hvv] at h3; norm_num at h3
    · rw [mem_singleton_iff.1 h4, inner_neg_right, hvv] at h3; norm_num at h3
  have hPv : FejesToth.poles v = E1 := by
    ext y
    refine ⟨fun hy => ⟨?_, hy⟩, fun hy => hy.2⟩
    rcases hy with h0 | h0 <;> simp [FejesToth.equator, h0, hev]
  have hsame : μ.real E2 = μ.real E1 := by rw [measureReal_def, measureReal_def, h.inv A mA hA]
  rw [hPv] at hge
  have hsub : E1 ∪ E2 ⊆ FejesToth.equator e := union_subset inter_subset_left inter_subset_left
  have h0 : μ.real (FejesToth.equator e \ (E1 ∪ E2)) = 0 := by
    rw [measureReal_sdiff hsub (m1.union m2), measureReal_union hdis m2, hsame, h.equator]
    refine le_antisymm (by linarith) ?_
    have := measureReal_mono (μ := μ) hsub
    rw [measureReal_union hdis m2, hsame, h.equator] at this
    linarith
  refine h.not_ae hv hev ?_
  rw [ae_restrict_iff' (measurableSet_equator e)]
  have h1 : μ (FejesToth.equator e \ (E1 ∪ E2)) = 0 := by
    rwa [measureReal_eq_zero_iff] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy hye
  by_contra! hcon
  exact hy ⟨hye, fun h2 => h2.elim (fun h3 => hcon.2 (p1 h3)) fun h3 => hcon.1 (p2 h3)⟩

lemma mem_poles_of_lineAngle {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : lineAngle v w = 0) :
    v = w ∨ v = -w := by
  have h1 : |(inner ℝ v w : ℝ)| = 1 :=
    le_antisymm (inner_abs_le_one hv hw) (Real.arccos_eq_zero.1 h)
  rcases (abs_eq zero_le_one).1 h1 with h2 | h2
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv hw).1 h2)
  · refine Or.inr ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv (by rwa [norm_neg])).1 ?_)
    rw [inner_neg_right, h2, neg_neg]

/-- A small ball of mass less than `1 / 3` with null boundary around a point of the equator. -/
lemma ball (h : NonCross μ e J) {Ω : ℝ} (hΩ : 0 < Ω) (y : S2) (hy : y ∈ FejesToth.equator e) :
    ∃ r, 0 < r ∧ r ≤ Ω ∧ μ.real {v : S2 | lineAngle (v : E3) (y : E3) ≤ r} < 1 / 3 ∧
      μ {v : S2 | lineAngle (v : E3) (y : E3) = r} = 0 := by
  have hc : Continuous fun v : S2 => lineAngle (v : E3) (y : E3) :=
    continuous_angle continuous_subtype_val continuous_const
  let s : ℕ → Set S2 := fun n => {v | lineAngle (v : E3) (y : E3) ≤ Ω * (1 / ((n : ℝ) + 1))}
  have hs : Antitone s := fun m n hmn v (hv : _ ≤ _) => hv.trans
    (mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hmn) hΩ.le)
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := s)
    (fun n => (measurableSet_le hc.measurable measurable_const).nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ n, s n ⊆ FejesToth.poles (y : E3) := by
    intro v hv
    refine mem_poles_of_lineAngle (norm_coe v) (norm_coe y)
      (le_antisymm ?_ (lineAngle_nonneg _ _))
    have h3 : Tendsto (fun n : ℕ => Ω * (1 / ((n : ℝ) + 1))) atTop (𝓝 (Ω * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Ω
    rw [mul_zero] at h3
    exact ge_of_tendsto' h3 fun n => mem_iInter.1 hv n
  have h3 : μ (⋂ n, s n) < ENNReal.ofReal (1 / 3) := (measure_mono h2).trans_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 (h.atom (norm_coe y) hy))
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const h3).exists
  set ρ := Ω * (1 / ((n : ℝ) + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ Ω := mul_le_of_le_one_right hΩ.le (by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have h4 := Measure.countable_meas_level_set_pos (μ := μ) hc.measurable
  have h5 : ¬(Ioo 0 ρ ⊆ {t : ℝ | 0 < μ {v : S2 | lineAngle (v : E3) (y : E3) = t}}) := fun h6 =>
    not_le.2 hρ0 (Cardinal.Real.Ioo_countable_iff.1 (h4.mono h6))
  obtain ⟨r, hr, hr'⟩ := Set.not_subset.1 h5
  refine ⟨r, hr.1, hr.2.le.trans hρ1, ?_, by simpa using hr'⟩
  have h6 : {v : S2 | lineAngle (v : E3) (y : E3) ≤ r} ⊆ s n :=
    fun v (hv : _ ≤ _) => le_trans hv hr.2.le
  refine (measureReal_mono h6).trans_lt ?_
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn

/-- Finitely many such balls cover a neighbourhood of the equator. -/
lemma cells (h : NonCross μ e J) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ (N : ℕ) (y : Fin N → S2) (r : Fin N → ℝ) (η : ℝ), 0 < N ∧ 0 < η ∧ (∀ j, r j ≤ Ω) ∧
      (∀ j, μ.real {v : S2 | lineAngle (v : E3) (y j : E3) ≤ r j} < 1 / 3) ∧
      (∀ j, μ {v : S2 | lineAngle (v : E3) (y j : E3) = r j} = 0) ∧
      ∀ v : S2, |(inner ℝ e (v : E3) : ℝ)| ≤ η → ∃ j, lineAngle (v : E3) (y j : E3) < r j := by
  have hci : Continuous fun v : S2 => |(inner ℝ e (v : E3) : ℝ)| :=
    (continuous_const.inner continuous_subtype_val).abs
  have hK : IsCompact (FejesToth.equator e) :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).isCompact
  have hKn : (FejesToth.equator e).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h0
    have := h.equator
    rw [h0, measureReal_empty] at this
    norm_num at this
  choose! r hr0 hr1 hr2 hr3 using h.ball hΩ
  have hop (y : S2) : IsOpen {v : S2 | lineAngle (v : E3) (y : E3) < r y} :=
    isOpen_lt (continuous_angle continuous_subtype_val continuous_const) continuous_const
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover
    (fun y => {v : S2 | lineAngle (v : E3) (y : E3) < r y}) fun y hy =>
      (hop y).mem_nhds (by
        change lineAngle (y : E3) (y : E3) < r y
        rw [lineAngle_self (norm_coe y)]; exact hr0 y hy)
  have hη : ∃ η, 0 < η ∧ ∀ v : S2, |(inner ℝ e (v : E3) : ℝ)| ≤ η →
      v ∈ ⋃ y ∈ t, {v : S2 | lineAngle (v : E3) (y : E3) < r y} := by
    let C : Set S2 := (⋃ y ∈ t, {v : S2 | lineAngle (v : E3) (y : E3) < r y})ᶜ
    have hC : IsCompact C := (isOpen_biUnion fun y _ => hop y).isClosed_compl.isCompact
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun v _ => by
        by_contra hv
        have : v ∈ C := hv
        rw [h0] at this; exact this⟩
    · obtain ⟨v0, hv0, hmin⟩ := hC.exists_isMinOn h0 hci.continuousOn
      have h1 : 0 < |(inner ℝ e (v0 : E3) : ℝ)| := abs_pos.2 fun h2 => hv0 (hcov h2)
      refine ⟨|(inner ℝ e (v0 : E3) : ℝ)| / 2, by positivity, fun v hv => ?_⟩
      by_contra hv1
      have h2 : |(inner ℝ e (v0 : E3) : ℝ)| ≤ |(inner ℝ e (v : E3) : ℝ)| := hmin hv1
      linarith
  obtain ⟨η, hη0, hη1⟩ := hη
  have htn : 0 < t.card := by
    rw [Finset.card_pos]
    obtain ⟨v, hv⟩ := hKn
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hv)
    exact ⟨y, hy⟩
  refine ⟨t.card, fun j => t.equivFin.symm j, fun j => r (t.equivFin.symm j), η, htn, hη0,
    fun j => hr1 _ (ht _ (t.equivFin.symm j).2), fun j => hr2 _ (ht _ (t.equivFin.symm j).2),
    fun j => hr3 _ (ht _ (t.equivFin.symm j).2), fun v hv => ?_⟩
  obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.1 (hη1 v hv)
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hvy⟩

end NonCross

end FejesToth.Discrete
