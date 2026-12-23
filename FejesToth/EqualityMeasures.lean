module

public import FejesToth.EqualitySupport
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Classification of the optimal measures

`IsFrameMixture μ` says that, as a measure on lines, `μ = (1/3) δ_e + (2/3) ν` with `ν` carried by
`e^⊥` and invariant under a quarter turn about `e`.

* `integral_of_isFrameMixture`: every such measure attains `∬ θ dμ dμ = π / 3` (unconditional);
* `optimal_iff`: if the deficit is nonnegative and vanishes only on the equality triples, these are
  the only measures attaining the bound.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth

/-- The unit vectors orthogonal to `e`. -/
def equator (e : E3) : Set S2 := {v | (inner ℝ e (v : E3) : ℝ) = 0}

/-- The pair of poles `{e, -e}`. -/
def poles (e : E3) : Set S2 := {v | (v : E3) = e ∨ (v : E3) = -e}

/-- `J` is a quarter turn about the axis `e`. -/
def IsQuarterTurn (e : E3) (J : E3 ≃ₗᵢ[ℝ] E3) : Prop :=
  J e = e ∧ ∀ v, (inner ℝ e v : ℝ) = 0 → (inner ℝ v (J v) : ℝ) = 0

/-- `μ` is, on lines, one third of a point mass at `e` plus two thirds of a probability measure on
`e^⊥` invariant under a quarter turn about `e`. -/
def IsFrameMixture (μ : Measure S2) : Prop :=
  ∃ e : E3, ‖e‖ = 1 ∧ μ.real (poles e) = 1 / 3 ∧ μ.real (equator e) = 2 / 3 ∧
    ∃ J : E3 ≃ₗᵢ[ℝ] E3, IsQuarterTurn e J ∧
      ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
        μ (equator e ∩ {v | J (v : E3) ∈ A}) = μ (equator e ∩ {v | (v : E3) ∈ A})

/-! ### Angular coordinate on the equator -/

lemma quarter_perp {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (h : (inner ℝ p q : ℝ) = 0) :
    ∃ k : ℤ, quarter q = quarter p + 1 + 2 * k := by
  have hpi := Real.pi_pos
  have ha := InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two q p |>.1
    (by rw [real_inner_comm, h])
  rw [Complex.angle_eq_abs_arg hq hp] at ha
  have hk := Complex.arg_div_coe_angle hq hp
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hk
  obtain ⟨k, hk⟩ := hk
  have hk' : q.arg = p.arg + (q / p).arg - 2 * Real.pi * k := by linarith
  rcases abs_choice (q / p).arg with h' | h'
  · refine ⟨-2 * k, ?_⟩
    rw [quarter, hk', ← h', ha, quarter]
    push_cast; field_simp; ring
  · refine ⟨-2 * k - 1, ?_⟩
    have : (q / p).arg = -(Real.pi / 2) := by linarith
    rw [quarter, hk', this, quarter]
    push_cast; field_simp; ring

lemma quarter_neg {p : ℂ} (hp : p ≠ 0) : ∃ k : ℤ, quarter (-p) = quarter p + 2 * k := by
  have hq : p * Complex.I ≠ 0 := mul_ne_zero hp Complex.I_ne_zero
  have h : (inner ℝ p (p * Complex.I) : ℝ) = 0 := by
    simp [Complex.inner]; ring
  obtain ⟨k, hk⟩ := quarter_perp hp hq h
  obtain ⟨l, hl⟩ := quarter_perp (neg_ne_zero.2 hp) hq (by rw [inner_neg_left, h, neg_zero])
  exact ⟨k - l, by push_cast; linarith⟩

lemma chiR_add_even (n k : ℤ) : chiR ((n + 2 * k : ℤ) : ZMod 2) = chiR (n : ZMod 2) := by
  congr 1
  have : (2 : ZMod 2) = 0 := by decide
  push_cast
  rw [this]; ring

lemma chiR_add_odd (n k : ℤ) : chiR ((n + 1 + 2 * k : ℤ) : ZMod 2) = -chiR (n : ZMod 2) := by
  rw [chiR_add_even]
  have h : ∀ z : ZMod 2, chi (z + 1) = -chi z := by decide
  push_cast
  rw [chiR, h, chiR]
  push_cast; ring

section Coordinates

variable (b : OrthonormalBasis (Fin 3) ℝ E3)

/-- Quarter-turn coordinate of a vector about the axis `b 0`. -/
noncomputable def phase (v : E3) : ℝ := quarter (toC b v)

lemma measurable_phase : Measurable (phase b) := by
  have h : Measurable (toC b) := by
    have e : toC b = fun v => ((inner ℝ (b 1) v : ℝ) : ℂ) + ((inner ℝ (b 2) v : ℝ) : ℂ) *
        Complex.I := by
      funext v
      apply Complex.ext <;> simp [toC]
    rw [e]
    exact Continuous.measurable (by fun_prop)
  exact (Complex.measurable_arg.comp h).div_const _

variable {b}

lemma toC_ne_zero {v : E3} (hv : ‖v‖ = 1) (h : (inner ℝ (b 0) v : ℝ) = 0) : toC b v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toC b h, hv]
  exact one_ne_zero

lemma IsQuarterTurn.inner_eq {J : E3 ≃ₗᵢ[ℝ] E3} (hJ : IsQuarterTurn (b 0) J) {v : E3}
    (h : (inner ℝ (b 0) v : ℝ) = 0) : (inner ℝ (b 0) (J v) : ℝ) = 0 := by
  have := J.inner_map_map (b 0) v
  rwa [hJ.1, h] at this

lemma phase_turn {J : E3 ≃ₗᵢ[ℝ] E3} (hJ : IsQuarterTurn (b 0) J) {v : E3} (hv : ‖v‖ = 1)
    (h : (inner ℝ (b 0) v : ℝ) = 0) : ∃ k : ℤ, phase b (J v) = phase b v + 1 + 2 * k := by
  have h' := hJ.inner_eq h
  refine quarter_perp (toC_ne_zero hv h) (toC_ne_zero (by rw [J.norm_map, hv]) h') ?_
  rw [inner_toC b _ h, hJ.2 v h]

lemma phase_neg {v : E3} (hv : ‖v‖ = 1) (h : (inner ℝ (b 0) v : ℝ) = 0) :
    ∃ k : ℤ, phase b (-v) = phase b v + 2 * k := by
  have e : toC b (-v) = -toC b v := by
    apply Complex.ext <;> simp [toC]
  rw [phase, e]
  exact quarter_neg (toC_ne_zero hv h)

/-- The sign feature at time `t`. -/
noncomputable def signFeat (b : OrthonormalBasis (Fin 3) ℝ E3) (t : ℝ) (v : E3) : ℝ :=
  chiR (⌊phase b v + t⌋ : ℤ)

lemma signFeat_turn {J : E3 ≃ₗᵢ[ℝ] E3} (hJ : IsQuarterTurn (b 0) J) (t : ℝ) {v : E3}
    (hv : ‖v‖ = 1) (h : (inner ℝ (b 0) v : ℝ) = 0) : signFeat b t (J v) = -signFeat b t v := by
  obtain ⟨k, hk⟩ := phase_turn hJ hv h
  have e : phase b (J v) + t = phase b v + t + ((1 + 2 * k : ℤ) : ℝ) := by
    rw [hk]; push_cast; ring
  rw [signFeat, e, Int.floor_add_intCast, ← add_assoc, chiR_add_odd, signFeat]

lemma signFeat_neg (t : ℝ) {v : E3} (hv : ‖v‖ = 1) (h : (inner ℝ (b 0) v : ℝ) = 0) :
    signFeat b t (-v) = signFeat b t v := by
  obtain ⟨k, hk⟩ := phase_neg hv h
  have e : phase b (-v) + t = phase b v + t + ((2 * k : ℤ) : ℝ) := by
    rw [hk]; push_cast; ring
  rw [signFeat, e, Int.floor_add_intCast, chiR_add_even, signFeat]

lemma chiR_values (z : ZMod 2) : chiR z = 1 ∨ chiR z = -1 := by
  have h : ∀ z : ZMod 2, chi z = 1 ∨ chi z = -1 := by decide
  rcases h z with h | h
  · left; rw [chiR, h]; norm_num
  · right; rw [chiR, h]; norm_num

lemma measurable_signFeat :
    Measurable fun p : ℝ × S2 => signFeat b p.1 (p.2 : E3) := by
  have h1 : Measurable fun n : ℤ => chiR (n : ZMod 2) := measurable_of_countable _
  have h2 : Measurable fun p : ℝ × S2 => phase b (p.2 : E3) + p.1 :=
    ((measurable_phase b).comp (measurable_subtype_coe.comp measurable_snd)).add measurable_fst
  exact h1.comp (Int.measurable_floor.comp h2)

end Coordinates

lemma measurableSet_equator (e : E3) : MeasurableSet (equator e) :=
  measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const

lemma measurableSet_poles (e : E3) : MeasurableSet (poles e) :=
  (measurableSet_eq_fun measurable_subtype_coe measurable_const).union
    (measurableSet_eq_fun measurable_subtype_coe measurable_const)

lemma disjoint_poles_equator {e : E3} (he : ‖e‖ = 1) : Disjoint (poles e) (equator e) := by
  rw [Set.disjoint_left]
  intro v hv h
  have h1 : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rcases hv with hv | hv
  · rw [equator, mem_ofPred_eq, hv, h1] at h
    exact one_ne_zero h
  · rw [equator, mem_ofPred_eq, hv, inner_neg_right, h1] at h
    norm_num at h

/-! ### The energy formula -/

section Energy

variable (b : OrthonormalBasis (Fin 3) ℝ E3) (μ : Measure S2)

/-- The sign feature cut off to the equator. -/
noncomputable def cutFeat (t : ℝ) (v : S2) : ℝ := (equator (b 0)).indicator
  (fun v : S2 => signFeat b t (v : E3)) v

/-- The mean sign feature. -/
noncomputable def meanFeat (t : ℝ) : ℝ := ∫ v, cutFeat b t v ∂μ

lemma abs_cutFeat_le (t : ℝ) (v : S2) : |cutFeat b t v| ≤ 1 := by
  unfold cutFeat Set.indicator
  split_ifs
  · rcases chiR_values (⌊phase b (v : E3) + t⌋ : ℤ) with h | h <;> simp [signFeat, h]
  · simp

lemma measurable_cutFeat : Measurable fun p : ℝ × S2 => cutFeat b p.1 p.2 := by
  have h : MeasurableSet {p : ℝ × S2 | p.2 ∈ equator (b 0)} :=
    measurable_snd (measurableSet_equator (b 0))
  have := (measurable_signFeat (b := b)).indicator h
  exact this

variable [IsProbabilityMeasure μ]

lemma measurable_meanFeat : StronglyMeasurable (meanFeat b μ) :=
  (measurable_cutFeat b).stronglyMeasurable.integral_prod_right (ν := μ)

lemma abs_meanFeat_le (t : ℝ) : |meanFeat b μ t| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := cutFeat b t)
    (Filter.Eventually.of_forall fun v => abs_cutFeat_le b t v)
  simpa [meanFeat] using this

/-- Pointwise form of the energy formula. -/
lemma lineAngle_cut {x y : S2} (hx : x ∈ poles (b 0) ∨ x ∈ equator (b 0))
    (hy : y ∈ poles (b 0) ∨ y ∈ equator (b 0)) :
    lineAngle (x : E3) (y : E3) =
      Real.pi / 2 * ((equator (b 0)).indicator 1 x + (equator (b 0)).indicator 1 y) -
        Real.pi * 3 / 4 * ((equator (b 0)).indicator 1 x * (equator (b 0)).indicator 1 y) -
        Real.pi / 4 * ∫ t in (0 : ℝ)..1, cutFeat b t x * cutFeat b t y := by
  have hb : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hd := Set.disjoint_left.1 (disjoint_poles_equator hb)
  have pole {v : S2} (hv : v ∈ poles (b 0)) (w : E3) :
      lineAngle (v : E3) w = lineAngle (b 0) w := by
    rcases hv with h | h <;> rw [h]
    rw [lineAngle_neg_left]
  have perp {w : S2} (hw : w ∈ equator (b 0)) : lineAngle (b 0) (w : E3) = Real.pi / 2 := by
    rw [lineAngle, show (inner ℝ (b 0) (w : E3) : ℝ) = 0 from hw, abs_zero, Real.arccos_zero]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have h1 : lineAngle (x : E3) (y : E3) = 0 := by
      rw [pole hx, lineAngle_comm, pole hy, lineAngle_self hb]
    simp [cutFeat, hd hx, hd hy, h1]
  · have h1 : lineAngle (x : E3) (y : E3) = Real.pi / 2 := by rw [pole hx, perp hy]
    simp [cutFeat, hd hx, hy, h1]
  · have h1 : lineAngle (x : E3) (y : E3) = Real.pi / 2 := by
      rw [lineAngle_comm, pole hy, perp hx]
    simp [cutFeat, hd hy, hx, h1]
  · have h1 := planar_formula (y := (x : E3)) (z := (y : E3)) (p := toC b x) (q := toC b y)
      (by rw [norm_toC b hx, norm_S2]) (by rw [norm_toC b hy, norm_S2]) (inner_toC b _ hx).symm
    simp only [cutFeat, indicator_of_mem hx, indicator_of_mem hy, Pi.one_apply, signFeat, phase]
    linarith

end Energy

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

/-- Integration of a pointwise energy identity on a general probability space. -/
lemma average_formula {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {θ : X → X → ℝ} (hθ : Measurable (Function.uncurry θ)) {C : ℝ} (hC : ∀ x y, |θ x y| ≤ C)
    {q : X → ℝ} (mq : Measurable q) (bq : ∀ x, |q x| ≤ 1) {f : ℝ → X → ℝ}
    (mf : Measurable fun p : ℝ × X => f p.1 p.2) (bf : ∀ t x, |f t x| ≤ 1) {P : X → Prop}
    (hP : ∀ᵐ x ∂μ, P x) (a c d : ℝ)
    (h : ∀ x y, P x → P y → θ x y =
      a * (q x + q y) - c * (q x * q y) - d * ∫ t in (0 : ℝ)..1, f t x * f t y) :
    ∫ x, ∫ y, θ x y ∂μ ∂μ = 2 * a * ∫ x, q x ∂μ - c * (∫ x, q x ∂μ) ^ 2 -
      d * ∫ t in (0 : ℝ)..1, (∫ x, f t x ∂μ) ^ 2 := by
  have e1 : ∫ x, ∫ y, θ x y ∂μ ∂μ = ∫ p : X × X, θ p.1 p.2 ∂μ.prod μ :=
    (integral_prod _ (integrable_of_bdd (ν := μ.prod μ) hθ fun p => hC _ _)).symm
  have mG : Measurable fun z : (X × X) × ℝ => f z.2 z.1.1 * f z.2 z.1.2 :=
    (mf.comp (f := fun z : (X × X) × ℝ => (z.2, z.1.1)) (by fun_prop)).mul
      (mf.comp (f := fun z : (X × X) × ℝ => (z.2, z.1.2)) (by fun_prop))
  have bG (z : (X × X) × ℝ) : |f z.2 z.1.1 * f z.2 z.1.2| ≤ 1 :=
    abs_mul_le_one' (bf _ _) (bf _ _)
  have iG := integrable_of_bdd (ν := (μ.prod μ).prod (volume.restrict (Ioc (0 : ℝ) 1))) mG bG
  have e2 : ∫ p : X × X, (∫ t in (0 : ℝ)..1, f t p.1 * f t p.2) ∂μ.prod μ =
      ∫ t in (0 : ℝ)..1, (∫ x, f t x ∂μ) ^ 2 := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap iG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := integral_prod_mul (μ := μ) (ν := μ) (f t) (f t)
    simp only [this, sq]
  have hae : ∀ᵐ p ∂μ.prod μ, θ (p : X × X).1 p.2 = a * (q p.1 + q p.2) - c * (q p.1 * q p.2) -
      d * ∫ t in (0 : ℝ)..1, f t p.1 * f t p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,
      Measure.quasiMeasurePreserving_snd.ae hP] with p h1 h2
    exact h _ _ h1 h2
  have i1 : Integrable (fun p : X × X => q p.1) (μ.prod μ) :=
    integrable_of_bdd (mq.comp measurable_fst) fun p => bq _
  have i2 : Integrable (fun p : X × X => q p.2) (μ.prod μ) :=
    integrable_of_bdd (mq.comp measurable_snd) fun p => bq _
  have i3 : Integrable (fun p : X × X => q p.1 * q p.2) (μ.prod μ) :=
    integrable_of_bdd ((mq.comp measurable_fst).mul (mq.comp measurable_snd)) (C := 1) fun p =>
      abs_mul_le_one' (bq _) (bq _)
  have i4 : Integrable (fun p : X × X => ∫ t in (0 : ℝ)..1, f t p.1 * f t p.2) (μ.prod μ) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact iG.integral_prod_left
  have v1 : ∫ p : X × X, q p.1 ∂μ.prod μ = ∫ x, q x ∂μ := by
    rw [integral_prod _ i1]; simp
  have v2 : ∫ p : X × X, q p.2 ∂μ.prod μ = ∫ x, q x ∂μ := by
    rw [integral_prod _ i2]; simp
  have v3 : ∫ p : X × X, q p.1 * q p.2 ∂μ.prod μ = (∫ x, q x ∂μ) ^ 2 := by
    rw [integral_prod_mul, sq]
  have j1 : Integrable (fun p : X × X => a * (q p.1 + q p.2)) (μ.prod μ) :=
    (i1.add i2).const_mul a
  have j2 : Integrable (fun p : X × X => c * (q p.1 * q p.2)) (μ.prod μ) := i3.const_mul c
  have j3 : Integrable (fun p : X × X => a * (q p.1 + q p.2) - c * (q p.1 * q p.2)) (μ.prod μ) :=
    j1.sub j2
  rw [e1, integral_congr_ae hae, integral_sub j3 (i4.const_mul d), integral_sub j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add i1 i2, v1, v2, v3, e2]
  ring

/-- **Energy formula** for a measure carried by `{e, -e} ∪ e^⊥`. -/
theorem energy_formula (b : OrthonormalBasis (Fin 3) ℝ E3) (μ : Measure S2)
    [IsProbabilityMeasure μ] (h : ∀ᵐ v ∂μ, v ∈ poles (b 0) ∨ v ∈ equator (b 0)) :
    ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ =
      Real.pi * μ.real (equator (b 0)) - Real.pi * 3 / 4 * μ.real (equator (b 0)) ^ 2 -
        Real.pi / 4 * ∫ t in (0 : ℝ)..1, meanFeat b μ t ^ 2 := by
  have mQ := measurableSet_equator (b 0)
  have iq : ∫ v, (equator (b 0)).indicator (1 : S2 → ℝ) v ∂μ = μ.real (equator (b 0)) :=
    integral_indicator_one mQ
  have := average_formula (θ := fun x y : S2 => lineAngle (x : E3) (y : E3)) μ
    measurable_lineAngle_sphere (fun x y => abs_lineAngle_le _ _)
    (q := (equator (b 0)).indicator 1) (measurable_one.indicator mQ)
    (fun v => by simp only [Set.indicator]; split_ifs <;> simp)
    (measurable_cutFeat b) (abs_cutFeat_le b) h _ _ _ fun x y hx hy => lineAngle_cut b hx hy
  rw [iq] at this
  rw [this]
  simp only [meanFeat]
  ring

/-! ### Sufficiency -/

lemma ae_poles_or_equator {μ : Measure S2} [IsProbabilityMeasure μ] {e : E3} (he : ‖e‖ = 1)
    (h : μ.real (poles e) + μ.real (equator e) = 1) :
    ∀ᵐ v ∂μ, v ∈ poles e ∨ v ∈ equator e := by
  have h1 : μ.real (poles e ∪ equator e) = 1 := by
    rw [measureReal_union (disjoint_poles_equator he) (measurableSet_equator e), h]
  have h2 : μ (poles e ∪ equator e)ᶜ = 0 := by
    have := probReal_compl_eq_one_sub (μ := μ)
      ((measurableSet_poles e).union (measurableSet_equator e))
    rw [h1, sub_self] at this
    exact (measureReal_eq_zero_iff).1 this
  exact h2

/-- **Sufficiency** (unconditional): a frame mixture attains the bound `π / 3`. -/
theorem integral_of_isFrameMixture {μ : Measure S2} [IsProbabilityMeasure μ]
    (h : IsFrameMixture μ) :
    ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3 := by
  obtain ⟨e, he, h1, h2, J, hJ, hinv⟩ := h
  obtain ⟨b, rfl⟩ := exists_basis he
  have h0 (t : ℝ) : meanFeat b μ t = 0 := by
    let A : Set E3 := {v | signFeat b t v = 1 ∧ (inner ℝ (b 0) v : ℝ) = 0 ∧ ‖v‖ = 1}
    have mF : Measurable (signFeat b t) := by
      have h1 : Measurable fun n : ℤ => chiR (n : ZMod 2) := measurable_of_countable _
      exact h1.comp (Int.measurable_floor.comp ((measurable_phase b).add_const t))
    have mA : MeasurableSet A :=
      (measurableSet_eq_fun mF measurable_const).inter
        ((measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const).inter
          (measurableSet_eq_fun measurable_norm measurable_const))
    have sA : ∀ v ∈ A, -v ∈ A := fun v hv =>
      ⟨by rw [signFeat_neg t hv.2.2 hv.2.1, hv.1], by rw [inner_neg_right, hv.2.1, neg_zero],
        by rw [norm_neg, hv.2.2]⟩
    have hA := hinv A mA sA
    set P1 : Set S2 := equator (b 0) ∩ {v | J (v : E3) ∈ A}
    set P2 : Set S2 := equator (b 0) ∩ {v | (v : E3) ∈ A}
    have m2 : MeasurableSet P2 := (measurableSet_equator _).inter (measurable_subtype_coe mA)
    have m1 : MeasurableSet P1 := (measurableSet_equator _).inter
      ((J.continuous.measurable.comp measurable_subtype_coe) mA)
    have key : cutFeat b t = fun v => P2.indicator 1 v - P1.indicator (1 : S2 → ℝ) v := by
      funext v
      by_cases hv : v ∈ equator (b 0)
      · have ht := signFeat_turn hJ t (norm_S2 v) hv
        have hJ0 := hJ.inner_eq (v := (v : E3)) hv
        have hJ1 : ‖J (v : E3)‖ = 1 := by rw [J.norm_map, norm_S2]
        have k2 : v ∈ P2 ↔ signFeat b t v = 1 :=
          ⟨fun h => h.2.1, fun h => ⟨hv, h, hv, norm_S2 v⟩⟩
        have k1 : v ∈ P1 ↔ signFeat b t v = -1 := by
          constructor
          · intro h; have := h.2.1; linarith
          · intro h; exact ⟨hv, by rw [ht, h, neg_neg], hJ0, hJ1⟩
        simp only [cutFeat, Set.indicator, hv, ite_true, k1, k2, Pi.one_apply]
        rcases chiR_values (⌊phase b (v : E3) + t⌋ : ℤ) with h | h <;>
          rw [signFeat, h] <;> norm_num
      · have n1 : v ∉ P1 := fun h => hv h.1
        have n2 : v ∉ P2 := fun h => hv h.1
        simp [cutFeat, hv, n1, n2]
    have int1 (P : Set S2) (hP : MeasurableSet P) :
        Integrable (P.indicator (1 : S2 → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hP
    rw [meanFeat, key, integral_sub (int1 _ m2) (int1 _ m1), integral_indicator_one m2,
      integral_indicator_one m1, measureReal_def, measureReal_def, hA, sub_self]
  have hae := ae_poles_or_equator (μ := μ) he (by rw [h1, h2]; norm_num)
  rw [energy_formula b μ hae, h2]
  simp [h0]
  ring

/-! ### Necessity -/

lemma meanFeat_rightCont (b : OrthonormalBasis (Fin 3) ℝ E3) (μ : Measure S2)
    [IsProbabilityMeasure μ] (t : ℝ) : ContinuousWithinAt (meanFeat b μ) (Ioi t) t := by
  refine continuousWithinAt_of_dominated (bound := fun _ => 1)
    (Filter.Eventually.of_forall fun s => ?_)
    (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun v =>
      abs_cutFeat_le b s v) (integrable_const _) (Filter.Eventually.of_forall fun v => ?_)
  · exact ((measurable_cutFeat b).comp measurable_prodMk_left).aestronglyMeasurable
  · have hlt : t < t + (1 - Int.fract (phase b (v : E3) + t)) := by
      linarith [Int.fract_lt_one (phase b (v : E3) + t)]
    have : ∀ᶠ s in nhdsWithin t (Ioi t), cutFeat b s v = cutFeat b t v := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      have hf : ⌊phase b (v : E3) + s⌋ = ⌊phase b (v : E3) + t⌋ := by
        have h1 := Int.floor_add_fract (phase b (v : E3) + t)
        have h2 := Int.fract_nonneg (phase b (v : E3) + t)
        rw [Int.floor_eq_iff]
        constructor <;> linarith [hs.1, hs.2]
      simp only [cutFeat, Set.indicator, signFeat, hf]
    exact (tendsto_const_nhds (x := cutFeat b t v)).congr' (this.mono fun s hs => hs.symm)

lemma meanFeat_add_one (b : OrthonormalBasis (Fin 3) ℝ E3) (μ : Measure S2) (t : ℝ) :
    meanFeat b μ (t + 1) = -meanFeat b μ t := by
  rw [meanFeat, meanFeat, ← integral_neg]
  congr 1
  funext v
  have h : signFeat b (t + 1) (v : E3) = -signFeat b t (v : E3) := by
    have := chiR_add_odd ⌊phase b (v : E3) + t⌋ 0
    rw [mul_zero, add_zero] at this
    rw [signFeat, ← add_assoc, Int.floor_add_one, this, signFeat]
  simp only [cutFeat, Set.indicator, h]
  split_ifs <;> simp

lemma meanFeat_eq_zero {b : OrthonormalBasis (Fin 3) ℝ E3} {μ : Measure S2}
    [IsProbabilityMeasure μ] (h : ∫ t in (0 : ℝ)..1, meanFeat b μ t ^ 2 = 0) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : meanFeat b μ t = 0 := by
  have main : ∀ s, 0 ≤ s → s < 1 → meanFeat b μ s = 0 := by
    intro s hs0 hs1
    have hi : Integrable (fun t => meanFeat b μ t ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      refine integrable_of_bdd ((measurable_meanFeat b μ).measurable.pow_const 2) (C := 1) ?_
      intro t
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_meanFeat_le b μ t)
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hi, Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_Ioc] at h
    by_contra hne
    have hc := meanFeat_rightCont b μ s
    have h2 : ∀ᶠ t in nhdsWithin s (Ioi s), meanFeat b μ t ≠ 0 := hc.eventually_ne hne
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
    have hu' : s < min u 1 := lt_min hu hs1
    have hnull : volume (Ioo s (min u 1)) = 0 := by
      refine measure_mono_null (fun t ht => ?_) h
      intro hcon
      have h3 := hcon ⟨by linarith [ht.1], ht.2.le.trans (min_le_right _ _)⟩
      exact hsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ (by simpa using h3)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  rcases h1.lt_or_eq with h1 | rfl
  · exact main t h0 h1
  · have := meanFeat_add_one b μ 0
    rwa [zero_add, main 0 le_rfl one_pos, neg_zero] at this

section Invariance

variable (b : OrthonormalBasis (Fin 3) ℝ E3)

/-- The line coordinate on the equator, with values in `[0, 2)`. -/
noncomputable def lineCoord (v : E3) : ℝ := 2 * Int.fract (phase b v / 2)

/-- The point of the equator with line coordinate `x`. -/
noncomputable def lineSec (x : ℝ) : E3 :=
  Real.cos (Real.pi / 2 * x) • b 1 + Real.sin (Real.pi / 2 * x) • b 2

lemma measurable_lineCoord : Measurable (lineCoord b) :=
  (measurable_fract.comp ((measurable_phase b).div_const 2)).const_mul 2

lemma lineCoord_mem (v : E3) : 0 ≤ lineCoord b v ∧ lineCoord b v < 2 := by
  have h0 := Int.fract_nonneg (phase b v / 2)
  have h1 := Int.fract_lt_one (phase b v / 2)
  unfold lineCoord
  constructor <;> linarith

variable {b}

lemma lineSec_lineCoord {v : E3} (hv : ‖v‖ = 1) (h : (inner ℝ (b 0) v : ℝ) = 0) :
    lineSec b (lineCoord b v) = v ∨ lineSec b (lineCoord b v) = -v := by
  have hpi := Real.pi_pos
  have hn : ‖toC b v‖ = 1 := by rw [norm_toC b h, hv]
  have hre : Real.cos (toC b v).arg = inner ℝ (b 1) v := by
    rw [Complex.cos_arg (toC_ne_zero hv h), hn, div_one]; rfl
  have him : Real.sin (toC b v).arg = inner ℝ (b 2) v := by
    rw [Complex.sin_arg, hn, div_one]; rfl
  have hv' : v = (inner ℝ (b 1) v : ℝ) • b 1 + (inner ℝ (b 2) v : ℝ) • b 2 := by
    conv_lhs => rw [← b.sum_repr' v]
    simp [Fin.sum_univ_three, h]
  have harg : Real.pi / 2 * lineCoord b v =
      (toC b v).arg - (⌊phase b v / 2⌋ : ℤ) * Real.pi := by
    rw [lineCoord, Int.fract]
    simp only [phase, quarter]
    field_simp
  rw [lineSec, harg, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi, hre, him]
  rcases Int.even_or_odd ⌊phase b v / 2⌋ with h1 | h1
  · left
    rw [h1.neg_one_zpow, one_mul, one_mul]
    exact hv'.symm
  · right
    rw [h1.neg_one_zpow]
    conv_rhs => rw [hv']
    module

lemma mem_iff_lineSec {A : Set E3} (hA : ∀ v ∈ A, -v ∈ A) {v : E3} (hv : ‖v‖ = 1)
    (h : (inner ℝ (b 0) v : ℝ) = 0) : lineSec b (lineCoord b v) ∈ A ↔ v ∈ A := by
  rcases lineSec_lineCoord hv h with h' | h' <;> rw [h']
  exact ⟨fun h => by simpa using hA _ h, hA v⟩

lemma lineCoord_turn {J : E3 ≃ₗᵢ[ℝ] E3} (hJ : IsQuarterTurn (b 0) J) {v : E3} (hv : ‖v‖ = 1)
    (h : (inner ℝ (b 0) v : ℝ) = 0) : lineCoord b (J v) =
      if lineCoord b v < 1 then lineCoord b v + 1 else lineCoord b v - 1 := by
  obtain ⟨k, hk⟩ := phase_turn hJ hv h
  have h0 := Int.fract_nonneg (phase b v / 2)
  have h1 := Int.fract_lt_one (phase b v / 2)
  have h2 := Int.floor_add_fract (phase b v / 2)
  have h3 : phase b (J v) / 2 = phase b v / 2 + 1 / 2 + k := by rw [hk]; ring
  have h4 : lineCoord b (J v) = 2 * Int.fract (phase b v / 2 + 1 / 2) := by
    rw [lineCoord, h3, Int.fract_add_intCast]
  have h5 : lineCoord b v = 2 * Int.fract (phase b v / 2) := rfl
  split_ifs with hlt
  · have : Int.fract (phase b v / 2 + 1 / 2) = Int.fract (phase b v / 2) + 1 / 2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⌊phase b v / 2⌋, by linarith⟩
    rw [h4, h5, this]; ring
  · have : Int.fract (phase b v / 2 + 1 / 2) = Int.fract (phase b v / 2) - 1 / 2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⌊phase b v / 2⌋ + 1, by push_cast; linarith⟩
    rw [h4, h5, this]; ring

/-- For `x ∈ [0, 1]` the sign feature at time `1 - x` detects the arc `[x, x + 1)`. -/
lemma signFeat_eq_arc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (v : E3) :
    signFeat b (1 - x) v = if x ≤ lineCoord b v ∧ lineCoord b v < x + 1 then -1 else 1 := by
  obtain ⟨r0, r2⟩ := lineCoord_mem b v
  have hr : phase b v = lineCoord b v + ((2 * ⌊phase b v / 2⌋ : ℤ) : ℝ) := by
    rw [lineCoord, Int.fract]; push_cast; ring
  have e : phase b v + (1 - x) = lineCoord b v + (1 - x) + ((2 * ⌊phase b v / 2⌋ : ℤ) : ℝ) := by
    linarith
  rw [signFeat, e, Int.floor_add_intCast, chiR_add_even]
  split_ifs with h
  · have : ⌊lineCoord b v + (1 - x)⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h.1, h.2]
    rw [this]; simp [chiR, chi]
  · rcases lt_or_ge (lineCoord b v) x with hx | hx
    · have : ⌊lineCoord b v + (1 - x)⌋ = 0 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; simp [chiR, chi]
    · have hx2 : x + 1 ≤ lineCoord b v := not_lt.1 fun h' => h ⟨hx, h'⟩
      have : ⌊lineCoord b v + (1 - x)⌋ = 2 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [this, h2]; simp [chiR, chi]

/-- The mass of an arc of lines. -/
noncomputable def arcMass (b : OrthonormalBasis (Fin 3) ℝ E3) (μ : Measure S2) (x y : ℝ) : ℝ :=
  μ.real (equator (b 0) ∩ {v | lineCoord b (v : E3) ∈ Ico x y})

variable {μ : Measure S2} [IsProbabilityMeasure μ]

lemma measurableSet_arc (s : Set ℝ) (hs : MeasurableSet s) :
    MeasurableSet (equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ s}) :=
  (measurableSet_equator _).inter (((measurable_lineCoord b).comp measurable_subtype_coe) hs)

lemma arcMass_add {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    arcMass b μ x y + arcMass b μ y z = arcMass b μ x z := by
  rw [arcMass, arcMass, arcMass, ← measureReal_union _ (measurableSet_arc _ measurableSet_Ico),
    ← inter_union_distrib_left]
  · congr 2
    ext v
    exact Set.ext_iff.1 (Ico_union_Ico_eq_Ico hxy hyz) (lineCoord b (v : E3))
  · rw [Set.disjoint_left]
    rintro v ⟨_, h1⟩ ⟨_, h2⟩
    exact absurd h1.2 (not_lt.2 h2.1)

omit [IsProbabilityMeasure μ] in
lemma arcMass_full : arcMass b μ 0 2 = μ.real (equator (b 0)) := by
  rw [arcMass]
  congr 1
  exact inter_eq_left.2 fun v _ => lineCoord_mem b v

/-- Vanishing of the mean sign features: every half-circle of lines has half of the mass. -/
lemma arcMass_half (h : ∫ t in (0 : ℝ)..1, meanFeat b μ t ^ 2 = 0) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : arcMass b μ x (x + 1) = μ.real (equator (b 0)) / 2 := by
  have hz := meanFeat_eq_zero h (t := 1 - x) (by linarith) (by linarith)
  set P := equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico x (x + 1)} with hP
  have mP : MeasurableSet P := measurableSet_arc _ measurableSet_Ico
  have key : cutFeat b (1 - x) = fun v =>
      (equator (b 0)).indicator (1 : S2 → ℝ) v - 2 * P.indicator (1 : S2 → ℝ) v := by
    funext v
    by_cases hv : v ∈ equator (b 0)
    · have : v ∈ P ↔ x ≤ lineCoord b (v : E3) ∧ lineCoord b (v : E3) < x + 1 :=
        ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      simp only [cutFeat, Set.indicator, hv, ite_true, signFeat_eq_arc h0 h1, this,
        Pi.one_apply]
      split_ifs <;> norm_num
    · have n1 : v ∉ P := fun h => hv h.1
      simp [cutFeat, hv, n1]
  have int1 (P : Set S2) (hP : MeasurableSet P) :
      Integrable (P.indicator (1 : S2 → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hP
  rw [meanFeat, key, integral_sub (int1 _ (measurableSet_equator _)) ((int1 _ mP).const_mul 2),
    integral_const_mul, integral_indicator_one (measurableSet_equator _),
    integral_indicator_one mP] at hz
  rw [arcMass, ← hP]
  linarith

/-- Vanishing of the mean sign features gives invariance under quarter turns. -/
theorem invariant_of_meanFeat (h : ∫ t in (0 : ℝ)..1, meanFeat b μ t ^ 2 = 0)
    {J : E3 ≃ₗᵢ[ℝ] E3} (hJ : IsQuarterTurn (b 0) J) {A : Set E3} (mA : MeasurableSet A)
    (hA : ∀ v ∈ A, -v ∈ A) :
    μ (equator (b 0) ∩ {v | J (v : E3) ∈ A}) = μ (equator (b 0) ∩ {v | (v : E3) ∈ A}) := by
  let ν := μ.restrict (equator (b 0))
  let r : S2 → ℝ := fun v => lineCoord b (v : E3)
  let s : S2 → ℝ := fun v => lineCoord b (J (v : E3))
  have mr : Measurable r := (measurable_lineCoord b).comp measurable_subtype_coe
  have ms : Measurable s :=
    (measurable_lineCoord b).comp (J.continuous.measurable.comp measurable_subtype_coe)
  have mσ : Measurable (lineSec b) := by
    unfold lineSec
    exact Continuous.measurable (by fun_prop)
  have half0 := arcMass_half h le_rfl zero_le_one
  have full := arcMass_full (b := b) (μ := μ)
  have a01 := arcMass_add (b := b) (μ := μ) zero_le_one one_le_two
  rw [zero_add] at half0
  have hreal (f : S2 → ℝ) (mf : Measurable f) (a : ℝ) :
      ν.map f (Ici a) = μ (equator (b 0) ∩ {v | a ≤ f v}) := by
    rw [Measure.map_apply mf measurableSet_Ici, Measure.restrict_apply (mf measurableSet_Ici),
      inter_comm]
    rfl
  have hmap : ν.map s = ν.map r := by
    have : IsFiniteMeasure (ν.map s) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_Ici _ _ fun a => ?_
    rw [hreal s ms, hreal r mr, ← measureReal_eq_measureReal_iff]
    have hs (v : S2) (hv : v ∈ equator (b 0)) : s v = if r v < 1 then r v + 1 else r v - 1 :=
      lineCoord_turn hJ (norm_S2 v) hv
    have hrm (v : S2) : 0 ≤ r v ∧ r v < 2 := lineCoord_mem b (v : E3)
    rcases le_total a 0 with ha | ha
    · congr 1
      ext v
      refine and_congr_right fun hv => ?_
      have h1 := hrm v
      have h2 := lineCoord_mem b (J (v : E3))
      exact ⟨fun _ => ha.trans h1.1, fun _ => ha.trans h2.1⟩
    rcases le_total a 1 with ha1 | ha1
    · have e1 : equator (b 0) ∩ {v | a ≤ s v} =
          (equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico 0 1}) ∪
            (equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico (a + 1) 2}) := by
        rw [← inter_union_distrib_left]
        ext v
        refine and_congr_right fun hv => ?_
        have h1 := hrm v
        change a ≤ s v ↔ (0 ≤ r v ∧ r v < 1) ∨ (a + 1 ≤ r v ∧ r v < 2)
        rw [hs v hv]
        split_ifs with hlt
        · exact ⟨fun _ => Or.inl ⟨h1.1, hlt⟩, fun _ => by linarith⟩
        · exact ⟨fun h => Or.inr ⟨by linarith, h1.2⟩, fun h => by
            rcases h with h | h
            · exact absurd h.2 hlt
            · linarith [h.1]⟩
      have e2 : equator (b 0) ∩ {v | a ≤ r v} =
          equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico a 2} := by
        ext v
        exact and_congr_right fun hv => ⟨fun h => ⟨h, (hrm v).2⟩, fun h => h.1⟩
      have hd : Disjoint (equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico 0 1})
          (equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico (a + 1) 2}) := by
        rw [Set.disjoint_left]
        rintro v ⟨_, h1⟩ ⟨_, h2⟩
        linarith [h1.2, h2.1]
      rw [e1, e2, measureReal_union hd (measurableSet_arc _ measurableSet_Ico)]
      change arcMass b μ 0 1 + arcMass b μ (a + 1) 2 = arcMass b μ a 2
      rw [← arcMass_add (by linarith : a ≤ a + 1) (by linarith : a + 1 ≤ 2),
        arcMass_half h ha ha1, half0]
    rcases lt_or_ge a 2 with ha2 | ha2
    · have e1 : equator (b 0) ∩ {v | a ≤ s v} =
          equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico (a - 1) 1} := by
        ext v
        refine and_congr_right fun hv => ?_
        have h1 := hrm v
        change a ≤ s v ↔ (a - 1 ≤ r v ∧ r v < 1)
        rw [hs v hv]
        split_ifs with hlt
        · exact ⟨fun h => ⟨by linarith, hlt⟩, fun h => by linarith [h.1]⟩
        · exact ⟨fun h => by linarith, fun h => absurd h.2 hlt⟩
      have e2 : equator (b 0) ∩ {v | a ≤ r v} =
          equator (b 0) ∩ {v : S2 | lineCoord b (v : E3) ∈ Ico a 2} := by
        ext v
        exact and_congr_right fun hv => ⟨fun h => ⟨h, (hrm v).2⟩, fun h => h.1⟩
      rw [e1, e2]
      change arcMass b μ (a - 1) 1 = arcMass b μ a 2
      have h1 := arcMass_half h (x := a - 1) (by linarith) (by linarith)
      rw [sub_add_cancel] at h1
      have h2 := arcMass_add (b := b) (μ := μ) (by linarith : a - 1 ≤ 1) ha1
      have h3 := arcMass_add (b := b) (μ := μ) ha1 ha2.le
      linarith
    · congr 1
      ext v
      refine and_congr_right fun hv => ?_
      have h1 := hrm v
      have h2 : s v < 2 := (lineCoord_mem b (J (v : E3))).2
      have h3 : ¬ a ≤ s v := by linarith
      have h4 : ¬ a ≤ r v := by linarith [h1.2]
      exact ⟨fun h => absurd h h3, fun h => absurd h h4⟩
  have hT : ν.map s (lineSec b ⁻¹' A) = ν.map r (lineSec b ⁻¹' A) := by rw [hmap]
  rw [Measure.map_apply ms (mσ mA), Measure.map_apply mr (mσ mA),
    Measure.restrict_apply (ms (mσ mA)), Measure.restrict_apply (mr (mσ mA)),
    inter_comm, inter_comm (r ⁻¹' _)] at hT
  have e1 : equator (b 0) ∩ {v : S2 | J (v : E3) ∈ A} =
      equator (b 0) ∩ s ⁻¹' (lineSec b ⁻¹' A) := by
    ext v
    refine and_congr_right fun hv => ?_
    exact (mem_iff_lineSec hA (by rw [J.norm_map, norm_S2]) (hJ.inner_eq hv)).symm
  have e2 : equator (b 0) ∩ {v : S2 | (v : E3) ∈ A} =
      equator (b 0) ∩ r ⁻¹' (lineSec b ⁻¹' A) := by
    ext v
    refine and_congr_right fun hv => ?_
    exact (mem_iff_lineSec hA (norm_S2 v) hv).symm
  rw [e1, e2, hT]

end Invariance

/-- Quarter turns exist about every axis. -/
lemma exists_quarterTurn (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ∃ J : E3 ≃ₗᵢ[ℝ] E3, IsQuarterTurn (b 0) J := by
  have hon := b.orthonormal
  have h01 : (inner ℝ (b 0) (b 1) : ℝ) = 0 := hon.2 (by decide)
  have h02 : (inner ℝ (b 0) (b 2) : ℝ) = 0 := hon.2 (by decide)
  have h12 : (inner ℝ (b 1) (b 2) : ℝ) = 0 := hon.2 (by decide)
  have h : Orthonormal ℝ (Set.univ.domRestrict ![b 0, b 2, -b 1]) := by
    constructor
    · rintro ⟨i, _⟩
      fin_cases i <;> simp [Set.domRestrict]
    · rintro ⟨i, _⟩ ⟨j, _⟩ hij
      have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      fin_cases i <;> fin_cases j <;>
        simp_all [Set.domRestrict]
  obtain ⟨c, hc⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have c0 : c 0 = b 0 := hc 0 (mem_univ _)
  have c1 : c 1 = b 2 := hc 1 (mem_univ _)
  have c2 : c 2 = -b 1 := hc 2 (mem_univ _)
  refine ⟨b.equiv c (Equiv.refl _), ?_, fun v hv => ?_⟩
  · rw [OrthonormalBasis.equiv_apply_basis]; exact c0
  · have hv' : v = (inner ℝ (b 1) v : ℝ) • b 1 + (inner ℝ (b 2) v : ℝ) • b 2 := by
      conv_lhs => rw [← b.sum_repr' v]
      simp [Fin.sum_univ_three, hv]
    have hJ : b.equiv c (Equiv.refl _) v =
        (inner ℝ (b 1) v : ℝ) • b 2 - (inner ℝ (b 2) v : ℝ) • b 1 := by
      conv_lhs => rw [hv']
      rw [map_add, map_smul, map_smul, OrthonormalBasis.equiv_apply_basis,
        OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, Equiv.refl_apply, c1, c2]
      module
    rw [hJ, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm (b 2) v,
      real_inner_comm (b 1) v]
    ring

/-- **Necessity**: under the cyclic inequality with its equality case, every optimal measure is a
frame mixture. -/
theorem isFrameMixture_of_optimal (hF : CyclicInequality) (hS : StrictCyclicInequality)
    (μ : Measure S2) [IsProbabilityMeasure μ]
    (heq : ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3) :
    IsFrameMixture μ := by
  obtain ⟨e, he, hae⟩ := exists_axis_of_optimal hF hS μ heq
  obtain ⟨b, rfl⟩ := exists_basis he
  have hen := energy_formula b μ hae
  rw [heq] at hen
  set p := μ.real (equator (b 0)) with hp
  set S := ∫ t in (0 : ℝ)..1, meanFeat b μ t ^ 2 with hSdef
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hpi := Real.pi_pos
  have h1 : S + 3 * (p - 2 / 3) ^ 2 = 0 := by
    have h2 : Real.pi * (S + 3 * (p - 2 / 3) ^ 2) = 0 := by linear_combination 4 * hen
    exact (mul_eq_zero.1 h2).resolve_left hpi.ne'
  have hS1 : S = 0 := by nlinarith [sq_nonneg (p - 2 / 3)]
  have hp1 : p = 2 / 3 := by
    have : (p - 2 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (p - 2 / 3)]
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  obtain ⟨J, hJ⟩ := exists_quarterTurn b
  refine ⟨b 0, he, ?_, hp1, J, hJ, fun A mA hA => invariant_of_meanFeat hS1 hJ mA hA⟩
  have hu : μ.real (poles (b 0) ∪ equator (b 0)) = 1 := by
    have : μ (poles (b 0) ∪ equator (b 0)) = 1 :=
      mem_ae_iff_prob_eq_one ((measurableSet_poles _).union
      (measurableSet_equator _)) |>.1 hae
    rw [measureReal_def, this, ENNReal.toReal_one]
  rw [measureReal_union (disjoint_poles_equator he) (measurableSet_equator _), ← hp, hp1] at hu
  linarith

/-- **Classification of the optimal measures**, conditional on the cyclic inequality and its
equality case. -/
theorem optimal_iff (hF : CyclicInequality) (hS : StrictCyclicInequality) (μ : Measure S2)
    [IsProbabilityMeasure μ] :
    ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3 ↔ IsFrameMixture μ :=
  ⟨isFrameMixture_of_optimal hF hS μ, integral_of_isFrameMixture⟩

/-- The decomposition `μ = (1/3) δ_e + (2/3) ν` of a frame mixture, as measures on lines, that is,
on antipodally symmetric Borel sets. -/
theorem IsFrameMixture.decomposition {μ : Measure S2} [IsProbabilityMeasure μ]
    (h : IsFrameMixture μ) : ∃ (e : S2) (ν : Measure S2), IsProbabilityMeasure ν ∧
      ν.real (equator e) = 1 ∧
      (∃ J : E3 ≃ₗᵢ[ℝ] E3, IsQuarterTurn e J ∧ ∀ A : Set E3, MeasurableSet A →
        (∀ v ∈ A, -v ∈ A) → ν {v | J (v : E3) ∈ A} = ν {v | (v : E3) ∈ A}) ∧
      ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
        μ.real {v | (v : E3) ∈ A} =
          1 / 3 * (Measure.dirac e).real {v | (v : E3) ∈ A} +
            2 / 3 * ν.real {v | (v : E3) ∈ A} := by
  obtain ⟨e, he, h1, h2, J, hJ, hinv⟩ := h
  have mQ := measurableSet_equator e
  have mP := measurableSet_poles e
  let c : ENNReal := ENNReal.ofReal (3 / 2)
  let ν : Measure S2 := c • μ.restrict (equator e)
  have hν (B : Set S2) (mB : MeasurableSet B) : ν B = c * μ (equator e ∩ B) := by
    rw [smul_apply, Measure.restrict_apply mB, smul_eq_mul, inter_comm]
  have hνr (B : Set S2) (mB : MeasurableSet B) :
      ν.real B = 3 / 2 * μ.real (equator e ∩ B) := by
    rw [measureReal_def, hν B mB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      measureReal_def]
  have hQ : ν.real (equator e) = 1 := by rw [hνr _ mQ, inter_self, h2]; norm_num
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h3 : ν.real univ = 1 := by
      rw [hνr _ MeasurableSet.univ, inter_univ, h2]; norm_num
    rw [measureReal_def] at h3
    exact (ENNReal.toReal_eq_one_iff _).1 h3
  refine ⟨⟨e, by simpa using he⟩, ν, hprob, hQ, ⟨J, hJ, fun A mA hA => ?_⟩, fun A mA hA => ?_⟩
  · have mJ : MeasurableSet {v : S2 | J (v : E3) ∈ A} :=
      (J.continuous.measurable.comp measurable_subtype_coe) mA
    have mB : MeasurableSet {v : S2 | (v : E3) ∈ A} := measurable_subtype_coe mA
    rw [hν _ mJ, hν _ mB, hinv A mA hA]
  · have mB : MeasurableSet {v : S2 | (v : E3) ∈ A} := measurable_subtype_coe mA
    have hae := ae_poles_or_equator (μ := μ) he (by rw [h1, h2]; norm_num)
    have split : μ.real {v : S2 | (v : E3) ∈ A} =
        μ.real (poles e ∩ {v : S2 | (v : E3) ∈ A}) +
          μ.real (equator e ∩ {v : S2 | (v : E3) ∈ A}) := by
      rw [← measureReal_union _ (mQ.inter mB), ← union_inter_distrib_right]
      · refine measureReal_congr ?_
        filter_upwards [hae] with v hv
        exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
      · exact (disjoint_poles_equator he).mono inter_subset_left inter_subset_left
    rw [split, hνr _ mB]
    have hdir : 1 / 3 * (Measure.dirac (⟨e, by simpa using he⟩ : S2)).real
        {v : S2 | (v : E3) ∈ A} = μ.real (poles e ∩ {v : S2 | (v : E3) ∈ A}) := by
      by_cases hA' : e ∈ A
      · have : poles e ∩ {v : S2 | (v : E3) ∈ A} = poles e := by
          refine inter_eq_left.2 fun v hv => ?_
          rcases hv with hv | hv
          · change (v : E3) ∈ A; rw [hv]; exact hA'
          · change (v : E3) ∈ A; rw [hv]; exact hA _ hA'
        rw [this, h1, measureReal_def, Measure.dirac_apply' _ mB]
        simp [hA']
      · have : poles e ∩ {v : S2 | (v : E3) ∈ A} = ∅ := by
          rw [← disjoint_iff_inter_eq_empty, Set.disjoint_left]
          intro v hv (hvA : (v : E3) ∈ A)
          rcases hv with hv | hv
          · rw [hv] at hvA; exact hA' hvA
          · rw [hv] at hvA; exact hA' (by simpa using hA _ hvA)
        rw [this, measureReal_def, Measure.dirac_apply' _ mB]
        simp [hA']
    rw [hdir]; ring

end FejesToth
