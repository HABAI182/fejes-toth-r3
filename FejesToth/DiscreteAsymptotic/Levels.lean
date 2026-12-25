module

public import FejesToth.DiscreteAsymptotic.PairBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Level-by-level counting

Sums over finite sets are written as integrals over cut levels `t ∈ (0, h)`.

* `layer_le`: comparison of two clamped sums from a comparison of the level counts;
* `sep_ge`: a lower bound for `∑ min |Δf| |Δg|` from the numbers of pairs separated by both cuts.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- The part of `v` in `[0, h]`. -/
noncomputable def clamp (v h : ℝ) : ℝ := max (min v h) 0

/-- Indicator of `t < v`. -/
noncomputable def above (t v : ℝ) : ℝ := if t < v then 1 else 0

lemma above_nonneg (t v : ℝ) : 0 ≤ above t v := by unfold above; split_ifs <;> norm_num

lemma above_le_one (t v : ℝ) : above t v ≤ 1 := by unfold above; split_ifs <;> norm_num

lemma measurable_above (v : ℝ) : Measurable fun t => above t v :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma integrable_bdd {h : ℝ} {φ : ℝ → ℝ} (hm : Measurable φ) {C : ℝ} (hC : ∀ t, |φ t| ≤ C) :
    IntegrableOn φ (Ioo 0 h) :=
  Integrable.of_bound hm.aestronglyMeasurable C (.of_forall hC)

lemma integral_above {h : ℝ} (v : ℝ) : ∫ t in Ioo 0 h, above t v = clamp v h := by
  have e : (fun t => above t v) = (Iio v).indicator 1 := by
    ext t; simp [above, indicator_apply]
  rw [e, integral_indicator_one measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
    show Iio v ∩ Ioo 0 h = Ioo 0 (min v h) by ext t; simp; tauto, Real.volume_real_Ioo, clamp,
    sub_zero]

/-- Comparison of integrals outside an exceptional set. -/
lemma integral_le_exc {h m C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) {E : Set ℝ} (hE : MeasurableSet E)
    (hE' : volume E ≠ ⊤) {φ ψ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 h))
    (hψ : IntegrableOn ψ (Ioo 0 h)) (h1 : ∀ t ∈ Ioo 0 h, t ∉ E → φ t ≤ ψ t + m)
    (h2 : ∀ t ∈ Ioo 0 h, φ t ≤ ψ t + m + C) :
    ∫ t in Ioo 0 h, φ t ≤ (∫ t in Ioo 0 h, ψ t) + m * h + C * volume.real E := by
  have hi : IntegrableOn (E.indicator fun _ => C) (Ioo 0 h) :=
    (integrable_const C).indicator hE
  have h3 : ∫ t in Ioo 0 h, φ t ≤ ∫ t in Ioo 0 h, (ψ t + m + E.indicator (fun _ => C) t) := by
    refine setIntegral_mono_on hφ ((hψ.add (integrable_const m)).add hi) measurableSet_Ioo
      fun t ht => ?_
    by_cases hc : t ∈ E
    · rw [indicator_of_mem hc]; exact h2 t ht
    · rw [indicator_of_notMem hc, add_zero]; exact h1 t ht hc
  refine h3.trans ?_
  have i1 : IntegrableOn (fun t => ψ t + m) (Ioo 0 h) := hψ.add (integrable_const m)
  rw [integral_add i1 hi, integral_add hψ (integrable_const m),
    integral_indicator_const _ hE, setIntegral_const, Real.volume_real_Ioo_of_le hh, smul_eq_mul,
    smul_eq_mul, measureReal_restrict_apply hE, sub_zero]
  have : volume.real (E ∩ Ioo 0 h) ≤ volume.real E := measureReal_mono inter_subset_left hE'
  nlinarith

section

variable {α β : Type*}

/-- The number of points of `I` above the level `t`. -/
noncomputable def cnt (I : Finset α) (f : α → ℝ) (t : ℝ) : ℝ := ∑ a ∈ I, above t (f a)

lemma cnt_nonneg (I : Finset α) (f : α → ℝ) (t : ℝ) : 0 ≤ cnt I f t :=
  Finset.sum_nonneg fun _ _ => above_nonneg _ _

lemma cnt_le (I : Finset α) (f : α → ℝ) (t : ℝ) : cnt I f t ≤ I.card := by
  refine (Finset.sum_le_sum fun a _ => above_le_one t (f a)).trans ?_
  simp

lemma measurable_cnt (I : Finset α) (f : α → ℝ) : Measurable (cnt I f) :=
  Finset.measurable_sum _ fun a _ => measurable_above (f a)

lemma integrable_cnt (I : Finset α) (f : α → ℝ) (h : ℝ) : IntegrableOn (cnt I f) (Ioo 0 h) :=
  integrable_bdd (measurable_cnt I f) (C := I.card) fun t => by
    rw [abs_of_nonneg (cnt_nonneg I f t)]; exact cnt_le I f t

lemma integral_cnt (I : Finset α) (f : α → ℝ) (h : ℝ) :
    ∫ t in Ioo 0 h, cnt I f t = ∑ a ∈ I, clamp (f a) h := by
  unfold cnt
  rw [integral_finsetSum _ fun a _ => integrable_bdd (measurable_above (f a)) (C := 1) fun t => by
    rw [abs_of_nonneg (above_nonneg _ _)]; exact above_le_one _ _]
  exact Finset.sum_congr rfl fun a _ => integral_above _

/-- Comparison of clamped sums from a comparison of level counts. -/
lemma layer_le {I : Finset α} {J : Finset β} {f : α → ℝ} {g : β → ℝ} {h m C : ℝ} (hh : 0 ≤ h)
    (hC : 0 ≤ C) {E : Set ℝ} (hE : MeasurableSet E) (hE' : volume E ≠ ⊤)
    (h1 : ∀ t ∈ Ioo 0 h, t ∉ E → cnt I f t ≤ cnt J g t + m) (hm : 0 ≤ m) (hI : (I.card : ℝ) ≤ C) :
    ∑ a ∈ I, clamp (f a) h ≤ ∑ b ∈ J, clamp (g b) h + m * h + C * volume.real E := by
  rw [← integral_cnt, ← integral_cnt]
  refine integral_le_exc hh hC hE hE' (integrable_cnt _ _ _) (integrable_cnt _ _ _) h1 fun t _ => ?_
  linarith [cnt_le I f t, cnt_nonneg J g t]

/-! ### Pairs separated by two cuts -/

/-- The four quadrant counts. -/
noncomputable def quad (I : Finset α) (f g : α → ℝ) (t : ℝ) : ℝ :=
  (∑ a ∈ I, above t (f a) * above t (g a)) *
      (∑ a ∈ I, (1 - above t (f a)) * (1 - above t (g a))) +
    (∑ a ∈ I, above t (f a) * (1 - above t (g a))) *
      (∑ a ∈ I, (1 - above t (f a)) * above t (g a))

/-- The indicator that a pair is separated by both cuts at level `t`. -/
noncomputable def sepInd (v w v' w' t : ℝ) : ℝ :=
  |above t v - above t w| * |above t v' - above t w'|

lemma abs_above_sub (v w t : ℝ) :
    |above t v - above t w| = above t (max v w) - above t (min v w) := by
  unfold above
  rcases le_total v w with h | h <;> simp only [max_eq_left h, max_eq_right h, min_eq_left h,
    min_eq_right h] <;> split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num

lemma sepInd_nonneg (v w v' w' t : ℝ) : 0 ≤ sepInd v w v' w' t := by unfold sepInd; positivity

lemma abs_above_sub_le (v w t : ℝ) : |above t v - above t w| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [above_nonneg t v, above_nonneg t w, above_le_one t v, above_le_one t w]

lemma measurable_abs_sub (v w : ℝ) : Measurable fun t => |above t v - above t w| :=
  continuous_abs.measurable.comp ((measurable_above v).sub (measurable_above w))

lemma measurable_sepInd (v w v' w' : ℝ) : Measurable (sepInd v w v' w') :=
  (measurable_abs_sub v w).mul (measurable_abs_sub v' w')

lemma integrable_sepInd (v w v' w' h : ℝ) : IntegrableOn (sepInd v w v' w') (Ioo 0 h) :=
  integrable_bdd (measurable_sepInd _ _ _ _) (C := 1) fun t => by
    rw [abs_of_nonneg (sepInd_nonneg _ _ _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_above_sub_le _ _ _)).trans
      (abs_above_sub_le _ _ _)

lemma clamp_sub_le {a b h : ℝ} (hab : a ≤ b) : clamp b h - clamp a h ≤ b - a := by
  have h1 : min b h ≤ min a h + (b - a) := by
    rcases min_cases a h with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · linarith [min_le_left b h]
    · linarith [min_le_right b h]
  have h2 : clamp b h ≤ clamp a h + (b - a) := by
    refine max_le (h1.trans ?_) ?_
    · linarith [show min a h ≤ clamp a h from le_max_left _ _]
    · linarith [show 0 ≤ clamp a h from le_max_right _ _]
  linarith

lemma integral_abs_above {h : ℝ} (v w : ℝ) :
    ∫ t in Ioo 0 h, |above t v - above t w| ≤ |v - w| := by
  simp_rw [abs_above_sub]
  have hi (u : ℝ) : IntegrableOn (fun t => above t u) (Ioo 0 h) :=
    integrable_bdd (measurable_above u) (C := 1) fun t => by
      rw [abs_of_nonneg (above_nonneg _ _)]; exact above_le_one _ _
  rw [integral_sub (hi _) (hi _), integral_above, integral_above, ← max_sub_min_eq_abs]
  have := clamp_sub_le (h := h) (min_le_max (a := v) (b := w))
  rwa [max_comm w v, min_comm w v]

lemma integral_sepInd {h : ℝ} (v w v' w' : ℝ) :
    ∫ t in Ioo 0 h, sepInd v w v' w' t ≤ min |v - w| |v' - w'| := by
  have hi (v w : ℝ) : IntegrableOn (fun t => |above t v - above t w|) (Ioo 0 h) :=
    integrable_bdd (measurable_abs_sub v w) (C := 1) fun t => by
      rw [abs_abs]; exact abs_above_sub_le _ _ _
  refine le_min ?_ ?_
  · refine (integral_mono (integrable_sepInd _ _ _ _ _) (hi v w) fun t => ?_).trans
      (integral_abs_above v w)
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_above_sub_le _ _ _)
  · refine (integral_mono (integrable_sepInd _ _ _ _ _) (hi v' w') fun t => ?_).trans
      (integral_abs_above v' w')
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_above_sub_le _ _ _)

lemma sum_sepInd (I : Finset α) (f g : α → ℝ) (t : ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, sepInd (f a) (f b) (g a) (g b) t = 2 * quad I f g t := by
  have e (a b : α) : sepInd (f a) (f b) (g a) (g b) t =
      above t (f a) * above t (g a) * ((1 - above t (f b)) * (1 - above t (g b))) +
      (1 - above t (f a)) * (1 - above t (g a)) * (above t (f b) * above t (g b)) +
      above t (f a) * (1 - above t (g a)) * ((1 - above t (f b)) * above t (g b)) +
      (1 - above t (f a)) * above t (g a) * (above t (f b) * (1 - above t (g b))) := by
    unfold sepInd above
    split_ifs <;> norm_num
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  rw [quad]; ring

/-- **Separated pairs.** A lower bound `ψ` for the sum of the quadrant products over finitely many
sign patterns gives a lower bound for the sum of `w`. -/
lemma sep_ge {κ : Type*} (S : Finset κ) (I : Finset α) (f g : κ → α → ℝ) (w : α → α → ℝ)
    (hw : ∀ s ∈ S, ∀ a b, min |f s a - f s b| |g s a - g s b| ≤ w a b) {h C : ℝ} (hh : 0 ≤ h)
    (hC : 0 ≤ C) {E : Set ℝ} (hE : MeasurableSet E) (hE' : volume E ≠ ⊤) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioo 0 h)) (hψC : ∀ t ∈ Ioo 0 h, ψ t ≤ C)
    (h1 : ∀ t ∈ Ioo 0 h, t ∉ E → ψ t ≤ ∑ s ∈ S, 2 * quad I (f s) (g s) t) :
    ∫ t in Ioo 0 h, ψ t ≤ S.card * ∑ a ∈ I, ∑ b ∈ I, w a b + C * volume.real E := by
  simp_rw [← sum_sepInd] at h1
  have hi : IntegrableOn (fun t => ∑ s ∈ S, ∑ a ∈ I, ∑ b ∈ I,
      sepInd (f s a) (f s b) (g s a) (g s b) t) (Ioo 0 h) :=
    integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_sepInd _ _ _ _ _
  have h2 := integral_le_exc (m := 0) hh hC hE hE' hψ hi (fun t ht hc => by
    rw [add_zero]; exact h1 t ht hc) fun t ht => by
      have : 0 ≤ ∑ s ∈ S, ∑ a ∈ I, ∑ b ∈ I, sepInd (f s a) (f s b) (g s a) (g s b) t :=
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          sepInd_nonneg _ _ _ _ _
      linarith [hψC t ht]
  refine h2.trans ?_
  rw [zero_mul, add_zero]
  refine add_le_add ?_ le_rfl
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => integrable_sepInd _ _ _ _ _, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => integrable_sepInd _ _ _ _ _]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_sepInd _ _ _ _ _]
  exact Finset.sum_le_sum fun b _ => (integral_sepInd _ _ _ _).trans (hw s hs a b)

end

end FejesToth.Discrete
