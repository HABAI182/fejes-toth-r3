module

public import FejesToth.DiscreteAsymptotic.Trig
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The random three-cell partition

Three independent uniform cuts `τ 0, τ 1, τ 2 ∈ (-1/2, 1/2)`, one for each pair of coordinate axes
(indexed by the opposite axis), split a set of unit vectors into three cells.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- The cut `t` lies strictly between `0` and `v`. -/
def Flip (v t : ℝ) : Prop := (0 < t ∧ t < v) ∨ (v < t ∧ t < 0)

/-- The law of one cut. -/
noncomputable def cutLaw : Measure ℝ := volume.restrict (Ioo (-(1 / 2)) (1 / 2))

instance : IsProbabilityMeasure cutLaw := ⟨by simp [cutLaw]; norm_num⟩

/-- The law of the three cuts. -/
noncomputable def cubeLaw : Measure (Fin 3 → ℝ) := Measure.pi fun _ => cutLaw

instance : IsProbabilityMeasure cubeLaw := by unfold cubeLaw; infer_instance

lemma cutLaw_real_le {s : Set ℝ} {a b : ℝ} (hab : a ≤ b) (h : s ⊆ Icc a b) :
    cutLaw.real s ≤ b - a := by
  have h1 : cutLaw s ≤ volume (Icc a b) :=
    (measure_mono h).trans (Measure.restrict_apply_le _ _)
  rw [Real.volume_Icc] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h1

lemma le_cutLaw_real {s : Set ℝ} {a b : ℝ} (ha : -(1 / 2) ≤ a) (hb : b ≤ 1 / 2)
    (h : ∀ t ∈ Ioo a b, t ≠ 0 → t ∈ s) : b - a ≤ cutLaw.real s := by
  have h1 : volume (Ioo a b) ≤ cutLaw s := by
    have e : volume (Ioo a b) = cutLaw (Ioo a b \ {0}) := by
      have h0 : volume (Ioo a b \ {(0 : ℝ)}) = volume (Ioo a b) := measure_sdiff_null (by simp)
      rw [cutLaw, Measure.restrict_apply (measurableSet_Ioo.diff (measurableSet_singleton _)),
        inter_eq_left.2, h0]
      exact sdiff_subset.trans (Ioo_subset_Ioo ha hb)
    rw [e]
    exact measure_mono fun t ht => h t ht.1 ht.2
  rw [Real.volume_Ioo] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

lemma measurableSet_flip (v : ℝ) : MeasurableSet {t | Flip v t} :=
  measurableSet_Ioo.union measurableSet_Ioo

lemma flip_prob_le (v : ℝ) : cutLaw.real {t | Flip v t} ≤ |v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    refine (cutLaw_real_le h fun t ht => ?_).trans_eq (sub_zero v)
    rcases ht with ht | ht
    · exact ⟨ht.1.le, ht.2.le⟩
    · linarith [ht.1, ht.2]
  · rw [abs_of_nonpos h]
    refine (cutLaw_real_le h fun t ht => ?_).trans_eq (zero_sub v)
    rcases ht with ht | ht
    · linarith [ht.1, ht.2]
    · exact ⟨ht.1.le, ht.2.le⟩

/-- Exactly one of two points is flipped. -/
def Sep (v w t : ℝ) : Prop := (Flip v t ∧ ¬Flip w t) ∨ (Flip w t ∧ ¬Flip v t)

lemma measurableSet_sep (v w : ℝ) : MeasurableSet {t | Sep v w t} :=
  ((measurableSet_flip v).inter (measurableSet_flip w).compl).union
    ((measurableSet_flip w).inter (measurableSet_flip v).compl)

lemma sep_mem {v w t : ℝ} (h : Sep v w t) : min v w ≤ t ∧ t ≤ max v w := by
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
  · exact ⟨min_le_iff.2 (Or.inr (by by_contra! h; exact h2 (Or.inl ⟨h1.1, h⟩))),
      le_max_iff.2 (Or.inl h1.2.le)⟩
  · exact ⟨min_le_iff.2 (Or.inl h1.1.le),
      le_max_iff.2 (Or.inr (by by_contra! h; exact h2 (Or.inr ⟨h, h1.2⟩)))⟩
  · exact ⟨min_le_iff.2 (Or.inl (by by_contra! h; exact h2 (Or.inl ⟨h1.1, h⟩))),
      le_max_iff.2 (Or.inr h1.2.le)⟩
  · exact ⟨min_le_iff.2 (Or.inr h1.1.le),
      le_max_iff.2 (Or.inl (by by_contra! h; exact h2 (Or.inr ⟨h, h1.2⟩)))⟩

lemma sep_of_mem {v w t : ℝ} (h0 : t ≠ 0) (h1 : min v w < t) (h2 : t < max v w) :
    Sep v w t := by
  unfold Sep Flip
  rcases le_total v w with h | h <;> rcases lt_or_gt_of_ne h0 with h3 | h3 <;>
    simp only [min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h] at h1 h2 <;> grind

lemma sep_prob {v w : ℝ} (hv : |v| ≤ 1 / 2) (hw : |w| ≤ 1 / 2) :
    cutLaw.real {t | Sep v w t} = |v - w| := by
  have e : |v - w| = max v w - min v w := by rw [max_sub_min_eq_abs, abs_sub_comm]
  rw [e]
  apply le_antisymm
  · exact cutLaw_real_le (min_le_max) fun t ht => sep_mem ht
  · exact le_cutLaw_real (le_min (abs_le.1 hv).1 (abs_le.1 hw).1)
      (max_le (abs_le.1 hv).2 (abs_le.1 hw).2) fun t ht h0 => sep_of_mem h0 ht.1 ht.2

lemma agree_prob {v w : ℝ} (hv : |v| ≤ 1 / 2) (hw : |w| ≤ 1 / 2) :
    cutLaw.real {t | ¬Sep v w t} = 1 - |v - w| := by
  rw [← sep_prob hv hw]
  exact probReal_compl_eq_one_sub (measurableSet_sep v w)

/-- Two different cuts are independent. -/
lemma cube_box {a b : Fin 3} (hab : a ≠ b) (s t : Set ℝ) :
    cubeLaw.real {τ | τ a ∈ s ∧ τ b ∈ t} = cutLaw.real s * cutLaw.real t := by
  have e : {τ : Fin 3 → ℝ | τ a ∈ s ∧ τ b ∈ t} =
      Set.pi univ fun k => if k = a then s else if k = b then t else univ := by
    ext τ
    simp only [mem_ofPred_eq, mem_pi, mem_univ, true_imp_iff]
    constructor
    · rintro ⟨h1, h2⟩ k
      split_ifs with h h'
      · rwa [h]
      · rwa [h']
      · trivial
    · intro h
      refine ⟨by simpa using h a, by simpa [hab.symm] using h b⟩
  rw [e, cubeLaw, measureReal_def, Measure.pi_pi, Fin.prod_univ_three, measureReal_def,
    measureReal_def, ← ENNReal.toReal_mul]
  congr 1
  fin_cases a <;> fin_cases b <;> simp_all [mul_comm]

lemma cube_slab (a : Fin 3) (s : Set ℝ) : cubeLaw.real {τ | τ a ∈ s} = cutLaw.real s := by
  have hab : a ≠ a + 1 := by fin_cases a <;> decide
  have := cube_box hab s univ
  simpa using this

end FejesToth.Discrete
