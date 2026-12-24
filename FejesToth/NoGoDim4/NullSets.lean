module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Null sets under the cosine
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.NoGo

/-- The cosine pulls null sets back to null sets. -/
theorem volume_cos_preimage {B : Set ℝ} (hB : volume B = 0) : volume {θ | Real.cos θ ∈ B} = 0 := by
  set I := Real.arccos '' (B ∩ Ioo (-1) 1) with hI
  have h1 : volume I = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun t ht => ?_)
      (measure_mono_null inter_subset_left hB)
    exact (Real.differentiableAt_arccos.2 ⟨ht.2.1.ne', ht.2.2.ne⟩).differentiableWithinAt
  have h2 : volume {θ | Real.sin θ = 0} = 0 := by
    have : {θ | Real.sin θ = 0} = range fun n : ℤ => (n : ℝ) * Real.pi := by
      ext θ; simp [Real.sin_eq_zero_iff]
    rw [this]
    exact (countable_range _).measure_zero _
  have h3 (k : ℤ) : volume ((fun θ => 2 * (k : ℝ) * Real.pi + θ) '' I) = 0 := by
    rw [image_add_left, measure_preimage_add]; exact h1
  have h4 (k : ℤ) : volume ((fun θ => 2 * (k : ℝ) * Real.pi - θ) '' I) = 0 := by
    have : (fun θ => 2 * (k : ℝ) * Real.pi - θ) '' I =
        (fun θ => 2 * (k : ℝ) * Real.pi + θ) '' (Neg.neg '' I) := by
      simpa only [sub_eq_add_neg] using
        (image_image (fun θ => 2 * (k : ℝ) * Real.pi + θ) Neg.neg I).symm
    rw [this, image_add_left, measure_preimage_add, image_neg_eq_neg, Measure.measure_neg]
    exact h1
  refine measure_mono_null (fun θ hθ => ?_) (measure_union_null h2
    (measure_union_null (measure_iUnion_null h3) (measure_iUnion_null h4)))
  by_cases hs : Real.sin θ = 0
  · exact Or.inl hs
  right
  have hc : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
    have := Real.cos_sq_add_sin_sq θ
    have h5 : 0 < Real.sin θ ^ 2 := by positivity
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have hm : Real.arccos (Real.cos θ) ∈ I := ⟨_, ⟨hθ, hc⟩, rfl⟩
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 (Real.cos_arccos hc.1.le hc.2.le)
  rcases hk with hk | hk
  · exact Or.inl (mem_iUnion.2 ⟨k, _, hm, hk.symm⟩)
  · exact Or.inr (mem_iUnion.2 ⟨k, _, hm, hk.symm⟩)

end FejesToth.NoGo
