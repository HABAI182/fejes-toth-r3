module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-!
# The one-dimensional energy inequality

`|x - y|` is of negative type on the line: `∑ p, ∑ q, w p * w q * |x p - x q| ≤ 0` if `∑ w = 0`.
For two finite clusters this compares the distances inside the clusters with those across.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace FejesToth.Discrete

/-- The step function jumping at `x`. -/
noncomputable def step (x t : ℝ) : ℝ := if x ≤ t then 1 else 0

lemma step_sq (x t : ℝ) : step x t ^ 2 = step x t := by unfold step; split_ifs <;> simp

lemma step_sub_sq (x y t : ℝ) :
    (step x t - step y t) ^ 2 = (Ico (min x y) (max x y)).indicator (fun _ => (1 : ℝ)) t := by
  unfold step Set.indicator
  rcases le_total x y with h | h <;> simp only [h, min_eq_left, min_eq_right, max_eq_left,
    max_eq_right, Set.mem_Ico] <;> split_ifs <;> first | (exfalso; grind) | norm_num

lemma integrable_step_sub_sq (x y : ℝ) : Integrable fun t => (step x t - step y t) ^ 2 := by
  simp_rw [step_sub_sq]
  exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))

lemma abs_sub_eq_integral (x y : ℝ) : |x - y| = ∫ t, (step x t - step y t) ^ 2 := by
  simp_rw [step_sub_sq]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]

/-- The distance on the line is of negative type. -/
theorem negative_type {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∑ p, w p = 0) :
    ∑ p, ∑ q, w p * w q * |x p - x q| ≤ 0 := by
  have hi (p q : ι) : Integrable fun t => w p * w q * (step (x p) t - step (x q) t) ^ 2 :=
    (integrable_step_sub_sq _ _).const_mul _
  have e : ∑ p, ∑ q, w p * w q * |x p - x q| =
      ∫ t, ∑ p, ∑ q, w p * w q * (step (x p) t - step (x q) t) ^ 2 := by
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => hi p q]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, abs_sub_eq_integral]
  rw [e]
  refine integral_nonpos fun t => ?_
  have h1 : ∑ p, ∑ q, w p * w q * (step (x p) t - step (x q) t) ^ 2 =
      -2 * (∑ p, w p * step (x p) t) ^ 2 := by
    have h2 (p q : ι) : w p * w q * (step (x p) t - step (x q) t) ^ 2 =
        w p * step (x p) t * w q + w p * (w q * step (x q) t) -
          2 * (w p * step (x p) t * (w q * step (x q) t)) := by
      linear_combination w p * w q * step_sq (x p) t + w p * w q * step_sq (x q) t
    simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw]
    ring
  change ∑ p, ∑ q, w p * w q * (step (x p) t - step (x q) t) ^ 2 ≤ 0
  rw [h1]
  linarith [sq_nonneg (∑ p, w p * step (x p) t)]

/-- Distances inside two clusters on the line are controlled by the distances across. -/
theorem cluster_energy {α β : Type*} [Fintype α] [Fintype β] (a : α → ℝ) (c : β → ℝ) :
    (Fintype.card β : ℝ) ^ 2 * ∑ p, ∑ q, |a p - a q| +
      (Fintype.card α : ℝ) ^ 2 * ∑ p, ∑ q, |c p - c q| ≤
    2 * ((Fintype.card α : ℝ) * Fintype.card β) * ∑ p, ∑ q, |a p - c q| := by
  have h := negative_type (ι := α ⊕ β)
    (Sum.elim (fun _ => (Fintype.card β : ℝ)) fun _ => -(Fintype.card α : ℝ)) (Sum.elim a c)
    (by simp; ring)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] at h
  have h1 : ∑ p : β, ∑ q : α, -(Fintype.card α : ℝ) * (Fintype.card β : ℝ) * |c p - a q| =
      ∑ p : α, ∑ q : β, (Fintype.card β : ℝ) * -(Fintype.card α : ℝ) * |a p - c q| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [abs_sub_comm]; ring
  rw [h1] at h
  simp only [← Finset.mul_sum] at h
  linarith

end FejesToth.Discrete
