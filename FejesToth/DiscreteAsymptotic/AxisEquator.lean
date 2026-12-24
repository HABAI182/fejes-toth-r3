module

public import FejesToth.DiscreteAsymptotic.Dichotomy
public import FejesToth.DiscreteAsymptotic.ThreeCircles
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# An axis and its equator

* `axis_equator`: the exact discrete bound, for every `M`, for families contained in `{±e} ∪ e^⊥`;
* `lineAngle_heights_le`: raising two points of the equator to signed heights `s` and `t` increases
  their angle by at most `|s - t|`.
-/

@[expose] public section

open InnerProductGeometry

namespace FejesToth.Discrete

/-- **The extremal family**: the discrete bound for families on an axis and its equator. -/
theorem axis_equator {M : ℕ} {e : E3} (he : ‖e‖ = 1) (x : Fin M → E3) (hx : ∀ a, ‖x a‖ = 1)
    (h : ∀ a, x a = e ∨ x a = -e ∨ (inner ℝ e (x a) : ℝ) = 0) :
    ∑ a, ∑ c, lineAngle (x a) (x c) ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  obtain ⟨b, rfl⟩ := exists_basis he
  have h01 : (inner ℝ (b 1) (b 0) : ℝ) = 0 := b.orthonormal.2 (by decide)
  refine three_circles_frame b x hx fun a => ?_
  rcases h a with h | h | h
  · exact ⟨1, by rw [h, h01]⟩
  · exact ⟨1, by rw [h, inner_neg_right, h01, neg_zero]⟩
  · exact ⟨0, h⟩

/-- The point at height `s` above the equatorial direction `a`. -/
noncomputable def lift (e a : E3) (s : ℝ) : E3 := Real.cos s • a + Real.sin s • e

lemma inner_lift {e a b : E3} (he : ‖e‖ = 1) (ha : (inner ℝ a e : ℝ) = 0)
    (hb : (inner ℝ b e : ℝ) = 0) (s t : ℝ) : (inner ℝ (lift e a s) (lift e b t) : ℝ) =
      Real.cos s * Real.cos t * inner ℝ a b + Real.sin s * Real.sin t := by
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [lift, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ha, hee, real_inner_comm b e ▸ hb]
  ring

lemma norm_lift {e a : E3} (he : ‖e‖ = 1) (hn : ‖a‖ = 1) (ha : (inner ℝ a e : ℝ) = 0) (s : ℝ) :
    ‖lift e a s‖ = 1 := by
  have h := inner_lift he ha ha s s
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn] at h
  have h1 : ‖lift e a s‖ ^ 2 = 1 := by
    rw [h]; linear_combination Real.sin_sq_add_cos_sq s
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

lemma angle_unit {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    angle a b = Real.arccos (inner ℝ a b) := by simp [angle, ha, hb]

/-- Signed heights: the gain over the equatorial angle is at most the difference of heights. -/
theorem lineAngle_heights_le {e a b : E3} (he : ‖e‖ = 1) (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (ha : (inner ℝ a e : ℝ) = 0) (hb : (inner ℝ b e : ℝ) = 0) (hab : 0 ≤ (inner ℝ a b : ℝ))
    {s t : ℝ} (hst : |s - t| ≤ Real.pi) :
    lineAngle (lift e a s) (lift e b t) ≤ lineAngle a b + |s - t| := by
  have n1 := norm_lift he ha1 ha s
  have n2 := norm_lift he hb1 hb s
  have n3 := norm_lift he hb1 hb t
  have hbb : (inner ℝ b b : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hb1, one_pow]
  have h1 : lineAngle (lift e a s) (lift e b t) ≤ angle (lift e a s) (lift e b t) := by
    rw [angle_unit n1 n3]; exact Real.arccos_le_arccos (le_abs_self _)
  have h2 := angle_le_angle_add_angle (lift e a s) (lift e b s) (lift e b t)
  have h3 : angle (lift e a s) (lift e b s) ≤ lineAngle a b := by
    rw [angle_unit n1 n2, lineAngle, abs_of_nonneg hab, inner_lift he ha hb]
    refine Real.arccos_le_arccos ?_
    have h4 : (inner ℝ a b : ℝ) ≤ 1 := by
      have := real_inner_le_norm a b; rwa [ha1, hb1, one_mul] at this
    have h5 := mul_nonneg (sq_nonneg (Real.sin s)) (sub_nonneg.2 h4)
    have h6 := Real.sin_sq_add_cos_sq s
    have e1 : Real.cos s * Real.cos s * inner ℝ a b + Real.sin s * Real.sin s - inner ℝ a b =
        Real.sin s ^ 2 * (1 - inner ℝ a b) := by linear_combination (inner ℝ a b : ℝ) * h6
    linarith
  have h4 : angle (lift e b s) (lift e b t) = |s - t| := by
    rw [angle_unit n2 n3, inner_lift he hb hb, hbb, mul_one, ← Real.cos_sub, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) hst]
  linarith

end FejesToth.Discrete
