module

public import FejesToth.DiscreteAsymptotic.AxisEquator

/-!
# Angles between raised points

* `cos_add_mul_le`, `arccos_raise_le`: raising two points of a great circle to heights `s` and `t`
  increases their angle `A` by at most `θ |s - t|` as soon as `|s - t| ≤ 2 θ sin A`;
* `lineAngle_triangle`, `lineAngle_le_norm`: the line angle is a metric, bounded by the chord.
-/

@[expose] public section

open InnerProductGeometry

namespace FejesToth.Discrete

/-- The cosine lies below its tangent lines on `[0, π / 2]`. -/
lemma cos_add_le {A d : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (h : A + d ≤ Real.pi / 2) :
    Real.cos (A + d) ≤ Real.cos A - d * Real.sin A := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x)
    (show A < A + d by linarith) Real.continuous_cos.continuousOn fun x _ => Real.hasDerivAt_cos x
  have h1 : Real.sin A ≤ Real.sin c :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [hc.2]) hc.1.le
  rw [eq_div_iff (by linarith)] at he
  have h2 := mul_le_mul_of_nonneg_left h1 hd.le
  linarith

lemma cos_add_mul_le {A B θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (h : A + θ * B ≤ Real.pi / 2) (h1 : B / 2 ≤ θ * Real.sin A) :
    Real.cos (A + θ * B) ≤ Real.cos A + Real.cos B - 1 := by
  have h2 := cos_add_le hA (mul_nonneg hθ hB) h
  have h3 := Real.one_sub_sq_div_two_le_cos (x := B)
  have h4 := mul_le_mul_of_nonneg_left h1 hB
  linarith

/-- The dot product of two raised points. -/
lemma dot_raise_ge (A s t : ℝ) :
    Real.cos A + Real.cos |s - t| - 1 ≤
      Real.cos s * Real.cos t * Real.cos A + Real.sin s * Real.sin t := by
  rw [Real.cos_abs, Real.cos_sub]
  have h1 : Real.cos s * Real.cos t ≤ 1 := by
    have := Real.cos_sq_add_sin_sq s; have := Real.cos_sq_add_sin_sq t
    linarith [sq_nonneg (Real.cos s - Real.cos t), sq_nonneg (Real.sin s),
      sq_nonneg (Real.sin t)]
  have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (Real.cos_le_one A))
  linarith

/-- Raising two points at angle `A` to heights `s` and `t`. -/
lemma arccos_raise_le {A s t θ : ℝ} (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (h1 : |s - t| / 2 ≤ θ * Real.sin A) :
    Real.arccos |Real.cos s * Real.cos t * Real.cos A + Real.sin s * Real.sin t| ≤
      A + θ * |s - t| := by
  rcases le_total (A + θ * |s - t|) (Real.pi / 2) with h | h
  · have h2 := cos_add_mul_le hA (abs_nonneg (s - t)) hθ h h1
    have h3 := (h2.trans (dot_raise_ge A s t)).trans (le_abs_self _)
    have h4 := Real.arccos_le_arccos h3
    rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h4
  · exact (Real.arccos_le_pi_div_two.2 (abs_nonneg _)).trans h

/-- The line angle is at most the angle. -/
lemma lineAngle_le_angle {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : lineAngle x y ≤ angle x y := by
  rw [angle_unit hx hy]; exact Real.arccos_le_arccos (le_abs_self _)

/-- For one of the two signs the line angle is the angle. -/
lemma exists_sign {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lineAngle x y = angle x y ∨ lineAngle x y = angle x (-y) := by
  rcases le_total 0 (inner ℝ x y : ℝ) with h | h
  · left; rw [angle_unit hx hy, lineAngle, abs_of_nonneg h]
  · right
    rw [angle_unit hx (by rwa [norm_neg]), lineAngle, abs_of_nonpos h, inner_neg_right]

/-- Triangle inequality for lines. -/
lemma lineAngle_triangle {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    lineAngle x z ≤ lineAngle x y + lineAngle y z := by
  have hy' : ‖-y‖ = 1 := by rwa [norm_neg]
  have hz' : ‖-z‖ = 1 := by rwa [norm_neg]
  have key {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : lineAngle x w = lineAngle x z) :
      lineAngle x z ≤ angle x v + angle v w := by
    rw [← h]
    exact (lineAngle_le_angle hx hw).trans (angle_le_angle_add_angle _ _ _)
  rcases exists_sign hx hy with h1 | h1 <;> rcases exists_sign hy hz with h2 | h2 <;> rw [h1, h2]
  · exact key hy hz rfl
  · exact key hy hz' (by simp)
  · rw [← angle_neg_neg y z]; exact key hy' hz' (by simp)
  · rw [← angle_neg_neg y (-z), neg_neg]; exact key hy' hz rfl

/-- The chord dominates twice the sine of half the line angle. -/
lemma two_sin_half_le {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2 * Real.sin (lineAngle x y / 2) ≤ ‖x - y‖ := by
  have h2 : |(inner ℝ x y : ℝ)| ≤ 1 := by
    have := abs_real_inner_le_norm x y; rwa [hx, hy, one_mul] at this
  have h3 : Real.cos (lineAngle x y) = |(inner ℝ x y : ℝ)| := by
    rw [lineAngle, Real.cos_arccos (by linarith [abs_nonneg (inner ℝ x y : ℝ)]) h2]
  have h4 : ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by
    rw [norm_sub_sq_real, hx, hy]; ring
  have h5 : 2 - 2 * Real.cos (lineAngle x y) = (2 * Real.sin (lineAngle x y / 2)) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (lineAngle x y / 2)
    have h6 := Real.cos_two_mul (lineAngle x y / 2)
    rw [show 2 * (lineAngle x y / 2) = lineAngle x y by ring] at h6
    rw [h6]; linear_combination -4 * this
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← h5, h4, h3]
  linarith [le_abs_self (inner ℝ x y : ℝ)]

/-- The angle is at most `π / 2` times the chord. -/
lemma lineAngle_le_norm {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lineAngle x y ≤ Real.pi / 2 * ‖x - y‖ := by
  have hp := Real.pi_pos
  have h0 := lineAngle_nonneg x y
  have h1 := lineAngle_le x y
  have h7 := Real.mul_le_sin (x := lineAngle x y / 2) (by linarith) (by linarith)
  have h8 : 2 / Real.pi * lineAngle x y ≤ ‖x - y‖ := by linarith [two_sin_half_le hx hy]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ Real.pi / 2)
  have e : Real.pi / 2 * (2 / Real.pi * lineAngle x y) = lineAngle x y := by field_simp
  linarith

/-- For close unit vectors the angle and the chord almost agree. -/
lemma lineAngle_le_chord {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ ≤ 1) :
    lineAngle x y ≤ (1 + ‖x - y‖) * ‖x - y‖ := by
  have h0 := lineAngle_nonneg x y
  have h1 : lineAngle x y ≤ 2 * ‖x - y‖ := (lineAngle_le_norm hx hy).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _))
  have h2 := two_sin_half_le hx hy
  have hd : 0 ≤ ‖x - y‖ := norm_nonneg _
  set d := ‖x - y‖
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  have h4 := Real.sin_gt_sub_cube (x := lineAngle x y / 2) (by linarith)
  have h5 : lineAngle x y ^ 3 ≤ (2 * d) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h6 : d ^ 3 ≤ d ^ 2 := pow_le_pow_of_le_one hd h (by norm_num)
  linarith [sq_nonneg d]

end FejesToth.Discrete
