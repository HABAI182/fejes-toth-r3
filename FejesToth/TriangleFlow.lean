module

public import FejesToth.SphericalTrig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Ordinary spherical triangles and their variations

* `Sph`: a spherical triangle with sides `a, b, c` and angles `A, B, C` in `(0, π)`;
* the sine law, the five-part formulas and the dual law of cosines;
* `Sph.hasDerivAt_A`: the variation of an angle when the sides vary;
* `exists_unit`: every such triangle with `a, b ≤ π / 2` comes from three unit vectors.
-/

@[expose] public section

namespace FejesToth

open Real

/-- A nondegenerate spherical triangle. -/
structure Sph (a b c A B C : ℝ) : Prop where
  a0 : 0 < a
  a1 : a < π
  b0 : 0 < b
  b1 : b < π
  c0 : 0 < c
  c1 : c < π
  A0 : 0 < A
  A1 : A < π
  B0 : 0 < B
  B1 : B < π
  C0 : 0 < C
  C1 : C < π
  cosA : sin b * sin c * cos A = cos a - cos b * cos c
  cosB : sin a * sin c * cos B = cos b - cos a * cos c
  cosC : sin a * sin b * cos C = cos c - cos a * cos b

/-- The angle opposite to `a` in the triangle with sides `a, b, c`. -/
noncomputable def ang (a b c : ℝ) : ℝ := arccos ((cos a - cos b * cos c) / (sin b * sin c))

lemma ang_comm (a b c : ℝ) : ang a b c = ang a c b := by
  rw [ang, ang, mul_comm (cos b), mul_comm (sin b)]

namespace Sph

variable {a b c A B C : ℝ}

lemma swap12 (h : Sph a b c A B C) : Sph b a c B A C :=
  ⟨h.b0, h.b1, h.a0, h.a1, h.c0, h.c1, h.B0, h.B1, h.A0, h.A1, h.C0, h.C1, h.cosB, h.cosA,
    by linear_combination h.cosC⟩

lemma swap23 (h : Sph a b c A B C) : Sph a c b A C B :=
  ⟨h.a0, h.a1, h.c0, h.c1, h.b0, h.b1, h.A0, h.A1, h.C0, h.C1, h.B0, h.B1,
    by linear_combination h.cosA, h.cosC, h.cosB⟩

lemma sa (h : Sph a b c A B C) : 0 < sin a := sin_pos_of_pos_of_lt_pi h.a0 h.a1
lemma sb (h : Sph a b c A B C) : 0 < sin b := h.swap12.sa
lemma sc (h : Sph a b c A B C) : 0 < sin c := h.swap23.sb
lemma sA (h : Sph a b c A B C) : 0 < sin A := sin_pos_of_pos_of_lt_pi h.A0 h.A1
lemma sB (h : Sph a b c A B C) : 0 < sin B := h.swap12.sA
lemma sC (h : Sph a b c A B C) : 0 < sin C := h.swap23.sB

/-- The Gram determinant. -/
lemma gram (h : Sph a b c A B C) : (sin A * sin b * sin c) ^ 2 =
    1 - cos a ^ 2 - cos b ^ 2 - cos c ^ 2 + 2 * cos a * cos b * cos c := by
  have h1 : (sin b * sin c * cos A) ^ 2 = (cos a - cos b * cos c) ^ 2 := by rw [h.cosA]
  have e := sin_sq_add_cos_sq A
  have eb := sin_sq_add_cos_sq b
  have ec := sin_sq_add_cos_sq c
  linear_combination (sin b * sin c) ^ 2 * e - h1 + (sin c) ^ 2 * eb + (1 - cos b ^ 2) * ec

/-- The sine law. -/
lemma sine_law (h : Sph a b c A B C) : sin A * sin b = sin B * sin a := by
  have h1 := h.gram
  have h2 := h.swap12.gram
  have h3 : (sin A * sin b * sin c) ^ 2 = (sin B * sin a * sin c) ^ 2 := by
    rw [h1, h2]; ring
  have := h.sa; have := h.sb; have := h.sc; have := h.sA; have := h.sB
  have h4 := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h3
  exact mul_right_cancel₀ h.sc.ne' h4

lemma sine_law' (h : Sph a b c A B C) : sin A * sin c = sin C * sin a := h.swap23.sine_law

/-- The five-part formula. -/
lemma five (h : Sph a b c A B C) : sin c * cos A = sin b * cos a - cos b * (sin a * cos C) := by
  refine mul_left_cancel₀ h.sb.ne' ?_
  linear_combination h.cosA + cos b * h.cosC - cos a * sin_sq_add_cos_sq b

/-- The dual law of cosines. -/
lemma dual (h : Sph a b c A B C) : cos C + cos A * cos B = sin A * sin B * cos c := by
  have h1 := h.gram
  have h2 := h.sine_law
  have := h.sa; have := h.sb; have := h.sc
  refine mul_left_cancel₀ (show sin a * sin b * sin c ^ 2 ≠ 0 by positivity) ?_
  have h3 : sin a * sin b * sin c ^ 2 * (sin A * sin B * cos c) =
      (sin A * sin b * sin c) ^ 2 * cos c := by
    linear_combination -(sin A * sin b * sin c ^ 2 * cos c) * h2
  rw [h3, h1]
  have hA := h.cosA
  have hB := h.cosB
  have hC := h.cosC
  have ec := sin_sq_add_cos_sq c
  linear_combination sin c ^ 2 * hC + (sin a * sin c * cos B) * hA +
    (cos a - cos b * cos c) * hB + (cos c - cos a * cos b) * ec

lemma A_eq (h : Sph a b c A B C) : A = ang a b c := by
  have := h.sb; have := h.sc
  rw [ang, ← h.cosA, mul_div_cancel_left₀ _ (by positivity), arccos_cos h.A0.le h.A1.le]

lemma B_eq (h : Sph a b c A B C) : B = ang b a c := h.swap12.A_eq

lemma C_eq (h : Sph a b c A B C) : C = ang c a b := h.swap23.B_eq

/-- **Variation of an angle.** -/
theorem hasDerivAt_A (h : Sph a b c A B C) {fa fb fc : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt fa a' t) (hb : HasDerivAt fb b' t) (hc : HasDerivAt fc c' t)
    (ea : fa t = a) (eb : fb t = b) (ec : fc t = c) :
    HasDerivAt (fun t => ang (fa t) (fb t) (fc t))
      ((a' - b' * cos C - c' * cos B) / (sin b * sin C)) t := by
  have pa := h.sa; have pb := h.sb; have pc := h.sc; have pA := h.sA; have pC := h.sC
  have h1 := ((ha.cos.sub (hb.cos.mul hc.cos)).div (hb.sin.mul hc.sin)
    (by simp only [Pi.mul_apply, eb, ec]; positivity))
  have e : (cos (fa t) - cos (fb t) * cos (fc t)) / (sin (fb t) * sin (fc t)) = cos A := by
    rw [ea, eb, ec, ← h.cosA]; field_simp
  have hA2 : 1 - cos A ^ 2 = sin A ^ 2 := by linarith [sin_sq_add_cos_sq A]
  have hlt : -1 < cos A ∧ cos A < 1 := by
    constructor <;> nlinarith [pow_pos pA 2, neg_one_le_cos A, cos_le_one A]
  have h2 := (hasDerivAt_arccos (x := cos A) hlt.1.ne' hlt.2.ne)
  rw [← e] at h2
  have h3 := h2.comp t h1
  refine h3.congr_deriv ?_
  rw [e, hA2, sqrt_sq pA.le]
  simp only [Pi.mul_apply, Pi.sub_apply, ea, eb, ec]
  have hs := h.sine_law'
  have f2 := h.swap23.swap12.swap23.five
  have f3 := h.swap12.swap23.five
  have hA := h.cosA
  have n : (-sin a * a' - (-sin b * b' * cos c + cos b * (-sin c * c'))) * (sin b * sin c) -
      (cos a - cos b * cos c) * (cos b * b' * sin c + sin b * (cos c * c')) =
      -(sin b * sin c * sin a * (a' - b' * cos C - c' * cos B)) := by
    linear_combination (cos b * b' * sin c + sin b * (cos c * c')) * hA -
      sin b * sin c * b' * f2 - sin b * sin c * c' * f3
  rw [n]
  have hs' : sin a = sin A * sin c / sin C := by rw [hs]; field_simp
  rw [hs']
  field_simp

end Sph

/-- A triangle is determined by its sides. -/
theorem sph_of_ang {a b c : ℝ} (a0 : 0 < a) (a1 : a < π) (b0 : 0 < b) (b1 : b < π) (c0 : 0 < c)
    (c1 : c < π) (hA : 0 < ang a b c ∧ ang a b c < π) (hB : 0 < ang b a c ∧ ang b a c < π)
    (hC : 0 < ang c a b ∧ ang c a b < π) :
    Sph a b c (ang a b c) (ang b a c) (ang c a b) := by
  have key {u v w : ℝ} (hv : 0 < sin v) (hw : 0 < sin w) (h : 0 < ang u v w ∧ ang u v w < π) :
      sin v * sin w * cos (ang u v w) = cos u - cos v * cos w := by
    have h1 := arccos_pos.1 h.1
    have h2 : -1 < (cos u - cos v * cos w) / (sin v * sin w) := by
      by_contra hc
      exact h.2.ne (arccos_eq_pi.2 (not_lt.1 hc))
    rw [ang, cos_arccos h2.le h1.le]
    field_simp
  have pa := sin_pos_of_pos_of_lt_pi a0 a1
  have pb := sin_pos_of_pos_of_lt_pi b0 b1
  have pc := sin_pos_of_pos_of_lt_pi c0 c1
  exact ⟨a0, a1, b0, b1, c0, c1, hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, key pb pc hA, key pa pc hB,
    key pa pb hC⟩

/-- The deficit of the lines through the vertices of an ordinary triangle; `side` tells that the
side `c` is obtuse. -/
noncomputable def triS (side : Bool) (a b c A B C : ℝ) : ℝ :=
  bif side then triF a b (π - c) (π - A) (π - B) C else triF a b c A B C

/-- **Realization** by unit vectors. -/
theorem exists_unit {side : Bool} {a b c A B C : ℝ} (h : Sph a b c A B C) (ha : a ≤ π / 2)
    (hb : b ≤ π / 2) (hc : if side = true then π / 2 < c else c ≤ π / 2) :
    ∃ x y z : E3, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ deficit x y z = triS side a b c A B C := by
  have hp := pi_pos
  let z : E3 := !₂[0, 0, 1]
  let x : E3 := !₂[sin b, 0, cos b]
  let y : E3 := !₂[sin a * cos C, sin a * sin C, cos a]
  have e (v w : E3) : (inner ℝ v w : ℝ) = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have nm {v : E3} (hv : (inner ℝ v v : ℝ) = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv
  have hx : ‖x‖ = 1 := nm (by
    rw [e]; simp only [x, Matrix.cons_val]
    linear_combination sin_sq_add_cos_sq b)
  have hy : ‖y‖ = 1 := nm (by
    rw [e]; simp only [y, Matrix.cons_val]
    linear_combination sin_sq_add_cos_sq a + sin a ^ 2 * sin_sq_add_cos_sq C)
  have hz : ‖z‖ = 1 := nm (by
    rw [e]; simp only [z, Matrix.cons_val]; norm_num)
  have ixy : (inner ℝ x y : ℝ) = cos c := by
    rw [e]; simp only [x, y, Matrix.cons_val]
    linear_combination h.cosC
  have ixz : (inner ℝ x z : ℝ) = cos b := by
    rw [e]; simp only [x, z, Matrix.cons_val]; ring
  have iyz : (inner ℝ y z : ℝ) = cos a := by
    rw [e]; simp only [y, z, Matrix.cons_val]; ring
  have ca : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.a0]) ha
  have cb : 0 ≤ cos b := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.b0]) hb
  have lyz : lineAngle y z = a := by
    rw [lineAngle, iyz, abs_of_nonneg ca, arccos_cos h.a0.le h.a1.le]
  have lxz : lineAngle x z = b := by
    rw [lineAngle, ixz, abs_of_nonneg cb, arccos_cos h.b0.le h.b1.le]
  have t := isTri_of_unit hx hy hz
  have sg1 {r : ℝ} (hr : 0 ≤ r) : sg r = 1 := by rw [sg, ite_eq_left hr]
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [deficit_eq_triF]
  rw [lyz, lxz] at t ⊢
  cases side
  · simp only [Bool.false_eq_true, ite_false] at hc
    have cc : 0 ≤ cos c := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.c0]) hc
    have lxy : lineAngle x y = c := by
      rw [lineAngle, ixy, abs_of_nonneg cc, arccos_cos h.c0.le h.c1.le]
    have hs : triSign x y z = 1 := by
      rw [triSign, ixy, ixz, iyz, sg1 ca, sg1 cb, sg1 cc]; norm_num
    rw [lxy, hs] at t
    rw [lxy, t.A_eq h.b0 h.c0, t.swap12.A_eq h.a0 h.c0, t.swap23.swap12.A_eq h.a0 h.b0]
    simp only [one_mul]
    change triF a b c (ang a b c) (ang b a c) (ang c a b) = triF a b c A B C
    rw [← h.A_eq, ← h.B_eq, ← h.C_eq]
  · simp only [ite_true] at hc
    have cc : cos c < 0 := cos_neg_of_pi_div_two_lt_of_lt hc (by linarith [h.c1])
    have lxy : lineAngle x y = π - c := by
      rw [lineAngle, ixy, abs_of_neg cc, arccos_neg, arccos_cos h.c0.le h.c1.le]
    have hs : triSign x y z = -1 := by
      rw [triSign, ixy, ixz, iyz, sg1 ca, sg1 cb, sg, ite_eq_right (not_le.2 cc)]; norm_num
    have c0' : 0 < π - c := by linarith [h.c1]
    rw [lxy, hs] at t
    rw [lxy, t.A_eq h.b0 c0', t.swap12.A_eq h.a0 c0', t.swap23.swap12.A_eq h.a0 h.b0]
    simp only [cos_pi_sub, sin_pi_sub]
    rw [show (-1 * cos a - cos b * -cos c) / (sin b * sin c) =
        -((cos a - cos b * cos c) / (sin b * sin c)) by ring,
      show (-1 * cos b - cos a * -cos c) / (sin a * sin c) =
        -((cos b - cos a * cos c) / (sin a * sin c)) by ring,
      show (-1 * -cos c - cos a * cos b) / (sin a * sin b) =
        (cos c - cos a * cos b) / (sin a * sin b) by ring, arccos_neg, arccos_neg]
    change triF a b (π - c) (π - ang a b c) (π - ang b a c) (ang c a b) =
      triF a b (π - c) (π - A) (π - B) C
    rw [← h.A_eq, ← h.B_eq, ← h.C_eq]

/-- From signed triangles of lines to ordinary triangles, sign `+1`. -/
lemma IsTri.sph_pos {a b c A B C : ℝ} (h : IsTri 1 a b c A B C) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A ∧ A < π) (hB : 0 < B ∧ B < π) (hC : 0 < C ∧ C < π) :
    Sph a b c A B C := by
  have hp := pi_pos
  exact ⟨ha, by linarith [h.a_le], hb, by linarith [h.b_le], hc, by linarith [h.c_le], hA.1, hA.2,
    hB.1, hB.2, hC.1, hC.2, by linarith [h.cosA], by linarith [h.cosB], by linarith [h.cosC]⟩

/-- From signed triangles of lines to ordinary triangles, sign `-1`. -/
lemma IsTri.sph_neg {a b c A B C : ℝ} (h : IsTri (-1) a b c A B C) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A ∧ A < π) (hB : 0 < B ∧ B < π) (hC : 0 < C ∧ C < π) :
    Sph a b (π - c) (π - A) (π - B) C := by
  have hp := pi_pos
  refine ⟨ha, by linarith [h.a_le], hb, by linarith [h.b_le], by linarith [h.c_le], by linarith,
    by linarith, by linarith, by linarith, by linarith, hC.1, hC.2, ?_, ?_, ?_⟩ <;>
    simp only [cos_pi_sub, sin_pi_sub]
  · linarith [h.cosA]
  · linarith [h.cosB]
  · linarith [h.cosC]

end FejesToth
