module

public import FejesToth.Identities
public import FejesToth.Master

/-!
# Triples on which the deficit vanishes

The deficit is zero on every coplanar triple and on every triple `(e; n, n')` with `e ⟂ n, n'`.
-/

@[expose] public section

namespace FejesToth

/-- Three vectors of `ℝ³` lying in a common plane through the origin. -/
def CoplanarTriple (x y z : E3) : Prop :=
  ∃ n : E3, ‖n‖ = 1 ∧ (inner ℝ n x : ℝ) = 0 ∧ (inner ℝ n y : ℝ) = 0 ∧ (inner ℝ n z : ℝ) = 0

lemma side_comm (x y : E3) : side x y = side y x := by rw [side, side, lineAngle_comm]

lemma lineAngle_eq_side (x y : E3) : lineAngle x y = Real.pi / 8 * side x y := by
  rw [side]; field_simp

lemma sg_mul_self (t : ℝ) : sg t * t = |t| := by
  unfold sg
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

lemma abs_sg (t : ℝ) : |sg t| = 1 := by unfold sg; split_ifs <;> simp

lemma inner_proj_proj {x : E3} (hx : ‖x‖ = 1) (y z : E3) :
    (inner ℝ (proj x y) (proj x z) : ℝ) = sg (inner ℝ x y) * sg (inner ℝ x z) *
      (inner ℝ y z - inner ℝ x y * inner ℝ x z) := by
  simp only [proj, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hx, real_inner_comm x y]
  simp
  ring

lemma norm_proj {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖proj x y‖ = Real.sin (lineAngle x y) := by
  have hs : sg (inner ℝ x y) * sg (inner ℝ x y) = 1 := by
    rw [← abs_mul_abs_self, abs_sg, one_mul]
  rw [norm_eq_sqrt_real_inner, inner_proj_proj hx, hs, real_inner_self_eq_norm_sq, hy, lineAngle,
    Real.sin_arccos, sq_abs]
  congr 1; ring

/-- The spherical law of cosines for lines. -/
lemma abs_inner_eq {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    |(inner ℝ y z : ℝ)| = |Real.cos (lineAngle x y) * Real.cos (lineAngle x z) +
      Real.sin (lineAngle x y) * Real.sin (lineAngle x z) * Real.cos (dihedral x y z)| := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (proj x y) (proj x z)
  rw [norm_proj hx hy, norm_proj hx hz, inner_proj_proj hx] at h
  have e : Real.cos (lineAngle x y) * Real.cos (lineAngle x z) +
      Real.sin (lineAngle x y) * Real.sin (lineAngle x z) * Real.cos (dihedral x y z) =
      sg (inner ℝ x y) * sg (inner ℝ x z) * inner ℝ y z := by
    rw [cos_lineAngle hx hy, cos_lineAngle hx hz, ← sg_mul_self, ← sg_mul_self, mul_comm _
      (Real.cos _), dihedral, h]
    ring
  rw [e, abs_mul, abs_mul, abs_sg, abs_sg]; ring

/-- The Gram determinant of a coplanar triple vanishes. -/
lemma CoplanarTriple.gram {x y z : E3} (h : CoplanarTriple x y z) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) : (inner ℝ y z - inner ℝ x y * inner ℝ x z : ℝ) ^ 2 =
      (1 - (inner ℝ x y : ℝ) ^ 2) * (1 - (inner ℝ x z : ℝ) ^ 2) := by
  obtain ⟨n, hn, h1, h2, h3⟩ := h
  obtain ⟨b, rfl⟩ := exists_basis hn
  have e (v w : E3) (hv : (inner ℝ (b 0) v : ℝ) = 0) : (inner ℝ v w : ℝ) =
      inner ℝ (b 1) v * inner ℝ (b 1) w + inner ℝ (b 2) v * inner ℝ (b 2) w := by
    rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three, real_inner_comm (b 0) v, hv,
      real_inner_comm (b 1) v, real_inner_comm (b 2) v]
    ring
  have n1 : (inner ℝ x x : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have n2 : (inner ℝ y y : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have n3 : (inner ℝ z z : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  rw [e x x h1] at n1
  rw [e y y h2] at n2
  rw [e z z h3] at n3
  rw [e y z h2, e x y h1, e x z h1]
  generalize (inner ℝ (b 1) x : ℝ) = x1 at *
  generalize (inner ℝ (b 2) x : ℝ) = x2 at *
  generalize (inner ℝ (b 1) y : ℝ) = y1 at *
  generalize (inner ℝ (b 2) y : ℝ) = y2 at *
  generalize (inner ℝ (b 1) z : ℝ) = z1 at *
  generalize (inner ℝ (b 2) z : ℝ) = z2 at *
  have t1 : y1 * z1 + y2 * z2 - (x1 * y1 + x2 * y2) * (x1 * z1 + x2 * z2) =
      (x1 * y2 - x2 * y1) * (x1 * z2 - x2 * z1) := by
    linear_combination (-(y1 * z1 + y2 * z2)) * n1
  have t2 : 1 - (x1 * y1 + x2 * y2) ^ 2 = (x1 * y2 - x2 * y1) ^ 2 := by
    linear_combination (-(y1 * y1 + y2 * y2)) * n1 - n2
  have t3 : 1 - (x1 * z1 + x2 * z2) ^ 2 = (x1 * z2 - x2 * z1) ^ 2 := by
    linear_combination (-(z1 * z1 + z2 * z2)) * n1 - n3
  rw [t1, t2, t3]; ring

/-- The kernel on coplanar triples: the forced relation of the one-variable function `τ`. -/
theorem kernel_coplanar {x y z : E3} (h : CoplanarTriple x y z) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) : kernel x y z = Real.pi * (1 / 3 - side y z / 8 -
      (tauC (side x y) + tauC (side x z)) / 2 + tauC (side y z)) := by
  have hpi := Real.pi_pos
  have hg := h.gram hx hy hz
  have hc := abs_inner_eq hx hy hz
  have hdm := dihedral_mem x y z
  have cx (y : E3) (hy : ‖y‖ = 1) : (inner ℝ x y : ℝ) ^ 2 = Real.cos (lineAngle x y) ^ 2 := by
    rw [cos_lineAngle hx hy, sq_abs]
  have t0 : tauC 0 = 0 := by rw [tauC_of_le_one zero_le_one]; ring
  have arc : lineAngle y z = Real.arccos |(inner ℝ y z : ℝ)| := rfl
  set A := lineAngle x y with hA
  set B := lineAngle x z with hB
  have sA : side x y = A / (Real.pi / 8) := rfl
  have sB : side x z = B / (Real.pi / 8) := rfl
  have A0 : 0 ≤ A := lineAngle_nonneg _ _
  have B0 : 0 ≤ B := lineAngle_nonneg _ _
  have A1 : A ≤ Real.pi / 2 := lineAngle_le _ _
  have B1 : B ≤ Real.pi / 2 := lineAngle_le _ _
  by_cases hA0 : A = 0
  · have e : side y z = side x z := by
      rw [hA0] at hc
      have : lineAngle y z = B := by
        rw [arc, hc]
        simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
        rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) B1),
          Real.arccos_cos B0 (by linarith)]
      rw [side, this, sB]
    have e0 : side x y = 0 := by rw [sA, hA0, zero_div]
    rw [e, e0, kernel, e0, identity_I4 (side_nonneg _ _) (side_le _ _) hdm.1 hdm.2, t0]
    ring
  by_cases hB0 : B = 0
  · have e : side y z = side x y := by
      rw [hB0] at hc
      have : lineAngle y z = A := by
        rw [arc, hc]
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_mul, add_zero]
        rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) A1),
          Real.arccos_cos A0 (by linarith)]
      rw [side, this, sA]
    have e0 : side x z = 0 := by rw [sB, hB0, zero_div]
    rw [e, e0, kernel, e0, cellK_comm, identity_I4 (side_nonneg _ _) (side_le _ _) hdm.1 hdm.2,
      t0]
    ring
  have pA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi (A0.lt_of_ne' hA0) (by linarith)
  have pB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi (B0.lt_of_ne' hB0) (by linarith)
  have hcos : Real.cos (dihedral x y z) = 1 ∨ Real.cos (dihedral x y z) = -1 := by
    have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (proj x y) (proj x z)
    rw [norm_proj hx hy, norm_proj hx hz, inner_proj_proj hx] at h1
    have s1 : sg (inner ℝ x y) ^ 2 = 1 := by rw [← sq_abs, abs_sg]; norm_num
    have s2 : sg (inner ℝ x z) ^ 2 = 1 := by rw [← sq_abs, abs_sg]; norm_num
    have h2 := congrArg (· ^ 2) h1
    simp only [mul_pow, s1, s2, hg, cx y hy, cx z hz, ← hA, ← hB, ← Real.sin_sq] at h2
    have h3 : Real.cos (dihedral x y z) ^ 2 = 1 := by
      have hne : Real.sin A ^ 2 * Real.sin B ^ 2 ≠ 0 := by positivity
      refine mul_right_cancel₀ hne ?_
      rw [dihedral, h2]; ring
    have h4 : (Real.cos (dihedral x y z) - 1) * (Real.cos (dihedral x y z) + 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · left; linarith
    · right; linarith
  have hD0 : 0 ≤ dihedral x y z := InnerProductGeometry.angle_nonneg _ _
  have hD1 : dihedral x y z ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  rcases hcos with hD | hD
  · have d0 : dihedral x y z = 0 := by
      rw [← Real.arccos_cos hD0 hD1, hD, Real.arccos_one]
    have e : side y z = |side x y - side x z| := by
      have : lineAngle y z = |A - B| := by
        rw [arc, hc, hD, mul_one, ← Real.cos_sub, ← Real.cos_abs (A - B),
          abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le _ _), Real.arccos_cos]
        · exact abs_nonneg _
        · rw [abs_le]; constructor <;> linarith
        · linarith [abs_nonneg (A - B)]
        · rw [abs_le]; constructor <;> linarith
      rw [side, this, sA, sB, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < Real.pi / 8)]
    rw [kernel, d0, zero_div,
      identity_I1 (side_nonneg _ _) (side_le _ _) (side_nonneg _ _) (side_le _ _), e]
  · have d0 : dihedral x y z = Real.pi := by
      rw [← Real.arccos_cos hD0 hD1, hD, Real.arccos_neg_one]
    have e : side y z = foldLine (side x y + side x z) := by
      have : lineAngle y z = min (A + B) (Real.pi - (A + B)) := by
        have e1 : Real.cos A * Real.cos B + Real.sin A * Real.sin B * -1 = Real.cos (A + B) := by
          rw [Real.cos_add]; ring
        rw [arc, hc, hD, e1]
        rcases le_total (A + B) (Real.pi / 2) with h' | h'
        · rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h'),
            Real.arccos_cos (by linarith) (by linarith), min_eq_left (by linarith)]
        · rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith)),
            Real.arccos_neg, Real.arccos_cos (by linarith) (by linarith),
            min_eq_right (by linarith)]
      have e2 : (8 : ℝ) - (A / (Real.pi / 8) + B / (Real.pi / 8)) =
          (Real.pi - (A + B)) / (Real.pi / 8) := by field_simp
      rw [side, this, sA, sB, foldLine, e2, ← add_div, min_div_div_right (by positivity)]
    have e8 : Real.pi / (Real.pi / 8) = 8 := by field_simp
    rw [kernel, d0, e8,
      identity_I2 (side_nonneg _ _) (side_le _ _) (side_nonneg _ _) (side_le _ _), e]

lemma CoplanarTriple.swap12 {x y z : E3} (h : CoplanarTriple x y z) : CoplanarTriple y x z :=
  h.imp fun _ h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

lemma CoplanarTriple.rotate {x y z : E3} (h : CoplanarTriple x y z) : CoplanarTriple z x y :=
  h.imp fun _ h => ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩

/-- **Equality on coplanar triples.** -/
theorem deficit_coplanar {x y z : E3} (h : CoplanarTriple x y z) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) : deficit x y z = 0 := by
  rw [deficit, kernel_coplanar h hx hy hz, kernel_coplanar h.swap12 hy hx hz,
    kernel_coplanar h.rotate hz hx hy,
    lineAngle_eq_side, lineAngle_eq_side, lineAngle_eq_side, side_comm y x, side_comm z x,
    side_comm z y]
  ring

/-- **Equality on orthogonal triples** `(e; n, n')` with `e ⟂ n, n'`. -/
theorem deficit_orthogonal {e y z : E3} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h1 : (inner ℝ e y : ℝ) = 0) (h2 : (inner ℝ e z : ℝ) = 0) : deficit e y z = 0 := by
  have hpi := Real.pi_pos
  have h1' : (inner ℝ y e : ℝ) = 0 := by rw [real_inner_comm, h1]
  have h2' : (inner ℝ z e : ℝ) = 0 := by rw [real_inner_comm, h2]
  have p0 {v w : E3} (h : (inner ℝ v w : ℝ) = 0) : proj v w = w := by simp [proj, h, sg]
  have base {v w : E3} (hv : (inner ℝ e v : ℝ) = 0) (hw : (inner ℝ e w : ℝ) = 0) :
      kernel v e w = Real.pi * (-(1 / 6) + tauC (side v w)) := by
    have hv' : (inner ℝ v e : ℝ) = 0 := by rw [real_inner_comm, hv]
    have hd : dihedral v e w = Real.pi / 2 := by
      rw [dihedral, p0 hv', ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      simp [proj, inner_smul_right, inner_sub_right, hv, hw]
    have e4 : Real.pi / 2 / (Real.pi / 8) = 4 := by field_simp; norm_num
    rw [kernel, side_eq_four hv', hd, e4, identity_I5 (side_nonneg _ _) (side_le _ _)]
  have apex : kernel e y z = Real.pi * (1 / 3 - side y z / 8 - 2 * tauC (side y z)) := by
    have hdm := dihedral_mem e y z
    have hf : foldLine (dihedral e y z / (Real.pi / 8)) = side y z := by
      have ha : InnerProductGeometry.angle y z = Real.arccos (inner ℝ y z) := by
        simp [InnerProductGeometry.angle, hy, hz]
      have e2 : (8 : ℝ) - Real.arccos (inner ℝ y z) / (Real.pi / 8) =
          Real.arccos (-inner ℝ y z) / (Real.pi / 8) := by
        rw [Real.arccos_neg]; field_simp
      rw [dihedral, p0 h1, p0 h2, ha, foldLine, e2, min_div_div_right (by positivity), side,
        lineAngle]
      congr 1
      rcases le_total 0 (inner ℝ y z : ℝ) with hc | hc
      · rw [abs_of_nonneg hc, min_eq_left (Real.antitone_arccos (by linarith))]
      · rw [abs_of_nonpos hc, min_eq_right (Real.antitone_arccos (by linarith))]
    rw [kernel, side_eq_four h1, side_eq_four h2, identity_I3 hdm.1 hdm.2, hf]
  rw [deficit, apex, base h1 h2, base h2 h1, lineAngle_eq_side, lineAngle_eq_side,
    lineAngle_eq_side, side_eq_four h1, side_eq_four h2, side_comm z y]
  ring

end FejesToth
