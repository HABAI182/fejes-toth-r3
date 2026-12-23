module

public import FejesToth.EqualityTriples
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.Basic

/-!
# Spherical triangles of lines

A triple of lines has sides `a, b, c ∈ [0, π / 2]`, angles `A, B, C ∈ [0, π]` and a sign `σ = ±1`,
the sign of the product of the three inner products.  `IsTri` records the three laws of cosines and
`triF` is the deficit as a function of the six numbers.

* `deficit_eq_triF`, `isTri_of_unit`: passage from unit vectors to real numbers;
* `cyclic_of_sorted`: it suffices to treat sorted, nondegenerate triples;
* half-angle identities;
* `convex_feasible`: for each sign the set of possible sides is convex.
-/

@[expose] public section

namespace FejesToth

open Real

/-! ### Invariance of the deficit -/

theorem deficit_swap12 (x y z : E3) : deficit y x z = deficit x y z := by
  rw [deficit, deficit, lineAngle_comm y x, kernel_comm z y x]; ring

theorem deficit_swap23 (x y z : E3) : deficit x z y = deficit x y z := by
  rw [deficit, deficit, lineAngle_comm z y, kernel_comm x z y, kernel_comm z x y,
    kernel_comm y x z]; ring

/-- The deficit only depends on the three lines. -/
theorem deficit_lines (x y z : E3) {s t r : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hr : r = 1 ∨ r = -1) : deficit (s • x) (t • y) (r • z) = deficit x y z := by
  rw [deficit, deficit, kernel_lines x y z hs ht hr, kernel_lines y x z ht hs hr,
    kernel_lines z x y hr hs ht]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp [lineAngle]

/-! ### Spherical triangles as six real numbers -/

/-- Sides `a, b, c`, opposite angles `A, B, C` and sign `σ` of a triple of lines. -/
structure IsTri (σ a b c A B C : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  a_le : a ≤ π / 2
  b_le : b ≤ π / 2
  c_le : c ≤ π / 2
  A_nonneg : 0 ≤ A
  B_nonneg : 0 ≤ B
  C_nonneg : 0 ≤ C
  A_le : A ≤ π
  B_le : B ≤ π
  C_le : C ≤ π
  cosA : sin b * sin c * cos A = σ * cos a - cos b * cos c
  cosB : sin a * sin c * cos B = σ * cos b - cos a * cos c
  cosC : sin a * sin b * cos C = σ * cos c - cos a * cos b

/-- The kernel with sides and angle in radians. -/
noncomputable def kernelR (a b d : ℝ) : ℝ := cellK (a / (π / 8)) (b / (π / 8)) (d / (π / 8))

/-- The deficit in terms of sides and angles. -/
noncomputable def triF (a b c A B C : ℝ) : ℝ :=
  π - a - b - c - (kernelR b c A + kernelR a c B + kernelR a b C)

lemma kernelR_comm (a b d : ℝ) : kernelR a b d = kernelR b a d := cellK_comm _ _ _

lemma triF_swap12 (a b c A B C : ℝ) : triF b a c B A C = triF a b c A B C := by
  rw [triF, triF, kernelR_comm b a]; ring

lemma triF_swap23 (a b c A B C : ℝ) : triF a c b A C B = triF a b c A B C := by
  rw [triF, triF, kernelR_comm c b]; ring

lemma IsTri.swap12 {σ a b c A B C : ℝ} (h : IsTri σ a b c A B C) : IsTri σ b a c B A C :=
  ⟨h.sign, h.b_nonneg, h.a_nonneg, h.c_nonneg, h.b_le, h.a_le, h.c_le, h.B_nonneg, h.A_nonneg,
    h.C_nonneg, h.B_le, h.A_le, h.C_le, h.cosB, h.cosA, by linear_combination h.cosC⟩

lemma IsTri.swap23 {σ a b c A B C : ℝ} (h : IsTri σ a b c A B C) : IsTri σ a c b A C B :=
  ⟨h.sign, h.a_nonneg, h.c_nonneg, h.b_nonneg, h.a_le, h.c_le, h.b_le, h.A_nonneg, h.C_nonneg,
    h.B_nonneg, h.A_le, h.C_le, h.B_le, by linear_combination h.cosA, h.cosC, h.cosB⟩

/-- The sign of a triple of lines. -/
noncomputable def triSign (x y z : E3) : ℝ :=
  sg (inner ℝ x y) * sg (inner ℝ x z) * sg (inner ℝ y z)

lemma sg_eq (t : ℝ) : sg t = 1 ∨ sg t = -1 := by unfold sg; split_ifs <;> simp

lemma triSign_eq (x y z : E3) : triSign x y z = 1 ∨ triSign x y z = -1 := by
  unfold triSign
  rcases sg_eq (inner ℝ x y) with h1 | h1 <;> rcases sg_eq (inner ℝ x z) with h2 | h2 <;>
    rcases sg_eq (inner ℝ y z) with h3 | h3 <;> simp [h1, h2, h3]

/-- The signed spherical law of cosines at the vertex `x`. -/
lemma law_of_cosines {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    sin (lineAngle x y) * sin (lineAngle x z) * cos (dihedral x y z) =
      triSign x y z * cos (lineAngle y z) - cos (lineAngle x y) * cos (lineAngle x z) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (proj x y) (proj x z)
  rw [norm_proj hx hy, norm_proj hx hz, inner_proj_proj hx] at h
  have h1 := sg_mul_self (inner ℝ x y)
  have h2 := sg_mul_self (inner ℝ x z)
  have h3 : sg (inner ℝ y z) * |(inner ℝ y z : ℝ)| = inner ℝ y z := by
    unfold sg
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  rw [cos_lineAngle hx hy, cos_lineAngle hx hz, cos_lineAngle hy hz, dihedral, triSign, ← h1, ← h2]
  linear_combination h - sg (inner ℝ x y) * sg (inner ℝ x z) * h3

/-- Every triple of unit vectors gives a spherical triangle of lines. -/
theorem isTri_of_unit {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    IsTri (triSign x y z) (lineAngle y z) (lineAngle x z) (lineAngle x y)
      (dihedral x y z) (dihedral y x z) (dihedral z x y) where
  sign := triSign_eq x y z
  a_nonneg := lineAngle_nonneg _ _
  b_nonneg := lineAngle_nonneg _ _
  c_nonneg := lineAngle_nonneg _ _
  a_le := lineAngle_le _ _
  b_le := lineAngle_le _ _
  c_le := lineAngle_le _ _
  A_nonneg := InnerProductGeometry.angle_nonneg _ _
  B_nonneg := InnerProductGeometry.angle_nonneg _ _
  C_nonneg := InnerProductGeometry.angle_nonneg _ _
  A_le := InnerProductGeometry.angle_le_pi _ _
  B_le := InnerProductGeometry.angle_le_pi _ _
  C_le := InnerProductGeometry.angle_le_pi _ _
  cosA := by linear_combination law_of_cosines hx hy hz
  cosB := by
    have h := law_of_cosines hy hx hz
    have e : triSign y x z = triSign x y z := by
      rw [triSign, triSign, real_inner_comm y x]; ring
    rw [e, lineAngle_comm y x] at h
    linear_combination h
  cosC := by
    have h := law_of_cosines hz hx hy
    have e : triSign z x y = triSign x y z := by
      rw [triSign, triSign, real_inner_comm z x, real_inner_comm z y]; ring
    rw [e, lineAngle_comm z x, lineAngle_comm z y] at h
    linear_combination h

theorem deficit_eq_triF (x y z : E3) : deficit x y z =
    triF (lineAngle y z) (lineAngle x z) (lineAngle x y)
      (dihedral x y z) (dihedral y x z) (dihedral z x y) := by
  rw [triF, kernelR_comm (lineAngle x z), kernelR_comm (lineAngle y z) (lineAngle x y),
    kernelR_comm (lineAngle y z) (lineAngle x z), deficit]
  simp only [kernel, kernelR, side, lineAngle_comm y x, lineAngle_comm z x, lineAngle_comm z y]
  ring

/-! ### Degenerate triples -/

/-- A vanishing Gram determinant means that the three lines are coplanar. -/
theorem coplanar_of_gram {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : (inner ℝ y z - inner ℝ x y * inner ℝ x z : ℝ) ^ 2 =
      (1 - (inner ℝ x y : ℝ) ^ 2) * (1 - (inner ℝ x z : ℝ) ^ 2)) : CoplanarTriple x y z := by
  have e (v w : E3) : (inner ℝ v w : ℝ) = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have n1 : (inner ℝ x x : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have n2 : (inner ℝ y y : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have n3 : (inner ℝ z z : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x 0, x 1, x 2; y 0, y 1, y 2; z 0, z 1, z 2]
  have hdet : M.det = 0 := by
    have h2 : M.det ^ 2 = inner ℝ x x * inner ℝ y y * inner ℝ z z +
        2 * (inner ℝ x y * inner ℝ y z * inner ℝ x z) - inner ℝ x x * inner ℝ y z ^ 2 -
          inner ℝ y y * inner ℝ x z ^ 2 - inner ℝ z z * inner ℝ x y ^ 2 := by
      simp only [e, M, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [n1, n2, n3] at h2
    refine pow_eq_zero_iff two_ne_zero |>.1 (h2.trans ?_)
    linear_combination -h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let n : E3 := WithLp.toLp 2 v
  have hn : n ≠ 0 := by
    intro h0
    exact hv0 (by simpa [n] using h0)
  have row (i : Fin 3) := congrFun hv i
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at r0 r1 r2
  have en (i : Fin 3) : n i = v i := rfl
  refine ⟨‖n‖⁻¹ • n, norm_smul_inv_norm hn, ?_, ?_, ?_⟩ <;>
    rw [real_inner_smul_left, e, en, en, en] <;> refine mul_eq_zero_of_right _ ?_ <;> linarith

/-- The Gram determinant in terms of the sides. -/
lemma gram_iff {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    CoplanarTriple x y z ↔ (sin (lineAngle x y) * sin (lineAngle x z)) *
      sin (dihedral x y z) = 0 := by
  have h := law_of_cosines hx hy hz
  have hs : triSign x y z ^ 2 = 1 := by rcases triSign_eq x y z with h | h <;> rw [h] <;> norm_num
  have h3 : triSign x y z * |(inner ℝ y z : ℝ)| =
      sg (inner ℝ x y) * sg (inner ℝ x z) * inner ℝ y z := by
    rw [triSign, mul_assoc]
    congr 1
    unfold sg
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have q1 : sg (inner ℝ x y) ^ 2 = 1 := by rw [← sq_abs, abs_sg]; norm_num
  have q2 : sg (inner ℝ x z) ^ 2 = 1 := by rw [← sq_abs, abs_sg]; norm_num
  have e1 : (triSign x y z * cos (lineAngle y z) - cos (lineAngle x y) * cos (lineAngle x z)) ^ 2 =
      (inner ℝ y z - inner ℝ x y * inner ℝ x z : ℝ) ^ 2 := by
    rw [cos_lineAngle hx hy, cos_lineAngle hx hz, cos_lineAngle hy hz, h3,
      ← sg_mul_self, ← sg_mul_self (inner ℝ x z)]
    calc _ = sg (inner ℝ x y) ^ 2 * sg (inner ℝ x z) ^ 2 *
        (inner ℝ y z - inner ℝ x y * inner ℝ x z) ^ 2 := by ring
      _ = _ := by rw [q1, q2]; ring
  have e2 (w : E3) (hw : ‖w‖ = 1) : sin (lineAngle x w) ^ 2 = 1 - (inner ℝ x w : ℝ) ^ 2 := by
    rw [sin_sq, cos_lineAngle hx hw, sq_abs]
  have e3 := sin_sq (dihedral x y z)
  constructor
  · intro hc
    have hg := hc.gram hx hy hz
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    rw [← e1, ← h, ← e2 y hy, ← e2 z hz] at hg
    rw [mul_pow, e3]
    linear_combination -hg
  · intro h0
    refine coplanar_of_gram hx hy hz ?_
    rw [← e1, ← h, ← e2 y hy, ← e2 z hz]
    have h0' := congrArg (· ^ 2) h0
    simp only [mul_pow, e3] at h0'
    linear_combination -h0'

/-! ### Reduction to sorted nondegenerate triples -/

/-- It suffices to prove `0 ≤ triF` for sorted, nondegenerate triples: positive sides, at most one
right side, all angles strictly between `0` and `π`. -/
theorem cyclic_of_sorted
    (H : ∀ σ a b c A B C : ℝ, IsTri σ a b c A B C → 0 < a → a ≤ b → b ≤ c → b < π / 2 →
      0 < A → A < π → 0 < B → B < π → 0 < C → C < π → 0 ≤ triF a b c A B C) :
    CyclicInequality := by
  -- the sorted case, for vectors
  have key : ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → lineAngle y z ≤ lineAngle x z →
      lineAngle x z ≤ lineAngle x y → 0 ≤ deficit x y z := by
    intro x y z hx hy hz h1 h2
    by_cases hc : CoplanarTriple x y z
    · exact (deficit_coplanar hc hx hy hz).ge
    by_cases hb : lineAngle x z = π / 2
    · have h3 : lineAngle x y = π / 2 := le_antisymm (lineAngle_le _ _) (hb ▸ h2)
      have z0 {w : E3} (h : lineAngle x w = π / 2) : (inner ℝ x w : ℝ) = 0 := by
        rw [lineAngle, arccos_eq_pi_div_two] at h
        exact abs_eq_zero.1 h
      exact (deficit_orthogonal hy hz (z0 h3) (z0 hb)).ge
    have t := isTri_of_unit hx hy hz
    have gA := mt (gram_iff hx hy hz).2 hc
    have gB := mt (gram_iff hy hx hz).2 fun h => hc h.swap12
    have gC := mt (gram_iff hz hx hy).2 fun h => hc h.rotate.rotate
    have ang {s A : ℝ} (h : s * sin A ≠ 0) (h0 : 0 ≤ A) (h1 : A ≤ π) : 0 < A ∧ A < π := by
      constructor
      · refine h0.lt_of_ne ?_
        rintro rfl
        simp at h
      · refine h1.lt_of_ne ?_
        rintro rfl
        simp at h
    have hA := ang gA t.A_nonneg t.A_le
    have hB := ang gB t.B_nonneg t.B_le
    have hC := ang gC t.C_nonneg t.C_le
    have ha : 0 < lineAngle y z := by
      refine t.a_nonneg.lt_of_ne fun h => gB ?_
      rw [← h]; simp
    rw [deficit_eq_triF]
    exact H _ _ _ _ _ _ _ t ha h1 h2 (t.b_le.lt_of_ne hb) hA.1 hA.2 hB.1 hB.2 hC.1 hC.2
  intro x y z hx hy hz
  rcases le_total (lineAngle y z) (lineAngle x z) with h1 | h1 <;>
    rcases le_total (lineAngle x z) (lineAngle x y) with h2 | h2 <;>
      rcases le_total (lineAngle y z) (lineAngle x y) with h3 | h3
  · exact key x y z hx hy hz h1 h2
  · exact key x y z hx hy hz h1 h2
  · rw [← deficit_swap23]
    exact key x z y hx hz hy (by rwa [lineAngle_comm z y]) h2
  · rw [← deficit_swap23, ← deficit_swap12]
    exact key z x y hz hx hy (by rwa [lineAngle_comm z y])
      (by rwa [lineAngle_comm z y, lineAngle_comm z x])
  · rw [← deficit_swap12]
    exact key y x z hy hx hz h1 (by rwa [lineAngle_comm y x])
  · rw [← deficit_swap12, ← deficit_swap23]
    exact key y z x hy hz hx (by rwa [lineAngle_comm z x, lineAngle_comm y x])
      (by rwa [lineAngle_comm y x])
  · rw [← deficit_swap12]
    exact key y x z hy hx hz h1 (by rwa [lineAngle_comm y x])
  · rw [← deficit_swap23, ← deficit_swap12, ← deficit_swap23]
    exact key z y x hz hy hx (by rwa [lineAngle_comm y x, lineAngle_comm z x])
      (by rwa [lineAngle_comm z x, lineAngle_comm z y])

/-! ### Laws of cosines and half angles -/

namespace IsTri

variable {σ a b c A B C : ℝ}

lemma sin_a_nonneg (h : IsTri σ a b c A B C) : 0 ≤ sin a :=
  sin_nonneg_of_nonneg_of_le_pi h.a_nonneg (by linarith [h.a_le, pi_pos])

lemma sin_a_pos (h : IsTri σ a b c A B C) (ha : 0 < a) : 0 < sin a :=
  sin_pos_of_pos_of_lt_pi ha (by linarith [h.a_le, pi_pos])

lemma cos_a_nonneg (h : IsTri σ a b c A B C) : 0 ≤ cos a :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.a_nonneg, pi_pos]) h.a_le

/-- The spherical law of cosines, solved for the angle `A`. -/
theorem cos_A_eq (h : IsTri σ a b c A B C) (hb : 0 < b) (hc : 0 < c) :
    cos A = (σ * cos a - cos b * cos c) / (sin b * sin c) := by
  have h1 := h.swap12.sin_a_pos hb
  have h2 := h.swap23.swap12.sin_a_pos hc
  rw [eq_div_iff (by positivity)]
  linear_combination h.cosA

/-- The angle `A` is determined by the sides and the sign. -/
theorem A_eq (h : IsTri σ a b c A B C) (hb : 0 < b) (hc : 0 < c) :
    A = arccos ((σ * cos a - cos b * cos c) / (sin b * sin c)) := by
  rw [← h.cos_A_eq hb hc, arccos_cos h.A_nonneg h.A_le]

/-- Half-angle identity for `sin (A / 2)`. -/
theorem sin_half_A (h : IsTri σ a b c A B C) :
    2 * (sin b * sin c * sin (A / 2) ^ 2) = cos (b - c) - σ * cos a := by
  rw [sin_sq_eq_half_sub, cos_sub, mul_div_cancel₀ A two_ne_zero]
  linear_combination -h.cosA

/-- Half-angle identity for `cos (A / 2)`. -/
theorem cos_half_A (h : IsTri σ a b c A B C) :
    2 * (sin b * sin c * cos (A / 2) ^ 2) = σ * cos a - cos (b + c) := by
  rw [cos_sq, cos_add, mul_div_cancel₀ A two_ne_zero]
  linear_combination h.cosA

/-- Half-angle identity in product form, for the sign `+1`. -/
theorem sin_half_A_pos (h : IsTri 1 a b c A B C) :
    sin b * sin c * sin (A / 2) ^ 2 = sin ((a + b - c) / 2) * sin ((a - b + c) / 2) := by
  have h1 := h.sin_half_A
  have h2 := cos_sub_cos (b - c) a
  rw [show (b - c + a) / 2 = (a + b - c) / 2 by ring,
    show (b - c - a) / 2 = -((a - b + c) / 2) by ring, sin_neg] at h2
  linarith

/-- Half-angle identity in product form, for the sign `-1`. -/
theorem cos_half_A_neg (h : IsTri (-1) a b c A B C) :
    sin b * sin c * cos (A / 2) ^ 2 = -(cos ((b + c + a) / 2) * cos ((b + c - a) / 2)) := by
  have h1 := h.cos_half_A
  have h2 := cos_add_cos (b + c) a
  linarith

/-- The flat defect: with `C = π - w` and `e = a + b - c`,
`sin (e / 2) sin (a + b - e / 2) = sin a sin b sin² (w / 2)`. -/
theorem flat_defect (h : IsTri 1 a b c A B C) :
    sin ((a + b - c) / 2) * sin (a + b - (a + b - c) / 2) =
      sin a * sin b * sin ((π - C) / 2) ^ 2 := by
  have h1 := h.swap23.swap12.cos_half_A
  have h2 := cos_sub_cos c (a + b)
  rw [show (c + (a + b)) / 2 = a + b - (a + b - c) / 2 by ring,
    show (c - (a + b)) / 2 = -((a + b - c) / 2) by ring, sin_neg] at h2
  rw [show (π - C) / 2 = π / 2 - C / 2 by ring, sin_pi_div_two_sub]
  linarith

/-- The far angles of a triangle whose sides `b = π / 2 - q`, `c = π / 2 - r` are almost right. -/
theorem cosB_add_cosC {q r : ℝ} (h : IsTri 1 a (π / 2 - q) (π / 2 - r) A B C) :
    (cos B + cos C) * (sin a * cos q * cos r) = sin (q + r) * (cos (q - r) - cos a) := by
  have h1 := h.cosB
  have h2 := h.cosC
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub] at h1 h2
  have q1 := sin_sq_add_cos_sq q
  have r1 := sin_sq_add_cos_sq r
  rw [sin_add, cos_sub]
  linear_combination cos q * h1 + cos r * h2 + -sin q * cos q * r1 -
    sin r * cos r * q1

/-- `cos B + cos C ≤ tan (a / 2) (tan q + tan r)`. -/
theorem cosB_add_cosC_le {q r : ℝ} (h : IsTri 1 a (π / 2 - q) (π / 2 - r) A B C) (ha : 0 < a)
    (hq0 : 0 ≤ q) (hq : q < π / 2) (hr0 : 0 ≤ r) (hr : r < π / 2) :
    cos B + cos C ≤ tan (a / 2) * (tan q + tan r) := by
  have hs := h.sin_a_pos ha
  have hp := pi_pos
  have cq : 0 < cos q := cos_pos_of_mem_Ioo ⟨by linarith, hq⟩
  have cr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith, hr⟩
  have ca : 0 < cos (a / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [h.a_le]⟩
  have hsum : 0 ≤ sin (q + r) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e1 : tan q + tan r = sin (q + r) / (cos q * cos r) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_add]; field_simp
  have e2 : tan (a / 2) * sin a = 1 - cos a := by
    have s2 : sin a = 2 * sin (a / 2) * cos (a / 2) := by rw [← sin_two_mul]; ring_nf
    have c2 : cos a = 1 - 2 * sin (a / 2) ^ 2 := by
      rw [sin_sq_eq_half_sub]; ring_nf
    rw [tan_eq_sin_div_cos, s2, c2]; field_simp; ring
  rw [e1, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hs
  calc (cos B + cos C) * (cos q * cos r) * sin a = sin (q + r) * (cos (q - r) - cos a) := by
        rw [← h.cosB_add_cosC]; ring
    _ ≤ sin (q + r) * (1 - cos a) := by gcongr; exact cos_le_one _
    _ = tan (a / 2) * sin (q + r) * sin a := by rw [← e2]; ring

end IsTri

/-- `tan ((x - y) / 2) = (cos y - cos x) / (sin x + sin y)`. -/
theorem tan_half_sub {x y : ℝ} (h : sin x + sin y ≠ 0) :
    tan ((x - y) / 2) = (cos y - cos x) / (sin x + sin y) := by
  have h1 : sin x + sin y = 2 * sin ((x + y) / 2) * cos ((x - y) / 2) := by
    have h := sin_sub_sin x (-y)
    rw [sin_neg, sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have h2 := cos_sub_cos y x
  rw [show (y - x) / 2 = -((x - y) / 2) by ring, sin_neg, add_comm y x] at h2
  rw [h1] at h ⊢
  have h3 : sin ((x + y) / 2) ≠ 0 := fun h0 => h (by rw [h0]; ring)
  have h4 : cos ((x - y) / 2) ≠ 0 := fun h0 => h (by rw [h0]; ring)
  rw [h2, tan_eq_sin_div_cos]
  field_simp

/-! ### The feasible sides -/

/-- The sides of triples of lines of a given sign. -/
def feasible (σ : ℝ) : Set (ℝ × ℝ × ℝ) := {p | ∃ A B C, IsTri σ p.1 p.2.1 p.2.2 A B C}

/-- The cube of sides. -/
def sideCube : Set (ℝ × ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 ≤ π / 2) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ π / 2) ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ π / 2}

private lemma exists_angle {u v : ℝ} (hu : 0 ≤ u) (h1 : -u ≤ v) (h2 : v ≤ u) :
    ∃ A, 0 ≤ A ∧ A ≤ π ∧ u * cos A = v := by
  rcases hu.eq_or_lt with rfl | hu
  · exact ⟨0, le_rfl, pi_pos.le, by linarith⟩
  · refine ⟨arccos (v / u), arccos_nonneg _, arccos_le_pi _, ?_⟩
    rw [cos_arccos (by rw [le_div_iff₀ hu]; linarith) (by rw [div_le_iff₀ hu]; linarith)]
    field_simp

private lemma exists_angle_pos {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ π / 2) (hb : b ≤ π / 2) (hc : c ≤ π / 2) (h1 : a ≤ b + c) (h2 : b ≤ a + c)
    (h3 : c ≤ a + b) : ∃ A, 0 ≤ A ∧ A ≤ π ∧ sin b * sin c * cos A = 1 * cos a - cos b * cos c := by
  have hp := pi_pos
  have sb := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
  have sc := sin_nonneg_of_nonneg_of_le_pi hc0 (by linarith)
  refine exists_angle (by positivity) ?_ ?_
  · have := cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith : b + c ≤ π) h1
    rw [cos_add] at this
    linarith
  · have h : |b - c| ≤ a := abs_le.2 ⟨by linarith, by linarith⟩
    have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (b - c)) (by linarith) h
    rw [cos_abs, cos_sub] at this
    linarith

private lemma exists_angle_neg {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ π / 2) (hb : b ≤ π / 2) (hc : c ≤ π / 2) (h : π ≤ a + b + c) :
    ∃ A, 0 ≤ A ∧ A ≤ π ∧ sin b * sin c * cos A = -1 * cos a - cos b * cos c := by
  have hp := pi_pos
  have sb := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
  have sc := sin_nonneg_of_nonneg_of_le_pi hc0 (by linarith)
  have cb := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(π / 2) ≤ b) hb
  have cc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(π / 2) ≤ c) hc
  have ca := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(π / 2) ≤ a) ha
  refine exists_angle (by positivity) ?_ ?_
  · have := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π - a) (by linarith : b + c ≤ π)
      (by linarith)
    rw [cos_add, cos_pi_sub] at this
    linarith
  · have h1 : 0 ≤ cos b * cos c := by positivity
    have h2 : 0 ≤ sin b * sin c := by positivity
    linarith

private lemma le_of_isTri_pos {a b c A B C : ℝ} (h : IsTri 1 a b c A B C) : a ≤ b + c := by
  have hp := pi_pos
  by_contra hlt
  have h1 := cos_lt_cos_of_nonneg_of_le_pi (add_nonneg h.b_nonneg h.c_nonneg)
    (by linarith [h.a_le]) (not_le.1 hlt)
  have h2 := h.cosA
  have s := mul_nonneg h.swap12.sin_a_nonneg h.swap23.swap12.sin_a_nonneg
  have h3 := mul_le_mul_of_nonneg_left (neg_one_le_cos A) s
  rw [cos_add] at h1
  linarith

private lemma pi_le_of_isTri_neg {a b c A B C : ℝ} (h : IsTri (-1) a b c A B C) :
    π ≤ a + b + c := by
  have hp := pi_pos
  by_contra hlt
  have h1 := cos_lt_cos_of_nonneg_of_le_pi (add_nonneg h.b_nonneg h.c_nonneg)
    (by linarith [h.a_nonneg] : π - a ≤ π) (by linarith : b + c < π - a)
  have h2 := h.cosA
  have s := mul_nonneg h.swap12.sin_a_nonneg h.swap23.swap12.sin_a_nonneg
  have h3 := mul_le_mul_of_nonneg_left (neg_one_le_cos A) s
  rw [cos_add, cos_pi_sub] at h1
  linarith

/-- Triangle inequalities, for the sign `+1`. -/
theorem IsTri.triangle {a b c A B C : ℝ} (h : IsTri 1 a b c A B C) :
    a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b :=
  ⟨le_of_isTri_pos h, le_of_isTri_pos h.swap12, le_of_isTri_pos h.swap23.swap12⟩

/-- The perimeter inequality, for the sign `-1`. -/
theorem IsTri.perimeter {a b c A B C : ℝ} (h : IsTri (-1) a b c A B C) : π ≤ a + b + c :=
  pi_le_of_isTri_neg h

/-- For the sign `+1` the possible sides are cut out by the three triangle inequalities. -/
theorem feasible_one : feasible 1 =
    sideCube ∩ {p | p.1 ≤ p.2.1 + p.2.2 ∧ p.2.1 ≤ p.1 + p.2.2 ∧ p.2.2 ≤ p.1 + p.2.1} := by
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨A, B, C, h⟩
    exact ⟨⟨⟨h.a_nonneg, h.a_le⟩, ⟨h.b_nonneg, h.b_le⟩, h.c_nonneg, h.c_le⟩, h.triangle⟩
  · rintro ⟨⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩, h1, h2, h3⟩
    simp only at a0 a1 b0 b1 c0 c1 h1 h2 h3
    obtain ⟨A, A0, A1, hA⟩ := exists_angle_pos a0 b0 c0 a1 b1 c1 h1 h2 h3
    obtain ⟨B, B0, B1, hB⟩ := exists_angle_pos b0 a0 c0 b1 a1 c1 h2 h1 (by linarith)
    obtain ⟨C, C0, C1, hC⟩ := exists_angle_pos c0 a0 b0 c1 a1 b1 h3 (by linarith) (by linarith)
    exact ⟨A, B, C, .inl rfl, a0, b0, c0, a1, b1, c1, A0, B0, C0, A1, B1, C1, hA, hB, hC⟩

/-- For the sign `-1` the possible sides are cut out by the perimeter inequality. -/
theorem feasible_neg_one : feasible (-1) = sideCube ∩ {p | π ≤ p.1 + p.2.1 + p.2.2} := by
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨A, B, C, h⟩
    exact ⟨⟨⟨h.a_nonneg, h.a_le⟩, ⟨h.b_nonneg, h.b_le⟩, h.c_nonneg, h.c_le⟩, h.perimeter⟩
  · rintro ⟨⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩, h⟩
    simp only [Set.mem_ofPred_eq] at a0 a1 b0 b1 c0 c1 h
    obtain ⟨A, A0, A1, hA⟩ := exists_angle_neg a0 b0 c0 a1 b1 c1 h
    obtain ⟨B, B0, B1, hB⟩ := exists_angle_neg b0 a0 c0 b1 a1 c1 (by linarith)
    obtain ⟨C, C0, C1, hC⟩ := exists_angle_neg c0 a0 b0 c1 a1 b1 (by linarith)
    exact ⟨A, B, C, .inr rfl, a0, b0, c0, a1, b1, c1, A0, B0, C0, A1, B1, C1, hA, hB, hC⟩

lemma convex_sideCube : Convex ℝ sideCube := by
  have e : sideCube = Set.Icc 0 (π / 2) ×ˢ Set.Icc 0 (π / 2) ×ˢ Set.Icc 0 (π / 2) := by
    ext ⟨a, b, c⟩; simp [sideCube]; tauto
  rw [e]
  exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- For each sign the set of feasible side triples is convex, so the segment between two feasible
triples is feasible. -/
theorem convex_feasible {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Convex ℝ (feasible σ) := by
  rcases hσ with rfl | rfl
  · rw [feasible_one]
    refine convex_sideCube.inter ?_
    rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩ ⟨a', b', c'⟩ ⟨h1', h2', h3'⟩ s t hs ht -
    simp only at h1 h2 h3 h1' h2' h3'
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> nlinarith
  · rw [feasible_neg_one]
    refine convex_sideCube.inter ?_
    rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' s t hs ht hst
    simp only [Set.mem_ofPred_eq] at h h'
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have e : π = s * π + t * π := by rw [← add_mul, hst, one_mul]
    nlinarith

end FejesToth
