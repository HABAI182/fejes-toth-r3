module

public import FejesToth.DiscreteAsymptotic.Angles
public import FejesToth.DiscreteAsymptotic.PairBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lipschitz bounds for the pair error

`err x c y d` is the probability that `x` and `y` share a cell minus `ang |⟨x, y⟩|`. Replacing a
point by its projection to a coordinate great circle changes the error by at most three times the
removed coordinate.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- The pair error. -/
noncomputable def err (x : Fin 3 → ℝ) (c : (Fin 3 → ℝ) → Fin 3) (y : Fin 3 → ℝ)
    (d : (Fin 3 → ℝ) → Fin 3) : ℝ := psame c d - ang |dot x y|

lemma err_comm (x : Fin 3 → ℝ) (c : (Fin 3 → ℝ) → Fin 3) (y : Fin 3 → ℝ)
    (d : (Fin 3 → ℝ) → Fin 3) : err x c y d = err y d x c := by
  rw [err, err, psame_comm, dot_comm]

/-! ### Lipschitz bounds for `ang` -/

lemma ang_lip {r C u v : ℝ} (hr : r < 1) (hC : 2 / Real.pi * (1 / √(1 - r ^ 2)) ≤ C)
    (hu : |u| ≤ r) (hv : |v| ≤ r) : |ang u - ang v| ≤ C * |u - v| := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hu
  have h1 (x : ℝ) (hx : x ∈ Icc (-r) r) :
      HasDerivWithinAt ang (2 / Real.pi * (1 / √(1 - x ^ 2))) (Icc (-r) r) x :=
    ((Real.hasDerivAt_arcsin (by linarith [hx.1])
      (by linarith [hx.2])).const_mul _).hasDerivWithinAt
  have h2 (x : ℝ) (hx : x ∈ Icc (-r) r) : ‖2 / Real.pi * (1 / √(1 - x ^ 2))‖ ≤ C := by
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ two_div_pi_pos.le) hC
    have h3 : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.1 hx.2
    have h4 : 0 < 1 - r ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h4) (Real.sqrt_le_sqrt (by linarith))
  have := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2
    (abs_le.1 hv) (abs_le.1 hu)
  simpa [Real.norm_eq_abs] using this

lemma ang_abs_lip {r C u v : ℝ} (hr : r < 1) (hC : 2 / Real.pi * (1 / √(1 - r ^ 2)) ≤ C)
    (hu : |u| ≤ r) (hv : |v| ≤ r) : ang |u| - ang |v| ≤ C * |u - v| := by
  rw [← abs_ang, ← abs_ang]
  exact (abs_sub_abs_le_abs_sub _ _).trans (ang_lip hr hC hu hv)

/-- `ang` is `1`-Lipschitz on `[-3 / 4, 3 / 4]`. -/
lemma ang_lip_one {u v : ℝ} (hu : |u| ≤ 3 / 4) (hv : |v| ≤ 3 / 4) :
    ang |u| - ang |v| ≤ |u - v| := by
  rw [← one_mul |u - v|]
  refine ang_abs_lip (by norm_num) ?_ hu hv
  have h1 : (0.66 : ℝ) ≤ √(1 - (3 / 4) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : 1 / √(1 - (3 / 4 : ℝ) ^ 2) ≤ 1 / 0.66 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : 2 / Real.pi ≤ 0.64 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
  calc _ ≤ 0.64 * (1 / 0.66) := mul_le_mul h3 h2 (by positivity) (by norm_num)
    _ ≤ (1 : ℝ) := by norm_num

/-- Near `0` the Lipschitz constant of `ang` is close to `2 / π`. -/
lemma ang_lip_small {u v : ℝ} (hu : |u| ≤ 1 / 1000) (hv : |v| ≤ 1 / 1000) :
    ang |u| - ang |v| ≤ 2 / Real.pi * (1 + 1 / 100000) * |u - v| := by
  refine ang_abs_lip (by norm_num) ?_ hu hv
  refine mul_le_mul_of_nonneg_left ?_ two_div_pi_pos.le
  have h1 : (1 - 1 / 200000 : ℝ) ≤ √(1 - (1 / 1000) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  exact (one_div_le_one_div_of_le (by norm_num) h1).trans (by norm_num)

/-- `ang` grows at least at rate `2 / π`. -/
lemma ang_add_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    ang u + 2 / Real.pi * v ≤ ang (u + v) := by
  have h1 := Real.arcsin_nonneg.2 hu
  have h2 : Real.arcsin u ≤ Real.arcsin (u + v) := Real.monotone_arcsin (by linarith)
  have h3 : u + v - u ≤ Real.arcsin (u + v) - Real.arcsin u := by
    have e1 := Real.sin_arcsin (x := u) (by linarith) (by linarith)
    have e2 := Real.sin_arcsin (x := u + v) (by linarith) h
    have h4 := (abs_le.1 (Real.abs_sin_sub_sin_le (Real.arcsin (u + v)) (Real.arcsin u))).2
    rwa [e1, e2, abs_of_nonneg (by linarith)] at h4
  have h4 := mul_le_mul_of_nonneg_left h3 two_div_pi_pos.le
  rw [ang, ang]; linarith

lemma abs_le_ang {t : ℝ} (h : |t| ≤ 1) : |t| ≤ Real.pi / 2 * |ang t| := by
  have h1 := le_ang (abs_nonneg t) h
  rw [abs_ang]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi / 2)
  have e : Real.pi / 2 * (2 / Real.pi * |t|) = |t| := by field_simp
  linarith

lemma abs_le_ang' {t : ℝ} (h : |t| ≤ 1) : |t| ≤ 1.58 * |ang t| := by
  refine (abs_le_ang h).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith [Real.pi_lt_d2]

lemma abs_ang_le {t : ℝ} (h : |t| ≤ 1) : |ang t| ≤ |t| := by
  rw [abs_ang]; exact ang_le (abs_nonneg _) h

/-! ### Projection to a circle -/

lemma lineAngle_toLp (x y : Fin 3 → ℝ) :
    ang |dot x y| = 1 - 2 / Real.pi * lineAngle (WithLp.toLp 2 x : E3) (WithLp.toLp 2 y : E3) := by
  rw [lineAngle_eq_ang]
  have : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring_nf

lemma norm_toLp {x : Fin 3 → ℝ} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    ‖(WithLp.toLp 2 x : E3)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [h]

lemma ang_dot_lip {x y y' : Fin 3 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1)
    (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) (hy' : y' 0 ^ 2 + y' 1 ^ 2 + y' 2 ^ 2 = 1) :
    ang |dot x y'| ≤ ang |dot x y| + ‖(WithLp.toLp 2 y' - WithLp.toLp 2 y : E3)‖ := by
  rw [lineAngle_toLp, lineAngle_toLp]
  have h1 := lineAngle_triangle (norm_toLp hx) (norm_toLp hy') (norm_toLp hy)
  have h2 := lineAngle_le_norm (norm_toLp hy') (norm_toLp hy)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) two_div_pi_pos.le
  have e : 2 / Real.pi * (Real.pi / 2 * ‖(WithLp.toLp 2 y' - WithLp.toLp 2 y : E3)‖) =
      ‖(WithLp.toLp 2 y' - WithLp.toLp 2 y : E3)‖ := by field_simp
  rw [mul_add, e] at h3
  linarith

lemma sum_sq_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ) :
    f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

lemma Rep.unit {i j k : Fin 3} {x : Fin 3 → ℝ} (h : Rep i j k x) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [sum_sq_perm h.ij h.ik h.jk fun m => x m ^ 2]; exact h.norm

/-- The projection of a point near axis `i` which removes the coordinate `j`. -/
noncomputable def prj (j k : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun m =>
  if m = j then 0 else if m = k then y k else √(1 - y k ^ 2)

section

variable {i j k : Fin 3} {y : Fin 3 → ℝ}

lemma prj_j : prj j k y j = 0 := by simp [prj]

lemma prj_k (h : j ≠ k) : prj j k y k = y k := by simp [prj, h.symm]

lemma prj_i (h : i ≠ j) (h' : i ≠ k) : prj j k y i = √(1 - y k ^ 2) := by simp [prj, h, h']

lemma Rep.two_sq (h : Rep i j k y) : 2 * y k ^ 2 ≤ 1 := by
  have h1 : y k ^ 2 ≤ y i ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h.dom).1]) (abs_le.1 h.dom).2
  linarith [h.norm, sq_nonneg (y j)]

lemma Rep.prj (h : Rep i j k y) : CircleRep i j k (prj j k y) := by
  have h2 := h.two_sq
  refine ⟨⟨h.ij, h.ik, h.jk, ?_, ?_, ?_⟩, prj_j⟩
  · rw [prj_i h.ij h.ik, prj_j, prj_k h.jk, Real.sq_sqrt (by linarith)]; ring
  · rw [prj_j, abs_zero]; positivity
  · rw [prj_i h.ij h.ik, prj_k h.jk]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)

lemma Rep.abs_le_one (h : Rep i j k y) (m : Fin 3) : |y m| ≤ 1 := by
  have hu := h.unit
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

lemma norm_prj_sub_le (h : Rep i j k y) :
    ‖(WithLp.toLp 2 (Discrete.prj j k y) - WithLp.toLp 2 y : E3)‖ ≤ 2 * |ang (y j)| := by
  have h2 := h.two_sq
  have h3 := h.pos
  have h4 : |y j| ≤ y i := h.lean.trans h.dom
  set r := √(1 - y k ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - y k ^ 2 := Real.sq_sqrt (by linarith)
  have h5 : y i ≤ r := Real.le_sqrt_of_sq_le (by linarith [h.norm, sq_nonneg (y j)])
  have h6 : r - y i ≤ |y j| := by
    by_contra! hcon
    have h7 : (r - y i) * (r + y i) = |y j| ^ 2 := by rw [sq_abs]; linarith [h.norm]
    nlinarith [abs_nonneg (y j)]
  have h6' : 2 * (r - y i) ≤ |y j| := by
    by_contra! hcon
    have h7 : (r - y i) * (r + y i) = |y j| ^ 2 := by rw [sq_abs]; linarith [h.norm]
    nlinarith [abs_nonneg (y j)]
  have h8 := abs_le_ang' (h.abs_le_one j)
  have h9 : ‖(WithLp.toLp 2 (Discrete.prj j k y) - WithLp.toLp 2 y : E3)‖ ^ 2 =
      (r - y i) ^ 2 + (y j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have := sum_sq_perm h.ij h.ik h.jk
      fun m => ‖(WithLp.toLp 2 (Discrete.prj j k y) - WithLp.toLp 2 y : E3) m‖ ^ 2
    rw [this]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [prj_i h.ij h.ik, prj_j, prj_k h.jk]
    ring
  refine le_of_sq_le_sq (?_ : _ ≤ (2 * |ang (y j)|) ^ 2) (by positivity)
  rw [h9, ← sq_abs (y j)]
  nlinarith [abs_nonneg (y j), abs_nonneg (ang (y j))]

lemma psame_prj_le (h : Rep i j k y) (c : (Fin 3 → ℝ) → Fin 3) :
    psame c (cell i j k y) ≤ psame c (cell i j k (Discrete.prj j k y)) + |ang (y j)| := by
  have h1 : {τ | c τ = cell i j k y τ} ⊆ {τ | c τ = cell i j k (Discrete.prj j k y) τ} ∪
      {τ | τ k ∈ {t | Flip (orient i j * ang (y j)) t}} := by
    intro τ hτ
    have hτ' : c τ = cell i j k y τ := hτ
    by_cases hf : Flip (orient i j * ang (y j)) (τ k)
    · exact Or.inr hf
    · refine Or.inl (hτ'.trans ?_)
      unfold cell
      rw [prj_j, prj_k h.jk, ang_zero, mul_zero]
      simp only [hf, flip_zero, ite_false]
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [cube_slab]
  exact (flip_prob_le _).trans_eq (abs_orient_mul _ _ _)

/-- Projecting a point changes the error by at most three times its smallest coordinate. -/
lemma err_prj_le {x : Fin 3 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (h : Rep i j k y)
    (c : (Fin 3 → ℝ) → Fin 3) :
    err x c y (cell i j k y) ≤
      err x c (Discrete.prj j k y) (cell i j k (Discrete.prj j k y)) + 3 * |ang (y j)| := by
  have h1 := psame_prj_le h c
  have h2 := ang_dot_lip hx h.unit h.prj.toRep.unit
  have h3 := norm_prj_sub_le h
  unfold err
  linarith

/-- Crude bound for all pairs. -/
lemma err_le {i' j' k' : Fin 3} {x : Fin 3 → ℝ} (hx : Rep i' j' k' x) (hy : Rep i j k y) :
    err x (cell i' j' k' x) y (cell i j k y) ≤ 3 * |ang (x j')| + 3 * |ang (y j)| := by
  have h1 := err_prj_le hx.unit hy (cell i' j' k' x)
  have h2 := err_prj_le hy.prj.toRep.unit hx (cell i j k (Discrete.prj j k y))
  have h3 := circle_pair hy.prj hx.prj
  rw [err_comm _ _ x] at h2
  unfold err at *
  linarith

end

end FejesToth.Discrete
