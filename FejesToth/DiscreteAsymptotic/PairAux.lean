module

public import FejesToth.DiscreteAsymptotic.PairCore

/-!
# Auxiliary bounds for points far from the axes
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma cos_ang (v : ℝ) : Real.cos (Real.pi / 2 * ang v) = √(1 - v ^ 2) := by
  rw [show Real.pi / 2 * ang v = Real.arcsin v by rw [ang]; field_simp, Real.cos_arcsin]

lemma cos_defect {u v w : ℝ} (hu : 0 ≤ u) (h : u ^ 2 + v ^ 2 + w ^ 2 = 1) (hv : 2 * v ^ 2 ≤ 1) :
    u ≤ √(1 - v ^ 2) ∧ √(1 - v ^ 2) ≤ u + 2 * w ^ 2 := by
  have h2 : (1 / 2 : ℝ) ≤ √(1 - v ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h3 := Real.sq_sqrt (by linarith : 0 ≤ 1 - v ^ 2)
  set r := √(1 - v ^ 2)
  have h4 : (r - u) * (r + u) = w ^ 2 := by linarith
  have h5 : 0 ≤ r - u := by
    by_contra! hcon
    nlinarith [sq_nonneg w]
  exact ⟨by linarith, by nlinarith⟩

lemma ang_pos_mul {t : ℝ} (ht : |t| ≤ 1) : ∃ c : ℝ, 0 < c ∧ ang t = c * t := by
  rcases eq_or_ne t 0 with rfl | h
  · exact ⟨1, one_pos, by simp [ang_zero]⟩
  have h1 := abs_le_ang' ht
  have h2 : 0 < |t| := abs_pos.2 h
  have h3 : 0 < |ang t| := by linarith
  refine ⟨ang t / t, ?_, by field_simp⟩
  rcases lt_or_gt_of_ne h with h4 | h4
  · refine div_pos_of_neg_of_neg (lt_of_le_of_ne ?_ (abs_pos.1 h3)) h4
    rw [← ang_zero]; exact ang_mono h4.le
  · exact div_pos (lt_of_le_of_ne (ang_nonneg h4.le) (abs_pos.1 h3).symm) h4

lemma mul_nonneg_of_ang {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : 0 ≤ ang u * ang v) :
    0 ≤ u * v := by
  obtain ⟨c, hc, e⟩ := ang_pos_mul hu
  obtain ⟨c', hc', e'⟩ := ang_pos_mul hv
  rw [e, e', show c * u * (c' * v) = c * c' * (u * v) by ring] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

lemma mul_nonpos_of_ang {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : ang u * ang v ≤ 0) :
    u * v ≤ 0 := by
  have := mul_nonneg_of_ang (v := -v) hu (by rwa [abs_neg]) (by rw [ang_neg]; linarith)
  linarith

/-- The size of a small coordinate and its quarter angle. -/
lemma small_coord {t : ℝ} (h : |ang t| ≤ 1 / 100000) (ht : |t| ≤ 1) :
    2 / Real.pi * |t| ≤ |ang t| ∧ |ang t| ≤ 2 / Real.pi * (1 + 1 / 100000) * |t| := by
  have h1 := abs_le_ang' ht
  refine ⟨by rw [abs_ang]; exact le_ang (abs_nonneg _) ht, ?_⟩
  have := ang_lip_small (u := t) (v := 0) (by linarith) (by norm_num)
  rwa [abs_zero, ang_zero, sub_zero, sub_zero, ← abs_ang] at this

/-- Adding a small vector coordinate to a dot product. -/
lemma ang_shift {D U X l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 100000) (hU : |U| ≤ 1 / 2000)
    (h1 : 2 / Real.pi * |X| ≤ l) (h2 : l ≤ 2 / Real.pi * (1 + 1 / 100000) * |X|)
    (hD : |D - U - X| ≤ l / 100000) :
    ang |U| ≤ ang |D| + l * (1 + 1 / 10000) ∧
    (0 ≤ X * U → ang |U| + l * (1 - 1 / 10000) ≤ ang |D|) ∧
    ∀ v, 2 / Real.pi * |U| ≤ v → l * (1 - 1 / 10000) - v ≤ ang |D| := by
  have hp0 := two_div_pi_pos
  have hp1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
  have hp2 : 1 / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]
  have hX : |X| ≤ 2 * l := by nlinarith [abs_nonneg X]
  have e1 : D = (D - U - X) + (U + X) := by ring
  have hD1 : |D| ≤ 1 / 1000 := by
    have t1 := abs_add_le (D - U - X) (U + X)
    have t2 := abs_add_le U X
    rw [← e1] at t1; linarith
  have h3 : |U + X| - l / 100000 ≤ |D| := by
    have := abs_sub_abs_le_abs_sub (U + X) (U + X - D)
    rw [sub_sub_cancel, show U + X - D = -(D - U - X) by ring, abs_neg] at this
    linarith
  have h4 : 2 / Real.pi * (l / 100000) ≤ l / 100000 := by
    have := mul_le_mul_of_nonneg_right hp1 (by positivity : 0 ≤ l / 100000); linarith
  refine ⟨?_, fun hs => ?_, fun v hv => ?_⟩
  · have := ang_lip_small (u := U) (v := D) (by linarith) hD1
    have h5 : |U - D| ≤ |X| + l / 100000 := by
      rw [show U - D = -(D - U - X) + -X by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5
      (by positivity : 0 ≤ 2 / Real.pi * (1 + 1 / 100000))
    have h7 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 100000)
    linarith
  · have h5 : |U + X| = |U| + |X| := by
      rw [abs_add_eq_add_abs_iff]
      rcases le_total 0 X with h | h
      · rcases h.eq_or_lt with h' | h'
        · rw [← h'] at h2; rw [abs_zero, mul_zero] at h2; linarith
        · exact Or.inl ⟨nonneg_of_mul_nonneg_right hs h', h⟩
      · rcases h.eq_or_lt with h' | h'
        · rw [h', abs_zero, mul_zero] at h2; linarith
        · exact Or.inr ⟨nonpos_of_mul_nonneg_right hs h', h⟩
    have h9 : l / 100000 ≤ |X| := by nlinarith [abs_nonneg X]
    have h6 := ang_add_ge (abs_nonneg U) (sub_nonneg.2 h9) (by linarith)
    have h7 := ang_mono (a := |U| + (|X| - l / 100000)) (b := |D|) (by linarith)
    have h8 : (1 + 1 / 100000) * (2 / Real.pi * |X|) ≤ 2 / Real.pi * |X| + l / 100000 := by
      linarith
    linarith
  · have h5 : |X| - |U| ≤ |U + X| := by
      have := abs_sub_abs_le_abs_sub X (-U)
      rw [abs_neg, sub_neg_eq_add, add_comm X] at this; exact this
    have h6 := le_ang (abs_nonneg D) (by linarith)
    have h7 := mul_le_mul_of_nonneg_left (show |X| - |U| - l / 100000 ≤ |D| by linarith) hp0.le
    linarith

end FejesToth.Discrete
