module

public import FejesToth.DiscreteAsymptotic.NonCrossPairs

/-!
# The finite inequality behind Case I

`noncross_finite`: a family with about `M / 3` points near `e` and the others near the equator of
`e` satisfies the discrete bound if no direction of the equator is close to carrying `1 / 3` of the
family, uniformly over a partition into small cells.
-/

@[expose] public section

open Finset

namespace FejesToth.Discrete

/-- The arithmetic at the end of Case I. -/
lemma noncross_arith {c δ R P G L : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ c / 1000) (hR : 0 ≤ R) (hG : 0 ≤ G) (hL : 0 ≤ L) (hRP : R ≤ (1 + δ) * P)
    (h : (1 + c) * (P + G) ≤ 2 * L + c / 15 * R) :
    R + (1 + 4 * δ) * G + c / 12 * L + c / 4 * R ≤ 2 * L := by
  set T := R + (1 + 4 * δ) * G with hT
  have hP : 0 ≤ P := by
    by_contra! hP
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 + δ) hP]
  have h1 : T ≤ (1 + c / 250) * (P + G) := by
    have := mul_le_mul_of_nonneg_right hδ hG
    have := mul_le_mul_of_nonneg_right hδ hP
    have := mul_nonneg hc0.le hP
    rw [hT]; linarith
  have hRT : R ≤ T := by
    have : 0 ≤ (1 + 4 * δ) * G := by positivity
    linarith
  have hT0 : 0 ≤ T := hR.trans hRT
  have h2 : (1 + c) * T ≤ (1 + c / 250) * (2 * L + c / 15 * T) := by
    calc (1 + c) * T ≤ (1 + c) * ((1 + c / 250) * (P + G)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 + c / 250) * ((1 + c) * (P + G)) := by ring
      _ ≤ (1 + c / 250) * (2 * L + c / 15 * T) := mul_le_mul_of_nonneg_left
          (h.trans (by linarith [mul_le_mul_of_nonneg_left hRT (by positivity : 0 ≤ c / 15)]))
          (by linarith)
  have h3 : (1 + 9 / 10 * c) * T ≤ (1 + c / 250) * (2 * L) := by
    have h4 : (1 + c / 250) * (c / 15 * T) ≤ c / 10 * T := by
      have : 0 ≤ c * T := by positivity
      have h5 : (1 + c / 250) * (c * T) ≤ 3 / 2 * (c * T) :=
        mul_le_mul_of_nonneg_right (by linarith) this
      linarith
    linarith
  have h4 : (1 + c / 4) * T ≤ (2 - c / 12) * L := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + 9 / 10 * c)
    calc (1 + 9 / 10 * c) * ((1 + c / 4) * T) = (1 + c / 4) * ((1 + 9 / 10 * c) * T) := by ring
      _ ≤ (1 + c / 4) * ((1 + c / 250) * (2 * L)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = ((1 + c / 4) * (1 + c / 250) * 2) * L := by ring
      _ ≤ ((1 + 9 / 10 * c) * (2 - c / 12)) * L :=
          mul_le_mul_of_nonneg_right (by nlinarith) hL
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_left hRT (by positivity : 0 ≤ c / 4)]

variable {M N : ℕ}

lemma sum_split (Z : Finset (Fin M)) (F : Fin M → Fin M → ℝ) :
    ∑ a, ∑ b, F a b = ∑ a ∈ Z, ∑ b ∈ Z, F a b + ∑ a ∈ Z, ∑ b ∈ Zᶜ, F a b +
      (∑ a ∈ Zᶜ, ∑ b ∈ Z, F a b + ∑ a ∈ Zᶜ, ∑ b ∈ Zᶜ, F a b) := by
  rw [← Finset.sum_add_sum_compl Z]
  simp_rw [← Finset.sum_add_sum_compl Z (fun b => F _ b), Finset.sum_add_distrib]

/-- The total error of the pairs in different cells. -/
lemma noncross_error (H B : Finset (Fin M)) (s : Fin M → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hB : #B ≤ κ * M) :
    ∑ w ∈ H, ∑ w' ∈ H, (((if w ∈ B then (1 : ℝ) else 0) * (if w' ∈ B then 1 else 0) +
      7 * κ) * (1.6 * (|s w| + |s w'|))) ≤ 26 * κ * (M * ∑ w ∈ H, |s w|) := by
  have hHcard : (#H : ℝ) ≤ M := by exact_mod_cast (card_le_univ H).trans_eq (Fintype.card_fin M)
  have hS0 : 0 ≤ ∑ w ∈ H, |s w| := sum_nonneg fun _ _ => abs_nonneg _
  have e1 : ∑ w ∈ H, ∑ w' ∈ H, (((if w ∈ B then (1 : ℝ) else 0) * (if w' ∈ B then 1 else 0) +
      7 * κ) * (1.6 * (|s w| + |s w'|))) ≤ ∑ w ∈ H, ∑ w' ∈ H,
      1.6 * ((|s w| * (if w' ∈ B then 1 else 0) + (if w ∈ B then 1 else 0) * |s w'|) +
        7 * κ * (|s w| + |s w'|)) := by
    refine sum_le_sum fun w _ => sum_le_sum fun w' _ => ?_
    have := abs_nonneg (s w); have := abs_nonneg (s w')
    split_ifs <;> linarith
  have e2 : ∑ w ∈ H, (if w ∈ B then (1 : ℝ) else 0) ≤ κ * M := by
    refine le_trans ?_ hB
    rw [sum_boole]
    exact_mod_cast card_le_card fun w hw => (mem_filter.1 hw).2
  refine e1.trans ?_
  have e7 : ∑ w ∈ H, ∑ w' ∈ H, 1.6 * ((|s w| * (if w' ∈ B then 1 else 0) +
      (if w ∈ B then 1 else 0) * |s w'|) + 7 * κ * (|s w| + |s w'|)) =
      1.6 * (2 * ((∑ w ∈ H, |s w|) * ∑ w ∈ H, (if w ∈ B then (1 : ℝ) else 0)) +
        7 * κ * (2 * (#H * ∑ w ∈ H, |s w|))) := by
    simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    ring
  rw [e7]
  have e3 := mul_le_mul_of_nonneg_left e2 hS0
  have e4 := mul_le_mul_of_nonneg_right hHcard hS0
  have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ κ)
  have e6 : 0 ≤ κ * (M * ∑ w ∈ H, |s w|) := by positivity
  linarith

/-- The energy inequality summed over the cells. -/
lemma noncross_energy (x : Fin M → E3) (Z H : Finset (Fin M))
    (cell : Fin M → Fin N) (y : Fin N → E3) {c k δ : ℝ} {e : E3} (hM0 : (0 : ℝ) < M)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 100) (hk0 : 0 < k) (hk1 : k ≤ c / 2) (hδ1 : δ ≤ k / 1000)
    (hcell : ∀ w ∈ H, ‖x w - y (cell w)‖ ≤ c / 100)
    (hspread : ∀ a ∈ Z, ∀ b ∈ Z,
      (1 / 3 + c) * M * ‖x a - x b‖ ≤ ∑ w ∈ H, |(inner ℝ (x a - x b) (x w) : ℝ)|)
    (hb : ∀ j, (#{w ∈ H | cell w = j} : ℝ) ≤ (1 / 3 - k) * M)
    (hZ1 : (1 / 3 - δ) * M ≤ #Z) (hZ2 : #Z ≤ (1 / 3 + δ) * M) (hZ0 : (0 : ℝ) < #Z) :
    (1 + c) * ∑ a ∈ Z, ∑ b ∈ Z, ‖x a - x b‖ + (1 + k) * ∑ w ∈ H, ∑ w' ∈ H,
        (if cell w = cell w' then |(inner ℝ e (x w) : ℝ) - inner ℝ e (x w')| else 0) ≤
      2 * ∑ a ∈ Z, ∑ w ∈ H, |(inner ℝ (x a) (x w) : ℝ)| +
        2 * (c / 100) * (M * ∑ a ∈ Z, ‖x a - e‖) := by
  have hHcard : (#H : ℝ) ≤ M := by exact_mod_cast (card_le_univ H).trans_eq (Fintype.card_fin M)
  set s : Fin M → ℝ := fun w => inner ℝ e (x w) with hs
  set L := ∑ a ∈ Z, ∑ w ∈ H, |(inner ℝ (x a) (x w) : ℝ)| with hL
  set P := ∑ a ∈ Z, ∑ b ∈ Z, ‖x a - x b‖ with hP
  set G := ∑ w ∈ H, ∑ w' ∈ H, (if cell w = cell w' then |s w - s w'| else 0) with hG
  set U := ∑ a ∈ Z, ‖x a - e‖ with hU
  have hU0 : 0 ≤ U := sum_nonneg fun _ _ => norm_nonneg _
  have hj (j : Fin N) : ∑ w ∈ H with cell w = j,
        ∑ a ∈ Z, ∑ b ∈ Z, |(inner ℝ (x a - x b) (y (cell w)) : ℝ)| +
      (1 + k) * #Z * ∑ w ∈ H with cell w = j, ∑ w' ∈ H,
        (if cell w = cell w' then |s w - s w'| else 0) ≤
      2 * #Z * ∑ w ∈ H with cell w = j, ∑ a ∈ Z,
        (|(inner ℝ (x a) (x w) : ℝ)| + c / 100 * ‖x a - e‖) := by
    have h1 := cell_energy Z {w ∈ H | cell w = j} (fun a => (inner ℝ (x a - e) (y j) : ℝ))
      (fun w => -s w) (k := k) (by
        have h2 := mul_le_mul_of_nonneg_left (hb j) (by linarith : 0 ≤ 1 + k)
        have h3 : (1 + k) * ((1 / 3 - k) * M) ≤ (1 / 3 - δ) * M := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hM0.le
        linarith)
    have t1 : ∑ w ∈ H with cell w = j, ∑ a ∈ Z, ∑ b ∈ Z,
        |(inner ℝ (x a - x b) (y (cell w)) : ℝ)| = #{w ∈ H | cell w = j} *
        ∑ a ∈ Z, ∑ b ∈ Z, |(inner ℝ (x a - e) (y j) : ℝ) - inner ℝ (x b - e) (y j)| := by
      rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, nsmul_eq_mul]
      simp_rw [← inner_sub_left, sub_sub_sub_cancel_right]
    have t2 : ∑ w ∈ H with cell w = j, ∑ w' ∈ H,
        (if cell w = cell w' then |s w - s w'| else 0) =
        ∑ w ∈ H with cell w = j, ∑ w' ∈ H with cell w' = j, |-s w - -s w'| := by
      refine sum_congr rfl fun w hw => ?_
      rw [sum_filter]
      refine sum_congr rfl fun w' _ => ?_
      rw [(mem_filter.1 hw).2, neg_sub_neg, abs_sub_comm]
      simp only [eq_comm]
    have t3 : ∑ a ∈ Z, ∑ w ∈ H with cell w = j, |(inner ℝ (x a - e) (y j) : ℝ) - -s w| ≤
        ∑ w ∈ H with cell w = j, ∑ a ∈ Z,
          (|(inner ℝ (x a) (x w) : ℝ)| + c / 100 * ‖x a - e‖) := by
      rw [sum_comm]
      refine sum_le_sum fun w hw => sum_le_sum fun a _ => ?_
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      have e1 : (inner ℝ (x a - e) (y j) : ℝ) - -s w =
          inner ℝ (x a) (x w) - inner ℝ (x a - e) (x w - y j) := by
        simp only [hs, inner_sub_left, inner_sub_right]; ring
      rw [e1]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := hcell w hw1
      rw [hw2] at this
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    rw [t1, t2]
    exact h1.trans (mul_le_mul_of_nonneg_left t3 (by positivity))
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => hj j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_fiberwise, sum_fiberwise, sum_fiberwise,
    ← hG] at h1
  have h2 : (1 + c) * #Z * P ≤
      ∑ w ∈ H, ∑ a ∈ Z, ∑ b ∈ Z, |(inner ℝ (x a - x b) (y (cell w)) : ℝ)| := by
    rw [sum_comm, hP, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun b hb => ?_
    have h3 : ∑ w ∈ H, |(inner ℝ (x a - x b) (x w) : ℝ)| ≤
        ∑ w ∈ H, (|(inner ℝ (x a - x b) (y (cell w)) : ℝ)| + c / 100 * ‖x a - x b‖) := by
      refine sum_le_sum fun w hw => ?_
      have e1 : (inner ℝ (x a - x b) (x w) : ℝ) = inner ℝ (x a - x b) (y (cell w)) +
          inner ℝ (x a - x b) (x w - y (cell w)) := by rw [inner_sub_right]; ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hcell w hw) (norm_nonneg _)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h3
    have h4 := hspread a ha b hb
    have hn := norm_nonneg (x a - x b)
    have h5 := mul_le_mul_of_nonneg_right hHcard (by positivity : 0 ≤ c / 100 * ‖x a - x b‖)
    have h6 : (1 + c) * #Z ≤ (1 / 3 + c - c / 100) * M := by
      refine (mul_le_mul_of_nonneg_left hZ2 (by linarith)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hM0.le
    have h7 := mul_le_mul_of_nonneg_right h6 hn
    linarith
  have h3 : ∑ w ∈ H, ∑ a ∈ Z, (|(inner ℝ (x a) (x w) : ℝ)| + c / 100 * ‖x a - e‖) ≤
      L + c / 100 * (M * U) := by
    rw [sum_comm]
    simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [← hU, ← hL]
    have := mul_le_mul_of_nonneg_right hHcard (by positivity : 0 ≤ c / 100 * U)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (#Z : ℝ))
  refine le_of_mul_le_mul_left ?_ hZ0
  linarith

/-- The pairs of points near the equator. -/
lemma noncross_block (x : Fin M → E3) (hx : ∀ a, ‖x a‖ = 1) (H B : Finset (Fin M))
    (cell : Fin M → Fin N) (y : Fin N → E3) {c κ δ ω : ℝ} {e : E3} (he : ‖e‖ = 1)
    (hc1 : c ≤ 1 / 100) (hκ0 : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδω : 100 * δ ≤ ω) (hδ : δ ≤ κ * ω)
    (hω : ω ≤ 1) (u : Fin M → E3) (hu1 : ∀ w ∈ H, ‖u w‖ = 1)
    (hu2 : ∀ w ∈ H, (inner ℝ (u w) e : ℝ) = 0)
    (hu3 : ∀ w ∈ H, x w = lift e (u w) (Real.arcsin (inner ℝ e (x w))))
    (hsH : ∀ w ∈ H, |(inner ℝ e (x w) : ℝ)| ≤ δ)
    (hcell : ∀ w ∈ H, ‖x w - y (cell w)‖ ≤ c / 100)
    (hfar : ∀ w ∈ H, ∀ w' ∈ H, cell w ≠ cell w' →
      (w ∈ B ∧ w' ∈ B) ∨ ω ≤ lineAngle (x w) (x w')) :
    ∑ w ∈ H, ∑ w' ∈ H, lineAngle (x w) (x w') ≤ ∑ w ∈ H, ∑ w' ∈ H, lineAngle (u w) (u w') +
      ((1 + 4 * δ) * ∑ w ∈ H, ∑ w' ∈ H,
        (if cell w = cell w' then |(inner ℝ e (x w) : ℝ) - inner ℝ e (x w')| else 0) +
        ∑ w ∈ H, ∑ w' ∈ H, (((if w ∈ B then 1 else 0) * (if w' ∈ B then 1 else 0) + 7 * κ) *
          (1.6 * (|(inner ℝ e (x w) : ℝ)| + |(inner ℝ e (x w') : ℝ)|)))) := by
  set s : Fin M → ℝ := fun w => inner ℝ e (x w) with hs
  have hω0 : 0 ≤ ω := by linarith
  have hsH1 {w} (hw : w ∈ H) : |s w| ≤ 1 := (hsH w hw).trans (by linarith)
  have hhs {w} (hw : w ∈ H) : |Real.arcsin (s w)| ≤ 1.6 * |s w| := abs_arcsin_le (hsH1 hw)
  have hh {w} (hw : w ∈ H) : |Real.arcsin (s w)| ≤ 1.6 * δ := by linarith [hhs hw, hsH w hw]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w' hw' => ?_
  have q0 : 0 ≤ ((if w ∈ B then (1 : ℝ) else 0) * (if w' ∈ B then 1 else 0) + 7 * κ) := by
    have : 0 ≤ (if w ∈ B then (1 : ℝ) else 0) * (if w' ∈ B then 1 else 0) := by
      split_ifs <;> simp
    positivity
  have h1 := hhs hw; have h2 := hhs hw'
  have h3 := hh hw; have h4 := hh hw'
  have q1 : 0 ≤ 1.6 * (|s w| + |s w'|) := by positivity
  by_cases hc : cell w = cell w'
  · rw [ite_eq_left hc]
    have k1 : ‖x w - x w'‖ ≤ c / 50 := by
      have := norm_sub_le_norm_sub_add_norm_sub (x w) (y (cell w)) (x w')
      have := hcell w hw
      have h6 := hcell w' hw'
      rw [← hc, norm_sub_rev] at h6
      linarith
    have k2 : 1 / 2 ≤ (inner ℝ (x w) (x w') : ℝ) := by
      have h6 := norm_sub_sq_real (x w) (x w')
      rw [hx, hx] at h6
      have : ‖x w - x w'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      linarith
    have k3 : 0 ≤ (inner ℝ (u w) (u w') : ℝ) := by
      have h6 := inner_lift he (hu2 w hw) (hu2 w' hw') (Real.arcsin (s w)) (Real.arcsin (s w'))
      rw [← hu3 w hw, ← hu3 w' hw', Real.sin_arcsin (abs_le.1 (hsH1 hw)).1 (abs_le.1 (hsH1 hw)).2,
        Real.sin_arcsin (abs_le.1 (hsH1 hw')).1 (abs_le.1 (hsH1 hw')).2] at h6
      have h7 : s w * s w' ≤ 1 / 4 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have := mul_le_mul (hsH w hw) (hsH w' hw') (abs_nonneg _) hδ0
        have : δ * δ ≤ 1 / 4 := by nlinarith
        linarith
      by_contra! h8
      have h9 := mul_nonneg (Real.cos_arcsin_nonneg (s w)) (Real.cos_arcsin_nonneg (s w'))
      linarith [mul_nonpos_of_nonneg_of_nonpos h9 h8.le]
    have k4 := lineAngle_heights_le he (hu1 w hw) (hu1 w' hw') (hu2 w hw) (hu2 w' hw') k3
      (s := Real.arcsin (s w)) (t := Real.arcsin (s w')) (by
        have := abs_sub (Real.arcsin (s w)) (Real.arcsin (s w'))
        linarith [Real.pi_gt_three])
    rw [← hu3 w hw, ← hu3 w' hw'] at k4
    have k5 := abs_sub_le_sin (d := 1.6 * δ) (by linarith) h3 h4
    rw [Real.sin_arcsin (abs_le.1 (hsH1 hw)).1 (abs_le.1 (hsH1 hw)).2,
        Real.sin_arcsin (abs_le.1 (hsH1 hw')).1 (abs_le.1 (hsH1 hw')).2] at k5
    have k6 := mul_nonneg hδ0 (abs_nonneg (s w - s w'))
    linarith [mul_nonneg q0 q1]
  · rw [ite_eq_right hc, mul_zero, zero_add]
    rcases hfar w hw w' hw' hc with ⟨h5, h6⟩ | h5
    · have k1 := lift_pair_le he (hu1 w hw) (hu1 w' hw') (hu2 w hw) (hu2 w' hw')
        (s := Real.arcsin (s w)) (t := Real.arcsin (s w')) (by linarith)
      rw [← hu3 w hw, ← hu3 w' hw'] at k1
      rw [ite_eq_left h5, ite_eq_left h6]
      have k2 : 0 ≤ 7 * κ * (1.6 * (|s w| + |s w'|)) := by positivity
      linarith
    · rw [hu3 w hw, hu3 w' hw'] at h5
      have k1 := lift_pair_far he (hu1 w hw) (hu1 w' hw') (hu2 w hw) (hu2 w' hw')
        (θ := 7 * κ) (by positivity) h5
        (by linarith)
        (by linarith) hω
      rw [← hu3 w hw, ← hu3 w' hw'] at k1
      have k2 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 7 * κ)
      have k3 : 0 ≤ (if w ∈ B then (1 : ℝ) else 0) * (if w' ∈ B then 1 else 0) *
          (1.6 * (|s w| + |s w'|)) := mul_nonneg (by split_ifs <;> simp) q1
      linarith

/-- **Case I, finite form.** -/
theorem noncross_finite (x : Fin M → E3) (hx : ∀ a, ‖x a‖ = 1) (Z B : Finset (Fin M))
    (cell : Fin M → Fin N) (y : Fin N → E3) {c k δ ω : ℝ} {e : E3} (he : ‖e‖ = 1)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 100) (hk0 : 0 < k) (hk1 : k ≤ c / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ k / 1000 * ω) (hω : ω ≤ 1)
    (hmin : ∀ a ∈ Z, ∑ b ∈ Z, lineAngle e (x b) ≤ ∑ b ∈ Z, lineAngle (x a) (x b))
    (hZe : ∀ a ∈ Z, 0 ≤ (inner ℝ e (x a) : ℝ))
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, ‖x a - x b‖ ≤ δ)
    (hH : ∀ w ∈ Zᶜ, |(inner ℝ e (x w) : ℝ)| ≤ δ)
    (hcell : ∀ w ∈ Zᶜ, ‖x w - y (cell w)‖ ≤ c / 100)
    (hspread : ∀ a ∈ Z, ∀ b ∈ Z,
      (1 / 3 + c) * M * ‖x a - x b‖ ≤ ∑ w ∈ Zᶜ, |(inner ℝ (x a - x b) (x w) : ℝ)|)
    (hb : ∀ j, (#{w ∈ Zᶜ | cell w = j} : ℝ) ≤ (1 / 3 - k) * M)
    (hZ1 : (1 / 3 - δ) * M ≤ #Z) (hZ2 : #Z ≤ (1 / 3 + δ) * M) (hB : #B ≤ k / 1000 * M)
    (hfar : ∀ w ∈ Zᶜ, ∀ w' ∈ Zᶜ, cell w ≠ cell w' →
      (w ∈ B ∧ w' ∈ B) ∨ ω ≤ lineAngle (x w) (x w')) :
    ∑ a, ∑ b, lineAngle (x a) (x b) ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hω0 : 0 ≤ ω := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (by positivity : 0 < k / 1000) h]
  have hδ1 : δ ≤ k / 1000 :=
    hδ.trans (by linarith [mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ k / 1000)])
  have hδω : 100 * δ ≤ ω := by linarith [mul_le_mul_of_nonneg_right (by linarith : k ≤ 1 / 100) hω0]
  set H := Zᶜ with hHdef
  set s : Fin M → ℝ := fun w => inner ℝ e (x w) with hs
  set κ := k / 1000 with hκ
  have hZpos : (33 : ℝ) / 100 * M ≤ #Z :=
    (mul_le_mul_of_nonneg_right (by linarith) hM0.le).trans hZ1
  have hZ0 : (0 : ℝ) < #Z := by linarith
  have hHcard : (#H : ℝ) ≤ M := by exact_mod_cast (card_le_univ H).trans_eq (Fintype.card_fin M)
  have hsH {w} (hw : w ∈ H) : |s w| ≤ δ := hH w hw
  have hlift : ∀ w ∈ H, ∃ a : E3, ‖a‖ = 1 ∧ (inner ℝ a e : ℝ) = 0 ∧
      x w = lift e a (Real.arcsin (s w)) := fun w hw =>
    exists_lift he (hx w) ((hsH hw).trans_lt (by linarith))
  choose! u hu1 hu2 hu3 using hlift
  -- the reference family
  have href : ∑ a, ∑ b, lineAngle (if a ∈ Z then e else u a) (if b ∈ Z then e else u b) ≤
      Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
    refine axis_equator he _ (fun a => ?_) fun a => ?_ <;> split_ifs with h
    · exact he
    · exact hu1 a (mem_compl.2 h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by rw [real_inner_comm]; exact hu2 a (mem_compl.2 h)))
  rw [sum_split Z] at href ⊢
  set R := ∑ a ∈ Z, ∑ b ∈ Z, lineAngle (x a) (x b) with hR
  set L := ∑ a ∈ Z, ∑ w ∈ H, |(inner ℝ (x a) (x w) : ℝ)| with hL
  set P := ∑ a ∈ Z, ∑ b ∈ Z, ‖x a - x b‖ with hP
  set G := ∑ w ∈ H, ∑ w' ∈ H, (if cell w = cell w' then |s w - s w'| else 0) with hG
  set U := ∑ a ∈ Z, ‖x a - e‖ with hU
  set S := ∑ w ∈ H, |s w| with hS
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => lineAngle_nonneg _ _
  have hL0 : 0 ≤ L := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hU0 : 0 ≤ U := sum_nonneg fun _ _ => norm_nonneg _
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  -- the four blocks
  have b1 : 0 ≤ ∑ a ∈ Z, ∑ b ∈ Z,
      lineAngle (if a ∈ Z then e else u a) (if b ∈ Z then e else u b) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => lineAngle_nonneg _ _
  have hp2 {w} (hw : w ∈ H) : Real.pi / 2 = lineAngle e (u w) := by
    rw [lineAngle, real_inner_comm, hu2 w hw, abs_zero, Real.arccos_zero]
  have b2 : ∑ a ∈ Z, ∑ w ∈ H, lineAngle (x a) (x w) ≤ ∑ a ∈ Z, ∑ w ∈ H,
      lineAngle (if a ∈ Z then e else u a) (if w ∈ Z then e else u w) - L := by
    rw [hL, ← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun w hw => ?_
    rw [ite_eq_left ha, ite_eq_right (mem_compl.1 hw), ← hp2 hw]
    exact lineAngle_le_sub (hx a) (hx w)
  have b3 : ∑ w ∈ H, ∑ a ∈ Z, lineAngle (x w) (x a) ≤ ∑ w ∈ H, ∑ a ∈ Z,
      lineAngle (if w ∈ Z then e else u w) (if a ∈ Z then e else u a) - L := by
    rw [sum_comm, sum_comm (s := H)]
    simp_rw [lineAngle_comm (x _) (x _),
      lineAngle_comm (if _ ∈ Z then e else u _) (if _ ∈ Z then e else u _)]
    exact b2
  have b4 := noncross_block x hx H B cell y he hc1 (by positivity : 0 ≤ κ) hδ0 hδω hδ hω u hu1 hu2
    hu3 hH hcell hfar
  have b4' : ∑ w ∈ H, ∑ w' ∈ H, lineAngle (u w) (u w') = ∑ w ∈ H, ∑ w' ∈ H,
      lineAngle (if w ∈ Z then e else u w) (if w' ∈ Z then e else u w') :=
    sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => by
      rw [ite_eq_right (mem_compl.1 hw), ite_eq_right (mem_compl.1 hw')]
  rw [b4', ← hG] at b4
  have b5 := noncross_error H B s (by positivity : 0 ≤ κ) hB
  have b6 : (1 + c) * P + (1 + k) * G ≤ 2 * L + 2 * (c / 100) * (M * U) :=
    noncross_energy x Z H cell y hM0 hc0 hc1 hk0 hk1 hδ1 hcell hspread hb hZ1 hZ2 hZ0
  -- the choice of `e`
  have b7 : #Z * U ≤ R := by
    rw [hR, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => le_trans (sum_le_sum fun b hb => ?_) (hmin a ha)
    rw [norm_sub_rev]
    exact norm_le_lineAngle he (hx b) (hZe b hb)
  have b8 : #Z * S ≤ L + M * U := by
    have h1 : ∑ a ∈ Z, ∑ w ∈ H, |s w| ≤ ∑ a ∈ Z, ∑ w ∈ H,
        (|(inner ℝ (x a) (x w) : ℝ)| + ‖x a - e‖) := by
      refine sum_le_sum fun a _ => sum_le_sum fun w _ => ?_
      have e1 : s w = inner ℝ (x a) (x w) - inner ℝ (x a - e) (x w) := by
        rw [inner_sub_left]; ring
      rw [e1]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      have := abs_real_inner_le_norm (x a - e) (x w)
      rwa [hx, mul_one] at this
    simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
    rw [← hU, ← hL] at h1
    linarith [mul_le_mul_of_nonneg_right hHcard hU0]
  have b9 : R ≤ (1 + δ) * P := by
    rw [hR, hP, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    have h1 := hZ a ha b hb
    exact (lineAngle_le_chord (hx a) (hx b) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hMU : 33 / 100 * (M * U) ≤ R := by linarith [mul_le_mul_of_nonneg_right hZpos hU0]
  have hMS : 33 / 100 * (M * S) ≤ L + M * U := by linarith [mul_le_mul_of_nonneg_right hZpos hS0]
  have hRP : R ≤ 3 / 2 * P := by
    have hP0 : 0 ≤ P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    exact b9.trans (mul_le_mul_of_nonneg_right (by linarith) hP0)
  have hP0 : 0 ≤ P := by linarith
  have h1 := noncross_arith (L := L) hk0 (by linarith) hδ0 hδ1 hR0 hG0 hL0 b9 (by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : M * U ≤ 5 * P) hc0.le
    have h3 := mul_le_mul_of_nonneg_right hk1 hP0
    linarith [mul_nonneg hk0.le hR0, mul_nonneg hc0.le hP0])
  have h2 : 26 * κ * (M * S) ≤ k / 12 * L + k / 4 * R := by
    have h3 : M * S ≤ 3.04 * L + 9.3 * R := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 26 * κ)
    rw [hκ] at this ⊢
    linarith [mul_nonneg hk0.le hR0, mul_nonneg hk0.le hL0]
  linarith

end FejesToth.Discrete
