module

public import FejesToth.SphericalTrig
public import FejesToth.TrigMonotone
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The cluster near `(0, π / 2, π / 2)`

Regions 5 (sign `+1`) and 6 (sign `-1`) of the shell: a short side `a`, two almost right sides
`b = π / 2 - q`, `c = π / 2 - r`, and `c - b`, respectively `π - b - c`, small against `a`.
Both inequalities are proved for all `a ≤ 4 / 25`, `q ≤ 4 / 25` and slope at most `3 / 20`.

In cell units (`S = a / h`, `W = q / h`, `U = r / h`, `h = π / 8`) the results are
`(6000 / π) F ≥ 10 (W - U) + 8 S U` for the sign `+1` and `(6000 / π) F ≥ 20 (W + U)` for `-1`.
-/

@[expose] public section

namespace FejesToth

open Real

/-! ### The kernel in the four cells next to the cluster -/

section Cells

variable {S U W X N : ℝ}

private lemma lin_at {T : ℕ → ℤ} {k : ℕ} (hk : k < 8) {w d : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hd : d = k + w) : lin T d = (1 - w) * T k + w * T (k + 1) := by
  rw [hd, lin_cell T hk h0 h1]

/-- Two almost right sides, small angle `X`. -/
lemma cellK_apex_zero (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hUW : U + W ≤ 1) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    cellK (4 - W) (4 - U) X = π / 6000 * (W * U * (1904 - 532 * X) +
      (W * (1 - U) + U * (1 - W)) * (1106 - 418 * X) + (1 - W) * (1 - U) * (2000 - 558 * X) +
      ((min W U - W * U) * (6768 - 1254 * X) + W * U * (294 * X)) / 4) := by
  have h := cellK_cell (i := 3) (j := 3) (by norm_num) (by norm_num) (u := 1 - W) (v := 1 - U)
    (by linarith) (by linarith) (by linarith) (by linarith) X
  rw [show ((3 : ℕ) : ℝ) + (1 - W) = 4 - W by push_cast; ring,
    show ((3 : ℕ) : ℝ) + (1 - U) = 4 - U by push_cast; ring] at h
  have ht : turn 3 3 X = X := by simp [turn]
  have f1 : foldU 3 (1 - W) = W := by simp [foldU]
  have f2 : foldU 3 (1 - U) = U := by simp [foldU]
  have hX : X = ((0 : ℕ) : ℝ) + X := by simp
  have m : min W (1 - U) = W := min_eq_left (by linarith)
  rw [h, ht, f1, f2, br, br, m]
  simp only [lin_at (k := 0) (by norm_num) hX0 hX1 hX]
  simp [tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL]
  ring

/-- Two almost right sides, angle `π - X h`. -/
lemma cellK_apex_eight (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hUW : U + W ≤ 1) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    cellK (4 - W) (4 - U) (8 - X) = π / 6000 * (W * U * (404 - 358 * X) +
      (W * (1 - U) + U * (1 - W)) * (1106 - 418 * X) + (1 - W) * (1 - U) * (2000 - 558 * X) +
      ((min W U - W * U) * (-408 * X) + W * U * (-768 + 216 * X)) / 4) := by
  have h := cellK_cell (i := 3) (j := 3) (by norm_num) (by norm_num) (u := 1 - W) (v := 1 - U)
    (by linarith) (by linarith) (by linarith) (by linarith) (8 - X)
  rw [show ((3 : ℕ) : ℝ) + (1 - W) = 4 - W by push_cast; ring,
    show ((3 : ℕ) : ℝ) + (1 - U) = 4 - U by push_cast; ring] at h
  have ht : turn 3 3 (8 - X) = 8 - X := by simp [turn]
  have f1 : foldU 3 (1 - W) = W := by simp [foldU]
  have f2 : foldU 3 (1 - U) = U := by simp [foldU]
  have hX : 8 - X = ((7 : ℕ) : ℝ) + (1 - X) := by push_cast; ring
  have m : min W (1 - U) = W := min_eq_left (by linarith)
  rw [h, ht, f1, f2, br, br, m]
  simp only [lin_at (k := 7) (by norm_num) (by linarith) (by linarith) hX]
  simp [tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL]
  ring

/-- A short and an almost right side, angle `π / 2 - N h`. -/
lemma cellK_base_lo (hS0 : 0 ≤ S) (hW0 : 0 ≤ W) (hSW : S + W ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) :
    cellK S (4 - W) (4 - N) = π / 6000 * ((1 - S) * (W * (-202) + (1 - W) * (-1000)) +
      S * (W * (-356 + 296 * N) + (1 - W) * (-1096 + 140 * N)) -
      ((min S W - S * W) * (-852 * N) + S * W * (-48 - 132 * N)) / 4) := by
  have h := cellK_cell (i := 0) (j := 3) (by norm_num) (by norm_num) (u := S) (v := 1 - W)
    hS0 (by linarith) (by linarith) (by linarith) (4 - N)
  rw [show ((0 : ℕ) : ℝ) + S = S by simp,
    show ((3 : ℕ) : ℝ) + (1 - W) = 4 - W by push_cast; ring] at h
  have ht : turn 0 3 (4 - N) = ((4 : ℕ) : ℝ) + N := by simp [turn]; ring
  have f1 : foldU 0 S = S := by simp [foldU]
  have f2 : foldU 3 (1 - W) = W := by simp [foldU]
  have hN : 4 - N = ((3 : ℕ) : ℝ) + (1 - N) := by push_cast; ring
  have m : min S (1 - W) = S := min_eq_left (by linarith)
  rw [h, ht, f1, f2, br, br, m]
  simp only [lin_at (k := 4) (by norm_num) hN0 hN1 rfl,
    lin_at (k := 3) (by norm_num) (by linarith) (by linarith) hN]
  simp [tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL]
  ring

/-- A short and an almost right side, angle `π / 2 + N h`. -/
lemma cellK_base_hi (hS0 : 0 ≤ S) (hW0 : 0 ≤ W) (hSW : S + W ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) :
    cellK S (4 - W) (4 + N) = π / 6000 * ((1 - S) * (W * (-202) + (1 - W) * (-1000)) +
      S * (W * (-356 - 250 * N) + (1 - W) * (-1096 + 140 * N)) -
      ((min S W - S * W) * (1332 * N) + S * W * (-48 + 474 * N)) / 4) := by
  have h := cellK_cell (i := 0) (j := 3) (by norm_num) (by norm_num) (u := S) (v := 1 - W)
    hS0 (by linarith) (by linarith) (by linarith) (4 + N)
  rw [show ((0 : ℕ) : ℝ) + S = S by simp,
    show ((3 : ℕ) : ℝ) + (1 - W) = 4 - W by push_cast; ring] at h
  have ht : turn 0 3 (4 + N) = ((3 : ℕ) : ℝ) + (1 - N) := by simp [turn]; ring
  have f1 : foldU 0 S = S := by simp [foldU]
  have f2 : foldU 3 (1 - W) = W := by simp [foldU]
  have hN : 4 + N = ((4 : ℕ) : ℝ) + N := by push_cast; ring
  have m : min S (1 - W) = S := min_eq_left (by linarith)
  rw [h, ht, f1, f2, br, br, m]
  simp only [lin_at (k := 3) (w := 1 - N) (by norm_num) (by linarith) (by linarith) rfl,
    lin_at (k := 4) (by norm_num) hN0 hN1 hN]
  simp [tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL]
  ring

end Cells

/-! ### The deficit in the cluster, as an exact polynomial -/

section Identities

variable {S U W X N M : ℝ}

/-- The deficit in cell units, times `6000 / π`. -/
noncomputable def triG (S b c X d e : ℝ) : ℝ :=
  6000 - 750 * (S + b + c) - 6000 / π * (cellK b c X + cellK S c d + cellK S b e)

lemma triF_eq_triG (a b c A B C : ℝ) : 6000 / π * triF a b c A B C =
    triG (a / (π / 8)) (b / (π / 8)) (c / (π / 8)) (A / (π / 8)) (B / (π / 8)) (C / (π / 8)) := by
  have := pi_ne_zero
  rw [triF, triG, kernelR, kernelR, kernelR]
  field_simp
  ring

/-- Sign `+1`, both far angles at most `π / 2`. -/
lemma triG_pos_acute (hS0 : 0 ≤ S) (hU0 : 0 ≤ U) (hUW : U ≤ W) (h1 : U + W ≤ 1) (h2 : S + W ≤ 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    triG S (4 - W) (4 - U) X (4 - M) (4 - N) = 846 * (W - U) + 558 * (X - S) +
      X * (67 / 2 * U - 140 * (W - U) - 133 * U * W) + 46 * S * (U + W) - 140 * S * (N + M) +
      24 * S * W * N - 213 * min S W * N + 24 * S * U * M - 213 * min S U * M := by
  have := pi_ne_zero
  rw [triG, cellK_apex_zero hU0 (hU0.trans hUW) h1 hX0 hX1,
    cellK_base_lo hS0 hU0 (by linarith) hM0 hM1, cellK_base_lo hS0 (hU0.trans hUW) h2 hN0 hN1,
    min_eq_right hUW]
  field_simp
  ring

/-- Sign `+1`, far angle `C` at least `π / 2`. -/
lemma triG_pos_obtuse (hS0 : 0 ≤ S) (hU0 : 0 ≤ U) (hUW : U ≤ W) (h1 : U + W ≤ 1) (h2 : S + W ≤ 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    triG S (4 - W) (4 - U) X (4 - M) (4 + N) = 846 * (W - U) + 558 * (X - S) +
      X * (67 / 2 * U - 140 * (W - U) - 133 * U * W) + 46 * S * (U + W) - 140 * S * (N + M) +
      351 / 2 * S * W * N + 333 * min S W * N + 24 * S * U * M - 213 * min S U * M := by
  have := pi_ne_zero
  rw [triG, cellK_apex_zero hU0 (hU0.trans hUW) h1 hX0 hX1,
    cellK_base_lo hS0 hU0 (by linarith) hM0 hM1, cellK_base_hi hS0 (hU0.trans hUW) h2 hN0 hN1,
    min_eq_right hUW]
  field_simp
  ring

/-- Sign `-1`. -/
lemma triG_neg (hS0 : 0 ≤ S) (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (h1 : U + W ≤ 1) (h2 : S + W ≤ 1)
    (h3 : S + U ≤ 1) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) (hM0 : 0 ≤ M)
    (hM1 : M ≤ 1) :
    triG S (4 - W) (4 - U) (8 - X) (4 + M) (4 + N) = 846 * (W + U) + 558 * (X - S) -
      140 * X * (U + W) - 76 * X * U * W + 46 * S * (U + W) - 140 * S * (N + M) +
      102 * X * min W U + 351 / 2 * S * (W * N + U * M) + 333 * (min S W * N + min S U * M) := by
  have := pi_ne_zero
  rw [triG, cellK_apex_eight hU0 hW0 h1 hX0 hX1, cellK_base_hi hS0 hU0 h3 hM0 hM1,
    cellK_base_hi hS0 hW0 h2 hN0 hN1]
  field_simp
  ring

end Identities

/-! ### Elementary estimates -/

section Estimates

variable {a q r d A x y ν δ K : ℝ}

lemma le_of_sin_le (h0 : 0 ≤ ν) (h1 : ν ≤ π / 2) (hs : sin ν ≤ 1 / 5) :
    ν ≤ 101 / 100 * sin ν := by
  have h2 : ν ≤ 21 / 100 := by
    by_contra h
    have h3 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h1 (not_le.1 h)
    have h4 := sub_cube_le_sin (x := 21 / 100) (by norm_num)
    norm_num at h4
    linarith
  have h3 := sub_cube_le_sin h0
  have h4 : ν ^ 2 ≤ 441 / 10000 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h4)]

lemma cos_ge_of_small (h0 : 0 ≤ q) (h1 : q ≤ 4 / 25) : 9872 / 10000 ≤ cos q := by
  have := one_sub_sq_div_two_le_cos (x := q)
  nlinarith

lemma sin_ge_of_small (h0 : 0 ≤ q) (h1 : q ≤ 4 / 25) : 995 / 1000 * q ≤ sin q := by
  have h2 := sub_cube_le_sin h0
  have h3 : q ^ 2 ≤ 256 / 10000 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h3)]

lemma tan_le_of_small (h0 : 0 ≤ q) (h1 : q ≤ 4 / 25) : tan q ≤ 1013 / 1000 * q := by
  have h2 := cos_ge_of_small h0 h1
  rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  nlinarith [sin_le h0]

lemma tan_half_le (h0 : 0 ≤ a) (h1 : a ≤ 4 / 25) : tan (a / 2) ≤ 803 / 10000 := by
  have h2 := one_sub_sq_div_two_le_cos (x := a / 2)
  have h3 : 9968 / 10000 ≤ cos (a / 2) := by nlinarith
  rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  linarith [sin_le (by linarith : 0 ≤ a / 2)]

lemma sin_sq_sub_sin_sq (u v : ℝ) : sin u ^ 2 - sin v ^ 2 = sin (u - v) * sin (u + v) := by
  rw [sin_sub, sin_add]
  linear_combination sin v ^ 2 * sin_sq_add_cos_sq u - sin u ^ 2 * sin_sq_add_cos_sq v

/-- The apex angle is not much smaller than the short side. -/
lemma apex_lower (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hA : 0 ≤ A) (hd0 : 0 ≤ d)
    (hd : d ≤ 3 / 20 * a) (h : sin (a / 2) ^ 2 - sin (d / 2) ^ 2 ≤ sin (A / 2) ^ 2) :
    a - A ≤ 77 / 1000 * d := by
  rcases le_total a A with hle | hle
  · linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (a - A) / 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ a / 2 := by linarith
  have e := sin_sq_sub_sin_sq (a / 2) (A / 2)
  rw [show a / 2 - A / 2 = t by linarith, show a / 2 + A / 2 = a - t by linarith] at e
  have s1 := sin_ge_of_small t0 (by linarith)
  have s2 := sin_ge_of_small (q := a - t) (by linarith) (by linarith)
  have s3 : sin (d / 2) ^ 2 ≤ (d / 2) ^ 2 := by
    have := sin_le (by linarith : 0 ≤ d / 2)
    have := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d / 2) (by linarith [pi_gt_three])
    gcongr
  have s4 : (995 / 1000 * t) * (995 / 1000 * (a - t)) ≤ sin t * sin (a - t) := by
    exact mul_le_mul s1 s2 (by linarith) ((by linarith : 0 ≤ 995 / 1000 * t).trans s1)
  have s5 : t * (a - t) * (99 / 100) ≤ 3 / 80 * (d * a) := by nlinarith
  have s6 : t ≤ 76 / 1000 * d := by
    refine le_of_mul_le_mul_right ?_ ha
    nlinarith [mul_nonneg t0 (by linarith : 0 ≤ a / 2 - t)]
  have s7 : 988 / 1000 * a ≤ a - t := by linarith
  refine le_of_mul_le_mul_right ?_ ha
  nlinarith [mul_le_mul_of_nonneg_left s7 t0]

/-- The apex angle is not much larger than the short side. -/
lemma apex_upper (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hA : A ≤ π) (hK : 97 / 100 ≤ K)
    (h : K * sin (A / 2) ^ 2 ≤ sin (a / 2) ^ 2) : A ≤ 102 / 100 * a := by
  by_contra hlt
  have hp := pi_gt_three
  have h1 : sin (51 / 100 * a) < sin (A / 2) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h2 := sub_cube_le_sin (x := 51 / 100 * a) (by linarith)
  have h3 : a ^ 2 ≤ 256 / 10000 := by nlinarith
  have h4 : 509 / 1000 * a < sin (A / 2) := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 h3)]
  have h5 : (509 / 1000 * a) ^ 2 < sin (A / 2) ^ 2 := by gcongr
  have h6 : sin (a / 2) ^ 2 ≤ (a / 2) ^ 2 := by
    have := sin_le (by linarith : 0 ≤ a / 2)
    have := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ a / 2) (by linarith)
    gcongr
  have h7 : 97 / 100 * sin (A / 2) ^ 2 ≤ K * sin (A / 2) ^ 2 := by gcongr
  nlinarith [sq_nonneg a, mul_pos ha ha]

/-- A far angle deviates from `π / 2` by at most about `d / a`. -/
lemma far_angle (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hq0 : 0 ≤ q) (hq : q ≤ 4 / 25)
    (hd : d ≤ 3 / 20 * a) (h0 : 0 ≤ ν) (h1 : ν ≤ π / 2) (h : sin a * cos q * sin ν ≤ d) :
    sin ν ≤ 153 / 1000 ∧ a * ν ≤ 1028 / 1000 * d := by
  have s1 := sub_cube_le_sin ha.le
  have s2 : a ^ 2 ≤ 256 / 10000 := by nlinarith
  have s3 : 9957 / 10000 * a ≤ sin a := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 s2)]
  have s4 := cos_ge_of_small hq0 hq
  have s5 : 0 ≤ sin ν := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have s6 : (9957 / 10000 * a) * (9872 / 10000) * sin ν ≤ sin a * cos q * sin ν := by
    have := s3.trans' (by positivity : (0 : ℝ) ≤ 9957 / 10000 * a)
    gcongr
  have s7 : sin ν ≤ 153 / 1000 := by
    refine le_of_mul_le_mul_right ?_ ha
    nlinarith [mul_nonneg ha.le s5]
  have s8 := le_of_sin_le h0 h1 (by linarith)
  exact ⟨s7, by nlinarith [mul_le_mul_of_nonneg_left s8 ha.le]⟩

/-- Lipschitz bound for the inverse sine at small angles. -/
lemma sub_le_of_sin_sub_le (hy : 0 ≤ y) (hx : x ≤ 202 / 1000) (hδ : 0 ≤ δ)
    (h : sin x - sin y ≤ δ) : x - y ≤ 1029 / 1000 * δ := by
  rcases le_total x y with hle | hle
  · linarith
  obtain ⟨t, rfl⟩ : ∃ t, y = x - t := ⟨x - y, by ring⟩
  have t0 : 0 ≤ t := by linarith
  have x0 : 0 ≤ x := by linarith
  have s1 := sin_nonneg_of_nonneg_of_le_pi x0 (by linarith [pi_gt_three])
  have s2 := mul_le_mul_of_nonneg_left (cos_le_one t) s1
  rw [sin_sub] at h
  have s3 := one_sub_sq_div_two_le_cos (x := x)
  have s4 : 9795 / 10000 ≤ cos x := by nlinarith
  have s5 := sub_cube_le_sin t0
  have s6 : t ^ 2 ≤ 409 / 10000 := by nlinarith
  have s7 : 993 / 1000 * t ≤ sin t := by nlinarith [mul_nonneg t0 (sub_nonneg.2 s6)]
  have s8 : (9795 / 10000) * (993 / 1000 * t) ≤ cos x * sin t := by gcongr
  linarith

lemma cell_const : 5 / 2 ≤ 1 / (π / 8) ∧ 1 / (π / 8) ≤ 25466 / 10000 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

end Estimates

/-! ### The final arithmetic -/

section Arithmetic

variable {k a q r A n m δ μ₁ μ₂ : ℝ}

private lemma arith_pos (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25) (hs : q - r ≤ 3 / 20 * a)
    (h1 : a - A ≤ 77 / 1000 * (q - r)) (h2 : A ≤ 102 / 100 * a) :
    803 * (q - r) + k * (698 / 10 * (a * r) - 968 / 10 * (a * (q - r))) ≤
      846 * (q - r) + 558 * (A - a) +
        k * (A * (67 / 2 * r - 140 * (q - r) - 133 * r * (k * q)) + 46 * a * (r + q)) := by
  have hd : 0 ≤ q - r := by linarith
  have hA : 988 / 1000 * a ≤ A := by linarith
  have k0 : 0 ≤ k := by linarith
  have e1 : k * (988 / 1000 * a * r) ≤ k * (A * r) := by gcongr
  have e2 : k * (A * (q - r)) ≤ k * (102 / 100 * a * (q - r)) := by gcongr
  have e3 : k * (A * (r * (k * q))) ≤ k * (41562 / 100000 * (a * r)) := by
    have h3 : k * q ≤ 40746 / 100000 := by nlinarith
    have h4 : 0 ≤ k * q := mul_nonneg k0 (hr.trans hrq)
    have h5 : A * (k * q) ≤ 102 / 100 * a * (40746 / 100000) := by
      have : 0 ≤ 102 / 100 * a := by positivity
      gcongr
    have h6 : A * (k * q) * r ≤ 102 / 100 * a * (40746 / 100000) * r := by gcongr
    have h7 : 0 ≤ a * r := by positivity
    refine mul_le_mul_of_nonneg_left ?_ k0
    nlinarith
  have e4 : 0 ≤ k * (a * r) := by positivity
  have e5 : 0 ≤ k * (a * (q - r)) := by positivity
  linarith

private lemma arith_acute (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25) (hs : q - r ≤ 3 / 20 * a)
    (h1 : a - A ≤ 77 / 1000 * (q - r)) (h2 : A ≤ 102 / 100 * a) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hnm : n + m ≤ 83 / 1000 * (q + r)) (h3 : μ₁ ≤ k * a) (h4 : μ₂ ≤ k * a) :
    10 * (k * q - k * r) + 8 * (k * a) * (k * r) ≤
      846 * (k * q - k * r) + 558 * (k * A - k * a) +
      k * A * (67 / 2 * (k * r) - 140 * (k * q - k * r) - 133 * (k * r) * (k * q)) +
      46 * (k * a) * (k * r + k * q) - 140 * (k * a) * (k * n + k * m) +
      24 * (k * a) * (k * q) * (k * n) - 213 * μ₁ * (k * n) +
      24 * (k * a) * (k * r) * (k * m) - 213 * μ₂ * (k * m) := by
  have k0 : 0 ≤ k := by linarith
  have q0 : 0 ≤ q := hr.trans hrq
  have hd : 0 ≤ q - r := by linarith
  have e0 := mul_le_mul_of_nonneg_left (arith_pos hk hk1 ha hr hrq hq hs h1 h2) k0
  have e1 : 0 ≤ (k * a) * (k * q) * (k * n) := by positivity
  have e2 : 0 ≤ (k * a) * (k * r) * (k * m) := by positivity
  have e3 : μ₁ * (k * n) ≤ k * a * (k * n) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have e4 : μ₂ * (k * m) ≤ k * a * (k * m) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have e5 : k * a * k * (n + m) ≤ k * a * k * (83 / 1000 * (q + r)) := by gcongr
  have e6 : k * a ≤ 40746 / 100000 := by nlinarith
  have e7 : k * a * (k * (q - r)) ≤ 40746 / 100000 * (k * (q - r)) := by gcongr
  have e8 : 0 ≤ k * a * (k * r) := by positivity
  have e9 : 0 ≤ k * (q - r) := by positivity
  linarith

private lemma arith_obtuse (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25) (hs : q - r ≤ 3 / 20 * a)
    (h1 : a - A ≤ 77 / 1000 * (q - r)) (h2 : A ≤ 102 / 100 * a) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hnm : m - n ≤ 84 / 1000 * (q + r)) (han : a * n ≤ 1028 / 1000 * (q - r))
    (h3 : μ₂ ≤ μ₁) (h4 : μ₂ ≤ k * a) (h5 : 0 ≤ μ₂) :
    10 * (k * q - k * r) + 8 * (k * a) * (k * r) ≤
      846 * (k * q - k * r) + 558 * (k * A - k * a) +
      k * A * (67 / 2 * (k * r) - 140 * (k * q - k * r) - 133 * (k * r) * (k * q)) +
      46 * (k * a) * (k * r + k * q) - 140 * (k * a) * (k * n + k * m) +
      351 / 2 * (k * a) * (k * q) * (k * n) + 333 * μ₁ * (k * n) +
      24 * (k * a) * (k * r) * (k * m) - 213 * μ₂ * (k * m) := by
  have k0 : 0 ≤ k := by linarith
  have q0 : 0 ≤ q := hr.trans hrq
  have hd : 0 ≤ q - r := by linarith
  have e0 := mul_le_mul_of_nonneg_left (arith_pos hk hk1 ha hr hrq hq hs h1 h2) k0
  have e1 : 0 ≤ (k * a) * (k * q) * (k * n) := by positivity
  have e2 : 0 ≤ (k * a) * (k * r) * (k * m) := by positivity
  have e3 : μ₂ * (k * n) ≤ μ₁ * (k * n) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have e3' : 0 ≤ μ₂ * (k * n) := by positivity
  have hm' : m ≤ n + 84 / 1000 * (q + r) := by linarith
  have e4 : μ₂ * (k * m) ≤ μ₂ * (k * n) + k * a * (k * (84 / 1000 * (q + r))) := by
    calc μ₂ * (k * m) ≤ μ₂ * (k * (n + 84 / 1000 * (q + r))) := by gcongr
      _ = μ₂ * (k * n) + μ₂ * (k * (84 / 1000 * (q + r))) := by ring
      _ ≤ _ := by gcongr
  have e5 : k * a * (k * m) ≤ k * a * (k * (n + 84 / 1000 * (q + r))) := by gcongr
  have e6 : k * a ≤ 40746 / 100000 := by nlinarith
  have e7 : k * a * (k * (q - r)) ≤ 40746 / 100000 * (k * (q - r)) := by gcongr
  have e8 : 0 ≤ k * a * (k * r) := by positivity
  have e9 : 0 ≤ k * (q - r) := by positivity
  have e10 : k * (k * (a * n)) ≤ 25466 / 10000 * (k * (1028 / 1000 * (q - r))) := by gcongr
  linarith

private lemma arith_neg (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hq : 0 ≤ q) (hs : q + r ≤ 3 / 20 * a)
    (h1 : a - A ≤ 77 / 1000 * (q + r)) (h2 : A ≤ 102 / 100 * a) (hA : 0 ≤ A) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (han : a * n ≤ 1028 / 1000 * (q + r)) (ham : a * m ≤ 1028 / 1000 * (q + r))
    (h3 : 0 ≤ μ₁) (h4 : 0 ≤ μ₂) (h5 : 0 ≤ δ) :
    20 * (k * q + k * r) ≤
      846 * (k * q + k * r) + 558 * (k * A - k * a) -
      140 * (k * A) * (k * r + k * q) - 76 * (k * A) * (k * r) * (k * q) +
      46 * (k * a) * (k * r + k * q) - 140 * (k * a) * (k * n + k * m) +
      102 * (k * A) * δ + 351 / 2 * (k * a) * (k * q * (k * n) + k * r * (k * m)) +
      333 * (μ₁ * (k * n) + μ₂ * (k * m)) := by
  have k0 : 0 ≤ k := by linarith
  have hd : 0 ≤ q + r := by linarith
  have e0 : k * (a - A) ≤ k * (77 / 1000 * (q + r)) := by gcongr
  have e1 : 0 ≤ (k * a) * (k * q * (k * n) + k * r * (k * m)) := by positivity
  have e2 : 0 ≤ μ₁ * (k * n) + μ₂ * (k * m) := by positivity
  have e3 : 0 ≤ (k * A) * δ := by positivity
  have e4 : k * A ≤ 41562 / 100000 := by nlinarith
  have e5 : k * A * (k * (q + r)) ≤ k * (102 / 100 * a) * (k * (q + r)) := by gcongr
  have e5' : k * a ≤ 40746 / 100000 := by nlinarith
  have e5'' : k * a * (k * (q + r)) ≤ 40746 / 100000 * (k * (q + r)) := by gcongr
  have e6 : k * r ≤ 7 / 100 := by nlinarith
  have e7 : (k * A) * (k * r) * (k * q) ≤ 41562 / 100000 * (7 / 100) * (k * q) := by gcongr
  have e8 : 0 ≤ k * a * (k * r + k * q) := by positivity
  have e9 : 0 ≤ k * q := by positivity
  have e9' : 0 ≤ k * r := by positivity
  have e10 : k * (k * (a * n)) ≤ 25466 / 10000 * (k * (1028 / 1000 * (q + r))) := by gcongr
  have e11 : k * (k * (a * m)) ≤ 25466 / 10000 * (k * (1028 / 1000 * (q + r))) := by gcongr
  linarith

end Arithmetic

/-! ### From the estimates to the deficit in cell units -/

section Steps

variable {k a q r A n m : ℝ}

private lemma cell_le (hk1 : k ≤ 25466 / 10000) (k0 : 0 ≤ k) {x y : ℝ} (hx : x ≤ y) (hy : 0 ≤ y) :
    k * x ≤ 25466 / 10000 * y :=
  (mul_le_mul_of_nonneg_left hx k0).trans (mul_le_mul_of_nonneg_right hk1 hy)

private lemma step_acute (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25) (hs : q - r ≤ 3 / 20 * a)
    (hA : 0 ≤ A) (h1 : a - A ≤ 77 / 1000 * (q - r)) (h2 : A ≤ 102 / 100 * a) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (hnm : n + m ≤ 83 / 1000 * (q + r)) :
    10 * (k * q - k * r) + 8 * (k * a) * (k * r) ≤
      triG (k * a) (4 - k * q) (4 - k * r) (k * A) (4 - k * m) (4 - k * n) := by
  have k0 : 0 ≤ k := by linarith
  have ka := cell_le hk1 k0 ha1 (by norm_num)
  have kq := cell_le hk1 k0 hq (by norm_num)
  have kr : k * r ≤ k * q := mul_le_mul_of_nonneg_left hrq k0
  have kA := cell_le hk1 k0 (by linarith : A ≤ 39 / 100) (by norm_num)
  have kn := cell_le hk1 k0 (by linarith : n ≤ 39 / 100) (by norm_num)
  have km := cell_le hk1 k0 (by linarith : m ≤ 39 / 100) (by norm_num)
  rw [triG_pos_acute (mul_nonneg k0 ha.le) (mul_nonneg k0 hr) kr (by linarith) (by linarith)
    (mul_nonneg k0 hA) (by linarith) (mul_nonneg k0 hn) (by linarith) (mul_nonneg k0 hm)
    (by linarith)]
  exact arith_acute hk hk1 ha ha1 hr hrq hq hs h1 h2 hn hm hnm (min_le_left _ _) (min_le_left _ _)

private lemma step_obtuse (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25) (hs : q - r ≤ 3 / 20 * a)
    (hA : 0 ≤ A) (h1 : a - A ≤ 77 / 1000 * (q - r)) (h2 : A ≤ 102 / 100 * a) (hn : 0 ≤ n)
    (hn1 : n ≤ 39 / 100) (hm : 0 ≤ m) (hm1 : m ≤ 39 / 100) (hnm : m - n ≤ 84 / 1000 * (q + r))
    (han : a * n ≤ 1028 / 1000 * (q - r)) :
    10 * (k * q - k * r) + 8 * (k * a) * (k * r) ≤
      triG (k * a) (4 - k * q) (4 - k * r) (k * A) (4 - k * m) (4 + k * n) := by
  have k0 : 0 ≤ k := by linarith
  have ka := cell_le hk1 k0 ha1 (by norm_num)
  have kq := cell_le hk1 k0 hq (by norm_num)
  have kr : k * r ≤ k * q := mul_le_mul_of_nonneg_left hrq k0
  have kA := cell_le hk1 k0 (by linarith : A ≤ 39 / 100) (by norm_num)
  have kn := cell_le hk1 k0 hn1 (by norm_num)
  have km := cell_le hk1 k0 hm1 (by norm_num)
  have p0 := mul_nonneg k0 ha.le
  have r0 := mul_nonneg k0 hr
  rw [triG_pos_obtuse p0 r0 kr (by linarith) (by linarith)
    (mul_nonneg k0 hA) (by linarith) (mul_nonneg k0 hn) (by linarith) (mul_nonneg k0 hm)
    (by linarith)]
  exact arith_obtuse hk hk1 ha ha1 hr hrq hq hs h1 h2 hn hm hnm han
    (min_le_min_left _ kr) (min_le_left _ _) (le_min p0 r0)

private lemma step_neg (hk : 5 / 2 ≤ k) (hk1 : k ≤ 25466 / 10000) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hq : 0 ≤ q) (hs : q + r ≤ 3 / 20 * a)
    (hA : 0 ≤ A) (h1 : a - A ≤ 77 / 1000 * (q + r)) (h2 : A ≤ 102 / 100 * a) (hn : 0 ≤ n)
    (hn1 : n ≤ 39 / 100) (hm : 0 ≤ m) (hm1 : m ≤ 39 / 100)
    (han : a * n ≤ 1028 / 1000 * (q + r)) (ham : a * m ≤ 1028 / 1000 * (q + r)) :
    20 * (k * q + k * r) ≤
      triG (k * a) (4 - k * q) (4 - k * r) (8 - k * A) (4 + k * m) (4 + k * n) := by
  have k0 : 0 ≤ k := by linarith
  have ka := cell_le hk1 k0 ha1 (by norm_num)
  have kq := cell_le hk1 k0 (by linarith : q ≤ 4 / 25) (by norm_num)
  have kr := cell_le hk1 k0 (by linarith : r ≤ 4 / 25) (by norm_num)
  have kA := cell_le hk1 k0 (by linarith : A ≤ 39 / 100) (by norm_num)
  have kn := cell_le hk1 k0 hn1 (by norm_num)
  have km := cell_le hk1 k0 hm1 (by norm_num)
  have p0 := mul_nonneg k0 ha.le
  have r0 := mul_nonneg k0 hr
  have q0 := mul_nonneg k0 hq
  rw [triG_neg p0 r0 q0 (by linarith) (by linarith) (by linarith)
    (mul_nonneg k0 hA) (by linarith) (mul_nonneg k0 hn) (by linarith) (mul_nonneg k0 hm)
    (by linarith)]
  exact arith_neg hk hk1 ha ha1 hr hq hs h1 h2 hA hn hm han ham (le_min p0 q0) (le_min p0 r0)
    (le_min q0 r0)

end Steps

/-! ### The two cluster inequalities -/

private lemma cell_eq (x : ℝ) : x / (π / 8) = 1 / (π / 8) * x := by ring

private lemma cell_sub (x : ℝ) : (π / 2 - x) / (π / 8) = 4 - 1 / (π / 8) * x := by
  have := pi_ne_zero
  field_simp; ring

private lemma cell_add (x : ℝ) : (π / 2 + x) / (π / 8) = 4 + 1 / (π / 8) * x := by
  have := pi_ne_zero
  field_simp; ring

private lemma cell_pi_sub (x : ℝ) : (π - x) / (π / 8) = 8 - 1 / (π / 8) * x := by
  have := pi_ne_zero
  field_simp

private lemma cos_mul_cos_le_one {q r : ℝ} (_ : 9872 / 10000 ≤ cos q) (hr : 9872 / 10000 ≤ cos r) :
    cos q * cos r ≤ 1 :=
  (mul_le_mul (cos_le_one _) (cos_le_one _) (by linarith) zero_le_one).trans_eq (one_mul 1)

private lemma cos_eq_half (x : ℝ) : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ x two_ne_zero]; ring

private lemma le_pi_div_two_of_cos {x : ℝ} (h1 : x ≤ π) (h : 0 ≤ cos x) : x ≤ π / 2 := by
  by_contra hlt
  have := cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hlt) (by linarith [pi_pos])
  linarith

private lemma pi_div_two_le_of_cos {x : ℝ} (h1 : 0 ≤ x) (h : cos x ≤ 0) : π / 2 ≤ x := by
  by_contra hlt
  have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], not_le.1 hlt⟩
  linarith

private lemma apex_pos {a q r A B C : ℝ} (h : IsTri 1 a (π / 2 - q) (π / 2 - r) A B C)
    (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25)
    (hs : q - r ≤ 3 / 20 * a) : a - A ≤ 77 / 1000 * (q - r) ∧ A ≤ 102 / 100 * a := by
  have cq := cos_ge_of_small (hr.trans hrq) hq
  have cr := cos_ge_of_small hr (hrq.trans hq)
  have hhalf : cos q * cos r * sin (A / 2) ^ 2 = sin (a / 2) ^ 2 - sin ((q - r) / 2) ^ 2 := by
    have h1 := h.sin_half_A
    rw [sin_pi_div_two_sub, sin_pi_div_two_sub, cos_eq_half a,
      show π / 2 - q - (π / 2 - r) = -(q - r) by ring, cos_neg, cos_eq_half (q - r)] at h1
    linarith
  have hK : cos q * cos r ≤ 1 := cos_mul_cos_le_one cq cr
  have hK' : 97 / 100 ≤ cos q * cos r := by nlinarith
  constructor
  · refine apex_lower ha ha1 h.A_nonneg (by linarith) hs ?_
    rw [← hhalf]
    exact mul_le_of_le_one_left (sq_nonneg _) hK
  · refine apex_upper ha ha1 h.A_le hK' ?_
    rw [hhalf]
    linarith [sq_nonneg (sin ((q - r) / 2))]

private lemma sum_far {a q r A B C : ℝ} (h : IsTri 1 a (π / 2 - q) (π / 2 - r) A B C)
    (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 4 / 25) :
    cos B + cos C ≤ 814 / 10000 * (q + r) := by
  have hp := pi_gt_three
  have q0 := hr.trans hrq
  have h3 := h.cosB_add_cosC_le ha q0 (by linarith) hr (by linarith)
  have h4 := tan_half_le ha.le ha1
  have h5 := tan_le_of_small q0 hq
  have h6 := tan_le_of_small hr (hrq.trans hq)
  have h7 : 0 ≤ tan q := tan_nonneg_of_nonneg_of_le_pi_div_two q0 (by linarith)
  have h8 : 0 ≤ tan r := tan_nonneg_of_nonneg_of_le_pi_div_two hr (by linarith)
  calc cos B + cos C ≤ tan (a / 2) * (tan q + tan r) := h3
    _ ≤ 803 / 10000 * (1013 / 1000 * q + 1013 / 1000 * r) := by gcongr
    _ ≤ _ := by linarith

/-- **Region 5**, quantitative form: sign `+1`, sides `a`, `π / 2 - q`, `π / 2 - r`. -/
theorem cluster_pos_bound {a q r A B C : ℝ} (h : IsTri 1 a (π / 2 - q) (π / 2 - r) A B C)
    (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hrq : r ≤ q) (hq : q ≤ 4 / 25) (hs : q - r ≤ 3 / 20 * a) :
    10 * (q / (π / 8) - r / (π / 8)) + 8 * (a / (π / 8)) * (r / (π / 8)) ≤
      6000 / π * triF a (π / 2 - q) (π / 2 - r) A B C := by
  have hp := pi_gt_three
  have hr : 0 ≤ r := by linarith [h.c_le]
  have q0 : 0 ≤ q := hr.trans hrq
  have cq := cos_ge_of_small q0 hq
  have cr := cos_ge_of_small hr (hrq.trans hq)
  have hd : 0 ≤ q - r := by linarith
  have sa := h.sin_a_pos ha
  obtain ⟨h1, h2⟩ := apex_pos h ha ha1 hr hrq hq hs
  -- the far angles
  have hB := h.cosB
  have hC := h.cosC
  rw [sin_pi_div_two_sub, cos_pi_div_two_sub, cos_pi_div_two_sub, one_mul] at hB hC
  have sr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr (by linarith)
  have sq : 0 ≤ sin q := sin_nonneg_of_nonneg_of_le_pi q0 (by linarith)
  have srq : sin r ≤ sin q := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hrq
  have cB : 0 ≤ cos B := by
    have h3 : cos a * sin r ≤ 1 * sin r := mul_le_mul_of_nonneg_right (cos_le_one _) sr
    refine nonneg_of_mul_nonneg_right (a := sin a * cos r) ?_ (by positivity)
    linarith
  have hB2 := le_pi_div_two_of_cos h.B_le cB
  have hsum := sum_far h ha ha1 hr hrq hq
  obtain ⟨m, rfl⟩ : ∃ m, B = π / 2 - m := ⟨π / 2 - B, by ring⟩
  have m0 : 0 ≤ m := by linarith
  have m1 : m ≤ π / 2 := by linarith [h.B_nonneg]
  rw [cos_pi_div_two_sub] at cB hsum
  obtain ⟨hk, hk1⟩ := cell_const
  rw [triF_eq_triG, cell_sub, cell_sub, cell_sub, cell_eq a, cell_eq A, cell_eq q, cell_eq r]
  rcases le_total C (π / 2) with hC2 | hC2
  · obtain ⟨n, rfl⟩ : ∃ n, C = π / 2 - n := ⟨π / 2 - C, by ring⟩
    have n0 : 0 ≤ n := by linarith
    have n1 : n ≤ π / 2 := by linarith [h.C_nonneg]
    rw [cos_pi_div_two_sub] at hsum
    have sn : 0 ≤ sin n := sin_nonneg_of_nonneg_of_le_pi n0 (by linarith)
    have g1 := le_of_sin_le n0 n1 (by linarith)
    have g2 := le_of_sin_le m0 m1 (by linarith)
    have hnm : n + m ≤ 83 / 1000 * (q + r) := by linarith
    rw [cell_sub]
    exact step_acute hk hk1 ha ha1 hr hrq hq hs h.A_nonneg h1 h2 n0 m0 hnm
  · obtain ⟨n, rfl⟩ : ∃ n, C = π / 2 + n := ⟨C - π / 2, by ring⟩
    have n0 : 0 ≤ n := by linarith
    have n1 : n ≤ π / 2 := by linarith [h.C_le]
    have ec : cos (π / 2 + n) = -sin n := by rw [add_comm, cos_add_pi_div_two]
    rw [ec] at hsum hC
    have hlip : sin q - sin r ≤ q - r := by
      have := abs_sin_sub_sin_le q r
      rw [abs_of_nonneg hd] at this
      exact (le_abs_self _).trans this
    have hfar : sin a * cos q * sin n ≤ q - r := by
      have h3 : cos a * sin q ≤ 1 * sin q := mul_le_mul_of_nonneg_right (cos_le_one _) sq
      linarith
    obtain ⟨g1, g2⟩ := far_angle ha ha1 q0 hq hs n0 n1 hfar
    have g3 := le_of_sin_le m0 m1 (by linarith)
    have g4 := sub_le_of_sin_sub_le (x := m) (y := n) (δ := 814 / 10000 * (q + r)) n0
      (by linarith) (by linarith) (by linarith)
    have g5 := le_of_sin_le n0 n1 (by linarith)
    rw [cell_add]
    exact step_obtuse hk hk1 ha ha1 hr hrq hq hs h.A_nonneg h1 h2 n0 (by linarith) m0
      (by linarith) (by linarith) g2

/-- **Region 6**, quantitative form: sign `-1`, sides `a`, `π / 2 - q`, `π / 2 - r`. -/
theorem cluster_neg_bound {a q r A B C : ℝ} (h : IsTri (-1) a (π / 2 - q) (π / 2 - r) A B C)
    (ha : 0 < a) (ha1 : a ≤ 4 / 25) (hs : q + r ≤ 3 / 20 * a) :
    20 * (q / (π / 8) + r / (π / 8)) ≤ 6000 / π * triF a (π / 2 - q) (π / 2 - r) A B C := by
  have hp := pi_gt_three
  have hr : 0 ≤ r := by linarith [h.c_le]
  have q0 : 0 ≤ q := by linarith [h.b_le]
  have hq : q ≤ 4 / 25 := by linarith
  have hr1 : r ≤ 4 / 25 := by linarith
  have cq := cos_ge_of_small q0 hq
  have cr := cos_ge_of_small hr hr1
  have hd : 0 ≤ q + r := by linarith
  have sa := h.sin_a_pos ha
  have sr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr (by linarith)
  have sq : 0 ≤ sin q := sin_nonneg_of_nonneg_of_le_pi q0 (by linarith)
  have ca := h.cos_a_nonneg
  have hB := h.cosB
  have hC := h.cosC
  have hA := h.cos_half_A
  rw [sin_pi_div_two_sub, cos_pi_div_two_sub, cos_pi_div_two_sub] at hB hC
  rw [sin_pi_div_two_sub, sin_pi_div_two_sub, show π / 2 - q + (π / 2 - r) = π - (q + r) by ring,
    cos_pi_sub, cos_eq_half a, cos_eq_half (q + r)] at hA
  have le1 : cos a * sin r ≤ 1 * sin r := mul_le_mul_of_nonneg_right (cos_le_one _) sr
  have le2 : cos a * sin q ≤ 1 * sin q := mul_le_mul_of_nonneg_right (cos_le_one _) sq
  have cB : cos B ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := sin a * cos r) ?_ (by positivity)
    have : 0 ≤ cos a * sin r := by positivity
    linarith
  have cC : cos C ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := sin a * cos q) ?_ (by positivity)
    have : 0 ≤ cos a * sin q := by positivity
    linarith
  have hB2 := pi_div_two_le_of_cos h.B_nonneg cB
  have hC2 := pi_div_two_le_of_cos h.C_nonneg cC
  obtain ⟨X, rfl⟩ : ∃ X, A = π - X := ⟨π - A, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, B = π / 2 + m := ⟨B - π / 2, by ring⟩
  obtain ⟨n, rfl⟩ : ∃ n, C = π / 2 + n := ⟨C - π / 2, by ring⟩
  have X0 : 0 ≤ X := by linarith [h.A_le]
  have X1 : X ≤ π := by linarith [h.A_nonneg]
  have m0 : 0 ≤ m := by linarith
  have n0 : 0 ≤ n := by linarith
  have ec (x : ℝ) : cos (π / 2 + x) = -sin x := by rw [add_comm, cos_add_pi_div_two]
  rw [ec] at hB hC
  rw [show (π - X) / 2 = π / 2 - X / 2 by ring, cos_pi_div_two_sub] at hA
  have hhalf : cos q * cos r * sin (X / 2) ^ 2 = sin (a / 2) ^ 2 - sin ((q + r) / 2) ^ 2 := by
    linarith
  have hK : cos q * cos r ≤ 1 := cos_mul_cos_le_one cq cr
  have hK' : 97 / 100 ≤ cos q * cos r := by nlinarith
  have h1 : a - X ≤ 77 / 1000 * (q + r) := by
    refine apex_lower ha ha1 X0 hd hs ?_
    rw [← hhalf]
    exact mul_le_of_le_one_left (sq_nonneg _) hK
  have h2 : X ≤ 102 / 100 * a := by
    refine apex_upper ha ha1 X1 hK' ?_
    rw [hhalf]
    linarith [sq_nonneg (sin ((q + r) / 2))]
  have sq' := sin_le q0
  have sr' := sin_le hr
  obtain ⟨g1, g2⟩ := far_angle (d := q + r) ha ha1 q0 hq hs n0 (by linarith [h.C_le])
    (by linarith)
  obtain ⟨g3, g4⟩ := far_angle (d := q + r) ha ha1 hr hr1 hs m0 (by linarith [h.B_le])
    (by linarith)
  have g5 := le_of_sin_le n0 (by linarith [h.C_le]) (by linarith)
  have g6 := le_of_sin_le m0 (by linarith [h.B_le]) (by linarith)
  obtain ⟨hk, hk1⟩ := cell_const
  rw [triF_eq_triG, cell_sub, cell_sub, cell_add, cell_add, cell_pi_sub, cell_eq a, cell_eq q,
    cell_eq r]
  exact step_neg hk hk1 ha ha1 hr q0 hs X0 h1 h2 n0 (by linarith) m0 (by linarith) g2 g4

/-- **Region 5** (cluster, sign `+1`) for sorted sides `a ≤ b ≤ c`. -/
theorem cluster_pos {a b c A B C : ℝ} (h : IsTri 1 a b c A B C) (ha : 0 < a) (ha1 : a ≤ 4 / 25)
    (hbc : b ≤ c) (hb : π / 2 - 4 / 25 ≤ b) (hs : c - b ≤ 3 / 20 * a) :
    0 ≤ triF a b c A B C ∧ (b < π / 2 → 0 < triF a b c A B C) := by
  obtain ⟨q, rfl⟩ : ∃ q, b = π / 2 - q := ⟨π / 2 - b, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, c = π / 2 - r := ⟨π / 2 - c, by ring⟩
  have hp := pi_pos
  have hrq : r ≤ q := by linarith
  have hr : 0 ≤ r := by linarith [h.c_le]
  have key := cluster_pos_bound h ha ha1 hrq (by linarith) (by linarith)
  have e1 : 0 ≤ q / (π / 8) - r / (π / 8) := by
    rw [← sub_div]; exact div_nonneg (by linarith) (by positivity)
  have e2 : 0 ≤ a / (π / 8) * (r / (π / 8)) := by positivity
  have h6 : 0 < 6000 / π := by positivity
  constructor
  · exact nonneg_of_mul_nonneg_right (by linarith) h6
  · intro hq
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ key) h6.le
    rcases hr.eq_or_lt with rfl | hr0
    · have : 0 < q / (π / 8) := div_pos (by linarith) (by positivity)
      simpa using this
    · have : 0 < a / (π / 8) * (r / (π / 8)) := by positivity
      linarith

/-- **Region 6** (cluster, sign `-1`). -/
theorem cluster_neg {a b c A B C : ℝ} (h : IsTri (-1) a b c A B C) (ha : 0 < a)
    (ha1 : a ≤ 4 / 25) (hs : π - b - c ≤ 3 / 20 * a) :
    0 ≤ triF a b c A B C ∧ (b < π / 2 → 0 < triF a b c A B C) := by
  obtain ⟨q, rfl⟩ : ∃ q, b = π / 2 - q := ⟨π / 2 - b, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, c = π / 2 - r := ⟨π / 2 - c, by ring⟩
  have hp := pi_pos
  have hr : 0 ≤ r := by linarith [h.c_le]
  have q0 : 0 ≤ q := by linarith [h.b_le]
  have key := cluster_neg_bound h ha ha1 (by linarith)
  have e2 : 0 ≤ r / (π / 8) := by positivity
  have h6 : 0 < 6000 / π := by positivity
  constructor
  · have e1 : 0 ≤ q / (π / 8) := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith) h6
  · intro hq
    have e1 : 0 < q / (π / 8) := div_pos (by linarith) (by positivity)
    exact pos_of_mul_pos_right (by linarith) h6.le

end FejesToth
