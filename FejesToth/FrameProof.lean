module

public import FejesToth.ClusterProof

/-!
# The neighbourhood of an orthonormal frame

`frame_pos`: the deficit is positive if all three sides are at least `π / 2 - 392 / 10000` and at
most one of them is right.
The sides are `π / 2 - p`, `π / 2 - q`, `π / 2 - r` with `r ≤ q ≤ p`.  The linear terms of the
deficit cancel, and the quadratic form which remains is positive.
-/

@[expose] public section

namespace FejesToth

open Real

section Cells

variable {W U N : ℝ}

private lemma lin_at' {T : ℕ → ℤ} {k : ℕ} (hk : k < 8) {w d : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hd : d = k + w) : lin T d = (1 - w) * T k + w * T (k + 1) := by
  rw [hd, lin_cell T hk h0 h1]

/-- Two almost right sides, angle `π / 2 - N h`. -/
lemma cellK_frame_lo (hW0 : 0 ≤ W) (hU0 : 0 ≤ U) (hUW : U + W ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) :
    cellK (4 - W) (4 - U) (4 - N) = π / 6000 * (-1000 + 96 * (W + U) + 46 * (W * U) +
      N * (558 - 140 * (W + U) + 351 / 2 * (W * U) + 333 * min W U)) := by
  have h := cellK_cell (i := 3) (j := 3) (by norm_num) (by norm_num) (u := 1 - W) (v := 1 - U)
    (by linarith) (by linarith) (by linarith) (by linarith) (4 - N)
  rw [show ((3 : ℕ) : ℝ) + (1 - W) = 4 - W by push_cast; ring,
    show ((3 : ℕ) : ℝ) + (1 - U) = 4 - U by push_cast; ring] at h
  have ht : turn 3 3 (4 - N) = 4 - N := by simp [turn]
  have f1 : foldU 3 (1 - W) = W := by simp [foldU]
  have f2 : foldU 3 (1 - U) = U := by simp [foldU]
  have hN : 4 - N = ((3 : ℕ) : ℝ) + (1 - N) := by push_cast; ring
  have m : min W (1 - U) = W := min_eq_left (by linarith)
  rw [h, ht, f1, f2, br, br, m]
  simp only [lin_at' (k := 3) (by norm_num) (by linarith) (by linarith) hN]
  simp [tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL]
  ring

/-- Two almost right sides, angle `π / 2 + N h`. -/
lemma cellK_frame_hi (hW0 : 0 ≤ W) (hU0 : 0 ≤ U) (hUW : U + W ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) :
    cellK (4 - W) (4 - U) (4 + N) = π / 6000 * (-1000 + 96 * (W + U) + 46 * (W * U) +
      N * (558 - 140 * (W + U) + 24 * (W * U) - 213 * min W U)) := by
  have h := cellK_cell (i := 3) (j := 3) (by norm_num) (by norm_num) (u := 1 - W) (v := 1 - U)
    (by linarith) (by linarith) (by linarith) (by linarith) (4 + N)
  rw [show ((3 : ℕ) : ℝ) + (1 - W) = 4 - W by push_cast; ring,
    show ((3 : ℕ) : ℝ) + (1 - U) = 4 - U by push_cast; ring] at h
  have ht : turn 3 3 (4 + N) = 4 + N := by simp [turn]
  have f1 : foldU 3 (1 - W) = W := by simp [foldU]
  have f2 : foldU 3 (1 - U) = U := by simp [foldU]
  have hN : 4 + N = ((4 : ℕ) : ℝ) + N := by push_cast; ring
  have m : min W (1 - U) = W := min_eq_left (by linarith)
  rw [h, ht, f1, f2, br, br, m]
  simp only [lin_at' (k := 4) (by norm_num) hN0 hN1 hN]
  simp [tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL]
  ring

end Cells

/-! ### Bounds for the angles -/

/-- An upper bound for an angle from an upper bound for its sine. -/
lemma le_of_sin_le_add {n p X Y : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ π / 2) (p0 : 0 ≤ p)
    (p1 : p ≤ 392 / 10000) (X0 : 0 ≤ X) (X1 : X ≤ 1 / 100) (Y0 : 0 ≤ Y)
    (h : sin n ≤ sin p + X - Y) : n ≤ p + 1002 / 1000 * X - Y := by
  by_contra hc
  have hp := pi_gt_three
  have s0 := sin_nonneg_of_nonneg_of_le_pi n0 (by linarith)
  have s1 := sin_le p0
  obtain ⟨u, hu⟩ : ∃ u, u = p + 1002 / 1000 * X - Y := ⟨_, rfl⟩
  rw [← hu, not_le] at hc
  have u0 : 0 ≤ u := by linarith
  have h2 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) n1 hc
  rcases le_total u p with h3 | h3
  · have h4 := abs_sin_sub_sin_le p u
    rw [abs_of_nonneg (by linarith : 0 ≤ p - u)] at h4
    have := (le_abs_self _).trans h4
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, u = p + t := ⟨u - p, by ring⟩
    have t0 : 0 ≤ t := by linarith
    have t1 : t ≤ 11 / 1000 := by linarith
    have q1 := one_sub_sq_div_two_le_cos (x := t)
    have q2 := one_sub_sq_div_two_le_cos (x := p)
    have q3 := sub_cube_le_sin t0
    have q4 : 9992 / 10000 ≤ cos p := by nlinarith
    have q5 : 9999 / 10000 * t ≤ sin t := by
      have : t ^ 2 ≤ 6 / 10000 := by nlinarith
      nlinarith [mul_nonneg t0 (sub_nonneg.2 this)]
    have q6 : 9992 / 10000 * (9999 / 10000 * t) ≤ cos p * sin t := by gcongr
    have q7 := sin_nonneg_of_nonneg_of_le_pi p0 (by linarith)
    have q8 : sin p * (1 - cos t) ≤ 392 / 10000 * (t ^ 2 / 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith [cos_le_one t]) (by norm_num)
    have q9 : t ^ 2 ≤ 11 / 1000 * t := by nlinarith
    rw [sin_add] at h2
    nlinarith

variable {p q r n : ℝ}

/-- The cosines and sines of the small deviations. -/
lemma small_trig (q0 : 0 ≤ q) (q1 : q ≤ 392 / 10000) :
    1 - q ^ 2 / 2 ≤ cos q ∧ 9992 / 10000 ≤ cos q ∧ 9997 / 10000 * q ≤ sin q ∧ sin q ≤ q := by
  have h1 := one_sub_sq_div_two_le_cos (x := q)
  have h2 := sub_cube_le_sin q0
  have h3 : q ^ 2 ≤ 154 / 100000 := by nlinarith
  exact ⟨h1, by linarith, by nlinarith [mul_nonneg q0 (sub_nonneg.2 h3)], sin_le q0⟩

/-- The angle opposite `π / 2 - p`; `Z` is the signed product term. -/
lemma frame_angle (p0 : 0 ≤ p) (p1 : p ≤ 392 / 10000) (q0 : 0 ≤ q) (q1 : q ≤ 392 / 10000)
    (r0 : 0 ≤ r) (r1 : r ≤ 392 / 10000) (n0 : 0 ≤ n) (n1 : n ≤ π / 2) :
    (cos q * cos r * sin n = sin p - sin q * sin r →
      n ≤ p + 503 / 1000 * (p * (q ^ 2 + r ^ 2)) - 999 / 1000 * (q * r)) ∧
    (cos q * cos r * sin n = sin p + sin q * sin r →
      n ≤ p + 503 / 1000 * (p * (q ^ 2 + r ^ 2)) + 1004 / 1000 * (q * r)) ∧
    (cos q * cos r * sin n = sin q * sin r - sin p →
      n ≤ 1004 / 1000 * (q * r) - 999 / 1000 * p) := by
  obtain ⟨a1, a2, a3, a4⟩ := small_trig p0 p1
  obtain ⟨b1, b2, b3, b4⟩ := small_trig q0 q1
  obtain ⟨c1, c2, c3, c4⟩ := small_trig r0 r1
  have b5 := cos_le_one q
  have c5 := cos_le_one r
  have sp : 0 ≤ sin p := by linarith
  have sq : 0 ≤ sin q := by linarith
  have sr : 0 ≤ sin r := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = cos q * cos r := ⟨_, rfl⟩
  have k1 : K ≤ 1 := by rw [hK]; nlinarith
  have k2 : 1 - (q ^ 2 + r ^ 2) / 2 ≤ K := by rw [hK]; nlinarith
  have k3 : 9984 / 10000 ≤ K := by rw [hK]; nlinarith
  have k0 : 0 < K := by linarith
  have qr0 : 0 ≤ q * r := by positivity
  have qr1 : q * r ≤ 154 / 100000 := by nlinarith
  have d1 : sin q * sin r ≤ q * r := by gcongr
  have d2 : 999 / 1000 * (q * r) ≤ sin q * sin r := by
    have : 9997 / 10000 * q * (9997 / 10000 * r) ≤ sin q * sin r := by gcongr
    linarith
  have ss0 : 0 ≤ sin q * sin r := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = p * (q ^ 2 + r ^ 2) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have T1 : T ≤ 2 / 10000 := by
    rw [hT]
    have : q ^ 2 + r ^ 2 ≤ 308 / 100000 := by nlinarith
    nlinarith
  have e1 : sin p * (1 - K) ≤ T / 2 := by
    have : sin p * (1 - K) ≤ p * ((q ^ 2 + r ^ 2) / 2) :=
      mul_le_mul a4 (by linarith) (by linarith) p0
    rw [hT]; linarith
  rw [← hK, ← hT]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : sin n ≤ sin p + 10017 / 20000 * T - 999 / 1000 * (q * r) := by
      refine le_of_mul_le_mul_left ?_ k0
      have h2 : (0 : ℝ) ≤ (K - 9984 / 10000) * T := mul_nonneg (by linarith) T0
      have h3 : 0 ≤ (1 - K) * (q * r) := mul_nonneg (by linarith) qr0
      linarith
    have := le_of_sin_le_add n0 n1 p0 p1 (by positivity) (by linarith) (by positivity) h1
    linarith
  · have h1 : sin n ≤ sin p + (10017 / 20000 * T + 10017 / 10000 * (q * r)) - 0 := by
      refine le_of_mul_le_mul_left ?_ k0
      have h2 : (0 : ℝ) ≤ (K - 9984 / 10000) * T := mul_nonneg (by linarith) T0
      have h3 : 0 ≤ (K - 9984 / 10000) * (q * r) := mul_nonneg (by linarith) qr0
      linarith
    have := le_of_sin_le_add n0 n1 p0 p1 (by positivity) (by linarith) le_rfl h1
    linarith
  · have h1 : sin n ≤ sin 0 + 10017 / 10000 * (q * r) - 999 / 1000 * p := by
      rw [sin_zero]
      refine le_of_mul_le_mul_left ?_ k0
      have h3 : 0 ≤ (K - 9984 / 10000) * (q * r) := mul_nonneg (by linarith) qr0
      have h4 : 0 ≤ (1 - K) * p := mul_nonneg (by linarith) p0
      linarith
    have := le_of_sin_le_add n0 n1 le_rfl (by norm_num) (by positivity) (by linarith)
      (by positivity) h1
    linarith

/-! ### The quadratic form -/

section Forms

variable {P Q R L M N : ℝ}

/-- Conversion of a bound for an angle to cell units. -/
lemma cell_bound {h x : ℝ} (h0 : 0 < h) (h1 : h ≤ 39271 / 100000) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q)
    (R0 : 0 ≤ R) (hQ : Q ≤ 1 / 10) (hR : R ≤ 1 / 10) (H : h * N ≤ h * P +
      503 / 1000 * (h * P * ((h * Q) ^ 2 + (h * R) ^ 2)) + h * x) :
    N ≤ P + 78 / 10000 * (P * Q + P * R) + x := by
  have e : h * P + 503 / 1000 * (h * P * ((h * Q) ^ 2 + (h * R) ^ 2)) + h * x =
      h * (P + 503 / 1000 * h ^ 2 * (P * (Q ^ 2 + R ^ 2)) + x) := by ring
  rw [e] at H
  have H1 := le_of_mul_le_mul_left H h0
  have h2 : h ^ 2 ≤ 1543 / 10000 := by nlinarith
  have h3 : Q ^ 2 + R ^ 2 ≤ 1 / 10 * (Q + R) := by nlinarith
  have h4 : P * (Q ^ 2 + R ^ 2) ≤ P * (1 / 10 * (Q + R)) := by gcongr
  have h5 : h ^ 2 * (P * (Q ^ 2 + R ^ 2)) ≤ 1543 / 10000 * (P * (1 / 10 * (Q + R))) := by gcongr
  have h6 : 0 ≤ P * Q := by positivity
  have h7 : 0 ≤ P * R := by positivity
  linarith

/-- An acute angle opposite `P`. -/
lemma acute_term (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (R0 : 0 ≤ R) (hQ : Q ≤ 1 / 10) (hR : R ≤ 1 / 10)
    {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1 / 10)
    (hL : L ≤ P + 78 / 10000 * (P * Q + P * R) - 392 / 1000 * (Q * R)) :
    L * (558 - 140 * (Q + R) + 351 / 2 * (Q * R) + 333 * m) ≤
      P * (558 - 140 * (Q + R) + 351 / 2 * (Q * R) + 333 * m) + 47 / 10 * (P * Q + P * R) -
        207 * (Q * R) := by
  have a0 : 0 ≤ Q * R := by positivity
  have a1 : Q * R ≤ 1 / 100 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = 558 - 140 * (Q + R) + 351 / 2 * (Q * R) + 333 * m := ⟨_, rfl⟩
  have c0 : 530 ≤ c := by linarith
  have c1 : c ≤ 595 := by linarith
  rw [← hc]
  have h1 := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ c)
  have h2 : 0 ≤ P * Q + P * R := by positivity
  have h3 := mul_nonneg h2 (sub_nonneg.2 c1)
  have h4 := mul_nonneg a0 (sub_nonneg.2 c0)
  linarith

/-- An obtuse angle opposite `P`, sign `-1`. -/
lemma obtuse_term (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (R0 : 0 ≤ R) (hQ : Q ≤ 1 / 10) (hR : R ≤ 1 / 10)
    {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1 / 10)
    (hL : L ≤ P + 78 / 10000 * (P * Q + P * R) + 3943 / 10000 * (Q * R)) :
    L * (558 - 140 * (Q + R) + 24 * (Q * R) - 213 * m) ≤
      P * (558 - 140 * (Q + R) + 24 * (Q * R) - 213 * m) + 44 / 10 * (P * Q + P * R) +
        2205 / 10 * (Q * R) := by
  have a0 : 0 ≤ Q * R := by positivity
  have a1 : Q * R ≤ 1 / 100 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = 558 - 140 * (Q + R) + 24 * (Q * R) - 213 * m := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by linarith
  have c1 : c ≤ 559 := by linarith
  rw [← hc]
  have h1 := mul_le_mul_of_nonneg_right hL c0
  have h2 : 0 ≤ P * Q + P * R := by positivity
  have h3 := mul_nonneg h2 (sub_nonneg.2 c1)
  have h4 := mul_nonneg a0 (sub_nonneg.2 c1)
  linarith

variable (hR : 0 ≤ R) (hRQ : R ≤ Q) (hQP : Q ≤ P) (hP : P ≤ 1 / 10) (hQ0 : 0 < Q)
include hR hRQ hQP hP

private lemma prods : 0 ≤ P * R ∧ 0 ≤ Q * R ∧ Q * R ≤ P * Q ∧ 0 ≤ P * Q * R ∧
    P * Q * R ≤ 1 / 10 * (Q * R) ∧ P * R ≤ 1 / 10 * R ∧ Q * R ≤ 1 / 10 * R := by
  have hQ : 0 ≤ Q := hR.trans hRQ
  have h0 : 0 ≤ P := hQ.trans hQP
  refine ⟨by positivity, by positivity, by nlinarith, by positivity, ?_, by gcongr, ?_⟩
  · have := mul_le_mul_of_nonneg_right hP (mul_nonneg hQ hR)
    linarith
  · exact mul_le_mul_of_nonneg_right (hQP.trans hP) hR

include hQ0

/-- Sign `+1`, all angles acute. -/
lemma form_acute (hL : L ≤ P + 78 / 10000 * (P * Q + P * R) - 392 / 1000 * (Q * R))
    (hM : M ≤ Q + 78 / 10000 * (Q * P + Q * R) - 392 / 1000 * (P * R))
    (hN : N ≤ R + 78 / 10000 * (R * P + R * Q) - 392 / 1000 * (P * Q)) :
    0 < 558 * (P + Q + R) - 46 * (Q * R + P * R + P * Q) -
      L * (558 - 140 * (Q + R) + 351 / 2 * (Q * R) + 333 * R) -
      M * (558 - 140 * (P + R) + 351 / 2 * (P * R) + 333 * R) -
      N * (558 - 140 * (P + Q) + 351 / 2 * (P * Q) + 333 * Q) := by
  have hQ : 0 ≤ Q := hR.trans hRQ
  have h0 : 0 ≤ P := hQ.trans hQP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := prods hR hRQ hQP hP
  have g0 : 0 < P * Q := mul_pos (hQ0.trans_le hQP) hQ0
  have t1 := acute_term h0 hQ hR (by linarith) (by linarith) hR (by linarith) hL
  have t2 := acute_term hQ h0 hR hP (by linarith) hR (by linarith) hM
  have t3 := acute_term hR h0 hQ hP (by linarith) hQ (by linarith) hN
  linarith

/-- Sign `+1`, the last angle obtuse. -/
lemma form_obtuse (hL : L ≤ P + 78 / 10000 * (P * Q + P * R) - 392 / 1000 * (Q * R))
    (hM : M ≤ Q + 78 / 10000 * (Q * P + Q * R) - 392 / 1000 * (P * R))
    (N0 : 0 ≤ N) (hN : N ≤ 3943 / 10000 * (P * Q) - 999 / 1000 * R) :
    0 < 558 * (P + Q + R) - 46 * (Q * R + P * R + P * Q) -
      L * (558 - 140 * (Q + R) + 351 / 2 * (Q * R) + 333 * R) -
      M * (558 - 140 * (P + R) + 351 / 2 * (P * R) + 333 * R) -
      N * (558 - 140 * (P + Q) + 24 * (P * Q) - 213 * Q) := by
  have hQ : 0 ≤ Q := hR.trans hRQ
  have h0 : 0 ≤ P := hQ.trans hQP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := prods hR hRQ hQP hP
  have g0 : 0 < P * Q := mul_pos (hQ0.trans_le hQP) hQ0
  have t1 := acute_term h0 hQ hR (by linarith) (by linarith) hR (by linarith) hL
  have t2 := acute_term hQ h0 hR hP (by linarith) hR (by linarith) hM
  have g8 : P * Q ≤ 1 / 100 := by nlinarith
  have t3 : N * (558 - 140 * (P + Q) + 24 * (P * Q) - 213 * Q) ≤ N * 559 :=
    mul_le_mul_of_nonneg_left (by linarith) N0
  linarith

/-- Sign `-1`. -/
lemma form_neg (hL : L ≤ P + 78 / 10000 * (P * Q + P * R) + 3943 / 10000 * (Q * R))
    (hM : M ≤ Q + 78 / 10000 * (Q * P + Q * R) + 3943 / 10000 * (P * R))
    (hN : N ≤ R + 78 / 10000 * (R * P + R * Q) + 3943 / 10000 * (P * Q)) :
    0 < 558 * (P + Q + R) - 46 * (Q * R + P * R + P * Q) -
      L * (558 - 140 * (Q + R) + 24 * (Q * R) - 213 * R) -
      M * (558 - 140 * (P + R) + 24 * (P * R) - 213 * R) -
      N * (558 - 140 * (P + Q) + 24 * (P * Q) - 213 * Q) := by
  have hQ : 0 ≤ Q := hR.trans hRQ
  have h0 : 0 ≤ P := hQ.trans hQP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := prods hR hRQ hQP hP
  have g0 : 0 < P * Q := mul_pos (hQ0.trans_le hQP) hQ0
  have t1 := obtuse_term h0 hQ hR (by linarith) (by linarith) hR (by linarith) hL
  have t2 := obtuse_term hQ h0 hR hP (by linarith) hR (by linarith) hM
  have t3 := obtuse_term hR h0 hQ hP (by linarith) hQ (by linarith) hN
  linarith

end Forms

/-! ### The frame theorem -/

private lemma fcell_sub (x : ℝ) : (π / 2 - π / 8 * x) / (π / 8) = 4 - x := by
  have := pi_ne_zero
  field_simp; ring

private lemma fcell_add (x : ℝ) : (π / 2 + π / 8 * x) / (π / 8) = 4 + x := by
  have := pi_ne_zero
  field_simp; ring

section Main

variable {P Q R A B C : ℝ}

private lemma ang_sub (x : ℝ) : x = π / 2 - π / 8 * ((π / 2 - x) / (π / 8)) := by
  have := pi_ne_zero
  field_simp; ring

private lemma ang_add (x : ℝ) : x = π / 2 + π / 8 * ((x - π / 2) / (π / 8)) := by
  have := pi_ne_zero
  field_simp; ring

private lemma acu {x : ℝ} (hx : x ≤ π) (hc : 0 ≤ cos x) : x ≤ π / 2 := by
  by_contra hlt
  have := cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hlt) (by linarith [pi_pos])
  linarith

private lemma obt {x : ℝ} (hx : 0 ≤ x) (hc : cos x ≤ 0) : π / 2 ≤ x := by
  by_contra hlt
  have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], not_le.1 hlt⟩
  linarith

private lemma cos_add' (x : ℝ) : cos (π / 2 + x) = -sin x := by rw [add_comm, cos_add_pi_div_two]

private lemma h_bounds : 0 < π / 8 ∧ π / 8 ≤ 39271 / 100000 ∧ 39268 / 100000 ≤ π / 8 := by
  have hp := pi_gt_d4
  have hp' := pi_lt_d4
  exact ⟨by positivity, by linarith, by linarith⟩

private lemma tenth {x : ℝ} (h : π / 8 * x ≤ 392 / 10000) : x ≤ 1 / 10 := by
  obtain ⟨h0, -, h2⟩ := h_bounds
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) h0
  linarith

/-- An acute angle in cell units. -/
private lemma acute_cell {L : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (R0 : 0 ≤ R)
    (p1 : π / 8 * P ≤ 392 / 10000) (q1 : π / 8 * Q ≤ 392 / 10000) (r1 : π / 8 * R ≤ 392 / 10000)
    (L0 : 0 ≤ L) (hL : π / 8 * L ≤ π / 2) (e : cos (π / 8 * Q) * cos (π / 8 * R) *
      sin (π / 8 * L) = sin (π / 8 * P) - sin (π / 8 * Q) * sin (π / 8 * R)) :
    L ≤ P + 78 / 10000 * (P * Q + P * R) - 392 / 1000 * (Q * R) ∧ L ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := h_bounds
  have b := (frame_angle (by positivity) p1 (by positivity) q1 (by positivity) r1
    (by positivity) hL).1 e
  have PQ := mul_le_mul_of_nonneg_left (tenth q1) P0
  have PR := mul_le_mul_of_nonneg_left (tenth r1) P0
  have QR : 0 ≤ Q * R := by positivity
  have l1 : π / 8 * (39268 / 100000 * (Q * R)) ≤ π / 8 * (π / 8 * (Q * R)) := by gcongr
  have l2 : 0 ≤ π / 8 * (Q * R) := by positivity
  have hL := cell_bound (x := -(392 / 1000 * (Q * R))) h0 h1 P0 Q0 R0 (tenth q1) (tenth r1)
    (N := L) (by linarith)
  have := tenth p1
  exact ⟨by linarith, by linarith⟩

/-- An obtuse angle in cell units, sign `-1`. -/
private lemma obtuse_cell {L : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (R0 : 0 ≤ R)
    (p1 : π / 8 * P ≤ 392 / 10000) (q1 : π / 8 * Q ≤ 392 / 10000) (r1 : π / 8 * R ≤ 392 / 10000)
    (L0 : 0 ≤ L) (hL : π / 8 * L ≤ π / 2) (e : cos (π / 8 * Q) * cos (π / 8 * R) *
      sin (π / 8 * L) = sin (π / 8 * P) + sin (π / 8 * Q) * sin (π / 8 * R)) :
    L ≤ P + 78 / 10000 * (P * Q + P * R) + 3943 / 10000 * (Q * R) ∧ L ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := h_bounds
  have b := (frame_angle (by positivity) p1 (by positivity) q1 (by positivity) r1
    (by positivity) hL).2.1 e
  have PQ := mul_le_mul_of_nonneg_left (tenth q1) P0
  have PR := mul_le_mul_of_nonneg_left (tenth r1) P0
  have QR' := mul_le_mul (tenth q1) (tenth r1) R0 (by norm_num)
  have QR : 0 ≤ Q * R := by positivity
  have l1 : π / 8 * (π / 8 * (Q * R)) ≤ π / 8 * (39271 / 100000 * (Q * R)) := by gcongr
  have l2 : 0 ≤ π / 8 * (Q * R) := by positivity
  have hL := cell_bound (x := 3943 / 10000 * (Q * R)) h0 h1 P0 Q0 R0 (tenth q1) (tenth r1)
    (N := L) (by linarith)
  have := tenth p1
  exact ⟨by linarith, by linarith⟩

/-- An obtuse largest angle in cell units, sign `+1`. -/
private lemma last_cell {N : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (R0 : 0 ≤ R)
    (p1 : π / 8 * P ≤ 392 / 10000) (q1 : π / 8 * Q ≤ 392 / 10000) (r1 : π / 8 * R ≤ 392 / 10000)
    (N0 : 0 ≤ N) (hN : π / 8 * N ≤ π / 2) (e : cos (π / 8 * P) * cos (π / 8 * Q) *
      sin (π / 8 * N) = sin (π / 8 * P) * sin (π / 8 * Q) - sin (π / 8 * R)) :
    N ≤ 3943 / 10000 * (P * Q) - 999 / 1000 * R ∧ N ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := h_bounds
  have b := (frame_angle (by positivity) r1 (by positivity) p1 (by positivity) q1
    (by positivity) hN).2.2 e
  have PQ' := mul_le_mul (tenth p1) (tenth q1) Q0 (by norm_num)
  have PQ : 0 ≤ P * Q := by positivity
  have l1 : π / 8 * (π / 8 * (P * Q)) ≤ π / 8 * (39271 / 100000 * (P * Q)) := by gcongr
  have l2 : 0 ≤ π / 8 * (P * Q) := by positivity
  have hN : N ≤ 3943 / 10000 * (P * Q) - 999 / 1000 * R :=
    le_of_mul_le_mul_left (by linarith) h0
  exact ⟨hN, by linarith⟩

/-- The sines of the sorted deviations. -/
private lemma sines (R0 : 0 ≤ R) (hRQ : R ≤ Q) (hQP : Q ≤ P) (p1 : π / 8 * P ≤ 392 / 10000) :
    (0 ≤ sin (π / 8 * R) ∧ sin (π / 8 * R) ≤ sin (π / 8 * Q) ∧ sin (π / 8 * Q) ≤ sin (π / 8 * P)) ∧
      sin (π / 8 * P) ≤ 1 ∧ 0 < cos (π / 8 * P) ∧ 0 < cos (π / 8 * Q) ∧ 0 < cos (π / 8 * R) := by
  obtain ⟨h0, -, -⟩ := h_bounds
  have hp := pi_gt_three
  have a1 : π / 8 * R ≤ π / 8 * Q := by gcongr
  have a2 : π / 8 * Q ≤ π / 8 * P := by gcongr
  have a0 : 0 ≤ π / 8 * R := by positivity
  refine ⟨⟨sin_nonneg_of_nonneg_of_le_pi a0 (by linarith),
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1,
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a2⟩, sin_le_one _, ?_, ?_, ?_⟩ <;>
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

variable (R0 : 0 ≤ R) (hRQ : R ≤ Q) (hQP : Q ≤ P) (p1 : π / 8 * P ≤ 392 / 10000)
  (hQ0 : 0 < Q)
include R0 hRQ hQP p1 hQ0

private lemma frame_plus
    (h : IsTri 1 (π / 2 - π / 8 * P) (π / 2 - π / 8 * Q) (π / 2 - π / 8 * R) A B C) :
    0 < 6000 / π * triF (π / 2 - π / 8 * P) (π / 2 - π / 8 * Q) (π / 2 - π / 8 * R) A B C := by
  have pp := pi_ne_zero
  obtain ⟨h0, -, -⟩ := h_bounds
  obtain ⟨⟨s0, s1, s2⟩, s3, cp, cq, cr⟩ := sines R0 hRQ hQP p1
  have Q0 := R0.trans hRQ
  have P0 := Q0.trans hQP
  have q1 : π / 8 * Q ≤ 392 / 10000 := le_trans (by gcongr) p1
  have r1 : π / 8 * R ≤ 392 / 10000 := le_trans (by gcongr) q1
  have hP := tenth p1
  have eA := h.cosA
  have eB := h.cosB
  have eC := h.cosC
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub, one_mul] at eA eB eC
  have t1 := mul_le_mul_of_nonneg_left (s1.trans (s2.trans s3)) (s0.trans s1)
  have t2 := mul_le_mul_of_nonneg_right s3 s0
  have hA : A ≤ π / 2 := acu h.A_le
    (nonneg_of_mul_nonneg_right (by rw [eA]; linarith) (mul_pos cq cr))
  have hB : B ≤ π / 2 := acu h.B_le
    (nonneg_of_mul_nonneg_right (by rw [eB]; linarith) (mul_pos cp cr))
  have A0 := h.A_nonneg
  have B0 := h.B_nonneg
  have C0 := h.C_nonneg
  have C1 := h.C_le
  clear h t1 t2 s0 s1 s2 s3 cp cq cr
  obtain ⟨L, rfl⟩ : ∃ L, A = π / 2 - π / 8 * L := ⟨_, ang_sub A⟩
  obtain ⟨M, rfl⟩ : ∃ M, B = π / 2 - π / 8 * M := ⟨_, ang_sub B⟩
  have L0 : 0 ≤ L := nonneg_of_mul_nonneg_right (by linarith) h0
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_right (by linarith) h0
  rw [cos_pi_div_two_sub] at eA eB
  obtain ⟨hL, L1⟩ := acute_cell P0 Q0 R0 p1 q1 r1 L0 (by linarith) eA
  obtain ⟨hM, M1⟩ := acute_cell Q0 P0 R0 q1 p1 r1 M0 (by linarith) eB
  have m1 : min Q R = R := min_eq_right hRQ
  have m2 : min P R = R := min_eq_right (hRQ.trans hQP)
  have m3 : min P Q = Q := min_eq_right hQP
  rcases le_total C (π / 2) with hC | hC
  · obtain ⟨N, rfl⟩ : ∃ N, C = π / 2 - π / 8 * N := ⟨_, ang_sub C⟩
    have N0 : 0 ≤ N := nonneg_of_mul_nonneg_right (by linarith) h0
    rw [cos_pi_div_two_sub] at eC
    obtain ⟨hN, N1⟩ := acute_cell R0 P0 Q0 r1 p1 q1 N0 (by linarith) eC
    rw [triF_eq_triG, fcell_sub, fcell_sub, fcell_sub, fcell_sub, fcell_sub, fcell_sub, triG,
      cellK_frame_lo Q0 R0 (by linarith) L0 L1, cellK_frame_lo P0 R0 (by linarith) M0 M1,
      cellK_frame_lo P0 Q0 (by linarith) N0 N1, m1, m2, m3]
    refine (form_acute R0 hRQ hQP hP hQ0 hL hM hN).trans_eq ?_
    field_simp
    ring
  · obtain ⟨N, rfl⟩ : ∃ N, C = π / 2 + π / 8 * N := ⟨_, ang_add C⟩
    have N0 : 0 ≤ N := nonneg_of_mul_nonneg_right (by linarith) h0
    rw [cos_add'] at eC
    obtain ⟨hN, N1⟩ := last_cell P0 Q0 R0 p1 q1 r1 N0 (by linarith) (by linarith)
    rw [triF_eq_triG, fcell_sub, fcell_sub, fcell_sub, fcell_sub, fcell_sub, fcell_add, triG,
      cellK_frame_lo Q0 R0 (by linarith) L0 L1, cellK_frame_lo P0 R0 (by linarith) M0 M1,
      cellK_frame_hi P0 Q0 (by linarith) N0 N1, m1, m2, m3]
    refine (form_obtuse R0 hRQ hQP hP hQ0 hL hM N0 hN).trans_eq ?_
    field_simp
    ring

private lemma frame_minus
    (h : IsTri (-1) (π / 2 - π / 8 * P) (π / 2 - π / 8 * Q) (π / 2 - π / 8 * R) A B C) :
    0 < 6000 / π * triF (π / 2 - π / 8 * P) (π / 2 - π / 8 * Q) (π / 2 - π / 8 * R) A B C := by
  have pp := pi_ne_zero
  obtain ⟨h0, -, -⟩ := h_bounds
  obtain ⟨⟨s0, s1, s2⟩, s3, cp, cq, cr⟩ := sines R0 hRQ hQP p1
  have Q0 := R0.trans hRQ
  have P0 := Q0.trans hQP
  have q1 : π / 8 * Q ≤ 392 / 10000 := le_trans (by gcongr) p1
  have r1 : π / 8 * R ≤ 392 / 10000 := le_trans (by gcongr) q1
  have hP := tenth p1
  have eA := h.cosA
  have eB := h.cosB
  have eC := h.cosC
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub] at eA eB eC
  have t1 := mul_nonneg (s0.trans s1) s0
  have t2 := mul_nonneg ((s0.trans s1).trans s2) s0
  have t3 := mul_nonneg ((s0.trans s1).trans s2) (s0.trans s1)
  have hA : π / 2 ≤ A := obt h.A_nonneg
    (nonpos_of_mul_nonpos_right (by rw [eA]; linarith) (mul_pos cq cr))
  have hB : π / 2 ≤ B := obt h.B_nonneg
    (nonpos_of_mul_nonpos_right (by rw [eB]; linarith) (mul_pos cp cr))
  have hC : π / 2 ≤ C := obt h.C_nonneg
    (nonpos_of_mul_nonpos_right (by rw [eC]; linarith) (mul_pos cp cq))
  have A1 := h.A_le
  have B1 := h.B_le
  have C1 := h.C_le
  clear h t1 t2 t3 s0 s1 s2 s3 cp cq cr
  obtain ⟨L, rfl⟩ : ∃ L, A = π / 2 + π / 8 * L := ⟨_, ang_add A⟩
  obtain ⟨M, rfl⟩ : ∃ M, B = π / 2 + π / 8 * M := ⟨_, ang_add B⟩
  obtain ⟨N, rfl⟩ : ∃ N, C = π / 2 + π / 8 * N := ⟨_, ang_add C⟩
  have L0 : 0 ≤ L := nonneg_of_mul_nonneg_right (by linarith) h0
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_right (by linarith) h0
  have N0 : 0 ≤ N := nonneg_of_mul_nonneg_right (by linarith) h0
  rw [cos_add'] at eA eB eC
  obtain ⟨hL, L1⟩ := obtuse_cell P0 Q0 R0 p1 q1 r1 L0 (by linarith) (by linarith)
  obtain ⟨hM, M1⟩ := obtuse_cell Q0 P0 R0 q1 p1 r1 M0 (by linarith) (by linarith)
  obtain ⟨hN, N1⟩ := obtuse_cell R0 P0 Q0 r1 p1 q1 N0 (by linarith) (by linarith)
  rw [triF_eq_triG, fcell_sub, fcell_sub, fcell_sub, fcell_add, fcell_add, fcell_add, triG,
    cellK_frame_hi Q0 R0 (by linarith) L0 L1, cellK_frame_hi P0 R0 (by linarith) M0 M1,
    cellK_frame_hi P0 Q0 (by linarith) N0 N1, min_eq_right hRQ, min_eq_right (hRQ.trans hQP),
    min_eq_right hQP]
  refine (form_neg R0 hRQ hQP hP hQ0 hL hM hN).trans_eq ?_
  field_simp
  ring

end Main

/-- **The frame region.** -/
theorem frame_pos {σ a b c A B C : ℝ} (h : IsTri σ a b c A B C) (ha : π / 2 - 392 / 10000 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hb : b < π / 2) : 0 < triF a b c A B C := by
  obtain ⟨h0, -, -⟩ := h_bounds
  obtain ⟨P, rfl⟩ : ∃ P, a = π / 2 - π / 8 * P := ⟨_, ang_sub a⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, b = π / 2 - π / 8 * Q := ⟨_, ang_sub b⟩
  obtain ⟨R, rfl⟩ : ∃ R, c = π / 2 - π / 8 * R := ⟨_, ang_sub c⟩
  have R0 : 0 ≤ R := nonneg_of_mul_nonneg_right (by linarith [h.c_le]) h0
  have hRQ : R ≤ Q := le_of_mul_le_mul_left (by linarith) h0
  have hQP : Q ≤ P := le_of_mul_le_mul_left (by linarith) h0
  have hQ0 : 0 < Q := pos_of_mul_pos_right (by linarith) h0.le
  refine pos_of_mul_pos_right (a := 6000 / π) ?_ (by positivity)
  rcases h.sign with rfl | rfl
  · exact frame_plus R0 hRQ hQP (by linarith) hQ0 h
  · exact frame_minus R0 hRQ hQP (by linarith) hQ0 h

end FejesToth
