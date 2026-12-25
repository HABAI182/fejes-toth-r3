module

public import FejesToth.DiscreteAsymptotic.PairLip

/-!
# Pairs of points near the axes of a frame

* `one_sub_ang_le`, `one_sub_ang_le_add`: upper bounds for the angle in height and longitude;
* `core_same`: two points of one cluster gain `min |Δ₁| |Δ₂| / 20`, up to a small multiple of their
  smallest coordinates.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma raise_le_add {A s t : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ Real.pi / 2) (hd : |s - t| ≤ Real.pi / 2) :
    Real.arccos |Real.cos s * Real.cos t * Real.cos A + Real.sin s * Real.sin t| ≤
      A + |s - t| := by
  have hp := Real.pi_pos
  have hd0 := abs_nonneg (s - t)
  rcases le_total (A + |s - t|) (Real.pi / 2) with h | h
  swap
  · exact (Real.arccos_le_pi_div_two.2 (abs_nonneg _)).trans h
  have e1 : Real.cos |s - t| = Real.cos s * Real.cos t + Real.sin s * Real.sin t := by
    rw [Real.cos_abs, Real.cos_sub]
  have e2 := Real.cos_add s t
  have h2 := Real.cos_le_one (s + t)
  have key {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ Real.pi / 2) : 0 ≤ 1 - Real.cos a ∧
      1 - Real.cos a ≤ Real.sin a := by
    have c0 := Real.cos_nonneg_of_mem_Icc (x := a) ⟨by linarith, h1⟩
    have c1 := Real.cos_le_one a
    have s0 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have := Real.sin_sq_add_cos_sq a
    refine ⟨by linarith, ?_⟩
    by_contra! hcon
    nlinarith
  obtain ⟨a1, a2⟩ := key hA hA1
  obtain ⟨b1, b2⟩ := key hd0 hd
  have h3 := mul_le_mul a2 b2 b1 (a1.trans a2)
  have h4 : Real.cos (A + |s - t|) ≤
      Real.cos s * Real.cos t * Real.cos A + Real.sin s * Real.sin t := by
    rw [Real.cos_add]
    have h5 : Real.cos s * Real.cos t ≤ (1 + Real.cos |s - t|) / 2 := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 a1
    have h7 := mul_nonneg a1 b1
    linarith
  have h5 := Real.arccos_le_arccos (h4.trans (le_abs_self _))
  rwa [Real.arccos_cos (by positivity) (by linarith)] at h5

/-- The longitude of `x` in the plane of the axes `i` and `k`, in quarter turns. -/
noncomputable def lon (j k : Fin 3) (x : Fin 3 → ℝ) : ℝ := ang (x k / √(1 - x j ^ 2))

lemma one_sub_ang (t : ℝ) : 1 - ang |t| = 2 / Real.pi * Real.arccos |t| := by
  have := Real.pi_pos
  rw [ang, Real.arccos]; field_simp

/-- Hypotheses on a point near the circle through the axes `i` and `k`. -/
structure Flat (i j k : Fin 3) (x : Fin 3 → ℝ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  norm : x i ^ 2 + x j ^ 2 + x k ^ 2 = 1
  pos : 0 ≤ x i
  small : |x j| ≤ 1 / 10
  half : 2 * x k ^ 2 ≤ 1

section

variable {i j k : Fin 3} {x y : Fin 3 → ℝ}

lemma Flat.rad (h : Flat i j k x) : 0.99 ≤ √(1 - x j ^ 2) ∧ √(1 - x j ^ 2) ^ 2 = 1 - x j ^ 2 := by
  have h1 : x j ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h.small 2
    rw [sq_abs] at this; linarith
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sq_sqrt (by linarith)⟩

lemma Flat.bdd (h : Flat i j k x) : |x k| ≤ 0.708 ∧ |x k / √(1 - x j ^ 2)| ≤ 3 / 4 := by
  obtain ⟨h1, -⟩ := h.rad
  have h2 : |x k| ≤ 0.708 := abs_le_of_sq_le_sq (by linarith [h.half]) (by norm_num)
  refine ⟨h2, ?_⟩
  rw [abs_div, abs_of_pos (by linarith : 0 < √(1 - x j ^ 2)), div_le_iff₀ (by linarith)]
  linarith

lemma Flat.lon_sub (h : Flat i j k x) :
    |lon j k x - ang (x k)| ≤ 2 * |x k| * x j ^ 2 := by
  obtain ⟨h1, h2⟩ := h.rad
  obtain ⟨h3, h4⟩ := h.bdd
  have hC : 2 / Real.pi * (1 / √(1 - (3 / 4 : ℝ) ^ 2)) ≤ 1 := by
    have h1 : (0.66 : ℝ) ≤ √(1 - (3 / 4) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : 1 / √(1 - (3 / 4 : ℝ) ^ 2) ≤ 1 / 0.66 := one_div_le_one_div_of_le (by norm_num) h1
    have h3 : 2 / Real.pi ≤ 0.64 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
    calc _ ≤ 0.64 * (1 / 0.66) := mul_le_mul h3 h2 (by positivity) (by norm_num)
      _ ≤ (1 : ℝ) := by norm_num
  have h5 := ang_lip (by norm_num) hC h4 (h3.trans (by norm_num))
  refine h5.trans ?_
  set r := √(1 - x j ^ 2)
  have hr : 0 < r := by linarith
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (x j)]
  have e : x k / r - x k = x k * ((1 - r) / r) := by field_simp
  have h6 : (1 - r) / r ≤ 2 * x j ^ 2 := by
    rw [div_le_iff₀ hr]; nlinarith [sq_nonneg (x j)]
  have h7 : 0 ≤ (1 - r) / r := div_nonneg (by linarith) hr.le
  rw [one_mul, e, abs_mul, abs_of_nonneg h7]
  have := mul_le_mul_of_nonneg_left h6 (abs_nonneg (x k))
  linarith

lemma Flat.abs_lon_le (h : Flat i j k x) : |lon j k x| ≤ 3 / 4 := by
  obtain ⟨-, h4⟩ := h.bdd
  exact (abs_ang_le (h4.trans (by norm_num))).trans h4

lemma dot_flat (hx : Flat i j k x) (hy : Flat i j k y) :
    dot x y = Real.cos (Real.pi / 2 * ang (x j)) * Real.cos (Real.pi / 2 * ang (y j)) *
      Real.cos (Real.pi / 2 * |lon j k x - lon j k y|) +
      Real.sin (Real.pi / 2 * ang (x j)) * Real.sin (Real.pi / 2 * ang (y j)) := by
  have key {z : Fin 3 → ℝ} (hz : Flat i j k z) :
      Real.sin (Real.pi / 2 * ang (z j)) = z j ∧
      Real.cos (Real.pi / 2 * ang (z j)) = √(1 - z j ^ 2) ∧
      √(1 - z j ^ 2) * Real.sin (Real.pi / 2 * lon j k z) = z k ∧
      √(1 - z j ^ 2) * Real.cos (Real.pi / 2 * lon j k z) = z i := by
    obtain ⟨h1, h2⟩ := hz.rad
    obtain ⟨h3, h4⟩ := hz.bdd
    have e (t : ℝ) : Real.pi / 2 * ang t = Real.arcsin t := by rw [ang]; field_simp
    have hj := hz.small.trans (by norm_num : (1 / 10 : ℝ) ≤ 1)
    have h4' := h4.trans (by norm_num : (3 / 4 : ℝ) ≤ 1)
    set r := √(1 - z j ^ 2)
    have hr : 0 < r := by linarith
    refine ⟨sn_ang hj, by rw [e, Real.cos_arcsin], ?_, ?_⟩
    · change r * sn (ang (z k / r)) = _
      rw [sn_ang h4']; field_simp
    · rw [lon, e, Real.cos_arcsin]
      have e2 : 1 - (z k / r) ^ 2 = (z i / r) ^ 2 := by
        field_simp; linarith [hz.norm]
      rw [e2, Real.sqrt_sq (div_nonneg hz.pos hr.le)]; field_simp
  obtain ⟨a1, a2, a3, a4⟩ := key hx
  obtain ⟨b1, b2, b3, b4⟩ := key hy
  have e1 : Real.cos (Real.pi / 2 * |lon j k x - lon j k y|) =
      Real.cos (Real.pi / 2 * lon j k x - Real.pi / 2 * lon j k y) := by
    rw [← mul_sub, ← Real.cos_abs (Real.pi / 2 * (lon j k x - lon j k y)), abs_mul,
      abs_of_pos (by positivity : 0 < Real.pi / 2)]
  rw [e1, Real.cos_sub, a1, b1, a2, b2, dot_eq hx.ij hx.ik hx.jk]
  linear_combination (norm := ring_nf) -(y k) * a3 - (y i) * a4 -
    √(1 - x j ^ 2) * Real.sin (Real.pi / 2 * lon j k x) * b3 -
    √(1 - x j ^ 2) * Real.cos (Real.pi / 2 * lon j k x) * b4

/-- Height difference small compared to the longitude difference. -/
lemma one_sub_ang_le (hx : Flat i j k x) (hy : Flat i j k y) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : 0.8 * |ang (x j) - ang (y j)| ≤ θ * |lon j k x - lon j k y|)
    (h1 : |lon j k x - lon j k y| ≤ 1) :
    1 - ang |dot x y| ≤ |lon j k x - lon j k y| + θ * |ang (x j) - ang (y j)| := by
  have hp := Real.pi_pos
  rw [one_sub_ang, dot_flat hx hy]
  set D := |lon j k x - lon j k y|
  have hD : 0 ≤ D := abs_nonneg _
  have e : |Real.pi / 2 * ang (x j) - Real.pi / 2 * ang (y j)| =
      Real.pi / 2 * |ang (x j) - ang (y j)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have h2 : D ≤ Real.sin (Real.pi / 2 * D) := by
    have := Real.mul_le_sin (x := Real.pi / 2 * D) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi / 2 * D) = D := by field_simp
    rwa [e] at this
  have h3 := arccos_raise_le (A := Real.pi / 2 * D) (s := Real.pi / 2 * ang (x j))
    (t := Real.pi / 2 * ang (y j)) (θ := θ) (by positivity) hθ (by
      rw [e]
      have := mul_le_mul_of_nonneg_left h2 hθ
      nlinarith [abs_nonneg (ang (x j) - ang (y j)), Real.pi_lt_d2])
  rw [e] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 two_div_pi_pos.le
  refine h4.trans_eq ?_
  field_simp

/-- The angle is at most the sum of the height and longitude differences. -/
lemma one_sub_ang_le_add (hx : Flat i j k x) (hy : Flat i j k y)
    (h : |ang (x j) - ang (y j)| ≤ 1) (h1 : |lon j k x - lon j k y| ≤ 1) :
    1 - ang |dot x y| ≤ |lon j k x - lon j k y| + |ang (x j) - ang (y j)| := by
  have hp := Real.pi_pos
  rw [one_sub_ang, dot_flat hx hy]
  set D := |lon j k x - lon j k y|
  have hD : 0 ≤ D := abs_nonneg _
  have e : |Real.pi / 2 * ang (x j) - Real.pi / 2 * ang (y j)| =
      Real.pi / 2 * |ang (x j) - ang (y j)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have h3 := raise_le_add (A := Real.pi / 2 * D) (s := Real.pi / 2 * ang (x j))
    (t := Real.pi / 2 * ang (y j)) (by positivity) (by nlinarith) (by rw [e]; nlinarith)
  rw [e] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 two_div_pi_pos.le
  refine h4.trans_eq ?_
  field_simp

end

/-- A point of cluster `i` with all coordinates (in quarter turns) at most `e`. -/
structure Core (i j k : Fin 3) (e : ℝ) (x : Fin 3 → ℝ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  norm : x i ^ 2 + x j ^ 2 + x k ^ 2 = 1
  pos : 0 ≤ x i
  cj : |ang (x j)| ≤ e
  ck : |ang (x k)| ≤ e
  sj : |x j| ≤ 1.58 * |ang (x j)|
  sk : |x k| ≤ 1.58 * |ang (x k)|

lemma Rep.core {i j k : Fin 3} {x : Fin 3 → ℝ} {e : ℝ} (h : Rep i j k x) (he : |ang (x k)| ≤ e) :
    Core i j k e x :=
  ⟨h.ij, h.ik, h.jk, h.norm, h.pos, by
    refine le_trans ?_ he
    rw [abs_ang, abs_ang]; exact ang_mono h.lean, he,
    abs_le_ang' (h.abs_le_one j), abs_le_ang' (h.abs_le_one k)⟩

section

variable {i j k : Fin 3} {x y : Fin 3 → ℝ} {e : ℝ}

lemma Core.symm (h : Core i j k e x) : Core i k j e x :=
  ⟨h.ik, h.ij, h.jk.symm, by linarith [h.norm], h.pos, h.ck, h.cj, h.sk, h.sj⟩

lemma Core.flat (h : Core i j k e x) (he : e ≤ 1 / 1000) : Flat i j k x := by
  have h1 := h.sk; have h2 := h.ck
  have h3 : |x k| ≤ 1 / 100 := by linarith
  have h4 : x k ^ 2 ≤ (1 / 100) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  exact ⟨h.ij, h.ik, h.jk, h.norm, h.pos, by linarith [h.sj, h.cj], by linarith⟩

lemma Core.lon_sub (h : Core i j k e x) (he : e ≤ 1 / 1000) {m : ℝ}
    (hm : |ang (x j)| ≤ m ∨ |ang (x k)| ≤ m) :
    |lon j k x - ang (x k)| ≤ e * m := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans h.cj
  have h1 := (h.flat he).lon_sub
  have a0 := abs_nonneg (ang (x j)); have b0 := abs_nonneg (ang (x k))
  have h2 : |ang (x j)| * |ang (x k)| ≤ e * m := by
    rcases hm with hm | hm
    · rw [mul_comm]; exact mul_le_mul h.ck hm a0 he0
    · exact mul_le_mul h.cj hm b0 he0
  have h3 : |x k| * |x j| ≤ 1.58 * |ang (x k)| * (1.58 * |ang (x j)|) :=
    mul_le_mul h.sk h.sj (abs_nonneg _) (by positivity)
  have h4 : |x j| ≤ 1 / 100 := by linarith [h.sj, h.cj]
  have h5 : 2 * |x k| * x j ^ 2 = 2 * (|x k| * |x j|) * |x j| := by rw [← sq_abs]; ring
  have h6 : 2 * (|x k| * |x j|) * |x j| ≤ 2 * (|x k| * |x j|) * (1 / 100) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : 0 ≤ |ang (x j)| * |ang (x k)| := by positivity
  linarith

lemma abs_sub_close {a a' b b' r s : ℝ} (h1 : |a - a'| ≤ r) (h2 : |b - b'| ≤ s) :
    |a - b| ≤ |a' - b'| + (r + s) := by
  have : a - b = (a - a') + (a' - b') + (b' - b) := by ring
  rw [this]
  rw [abs_sub_comm] at h2
  exact (abs_add_three _ _ _).trans (by linarith)

/-- The distance of two points of one cluster. -/
lemma core_dist (hx : Core i j k e x) (hy : Core i j k e y) (he : e ≤ 1 / 1000) {mx my : ℝ}
    (hmx : |ang (x j)| ≤ mx ∨ |ang (x k)| ≤ mx) (hmy : |ang (y j)| ≤ my ∨ |ang (y k)| ≤ my) :
    1 - ang |dot x y| ≤ |ang (x j) - ang (y j)| + |ang (x k) - ang (y k)| -
      1 / 10 * min |ang (x j) - ang (y j)| |ang (x k) - ang (y k)| + 4 * e * (mx + my) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans hx.cj
  have k1 := hx.lon_sub he hmx
  have k2 := hy.lon_sub he hmy
  have j1 := hx.symm.lon_sub he hmx.symm
  have j2 := hy.symm.lon_sub he hmy.symm
  have fx := hx.flat he; have fy := hy.flat he
  have fx' := hx.symm.flat he; have fy' := hy.symm.flat he
  set a := |ang (x j) - ang (y j)| with ha
  set b := |ang (x k) - ang (y k)| with hb
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have ha1 : a ≤ 2 * e := by
    have := abs_sub (ang (x j)) (ang (y j)); linarith [hx.cj, hy.cj]
  have hb1 : b ≤ 2 * e := by
    have := abs_sub (ang (x k)) (ang (y k)); linarith [hx.ck, hy.ck]
  set E := e * mx + e * my with hE
  have hE0 : 0 ≤ E := by
    linarith [abs_nonneg (lon j k x - ang (x k)),
      abs_nonneg (lon j k y - ang (y k))]
  have hK : |lon j k x - lon j k y| ≤ b + E ∧ b ≤ |lon j k x - lon j k y| + E :=
    ⟨abs_sub_close k1 k2, abs_sub_close (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])⟩
  have hJ : |lon k j x - lon k j y| ≤ a + E ∧ a ≤ |lon k j x - lon k j y| + E :=
    ⟨abs_sub_close j1 j2, abs_sub_close (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])⟩
  have he2 : e * e ≤ 1 / 1000 := by nlinarith
  have hK1 : |lon j k x - lon j k y| ≤ 1 := by
    have := abs_sub_close (hx.lon_sub he (Or.inl hx.cj)) (hy.lon_sub he (Or.inl hy.cj))
    linarith
  have hJ1 : |lon k j x - lon k j y| ≤ 1 := by
    have := abs_sub_close (hx.symm.lon_sub he (Or.inl hx.ck))
      (hy.symm.lon_sub he (Or.inl hy.ck))
    linarith
  have hE' : 4 * e * (mx + my) = 4 * E := by rw [hE]; ring
  rw [hE']
  by_cases c1 : 0.8 * a ≤ 0.9 * |lon j k x - lon j k y|
  · have := one_sub_ang_le fx fy (θ := 0.9) (by norm_num) c1 hK1
    have h1 := min_le_left a b
    linarith [hK.1]
  by_cases c2 : 0.8 * b ≤ 0.9 * |lon k j x - lon k j y|
  · have := one_sub_ang_le fx' fy' (θ := 0.9) (by norm_num) c2 hJ1
    have h1 := min_le_right a b
    linarith [hJ.1]
  · have := one_sub_ang_le_add fx fy (by linarith) hK1
    have h1 := min_le_left a b
    have h2 := min_le_right a b
    push Not at c1 c2
    linarith [hK.1, hK.2, hJ.2]

/-- Two points of one cluster near the axis; the first one has the largest coordinate. -/
lemma core_same_aux (hx : Rep i j k x) (hxe : |ang (x k)| ≤ e) (hy : Core i j k e y)
    (he : e ≤ 1 / 1000) {d : (Fin 3 → ℝ) → Fin 3} (hd : IsCell i j k y d) {my : ℝ}
    (hmy : |ang (y j)| ≤ my ∨ |ang (y k)| ≤ my) (h1 : |ang (y j)| ≤ |ang (x k)|)
    (h2 : |ang (y k)| ≤ |ang (x k)|) :
    err x (cell i j k x) y d ≤
      -(1 / 20) * min |ang (x j) - ang (y j)| |ang (x k) - ang (y k)| +
        10 * e * (|ang (x j)| + my) := by
  have hcx := hx.core hxe
  have he0 : 0 ≤ e := (abs_nonneg _).trans hxe
  have g := core_dist hcx hy he (Or.inl le_rfl) hmy
  have p := same_le hx hd (h1.trans hx.halfK) h2
  unfold err
  have a0 := abs_nonneg (ang (x j)); have b0 := abs_nonneg (ang (y j))
  have c0 := abs_nonneg (ang (x k)); have d0 := abs_nonneg (ang (y k))
  have hmy0 : 0 ≤ my := by rcases hmy with h | h <;> linarith
  have q1 : |ang (y k)| * |ang (y j)| ≤ e * my := by
    rcases hmy with h | h
    · exact mul_le_mul hy.ck h b0 he0
    · rw [mul_comm]; exact mul_le_mul hy.cj h d0 he0
  set a := |ang (x j) - ang (y j)| with ha
  set b := |ang (x k) - ang (y k)| with hb
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have q2 : (|ang (x k)| + |ang (y k)|) * a ≤ 2 * e * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha0
  have q3 : a ≤ 2 * min a b + 2 * (|ang (x j)| + my) := by
    have t1 : a ≤ |ang (x j)| + |ang (y j)| := abs_sub _ _
    have t2 : |ang (x k)| ≤ b + |ang (y k)| := by
      have := abs_sub_abs_le_abs_sub (ang (x k)) (ang (y k)); linarith
    rcases le_total a b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      rcases hmy with h' | h' <;> linarith
  have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 2 * e)
  have q5 : e * min a b ≤ 1 / 1000 * min a b :=
    mul_le_mul_of_nonneg_right he (le_min ha0 hb0)
  have q6 : 0 ≤ e * |ang (x j)| := by positivity
  have q7 : 0 ≤ e * my := by positivity
  have q8 := le_min ha0 hb0
  linarith

end

end FejesToth.Discrete
