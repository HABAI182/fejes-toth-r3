module

public import FejesToth.DiscreteAsymptotic.PairCore

/-!
# Pairs of points near two different axes of a frame

`core_cross`: the error of two points of different clusters is bounded by the two terms `inter x y`
and `inter y x`, up to a small multiple of the smallest coordinates.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma cos_close {u v w : ℝ} (hu : 0 ≤ u) (h : u ^ 2 + v ^ 2 + w ^ 2 = 1) (hv : |v| ≤ 1 / 100)
    (hw : |w| ≤ 1 / 100) : |u - Real.cos (Real.pi / 2 * ang v)| ≤ w ^ 2 := by
  have e1 : Real.cos (Real.pi / 2 * ang v) = √(1 - v ^ 2) := by
    rw [show Real.pi / 2 * ang v = Real.arcsin v by rw [ang]; field_simp, Real.cos_arcsin]
  have h1 : v ^ 2 ≤ 1 / 10000 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (by norm_num)
  have h1' : w ^ 2 ≤ 1 / 10000 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans (by norm_num)
  rw [e1]
  have h2 : (1 / 2 : ℝ) ≤ √(1 - v ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h3 := Real.sq_sqrt (by linarith : 0 ≤ 1 - v ^ 2)
  set r := √(1 - v ^ 2)
  have h4 : (r - u) * (r + u) = w ^ 2 := by linarith
  have h6 : (1 / 2 : ℝ) ≤ u := by
    by_contra! hcon
    nlinarith
  have h5 : 0 ≤ r - u := by
    by_contra! hcon
    nlinarith [sq_nonneg w]
  rw [abs_sub_comm, abs_of_nonneg h5]
  nlinarith

section

variable {i j k : Fin 3} {x y : Fin 3 → ℝ} {e : ℝ}

lemma sq_bound {t p : ℝ} (h : |t| ≤ 1.58 * |p|) : t ^ 2 ≤ 2.4964 * |p| ^ 2 := by
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by ring)

lemma dot_cross (hx : Core i j k e x) (hy : Core j i k e y) (he : e ≤ 1 / 1000) :
    |dot x y - sn (ang (x j) + ang (y i)) - x k * y k| ≤
      4 * (|ang (x j)| * |ang (y k)| ^ 2 + |ang (y i)| * |ang (x k)| ^ 2) := by
  have hxk := hx.sk; have hxj := hx.sj; have hyk := hy.sk; have hyi := hy.sj
  have hxk' := hx.ck; have hxj' := hx.cj; have hyk' := hy.ck; have hyi' := hy.cj
  have kx := cos_close hx.pos hx.norm (by linarith) (by linarith)
  have ky := cos_close hy.pos hy.norm (by linarith) (by linarith)
  have eS : sn (ang (x j) + ang (y i)) = x j * Real.cos (Real.pi / 2 * ang (y i)) +
      Real.cos (Real.pi / 2 * ang (x j)) * y i := by
    rw [sn, mul_add, Real.sin_add]
    have h1 : Real.sin (Real.pi / 2 * ang (x j)) = x j := sn_ang (by linarith)
    have h2 : Real.sin (Real.pi / 2 * ang (y i)) = y i := sn_ang (by linarith)
    rw [h1, h2]
  have e1 : dot x y - sn (ang (x j) + ang (y i)) - x k * y k =
      x j * (y j - Real.cos (Real.pi / 2 * ang (y i))) +
        (x i - Real.cos (Real.pi / 2 * ang (x j))) * y i := by
    rw [eS, dot_eq hx.ij hx.ik hx.jk]; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hxj (ky.trans (sq_bound hyk)) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (kx.trans (sq_bound hxk)) hyi (abs_nonneg _) (by positivity)
  have h3 : 0 ≤ |ang (x j)| * |ang (y k)| ^ 2 := by positivity
  have h4 : 0 ≤ |ang (y i)| * |ang (x k)| ^ 2 := by positivity
  linarith

lemma abs_sn_le (S : ℝ) : |sn S| ≤ 1.58 * |S| := by
  have h1 : |sn S| ≤ |Real.pi / 2 * S| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (abs_nonneg _))

lemma ang_two_terms {D S t P R : ℝ} (hS : |S| ≤ 1 / 100) (ht : |t| ≤ 2.4964 * P)
    (hP : P ≤ 1 / 100) (hR : R ≤ 1 / 100) (hPt : P ≤ ang |t|) (h : |D - sn S - t| ≤ 4 * R) :
    |S| - ang |D| ≤ 2.4964 * P + 4 * R ∧ P - ang |D| ≤ 1.58 * |S| + 4 * R := by
  have hsS := abs_sn_le S
  have hd34 : |D| ≤ 3 / 4 := by
    have h1 : |D| ≤ |D - sn S - t| + |sn S| + |t| := by
      calc |D| = |(D - sn S - t) + sn S + t| := by ring_nf
        _ ≤ _ := abs_add_three _ _ _
    linarith
  constructor
  · have h1 := ang_lip_one (u := sn S) (v := D) (by linarith) hd34
    rw [← abs_ang (sn S), ang_sn (by linarith)] at h1
    have h2 : |sn S - D| ≤ |D - sn S - t| + |t| := by
      rw [abs_sub_comm (sn S)]
      calc |D - sn S| = |(D - sn S - t) + t| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · have h1 := ang_lip_one (u := t) (v := D) (by linarith) hd34
    have h2 : |t - D| ≤ |D - sn S - t| + |sn S| := by
      rw [abs_sub_comm t]
      calc |D - t| = |(D - sn S - t) + sn S| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith

/-- Points of different clusters: the error in terms of the two main contributions. -/
lemma cross_aux (hx : Core i j k e x) (hy : Core j i k e y) (he : e ≤ 1 / 1000)
    {c d : (Fin 3 → ℝ) → Fin 3} {g : ℝ}
    (hp : psame c d ≤ (1 - g) * |ang (x j) + ang (y i)| + |ang (x k)| * |ang (y k)|) :
    err x c y d ≤ 4 * min (|ang (x k)| * |ang (y k)|) |ang (x j) + ang (y i)| -
      g * |ang (x j) + ang (y i)| +
      4 * (|ang (x j)| * |ang (y k)| ^ 2 + |ang (y i)| * |ang (x k)| ^ 2) := by
  have hr := dot_cross hx hy he
  have hxk := hx.sk; have hyk := hy.sk
  have hxk' := hx.ck; have hxj' := hx.cj; have hyk' := hy.ck; have hyi' := hy.cj
  have a0 := abs_nonneg (ang (x j)); have b0 := abs_nonneg (ang (y i))
  have c0 := abs_nonneg (ang (x k)); have d0 := abs_nonneg (ang (y k))
  have hS1 := abs_add_le (ang (x j)) (ang (y i))
  have hP0 : 0 ≤ |ang (x k)| * |ang (y k)| := by positivity
  have hPx : |x k * y k| ≤ 2.4964 * (|ang (x k)| * |ang (y k)|) := by
    rw [abs_mul]
    exact (mul_le_mul hxk hyk (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hPe : |ang (x k)| * |ang (y k)| ≤ 1 / 100 := by
    have := mul_le_mul hxk' (hyk'.trans (by linarith : e ≤ 1)) d0 (c0.trans hxk')
    linarith
  have hRe : |ang (x j)| * |ang (y k)| ^ 2 + |ang (y i)| * |ang (x k)| ^ 2 ≤ 1 / 100 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ d0 (by linarith) :
      |ang (y k)| ^ 2 ≤ 1) a0
    have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ c0 (by linarith) :
      |ang (x k)| ^ 2 ≤ 1) b0
    linarith
  have h3 : |ang (x k)| * |ang (y k)| ≤ ang |x k * y k| := by
    have := mul_le_ang (p := |ang (x k)|) (q := |ang (y k)|) c0 (by linarith) d0 (by linarith)
    rwa [sn_abs_ang (by linarith), sn_abs_ang (by linarith), ← abs_mul (x k)] at this
  obtain ⟨t1, t2⟩ := ang_two_terms (S := ang (x j) + ang (y i)) (by linarith) hPx hPe hRe h3 hr
  have hS0 := abs_nonneg (ang (x j) + ang (y i))
  unfold err
  generalize |ang (x k)| * |ang (y k)| = P at *
  generalize |ang (x j) + ang (y i)| = S at *
  rcases min_cases P S with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

lemma min_add_le {P S a b : ℝ} (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : S ≤ a + b) :
    min P S ≤ min a P + min b P := by
  rcases min_cases a P with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases min_cases b P with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1, h2]
  · exact (min_le_right _ _).trans h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- The interaction of a point `x` (leaning to axis `k`, smallest coordinate `j`) with a point `y`
of cluster `i'`. -/
noncomputable def inter (j k i' : Fin 3) (x y : Fin 3 → ℝ) : ℝ :=
  if i' = j then min |ang (x j)| (|ang (x k)| * |ang (y k)|) else 0

lemma Rep.min_le (h : Rep i j k x) : |ang (x j)| ≤ |ang (x k)| := by
  rw [abs_ang, abs_ang]; exact ang_mono h.lean

/-- Points near two different axes. -/
theorem core_cross {i j k i' j' k' : Fin 3} (hx : Rep i j k x) (hy : Rep i' j' k' y) (hi : i' ≠ i)
    (hxe : |ang (x k)| ≤ e) (hye : |ang (y k')| ≤ e) (he : e ≤ 1 / 1000) :
    err x (cell i j k x) y (cell i' j' k' y) ≤
      4 * (inter j k i' x y + inter j' k' i y x) + 10 * e * (|ang (x j)| + |ang (y j')|) := by
  have hij := hx.ij; have hik := hx.ik; have hjk := hx.jk
  have cx := hx.core hxe; have cy := hy.core hye
  have lx := hx.min_le; have ly := hy.min_le
  have he0 : 0 ≤ e := (abs_nonneg _).trans hxe
  have hij' := hy.ij; have hik' := hy.ik; have hjk' := hy.jk
  -- elementary estimates
  have small {u v l : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ e) (hv : 0 ≤ v) (hv1 : v ≤ e) (hl : 0 ≤ l) :
      0 ≤ l * e ∧ l * v ^ 2 ≤ l * e ∧ v * l ≤ l * e ∧ l * v ≤ l * e ∧ v * l ^ 2 ≤ l * e * l := by
    have h1 := mul_le_mul_of_nonneg_left hv1 hl
    have h2 : v ^ 2 ≤ v := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hl
    have h4 := mul_le_mul_of_nonneg_right h1 hl
    refine ⟨by positivity, by linarith, by linarith, h1, by nlinarith⟩
  have gain {g S u v : ℝ} (hg : 0 ≤ g) (hge : g ≤ e) (hu : u ≤ S + v) (hv0 : 0 ≤ v)
      (hS : 0 ≤ S) (hu0 : 0 ≤ u) : 4 * (u * g ^ 2) ≤ g * S + v * e := by
    have h1 : g * S * (4 * g) ≤ g * S * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4 * g ^ 2 ≤ e := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hv0
    have h4 := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 4 * g ^ 2)
    linarith
  -- all cases for the representation of `y`
  have hc : (i' = j ∧ j' = k ∧ k' = i) ∨ (i' = j ∧ j' = i ∧ k' = k) ∨
      (i' = k ∧ j' = j ∧ k' = i) ∨ (i' = k ∧ j' = i ∧ k' = j) := by
    rcases cell_cases hij hik hjk i' with h | h | h <;>
      rcases cell_cases hij hik hjk j' with h1 | h1 | h1 <;>
      rcases cell_cases hij hik hjk k' with h2 | h2 | h2 <;> simp_all
  have ax := abs_nonneg (ang (x j)); have bx := abs_nonneg (ang (x k))
  have ay := abs_nonneg (ang (y j')); have by' := abs_nonneg (ang (y k'))
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `y` near `j` leaning to `i`, `x` leaning to `k`
    have h := cross_aux cx cy.symm he (cross_le' hx (isCell hy).symm hy.halfK)
    have m := min_add_le (mul_nonneg bx ay) ax by' (abs_add_le (ang (x i')) (ang (y k')))
    have g := gain (S := |ang (x i') + ang (y k')|) bx hxe (u := |ang (y k')|)
      (v := |ang (x i')|) (by
        have := abs_sub_abs_le_abs_sub (ang (y k')) (-ang (x i'))
        rw [abs_neg, sub_neg_eq_add, add_comm (ang (y k'))] at this; linarith) ax (abs_nonneg _) by'
    obtain ⟨s0, -, -, -, -⟩ := small bx hxe by' hye ax
    obtain ⟨s1, s2, s3, s4, s5⟩ := small bx hxe bx hxe ay
    have s6 : |ang (x i')| * |ang (y j')| ^ 2 ≤ |ang (y j')| * e * 1 := by
      have := mul_le_mul (lx.trans hxe) (le_refl (|ang (y j')| ^ 2)) (by positivity) he0
      nlinarith
    have s7 := min_le_right |ang (y k')| (|ang (x j')| * |ang (y j')|)
    simp only [inter, ite_true, hjk'.symm, ite_false]
    linarith
  · -- both lean to `k`
    have h := cross_aux cx cy he (g := 0) (by
      have := cross_le hij hik hjk (isCell hx) (isCell hy) hx.halfJ hy.halfJ
      linarith)
    have m := min_add_le (mul_nonneg bx by') ax ay (abs_add_le (ang (x i')) (ang (y j')))
    obtain ⟨s1, s2, -⟩ := small bx hxe by' hye ax
    obtain ⟨s3, s4, -⟩ := small bx hxe bx hxe ay
    simp only [inter, ite_true]
    rw [mul_comm |ang (y k')| |ang (x k')|]
    linarith
  · -- `y` near `k` leaning to `i`, both have smallest coordinate `j`
    have h := cross_aux cx.symm cy.symm he (g := 0) (by
      have := cross_le hik hij hjk.symm (isCell hx).symm (isCell hy).symm hx.halfK hy.halfK
      linarith)
    have m := min_le_left (|ang (x j')| * |ang (y j')|) |ang (x i') + ang (y k')|
    obtain ⟨s1, -, -, s2, -⟩ := small bx hxe (ay) (ly.trans hye) ax
    obtain ⟨s3, -⟩ := small bx hxe bx hxe ay
    have s4 : |ang (x i')| * |ang (y j')| ^ 2 ≤ |ang (y j')| * e := by
      have := mul_le_mul hxe (le_refl (|ang (y j')| ^ 2)) (by positivity) he0
      nlinarith [ly]
    have s5 : |ang (y k')| * |ang (x j')| ^ 2 ≤ |ang (x j')| * e := by
      have := mul_le_mul hye (le_refl (|ang (x j')| ^ 2)) (by positivity) he0
      nlinarith [lx]
    simp only [inter, hjk.symm, hjk'.symm, ite_false]
    linarith
  · -- `y` near `k` leaning to `j`, `x` leans to `k`
    have hp := cross_le' hy (isCell hx).symm hx.halfK
    rw [psame_comm] at hp
    have h := cross_aux cx.symm cy he (g := |ang (y k')|) (by
      rw [add_comm (ang (x i')), mul_comm |ang (x k')|]; exact hp)
    have m := min_le_left (|ang (x k')| * |ang (y k')|) |ang (x i') + ang (y j')|
    have g := gain (S := |ang (x i') + ang (y j')|) by' hye (u := |ang (x i')|)
      (v := |ang (y j')|) (by
        have := abs_sub_abs_le_abs_sub (ang (x i')) (-ang (y j'))
        rw [abs_neg, sub_neg_eq_add] at this; linarith) ay (abs_nonneg _) bx
    obtain ⟨s1, -, -, s2, -⟩ := small bx hxe by' hye ax
    obtain ⟨s3, -⟩ := small bx hxe bx hxe ay
    have s5 : |ang (y j')| * |ang (x k')| ^ 2 ≤ |ang (x k')| * e := by
      have := mul_le_mul (ly.trans hye) (le_refl (|ang (x k')| ^ 2)) (by positivity) he0
      nlinarith [lx]
    have s6 : 0 ≤ min |ang (y j')| (|ang (y k')| * |ang (x k')|) := by positivity
    simp only [inter, hik', ite_false, ite_true]
    linarith

end

end FejesToth.Discrete
