module

public import FejesToth.DiscreteAsymptotic.PairWild

/-!
# A point far out on a circle against points near the third axis

`wild_third`: `x` is near axis `i`, leans to axis `k` and has a tiny coordinate at axis `j`; the
point `y` is near axis `j`.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

section

variable {i j k : Fin 3} {x y : Fin 3 → ℝ}

/-- The point `y` is not on the far side of `x`. -/
def Good (i j k : Fin 3) (x y : Fin 3 → ℝ) : Prop :=
  -(ang (x j) * ang (y i)) ≤ |ang (x j)| * (|ang (x j)| / 4) ∧
  -(ang (x j) * ang (x k) * ang (y k)) ≤ |ang (x j)| * |ang (x k)| * (|ang (x j)| / 4)

lemma abs_add_of_mul_nonneg {a b : ℝ} (h : 0 ≤ a * b) : |a + b| = |a| + |b| := by
  rw [abs_add_eq_add_abs_iff]
  rcases mul_nonneg_iff.1 h with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma abs_add_of_mul_nonpos {a b : ℝ} (h : a * b ≤ 0) : |a + b| = |(|a| - |b|)| := by
  rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonpos h2, sub_neg_eq_add]
  · rw [abs_of_nonpos h1, abs_of_nonneg h2, ← abs_neg]; congr 1; ring

lemma sn_compl (h : Rep i j k x) : sn (1 - |ang (x k)|) = √(1 - x k ^ 2) := by
  have := sn_one_sub_ang h.prj.toRep prj_j
  rwa [prj_k h.jk, prj_i h.ij h.ik] at this

/-- Points on the circle through the axes `i` and `j`. -/
lemma wild_third_i (hx : Wild i j k x) (hy : CircleRep j k i y) (hyi : |ang (y i)| ≤ 1 / 10 ^ 4) :
    err x (cell i j k x) y (cell j k i y) ≤
      (1 - |ang (x k)|) * min |ang (x j) + ang (y i)| |ang (x j)| + |ang (x j)| / 1000 ∧
    (-(ang (x j) * ang (y i)) ≤ |ang (x j)| * (|ang (x j)| / 4) →
      err x (cell i j k x) y (cell j k i y) ≤
        (1 - |ang (x k)|) * min |ang (x j) + ang (y i)| |ang (x j)| + |ang (x j)| / 1000 -
          |ang (x j)| / 2) := by
  have hl := hx.pos_j; have hls := hx.small; have hq := hx.halfK
  have hq0 := abs_nonneg (ang (x k))
  have h1 := cross_le' hx.toRep (isCell hy.toRep).symm hy.halfK
  rw [hy.zero, ang_zero, abs_zero, mul_zero, add_zero] at h1
  have hyn := hy.norm
  rw [hy.zero] at hyn
  have hy1 : y j ≤ 1 := hy.le_one
  have c1 : 1 - y i ^ 2 ≤ y j := by nlinarith [hy.pos]
  obtain ⟨c2, c3⟩ := cos_defect hx.pos (by linarith [hx.norm] :
    x i ^ 2 + x k ^ 2 + x j ^ 2 = 1) hx.two_sq
  have hyi' := abs_le_ang' (hy.abs_le_one i)
  have hxj' := hx.coord
  have hxs := hx.sq_le
  have hr0 := Real.sqrt_nonneg (1 - x k ^ 2)
  have hr1 : √(1 - x k ^ 2) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [sq_nonneg (x k)]⟩
  have hy2 : y i ^ 2 ≤ 1 / 10 ^ 7 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |y i| ≤ 2 / 10 ^ 4) 2).trans
      (by norm_num)
  obtain ⟨m1, m2⟩ := small_coord (by linarith : |ang (x j)| ≤ 1 / 100000) (hx.abs_le_one j)
  have hUa : |√(1 - x k ^ 2) * y i| ≤ |y i| := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_left (abs_nonneg _) hr1
  have hD : |dot x y - √(1 - x k ^ 2) * y i - x j| ≤ |ang (x j)| / 100000 := by
    have e : dot x y - √(1 - x k ^ 2) * y i - x j =
        -(x j * (1 - y j)) + -((√(1 - x k ^ 2) - x i) * y i) := by
      rw [dot_eq hx.ij hx.ik hx.jk, hy.zero]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - y j),
      abs_of_nonneg (by linarith : 0 ≤ √(1 - x k ^ 2) - x i)]
    have t1 := mul_le_mul hxj' (by linarith : 1 - y j ≤ 1 / 10 ^ 7) (by linarith) (by positivity)
    have t2 := mul_le_mul (by linarith : √(1 - x k ^ 2) - x i ≤ 2 * (|ang (x j)| / 10 ^ 7))
      (hy.abs_le_one i) (abs_nonneg _) (by positivity)
    linarith
  obtain ⟨g1, g2, g3⟩ := ang_shift hl (by linarith) (by linarith) m1 m2 hD
  have hU : (1 - |ang (x k)|) * |ang (y i)| ≤ ang |√(1 - x k ^ 2) * y i| := by
    have := mul_le_ang (p := 1 - |ang (x k)|) (q := |ang (y i)|) (by linarith) (by linarith)
      (abs_nonneg _) (by linarith)
    rw [sn_compl hx.toRep, sn_abs_ang (hy.abs_le_one i)] at this
    rwa [abs_mul, abs_of_nonneg hr0]
  have hang := ang_nonneg (abs_nonneg (dot x y))
  have hql : |ang (x k)| * |ang (x j)| ≤ 1 / 2 * |ang (x j)| :=
    mul_le_mul_of_nonneg_right hq hl.le
  have hql0 : 0 ≤ |ang (x k)| * |ang (x j)| := by positivity
  have hw := abs_nonneg (ang (y i))
  unfold err
  rcases le_total 0 (ang (x j) * ang (y i)) with hs | hs
  · have hs' := mul_nonneg_of_ang (hx.abs_le_one j) (hy.abs_le_one i) hs
    have g4 := g2 (by
      have := mul_nonneg hr0 hs'
      linarith)
    rw [abs_add_of_mul_nonneg hs] at h1 ⊢
    rw [min_eq_right (by linarith)]
    exact ⟨by linarith, fun _ => by linarith⟩
  · rw [abs_add_of_mul_nonpos hs] at h1 ⊢
    constructor
    · rcases min_cases |(|ang (x j)| - |ang (y i)|)| |ang (x j)| with ⟨h, -⟩ | ⟨h, h'⟩ <;> rw [h]
      · linarith
      · have h2 : |ang (x j)| < |ang (y i)| := by
          by_contra! hcon
          rw [abs_of_nonneg (show 0 ≤ |ang (x j)| - |ang (y i)| by linarith)] at h'; linarith
        rw [abs_of_nonpos (show |ang (x j)| - |ang (y i)| ≤ 0 by linarith)] at h1
        linarith
    · intro hg
      have h2 : |ang (y i)| ≤ |ang (x j)| / 4 := by
        have h3 : -(ang (x j) * ang (y i)) = |ang (x j)| * |ang (y i)| := by
          rw [← abs_mul, abs_of_nonpos hs]
        rw [h3] at hg
        exact le_of_mul_le_mul_left hg hl
      have h4 := g3 _ ((mul_le_mul_of_nonneg_left hUa two_div_pi_pos.le).trans
        (small_coord (by linarith : |ang (y i)| ≤ 1 / 100000) (hy.abs_le_one i)).1)
      rw [min_eq_left (by
        rw [abs_of_nonneg (show 0 ≤ |ang (x j)| - |ang (y i)| by linarith)]; linarith)]
      linarith

/-- Points on the circle through the axes `j` and `k`. -/
lemma wild_third_k (hx : Wild i j k x) (hy : CircleRep j i k y) (hyk : |ang (y k)| ≤ 1 / 10 ^ 4) :
    err x (cell i j k x) y (cell j i k y) ≤
      (1 - |ang (x k)|) * |ang (x j)| + min (|ang (x k)| * |ang (y k)|) |ang (x j)| +
        |ang (x j)| / 1000 ∧
    (-(ang (x j) * ang (x k) * ang (y k)) ≤ |ang (x j)| * |ang (x k)| * (|ang (x j)| / 4) →
      err x (cell i j k x) y (cell j i k y) ≤
        (1 - |ang (x k)|) * |ang (x j)| + min (|ang (x k)| * |ang (y k)|) |ang (x j)| +
          |ang (x j)| / 1000 - |ang (x j)| / 2) := by
  have hl := hx.pos_j; have hls := hx.small; have hq := hx.halfK
  have hq0 := abs_nonneg (ang (x k))
  have h1 := cross_le' hx.toRep (isCell hy.toRep) hy.halfJ
  rw [hy.zero, ang_zero, add_zero] at h1
  have hyn := hy.norm
  rw [hy.zero] at hyn
  have hy1 : y j ≤ 1 := hy.le_one
  have c1 : 1 - y k ^ 2 ≤ y j := by nlinarith [hy.pos]
  have hyk' := abs_le_ang' (hy.abs_le_one k)
  have hxj' := hx.coord
  have hxk1 := hx.abs_le_one k
  have hy2 : y k ^ 2 ≤ 1 / 10 ^ 7 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |y k| ≤ 2 / 10 ^ 4) 2).trans
      (by norm_num)
  obtain ⟨m1, m2⟩ := small_coord (by linarith : |ang (x j)| ≤ 1 / 100000) (hx.abs_le_one j)
  have hUa : |x k * y k| ≤ |y k| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hxk1
  have hD : |dot x y - x k * y k - x j| ≤ |ang (x j)| / 100000 := by
    have e : dot x y - x k * y k - x j = -(x j * (1 - y j)) := by
      rw [dot_eq hx.ij hx.ik hx.jk, hy.zero]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - y j)]
    have t1 := mul_le_mul hxj' (by linarith : 1 - y j ≤ 1 / 10 ^ 7) (by linarith) (by positivity)
    linarith
  obtain ⟨g1, g2, g3⟩ := ang_shift hl (by linarith) (by linarith) m1 m2 hD
  have hU : |ang (x k)| * |ang (y k)| ≤ ang |x k * y k| := by
    have := mul_le_ang (p := |ang (x k)|) (q := |ang (y k)|) hq0 (by linarith)
      (abs_nonneg _) (by linarith)
    rwa [sn_abs_ang hxk1, sn_abs_ang (hy.abs_le_one k), ← abs_mul (x k)] at this
  have hang := ang_nonneg (abs_nonneg (dot x y))
  have hql : |ang (x k)| * |ang (x j)| ≤ 1 / 2 * |ang (x j)| :=
    mul_le_mul_of_nonneg_right hq hl.le
  have hw := abs_nonneg (ang (y k))
  have hqw : 0 ≤ |ang (x k)| * |ang (y k)| := by positivity
  have hql0 : 0 ≤ |ang (x k)| * |ang (x j)| := by positivity
  have hmin : 0 ≤ min (|ang (x k)| * |ang (y k)|) |ang (x j)| := le_min hqw hl.le
  unfold err
  constructor
  · rcases min_cases (|ang (x k)| * |ang (y k)|) |ang (x j)| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith
  intro hg
  rcases le_total 0 (ang (x j) * ang (x k) * ang (y k)) with hs | hs
  · obtain ⟨c, hc, ec⟩ := ang_pos_mul (hx.abs_le_one j)
    obtain ⟨c', hc', ec'⟩ := ang_pos_mul hxk1
    obtain ⟨d, hd, ed⟩ := ang_pos_mul (hy.abs_le_one k)
    have g4 := g2 (by
      rw [ec, ec', ed, show c * x j * (c' * x k) * (d * y k) =
        c * c' * d * (x j * (x k * y k)) by ring] at hs
      exact nonneg_of_mul_nonneg_right hs (by positivity))
    linarith
  · have hq1 : 0 < |ang (x k)| := by have := hx.tiny; linarith
    have h2 : |ang (y k)| ≤ |ang (x j)| / 4 := by
      have h3 : -(ang (x j) * ang (x k) * ang (y k)) =
          |ang (x j)| * |ang (x k)| * |ang (y k)| := by
        rw [← abs_mul, ← abs_mul, abs_of_nonpos hs]
      rw [h3] at hg
      exact le_of_mul_le_mul_left hg (by positivity)
    have h4 := g3 _ ((mul_le_mul_of_nonneg_left hUa two_div_pi_pos.le).trans
      (small_coord (by linarith : |ang (y k)| ≤ 1 / 100000) (hy.abs_le_one k)).1)
    have h5 := mul_le_mul_of_nonneg_right hq hw
    rw [min_eq_left (by linarith)]
    linarith

open Classical in
/-- **Cluster of the third axis.** -/
theorem wild_third {j' k' : Fin 3} (hx : Wild i j k x) (hy : Rep j j' k' y)
    (hy1 : |ang (y k')| ≤ 1 / 10 ^ 4) :
    err x (cell i j k x) y (cell j j' k' y) ≤
      (1 - |ang (x k)|) * min |ang (x j) + ang (y i)| |ang (x j)| +
        min (|ang (x k)| * |ang (y k)|) |ang (x j)| + |ang (x j)| / 1000 + 5 * |ang (y j')| -
        if Good i j k x y then |ang (x j)| / 2 else 0 := by
  have hl := hx.pos_j; have hq := hx.halfK
  have hq0 := abs_nonneg (ang (x k))
  have h1 := err_prj_le hx.unit hy (cell i j k x)
  have hc : (j' = k ∧ k' = i) ∨ (j' = i ∧ k' = k) := by
    have a := hx.ij; have b := hx.ik; have c := hx.jk
    have a' := hy.ij; have b' := hy.ik; have c' := hy.jk
    rcases cell_cases a b c j' with h1 | h1 | h1 <;>
      rcases cell_cases a b c k' with h2 | h2 | h2 <;> simp_all
  have h0 := abs_nonneg (ang (y j'))
  have h0' := abs_nonneg (ang (y k'))
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a1, a2⟩ := wild_third_i hx hy.prj (by rwa [prj_k hx.ik.symm])
    rw [prj_k hx.ik.symm] at a1 a2
    have h2 : 0 ≤ min (|ang (x j')| * |ang (y j')|) |ang (x j)| := le_min (by positivity) hl.le
    split_ifs with hg
    · have := a2 hg.1; linarith
    · linarith
  · obtain ⟨a1, a2⟩ := wild_third_k hx hy.prj (by rwa [prj_k hx.ik])
    rw [prj_k hx.ik] at a1 a2
    have h2 : |ang (x j)| ≤ min |ang (x j) + ang (y j')| |ang (x j)| + |ang (y j')| := by
      have := abs_sub_abs_le_abs_sub (ang (x j)) (-ang (y j'))
      rw [abs_neg, sub_neg_eq_add] at this
      rcases min_cases |ang (x j) + ang (y j')| |ang (x j)| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
        linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - |ang (x k')|)
    have h4 : 0 ≤ |ang (x k')| * |ang (y j')| := by positivity
    split_ifs with hg
    · have := a2 hg.2; linarith
    · linarith

end

end FejesToth.Discrete
