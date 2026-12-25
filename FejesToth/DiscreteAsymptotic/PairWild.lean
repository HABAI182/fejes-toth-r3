module

public import FejesToth.DiscreteAsymptotic.PairAux

/-!
# A point far out on a circle against points near its own axis or its leaning axis

The point `x` is near axis `i`, leans to axis `k`, and its smallest coordinate `l` is tiny compared
to its main coordinate `q`.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- `x` leans to axis `k` with a tiny coordinate at axis `j`. -/
structure Wild (i j k : Fin 3) (x : Fin 3 → ℝ) : Prop extends Rep i j k x where
  pos_j : 0 < |ang (x j)|
  tiny : |ang (x j)| ≤ |ang (x k)| / 10 ^ 8

section

variable {i j k : Fin 3} {x y : Fin 3 → ℝ}

lemma Wild.small (h : Wild i j k x) : |ang (x j)| ≤ 1 / 10 ^ 8 := by
  have := h.tiny; have := h.halfK; linarith

lemma Wild.coord (h : Wild i j k x) : |x j| ≤ 1.58 * |ang (x j)| := abs_le_ang' (h.abs_le_one j)

lemma Wild.sq_le (h : Wild i j k x) : x j ^ 2 ≤ |ang (x j)| / 10 ^ 7 := by
  have h1 := h.coord; have h2 := h.small
  rw [← sq_abs]
  nlinarith [abs_nonneg (x j), abs_nonneg (ang (x j))]

lemma Wild.flat (h : Wild i j k x) : Flat i j k x :=
  ⟨h.ij, h.ik, h.jk, h.norm, h.pos, by linarith [h.coord, h.small], h.two_sq⟩

lemma Wild.lon_sub (h : Wild i j k x) : |lon j k x - ang (x k)| ≤ |ang (x j)| / 10 ^ 6 := by
  have h1 := h.flat.lon_sub
  have h2 := h.sq_le
  have h3 : |x k| ≤ 1 := h.abs_le_one k
  have h4 := mul_le_mul h3 h2 (sq_nonneg _) zero_le_one
  linarith [abs_nonneg (ang (x j))]

/-- Distance to a point of the same cluster which is close to `x` in the main coordinate scale. -/
lemma wild_dist (hx : Wild i j k x) (hy : Flat i j k y) {u : ℝ} (hlon : lon j k y = u)
    (hu : |u| ≤ |ang (x k)| / 4) (hj : |ang (x j) - ang (y j)| ≤ 101 * |ang (x j)|) :
    1 - ang |dot x y| ≤ |ang (x k) - u| + |ang (x j)| / 2000 := by
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have h1 := hx.lon_sub
  have h2 : |lon j k x - lon j k y| ≤ |ang (x k) - u| + |ang (x j)| / 10 ^ 6 := by
    have := abs_sub_close h1 (show |lon j k y - u| ≤ 0 by rw [hlon, sub_self, abs_zero])
    linarith
  have h3 : |ang (x k) - u| ≤ |lon j k x - lon j k y| + |ang (x j)| / 10 ^ 6 := by
    have := abs_sub_close ((abs_sub_comm _ _).trans_le h1)
      (show |u - lon j k y| ≤ 0 by rw [hlon, sub_self, abs_zero])
    linarith
  have h4 := abs_sub_abs_le_abs_sub (ang (x k)) u
  have h5 := abs_sub (ang (x k)) u
  have h6 := one_sub_ang_le hx.flat hy (θ := 2 / 10 ^ 6) (by norm_num) (by linarith) (by linarith)
  linarith

/-- Points of the same circle cluster, orthogonal lean. -/
lemma wild_same_w (hx : Wild i j k x) (hy : CircleRep i k j y) :
    err x (cell i j k x) y (cell i k j y) ≤
      -(1 - |ang (x k)|) * min |ang (x j) - ang (y j)| |ang (x j)| + |ang (x j)| / 1000 -
        1 / 10 ^ 6 * min |ang (x k)| |ang (y j)| := by
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have hw := abs_nonneg (ang (y j))
  rcases le_total |ang (y j)| (100 * |ang (x j)|) with h | h
  · have h1 : |ang (x j) - ang (y j)| ≤ 101 * |ang (x j)| := by
      have := abs_sub (ang (x j)) (ang (y j)); linarith
    have hyf : Flat i j k y := ⟨hx.ij, hx.ik, hx.jk, by linarith [hy.norm], hy.pos, by
      have := abs_le_ang' (hy.abs_le_one j); linarith [hx.small], by rw [hy.zero]; norm_num⟩
    have h2 := wild_dist hx hyf (u := 0) (by rw [lon, hy.zero, zero_div, ang_zero])
      (by rw [abs_zero]; positivity) h1
    rw [sub_zero] at h2
    have h3 := same_le hx.toRep (isCell hy.toRep).symm hy.halfK
      (by rw [hy.zero, ang_zero, abs_zero]; positivity)
    rw [hy.zero, ang_zero, sub_zero, abs_zero, zero_mul, add_zero, sub_zero] at h3
    have h4 := min_le_left |ang (x j) - ang (y j)| |ang (x j)|
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - |ang (x k)|)
    have h6 := min_le_right |ang (x k)| |ang (y j)|
    unfold err
    linarith
  · have h1 := circle_same_strict hx.toRep.prj hy
    rw [prj_k hx.jk] at h1
    have h2 := err_prj_le hy.toRep.unit hx.toRep (cell i k j y)
    rw [err_comm, err_comm y] at h2
    have h3 : 100 * |ang (x j)| ≤ min |ang (x k)| |ang (y j)| := le_min (by linarith) h
    have h4 := min_le_right |ang (x j) - ang (y j)| |ang (x j)|
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - |ang (x k)|)
    have h6 : 0 ≤ |ang (x k)| * |ang (x j)| := by positivity
    unfold err at *
    linarith

/-- Points of the same cluster, same lean. -/
lemma wild_same_u (hx : Wild i j k x) (hy : CircleRep i j k y)
    (hyk : |ang (y k)| ≤ |ang (x k)| / 10 ^ 4) :
    err x (cell i j k x) y (cell i j k y) ≤
      -(1 - |ang (x k)|) * |ang (x j)| + |ang (x j)| / 1000 := by
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have hyf : Flat i j k y := ⟨hx.ij, hx.ik, hx.jk, hy.norm, hy.pos, by
    rw [hy.zero, abs_zero]; norm_num, hy.two_sq⟩
  have h2 := wild_dist hx hyf (u := ang (y k)) (by rw [lon, hy.zero]; norm_num)
    (by linarith) (by rw [hy.zero, ang_zero, sub_zero]; linarith)
  have h3 := same_le hx.toRep (isCell hy.toRep) hy.halfJ (by linarith)
  rw [hy.zero, ang_zero, sub_zero, abs_zero, mul_zero, add_zero] at h3
  have h4 := mul_le_mul_of_nonneg_right (hyk.trans (by linarith :
    |ang (x k)| / 10 ^ 4 ≤ 1 / 10 ^ 4)) hl.le
  unfold err
  linarith

/-- **Same cluster.** -/
theorem wild_same {j' k' : Fin 3} (hx : Wild i j k x) (hy : Rep i j' k' y)
    (hyk : |ang (y k)| ≤ |ang (x k)| / 10 ^ 4) :
    err x (cell i j k x) y (cell i j' k' y) ≤
      -(1 - |ang (x k)|) * min |ang (x j) - ang (y j)| |ang (x j)| + |ang (x j)| / 500 +
        5 * |ang (y j')| -
        1 / 10 ^ 6 * min |ang (x j) - ang (y j)| |ang (x k) - ang (y k)| := by
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have h1 := err_prj_le hx.unit hy (cell i j k x)
  have hc : (j' = j ∧ k' = k) ∨ (j' = k ∧ k' = j) := by
    have a := hx.ij; have b := hx.ik; have c := hx.jk
    have a' := hy.ij; have b' := hy.ik; have c' := hy.jk
    rcases cell_cases a b c j' with h1 | h1 | h1 <;>
      rcases cell_cases a b c k' with h2 | h2 | h2 <;> simp_all
  have hm := min_le_right |ang (x j) - ang (y j)| |ang (x j)|
  have t1 := min_le_left |ang (x j) - ang (y j)| |ang (x k) - ang (y k)|
  have t2 := min_le_right |ang (x j) - ang (y j)| |ang (x k) - ang (y k)|
  have t3 := abs_sub (ang (x j)) (ang (y j))
  have t4 := abs_sub (ang (x k)) (ang (y k))
  have h0 := abs_nonneg (ang (y j'))
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 := wild_same_u hx hy.prj (by rwa [prj_k hx.jk])
    have h5 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1 - |ang (x k')|)
    linarith
  · have h2 := wild_same_w hx hy.prj
    rw [prj_k hx.jk.symm] at h2
    have h5 : min |ang (x k') - ang (y k')| |ang (x j') - ang (y j')| ≤
        min |ang (x j')| |ang (y k')| + |ang (x k')| + |ang (y j')| := by
      rcases min_cases |ang (x j')| |ang (y k')| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    linarith

/-- Cluster of the leaning axis, points on the circle of `x`. -/
lemma wild_lean_i (hx : Wild i j k x) (hy : CircleRep k j i y) (hyi : |ang (y i)| ≤ 1 / 1000) :
    err x (cell i j k x) y (cell k j i y) ≤ |ang (x j)| / 1000 := by
  have hij := hx.ij; have hik := hx.ik; have hjk := hx.jk
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have h1 := cross_le hik hij hjk.symm (isCell hx.toRep).symm (isCell hy.toRep).symm hx.halfK
    hy.halfK
  rw [hy.zero, ang_zero, abs_zero, mul_zero, add_zero] at h1
  have hyn := hy.norm
  rw [hy.zero] at hyn
  obtain ⟨c1, c2⟩ := cos_defect hx.pos (by linarith [hx.norm] :
    x i ^ 2 + x k ^ 2 + x j ^ 2 = 1) hx.two_sq
  have c3 : y k = √(1 - y i ^ 2) := by
    rw [show 1 - y i ^ 2 = y k ^ 2 by linarith, Real.sqrt_sq hy.pos]
  have hS : |ang (x k) + ang (y i)| ≤ 1 := by
    have := abs_add_le (ang (x k)) (ang (y i)); linarith
  have e1 : sn (ang (x k) + ang (y i)) = x k * y k + √(1 - x k ^ 2) * y i := by
    rw [sn, mul_add, Real.sin_add, cos_ang, cos_ang, ← c3]
    have h2 : Real.sin (Real.pi / 2 * ang (x k)) = x k := sn_ang (hx.abs_le_one k)
    have h3 : Real.sin (Real.pi / 2 * ang (y i)) = y i := sn_ang (hy.abs_le_one i)
    rw [h2, h3]
  have e2 : dot x y = x k * y k + x i * y i := by
    rw [dot_eq hx.ij hx.ik hx.jk, hy.zero]; ring
  have hyi' := abs_le_ang' (hy.abs_le_one i)
  have hyk : |y k| ≤ 1 := hy.abs_le_one k
  have hxk := hx.flat.bdd.1
  have hr1 : √(1 - x k ^ 2) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [sq_nonneg (x k)]⟩
  have hxi : |x i| ≤ 1 := hx.abs_le_one i
  have b1 : |x k * y k| ≤ 0.708 := by
    rw [abs_mul]
    have := mul_le_mul hxk hyk (abs_nonneg _) (by norm_num); linarith
  have b2 : |dot x y| ≤ 3 / 4 := by
    rw [e2]; refine (abs_add_le _ _).trans ?_
    have : |x i * y i| ≤ 1 * |y i| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
    linarith
  have b3 : |sn (ang (x k) + ang (y i))| ≤ 3 / 4 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_
    have : |√(1 - x k ^ 2) * y i| ≤ 1 * |y i| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
    linarith
  have h2 := ang_lip_one b3 b2
  rw [← abs_ang (sn _), ang_sn hS] at h2
  have h3 : |sn (ang (x k) + ang (y i)) - dot x y| ≤ 2 * x j ^ 2 * 1 := by
    rw [e1, e2, show x k * y k + √(1 - x k ^ 2) * y i - (x k * y k + x i * y i) =
      (√(1 - x k ^ 2) - x i) * y i by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 c1)]
    exact mul_le_mul (by linarith) (hy.abs_le_one i) (abs_nonneg _) (by positivity)
  have h4 := hx.sq_le
  unfold err
  linarith

/-- Cluster of the leaning axis, points off the circle of `x`. -/
lemma wild_lean_j (hx : Wild i j k x) (hy : CircleRep k i j y) (hyj : |ang (y j)| ≤ 1 / 10 ^ 6) :
    err x (cell i j k x) y (cell k i j y) ≤
      -min (|ang (x k)| * |ang (y j)|) |ang (x j)| + |ang (x j)| / 1000 := by
  have hij := hx.ij; have hik := hx.ik; have hjk := hx.jk
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have h1 := cross_le' hy.toRep (isCell hx.toRep).symm hx.halfK
  rw [hy.zero, ang_zero, zero_add, psame_comm] at h1
  have hyn := hy.norm
  rw [hy.zero] at hyn
  have hy1 : y j ^ 2 ≤ 1 := by linarith [sq_nonneg (y k)]
  have c1 : 1 - y j ^ 2 ≤ y k := by
    have h2 := hy.pos
    have h3 : y k ≤ 1 := hy.le_one
    nlinarith
  have e2 : dot x y = x k * y k + x j * y j := by
    rw [dot_eq hx.ij hx.ik hx.jk, hy.zero]; ring
  have hyj' := abs_le_ang' (hy.abs_le_one j)
  have hxj' := hx.coord
  have hxk' := abs_le_ang' (hx.abs_le_one k)
  have hxk := hx.flat.bdd.1
  have hyk : |y k| ≤ 1 := hy.abs_le_one k
  have v0 := abs_nonneg (ang (y j))
  have b1 : |x k * y k| ≤ 0.708 := by
    rw [abs_mul]
    have := mul_le_mul hxk hyk (abs_nonneg _) (by norm_num); linarith
  have b4 : |x j * y j| ≤ 2.4964 * (|ang (x j)| * |ang (y j)|) := by
    rw [abs_mul]
    exact (mul_le_mul hxj' hyj' (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have b5 : |ang (x j)| * |ang (y j)| ≤ |ang (x j)| * (1 / 10 ^ 6) :=
    mul_le_mul_of_nonneg_left hyj hl.le
  have b2 : |dot x y| ≤ 3 / 4 := by
    rw [e2]; refine (abs_add_le _ _).trans ?_
    linarith [hx.small]
  have h2 := ang_lip_one (hxk.trans (by norm_num)) b2
  rw [← abs_ang (x k)] at h2
  have h3 : |x k - dot x y| ≤ 4 * |ang (x k)| * |ang (y j)| ^ 2 + |x j * y j| := by
    rw [e2, show x k - (x k * y k + x j * y j) = x k * (1 - y k) + -(x j * y j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith [hy.le_one] : 0 ≤ 1 - y k)]
    have h4 : y j ^ 2 ≤ 2.4964 * |ang (y j)| ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hyj' 2).trans_eq (by ring)
    have h5 := mul_le_mul hxk' (by linarith : 1 - y k ≤ 2.4964 * |ang (y j)| ^ 2)
      (by linarith [hy.le_one]) (by positivity)
    have h6 : 0 ≤ |ang (x k)| * |ang (y j)| ^ 2 := by positivity
    linarith
  have h4 : 4 * |ang (x k)| * |ang (y j)| ^ 2 ≤ 4 / 10 ^ 6 * (|ang (x k)| * |ang (y j)|) := by
    have := mul_le_mul_of_nonneg_left hyj (by positivity : 0 ≤ 4 * (|ang (x k)| * |ang (y j)|))
    linarith
  have h7 : psame (cell i j k x) (cell k i j y) - ang |dot x y| ≤
      -(1 - 4 / 10 ^ 6) * (|ang (x k)| * |ang (y j)|) + |ang (x j)| / 2000 := by linarith
  have h8 : 0 ≤ |ang (x k)| * |ang (y j)| := by positivity
  unfold err
  rcases min_cases (|ang (x k)| * |ang (y j)|) |ang (x j)| with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h] <;> linarith

/-- **Cluster of the leaning axis.** -/
theorem wild_lean {i' j' : Fin 3} (hx : Wild i j k x) (hy : Rep k i' j' y)
    (hy1 : |ang (y j')| ≤ 1 / 10 ^ 6) :
    err x (cell i j k x) y (cell k i' j' y) ≤
      -min (|ang (x k)| * |ang (y j)|) |ang (x j)| + |ang (x j)| / 1000 + 5 * |ang (y i')| := by
  have hl := hx.pos_j; have ht := hx.tiny; have hq := hx.halfK
  have h1 := err_prj_le hx.unit hy (cell i j k x)
  have hc : (i' = j ∧ j' = i) ∨ (i' = i ∧ j' = j) := by
    have a := hx.ij; have b := hx.ik; have c := hx.jk
    have a' := hy.ij; have b' := hy.ik; have c' := hy.jk
    rcases cell_cases a b c i' with h1 | h1 | h1 <;>
      rcases cell_cases a b c j' with h2 | h2 | h2 <;> simp_all
  have h0 := abs_nonneg (ang (y i'))
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 := wild_lean_i hx hy.prj (by rw [prj_k hx.ij.symm]; linarith)
    have h3 := min_le_left (|ang (x k)| * |ang (y i')|) |ang (x i')|
    have h4 := mul_le_mul_of_nonneg_right hq h0
    linarith
  · have h2 := wild_lean_j hx hy.prj (by rwa [prj_k hx.ij])
    rw [prj_k hx.ij] at h2
    linarith

end

end FejesToth.Discrete
