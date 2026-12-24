module

public import FejesToth.DiscreteAsymptotic.ThreeCircles

/-!
# Strict pair bounds and counting inequalities near an orthonormal frame

* `circle_same_strict`: two points of one cluster on different circles gain a definite amount;
* `table_product`, `table_linear`: in a two-by-two table of counts the number of pairs separated
  by both cuts is bounded below by the margins.
-/

@[expose] public section

namespace FejesToth.Discrete

/-- Strict form of `circle_same'`. -/
theorem circle_same_strict {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : CircleRep i j k x)
    (hy : CircleRep i k j y) :
    psame (cell i j k x) (cell i k j y) + min |ang (x k)| |ang (y j)| / 20 ≤ ang |dot x y| := by
  have h := same_le hx.toRep (isCell hy.toRep).symm hy.halfK
    (by rw [hy.zero, ang_zero, abs_zero]; positivity)
  rw [hx.zero, hy.zero, ang_zero, sub_zero, abs_zero, zero_sub, abs_neg, zero_mul, add_zero,
    sub_zero] at h
  have e : dot x y = x i * y i := by
    rw [dot_eq hx.ij hx.ik hx.jk, hx.zero, hy.zero, zero_mul, mul_zero, add_zero, add_zero]
  rw [e, abs_of_nonneg (mul_nonneg hx.pos hy.pos), ← sn_one_sub_ang hx.toRep hx.zero,
    ← sn_one_sub_ang hy.toRep hy.zero]
  rcases le_total |ang (y j)| |ang (x k)| with h1 | h1
  · have h3 := mul_add_le_ang (abs_nonneg _) hx.halfK (abs_nonneg _) h1
    rw [min_eq_right h1]; linarith
  · have h3 := mul_add_le_ang (abs_nonneg _) hy.halfK (abs_nonneg _) h1
    rw [min_eq_left h1, mul_comm (sn _)]; linarith

/-- Two cuts of a finite set: `a, b, c, d` are the counts of the four quadrants. -/
lemma table_product {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b) * (c + d) * ((a + c) * (b + d)) ≤ (a * d + b * c) * (a + b + c + d) ^ 2 := by
  set n := a + b + c + d with hn
  have hn0 : 0 ≤ n := by positivity
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have h1 : (a + b) * (a + c) ≤ a * n + b * c := by
    have e : a * n + b * c - (a + b) * (a + c) = a * d := by rw [hn]; ring
    linarith [mul_nonneg ha hd]
  have h2 : (c + d) * (b + d) ≤ d * n + b * c := by
    have e : d * n + b * c - (c + d) * (b + d) = a * d := by rw [hn]; ring
    linarith [mul_nonneg ha hd]
  have h3 : n * (a + d) + b * c ≤ n ^ 2 := by
    have e : n ^ 2 - (n * (a + d) + b * c) = b * n + c * (a + c + d) := by rw [hn]; ring
    have : 0 ≤ b * n + c * (a + c + d) := by positivity
    linarith
  calc (a + b) * (c + d) * ((a + c) * (b + d)) = (a + b) * (a + c) * ((c + d) * (b + d)) := by ring
    _ ≤ (a * n + b * c) * (d * n + b * c) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = a * d * n ^ 2 + b * c * (n * (a + d) + b * c) := by ring
    _ ≤ a * d * n ^ 2 + b * c * n ^ 2 := by linarith [mul_le_mul_of_nonneg_left h3 hbc]
    _ = (a * d + b * c) * n ^ 2 := by ring

/-- If neither cut leaves more than `3 / 5` of the points beyond it, the pairs separated by both
cuts are at least a fixed fraction of the points beyond both. -/
lemma table_linear {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a + b ≤ 3 / 5 * (a + b + c + d)) (h2 : a + c ≤ 3 / 5 * (a + b + c + d)) :
    1 / 25 * (a * (a + b + c + d)) ≤ a * d + b * c := by
  set n := a + b + c + d with hn
  have hn0 : 0 ≤ n := by positivity
  rcases le_total b (n / 5) with h | h
  · have hd' : 1 / 5 * n ≤ d := by linarith
    have h3 := mul_le_mul_of_nonneg_left hd' ha
    linarith [mul_nonneg hb hc, mul_nonneg ha hn0]
  rcases le_total c (n / 5) with h' | h'
  · have hd' : 1 / 5 * n ≤ d := by linarith
    have h3 := mul_le_mul_of_nonneg_left hd' ha
    linarith [mul_nonneg hb hc, mul_nonneg ha hn0]
  · have h3 : n / 5 * (n / 5) ≤ b * c := mul_le_mul h h' (by positivity) hb
    have h4 : a * n ≤ n * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith [mul_nonneg ha hd]

end FejesToth.Discrete
