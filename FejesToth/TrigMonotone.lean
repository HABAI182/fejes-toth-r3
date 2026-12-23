module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Monotone quotients and Taylor remainders

* `sin x / x` decreases on `(0, π]`, `tan x / x` increases on `(0, π / 2)`, `arcsin y / y` increases
  on `(0, 1]` and `arctan y / y` decreases on `(0, ∞)`.
* `sinP n`, `cosP n` are the Taylor polynomials at `0`, with remainder bounds for all real `x`.
* `taylor_one`, `taylor_two` bound the remainder of the expansion of order one and two at any point
  of an interval; they are specialised to `sin`, `cos`, `arcsin`, `arctan`, `√`.
-/

@[expose] public section

open Finset Set

namespace FejesToth

/-! ### Monotone quotients -/

theorem sin_div_strictAntiOn : StrictAntiOn (fun x : ℝ => Real.sin x / x) (Ioc 0 Real.pi) := by
  intro x hx y hy hxy
  have h := StrictConcaveOn.slope_anti_adjacent strictConcaveOn_sin_Icc (x := 0) (y := x) (z := y)
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨hy.1.le, hy.2⟩ hx.1 hxy
  simp only [Real.sin_zero, sub_zero] at h
  have hx0 := hx.1
  have hy0 := hy.1
  have hd : 0 < y - x := sub_pos.2 hxy
  rw [div_lt_div_iff₀ hd hx0] at h
  change Real.sin y / y < Real.sin x / x
  rw [div_lt_div_iff₀ hy0 hx0]
  linarith

theorem tan_div_strictMonoOn :
    StrictMonoOn (fun x : ℝ => Real.tan x / x) (Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hu : 0 < y - x := sub_pos.2 hxy
  have cx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have cy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  have cu : 0 < Real.cos (y - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : Real.sin x < x := Real.sin_lt hx0
  have h2 : Real.cos y < Real.cos (y - x) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hu.le hy1.le (by linarith)
  have h3 : (y - x) * Real.cos (y - x) < Real.sin (y - x) := by
    have h := Real.lt_tan hu (by linarith)
    rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ cu] at h
  have h4 : (y - x) * (Real.sin x * Real.cos y) < x * Real.sin (y - x) := by
    calc (y - x) * (Real.sin x * Real.cos y) < (y - x) * (x * Real.cos y) := by gcongr
      _ < (y - x) * (x * Real.cos (y - x)) := by gcongr
      _ = x * ((y - x) * Real.cos (y - x)) := by ring
      _ < x * Real.sin (y - x) := by gcongr
  change Real.tan x / x < Real.tan y / y
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_div, div_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [Real.sin_sub] at h4
  nlinarith

theorem arcsin_div_strictMonoOn : StrictMonoOn (fun y : ℝ => Real.arcsin y / y) (Ioc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < Real.arcsin x := Real.arcsin_pos.2 hx.1
  have hlt : Real.arcsin x < Real.arcsin y :=
    Real.strictMonoOn_arcsin ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
  have hy1 := Real.arcsin_le_pi_div_two y
  have hp := Real.pi_pos
  have h := sin_div_strictAntiOn (a := Real.arcsin x) (b := Real.arcsin y)
    ⟨hx0, by linarith⟩ ⟨hx0.trans hlt, by linarith⟩ hlt
  simp only [Real.sin_arcsin (by linarith [hx.1] : -1 ≤ x) hx.2,
    Real.sin_arcsin (by linarith [hy.1] : -1 ≤ y) hy.2] at h
  rw [div_lt_div_iff₀ (hx0.trans hlt) hx0] at h
  change Real.arcsin x / x < Real.arcsin y / y
  rw [div_lt_div_iff₀ hx.1 hy.1]
  linarith

theorem arctan_div_strictAntiOn : StrictAntiOn (fun y : ℝ => Real.arctan y / y) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hx0 : 0 < Real.arctan x := Real.arctan_pos.2 hx
  have hlt : Real.arctan x < Real.arctan y := Real.arctan_strictMono hxy
  have h := tan_div_strictMonoOn (a := Real.arctan x) (b := Real.arctan y)
    ⟨hx0, Real.arctan_lt_pi_div_two x⟩ ⟨hx0.trans hlt, Real.arctan_lt_pi_div_two y⟩ hlt
  simp only [Real.tan_arctan] at h
  rw [div_lt_div_iff₀ hx0 (hx0.trans hlt)] at h
  change Real.arctan y / y < Real.arctan x / x
  rw [div_lt_div_iff₀ hy' hx']
  linarith

/-! ### A one-step integration lemma -/

/-- If `g 0 = 0` and `|g'| ≤ C t ^ n` on `[0, r]` then `|g r| ≤ C r ^ (n + 1) / (n + 1)`. -/
lemma abs_le_of_deriv_le {g g' : ℝ → ℝ} {C r : ℝ} {n : ℕ} (hr : 0 ≤ r) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Icc 0 r, HasDerivAt g (g' t) t) (hb : ∀ t ∈ Icc 0 r, |g' t| ≤ C * t ^ n) :
    |g r| ≤ C * r ^ (n + 1) / (n + 1) := by
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => C * t ^ (n + 1) / (n + 1)) (C * t ^ n) t := by
    intro t
    have h := ((hasDerivAt_pow (n + 1) t).const_mul C).div_const ((n : ℝ) + 1)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    convert h using 1
    push_cast
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g') (a := 0) (b := r)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [h0]) hB
    (fun t ht => hb t ⟨ht.1, ht.2.le⟩) ⟨hr, le_rfl⟩

/-! ### Taylor polynomials of `sin` and `cos` at the origin -/

/-- The Taylor polynomial of `sin` with `n` terms. -/
noncomputable def sinP (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial

/-- The Taylor polynomial of `cos` with `n` terms. -/
noncomputable def cosP (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i) / (2 * i).factorial

lemma sinP_neg (n : ℕ) (x : ℝ) : sinP n (-x) = -sinP n x := by
  rw [sinP, sinP, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Odd.neg_pow ⟨i, rfl⟩]; ring

lemma cosP_neg (n : ℕ) (x : ℝ) : cosP n (-x) = cosP n x := by
  refine sum_congr rfl fun i _ => ?_
  rw [(even_two_mul i).neg_pow x]

lemma hasDerivAt_sinP (n : ℕ) (x : ℝ) : HasDerivAt (sinP n) (cosP n x) x := by
  unfold sinP cosP
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := ((hasDerivAt_pow (2 * i + 1) x).const_mul ((-1 : ℝ) ^ i)).div_const
    ((2 * i + 1).factorial : ℝ)
  convert h using 1
  have h1 : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma hasDerivAt_cosP (n : ℕ) (x : ℝ) : HasDerivAt (cosP (n + 1)) (-sinP n x) x := by
  have e : cosP (n + 1) = fun x : ℝ =>
      (∑ i ∈ range n, (-1 : ℝ) ^ (i + 1) * x ^ (2 * i + 2) / (2 * i + 2).factorial) + 1 := by
    funext x
    rw [cosP, sum_range_succ']
    simp [mul_add]
  rw [e, sinP, ← sum_neg_distrib]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun i _ => ?_)
  have h := ((hasDerivAt_pow (2 * i + 2) x).const_mul ((-1 : ℝ) ^ (i + 1))).div_const
    ((2 * i + 2).factorial : ℝ)
  convert h using 1
  have h1 : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * i + 2).factorial : ℝ) = (2 * i + 2) * (2 * i + 1).factorial := by
    rw [Nat.factorial_succ (2 * i + 1)]; push_cast; ring
  rw [h2, Nat.add_sub_cancel (n := 2 * i + 1) (m := 1)]
  push_cast
  field_simp
  ring

private lemma sin_cos_bound_nonneg (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    |Real.cos x - cosP n x| ≤ x ^ (2 * n) / (2 * n).factorial ∧
      |Real.sin x - sinP n x| ≤ x ^ (2 * n + 1) / (2 * n + 1).factorial := by
  have step {g g' : ℝ → ℝ} {m : ℕ} (h0 : g 0 = 0) (hg : ∀ t, HasDerivAt g (g' t) t)
      (hb : ∀ t, 0 ≤ t → |g' t| ≤ t ^ m / m.factorial) (x : ℝ) (hx : 0 ≤ x) :
      |g x| ≤ x ^ (m + 1) / (m + 1).factorial := by
    have h := abs_le_of_deriv_le (g := g) (g' := g') (C := 1 / m.factorial) (n := m) hx h0
      (fun t _ => hg t) (fun t ht => (hb t ht.1).trans_eq (by ring))
    refine h.trans_eq ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  induction n with
  | zero =>
    have hc : ∀ x : ℝ, |Real.cos x - cosP 0 x| ≤ x ^ (2 * 0) / (2 * 0).factorial := by
      intro x; simpa [cosP] using Real.abs_cos_le_one x
    refine fun x hx => ⟨hc x, ?_⟩
    exact step (g := fun x => Real.sin x - sinP 0 x) (by simp [sinP])
      (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinP 0 t)) (fun t _ => hc t) x hx
  | succ n ih =>
    have hc : ∀ x : ℝ, 0 ≤ x →
        |Real.cos x - cosP (n + 1) x| ≤ x ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
      intro x hx
      refine step (g := fun x => Real.cos x - cosP (n + 1) x)
        (g' := fun x => -Real.sin x - -sinP n x) (m := 2 * n + 1) ?_
        (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_cosP n t)) (fun t ht => ?_) x hx
      · simp [cosP, sum_range_succ', mul_add]
      · rw [show -Real.sin t - -sinP n t = -(Real.sin t - sinP n t) by ring, abs_neg]
        exact (ih t ht).2
    refine fun x hx => ⟨hc x hx, ?_⟩
    exact step (g := fun x => Real.sin x - sinP (n + 1) x) (by simp [sinP])
      (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinP (n + 1) t)) hc x hx

/-- Taylor remainder of `cos` at the origin, for every real `x`. -/
theorem abs_cos_sub_cosP_le (n : ℕ) (x : ℝ) :
    |Real.cos x - cosP n x| ≤ |x| ^ (2 * n) / (2 * n).factorial := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact (sin_cos_bound_nonneg n x h).1
  · rw [abs_of_nonpos h, ← Real.cos_neg, ← cosP_neg]
    exact (sin_cos_bound_nonneg n (-x) (by linarith)).1

/-- Taylor remainder of `sin` at the origin, for every real `x`. -/
theorem abs_sin_sub_sinP_le (n : ℕ) (x : ℝ) :
    |Real.sin x - sinP n x| ≤ |x| ^ (2 * n + 1) / (2 * n + 1).factorial := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact (sin_cos_bound_nonneg n x h).2
  · rw [abs_of_nonpos h, show Real.sin x - sinP n x = -(Real.sin (-x) - sinP n (-x)) by
      rw [Real.sin_neg, sinP_neg]; ring, abs_neg]
    exact (sin_cos_bound_nonneg n (-x) (by linarith)).2

lemma sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · exact (Real.sin_gt_sub_cube h).le

/-! ### Taylor remainders at an arbitrary point -/

section Taylor

variable {f f' f'' f''' : ℝ → ℝ} {l u M : ℝ}

private lemma segment_mem {x₀ x t : ℝ} (h₀ : x₀ ∈ Icc l u) (h : x ∈ Icc l u)
    (ht : t ∈ Icc (0 : ℝ) 1) : x₀ + t * (x - x₀) ∈ Icc l u := by
  have := (convex_Icc l u).add_smul_sub_mem h₀ h ht
  simpa using this

private lemma hasDerivAt_segment {F F' : ℝ → ℝ} {x₀ x t : ℝ}
    (h : HasDerivAt F (F' (x₀ + t * (x - x₀))) (x₀ + t * (x - x₀))) :
    HasDerivAt (fun t => F (x₀ + t * (x - x₀))) (F' (x₀ + t * (x - x₀)) * (x - x₀)) t := by
  have h1 : HasDerivAt (fun t : ℝ => x₀ + t * (x - x₀)) (x - x₀) t := by
    simpa using ((hasDerivAt_id t).mul_const (x - x₀)).const_add x₀
  exact HasDerivAt.comp t h h1

/-- First-order Lipschitz bound on an interval. -/
theorem taylor_zero (hf : ∀ y ∈ Icc l u, HasDerivAt f (f' y) y)
    (hM : ∀ y ∈ Icc l u, |f' y| ≤ M) {x₀ x : ℝ} (h₀ : x₀ ∈ Icc l u) (h : x ∈ Icc l u) :
    |f x - f x₀| ≤ M * |x - x₀| := by
  have key := abs_le_of_deriv_le (g := fun t => f (x₀ + t * (x - x₀)) - f x₀)
    (g' := fun t => f' (x₀ + t * (x - x₀)) * (x - x₀)) (C := M * |x - x₀|) (n := 0) zero_le_one
    (by simp) (fun t ht => (hasDerivAt_segment (hf _ (segment_mem h₀ h ht))).sub_const _) ?_
  · simpa using key
  · intro t ht
    rw [abs_mul, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (hM _ (segment_mem h₀ h ht)) (abs_nonneg _)

/-- Remainder of the linear expansion at any point of an interval. -/
theorem taylor_one (hf : ∀ y ∈ Icc l u, HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc l u, HasDerivAt f' (f'' y) y) (hM : ∀ y ∈ Icc l u, |f'' y| ≤ M)
    {x₀ x : ℝ} (h₀ : x₀ ∈ Icc l u) (h : x ∈ Icc l u) :
    |f x - (f x₀ + f' x₀ * (x - x₀))| ≤ M * (x - x₀) ^ 2 / 2 := by
  have key := abs_le_of_deriv_le
    (g := fun t => f (x₀ + t * (x - x₀)) - f x₀ - t * (f' x₀ * (x - x₀)))
    (g' := fun t => f' (x₀ + t * (x - x₀)) * (x - x₀) - 1 * (f' x₀ * (x - x₀)))
    (C := M * (x - x₀) ^ 2) (n := 1) zero_le_one (by simp)
    (fun t ht => ((hasDerivAt_segment (hf _ (segment_mem h₀ h ht))).sub_const _).sub
      ((hasDerivAt_id t).mul_const _)) ?_
  · have e : f x - (f x₀ + f' x₀ * (x - x₀)) =
        f (x₀ + 1 * (x - x₀)) - f x₀ - 1 * (f' x₀ * (x - x₀)) := by
      rw [one_mul, one_mul, add_sub_cancel]; ring
    rw [e]
    refine key.trans_eq ?_
    norm_num
  · intro t ht
    have h1 := taylor_zero hf' hM h₀ (segment_mem h₀ h ht)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at h1
    rw [one_mul, ← sub_mul, abs_mul]
    calc _ ≤ M * (t * |x - x₀|) * |x - x₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = M * (x - x₀) ^ 2 * t ^ 1 := by rw [← sq_abs (x - x₀)]; ring

/-- Remainder of the quadratic expansion at any point of an interval. -/
theorem taylor_two (hf : ∀ y ∈ Icc l u, HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc l u, HasDerivAt f' (f'' y) y)
    (hf'' : ∀ y ∈ Icc l u, HasDerivAt f'' (f''' y) y) (hM : ∀ y ∈ Icc l u, |f''' y| ≤ M)
    {x₀ x : ℝ} (h₀ : x₀ ∈ Icc l u) (h : x ∈ Icc l u) :
    |f x - (f x₀ + f' x₀ * (x - x₀) + f'' x₀ / 2 * (x - x₀) ^ 2)| ≤ M * |x - x₀| ^ 3 / 6 := by
  have key := abs_le_of_deriv_le
    (g := fun t => f (x₀ + t * (x - x₀)) - f x₀ - t * (f' x₀ * (x - x₀)) -
      t ^ 2 * (f'' x₀ / 2 * (x - x₀) ^ 2))
    (g' := fun t => f' (x₀ + t * (x - x₀)) * (x - x₀) - 1 * (f' x₀ * (x - x₀)) -
      (2 : ℕ) * t ^ (2 - 1) * (f'' x₀ / 2 * (x - x₀) ^ 2))
    (C := M * |x - x₀| ^ 3 / 2) (n := 2) zero_le_one (by simp)
    (fun t ht => (((hasDerivAt_segment (hf _ (segment_mem h₀ h ht))).sub_const _).sub
      ((hasDerivAt_id t).mul_const _)).sub ((hasDerivAt_pow 2 t).mul_const _)) ?_
  · have e : f x - (f x₀ + f' x₀ * (x - x₀) + f'' x₀ / 2 * (x - x₀) ^ 2) =
        f (x₀ + 1 * (x - x₀)) - f x₀ - 1 * (f' x₀ * (x - x₀)) -
          1 ^ 2 * (f'' x₀ / 2 * (x - x₀) ^ 2) := by
      rw [one_mul, one_mul, add_sub_cancel]; ring
    rw [e]
    refine key.trans_eq ?_
    norm_num; ring
  · intro t ht
    have h1 := taylor_one hf' hf'' hM h₀ (segment_mem h₀ h ht)
    rw [add_sub_cancel_left] at h1
    have e : f' (x₀ + t * (x - x₀)) * (x - x₀) - 1 * (f' x₀ * (x - x₀)) -
        (2 : ℕ) * t ^ (2 - 1) * (f'' x₀ / 2 * (x - x₀) ^ 2) =
        (f' (x₀ + t * (x - x₀)) - (f' x₀ + f'' x₀ * (t * (x - x₀)))) * (x - x₀) := by
      norm_num; ring
    rw [e, abs_mul]
    calc _ ≤ M * (t * (x - x₀)) ^ 2 / 2 * |x - x₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = M * |x - x₀| ^ 3 / 2 * t ^ 2 := by rw [mul_pow, ← sq_abs (x - x₀)]; ring

end Taylor

/-! ### Specialisations -/

theorem sin_taylor_one (x₀ x : ℝ) :
    |Real.sin x - (Real.sin x₀ + Real.cos x₀ * (x - x₀))| ≤ (x - x₀) ^ 2 / 2 := by
  have h := taylor_one (l := min x₀ x) (u := max x₀ x) (M := 1)
    (fun y _ => Real.hasDerivAt_sin y) (fun y _ => Real.hasDerivAt_cos y)
    (fun y _ => by rw [abs_neg]; exact Real.abs_sin_le_one y)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simpa using h

theorem cos_taylor_one (x₀ x : ℝ) :
    |Real.cos x - (Real.cos x₀ - Real.sin x₀ * (x - x₀))| ≤ (x - x₀) ^ 2 / 2 := by
  have h := taylor_one (l := min x₀ x) (u := max x₀ x) (M := 1)
    (fun y _ => Real.hasDerivAt_cos y) (fun y _ => (Real.hasDerivAt_sin y).fun_neg)
    (fun y _ => by rw [abs_neg]; exact Real.abs_cos_le_one y)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simpa [sub_eq_add_neg] using h

theorem sin_taylor_two (x₀ x : ℝ) :
    |Real.sin x - (Real.sin x₀ + Real.cos x₀ * (x - x₀) - Real.sin x₀ / 2 * (x - x₀) ^ 2)| ≤
      |x - x₀| ^ 3 / 6 := by
  have h := taylor_two (l := min x₀ x) (u := max x₀ x) (M := 1)
    (fun y _ => Real.hasDerivAt_sin y) (fun y _ => Real.hasDerivAt_cos y)
    (fun y _ => (Real.hasDerivAt_sin y).fun_neg)
    (fun y _ => by rw [abs_neg]; exact Real.abs_cos_le_one y)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [one_mul] at h
  convert h using 3
  ring

theorem cos_taylor_two (x₀ x : ℝ) :
    |Real.cos x - (Real.cos x₀ - Real.sin x₀ * (x - x₀) - Real.cos x₀ / 2 * (x - x₀) ^ 2)| ≤
      |x - x₀| ^ 3 / 6 := by
  have h := taylor_two (l := min x₀ x) (u := max x₀ x) (M := 1) (f''' := fun y => Real.sin y)
    (fun y _ => Real.hasDerivAt_cos y) (fun y _ => (Real.hasDerivAt_sin y).fun_neg)
    (fun y _ => by simpa using (Real.hasDerivAt_cos y).fun_neg)
    (fun y _ => Real.abs_sin_le_one y)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [one_mul] at h
  convert h using 3
  ring

theorem arctan_taylor_one (x₀ x : ℝ) :
    |Real.arctan x - (Real.arctan x₀ + 1 / (1 + x₀ ^ 2) * (x - x₀))| ≤ (x - x₀) ^ 2 / 2 := by
  have h := taylor_one (l := min x₀ x) (u := max x₀ x) (M := 1)
    (f'' := fun y => -(2 * y) / (1 + y ^ 2) ^ 2)
    (fun y _ => Real.hasDerivAt_arctan y)
    (fun y _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add 1
      simpa only [one_div] using h1.fun_inv (by positivity))
    (fun y _ => by
      have hp : 0 < (1 + y ^ 2) ^ 2 := by positivity
      rw [abs_div, abs_of_pos hp, div_le_one hp, abs_neg, abs_le]
      constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1), sq_nonneg (y ^ 2)])
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simpa using h

/-- Linear expansion of `arcsin` on `[-X, X]`, `X < 1`; the constant `M` only has to satisfy the
polynomial condition `X ^ 2 ≤ M ^ 2 * (1 - X ^ 2) ^ 3`. -/
theorem arcsin_taylor_one {X M : ℝ} (hX1 : X < 1) (hM0 : 0 ≤ M)
    (hM : X ^ 2 ≤ M ^ 2 * (1 - X ^ 2) ^ 3) {x₀ x : ℝ} (h₀ : |x₀| ≤ X) (h : |x| ≤ X) :
    |Real.arcsin x - (Real.arcsin x₀ + 1 / √(1 - x₀ ^ 2) * (x - x₀))| ≤ M * (x - x₀) ^ 2 / 2 := by
  have pos {y : ℝ} (hy : y ∈ Icc (-X) X) : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  refine taylor_one (l := -X) (u := X) (M := M) (f := Real.arcsin)
    (f' := fun y => 1 / √(1 - y ^ 2)) (f'' := fun y => y / (√(1 - y ^ 2) * (1 - y ^ 2)))
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (abs_le.1 h₀) (abs_le.1 h)
  · exact Real.hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])
  · have hp := pos hy
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    have h2 := (h1.sqrt hp.ne').fun_inv (Real.sqrt_pos.2 hp).ne'
    simp only [one_div]
    convert h2 using 1
    have hs : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hq : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hp.le
    rw [hq]
    field_simp
  · have hp := pos hy
    have hs := Real.sqrt_pos.2 hp
    have hq : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hp.le
    have hy2 : y ^ 2 ≤ X ^ 2 := by nlinarith [hy.1, hy.2]
    rw [abs_div, abs_of_pos (mul_pos hs hp), div_le_iff₀ (mul_pos hs hp)]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : (1 - X ^ 2) ^ 3 ≤ (1 - y ^ 2) ^ 3 := by
      have : 0 < 1 - X ^ 2 := pos ⟨by linarith [hy.1, hy.2], le_rfl⟩
      gcongr
    calc y ^ 2 ≤ X ^ 2 := hy2
      _ ≤ M ^ 2 * (1 - X ^ 2) ^ 3 := hM
      _ ≤ M ^ 2 * (1 - y ^ 2) ^ 3 := by gcongr
      _ = (M * (√(1 - y ^ 2) * (1 - y ^ 2))) ^ 2 := by rw [mul_pow, mul_pow, hq]; ring

/-- Linear expansion of `√` on `[l, ∞)`; the constant only has to satisfy `1 ≤ 16 M ^ 2 l ^ 3`. -/
theorem sqrt_taylor_one {l M : ℝ} (hl : 0 < l) (hM0 : 0 ≤ M) (hM : 1 ≤ 16 * M ^ 2 * l ^ 3)
    {x₀ x : ℝ} (h₀ : l ≤ x₀) (h : l ≤ x) :
    |√x - (√x₀ + 1 / (2 * √x₀) * (x - x₀))| ≤ M * (x - x₀) ^ 2 / 2 := by
  have p0 : 0 < √l := Real.sqrt_pos.2 hl
  have h1 : √l ≤ √x₀ := Real.sqrt_le_sqrt h₀
  have h2 : √l ≤ √x := Real.sqrt_le_sqrt h
  have q0 : √l ^ 2 = l := Real.sq_sqrt hl.le
  have q1 : √x₀ ^ 2 = x₀ := Real.sq_sqrt (hl.le.trans h₀)
  have q2 : √x ^ 2 = x := Real.sq_sqrt (hl.le.trans h)
  generalize √x₀ = r at *
  generalize √x = s at *
  generalize √l = t at *
  subst q0 q1 q2
  have hr : 0 < r := p0.trans_le h1
  have e : s - (r + 1 / (2 * r) * (s ^ 2 - r ^ 2)) = -((s - r) ^ 2 / (2 * r)) := by
    field_simp; ring
  have hMt : 1 ≤ 4 * M * t ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (1 : ℝ) ^ 2 ≤ 16 * M ^ 2 * (t ^ 2) ^ 3 := by simpa using hM
      _ = (4 * M * t ^ 3) ^ 2 := by ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h3 : 4 * M * t ^ 3 ≤ M * r * (s + r) ^ 2 := by
    calc 4 * M * t ^ 3 = M * t * (t + t) ^ 2 := by ring
      _ ≤ M * r * (s + r) ^ 2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_left (hMt.trans h3) (sq_nonneg (s - r))
  nlinarith

end FejesToth
