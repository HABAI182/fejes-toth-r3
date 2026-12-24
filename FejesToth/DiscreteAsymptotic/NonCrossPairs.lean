module

public import FejesToth.DiscreteAsymptotic.Angles
public import FejesToth.DiscreteAsymptotic.Energy

/-!
# Pair estimates near an axis and its equator

Every unit vector `v ≠ ± e` is `lift e a h` with `a` on the equator and `h = arcsin ⟪e, v⟫`. The
lemmas below compare the angle of two such vectors with the angle of their equatorial directions.
-/

@[expose] public section

open Finset

namespace FejesToth.Discrete

/-- Heights and sines of heights. -/
lemma abs_sub_le_sin {a b d : ℝ} (hd : d ≤ 1 / 2) (ha : |a| ≤ d) (hb : |b| ≤ d) :
    |a - b| ≤ (1 + 2 * d) * |Real.sin a - Real.sin b| := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans ha
  wlog h : b < a generalizing a b
  · rcases (not_lt.1 h).eq_or_lt with h1 | h1
    · simp [h1]
    · have := this hb ha h1
      rwa [abs_sub_comm, abs_sub_comm (Real.sin a)]
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h
    Real.continuous_sin.continuousOn fun x _ => Real.hasDerivAt_sin x
  rw [eq_div_iff (by linarith)] at he
  have h1 := abs_le.1 ha; have h2 := abs_le.1 hb
  have h3 : c ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith [hc.1]) (by linarith [hc.2])
  have h4 := Real.one_sub_sq_div_two_le_cos (x := c)
  have h5 : 1 ≤ (1 + 2 * d) * Real.cos c := by
    have : (1 + 2 * d) * (1 - d ^ 2 / 2) ≤ (1 + 2 * d) * Real.cos c :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : 0 ≤ d * (2 - d / 2 - d ^ 2) := mul_nonneg hd0 (by nlinarith)
    linarith
  rw [abs_of_pos (by linarith), ← he, abs_of_nonneg]
  · have := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ a - b)
    linarith
  · exact mul_nonneg (by nlinarith) (by linarith)

/-- The arcsine is at most `1.6` times its argument. -/
lemma abs_arcsin_le {s : ℝ} (h : |s| ≤ 1) : |Real.arcsin s| ≤ 1.6 * |s| := by
  have key {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.arcsin t ≤ 1.6 * t := by
    have h2 := Real.mul_le_sin (Real.arcsin_nonneg.2 h0) (Real.arcsin_le_pi_div_two t)
    rw [Real.sin_arcsin (by linarith) h1] at h2
    have h3 := Real.pi_lt_d2
    have h4 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    have e : Real.pi * (2 / Real.pi * Real.arcsin t) = 2 * Real.arcsin t := by field_simp
    nlinarith
  rcases le_total 0 s with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arcsin_nonneg.2 h0)]
    exact key h0 (by rwa [abs_of_nonneg h0] at h)
  · rw [abs_of_nonpos h0, abs_of_nonpos (Real.arcsin_nonpos.2 h0), ← Real.arcsin_neg]
    exact key (by linarith) (by rwa [abs_of_nonpos h0] at h)

/-- Every unit vector other than `± e` is a raised equatorial point. -/
lemma exists_lift {e v : E3} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (h : |(inner ℝ e v : ℝ)| < 1) :
    ∃ a : E3, ‖a‖ = 1 ∧ (inner ℝ a e : ℝ) = 0 ∧ v = lift e a (Real.arcsin (inner ℝ e v)) := by
  set s : ℝ := inner ℝ e v with hs
  set p : E3 := v - s • e with hp
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hpe : (inner ℝ p e : ℝ) = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, hee, real_inner_comm, ← hs]; ring
  have h1 : ‖p‖ ^ 2 = 1 - s ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have : (inner ℝ p p : ℝ) = inner ℝ p v := by
      conv_lhs => rw [hp]
      rw [← hp, inner_sub_right, real_inner_smul_right, hpe]; ring
    rw [this, hp, inner_sub_left, real_inner_smul_left, hvv, ← hs]; ring
  have h2 : s ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero
  have h3 : ‖p‖ ≠ 0 := by intro h0; rw [h0] at h1; linarith [h1]
  have h4 : Real.cos (Real.arcsin s) = ‖p‖ := by
    rw [Real.cos_arcsin, ← h1, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨‖p‖⁻¹ • p, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3],
    by rw [real_inner_smul_left, hpe, mul_zero], ?_⟩
  rw [lift, h4, Real.sin_arcsin (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2.le, smul_smul,
    mul_inv_cancel₀ h3, one_smul, hp, sub_add_cancel]

lemma lift_neg (e a : E3) (s : ℝ) : lift e (-a) (-s) = -lift e a s := by
  simp [lift]; abel

section Pair

variable {e a b : E3} (he : ‖e‖ = 1) (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
  (ha : (inner ℝ a e : ℝ) = 0) (hb : (inner ℝ b e : ℝ) = 0)

include he ha1 hb1 ha hb

/-- Raising two points increases the angle by at most the sum of the heights. -/
lemma lift_pair_le {s t : ℝ} (h : |s| + |t| ≤ 2) :
    lineAngle (lift e a s) (lift e b t) ≤ lineAngle a b + (|s| + |t|) := by
  have hp := Real.pi_gt_three
  rcases le_total 0 (inner ℝ a b : ℝ) with h0 | h0
  · have h1 := abs_sub s t
    linarith [lineAngle_heights_le he ha1 hb1 ha hb h0 (s := s) (t := t) (by linarith)]
  · have h1 := abs_sub s (-t)
    rw [abs_neg] at h1
    have h2 := lineAngle_heights_le he ha1 (b := -b) (by rwa [norm_neg]) ha
      (by rw [inner_neg_left, hb, neg_zero]) (by rw [inner_neg_right]; linarith) (s := s) (t := -t)
      (by linarith)
    rw [lift_neg, lineAngle_neg_right, lineAngle_neg_right] at h2
    linarith

/-- If the lines are at angle at least `ω`, the increase is of smaller order. -/
lemma lift_pair_far {s t ω θ : ℝ} (hθ : 0 ≤ θ) (hω : ω ≤ lineAngle (lift e a s) (lift e b t))
    (h : 4 * (|s| + |t|) ≤ ω) (h1 : |s| + |t| ≤ θ * ω / 2) (h2 : ω ≤ 1) :
    lineAngle (lift e a s) (lift e b t) ≤ lineAngle a b + θ * (|s| + |t|) := by
  have hp := Real.pi_pos
  have hst : 0 ≤ |s| + |t| := by positivity
  have h3 := lift_pair_le he ha1 hb1 ha hb (s := s) (t := t) (by linarith)
  have hA0 := lineAngle_nonneg a b
  have hA1 := lineAngle_le a b
  have h4 : ω / 4 ≤ Real.sin (lineAngle a b) := by
    refine le_trans ?_ (Real.mul_le_sin hA0 hA1)
    have h5 : 3 / 4 * ω ≤ lineAngle a b := by linarith
    have h6 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hp]; linarith [Real.pi_lt_four]
    have h7 := mul_le_mul h6 h5 (by linarith) (by positivity)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hθ
  have key {b' : E3} {t' : ℝ} (hn : ‖b'‖ = 1) (hb' : (inner ℝ b' e : ℝ) = 0) (h0 : 0 ≤ (inner ℝ a b' : ℝ))
      (hbb : lineAngle a b' = lineAngle a b) (ht : |t'| = |t|) :
      lineAngle (lift e a s) (lift e b' t') ≤ lineAngle a b + θ * (|s| + |t|) := by
    have h6 := abs_sub s t'
    rw [ht] at h6
    have h7 := arccos_raise_le (s := s) (t := t') hA0 hθ (by linarith)
    have h8 : Real.cos (lineAngle a b) = inner ℝ a b' := by
      rw [← hbb, lineAngle, abs_of_nonneg h0, Real.cos_arccos (by linarith)]
      have := real_inner_le_norm a b'; rwa [ha1, hn, one_mul] at this
    rw [h8, ← inner_lift he ha hb'] at h7
    exact h7.trans (by linarith [mul_le_mul_of_nonneg_left h6 hθ])
  rcases le_total 0 (inner ℝ a b : ℝ) with h0 | h0
  · exact key hb1 hb h0 rfl rfl
  · have := key (b' := -b) (t' := -t) (by rwa [norm_neg])
      (by rw [inner_neg_left, hb, neg_zero])
      (by rw [inner_neg_right]; linarith) (by simp) (abs_neg _)
    rwa [lift_neg, lineAngle_neg_right] at this

end Pair

/-- For lines with nonnegative inner product the chord is at most the angle. -/
lemma norm_le_lineAngle {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 ≤ (inner ℝ x y : ℝ)) :
    ‖x - y‖ ≤ lineAngle x y := by
  have h2 : (inner ℝ x y : ℝ) ≤ 1 := by
    have := real_inner_le_norm x y; rwa [hx, hy, one_mul] at this
  have h3 : Real.cos (lineAngle x y) = inner ℝ x y := by
    rw [lineAngle, abs_of_nonneg h, Real.cos_arccos (by linarith) h2]
  have h4 : ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by
    rw [norm_sub_sq_real, hx, hy]; ring
  refine le_of_sq_le_sq ?_ (lineAngle_nonneg x y)
  rw [h4, ← h3]
  linarith [Real.one_sub_sq_div_two_le_cos (x := lineAngle x y)]

/-- An almost orthogonal pair. -/
lemma lineAngle_le_sub {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lineAngle x y ≤ Real.pi / 2 - |(inner ℝ x y : ℝ)| := by
  have h1 : |(inner ℝ x y : ℝ)| ≤ 1 := by
    have := abs_real_inner_le_norm x y; rwa [hx, hy, one_mul] at this
  have h2 := Real.sin_le (Real.arcsin_nonneg.2 (abs_nonneg (inner ℝ x y : ℝ)))
  rw [Real.sin_arcsin (by linarith [abs_nonneg (inner ℝ x y : ℝ)]) h1] at h2
  rw [lineAngle, Real.arccos]; linarith

/-- `cluster_energy` for finite sets. -/
lemma cluster_energy_finset {ι : Type*} (s t : Finset ι) (a c : ι → ℝ) :
    (#t : ℝ) ^ 2 * ∑ p ∈ s, ∑ q ∈ s, |a p - a q| + (#s : ℝ) ^ 2 * ∑ p ∈ t, ∑ q ∈ t, |c p - c q| ≤
      2 * ((#s : ℝ) * #t) * ∑ p ∈ s, ∑ q ∈ t, |a p - c q| := by
  have h := cluster_energy (α := s) (β := t) (fun p => a p) fun q => c q
  simp only [Fintype.card_coe] at h
  have e1 (f : ι → ι → ℝ) (u v : Finset ι) :
      ∑ p : u, ∑ q : v, f p q = ∑ p ∈ u, ∑ q ∈ v, f p q := by
    rw [← Finset.sum_coe_sort u]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_coe_sort v (f p)
  rwa [e1 (fun p q => |a p - a q|), e1 (fun p q => |c p - c q|), e1 (fun p q => |a p - c q|)] at h

/-- The energy inequality for one cell. -/
lemma cell_energy {ι : Type*} (s t : Finset ι) (a c : ι → ℝ) {k : ℝ}
    (h : (1 + k) * #t ≤ #s) :
    #t * ∑ p ∈ s, ∑ q ∈ s, |a p - a q| + (1 + k) * #s * ∑ p ∈ t, ∑ q ∈ t, |c p - c q| ≤
      2 * #s * ∑ p ∈ s, ∑ q ∈ t, |a p - c q| := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  have ht0 : (0 : ℝ) < #t := by exact_mod_cast ht.card_pos
  have h1 := cluster_energy_finset s t a c
  have hQ : 0 ≤ ∑ p ∈ t, ∑ q ∈ t, |c p - c q| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set P := ∑ p ∈ s, ∑ q ∈ s, |a p - a q|
  set Q := ∑ p ∈ t, ∑ q ∈ t, |c p - c q|
  set T := ∑ p ∈ s, ∑ q ∈ t, |a p - c q|
  have h2 : (1 + k) * #t * #s * Q ≤ #s * #s * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hQ
  refine le_of_mul_le_mul_left ?_ ht0
  linarith

end FejesToth.Discrete
