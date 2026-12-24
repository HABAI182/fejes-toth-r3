module

public import FejesToth.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trigonometric inequalities behind the quarter-turn cuts

`ang t = (2 / π) arcsin t` measures an angle in units of a quarter turn. The key inequality is
`mul_le_ang`: `p * q ≤ ang (sin (π p / 2) * sin (π q / 2))` for `p, q ∈ [0, 1]`.
-/

@[expose] public section

open Real Set

namespace FejesToth.Discrete

/-- The arcsine in units of a quarter turn. -/
noncomputable def ang (t : ℝ) : ℝ := 2 / π * arcsin t

/-- The inverse of `ang` on `[-1, 1]`. -/
noncomputable def sn (p : ℝ) : ℝ := sin (π / 2 * p)

lemma two_div_pi_pos : 0 < 2 / π := by positivity

lemma ang_zero : ang 0 = 0 := by simp [ang]

lemma ang_one : ang 1 = 1 := by
  rw [ang, arcsin_one]; field_simp

lemma ang_neg (t : ℝ) : ang (-t) = -ang t := by simp [ang]

lemma ang_mono : Monotone ang := fun _ _ h =>
  mul_le_mul_of_nonneg_left (monotone_arcsin h) two_div_pi_pos.le

lemma ang_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ ang t := by
  rw [← ang_zero]; exact ang_mono h

lemma ang_le_one (t : ℝ) : ang t ≤ 1 := by
  have h := arcsin_le_pi_div_two t
  have : 2 / π * arcsin t ≤ 2 / π * (π / 2) := mul_le_mul_of_nonneg_left h two_div_pi_pos.le
  have e : 2 / π * (π / 2) = 1 := by field_simp
  rw [ang]; linarith

lemma abs_ang (t : ℝ) : |ang t| = ang |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (ang_nonneg h)]
  · rw [abs_of_nonpos h, ang_neg, abs_of_nonpos]
    have := ang_nonneg (neg_nonneg.2 h)
    rw [ang_neg] at this; linarith

lemma sn_ang {t : ℝ} (h : |t| ≤ 1) : sn (ang t) = t := by
  have e : π / 2 * ang t = arcsin t := by rw [ang]; field_simp
  rw [sn, e, sin_arcsin (abs_le.1 h).1 (abs_le.1 h).2]

lemma ang_sn {p : ℝ} (h : |p| ≤ 1) : ang (sn p) = p := by
  have hp := pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [ang, sn, arcsin_sin (by nlinarith) (by nlinarith)]
  field_simp

lemma sn_neg (p : ℝ) : sn (-p) = -sn p := by simp [sn]

lemma sn_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ sn p := by
  have hp := pi_pos
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

/-- `ang t ≥ (2 / π) t` for `t ≥ 0`. -/
lemma le_ang {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 2 / π * t ≤ ang t := by
  refine mul_le_mul_of_nonneg_left ?_ two_div_pi_pos.le
  have h := sin_le (arcsin_nonneg.2 h0)
  rwa [sin_arcsin (by linarith) h1] at h

/-- `ang t ≤ t` for `t ∈ [0, 1]`. -/
lemma ang_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ang t ≤ t := by
  have h := mul_le_sin (arcsin_nonneg.2 h0) (arcsin_le_pi_div_two t)
  rwa [sin_arcsin (by linarith) h1] at h

lemma sin_mul_sin_aux {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ π / 2) : 0 ≤ c * cos (c * a) * sin a - sin (c * a) * cos a := by
  let h : ℝ → ℝ := fun a => c * cos (c * a) * sin a - sin (c * a) * cos a
  have hd (x : ℝ) : HasDerivAt h ((1 - c ^ 2) * (sin (c * x) * sin x)) x := by
    have e1 : HasDerivAt (fun x => c * x) c x := by simpa using (hasDerivAt_id x).const_mul c
    have := (((e1.cos).const_mul c).mul (hasDerivAt_sin x)).sub ((e1.sin).mul (hasDerivAt_cos x))
    convert this using 1
    ring
  have hm : MonotoneOn h (Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h1 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_pos])
    have h2 : 0 ≤ sin (c * x) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hc0 hx.1.le)
      (by nlinarith [hx.1, hx.2, pi_pos])
    have h3 : 0 ≤ 1 - c ^ 2 := by nlinarith
    positivity
  have := hm (left_mem_Icc.2 (by positivity)) ⟨ha0, ha1⟩ ha0
  simpa [h] using this

/-- `sin (c a) ≤ sin a * sin (c π / 2)` for `c ∈ [0, 1]` and `a ∈ [0, π / 2]`. -/
lemma sin_mul_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    sin (c * a) ≤ sin a * sin (c * (π / 2)) := by
  rcases ha0.eq_or_lt with rfl | ha
  · simp
  let k : ℝ → ℝ := fun a => sin (c * a) / sin a
  have hpos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hd {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : HasDerivAt k
      ((c * cos (c * x) * sin x - sin (c * x) * cos x) / sin x ^ 2) x := by
    have e1 : HasDerivAt (fun x => c * x) c x := by simpa using (hasDerivAt_id x).const_mul c
    convert (e1.sin).div (hasDerivAt_sin x) (hpos h0 h1).ne' using 1
    ring
  have hm : MonotoneOn k (Icc a (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd (ha.trans_le hx.1) hx.2).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hd (ha.trans hx.1) hx.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [(hd (ha.trans hx.1) hx.2.le).deriv]
      exact div_nonneg (sin_mul_sin_aux hc0 hc1 (ha.trans hx.1).le hx.2.le) (sq_nonneg _)
  have := hm ⟨le_rfl, ha1⟩ ⟨ha1, le_rfl⟩ ha1
  simp only [k, sin_pi_div_two, div_one] at this
  rw [div_le_iff₀ (hpos ha ha1)] at this
  linarith

lemma sn_mul_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    sn (p * q) ≤ sn p * sn q := by
  have := sin_mul_le hq0 hq1 (a := π / 2 * p) (by positivity) (by nlinarith [pi_pos])
  have e1 : π / 2 * (p * q) = q * (π / 2 * p) := by ring
  have e2 : π / 2 * q = q * (π / 2) := by ring
  rw [sn, sn, sn, e1, e2]; exact this

lemma sn_le_one (p : ℝ) : sn p ≤ 1 := sin_le_one _

/-- The inequality that makes independent cuts work on different great circles. -/
lemma mul_le_ang {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    p * q ≤ ang (sn p * sn q) := by
  have h := ang_mono (sn_mul_le hp0 hp1 hq0 hq1)
  rwa [ang_sn] at h
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-- `cos` in the coordinate `1 - p`. -/
lemma sn_one_sub (p : ℝ) : sn (1 - p) = cos (π / 2 * p) := by
  rw [sn, ← cos_pi_div_two_sub]; congr 1; ring

lemma sn_sq_add (p : ℝ) : sn p ^ 2 + sn (1 - p) ^ 2 = 1 := by
  rw [sn_one_sub, sn]; exact sin_sq_add_cos_sq _

lemma factor_bound {α c : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 0.7875)
    (hc : c ≤ 1 - α ^ 2 / 2 + α ^ 4 * (5 / 96)) :
    (0.6370 * α + 1 / 20) * (2 * c) ≤ 0.89 := by
  have h2 : α ^ 2 ≤ 0.6202 := by nlinarith
  have h3 : α ^ 4 ≤ 0.6202 * α ^ 2 := by
    have : α ^ 4 = α ^ 2 * α ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg α)
  have h4 : c ≤ 1 - 0.46 * α ^ 2 := by linarith [sq_nonneg α]
  have h5 : (0.6370 * α + 1 / 20) * (2 * c) ≤ (0.6370 * α + 1 / 20) * (2 * (1 - 0.46 * α ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h5.trans ?_
  nlinarith [mul_nonneg h0 (sq_nonneg (α - 0.8)), sq_nonneg (α - 0.8)]

/-- Strict form of `mul_le_ang` away from the shared axis. -/
lemma mul_add_le_ang {P Q : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1 / 2) (hQ0 : 0 ≤ Q) (hQP : Q ≤ P) :
    (1 - P) * (1 - Q) + Q / 20 ≤ ang (sn (1 - P) * sn (1 - Q)) := by
  have hpi := pi_pos
  have hpi1 := pi_gt_d2
  have hpi2 := pi_lt_d2
  set α := π / 2 * P with hα
  set β := π / 2 * Q with hβ
  have ha0 : 0 ≤ α := by positivity
  have hb0 : 0 ≤ β := by positivity
  have hba : β ≤ α := mul_le_mul_of_nonneg_left hQP (by positivity)
  have ha1 : α ≤ 0.7875 := by rw [hα]; nlinarith
  have ha2 : α ≤ π / 4 := by rw [hα]; nlinarith
  set δ := P * β + β / 20 with hδ
  have hP : P ≤ 0.6370 * α := by rw [hα]; nlinarith
  have hd0 : 0 ≤ δ := by positivity
  have hd1 : δ ≤ β := by rw [hδ]; nlinarith
  have hkey : cos (α + β - δ) - cos (α + β) ≤ δ * sin (α + β) := by
    have h1 : cos (α + β - δ) = cos (α + β) * cos δ + sin (α + β) * sin δ := cos_sub _ _
    have h2 : 0 ≤ cos (α + β) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h3 : 0 ≤ sin (α + β) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h4 := cos_le_one δ
    have h5 := sin_le hd0
    rw [h1]; nlinarith
  have hs : sin (α + β) ≤ 2 * sin α * cos α := by
    rw [← sin_two_mul]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsa : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have hcosa : cos α ≤ 1 - α ^ 2 / 2 + α ^ 4 * (5 / 96) := by
    have := (abs_le.1 (cos_bound (x := α) (by rw [abs_of_nonneg ha0]; linarith))).2
    rw [abs_of_nonneg ha0] at this; linarith
  have hsb : 0.89 * β ≤ sin β := by
    rcases hb0.eq_or_lt with h | h
    · rw [← h]; simp
    · have := sin_gt_sub_cube h
      have hb1 : β ≤ 0.7875 := hba.trans ha1
      have hb2 : β ^ 2 ≤ 0.66 := by nlinarith
      have : β ^ 3 ≤ 0.66 * β := by nlinarith
      linarith
  have hcos0 : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hfac := factor_bound ha0 ha1 hcosa
  have hmain : δ * sin (α + β) ≤ sin α * sin β := by
    have h1 : δ * sin (α + β) ≤ δ * (2 * sin α * cos α) := mul_le_mul_of_nonneg_left hs hd0
    have h2 : (P + 1 / 20) * (2 * cos α) ≤ 0.89 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hfac
    have h3 : δ * (2 * sin α * cos α) = (P + 1 / 20) * (2 * cos α) * (β * sin α) := by
      rw [hδ]; ring
    have h4 : (P + 1 / 20) * (2 * cos α) * (β * sin α) ≤ 0.89 * (β * sin α) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hb0 hsa)
    have h5 : 0.89 * β * sin α ≤ sin β * sin α := mul_le_mul_of_nonneg_right hsb hsa
    linarith
  have hfin : cos (α + β - δ) ≤ cos α * cos β := by
    have := cos_add α β
    linarith
  have h := ang_mono (a := sn ((1 - P) * (1 - Q) + Q / 20)) (b := sn (1 - P) * sn (1 - Q)) (by
    have e : sn ((1 - P) * (1 - Q) + Q / 20) = cos (α + β - δ) := by
      rw [sn, ← cos_pi_div_two_sub, hδ, hα, hβ]; congr 1; ring
    rw [e, sn_one_sub, sn_one_sub]; exact hfin)
  rwa [ang_sn] at h
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

end FejesToth.Discrete
