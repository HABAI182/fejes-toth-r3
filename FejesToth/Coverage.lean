module

public import FejesToth.ClusterProof

/-!
# Coverage of the feasible set by the shell charts and the exterior

The radii of the charts are parameters.  `Radii.Valid` lists the few inequalities between them which
the covering argument uses.  `coverage` is the five-way case split (frame, apex, flat, small side,
exterior) into the fourteen charts and the exterior.  `cyclic_of_regions` combines it with the two
cluster theorems, so that charts 5 and 6 are discharged.  Two concrete choices of radii are shown to
be valid.
-/

@[expose] public section

namespace FejesToth

open Real

/-- Radii of the shell charts. -/
structure Radii where
  /-- threshold of the small side -/
  a₀ : ℝ
  /-- where the cluster charts hand over to the apex chart -/
  a₁ : ℝ
  /-- upper end of the short side in chart 2 -/
  a₂ : ℝ
  /-- upper end of the short side in chart 11 -/
  a₃ : ℝ
  /-- flat threshold for sides above `a₀` -/
  w₀ : ℝ
  /-- flat threshold for sides up to `a₀` -/
  w₁ : ℝ
  /-- corner charts: distance of the middle side to `π / 2` -/
  q₀ : ℝ
  /-- slope of the cluster charts -/
  s₀ : ℝ
  /-- radius of the apex chart -/
  r₀ : ℝ
  /-- lower end of the sides in the frame charts -/
  l₀ : ℝ
  /-- distance of the apex angle to `0` and `π` in chart 7 -/
  α₀ : ℝ

/-- The relations between the radii used by the covering argument. -/
structure Radii.Valid (ρ : Radii) : Prop where
  a₁_pos : 0 < ρ.a₁
  a₁_le : ρ.a₁ ≤ ρ.a₀
  a₀_le_a₂ : ρ.a₀ ≤ ρ.a₂
  a₀_le_l₀ : ρ.a₀ ≤ ρ.l₀
  a₃_pos : 0 < ρ.a₃
  w₁_le : ρ.w₁ ≤ ρ.w₀
  w₀_lt : ρ.w₀ < π / 2
  q₀_lt : ρ.q₀ < π / 2
  r₀_le : ρ.r₀ ≤ π / 2
  α₀_le : ρ.α₀ ≤ π / 2
  corner : tan ρ.q₀ ≤ tan ρ.a₃ * cos ρ.w₀
  apex : sin (ρ.α₀ / 2) ^ 2 + sin ρ.r₀ ^ 2 ≤ sin (ρ.a₁ / 2) ^ 2

section Domains

variable (ρ : Radii) (σ a b c A B C : ℝ)

/-- The angle `G` is within the flat threshold of `π`. -/
def Flat (G : ℝ) : Prop := π - G ≤ ρ.w₀ ∧ (ρ.a₀ < a ∨ π - G ≤ ρ.w₁)

/-- The cluster domain of the sign `+1`. -/
def Cluster : Prop := a ≤ ρ.a₁ ∧ π / 2 - b ≤ ρ.q₀ ∧ c - b ≤ ρ.s₀ * a

/-- The cluster domain of the sign `-1`. -/
def ClusterNeg : Prop := a ≤ ρ.a₁ ∧ π - b - c ≤ ρ.s₀ * a

/-- Both longer sides are almost right and the third one is not too short. -/
def NearApex : Prop := ρ.a₁ ≤ a ∧ π / 2 - b ≤ ρ.r₀

/-- The small-side domain of the sign `+1`, outside the cluster and the apex chart. -/
def Small : Prop := a ≤ ρ.a₀ ∧ π / 3 ≤ C ∧ C ≤ π - ρ.w₁ ∧ ¬Cluster ρ a b c ∧ ¬NearApex ρ a b

/-- The domains of the fourteen shell charts, for sorted sides `a ≤ b ≤ c`. -/
def InShell : ℕ → Prop
  | 1 => σ = 1 ∧ Flat ρ a C ∧ b ≤ π / 2 - ρ.q₀
  | 2 => σ = -1 ∧ a ≤ ρ.a₂ ∧
      ((Flat ρ a B ∧ π / 2 - c ≤ a) ∨ (Flat ρ a C ∧ π / 2 - b ≤ a))
  | 3 => σ = 1 ∧ Small ρ a b c C ∧ b ≤ π / 2 - ρ.q₀
  | 4 => σ = -1 ∧ a ≤ ρ.a₀ ∧ ¬ClusterNeg ρ a b c ∧ ¬NearApex ρ a b ∧
      (π / 2 ≤ B ∧ B ≤ π - ρ.w₁ ∧ π / 2 - c ≤ a) ∧ (π / 2 ≤ C ∧ C ≤ π - ρ.w₁ ∧ π / 2 - b ≤ a)
  | 5 => σ = 1 ∧ Cluster ρ a b c
  | 6 => σ = -1 ∧ ClusterNeg ρ a b c
  | 7 => NearApex ρ a b ∧ a ≤ ρ.l₀ ∧ ρ.α₀ ≤ A ∧ A ≤ π - ρ.α₀
  | 8 => σ = 1 ∧ ρ.l₀ ≤ a ∧ A ≤ π / 2 ∧ B ≤ π / 2 ∧ C ≤ π / 2
  | 9 => σ = 1 ∧ ρ.l₀ ≤ a ∧ A ≤ π / 2 ∧ B ≤ π / 2 ∧ π / 2 ≤ C
  | 10 => σ = -1 ∧ ρ.l₀ ≤ a ∧ π / 2 ≤ A ∧ π / 2 ≤ B ∧ π / 2 ≤ C
  | 11 => σ = 1 ∧ Flat ρ a C ∧ π / 2 - b ≤ ρ.q₀ ∧ π / 2 - b ≤ a ∧ a ≤ ρ.a₃
  | 12 => σ = 1 ∧ Flat ρ a C ∧ π / 2 - b ≤ ρ.q₀ ∧ a ≤ π / 2 - b
  | 13 => σ = 1 ∧ Small ρ a b c C ∧ π / 2 - b ≤ ρ.q₀ ∧ π / 2 - b ≤ a
  | 14 => σ = 1 ∧ Small ρ a b c C ∧ π / 2 - b ≤ ρ.q₀ ∧ a ≤ π / 2 - b
  | _ => False

/-- The exterior: what is left for the direct search. -/
def InExterior : Prop := ρ.a₀ < a ∧ a < ρ.l₀ ∧ b < π / 2 - ρ.r₀ ∧ (σ = 1 → C < π - ρ.w₀) ∧
  (σ = -1 → a ≤ ρ.a₂ → B < π - ρ.w₀ ∧ C < π - ρ.w₀)

end Domains

/-! ### The angles of a sorted triple -/

section Angles

variable {a b c A B C : ℝ}

private lemma cos_le_of_le (h : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) : cos b ≤ cos a :=
  cos_le_cos_of_nonneg_of_le_pi h (by linarith [pi_pos]) hab

private lemma le_half_pi {x : ℝ} (h1 : x ≤ π) (h : 0 ≤ cos x) : x ≤ π / 2 := by
  by_contra hlt
  have := cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hlt) (by linarith [pi_pos])
  linarith

private lemma half_pi_le {x : ℝ} (h1 : 0 ≤ x) (h : cos x ≤ 0) : π / 2 ≤ x := by
  by_contra hlt
  have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], not_le.1 hlt⟩
  linarith

/-- For the sign `+1` the angle opposite a side which is not the largest is at most `π / 2`. -/
lemma IsTri.A_le_half_pi (h : IsTri 1 a b c A B C) (hb : 0 < b) (hc : 0 < c) (hac : a ≤ c) :
    A ≤ π / 2 := by
  have s1 := h.swap12.sin_a_pos hb
  have s2 := h.swap23.swap12.sin_a_pos hc
  have c1 := cos_le_of_le h.a_nonneg hac h.c_le
  have c2 := h.swap23.swap12.cos_a_nonneg
  have c3 := mul_le_mul_of_nonneg_right (cos_le_one b) c2
  refine le_half_pi h.A_le (nonneg_of_mul_nonneg_right (a := sin b * sin c) ?_ (by positivity))
  rw [h.cosA]
  linarith

/-- For the sign `-1` every angle is at least `π / 2`. -/
lemma IsTri.half_pi_le_A (h : IsTri (-1) a b c A B C) (hb : 0 < b) (hc : 0 < c) : π / 2 ≤ A := by
  have s1 := h.swap12.sin_a_pos hb
  have s2 := h.swap23.swap12.sin_a_pos hc
  have c1 := h.cos_a_nonneg
  have c2 := mul_nonneg h.swap12.cos_a_nonneg h.swap23.swap12.cos_a_nonneg
  refine half_pi_le h.A_nonneg (nonpos_of_mul_nonpos_right (a := sin b * sin c) ?_ (by positivity))
  rw [h.cosA]
  linarith

/-- For the sign `+1` the largest angle of a sorted triple is at least `π / 3`. -/
lemma IsTri.pi_div_three_le (h : IsTri 1 a b c A B C) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    π / 3 ≤ C := by
  have hp := pi_pos
  have s1 := h.sin_a_pos ha
  have s2 := h.swap12.sin_a_pos (ha.trans_le hab)
  have c1 := cos_le_of_le h.b_nonneg hbc h.c_le
  have c2 := h.cos_a_nonneg
  have h1 := h.cosC
  have h2 : 0 ≤ sin (b - a) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h.b_le])
  rw [sin_sub] at h2
  have h3 : 0 ≤ 1 - cos a := by linarith [cos_le_one a]
  have h4 := sin_sq_add_cos_sq a
  -- `2 cos b (1 - cos a) ≤ sin a sin b`
  have h5 : 2 * (cos b * (1 - cos a)) ≤ sin a * sin b := by
    refine le_of_mul_le_mul_right ?_ s1
    have h6 := mul_le_mul_of_nonneg_left (sub_nonneg.1 h2) h3
    have h7 := mul_nonneg s2.le (mul_nonneg h3 h3)
    have h8 : sin a * sin b * sin a = sin b * ((1 - cos a) * (1 + cos a)) := by
      linear_combination sin b * h4
    rw [h8]
    linarith
  have h6 : cos C ≤ 1 / 2 := by
    refine le_of_mul_le_mul_left ?_ (mul_pos s1 s2)
    linarith
  by_contra hlt
  have h7 := cos_lt_cos_of_nonneg_of_le_pi h.C_nonneg (by linarith) (not_le.1 hlt)
  rw [cos_pi_div_three] at h7
  linarith

/-- In the corner chart 11 the short side is bounded. -/
lemma corner_bound {q₀ w₀ a₃ : ℝ} (h : IsTri 1 a b c A B C) (ha : 0 < a) (hab : a ≤ b)
    (hq : q₀ < π / 2) (hw : w₀ < π / 2) (ha₃ : 0 < a₃) (hcor : tan q₀ ≤ tan a₃ * cos w₀)
    (hC : π - C ≤ w₀) (hb : π / 2 - b ≤ q₀) : a ≤ a₃ := by
  have hp := pi_pos
  have s1 := h.sin_a_pos ha
  have s2 := h.swap12.sin_a_pos (ha.trans_le hab)
  have hc := h.swap23.swap12.cos_a_nonneg
  have h1 := h.cosC
  have h0 : 0 ≤ π - C := by linarith [h.C_le]
  have cw0 : 0 < cos w₀ := cos_pos_of_mem_Ioo ⟨by linarith, hw⟩
  have cw : cos w₀ ≤ cos (π - C) := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hC
  rw [cos_pi_sub] at cw
  have h2 : sin a * sin b * cos w₀ ≤ cos a * cos b := by
    have := mul_le_mul_of_nonneg_left cw (mul_pos s1 s2).le
    linarith
  have ca : 0 < cos a := by
    refine h.cos_a_nonneg.lt_of_ne fun h3 => ?_
    rw [← h3, zero_mul] at h2
    have : 0 < sin a * sin b * cos w₀ := by positivity
    linarith
  have ha2 : a < π / 2 := by
    refine h.a_le.lt_of_ne ?_
    rintro rfl
    simp at ca
  by_contra hlt
  have t1 : tan a₃ < tan a := tan_lt_tan_of_nonneg_of_lt_pi_div_two ha₃.le ha2 (not_le.1 hlt)
  have t2 : tan (π / 2 - b) ≤ tan q₀ :=
    strictMonoOn_tan.monotoneOn ⟨by linarith [h.b_le], by linarith⟩
      ⟨by linarith [h.b_le], hq⟩ hb
  have t3 : tan a * cos w₀ ≤ tan (π / 2 - b) := by
    rw [tan_eq_sin_div_cos a, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub,
      div_mul_eq_mul_div, div_le_div_iff₀ ca s2]
    linarith
  have t4 := mul_lt_mul_of_pos_right t1 cw0
  linarith

private lemma sin_sq_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    sin x ^ 2 ≤ sin y ^ 2 := by
  have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy hxy
  have h2 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  gcongr

private lemma le_of_sin_sq_le {x y : ℝ} (hx : x ≤ π / 2) (hy : 0 ≤ y)
    (h : sin x ^ 2 ≤ sin y ^ 2) : x ≤ y := by
  by_contra hlt
  have h1 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hx (not_le.1 hlt)
  have h2 := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_pos])
  have : sin y ^ 2 < sin x ^ 2 := by gcongr
  linarith

private lemma cos_half (x : ℝ) : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ x two_ne_zero]; ring

/-- In the apex chart the angle at the apex stays away from `0` and `π`. -/
lemma apex_range {σ a₁ r₀ α₀ : ℝ} (h : IsTri σ a b c A B C) (hb0 : 0 < b) (hbc : b ≤ c)
    (h1 : 0 < a₁) (hr : r₀ ≤ π / 2) (hα1 : α₀ ≤ π / 2)
    (hap : sin (α₀ / 2) ^ 2 + sin r₀ ^ 2 ≤ sin (a₁ / 2) ^ 2) (ha : a₁ ≤ a)
    (hb : π / 2 - b ≤ r₀) : α₀ ≤ A ∧ A ≤ π - α₀ := by
  have hp := pi_pos
  have c0 : 0 < c := hb0.trans_le hbc
  have s1 := h.swap12.sin_a_pos hb0
  have s2 := h.swap23.swap12.sin_a_pos c0
  have hK : sin b * sin c ≤ 1 :=
    (mul_le_mul (sin_le_one _) (sin_le_one _) s2.le zero_le_one).trans_eq (one_mul 1)
  have m1 := sin_sq_mono (by linarith : 0 ≤ a₁ / 2) (by linarith : a₁ / 2 ≤ a / 2)
    (by linarith [h.a_le])
  have hbl := h.b_le
  have hcl := h.c_le
  -- a lower bound for `K sin²` gives a lower bound for the angle
  have fin {X t : ℝ} (hX : 0 ≤ X) (ht0 : 0 ≤ t) (ht : t ≤ r₀)
      (e : sin b * sin c * sin (X / 2) ^ 2 = sin (a / 2) ^ 2 - sin t ^ 2) : α₀ ≤ X := by
    have m2 := sin_sq_mono ht0 ht hr
    have m3 := mul_le_of_le_one_left (sq_nonneg (sin (X / 2))) hK
    have := le_of_sin_sq_le (x := α₀ / 2) (y := X / 2) (by linarith) (by linarith) (by linarith)
    linarith
  rcases h.sign with rfl | rfl
  · constructor
    · refine fin (t := (c - b) / 2) h.A_nonneg (by linarith) (by linarith) ?_
      have e := h.sin_half_A
      rw [show b - c = -(c - b) by ring, cos_neg, cos_half (c - b), cos_half a] at e
      linarith
    · have := h.cosA
      -- the angle is at most `π / 2` plus a small amount
      have e := h.cos_half_A
      rw [show b + c = π - 2 * ((π - b - c) / 2) by ring, cos_pi_sub, cos_half (2 * _),
        mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at e
      have m2 := sin_sq_mono (by linarith : 0 ≤ (π - b - c) / 2) (by linarith) hr
      have m3 := mul_le_of_le_one_left (sq_nonneg (cos (A / 2))) hK
      have m4 : sin (a₁ / 2) ^ 2 ≤ 1 / 2 := by
        have := cos_half a₁
        have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(π / 2) ≤ a₁)
          (by linarith [h.a_le])
        linarith
      have m5 := h.cos_a_nonneg
      have m6 : sin (α₀ / 2) ^ 2 ≤ sin ((π - A) / 2) ^ 2 := by
        rw [show (π - A) / 2 = π / 2 - A / 2 by ring, sin_pi_div_two_sub]
        linarith
      have := le_of_sin_sq_le (by linarith) (by linarith [h.A_le]) m6
      linarith
  · constructor
    · exact hα1.trans (h.half_pi_le_A hb0 c0)
    · have key : α₀ ≤ π - A := by
        refine fin (t := (π - b - c) / 2) (by linarith [h.A_le]) (by linarith) (by linarith) ?_
        have e := h.cos_half_A
        rw [show b + c = π - 2 * ((π - b - c) / 2) by ring, cos_pi_sub, cos_half (2 * _),
          mul_div_cancel_left₀ _ (two_ne_zero' ℝ), cos_half a] at e
        rw [show (π - A) / 2 = π / 2 - A / 2 by ring, sin_pi_div_two_sub]
        linarith
      linarith

end Angles

/-! ### The case split -/

/-- **Coverage**: every sorted triple with a positive short side lies in one of the fourteen shell
charts or in the exterior. -/
theorem coverage {ρ : Radii} (hρ : ρ.Valid) {σ a b c A B C : ℝ} (h : IsTri σ a b c A B C)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ n ∈ Finset.Icc 1 14, InShell ρ σ a b c A B C n) ∨ InExterior ρ σ a b B C := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hbl := h.b_le
  have hcl := h.c_le
  have w01 := hρ.w₁_le
  -- 1. the frame charts
  rcases le_or_gt ρ.l₀ a with hl | hl
  · left
    rcases h.sign with rfl | rfl
    · have hA := h.A_le_half_pi hb hc (hab.trans hbc)
      have hB := h.swap12.A_le_half_pi ha hc hbc
      rcases le_total C (π / 2) with hC | hC
      · exact ⟨8, by simp, rfl, hl, hA, hB, hC⟩
      · exact ⟨9, by simp, rfl, hl, hA, hB, hC⟩
    · exact ⟨10, by simp, rfl, hl, h.half_pi_le_A hb hc, h.swap12.half_pi_le_A ha hc,
        h.swap23.swap12.half_pi_le_A ha hb⟩
  -- 2. the apex chart
  by_cases hN : NearApex ρ a b
  · left
    exact ⟨7, by simp, hN, hl.le, apex_range h hb hbc hρ.a₁_pos hρ.r₀_le hρ.α₀_le hρ.apex
      hN.1 hN.2⟩
  rcases h.sign with rfl | rfl
  · -- sign `+1`
    by_cases hF : Flat ρ a C
    · -- 3. flat
      left
      rcases le_total b (π / 2 - ρ.q₀) with hq | hq
      · exact ⟨1, by simp, rfl, hF, hq⟩
      · have hq' : π / 2 - b ≤ ρ.q₀ := by linarith
        rcases le_total (π / 2 - b) a with hm | hm
        · exact ⟨11, by simp, rfl, hF, hq', hm, corner_bound h ha hab hρ.q₀_lt hρ.w₀_lt hρ.a₃_pos
            hρ.corner hF.1 hq'⟩
        · exact ⟨12, by simp, rfl, hF, hq', hm⟩
    rcases le_or_gt a ρ.a₀ with ha0 | ha0
    · -- 4. small side
      left
      by_cases hcl : Cluster ρ a b c
      · exact ⟨5, by simp, rfl, hcl⟩
      have hC : C ≤ π - ρ.w₁ := by
        by_contra hlt
        exact hF ⟨by linarith, .inr (by linarith)⟩
      have hs : Small ρ a b c C := ⟨ha0, h.pi_div_three_le ha hab hbc, hC, hcl, hN⟩
      rcases le_total b (π / 2 - ρ.q₀) with hq | hq
      · exact ⟨3, by simp, rfl, hs, hq⟩
      · rcases le_total (π / 2 - b) a with hm | hm
        · exact ⟨13, by simp, rfl, hs, by linarith, hm⟩
        · exact ⟨14, by simp, rfl, hs, by linarith, hm⟩
    · -- 5. exterior
      right
      refine ⟨ha0, hl, ?_, fun _ => ?_, fun h0 => by norm_num at h0⟩
      · by_contra hlt
        exact hN ⟨hρ.a₁_le.trans ha0.le, by linarith⟩
      · by_contra hlt
        exact hF ⟨by linarith, .inl ha0⟩
  · -- sign `-1`
    have hper := h.perimeter
    have m1 : π / 2 - c ≤ a := by linarith
    have m2 : π / 2 - b ≤ a := by linarith
    by_cases hF : a ≤ ρ.a₂ ∧ (Flat ρ a B ∨ Flat ρ a C)
    · left
      exact ⟨2, by simp, rfl, hF.1, hF.2.imp (⟨·, m1⟩) (⟨·, m2⟩)⟩
    rcases le_or_gt a ρ.a₀ with ha0 | ha0
    · left
      have hF' := not_or.1 fun h => hF ⟨ha0.trans hρ.a₀_le_a₂, h⟩
      by_cases hcl : ClusterNeg ρ a b c
      · exact ⟨6, by simp, rfl, hcl⟩
      have hG {G : ℝ} (hG : ¬Flat ρ a G) : G ≤ π - ρ.w₁ := by
        by_contra hlt
        exact hG ⟨by linarith, .inr (by linarith)⟩
      exact ⟨4, by simp, rfl, ha0, hcl, hN, ⟨h.swap12.half_pi_le_A ha hc, hG hF'.1, m1⟩,
        h.swap23.swap12.half_pi_le_A ha hb, hG hF'.2, m2⟩
    · right
      refine ⟨ha0, hl, ?_, fun h0 => by norm_num at h0, fun _ ha2 => ?_⟩
      · by_contra hlt
        exact hN ⟨hρ.a₁_le.trans ha0.le, by linarith⟩
      · have hF' := not_or.1 fun h => hF ⟨ha2, h⟩
        constructor <;> by_contra hlt
        · exact hF'.1 ⟨by linarith, .inl ha0⟩
        · exact hF'.2 ⟨by linarith, .inl ha0⟩

/-- The deficit is nonnegative on a region of sorted nondegenerate triples. -/
def NonnegOn (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ σ a b c A B C : ℝ, IsTri σ a b c A B C → 0 < a → a ≤ b → b ≤ c → b < π / 2 →
    0 < A → A < π → 0 < B → B < π → 0 < C → C < π → R σ a b c A B C → 0 ≤ triF a b c A B C

/-- Charts 5 and 6 hold for all radii up to `4 / 25`, `4 / 25`, `3 / 20`. -/
theorem nonnegOn_cluster {ρ : Radii} (h1 : ρ.a₁ ≤ 4 / 25) (h2 : ρ.q₀ ≤ 4 / 25)
    (h3 : ρ.s₀ ≤ 3 / 20) :
    NonnegOn (fun σ a b c A B C => InShell ρ σ a b c A B C 5) ∧
      NonnegOn (fun σ a b c A B C => InShell ρ σ a b c A B C 6) := by
  constructor
  · rintro σ a b c A B C h ha - hbc - - - - - - - ⟨rfl, k1, k2, k3⟩
    have := mul_le_mul_of_nonneg_right h3 ha.le
    exact (cluster_pos h ha (k1.trans h1) hbc (by linarith) (by linarith)).1
  · rintro σ a b c A B C h ha - - - - - - - - - ⟨rfl, k1, k2⟩
    have := mul_le_mul_of_nonneg_right h3 ha.le
    exact (cluster_neg h ha (k1.trans h1) (by linarith)).1

/-- **Assembly**: the cyclic inequality follows from the twelve remaining charts and the
exterior. -/
theorem cyclic_of_regions {ρ : Radii} (hρ : ρ.Valid) (h1 : ρ.a₁ ≤ 4 / 25) (h2 : ρ.q₀ ≤ 4 / 25)
    (h3 : ρ.s₀ ≤ 3 / 20)
    (hshell : ∀ n ∈ Finset.Icc 1 14, n ≠ 5 → n ≠ 6 →
      NonnegOn fun σ a b c A B C => InShell ρ σ a b c A B C n)
    (hext : NonnegOn fun σ a b c _ B C => a ≤ b ∧ b ≤ c ∧ InExterior ρ σ a b B C) :
    CyclicInequality := by
  refine cyclic_of_sorted fun σ a b c A B C h ha hab hbc hb A0 A1 B0 B1 C0 C1 => ?_
  rcases coverage hρ h ha hab hbc with ⟨n, hn, hr⟩ | hr
  · by_cases h5 : n = 5
    · subst h5
      exact (nonnegOn_cluster h1 h2 h3).1 σ a b c A B C h ha hab hbc hb A0 A1 B0 B1 C0 C1 hr
    by_cases h6 : n = 6
    · subst h6
      exact (nonnegOn_cluster h1 h2 h3).2 σ a b c A B C h ha hab hbc hb A0 A1 B0 B1 C0 C1 hr
    exact hshell n hn h5 h6 σ a b c A B C h ha hab hbc hb A0 A1 B0 B1 C0 C1 hr
  · exact hext σ a b c A B C h ha hab hbc hb A0 A1 B0 B1 C0 C1 ⟨hab, hbc, hr⟩

/-! ### Two concrete choices of the radii -/

/-- The radii of the original verifier. -/
noncomputable def authorRadii : Radii where
  a₀ := 1 / 10
  a₁ := 1 / 10
  a₂ := 6 / 5
  a₃ := 1 / 5
  w₀ := 19 / 50
  w₁ := 19 / 50
  q₀ := 7 / 50
  s₀ := 7 / 50
  r₀ := 1 / 25
  l₀ := π / 2 - 2 / 5 * (π / 8)
  α₀ := 59 / 1000

/-- The enlarged radii of the compressed box tree. -/
noncomputable def compressedRadii : Radii where
  a₀ := 27 / 100
  a₁ := 13 / 100
  a₂ := 6 / 5
  a₃ := 1 / 5
  w₀ := 3 / 5
  w₁ := 9 / 25
  q₀ := 13 / 100
  s₀ := 7 / 50
  r₀ := 1 / 20
  l₀ := π / 2 - 1 / 2 * (π / 8)
  α₀ := 2 / 25

private lemma corner_aux {q w : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 4 / 25) (hw0 : 0 ≤ w) (hw : w ≤ 3 / 5) :
    tan q ≤ tan (1 / 5) * cos w := by
  have h1 := tan_le_of_small hq0 hq
  have h2 : (1 / 5 : ℝ) ≤ tan (1 / 5) := le_tan (by norm_num) (by linarith [pi_gt_three])
  have h3 := one_sub_sq_div_two_le_cos (x := w)
  have h4 : 41 / 50 ≤ cos w := by nlinarith
  have h5 : (1 / 5 : ℝ) * (41 / 50) ≤ tan (1 / 5) * cos w := by gcongr
  linarith

private lemma apex_aux {α r a : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h : α ^ 2 + r ^ 2 ≤ (a - a ^ 3 / 6) ^ 2) :
    sin α ^ 2 + sin r ^ 2 ≤ sin a ^ 2 := by
  have hp := pi_gt_three
  have h1 : sin α ^ 2 ≤ α ^ 2 := by
    have := sin_le hα
    have := sin_nonneg_of_nonneg_of_le_pi hα (by linarith)
    gcongr
  have h2 : sin r ^ 2 ≤ r ^ 2 := by
    have := sin_le hr
    have := sin_nonneg_of_nonneg_of_le_pi hr (by linarith)
    gcongr
  have h3 : (a - a ^ 3 / 6) ^ 2 ≤ sin a ^ 2 := by
    have := sub_cube_le_sin ha
    have : 0 ≤ a - a ^ 3 / 6 := by nlinarith [mul_nonneg ha (sq_nonneg a), mul_nonneg ha ha]
    gcongr
  linarith

theorem authorRadii_valid : authorRadii.Valid := by
  have hp := pi_gt_three
  constructor <;> simp only [authorRadii]
  case corner => exact corner_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  case apex =>
    exact apex_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  all_goals first | norm_num; done | linarith

theorem compressedRadii_valid : compressedRadii.Valid := by
  have hp := pi_gt_three
  constructor <;> simp only [compressedRadii]
  case corner => exact corner_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  case apex =>
    exact apex_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  all_goals first | norm_num; done | linarith

end FejesToth
