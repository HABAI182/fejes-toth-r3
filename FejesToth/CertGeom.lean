module

public import FejesToth.CertLeaf
public import FejesToth.CertRun

/-!
# Geometry of a minimal triangle

Elementary consequences of `Cand` for the sides and the angles, and the description `Ctx` of a point
of a leaf box.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

section Geometry

variable {side : Bool} {surf : ℕ} {a b c A B C : ℝ}

lemma Cand.cases (h : Cand side surf a b c A B C) :
    surf = 0 ∨ surf = 1 ∨ surf = 2 ∨ surf = 3 ∨ surf = 4 := by
  have hs := h.shp
  rcases surf with _ | _ | _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact hs.elim

lemma Cand.le_ab (h : Cand side surf a b c A B C) : a ≤ b := by
  have hs := h.shp
  rcases h.cases with rfl | rfl | rfl | rfl | rfl
  · exact hs.1.le
  · exact hs.1.le
  · exact hs.1.le
  · exact hs.1.le
  · exact hs.1.le.trans hs.2.1.ge

lemma Cand.b_le (h : Cand side surf a b c A B C) : b ≤ π / 2 := by
  have hs := h.shp
  rcases h.cases with rfl | rfl | rfl | rfl | rfl
  · exact hs.2.1.le
  · exact hs.2.le
  · exact hs.2.1.le
  · exact hs.2.1.le
  · exact hs.2.1.le

lemma Cand.b_lt (h : Cand side surf a b c A B C) (h4 : surf ≠ 4) : b < π / 2 := by
  have hs := h.shp
  rcases h.cases with rfl | rfl | rfl | rfl | rfl
  · exact hs.2.1
  · exact hs.2
  · exact hs.2.1
  · exact hs.2.1
  · exact absurd rfl h4

lemma Cand.a_lt (h : Cand side surf a b c A B C) : a < π / 2 := by
  rcases eq_or_ne surf 4 with rfl | h4
  · exact h.shp.1
  · exact h.le_ab.trans_lt (h.b_lt h4)

lemma Cand.side_four (h : Cand side 4 a b c A B C) : side = false := h.shp.2.2

/-- The side `c` lies between `b` and `π - b`. -/
lemma Cand.b_le_c (h : Cand side surf a b c A B C) (h4 : surf ≠ 4) : b ≤ c ∧ c ≤ π - b := by
  have hs := h.shp
  have hc := h.hs
  have hb := h.b_lt h4
  have h1 := h.ord1
  cases side
  · simp only [SideOf, Bool.false_eq_true, ite_false] at hc h1
    refine ⟨?_, by linarith⟩
    rcases h.cases with rfl | rfl | rfl | rfl | rfl
    · exact hs.2.2.le
    · exact h1 rfl
    · exact hs.2.2.1.ge
    · exact absurd hs.2.2.2 (by simp)
    · exact absurd rfl h4
  · simp only [SideOf, ite_true] at hc h1
    refine ⟨by linarith, ?_⟩
    rcases h.cases with rfl | rfl | rfl | rfl | rfl
    · exact hs.2.2.le
    · exact h1 rfl
    · exact absurd hs.2.2.2 (by simp)
    · exact hs.2.2.1.le
    · exact absurd rfl h4

lemma cos_lt_one' {x : ℝ} (h0 : 0 < x) (h1 : x < π) : cos x < 1 := by
  rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0

lemma Cand.cos_a_pos (h : Cand side surf a b c A B C) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.sph.a0, pi_pos], h.a_lt⟩

lemma Cand.cos_b_nonneg (h : Cand side surf a b c A B C) : 0 ≤ cos b :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.sph.b0, pi_pos]) h.b_le

lemma Cand.cos_A_pos (h : Cand side surf a b c A B C) : 0 < cos A := by
  have e := h.sph.cosA
  have h1 := cos_lt_one' h.sph.c0 h.sph.c1
  have h2 := cos_le_cos_of_nonneg_of_le_pi h.sph.a0.le h.sph.b1.le h.le_ab
  have h3 := h.cos_a_pos
  refine pos_of_mul_pos_right (a := sin b * sin c) ?_ (mul_pos h.sph.sb h.sph.sc).le
  rw [e]
  rcases h.cos_b_nonneg.eq_or_lt with h4 | h4
  · rw [← h4]; linarith
  · nlinarith

lemma lt_half_of_cos {x : ℝ} (h1 : x < π) (h : 0 < cos x) : x < π / 2 := by
  by_contra hc
  have := cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc) (by linarith [pi_pos])
  linarith

lemma half_lt_of_cos {x : ℝ} (h0 : 0 < x) (h : cos x < 0) : π / 2 < x := by
  by_contra hc
  have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (not_lt.1 hc)
  linarith

lemma Cand.A_lt (h : Cand side surf a b c A B C) : A < π / 2 := lt_half_of_cos h.sph.A1 h.cos_A_pos

lemma Cand.cos_B_pos (h : Cand side surf a b c A B C) (h4 : surf ≠ 4) : 0 < cos B := by
  have e := h.sph.cosB
  have h1 := cos_lt_one' h.sph.a0 h.sph.a1
  have h2 := h.cos_a_pos
  have hb := h.cos_b_nonneg
  refine pos_of_mul_pos_right (a := sin a * sin c) ?_ (mul_pos h.sph.sa h.sph.sc).le
  rw [e]
  have hc := h.hs
  cases side
  · simp only [SideOf, Bool.false_eq_true, ite_false] at hc
    have h3 := cos_le_cos_of_nonneg_of_le_pi h.sph.b0.le h.sph.c1.le (h.b_le_c h4).1
    have h5 : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith [h.sph.c0, pi_pos], hc⟩
    nlinarith
  · simp only [SideOf, ite_true] at hc
    have h5 : cos c < 0 := cos_neg_of_pi_div_two_lt_of_lt hc (by linarith [h.sph.c1, pi_pos])
    nlinarith

lemma Cand.B_range (h : Cand side surf a b c A B C) :
    if surf = 4 then π / 2 < B else B < π / 2 := by
  split_ifs with h4
  · subst h4
    have e := h.sph.cosB
    have hc := h.hs
    have hsd := h.side_four
    subst hsd
    simp only [SideOf, Bool.false_eq_true, ite_false] at hc
    have h5 : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith [h.sph.c0, pi_pos], hc⟩
    rw [h.shp.2.1, cos_pi_div_two] at e
    refine half_lt_of_cos h.sph.B0 ?_
    refine neg_of_mul_neg_right (a := sin a * sin c) ?_ (mul_pos h.sph.sa h.sph.sc).le
    rw [e]
    linarith [mul_pos h.cos_a_pos h5]
  · exact lt_half_of_cos h.sph.B1 (h.cos_B_pos h4)

lemma Cand.sin_b_le (h : Cand side surf a b c A B C) (h4 : surf ≠ 4) : sin b ≤ sin c := by
  obtain ⟨h1, h2⟩ := h.b_le_c h4
  have hb := h.b_lt h4
  rcases le_total c (π / 2) with h3 | h3
  · exact sin_mono h.sph.b0.le h1 h3
  · rw [← sin_pi_sub c]
    exact sin_mono h.sph.b0.le (by linarith) (by linarith)

lemma Cand.sin_a_le (h : Cand side surf a b c A B C) : sin a ≤ sin c := by
  rcases eq_or_ne surf 4 with rfl | h4
  · have hc := h.hs
    have hsd := h.side_four
    subst hsd
    simp only [SideOf, Bool.false_eq_true, ite_false] at hc
    exact sin_mono h.sph.a0.le (h.ord4 rfl) hc.le
  · exact (sin_mono h.sph.a0.le h.le_ab h.b_le).trans (h.sin_b_le h4)

end Geometry

/-- A minimal triangle whose coordinates lie in a box. -/
structure Ctx (lam side : Bool) (surf : ℕ) (P Y Z : Gv) (a b c A B C : ℝ) : Prop where
  cand : Cand side surf a b c A B C
  l1 : surf = 1 → lam = true
  l2 : lam = true → surf = 0 ∨ surf = 1 ∨ surf = 2
  hP0 : lam = false → InW P (cu a)
  hP1 : lam = true → InL P (sin a / sin b)
  hY : surf ≠ 3 → InW Y (cu b)
  hZ : surf ≠ 2 → InW Z (cu C)

/-- The six ranges enclose the sides and the angles. -/
structure Enc (X : Box6) (a b c A B C : ℝ) : Prop where
  a : InW X.a (cu a)
  b : InW X.b (cu b)
  c : InW X.c (cu c)
  A : InW X.A (cu A)
  B : InW X.B (cu B)
  C : InW X.C (cu C)

lemma InW.g {X : Gv} {t : ℝ} (h : InW X (cu t)) (h1 : t ≤ π) : InG X t := inG_of_inL h.1 h1

/-- The scale of the sines. -/
noncomputable def scl (lam : Bool) (b : ℝ) : ℝ := bif lam then sin b else 1

lemma scal_of {lam : Bool} {P Xa Xb : Gv} {a b : ℝ} (hb : 0 < sin b)
    (ha0 : lam = false → InG Xa a) (hb0 : InG Xb b) (hl : lam = true → InL P (sin a / sin b)) :
    Scal lam a b (scl lam b) (SaG lam P Xa) (SbG lam Xb) := by
  cases lam
  · refine ⟨one_pos, fun h => absurd h (by simp), fun _ => rfl, ?_, ?_, fun h => absurd h (by simp)⟩
    · simp only [scl, SaG, Bool.cond_false, div_one]; exact sinG_sound (ha0 rfl)
    · simp only [scl, SbG, Bool.cond_false, div_one]; exact sinG_sound hb0
  · refine ⟨hb, fun _ => rfl, fun h => absurd h (by simp), ?_, ?_, fun _ => ?_⟩
    · obtain ⟨h1, h2⟩ := hl rfl
      simp only [scl, SaG, Bool.cond_true]
      rw [inI_iff]
      constructor <;> · simp only [Int.ofNat_eq_natCast]; push_cast; linarith
    · simp only [scl, SbG, Bool.cond_true]
      rw [div_self hb.ne']; exact inI_one
    · simp only [SaG, Bool.cond_true]; exact Int.natCast_nonneg _

end FejesToth.Chk
