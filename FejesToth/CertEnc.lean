module

public import FejesToth.CertGeom
public import FejesToth.Coverage
public import FejesToth.FrameProof

/-!
# Leaves without a kernel sum, and the enclosures of the remaining leaves

* `k3_false`: the frame and the cluster leaves contain no triangle of deficit at most zero;
* `k0_false`: the infeasible leaves contain no minimal triangle;
* `enc_of`: the checks `kX` prove the ranges of all sides and angles.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

section Tri

variable {side : Bool} {surf : ℕ} {a b c A B C : ℝ}

lemma Cand.isTri_pos (h : Cand false surf a b c A B C) : IsTri 1 a b c A B C := by
  have hs := h.sph
  have hc := h.hs
  simp only [SideOf, Bool.false_eq_true, ite_false] at hc
  exact ⟨.inl rfl, hs.a0.le, hs.b0.le, hs.c0.le, h.a_lt.le, h.b_le, hc.le, hs.A0.le, hs.B0.le,
    hs.C0.le, hs.A1.le, hs.B1.le, hs.C1.le, by linarith [hs.cosA], by linarith [hs.cosB],
    by linarith [hs.cosC]⟩

lemma Cand.isTri_neg (h : Cand true surf a b c A B C) :
    IsTri (-1) a b (π - c) (π - A) (π - B) C := by
  have hs := h.sph
  have hc := h.hs
  simp only [SideOf, ite_true] at hc
  refine ⟨.inr rfl, hs.a0.le, hs.b0.le, by linarith [hs.c1], h.a_lt.le, h.b_le, by linarith,
    by linarith [hs.A1], by linarith [hs.B1], hs.C0.le, by linarith [hs.A0], by linarith [hs.B0],
    hs.C1.le, ?_, ?_, ?_⟩ <;> simp only [cos_pi_sub, sin_pi_sub]
  · linarith [hs.cosA]
  · linarith [hs.cosB]
  · linarith [hs.cosC]

/-- No minimal triangle near the frame. -/
lemma Cand.frame (h : Cand side surf a b c A B C) (ha : π / 2 - 392 / 10000 ≤ a) : False := by
  have hn := h.neg
  cases side
  · have t := h.isTri_pos
    change triF a b c A B C ≤ 0 at hn
    rcases eq_or_ne surf 4 with rfl | h4
    · have := frame_pos t.swap23 ha (h.ord4 rfl) (by rw [h.shp.2.1]; exact t.c_le)
        (by simpa [SideOf] using h.hs)
      rw [triF_swap23] at this
      linarith
    · have := frame_pos t ha h.le_ab (h.b_le_c h4).1 (h.b_lt h4)
      linarith
  · have t := h.isTri_neg
    change triF a b (π - c) (π - A) (π - B) C ≤ 0 at hn
    have h4 : surf ≠ 4 := by rintro rfl; exact absurd h.side_four (by simp)
    have := frame_pos t ha h.le_ab (by linarith [(h.b_le_c h4).2]) (h.b_lt h4)
    linarith

/-- In the cluster the third side is not much longer than the second one. -/
lemma cluster_slope (h : Sph a b c A B C) (ha : a ≤ 4 / 25) (hb : π / 2 - 4 / 25 ≤ b)
    (hb2 : b ≤ π / 2) (hc : c ≤ π / 2) (hC : -(13 / 100) ≤ cos C) : c - b ≤ 3 / 20 * a := by
  by_contra hlt
  have a0 := h.a0
  obtain ⟨t, ht⟩ : ∃ t, t = 3 / 20 * a := ⟨_, rfl⟩
  rw [← ht] at hlt
  have t0 : 0 ≤ t := by linarith
  have h1 : cos c < cos (b + t) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [h.b0]) h.c1.le (by linarith)
  have q0 : 0 ≤ π / 2 - b := by linarith
  have h2 := cos_ge_of_small q0 (by linarith)
  have h3 := sin_le q0
  rw [cos_pi_div_two_sub] at h2
  rw [sin_pi_div_two_sub] at h3
  have h4 := sin_ge_of_small t0 (by linarith)
  have h5 := one_sub_sq_div_two_le_cos (x := a)
  have h6 := cos_le_one t
  have cb : 0 ≤ cos b := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.b0, pi_pos]) hb2
  have h7 := sin_le a0.le
  have h8 : -(13 / 100) * a ≤ sin a * cos C := by nlinarith [h.sa]
  have h9 : 19 / 1000 * a ≤ sin t + sin a * cos C := by linarith
  have h10 : 9872 / 10000 * (19 / 1000 * a) ≤ sin b * (sin t + sin a * cos C) := by gcongr
  have h11 : cos b * (cos t - cos a) ≤ 4 / 25 * (a ^ 2 / 2) := by
    rcases le_total 0 (cos t - cos a) with h | h
    · exact mul_le_mul (by linarith) (by linarith) h (by norm_num)
    · exact (mul_nonpos_of_nonneg_of_nonpos cb h).trans (by positivity)
  have h12 : a ^ 2 ≤ 4 / 25 * a := by nlinarith
  rw [cos_add] at h1
  have h13 := h.cosC
  linarith

/-- The same for `b = π / 2`. -/
lemma cluster_slope_four (h : Sph a (π / 2) c A B C) (ha : a ≤ 4 / 25) (hC : cos C ≤ 3 / 20) :
    π / 2 - c ≤ 3 / 20 * a := by
  by_contra hlt
  have a0 := h.a0
  have hp := pi_gt_three
  have h1 : sin (3 / 20 * a) < sin (π / 2 - c) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [h.c0]) (by linarith)
  rw [sin_pi_div_two_sub] at h1
  have h2 := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 π from
    ⟨le_rfl, by linarith⟩) (show a ∈ Set.Icc 0 π from ⟨a0.le, h.a1.le⟩)
    (show (0 : ℝ) ≤ 17 / 20 by norm_num) (show (0 : ℝ) ≤ 3 / 20 by norm_num) (by norm_num)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h2
  have h3 := h.cosC
  rw [sin_pi_div_two, cos_pi_div_two] at h3
  have h4 := mul_le_mul_of_nonneg_left hC h.sa.le
  linarith

lemma Cand.angle_two (h : Cand side 2 a b c A B C) : c = b ∧ B = C ∧ π / 3 ≤ C ∧ C < π / 2 := by
  have hs := h.shp
  obtain ⟨-, -, h1, h2⟩ := hs
  subst h2
  have e : B = C := by rw [h.sph.B_eq, h.sph.C_eq, h1]
  have h3 := h.B_range
  simp only [show (2 : ℕ) ≠ 4 by norm_num, ite_false] at h3
  exact ⟨h1, e, h.isTri_pos.pi_div_three_le h.sph.a0 h.le_ab h1.ge, e ▸ h3⟩

end Tri

section Kinds

variable {lam side : Bool} {surf : ℕ} {P Y Z : Gv} {a b c A B C : ℝ}

lemma Ctx.lam_false (h : Ctx lam side surf P Y Z a b c A B C) (hs : surf = 3 ∨ surf = 4) :
    lam = false := by
  cases lam
  · rfl
  · rcases hs with rfl | rfl <;> rcases h.l2 rfl with h | h | h <;> omega

private lemma rad_num {n : ℕ} (hn : n ≤ 8192) : rad n = n * (π / 8192) := rad_of_le hn

/-- Frame and cluster leaves. -/
theorem k3_false (h : Ctx lam side surf P Y Z a b c A B C) {q : ℕ}
    (hk : k3 lam side surf (aG lam surf P Y q) (bG surf Y q) (CG surf Z q) = true) : False := by
  have hc := h.cand
  have hp := pi_lt_d4
  have r1 : π / 2 - 392 / 10000 ≤ rad 3994 := by
    rw [rad_num (by norm_num)]; push_cast; linarith
  have r2 : rad 417 ≤ 4 / 25 := by rw [rad_num (by norm_num)]; push_cast; linarith
  have r3 : π / 2 - 4 / 25 ≤ rad 3679 := by rw [rad_num (by norm_num)]; push_cast; linarith
  have r4 : rad 4433 ≤ π / 2 + 13 / 100 := by rw [rad_num (by norm_num)]; push_cast; linarith
  have ga (hl : lam = false) : InG P a := (h.hP0 hl).g hc.sph.a1.le
  have gb (hs : surf ≠ 3) : InG Y b := (h.hY hs).g hc.sph.b1.le
  have gC (hs : surf ≠ 2) : InG Z C := (h.hZ hs).g hc.sph.C1.le
  rcases hc.cases with rfl | rfl | rfl | rfl | rfl
  · change (!lam && Nat.ble 3994 (aG lam 0 P Y q).lo || (Nat.ble (aG lam 0 P Y q).hi 417 &&
      (!side && !lam && Nat.ble 3679 Y.lo && Nat.ble Z.hi 4433))) = true at hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ble_iff] at hk
    rcases hk with ⟨hl, h1⟩ | ⟨h1, ⟨⟨hsd, hl⟩, h2⟩, h3⟩
    · subst hl
      exact hc.frame (r1.trans ((rad_mono h1).trans (ga rfl).1))
    · subst hl hsd
      have b1 := (ga rfl).2.trans ((rad_mono h1).trans r2)
      have b2 := r3.trans ((rad_mono h2).trans (gb (by norm_num)).1)
      have b3 := (gC (by norm_num)).2.trans ((rad_mono h3).trans r4)
      have t := hc.isTri_pos
      have hC : -(13 / 100) ≤ cos C := by
        have h5 : cos (π / 2 + 13 / 100) ≤ cos C :=
          cos_le_cos_of_nonneg_of_le_pi hc.sph.C0.le (by linarith [pi_gt_three]) b3
        rw [add_comm, cos_add_pi_div_two] at h5
        linarith [sin_le (show (0 : ℝ) ≤ 13 / 100 by norm_num)]
      have h6 := (cluster_pos t hc.sph.a0 b1 (hc.b_le_c (by norm_num)).1 b2
        (cluster_slope hc.sph b1 b2 hc.b_le t.c_le hC)).2 (hc.b_lt (by norm_num))
      exact absurd hc.neg (not_le.2 h6)
  · have hl := h.l1 rfl
    subst hl
    have h1 : 3994 ≤ Y.lo := by
      simpa [k3, aG, bG, CG] using hk
    have hab := hc.shp.1
    exact hc.frame (r1.trans ((rad_mono h1).trans (by rw [hab]; exact (gb (by norm_num)).1)))
  · change (!lam && Nat.ble 3994 (aG lam 2 P Y q).lo || (Nat.ble (aG lam 2 P Y q).hi 417 &&
      (!lam && Nat.ble 3679 Y.lo))) = true at hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ble_iff] at hk
    rcases hk with ⟨hl, h1⟩ | ⟨h1, hl, h2⟩
    · subst hl
      exact hc.frame (r1.trans ((rad_mono h1).trans (ga rfl).1))
    · subst hl
      have b1 := (ga rfl).2.trans ((rad_mono h1).trans r2)
      have b2 := r3.trans ((rad_mono h2).trans (gb (by norm_num)).1)
      have hsd := hc.shp.2.2.2
      subst hsd
      have h6 := (cluster_pos hc.isTri_pos hc.sph.a0 b1 (hc.b_le_c (by norm_num)).1 b2
        (by rw [hc.angle_two.1]; linarith [hc.sph.a0])).2 (hc.b_lt (by norm_num))
      exact absurd hc.neg (not_le.2 h6)
  · have hl := h.lam_false (.inl rfl)
    subst hl
    have h1 : 3994 ≤ P.lo := by
      simpa [k3, aG, bG, CG] using hk
    exact hc.frame (r1.trans ((rad_mono h1).trans (ga rfl).1))
  · have hl := h.lam_false (.inr rfl)
    subst hl
    change (Nat.ble 3994 P.lo || (Nat.ble P.hi 417 &&
      pos (Int.sub 161061273 (cosG Z).hi))) = true at hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, ble_iff] at hk
    rcases hk with h1 | ⟨h1, h2⟩
    · exact hc.frame (r1.trans ((rad_mono h1).trans (ga rfl).1))
    · have b1 := (ga rfl).2.trans ((rad_mono h1).trans r2)
      have hsd := hc.side_four
      subst hsd
      have hb := hc.shp.2.1
      have t := hc.isTri_pos.swap23
      have e := (cosG_sound (gC (by norm_num))).le_hi
      have h3 := pos_iff.1 h2
      rw [isub_eq] at h3
      have h4 : ((cosG Z).hi : ℝ) ≤ 161061273 := by exact_mod_cast (by omega : (cosG Z).hi ≤ _)
      have hC : cos C ≤ 3 / 20 := by
        refine e.trans ?_
        rw [div_le_iff₀ (by norm_num)]; linarith
      subst hb
      have h5 := cluster_slope_four hc.sph b1 hC
      have h6 := (cluster_pos t hc.sph.a0 b1 t.b_le (by linarith) h5).2
        (by simpa [SideOf] using hc.hs)
      rw [triF_swap23] at h6
      exact absurd hc.neg (not_le.2 h6)

/-- Infeasible leaves. -/
theorem k0_false (h : Ctx lam side surf P Y Z a b c A B C) {q : ℕ}
    (hk : k0 lam side surf (aG lam surf P Y q) (bG surf Y q) (CG surf Z q)
      (SaG lam P (aG lam surf P Y q)) (SbG lam (bG surf Y q)) = true) : False := by
  have hc := h.cand
  have hs := hc.sph
  have hp := pi_pos
  have ga (hl : lam = false) : InG P a := (h.hP0 hl).g hs.a1.le
  have gb (hs' : surf ≠ 3) : InG Y b := (h.hY hs').g hs.b1.le
  have gC (hs' : surf ≠ 2) : InG Z C := (h.hZ hs').g hs.C1.le
  simp only [k0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ble_iff, beq_iff,
    or_assoc] at hk
  rcases hk with ⟨⟨hl, h1⟩, h2⟩ | ⟨⟨hl, h1⟩, h2⟩ | ⟨hg, hk⟩
  · subst hl
    have h3 : a < b := by rcases h1 with rfl | rfl <;> exact hc.shp.1
    have h4 : bG surf Y q = Y := by rcases h1 with rfl | rfl <;> rfl
    rw [h4] at h2
    have h5 : surf ≠ 3 := by omega
    have := (ga rfl).1
    have := (gb h5).2
    have := rad_mono (show Y.hi ≤ P.lo from h2)
    linarith
  · subst hl
    have h3 := rad_mono (show 4096 ≤ P.lo from h2)
    rw [rad_half] at h3
    linarith [(ga rfl).1, hc.a_lt]
  -- the ranges of `a`, `b`, `C`
  have h3 : surf ≠ 3 := by omega
  have h2 : surf ≠ 2 := by omega
  have eb : bG surf Y q = Y := by
    rcases hc.cases with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
  have eC : CG surf Z q = Z := by
    rcases hc.cases with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
  have Ga : InG (aG lam surf P Y q) a := by
    rcases hg with rfl | ⟨hl, -⟩
    · have hl := h.l1 rfl
      subst hl
      change InG Y a
      rw [hc.shp.1]; exact gb h3
    · subst hl; exact ga rfl
  have Gb := gb h3
  have GC := gC h2
  rw [eb, eC] at hk
  have S := scal_of (lam := lam) (P := P) hs.sb (fun _ => Ga) Gb h.hP1
  have cs := csG_sound hs Ga Gb GC
  have hcs := hc.hs
  have hbl := hc.b_le
  have s0 := S.s0
  have cosc (h4 : surf ≠ 4) : cos c ≤ cos b ∧ -cos b ≤ cos c := by
    obtain ⟨g1, g2⟩ := hc.b_le_c h4
    refine ⟨cos_le_cos_of_nonneg_of_le_pi hs.b0.le hs.c1.le g1, ?_⟩
    rw [← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hs.c0.le (by linarith [hs.b0]) g2
  rcases hk with ⟨h1, hk⟩ | ⟨h1, hk | hk⟩ | ⟨rfl, hk⟩ | hk | ⟨h4, hk⟩
  · cases side
    · simp only [SideOf, Bool.false_eq_true, ite_false] at hcs
      have := cs.nonpos hk
      have := cos_pos_of_mem_Ioo ⟨by linarith [hs.c0], hcs⟩
      linarith
    · simp only [SideOf, ite_true] at hcs
      have := cs.nonneg hk
      have := cos_neg_of_pi_div_two_lt_of_lt hcs (by linarith [hs.c1])
      linarith
  · have := (cs.sub (cosG_sound Gb)).pos (by
      simp only [Iv.sub]; exact hk)
    linarith [(cosc (by omega)).1]
  · have h5 := pos_iff.1 hk
    rw [isub_eq, ineg_eq] at h5
    have h6 : ((csG (aG lam surf P Y q) Y Z).hi : ℝ) < -((cosG Y).hi : ℝ) := by
      exact_mod_cast (by omega : (csG (aG lam surf P Y q) Y Z).hi < -(cosG Y).hi)
    have h7 := (inI_iff.1 cs).2
    have h8 := (inI_iff.1 (cosG_sound Gb)).2
    linarith [(cosc (by omega)).2]
  · have := (cs.sub (cosG_sound Ga)).pos (by
      simp only [Iv.sub]; exact hk)
    linarith [cos_le_cos_of_nonneg_of_le_pi hs.a0.le hs.c1.le (hc.ord4 rfl)]
  · have h5 := (nG_sound (cosG_sound Ga) (cosG_sound Gb) S.ha S.hb (cosG_sound GC)).neg_of_hi hk
    have e : sin b / scl lam b * cos a - cos b * (sin a / scl lam b * cos C) =
        sin c * cos A / scl lam b := by rw [hs.five]; ring
    rw [e] at h5
    have := div_pos (mul_pos hs.sc hc.cos_A_pos) s0
    linarith
  · have h4' : surf ≠ 4 := fun h => by rw [h] at h4; cases h4
    have h5 := (nG_sound (cosG_sound Gb) (cosG_sound Ga) S.hb S.ha (cosG_sound GC)).neg_of_hi hk
    have e : sin a / scl lam b * cos b - cos a * (sin b / scl lam b * cos C) =
        sin c * cos B / scl lam b := by rw [hs.swap12.five]; ring
    rw [e] at h5
    have := div_pos (mul_pos hs.sc (hc.cos_B_pos h4')) s0
    linarith

/-- **The enclosures of all sides and angles.** -/
theorem enc_of (h : Ctx lam side surf P Y Z a b c A B C) {q : ℕ}
    (hk : kX lam side surf (boxG lam surf P Y Z q) (SaG lam P (aG lam surf P Y q))
      (SbG lam (bG surf Y q)) = true) : Enc (boxG lam surf P Y Z q) a b c A B C := by
  have hc := h.cand
  have hs := hc.sph
  obtain ⟨X, hX⟩ : ∃ X, X = boxG lam surf P Y Z q := ⟨_, rfl⟩
  have xa : aG lam surf P Y q = X.a := by rw [hX]; rfl
  have xb : bG surf Y q = X.b := by rw [hX]; rfl
  rw [← hX, xa, xb] at hk
  rw [← hX]
  simp only [kX, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨kkA, kkB⟩, kke⟩, kkc⟩ := hk
  -- the side `b`
  have hb : InW X.b (cu b) := by
    rcases eq_or_ne surf 3 with rfl | h3
    · have hl := h.lam_false (.inl rfl)
      subst hl
      have e := hc.shp.2.2.1
      subst e
      have Ga : InG X.a a := by rw [hX]; exact (h.hP0 rfl).g hs.a1.le
      have GC : InG X.C C := by rw [hX]; exact (h.hZ (by norm_num)).g hs.C1.le
      exact inW_of_rad (ke_three hs hc.shp.2.1 (cosG_sound Ga) (sinG_sound Ga) (cosG_sound GC) kke)
    · have e : X.b = Y := by
        rw [hX]; rcases hc.cases with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
      rw [e]; exact h.hY h3
  have Gb := hb.g hs.b1.le
  -- the side `a`
  have ha : InW X.a (cu a) := by
    cases lam
    · rw [hX]; exact h.hP0 rfl
    · rcases eq_or_ne surf 1 with rfl | h1
      · have e : X.a = Y := by rw [hX]; rfl
        rw [e, hc.shp.1]; exact h.hY (by norm_num)
      · have S := scal_of (lam := true) (P := P) (Xa := X.a) hs.sb (fun h => absurd h (by simp)) Gb
          h.hP1
        exact inW_of_rad (ke_lam hs hc.a_lt.le (by have := h.l2 rfl; omega) S (sinG_sound Gb)
          kke).1
  have Ga := ha.g hs.a1.le
  have S := scal_of (lam := lam) (P := P) hs.sb (fun _ => Ga) Gb h.hP1
  -- the angle `C`
  have hC : InW X.C (cu C) := by
    rcases eq_or_ne surf 2 with rfl | h2
    · obtain ⟨e1, e2, e3, e4⟩ := hc.angle_two
      have hs' := hs
      rw [e1, e2] at hs'
      exact inW_of_rad (kB_two hs' e3 e4 S (cosG_sound Ga) (cosG_sound Gb) kkB)
    · have e : X.C = Z := by
        rw [hX]; rcases hc.cases with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
      rw [e]; exact h.hZ h2
  have GC := hC.g hs.C1.le
  have hA : InW X.A (cu A) := inW_of_rad (kA_sound hs Ga hc.a_lt.le hc.A_lt S (cosG_sound Ga)
    (cosG_sound Gb) (cosG_sound GC) (sinG_sound GC) kkA)
  refine ⟨ha, hb, ?_, hA, ?_, hC⟩
  · by_cases h23 : surf = 0 ∨ surf = 1 ∨ surf = 4
    · exact inW_of_rad (kc_sound hc h23 Ga Gb (csG_sound hs Ga Gb GC) kkc)
    · have : surf = 2 ∨ surf = 3 := by have := hc.cases; omega
      rcases this with rfl | rfl
      · have e : X.c = X.b := by rw [hX]; rfl
        rw [e, hc.shp.2.2.1]; exact hb
      · have e : X.c = refl X.b := by rw [hX]; rfl
        rw [e, hc.shp.2.2.1, cu_sub, cu_pi]
        exact hb.refl (by rw [← cu_pi]; exact cu_lt.2 hs.b1)
  · by_cases h12 : surf = 0 ∨ surf = 3 ∨ surf = 4
    · exact inW_of_rad (kB_sound hs Gb h12 hc.B_range S (cosG_sound Ga) (cosG_sound GC)
        (sinG_sound GC) kkB)
    · have : surf = 1 ∨ surf = 2 := by have := hc.cases; omega
      rcases this with rfl | rfl
      · have e : X.B = X.A := by rw [hX]; rfl
        have e2 : B = A := by rw [hs.A_eq, hs.B_eq, hc.shp.1]
        rw [e, e2]; exact hA
      · have e : X.B = X.C := by rw [hX]; rfl
        rw [e, hc.angle_two.2.1]; exact hC

end Kinds

end FejesToth.Chk
