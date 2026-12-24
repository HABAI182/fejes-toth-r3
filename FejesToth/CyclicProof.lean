module

public import FejesToth.CertLeafSound
public import FejesToth.Certs.Cover
public import FejesToth.KernelContinuity
public import FejesToth.EqualitySupport

/-!
# The cyclic inequality

* `region_false`, `no_cand`: the certified regions contain every minimal triangle of deficit at most
  zero, so there is none;
* `cand_false`: a sorted nondegenerate triple at which the deficit is minimal and at most zero gives
  such a triangle;
* `cyclic_inequality`: by compactness the deficit has a minimum, which is therefore nonnegative;
* `strict_cyclic_inequality`: the deficit vanishes only on the equality triples.
-/

@[expose] public section

namespace FejesToth

open Real

namespace Chk

/-- A covered region contains no minimal triangle. -/
theorem region_false {lam side : Bool} {surf : ℕ} {P Y Z : Gv} {a b c A B C : ℝ}
    (hcov : Cov (leaf lam side surf) lam P Y Z) (h : Cand side surf a b c A B C)
    (l1 : surf = 1 → lam = true) (l2 : lam = true → surf = 0 ∨ surf = 1 ∨ surf = 2)
    (hP : Pin lam P (if lam = true then sin a / sin b else cu a))
    (hY : InW Y (if surf = 3 then 0 else cu b)) (hZ : InW Z (if surf = 2 then 0 else cu C)) :
    False := by
  obtain ⟨P', Y', Z', code, hk, h1, h2, h3⟩ := hcov.sound hP hY hZ
  refine leaf_false ⟨h, l1, l2, fun hl => ?_, fun hl => ?_, fun hs => ?_, fun hs => ?_⟩ hk
  · subst hl; simpa [Pin] using h1
  · subst hl; simpa [Pin] using h1
  · rwa [ite_eq_right hs] at h2
  · rwa [ite_eq_right hs] at h3

lemma inW_open {m n : ℕ} {x : ℝ} (h1 : (m : ℝ) < 1024 * x) (h2 : 1024 * x < n) :
    InW ⟨m, n⟩ x := ⟨⟨h1.le, h2.le⟩, fun _ => ⟨fun _ => h1, fun _ => h2⟩⟩

lemma inW_left {m n : ℕ} {x : ℝ} (h0 : ¬1024 ∣ m) (h1 : (m : ℝ) ≤ 1024 * x)
    (h2 : 1024 * x < n) : InW ⟨m, n⟩ x :=
  ⟨⟨h1, h2.le⟩, fun _ => ⟨fun h => absurd h h0, fun _ => h2⟩⟩

lemma inW_pt {n : ℕ} {x : ℝ} (h : 1024 * x = n) : InW ⟨n, n⟩ x :=
  ⟨⟨h.ge, h.le⟩, fun h => absurd h (lt_irrefl _)⟩

/-- **There is no minimal triangle of deficit at most zero.** -/
theorem no_cand {side : Bool} {surf : ℕ} {a b c A B C : ℝ} (h : Cand side surf a b c A B C) :
    False := by
  have hs := h.sph
  have cs := cellShp hs h.shp h.hs
  have p0 : 0 < cu a := cs.x0
  have b0 : 0 < cu b := by rw [← cu_zero]; exact cu_lt.2 hs.b0
  have a4 : cu a < 4 := by rw [← cu_half]; exact cu_lt.2 h.a_lt
  have b4 (h4 : surf ≠ 4) : cu b < 4 := by rw [← cu_half]; exact cu_lt.2 (h.b_lt h4)
  have hab : cu a ≤ cu b := cu_le.2 h.le_ab
  have C0 := cs.C0.1
  have C8 := cs.C0.2
  have qa : InW ⟨0, 4096⟩ (cu a) := inW_open (by push_cast; linarith) (by push_cast; linarith)
  have ratio : InL ⟨0, 1024⟩ (sin a / sin b) := by
    have h1 : sin a / sin b ≤ 1 := (div_le_one hs.sb).2 (sin_mono hs.a0.le h.le_ab h.b_le)
    have h2 : 0 ≤ sin a / sin b := (div_pos hs.sa hs.sb).le
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have third (hsd : side = false) (h4 : surf ≠ 4) : InW ⟨2730, 8192⟩ (cu C) := by
    subst hsd
    have h1 := cu_le.2 (h.isTri_pos.pi_div_three_le hs.a0 h.le_ab (h.b_le_c h4).1)
    have h2 : cu (π / 3) = 8 / 3 := by have := pi_ne_zero; unfold cu; field_simp
    rw [h2] at h1
    exact inW_open (by push_cast; linarith) (by push_cast; linarith)
  have obtuse (hsd : side = true) : 4 < cu C ∧ 2 < cu b := by
    subst hsd
    have hc := h.hs
    simp only [SideOf, ite_true] at hc
    have h1 : cos c < 0 := cos_neg_of_pi_div_two_lt_of_lt hc (by linarith [hs.c1, pi_pos])
    refine ⟨?_, by linarith [cs.sum rfl]⟩
    rw [← cu_half]
    refine cu_lt.2 (half_lt_of_cos hs.C0 (neg_of_mul_neg_right (a := sin a * sin b) ?_
      (mul_pos hs.sa hs.sb).le))
    rw [hs.cosC]
    linarith [mul_nonneg h.cos_a_pos.le h.cos_b_nonneg]
  have full (hsd : side = true) : InW ⟨4096, 8192⟩ (cu C) :=
    inW_open (by push_cast; linarith [(obtuse hsd).1]) (by push_cast; linarith)
  rcases h.cases with rfl | rfl | rfl | rfl | rfl
  · have b4 := b4 (by norm_num)
    cases side
    · rcases lt_or_ge (cu b) (1 / 2) with h1 | h1
      · exact region_false region2 h (by simp) (by simp) ratio
          (inW_open (by push_cast; linarith) (by push_cast; linarith)) (third rfl (by norm_num))
      · exact region_false region0 h (by simp) (by simp) qa
          (inW_left (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (third rfl (by norm_num))
    · obtain ⟨h1, h2⟩ := obtuse rfl
      exact region_false region1 h (by simp) (by simp) qa
        (inW_open (by push_cast; linarith) (by push_cast; linarith))
        (inW_open (by push_cast; linarith) (by push_cast; linarith))
  · have b4 := b4 (by norm_num)
    have one : InL ⟨1024, 1024⟩ (sin a / sin b) := by
      rw [h.shp.1, div_self hs.sb.ne']
      exact ⟨by norm_num, by norm_num⟩
    cases side
    · exact region_false region3 h (by simp) (by simp) one
        (inW_open (by push_cast; linarith) (by push_cast; linarith)) (third rfl (by norm_num))
    · exact region_false region4 h (by simp) (by simp) one
        (inW_open (by push_cast; linarith [(obtuse rfl).2]) (by push_cast; linarith)) (full rfl)
  · have b4 := b4 (by norm_num)
    have hsd := h.shp.2.2.2
    subst hsd
    rcases lt_or_ge (cu b) (1 / 2) with h1 | h1
    · exact region_false region6 h (by simp) (by simp) ratio
        (inW_open (by push_cast; linarith) (by push_cast; linarith)) (inW_pt (by norm_num))
    · exact region_false region5 h (by simp) (by simp) qa
        (inW_left (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
        (inW_pt (by norm_num))
  · have hsd := h.shp.2.2.2
    subst hsd
    exact region_false region7 h (by simp) (by simp) qa (inW_pt (by norm_num)) (full rfl)
  · have hsd := h.side_four
    subst hsd
    have hb := h.shp.2.1
    have h1 : cu C < 4 := by
      have hc := h.hs
      simp only [SideOf, Bool.false_eq_true, ite_false] at hc
      have h5 : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith [hs.c0, pi_pos], hc⟩
      rw [← cu_half]
      refine cu_lt.2 (lt_half_of_cos hs.C1 (pos_of_mul_pos_right (a := sin a * sin b) ?_
        (mul_pos hs.sa hs.sb).le))
      rw [hs.cosC, hb, cos_pi_div_two]; linarith
    refine region_false region8 h (by simp) (by simp) qa (inW_pt ?_)
      (inW_open (by push_cast; linarith) (by push_cast; linarith))
    rw [ite_eq_right (by norm_num), hb, cu_half]; norm_num

end Chk

open Chk

/-- At a right side the sign of a triple is a matter of convention. -/
lemma triF_right (a b A B C : ℝ) :
    triF a b (π / 2) (π - A) (π - B) C = triF a b (π / 2) A B C := by
  have hp := pi_ne_zero
  have e (u D : ℝ) : kernelR u (π / 2) (π - D) = kernelR u (π / 2) D := by
    have h1 : π / 2 / (π / 8) = 4 := by field_simp; norm_num
    have h2 : (π - D) / (π / 8) = 8 - D / (π / 8) := by field_simp
    rw [kernelR, kernelR, h1, h2, cellK_comm, cellK_four_left, cellK_comm]
  rw [triF, triF, e, e]

/-- A sorted, nondegenerate triple is not a minimum of the deficit with value at most zero. -/
theorem cand_false {σ a b c A B C : ℝ} (h : IsTri σ a b c A B C) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hb : b < π / 2) (hA : 0 < A ∧ A < π) (hB : 0 < B ∧ B < π) (hC : 0 < C ∧ C < π)
    (hn : triF a b c A B C ≤ 0)
    (hm : ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → triF a b c A B C ≤ deficit x y z) :
    False := by
  have hb0 := ha.trans_le hab
  have hc0 := hb0.trans_le hbc
  rcases h.c_le.eq_or_lt with rfl | hc
  · -- a right side
    have key {A B : ℝ} (h : IsTri 1 a b (π / 2) A B C) (hA : 0 < A ∧ A < π) (hB : 0 < B ∧ B < π)
        (hn : triF a b (π / 2) A B C ≤ 0) (hm : ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
          triF a b (π / 2) A B C ≤ deficit x y z) : False := by
      rw [← triF_swap23] at hn hm
      exact no_cand (side := false) (surf := 4)
        ⟨(h.sph_pos ha hb0 hc0 hA hB hC).swap23, ⟨hab.trans_lt hb, rfl, rfl⟩, by simpa [SideOf],
          by norm_num, fun _ => hab, hn, hm⟩
    rcases h.sign with rfl | rfl
    · exact key h hA hB hn hm
    · have hA' : 0 < π - A ∧ π - A < π := ⟨by linarith [hA.2], by linarith [hA.1]⟩
      have hB' : 0 < π - B ∧ π - B < π := ⟨by linarith [hB.2], by linarith [hB.1]⟩
      rw [← triF_right] at hn hm
      refine key ⟨.inl rfl, h.a_nonneg, h.b_nonneg, h.c_nonneg, h.a_le, h.b_le, h.c_le, hA'.1.le,
        hB'.1.le, h.C_nonneg, hA'.2.le, hB'.2.le, h.C_le, ?_, ?_, ?_⟩ hA' hB' hn hm
      · have := h.cosA
        rw [cos_pi_div_two] at this ⊢
        rw [cos_pi_sub]; linarith
      · have := h.cosB
        rw [cos_pi_div_two] at this ⊢
        rw [cos_pi_sub]; linarith
      · have := h.cosC
        rw [cos_pi_div_two] at this ⊢
        linarith
  rcases h.sign with rfl | rfl
  · have hS := h.sph_pos ha hb0 hc0 hA hB hC
    have hsd : SideOf false c := by simpa [SideOf]
    rcases hab.eq_or_lt with h1 | h1
    · exact no_cand (side := false) (surf := 1)
        ⟨hS, ⟨h1, hb⟩, hsd, fun _ => by simpa, by norm_num, hn, hm⟩
    · rcases hbc.eq_or_lt with h2 | h2
      · exact no_cand (side := false) (surf := 2)
          ⟨hS, ⟨h1, hb, h2.symm, rfl⟩, hsd, by norm_num, by norm_num, hn, hm⟩
      · exact no_cand (side := false) (surf := 0)
          ⟨hS, ⟨h1, hb, by simpa⟩, hsd, by norm_num, by norm_num, hn, hm⟩
  · have hS := h.sph_neg ha hb0 hc0 hA hB hC
    have hsd : SideOf true (π - c) := by simp only [SideOf, ite_true]; linarith
    have e : triS true a b (π - c) (π - A) (π - B) C = triF a b c A B C := by
      simp [triS]
    rw [← e] at hn hm
    rcases hab.eq_or_lt with h1 | h1
    · exact no_cand (side := true) (surf := 1)
        ⟨hS, ⟨h1, hb⟩, hsd, fun _ => by simp only [ite_true]; linarith, by norm_num, hn, hm⟩
    · rcases hbc.eq_or_lt with h2 | h2
      · exact no_cand (side := true) (surf := 3)
          ⟨hS, ⟨h1, hb, by rw [h2], rfl⟩, hsd, by norm_num, by norm_num, hn, hm⟩
      · exact no_cand (side := true) (surf := 0)
          ⟨hS, ⟨h1, hb, by simpa⟩, hsd, by norm_num, by norm_num, hn, hm⟩

/-- The deficit is minimal at the triple `x, y, z`. -/
def IsMinTriple (x y z : E3) : Prop :=
  ∀ u v w : E3, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → deficit x y z ≤ deficit u v w

private lemma ang_mem {s A : ℝ} (h : s * sin A ≠ 0) (h0 : 0 ≤ A) (h1 : A ≤ π) :
    0 < A ∧ A < π := by
  constructor
  · refine h0.lt_of_ne ?_
    rintro rfl
    simp at h
  · refine h1.lt_of_ne ?_
    rintro rfl
    simp at h

/-- The sorted case of `equality_of_min`. -/
lemma equality_of_sorted {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : IsMinTriple x y z) (hn : deficit x y z ≤ 0) (h1 : lineAngle y z ≤ lineAngle x z)
    (h2 : lineAngle x z ≤ lineAngle x y) : EqualityTriple x y z := by
  by_cases hc : CoplanarTriple x y z
  · exact .inl hc
  by_cases hb : lineAngle x z = π / 2
  · have h3 : lineAngle x y = π / 2 := le_antisymm (lineAngle_le _ _) (hb ▸ h2)
    have z0 {w : E3} (h : lineAngle x w = π / 2) : (inner ℝ x w : ℝ) = 0 := by
      rw [lineAngle, arccos_eq_pi_div_two] at h
      exact abs_eq_zero.1 h
    exact .inr (.inl ⟨z0 h3, z0 hb⟩)
  have t := isTri_of_unit hx hy hz
  have gA := mt (gram_iff hx hy hz).2 hc
  have gB := mt (gram_iff hy hx hz).2 fun h => hc h.swap12
  have gC := mt (gram_iff hz hx hy).2 fun h => hc h.rotate.rotate
  have ha : 0 < lineAngle y z := by
    refine t.a_nonneg.lt_of_ne fun h => gB ?_
    rw [← h]; simp
  unfold IsMinTriple at hm
  rw [deficit_eq_triF] at hn hm
  exact (cand_false t ha h1 h2 (t.b_le.lt_of_ne hb) (ang_mem gA t.A_nonneg t.A_le)
    (ang_mem gB t.B_nonneg t.B_le) (ang_mem gC t.C_nonneg t.C_le) hn hm).elim

lemma EqualityTriple.swap12 {x y z : E3} (h : EqualityTriple x y z) : EqualityTriple y x z := by
  rcases h with h | h | h | h
  · exact .inl h.swap12
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr ⟨h.2, h.1⟩))

lemma EqualityTriple.swap23 {x y z : E3} (h : EqualityTriple x y z) : EqualityTriple x z y := by
  rcases h with h | h | h | h
  · exact .inl h.rotate.swap12
  · exact .inr (.inl ⟨h.2, h.1⟩)
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

lemma IsMinTriple.swap12 {x y z : E3} (h : IsMinTriple x y z) : IsMinTriple y x z :=
  fun u v w a b c => (deficit_swap12 x y z).le.trans (h u v w a b c)

lemma IsMinTriple.swap23 {x y z : E3} (h : IsMinTriple x y z) : IsMinTriple x z y :=
  fun u v w a b c => (deficit_swap23 x y z).le.trans (h u v w a b c)

/-- The case in which `yz` is not longer than `xz`. -/
lemma equality_of_le {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : IsMinTriple x y z) (hn : deficit x y z ≤ 0) (h1 : lineAngle y z ≤ lineAngle x z) :
    EqualityTriple x y z := by
  have cxy := lineAngle_comm x y
  have cxz := lineAngle_comm x z
  have cyz := lineAngle_comm y z
  have n1 := (deficit_swap23 x y z).le.trans hn
  rcases le_total (lineAngle x z) (lineAngle x y) with h2 | h2
  · exact equality_of_sorted hx hy hz hm hn h1 h2
  rcases le_total (lineAngle y z) (lineAngle x y) with h3 | h3
  · exact (equality_of_sorted hx hz hy hm.swap23 n1 (cyz ▸ h3) h2).swap23
  · exact (equality_of_sorted hz hx hy hm.swap23.swap12 ((deficit_swap12 x z y).le.trans n1)
      (cyz ▸ h3) (cxz ▸ cyz ▸ h1)).swap12.swap23

/-- **Equality at a minimum**: a minimum with value at most zero is an equality triple. -/
theorem equality_of_min {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : IsMinTriple x y z) (hn : deficit x y z ≤ 0) : EqualityTriple x y z := by
  rcases le_total (lineAngle y z) (lineAngle x z) with h1 | h1
  · exact equality_of_le hx hy hz hm hn h1
  · exact (equality_of_le hy hx hz hm.swap12 ((deficit_swap12 x y z).le.trans hn) h1).swap12

/-- The deficit vanishes on the equality triples. -/
lemma deficit_of_equality {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : EqualityTriple x y z) : deficit x y z = 0 := by
  rcases h with h | h | h | h
  · exact deficit_coplanar h hx hy hz
  · exact deficit_orthogonal hy hz h.1 h.2
  · rw [← deficit_swap12]; exact deficit_orthogonal hx hz h.1 h.2
  · rw [← deficit_swap23, ← deficit_swap12]; exact deficit_orthogonal hx hy h.1 h.2

/-- The deficit is continuous on triples of points of the sphere. -/
theorem continuous_deficit : Continuous fun p : S2 × S2 × S2 =>
    deficit (p.1 : E3) (p.2.1 : E3) (p.2.2 : E3) := by
  have c1 : Continuous fun p : S2 × S2 × S2 => p.1 := continuous_fst
  have c2 : Continuous fun p : S2 × S2 × S2 => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : S2 × S2 × S2 => p.2.2 := continuous_snd.comp continuous_snd
  have hv : Continuous fun v : S2 => (v : E3) := continuous_subtype_val
  have ang {f g : S2 × S2 × S2 → S2} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p => lineAngle (f p : E3) (g p : E3) := by
    have h := (continuous_lineAngle (d := 3)).comp ((hv.comp hf).prodMk (hv.comp hg))
    exact h
  have ker {f g h : S2 × S2 × S2 → S2} (hf : Continuous f) (hg : Continuous g)
      (hh : Continuous h) : Continuous fun p => kernel (f p : E3) (g p : E3) (h p : E3) := by
    have h := continuous_kernel.comp (hf.prodMk (hg.prodMk hh))
    exact h
  have a1 := ang c1 c2
  have a2 := ang c2 c3
  have a3 := ang c1 c3
  have k1 := ker c1 c2 c3
  have k2 := ker c2 c1 c3
  have k3 := ker c3 c1 c2
  clear ang ker
  unfold deficit
  exact (((continuous_const.sub a1).sub a2).sub a3).sub ((k1.add k2).add k3)

/-- A continuous function on triples of points of the sphere has a minimum. -/
lemma exists_min {F : S2 × S2 × S2 → ℝ} (hF : Continuous F) : ∃ p, ∀ q, F p ≤ F q := by
  have : Nonempty (S2 × S2 × S2) := ⟨(frameS 0, frameS 0, frameS 0)⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  exact ⟨p, fun q => hp (Set.mem_univ q)⟩

/-- The deficit has a minimum on unit vectors. -/
lemma exists_minTriple : ∃ x y z : E3, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ IsMinTriple x y z := by
  obtain ⟨⟨p, q, r⟩, hp⟩ := exists_min continuous_deficit
  refine ⟨p, q, r, norm_S2 p, norm_S2 q, norm_S2 r, fun u v w h1 h2 h3 => ?_⟩
  have hu {u : E3} (h : ‖u‖ = 1) : u ∈ Metric.sphere (0 : E3) 1 := by simp [h]
  have h := hp ((⟨u, hu h1⟩ : S2), (⟨v, hu h2⟩ : S2), (⟨w, hu h3⟩ : S2))
  dsimp only at h
  exact h

/-- **The cyclic inequality.** -/
theorem cyclic_inequality : CyclicInequality := by
  obtain ⟨p, q, r, hp, hq, hr, hm⟩ := exists_minTriple
  intro x y z hx hy hz
  refine le_trans ?_ (hm x y z hx hy hz)
  by_contra hc
  have h0 := not_le.1 hc
  exact h0.ne (deficit_of_equality hp hq hr (equality_of_min hp hq hr hm h0.le))

/-- **The equality case**: the deficit vanishes only on the equality triples. -/
theorem strict_cyclic_inequality : StrictCyclicInequality := fun _ _ _ hx hy hz h =>
  equality_of_min hx hy hz
    (fun u v w h1 h2 h3 => h.le.trans (cyclic_inequality u v w h1 h2 h3)) h.le

end FejesToth
