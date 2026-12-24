module

public import FejesToth.DiscreteAsymptotic.NonCrossLimit
public import FejesToth.DiscreteAsymptotic.NonCrossFinite

/-!
# Case I: the limit is not a cross

Families converging to a frame mixture that is not a cross, with every point near the axis or near
its equator, eventually satisfy the discrete bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

/-- Points in the boundary layers of finitely many balls. -/
def layer {N : ℕ} (y : Fin N → S2) (r : Fin N → ℝ) (ω : ℝ) : Set S2 :=
  {v | ∃ j, |lineAngle (v : E3) (y j : E3) - r j| ≤ ω}

lemma isClosed_layer {N : ℕ} (y : Fin N → S2) (r : Fin N → ℝ) (ω : ℝ) :
    IsClosed (layer y r ω) := by
  rw [layer, ofPred_exists]
  exact isClosed_iUnion_of_finite fun j => isClosed_le ((continuous_angle continuous_subtype_val
    continuous_const).sub continuous_const).abs continuous_const

lemma exists_layer {N : ℕ} (μ : Measure S2) [IsProbabilityMeasure μ] (y : Fin N → S2)
    (r : Fin N → ℝ) (h0 : ∀ j, μ {v : S2 | lineAngle (v : E3) (y j : E3) = r j} = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ ω, 0 < ω ∧ ω ≤ 1 ∧ μ.real (layer y r ω) < ε := by
  have hs : Antitone fun n : ℕ => layer y r (1 / ((n : ℝ) + 1)) := fun m n hmn v ⟨j, hj⟩ =>
    ⟨j, hj.trans (Nat.one_div_le_one_div hmn)⟩
  have h1 := tendsto_measure_iInter_atTop (μ := μ)
    (fun n : ℕ => (isClosed_layer y r (1 / ((n : ℝ) + 1))).measurableSet.nullMeasurableSet) hs
    ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ n : ℕ, layer y r (1 / ((n : ℝ) + 1)) ⊆
      ⋃ j, {v : S2 | lineAngle (v : E3) (y j : E3) = r j} := by
    intro v hv
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hcon
    have h3 : ∀ᶠ n : ℕ in atTop, ∀ j, 1 / ((n : ℝ) + 1) <
        |lineAngle (v : E3) (y j : E3) - r j| := by
      rw [eventually_all]
      exact fun j => tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        (abs_pos.2 (sub_ne_zero.2 (hcon j)))
    obtain ⟨n, hn⟩ := h3.exists
    obtain ⟨j, hj⟩ := mem_iInter.1 hv n
    exact not_le.2 (hn j) hj
  have h3 : μ (⋂ n : ℕ, layer y r (1 / ((n : ℝ) + 1))) = 0 :=
    measure_mono_null h2 (measure_iUnion_null h0)
  rw [h3] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_,
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn⟩
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]

lemma lineAngle_signs {v w v' w' : E3} (hv : v' = v ∨ v' = -v) (hw : w' = w ∨ w' = -w) :
    lineAngle v' w' = lineAngle v w := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

/-- **Case I.** -/
theorem noncross_limit {l : Filter ℕ} {M : ℕ → ℕ} {hM : ∀ n, 0 < M n}
    {x : ∀ n, Fin (M n) → Sphere2} {μ : ProbabilityMeasure Sphere2} {e : E3} {J : E3 ≃ₗᵢ[ℝ] E3}
    (h : NonCross (μ : Measure Sphere2) e J)
    (hlim : Tendsto (fun n => emp (hM n) (x n)) l (𝓝 μ))
    (hnear : ∀ δ > 0, ∀ᶠ n in l, ∀ a,
      |(inner ℝ e (x n a : E3) : ℝ)| < δ ∨ 1 - δ < |(inner ℝ e (x n a : E3) : ℝ)|) :
    ∀ᶠ n in l, ¬Violates (x n) := by
  classical
  obtain ⟨c0, hc0, hc0', hF⟩ := h.spread
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 100 ∧ 8 * c ≤ c0 :=
    ⟨min (1 / 100) (c0 / 8), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 100 : ℝ) (c0 / 8)]⟩
  obtain ⟨N, y, r, η, hN, hη, hr1, hr2, hr3, hcov⟩ := h.cells (Ω := c / 100) (by positivity)
  obtain ⟨k, hk0, hk1, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ c / 2 ∧ ∀ j,
      (μ : Measure S2).real {v : S2 | lineAngle (v : E3) (y j : E3) ≤ r j} < 1 / 3 - k := by
    have h1 : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ j,
        (μ : Measure S2).real {v : S2 | lineAngle (v : E3) (y j : E3) ≤ r j} < 1 / 3 - k := by
      rw [eventually_all]
      intro j
      have h2 : Tendsto (fun k : ℝ => 1 / 3 - k) (𝓝 0) (𝓝 (1 / 3 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      exact (h2.mono_left nhdsWithin_le_nhds).eventually_const_lt (by linarith [hr2 j])
    have h3 : ∀ᶠ k : ℝ in 𝓝[>] 0, k ∈ Ioo 0 (c / 2) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨k, h4, h5⟩ := (h1.and h3).exists
    exact ⟨k, h5.1, h5.2.le, h4⟩
  obtain ⟨ω, hω0, hω1, hω2⟩ := exists_layer (μ : Measure S2) y r hr3
    (ε := k / 1000) (by positivity)
  set δ := k / 1000 * ω with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ k / 1000 := mul_le_of_le_one_right (by positivity) hω1
  obtain ⟨δ', hδ'0, hδ'1, hδ'2⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ η ∧ δ' ≤ δ ^ 2 / 8 :=
    ⟨min η (δ ^ 2 / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hδ'3 : δ' ≤ δ / 8 := hδ'2.trans (by nlinarith)
  have hci : Continuous fun v : S2 => |(inner ℝ e (v : E3) : ℝ)| :=
    (continuous_const.inner continuous_subtype_val).abs
  have hae := ae_poles_or_equator h.norm (μ := (μ : Measure S2)) (by
    rw [h.poles, h.equator]; norm_num)
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, h.norm, one_pow]
  have m1 : (μ : Measure S2).real {v : S2 | 1 / 2 ≤ |(inner ℝ e (v : E3) : ℝ)|} ≤ 1 / 3 := by
    rw [← h.poles]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae] with v hv (h1 : 1 / 2 ≤ _)
    refine hv.resolve_right fun h2 => ?_
    have h2' : (inner ℝ e (v : E3) : ℝ) = 0 := h2
    rw [h2', abs_zero] at h1; norm_num at h1
  have m2 : (μ : Measure S2).real {v : S2 | |(inner ℝ e (v : E3) : ℝ)| ≤ 1 / 2} ≤ 2 / 3 := by
    rw [← h.equator]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae] with v hv (h1 : _ ≤ 1 / 2)
    refine hv.resolve_left fun h2 => ?_
    rcases h2 with h2 | h2 <;> rw [h2] at h1
    · rw [hee, abs_one] at h1; norm_num at h1
    · rw [inner_neg_right, hee, abs_neg, abs_one] at h1; norm_num at h1
  filter_upwards [hnear δ' hδ'0,
    eventually_card_le hlim (isClosed_le continuous_const hci) (m1.trans_lt (by linarith) :
      _ < 1 / 3 + δ),
    eventually_card_le hlim (isClosed_le hci continuous_const) (m2.trans_lt (by linarith) :
      _ < 2 / 3 + δ),
    eventually_all.2 fun j => eventually_card_le hlim (isClosed_le (continuous_angle
      continuous_subtype_val continuous_const) continuous_const) (hk2 j),
    eventually_card_le hlim (isClosed_layer y r ω) hω2,
    eventually_spread hlim hc] with n F1 F2 F3 F4 F5 F6
  rw [Violates, not_lt]
  have hR : (0 : ℝ) < M n := by exact_mod_cast hM n
  let Z : Finset (Fin (M n)) := Finset.univ.filter fun a => 1 / 2 < |(inner ℝ e (x n a : E3) : ℝ)|
  have hZmem {a} : a ∈ Z ↔ 1 / 2 < |(inner ℝ e (x n a : E3) : ℝ)| := by simp [Z]
  have hZc {a} : a ∈ Zᶜ ↔ |(inner ℝ e (x n a : E3) : ℝ)| ≤ 1 / 2 := by
    rw [Finset.mem_compl, hZmem, not_lt]
  have hkk : k ≤ 1 / 200 := by linarith
  have hZ' {a} (ha : a ∈ Z) : 1 - δ' < |(inner ℝ e (x n a : E3) : ℝ)| :=
    (F1 a).resolve_left fun h1 => by linarith [hZmem.1 ha]
  have hZc' {a} (ha : a ∈ Zᶜ) : |(inner ℝ e (x n a : E3) : ℝ)| < δ' :=
    (F1 a).resolve_right fun h1 => by linarith [hZc.1 ha]
  -- cells
  let S : Fin (M n) → Finset (Fin N) := fun a => Finset.univ.filter fun j =>
    lineAngle (x n a : E3) (y j : E3) < r j
  have hg : ∀ T : Finset (Fin N), ∃ j, T.Nonempty → j ∈ T := fun T => by
    rcases T.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · exact ⟨⟨0, hN⟩, fun h1 => absurd h0 h1.ne_empty⟩
    · exact ⟨j, fun _ => hj⟩
  choose g hg using hg
  have hcell {w} (hw : w ∈ Zᶜ) : lineAngle (x n w : E3) (y (g (S w)) : E3) < r (g (S w)) := by
    obtain ⟨j, hj⟩ := hcov (x n w) ((hZc' hw).le.trans hδ'1)
    exact (Finset.mem_filter.1 (hg (S w) ⟨j, by simpa [S] using hj⟩)).2
  -- signs
  have hsgn : ∀ a, ∃ z : E3, (z = x n a ∨ z = -(x n a : E3)) ∧ (a ∈ Z → 0 ≤ (inner ℝ e z : ℝ)) ∧
      (a ∉ Z → 0 ≤ (inner ℝ z (y (g (S a)) : E3) : ℝ)) := by
    intro a
    by_cases ha : a ∈ Z
    · rcases le_total 0 (inner ℝ e (x n a : E3) : ℝ) with h1 | h1
      · exact ⟨_, Or.inl rfl, fun _ => h1, fun h2 => absurd ha h2⟩
      · exact ⟨_, Or.inr rfl, fun _ => by rw [inner_neg_right]; linarith, fun h2 => absurd ha h2⟩
    · rcases le_total 0 (inner ℝ (x n a : E3) (y (g (S a)) : E3) : ℝ) with h1 | h1
      · exact ⟨_, Or.inl rfl, fun h2 => absurd h2 ha, fun _ => h1⟩
      · exact ⟨_, Or.inr rfl, fun h2 => absurd h2 ha, fun _ => by rw [inner_neg_left]; linarith⟩
  choose z hz hze hzy using hsgn
  have hzn (a) : ‖z a‖ = 1 := by rcases hz a with h1 | h1 <;> rw [h1] <;> simp
  have habs (v : E3) (a) : |(inner ℝ v (z a) : ℝ)| = |(inner ℝ v (x n a : E3) : ℝ)| := by
    rcases hz a with h1 | h1 <;> rw [h1]
    rw [inner_neg_right, abs_neg]
  have hzZ {a} (ha : a ∈ Z) : ‖z a - e‖ ≤ δ / 2 := by
    have h1 := hZ' ha
    rw [← habs, abs_of_nonneg (hze a ha)] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sub_sq_real, hzn, h.norm, real_inner_comm]
    linarith
  have hzz {a b} (ha : a ∈ Z) (hb : b ∈ Z) : ‖z a - z b‖ ≤ δ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (z a) e (z b)
    have h2 := hzZ hb
    rw [norm_sub_rev] at h2
    linarith [hzZ ha]
  have hcardc : ((Zᶜ).card : ℝ) ≤ (2 / 3 + δ) * M n := by
    refine le_trans ?_ F3
    exact_mod_cast Finset.card_le_card fun a ha => by simpa using hZc.1 ha
  have hcard : ((Z.card : ℝ)) + (Zᶜ).card = M n := by
    exact_mod_cast (Finset.card_add_card_compl Z).trans (Fintype.card_fin _)
  have hZ1 : (1 / 3 - δ) * M n ≤ Z.card := by linarith
  have hZ2 : (Z.card : ℝ) ≤ (1 / 3 + δ) * M n := by
    refine le_trans ?_ F2
    exact_mod_cast Finset.card_le_card fun a ha => by simpa using (hZmem.1 ha).le
  have hZn : Z.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Z.card := lt_of_lt_of_le (mul_pos (by linarith) hR) hZ1
    exact_mod_cast this
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image Z
    (fun a => ∑ b ∈ Z, lineAngle (z a) (z b)) hZn
  have key := noncross_finite z hzn Z
    (Finset.univ.filter fun b => x n b ∈ layer y r ω) (fun a => g (S a)) (fun j => (y j : E3))
    (e := z a0) (c := c) (k := k) (δ := δ) (ω := ω) (hzn a0) hc hc1 hk0 hk1 hδ0.le le_rfl hω1
    hmin ?_ (fun a ha b hb => hzz ha hb) ?_ ?_ ?_ ?_ hZ1 hZ2 F5 ?_
  · calc angleSum (x n) = ∑ a, ∑ b, lineAngle (z a) (z b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            (lineAngle_signs (hz a) (hz b)).symm
      _ ≤ _ := key
  · intro a ha
    have h1 := norm_sub_sq_real (z a0) (z a)
    rw [hzn, hzn] at h1
    have h2 : ‖z a0 - z a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith [hzz ha0 ha])
    linarith
  · intro w hw
    have h1 := (hZc' hw).le
    rw [← habs] at h1
    have h2 := abs_real_inner_le_norm (z a0 - e) (z w)
    rw [hzn, mul_one] at h2
    have h3 := hzZ ha0
    have e1 : (inner ℝ (z a0) (z w) : ℝ) = inner ℝ e (z w) + inner ℝ (z a0 - e) (z w) := by
      rw [inner_sub_left]; ring
    rw [e1]
    exact (abs_add_le _ _).trans (by linarith)
  · intro w hw
    have h1 := norm_le_lineAngle (hzn w) (norm_coe (y (g (S w)))) (hzy w (Finset.mem_compl.1 hw))
    rw [lineAngle_signs (hz w) (Or.inl rfl)] at h1
    exact h1.trans ((hcell hw).le.trans (hr1 _))
  · intro a ha b hb
    set v := z a - z b with hv
    have hvn := norm_nonneg v
    have h1 := F6 v
    have h2 := hF v
    have h3 : |(inner ℝ e v : ℝ)| ≤ δ / 2 * ‖v‖ := by
      have h4 : (inner ℝ (z a) (z a) : ℝ) = 1 := by
        rw [real_inner_self_eq_norm_sq, hzn, one_pow]
      have h5 : (inner ℝ (z b) (z b) : ℝ) = 1 := by
        rw [real_inner_self_eq_norm_sq, hzn, one_pow]
      have e1 : (inner ℝ e v : ℝ) =
          -(1 / 2) * (inner ℝ (z a - e) v + inner ℝ (z b - e) v) := by
        rw [hv]; simp only [inner_sub_left, inner_sub_right]
        rw [h4, h5, real_inner_comm (z a) (z b)]; ring
      have h6 := (abs_real_inner_le_norm (z a - e) v).trans
        (mul_le_mul_of_nonneg_right (hzZ ha) hvn)
      have h7 := (abs_real_inner_le_norm (z b - e) v).trans
        (mul_le_mul_of_nonneg_right (hzZ hb) hvn)
      rw [e1, abs_mul]
      have h8 := abs_add_le (inner ℝ (z a - e) v : ℝ) (inner ℝ (z b - e) v)
      norm_num
      linarith
    have h4 : ∑ w ∈ Z, |(inner ℝ v (z w) : ℝ)| ≤ δ * ‖v‖ * M n := by
      have h5 : ∑ w ∈ Z, |(inner ℝ v (z w) : ℝ)| ≤ ∑ w ∈ Z, δ * ‖v‖ := by
        refine Finset.sum_le_sum fun w hw => ?_
        have e1 : (inner ℝ v (z w) : ℝ) = inner ℝ e v + inner ℝ (z w - e) v := by
          rw [real_inner_comm (z w) v, inner_sub_left (z w) e v]; ring
        have h6 := (abs_real_inner_le_norm (z w - e) v).trans
          (mul_le_mul_of_nonneg_right (hzZ hw) hvn)
        rw [e1]
        exact (abs_add_le _ _).trans (by linarith)
      rw [Finset.sum_const, nsmul_eq_mul] at h5
      have h6 : (Z.card : ℝ) ≤ M n := by linarith [Nat.cast_nonneg (α := ℝ) (Zᶜ).card]
      have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ δ * ‖v‖)
      linarith
    have h5 : ∑ w, |(inner ℝ v (x n w : E3) : ℝ)| = ∑ w, |(inner ℝ v (z w) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => (habs v w).symm
    rw [h5, ← Finset.sum_add_sum_compl Z] at h1
    have h6 : (1 / 3 + 2 * c) * ‖v‖ ≤
        ∫ y : S2, |(inner ℝ v (y : E3) : ℝ)| ∂(μ : Measure S2) - c * ‖v‖ := by
      have h7 := mul_le_mul_of_nonneg_right (by linarith : δ + 3 * c ≤ c0) hvn
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hR.le
    have h8 := mul_le_mul_of_nonneg_right (by linarith : δ ≤ c) (mul_nonneg hvn hR.le)
    linarith
  · intro j
    refine le_trans ?_ (F4 j)
    refine Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)
    obtain ⟨hw1, rfl⟩ := Finset.mem_filter.1 hw
    simpa using (hcell hw1).le
  · intro w hw w' hw' hne
    by_contra! hcon
    obtain ⟨hcon1, hcon2⟩ := hcon
    rw [lineAngle_signs (hz w) (hz w')] at hcon2
    have hne' : S w ≠ S w' := fun h1 => hne (by rw [h1])
    have both : ∃ j, |lineAngle (x n w : E3) (y j : E3) - r j| ≤ ω ∧
        |lineAngle (x n w' : E3) (y j : E3) - r j| ≤ ω := by
      have t1 (j) := lineAngle_triangle (norm_coe (x n w)) (norm_coe (x n w')) (norm_coe (y j))
      have t2 (j) := lineAngle_triangle (norm_coe (x n w')) (norm_coe (x n w)) (norm_coe (y j))
      simp_rw [lineAngle_comm (x n w' : E3) (x n w : E3)] at t2
      obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ S w ↔ j ∈ S w') := by
        by_contra! h1; exact hne' (Finset.ext h1)
      refine ⟨j, ?_⟩
      have h1 := t1 j; have h2 := t2 j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [abs_le, abs_le]
      by_cases h3 : lineAngle (x n w : E3) (y j : E3) < r j
      · have h4 : r j ≤ lineAngle (x n w' : E3) (y j : E3) := by
          by_contra! h5; exact hj ⟨fun _ => h5, fun _ => h3⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · have h4 : lineAngle (x n w' : E3) (y j : E3) < r j := by
          by_contra h5; exact hj ⟨fun h6 => absurd h6 h3, fun h6 => absurd h6 h5⟩
        rw [not_lt] at h3
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    obtain ⟨j, h1, h2⟩ := both
    exact hcon1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, h1⟩⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, h2⟩⟩)

end FejesToth.Discrete
