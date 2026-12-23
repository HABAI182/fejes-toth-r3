module

public import FejesToth.EqualityTriples

/-!
# Continuity of the kernel on the sphere

The dihedral angle is discontinuous at `y = ±x` and jumps to its supplement across `y ⟂ x`.  The
kernel itself is jointly continuous on `S² × S² × S²`, because `cellK` does not depend on the angle
at `α = 0` and is invariant under `Δ ↦ π - Δ` at `α = π / 2`.
-/

@[expose] public section

open Filter Topology

namespace FejesToth

private lemma sg_cases (t : ℝ) : sg t = 1 ∨ sg t = -1 := by
  unfold sg; split_ifs <;> simp

/-- Along an ultrafilter the sign of a convergent function stabilises, to the sign of the limit
unless the limit is zero. -/
private lemma sg_limit {Y : Type*} (g : Ultrafilter Y) {f : Y → ℝ} {c : ℝ}
    (hf : Tendsto f g (𝓝 c)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ᶠ p in g, sg (f p) = s) ∧ (s = sg c ∨ c = 0) := by
  have hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ p in g, sg (f p) = s := by
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun p => sg_cases (f p)) with h | h
    exacts [⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
  obtain ⟨s, hs1, hs2⟩ := hs
  refine ⟨s, hs1, hs2, ?_⟩
  rcases lt_trichotomy c 0 with hc | hc | hc
  · left
    obtain ⟨p, hp1, hp2⟩ := (hs2.and (hf.eventually_lt_const hc)).exists
    rw [← hp1, sg, sg, ite_eq_right (not_le.2 hp2), ite_eq_right (not_le.2 hc)]
  · exact Or.inr hc
  · left
    obtain ⟨p, hp1, hp2⟩ := (hs2.and (hf.eventually_const_lt hc)).exists
    rw [← hp1, sg, sg, ite_eq_left hp2.le, ite_eq_left hc.le]

/-- The defining equation of the dihedral angle, with the signs isolated. -/
private lemma cos_dihedral {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    Real.cos (dihedral x y z) * (Real.sin (lineAngle x y) * Real.sin (lineAngle x z)) =
      sg (inner ℝ x y) * sg (inner ℝ x z) * (inner ℝ y z - inner ℝ x y * inner ℝ x z) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (proj x y) (proj x z)
  rwa [norm_proj hx hy, norm_proj hx hz, inner_proj_proj hx] at h

private lemma sin_pos_of_side_ne {x y : E3} (h : side x y ≠ 0) : 0 < Real.sin (lineAngle x y) := by
  have h0 : lineAngle x y ≠ 0 := fun h' => h (by rw [side, h', zero_div])
  exact Real.sin_pos_of_pos_of_lt_pi ((lineAngle_nonneg x y).lt_of_ne' h0)
    (by linarith [lineAngle_le x y, Real.pi_pos])

/-- Two limits of the dihedral angle give the same kernel value. -/
private lemma cellK_eq_of_cos {a b d d₀ s : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 8)
    (hd₀ : d₀ ∈ Set.Icc (0 : ℝ) 8) (hs : s = 1 ∨ s = -1)
    (hc : Real.cos (Real.pi / 8 * d) = s * Real.cos (Real.pi / 8 * d₀))
    (h4 : s = -1 → a = 4 ∨ b = 4) : cellK a b d = cellK a b d₀ := by
  have hpi := Real.pi_pos
  have mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 8) : Real.pi / 8 * t ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg (by positivity) ht.1, by nlinarith [ht.2]⟩
  have cancel {t u : ℝ} (h : Real.pi / 8 * t = Real.pi / 8 * u) : t = u :=
    mul_left_cancel₀ (by positivity) h
  rcases hs with rfl | rfl
  · rw [one_mul] at hc
    rw [cancel (Real.injOn_cos (mem hd) (mem hd₀) hc)]
  · have hd' : 8 - d₀ ∈ Set.Icc (0 : ℝ) 8 := ⟨by linarith [hd₀.2], by linarith [hd₀.1]⟩
    have e : Real.pi / 8 * (8 - d₀) = Real.pi - Real.pi / 8 * d₀ := by ring
    have hc' : Real.cos (Real.pi / 8 * d) = Real.cos (Real.pi / 8 * (8 - d₀)) := by
      rw [hc, e, Real.cos_pi_sub]; ring
    rw [cancel (Real.injOn_cos (mem hd) (mem hd') hc')]
    rcases h4 rfl with rfl | rfl
    · exact cellK_four_left b d₀
    · rw [cellK_comm, cellK_four_left, cellK_comm]

/-- **Joint continuity of the kernel** on the sphere. -/
theorem continuous_kernel : Continuous fun p : S2 × S2 × S2 => kernel p.1 p.2.1 p.2.2 := by
  have cx : Continuous fun p : S2 × S2 × S2 => (p.1 : E3) :=
    continuous_subtype_val.comp continuous_fst
  have cy : Continuous fun p : S2 × S2 × S2 => (p.2.1 : E3) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cz : Continuous fun p : S2 × S2 × S2 => (p.2.2 : E3) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have cA : Continuous fun p : S2 × S2 × S2 => lineAngle (p.1 : E3) (p.2.1 : E3) := by
    have h := (continuous_lineAngle (d := 3)).comp (cx.prodMk cy)
    exact h
  have cB : Continuous fun p : S2 × S2 × S2 => lineAngle (p.1 : E3) (p.2.2 : E3) := by
    have h := (continuous_lineAngle (d := 3)).comp (cx.prodMk cz)
    exact h
  have hn (v : S2) : ‖(v : E3)‖ = 1 := by simp
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro g hg
  let D : S2 × S2 × S2 → ℝ := fun p => dihedral p.1 p.2.1 p.2.2 / (Real.pi / 8)
  have hD (p : S2 × S2 × S2) : D p ∈ Set.Icc (0 : ℝ) 8 := dihedral_mem _ _ _
  obtain ⟨d, hd, hlim⟩ : ∃ d ∈ Set.Icc (0 : ℝ) 8, Tendsto D g (𝓝 d) :=
    isCompact_Icc.ultrafilter_le_nhds' (g.map D) (by
      rw [Ultrafilter.mem_map]; exact Filter.univ_mem' hD)
  have lim {f : S2 × S2 × S2 → ℝ} (hf : Continuous f) : Tendsto f g (𝓝 (f p₀)) :=
    (hf.tendsto p₀).mono_left hg
  have lA := lim (cA.div_const (Real.pi / 8))
  have lB := lim (cB.div_const (Real.pi / 8))
  have hK : Tendsto (fun p : S2 × S2 × S2 => kernel p.1 p.2.1 p.2.2) g
      (𝓝 (cellK (side p₀.1 p₀.2.1) (side p₀.1 p₀.2.2) d)) := by
    have h := (continuous_cellK.tendsto (side p₀.1 p₀.2.1, side p₀.1 p₀.2.2, d)).comp
      (lA.prodMk_nhds (lB.prodMk_nhds hlim))
    exact h
  have key : cellK (side p₀.1 p₀.2.1) (side p₀.1 p₀.2.2) d =
      cellK (side p₀.1 p₀.2.1) (side p₀.1 p₀.2.2) (D p₀) := by
    by_cases hA : side (p₀.1 : E3) p₀.2.1 = 0
    · rw [hA]; exact cellK_zero_left _ hd.1 hd.2 (hD p₀).1 (hD p₀).2
    by_cases hB : side (p₀.1 : E3) p₀.2.2 = 0
    · rw [hB, cellK_comm, cellK_comm _ 0]
      exact cellK_zero_left _ hd.1 hd.2 (hD p₀).1 (hD p₀).2
    obtain ⟨s, hs, hs1, hs2⟩ := sg_limit g (lim (cx.inner cy))
    obtain ⟨t, ht, ht1, ht2⟩ := sg_limit g (lim (cx.inner cz))
    have hpi : Real.pi / 8 ≠ 0 := by positivity
    have eD (p : S2 × S2 × S2) : dihedral p.1 p.2.1 p.2.2 = Real.pi / 8 * D p := by
      simp only [D]; field_simp
    -- pass to the limit in the defining equation
    have l1 : Tendsto (fun p : S2 × S2 × S2 => Real.cos (Real.pi / 8 * D p) *
        (Real.sin (lineAngle (p.1 : E3) p.2.1) * Real.sin (lineAngle (p.1 : E3) p.2.2))) g
        (𝓝 (Real.cos (Real.pi / 8 * d) * (Real.sin (lineAngle (p₀.1 : E3) p₀.2.1) *
          Real.sin (lineAngle (p₀.1 : E3) p₀.2.2)))) :=
      ((Real.continuous_cos.tendsto _).comp (hlim.const_mul _)).mul
        (lim ((Real.continuous_sin.comp cA).mul (Real.continuous_sin.comp cB)))
    have l2 : Tendsto (fun p : S2 × S2 × S2 => s * t * ((inner ℝ (p.2.1 : E3) (p.2.2 : E3) : ℝ) -
        inner ℝ (p.1 : E3) (p.2.1 : E3) * inner ℝ (p.1 : E3) (p.2.2 : E3))) g
        (𝓝 (s * t * ((inner ℝ (p₀.2.1 : E3) (p₀.2.2 : E3) : ℝ) -
          inner ℝ (p₀.1 : E3) (p₀.2.1 : E3) * inner ℝ (p₀.1 : E3) (p₀.2.2 : E3)))) :=
      (lim ((cy.inner cz).sub ((cx.inner cy).mul (cx.inner cz)))).const_mul (s * t)
    have e1 := tendsto_nhds_unique (l1.congr' (by
      filter_upwards [hs1, ht1] with p h1 h2
      rw [← eD, cos_dihedral (hn _) (hn _) (hn _), h1, h2])) l2
    have e2 := cos_dihedral (hn p₀.1) (hn p₀.2.1) (hn p₀.2.2)
    rw [eD] at e2
    have hpos : Real.sin (lineAngle (p₀.1 : E3) p₀.2.1) *
        Real.sin (lineAngle (p₀.1 : E3) p₀.2.2) ≠ 0 :=
      (mul_pos (sin_pos_of_side_ne hA) (sin_pos_of_side_ne hB)).ne'
    set s₀ := sg (inner ℝ (p₀.1 : E3) (p₀.2.1 : E3)) with hs₀
    set t₀ := sg (inner ℝ (p₀.1 : E3) (p₀.2.2 : E3)) with ht₀
    have hs₀' : s₀ = 1 ∨ s₀ = -1 := sg_cases _
    have ht₀' : t₀ = 1 ∨ t₀ = -1 := sg_cases _
    refine cellK_eq_of_cos (s := s * t * (s₀ * t₀)) hd (hD p₀) ?_ ?_ ?_
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hs₀' with h | h <;>
        rcases ht₀' with h' | h' <;> rw [h, h'] <;> norm_num
    · refine mul_right_cancel₀ hpos ?_
      rw [e1, mul_assoc (s * t * (s₀ * t₀)), e2]
      have hs2 : s₀ * s₀ = 1 := by rcases hs₀' with h | h <;> rw [h] <;> norm_num
      have ht2 : t₀ * t₀ = 1 := by rcases ht₀' with h | h <;> rw [h] <;> norm_num
      linear_combination (-(s * t * (inner ℝ (p₀.2.1 : E3) (p₀.2.2 : E3) -
        inner ℝ (p₀.1 : E3) (p₀.2.1 : E3) * inner ℝ (p₀.1 : E3) (p₀.2.2 : E3)))) *
          (t₀ * t₀ * hs2 + ht2)
    · intro hneg
      rcases hs2 with h1 | h1
      · rcases ht2 with h2 | h2
        · exfalso
          rw [h1, h2] at hneg
          have : (s₀ * t₀) * (s₀ * t₀) = -1 := hneg
          nlinarith [mul_self_nonneg (s₀ * t₀)]
        · exact Or.inr (side_eq_four h2)
      · exact Or.inl (side_eq_four h1)
  rw [key] at hK
  exact hK

end FejesToth
