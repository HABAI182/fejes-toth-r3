module

public import FejesToth.DiscreteAsymptotic.Landscape

/-!
# Crosses and non-crosses

The maximum set of the potential of a frame mixture. Either the mixture is a cross, carried by three
orthogonal lines of mass `1 / 3`, and the potential is `π / 3` only on the three coordinate great
circles; or the potential is `π / 3` only on the axis and its equator.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- An orthonormal triple as a basis. -/
lemma exists_basis3 {e y w : E3} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (h1 : (inner ℝ e y : ℝ) = 0) (h2 : (inner ℝ e w : ℝ) = 0) (h3 : (inner ℝ y w : ℝ) = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = e ∧ b 1 = y ∧ b 2 = w := by
  have hon : Orthonormal ℝ ![e, y, w] := by
    constructor
    · intro i; fin_cases i <;> simp [he, hy, hw]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  let B := basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hB : ⇑B = ![e, y, w] := coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hb : ⇑(B.toOrthonormalBasis (by rw [hB]; exact hon)) = ![e, y, w] := by simp [hB]
  exact ⟨B.toOrthonormalBasis (by rw [hB]; exact hon), by rw [hb]; rfl, by rw [hb]; rfl,
    by rw [hb]; rfl⟩

/-- A unit vector orthogonal to two members of an orthonormal triple is the third, up to sign. -/
lemma eq_or_neg_of_perp {e y w x : E3} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (h1 : (inner ℝ e y : ℝ) = 0) (h2 : (inner ℝ e w : ℝ) = 0) (h3 : (inner ℝ y w : ℝ) = 0)
    (hx : ‖x‖ = 1) (hxe : (inner ℝ x e : ℝ) = 0) (hxy : (inner ℝ x y : ℝ) = 0) :
    x = w ∨ x = -w := by
  have h := parseval3 he hy hw h1 h2 h3 x
  rw [hxe, hxy, hx] at h
  have h4 : (inner ℝ x w - 1 : ℝ) * (inner ℝ x w + 1) = 0 := by linear_combination h
  have h4' : (inner ℝ x w : ℝ) = 1 ∨ (inner ℝ x w : ℝ) = -1 :=
    (mul_eq_zero.1 h4).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
  rcases h4' with h5 | h5
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx hw).1 h5)
  · refine Or.inr ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx (by rwa [norm_neg])).1 ?_)
    rw [inner_neg_right, h5, neg_neg]

/-- **Dichotomy** for the maximum set of the potential of a frame mixture. -/
theorem mixture_dichotomy {μ : Measure S2} [IsProbabilityMeasure μ] (h : IsFrameMixture μ) :
    (∃ b : OrthonormalBasis (Fin 3) ℝ E3, (∀ i, μ.real (poles (b i)) = 1 / 3) ∧
      ∀ x : E3, ‖x‖ = 1 → potential μ x = Real.pi / 3 → ∃ i, (inner ℝ (b i) x : ℝ) = 0) ∨
    (∃ e : E3, ‖e‖ = 1 ∧ μ.real (poles e) = 1 / 3 ∧ μ.real (equator e) = 2 / 3 ∧
      (∃ J : E3 ≃ₗᵢ[ℝ] E3, IsQuarterTurn e J ∧ ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
        μ (equator e ∩ {v | J (v : E3) ∈ A}) = μ (equator e ∩ {v | (v : E3) ∈ A})) ∧
      ∀ x : E3, ‖x‖ = 1 → potential μ x = Real.pi / 3 →
        x = e ∨ x = -e ∨ (inner ℝ e x : ℝ) = 0) := by
  obtain ⟨e, he, hp, hq, J, hJ, hinv⟩ := h
  by_cases hc : ∀ x : E3, ‖x‖ = 1 → potential μ x = Real.pi / 3 →
      x = e ∨ x = -e ∨ (inner ℝ e x : ℝ) = 0
  · exact Or.inr ⟨e, he, hp, hq, ⟨J, hJ, hinv⟩, hc⟩
  left
  push Not at hc
  obtain ⟨x, hx, hU, hx1, hx2, hx3⟩ := hc
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set c : ℝ := inner ℝ e x with hcdef
  set p : E3 := x - c • e with hpdef
  have hpe : (inner ℝ e p : ℝ) = 0 := by
    rw [hpdef, inner_sub_right, real_inner_smul_right, hee, ← hcdef]; ring
  have hp0 : p ≠ 0 := by
    intro h0
    have hxc : x = c • e := sub_eq_zero.1 h0
    have h1 : |c| = 1 := by
      have := congrArg norm hxc
      rwa [norm_smul, he, mul_one, hx, Real.norm_eq_abs, eq_comm] at this
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2
    · exact hx1 (by rw [hxc, h2, one_smul])
    · exact hx2 (by rw [hxc, h2, neg_one_smul])
  set w : E3 := (‖p‖)⁻¹ • p with hwdef
  have hw : ‖w‖ = 1 := by
    rw [hwdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
  have hew : (inner ℝ e w : ℝ) = 0 := by rw [hwdef, real_inner_smul_right, hpe, mul_zero]
  set v : E3 := J w with hvdef
  have hv : ‖v‖ = 1 := by rw [hvdef, J.norm_map, hw]
  have hJe {y : E3} (hy : (inner ℝ e y : ℝ) = 0) : (inner ℝ e (J y) : ℝ) = 0 := by
    have := J.inner_map_map e y
    rwa [hJ.1, hy] at this
  have hev : (inner ℝ e v : ℝ) = 0 := hJe hew
  have hwv : (inner ℝ w v : ℝ) = 0 := hJ.2 w hew
  -- on the equator, orthogonality to `x` means being `v` up to sign
  have hline {y : E3} (hy : ‖y‖ = 1) (hey : (inner ℝ e y : ℝ) = 0)
      (hxy : (inner ℝ x y : ℝ) = 0) : y = v ∨ y = -v := by
    refine eq_or_neg_of_perp he hw hv hew hev hwv hy (by rw [real_inner_comm, hey]) ?_
    have : (inner ℝ p y : ℝ) = 0 := by
      rw [hpdef, inner_sub_left, real_inner_smul_left, hxy, hey]; ring
    rw [real_inner_comm, hwdef, real_inner_smul_left, this, mul_zero]
  let A : Set E3 := {v, -v}
  have mA : MeasurableSet A := (measurableSet_singleton _).insert _
  have hA : ∀ z ∈ A, -z ∈ A := by
    rintro z (rfl | hz)
    · exact Or.inr rfl
    · rw [mem_singleton_iff.1 hz, neg_neg]; exact Or.inl rfl
  have hae := (potential_le he hp hq hJ hinv hx).2 hU
  rw [ae_restrict_iff' (measurableSet_equator e)] at hae
  let E1 : Set S2 := equator e ∩ {y | (y : E3) ∈ A}
  let E2 : Set S2 := equator e ∩ {y | J (y : E3) ∈ A}
  have m1 : MeasurableSet E1 := (measurableSet_equator e).inter (measurable_subtype_coe mA)
  have m2 : MeasurableSet E2 := (measurableSet_equator e).inter
    ((J.continuous.comp continuous_subtype_val).measurable mA)
  have hdis : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    rintro y ⟨hy, h1⟩ ⟨-, h2⟩
    have h3 := hJ.2 (y : E3) hy
    have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp_all
  have hsame : μ.real E2 = μ.real E1 := by rw [measureReal_def, measureReal_def, hinv A mA hA]
  have hcov : μ.real (equator e) = μ.real (E1 ∪ E2) := by
    refine measureReal_congr ?_
    filter_upwards [hae] with y hy
    constructor
    · intro hye
      rcases hy hye with h0 | h0 | h0
      · exact absurd (by rw [hcdef, real_inner_comm, h0]) hx3
      · exact Or.inl ⟨hye, hline (by simp) hye h0⟩
      · exact Or.inr ⟨hye, hline (by simp) (hJe hye) h0⟩
    · rintro (h0 | h0) <;> exact h0.1
  rw [measureReal_union hdis m2, hsame, hq] at hcov
  have hE1 : μ.real E1 = 1 / 3 := by linarith
  have hPv : poles v = E1 := by
    ext y
    constructor
    · intro hy
      refine ⟨?_, hy⟩
      rcases hy with h0 | h0 <;> simp [equator, h0, hev]
    · exact fun hy => hy.2
  have hPw : poles w = E2 := by
    ext y
    constructor
    · intro hy
      rcases hy with h0 | h0
      · exact ⟨by simp [equator, h0, hew], Or.inl (by rw [h0])⟩
      · exact ⟨by simp [equator, h0, hew], Or.inr (by rw [h0, map_neg]; rfl)⟩
    · rintro ⟨-, h0 | h0⟩
      · exact Or.inl (J.injective h0)
      · exact Or.inr (J.injective (by rw [map_neg]; exact h0))
  obtain ⟨b, b0, b1, b2⟩ := exists_basis3 he hw hv hew hev hwv
  refine ⟨b, fun i => ?_, fun z hz hUz => ?_⟩
  · fin_cases i
    · simpa [b0] using hp
    · simpa [b1, hPw, hsame] using hE1
    · simpa [b2, hPv] using hE1
  · have hz1 := (potential_le he hp hq hJ hinv hz).2 hUz
    rw [ae_restrict_iff' (measurableSet_equator e)] at hz1
    have hpos : μ E1 ≠ 0 := by
      intro h0; rw [measureReal_def, h0] at hE1; norm_num at hE1
    obtain ⟨y, hy1, hy2⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually hz1).exists
    rcases hy2 hy1.1 with h0 | h0 | h0
    · exact ⟨0, by rw [b0, real_inner_comm, h0]⟩
    · refine ⟨2, ?_⟩
      rw [b2, real_inner_comm]
      rcases hy1.2 with h3 | h3
      · rwa [h3] at h0
      · rwa [mem_singleton_iff.1 h3, inner_neg_right, neg_eq_zero] at h0
    · refine ⟨1, ?_⟩
      rw [b1, real_inner_comm]
      have h4 : J (y : E3) = w ∨ J (y : E3) = -w := by
        refine eq_or_neg_of_perp he hv hw hev hew (by rw [real_inner_comm, hwv]) (by simp)
          (by rw [real_inner_comm, hJe hy1.1]) ?_
        have h5 := hJ.2 (y : E3) hy1.1
        rw [real_inner_comm]
        rcases hy1.2 with h3 | h3
        · rw [← h3]; exact h5
        · have h6 : v = -(y : E3) := by rw [mem_singleton_iff.1 h3, neg_neg]
          rw [h6, inner_neg_left, h5, neg_zero]
      rcases h4 with h5 | h5
      · rwa [h5] at h0
      · rwa [h5, inner_neg_right, neg_eq_zero] at h0

end FejesToth.Discrete
