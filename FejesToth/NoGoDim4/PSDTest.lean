module

public import FejesToth.NoGoDim4.FunkHecke

/-!
# Testing a positive semidefinite kernel against a density plus point masses

`psd_test`: for bounded measurable data, `f_μ = ∑ cᵢ f_{uᵢ} - ∫ g(w) f_w dμ(w)` has nonnegative
square norm.  No representing Hilbert space is needed.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.NoGo

variable {X : Type*} {k : X → X → ℝ}

lemma psd_combination (h : IsPSDKernel k) (g : X → ℝ) {n : ℕ} (u : Fin n → X) (c : Fin n → ℝ) :
    IsPSDKernel fun w w' => ∑ i, ∑ j, c i * c j * k (u i) (u j) -
      ∑ i, c i * (g w' * k (u i) w') - ∑ i, c i * (g w * k (u i) w) + g w * (g w' * k w w') := by
  refine ⟨fun w w' => by simp only [h.1 w w']; ring, fun N y d => ?_⟩
  set Q := ∑ i, ∑ j, c i * c j * k (u i) (u j) with hQ
  set L : X → ℝ := fun w => ∑ i, c i * (g w * k (u i) w) with hL
  set D := ∑ a, d a with hD
  have := h.sum_nonneg (Sum.elim u y) (Sum.elim (fun i => D * c i) fun a => -(d a * g (y a)))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] at this
  refine this.trans_eq ?_
  have e1 : ∑ i, ∑ j, D * c i * (D * c j) * k (u i) (u j) = D * D * Q := by
    simp only [hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ b, D * c i * -(d b * g (y b)) * k (u i) (y b) = -(D * ∑ b, d b * L (y b)) := by
    simp only [hL, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ a, ∑ j, -(d a * g (y a)) * (D * c j) * k (y a) (u j) =
      -(D * ∑ b, d b * L (y b)) := by
    simp only [hL, Finset.mul_sum, ← Finset.sum_neg_distrib, h.1 (y _) (u _)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ a, ∑ b, d a * d b * (Q - L (y b) - L (y a) + g (y a) * (g (y b) * k (y a) (y b))) =
      D * D * Q - D * (∑ b, d b * L (y b)) - (∑ b, d b * L (y b)) * D +
        ∑ a, ∑ b, -(d a * g (y a)) * -(d b * g (y b)) * k (y a) (y b) := by
    simp only [hD, Finset.sum_mul_sum]
    rw [Finset.sum_mul]
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3, e4]
  ring

variable [MeasurableSpace X]

/-- Positivity of a bounded measurable kernel on the measure `∑ cᵢ δ_{uᵢ} - g μ`. -/
theorem psd_test (μ : Measure X) [IsProbabilityMeasure μ] (h : IsPSDKernel k)
    (hk : BddMeas fun p : X × X => k p.1 p.2) {g : X → ℝ} (hg : BddMeas g) {n : ℕ}
    (u : Fin n → X) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * k (u i) (u j) - 2 * ∑ i, c i * ∫ w, g w * k (u i) w ∂μ +
      ∫ w, g w * ∫ w', g w' * k w w' ∂μ ∂μ := by
  set Q := ∑ i, ∑ j, c i * c j * k (u i) (u j) with hQ
  set L : X → ℝ := fun w => ∑ i, c i * (g w * k (u i) w) with hL
  have hki (v : X) : BddMeas fun w => k v w := hk.comp measurable_prodMk_left
  have hLb : BddMeas L := BddMeas.sum fun i _ => (hg.mul (hki _)).const_mul _
  have hgk : BddMeas fun p : X × X => g p.1 * (g p.2 * k p.1 p.2) :=
    (hg.comp measurable_fst).mul ((hg.comp measurable_snd).mul hk)
  have hb : BddMeas fun p : X × X => Q - L p.2 - L p.1 + g p.1 * (g p.2 * k p.1 p.2) := by
    have := ((((BddMeas.const Q).add ((hLb.comp measurable_snd).const_mul (-1))).add
      ((hLb.comp measurable_fst).const_mul (-1))).add hgk)
    convert this using 2
    ring
  obtain ⟨hm, B, hB⟩ := hb
  have h1 := integral_nonneg_of_psd
    (k := fun w w' => Q - L w' - L w + g w * (g w' * k w w')) μ hm (fun y z => hB (y, z))
    (psd_combination h g u c)
  refine h1.trans_eq ?_
  have hLi : ∫ w, L w ∂μ = ∑ i, c i * ∫ w, g w * k (u i) w ∂μ := by
    simp only [hL]
    rw [integral_finsetSum _ fun i _ => ((hg.mul (hki _)).const_mul _).integrable _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h2 (w : X) : ∫ w', (Q - L w' - L w + g w * (g w' * k w w')) ∂μ =
      Q - ∫ w, L w ∂μ - L w + g w * ∫ w', g w' * k w w' ∂μ := by
    have i1 := hLb.integrable μ
    have i2 := (hg.mul (hki w)).integrable μ
    have e1 := integral_add (f := fun w' => Q - L w' - L w) (g := fun w' => g w * (g w' * k w w'))
      (((integrable_const _).sub i1).sub (integrable_const _)) (i2.const_mul _)
    have e2 := integral_sub (f := fun w' => Q - L w') (g := fun _ => L w)
      ((integrable_const _).sub i1) (integrable_const _)
    have e3 := integral_sub (f := fun _ => Q) (integrable_const _) i1
    rw [e1, e2, e3, integral_const_mul]
    simp
  have i3 : Integrable (fun w => g w * ∫ w', g w' * k w w' ∂μ) μ := by
    have := (hgk.integrable (μ.prod μ)).integral_prod_left
    simpa only [integral_const_mul] using this
  simp only [h2]
  have e1 := integral_add (f := fun w => Q - ∫ w, L w ∂μ - L w)
    (g := fun w => g w * ∫ w', g w' * k w w' ∂μ)
    ((integrable_const _).sub (hLb.integrable μ)) i3
  have e2 := integral_sub (f := fun _ => Q - ∫ w, L w ∂μ) (integrable_const _) (hLb.integrable μ)
  rw [e1, e2, hLi]
  simp only [integral_const, probReal_univ, one_smul]
  ring

end FejesToth.NoGo
