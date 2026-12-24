module

public import FejesToth.DiscreteAsymptotic.Stability
public import FejesToth.DiscreteAsymptotic.Dichotomy

/-!
# Every point of a large violating family is near the maximum set

`violating_structure` is the reduction of the asymptotic discrete problem: if the bound failed for
arbitrarily large `M`, there would be violating families converging either to a cross, with every
point close to one of three coordinate great circles, or to a mixture that is not a cross, with
every point close to the axis or to its equator.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

/-- A closed set avoiding the maximum set of the limit potential is eventually avoided. -/
lemma eventually_avoid {μ : ProbabilityMeasure Sphere2} (hμ : IsFrameMixture (μ : Measure Sphere2))
    {l : Filter ℕ} {M : ℕ → ℕ} {x : ∀ n, Fin (M n) → Sphere2}
    (h : ∀ δ > 0, ∀ᶠ n in l, ∀ a,
      Real.pi / 3 - δ < potential (μ : Measure Sphere2) (x n a : E3))
    {K : Set Sphere2} (hK : IsClosed K)
    (hne : ∀ v ∈ K, potential (μ : Measure Sphere2) (v : E3) ≠ Real.pi / 3) :
    ∀ᶠ n in l, ∀ a, x n a ∉ K := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · simp
  have hc : Continuous fun v : Sphere2 => potential (μ : Measure Sphere2) (v : E3) :=
    continuous_integral_kernel μ angleC
  obtain ⟨v, hv, hmax⟩ := hK.isCompact.exists_isMaxOn hKn hc.continuousOn
  obtain ⟨e, he, hp, hq, J, hJ, hinv⟩ := hμ
  have hlt := lt_of_le_of_ne (potential_le he hp hq hJ hinv (norm_coe v)).1 (hne v hv)
  filter_upwards [h _ (sub_pos.2 hlt)] with n hn a ha
  have h1 := hn a
  have h2 : potential (μ : Measure Sphere2) (x n a : E3) ≤
      potential (μ : Measure Sphere2) (v : E3) := hmax ha
  linarith

/-- **Structure of violating families.** -/
theorem violating_structure
    (hbad : ∀ M₀ : ℕ, ∃ M, M₀ ≤ M ∧ ∃ x : Fin M → Sphere2, Violates x) :
    ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (x : ∀ n, Fin (M n) → Sphere2) (l : Ultrafilter ℕ)
      (μ : ProbabilityMeasure Sphere2),
      (l : Filter ℕ) ≤ atTop ∧ (∀ n, n ≤ M n) ∧ (∀ n, Violates (x n)) ∧
      Tendsto (fun n => emp (hM n) (x n)) l (𝓝 μ) ∧
      ((∃ b : OrthonormalBasis (Fin 3) ℝ E3,
          (∀ i, (μ : Measure Sphere2).real (poles (b i)) = 1 / 3) ∧
          ∀ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ a, ∃ i, |(inner ℝ (b i) (x n a : E3) : ℝ)| < δ) ∨
        (∃ e : E3, ‖e‖ = 1 ∧ (μ : Measure Sphere2).real (poles e) = 1 / 3 ∧
          (μ : Measure Sphere2).real (equator e) = 2 / 3 ∧
          (∃ J : E3 ≃ₗᵢ[ℝ] E3, IsQuarterTurn e J ∧
            ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
              (μ : Measure Sphere2) (equator e ∩ {v | J (v : E3) ∈ A}) =
                (μ : Measure Sphere2) (equator e ∩ {v | (v : E3) ∈ A})) ∧
          (∀ v : E3, ‖v‖ = 1 → potential (μ : Measure Sphere2) v = Real.pi / 3 →
            v = e ∨ v = -e ∨ (inner ℝ e v : ℝ) = 0) ∧
          ∀ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ a,
            |(inner ℝ e (x n a : E3) : ℝ)| < δ ∨ 1 - δ < |(inner ℝ e (x n a : E3) : ℝ)|)) := by
  obtain ⟨M, hM, x, l, μ, hl, hn, hx, hlim, hμ, hpot⟩ := violating_limit hbad
  refine ⟨M, hM, x, l, μ, hl, hn, hx, hlim, ?_⟩
  have hci (e : E3) : Continuous fun v : Sphere2 => |(inner ℝ e (v : E3) : ℝ)| :=
    (continuous_const.inner continuous_subtype_val).abs
  refine (mixture_dichotomy hμ).imp ?_ ?_
  · rintro ⟨b, hb, hmax⟩
    refine ⟨b, hb, fun δ hδ => ?_⟩
    have hK : IsClosed {v : Sphere2 | ∀ i, δ ≤ |(inner ℝ (b i) (v : E3) : ℝ)|} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hci _)
    filter_upwards [eventually_avoid hμ hpot hK fun v hv heq => by
      obtain ⟨i, hi⟩ := hmax v (norm_coe v) heq
      have := hv i
      rw [hi, abs_zero] at this
      linarith] with n hn a
    have := hn a
    simp only [not_forall, not_le] at this
    exact this
  · rintro ⟨e, he, hp, hq, hJ, hmax⟩
    refine ⟨e, he, hp, hq, hJ, hmax, fun δ hδ => ?_⟩
    have hK : IsClosed {v : Sphere2 | δ ≤ |(inner ℝ e (v : E3) : ℝ)| ∧
        |(inner ℝ e (v : E3) : ℝ)| ≤ 1 - δ} :=
      (isClosed_le continuous_const (hci _)).inter (isClosed_le (hci _) continuous_const)
    have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    filter_upwards [eventually_avoid hμ hpot hK fun v hv heq => by
      obtain ⟨h1, h2⟩ := hv
      rcases hmax v (norm_coe v) heq with h | h | h
      · rw [h, hee, abs_one] at h2; linarith
      · rw [h, inner_neg_right, hee, abs_neg, abs_one] at h2; linarith
      · rw [h, abs_zero] at h1; linarith] with n hn a
    by_contra! hcon
    exact hn a ⟨hcon.1, hcon.2⟩

end FejesToth.Discrete
