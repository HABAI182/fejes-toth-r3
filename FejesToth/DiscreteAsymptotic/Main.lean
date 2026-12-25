module

public import FejesToth.DiscreteAsymptotic.CaseNonCross
public import FejesToth.DiscreteAsymptotic.CaseNearFrame

/-!
# The discrete bound for all large numbers of lines

There is `M₀` such that for every `M ≥ M₀`, with or without `3 ∣ M`, the ordered angle sum of `M`
lines in `ℝ³` is at most `π ⌊M ^ 2 / 3⌋`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

/-- **The discrete bound for all large `M`**, ordered pairs. -/
theorem target_discrete_large_M : ∃ M₀ : ℕ, ∀ (M : ℕ) (x : Fin M → Sphere2), M₀ ≤ M →
    ∑ i : Fin M, ∑ j : Fin M,
      lineAngle (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3)) ≤
        Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  by_contra! hcon
  have hbad : ∀ M₀ : ℕ, ∃ M, M₀ ≤ M ∧ ∃ x : Fin M → Sphere2, Violates x := fun M₀ => by
    obtain ⟨M, x, h1, h2⟩ := hcon M₀
    exact ⟨M, h1, x, h2⟩
  obtain ⟨M, hM, x, l, μ, hl, hn, hx, hlim, h | h⟩ := violating_structure hbad
  · obtain ⟨b, hb, hnear⟩ := h
    obtain ⟨n, h1⟩ := (cross_limit hl hn hb hlim hnear).exists
    exact h1 (hx n)
  · obtain ⟨e, he, hp, hq, ⟨J, hJ, hinv⟩, hmax, hnear⟩ := h
    obtain ⟨n, h1⟩ := (noncross_limit ⟨he, hp, hq, hJ, hinv, hmax⟩ hlim hnear).exists
    exact h1 (hx n)

/-- **The discrete bound for all large `M`**, unordered pairs. -/
theorem target_discrete_pairs_large_M : ∃ M₀ : ℕ, ∀ (M : ℕ) (x : Fin M → Sphere2), M₀ ≤ M →
    ∑ p : Fin M × Fin M with p.1 < p.2,
      lineAngle (x p.1 : EuclideanSpace ℝ (Fin 3)) (x p.2 : EuclideanSpace ℝ (Fin 3)) ≤
        Real.pi / 2 * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  obtain ⟨M₀, h⟩ := target_discrete_large_M
  refine ⟨M₀, fun M x hM => pairs_of_ordered (fun a => (x a : E3)) (fun a => norm_coe _) ?_⟩
  have := h M x hM
  linarith

end FejesToth.Discrete
