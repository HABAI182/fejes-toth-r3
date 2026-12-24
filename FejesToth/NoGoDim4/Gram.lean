module

public import FejesToth.PSDKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gram rigidity and finite positive semidefinite sums

Two finite families of vectors with the same Gram matrix differ by a linear isometry.
-/

@[expose] public section

open Module

namespace FejesToth.NoGo

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two finite families with the same Gram matrix are related by a linear isometry. -/
theorem exists_isometry_of_gram {ι : Type*} [Finite ι] (p q : ι → V)
    (h : ∀ i j, inner ℝ (p i) (p j) = inner ℝ (q i) (q j)) :
    ∃ g : V ≃ₗᵢ[ℝ] V, ∀ i, g (p i) = q i := by
  classical
  have := Fintype.ofFinite ι
  let Lp : (ι → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ p
  let Lq : (ι → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ q
  have hn (c : ι → ℝ) : ‖Lp c‖ = ‖Lq c‖ := by
    have : inner ℝ (Lp c) (Lp c) = inner ℝ (Lq c) (Lq c) := by
      simp only [Lp, Lq, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  obtain ⟨s, hs⟩ := Lp.rangeRestrict.exists_rightInverse_of_surjective Lp.range_rangeRestrict
  have hs' (y : LinearMap.range Lp) : Lp (s y) = y := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs y)
    simpa using this
  let T : LinearMap.range Lp →ₗᵢ[ℝ] V :=
    { toLinearMap := Lq ∘ₗ s
      norm_map' := fun y => by
        change ‖Lq (s y)‖ = ‖y‖
        rw [← hn, hs', Submodule.norm_coe] }
  have hT (c : ι → ℝ) : T ⟨Lp c, LinearMap.mem_range_self _ _⟩ = Lq c := by
    change Lq (s _) = Lq c
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← hn, map_sub, hs', sub_self, norm_zero]
  refine ⟨T.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have hp : Lp (Pi.single i 1) = p i := by simp [Lp, Fintype.linearCombination_apply_single]
  have hq : Lq (Pi.single i 1) = q i := by simp [Lq, Fintype.linearCombination_apply_single]
  have := T.extend_apply ⟨Lp (Pi.single i 1), LinearMap.mem_range_self _ _⟩
  rw [hT] at this
  simp only [hp, hq] at this
  simpa using this

end FejesToth.NoGo

namespace FejesToth.IsPSDKernel

variable {X : Type*} {k : X → X → ℝ}

/-- Positivity of quadratic sums over an arbitrary finite index type. -/
lemma sum_nonneg (h : IsPSDKernel k) {ι : Type*} [Fintype ι] (y : ι → X) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * k (y i) (y j) := by
  let e := Fintype.equivFin ι
  have := h.2 (Fintype.card ι) (fun i => y (e.symm i)) (fun i => c (e.symm i))
  rw [← e.symm.sum_comp]
  simpa only [← e.symm.sum_comp (fun j => c _ * c j * k (y _) (y j))] using this

lemma diag_nonneg (h : IsPSDKernel k) (y : X) : 0 ≤ k y y := by
  simpa using h.sum_nonneg (fun _ : Unit => y) fun _ => 1

lemma two_nonneg (h : IsPSDKernel k) (y z : X) (a b : ℝ) :
    0 ≤ a ^ 2 * k y y + 2 * a * b * k y z + b ^ 2 * k z z := by
  have := h.sum_nonneg ![y, z] ![a, b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h.1 z y] at this
  linarith

lemma cauchy_schwarz (h : IsPSDKernel k) (y z : X) : k y z ^ 2 ≤ k y y * k z z := by
  have h1 := h.diag_nonneg y
  have h2 := h.two_nonneg y z (k y z) (-(k y y))
  have h3 := h.two_nonneg y z 1 (-(k y z))
  have h4 := h.two_nonneg y z
  rcases h1.eq_or_lt with h0 | h0
  · rw [← h0]
    by_contra hne
    push Not at hne
    rw [zero_mul] at hne
    have h5 := h4 (-(k z z + 1)) (2 * k y z)
    rw [← h0] at h5
    nlinarith [h.diag_nonneg z]
  · by_contra hne
    push Not at hne
    nlinarith

/-- A vanishing finite combination of representers is orthogonal to everything. -/
lemma sum_eq_zero_of_quadratic (h : IsPSDKernel k) {ι : Type*} [Fintype ι] (y : ι → X) (c : ι → ℝ)
    (h0 : ∑ i, ∑ j, c i * c j * k (y i) (y j) = 0) (z : X) : ∑ i, c i * k (y i) z = 0 := by
  set b := ∑ i, c i * k (y i) z with hb
  have key (t : ℝ) : 0 ≤ 2 * t * b + t ^ 2 * k z z := by
    have := h.sum_nonneg (fun o : Option ι => o.elim z y) (fun o => o.elim t c)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at this
    rw [Finset.sum_add_distrib, h0] at this
    have e1 : ∑ i, t * c i * k z (y i) = t * b := by
      rw [hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h.1 z (y i)]; ring
    have e2 : ∑ i, c i * t * k (y i) z = t * b := by
      rw [hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at this
    linarith
  have hz := h.diag_nonneg z
  by_contra hne
  have h1 := key (-b / (k z z + 1))
  have h2 : 0 < k z z + 1 := by linarith
  have h3 : 2 * (-b / (k z z + 1)) * b + (-b / (k z z + 1)) ^ 2 * k z z =
      -(b ^ 2 * (k z z + 2)) / (k z z + 1) ^ 2 := by field_simp; ring
  rw [h3, neg_div] at h1
  have : 0 < b ^ 2 * (k z z + 2) / (k z z + 1) ^ 2 := by positivity
  linarith

/-- The kernel of `f_y - f_x`. -/
lemma centered (h : IsPSDKernel k) (x : X) :
    IsPSDKernel fun y z => k y z - k y x - k x z + k x x := by
  refine ⟨fun y z => ?_, fun n y c => ?_⟩
  · change k y z - k y x - k x z + k x x = k z y - k z x - k x y + k x x
    rw [h.1 y z, h.1 y x, h.1 x z]; ring
  have := h.sum_nonneg (fun o : Option (Fin n) => o.elim x y) (fun o => o.elim (-∑ i, c i) c)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at this
  refine this.trans_eq ?_
  have e1 : ∑ i, -(∑ i, c i) * c i * k x (y i) = -(∑ i, c i) * ∑ i, c i * k x (y i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, c i * c j * (k (y i) (y j) - k (y i) x - k x (y j) + k x x) =
      ∑ i, ∑ j, c i * c j * k (y i) (y j) - (∑ i, c i * k (y i) x) * (∑ j, c j) -
        (∑ i, c i) * (∑ j, c j * k x (y j)) + (∑ i, c i) * (∑ j, c j) * k x x := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, Finset.sum_add_distrib]
  have e3 : ∑ i, c i * -(∑ i, c i) * k (y i) x = -(∑ i, c i * k (y i) x) * ∑ j, c j := by
    have : ∑ i, c i * -(∑ i, c i) * k (y i) x = ∑ i, -(c i * k (y i) x * ∑ j, c j) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  rw [e3]
  ring

end FejesToth.IsPSDKernel
