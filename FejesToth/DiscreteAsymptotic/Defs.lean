module

public import FejesToth.Solution
public import FejesToth.DiscreteAsymptotic.ThreeCircles
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Discrete consequences of the integral theorem

* `sum_le_all`: the bound `π M ^ 2 / 3` for every `M`, hence `discrete_defect`: the conjectured
  bound holds up to the additive constant `π / 3` for every `M`;
* `discrete_of_dvd`: the exact bound when `3 ∣ M`;
* `potential_gt`: in a violating family every point has potential above `π (M - 1) / 3`;
* `emp`: the empirical measure of a finite family.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace FejesToth.Discrete

/-- The unit sphere of `ℝ³`. -/
noncomputable abbrev Sphere2 := S2

lemma norm_coe (v : Sphere2) : ‖(v : E3)‖ = 1 := by simp

/-- The angle sum over ordered pairs. -/
noncomputable def angleSum {M : ℕ} (x : Fin M → Sphere2) : ℝ :=
  ∑ i, ∑ j, lineAngle (x i : E3) (x j : E3)

/-- The integral bound for every number of lines. -/
theorem sum_le_all {M : ℕ} (x : Fin M → Sphere2) : angleSum x ≤ Real.pi / 3 * (M : ℝ) ^ 2 :=
  discrete_of_integral target_integral_bound M (fun i => (x i : E3)) fun _ => norm_coe _

/-- For every `M` the conjectured bound holds up to the constant `π / 3`. -/
theorem discrete_defect {M : ℕ} (x : Fin M → Sphere2) :
    angleSum x ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) + Real.pi / 3 := by
  have h1 := sum_le_all x
  have h2 := mul_le_mul_of_nonneg_left (floor_ge M) Real.pi_pos.le
  linarith

/-- The exact bound when `3 ∣ M`. -/
theorem discrete_of_dvd {M : ℕ} (h : 3 ∣ M) (x : Fin M → Sphere2) :
    angleSum x ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  have h1 := sum_le_all x
  rw [floor_of_dvd h]; linarith

/-- In a family violating the bound every point has a large potential. -/
theorem potential_gt {M : ℕ} (x : Fin M → Sphere2)
    (h : Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) < angleSum x) (a : Fin M) :
    Real.pi / 3 * ((M : ℝ) - 1) < ∑ b, lineAngle (x a : E3) (x b : E3) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := a.2; omega⟩
  have h1 := sum_le_all fun i : Fin m => x (a.succAbove i)
  have h2 := mul_le_mul_of_nonneg_left (floor_ge (m + 1)) Real.pi_pos.le
  have hd : lineAngle (x a : E3) (x a : E3) = 0 := lineAngle_self (norm_coe _)
  have e : angleSum x = 2 * ∑ b, lineAngle (x a : E3) (x b : E3) +
      angleSum fun i : Fin m => x (a.succAbove i) := by
    unfold angleSum
    rw [Fin.sum_univ_succAbove _ a]
    have e1 (i : Fin m) : ∑ j, lineAngle (x (a.succAbove i) : E3) (x j : E3) =
        lineAngle (x a : E3) (x (a.succAbove i) : E3) +
          ∑ j : Fin m, lineAngle (x (a.succAbove i) : E3) (x (a.succAbove j) : E3) := by
      rw [Fin.sum_univ_succAbove _ a, lineAngle_comm]
    simp_rw [e1, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succAbove (fun b => lineAngle (x a : E3) (x b : E3)) a, hd]
    ring
  push_cast at h2 ⊢
  linarith

/-- The empirical probability measure of a nonempty finite family. -/
noncomputable def emp {M : ℕ} (hM : 0 < M) (x : Fin M → Sphere2) : ProbabilityMeasure Sphere2 :=
  ⟨(M⁻¹ : ENNReal) • ∑ i : Fin M, Measure.dirac (x i), ⟨by
    have hM' : (M : ENNReal) ≠ 0 := by exact_mod_cast hM.ne'
    simp [ENNReal.inv_mul_cancel hM' (ENNReal.natCast_ne_top M)]⟩⟩

lemma integral_emp {M : ℕ} (hM : 0 < M) (x : Fin M → Sphere2) (f : Sphere2 → ℝ) :
    ∫ y, f y ∂(emp hM x : Measure Sphere2) = (M : ℝ)⁻¹ * ∑ i, f (x i) := by
  change ∫ y, f y ∂((M⁻¹ : ENNReal) • ∑ i : Fin M, Measure.dirac (x i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp
  · intro i _
    exact integrable_dirac (by simp)

end FejesToth.Discrete
