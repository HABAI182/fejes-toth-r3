module

public import FejesToth.DiscreteAsymptotic.Defs
public import FejesToth.DiscreteAsymptotic.Landscape
public import FejesToth.DiscreteAsymptotic.Compactness
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Limits of violating families

If the discrete bound failed for arbitrarily large `M`, the empirical measures of violating families
would converge, along an ultrafilter, to a frame mixture `μ`, and the potential of `μ` would be
within `o(1)` of `π / 3` at every single point of the families.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

/-- The angle kernel as a continuous map. -/
noncomputable def angleC : C(Sphere2 × Sphere2, ℝ) :=
  ⟨fun p => lineAngle (p.1 : E3) (p.2 : E3), continuous_angle
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)⟩

/-- The families violating the discrete bound. -/
def Violates {M : ℕ} (x : Fin M → Sphere2) : Prop :=
  Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) < angleSum x

lemma potential_emp {M : ℕ} (hM : 0 < M) (x : Fin M → Sphere2) (v : E3) :
    potential (emp hM x : Measure Sphere2) v = (M : ℝ)⁻¹ * ∑ b, lineAngle v (x b : E3) :=
  integral_emp hM x _

lemma violates_potential {M : ℕ} (hM : 0 < M) {x : Fin M → Sphere2} (h : Violates x) (a : Fin M) :
    Real.pi / 3 - Real.pi / 3 * (M : ℝ)⁻¹ <
      potential (emp hM x : Measure Sphere2) (x a : E3) := by
  have hR : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := mul_lt_mul_of_pos_left (potential_gt x h a) (inv_pos.2 hR)
  rw [potential_emp]
  refine lt_of_eq_of_lt ?_ h1
  field_simp

lemma violates_energy {M : ℕ} (hM : 0 < M) {x : Fin M → Sphere2} (h : Violates x) :
    Real.pi / 3 - Real.pi / 3 * (M : ℝ)⁻¹ ≤
      ∫ v : Sphere2, potential (emp hM x : Measure Sphere2) (v : E3)
        ∂(emp hM x : Measure Sphere2) := by
  have hR : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [integral_emp]
  have h1 := Finset.sum_le_sum fun (a : Fin M) (_ : a ∈ Finset.univ) =>
    (violates_potential hM h a).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hR).le
  rwa [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul] at h2

/-- The limit of a sequence of violating families. -/
theorem violating_limit
    (hbad : ∀ M₀ : ℕ, ∃ M, M₀ ≤ M ∧ ∃ x : Fin M → Sphere2, Violates x) :
    ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (x : ∀ n, Fin (M n) → Sphere2) (l : Ultrafilter ℕ)
      (μ : ProbabilityMeasure Sphere2),
      (l : Filter ℕ) ≤ atTop ∧ (∀ n, n ≤ M n) ∧ (∀ n, Violates (x n)) ∧
      Tendsto (fun n => emp (hM n) (x n)) l (𝓝 μ) ∧ IsFrameMixture (μ : Measure Sphere2) ∧
      ∀ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ a,
        Real.pi / 3 - δ < potential (μ : Measure Sphere2) (x n a : E3) := by
  choose M hMn x hx using fun n : ℕ => hbad (n + 1)
  have hM (n : ℕ) : 0 < M n := (Nat.succ_pos n).trans_le (hMn n)
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let m : ℕ → ProbabilityMeasure Sphere2 := fun n => emp (hM n) (x n)
  let μ : ProbabilityMeasure Sphere2 := (l.map m).lim
  have hlim : Tendsto m l (𝓝 μ) := Ultrafilter.le_nhds_lim (l.map m)
  have hsmall {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ n in (l : Filter ℕ), Real.pi / 3 * ((M n : ℝ))⁻¹ < δ := by
    have h1 : Tendsto (fun n => ((M n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hMn n)) tendsto_id))
    have h2 := (h1.const_mul (Real.pi / 3)).mono_left hl
    rw [mul_zero] at h2
    exact h2.eventually_lt_const hδ
  let u : C(Sphere2, ℝ) := ⟨fun p => potential (μ : Measure Sphere2) (p : E3),
    continuous_integral_kernel μ angleC⟩
  have hunif {δ : ℝ} (hδ : 0 < δ) := tendsto_uniform hlim angleC hδ
  have henergy : ∫ v : Sphere2, ∫ w : Sphere2, lineAngle (v : E3) (w : E3)
      ∂(μ : Measure Sphere2) ∂(μ : Measure Sphere2) = Real.pi / 3 := by
    refine le_antisymm (target_integral_bound _ inferInstance) (le_of_forall_pos_le_add ?_)
    intro ε hε
    have h3 := (tendsto_integral_cont hlim u).eventually_lt_const
      (lt_add_of_pos_right (∫ v, u v ∂(μ : Measure Sphere2)) (by positivity : 0 < ε / 3))
    obtain ⟨n, h1, h2, h3⟩ := ((hsmall (δ := ε / 3) (by positivity)).and
      ((hunif (δ := ε / 3) (by positivity)).and h3)).exists
    have h4 := violates_energy (hM n) (hx n)
    let w : C(Sphere2, ℝ) := ⟨fun p => potential (m n : Measure Sphere2) (p : E3),
      continuous_integral_kernel (m n) angleC⟩
    have h5 := integral_sub_le (m n) w u
    have h6 : ‖w - u‖ ≤ ε / 3 := (ContinuousMap.norm_le _ (by positivity)).2 fun p => (h2 p).le
    have h7 := (abs_le.1 (h5.trans h6)).2
    change _ ≤ ∫ v, w v ∂(m n : Measure Sphere2) at h4
    change _ ≤ ∫ v, u v ∂(μ : Measure Sphere2) + ε
    linarith
  refine ⟨M, hM, x, l, μ, hl, fun n => (Nat.le_succ n).trans (hMn n), hx, hlim,
    (optimal_measure_classification _).1 henergy, fun δ hδ => ?_⟩
  filter_upwards [hsmall (δ := δ / 2) (by positivity), hunif (δ := δ / 2) (by positivity)]
    with n h1 h2 a
  have h3 := violates_potential (hM n) (hx n) a
  have h4 := (abs_lt.1 (h2 (x n a))).2
  change potential (m n : Measure Sphere2) (x n a : E3) -
    potential (μ : Measure Sphere2) (x n a : E3) < δ / 2 at h4
  linarith

end FejesToth.Discrete
