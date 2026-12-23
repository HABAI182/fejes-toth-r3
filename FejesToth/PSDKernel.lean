module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Positive semidefinite kernels and their integrals

`integral_nonneg_of_psd`: a bounded measurable positive semidefinite kernel has nonnegative double
integral against every probability measure.  The proof samples `n` independent points and lets
`n → ∞`, so no continuity of the kernel is needed.
-/

@[expose] public section

open MeasureTheory Finset

namespace FejesToth

/-- A real symmetric positive semidefinite kernel. -/
def IsPSDKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  (∀ y z, k y z = k z y) ∧
    ∀ (n : ℕ) (y : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (y i) (y j)

namespace IsPSDKernel

variable {X Y : Type*} {k l : X → X → ℝ}

lemma comp (h : IsPSDKernel k) (f : Y → X) : IsPSDKernel fun y z => k (f y) (f z) :=
  ⟨fun _ _ => h.1 _ _, fun n y c => h.2 n (fun i => f (y i)) c⟩

lemma congr (h : IsPSDKernel k) (e : ∀ y z, l y z = k y z) : IsPSDKernel l := by
  have : l = k := funext fun y => funext fun z => e y z
  rwa [this]

lemma add (h : IsPSDKernel k) (h' : IsPSDKernel l) : IsPSDKernel fun y z => k y z + l y z := by
  refine ⟨fun y z => congrArg₂ (· + ·) (h.1 y z) (h'.1 y z), fun n y c => ?_⟩
  simpa only [mul_add, sum_add_distrib] using add_nonneg (h.2 n y c) (h'.2 n y c)

lemma const_mul (h : IsPSDKernel k) {a : ℝ} (ha : 0 ≤ a) :
    IsPSDKernel fun y z => a * k y z := by
  refine ⟨fun y z => congrArg (a * ·) (h.1 y z), fun n y c => ?_⟩
  have := mul_nonneg ha (h.2 n y c)
  rw [mul_sum] at this
  refine this.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma rankOne (f : X → ℝ) : IsPSDKernel fun y z => f y * f z := by
  refine ⟨fun y z => mul_comm _ _, fun n y c => ?_⟩
  have : ∑ i, ∑ j, c i * c j * (f (y i) * f (y j)) = (∑ i, c i * f (y i)) ^ 2 := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]
  positivity

lemma finsetSum {ι : Type*} (s : Finset ι) {k : ι → X → X → ℝ}
    (h : ∀ i ∈ s, IsPSDKernel (k i)) : IsPSDKernel fun y z => ∑ i ∈ s, k i y z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma intervalIntegral {k : ℝ → X → X → ℝ} (h : ∀ t, IsPSDKernel (k t))
    (hi : ∀ y z, IntervalIntegrable (fun t => k t y z) volume 0 1) :
    IsPSDKernel fun y z => ∫ t in (0 : ℝ)..1, k t y z := by
  refine ⟨fun y z => intervalIntegral.integral_congr fun t _ => (h t).1 y z, fun n y c => ?_⟩
  have : ∑ i, ∑ j, c i * c j * (∫ t in (0 : ℝ)..1, k t (y i) (y j)) =
      ∫ t in (0 : ℝ)..1, ∑ i, ∑ j, c i * c j * k t (y i) (y j) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun j _ => (intervalIntegral.integral_const_mul _ _).symm
      · exact fun j _ => (hi _ _).const_mul _
    · intro i _
      have := IntervalIntegrable.sum univ (f := fun j t => c i * c j * k t (y i) (y j))
        (μ := volume) (a := 0) (b := 1) fun j _ => (hi (y i) (y j)).const_mul _
      convert this using 1
      ext t
      simp
  rw [this]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => (h t).2 n y c

end IsPSDKernel

section Integral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma integrable_of_bdd {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

lemma map_pair_pi {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => μ).map (fun ω => (ω i, ω j)) = μ.prod μ := by
  have h : ProbabilityTheory.IndepFun (fun ω : Fin n → X => ω i) (fun ω => ω j)
      (Measure.pi fun _ : Fin n => μ) :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id)
      (fun _ => aemeasurable_id)).indepFun hij
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable] at h
  have e (l : Fin n) : (Measure.pi fun _ : Fin n => μ).map (fun ω => ω l) = μ :=
    (measurePreserving_eval (fun _ : Fin n => μ) l).map_eq
  rw [e i, e j] at h
  exact h

/-- A bounded measurable positive semidefinite kernel integrates to a nonnegative number. -/
theorem integral_nonneg_of_psd {k : X → X → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hC : ∀ y z, |k y z| ≤ C) (h : IsPSDKernel k) : 0 ≤ ∫ y, ∫ z, k y z ∂μ ∂μ := by
  set J := ∫ y, ∫ z, k y z ∂μ ∂μ with hJ
  have hd : Measurable fun y => k y y := hk.comp (measurable_id.prodMk measurable_id)
  have key (n : ℕ) : 0 ≤ (n : ℝ) * C + (n : ℝ) * ((n : ℝ) - 1) * J := by
    let P := Measure.pi fun _ : Fin n => μ
    have hm (i j : Fin n) : Measurable fun ω : Fin n → X => k (ω i) (ω j) := by
      have := hk.comp ((measurable_pi_apply (X := fun _ : Fin n => X) i).prodMk
        (measurable_pi_apply (X := fun _ : Fin n => X) j))
      exact this
    have h1 : 0 ≤ ∫ ω, ∑ i, ∑ j, k (ω i) (ω j) ∂P :=
      integral_nonneg fun ω => by simpa using h.2 n ω fun _ => 1
    have hint (i j : Fin n) : Integrable (fun ω : Fin n → X => k (ω i) (ω j)) P :=
      integrable_of_bdd (hm i j) fun ω => hC _ _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j] at h1
    have h2 (i j : Fin n) : ∫ ω, k (ω i) (ω j) ∂P ≤ if i = j then C else J := by
      split_ifs with hij
      · calc ∫ ω, k (ω i) (ω j) ∂P ≤ ∫ _, C ∂P :=
              integral_mono (hint i j) (integrable_const _) fun ω => (abs_le.1 (hC _ _)).2
          _ = C := by simp
      · have := integral_map (μ := P) (φ := fun ω => (ω i, ω j))
          (((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable)
          (f := Function.uncurry k) hk.aestronglyMeasurable
        rw [map_pair_pi μ hij, integral_prod _ (integrable_of_bdd hk fun p => hC _ _)] at this
        exact this.symm.le
    refine h1.trans ((sum_le_sum fun i _ => ?_).trans_eq (b := ∑ i : Fin n, (C + (n - 1) * J)) ?_)
    · rw [integral_finsetSum _ fun j _ => hint i j]
      refine (sum_le_sum fun j _ => h2 i j).trans_eq ?_
      have : ∀ j, (if i = j then C else J) = (if i = j then C - J else 0) + J := by
        intro j; split_ifs <;> ring
      simp only [this, sum_add_distrib]
      simp
      ring
    · simp
      ring
  by_contra hneg
  push Not at hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (-J) + 1)
  have hJ' : 0 < -J := by linarith
  have h3 : C < ((n : ℝ) - 1) * (-J) := by
    rw [← div_lt_iff₀ hJ']; linarith
  have hC0 : 0 ≤ C := by
    obtain ⟨y⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hC y y)
  have hn0 : (0 : ℝ) < n := by
    have : 0 ≤ C / (-J) := by positivity
    linarith
  have := key n
  nlinarith [mul_pos hn0 (sub_pos.2 h3)]

end Integral

end FejesToth
