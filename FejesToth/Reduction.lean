module

public import FejesToth.Statement
public import FejesToth.PSDKernel

/-!
# The three-point reduction

If `K x` is a positive semidefinite kernel for every `x` and
`K x (y, z) + K y (x, z) + K z (x, y) ≤ c - θ (x, y) - θ (y, z) - θ (x, z)`,
then `∬ θ dμ dμ ≤ c / 3` for every probability measure `μ`.
-/

@[expose] public section

open MeasureTheory Finset

namespace FejesToth

section Abstract

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Iterated triple integral. -/
noncomputable def I3 (f : X → X → X → ℝ) : ℝ := ∫ x, ∫ y, ∫ z, f x y z ∂μ ∂μ ∂μ

/-- Bounded, jointly measurable functions of three variables. -/
def Nice (f : X → X → X → ℝ) : Prop :=
  Measurable (fun p : X × X × X => f p.1 p.2.1 p.2.2) ∧ ∃ C, ∀ x y z, |f x y z| ≤ C

variable {μ}

lemma I3_eq {f : X → X → X → ℝ} (h : Nice f) :
    I3 μ f = ∫ p : X × X × X, f p.1 p.2.1 p.2.2 ∂μ.prod (μ.prod μ) := by
  obtain ⟨hm, C, hC⟩ := h
  rw [integral_prod _ (integrable_of_bdd hm fun p => hC _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (integral_prod (fun q : X × X => f x q.1 q.2)
    (integrable_of_bdd (hm.comp measurable_prodMk_left) fun p => hC _ _ _)).symm

lemma Nice.integrable {f : X → X → X → ℝ} (h : Nice f) :
    Integrable (fun p : X × X × X => f p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) :=
  integrable_of_bdd h.1 fun _ => h.2.choose_spec _ _ _

lemma Nice.swap12 {f : X → X → X → ℝ} (h : Nice f) : Nice fun x y z => f y x z :=
  ⟨h.1.comp (f := fun p : X × X × X => (p.2.1, p.1, p.2.2)) (by fun_prop),
    h.2.imp fun _ hC _ _ _ => hC _ _ _⟩

lemma Nice.swap23 {f : X → X → X → ℝ} (h : Nice f) : Nice fun x y z => f x z y :=
  ⟨h.1.comp (f := fun p : X × X × X => (p.1, p.2.2, p.2.1)) (by fun_prop),
    h.2.imp fun _ hC _ _ _ => hC _ _ _⟩

lemma Nice.add {f g : X → X → X → ℝ} (h : Nice f) (h' : Nice g) :
    Nice fun x y z => f x y z + g x y z := by
  obtain ⟨hm, C, hC⟩ := h
  obtain ⟨hm', C', hC'⟩ := h'
  exact ⟨hm.add hm', C + C', fun x y z =>
    (abs_add_le _ _).trans (add_le_add (hC _ _ _) (hC' _ _ _))⟩

lemma I3_add {f g : X → X → X → ℝ} (h : Nice f) (h' : Nice g) :
    I3 μ (fun x y z => f x y z + g x y z) = I3 μ f + I3 μ g := by
  rw [I3_eq h, I3_eq h', I3_eq (h.add h'), ← integral_add h.integrable h'.integrable]

lemma I3_swap23 {f : X → X → X → ℝ} (h : Nice f) : I3 μ (fun x y z => f x z y) = I3 μ f := by
  obtain ⟨hm, C, hC⟩ := h
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact integral_integral_swap (f := fun y z => f x z y)
    (integrable_of_bdd (f := fun q : X × X => f x q.2 q.1)
      (hm.comp (f := fun q : X × X => (x, q.2, q.1)) (by fun_prop)) fun p => hC _ _ _)

lemma I3_swap12 {f : X → X → X → ℝ} (h : Nice f) : I3 μ (fun x y z => f y x z) = I3 μ f := by
  obtain ⟨hm, C, hC⟩ := h
  refine integral_integral_swap (f := fun x y => ∫ z, f y x z ∂μ)
    (Integrable.of_bound (C := C) ?_ (ae_of_all _ fun p => ?_))
  · have : StronglyMeasurable fun q : (X × X) × X => f q.1.2 q.1.1 q.2 :=
      (hm.comp (f := fun q : (X × X) × X => (q.1.2, q.1.1, q.2)) (by fun_prop)).stronglyMeasurable
    exact (this.integral_prod_right (ν := μ)).aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f p.2 p.1 z)
      (ae_of_all _ fun z => hC p.2 p.1 z)).trans_eq ?_
    simp

/-- Pointwise nonnegativity of the deficit integrates to the bound, with the exact deficit:
`c - 3 ∬ θ = ∭ F + 3 ∭ K`. -/
theorem three_point_identity {θ : X → X → ℝ} {K : X → X → X → ℝ} {c : ℝ}
    (hθ : Measurable (Function.uncurry θ)) (hθb : ∃ C, ∀ x y, |θ x y| ≤ C) (hK : Nice K) :
    I3 μ (fun x y z => c - θ x y - θ y z - θ x z - (K x y z + K y x z + K z x y)) =
      c - 3 * ∫ x, ∫ y, θ x y ∂μ ∂μ - 3 * I3 μ K := by
  obtain ⟨C, hC⟩ := hθb
  have n1 : Nice fun x y _ : X => θ x y :=
    ⟨hθ.comp (f := fun p : X × X × X => (p.1, p.2.1)) (by fun_prop), C, fun _ _ _ => hC _ _⟩
  have n2 : Nice fun x _ z : X => θ x z := n1.swap23
  have n3 : Nice fun _ y z : X => θ y z := n2.swap12
  have k2 : Nice fun x y z : X => K y x z := hK.swap12
  have k3 : Nice fun x y z : X => K z x y := k2.swap23
  have e1 : I3 μ (fun x y _ => θ x y) = ∫ x, ∫ y, θ x y ∂μ ∂μ := by simp [I3]
  have e2 : I3 μ (fun x _ z => θ x z) = ∫ x, ∫ y, θ x y ∂μ ∂μ := (I3_swap23 n1).trans e1
  have e3 : I3 μ (fun _ y z => θ y z) = ∫ x, ∫ y, θ x y ∂μ ∂μ := (I3_swap12 n2).trans e2
  have f2 : I3 μ (fun x y z => K y x z) = I3 μ K := I3_swap12 hK
  have f3 : I3 μ (fun x y z => K z x y) = I3 μ K := (I3_swap23 k2).trans f2
  have hs : Nice fun x y z =>
      θ x y + θ y z + θ x z + (K x y z + K y x z + K z x y) :=
    ((n1.add n3).add n2).add ((hK.add k2).add k3)
  have hc : I3 μ (fun x y z => θ x y + θ y z + θ x z + (K x y z + K y x z + K z x y)) =
      3 * ∫ x, ∫ y, θ x y ∂μ ∂μ + 3 * I3 μ K := by
    rw [I3_add ((n1.add n3).add n2) ((hK.add k2).add k3), I3_add (n1.add n3) n2, I3_add n1 n3,
      I3_add (hK.add k2) k3, I3_add hK k2, e1, e2, e3, f2, f3]
    ring
  have hF : Nice fun x y z =>
      c - θ x y - θ y z - θ x z - (K x y z + K y x z + K z x y) := by
    obtain ⟨hm, B, hB⟩ := hs
    refine ⟨?_, |c| + B, fun x y z => ?_⟩
    · convert hm.const_sub c using 2
      ring
    · have := abs_sub c (θ x y + θ y z + θ x z + (K x y z + K y x z + K z x y))
      calc _ = |c - (θ x y + θ y z + θ x z + (K x y z + K y x z + K z x y))| := by ring_nf
        _ ≤ _ := this.trans (by linarith [hB x y z])
  rw [I3_eq hF]
  have : ∀ p : X × X × X, c - θ p.1 p.2.1 - θ p.2.1 p.2.2 - θ p.1 p.2.2 -
      (K p.1 p.2.1 p.2.2 + K p.2.1 p.1 p.2.2 + K p.2.2 p.1 p.2.1) =
      c - (θ p.1 p.2.1 + θ p.2.1 p.2.2 + θ p.1 p.2.2 +
        (K p.1 p.2.1 p.2.2 + K p.2.1 p.1 p.2.2 + K p.2.2 p.1 p.2.1)) := fun p => by ring
  simp only [this]
  rw [integral_sub (integrable_const _) hs.integrable, ← I3_eq hs, hc]
  simp
  ring

lemma I3_nonneg_of_psd {K : X → X → X → ℝ} (hK : Nice K) (hpsd : ∀ x, IsPSDKernel (K x)) :
    0 ≤ I3 μ K := by
  obtain ⟨hm, C, hC⟩ := hK
  exact integral_nonneg fun x => integral_nonneg_of_psd μ
    (hm.comp (f := fun q : X × X => (x, q.1, q.2)) (by fun_prop)) (hC x) (hpsd x)

/-- **Three-point reduction.** -/
theorem three_point_reduction {θ : X → X → ℝ} {K : X → X → X → ℝ} {c : ℝ}
    (hθ : Measurable (Function.uncurry θ)) (hθb : ∃ C, ∀ x y, |θ x y| ≤ C) (hK : Nice K)
    (hpsd : ∀ x, IsPSDKernel (K x))
    (hcyc : ∀ x y z, K x y z + K y x z + K z x y ≤ c - θ x y - θ y z - θ x z) :
    ∫ x, ∫ y, θ x y ∂μ ∂μ ≤ c / 3 := by
  have h1 := three_point_identity (μ := μ) (c := c) hθ hθb hK
  have h2 : 0 ≤ I3 μ (fun x y z => c - θ x y - θ y z - θ x z - (K x y z + K y x z + K z x y)) :=
    integral_nonneg fun x => integral_nonneg fun y => integral_nonneg fun z => by
      have := hcyc x y z
      simp only [Pi.zero_apply]
      linarith
  have h3 := I3_nonneg_of_psd (μ := μ) hK hpsd
  linarith

end Abstract

section LineAngle

variable {d : ℕ}

lemma lineAngle_comm (x y : EuclideanSpace ℝ (Fin d)) : lineAngle x y = lineAngle y x := by
  rw [lineAngle, lineAngle, real_inner_comm]

lemma lineAngle_nonneg (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ lineAngle x y :=
  Real.arccos_nonneg _

lemma lineAngle_le (x y : EuclideanSpace ℝ (Fin d)) : lineAngle x y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.2 (abs_nonneg _)

lemma lineAngle_self {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) : lineAngle x x = 0 := by
  simp [lineAngle, hx]

@[simp] lemma lineAngle_neg_left (x y : EuclideanSpace ℝ (Fin d)) :
    lineAngle (-x) y = lineAngle x y := by simp [lineAngle]

@[simp] lemma lineAngle_neg_right (x y : EuclideanSpace ℝ (Fin d)) :
    lineAngle x (-y) = lineAngle x y := by simp [lineAngle]

lemma cos_lineAngle {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (lineAngle x y) = |inner ℝ x y| := by
  refine Real.cos_arccos (by linarith [abs_nonneg (inner ℝ x y)]) ?_
  simpa [hx, hy] using abs_real_inner_le_norm x y

lemma continuous_lineAngle :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      lineAngle p.1 p.2 :=
  Real.continuous_arccos.comp (continuous_fst.inner continuous_snd).abs

lemma measurable_lineAngle_sphere :
    Measurable (Function.uncurry fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      lineAngle (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))) :=
  (continuous_lineAngle.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable

lemma abs_lineAngle_le (x y : EuclideanSpace ℝ (Fin d)) : |lineAngle x y| ≤ Real.pi / 2 := by
  rw [abs_of_nonneg (lineAngle_nonneg x y)]
  exact lineAngle_le x y

/-- An integral bound on the sphere gives the bound for every finite family of unit vectors. -/
theorem discrete_of_integral {c : ℝ}
    (h : ∀ μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1), IsProbabilityMeasure μ →
      ∫ x, ∫ y, lineAngle (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ∂μ ∂μ ≤ c)
    (M : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 1) :
    ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) ≤ c * (M : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  let xs : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun i => ⟨x i, by simp [hx]⟩
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (M⁻¹ : ENNReal) • ∑ i : Fin M, Measure.dirac (xs i)
  have hM' : (M : ENNReal) ≠ 0 := by exact_mod_cast hM.ne'
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_mul_cancel hM' (ENNReal.natCast_ne_top M)]
  have hi (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
      ∫ y, f y ∂μ = (M : ℝ)⁻¹ * ∑ i : Fin M, f (xs i) := by
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp
    · intro i _
      exact integrable_dirac (by simp)
  have h1 := h μ hμ
  simp only [hi, ← mul_sum] at h1
  have hR : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) =
      (M : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ((M : ℝ)⁻¹ *
        ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j))) := by
    field_simp
  rw [h2, mul_comm c]
  gcongr

/-- For unit vectors the ordered sum is twice the unordered one. -/
lemma sum_eq_two_mul_pairs {M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 1) :
    ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) =
      2 * ∑ p : Fin M × Fin M with p.1 < p.2, lineAngle (x p.1) (x p.2) := by
  have h1 : ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) =
      ∑ p : Fin M × Fin M, ((if p.1 < p.2 then lineAngle (x p.1) (x p.2) else 0) +
        if p.2 < p.1 then lineAngle (x p.1) (x p.2) else 0) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [lineAngle_self (hx i)]
    · simp [h, h.not_gt]
  have h2 : ∑ p : Fin M × Fin M, (if p.2 < p.1 then lineAngle (x p.1) (x p.2) else 0) =
      ∑ p : Fin M × Fin M, if p.1 < p.2 then lineAngle (x p.1) (x p.2) else 0 := by
    rw [← (Equiv.prodComm (Fin M) (Fin M)).sum_comp]
    exact sum_congr rfl fun p _ => by simp [lineAngle_comm]
  rw [h1, sum_add_distrib, h2, sum_filter]
  ring

theorem targetDiscrete_of_integral (h : TargetIntegralBound) : TargetDiscrete :=
  fun M _ x hx => discrete_of_integral h M x hx

theorem targetDiscretePairs_of_discrete (h : TargetDiscrete) : TargetDiscretePairs := by
  intro M hM x hx
  have := h M hM x hx
  rw [sum_eq_two_mul_pairs x hx] at this
  linarith

/-- The integral bound implies the full target. -/
theorem targetProp_of_integral (h : TargetIntegralBound) : TargetProp :=
  ⟨h, targetDiscrete_of_integral h, targetDiscretePairs_of_discrete (targetDiscrete_of_integral h)⟩

/-- The exact three-point reduction on the unit sphere of `ℝ³`. -/
theorem integral_bound_of_psd_kernel {K : S2 → S2 → S2 → ℝ} (hK : Nice K)
    (hpsd : ∀ x, IsPSDKernel (K x))
    (hcyc : ∀ x y z : S2, K x y z + K y x z + K z x y ≤
      Real.pi - lineAngle (x : E3) y - lineAngle (y : E3) z - lineAngle (x : E3) z) :
    TargetIntegralBound := fun _ _ =>
  three_point_reduction (θ := fun x y : S2 => lineAngle (x : E3) (y : E3))
    measurable_lineAngle_sphere ⟨_, fun _ _ => abs_lineAngle_le _ _⟩ hK hpsd hcyc

/-- A frame repeated `m` times attains equality in the discrete bound with `M = 3 m`. -/
theorem repeated_frame_equality (m : ℕ) :
    ∑ i : Fin m × Fin 3, ∑ j : Fin m × Fin 3, lineAngle (frame i.2) (frame j.2) =
      Real.pi / 3 * ((3 * m : ℕ) : ℝ) ^ 2 := by
  simp only [Fintype.sum_prod_type, lineAngle_frame, Fin.sum_univ_three]
  simp
  ring

/-- The same equality for an honest `Fin (3 * m)`-indexed family, over ordered and unordered
pairs. -/
theorem exists_equality (m : ℕ) : ∃ x : Fin (3 * m) → E3, (∀ i, ‖x i‖ = 1) ∧
    ∑ i, ∑ j, lineAngle (x i) (x j) = Real.pi / 3 * ((3 * m : ℕ) : ℝ) ^ 2 ∧
    ∑ p : Fin (3 * m) × Fin (3 * m) with p.1 < p.2, lineAngle (x p.1) (x p.2) =
      Real.pi * ((3 * m : ℕ) : ℝ) ^ 2 / 6 := by
  let e : Fin (3 * m) ≃ Fin m × Fin 3 := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  have h : ∑ i, ∑ j, lineAngle (frame (e i).2) (frame (e j).2) =
      Real.pi / 3 * ((3 * m : ℕ) : ℝ) ^ 2 := by
    rw [← repeated_frame_equality m, ← e.sum_comp]
    exact sum_congr rfl fun i _ => e.sum_comp fun j => lineAngle (frame (e i).2) (frame j.2)
  refine ⟨fun i => frame (e i).2, fun i => norm_frame _, h, ?_⟩
  have h2 := sum_eq_two_mul_pairs (fun i => frame (e i).2) fun i => norm_frame _
  rw [h] at h2
  linarith

end LineAngle

end FejesToth
