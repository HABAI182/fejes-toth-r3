module

public import FejesToth.Statement
public import FejesToth.NoGoDim4.SphereMeasure
public import FejesToth.NoGoDim4.FunkHecke
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# Three-point kernels: a priori boundedness and `O(d)`-averaging

* `IsThreePointKernel d K`: the exact three-point certificate at the orthonormal-frame constant;
* `IsThreePointKernelAt d C K`: the same certificate at an arbitrary constant `C`;
* `IsThreePointKernelAt.abs_le`: `|K x y z| ≤ 9 C`, with no a priori assumption;
* `exists_invariant`: averaging over signs and over Haar measure on `O(d)`.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.NoGo

/-- The unit sphere of `ℝ ^ d`. -/
noncomputable abbrev Sp (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The orthonormal-frame constant `(d - 1) π / (2 d)`. -/
noncomputable def Cd (d : ℕ) : ℝ := ((d : ℝ) - 1) * Real.pi / (2 * d)

/-- `K` is a jointly Borel family of positive semidefinite kernels satisfying the exact
three-point inequality at the constant `C_d`. -/
def IsThreePointKernel (d : ℕ) (K : Sp d → Sp d → Sp d → ℝ) : Prop :=
  Measurable (fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) ∧ (∀ x, IsPSDKernel (K x)) ∧
    ∀ x y z, K x y z + K y x z + K z x y ≤
      3 * Cd d - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
        lineAngle (y : EuclideanSpace ℝ (Fin d)) z - lineAngle (x : EuclideanSpace ℝ (Fin d)) z

/-- The three-point certificate at an arbitrary constant `C`. -/
def IsThreePointKernelAt (d : ℕ) (C : ℝ) (K : Sp d → Sp d → Sp d → ℝ) : Prop :=
  Measurable (fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) ∧ (∀ x, IsPSDKernel (K x)) ∧
    ∀ x y z, K x y z + K y x z + K z x y ≤
      3 * C - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
        lineAngle (y : EuclideanSpace ℝ (Fin d)) z - lineAngle (x : EuclideanSpace ℝ (Fin d)) z

lemma isThreePointKernel_iff {d : ℕ} {K : Sp d → Sp d → Sp d → ℝ} :
    IsThreePointKernel d K ↔ IsThreePointKernelAt d (Cd d) K := Iff.rfl

lemma lineAngle_nonneg' {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ lineAngle x y :=
  Real.arccos_nonneg _

lemma lineAngle_self {d : ℕ} (x : Sp d) :
    lineAngle (x : EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [lineAngle]

namespace IsThreePointKernelAt

variable {d : ℕ} {C : ℝ} {K : Sp d → Sp d → Sp d → ℝ}

lemma self_le (h : IsThreePointKernelAt d C K) (x : Sp d) : K x x x ≤ C := by
  have := h.2.2 x x x
  rw [lineAngle_self] at this
  linarith

lemma diag_aux {C p q r r' : ℝ} (hC : 0 ≤ C) (hp : p + 2 * r ≤ 3 * C) (hr : r ^ 2 ≤ q * C)
    (hq : q + 2 * r' ≤ 3 * C) (hr' : r' ^ 2 ≤ p * C) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) : p ≤ 9 * C := by
  by_contra hne
  push Not at hne
  rcases le_total q p with hqp | hqp
  · have h1 : (p - 3 * C) ^ 2 ≤ (2 * r) ^ 2 := by
      rw [sq_le_sq]
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) (neg_le_abs _)
    have h2 : q * C ≤ p * C := mul_le_mul_of_nonneg_right hqp hC
    nlinarith
  · have h1 : (q - 3 * C) ^ 2 ≤ (2 * r') ^ 2 := by
      rw [sq_le_sq]
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) (neg_le_abs _)
    have h2 : p * C ≤ q * C := mul_le_mul_of_nonneg_right hqp hC
    nlinarith

/-- Uniform bound on the diagonal, from the triples `(x, x, x)`, `(x, y, y)` and `(y, x, x)`. -/
lemma diag_le (h : IsThreePointKernelAt d C K) (x y : Sp d) : K x y y ≤ 9 * C := by
  have hx := h.self_le x
  have hy := h.self_le y
  have hx0 := (h.2.1 x).diag_nonneg x
  have h1 := h.2.2 x y y
  have h2 := h.2.2 y x x
  have a1 := lineAngle_nonneg' (x : EuclideanSpace ℝ (Fin d)) y
  have a2 := lineAngle_nonneg' (y : EuclideanSpace ℝ (Fin d)) x
  rw [lineAngle_self] at h1 h2
  have c1 := (h.2.1 y).cauchy_schwarz x y
  have c2 := (h.2.1 x).cauchy_schwarz y x
  have p0 := (h.2.1 x).diag_nonneg y
  have q0 := (h.2.1 y).diag_nonneg x
  exact diag_aux (hx0.trans hx) (r := K y x y) (r' := K x y x) (q := K y x x) (by linarith)
    (c1.trans (mul_le_mul_of_nonneg_left hy q0)) (by linarith)
    (c2.trans (mul_le_mul_of_nonneg_left hx p0)) p0 q0

/-- **A priori boundedness.** -/
theorem abs_le (h : IsThreePointKernelAt d C K) (x y z : Sp d) : |K x y z| ≤ 9 * C := by
  have h1 := h.diag_le x y
  have h2 := h.diag_le x z
  have p0 := (h.2.1 x).diag_nonneg y
  have q0 := (h.2.1 x).diag_nonneg z
  refine abs_le_of_sq_le_sq ?_ (p0.trans h1)
  calc K x y z ^ 2 ≤ K x y y * K x z z := (h.2.1 x).cauchy_schwarz y z
    _ ≤ (9 * C) ^ 2 := by rw [sq]; exact mul_le_mul h1 h2 q0 (p0.trans h1)

end IsThreePointKernelAt

/-! ### Averaging over signs -/

/-- The average of `K` over the eight sign changes. -/
noncomputable def signAvg {d : ℕ} (K : Sp d → Sp d → Sp d → ℝ) (x y z : Sp d) : ℝ :=
  8⁻¹ * (K x y z + K x y (-z) + K x (-y) z + K x (-y) (-z) +
    (K (-x) y z + K (-x) y (-z) + K (-x) (-y) z + K (-x) (-y) (-z)))

lemma psd_signs {d : ℕ} {k : Sp d → Sp d → ℝ} (h : IsPSDKernel k) :
    IsPSDKernel fun y z => k y z + k y (-z) + k (-y) z + k (-y) (-z) := by
  refine ⟨fun y z => ?_, fun n y c => ?_⟩
  · change k y z + k y (-z) + k (-y) z + k (-y) (-z) = k z y + k z (-y) + k (-z) y + k (-z) (-y)
    rw [h.1 y z, h.1 y (-z), h.1 (-y) z, h.1 (-y) (-z)]; ring
  · have := h.sum_nonneg (Sum.elim y fun i => -y i) (Sum.elim c c)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib] at this
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

lemma lineAngle_neg_left {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lineAngle (-x) y = lineAngle x y := by simp [lineAngle]

lemma lineAngle_neg_right {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lineAngle x (-y) = lineAngle x y := by simp [lineAngle]

lemma signAvg_kernel {d : ℕ} {C : ℝ} {K : Sp d → Sp d → Sp d → ℝ} (h : IsThreePointKernelAt d C K) :
    IsThreePointKernelAt d C (signAvg K) := by
  obtain ⟨hm, hp, hi⟩ := h
  refine ⟨?_, fun x => ?_, fun x y z => ?_⟩
  · have hn : Measurable fun x : Sp d => -x :=
      (Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _).measurable
    have hc {f g h : Sp d × Sp d × Sp d → Sp d} (hf : Measurable f) (hg : Measurable g)
        (hh : Measurable h) : Measurable fun p => K (f p) (g p) (h p) :=
      hm.comp (hf.prodMk (hg.prodMk hh))
    have m1 : Measurable fun p : Sp d × Sp d × Sp d => p.1 := measurable_fst
    have m2 : Measurable fun p : Sp d × Sp d × Sp d => p.2.1 := measurable_fst.comp measurable_snd
    have m3 : Measurable fun p : Sp d × Sp d × Sp d => p.2.2 := measurable_snd.comp measurable_snd
    have n1 := hn.comp m1
    have n2 := hn.comp m2
    have n3 := hn.comp m3
    unfold signAvg
    exact ((((((hc m1 m2 m3).add (hc m1 m2 n3)).add (hc m1 n2 m3)).add (hc m1 n2 n3)).add
      ((((hc n1 m2 m3).add (hc n1 m2 n3)).add (hc n1 n2 m3)).add (hc n1 n2 n3)))).const_mul _
  · exact ((psd_signs (hp x)).add (psd_signs (hp (-x)))).const_mul (by norm_num)
  · have h1 := hi x y z
    have h2 := hi x y (-z)
    have h3 := hi x (-y) z
    have h4 := hi x (-y) (-z)
    have h5 := hi (-x) y z
    have h6 := hi (-x) y (-z)
    have h7 := hi (-x) (-y) z
    have h8 := hi (-x) (-y) (-z)
    simp only [coe_neg_sphere, lineAngle_neg_left, lineAngle_neg_right] at h2 h3 h4 h5 h6 h7 h8
    unfold signAvg
    linarith

lemma signAvg_neg₁ {d : ℕ} (K : Sp d → Sp d → Sp d → ℝ) (x y z : Sp d) :
    signAvg K (-x) y z = signAvg K x y z := by unfold signAvg; rw [neg_neg]; ring

lemma signAvg_neg₂ {d : ℕ} (K : Sp d → Sp d → Sp d → ℝ) (x y z : Sp d) :
    signAvg K x (-y) z = signAvg K x y z := by unfold signAvg; rw [neg_neg]; ring

/-! ### Averaging over the orthogonal group -/

/-- The orthogonal group as a compact topological group. -/
abbrev Og (d : ℕ) := Matrix.unitaryGroup (Fin d) ℝ

instance (d : ℕ) : MeasurableSpace (Og d) := borel _
instance (d : ℕ) : BorelSpace (Og d) := ⟨rfl⟩

instance (d : ℕ) : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

instance (d : ℕ) : CompactSpace (Og d) := by
  have hcl : IsClosed (Matrix.unitaryGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    isClosed_unitary
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin d => isCompact_univ_pi fun _ : Fin d =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hcl fun U hU => ?_)
  intro i _ j _
  exact abs_le.1 (by simpa using entry_norm_bound_of_unitary hU i j)

/-- The action of an orthogonal matrix, as a linear isometry. -/
noncomputable def actE {d : ℕ} (U : Og d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((U : Matrix (Fin d) (Fin d) ℝ).mulVec x.ofLp)

lemma actE_mul {d : ℕ} (U V : Og d) (x : EuclideanSpace ℝ (Fin d)) :
    actE (U * V) x = actE U (actE V x) := by
  simp [actE, Matrix.mulVec_mulVec]

lemma inner_actE {d : ℕ} (U : Og d) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (actE U x) (actE U y) = inner ℝ x y := by
  have hU : (U : Matrix (Fin d) (Fin d) ℝ).transpose * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  simp only [actE, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU]
  simp

/-- The action on the sphere. -/
noncomputable def act {d : ℕ} (U : Og d) (x : Sp d) : Sp d :=
  ⟨actE U x, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, inner_actE, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]⟩

lemma act_mul {d : ℕ} (U V : Og d) (x : Sp d) : act (U * V) x = act U (act V x) :=
  Subtype.ext (actE_mul U V x)

lemma act_neg {d : ℕ} (U : Og d) (x : Sp d) : act U (-x) = -act U x := by
  ext1; simp [act, actE, Matrix.mulVec_neg]

lemma lineAngle_act {d : ℕ} (U : Og d) (x y : Sp d) :
    lineAngle (act U x : EuclideanSpace ℝ (Fin d)) (act U y) =
      lineAngle (x : EuclideanSpace ℝ (Fin d)) y := by
  simp only [lineAngle, act, inner_actE]

lemma continuous_act {d : ℕ} : Continuous fun p : Og d × Sp d => act p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  unfold actE
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact Continuous.matrix_mulVec (continuous_subtype_val.comp continuous_fst)
    ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))

/-- Every linear isometry acts through some orthogonal matrix. -/
lemma exists_act {d : ℕ} (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ U : Og d, ∀ x : Sp d, act U x = rotS g x := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => g (EuclideanSpace.single j 1) i
  have hM (x : EuclideanSpace ℝ (Fin d)) : WithLp.toLp 2 (M.mulVec x.ofLp) = g x := by
    have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext i
    simp [M, Matrix.mulVec, dotProduct, mul_comm]
  have hU : M ∈ Matrix.unitaryGroup (Fin d) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have := g.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, M, Matrix.of_apply,
      Matrix.one_apply]
    simp only [dotProduct, star_trivial] at this
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, this]
    simp [EuclideanSpace.inner_single_left]
  exact ⟨⟨M, hU⟩, fun x => Subtype.ext (hM x)⟩

/-- Haar probability measure on `O(d)`. -/
noncomputable def haarO (d : ℕ) : Measure (Og d) := Measure.haarMeasure ⊤

instance (d : ℕ) : IsProbabilityMeasure (haarO d) :=
  ⟨by simpa [haarO] using
    Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Og d)))⟩

instance (d : ℕ) : (haarO d).IsMulLeftInvariant := by unfold haarO; infer_instance

section

variable {d : ℕ} {C : ℝ} {K : Sp d → Sp d → Sp d → ℝ}

/-- The average of `K` over `O(d)`. -/
noncomputable def orthAvg (K : Sp d → Sp d → Sp d → ℝ) (x y z : Sp d) : ℝ :=
  ∫ U : Og d, K (act U⁻¹ x) (act U⁻¹ y) (act U⁻¹ z) ∂haarO d

lemma measurable_act_inv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (X × Og d)] {f : X → Sp d} (hf : Continuous f) :
    Measurable fun q : X × Og d => act q.2⁻¹ (f q.1) :=
  (continuous_act.comp (continuous_snd.inv.prodMk (hf.comp continuous_fst))).measurable

lemma measurable_orbit (hm : Measurable fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) :
    Measurable fun q : (Sp d × Sp d × Sp d) × Og d =>
      K (act q.2⁻¹ q.1.1) (act q.2⁻¹ q.1.2.1) (act q.2⁻¹ q.1.2.2) := by
  have h1 := measurable_act_inv (d := d) (X := Sp d × Sp d × Sp d) (f := fun p => p.1) (by fun_prop)
  have h2 := measurable_act_inv (d := d) (X := Sp d × Sp d × Sp d) (f := fun p => p.2.1)
    (by fun_prop)
  have h3 := measurable_act_inv (d := d) (X := Sp d × Sp d × Sp d) (f := fun p => p.2.2)
    (by fun_prop)
  exact hm.comp (h1.prodMk (h2.prodMk h3))

lemma integrable_orbit (h : IsThreePointKernelAt d C K) (x y z : Sp d) :
    Integrable (fun U : Og d => K (act U⁻¹ x) (act U⁻¹ y) (act U⁻¹ z)) (haarO d) := by
  have hm : Measurable fun U : Og d => K (act U⁻¹ x) (act U⁻¹ y) (act U⁻¹ z) :=
    (measurable_orbit h.1).comp (measurable_prodMk_left (x := (x, y, z)))
  exact integrable_of_bdd hm fun _ => h.abs_le _ _ _

lemma orthAvg_psd (h : IsThreePointKernelAt d C K) (x : Sp d) : IsPSDKernel (orthAvg K x) := by
  refine ⟨fun y z => integral_congr_ae (ae_of_all _ fun U => (h.2.1 _).1 _ _), fun n y c => ?_⟩
  have hi := integrable_orbit h
  have : ∑ i, ∑ j, c i * c j * orthAvg K x (y i) (y j) =
      ∫ U : Og d, ∑ i, ∑ j, c i * c j *
        K (act U⁻¹ x) (act U⁻¹ (y i)) (act U⁻¹ (y j)) ∂haarO d := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi _ _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hi _ _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [this]
  exact integral_nonneg fun U => (h.2.1 _).2 n (fun i => act U⁻¹ (y i)) c

lemma orthAvg_le (h : IsThreePointKernelAt d C K) (x y z : Sp d) :
    orthAvg K x y z + orthAvg K y x z + orthAvg K z x y ≤
      3 * C - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
        lineAngle (y : EuclideanSpace ℝ (Fin d)) z -
        lineAngle (x : EuclideanSpace ℝ (Fin d)) z := by
  have i1 := integrable_orbit h x y z
  have i2 := integrable_orbit h y x z
  have i3 := integrable_orbit h z x y
  have e1 := integral_add i1 i2
  have e2 := integral_add (i1.add i2) i3
  simp only [Pi.add_apply] at e2
  rw [e1] at e2
  unfold orthAvg
  rw [← e2]
  have h1 := integral_mono (μ := haarO d) ((i1.add i2).add i3)
    (integrable_const (3 * C - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
      lineAngle (y : EuclideanSpace ℝ (Fin d)) z - lineAngle (x : EuclideanSpace ℝ (Fin d)) z))
    fun U => by
      have := h.2.2 (act U⁻¹ x) (act U⁻¹ y) (act U⁻¹ z)
      simp only [lineAngle_act] at this
      exact this
  rw [integral_const, probReal_univ, one_smul] at h1
  exact h1

lemma orthAvg_inv (K : Sp d → Sp d → Sp d → ℝ) (V : Og d) (x y z : Sp d) :
    orthAvg K (act V x) (act V y) (act V z) = orthAvg K x y z := by
  have := integral_mul_left_eq_self (μ := haarO d) (fun U : Og d =>
    K (act (U⁻¹ * V) x) (act (U⁻¹ * V) y) (act (U⁻¹ * V) z)) V
  simp only [mul_inv_rev, inv_mul_cancel_right] at this
  unfold orthAvg
  simp only [← act_mul]
  exact this.symm

lemma orthAvg_kernel (h : IsThreePointKernelAt d C K) : IsThreePointKernelAt d C (orthAvg K) :=
  ⟨((measurable_orbit h.1).stronglyMeasurable.integral_prod_right (ν := haarO d)).measurable,
    orthAvg_psd h, orthAvg_le h⟩

/-- **Averaging.**  A three-point kernel at any constant can be made even and `O(d)`-invariant. -/
theorem exists_invariant (h : IsThreePointKernelAt d C K) :
    ∃ K' : Sp d → Sp d → Sp d → ℝ, IsThreePointKernelAt d C K' ∧
      (∀ x y z, K' (-x) y z = K' x y z) ∧ (∀ x y z, K' x (-y) z = K' x y z) ∧
      ∀ (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (x y z),
        K' (rotS g x) (rotS g y) (rotS g z) = K' x y z := by
  refine ⟨orthAvg (signAvg K), orthAvg_kernel (signAvg_kernel h), fun x y z => ?_,
    fun x y z => ?_, fun g x y z => ?_⟩
  · simp only [orthAvg, act_neg, signAvg_neg₁]
  · simp only [orthAvg, act_neg, signAvg_neg₂]
  · obtain ⟨V, hV⟩ := exists_act g
    rw [← hV, ← hV, ← hV, orthAvg_inv]

end

end FejesToth.NoGo
