module

public import FejesToth.Statement
public import FejesToth.NoGoDim4.Gram
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# An invariant probability measure on the two-sphere

`exists_sphere_measure` packages the only facts needed later: invariance under isometries, full
support, and the fact that a set of heights `⟪v, w⟫` which is null on the sphere is Lebesgue-null.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace FejesToth.NoGo

/-- The action of a linear isometry on the unit sphere. -/
noncomputable def rotS {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨g w, by simp⟩

@[simp] lemma coe_rotS {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (rotS g w : EuclideanSpace ℝ (Fin n)) = g w := rfl

lemma continuous_rotS {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (rotS g) :=
  Continuous.subtype_mk (g.continuous.comp continuous_subtype_val) _

lemma toSphere_map_rotS (g : E3 ≃ₗᵢ[ℝ] E3) :
    ((volume : Measure E3).toSphere).map (rotS g) = (volume : Measure E3).toSphere := by
  ext s hs
  rw [Measure.map_apply (continuous_rotS g).measurable hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((continuous_rotS g).measurable hs)]
  congr 1
  rw [← (g.measurePreserving).measure_preimage_equiv
    (f := g.toHomeomorph.toMeasurableEquiv) (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  simp only [mem_smul, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hys⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨by simpa using hy, hys⟩, by simp⟩
  · rintro ⟨r, hr, y, ⟨hy, hys⟩, h⟩
    refine ⟨r, hr, g.symm y, ⟨by simpa using hy, ?_⟩, ?_⟩
    · convert hys using 1
      ext1; simp
    · have : g x = r • y := h.symm
      rw [← map_smul, ← this]; simp

/-- Heights which are null on the sphere are Lebesgue-null. -/
lemma volume_heights_null {N : Set ℝ}
    (h : (volume : Measure E3).toSphere {w : S2 | inner ℝ (frame 0) (w : E3) ∈ N} = 0) :
    volume (N ∩ Ioo (-1) 1) = 0 := by
  set Z : Set S2 := {w | inner ℝ (frame 0) (w : E3) ∈ N} with hZ
  -- the cone over `Z` is null in space
  have h1 : (volume : Measure E3) {x : E3 | x ≠ 0 ∧ ‖x‖⁻¹ * x 0 ∈ N} = 0 := by
    have hq := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3).toSphere)
      (ν := Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))).comp
      ((volume : Measure E3).measurePreserving_homeomorphUnitSphereProd).quasiMeasurePreserving
    have h2 := hq.preimage_null h
    rw [comap_subtype_coe_apply (measurableSet_singleton _).compl] at h2
    refine measure_mono_null (fun x hx => ?_) h2
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    simpa [hZ, frame, EuclideanSpace.inner_single_left, inner_smul_right] using hx.2
  have h3 : ∀ᵐ x : E3, x ≠ 0 → ‖x‖⁻¹ * x 0 ∉ N := by
    rw [ae_iff]; simpa using h1
  -- Fubini in the coordinates `(x 0, (x 1, x 2))`
  have h4 := (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae h3
  have h5 := ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    _).quasiMeasurePreserving.ae h4
  have h6 := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin 2 → ℝ)))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h5
  have h7 := Measure.ae_ae_of_ae_prod h6
  have h8 : ∀ᵐ y : Fin 2 → ℝ, y ≠ 0 := by
    rw [ae_iff]; simp
  obtain ⟨y, hy, hy0⟩ := (h7.and h8).exists
  set ρ := y 0 ^ 2 + y 1 ^ 2 with hρ
  have hρ0 : 0 < ρ := by
    by_contra hne
    refine hy0 (funext fun i => ?_)
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  set f : ℝ → ℝ := fun z => (√(z ^ 2 + ρ))⁻¹ * z with hf
  have hpos (z : ℝ) : 0 < z ^ 2 + ρ := by positivity
  have h9 : volume {z | f z ∈ N} = 0 := by
    have : ∀ᵐ z : ℝ, f z ∉ N := by
      filter_upwards [hy] with z hz
      have hz' : WithLp.toLp 2 (Fin.cons z y : Fin 3 → ℝ) ≠ 0 →
          ‖WithLp.toLp 2 (Fin.cons z y : Fin 3 → ℝ)‖⁻¹ * z ∉ N := by
        simpa using hz
      have e0 : ‖WithLp.toLp 2 (Fin.cons z y : Fin 3 → ℝ)‖ = √(z ^ 2 + ρ) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        simp only [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, hρ]
        simp
        rfl
      rw [e0] at hz'
      refine hz' fun h0 => ?_
      rw [h0, norm_zero] at e0
      exact (Real.sqrt_pos.2 (hpos z)).ne e0
    rw [ae_iff] at this; simpa using this
  have hd : DifferentiableOn ℝ f {z | f z ∈ N} := fun z _ => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℝ (fun z : ℝ => z ^ 2 + ρ) z := by fun_prop
    exact ((h1.sqrt (hpos z).ne').inv (Real.sqrt_pos.2 (hpos z)).ne').mul differentiableAt_id
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd h9)
  rintro t ⟨htN, ht1, ht2⟩
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hft : f (√(ρ / (1 - t ^ 2)) * t) = t := by
    simp only [hf]
    have : (√(ρ / (1 - t ^ 2)) * t) ^ 2 + ρ = ρ / (1 - t ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]
  exact ⟨_, by change f _ ∈ N; rwa [hft], hft⟩

/-- An isometry-invariant probability measure on the two-sphere with full support, whose null sets
of heights are Lebesgue-null. -/
theorem exists_sphere_measure : ∃ σ : Measure S2, IsProbabilityMeasure σ ∧
    (∀ g : E3 ≃ₗᵢ[ℝ] E3, σ.map (rotS g) = σ) ∧ (∀ U : Set S2, IsOpen U → U.Nonempty → 0 < σ U) ∧
    ∀ N : Set ℝ, σ {w : S2 | inner ℝ (frame 0) (w : E3) ∈ N} = 0 →
      volume (N ∩ Ioo (-1) 1) = 0 := by
  set τ := (volume : Measure E3).toSphere with hτ
  have hne : τ ≠ 0 := Measure.toSphere_ne_zero _
  have hu : τ univ ≠ 0 := fun h => hne (Measure.measure_univ_eq_zero.1 h)
  have ht : τ univ ≠ ⊤ := measure_ne_top _ _
  have hi : (τ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ht
  refine ⟨(τ univ)⁻¹ • τ, ⟨?_⟩, fun g => ?_, fun U hU hUn => ?_, fun N h => ?_⟩
  · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hu ht]
  · rw [Measure.map_smul _ (continuous_rotS g).aemeasurable, toSphere_map_rotS]
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos hi (hU.measure_pos _ hUn).ne'
  · rw [smul_apply, smul_eq_mul, mul_eq_zero] at h
    exact volume_heights_null (h.resolve_left hi)

end FejesToth.NoGo
