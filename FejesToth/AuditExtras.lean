module

public import FejesToth.Solution

/-!
# Sharpness statements and the converse decomposition

Complements to the main theorems, none of which is used in their proofs.

* `isFrameMixture_of_decomposes`, `isFrameMixture_iff_decomposes`: on antipodally symmetric Borel
  sets, the decomposition `μ = (1/3) δ_e + (2/3) ν` characterizes the frame mixtures;
* `optimal_iff_decomposes`: hence it characterizes the optimal measures;
* `dim2_sharp`: the planar constant `π / 4` is attained;
* `floor_attained`: for every `M`, copies of an orthonormal frame have ordered angle sum exactly
  `π ⌊M ^ 2 / 3⌋` and unordered angle sum exactly `(π / 2) ⌊M ^ 2 / 3⌋`.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth

/-! ### The decomposition of the optimal measures -/

/-- As a measure on lines, that is, on antipodally symmetric Borel sets, `μ` is
`(1/3) δ_e + (2/3) ν`, where `ν` is a probability measure on `e^⊥` which is invariant under a
quarter turn about `e`. This is the conclusion of `IsFrameMixture.decomposition`. -/
def Decomposes (μ : Measure S2) : Prop :=
  ∃ (e : S2) (ν : Measure S2), IsProbabilityMeasure ν ∧
      ν.real (equator e) = 1 ∧
      (∃ J : E3 ≃ₗᵢ[ℝ] E3, IsQuarterTurn e J ∧ ∀ A : Set E3, MeasurableSet A →
        (∀ v ∈ A, -v ∈ A) → ν {v | J (v : E3) ∈ A} = ν {v | (v : E3) ∈ A}) ∧
      ∀ A : Set E3, MeasurableSet A → (∀ v ∈ A, -v ∈ A) →
        μ.real {v | (v : E3) ∈ A} =
          1 / 3 * (Measure.dirac e).real {v | (v : E3) ∈ A} +
            2 / 3 * ν.real {v | (v : E3) ∈ A}

/-- **Converse of `IsFrameMixture.decomposition`.** -/
theorem isFrameMixture_of_decomposes {μ : Measure S2} [IsProbabilityMeasure μ]
    (h : Decomposes μ) : IsFrameMixture μ := by
  obtain ⟨e, ν, hν, hQ, ⟨J, hJ, hinv⟩, hμ⟩ := h
  have he : ‖(e : E3)‖ = 1 := by simp
  have hee : (inner ℝ (e : E3) (e : E3) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, he]; norm_num
  have mE : MeasurableSet {v : E3 | (inner ℝ (e : E3) v : ℝ) = 0} :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have mV {A : Set E3} (h : MeasurableSet A) : MeasurableSet {v : S2 | (v : E3) ∈ A} :=
    measurable_subtype_coe h
  have hae : ∀ᵐ v ∂ν, v ∈ equator (e : E3) := by
    rw [measureReal_def] at hQ
    exact (mem_ae_iff_prob_eq_one (mV mE)).2 ((ENNReal.toReal_eq_one_iff _).1 hQ)
  refine ⟨e, he, ?_, ?_, J, hJ, fun A mA hA => ?_⟩
  · have h1 := hμ {v | v = (e : E3) ∨ v = -(e : E3)}
      ((measurableSet_singleton _).union (measurableSet_singleton _))
      (by rintro v (rfl | rfl) <;> simp)
    have h2 : ν.real {v : S2 | (v : E3) ∈ {v | v = (e : E3) ∨ v = -(e : E3)}} = 0 := by
      rw [measureReal_def, (?_ : ν _ = 0), ENNReal.toReal_zero]
      refine measure_mono_null (t := (equator (e : E3))ᶜ) ?_ hae
      rintro v (hv | hv) h0 <;>
        simp only [equator, mem_ofPred_eq, hv, inner_neg_right, hee] at h0 <;> norm_num at h0
    rw [h2] at h1
    rw [show poles (e : E3) = {v : S2 | (v : E3) ∈ {v | v = (e : E3) ∨ v = -(e : E3)}} from rfl,
      h1]
    simp [measureReal_def]
  · have h1 := hμ _ mE (by intro v hv; simpa using hv)
    have h2 : (Measure.dirac e).real
        {v : S2 | (v : E3) ∈ {v : E3 | (inner ℝ (e : E3) v : ℝ) = 0}} = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (mV mE)]; simp
    rw [h2] at h1
    change μ.real {v : S2 | (v : E3) ∈ {v : E3 | (inner ℝ (e : E3) v : ℝ) = 0}} = _
    rw [h1]
    change _ + 2 / 3 * ν.real (equator (e : E3)) = _
    rw [hQ]; norm_num
  · have key (B : Set E3) (mB : MeasurableSet B) (hB : ∀ v ∈ B, -v ∈ B) :
        μ.real (equator (e : E3) ∩ {v | (v : E3) ∈ B}) = 2 / 3 * ν.real {v | (v : E3) ∈ B} := by
      have h1 := hμ ({v : E3 | (inner ℝ (e : E3) v : ℝ) = 0} ∩ B) (mE.inter mB)
        (fun v hv => ⟨by simpa using hv.1, hB v hv.2⟩)
      have h2 : (Measure.dirac e).real
          {v : S2 | (v : E3) ∈ {v : E3 | (inner ℝ (e : E3) v : ℝ) = 0} ∩ B} = 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ (mV (mE.inter mB))]; simp
      have h3 : ν.real {v : S2 | (v : E3) ∈ {v : E3 | (inner ℝ (e : E3) v : ℝ) = 0} ∩ B} =
          ν.real {v | (v : E3) ∈ B} := by
        rw [measureReal_def, measureReal_def]; congr 1
        refine measure_congr ?_
        filter_upwards [hae] with v hv
        exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      rw [h2, h3] at h1
      change μ.real {v : S2 | (v : E3) ∈ {v : E3 | (inner ℝ (e : E3) v : ℝ) = 0} ∩ B} = _
      rw [h1]; ring
    have a := key {v | J v ∈ A} (J.continuous.measurable mA) (fun v hv => by simpa using hA _ hv)
    have b := key A mA hA
    have c : ν.real {v | J (v : E3) ∈ A} = ν.real {v | (v : E3) ∈ A} := by
      rw [measureReal_def, measureReal_def, hinv A mA hA]
    have : μ.real (equator (e : E3) ∩ {v | J (v : E3) ∈ A}) =
        μ.real (equator (e : E3) ∩ {v | (v : E3) ∈ A}) := by
      rw [b, ← c]; exact a
    rw [measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

theorem isFrameMixture_iff_decomposes {μ : Measure S2} [IsProbabilityMeasure μ] :
    IsFrameMixture μ ↔ Decomposes μ :=
  ⟨fun h => h.decomposition, isFrameMixture_of_decomposes⟩

/-- **Classification of the optimal measures**, stated with the decomposition. -/
theorem optimal_iff_decomposes (μ : Measure S2) [IsProbabilityMeasure μ] :
    ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3 ↔ Decomposes μ :=
  (optimal_measure_classification μ).trans isFrameMixture_iff_decomposes

/-! ### The planar constant -/

/-- The standard basis vectors of the plane, as points of the unit circle. -/
noncomputable def planeFrame (i : Fin 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- The planar constant `π / 4` is attained by the uniform measure on two orthogonal vectors. -/
theorem dim2_sharp : ∃ μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
    IsProbabilityMeasure μ ∧ ∫ x, ∫ y, lineAngle (x : EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 2)) ∂μ ∂μ = Real.pi / 4 := by
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (2⁻¹ : ENNReal) • (Measure.dirac (planeFrame 0) + Measure.dirac (planeFrame 1))
  have hμ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) :
      ∫ x, f x ∂μ = 2⁻¹ * (f (planeFrame 0) + f (planeFrame 1)) := by
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
    simp
  refine ⟨μ, ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩, ?_⟩
  simp only [hμ]
  simp [lineAngle, planeFrame, EuclideanSpace.inner_single_left]
  ring

/-! ### The floor constant is attained for every number of lines -/

lemma count_same_mod (M : ℕ) :
    ∑ b ∈ Finset.range M, (if M % 3 = b % 3 then 0 else 1) = M - M / 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases lt_or_ge M 3 with h | h
    · interval_cases M <;> simp [Finset.sum_range_succ]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := ih m (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        show (m + 3) % 3 = m % 3 by omega, this]
      split_ifs <;> omega

lemma count_all_mod (M : ℕ) : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
    (if a % 3 = b % 3 then 0 else 1) = 2 * (M ^ 2 / 3) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (if a % 3 = b % 3 then 0 else 1) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        (if a % 3 = b % 3 then 0 else 1) +
          2 * ∑ b ∈ Finset.range M, (if M % 3 = b % 3 then 0 else 1) := by
      rw [Finset.sum_range_succ,
        Finset.sum_range_succ (fun b => if M % 3 = b % 3 then 0 else 1)]
      simp_rw [Finset.sum_range_succ _ M]
      rw [Finset.sum_add_distrib]
      have : ∑ a ∈ Finset.range M, (if a % 3 = M % 3 then 0 else 1) =
          ∑ b ∈ Finset.range M, (if M % 3 = b % 3 then 0 else 1) :=
        Finset.sum_congr rfl fun b _ => by simp only [eq_comm]
      rw [this]; simp; ring
    rw [e, ih, count_same_mod]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ M = 3 * q + r :=
      ⟨M / 3, M % 3, by omega, by omega⟩
    have h1 : (3 * q + r) ^ 2 = 3 * (3 * q ^ 2 + 2 * q * r) + r ^ 2 := by ring
    have h2 : (3 * q + r + 1) ^ 2 =
      3 * (3 * q ^ 2 + 2 * q * r + 2 * q) + (r + 1) ^ 2 := by ring
    rw [h1, h2]
    interval_cases r <;> omega

/-- **Sharpness for every `M`.**  Distributing `M` lines as evenly as possible over the axes of an
orthonormal frame attains `π ⌊M ^ 2 / 3⌋` over ordered pairs and `(π / 2) ⌊M ^ 2 / 3⌋` over
unordered pairs. -/
theorem floor_attained (M : ℕ) : ∃ x : Fin M → E3, (∀ i, ‖x i‖ = 1) ∧
    ∑ i, ∑ j, lineAngle (x i) (x j) = Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) ∧
    ∑ p : Fin M × Fin M with p.1 < p.2, lineAngle (x p.1) (x p.2) =
      Real.pi / 2 * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  let x : Fin M → E3 := fun a => frame ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩
  have hx (i : Fin M) : ‖x i‖ = 1 := norm_frame _
  have ordered : ∑ i, ∑ j, lineAngle (x i) (x j) = Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
    have h (i j : Fin M) : lineAngle (x i) (x j) =
        Real.pi / 2 * (((if (i : ℕ) % 3 = (j : ℕ) % 3 then 0 else 1 : ℕ)) : ℝ) := by
      simp only [x]
      rw [lineAngle_frame]
      simp only [Fin.mk.injEq]
      split_ifs <;> simp
    simp_rw [h, ← Finset.mul_sum]
    have := count_all_mod M
    rw [← Fin.sum_univ_eq_sum_range
      (fun a => ∑ b ∈ Finset.range M, if a % 3 = b % 3 then 0 else 1)] at this
    simp_rw [← Fin.sum_univ_eq_sum_range (fun b => if _ % 3 = b % 3 then 0 else 1)] at this
    have h' : ∑ i : Fin M, ∑ j : Fin M,
        (((if (i : ℕ) % 3 = (j : ℕ) % 3 then 0 else 1 : ℕ)) : ℝ) =
          ((2 * (M ^ 2 / 3) : ℕ) : ℝ) := by
      rw [← this]; push_cast; rfl
    rw [h']; push_cast; ring
  refine ⟨x, hx, ordered, ?_⟩
  have := sum_eq_two_mul_pairs x hx
  linarith

end FejesToth
