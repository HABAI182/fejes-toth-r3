module

public import FejesToth.NoGoDim4.LegendreBounds
public import FejesToth.NoGoDim4.SphereMeasure

/-!
# The Funk–Hecke identity on the two-sphere

For an isometry-invariant probability measure `σ` on the sphere, a bounded measurable zonal
function `f ⟪v, ·⟫` convolved with `lgP m` is a multiple of `lgP m`.  The proof averages over
rotations about the axis `v` and uses the product formula `lgP_product`.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.NoGo

/-- The inner product of two points of the sphere. -/
noncomputable def dotS (v w : S2) : ℝ := inner ℝ (v : E3) (w : E3)

lemma dotS_comm (v w : S2) : dotS v w = dotS w v := real_inner_comm _ _

lemma dotS_self (v : S2) : dotS v v = 1 := by simp [dotS]

lemma abs_dotS_le (v w : S2) : |dotS v w| ≤ 1 := by
  simpa [dotS] using abs_real_inner_le_norm (v : E3) (w : E3)

lemma dotS_sq_le (v w : S2) : dotS v w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_dotS_le v w)

@[fun_prop] lemma continuous_dotS (v : S2) : Continuous (dotS v) := by unfold dotS; fun_prop

lemma continuous_dotS_uncurry : Continuous fun p : S2 × S2 => dotS p.1 p.2 := by
  unfold dotS; fun_prop

lemma dotS_rotS (g : E3 ≃ₗᵢ[ℝ] E3) (v w : S2) : dotS (rotS g v) (rotS g w) = dotS v w := by
  simp [dotS]

/-- A bounded measurable function. -/
def BddMeas {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ B, ∀ x, |f x| ≤ B

namespace BddMeas

variable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}

lemma integrable (h : BddMeas f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  integrable_of_bdd h.1 h.2.choose_spec

lemma mul (h : BddMeas f) (h' : BddMeas g) : BddMeas fun x => f x * g x := by
  obtain ⟨hm, B, hB⟩ := h
  obtain ⟨hm', B', hB'⟩ := h'
  exact ⟨hm.mul hm', B * B', fun x => by
    rw [abs_mul]; exact mul_le_mul (hB x) (hB' x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))⟩

lemma add (h : BddMeas f) (h' : BddMeas g) : BddMeas fun x => f x + g x := by
  obtain ⟨hm, B, hB⟩ := h
  obtain ⟨hm', B', hB'⟩ := h'
  exact ⟨hm.add hm', B + B', fun x => (abs_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩

lemma const (c : ℝ) : BddMeas fun _ : X => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma const_mul (h : BddMeas f) (c : ℝ) : BddMeas fun x => c * f x := (const c).mul h

lemma comp {Y : Type*} [MeasurableSpace Y] {φ : Y → X} (h : BddMeas f) (hφ : Measurable φ) :
    BddMeas fun y => f (φ y) := ⟨h.1.comp hφ, h.2.imp fun _ hB _ => hB _⟩

lemma sum {ι : Type*} {s : Finset ι} {F : ι → X → ℝ} (h : ∀ i ∈ s, BddMeas (F i)) :
    BddMeas fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end BddMeas

lemma bddMeas_lgP {X : Type*} [MeasurableSpace X] (m : ℕ) {φ : X → ℝ} (hφ : Measurable φ)
    (h : ∀ x, φ x ^ 2 ≤ 1) : BddMeas fun x => lgP m (φ x) :=
  ⟨(continuous_lgP m).measurable.comp hφ, 1, fun x => abs_lgP_le_one m (h x)⟩

lemma bddMeas_lgP_dotS (m : ℕ) (v : S2) : BddMeas fun w => lgP m (dotS v w) :=
  bddMeas_lgP m (continuous_dotS v).measurable (dotS_sq_le v)

/-- Rotations about the axis `v`, in coordinates. -/
lemma exists_axis_rotation (v v' : S2) : ∃ A B : S2 → ℝ, Continuous A ∧ Continuous B ∧
    (∀ w, A w ^ 2 + B w ^ 2 = (1 - dotS v v' ^ 2) * (1 - dotS v w ^ 2)) ∧
    ∀ φ : ℝ, ∃ g : E3 ≃ₗᵢ[ℝ] E3, ∀ w, dotS v (rotS g w) = dotS v w ∧
      dotS v' (rotS g w) = dotS v v' * dotS v w + A w * Real.cos φ + B w * Real.sin φ := by
  obtain ⟨g₀, hg₀⟩ := exists_isometry_of_gram (fun _ : Unit => frame 0) (fun _ => (v : E3))
    fun _ _ => by simp [norm_frame]
  have hv : g₀ (frame 0) = v := hg₀ ()
  set b : OrthonormalBasis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).map g₀ with hb
  have hb0 : b 0 = v := by rw [← hv]; simp [hb, frame]
  have ho (i j : Fin 3) : inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    b.inner_eq_ite i j
  have hexp (x y : E3) : inner ℝ x y = inner ℝ (b 0) x * inner ℝ (b 0) y +
      inner ℝ (b 1) x * inner ℝ (b 1) y + inner ℝ (b 2) x * inner ℝ (b 2) y := by
    rw [← b.sum_inner_mul_inner x y, Fin.sum_univ_three]
    simp only [real_inner_comm x]
  have hun (w : S2) : inner ℝ (b 0) (w : E3) ^ 2 + inner ℝ (b 1) (w : E3) ^ 2 +
      inner ℝ (b 2) (w : E3) ^ 2 = 1 := by
    have := hexp w w
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w] at this
    linarith
  refine ⟨fun w => inner ℝ (b 1) (v' : E3) * inner ℝ (b 1) (w : E3) +
      inner ℝ (b 2) (v' : E3) * inner ℝ (b 2) (w : E3),
    fun w => inner ℝ (b 2) (v' : E3) * inner ℝ (b 1) (w : E3) -
      inner ℝ (b 1) (v' : E3) * inner ℝ (b 2) (w : E3), by fun_prop, by fun_prop, fun w => ?_,
    fun φ => ?_⟩
  · have h1 := hun w
    have h2 := hun v'
    simp only [dotS, ← hb0]
    linear_combination (inner ℝ (b 1) (w : E3) ^ 2 + inner ℝ (b 2) (w : E3) ^ 2) * h2 +
      (1 - inner ℝ (b 0) (v' : E3) ^ 2) * h1
  · obtain ⟨g, hg⟩ := exists_isometry_of_gram (fun i => b i)
      ![b 0, Real.cos φ • b 1 + Real.sin φ • b 2, -(Real.sin φ) • b 1 + Real.cos φ • b 2] (by
        have hcs := Real.cos_sq_add_sin_sq φ
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [-inner_self_eq_norm_sq_to_K, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, ho] <;>
          linarith)
    have g0 : g (b 0) = b 0 := hg 0
    have g1 : g (b 1) = Real.cos φ • b 1 + Real.sin φ • b 2 := hg 1
    have g2 : g (b 2) = -(Real.sin φ) • b 1 + Real.cos φ • b 2 := hg 2
    refine ⟨g, fun w => ?_⟩
    have e (i : Fin 3) : inner ℝ (g (b i)) (g (w : E3)) = inner ℝ (b i) (w : E3) := by simp
    have e0 : inner ℝ (b 0) (g (w : E3)) = inner ℝ (b 0) (w : E3) := by rw [← e 0, g0]
    have e1 := e 1
    have e2 := e 2
    rw [g1] at e1
    rw [g2] at e2
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at e1 e2
    have hcs := Real.cos_sq_add_sin_sq φ
    have e1' : inner ℝ (b 1) (g (w : E3)) = Real.cos φ * inner ℝ (b 1) (w : E3) -
        Real.sin φ * inner ℝ (b 2) (w : E3) := by
      linear_combination Real.cos φ * e1 - Real.sin φ * e2 - inner ℝ (b 1) (g (w : E3)) * hcs
    have e2' : inner ℝ (b 2) (g (w : E3)) = Real.sin φ * inner ℝ (b 1) (w : E3) +
        Real.cos φ * inner ℝ (b 2) (w : E3) := by
      linear_combination Real.sin φ * e1 + Real.cos φ * e2 - inner ℝ (b 2) (g (w : E3)) * hcs
    refine ⟨by simp only [dotS, coe_rotS, ← hb0, e0], ?_⟩
    simp only [dotS, coe_rotS, ← hb0]
    rw [hexp (v' : E3) (g (w : E3)), e0, e1', e2']
    ring

section

variable {σ : Measure S2}

lemma integral_rotS (hσ : ∀ g : E3 ≃ₗᵢ[ℝ] E3, σ.map (rotS g) = σ) (g : E3 ≃ₗᵢ[ℝ] E3) {f : S2 → ℝ}
    (hf : Measurable f) : ∫ w, f (rotS g w) ∂σ = ∫ w, f w ∂σ := by
  conv_rhs => rw [← hσ g]
  exact (integral_map (continuous_rotS g).aemeasurable hf.aestronglyMeasurable).symm

/-- The (unnormalized) Legendre coefficient of `f`. -/
noncomputable def coef (σ : Measure S2) (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ w, f (dotS (frameS 0) w) * lgP m (dotS (frameS 0) w) ∂σ

lemma coef_eq (hσ : ∀ g : E3 ≃ₗᵢ[ℝ] E3, σ.map (rotS g) = σ) {f : ℝ → ℝ} (hf : Measurable f)
    (m : ℕ) (v : S2) : ∫ w, f (dotS v w) * lgP m (dotS v w) ∂σ = coef σ f m := by
  obtain ⟨g, hg⟩ := exists_isometry_of_gram (fun _ : Unit => frame 0) (fun _ => (v : E3))
    fun _ _ => by simp [norm_frame]
  have hv : rotS g (frameS 0) = v := Subtype.ext (hg ())
  have hm : Measurable fun w => f (dotS v w) * lgP m (dotS v w) :=
    (hf.comp (continuous_dotS v).measurable).mul
      ((continuous_lgP m).measurable.comp (continuous_dotS v).measurable)
  rw [← integral_rotS hσ g hm, ← hv]
  simp only [dotS_rotS, coef]

variable [IsProbabilityMeasure σ]

/-- **Funk–Hecke.** -/
theorem funk_hecke (hσ : ∀ g : E3 ≃ₗᵢ[ℝ] E3, σ.map (rotS g) = σ) {f : ℝ → ℝ} (hf : BddMeas f)
    (m : ℕ) (v v' : S2) :
    ∫ w, f (dotS v w) * lgP m (dotS v' w) ∂σ = coef σ f m * lgP m (dotS v v') := by
  obtain ⟨A, B, hA, hB, hAB, hrot⟩ := exists_axis_rotation v v'
  set I := ∫ w, f (dotS v w) * lgP m (dotS v' w) ∂σ with hI
  set X : ℝ → S2 → ℝ := fun φ w =>
    dotS v v' * dotS v w + A w * Real.cos φ + B w * Real.sin φ with hX
  have hfm : Measurable fun w => f (dotS v w) := hf.1.comp (continuous_dotS v).measurable
  have hXc : Continuous fun p : ℝ × S2 => X p.1 p.2 := by
    simp only [hX]; fun_prop
  have h1 (φ : ℝ) : ∫ w, f (dotS v w) * lgP m (X φ w) ∂σ = I := by
    obtain ⟨g, hg⟩ := hrot φ
    have hm : Measurable fun w => f (dotS v w) * lgP m (dotS v' w) :=
      hfm.mul ((continuous_lgP m).measurable.comp (continuous_dotS v').measurable)
    rw [hI, ← integral_rotS hσ g hm]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [(hg w).1, (hg w).2, hX]
  have hXb (φ : ℝ) (w : S2) : X φ w ^ 2 ≤ 1 := by
    obtain ⟨g, hg⟩ := hrot φ
    simp only [hX, ← (hg w).2]
    exact dotS_sq_le _ _
  have hint : Integrable (Function.uncurry fun φ w => f (dotS v w) * lgP m (X φ w))
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod σ) := by
    have : BddMeas fun p : ℝ × S2 => f (dotS v p.2) * lgP m (X p.1 p.2) :=
      ((hf.comp (continuous_dotS v).measurable).comp measurable_snd).mul
        (bddMeas_lgP m hXc.measurable fun p => hXb _ _)
    have hf : IsFiniteMeasure (volume.restrict (uIoc 0 (2 * Real.pi))) := by
      unfold uIoc; infer_instance
    exact this.integrable _
  have h2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ w, f (dotS v w) * lgP m (X φ w) ∂σ =
      ∫ w, (∫ φ in (0 : ℝ)..(2 * Real.pi), f (dotS v w) * lgP m (X φ w)) ∂σ :=
    intervalIntegral_integral_swap hint
  have h3 (w : S2) : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (dotS v w) * lgP m (X φ w) =
      2 * Real.pi * lgP m (dotS v v') * (f (dotS v w) * lgP m (dotS v w)) := by
    rw [intervalIntegral.integral_const_mul,
      lgP_product m (dotS_sq_le _ _) (dotS_sq_le _ _) (hAB w)]
    ring
  simp only [h1, h3] at h2
  rw [intervalIntegral.integral_const, integral_const_mul, coef_eq hσ hf.1, sub_zero,
    smul_eq_mul] at h2
  have : 2 * Real.pi ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  rw [h2]; ring

lemma inner_frame (i j : Fin 3) : inner ℝ (frame i) (frame j) = if i = j then (1 : ℝ) else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp [norm_frame]
  · simp [frame, EuclideanSpace.inner_single_left, h]

/-- Every number in `[-1, 1]` is an inner product of the pole with a point of the sphere. -/
lemma exists_dotS (t : ℝ) (ht : t ^ 2 ≤ 1) : ∃ v : S2, dotS (frameS 0) v = t := by
  refine ⟨⟨t • frame 0 + √(1 - t ^ 2) • frame 1, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq]
    have h : √(1 - t ^ 2) * √(1 - t ^ 2) = 1 - t ^ 2 := Real.mul_self_sqrt (by linarith)
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_frame,
      RCLike.conj_to_real]
    norm_num
    linarith
  · simp only [dotS, frameS, inner_add_right, inner_smul_right, inner_frame]
    norm_num

lemma lgP_injective {l m : ℕ} (h : ∀ t : ℝ, t ^ 2 ≤ 1 → lgP l t = lgP m t) : l = m := by
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have h1 := (hasDerivAt_lgP_one l).hasDerivWithinAt (s := Icc (-1) 1)
  have h2 := ((hasDerivAt_lgP_one m).hasDerivWithinAt (s := Icc (-1) 1)).congr
    (f₁ := lgP l) (fun t ht => h t (by nlinarith [ht.1, ht.2])) (h 1 (by norm_num))
  have h3 := hu.eq_deriv _ h1 h2
  have h4 : ((l : ℝ) - m) * (l + m + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact_mod_cast sub_eq_zero.1 h5
  · have : (0 : ℝ) < l + m + 1 := by positivity
    linarith

/-- Orthogonality. -/
lemma orthogonality (hσ : ∀ g : E3 ≃ₗᵢ[ℝ] E3, σ.map (rotS g) = σ) (l m : ℕ) (v v' : S2) :
    ∫ w, lgP l (dotS v w) * lgP m (dotS v' w) ∂σ =
      if l = m then coef σ (lgP m) m * lgP m (dotS v v') else 0 := by
  -- clamp the polynomials outside `[-1, 1]` to make them bounded
  have key (l m : ℕ) (v v' : S2) : ∫ w, lgP l (dotS v w) * lgP m (dotS v' w) ∂σ =
      coef σ (lgP l) m * lgP m (dotS v v') := by
    set f : ℝ → ℝ := fun t => lgP l (max (-1) (min 1 t)) with hf
    have hfb : BddMeas f := bddMeas_lgP l (by fun_prop) fun t => by
      have h1 : -1 ≤ max (-1) (min 1 t) := le_max_left _ _
      have h2 : max (-1) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      nlinarith
    have he (v w : S2) : f (dotS v w) = lgP l (dotS v w) := by
      have := abs_le.1 (abs_dotS_le v w)
      simp only [hf, min_eq_right this.2, max_eq_right this.1]
    have := funk_hecke hσ hfb m v v'
    simpa only [he, coef] using this
  split_ifs with hlm
  · rw [hlm]; exact key m m v v'
  · have hc : coef σ (lgP l) m = coef σ (lgP m) l := by
      simp only [coef, mul_comm]
    have h (t : ℝ) (ht : t ^ 2 ≤ 1) : coef σ (lgP l) m * (lgP m t - lgP l t) = 0 := by
      obtain ⟨u, rfl⟩ := exists_dotS t ht
      have h1 := key l m (frameS 0) u
      have h2 := key m l u (frameS 0)
      simp only [mul_comm (lgP m _)] at h2
      rw [h1, ← hc, dotS_comm u] at h2
      linarith
    rw [key]
    by_cases h0 : coef σ (lgP l) m = 0
    · rw [h0, zero_mul]
    · exact absurd (lgP_injective fun t ht =>
        (sub_eq_zero.1 ((mul_eq_zero.1 (h t ht)).resolve_left h0)).symm) hlm

lemma coef_self_pos (ho : ∀ U : Set S2, IsOpen U → U.Nonempty → 0 < σ U) (m : ℕ) :
    0 < coef σ (lgP m) m := by
  have hc : Continuous fun w : S2 => lgP m (dotS (frameS 0) w) * lgP m (dotS (frameS 0) w) := by
    fun_prop
  have hi : Integrable (fun w : S2 => lgP m (dotS (frameS 0) w) * lgP m (dotS (frameS 0) w)) σ :=
    ((bddMeas_lgP_dotS m _).mul (bddMeas_lgP_dotS m _)).integrable _
  rw [coef, integral_pos_iff_support_of_nonneg (fun w => mul_self_nonneg _) hi]
  refine ho _ (hc.isOpen_support) ⟨frameS 0, ?_⟩
  simp [dotS_self, lgP_at_one]

end

end FejesToth.NoGo
