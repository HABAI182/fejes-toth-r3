module

public import FejesToth.NoGoDim4.PSDTest
public import FejesToth.NoGoDim4.NullSets
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Legendre expansion of bounded Borel zonal kernels on the two-sphere, and jump exclusion

`zonal_expansion`: if `γ` is a bounded Borel function and `γ ⟪u, v⟫` is a positive semidefinite
kernel on the sphere, then `γ t = ∑ s_m P_m(t)` for every `t ∈ (-1, 1)`, with `s_m ≥ 0`
summable; the only possible singular parts are jumps `J₀ = γ 1 - ∑ s_m` at `t = 1` and
`J_π = γ (-1) - ∑ (-1) ^ m s_m` at `t = -1`, with `|J_π| ≤ J₀`.  No continuity is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.NoGo

/-- The invariant probability measure on the sphere. -/
noncomputable def sph : Measure S2 := exists_sphere_measure.choose

instance : IsProbabilityMeasure sph := exists_sphere_measure.choose_spec.1

lemma sph_inv : ∀ g : E3 ≃ₗᵢ[ℝ] E3, sph.map (rotS g) = sph := exists_sphere_measure.choose_spec.2.1

lemma sph_pos : ∀ U : Set S2, IsOpen U → U.Nonempty → 0 < sph U :=
  exists_sphere_measure.choose_spec.2.2.1

lemma sph_null (N : Set ℝ) (h : sph {w | dotS (frameS 0) w ∈ N} = 0) :
    volume (N ∩ Ioo (-1) 1) = 0 := exists_sphere_measure.choose_spec.2.2.2 N h

/-- The Legendre coefficient of a zonal function. -/
noncomputable def legCoef (γ : ℝ → ℝ) (m : ℕ) : ℝ := coef sph γ m / coef sph (lgP m) m

lemma legCoef_combination {f g h : ℝ → ℝ} (hf : BddMeas f) (hg : BddMeas g) (hh : BddMeas h)
    (a b c : ℝ) (m : ℕ) : legCoef (fun t => a * f t + b * g t + c * h t) m =
      a * legCoef f m + b * legCoef g m + c * legCoef h m := by
  have hi {f : ℝ → ℝ} (hf : BddMeas f) :
      Integrable (fun w => f (dotS (frameS 0) w) * lgP m (dotS (frameS 0) w)) sph :=
    ((hf.comp (continuous_dotS _).measurable).mul (bddMeas_lgP_dotS m _)).integrable _
  have : coef sph (fun t => a * f t + b * g t + c * h t) m =
      a * coef sph f m + b * coef sph g m + c * coef sph h m := by
    unfold coef
    have e1 := integral_add ((hi hf).const_mul a) ((hi hg).const_mul b)
    have e2 := integral_add (((hi hf).const_mul a).add ((hi hg).const_mul b)) ((hi hh).const_mul c)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← e1]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) e2
    simp only [Pi.add_apply]
    ring
  unfold legCoef
  rw [this]; ring

/-- Clamping to `[-1, 1]`. -/
noncomputable def clamp (t : ℝ) : ℝ := max (-1) (min 1 t)

lemma clamp_sq (t : ℝ) : clamp t ^ 2 ≤ 1 := by
  have h1 : -1 ≤ clamp t := le_max_left _ _
  have h2 : clamp t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith

lemma clamp_eq {t : ℝ} (h : |t| ≤ 1) : clamp t = t := by
  have := abs_le.1 h
  simp only [clamp, min_eq_right this.2, max_eq_right this.1]

@[fun_prop] lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

lemma clamp_dotS (v w : S2) : clamp (dotS v w) = dotS v w := clamp_eq (abs_dotS_le v w)

section

variable {γ : ℝ → ℝ} (hγ : BddMeas γ) (hpsd : IsPSDKernel fun u v : S2 => γ (dotS u v))

/-- Partial Legendre sums. -/
noncomputable def psum (γ : ℝ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, legCoef γ m * lgP m t

/-- The reproducing kernel of the harmonics of degree below `M`. -/
noncomputable def repro (M : ℕ) (v w : S2) : ℝ :=
  ∑ m ∈ Finset.range M, (coef sph (lgP m) m)⁻¹ * lgP m (dotS v w)

lemma coef_pos (m : ℕ) : 0 < coef sph (lgP m) m := coef_self_pos sph_pos m

lemma bddMeas_repro (M : ℕ) (v : S2) : BddMeas (repro M v) :=
  BddMeas.sum fun m _ => (bddMeas_lgP_dotS m v).const_mul _

lemma bddMeas_kernel (hγ : BddMeas γ) : BddMeas fun p : S2 × S2 => γ (dotS p.1 p.2) :=
  hγ.comp continuous_dotS_uncurry.measurable

lemma repro_mul_left (hγ : BddMeas γ) (M : ℕ) (v v' : S2) :
    ∫ w, repro M v w * γ (dotS v' w) ∂sph = psum γ M (dotS v v') := by
  have h1 (m : ℕ) : Integrable
      (fun w => (coef sph (lgP m) m)⁻¹ * (γ (dotS v' w) * lgP m (dotS v w))) sph :=
    (((hγ.comp (continuous_dotS v').measurable).mul
      (bddMeas_lgP_dotS m v)).const_mul _).integrable _
  have h2 (w : S2) : repro M v w * γ (dotS v' w) =
      ∑ m ∈ Finset.range M, (coef sph (lgP m) m)⁻¹ * (γ (dotS v' w) * lgP m (dotS v w)) := by
    rw [repro, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
  simp only [h2]
  rw [integral_finsetSum _ fun m _ => h1 m, psum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, funk_hecke sph_inv hγ, legCoef, dotS_comm v' v]
  ring

lemma repro_mul_psum (γ : ℝ → ℝ) (M : ℕ) (v v' : S2) :
    ∫ w, repro M v w * psum γ M (dotS v' w) ∂sph = psum γ M (dotS v v') := by
  have h1 (l m : ℕ) : Integrable (fun w => (coef sph (lgP l) l)⁻¹ * legCoef γ m *
      (lgP l (dotS v w) * lgP m (dotS v' w))) sph :=
    (((bddMeas_lgP_dotS l v).mul (bddMeas_lgP_dotS m v')).const_mul _).integrable _
  have h2 (w : S2) : repro M v w * psum γ M (dotS v' w) =
      ∑ m ∈ Finset.range M, ∑ l ∈ Finset.range M, (coef sph (lgP l) l)⁻¹ * legCoef γ m *
        (lgP l (dotS v w) * lgP m (dotS v' w)) := by
    rw [repro, psum, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [h2]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun l _ => h1 l m]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun l _ => h1 l m]
  simp only [integral_const_mul, orthogonality sph_inv]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [ite_eq_right hl, mul_zero]) fun h => absurd hm h,
    ite_eq_left rfl]
  field_simp [(coef_pos m).ne']

include hγ hpsd

/-- Subtracting the projection onto low harmonics keeps the kernel positive (Bessel). -/
lemma remainder_psd (M : ℕ) :
    IsPSDKernel fun u v : S2 => γ (dotS u v) - psum γ M (dotS u v) := by
  refine ⟨fun u v => by simp only [dotS_comm u v], fun n u c => ?_⟩
  set g : S2 → ℝ := fun w => ∑ i, c i * repro M (u i) w with hg
  have hgb : BddMeas g := BddMeas.sum fun i _ => (bddMeas_repro M _).const_mul _
  have key {F : S2 → ℝ} {G : S2 → ℝ} (hF : BddMeas F)
      (h : ∀ i, ∫ w, repro M (u i) w * F w ∂sph = G (u i)) :
      ∫ w, g w * F w ∂sph = ∑ i, c i * G (u i) := by
    have h2 (w : S2) : g w * F w = ∑ i, c i * (repro M (u i) w * F w) := by
      rw [hg, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h2]
    rw [integral_finsetSum _ fun i _ =>
      (((bddMeas_repro M _).mul hF).const_mul _).integrable _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, h]
  have hpb (v : S2) : BddMeas fun w => psum γ M (dotS v w) :=
    BddMeas.sum fun m _ => (bddMeas_lgP_dotS m v).const_mul _
  have h1 (v : S2) : ∫ w, g w * γ (dotS v w) ∂sph = ∑ i, c i * psum γ M (dotS (u i) v) :=
    key (G := fun x => psum γ M (dotS x v)) (hγ.comp (continuous_dotS v).measurable)
      fun i => repro_mul_left hγ M _ _
  have h2 : ∫ w, g w * ∫ w', g w' * γ (dotS w w') ∂sph ∂sph =
      ∑ i, ∑ j, c i * c j * psum γ M (dotS (u i) (u j)) := by
    simp only [h1]
    rw [key (G := fun x => ∑ j, c j * psum γ M (dotS x (u j)))]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · exact BddMeas.sum fun i _ => (hpb _).const_mul _
    · intro i
      have h3 (w : S2) : repro M (u i) w * ∑ j, c j * psum γ M (dotS (u j) w) =
          ∑ j, c j * (repro M (u i) w * psum γ M (dotS (u j) w)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [h3]
      rw [integral_finsetSum _ fun j _ =>
        (((bddMeas_repro M _).mul (hpb _)).const_mul _).integrable _]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, repro_mul_psum]
  have h4 := psd_test sph hpsd (bddMeas_kernel hγ) hgb u c
  rw [h2] at h4
  simp only [h1] at h4
  refine h4.trans_eq ?_
  have h5 : ∑ i, c i * ∑ j, c j * psum γ M (dotS (u j) (u i)) =
      ∑ i, ∑ j, c i * c j * psum γ M (dotS (u i) (u j)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [dotS_comm]; ring
  rw [h5]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma legCoef_nonneg (m : ℕ) : 0 ≤ legCoef γ m := by
  have h := psd_test (n := 0) sph hpsd (bddMeas_kernel hγ)
    (bddMeas_lgP_dotS m (frameS 0)) Fin.elim0 Fin.elim0
  have h1 (w : S2) : ∫ w', lgP m (dotS (frameS 0) w') * γ (dotS w w') ∂sph =
      coef sph γ m * lgP m (dotS (frameS 0) w) := by
    simp only [mul_comm (lgP m _)]
    rw [funk_hecke sph_inv hγ, dotS_comm]
  have h2 : ∫ w, lgP m (dotS (frameS 0) w) * (coef sph γ m * lgP m (dotS (frameS 0) w)) ∂sph =
      coef sph γ m * coef sph (lgP m) m := by
    rw [coef, coef, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  simp only [h1, h2] at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero, zero_add] at h
  exact div_nonneg (nonneg_of_mul_nonneg_left h (coef_pos m)) (coef_pos m).le

lemma summable_legCoef : Summable (legCoef γ) := by
  refine summable_of_sum_range_le (c := γ 1) (legCoef_nonneg hγ hpsd) fun M => ?_
  have := (remainder_psd hγ hpsd M).diag_nonneg (frameS 0)
  simp only [dotS_self, psum, lgP_at_one, mul_one] at this
  linarith

/-- The full Legendre series, with the argument clamped to `[-1, 1]`. -/
noncomputable def lser (γ : ℝ → ℝ) (t : ℝ) : ℝ := ∑' m, legCoef γ m * lgP m (clamp t)

lemma norm_term_le (m : ℕ) (t : ℝ) : ‖legCoef γ m * lgP m (clamp t)‖ ≤ legCoef γ m := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (legCoef_nonneg hγ hpsd m)]
  exact mul_le_of_le_one_right (legCoef_nonneg hγ hpsd m) (abs_lgP_le_one m (clamp_sq t))

lemma hasSum_lser (t : ℝ) : HasSum (fun m => legCoef γ m * lgP m (clamp t)) (lser γ t) :=
  (Summable.of_norm_bounded (summable_legCoef hγ hpsd)
    fun m => norm_term_le hγ hpsd m t).hasSum

lemma continuous_lser : Continuous (lser γ) :=
  continuous_tsum (fun m => by fun_prop) (summable_legCoef hγ hpsd)
    fun m t => norm_term_le hγ hpsd m t

lemma bddMeas_lser : BddMeas (lser γ) :=
  ⟨(continuous_lser hγ hpsd).measurable, ∑' m, legCoef γ m, fun t =>
    tsum_of_norm_bounded (summable_legCoef hγ hpsd).hasSum fun m => norm_term_le hγ hpsd m t⟩

lemma bddMeas_rem : BddMeas fun t => γ t - lser γ t := by
  have := hγ.add ((bddMeas_lser hγ hpsd).const_mul (-1))
  convert this using 2
  ring

lemma limit_psd : IsPSDKernel fun u v : S2 => γ (dotS u v) - lser γ (dotS u v) := by
  refine ⟨fun u v => by simp only [dotS_comm u v], fun n u c => ?_⟩
  refine ge_of_tendsto' (f := fun M => ∑ i, ∑ j, c i * c j *
    (γ (dotS (u i) (u j)) - psum γ M (dotS (u i) (u j)))) (x := atTop) ?_
    fun M => (remainder_psd hγ hpsd M).2 n u c
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  refine (tendsto_const_nhds.sub ?_).const_mul _
  have := (hasSum_lser hγ hpsd (dotS (u i) (u j))).tendsto_sum_nat
  simpa only [clamp_dotS, psum] using this

/-- All Legendre coefficients of the remainder vanish. -/
lemma rem_orth (m : ℕ) : ∫ w, (γ (dotS (frameS 0) w) - lser γ (dotS (frameS 0) w)) *
    lgP m (dotS (frameS 0) w) ∂sph = 0 := by
  set p := frameS 0
  have hP := bddMeas_lgP_dotS m p
  have h1 : HasSum (fun l => ∫ w, legCoef γ l * lgP l (dotS p w) * lgP m (dotS p w) ∂sph)
      (∫ w, ∑' l, legCoef γ l * lgP l (dotS p w) * lgP m (dotS p w) ∂sph) := by
    refine hasSum_integral_of_summable_integral_norm (fun l =>
      (((bddMeas_lgP_dotS l p).const_mul _).mul hP).integrable _) ?_
    refine Summable.of_nonneg_of_le (fun l => integral_nonneg fun w => norm_nonneg _) (fun l => ?_)
      (summable_legCoef hγ hpsd)
    calc ∫ w, ‖legCoef γ l * lgP l (dotS p w) * lgP m (dotS p w)‖ ∂sph
        ≤ ∫ _ : S2, legCoef γ l ∂sph := by
          refine integral_mono ((((bddMeas_lgP_dotS l p).const_mul _).mul hP).integrable _).norm
            (integrable_const _) fun w => ?_
          have h2 := norm_term_le hγ hpsd l (dotS p w)
          rw [clamp_dotS] at h2
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (abs_lgP_le_one m (dotS_sq_le p w))).trans h2
      _ = legCoef γ l := by simp
  have h2 (l : ℕ) : ∫ w, legCoef γ l * lgP l (dotS p w) * lgP m (dotS p w) ∂sph =
      if l = m then coef sph γ m else 0 := by
    simp only [mul_assoc]
    rw [integral_const_mul, orthogonality sph_inv]
    split_ifs with h
    · rw [h, dotS_self, lgP_at_one, mul_one, legCoef, div_mul_cancel₀ _ (coef_pos m).ne']
    · rw [mul_zero]
  have h3 : ∫ w, lser γ (dotS p w) * lgP m (dotS p w) ∂sph = coef sph γ m := by
    have h4 (w : S2) : ∑' l, legCoef γ l * lgP l (dotS p w) * lgP m (dotS p w) =
        lser γ (dotS p w) * lgP m (dotS p w) := by
      rw [tsum_mul_right, lser, clamp_dotS]
    simp only [h2, h4] at h1
    exact h1.unique (hasSum_ite_eq m _)
  have i1 := ((hγ.comp (continuous_dotS p).measurable).mul hP).integrable sph
  have i2 := (((bddMeas_lser hγ hpsd).comp (continuous_dotS p).measurable).mul hP).integrable sph
  simp only [sub_mul]
  rw [integral_sub i1 i2, h3, coef, sub_self]

lemma rem_orth_pow (k : ℕ) : ∀ m : ℕ, ∫ w, (γ (dotS (frameS 0) w) - lser γ (dotS (frameS 0) w)) *
    (dotS (frameS 0) w ^ k * lgP m (dotS (frameS 0) w)) ∂sph = 0 := by
  set p := frameS 0
  have hR := (bddMeas_rem hγ hpsd).comp (continuous_dotS p).measurable
  have hd : BddMeas fun w => dotS p w := ⟨(continuous_dotS p).measurable, 1, abs_dotS_le p⟩
  have hpow (k : ℕ) : BddMeas fun w => dotS p w ^ k := by
    induction k with
    | zero => simpa using BddMeas.const (X := S2) 1
    | succ k ih => simpa only [pow_succ] using ih.mul hd
  induction k with
  | zero => intro m; simpa using rem_orth hγ hpsd m
  | succ k ih =>
    intro m
    have hI (m : ℕ) := (hR.mul ((hpow k).mul (bddMeas_lgP_dotS m p))).integrable sph
    rcases m with _ | m
    · have h1 := ih 1
      simp only [lgP_one, lgP_zero, mul_one, pow_succ] at h1 ⊢
      exact h1
    · have h2 (w : S2) : (γ (dotS p w) - lser γ (dotS p w)) *
          (dotS p w ^ (k + 1) * lgP (m + 1) (dotS p w)) =
          ((m : ℝ) + 2) / (2 * m + 3) * ((γ (dotS p w) - lser γ (dotS p w)) *
            (dotS p w ^ k * lgP (m + 2) (dotS p w))) +
          ((m : ℝ) + 1) / (2 * m + 3) * ((γ (dotS p w) - lser γ (dotS p w)) *
            (dotS p w ^ k * lgP m (dotS p w))) := by
        rw [lgP_rec]
        have : (m : ℝ) + 2 ≠ 0 := by positivity
        have : (2 : ℝ) * m + 3 ≠ 0 := by positivity
        field_simp
        ring
      simp only [h2]
      rw [integral_add ((hI _).const_mul _) ((hI _).const_mul _), integral_const_mul,
        integral_const_mul, ih, ih]
      simp

/-- The remainder vanishes almost everywhere. -/
lemma rem_ae_zero : volume ({t | γ t - lser γ t ≠ 0} ∩ Ioo (-1) 1) = 0 := by
  refine sph_null _ ?_
  set p := frameS 0
  set R : ℝ → ℝ := fun t => γ t - lser γ t with hR
  have hRb : BddMeas R := bddMeas_rem hγ hpsd
  have hdm : Measurable (dotS p) := (continuous_dotS p).measurable
  set ρ := sph.map (dotS p) with hρ
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
  have hpoly (q : Polynomial ℝ) : ∫ w, R (dotS p w) * q.eval (dotS p w) ∂sph = 0 := by
    have hi (k : ℕ) : Integrable (fun w => q.coeff k * (R (dotS p w) * dotS p w ^ k)) sph := by
      have hd : BddMeas fun w => dotS p w ^ k := ⟨hdm.pow_const k, 1, fun w => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_dotS_le p w)⟩
      exact (((hRb.comp hdm).mul hd).const_mul _).integrable _
    have h1 (w : S2) : R (dotS p w) * q.eval (dotS p w) =
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (R (dotS p w) * dotS p w ^ k) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun k _ => hi k]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 := rem_orth_pow hγ hpsd k 0
    simp only [lgP_zero, mul_one] at h2
    rw [integral_const_mul]
    simp only [hR]
    rw [h2, mul_zero]
  obtain ⟨B, hB⟩ := hRb.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hcont (g : ℝ → ℝ) (hg : Continuous g) : ∫ w, R (dotS p w) * g (dotS p w) ∂sph = 0 := by
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn
      (ε / (B + 1)) (by positivity)
    have hgi : Integrable (fun w => R (dotS p w) * (g (dotS p w) - q.eval (dotS p w))) sph := by
      refine Integrable.of_bound ((hRb.1.comp hdm).mul ((hg.measurable.comp hdm).sub
        (q.continuous.measurable.comp hdm))).aestronglyMeasurable (B * (ε / (B + 1)))
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (g _)]
      exact mul_le_mul (hB _) (hq _ (abs_le.1 (abs_dotS_le p w))).le (abs_nonneg _) hB0
    have hqi : Integrable (fun w => R (dotS p w) * q.eval (dotS p w)) sph := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        q.continuous.continuousOn
      refine Integrable.of_bound ((hRb.1.comp hdm).mul
        (q.continuous.measurable.comp hdm)).aestronglyMeasurable (B * C) (ae_of_all _ fun w => ?_)
      rw [norm_mul]
      exact mul_le_mul (hB _) (hC _ (abs_le.1 (abs_dotS_le p w))) (norm_nonneg _) hB0
    have h1 : ∫ w, R (dotS p w) * g (dotS p w) ∂sph =
        ∫ w, R (dotS p w) * (g (dotS p w) - q.eval (dotS p w)) ∂sph := by
      rw [← add_zero (∫ w, R (dotS p w) * (g (dotS p w) - q.eval (dotS p w)) ∂sph), ← hpoly q,
        ← integral_add hgi hqi]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [h1, zero_add]
    have h2 := norm_integral_le_of_norm_le_const (μ := sph) (C := B * (ε / (B + 1)))
      (f := fun w => R (dotS p w) * (g (dotS p w) - q.eval (dotS p w))) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (g _)]
        exact mul_le_mul (hB _) (hq _ (abs_le.1 (abs_dotS_le p w))).le (abs_nonneg _) hB0)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
    refine h2.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hzero : ∀ᵐ t ∂ρ, R t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hRb.integrable ρ).locallyIntegrable
      fun g hg _ => ?_
    have hm : Measurable fun t => g t • R t := hg.continuous.measurable.smul hRb.1
    rw [hρ, integral_map hdm.aemeasurable hm.aestronglyMeasurable]
    simpa only [smul_eq_mul, mul_comm] using hcont g hg.continuous
  have := ae_of_ae_map hdm.aemeasurable hzero
  rw [ae_iff] at this
  exact this

/-- **Jump exclusion**: the remainder vanishes at every interior point, not only almost
everywhere. -/
theorem rem_interior {c : ℝ} (hc : c ^ 2 < 1) : γ c - lser γ c = 0 := by
  set R : ℝ → ℝ := fun t => γ t - lser γ t with hR
  have hRb : BddMeas R := bddMeas_rem hγ hpsd
  have hRk : IsPSDKernel fun u v : S2 => R (dotS u v) := limit_psd hγ hpsd
  set s := √(1 - c ^ 2) with hs
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  -- an arc of the circle of angular radius `arccos c` around the pole
  let P : ℝ → E3 := fun φ => c • frame 0 + (s * Real.cos φ) • frame 1 + (s * Real.sin φ) • frame 2
  have hP (φ φ' : ℝ) : inner ℝ (P φ) (P φ') = c ^ 2 + (1 - c ^ 2) * Real.cos (φ - φ') := by
    simp only [P, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_frame,
      RCLike.conj_to_real, Real.cos_sub, ← hs2]
    norm_num
    ring
  have hPn (φ : ℝ) : ‖P φ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hP]; simp
  let W : ℝ → S2 := fun φ => ⟨P φ, by simp [hPn]⟩
  have hW : Continuous W := Continuous.subtype_mk (by simp only [P]; fun_prop) _
  have h0 (φ : ℝ) : dotS (frameS 0) (W φ) = c := by
    simp only [dotS, frameS, W, P, inner_add_right, inner_smul_right, inner_frame]
    norm_num
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let μ : Measure S2 := ν.map W
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hnull : volume {t | R (c ^ 2 + (1 - c ^ 2) * t) ≠ 0 ∧ |t| ≤ 1} = 0 := by
    have h1 := rem_ae_zero hγ hpsd
    have h2 : volume (({t | R t ≠ 0} ∩ Ioo (-1) 1) ∪ {1, -1}) = 0 :=
      measure_union_null h1 ((Set.toFinite _).measure_zero _)
    have hq : Function.Injective fun t : ℝ => c ^ 2 + (1 - c ^ 2) * t := fun a b h => by
      have h3 : (1 - c ^ 2) * (a - b) = 0 := by simp only at h; linarith
      rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
    have h3 : volume ((fun t => (1 - c ^ 2)⁻¹ * (t - c ^ 2)) ''
        (({t | R t ≠ 0} ∩ Ioo (-1) 1) ∪ {1, -1})) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (by fun_prop) h2
    refine measure_mono_null ?_ h3
    rintro t ht
    refine ⟨c ^ 2 + (1 - c ^ 2) * t, ?_, ?_⟩
    · have h4 := abs_le.1 ht.2
      have h5 : 0 < 1 - c ^ 2 := by linarith
      have h6 : c ^ 2 + (1 - c ^ 2) * t ≤ 1 := by nlinarith
      have h7 : -1 ≤ c ^ 2 + (1 - c ^ 2) * t := by nlinarith [sq_nonneg c]
      rcases h6.eq_or_lt with h8 | h8
      · exact Or.inr (Or.inl h8)
      rcases h7.eq_or_lt with h9 | h9
      · exact Or.inr (Or.inr h9.symm)
      · exact Or.inl ⟨ht.1, h9, h8⟩
    · have : 1 - c ^ 2 ≠ 0 := by linarith
      simp only
      field_simp
      ring
  have hin (φ : ℝ) : ∫ φ', R (dotS (W φ) (W φ')) ∂ν = 0 := by
    refine integral_eq_zero_of_ae ?_
    have h1 : ∀ᵐ θ : ℝ, R (c ^ 2 + (1 - c ^ 2) * Real.cos θ) = 0 := by
      have := volume_cos_preimage hnull
      rw [ae_iff]
      refine measure_mono_null ?_ this
      rintro θ hθ
      exact ⟨hθ, Real.abs_cos_le_one θ⟩
    have h2 : ∀ᵐ φ' : ℝ, R (c ^ 2 + (1 - c ^ 2) * Real.cos (φ - φ')) = 0 :=
      (Measure.measurePreserving_sub_left volume φ).quasiMeasurePreserving.ae h1
    refine ae_restrict_of_ae ?_
    filter_upwards [h2] with φ' h3
    simpa only [dotS, W, hP, Pi.zero_apply] using h3
  have hker := bddMeas_kernel hRb
  have key (x : ℝ) : 0 ≤ x ^ 2 * R 1 - 2 * x * R c := by
    have h := psd_test (n := 1) μ hRk hker (BddMeas.const 1) (fun _ => frameS 0) fun _ => x
    have e1 : ∫ w, 1 * R (dotS (frameS 0) w) ∂μ = R c := by
      simp only [one_mul]
      rw [integral_map hW.aemeasurable
        (hRb.comp (continuous_dotS _).measurable).1.aestronglyMeasurable]
      simp [h0]
    have e2 : ∫ w, 1 * ∫ w', 1 * R (dotS w w') ∂μ ∂μ = 0 := by
      simp only [one_mul]
      have hm : Measurable fun w => ∫ w', R (dotS w w') ∂μ :=
        (hker.1.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
      rw [integral_map hW.aemeasurable hm.aestronglyMeasurable]
      refine integral_eq_zero_of_ae (ae_of_all _ fun φ => ?_)
      simp only [Pi.zero_apply]
      rw [integral_map hW.aemeasurable
        (hRb.comp (continuous_dotS _).measurable).1.aestronglyMeasurable]
      exact hin φ
    rw [e2] at h
    simp only [Finset.univ_unique, Finset.sum_singleton, dotS_self, e1] at h
    linarith
  have hR1 : 0 ≤ R 1 := by simpa [dotS_self] using hRk.diag_nonneg (frameS 0)
  by_contra hne
  have h1 := key (R c / (R 1 + 1))
  have h2 : (R c / (R 1 + 1)) ^ 2 * R 1 - 2 * (R c / (R 1 + 1)) * R c =
      -(R c ^ 2 * (R 1 + 2) / (R 1 + 1) ^ 2) := by
    have : R 1 + 1 ≠ 0 := by positivity
    field_simp; ring
  have h3 : 0 < R c ^ 2 := by positivity
  have h4 : 0 < R c ^ 2 * (R 1 + 2) / (R 1 + 1) ^ 2 := by positivity
  linarith

/-- **Legendre expansion with jumps only at the poles.** -/
theorem zonal_expansion : (∀ m, 0 ≤ legCoef γ m) ∧ Summable (legCoef γ) ∧
    (∀ t : ℝ, t ^ 2 < 1 → HasSum (fun m => legCoef γ m * lgP m t) (γ t)) ∧
    |γ (-1) - ∑' m, legCoef γ m * (-1) ^ m| ≤ γ 1 - ∑' m, legCoef γ m := by
  refine ⟨legCoef_nonneg hγ hpsd, summable_legCoef hγ hpsd, fun t ht => ?_, ?_⟩
  · have h1 := hasSum_lser hγ hpsd t
    rw [clamp_eq ((sq_le_one_iff_abs_le_one _).1 ht.le)] at h1
    rwa [sub_eq_zero.1 (rem_interior hγ hpsd ht)]
  · have h1 : lser γ 1 = ∑' m, legCoef γ m := by
      simp only [lser, clamp_eq (abs_one.le), lgP_at_one, mul_one]
    have h2 : lser γ (-1) = ∑' m, legCoef γ m * (-1) ^ m := by
      simp only [lser, clamp_eq (by simp : |(-1 : ℝ)| ≤ 1), lgP_at_neg_one]
    obtain ⟨v, hv⟩ := exists_dotS (-1) (by norm_num)
    have h3 := limit_psd hγ hpsd
    have h4 := h3.two_nonneg (frameS 0) v 1 1
    have h5 := h3.two_nonneg (frameS 0) v 1 (-1)
    simp only [dotS_self, hv, h1, h2] at h4 h5
    exact abs_le.2 ⟨by linarith, by linarith⟩

end

end FejesToth.NoGo
