module

public import FejesToth.NoGoDim4.Averaging
public import FejesToth.NoGoDim4.Cauchy

/-!
# Forced identities for exact three-point kernels in dimension at least four

From equality on finitely supported frame measures:

* `row_sum`: every orthonormal frame of a plane through `x`, completed by a frame of the orthogonal
  complement, is annihilated by `K_x` (J1, J3);
* `J2`: `K_x(n, n') = C - (π / 2) sin² δ` for `n, n' ⟂ x`, from the bounded Cauchy equation;
* `J4`, `J5`, `J6`: the values at a pole, on coplanar triples, and with one perpendicular line.
-/

@[expose] public section

open Real

namespace FejesToth.NoGo

/-- A bounded invariant family of positive semidefinite kernels, as a function on all of
`ℝ ^ (n + 4)`; only unit vectors matter. -/
structure InvBase (n : ℕ)
    (k : EuclideanSpace ℝ (Fin (n + 4)) → EuclideanSpace ℝ (Fin (n + 4)) →
      EuclideanSpace ℝ (Fin (n + 4)) → ℝ) : Prop where
  psd : ∀ x, IsPSDKernel (k x)
  inv : ∀ (g : EuclideanSpace ℝ (Fin (n + 4)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 4))) (x y z),
    ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → k (g x) (g y) (g z) = k x y z
  neg₁ : ∀ x y z, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → k (-x) y z = k x y z
  neg₂ : ∀ x y z, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → k x (-y) z = k x y z
  bdd : ∃ B, ∀ x y z, |k x y z| ≤ B

/-- An exact invariant kernel. No measurability is required. -/
structure InvKernel (n : ℕ)
    (k : EuclideanSpace ℝ (Fin (n + 4)) → EuclideanSpace ℝ (Fin (n + 4)) →
      EuclideanSpace ℝ (Fin (n + 4)) → ℝ) : Prop extends InvBase n k where
  ineq : ∀ x y z, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → k x y z + k y x z + k z x y ≤
    3 * Cd (n + 4) - lineAngle x y - lineAngle y z - lineAngle x z

/-- An invariant kernel at the constant `C`, measurable along continuous curves. -/
structure InvKernelAt (n : ℕ) (C : ℝ)
    (k : EuclideanSpace ℝ (Fin (n + 4)) → EuclideanSpace ℝ (Fin (n + 4)) →
      EuclideanSpace ℝ (Fin (n + 4)) → ℝ) : Prop extends InvBase n k where
  ineq : ∀ x y z, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → k x y z + k y x z + k z x y ≤
    3 * C - lineAngle x y - lineAngle y z - lineAngle x z
  bound : ∀ x y z, |k x y z| ≤ 9 * C
  meas : ∀ (x y) (c : ℝ → EuclideanSpace ℝ (Fin (n + 4))), Continuous c → (∀ t, ‖c t‖ = 1) →
    Measurable fun t => k x y (c t)

/-- The averaged kernel, transported to vectors. -/
theorem exists_invKernelAt {n : ℕ} {C : ℝ} {K : Sp (n + 4) → Sp (n + 4) → Sp (n + 4) → ℝ}
    (h : IsThreePointKernelAt (n + 4) C K) : ∃ k, InvKernelAt n C k := by
  classical
  obtain ⟨K', hK, hn1, hn2, hg⟩ := exists_invariant h
  have hbd := hK.abs_le
  obtain ⟨hm, hp, hi⟩ := hK
  let o : Sp (n + 4) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let S : EuclideanSpace ℝ (Fin (n + 4)) → Sp (n + 4) := fun x =>
    if h : ‖x‖ = 1 then ⟨x, by simpa using h⟩ else o
  have hS {x} (h : ‖x‖ = 1) : (S x : EuclideanSpace ℝ (Fin (n + 4))) = x := by simp [S, h]
  have hSn {x} (h : ‖x‖ = 1) : S (-x) = -S x := Subtype.ext (by
    rw [hS (by rwa [norm_neg]), coe_neg_sphere, hS h])
  refine ⟨fun x y z => K' (S x) (S y) (S z), ⟨⟨fun x => (hp _).comp S, fun g x y z hx hy hz => ?_,
    fun x y z hx _ _ => ?_, fun x y z _ hy _ => ?_, ⟨_, fun x y z => hbd _ _ _⟩⟩,
    fun x y z hx hy hz => ?_, fun x y z => hbd _ _ _, fun x y c hc h1 => ?_⟩⟩
  · have e {x} (h : ‖x‖ = 1) : S (g x) = rotS g (S x) := Subtype.ext (by
      rw [hS (by simpa using h), coe_rotS, hS h])
    simp only [e hx, e hy, e hz, hg]
  · simp only [hSn hx, hn1]
  · simp only [hSn hy, hn2]
  · simpa only [hS hx, hS hy, hS hz] using hi (S x) (S y) (S z)
  · have hSc : Continuous fun t => S (c t) := by
      have : (fun t => S (c t)) = fun t => (⟨c t, by simp [h1 t]⟩ : Sp (n + 4)) :=
        funext fun t => Subtype.ext (hS (h1 t))
      rw [this]; exact hc.subtype_mk _
    exact hm.comp (measurable_const.prodMk (measurable_const.prodMk hSc.measurable))

/-! ### Angles between planar lines -/

/-- The line angle between directions at planar angle `t`. -/
noncomputable def ang (t : ℝ) : ℝ := arccos |cos t|

/-- `ψ(t) = (π / 2) sin² t - θ(t)`. -/
noncomputable def psiA (t : ℝ) : ℝ := π / 2 * sin t ^ 2 - ang t

lemma ang_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : ang t = t := by
  rw [ang, abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩),
    arccos_cos h0 (by linarith [pi_pos])]

lemma ang_neg (t : ℝ) : ang (-t) = ang t := by simp [ang]

lemma arccos_abs_sin (t : ℝ) : arccos |sin t| = π / 2 - ang t := by
  have h1 : 0 ≤ ang t := arccos_nonneg _
  have h2 : ang t ≤ π / 2 := arccos_le_pi_div_two.2 (abs_nonneg _)
  have h3 : cos (ang t) = |cos t| :=
    cos_arccos (by linarith [abs_nonneg (cos t)]) (abs_cos_le_one t)
  have h4 : |sin t| = cos (π / 2 - ang t) := by
    rw [cos_pi_div_two_sub, ← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)),
      ← sq_eq_sq_iff_abs_eq_abs, sin_sq, sin_sq, h3, sq_abs]
  rw [h4, arccos_cos (by linarith) (by linarith)]

lemma ang_add (t : ℝ) : ang (t + π / 2) = π / 2 - ang t := by
  rw [← arccos_abs_sin, ang, cos_add_pi_div_two, abs_neg]

lemma psiA_add (t : ℝ) : psiA (t + π / 2) = -psiA t := by
  have := sin_sq_add_cos_sq t
  rw [psiA, psiA, ang_add, sin_add_pi_div_two]
  linear_combination (π / 2) * this

lemma psiA_neg (t : ℝ) : psiA (-t) = psiA t := by simp [psiA, ang_neg]

lemma psiA_zero : psiA 0 = 0 := by simp [psiA, ang]

/-- The ambient space. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 4))

section

variable {n : ℕ}

/-- Standard basis vectors. -/
noncomputable def ee (n : ℕ) (i : Fin (n + 4)) : EuclideanSpace ℝ (Fin (n + 4)) :=
  EuclideanSpace.single i 1

lemma inner_ee (i j : Fin (n + 4)) : inner ℝ (ee n i) (ee n j) = if i = j then (1 : ℝ) else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp [ee]
  · simp [ee, EuclideanSpace.inner_single_left, h]

/-- The orthonormal frame obtained by turning the first two basis vectors by `α`. -/
noncomputable def fr (n : ℕ) (α : ℝ) : Fin (n + 4) → EuclideanSpace ℝ (Fin (n + 4)) :=
  Fin.cons (cos α • ee n 0 + sin α • ee n 1)
    (Fin.cons (-sin α • ee n 0 + cos α • ee n 1) fun i => ee n i.succ.succ)

lemma fr_zero (α : ℝ) : fr n α 0 = cos α • ee n 0 + sin α • ee n 1 := rfl
lemma fr_one (α : ℝ) : fr n α 1 = -sin α • ee n 0 + cos α • ee n 1 := rfl
lemma fr_succ (α : ℝ) (i : Fin (n + 2)) : fr n α i.succ.succ = ee n i.succ.succ := rfl

lemma ss_ne (i : Fin (n + 2)) : (0 : Fin (n + 4)) ≠ i.succ.succ ∧ (1 : Fin (n + 4)) ≠ i.succ.succ ∧
    i.succ.succ ≠ (0 : Fin (n + 4)) ∧ i.succ.succ ≠ (1 : Fin (n + 4)) := by
  have h0 : i.succ.succ ≠ (0 : Fin (n + 4)) := Fin.succ_ne_zero _
  have h1 : i.succ.succ ≠ (1 : Fin (n + 4)) := fun h =>
    Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans (Fin.succ_zero_eq_one (n := n + 2)).symm))
  exact ⟨h0.symm, h1.symm, h0, h1⟩

lemma i01 : inner ℝ (ee n 0) (ee n 1) = (0 : ℝ) := by rw [inner_ee]; simp
lemma i10 : inner ℝ (ee n 1) (ee n 0) = (0 : ℝ) := by rw [inner_ee]; simp
lemma i00 : inner ℝ (ee n 0) (ee n 0) = (1 : ℝ) := by rw [inner_ee]; simp
lemma i11 : inner ℝ (ee n 1) (ee n 1) = (1 : ℝ) := by rw [inner_ee]; simp

lemma fr00 (α β : ℝ) : inner ℝ (fr n α 0) (fr n β 0) = cos (α - β) := by
  simp only [fr_zero, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, i00, i01,
    i10, i11, RCLike.conj_to_real, cos_sub]; ring
lemma fr01 (α β : ℝ) : inner ℝ (fr n α 0) (fr n β 1) = sin (α - β) := by
  simp only [fr_zero, fr_one, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    i00, i01, i10, i11, RCLike.conj_to_real, sin_sub]; ring
lemma fr10 (α β : ℝ) : inner ℝ (fr n α 1) (fr n β 0) = -sin (α - β) := by
  simp only [fr_zero, fr_one, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    i00, i01, i10, i11, RCLike.conj_to_real, sin_sub]; ring
lemma fr11 (α β : ℝ) : inner ℝ (fr n α 1) (fr n β 1) = cos (α - β) := by
  simp only [fr_one, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, i00, i01,
    i10, i11, RCLike.conj_to_real, cos_sub]; ring
lemma fr0s (α β : ℝ) (i : Fin (n + 2)) : inner ℝ (fr n α 0) (fr n β i.succ.succ) = (0 : ℝ) := by
  simp only [fr_zero, fr_succ, inner_add_left, inner_smul_left, inner_ee, (ss_ne i).1,
    (ss_ne i).2.1, ite_false, mul_zero, add_zero]
lemma fr1s (α β : ℝ) (i : Fin (n + 2)) : inner ℝ (fr n α 1) (fr n β i.succ.succ) = (0 : ℝ) := by
  simp only [fr_one, fr_succ, inner_add_left, inner_smul_left, inner_ee, (ss_ne i).1, (ss_ne i).2.1,
    ite_false, mul_zero, add_zero]
lemma frs0 (α β : ℝ) (i : Fin (n + 2)) : inner ℝ (fr n α i.succ.succ) (fr n β 0) = (0 : ℝ) := by
  rw [real_inner_comm, fr0s]
lemma frs1 (α β : ℝ) (i : Fin (n + 2)) : inner ℝ (fr n α i.succ.succ) (fr n β 1) = (0 : ℝ) := by
  rw [real_inner_comm, fr1s]
lemma frss (α β : ℝ) (i j : Fin (n + 2)) : inner ℝ (fr n α i.succ.succ) (fr n β j.succ.succ) =
    if i = j then (1 : ℝ) else 0 := by
  simp only [fr_succ, inner_ee, Fin.succ_inj]

lemma sum_split (f : Fin (n + 4) → ℝ) :
    ∑ j, f j = f 0 + f 1 + ∑ i : Fin (n + 2), f i.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; rfl

lemma forall_split {P : Fin (n + 4) → Prop} (h0 : P 0) (h1 : P 1)
    (h : ∀ i : Fin (n + 2), P i.succ.succ) : ∀ i, P i :=
  Fin.cases h0 (Fin.cases h1 h)

lemma norm_fr (α : ℝ) : ∀ i, ‖fr n α i‖ = 1 := by
  have h {x : Vec n} (h : inner ℝ x x = (1 : ℝ)) : ‖x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  exact forall_split (h (by rw [fr00]; simp)) (h (by rw [fr11]; simp)) fun i => h (by
    rw [frss]; simp)

/-- Each line of one frame has total angle `(d - 1) π / 2` with any other frame of the family. -/
lemma row_angle (α β : ℝ) : ∀ i, ∑ j, lineAngle (fr n α i) (fr n β j) = (n + 3) * (π / 2) := by
  have hz : arccos |(0 : ℝ)| = π / 2 := by simp
  refine forall_split ?_ ?_ fun i => ?_
  · rw [sum_split]
    simp only [lineAngle, fr00, fr01, fr0s, hz, arccos_abs_sin, ang]
    simp; ring
  · rw [sum_split]
    simp only [lineAngle, fr10, fr11, fr1s, hz, abs_neg, arccos_abs_sin, ang]
    simp; ring
  · rw [sum_split]
    simp only [lineAngle, frs0, frs1, frss, hz]
    have : ∀ j : Fin (n + 2), arccos |if i = j then (1 : ℝ) else 0| =
        π / 2 - if i = j then π / 2 else 0 := by
      intro j; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp; ring

variable {k : Vec n → Vec n → Vec n → ℝ}

namespace InvKernel

/-- Equality on the support of a finite equality measure. -/
theorem equality (h : InvKernel n k) {ι : Type*} [Fintype ι] (p : ι → Vec n) (hp : ∀ i, ‖p i‖ = 1)
    (hS : ∑ i, ∑ j, lineAngle (p i) (p j) = (Fintype.card ι : ℝ) ^ 2 * Cd (n + 4)) :
    (∀ i j l, k (p i) (p j) (p l) + k (p j) (p i) (p l) + k (p l) (p i) (p j) =
      3 * Cd (n + 4) - lineAngle (p i) (p j) - lineAngle (p j) (p l) - lineAngle (p i) (p l)) ∧
    ∀ i z, ∑ j, k (p i) (p j) z = 0 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set C := Cd (n + 4)
  set s : ι → ι → ι → ℝ := fun i j l =>
    3 * C - lineAngle (p i) (p j) - lineAngle (p j) (p l) - lineAngle (p i) (p l) -
      (k (p i) (p j) (p l) + k (p j) (p i) (p l) + k (p l) (p i) (p j)) with hs
  have hs0 (i j l) : 0 ≤ s i j l := by
    have := h.ineq _ _ _ (hp i) (hp j) (hp l); simp only [hs]; linarith
  set Q : ι → ℝ := fun i => ∑ j, ∑ l, k (p i) (p j) (p l) with hQ
  have hQ0 (i) : 0 ≤ Q i := by
    simpa using (h.psd (p i)).sum_nonneg p fun _ => 1
  have hsum : ∑ i, ∑ j, ∑ l, s i j l = -(3 * ∑ i, Q i) := by
    have a1 : ∑ i, ∑ j, ∑ l : ι, lineAngle (p i) (p j) = N * (N ^ 2 * C) := by
      rw [← hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [N]
    have a2 : ∑ i : ι, ∑ j, ∑ l, lineAngle (p j) (p l) = N * (N ^ 2 * C) := by
      rw [hS]; simp [N]
    have a3 : ∑ i, ∑ _j : ι, ∑ l, lineAngle (p i) (p l) = N * (N ^ 2 * C) := by
      rw [← hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [N]
    have b2 : ∑ i, ∑ j, ∑ l, k (p j) (p i) (p l) = ∑ i, Q i := Finset.sum_comm
    have b3 : ∑ i, ∑ j, ∑ l, k (p l) (p i) (p j) = ∑ i, Q i := by
      have : ∀ i, ∑ j, ∑ l, k (p l) (p i) (p j) = ∑ l, ∑ j, k (p l) (p i) (p j) :=
        fun i => Finset.sum_comm
      simp only [this]
      exact Finset.sum_comm
    have c : ∑ _i : ι, ∑ _j : ι, ∑ _l : ι, 3 * C = 3 * (N * (N ^ 2 * C)) := by
      simp [N]; ring
    simp only [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, a1, a2, a3, b2, b3, c]
    ring
  have h1 : 0 ≤ ∑ i, ∑ j, ∑ l, s i j l :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hs0 i j l
  have h2 : 0 ≤ ∑ i, Q i := Finset.sum_nonneg fun i _ => hQ0 i
  have hS0 : ∑ i, ∑ j, ∑ l, s i j l = 0 := by linarith
  have hQs : ∑ i, Q i = 0 := by linarith
  refine ⟨fun i j l => ?_, fun i z => ?_⟩
  · have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hs0 i j l).1 hS0 i (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hs0 i j l).1 h3 j (Finset.mem_univ _)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hs0 i j l).1 h4 l (Finset.mem_univ _)
    simp only [hs] at h5
    linarith
  · have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hQ0 i).1 hQs i (Finset.mem_univ _)
    have := (h.psd (p i)).sum_eq_zero_of_quadratic p (fun _ => 1) (by simpa using h3) z
    simpa using this

/-- The three-frame family. -/
theorem frames (h : InvKernel n k) (α : Fin 3 → ℝ) :
    (∀ (a b c : Fin 3) (i j l : Fin (n + 4)),
      k (fr n (α a) i) (fr n (α b) j) (fr n (α c) l) +
        k (fr n (α b) j) (fr n (α a) i) (fr n (α c) l) +
        k (fr n (α c) l) (fr n (α a) i) (fr n (α b) j) =
      3 * Cd (n + 4) - lineAngle (fr n (α a) i) (fr n (α b) j) -
        lineAngle (fr n (α b) j) (fr n (α c) l) - lineAngle (fr n (α a) i) (fr n (α c) l)) ∧
    ∀ (a : Fin 3) (i : Fin (n + 4)) (z : Vec n),
      ∑ b : Fin 3, ∑ j, k (fr n (α a) i) (fr n (α b) j) z = 0 := by
  obtain ⟨h1, h2⟩ := h.equality (ι := Fin 3 × Fin (n + 4)) (fun q => fr n (α q.1) q.2)
    (fun q => norm_fr _ _) (by
      simp only [Fintype.sum_prod_type, row_angle]
      simp [Cd]
      field_simp
      ring)
  refine ⟨fun a b c i j l => h1 (a, i) (b, j) (c, l), fun a i z => ?_⟩
  rw [← h2 (a, i) z, Fintype.sum_prod_type]

/-- Equality triples. -/
theorem eqT (h : InvKernel n k) (α β γ : ℝ) (i j l : Fin (n + 4)) :
    k (fr n α i) (fr n β j) (fr n γ l) + k (fr n β j) (fr n α i) (fr n γ l) +
        k (fr n γ l) (fr n α i) (fr n β j) =
      3 * Cd (n + 4) - lineAngle (fr n α i) (fr n β j) - lineAngle (fr n β j) (fr n γ l) -
        lineAngle (fr n α i) (fr n γ l) :=
  (h.frames ![α, β, γ]).1 0 1 2 i j l

/-- **J1 / J3**: `K_x` annihilates every frame in the family of a frame containing `x`. -/
theorem row_sum (h : InvKernel n k) (α β : ℝ) (i : Fin (n + 4)) (z : Vec n) :
    ∑ j, k (fr n α i) (fr n β j) z = 0 := by
  have h1 := (h.frames ![α, α, α]).2 0 i z
  have h2 := (h.frames ![α, β, β]).2 0 i z
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h1 h2
  linarith

end InvKernel

/-- Values depend only on the Gram matrix. -/
theorem InvBase.gram (h : InvBase n k) {x y z x' y' z' : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1) (hz' : ‖z'‖ = 1)
    (h1 : inner ℝ x y = (inner ℝ x' y' : ℝ)) (h2 : inner ℝ x z = (inner ℝ x' z' : ℝ))
    (h3 : inner ℝ y z = (inner ℝ y' z' : ℝ)) : k x y z = k x' y' z' := by
  obtain ⟨g, hg⟩ := exists_isometry_of_gram ![x, y, z] ![x', y', z'] (by
    have s {u v : Vec n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : inner ℝ u u = (inner ℝ v v : ℝ) := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
    intro i j
    fin_cases i <;> fin_cases j
    · exact s hx hx'
    · exact h1
    · exact h2
    · exact (real_inner_comm _ _).trans (h1.trans (real_inner_comm _ _))
    · exact s hy hy'
    · exact h3
    · exact (real_inner_comm _ _).trans (h2.trans (real_inner_comm _ _))
    · exact (real_inner_comm _ _).trans (h3.trans (real_inner_comm _ _))
    · exact s hz hz')
  have g0 : g x = x' := hg 0
  have g1 : g y = y' := hg 1
  have g2 : g z = z' := hg 2
  rw [← g0, ← g1, ← g2, h.inv g _ _ _ hx hy hz]

end

end FejesToth.NoGo
