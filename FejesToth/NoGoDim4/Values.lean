module

public import FejesToth.NoGoDim4.Identities

/-!
# The forced values of an exact kernel

With `ang` the line angle and `psiA t = (π / 2) sin² t - ang t`, `tauA = (d - 2) / 2 * psiA`:

* `value_J2`: `K_x(n, n') = C - (π / 2) (1 - ⟪n, n'⟫ ^ 2)` for `n, n' ⟂ x`;
* `value_J4`: `K_x(e, z) = C - π / 2 + psiA / 2` for `e ⟂ x, z`;
* `value_J5`: all coplanar triples;
* `value_J6`: `K_x(n, y)` for `n ⟂ x`;
* `fold`: `f(π / 2 - a, u) = f_x + f_u - f(a, -u)`.
-/

@[expose] public section

open Real

namespace FejesToth.NoGo

variable {n : ℕ} {k : Vec n → Vec n → Vec n → ℝ}

lemma norm_ee (i : Fin (n + 4)) : ‖ee n i‖ = 1 := by simp [ee]

lemma fr_zero_eq (i : Fin (n + 4)) : fr n 0 i = ee n i := by
  revert i
  refine forall_split ?_ ?_ fun i => fr_succ 0 i
  · rw [fr_zero]; simp
  · rw [fr_one]; simp

/-- Vectors supported on the first four coordinates. -/
noncomputable def comb (n : ℕ) (a b c d : ℝ) : Vec n :=
  a • ee n 0 + b • ee n 1 + c • ee n 2 + d • ee n 3

lemma inner_comb (i : Fin (n + 4)) (a b c d : ℝ) : inner ℝ (ee n i) (comb n a b c d) =
    (if i = 0 then a else 0) + (if i = 1 then b else 0) + (if i = 2 then c else 0) +
      (if i = 3 then d else 0) := by
  simp only [comb, inner_add_right, inner_smul_right, inner_ee, mul_ite, mul_one, mul_zero]

lemma fin_ne : (1 : Fin (n + 4)) ≠ 0 ∧ (2 : Fin (n + 4)) ≠ 0 ∧ (3 : Fin (n + 4)) ≠ 0 ∧
    (2 : Fin (n + 4)) ≠ 1 ∧ (3 : Fin (n + 4)) ≠ 1 ∧ (3 : Fin (n + 4)) ≠ 2 := by
  have h2 : ((2 : Fin (n + 4)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < n + 4 by omega)
  have h3 : ((3 : Fin (n + 4)) : ℕ) = 3 := Nat.mod_eq_of_lt (show 3 < n + 4 by omega)
  have h1 : ((1 : Fin (n + 4)) : ℕ) = 1 := Nat.mod_eq_of_lt (show 1 < n + 4 by omega)
  have h0 : ((0 : Fin (n + 4)) : ℕ) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega

lemma inner_comb0 (a b c d : ℝ) : inner ℝ (ee n 0) (comb n a b c d) = a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fin_ne (n := n)
  simp [inner_comb, h1.symm, h2.symm, h3.symm]
lemma inner_comb1 (a b c d : ℝ) : inner ℝ (ee n 1) (comb n a b c d) = b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fin_ne (n := n)
  simp [inner_comb, h1, h4.symm, h5.symm]
lemma inner_comb2 (a b c d : ℝ) : inner ℝ (ee n 2) (comb n a b c d) = c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fin_ne (n := n)
  simp [inner_comb, h2, h4, h6.symm]
lemma inner_comb3 (a b c d : ℝ) : inner ℝ (ee n 3) (comb n a b c d) = d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fin_ne (n := n)
  simp [inner_comb, h3, h5, h6]

lemma inner_comb_comb (a b c d a' b' c' d' : ℝ) :
    inner ℝ (comb n a b c d) (comb n a' b' c' d') = a * a' + b * b' + c * c' + d * d' := by
  conv_lhs => rw [comb]
  simp only [inner_add_left, inner_smul_left, inner_comb0, inner_comb1, inner_comb2, inner_comb3,
    RCLike.conj_to_real]

lemma norm_of_inner {x : Vec n} (h : inner ℝ x x = (1 : ℝ)) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

lemma inner_self_one {x : Vec n} (h : ‖x‖ = 1) : inner ℝ x x = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, h, one_pow]

lemma lineAngle_of_inner {x y : Vec n} {t : ℝ} (h : inner ℝ x y = cos t) :
    lineAngle x y = ang t := by rw [lineAngle, h, ang]

lemma lineAngle_of_orth {x y : Vec n} (h : inner ℝ x y = (0 : ℝ)) : lineAngle x y = π / 2 := by
  rw [lineAngle, h]; simp

lemma lineAngle_unit {x : Vec n} (h : ‖x‖ = 1) : lineAngle x x = 0 := by
  rw [lineAngle, inner_self_one h]; simp

/-- `C - π / 2 = -π / (2 d)`. -/
lemma Cd_eq (n : ℕ) : ((n : ℝ) + 4) * (π / 2 - Cd (n + 4)) = π / 2 := by
  have : (n : ℝ) + 4 ≠ 0 := by positivity
  rw [Cd]; push_cast; field_simp; ring

namespace InvKernel

/-! ### J1 -/

lemma value_xxx (h : InvKernel n k) {x : Vec n} (hx : ‖x‖ = 1) : k x x x = Cd (n + 4) := by
  have h1 := h.eqT 0 0 0 0 0 0
  rw [lineAngle_unit (norm_fr _ _)] at h1
  have h2 := h.gram hx hx hx (norm_fr 0 0) (norm_fr 0 0) (norm_fr 0 0)
    (by rw [inner_self_one hx, inner_self_one (norm_fr _ _)])
    (by rw [inner_self_one hx, inner_self_one (norm_fr _ _)])
    (by rw [inner_self_one hx, inner_self_one (norm_fr _ _)])
  linarith

lemma value_xnx (h : InvKernel n k) {x m : Vec n} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hxm : inner ℝ x m = (0 : ℝ)) : k x m x = Cd (n + 4) - π / 2 := by
  have h1 := h.row_sum 0 0 0 (ee n 0)
  simp only [fr_zero_eq] at h1
  have h2 (i : Fin (n + 4)) (hi : i ≠ 0) : k (ee n 0) (ee n i) (ee n 0) = k x m x := by
    refine h.gram (norm_ee _) (norm_ee _) (norm_ee _) hx hm hx ?_ ?_ ?_
    · rw [inner_ee, hxm, ite_eq_right hi.symm]
    · rw [inner_self_one (norm_ee _), inner_self_one hx]
    · rw [inner_ee, real_inner_comm, hxm, ite_eq_right hi]
  rw [sum_split, h.value_xxx (norm_ee _), h2 1 fin_ne.1] at h1
  have h3 : ∑ i : Fin (n + 2), k (ee n 0) (ee n i.succ.succ) (ee n 0) = (n + 2) * k x m x := by
    rw [Finset.sum_congr rfl fun i _ => h2 _ (ss_ne i).2.2.1]; simp
  rw [h3] at h1
  have h4 := Cd_eq n
  have h5 : (n : ℝ) + 3 ≠ 0 := by positivity
  apply mul_left_cancel₀ h5
  linarith

lemma value_xnn (h : InvKernel n k) {x m : Vec n} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hxm : inner ℝ x m = (0 : ℝ)) : k x m m = Cd (n + 4) := by
  have h1 := h.eqT 0 0 0 0 1 1
  simp only [fr_zero_eq] at h1
  have h01 : inner ℝ (ee n 0) (ee n 1) = (0 : ℝ) := i01
  have h10 : inner ℝ (ee n 1) (ee n 0) = (0 : ℝ) := i10
  rw [lineAngle_of_orth h01, lineAngle_unit (norm_ee _),
    h.value_xnx (norm_ee _) (norm_ee _) h10] at h1
  have h2 := h.gram hx hm hm (norm_ee 0) (norm_ee 1) (norm_ee 1) (by rw [hxm, h01])
    (by rw [hxm, h01]) (by rw [inner_self_one hm, inner_self_one (norm_ee _)])
  linarith

lemma value_orth (h : InvKernel n k) {x m m' : Vec n} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hm' : ‖m'‖ = 1) (h1 : inner ℝ x m = (0 : ℝ)) (h2 : inner ℝ x m' = (0 : ℝ))
    (h3 : inner ℝ m m' = (0 : ℝ)) : k x m m' = Cd (n + 4) - π / 2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fin_ne (n := n)
  have e := h.eqT 0 0 0 0 1 2
  simp only [fr_zero_eq] at e
  have o {i j : Fin (n + 4)} (hij : i ≠ j) : inner ℝ (ee n i) (ee n j) = (0 : ℝ) := by
    rw [inner_ee, ite_eq_right hij]
  have g {i j l : Fin (n + 4)} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      k (ee n i) (ee n j) (ee n l) = k x m m' :=
    h.gram (norm_ee _) (norm_ee _) (norm_ee _) hx hm hm' (by rw [o hij, h1]) (by rw [o hil, h2])
      (by rw [o hjl, h3])
  rw [g f1.symm f2.symm f4.symm, g f1 f4.symm f2.symm, g f2 f4 f1.symm,
    lineAngle_of_orth (o f1.symm), lineAngle_of_orth (o f4.symm),
    lineAngle_of_orth (o f2.symm)] at e
  linarith

/-! ### J2 and J6: the quadratic dependence -/

/-- The profile of `K_x(n, ·)` at polar angle `a`, as a function of `⟪n, u⟫ ^ 2`. -/
noncomputable def prof (k : Vec n → Vec n → Vec n → ℝ) (a s : ℝ) : ℝ :=
  k (ee n 0) (ee n 1) (comb n (cos a) (sin a * √s) (sin a * √(1 - s)) 0)

lemma norm_comb {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : ‖comb n a b c d‖ = 1 :=
  norm_of_inner (by rw [inner_comb_comb]; linarith)

lemma prof_unit (a : ℝ) {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (h : s + t + r = 1) :
    ‖comb n (cos a) (sin a * √s) (sin a * √t) (sin a * √r)‖ = 1 := by
  refine norm_comb ?_
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hs, sq_sqrt ht, sq_sqrt hr]
  have := sin_sq_add_cos_sq a
  linear_combination this + sin a ^ 2 * h

lemma prof_eq (h : InvKernel n k) (a : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {x m y : Vec n}
    (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hy : ‖y‖ = 1) (e1 : inner ℝ x m = (0 : ℝ))
    (e2 : inner ℝ x y = cos a) (e3 : inner ℝ m y = sin a * √s) : k x m y = prof k a s := by
  have hu : ‖comb n (cos a) (sin a * √s) (sin a * √(1 - s)) 0‖ = 1 := by
    simpa using prof_unit (n := n) a h0 (sub_nonneg.2 h1) le_rfl (by ring)
  exact h.gram hx hm hy (norm_ee _) (norm_ee _) hu (by rw [e1, i01]) (by rw [e2, inner_comb0])
    (by rw [e3, inner_comb1])

/-- **The frame equation**, replacing Gleason's theorem. -/
theorem prof_affine (h : InvKernel n k) (a : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    prof k a s = prof k a 0 + s * (prof k a 1 - prof k a 0) := by
  obtain ⟨B, hB⟩ := h.bdd
  refine zonal_frame_affine (H := prof k a) (B := B)
    (W := -k (ee n 0) (ee n 0) (comb n (cos a) (sin a) 0 0) - n * prof k a 0)
    (fun s _ _ => hB _ _ _) (fun s t r hs ht hr hstr => ?_) s h0 h1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fin_ne (n := n)
  set z := comb n (cos a) (sin a * √s) (sin a * √t) (sin a * √r) with hz
  have hzn : ‖z‖ = 1 := prof_unit a hs ht hr hstr
  have hsum := h.row_sum 0 0 0 z
  simp only [fr_zero_eq] at hsum
  have o {i : Fin (n + 4)} (hi : i ≠ 0) : inner ℝ (ee n 0) (ee n i) = (0 : ℝ) := by
    rw [inner_ee, ite_eq_right hi.symm]
  have z0 : inner ℝ (ee n 0) z = cos a := inner_comb0 _ _ _ _
  have v0 : k (ee n 0) (ee n 0) z = k (ee n 0) (ee n 0) (comb n (cos a) (sin a) 0 0) := by
    refine h.gram (norm_ee _) (norm_ee _) hzn (norm_ee _) (norm_ee _)
      (norm_comb (by have := sin_sq_add_cos_sq a; linarith)) rfl ?_ ?_ <;>
      rw [z0, inner_comb0]
  have v1 : k (ee n 0) (ee n 1) z = prof k a s :=
    h.prof_eq a hs (by linarith) (norm_ee _) (norm_ee _) hzn (o f1) z0 (inner_comb1 _ _ _ _)
  have v2 : k (ee n 0) (ee n 2) z = prof k a t :=
    h.prof_eq a ht (by linarith) (norm_ee _) (norm_ee _) hzn (o f2) z0 (inner_comb2 _ _ _ _)
  have v3 : k (ee n 0) (ee n 3) z = prof k a r :=
    h.prof_eq a hr (by linarith) (norm_ee _) (norm_ee _) hzn (o f3) z0 (inner_comb3 _ _ _ _)
  have v4 (i : Fin n) : k (ee n 0) (ee n i.succ.succ.succ.succ) z = prof k a 0 := by
    have w (j : Fin (n + 4)) (hj : (j : ℕ) < 4) : i.succ.succ.succ.succ ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h1' : ((1 : Fin (n + 4)) : ℕ) = 1 := Nat.mod_eq_of_lt (show 1 < n + 4 by omega)
    have h2' : ((2 : Fin (n + 4)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < n + 4 by omega)
    have h3' : ((3 : Fin (n + 4)) : ℕ) = 3 := Nat.mod_eq_of_lt (show 3 < n + 4 by omega)
    refine h.prof_eq a le_rfl zero_le_one (norm_ee _) (norm_ee _) hzn
      (o (w 0 (by simp))) z0 ?_
    rw [hz, inner_comb, ite_eq_right (w 0 (by simp)), ite_eq_right (w 1 (by omega)),
      ite_eq_right (w 2 (by omega)), ite_eq_right (w 3 (by omega))]
    simp
  rw [sum_split, Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have e2 : (0 : Fin (n + 2)).succ.succ = (2 : Fin (n + 4)) := rfl
  have e3 : ((0 : Fin (n + 1)).succ).succ.succ = (3 : Fin (n + 4)) := rfl
  rw [e2, e3, v0, v1, v2, v3, Finset.sum_congr rfl fun i _ => v4 i] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

lemma quad (h : InvKernel n k) (a : ℝ) {c : ℝ} (hc : c ^ 2 ≤ 1) {x m y : Vec n} (hx : ‖x‖ = 1)
    (hm : ‖m‖ = 1) (hy : ‖y‖ = 1) (e1 : inner ℝ x m = (0 : ℝ)) (e2 : inner ℝ x y = cos a)
    (e3 : inner ℝ m y = sin a * c) :
    k x m y = prof k a 0 + c ^ 2 * (prof k a 1 - prof k a 0) := by
  rw [← h.prof_affine a (sq_nonneg c) hc]
  rcases le_total 0 c with h0 | h0
  · exact h.prof_eq a (sq_nonneg c) hc hx hm hy e1 e2 (by rw [e3, sqrt_sq h0])
  · rw [← h.neg₂ x m y hx hm hy]
    refine h.prof_eq a (sq_nonneg c) hc hx (by rwa [norm_neg]) hy
      (by rw [inner_neg_right, e1, neg_zero]) e2 ?_
    rw [inner_neg_left, e3, sqrt_sq_eq_abs, abs_of_nonpos h0]; ring

/-- **J2.** -/
theorem value_J2 (h : InvKernel n k) {x m m' : Vec n} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hm' : ‖m'‖ = 1) (h1 : inner ℝ x m = (0 : ℝ)) (h2 : inner ℝ x m' = (0 : ℝ)) :
    k x m m' = Cd (n + 4) - π / 2 * (1 - inner ℝ m m' ^ 2) := by
  have hc : (inner ℝ m m' : ℝ) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    simpa [hm, hm'] using abs_real_inner_le_norm m m'
  have a1 := h.quad (π / 2) (c := 1) (by norm_num) hx hm hm h1 (by rw [h1, cos_pi_div_two])
    (by rw [inner_self_one hm, sin_pi_div_two, one_mul])
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fin_ne (n := n)
  have o {i j : Fin (n + 4)} (hij : i ≠ j) : inner ℝ (ee n i) (ee n j) = (0 : ℝ) := by
    rw [inner_ee, ite_eq_right hij]
  have a0 := h.quad (π / 2) (c := 0) (by norm_num) (norm_ee 0) (norm_ee 1) (norm_ee 2) (o f1.symm)
    (by rw [o f2.symm, cos_pi_div_two]) (by rw [o f4.symm, mul_zero])
  rw [h.value_xnn hx hm h1] at a1
  rw [h.value_orth (norm_ee 0) (norm_ee 1) (norm_ee 2) (o f1.symm) (o f2.symm) (o f4.symm)] at a0
  rw [h.quad (π / 2) hc hx hm hm' h1 (by rw [h2, cos_pi_div_two])
    (by rw [sin_pi_div_two, one_mul])]
  linear_combination (inner ℝ m m' ^ 2 - 1) * a0 - inner ℝ m m' ^ 2 * a1

/-- **J4.** -/
theorem value_J4 (h : InvKernel n k) (a : ℝ) {x e z : Vec n} (hx : ‖x‖ = 1) (he : ‖e‖ = 1)
    (hz : ‖z‖ = 1) (h1 : inner ℝ x e = (0 : ℝ)) (h2 : inner ℝ x z = cos a)
    (h3 : inner ℝ e z = (0 : ℝ)) : k x e z = Cd (n + 4) - π / 2 + psiA a / 2 := by
  have e1 := h.eqT 0 0 a 0 (0 : Fin (n + 2)).succ.succ 0
  have b1 : inner ℝ (fr n 0 0) (fr n 0 (0 : Fin (n + 2)).succ.succ) = (0 : ℝ) := fr0s _ _ _
  have b2 : inner ℝ (fr n 0 (0 : Fin (n + 2)).succ.succ) (fr n a 0) = (0 : ℝ) := frs0 _ _ _
  have b3 : inner ℝ (fr n 0 0) (fr n a 0) = cos a := by rw [fr00, zero_sub, cos_neg]
  have b1' := (real_inner_comm (fr n 0 0) (fr n 0 (0 : Fin (n + 2)).succ.succ)).trans b1
  have b2' := (real_inner_comm (fr n 0 (0 : Fin (n + 2)).succ.succ) (fr n a 0)).trans b2
  have b3' := (real_inner_comm (fr n 0 0) (fr n a 0)).trans b3
  have h1' := (real_inner_comm x e).trans h1
  rw [lineAngle_of_orth b1, lineAngle_of_orth b2, lineAngle_of_inner b3,
    (h.psd (fr n a 0)).1 (fr n 0 0),
    h.gram (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) hx he hz (b1.trans h1.symm)
      (b3.trans h2.symm) (b2.trans h3.symm),
    h.gram (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) hx he hz (b2'.trans h1.symm)
      (b3'.trans h2.symm) (b1'.trans h3.symm),
    h.value_J2 (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) b1' b2, b3] at e1
  have := sin_sq_add_cos_sq a
  rw [psiA]
  linear_combination e1 / 2 - (π / 4) * this

/-! ### J5: coplanar triples -/

/-- `τ = (d - 2) / 2 * ψ`. -/
noncomputable def tauA (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 2) / 2 * psiA t

lemma tauA_neg (t : ℝ) : tauA n (-t) = tauA n t := by rw [tauA, psiA_neg, tauA]
lemma tauA_add (t : ℝ) : tauA n (t + π / 2) = -tauA n t := by rw [tauA, psiA_add, tauA]; ring
lemma tauA_zero : tauA n 0 = 0 := by rw [tauA, psiA_zero, mul_zero]

/-- The deviation from the claimed coplanar value. -/
noncomputable def dev (k : Vec n → Vec n → Vec n → ℝ) (α β γ : ℝ) : ℝ :=
  k (fr n α 0) (fr n β 0) (fr n γ 0) - (Cd (n + 4) - ang (β - γ) -
    (tauA n (β - α) + tauA n (γ - α)) / 2 + tauA n (β - γ))

lemma dev_symm (h : InvKernel n k) (α β γ : ℝ) : dev k α γ β = dev k α β γ := by
  have e1 : ang (γ - β) = ang (β - γ) := by rw [← ang_neg, neg_sub]
  have e2 : tauA n (γ - β) = tauA n (β - γ) := by rw [← tauA_neg, neg_sub]
  rw [dev, dev, (h.psd _).1, e1, e2]; ring

lemma dev_shift (h : InvKernel n k) (α β γ : ℝ) : dev k α (β + π / 2) γ = -dev k α β γ := by
  have h1 := h.row_sum α β 0 (fr n γ 0)
  have h2 : fr n β 1 = fr n (β + π / 2) 0 := by
    rw [fr_one, fr_zero, cos_add_pi_div_two, sin_add_pi_div_two]
  have h3 (i : Fin (n + 2)) : k (fr n α 0) (fr n β i.succ.succ) (fr n γ 0) =
      Cd (n + 4) - π / 2 + psiA (γ - α) / 2 :=
    h.value_J4 (γ - α) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) (fr0s _ _ _)
      (by rw [fr00, ← cos_neg, neg_sub]) (frs0 _ _ _)
  rw [sum_split, h2, Finset.sum_congr rfl fun i _ => h3 i] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  have e1 : ang (β + π / 2 - γ) = π / 2 - ang (β - γ) := by rw [← ang_add]; congr 1; ring
  have e2 : tauA n (β + π / 2 - γ) = -tauA n (β - γ) := by rw [← tauA_add]; congr 1; ring
  have e3 : tauA n (β + π / 2 - α) = -tauA n (β - α) := by rw [← tauA_add]; congr 1; ring
  have e4 := Cd_eq n
  rw [dev, dev, e1, e2, e3]
  have e5 : tauA n (γ - α) = ((n : ℝ) + 2) / 2 * psiA (γ - α) := rfl
  linear_combination h1 + e4 + e5

lemma dev_rot (h : InvKernel n k) (α β γ s : ℝ) :
    dev k (α + s) (β + s) (γ + s) = dev k α β γ := by
  have e : k (fr n (α + s) 0) (fr n (β + s) 0) (fr n (γ + s) 0) =
      k (fr n α 0) (fr n β 0) (fr n γ 0) :=
    h.gram (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _)
      (by rw [fr00, fr00]; congr 1; ring) (by rw [fr00, fr00]; congr 1; ring)
      (by rw [fr00, fr00]; congr 1; ring)
  rw [dev, dev, e, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

lemma dev_sum (h : InvKernel n k) (α β γ : ℝ) : dev k α β γ + dev k β α γ + dev k γ α β = 0 := by
  have h1 := h.eqT α β γ 0 0 0
  have t (x y : ℝ) : tauA n (x - y) = tauA n (y - x) := by rw [← tauA_neg, neg_sub]
  rw [lineAngle_of_inner (fr00 _ _), lineAngle_of_inner (fr00 _ _),
    lineAngle_of_inner (fr00 _ _)] at h1
  rw [dev, dev, dev, t β α, t γ α, t γ β]
  linear_combination h1

lemma dev_zero (h : InvKernel n k) (α β γ : ℝ) : dev k γ α β = 0 := by
  have h1 := h.dev_sum α β γ
  have h2 := h.dev_sum α β (γ + π / 2)
  have s1 : dev k α β (γ + π / 2) = -dev k α β γ := by
    rw [h.dev_symm, h.dev_shift, h.dev_symm]
  have s2 : dev k β α (γ + π / 2) = -dev k β α γ := by
    rw [h.dev_symm, h.dev_shift, h.dev_symm]
  have s3 : dev k (γ + π / 2) α β = dev k γ α β := by
    have a1 := h.dev_rot γ (α - π / 2) (β - π / 2) (π / 2)
    have a2 := h.dev_shift γ (α - π / 2) (β - π / 2)
    have a3 := h.dev_shift γ (β - π / 2) α
    simp only [sub_add_cancel] at a1 a2 a3
    linarith [h.dev_symm γ α β, h.dev_symm γ α (β - π / 2)]
  rw [s1, s2, s3] at h2
  linarith

/-- **J5.** -/
theorem value_J5 (h : InvKernel n k) (α β γ : ℝ) : k (fr n α 0) (fr n β 0) (fr n γ 0) =
    Cd (n + 4) - ang (β - γ) - (tauA n (β - α) + tauA n (γ - α)) / 2 + tauA n (β - γ) :=
  sub_eq_zero.1 (h.dev_zero β γ α)

/-- `K_x(x, y)`. -/
theorem value_J0 (h : InvKernel n k) (a : ℝ) {x y : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h1 : inner ℝ x y = cos a) : k x x y = Cd (n + 4) - ang a + tauA n a / 2 := by
  have e : inner ℝ (fr n 0 0) (fr n a 0) = cos a := by rw [fr00, zero_sub, cos_neg]
  rw [← h.gram (norm_fr 0 0) (norm_fr 0 0) (norm_fr a 0) hx hx hy
    (by rw [inner_self_one (norm_fr _ _), inner_self_one hx]) (e.trans h1.symm) (e.trans h1.symm),
    h.value_J5, sub_self, zero_sub, sub_zero, ang_neg, tauA_neg, tauA_zero]
  ring

/-- **J6.** -/
theorem value_J6 (h : InvKernel n k) (a : ℝ) {c : ℝ} (hc : c ^ 2 ≤ 1) {x m y : Vec n}
    (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hy : ‖y‖ = 1) (e1 : inner ℝ x m = (0 : ℝ))
    (e2 : inner ℝ x y = cos a) (e3 : inner ℝ m y = sin a * c) :
    k x m y = Cd (n + 4) - π / 2 + (1 - c ^ 2) * (psiA a / 2) +
      c ^ 2 * (ang a - 3 / 2 * tauA n a) := by
  have b1 : inner ℝ (fr n 0 0) (fr n 0 (0 : Fin (n + 2)).succ.succ) = (0 : ℝ) := fr0s _ _ _
  have b2 : inner ℝ (fr n 0 (0 : Fin (n + 2)).succ.succ) (fr n a 0) = (0 : ℝ) := frs0 _ _ _
  have b3 : inner ℝ (fr n 0 0) (fr n a 0) = cos a := by rw [fr00, zero_sub, cos_neg]
  have b4 : inner ℝ (fr n 0 0) (fr n (0 + π / 2) 0) = (0 : ℝ) := by rw [fr00]; simp
  have b5 : inner ℝ (fr n (0 + π / 2) 0) (fr n a 0) = sin a := by
    rw [fr00, zero_add, cos_pi_div_two_sub]
  have a0 := h.quad a (c := 0) (by norm_num) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) b1 b3
    (by rw [b2, mul_zero])
  have a1 := h.quad a (c := 1) (by norm_num) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) b4 b3
    (by rw [b5, mul_one])
  rw [h.value_J4 a (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) b1 b3 b2] at a0
  rw [h.value_J5] at a1
  have t1 : ang (0 + π / 2 - a) = π / 2 - ang a := by
    rw [← ang_neg a, ← ang_add]; congr 1; ring
  have t2 : tauA n (0 + π / 2 - a) = -tauA n a := by
    rw [← tauA_neg a, ← tauA_add]; congr 1; ring
  have t3 : tauA n (0 + π / 2 - 0) = 0 := by
    rw [sub_zero, tauA_add, tauA_zero, neg_zero]
  rw [t1, t2, t3, sub_zero] at a1
  rw [h.quad a hc hx hm hy e1 e2 e3]
  linear_combination (c ^ 2 - 1) * a0 - c ^ 2 * a1

/-- **J3 (folding).** -/
theorem fold (h : InvKernel n k) (β : ℝ) {x u z : Vec n} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (hz : ‖z‖ = 1) (hxu : inner ℝ x u = (0 : ℝ)) :
    k x (cos β • x + sin β • u) z + k x (-sin β • x + cos β • u) z = k x x z + k x u z := by
  obtain ⟨g, hg⟩ := exists_isometry_of_gram ![x, u] ![ee n 0, ee n 1] (by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (inner_self_one hx).trans (inner_self_one (norm_ee _)).symm
    · exact hxu.trans i01.symm
    · exact ((real_inner_comm _ _).trans hxu).trans i10.symm
    · exact (inner_self_one hu).trans (inner_self_one (norm_ee _)).symm)
  have g0 : g x = ee n 0 := hg 0
  have g1 : g u = ee n 1 := hg 1
  have e0 : g (cos β • x + sin β • u) = fr n β 0 := by
    rw [map_add, map_smul, map_smul, g0, g1, fr_zero]
  have e1 : g (-sin β • x + cos β • u) = fr n β 1 := by
    rw [map_add, map_smul, map_smul, g0, g1, fr_one]
  have n0 : ‖cos β • x + sin β • u‖ = 1 := by rw [← g.norm_map, e0, norm_fr]
  have n1 : ‖-sin β • x + cos β • u‖ = 1 := by rw [← g.norm_map, e1, norm_fr]
  have s0 := h.row_sum 0 0 0 (g z)
  have s1 := h.row_sum 0 β 0 (g z)
  rw [sum_split] at s0 s1
  simp only [fr_succ] at s0 s1
  rw [fr_zero_eq, fr_zero_eq] at s0
  rw [fr_zero_eq] at s1
  rw [← h.inv g x _ z hx n0 hz, ← h.inv g x _ z hx n1 hz, ← h.inv g x x z hx hx hz,
    ← h.inv g x u z hx hu hz, g0, g1, e0, e1]
  linarith

end InvKernel

end FejesToth.NoGo
