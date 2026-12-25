module

public import FejesToth.NoGoDim4.Values
public import FejesToth.NoGoDim4.Expansion

/-!
# Radial reduction and folding

`kap k p q c` is the value of `K_x(y, z)` when `y, z` are at distances `p, q` from `x` and the
dihedral angle at `x` has cosine `c`. Folding expresses every value at distances of the form
`a`, `π / 2 - a`, `π / 2` through the centered block kernel `Gam a b`.
-/

@[expose] public section

open Real

namespace FejesToth.NoGo

variable {n : ℕ} {k : Vec n → Vec n → Vec n → ℝ}

/-- The value of the kernel in polar coordinates. -/
noncomputable def kap (k : Vec n → Vec n → Vec n → ℝ) (p q c : ℝ) : ℝ :=
  k (ee n 0) (comb n (cos p) (sin p) 0 0)
    (comb n (cos q) (sin q * clamp c) (sin q * √(1 - clamp c ^ 2)) 0)

lemma norm_comb_one {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ‖comb n a b c d‖ = 1 :=
  norm_of_inner (by rw [inner_comb_comb]; linarith)

lemma norm_far (q c : ℝ) :
    ‖comb n (cos q) (sin q * clamp c) (sin q * √(1 - clamp c ^ 2)) 0‖ = 1 := by
  refine norm_comb_one ?_
  rw [mul_pow, mul_pow, sq_sqrt (sub_nonneg.2 (clamp_sq c))]
  linear_combination sin_sq_add_cos_sq q

lemma norm_near (p : ℝ) : ‖comb n (cos p) (sin p) 0 0‖ = 1 :=
  norm_comb_one (by linear_combination sin_sq_add_cos_sq p)

lemma clamp_of_sq {c : ℝ} (hc : c ^ 2 ≤ 1) : clamp c = c :=
  clamp_eq ((sq_le_one_iff_abs_le_one _).1 hc)

/-- Quadratic part of `K_x(m, y)`, constant coefficient. -/
noncomputable def Q0 (a c : ℝ) : ℝ := (1 - c ^ 2) * ((π / 2 * sin a ^ 2 - a) / 2) + c ^ 2 * a

/-- Quadratic part of `K_x(m, y)`, coefficient of `(d - 2) / 2`. -/
noncomputable def Q1 (a c : ℝ) : ℝ := -(c ^ 2 * (3 / 2 * (π / 2 * sin a ^ 2 - a)))

lemma psiA_of_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π / 2) : psiA a = π / 2 * sin a ^ 2 - a := by
  rw [psiA, ang_of_mem h0 h1]

namespace InvBase

lemma eq_kap' (h : InvBase n k) {p q c : ℝ} {x y z : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (e1 : inner ℝ x y = cos p) (e2 : inner ℝ x z = cos q)
    (e3 : inner ℝ y z = cos p * cos q + sin p * sin q * clamp c) : k x y z = kap k p q c := by
  refine h.gram hx hy hz (norm_ee _) (norm_near _) (norm_far _ _) ?_ ?_ ?_
  · rw [e1, inner_comb0]
  · rw [e2, inner_comb0]
  · rw [e3, inner_comb_comb]; ring

lemma eq_kap (h : InvBase n k) {p q c : ℝ} (hc : c ^ 2 ≤ 1) {x y z : Vec n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (e1 : inner ℝ x y = cos p) (e2 : inner ℝ x z = cos q)
    (e3 : inner ℝ y z = cos p * cos q + sin p * sin q * c) : k x y z = kap k p q c :=
  h.eq_kap' hx hy hz e1 e2 (by rw [e3, clamp_of_sq hc])

lemma kap_symm (h : InvBase n k) (p q c : ℝ) : kap k p q c = kap k q p c := by
  rw [kap, (h.psd _).1]
  refine h.eq_kap' (norm_ee _) (norm_far _ _) (norm_near _) (inner_comb0 _ _ _ _)
    (inner_comb0 _ _ _ _) ?_
  rw [inner_comb_comb]; ring

end InvBase

namespace InvKernel

/-- **Folding in the first distance.** -/
lemma kap_fold (h : InvKernel n k) (a : ℝ) {q c : ℝ} (hc : c ^ 2 ≤ 1) :
    kap k (π / 2 - a) q c = (Cd (n + 4) - ang q + tauA n q / 2) +
      (Cd (n + 4) - π / 2 + (1 - c ^ 2) * (psiA q / 2) + c ^ 2 * (ang q - 3 / 2 * tauA n q)) -
        kap k a q (-c) := by
  have hc' : (-c) ^ 2 ≤ 1 := by rwa [neg_sq]
  set z := comb n (cos q) (sin q * clamp (-c)) (sin q * √(1 - clamp (-c) ^ 2)) 0 with hz
  have hzn : ‖z‖ = 1 := norm_far _ _
  have z0 : inner ℝ (ee n 0) z = cos q := inner_comb0 _ _ _ _
  have z1 : inner ℝ (ee n 1) z = sin q * -c := by rw [hz, inner_comb1, clamp_of_sq hc']
  have hf := h.fold a (norm_ee 0) (norm_ee 1) hzn i01
  have n0 : ‖cos a • ee n 0 + sin a • ee n 1‖ = 1 := by rw [← fr_zero, norm_fr]
  have n1 : ‖-sin a • ee n 0 + cos a • ee n 1‖ = 1 := by rw [← fr_one, norm_fr]
  have s0 : inner ℝ (ee n 0) (ee n 0) = (1 : ℝ) := inner_self_one (norm_ee _)
  have s1 : inner ℝ (ee n 0) (ee n 1) = (0 : ℝ) := i01
  rw [h.value_J0 q (norm_ee _) hzn z0,
    h.value_J6 q hc' (norm_ee _) (norm_ee _) hzn s1 z0 z1,
    h.eq_kap (p := a) (q := q) hc' (norm_ee _) n0 hzn
      (by rw [inner_add_right, inner_smul_right, inner_smul_right, s0, s1]; ring) z0
      (by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, z0, z1]; ring),
    ← h.neg₂ _ _ _ (norm_ee _) n1 hzn,
    h.eq_kap (p := π / 2 - a) (q := q) hc (norm_ee _) (by rwa [norm_neg]) hzn
      (by rw [inner_neg_right, inner_add_right, inner_smul_right, inner_smul_right, s0, s1,
            cos_pi_div_two_sub]; ring) z0
      (by rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, z0, z1,
            cos_pi_div_two_sub, sin_pi_div_two_sub]; ring), neg_sq] at hf
  linarith

lemma kap_right (h : InvKernel n k) (q : ℝ) {c : ℝ} (hc : c ^ 2 ≤ 1) :
    kap k (π / 2) q c = Cd (n + 4) - π / 2 + (1 - c ^ 2) * (psiA q / 2) +
      c ^ 2 * (ang q - 3 / 2 * tauA n q) := by
  refine h.value_J6 q hc (norm_ee _) (norm_near _) (norm_far _ _) ?_ (inner_comb0 _ _ _ _) ?_
  · rw [inner_comb0, cos_pi_div_two]
  · rw [inner_comb_comb, cos_pi_div_two, sin_pi_div_two, clamp_of_sq hc]; ring

/-- The centered block kernel. -/
noncomputable def Gam (k : Vec n → Vec n → Vec n → ℝ) (a b t : ℝ) : ℝ :=
  kap k a b t - (Cd (n + 4) - ang a + tauA n a / 2) - (Cd (n + 4) - ang b + tauA n b / 2) +
    Cd (n + 4)

lemma Gam_symm (h : InvKernel n k) (a b t : ℝ) : Gam k a b t = Gam k b a t := by
  rw [Gam, Gam, h.kap_symm]; ring

lemma kap_ab (h : InvKernel n k) {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2) (hb : 0 ≤ b)
    (hb' : b ≤ π / 2) (hc : c ^ 2 ≤ 1) : kap k a (π / 2 - b) c = Cd (n + 4) +
      (-(π / 2) + b + Q0 a c) + ((n : ℝ) + 2) / 2 * (-((π / 2 * sin b ^ 2 - b) / 2) + Q1 a c) -
        Gam k a b (-c) := by
  rw [h.kap_symm, h.kap_fold b hc, h.kap_symm b a, Gam, tauA, tauA, psiA_of_mem ha ha',
    psiA_of_mem hb hb', ang_of_mem ha ha', ang_of_mem hb hb', Q0, Q1]
  ring

lemma ang_co {b : ℝ} : ang (π / 2 - b) = π / 2 - ang b := by
  rw [← ang_neg b, ← ang_add]; congr 1; ring

lemma psiA_co {b : ℝ} : psiA (π / 2 - b) = -psiA b := by
  rw [← psiA_neg b, ← psiA_add]; congr 1; ring

lemma kap_bb (h : InvKernel n k) {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2) (hb : 0 ≤ b)
    (hb' : b ≤ π / 2) (hc : c ^ 2 ≤ 1) : kap k (π / 2 - a) (π / 2 - b) c = Cd (n + 4) +
      (-(π / 2 * (1 - c ^ 2)) - Q0 a c - Q0 b c) + ((n : ℝ) + 2) / 2 * (-Q1 a c - Q1 b c) +
        Gam k a b c := by
  rw [h.kap_fold a hc, h.kap_ab ha ha' hb hb' (by rwa [neg_sq]), neg_neg, tauA, ang_co, psiA_co,
    psiA_of_mem hb hb', ang_of_mem hb hb', Q0, Q1, Q0, Q1, Q0, Q1]
  ring

lemma kap_an (h : InvKernel n k) {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2) (hc : c ^ 2 ≤ 1) :
    kap k a (π / 2) c = Cd (n + 4) + (-(π / 2) + Q0 a c) + ((n : ℝ) + 2) / 2 * Q1 a c := by
  rw [h.kap_symm, h.kap_right a hc, tauA, psiA_of_mem ha ha', ang_of_mem ha ha', Q0, Q1]
  ring

lemma kap_bn (h : InvKernel n k) {b c : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) (hc : c ^ 2 ≤ 1) :
    kap k (π / 2 - b) (π / 2) c = Cd (n + 4) + (-(π / 2 * (1 - c ^ 2)) - Q0 b c) +
      ((n : ℝ) + 2) / 2 * -Q1 b c := by
  rw [h.kap_symm, h.kap_right _ hc, tauA, ang_co, psiA_co, psiA_of_mem hb hb', ang_of_mem hb hb',
    Q0, Q1]
  ring

/-! ### Pole values -/

lemma Gam_one (h : InvKernel n k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    Gam k a b 1 = 2 * a + ((n : ℝ) + 2) / 2 * ((π / 2 * sin (b - a) ^ 2 - (b - a)) -
      (π / 2 * sin a ^ 2 - a) - (π / 2 * sin b ^ 2 - b)) := by
  have e : kap k a b 1 = k (fr n 0 0) (fr n a 0) (fr n b 0) := by
    refine (h.eq_kap (by norm_num) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) ?_ ?_ ?_).symm
    · rw [fr00, zero_sub, cos_neg]
    · rw [fr00, zero_sub, cos_neg]
    · rw [fr00, cos_sub]; ring
  have t : tauA n (a - b) = tauA n (b - a) := by rw [← tauA_neg, neg_sub]
  have t' : ang (a - b) = ang (b - a) := by rw [← ang_neg, neg_sub]
  rw [Gam, e, h.value_J5, t, t', sub_zero, sub_zero, tauA, tauA, tauA,
    psiA_of_mem ha (hab.trans hb), psiA_of_mem (ha.trans hab) hb,
    psiA_of_mem (sub_nonneg.2 hab) (by linarith), ang_of_mem ha (hab.trans hb),
    ang_of_mem (ha.trans hab) hb, ang_of_mem (sub_nonneg.2 hab) (by linarith)]
  ring

lemma Gam_neg_one (h : InvKernel n k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ π / 2) :
    Gam k a b (-1) = ((n : ℝ) + 2) / 2 * ((π / 2 * sin (a + b) ^ 2 - (a + b)) -
      (π / 2 * sin a ^ 2 - a) - (π / 2 * sin b ^ 2 - b)) := by
  have e : kap k a b (-1) = k (fr n 0 0) (fr n a 0) (fr n (-b) 0) := by
    refine (h.eq_kap (by norm_num) (norm_fr _ _) (norm_fr _ _) (norm_fr _ _) ?_ ?_ ?_).symm
    · rw [fr00, zero_sub, cos_neg]
    · rw [fr00, zero_sub, neg_neg]
    · rw [fr00, sub_neg_eq_add, cos_add]; ring
  rw [Gam, e, h.value_J5, sub_neg_eq_add, sub_zero, sub_zero, tauA_neg, tauA, tauA, tauA,
    psiA_of_mem ha (by linarith), psiA_of_mem hb (by linarith),
    psiA_of_mem (by linarith) hab, ang_of_mem ha (by linarith),
    ang_of_mem hb (by linarith), ang_of_mem (by linarith) hab]
  ring

/-! ### The centered block kernel of an invariant family

`cen k a b` is defined for every invariant family. It equals `Gam k a b` for an exact kernel. -/

end InvKernel

/-- The block kernel, centered with the values of `k` itself. -/
noncomputable def cen (k : Vec n → Vec n → Vec n → ℝ) (a b t : ℝ) : ℝ :=
  kap k a b t - k (ee n 0) (comb n (cos a) (sin a) 0 0) (ee n 0) -
    k (ee n 0) (comb n (cos b) (sin b) 0 0) (ee n 0) + k (ee n 0) (ee n 0) (ee n 0)

namespace InvBase

lemma cen_symm (h : InvBase n k) (a b t : ℝ) : cen k a b t = cen k b a t := by
  rw [cen, cen, h.kap_symm]; ring

end InvBase

lemma InvKernelAt.bddMeas_cen {C : ℝ} (h : InvKernelAt n C k) (a b : ℝ) :
    BddMeas (cen k a b) := by
  have h1 : BddMeas (kap k a b) := by
    refine ⟨h.meas _ _ _ ?_ fun t => norm_far _ _, ?_⟩
    · unfold comb; fun_prop
    · exact ⟨_, fun x => h.bound _ _ _⟩
  have h2 := h1.add (BddMeas.const (X := ℝ) (-k (ee n 0) (comb n (cos a) (sin a) 0 0) (ee n 0) -
    k (ee n 0) (comb n (cos b) (sin b) 0 0) (ee n 0) + k (ee n 0) (ee n 0) (ee n 0)))
  have e : cen k a b = fun t => kap k a b t +
      (-k (ee n 0) (comb n (cos a) (sin a) 0 0) (ee n 0) -
        k (ee n 0) (comb n (cos b) (sin b) 0 0) (ee n 0) + k (ee n 0) (ee n 0) (ee n 0)) :=
    funext fun t => by rw [cen]; ring
  rw [e]; exact h2

namespace InvBase

/-- The point at distance `a` in direction `u`. -/
noncomputable def pt (n : ℕ) (a : ℝ) (u : S2) : Vec n :=
  comb n (cos a) (sin a * (u : E3) 0) (sin a * (u : E3) 1) (sin a * (u : E3) 2)

lemma dotS_eq (u v : S2) : dotS u v = (u : E3) 0 * (v : E3) 0 + (u : E3) 1 * (v : E3) 1 +
    (u : E3) 2 * (v : E3) 2 := by
  rw [dotS, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

lemma inner_pt (a b : ℝ) (u v : S2) :
    inner ℝ (pt n a u) (pt n b v) = cos a * cos b + sin a * sin b * dotS u v := by
  rw [pt, pt, inner_comb_comb, dotS_eq]; ring

lemma norm_pt (a : ℝ) (u : S2) : ‖pt n a u‖ = 1 :=
  norm_of_inner (by rw [inner_pt, dotS_self]; linear_combination sin_sq_add_cos_sq a)

lemma inner_e0_pt (a : ℝ) (u : S2) : inner ℝ (ee n 0) (pt n a u) = cos a := inner_comb0 _ _ _ _

lemma centered_pt (h : InvBase n k) (a b : ℝ) (u v : S2) :
    k (ee n 0) (pt n a u) (pt n b v) - k (ee n 0) (pt n a u) (ee n 0) -
      k (ee n 0) (ee n 0) (pt n b v) + k (ee n 0) (ee n 0) (ee n 0) = cen k a b (dotS u v) := by
  have e (a : ℝ) (u : S2) : k (ee n 0) (pt n a u) (ee n 0) =
      k (ee n 0) (comb n (cos a) (sin a) 0 0) (ee n 0) := by
    refine h.gram (norm_ee _) (norm_pt _ _) (norm_ee _) (norm_ee _) (norm_near _) (norm_ee _)
      ?_ rfl ?_
    · rw [inner_e0_pt, inner_comb0]
    · rw [real_inner_comm, inner_e0_pt, real_inner_comm, inner_comb0]
  rw [h.eq_kap (dotS_sq_le u v) (norm_ee _) (norm_pt _ _) (norm_pt _ _) (inner_e0_pt _ _)
    (inner_e0_pt _ _) (inner_pt _ _ _ _), (h.psd _).1 (ee n 0) (pt n b v), e, e, cen]

/-- Two maps into a positive semidefinite kernel give a positive semidefinite block. -/
lemma _root_.FejesToth.IsPSDKernel.block {X Y : Type*} {l : X → X → ℝ} (hl : IsPSDKernel l)
    (f g : Y → X) (x y : ℝ) : IsPSDKernel fun u v =>
      x ^ 2 * l (f u) (f v) + x * y * (l (f u) (g v) + l (g u) (f v)) + y ^ 2 * l (g u) (g v) := by
  refine ⟨fun u v => ?_, fun N p c => ?_⟩
  · change x ^ 2 * l (f u) (f v) + x * y * (l (f u) (g v) + l (g u) (f v)) +
      y ^ 2 * l (g u) (g v) = x ^ 2 * l (f v) (f u) + x * y * (l (f v) (g u) + l (g v) (f u)) +
      y ^ 2 * l (g v) (g u)
    rw [hl.1 (f u) (f v), hl.1 (f u) (g v), hl.1 (g u) (f v), hl.1 (g u) (g v)]; ring
  · refine (hl.sum_nonneg (ι := Fin N × Fin 2) (fun i => ![f (p i.1), g (p i.1)] i.2)
      fun i => c i.1 * ![x, y] i.2).trans_eq ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma psd_cen (h : InvBase n k) (a b x y : ℝ) : IsPSDKernel fun u v : S2 =>
    x ^ 2 * cen k a a (dotS u v) + 2 * x * y * cen k a b (dotS u v) +
      y ^ 2 * cen k b b (dotS u v) := by
  have h1 := ((h.psd (ee n 0)).centered (ee n 0)).block (pt n a) (pt n b) x y
  simp only [h.centered_pt] at h1
  have e : (fun u v : S2 => x ^ 2 * cen k a a (dotS u v) + 2 * x * y * cen k a b (dotS u v) +
      y ^ 2 * cen k b b (dotS u v)) = fun u v => x ^ 2 * cen k a a (dotS u v) +
        x * y * (cen k a b (dotS u v) + cen k b a (dotS u v)) + y ^ 2 * cen k b b (dotS u v) := by
    funext u v; rw [h.cen_symm b a]; ring
  rw [e]; exact h1

end InvBase

namespace InvKernel

/-- For an exact kernel the two centered block kernels agree. -/
lemma cen_eq (h : InvKernel n k) (a b t : ℝ) : cen k a b t = Gam k a b t := by
  have e (a : ℝ) : k (ee n 0) (comb n (cos a) (sin a) 0 0) (ee n 0) =
      Cd (n + 4) - ang a + tauA n a / 2 := by
    rw [(h.psd _).1]
    exact h.value_J0 a (norm_ee _) (norm_near _) (inner_comb0 _ _ _ _)
  rw [cen, e, e, h.value_xxx (norm_ee _), Gam]

/-! ### The inequality on line triples -/

/-- Cosine of the dihedral angle. -/
noncomputable def dih (p q r : ℝ) : ℝ := (cos r - cos p * cos q) / (sin p * sin q)

lemma cos_dih {p q r : ℝ} (hp : sin p ≠ 0) (hq : sin q ≠ 0) :
    cos r = cos p * cos q + sin p * sin q * dih p q r := by
  rw [dih]; field_simp; ring

/-- The three-point inequality in polar form. -/
theorem triple (h : InvKernel n k) {p q r : ℝ} (hp : 0 < p) (hp' : p ≤ π / 2) (hq : 0 < q)
    (hq' : q ≤ π / 2) (hr : 0 < r) (hr' : r ≤ π / 2) (d1 : dih p q r ^ 2 ≤ 1)
    (d2 : dih p r q ^ 2 ≤ 1) (d3 : dih q r p ^ 2 ≤ 1) :
    kap k p q (dih p q r) + kap k p r (dih p r q) + kap k q r (dih q r p) ≤
      3 * Cd (n + 4) - p - q - r := by
  have hs {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π / 2) : sin t ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have sp := hs hp hp'
  have sq := hs hq hq'
  have sr := hs hr hr'
  let x := ee n 0
  let y := comb n (cos p) (sin p) 0 0
  let z := comb n (cos q) (sin q * clamp (dih p q r)) (sin q * √(1 - clamp (dih p q r) ^ 2)) 0
  have nx : ‖x‖ = 1 := norm_ee _
  have ny : ‖y‖ = 1 := norm_near _
  have nz : ‖z‖ = 1 := norm_far _ _
  have xy : inner ℝ x y = cos p := inner_comb0 _ _ _ _
  have xz : inner ℝ x z = cos q := inner_comb0 _ _ _ _
  have yz : inner ℝ y z = cos r := by
    rw [cos_dih (r := r) sp sq, inner_comb_comb, clamp_of_sq d1]; ring
  have yx := (real_inner_comm x y).trans xy
  have zx := (real_inner_comm x z).trans xz
  have zy := (real_inner_comm y z).trans yz
  have hi := h.ineq x y z nx ny nz
  rw [lineAngle_of_inner xy, lineAngle_of_inner yz, lineAngle_of_inner xz, ang_of_mem hp.le hp',
    ang_of_mem hq.le hq', ang_of_mem hr.le hr',
    h.eq_kap d1 nx ny nz xy xz (yz.trans (cos_dih sp sq)),
    h.eq_kap d2 ny nx nz yx yz (xz.trans (cos_dih sp sr)),
    h.eq_kap d3 nz nx ny zx zy (xy.trans (cos_dih sq sr))] at hi
  linarith

end InvKernel

end FejesToth.NoGo
