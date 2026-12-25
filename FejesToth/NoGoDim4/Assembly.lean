module

public import FejesToth.NoGoDim4.Radial
public import FejesToth.NoGoDim4.Cert

/-!
# Assembly of the contradiction

The ten line triples, weighted by the certificate, and the dual inequality give
`0 ≤ T₀ + (d - 2) / 2 * T₁`, where `T₀` and `T₁` are closed expressions which interval
arithmetic shows to be negative.
-/

@[expose] public section

open Real

namespace FejesToth.NoGo

open InvKernel

/-- The side lengths as reals. -/
noncomputable def sd (i : ℕ) : ℝ := (sideE i).eval

/-- `(π / 2) sin² a - a`. -/
def psiE (a : Ex) : Ex := .sub (.mul (.div .pi (.z 2)) (.mul (.sin a) (.sin a))) a

/-- `Q0` as an expression. -/
def Q0E (a c : Ex) : Ex :=
  .add (.mul (.sub (.z 1) (.mul c c)) (.div (psiE a) (.z 2))) (.mul (.mul c c) a)

/-- `Q1` as an expression. -/
def Q1E (a c : Ex) : Ex := .sub (.z 0) (.mul (.mul c c) (.mul (.div (.z 3) (.z 2)) (psiE a)))

/-- Known part of `K - C` at a vertex with sides `i ≤ j`, constant coefficient. -/
def F0E (i j : ℕ) (c : Ex) : Ex :=
  if i < 2 then
    if j < 4 then .add (.sub (sideE (j - 2)) (.div .pi (.z 2))) (Q0E (sideE i) c)
    else .sub (Q0E (sideE i) c) (.div .pi (.z 2))
  else
    if j < 4 then .sub (.sub (.mul (.div .pi (.z 2)) (.sub (.mul c c) (.z 1)))
      (Q0E (sideE (i - 2)) c)) (Q0E (sideE (j - 2)) c)
    else .sub (.mul (.div .pi (.z 2)) (.sub (.mul c c) (.z 1))) (Q0E (sideE (i - 2)) c)

/-- Known part of `K - C` at a vertex, coefficient of `(d - 2) / 2`. -/
def F1E (i j : ℕ) (c : Ex) : Ex :=
  if i < 2 then
    if j < 4 then .sub (Q1E (sideE i) c) (.div (psiE (sideE (j - 2))) (.z 2))
    else Q1E (sideE i) c
  else
    if j < 4 then .sub (.sub (.z 0) (Q1E (sideE (i - 2)) c)) (Q1E (sideE (j - 2)) c)
    else .sub (.z 0) (Q1E (sideE (i - 2)) c)

/-- The dihedral cosine of three sides, as an expression. -/
def dE (p q r : ℕ) : Ex := dihE (sideE p) (sideE q) (sideE r)

/-- Constant coefficient of a triple, including the side lengths. -/
def A0 (p q r : ℕ) : Ex :=
  .add (.add (.add (F0E p q (dE p q r)) (F0E p r (dE p r q))) (F0E q r (dE q r p)))
    (.add (.add (sideE p) (sideE q)) (sideE r))

/-- Coefficient of `(d - 2) / 2` of a triple. -/
def A1 (p q r : ℕ) : Ex :=
  .add (.add (F1E p q (dE p q r)) (F1E p r (dE p r q))) (F1E q r (dE q r p))

/-- `x ^ 2 - 1`. -/
def sqE (x : Ex) : Ex := .sub (.mul x x) (.z 1)

/-- All dihedral cosines of a triple are cosines. -/
def okT (p q r : ℕ) : Bool :=
  (sqE (dE p q r)).isNeg && (sqE (dE p r q)).isNeg && (sqE (dE q r p)).isNeg

/-- The ten triples and their weights. -/
def trs : List (ℕ × ℕ × ℕ × ℤ) := [(0, 2, 2, 2762), (0, 2, 3, 4154), (0, 3, 3, 3057),
  (1, 2, 2, 5832), (1, 2, 3, 2050), (1, 2, 4, 60654), (1, 3, 3, 4805), (2, 2, 3, 10369),
  (2, 3, 3, 3309), (3, 3, 3, 3006)]

theorem trs_ok : trs.all (fun t => okT t.1 t.2.1 t.2.2.1) = true := by decide +kernel

/-- Weighted sum over the triples. -/
def sumE (f : ℕ → ℕ → ℕ → Ex) : List (ℕ × ℕ × ℕ × ℤ) → Ex
  | [] => .z 0
  | t :: L => .add (.mul (.z t.2.2.2) (f t.1 t.2.1 t.2.2.1)) (sumE f L)

/-- Pole coefficient at `+1`. -/
def P1 (a b : Ex) : Ex := .sub (.sub (psiE (.sub b a)) (psiE a)) (psiE b)

/-- Pole coefficient at `-1`. -/
def M1 (a b : Ex) : Ex := .sub (.sub (psiE (.add a b)) (psiE a)) (psiE b)

/-- The constant coefficient of the certificate value. -/
def T0E : Ex := .sub
  (.add (.add (.mul (.z 12622) (.mul (.z 2) (sideE 0))) (.mul (.z 7194) (.mul (.z 2) (sideE 0))))
    (.mul (.z 12596) (.mul (.z 2) (sideE 1)))) (sumE A0 trs)

/-- The coefficient of `(d - 2) / 2` of the certificate value. -/
def T1E : Ex := .sub
  (.add (.add (.add (.mul (.z 12622) (P1 (sideE 0) (sideE 0)))
    (.mul (.z 7194) (P1 (sideE 0) (sideE 1)))) (.mul (.z 12596) (P1 (sideE 1) (sideE 1))))
    (.add (.add (.mul (.z 223) (M1 (sideE 0) (sideE 0)))
      (.mul (.z 534) (M1 (sideE 0) (sideE 1)))) (.mul (.z 140) (M1 (sideE 1) (sideE 1)))))
  (sumE A1 trs)

theorem T0E_neg : T0E.eval < 0 := Ex.isNeg_sound (by decide +kernel)

theorem T1E_neg : T1E.eval < 0 := Ex.isNeg_sound (by decide +kernel)

/-! ### Real meaning of the expressions -/

lemma psiE_eval (a : Ex) : (psiE a).eval = π / 2 * sin a.eval ^ 2 - a.eval := by
  simp only [psiE, Ex.eval]; push_cast; ring

lemma Q0E_eval (a c : Ex) : (Q0E a c).eval = Q0 a.eval c.eval := by
  simp only [Q0E, Ex.eval, psiE_eval, Q0]; push_cast; ring

lemma Q1E_eval (a c : Ex) : (Q1E a c).eval = Q1 a.eval c.eval := by
  simp only [Q1E, Ex.eval, psiE_eval, Q1]; push_cast; ring

lemma sd0 : sd 0 = π / 36 := by simp [sd, sideE, Ex.eval]
lemma sd1 : sd 1 = 13 * π / 450 := by simp [sd, sideE, Ex.eval]
lemma sd2 : sd 2 = π / 2 - sd 0 := by simp [sd, sideE, Ex.eval]
lemma sd3 : sd 3 = π / 2 - sd 1 := by simp [sd, sideE, Ex.eval]
lemma sd4 : sd 4 = π / 2 := by simp [sd, sideE, Ex.eval]

lemma sd_pos (i : ℕ) : 0 < sd i ∧ sd i ≤ π / 2 := by
  have := pi_pos
  match i with
  | 0 => rw [sd0]; constructor <;> linarith
  | 1 => rw [sd1]; constructor <;> linarith
  | 2 => rw [sd2, sd0]; constructor <;> linarith
  | 3 => rw [sd3, sd1]; constructor <;> linarith
  | n + 4 => simp only [sd, sideE, Ex.eval]; push_cast; constructor <;> linarith

lemma dE_eval (p q r : ℕ) : (dE p q r).eval = dih (sd p) (sd q) (sd r) := rfl

lemma sq_of_isNeg {x : Ex} (h : (sqE x).isNeg = true) : x.eval ^ 2 ≤ 1 := by
  have := Ex.isNeg_sound h
  simp only [sqE, Ex.eval] at this; push_cast at this
  nlinarith

variable {n : ℕ} {k : Vec n → Vec n → Vec n → ℝ}

/-- The unknown part of `K - C` at a vertex. -/
noncomputable def Gpart (k : Vec n → Vec n → Vec n → ℝ) (i j : ℕ) (c : ℝ) : ℝ :=
  if i < 2 then if j < 4 then -Gam k (sd i) (sd (j - 2)) (-c) else 0
  else if j < 4 then Gam k (sd (i - 2)) (sd (j - 2)) c else 0

/-- The dual certificate inequality for three block functions. It involves finitely many values. -/
def DualIneq (γ₀ γ₁ γ₂ : ℝ → ℝ) : Prop :=
  (terms.map fun t => t.w0 * γ₀ t.c + t.w1 * γ₁ t.c + t.w2 * γ₂ t.c).sum ≤
    (12622 * γ₀ 1 + 7194 * γ₁ 1 + 12596 * γ₂ 1) + (223 * γ₀ (-1) + 534 * γ₁ (-1) + 140 * γ₂ (-1))

/-- The dual inequality holds for invariant kernels at every constant. This is the only step which
uses measurability. -/
theorem InvKernelAt.dualIneq {C : ℝ} (h : InvKernelAt n C k) :
    DualIneq (cen k (sd 0) (sd 0)) (cen k (sd 0) (sd 1)) (cen k (sd 1) (sd 1)) :=
  dual_nonneg (h.bddMeas_cen (sd 0) (sd 0)) (h.bddMeas_cen (sd 0) (sd 1))
    (h.bddMeas_cen (sd 1) (sd 1)) (h.psd_cen (sd 0) (sd 1))
    (a := 12622) (b := 7194) (c := 12596) (a' := 223) (b' := 534) (c' := 140)
    (by constructor <;> norm_num) (by constructor <;> norm_num) terms terms_interior cert_modes

namespace InvKernel

/-- Every vertex value is known up to the block kernel. -/
lemma vertex (h : InvKernel n k) {i j : ℕ} (hi : i < 4) (hj : 2 ≤ j) (hj' : j ≤ 4) {c : Ex}
    (hc : c.eval ^ 2 ≤ 1) : kap k (sd i) (sd j) c.eval = Cd (n + 4) + (F0E i j c).eval +
      ((n : ℝ) + 2) / 2 * (F1E i j c).eval + Gpart k i j c.eval := by
  have p0 := sd_pos 0
  have p1 := sd_pos 1
  have key {a b : ℕ} (e : ℝ) (f : ℝ) (g : ℝ) (e' f' g' : ℝ) (h1 : kap k (sd a) (sd b) c.eval =
      Cd (n + 4) + e + ((n : ℝ) + 2) / 2 * f + g) (he : e = e') (hf : f = f') (hg : g = g') :
      kap k (sd a) (sd b) c.eval = Cd (n + 4) + e' + ((n : ℝ) + 2) / 2 * f' + g' := by
    rw [h1, he, hf, hg]
  have ab {a b : ℕ} (ha : a < 2) (hb : b < 2) (hs : sd (b + 2) = π / 2 - sd b) :
      kap k (sd a) (sd (b + 2)) c.eval = Cd (n + 4) + (F0E a (b + 2) c).eval +
        ((n : ℝ) + 2) / 2 * (F1E a (b + 2) c).eval + Gpart k a (b + 2) c.eval := by
    rw [hs, h.kap_ab (sd_pos a).1.le (sd_pos a).2 (sd_pos b).1.le (sd_pos b).2 hc]
    have h4 : b + 2 < 4 := by omega
    simp only [F0E, F1E, Gpart, ha, h4, ite_true, Nat.add_sub_cancel, Ex.eval, Q0E_eval, Q1E_eval,
      psiE_eval, ← sd.eq_def]
    push_cast; ring
  have bb {a b : ℕ} (ha : a < 2) (hb : b < 2) (hs : sd (a + 2) = π / 2 - sd a)
      (hs' : sd (b + 2) = π / 2 - sd b) :
      kap k (sd (a + 2)) (sd (b + 2)) c.eval = Cd (n + 4) + (F0E (a + 2) (b + 2) c).eval +
        ((n : ℝ) + 2) / 2 * (F1E (a + 2) (b + 2) c).eval + Gpart k (a + 2) (b + 2) c.eval := by
    rw [hs, hs', h.kap_bb (sd_pos a).1.le (sd_pos a).2 (sd_pos b).1.le (sd_pos b).2 hc]
    have h4 : b + 2 < 4 := by omega
    have h5 : ¬ a + 2 < 2 := by omega
    simp only [F0E, F1E, Gpart, h4, h5, ite_true, ite_false, Nat.add_sub_cancel, Ex.eval, Q0E_eval,
      Q1E_eval, ← sd.eq_def]
    push_cast; ring
  have an {a : ℕ} (ha : a < 2) :
      kap k (sd a) (sd 4) c.eval = Cd (n + 4) + (F0E a 4 c).eval +
        ((n : ℝ) + 2) / 2 * (F1E a 4 c).eval + Gpart k a 4 c.eval := by
    rw [sd4, h.kap_an (sd_pos a).1.le (sd_pos a).2 hc]
    have h4 : ¬ 4 < 4 := by omega
    simp only [F0E, F1E, Gpart, ha, h4, ite_true, ite_false, Ex.eval, Q0E_eval, Q1E_eval,
      ← sd.eq_def]
    push_cast; ring
  have bn {a : ℕ} (hs : sd (a + 2) = π / 2 - sd a) :
      kap k (sd (a + 2)) (sd 4) c.eval = Cd (n + 4) + (F0E (a + 2) 4 c).eval +
        ((n : ℝ) + 2) / 2 * (F1E (a + 2) 4 c).eval + Gpart k (a + 2) 4 c.eval := by
    rw [hs, sd4, h.kap_bn (sd_pos a).1.le (sd_pos a).2 hc]
    have h4 : ¬ 4 < 4 := by omega
    have h5 : ¬ a + 2 < 2 := by omega
    simp only [F0E, F1E, Gpart, h4, h5, ite_false, Nat.add_sub_cancel, Ex.eval, Q0E_eval,
      Q1E_eval, ← sd.eq_def]
    push_cast; ring
  interval_cases i <;> interval_cases j
  · exact ab (a := 0) (b := 0) (by omega) (by omega) sd2
  · exact ab (a := 0) (b := 1) (by omega) (by omega) sd3
  · exact an (by omega)
  · exact ab (a := 1) (b := 0) (by omega) (by omega) sd2
  · exact ab (a := 1) (b := 1) (by omega) (by omega) sd3
  · exact an (by omega)
  · exact bb (a := 0) (b := 0) (by omega) (by omega) sd2 sd2
  · exact bb (a := 0) (b := 1) (by omega) (by omega) sd2 sd3
  · exact bn (a := 0) sd2
  · exact bb (a := 1) (b := 0) (by omega) (by omega) sd3 sd2
  · exact bb (a := 1) (b := 1) (by omega) (by omega) sd3 sd3
  · exact bn (a := 1) sd3

/-- The inequality of one line triple, with all known values inserted. -/
lemma slack (h : InvKernel n k) {p q r : ℕ} {w : ℤ} (ht : (p, q, r, w) ∈ trs) (hp : p < 4)
    (hq : 2 ≤ q) (hq' : q < 4) (hr : 2 ≤ r) (hr' : r ≤ 4) :
    (A0 p q r).eval + ((n : ℝ) + 2) / 2 * (A1 p q r).eval + Gpart k p q (dE p q r).eval +
      Gpart k p r (dE p r q).eval + Gpart k q r (dE q r p).eval ≤ 0 := by
  have hok := List.all_eq_true.1 trs_ok _ ht
  simp only [okT, Bool.and_eq_true] at hok
  obtain ⟨⟨o1, o2⟩, o3⟩ := hok
  have s1 := sq_of_isNeg o1
  have s2 := sq_of_isNeg o2
  have s3 := sq_of_isNeg o3
  have h1 := h.triple (sd_pos p).1 (sd_pos p).2 (sd_pos q).1 (sd_pos q).2 (sd_pos r).1
    (sd_pos r).2 s1 s2 s3
  rw [← dE_eval, ← dE_eval, ← dE_eval, h.vertex hp hq (by omega) s1, h.vertex hp hr hr' s2,
    h.vertex hq' hr hr' s3] at h1
  simp only [A0, A1, Ex.eval, ← sd.eq_def]
  linarith

/-- **There is no invariant exact kernel** whose block kernels satisfy the dual inequality. -/
theorem false (h : InvKernel n k)
    (hdual : DualIneq (Gam k (sd 0) (sd 0)) (Gam k (sd 0) (sd 1)) (Gam k (sd 1) (sd 1))) :
    False := by
  rw [DualIneq] at hdual
  have p0 := sd_pos 0
  have p1 := sd_pos 1
  have h01 : sd 0 ≤ sd 1 := by rw [sd0, sd1]; linarith [pi_pos]
  have hsum : sd 1 + sd 1 ≤ π / 2 := by rw [sd1]; linarith [pi_pos]
  rw [h.Gam_one p0.1.le le_rfl p0.2, h.Gam_one p0.1.le h01 p1.2, h.Gam_one p1.1.le le_rfl p1.2,
    h.Gam_neg_one p0.1.le p0.1.le (by linarith), h.Gam_neg_one p0.1.le p1.1.le (by linarith),
    h.Gam_neg_one p1.1.le p1.1.le hsum] at hdual
  have t1 := h.slack (p := 0) (q := 2) (r := 2) (w := 2762) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t2 := h.slack (p := 0) (q := 2) (r := 3) (w := 4154) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t3 := h.slack (p := 0) (q := 3) (r := 3) (w := 3057) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t4 := h.slack (p := 1) (q := 2) (r := 2) (w := 5832) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t5 := h.slack (p := 1) (q := 2) (r := 3) (w := 2050) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t6 := h.slack (p := 1) (q := 2) (r := 4) (w := 60654) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t7 := h.slack (p := 1) (q := 3) (r := 3) (w := 4805) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t8 := h.slack (p := 2) (q := 2) (r := 3) (w := 10369) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t9 := h.slack (p := 2) (q := 3) (r := 3) (w := 3309) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t10 := h.slack (p := 3) (q := 3) (r := 3) (w := 3006) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have n0 := T0E_neg
  have n1 := T1E_neg
  have hg : (0 : ℝ) ≤ ((n : ℝ) + 2) / 2 := by positivity
  have n2 := mul_nonpos_of_nonneg_of_nonpos hg n1.le
  simp only [T0E, T1E, sumE, trs, Ex.eval, P1, M1, psiE_eval, ← sd.eq_def] at n0 n2
  simp only [Gpart, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, h.Gam_symm (sd 1) (sd 0)]
    at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  simp only [terms, items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.ex,
    ite_true, Bool.false_eq_true, ite_false, Ex.eval, ← dE.eq_def] at hdual
  push_cast at n0 n2 hdual
  simp only [zero_sub] at hdual
  generalize ((n : ℝ) + 2) / 2 = g at *
  linarith

end InvKernel

end FejesToth.NoGo
