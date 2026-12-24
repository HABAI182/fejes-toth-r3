module

public import FejesToth.CertTablesSound
public import FejesToth.Kernel

/-!
# Soundness of the interval arithmetic and of the kernel table of the box checker

* `InI.add`, …, `InI.div`: interval operations;
* `cell_poly`: on a piece the kernel is the trilinear polynomial stored in the packed table;
  its value and its directional derivatives are bounded in `CertLoops`.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

/-! ### Interval operations -/

section Intervals

variable {I J : Iv} {x y : ℝ}

lemma InI.pos (h : InI I x) (h0 : Chk.pos I.lo = true) : 0 < x :=
  DIv.pos_of_mem h (pos_iff.1 h0)

lemma InI.neg_of_hi (h : InI I x) (h0 : Chk.pos (Int.neg I.hi) = true) : x < 0 := by
  have h1 := pos_iff.1 h0
  rw [ineg_eq] at h1
  have h2 : (I.hi : ℝ) < 0 := by exact_mod_cast (by omega : I.hi < 0)
  have h3 := (inI_iff.1 h).2
  linarith

lemma InI.nonneg (h : InI I x) (h0 : Chk.nonneg I.lo = true) : 0 ≤ x := by
  rw [nonneg_iff, decide_eq_true_eq] at h0
  exact DIv.nonneg_of_mem h h0

lemma InI.nonpos (h : InI I x) (h0 : Chk.nonneg (Int.neg I.hi) = true) : x ≤ 0 := by
  rw [nonneg_iff, decide_eq_true_eq, ineg_eq] at h0
  have h2 : (I.hi : ℝ) ≤ 0 := by exact_mod_cast (by omega : I.hi ≤ 0)
  have h3 := (inI_iff.1 h).2
  linarith

lemma InI.add (hx : InI I x) (hy : InI J y) : InI (I.add J) (x + y) := by
  rw [InI, Iv.add]; exact DIv.add_sound hx hy

lemma InI.sub (hx : InI I x) (hy : InI J y) : InI (I.sub J) (x - y) := by
  rw [InI, Iv.sub]; exact DIv.sub_sound hx hy

lemma InI.neg (hx : InI I x) : InI I.neg (-x) := by
  rw [InI, Iv.neg]; exact DIv.neg_sound hx

lemma InI.mul (hx : InI I x) (hy : InI J y) : InI (I.mul J) (x * y) := by
  have h := DIv.mul_sound hx hy
  unfold InI
  convert h using 1
  simp only [Iv.mul, nonneg_iff, seqI_eq, DIv.mul, shr_eq, shrU_eq, imin_eq, imax_eq]
  by_cases c : 0 ≤ I.lo ∧ 0 ≤ J.lo
  · rw [ite_eq_left c, decide_eq_true c.1, decide_eq_true c.2]; rfl
  · rw [ite_eq_right c]
    have : (decide (0 ≤ I.lo) && decide (0 ≤ J.lo)) = false := by
      rw [← Bool.not_eq_true]; simpa using c
    rw [this]; rfl

lemma InI.div (hx : InI I x) (hy : InI J y) (hJ : Chk.pos J.lo = true) :
    InI (I.div J) (x / y) := by
  have hJ0 := pos_iff.1 hJ
  have hJ1 : 0 < J.hi := by
    have h1 := inI_iff.1 hy
    have h2 : (J.lo : ℝ) ≤ J.hi := h1.1.trans h1.2
    exact hJ0.trans_le (by exact_mod_cast h2)
  have h := DIv.div_sound hx hy hJ0
  unfold InI
  convert h using 1
  have hU : DIv.one 30 = 1073741824 := by norm_num [DIv.one]
  simp only [Iv.div, nonneg_iff, DIv.div, hU, imul_eq]
  congr 1
  · by_cases c : 0 ≤ I.lo
    · rw [ite_eq_left c, decide_eq_true c, Bool.cond_true, fdiv_eq _ hJ1]
    · rw [ite_eq_right c, decide_eq_false c, Bool.cond_false, fdiv_eq _ hJ0]
  · by_cases c : 0 ≤ I.hi
    · rw [ite_eq_left c, decide_eq_true c, Bool.cond_true, cdiv_eq _ hJ0]
    · rw [ite_eq_right c, decide_eq_false c, Bool.cond_false, cdiv_eq _ hJ1]

lemma InI.capOne (hx : InI I x) (h1 : x ≤ 1) : InI (capOne I) x := by
  rw [inI_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rw [Chk.capOne, imin_eq, Int.cast_min]
  refine le_min hx.2 ?_
  push_cast; linarith

lemma inI_ofI (n : ℤ) : InI (ofI n) n := by
  rw [inI_iff, ofI, mk_eq, imul_eq]; push_cast; exact ⟨le_rfl, le_rfl⟩

lemma inI_one : InI one 1 := by rw [inI_iff, one]; norm_num

lemma inI_zero : InI ⟨0, 0⟩ 0 := by rw [inI_iff]; norm_num

end Intervals

/-! ### The kernel on a piece -/

/-- A cell of the kernel, cut by the two diagonals `U = S` and `U + S = 1`. -/
structure Pc where
  i : ℕ
  j : ℕ
  k : ℕ
  m1 : Bool
  m2 : Bool

/-- The diagonal conditions of a piece. -/
def Diag (i j : ℕ) (m1 m2 : Bool) (x y : ℝ) : Prop :=
  (if m1 then foldU j (y - j) ≤ foldU i (x - i) else foldU i (x - i) ≤ foldU j (y - j)) ∧
    if m2 then 1 ≤ foldU i (x - i) + foldU j (y - j) else foldU i (x - i) + foldU j (y - j) ≤ 1

/-- The point `(x, y, d)` lies in the closed piece `p`. -/
structure Pc.In (p : Pc) (x y d : ℝ) : Prop where
  hi : p.i < 4
  hj : p.j < 4
  hk : p.k < 8
  x0 : (p.i : ℝ) ≤ x
  x1 : x ≤ p.i + 1
  y0 : (p.j : ℝ) ≤ y
  y1 : y ≤ p.j + 1
  d0 : (p.k : ℝ) ≤ d
  d1 : d ≤ p.k + 1
  diag : Diag p.i p.j p.m1 p.m2 x y

/-- The packed coefficients of a piece. -/
def Pc.c (p : Pc) : ℕ := pc p.i p.j p.k (nb p.m1) (nb p.m2)

/-- The trilinear polynomial with coefficients `c n`. -/
noncomputable def poly (c : ℕ → ℤ) (u v w : ℝ) : ℝ :=
  c 0 + c 1 * w + c 2 * v + c 3 * (v * w) + c 4 * u + c 5 * (u * w) + c 6 * (u * v) +
    c 7 * (u * v * w)

/-- The coefficients of `U = e + s u` in cell `i`. -/
def e0 (i : ℕ) : ℤ := if i ≤ 1 then 0 else 1

/-- The coefficients of `U = e + s u` in cell `i`. -/
def e1 (i : ℕ) : ℤ := if i ≤ 1 then 1 else -1

/-- Coefficients (`1`, `v`, `u`, `u v`) of `min U S - U S` on a piece. -/
def b1 (i j : ℕ) (m1 : Bool) (n : ℕ) : ℤ :=
  match n with
  | 0 => (if m1 then e0 j else e0 i) - e0 i * e0 j
  | 1 => (if m1 then e1 j else 0) - e0 i * e1 j
  | 2 => (if m1 then 0 else e1 i) - e1 i * e0 j
  | _ => -(e1 i * e1 j)

/-- Coefficients (`1`, `v`, `u`, `u v`) of `min U (1 - S) - U (1 - S)` on a piece. -/
def b2 (i j : ℕ) (m2 : Bool) (n : ℕ) : ℤ :=
  match n with
  | 0 => (if m2 then 1 - e0 j else e0 i) - e0 i * (1 - e0 j)
  | 1 => (if m2 then -e1 j else 0) + e0 i * e1 j
  | 2 => (if m2 then 0 else e1 i) - e1 i * (1 - e0 j)
  | _ => e1 i * e1 j

/-- Coefficients of the bilinear interpolation of `V` at the node `k`. -/
def vc (i j k n : ℕ) : ℤ :=
  match n with
  | 0 => tabV i j k
  | 1 => tabV i (j + 1) k - tabV i j k
  | 2 => tabV (i + 1) j k - tabV i j k
  | _ => tabV (i + 1) (j + 1) k - tabV (i + 1) j k - tabV i (j + 1) k + tabV i j k

/-- The node of the bridge tables: folding exactly one side reverses the angle. -/
def nd (i j k : ℕ) : ℕ := if (i ≤ 1 ↔ j ≤ 1) then k else 8 - k

/-- Eight times the kernel at the node `k`, in units of `π / 6000`. -/
def nodeC (i j : ℕ) (m1 m2 : Bool) (k n : ℕ) : ℤ :=
  8 * vc i j k n + 2 * (e1 i * e1 j) *
    (b1 i j m1 n * tabC (lay i) (lay j) (nd i j k) + b2 i j m2 n * tabR (lay i) (lay j) (nd i j k))

/-- The coefficients of the polynomial on a piece. -/
def cf (i j k : ℕ) (m1 m2 : Bool) (n : ℕ) : ℤ :=
  if n % 2 = 0 then nodeC i j m1 m2 k (n / 2)
  else nodeC i j m1 m2 (k + 1) (n / 2) - nodeC i j m1 m2 k (n / 2)

set_option maxRecDepth 100000 in
lemma cof_table : ∀ i < 4, ∀ j < 4, ∀ k < 8, ∀ m1 m2 : Bool, ∀ n < 8,
    fl (pc i j k (nb m1) (nb m2)) n = cf i j k m1 m2 n := by decide +kernel

lemma foldU_eq (i : ℕ) (u : ℝ) : foldU i u = e0 i + e1 i * u := by
  unfold foldU e0 e1; split_ifs <;> push_cast <;> ring

lemma sgnL_eq (i : ℕ) : sgnL i = e1 i := by unfold sgnL e1; split_ifs <;> simp

lemma min_left (i j : ℕ) (m1 : Bool) (u v : ℝ) (h : if m1 then foldU j v ≤ foldU i u
    else foldU i u ≤ foldU j v) : br (foldU i u) (foldU j v) =
      b1 i j m1 0 + b1 i j m1 1 * v + b1 i j m1 2 * u + b1 i j m1 3 * (u * v) := by
  unfold br
  cases m1
  · simp only [Bool.false_eq_true, ite_false] at h
    rw [min_eq_left h]; simp only [foldU_eq, b1, Bool.false_eq_true, ite_false]; push_cast; ring
  · simp only [ite_true] at h
    rw [min_eq_right h]; simp only [foldU_eq, b1, ite_true]; push_cast; ring

lemma min_right (i j : ℕ) (m2 : Bool) (u v : ℝ) (h : if m2 then 1 ≤ foldU i u + foldU j v
    else foldU i u + foldU j v ≤ 1) : br (foldU i u) (1 - foldU j v) =
      b2 i j m2 0 + b2 i j m2 1 * v + b2 i j m2 2 * u + b2 i j m2 3 * (u * v) := by
  unfold br
  cases m2
  · simp only [Bool.false_eq_true, ite_false] at h
    rw [min_eq_left (by linarith)]
    simp only [foldU_eq, b2, Bool.false_eq_true, ite_false]; push_cast; ring
  · simp only [ite_true] at h
    rw [min_eq_right (by linarith)]
    simp only [foldU_eq, b2, ite_true]; push_cast; ring

lemma lin_turn (T : ℕ → ℤ) (i j : ℕ) {k : ℕ} (hk : k < 8) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    lin T (turn i j (k + w)) = (1 - w) * T (nd i j k) + w * T (nd i j (k + 1)) := by
  unfold turn nd
  split_ifs with h
  · exact lin_cell T hk h0 h1
  · have e : 8 - ((k : ℝ) + w) = ((7 - k : ℕ) : ℝ) + (1 - w) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, lin_cell T (by omega) (by linarith) (by linarith),
      show 7 - k + 1 = 8 - k by omega, show 8 - (k + 1) = 7 - k by omega]
    ring

/-- **The kernel on a piece** is the polynomial of the packed table. -/
theorem cell_poly {p : Pc} {x y d : ℝ} (h : p.In x y d) :
    48000 / π * cellK x y d = poly (fl p.c) (x - p.i) (y - p.j) (d - p.k) := by
  obtain ⟨hi, hj, hk, x0, x1, y0, y1, d0, d1, g1, g2⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u, x = p.i + u := ⟨x - p.i, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = p.j + v := ⟨y - p.j, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, d = p.k + w := ⟨d - p.k, by ring⟩
  have ew {T : ℕ → ℤ} := lin_cell T hk (w := w) (by linarith) (by linarith)
  have et (T : ℕ → ℤ) := lin_turn T p.i p.j hk (w := w) (by linarith) (by linarith)
  simp only [add_sub_cancel_left] at g1 g2 ⊢
  rw [cellK_cell hi hj (by linarith) (by linarith) (by linarith) (by linarith),
    min_left _ _ _ _ _ g1, min_right _ _ _ _ _ g2]
  have hc (n : ℕ) (hn : n < 8) := cof_table p.i hi p.j hj p.k hk p.m1 p.m2 n hn
  simp only [poly, Pc.c, hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num),
    hc 3 (by norm_num), hc 4 (by norm_num), hc 5 (by norm_num), hc 6 (by norm_num),
    hc 7 (by norm_num), et, ew, sgnL_eq]
  norm_num [cf, nodeC, vc]
  have := pi_ne_zero
  field_simp
  ring

end FejesToth.Chk
