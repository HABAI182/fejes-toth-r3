module

public import FejesToth.Reduction
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The exact 21-row three-point kernel

All angles are measured in units of `h = π / 8`; table entries are integers over `6000`.
`cellK a b d` is the kernel as a function of the two sides `a, b ∈ [0, 4]` and of the angle
`d ∈ [0, 8]` between them, and `kernel x y z` is the kernel on unit vectors of `ℝ³`.
-/

@[expose] public section

open Finset

namespace FejesToth

/-! ### Tables -/

/-- The fifteen rows of the mean table `V`, indexed by `i ≤ j ≤ 4`. -/
def vRow : ℕ → ℕ → List ℤ
  | 0, 0 => [2000, 2000, 2000, 2000, 2000, 2000, 2000, 2000, 2000]
  | 0, 1 => [1202, 1202, 1202, 1202, 1202, 1202, 1202, 1202, 1202]
  | 0, 2 => [500, 500, 500, 500, 500, 500, 500, 500, 500]
  | 0, 3 => [-202, -202, -202, -202, -202, -202, -202, -202, -202]
  | 0, 4 => [-1000, -1000, -1000, -1000, -1000, -1000, -1000, -1000, -1000]
  | 1, 1 => [2096, 1842, 1392, 852, 462, 306, 384, 516, 596]
  | 1, 2 => [1202, 1080, 762, 372, 53, -126, -161, -124, -106]
  | 1, 3 => [500, 440, 217, -60, -356, -606, -791, -886, -1000]
  | 1, 4 => [-106, -246, -601, -956, -1096, -956, -601, -246, -106]
  | 2, 2 => [2000, 1548, 1110, 420, -250, -641, -860, -827, -1000]
  | 2, 3 => [1106, 845, 411, -95, -553, -593, -512, -359, -202]
  | 2, 4 => [500, 221, -250, -721, -1000, -721, -250, 221, 500]
  | 3, 3 => [1904, 1372, 690, -82, -750, -628, -318, 46, 404]
  | 3, 4 => [1106, 688, 101, -486, -904, -486, 101, 688, 1106]
  | 4, 4 => [2000, 1442, 500, -442, -1000, -442, 500, 1442, 2000]
  | _, _ => []

/-- The three rows of the aligned layer table `C`, indexed by `i ≤ j ≤ 1`. -/
def cRow : ℕ → ℕ → List ℤ
  | 0, 0 => [6768, 5514, 3780, 1332, 0, -852, -504, -408, 0]
  | 0, 1 => [-768, -210, -1032, -114, -36, 1188, 606, 924, 0]
  | 1, 1 => [6768, 2730, 1974, -1230, 1824, 1614, 3132, -1116, 0]
  | _, _ => []

/-- The three rows of the reversed layer table `R`, indexed by `i ≤ j ≤ 1`. -/
def rRow : ℕ → ℕ → List ℤ
  | 0, 0 => [0, 294, 222, 426, -48, -180, -660, -552, -768]
  | 0, 1 => [0, -372, 678, -66, 0, -1320, -678, -888, 0]
  | 1, 1 => [0, 2190, 852, 2604, -1032, 216, -1500, 1800, 768]
  | _, _ => []

/-- The symmetric table `V`. -/
def tabV (i j k : ℕ) : ℤ := (vRow (min i j) (max i j)).getD k 0

/-- The symmetric table `C`. -/
def tabC (i j k : ℕ) : ℤ := (cRow (min i j) (max i j)).getD k 0

/-- The symmetric table `R`. -/
def tabR (i j k : ℕ) : ℤ := (rRow (min i j) (max i j)).getD k 0

lemma tabV_comm (i j : ℕ) : tabV i j = tabV j i := by
  funext k; rw [tabV, tabV, min_comm, max_comm]

lemma tabC_comm (i j : ℕ) : tabC i j = tabC j i := by
  funext k; rw [tabC, tabC, min_comm, max_comm]

lemma tabR_comm (i j : ℕ) : tabR i j = tabR j i := by
  funext k; rw [tabR, tabR, min_comm, max_comm]

/-! ### Piecewise linear building blocks -/

/-- The unit hat function. -/
noncomputable def hat (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The clamp of `t` to `[0, 1]`. -/
noncomputable def ramp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The Brownian bridge covariance. -/
noncomputable def br (p q : ℝ) : ℝ := min p q - p * q

/-- Linear interpolation of the nodes `T 0, …, T 8` on `[0, 8]`. -/
noncomputable def lin (T : ℕ → ℤ) (d : ℝ) : ℝ := ∑ k ∈ range 9, (T k : ℝ) * hat (d - k)

/-- The layer index of a cell, after folding about `a = 2`. -/
def lay (i : ℕ) : ℕ := if i ≤ 1 then i else 3 - i

/-- The local coordinate of `a` in cell `i`, folded about `a = 2`, clamped outside the cell. -/
noncomputable def loc (i : ℕ) (a : ℝ) : ℝ := if i ≤ 1 then ramp (a - i) else 1 - ramp (a - i)

/-- The sign of a cell: folded cells carry a minus sign. -/
def sgnL (i : ℕ) : ℝ := if i ≤ 1 then 1 else -1

/-- Folding exactly one of the two sides turns the angle by a half turn. -/
noncomputable def turn (i j : ℕ) (d : ℝ) : ℝ := if (i ≤ 1 ↔ j ≤ 1) then d else 8 - d

/-- The trilinear mean part, in units of `π / 6000`. -/
noncomputable def meanPart (a b d : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 5, hat (a - i) * hat (b - j) * lin (tabV i j) d

/-- The bridge part, in units of `π / 6000`. -/
noncomputable def bridgePart (a b d : ℝ) : ℝ :=
  ∑ i ∈ range 4, ∑ j ∈ range 4, sgnL i * sgnL j / 4 *
    (br (loc i a) (loc j b) * lin (tabC (lay i) (lay j)) (turn i j d) +
      br (loc i a) (1 - loc j b) * lin (tabR (lay i) (lay j)) (turn i j d))

/-- The kernel in cell coordinates. -/
noncomputable def cellK (a b d : ℝ) : ℝ := Real.pi / 6000 * (meanPart a b d + bridgePart a b d)

/-! ### Elementary facts -/

lemma hat_neg (t : ℝ) : hat (-t) = hat t := by simp [hat]

lemma hat_node {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (n m : ℕ) :
    hat ((n : ℝ) + w - m) = (if m = n then 1 - w else 0) + if m = n + 1 then w else 0 := by
  rcases lt_trichotomy m n with h | rfl | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [ite_eq_right h.ne, ite_eq_right (by omega), hat, abs_of_nonneg (by linarith),
      max_eq_left (by linarith)]
    simp
  · simp [hat, abs_of_nonneg h0, h1]
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · subst h'
      rw [ite_eq_right (by omega), ite_eq_left rfl, hat, abs_of_nonpos (by push_cast; linarith),
        max_eq_right (by push_cast; linarith)]
      push_cast; ring
    · have : (n : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h'
      rw [ite_eq_right h.ne', ite_eq_right (by omega), hat, abs_of_nonpos (by linarith),
        max_eq_left (by linarith)]
      simp

lemma ramp_mem (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma ramp_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ramp t = t := by
  rw [ramp, min_eq_right h1, max_eq_right h0]

lemma ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp, max_eq_left]; exact (min_le_right _ _).trans h

lemma ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

lemma loc_mem (i : ℕ) (a : ℝ) : 0 ≤ loc i a ∧ loc i a ≤ 1 := by
  have := ramp_mem (a - i)
  unfold loc
  split_ifs
  · exact this
  · constructor <;> linarith

lemma br_zero_left {q : ℝ} (h : 0 ≤ q) : br 0 q = 0 := by simp [br, h]

lemma br_one_left {q : ℝ} (h : q ≤ 1) : br 1 q = 0 := by simp [br, h]

lemma br_comm (p q : ℝ) : br p q = br q p := by rw [br, br, min_comm, mul_comm]

lemma br_flip (p q : ℝ) : br p (1 - q) = br q (1 - p) := by
  simp only [br]
  rcases le_total p (1 - q) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

/-- On the node interval `[k, k + 1]` the interpolation is affine. -/
lemma lin_cell (T : ℕ → ℤ) {k : ℕ} (hk : k < 8) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    lin T (k + w) = (1 - w) * T k + w * T (k + 1) := by
  simp only [lin, hat_node h0 h1, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
    mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  ring

lemma exists_cell {n : ℕ} (hn : 0 < n) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ n) :
    ∃ k : ℕ, k < n ∧ ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ d = k + w := by
  rcases h1.lt_or_eq with h | rfl
  · refine ⟨⌊d⌋₊, (Nat.floor_lt h0).2 h, d - ⌊d⌋₊, sub_nonneg.2 (Nat.floor_le h0), ?_, by ring⟩
    linarith [Nat.lt_floor_add_one d]
  · refine ⟨n - 1, by omega, 1, zero_le_one, le_rfl, ?_⟩
    rw [Nat.cast_sub hn]; simp

lemma lin_reflect (T : ℕ → ℤ) (d : ℝ) : lin T (8 - d) = lin (fun k => T (8 - k)) d := by
  unfold lin
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 8 := by simpa [Nat.lt_succ_iff] using hk
  have e : 9 - 1 - k = 8 - k := rfl
  rw [e, Nat.cast_sub hk', ← hat_neg]
  congr 2
  push_cast; ring

lemma lin_const {T : ℕ → ℤ} {c : ℤ} (hT : ∀ k < 9, T k = c) {d : ℝ} (h0 : 0 ≤ d) (h8 : d ≤ 8) :
    lin T d = c := by
  obtain ⟨k, hk, w, hw0, hw1, rfl⟩ := exists_cell (n := 8) (by norm_num) h0 (by exact_mod_cast h8)
  rw [lin_cell T hk hw0 hw1, hT k (by omega), hT (k + 1) (by omega)]
  ring

lemma turn_comm (i j : ℕ) (d : ℝ) : turn i j d = turn j i d := by simp [turn, iff_comm]

lemma cellK_comm (a b d : ℝ) : cellK a b d = cellK b a d := by
  unfold cellK meanPart bridgePart
  congr 2
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [tabV_comm]; ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [tabC_comm, tabR_comm, turn_comm, br_comm, br_flip]; ring

/-! ### The printed cell formula -/

lemma sum_hat (f : ℕ → ℝ) {i : ℕ} (hi : i < 4) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∑ m ∈ range 5, hat ((i : ℝ) + u - m) * f m = (1 - u) * f i + u * f (i + 1) := by
  simp only [hat_node h0 h1, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The folded coordinate of the point `i + u` of cell `i`. -/
noncomputable def foldU (i : ℕ) (u : ℝ) : ℝ := if i ≤ 1 then u else 1 - u

lemma loc_self (i : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : loc i ((i : ℝ) + u) = foldU i u := by
  simp [loc, foldU, ramp_of_mem h0 h1]

lemma loc_of_ne {i m : ℕ} (h : m ≠ i) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    loc m ((i : ℝ) + u) = 0 ∨ loc m ((i : ℝ) + u) = 1 := by
  have : ramp ((i : ℝ) + u - m) = 0 ∨ ramp ((i : ℝ) + u - m) = 1 := by
    rcases lt_or_gt_of_ne h with h | h
    · have : (m : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact Or.inr (ramp_of_one_le (by linarith))
    · have : (i : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact Or.inl (ramp_of_nonpos (by linarith))
  unfold loc
  split_ifs
  · exact this
  · rcases this with h | h <;> simp [h]

lemma br_loc_eq_zero {p q : ℝ} (h : p = 0 ∨ p = 1) (h0 : 0 ≤ q) (h1 : q ≤ 1) : br p q = 0 := by
  rcases h with rfl | rfl
  exacts [br_zero_left h0, br_one_left h1]

/-- **The printed formula**: on the cell `(i, j)` the mean part is bilinear in the sides and the
bridge part has a single term. -/
theorem cellK_cell {i j : ℕ} (hi : i < 4) (hj : j < 4) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (d : ℝ) :
    cellK (i + u) (j + v) d = Real.pi / 6000 *
      ((1 - u) * ((1 - v) * lin (tabV i j) d + v * lin (tabV i (j + 1)) d) +
        u * ((1 - v) * lin (tabV (i + 1) j) d + v * lin (tabV (i + 1) (j + 1)) d) +
        sgnL i * sgnL j / 4 *
          (br (foldU i u) (foldU j v) * lin (tabC (lay i) (lay j)) (turn i j d) +
            br (foldU i u) (1 - foldU j v) * lin (tabR (lay i) (lay j)) (turn i j d))) := by
  unfold cellK
  congr 2
  · have : ∀ m ∈ range 5, ∑ n ∈ range 5, hat ((i : ℝ) + u - m) * hat ((j : ℝ) + v - n) *
        lin (tabV m n) d = hat ((i : ℝ) + u - m) *
          ((1 - v) * lin (tabV m j) d + v * lin (tabV m (j + 1)) d) := by
      intro m _
      rw [← sum_hat (fun n => lin (tabV m n) d) hj hv0 hv1, mul_sum]
      exact sum_congr rfl fun n _ => mul_assoc _ _ _
    rw [meanPart, sum_congr rfl this,
      sum_hat (fun m => (1 - v) * lin (tabV m j) d + v * lin (tabV m (j + 1)) d) hi hu0 hu1]
  · rw [bridgePart, sum_eq_single_of_mem i (mem_range.2 hi),
      sum_eq_single_of_mem j (mem_range.2 hj), loc_self i hu0 hu1, loc_self j hv0 hv1]
    · intro n _ hn
      have h := loc_of_ne hn hv0 hv1
      have hm := loc_mem i ((i : ℝ) + u)
      rw [br_comm, br_loc_eq_zero h hm.1 hm.2, br_flip,
        br_loc_eq_zero h (by linarith) (by linarith)]
      simp
    · intro m _ hm
      refine sum_eq_zero fun n _ => ?_
      have h := loc_of_ne hm hu0 hu1
      have hn := loc_mem n ((j : ℝ) + v)
      rw [br_loc_eq_zero h hn.1 hn.2, br_loc_eq_zero h (by linarith) (by linarith)]
      simp

/-! ### Behaviour at `α = 0` and `α = π / 2` -/

lemma hat_natSub (n m : ℕ) : hat ((n : ℝ) - m) = if m = n then 1 else 0 := by
  have := hat_node le_rfl zero_le_one n m
  simpa using this

lemma bridgePart_eq_zero {n : ℕ} (b d : ℝ) : bridgePart n b d = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h : loc i (n : ℝ) = 0 ∨ loc i (n : ℝ) = 1 := by
    rcases eq_or_ne i n with rfl | h
    · have := loc_self i le_rfl zero_le_one
      rw [add_zero] at this
      rw [this, foldU]
      split_ifs <;> simp
    · simpa using loc_of_ne h le_rfl zero_le_one
  have hn := loc_mem j b
  rw [br_loc_eq_zero h hn.1 hn.2, br_loc_eq_zero h (by linarith) (by linarith)]
  simp

lemma meanPart_node {n : ℕ} (hn : n < 5) (b d : ℝ) :
    meanPart n b d = ∑ j ∈ range 5, hat (b - j) * lin (tabV n j) d := by
  simp only [meanPart, hat_natSub]
  rw [sum_eq_single_of_mem n (mem_range.2 hn)]
  · simp
  · intro m _ hm
    simp [hm]

/-- At `α = 0` the kernel does not depend on the angle. -/
theorem cellK_zero_left (b : ℝ) {d d' : ℝ} (h0 : 0 ≤ d) (h8 : d ≤ 8) (h0' : 0 ≤ d')
    (h8' : d' ≤ 8) : cellK 0 b d = cellK 0 b d' := by
  have e := fun d => bridgePart_eq_zero (n := 0) b d
  have m := fun d => meanPart_node (n := 0) (by norm_num) b d
  simp only [Nat.cast_zero] at e m
  have hT : ∀ j < 5, ∀ k < 9, tabV 0 j k = tabV 0 j 0 := by decide +kernel
  simp only [cellK, e, m]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [lin_const (hT j (mem_range.1 hj)) h0 h8, lin_const (hT j (mem_range.1 hj)) h0' h8']

/-- At `α = π / 2` the kernel is invariant under `Δ ↦ π - Δ`. -/
theorem cellK_four_left (b d : ℝ) : cellK 4 b (8 - d) = cellK 4 b d := by
  have e := fun d => bridgePart_eq_zero (n := 4) b d
  have m := fun d => meanPart_node (n := 4) (by norm_num) b d
  simp only [Nat.cast_ofNat] at e m
  have hT : ∀ j < 5, ∀ k < 9, tabV 4 j (8 - k) = tabV 4 j k := by decide +kernel
  simp only [cellK, e, m]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [lin_reflect]
  congr 1
  exact sum_congr rfl fun k hk => by simp only [hT j (mem_range.1 hj) k (mem_range.1 hk)]

/-! ### Continuity in cell coordinates -/

lemma continuous_hat : Continuous hat := by unfold hat; fun_prop

lemma continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

lemma continuous_lin (T : ℕ → ℤ) : Continuous (lin T) := by
  have := continuous_hat
  unfold lin; fun_prop

lemma continuous_loc (i : ℕ) : Continuous (loc i) := by
  have := continuous_ramp
  unfold loc
  split_ifs <;> fun_prop

lemma continuous_turn (i j : ℕ) : Continuous (turn i j) := by
  unfold turn
  split_ifs <;> fun_prop

/-- The kernel is continuous in cell coordinates, in particular across every cell wall. -/
theorem continuous_cellK : Continuous fun p : ℝ × ℝ × ℝ => cellK p.1 p.2.1 p.2.2 := by
  have h1 := continuous_hat
  have h2 := continuous_lin
  have h3 := continuous_loc
  have h4 := continuous_turn
  unfold cellK meanPart bridgePart br
  fun_prop

/-! ### The kernel on unit vectors -/

/-- The sign convention used to orient representatives of lines. -/
noncomputable def sg (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- The component of `y` orthogonal to `x`, for the representative of the line of `y` on the
side of `x`. -/
noncomputable def proj (x y : E3) : E3 := sg (inner ℝ x y) • (y - (inner ℝ x y : ℝ) • x)

/-- The angle at `x` of the spherical triangle with vertices `x, ±y, ±z`, with the
representatives chosen on the side of `x`. -/
noncomputable def dihedral (x y z : E3) : ℝ := InnerProductGeometry.angle (proj x y) (proj x z)

/-- A side in units of `h = π / 8`. -/
noncomputable def side (x y : E3) : ℝ := lineAngle x y / (Real.pi / 8)

/-- **The three-point kernel** `K_x(y, z)`. -/
noncomputable def kernel (x y z : E3) : ℝ :=
  cellK (side x y) (side x z) (dihedral x y z / (Real.pi / 8))

lemma side_nonneg (x y : E3) : 0 ≤ side x y := div_nonneg (lineAngle_nonneg _ _) (by positivity)

lemma side_le (x y : E3) : side x y ≤ 4 := by
  rw [side, div_le_iff₀ (by positivity)]
  linarith [lineAngle_le x y]

lemma dihedral_mem (x y z : E3) :
    0 ≤ dihedral x y z / (Real.pi / 8) ∧ dihedral x y z / (Real.pi / 8) ≤ 8 := by
  constructor
  · exact div_nonneg (InnerProductGeometry.angle_nonneg _ _) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    have : dihedral x y z ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    linarith

lemma dihedral_comm (x y z : E3) : dihedral x y z = dihedral x z y :=
  InnerProductGeometry.angle_comm _ _

theorem kernel_comm (x y z : E3) : kernel x y z = kernel x z y := by
  rw [kernel, kernel, cellK_comm, dihedral_comm]

lemma sg_neg {t : ℝ} (h : t ≠ 0) : sg (-t) = -sg t := by
  unfold sg
  rcases h.lt_or_gt with h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; simp
  · rw [ite_eq_right (by linarith), ite_eq_left h.le]

lemma proj_neg_right {x y : E3} (h : (inner ℝ x y : ℝ) ≠ 0) : proj x (-y) = proj x y := by
  simp only [proj, inner_neg_right, sg_neg h]
  module

lemma proj_neg_right_of_eq {x y : E3} (h : (inner ℝ x y : ℝ) = 0) :
    proj x (-y) = -proj x y := by
  simp [proj, inner_neg_right, h]

lemma side_eq_four {x y : E3} (h : (inner ℝ x y : ℝ) = 0) : side x y = 4 := by
  rw [side, lineAngle, h, abs_zero, Real.arccos_zero]
  field_simp
  norm_num

/-- `K_x(-y, z) = K_x(y, z)`. -/
theorem kernel_neg_mid (x y z : E3) : kernel x (-y) z = kernel x y z := by
  have hs : side x (-y) = side x y := by simp [side]
  by_cases h : (inner ℝ x y : ℝ) = 0
  · have hd : dihedral x (-y) z / (Real.pi / 8) = 8 - dihedral x y z / (Real.pi / 8) := by
      rw [dihedral, proj_neg_right_of_eq h, InnerProductGeometry.angle_neg_left, dihedral]
      field_simp
    rw [kernel, hs, hd, side_eq_four h, cellK_four_left, kernel, side_eq_four h]
  · rw [kernel, hs, dihedral, proj_neg_right h, kernel, dihedral]

/-- `K_x(y, -z) = K_x(y, z)`. -/
theorem kernel_neg_right (x y z : E3) : kernel x y (-z) = kernel x y z := by
  rw [kernel_comm, kernel_neg_mid, kernel_comm]

lemma proj_neg_left {x y : E3} (h : (inner ℝ x y : ℝ) ≠ 0) : proj (-x) y = -proj x y := by
  simp only [proj, inner_neg_left, sg_neg h]
  module

/-- `K_{-x}(y, z) = K_x(y, z)`. -/
theorem kernel_neg_left (x y z : E3) : kernel (-x) y z = kernel x y z := by
  have h1 : kernel (-x) y z = kernel (-x) (-y) (-z) := by
    rw [kernel_neg_mid, kernel_neg_right]
  have hp (w : E3) : proj (-x) (-w) = -proj x w := by
    simp only [proj, inner_neg_left, inner_neg_right, neg_neg]
    module
  have hs (w : E3) : side (-x) (-w) = side x w := by simp [side]
  rw [h1, kernel, hs, hs, dihedral, hp, hp, InnerProductGeometry.angle_neg_neg, kernel, dihedral]

/-- **Well-definedness on lines**: the kernel only depends on the three lines. -/
theorem kernel_lines (x y z : E3) {s t r : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hr : r = 1 ∨ r = -1) : kernel (s • x) (t • y) (r • z) = kernel x y z := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp [kernel_neg_left, kernel_neg_mid, kernel_neg_right]

/-! ### Measurability and boundedness -/

lemma measurable_sg : Measurable sg :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma measurable_proj : Measurable fun p : E3 × E3 => proj p.1 p.2 := by
  have h : Measurable fun p : E3 × E3 => (inner ℝ p.1 p.2 : ℝ) :=
    (continuous_fst.inner continuous_snd).measurable
  exact (measurable_sg.comp h).smul (measurable_snd.sub (h.smul measurable_fst))

lemma measurable_side : Measurable fun p : E3 × E3 => side p.1 p.2 :=
  (continuous_lineAngle.div_const _).measurable

lemma measurable_angle : Measurable fun q : E3 × E3 => InnerProductGeometry.angle q.1 q.2 :=
  Real.continuous_arccos.measurable.comp
    ((continuous_fst.inner continuous_snd).measurable.div
      (measurable_fst.norm.mul measurable_snd.norm))

lemma measurable_dihedral :
    Measurable fun p : E3 × E3 × E3 => dihedral p.1 p.2.1 p.2.2 / (Real.pi / 8) := by
  have h12 : Measurable fun p : E3 × E3 × E3 => proj p.1 p.2.1 :=
    Measurable.comp (g := fun q : E3 × E3 => proj q.1 q.2)
      (f := fun p : E3 × E3 × E3 => (p.1, p.2.1)) measurable_proj (by fun_prop)
  have h13 : Measurable fun p : E3 × E3 × E3 => proj p.1 p.2.2 :=
    Measurable.comp (g := fun q : E3 × E3 => proj q.1 q.2)
      (f := fun p : E3 × E3 × E3 => (p.1, p.2.2)) measurable_proj (by fun_prop)
  exact (measurable_angle.comp (h12.prodMk h13)).div_const _

lemma measurable_kernel : Measurable fun p : E3 × E3 × E3 => kernel p.1 p.2.1 p.2.2 := by
  have h12 : Measurable fun p : E3 × E3 × E3 => side p.1 p.2.1 :=
    Measurable.comp (g := fun q : E3 × E3 => side q.1 q.2)
      (f := fun p : E3 × E3 × E3 => (p.1, p.2.1)) measurable_side (by fun_prop)
  have h13 : Measurable fun p : E3 × E3 × E3 => side p.1 p.2.2 :=
    Measurable.comp (g := fun q : E3 × E3 => side q.1 q.2)
      (f := fun p : E3 × E3 × E3 => (p.1, p.2.2)) measurable_side (by fun_prop)
  have h := continuous_cellK.measurable.comp (h12.prodMk (h13.prodMk measurable_dihedral))
  simpa only [Function.comp_def, kernel] using h

lemma kernel_bounded : ∃ C, ∀ x y z : E3, |kernel x y z| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 4)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 4)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 8)))).exists_bound_of_continuousOn
        continuous_cellK.continuousOn
  exact ⟨C, fun x y z => hC (side x y, side x z, dihedral x y z / (Real.pi / 8))
    ⟨⟨side_nonneg _ _, side_le _ _⟩, ⟨side_nonneg _ _, side_le _ _⟩, dihedral_mem _ _ _⟩⟩

/-- The kernel restricted to the unit sphere is bounded and jointly measurable. -/
theorem nice_kernel : Nice fun x y z : S2 => kernel x y z := by
  obtain ⟨C, hC⟩ := kernel_bounded
  refine ⟨measurable_kernel.comp (f := fun p : S2 × S2 × S2 =>
    ((p.1 : E3), (p.2.1 : E3), (p.2.2 : E3))) ?_, C, fun x y z => hC _ _ _⟩
  exact (measurable_subtype_coe.comp measurable_fst).prodMk
    ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))

end FejesToth
