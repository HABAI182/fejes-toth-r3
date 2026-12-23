module

public import FejesToth.Kernel
public import Mathlib.Tactic.IntervalCases

/-!
# The exact boundary identities

`tauC` is the antisymmetric function `τ / π` in cell units, the odd piecewise linear function about
`a = 2` with `tauC 1 = -2 / 125` and `tauC 3 = 2 / 125`.  All identities are for `cellK / π`, with
one cell equal to `π / 8`.

* `I1`: aligned coplanar triples (`Δ = 0`);
* `I2`: opposite coplanar triples (`Δ = π`);
* `I3`: apex of an orthogonal triple (`α = β = π / 2`);
* `I4`: degenerate side (`α = 0`);
* `I5`: base point of an orthogonal triple (`α = Δ = π / 2`).

The symmetry `cellK_comm` and the reflection `cellK_four_left` complete the list.
-/

@[expose] public section

open Finset

namespace FejesToth

/-- The function `τ / π` in cell units. -/
noncomputable def tauC (x : ℝ) : ℝ :=
  if x ≤ 1 then -(2 / 125) * x else if x ≤ 3 then 2 / 125 * (x - 2) else 2 / 125 * (4 - x)

/-- Distance of lines at angular distance `s ∈ [0, 8]`, in cell units. -/
noncomputable def foldLine (s : ℝ) : ℝ := min s (8 - s)

lemma tauC_of_le_one {x : ℝ} (h : x ≤ 1) : tauC x = -(2 / 125) * x := by simp [tauC, h]

lemma tauC_mid {x : ℝ} (h1 : 1 ≤ x) (h3 : x ≤ 3) : tauC x = 2 / 125 * (x - 2) := by
  unfold tauC
  split_ifs with h
  · obtain rfl : x = 1 := le_antisymm h h1
    norm_num
  · rfl

lemma tauC_of_three_le {x : ℝ} (h : 3 ≤ x) : tauC x = 2 / 125 * (4 - x) := by
  unfold tauC
  split_ifs with h1 h3
  · linarith
  · obtain rfl : x = 3 := le_antisymm h3 h
    norm_num
  · rfl

/-- The antisymmetry `τ (π / 2 - t) = -τ t`. -/
lemma tauC_antisymm (x : ℝ) : tauC (4 - x) = -tauC x := by
  rcases le_total x 1 with h1 | h1
  · rw [tauC_of_le_one h1, tauC_of_three_le (by linarith)]; ring
  · rcases le_total x 3 with h3 | h3
    · rw [tauC_mid h1 h3, tauC_mid (by linarith) (by linarith)]; ring
    · rw [tauC_of_three_le h3, tauC_of_le_one (by linarith)]; ring

lemma lin_nat (T : ℕ → ℤ) {k : ℕ} (hk : k < 9) : lin T k = T k := by
  simp only [lin, hat_natSub, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, hk, ite_true]

lemma lin_zero (T : ℕ → ℤ) : lin T 0 = T 0 := by simpa using lin_nat T (k := 0) (by norm_num)

lemma lin_eight (T : ℕ → ℤ) : lin T 8 = T 8 := by simpa using lin_nat T (k := 8) (by norm_num)

lemma lin_four (T : ℕ → ℤ) : lin T 4 = T 4 := by simpa using lin_nat T (k := 4) (by norm_num)

/-- **I4**: a degenerate side. -/
theorem identity_I4 {b d : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (hd0 : 0 ≤ d) (hd8 : d ≤ 8) :
    cellK 0 b d = Real.pi * (1 / 3 - b / 8 + tauC b / 2) := by
  rw [cellK_zero_left b hd0 hd8 le_rfl (by norm_num)]
  obtain ⟨j, hj, v, hv0, hv1, rfl⟩ := exists_cell (n := 4) (by norm_num) hb0 (by exact_mod_cast hb4)
  have h := cellK_cell (i := 0) (by norm_num) hj le_rfl zero_le_one hv0 hv1 0
  rw [Nat.cast_zero, add_zero] at h
  have hb : foldU 0 0 = 0 := by simp [foldU]
  have hf : 0 ≤ foldU j v ∧ foldU j v ≤ 1 := by
    unfold foldU; split_ifs <;> constructor <;> linarith
  rw [h, hb, br_zero_left hf.1, br_zero_left (by linarith)]
  interval_cases j
  · rw [tauC_of_le_one (by push_cast; linarith)]
    simp [lin_zero, tabV, vRow]; ring
  · rw [tauC_mid (by push_cast; linarith) (by push_cast; linarith)]
    simp [lin_zero, tabV, vRow]; ring
  · rw [tauC_mid (by push_cast; linarith) (by push_cast; linarith)]
    simp [lin_zero, tabV, vRow]; ring
  · rw [tauC_of_three_le (by push_cast; linarith)]
    simp [lin_zero, tabV, vRow]; ring

/-- **I5**: base point of an orthogonal triple. -/
theorem identity_I5 {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    cellK 4 b 4 = Real.pi * (-(1 / 6) + tauC b) := by
  obtain ⟨j, hj, v, hv0, hv1, rfl⟩ := exists_cell (n := 4) (by norm_num) hb0 (by exact_mod_cast hb4)
  have h := cellK_cell (i := 3) (by norm_num) hj zero_le_one le_rfl hv0 hv1 4
  rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at h
  have hb : foldU 3 1 = 0 := by simp [foldU]
  have hf : 0 ≤ foldU j v ∧ foldU j v ≤ 1 := by
    unfold foldU; split_ifs <;> constructor <;> linarith
  rw [h, hb, br_zero_left hf.1, br_zero_left (by linarith)]
  interval_cases j
  · rw [tauC_of_le_one (by push_cast; linarith)]
    simp [lin_four, tabV, vRow]; ring
  · rw [tauC_mid (by push_cast; linarith) (by push_cast; linarith)]
    simp [lin_four, tabV, vRow]; ring
  · rw [tauC_mid (by push_cast; linarith) (by push_cast; linarith)]
    simp [lin_four, tabV, vRow]; ring
  · rw [tauC_of_three_le (by push_cast; linarith)]
    simp [lin_four, tabV, vRow]; ring

/-- **I3**: apex of an orthogonal triple. -/
theorem identity_I3 {d : ℝ} (hd0 : 0 ≤ d) (hd8 : d ≤ 8) :
    cellK 4 4 d = Real.pi * (1 / 3 - foldLine d / 8 - 2 * tauC (foldLine d)) := by
  have key : ∀ d : ℝ, 0 ≤ d → d ≤ 4 →
      cellK 4 4 d = Real.pi * (1 / 3 - d / 8 - 2 * tauC d) := by
    intro d hd0 hd4
    obtain ⟨k, hk, w, hw0, hw1, rfl⟩ :=
      exists_cell (n := 4) (by norm_num) hd0 (by exact_mod_cast hd4)
    have h := cellK_cell (i := 3) (j := 3) (by norm_num) (by norm_num) zero_le_one le_rfl
      zero_le_one le_rfl (k + w)
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at h
    have hb : foldU 3 1 = 0 := by simp [foldU]
    rw [h, hb, br_zero_left le_rfl, br_zero_left (by norm_num),
      lin_cell (tabV (3 + 1) (3 + 1)) (by omega) hw0 hw1]
    interval_cases k
    · rw [tauC_of_le_one (by push_cast; linarith)]
      simp [tabV, vRow]; ring
    · rw [tauC_mid (by push_cast; linarith) (by push_cast; linarith)]
      simp [tabV, vRow]; ring
    · rw [tauC_mid (by push_cast; linarith) (by push_cast; linarith)]
      simp [tabV, vRow]; ring
    · rw [tauC_of_three_le (by push_cast; linarith)]
      simp [tabV, vRow]; ring
  rcases le_total d 4 with h | h
  · rw [key d hd0 h, foldLine, min_eq_left (by linarith)]
  · rw [← cellK_four_left, key (8 - d) (by linarith) (by linarith), foldLine,
      min_eq_right (by linarith)]

/-- Evaluation of `tauC` at a point of a known unit cell. -/
lemma tauC_cell {i : ℕ} (hi : i < 4) {u x : ℝ} (hx : x = i + u) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    tauC x = if i = 0 then -(2 / 125) * x else if i = 3 then 2 / 125 * (4 - x)
      else 2 / 125 * (x - 2) := by
  subst hx
  interval_cases i
  · simpa using tauC_of_le_one h1
  · simpa using tauC_mid (x := 1 + u) (by linarith) (by linarith)
  · simpa using tauC_mid (x := 2 + u) (by linarith) (by linarith)
  · simpa using tauC_of_three_le (x := 3 + u) (by linarith)

/-- The table lookups needed to evaluate a cell. -/
macro "cell_simp" : tactic =>
  `(tactic| simp [lin_zero, lin_eight, tabV, vRow, tabC, cRow, tabR, rRow, lay, sgnL, turn, foldU,
      br, *])

private lemma I1_ge {i j : ℕ} (hi : i < 4) (hj : j < 4) (hji : j ≤ i) {u v : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h : v ≤ u) :
    cellK (i + u) (j + v) 0 = Real.pi * (1 / 3 - ((i + u) - (j + v)) / 8 -
      (tauC (i + u) + tauC (j + v)) / 2 + tauC ((i + u) - (j + v))) := by
  have m1 : min u v = v := min_eq_right h
  have m2 : min (1 - u) (1 - v) = 1 - u := min_eq_left (by linarith)
  rw [cellK_cell hi hj hu0 hu1 hv0 hv1, tauC_cell hi rfl hu0 hu1, tauC_cell hj rfl hv0 hv1,
    tauC_cell (i := i - j) (u := u - v) (by omega) (by rw [Nat.cast_sub hji]; ring)
      (by linarith) (by linarith)]
  interval_cases i <;> interval_cases j <;> (cell_simp; ring)

private lemma I1_lt {i j : ℕ} (hi : i < 4) (hj : j < 4) (hji : j + 1 ≤ i) {u v : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h : u ≤ v) :
    cellK (i + u) (j + v) 0 = Real.pi * (1 / 3 - ((i + u) - (j + v)) / 8 -
      (tauC (i + u) + tauC (j + v)) / 2 + tauC ((i + u) - (j + v))) := by
  have m1 : min u v = u := min_eq_left h
  have m2 : min (1 - u) (1 - v) = 1 - v := min_eq_right (by linarith)
  rw [cellK_cell hi hj hu0 hu1 hv0 hv1, tauC_cell hi rfl hu0 hu1, tauC_cell hj rfl hv0 hv1,
    tauC_cell (i := i - (j + 1)) (u := 1 + u - v) (by omega)
      (by rw [Nat.cast_sub hji]; push_cast; ring) (by linarith) (by linarith)]
  interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (cell_simp; ring)

/-- **I1**: aligned coplanar triples. -/
theorem identity_I1 {a b : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4) (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    cellK a b 0 = Real.pi * (1 / 3 - |a - b| / 8 - (tauC a + tauC b) / 2 + tauC |a - b|) := by
  wlog hab : b ≤ a generalizing a b
  · rw [cellK_comm, this hb0 hb4 ha0 ha4 (le_of_not_ge hab), abs_sub_comm, add_comm (tauC b)]
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  obtain ⟨i, hi, u, hu0, hu1, rfl⟩ := exists_cell (n := 4) (by norm_num) ha0 (by exact_mod_cast ha4)
  obtain ⟨j, hj, v, hv0, hv1, rfl⟩ := exists_cell (n := 4) (by norm_num) hb0 (by exact_mod_cast hb4)
  rcases lt_trichotomy i j with h | rfl | h
  · -- both points are the common wall of two adjacent cells
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have e : (i : ℝ) + u = j + v := by linarith
    rw [e]
    exact I1_ge hj hj le_rfl hv0 hv1 hv0 hv1 le_rfl
  · exact I1_ge hi hj le_rfl hu0 hu1 hv0 hv1 (by linarith)
  · rcases le_total v u with h' | h'
    · exact I1_ge hi hj h.le hu0 hu1 hv0 hv1 h'
    · exact I1_lt hi hj h hu0 hu1 hv0 hv1 h'

/-- **I2**: opposite coplanar triples. -/
theorem identity_I2 {a b : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4) (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    cellK a b 8 = Real.pi * (1 / 3 - foldLine (a + b) / 8 - (tauC a + tauC b) / 2 +
      tauC (foldLine (a + b))) := by
  obtain ⟨i, hi, u, hu0, hu1, rfl⟩ := exists_cell (n := 4) (by norm_num) ha0 (by exact_mod_cast ha4)
  obtain ⟨j, hj, v, hv0, hv1, rfl⟩ := exists_cell (n := 4) (by norm_num) hb0 (by exact_mod_cast hb4)
  have hf1 : (i : ℝ) + u + (j + v) ≤ 4 →
      foldLine (i + u + (j + v)) = ((i + j : ℕ) : ℝ) + (u + v) := fun h => by
    rw [foldLine, min_eq_left (by linarith)]; push_cast; ring
  have hf2 : 4 ≤ (i : ℝ) + u + (j + v) →
      foldLine (i + u + (j + v)) = 8 - ((i + j : ℕ) : ℝ) - (u + v) := fun h => by
    rw [foldLine, min_eq_right (by linarith)]; push_cast; ring
  rw [cellK_cell hi hj hu0 hu1 hv0 hv1, tauC_cell hi rfl hu0 hu1, tauC_cell hj rfl hv0 hv1]
  rcases le_total (u + v) 1 with h | h
  · have m1 : min u (1 - v) = u := min_eq_left (by linarith)
    have m2 : min (1 - u) v = v := min_eq_right (by linarith)
    by_cases hij : i + j ≤ 3
    · have hij' : (i : ℝ) + j ≤ 3 := by exact_mod_cast hij
      rw [hf1 (by linarith), tauC_cell (i := i + j) (by omega) rfl (by linarith) h]
      clear hf1 hf2
      interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (cell_simp; ring)
    · have hij' : (4 : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast (by omega : 4 ≤ i + j)
      rw [hf2 (by linarith), tauC_cell (i := 7 - (i + j)) (u := 1 - (u + v)) (by omega)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring) (by linarith) (by linarith)]
      clear hf1 hf2
      interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (cell_simp; ring)
  · have m1 : min u (1 - v) = 1 - v := min_eq_right (by linarith)
    have m2 : min (1 - u) v = 1 - u := min_eq_left (by linarith)
    by_cases hij : i + j ≤ 2
    · have hij' : (i : ℝ) + j ≤ 2 := by exact_mod_cast hij
      rw [hf1 (by linarith), tauC_cell (i := i + j + 1) (u := u + v - 1) (by omega)
        (by push_cast; ring) (by linarith) (by linarith)]
      clear hf1 hf2
      interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (cell_simp; ring)
    · have hij' : (3 : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast (by omega : 3 ≤ i + j)
      rw [hf2 (by linarith), tauC_cell (i := 6 - (i + j)) (u := 2 - (u + v)) (by omega)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring) (by linarith) (by linarith)]
      clear hf1 hf2
      interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (cell_simp; ring)

end FejesToth
