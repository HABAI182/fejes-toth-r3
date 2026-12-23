module

public import FejesToth.PSD
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The angular Fourier blocks

For every frequency `m`, the `m`-th cosine blocks of `V`, `C + R` and `C - R` are positive
semidefinite.  The frequencies `m = 0, …, 8` are the 27 blocks of the original certificate.
-/

@[expose] public section

open Finset

namespace FejesToth

/-- The `m`-th angular Fourier block of a table with rows indexed by `Fin n`. -/
noncomputable def fourierBlock (n : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k : ZMod 16, (T i j (cyc k) : ℝ) * Real.cos (m * k.val * Real.pi / 8)

private lemma phase_sub (m : ℕ) (a b : ZMod 16) :
    Real.cos (m * (a - b).val * Real.pi / 8) =
      Real.cos (m * a.val * Real.pi / 8) * Real.cos (m * b.val * Real.pi / 8) +
        Real.sin (m * a.val * Real.pi / 8) * Real.sin (m * b.val * Real.pi / 8) := by
  have h : (((a - b).val : ℤ) : ZMod 16) = ((a.val : ℤ) - (b.val : ℤ) : ℤ) := by simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 16).1 h
  have hk' : ((a - b).val : ℝ) = a.val - b.val - 16 * k := by
    have : ((a - b).val : ℤ) = a.val - b.val - 16 * k := by push_cast at hk; linarith
    exact_mod_cast this
  have e : (m * (a - b).val * Real.pi / 8 : ℝ) = m * a.val * Real.pi / 8 -
      m * b.val * Real.pi / 8 - ((m * k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hk']; push_cast; ring
  rw [e, Real.cos_sub_int_mul_two_pi, Real.cos_sub]

private lemma sum_fintype {X : Type*} [Fintype X] {k : X → X → ℝ} (h : IsPSDKernel k) :
    0 ≤ ∑ y, ∑ z, k y z := by
  have e := (Fintype.equivFin X).symm
  refine (h.2 _ e fun _ => 1).trans_eq ?_
  simp only [one_mul]
  rw [← e.sum_comp]
  exact sum_congr rfl fun i _ => e.sum_comp fun j => k (e i) j

private lemma block_nonneg {n : ℕ} {T : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ w : ZMod 16 → Fin n → ℝ, IsPSDKernel fun y z : ZMod 16 =>
      ∑ i : Fin n, ∑ j : Fin n, w y i * w z j * (T i j (cyc (y - z)) : ℝ))
    (m : ℕ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * fourierBlock n T m i j := by
  have e : ∑ y : ZMod 16, ∑ z : ZMod 16, ∑ i : Fin n, ∑ j : Fin n,
      v i * v j * (Real.cos (m * (y - z).val * Real.pi / 8) * (T i j (cyc (y - z)) : ℝ)) =
      16 * ∑ i, ∑ j, v i * v j * fourierBlock n T m i j := by
    have inner (z : ZMod 16) : ∑ y : ZMod 16, ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (Real.cos (m * (y - z).val * Real.pi / 8) * (T i j (cyc (y - z)) : ℝ)) =
        ∑ i, ∑ j, v i * v j * fourierBlock n T m i j := by
      refine (Equiv.sum_comp (Equiv.subRight z) fun y : ZMod 16 => ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (Real.cos (m * y.val * Real.pi / 8) * (T i j (cyc y) : ℝ))).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [fourierBlock, Matrix.of_apply, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_comm, sum_congr rfl fun z _ => inner z, sum_const, card_univ, ZMod.card]
    simp
  have hc := sum_fintype (h fun y i => v i * Real.cos (m * y.val * Real.pi / 8))
  have hs := sum_fintype (h fun y i => v i * Real.sin (m * y.val * Real.pi / 8))
  have hsum : 0 ≤ ∑ y : ZMod 16, ∑ z : ZMod 16, ∑ i : Fin n, ∑ j : Fin n,
      v i * v j * (Real.cos (m * (y - z).val * Real.pi / 8) * (T i j (cyc (y - z)) : ℝ)) := by
    refine (add_nonneg hc hs).trans_eq ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [phase_sub]; ring
  rw [e] at hsum
  linarith

private lemma block_posSemidef {n : ℕ} {T : ℕ → ℕ → ℕ → ℤ} (hT : ∀ i j, T i j = T j i)
    (h : ∀ w : ZMod 16 → Fin n → ℝ, IsPSDKernel fun y z : ZMod 16 =>
      ∑ i : Fin n, ∑ j : Fin n, w y i * w z j * (T i j (cyc (y - z)) : ℝ)) (m : ℕ) :
    (fourierBlock n T m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [fourierBlock, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hT]
  · refine (block_nonneg h m v).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- All Fourier blocks of `V` are positive semidefinite. -/
theorem fourierBlock_V (m : ℕ) : (fourierBlock 5 tabV m).PosSemidef :=
  block_posSemidef tabV_comm (fun w => circ_V w fun y _ => y) m

/-- All Fourier blocks of `C + R` are positive semidefinite. -/
theorem fourierBlock_P (m : ℕ) :
    (fourierBlock 2 (fun i j k => tabC i j k + tabR i j k) m).PosSemidef := by
  have hT : ∀ i j, (fun k => tabC i j k + tabR i j k) = fun k => tabC j i k + tabR j i k := by
    intro i j
    rw [tabC_comm, tabR_comm]
  exact block_posSemidef (n := 2) (T := fun i j k => tabC i j k + tabR i j k) hT
    (fun w => circ_P w fun y _ => y) m

/-- All Fourier blocks of `C - R` are positive semidefinite. -/
theorem fourierBlock_M (m : ℕ) :
    (fourierBlock 2 (fun i j k => tabC i j k - tabR i j k) m).PosSemidef := by
  have hT : ∀ i j, (fun k => tabC i j k - tabR i j k) = fun k => tabC j i k - tabR j i k := by
    intro i j
    rw [tabC_comm, tabR_comm]
  exact block_posSemidef (n := 2) (T := fun i j k => tabC i j k - tabR i j k) hT
    (fun w => circ_M w fun y _ => y) m

/-- The 27 blocks of the original certificate. -/
theorem all_blocks_posSemidef : ∀ m ≤ 8, (fourierBlock 5 tabV m).PosSemidef ∧
    (fourierBlock 2 (fun i j k => tabC i j k + tabR i j k) m).PosSemidef ∧
    (fourierBlock 2 (fun i j k => tabC i j k - tabR i j k) m).PosSemidef :=
  fun m _ => ⟨fourierBlock_V m, fourierBlock_P m, fourierBlock_M m⟩

end FejesToth
