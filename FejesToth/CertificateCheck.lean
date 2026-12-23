module

public import FejesToth.Kernel
public import FejesToth.Certificate
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel-checked verification of the sum-of-squares certificates
-/

@[expose] public section

open Finset

namespace FejesToth

/-- The certificate identity for the entry `(i, j)` of `V`, at every angle index. -/
def EntryV (i j : ℕ) : Prop := ∀ z : ZMod 16, denV * tabV i j (cyc z) =
    ∑ r : Fin 23, wtV.getD r 0 * ∑ s : ZMod 16, vecAt vecV r i (s + z) * vecAt vecV r j s

instance (i j : ℕ) : Decidable (EntryV i j) := by unfold EntryV; infer_instance

private theorem checkV0 : ∀ j < 5, EntryV 0 j := by decide +kernel

private theorem checkV1 : ∀ j < 5, EntryV 1 j := by decide +kernel

private theorem checkV2 : ∀ j < 5, EntryV 2 j := by decide +kernel

private theorem checkV3 : ∀ j < 5, EntryV 3 j := by decide +kernel

private theorem checkV4 : ∀ j < 5, EntryV 4 j := by decide +kernel

theorem checkV : ∀ i < 5, ∀ j < 5, EntryV i j := by
  intro i hi
  interval_cases i
  exacts [checkV0, checkV1, checkV2, checkV3, checkV4]

theorem checkP : ∀ i < 2, ∀ j < 2, ∀ z : ZMod 16,
    denP * (tabC i j (cyc z) + tabR i j (cyc z)) =
      ∑ r : Fin 27, wtP.getD r 0 * ∑ s : ZMod 16, vecAt vecP r i (s + z) * vecAt vecP r j s := by
  decide +kernel

theorem checkM : ∀ i < 2, ∀ j < 2, ∀ z : ZMod 16,
    denM * (tabC i j (cyc z) - tabR i j (cyc z)) =
      ∑ r : Fin 27, wtM.getD r 0 * ∑ s : ZMod 16, vecAt vecM r i (s + z) * vecAt vecM r j s := by
  decide +kernel

theorem wtV_nonneg : ∀ r : Fin 23, 0 ≤ wtV.getD r 0 := by decide +kernel

theorem wtP_nonneg : ∀ r : Fin 27, 0 ≤ wtP.getD r 0 := by decide +kernel

theorem wtM_nonneg : ∀ r : Fin 27, 0 ≤ wtM.getD r 0 := by decide +kernel

end FejesToth
