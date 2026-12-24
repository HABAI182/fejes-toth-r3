module

public import FejesToth.NoGoDim4.CertData

/-!
# The integer mode check

All Legendre polynomials are evaluated with 60-bit fixed-point integers by Bonnet's recurrence with
one floor division per step.  `loop` checks, for each mode, that the `2 × 2` form
`Y₀ + (-1) ^ m Y_π - ∑ w P_m(c)` is positive with a margin.
-/

@[expose] public section

namespace FejesToth.NoGo

/-- The fixed-point unit. -/
abbrev S60 : ℤ := 1152921504606846976

/-- Loop state for one term: height, two consecutive values, weights. -/
structure St where
  C : ℤ
  a : ℤ
  b : ℤ
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
deriving DecidableEq

/-- One recurrence step: from the values at `m`, `m + 1` to the value at `m + 2`. -/
def stepZ (m C a b : ℤ) : ℤ := ((2 * m + 3) * C * b - (m + 1) * S60 * a) / ((m + 2) * S60)

/-- Weighted sums of the current values, with a range check. -/
def sums : List St → ℤ → ℤ → ℤ → (ℤ → ℤ → ℤ → Bool) → Bool
  | [], x, y, z, k => k x y z
  | s :: L, x, y, z, k => decide (-(2 * S60) ≤ s.a) && decide (s.a ≤ 2 * S60) &&
      forceI (x + s.w0 * s.a) fun x => forceI (y + s.w1 * s.a) fun y =>
        forceI (z + s.w2 * s.a) fun z => sums L x y z k

/-- Advance all terms by one mode. -/
def adv (m : ℤ) : List St → (List St → Bool) → Bool
  | [], k => k []
  | s :: L, k => forceI (stepZ m s.C s.a s.b) fun c =>
      adv m L fun L' => k (⟨s.C, s.b, c, s.w0, s.w1, s.w2⟩ :: L')

/-- Positivity of the form with margin `1 / 10` in every entry. -/
def good (sg x y z : ℤ) : Bool :=
  forceI (10 * (S60 * (12622 + sg * 223) - x) - S60) fun a =>
    forceI (10 * (S60 * (12596 + sg * 140) - z) - S60) fun c =>
      forceI (10 * (S60 * (7194 + sg * 534) - y)) fun b =>
        decide (0 ≤ a) && decide (0 ≤ c) && decide ((b + S60) * (b + S60) ≤ 4 * a * c) &&
          decide ((b - S60) * (b - S60) ≤ 4 * a * c)

/-- Check `n` consecutive modes starting from `m`, then compare the state with the target. -/
def loop : ℕ → ℤ → ℤ → List St → List St → Bool
  | 0, _, _, L, L' => decide (L = L')
  | n + 1, m, sg, L, L' => sums L 0 0 0 (good sg) &&
      adv m L fun L => forceI (m + 1) fun m => forceI (-sg) fun sg => loop n m sg L L'

/-- Initial state. -/
def Item.st (t : Item) : St := ⟨t.C, S60, t.C, t.w0, t.w1, t.w2⟩

end FejesToth.NoGo
