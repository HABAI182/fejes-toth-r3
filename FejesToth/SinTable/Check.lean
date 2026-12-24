module

public import FejesToth.CertChecker
public import FejesToth.DyadicInterval

/-!
# The check of one entry of the packed sine table

`checkSn k` compares an entry with a 64-bit Taylor enclosure of the sine.
-/

@[expose] public section

namespace FejesToth.Chk

/-- All indices `s, …, s + 2 ^ d - 1` satisfy `p`. -/
def allP (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => p s
  | d + 1, s => allP p d s && allP p d (s + 2 ^ d)

lemma allP_sound {p : ℕ → Bool} : ∀ {d s : ℕ}, allP p d s = true →
    ∀ k, s ≤ k → k < s + 2 ^ d → p k = true
  | 0, s, h, k, h1, h2 => by
    obtain rfl : k = s := by simp at h2; omega
    exact h
  | d + 1, s, h, k, h1, h2 => by
    simp only [allP, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    rcases lt_or_ge k (s + 2 ^ d) with h3 | h3
    · exact allP_sound h.1 k h1 h3
    · exact allP_sound h.2 k h3 (by omega)

/-- Enclosure of `k π / 8192`. -/
def angD (k : ℕ) : DIv := DIv.divNat (DIv.smul k (DIv.piD 64)) 8192

/-- Check of one entry of the sine table. -/
def checkSn (k : ℕ) : Bool :=
  Nat.beq k 0 ||
  (DIv.small 64 (angD k) && decide (sn k * 17179869184 ≤ (DIv.sinT 64 16 (angD k)).lo) &&
    decide ((DIv.sinT 64 16 (angD k)).hi ≤ (sn k + 1) * 17179869184))

end FejesToth.Chk
