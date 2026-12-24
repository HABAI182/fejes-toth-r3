module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bounded zonal frame functions are affine

After averaging, the frame functions to which one would apply Gleason's theorem depend only on
`s = ⟪n, u⟫ ^ 2`.  The frame condition becomes `H s + H t + H r = W` for `s + t + r = 1`, a bounded
Cauchy equation on the simplex, whose solutions are affine.  This replaces Gleason's theorem.
-/

@[expose] public section

namespace FejesToth.NoGo

/-- A bounded function additive on `s + t ≤ 1` and vanishing at `1` is zero. -/
lemma bounded_additive_zero {D : ℝ → ℝ} {B : ℝ} (hB : ∀ s, 0 ≤ s → s ≤ 1 → |D s| ≤ B)
    (h1 : D 1 = 0) (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → D (s + t) = D s + D t) :
    ∀ s, 0 ≤ s → s ≤ 1 → D s = 0 := by
  have key : ∀ n : ℕ, ∀ s, 0 ≤ s → s ≤ 1 → |D s| ≤ B * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      have small (s : ℝ) (h0 : 0 ≤ s) (h2 : s ≤ 1 / 2) : |D s| ≤ B * (1 / 2) ^ (n + 1) := by
        have h3 := hadd s s h0 h0 (by linarith)
        have h4 := ih (s + s) (by linarith) (by linarith)
        rw [h3, ← two_mul, abs_mul, abs_two] at h4
        rw [pow_succ]
        linarith
      intro s h0 hs
      rcases le_total s (1 / 2) with h | h
      · exact small s h0 h
      · have h3 := hadd s (1 - s) h0 (by linarith) (by linarith)
        rw [add_sub_cancel, h1] at h3
        have h4 := small (1 - s) (by linarith) (by linarith)
        rwa [show D (1 - s) = -D s by linarith, abs_neg] at h4
  intro s h0 hs
  have hlim : Filter.Tendsto (fun n : ℕ => B * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul B
  have := ge_of_tendsto' hlim fun n => key n s h0 hs
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- **Zonal frame functions.** -/
theorem zonal_frame_affine {H : ℝ → ℝ} {B W : ℝ} (hB : ∀ s, 0 ≤ s → s ≤ 1 → |H s| ≤ B)
    (hW : ∀ s t r, 0 ≤ s → 0 ≤ t → 0 ≤ r → s + t + r = 1 → H s + H t + H r = W) :
    ∀ s, 0 ≤ s → s ≤ 1 → H s = H 0 + s * (H 1 - H 0) := by
  have h := bounded_additive_zero (D := fun s => H s - H 0 - s * (H 1 - H 0)) (B := 4 * B)
    (fun s h0 h1 => by
      have a := abs_le.1 (hB s h0 h1)
      have b := abs_le.1 (hB 0 le_rfl zero_le_one)
      have c := abs_le.1 (hB 1 zero_le_one le_rfl)
      rw [abs_le]
      constructor <;> nlinarith) (by ring) (fun s t h0 h1 h2 => by
      have a := hW s t (1 - s - t) h0 h1 (by linarith) (by ring)
      have b := hW (s + t) 0 (1 - s - t) (by linarith) le_rfl (by linarith) (by ring)
      linarith)
  intro s h0 h1
  have := h s h0 h1
  linarith

end FejesToth.NoGo
