module

public import FejesToth.NoGoDim4.Assembly
public import FejesToth.NoGoDim4.Dim3

/-!
# No exact three-point certificate in dimension at least four

For every `d ≥ 4` there is no jointly Borel measurable family `K x` of positive semidefinite
kernels on the unit sphere of `ℝ ^ d` with

`K x (y, z) + K y (x, z) + K z (x, y) ≤ 3 C_d - θ(x, y) - θ(y, z) - θ(x, z)`

for all unit vectors, where `C_d = (d - 1) π / (2 d)` is the conjectured optimal value and `θ` is
the line angle. The theorem is unconditional: Gleason's theorem is not needed, because after
averaging over the orthogonal group the frame functions depend on one variable only.
-/

@[expose] public section

namespace FejesToth.NoGo

/-- **The three-point No-Go theorem.** -/
theorem no_three_point_kernel (d : ℕ) (hd : 4 ≤ d) :
    ¬ ∃ K : Sp d → Sp d → Sp d → ℝ, IsThreePointKernel d K := by
  rintro ⟨K, hK⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨k, hk⟩ := exists_invKernel hK
  exact hk.false

/-- **Dichotomy**: exact three-point kernels exist for `d = 3` and for no `d ≥ 4`. -/
theorem three_point_kernel_iff (d : ℕ) (hd : 3 ≤ d) :
    (∃ K : Sp d → Sp d → Sp d → ℝ, IsThreePointKernel d K) ↔ d = 3 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    exact no_three_point_kernel d (by omega) h
  · rintro rfl
    exact ⟨_, isThreePointKernel_three⟩

end FejesToth.NoGo
