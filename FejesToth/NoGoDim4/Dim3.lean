module

public import FejesToth.NoGoDim4.Averaging
public import FejesToth.CyclicProof
public import FejesToth.Kernel
public import FejesToth.PSD

/-!
# The predicate is satisfiable in dimension three

The kernel of the formalized three-dimensional theorem satisfies `IsThreePointKernel 3`, so the
predicate refuted for `d ≥ 4` is the one which holds for `d = 3`.
-/

@[expose] public section

namespace FejesToth.NoGo

lemma Cd_three : 3 * Cd 3 = Real.pi := by rw [Cd]; push_cast; ring

/-- An exact three-point kernel exists for `d = 3`. -/
theorem isThreePointKernel_three : IsThreePointKernel 3 fun x y z => kernel x y z := by
  refine ⟨nice_kernel.1, kernel_psd, fun x y z => ?_⟩
  have h := cyclic_inequality x y z (by simp) (by simp) (by simp)
  rw [deficit] at h
  rw [Cd_three]
  linarith

end FejesToth.NoGo
