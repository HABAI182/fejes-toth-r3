module

public import FejesToth.PSD

/-!
# The conditional master theorem

Everything except the pointwise cyclic inequality `deficit ≥ 0` is discharged: positivity,
measurability and boundedness of the kernel, and the three-point reduction.
-/

@[expose] public section

open MeasureTheory

namespace FejesToth

/-- The deficit `F(x, y, z) = π - θ(x,y) - θ(y,z) - θ(x,z) - (K_x(y,z) + K_y(x,z) + K_z(x,y))`. -/
noncomputable def deficit (x y z : E3) : ℝ :=
  Real.pi - lineAngle x y - lineAngle y z - lineAngle x z -
    (kernel x y z + kernel y x z + kernel z x y)

/-- The pointwise cyclic inequality on unit vectors. -/
def CyclicInequality : Prop :=
  ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → 0 ≤ deficit x y z

/-- **Conditional master theorem**: the cyclic inequality implies the integral bound. -/
theorem integral_bound_of_kernel_cyclic (h : CyclicInequality) : TargetIntegralBound := by
  refine integral_bound_of_psd_kernel nice_kernel kernel_psd fun x y z => ?_
  have := h x y z (by simp) (by simp) (by simp)
  unfold deficit at this
  linarith

/-- The cyclic inequality implies the full target, including the discrete 1959 form. -/
theorem targetProp_of_cyclic (h : CyclicInequality) : TargetProp :=
  targetProp_of_integral (integral_bound_of_kernel_cyclic h)

/-- The unconditional integral identity `π - 3 ∬ θ = ∭ F + 3 ∭ K`. -/
theorem integral_deficit (μ : Measure S2) [IsProbabilityMeasure μ] :
    I3 μ (fun x y z : S2 => deficit x y z) =
      Real.pi - 3 * ∫ x, ∫ y, lineAngle (x : E3) (y : E3) ∂μ ∂μ -
        3 * I3 μ fun x y z : S2 => kernel x y z :=
  three_point_identity (θ := fun x y : S2 => lineAngle (x : E3) (y : E3))
    measurable_lineAngle_sphere ⟨_, fun _ _ => abs_lineAngle_le _ _⟩ nice_kernel

end FejesToth
