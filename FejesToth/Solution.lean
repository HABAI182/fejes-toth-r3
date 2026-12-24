module

public import FejesToth.CyclicProof
public import FejesToth.EqualityMeasures

/-!
# Fejes Tóth's angle-sum conjecture in `ℝ³`

The unconditional theorems.
-/

@[expose] public section

open MeasureTheory

namespace FejesToth

/-- **Main theorem**: the integral bound and both discrete forms. -/
theorem target_proof : TargetProp := targetProp_of_cyclic cyclic_inequality

/-- The integral bound. -/
theorem target_integral_bound : TargetIntegralBound :=
  integral_bound_of_kernel_cyclic cyclic_inequality

/-- **Classification of the optimal measures**: equality holds exactly for the frame mixtures. -/
theorem optimal_measure_classification (μ : Measure S2) [IsProbabilityMeasure μ] :
    ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3 ↔ IsFrameMixture μ :=
  optimal_iff cyclic_inequality strict_cyclic_inequality μ

/-- The planar integral bound. -/
theorem targetIntegralDim2 : TargetIntegralDim2 := integral_bound_dim2

end FejesToth
