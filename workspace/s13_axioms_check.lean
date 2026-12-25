import FejesToth
import FejesToth.AuditExtras
import FejesToth.NoGoDim4
import FejesToth.DiscreteAsymptotic

/-! Release audit, part 1: axioms of the main theorems and the definitions behind them. -/

-- Theorem 1
#print axioms FejesToth.target_proof
#print axioms FejesToth.target_integral_bound
#print axioms FejesToth.discrete_of_integral
#print axioms FejesToth.exists_equality
#print axioms FejesToth.targetIntegralDim2
#print axioms FejesToth.dim2_sharp
-- Theorem 2
#print axioms FejesToth.optimal_measure_classification
#print axioms FejesToth.IsFrameMixture.decomposition
#print axioms FejesToth.isFrameMixture_of_decomposes
#print axioms FejesToth.optimal_iff_decomposes
-- Theorem 3
#print axioms FejesToth.Discrete.target_discrete_large_M
#print axioms FejesToth.Discrete.target_discrete_pairs_large_M
#print axioms FejesToth.floor_attained
#print axioms FejesToth.Discrete.discrete_defect
#print axioms FejesToth.Discrete.three_circles
#print axioms FejesToth.Discrete.three_circles_frame
#print axioms FejesToth.Discrete.three_circles_pairs
#print axioms FejesToth.Discrete.axis_equator
-- Theorem 4
#print axioms FejesToth.NoGo.no_three_point_kernel
#print axioms FejesToth.NoGo.three_point_kernel_iff
#print axioms FejesToth.NoGo.no_three_point_kernel_gap
#print axioms FejesToth.NoGo.no_three_point_kernel_any

-- The definitions behind the statements, with full names
#print FejesToth.lineAngle
#print FejesToth.TargetProp
#print FejesToth.TargetIntegralBound
#print FejesToth.TargetDiscrete
#print FejesToth.TargetDiscretePairs
#print FejesToth.TargetIntegralDim2
#print FejesToth.IsFrameMixture
#print FejesToth.Decomposes
#print FejesToth.IsQuarterTurn
#print FejesToth.IsPSDKernel
#print FejesToth.NoGo.Cd
#print FejesToth.NoGo.IsThreePointKernel
#print FejesToth.Discrete.Violates
#check @FejesToth.target_proof
#check @FejesToth.optimal_measure_classification
#check @FejesToth.dim2_sharp
#check @FejesToth.floor_attained
#check @FejesToth.NoGo.three_point_kernel_iff
#check @FejesToth.NoGo.no_three_point_kernel_gap
#check @FejesToth.NoGo.no_three_point_kernel_any
#check @FejesToth.Discrete.target_discrete_large_M
#check @FejesToth.Discrete.target_discrete_pairs_large_M
