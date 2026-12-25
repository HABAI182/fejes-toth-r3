module

public import FejesToth.DiscreteAsymptotic.ThreeCircles
public import FejesToth.DiscreteAsymptotic.NearSet
public import FejesToth.DiscreteAsymptotic.AxisEquator
public import FejesToth.DiscreteAsymptotic.Energy
public import FejesToth.DiscreteAsymptotic.PairBounds
public import FejesToth.DiscreteAsymptotic.Main

/-!
# Discrete angle sums without a divisibility hypothesis

Root module. All results below are unconditional.

* `three_circles`, `three_circles_frame`, `three_circles_pairs`: for every `M`, a family of unit
  vectors on three coordinate great circles has ordered angle sum at most `π ⌊M ^ 2 / 3⌋`.
* `axis_equator`: the same bound for every `M` for families contained in an axis and its equator.
* `discrete_defect`: for every `M` and every family the same bound holds up to `π / 3`.
* `violating_structure`: families violating the bound for arbitrarily large `M` would converge to a
  frame mixture with every point near the maximum set of its potential.
* `noncross_limit`, `cross_limit`: no such limit exists, neither away from a cross nor at a cross.
* `target_discrete_large_M`, `target_discrete_pairs_large_M`: there is `M₀` such that the bound
  `π ⌊M ^ 2 / 3⌋` (ordered pairs), respectively `(π / 2) ⌊M ^ 2 / 3⌋` (unordered pairs), holds for
  every family of `M ≥ M₀` lines, with or without `3 ∣ M`.

The proof is by contradiction through a compactness argument, so `M₀` is not explicit.
-/
