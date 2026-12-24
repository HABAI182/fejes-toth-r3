module

public import FejesToth.DiscreteAsymptotic.ThreeCircles
public import FejesToth.DiscreteAsymptotic.NearSet
public import FejesToth.DiscreteAsymptotic.AxisEquator
public import FejesToth.DiscreteAsymptotic.Energy
public import FejesToth.DiscreteAsymptotic.PairBounds

/-!
# Discrete angle sums without a divisibility hypothesis

Root module. All results below are unconditional.

* `three_circles`, `three_circles_frame`, `three_circles_pairs`: for every `M`, a family of unit
  vectors on three coordinate great circles has ordered angle sum at most `π ⌊M ^ 2 / 3⌋`.
* `axis_equator`: the same bound for every `M` for families contained in an axis and its equator.
* `discrete_defect`: for every `M` and every family the same bound holds up to `π / 3`.
* `violating_structure`: families violating the bound for arbitrarily large `M` would converge to a
  frame mixture with every point near the maximum set of its potential.

The bound for all large `M` not divisible by `3` is not proved here: the local analysis near
the limiting configurations is not formalized.
-/
