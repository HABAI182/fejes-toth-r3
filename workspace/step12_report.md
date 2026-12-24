# Step 12 report: discrete angle sums for all M in Lean 4

**Verdict: PARTIAL. Milestone 1 is complete. Milestone 2 is NOT proved.**
`target_discrete_large_M` and `target_discrete_pairs_large_M` do not exist in the repository. The case `3 ∤ M`, `M >= M0` is still open in Lean.

## Proved, unconditional (namespace `FejesToth.Discrete`)

| Theorem | Content | File |
|---|---|---|
| `three_circles` | Milestone 1: every `M`, unit vectors each with a zero coordinate: ordered sum <= `pi * floor(M^2/3)` | `ThreeCircles.lean` |
| `three_circles_frame` | the same for any orthonormal frame | `ThreeCircles.lean` |
| `three_circles_pairs` | unordered pairs: <= `(pi/2) * floor(M^2/3)` | `ThreeCircles.lean` |
| `floor_of_dvd`, `floor_of_not_dvd` | `floor(M^2/3)` is `M^2/3` if `3 ∣ M`, else `(M^2-1)/3` | `ThreeCircles.lean` |
| `axis_equator` | the exact bound for every `M` on `{±e} ∪ e^⊥` | `AxisEquator.lean` |
| `sum_le_all`, `discrete_defect` | every `M`, every family: <= `pi*M^2/3`, hence <= `pi*floor(M^2/3) + pi/3` | `Defs.lean` |
| `discrete_of_dvd` | the exact bound when `3 ∣ M` | `Defs.lean` |
| `violating_structure` | if the bound failed for arbitrarily large `M`, violating families would converge to a frame mixture with EVERY point near the maximum set of its potential (cross / non-cross split) | `NearSet.lean` |

Supporting results: `violating_limit`, `potential_gt`, `potential_le`, `mixture_dichotomy`, `tendsto_uniform`.
Ingredients for the missing cases: `cluster_energy`, `lineAngle_heights_le` (Case I); `same_le`, `cross_le`, `cross_le'`, `circle_same_strict`,
`table_product`, `table_linear` (Case II).

Factor of 2: `TargetDiscrete` sums over ordered pairs with bound `(pi/3) M^2`; `TargetDiscretePairs` is half of it. `three_circles` uses the
ordered convention and `three_circles_pairs` the unordered one, so they match.

## Not proved

1. Case I (limit not a cross): the summation over cells of the equator and the absorption of errors.
2. Case II (limit a cross): the frame-minimality step, pair estimates G1-G6 except G0 and G0', and the counting argument.
3. The final assembly.

`workspace/step12_proof_plan.md` contains the blueprint. It departs from Patches 5-8 of the referee report: a level-by-level argument replaces the
gap lemma and the choice of a main axis. This version is a hand argument written in this session. It has not been refereed. Its pair estimates were
sampled numerically (`workspace/s12_run/pairs.py`, `vpairs.py`); the counting argument has had no independent check.

## Deviations from the requested file layout

`CaseNonCross.lean`, `CaseNearFrame.lean` and `Main.lean` were not created, because there is no complete proof to put in them. Extra modules:
`Trig`, `Cuts`, `Cells`, `Landscape`, `Compactness`, `Dichotomy`, `NearSet`, `Energy`, `PairBounds`, `AxisEquator`.

## Verification

See `step12_verdict.json` for the recorded results. During the session several `leanchecker` and `lean` runs failed because Windows ran out of commit
memory (another job was running) or because they were stopped or started before the olean existed. They were rerun. Only the reruns are counted.
No tracked file was modified; the SHA-256 of `Statement.lean` is unchanged.

| Check | Result |
|---|---|
| `lake build FejesToth.DiscreteAsymptotic` | exit 0, 0 errors, 0 warnings in the new files |
| `#print axioms` on 17 theorems | only `propext`, `Classical.choice`, `Quot.sound` |
| forbidden words in the 14 new files | 0 |
| `leanchecker`, one module per process | 13 of 13 modules exit 0 (the root module has no declarations) |

The build log has one Lake notice about the vendored `batteries` package: `docs/README.md` is a symlink that was checked out as a plain file.
It affects no Lean source and is already present in the step 9 logs.
