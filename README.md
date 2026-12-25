# Sums of angles between lines in R^3

Bailian He, Zhejiang University, hebailian@zju.edu.cn

This repository contains a Lean 4 formalization, and an accompanying paper, on a problem posed by
L. Fejes Toth in 1959: how large can the sum of the pairwise non-obtuse angles between `M` lines
through the origin of `R^3` be? He conjectured that the maximum is attained by distributing the lines
as evenly as possible over the axes of an orthonormal frame, which gives `(pi/2) floor(M^2/3)`.

For unit vectors `x`, `y` let `theta(x, y) = arccos |<x, y>|` be the angle between the lines they span.

## Results

1. **Integral bound and the case `3 | M`.** For every Borel probability measure `mu` on the unit sphere
   `S^2`, the double integral of `theta` with respect to `mu x mu` is at most `pi/3`. Hence the sum of
   `theta(x_i, x_j)` over `i < j` is at most `(pi/6) M^2` for all `M` unit vectors. This settles the
   integral form of the conjecture, and the discrete conjecture exactly whenever 3 divides `M`. For every
   other `M` the conjectured bound holds up to the additive constant `pi/6`. In the plane the double
   integral is at most `pi/4`, and this is sharp.
2. **Classification of the optimal measures.** Equality holds in the integral bound if and only if, as a
   measure on lines (that is, on antipodally symmetric Borel sets), `mu = (1/3) delta_e + (2/3) nu`, where
   `nu` is a probability measure on the lines orthogonal to `e` that is invariant under the quarter turn
   about `e`. Optimal measures and discrete maximizers are not unique, even up to rotation.
3. **Large `M`, and special families.** There is `M_0` such that for all `M >= M_0`, with or without
   `3 | M`, the sum over `i < j` is at most `(pi/2) floor(M^2/3)`. This value is attained for every `M`.
   The number `M_0` comes from a compactness argument and is not explicit. For lines on three mutually
   orthogonal great circles, and for an axis together with its equator, the bound holds for every `M`.
4. **No three-point certificate for `d >= 4`.** Let `C_d = (d-1) pi / (2d)`. For `d >= 3` a jointly Borel
   three-point certificate with positive semidefinite kernels exists at the constant `C_d` if and only if
   `d = 3`. For every `d >= 4` there is `eps_d > 0` such that no Borel certificate exists at `C_d + eps_d`,
   and no certificate exists at `C_d`, measurable or not. This is a statement about the method. It does not
   decide the conjecture for `d >= 4`.

**What remains open.** In `R^3`, the exact discrete bound for `M` not divisible by 3 in the finite range
`8 <= M < M_0`; the cases `M <= 7` are proved by Ben-Av, Chen, Goldberger and Okoudjou
([arXiv:2612.31643](https://arxiv.org/abs/2612.31643)). In dimension at least 4, the conjecture itself.

| Result | Lean name | File |
|---|---|---|
| 1, integral | `target_integral_bound` | `FejesToth/Solution.lean` |
| 1, integral and 3 divides M | `target_proof` | `FejesToth/Solution.lean` |
| 1, bound for all `M` | `discrete_of_integral` | `FejesToth/Reduction.lean` |
| 1, attainment | `exists_equality` | `FejesToth/Reduction.lean` |
| 1, additive error | `discrete_defect` | `FejesToth/DiscreteAsymptotic/Defs.lean` |
| 1, plane | `targetIntegralDim2` | `FejesToth/Solution.lean` |
| 1, plane, sharpness | `dim2_sharp` | `FejesToth/AuditExtras.lean` |
| 2 | `optimal_measure_classification` | `FejesToth/Solution.lean` |
| 2, decomposition | `IsFrameMixture.decomposition` | `FejesToth/EqualityMeasures.lean` |
| 2, converse | `isFrameMixture_of_decomposes` | `FejesToth/AuditExtras.lean` |
| 3, ordered pairs | `target_discrete_large_M` | `FejesToth/DiscreteAsymptotic/Main.lean` |
| 3, unordered pairs | `target_discrete_pairs_large_M` | `FejesToth/DiscreteAsymptotic/Main.lean` |
| 3, attainment | `floor_attained` | `FejesToth/AuditExtras.lean` |
| 3, coordinate circles | `three_circles` | `FejesToth/DiscreteAsymptotic/ThreeCircles.lean` |
| 3, any orthonormal frame | `three_circles_frame` | `FejesToth/DiscreteAsymptotic/ThreeCircles.lean` |
| 3, circles, unordered pairs | `three_circles_pairs` | `FejesToth/DiscreteAsymptotic/ThreeCircles.lean` |
| 3, axis and equator | `axis_equator` | `FejesToth/DiscreteAsymptotic/AxisEquator.lean` |
| 4, no certificate | `no_three_point_kernel` | `FejesToth/NoGoDim4/Main.lean` |
| 4, dichotomy | `three_point_kernel_iff` | `FejesToth/NoGoDim4/Main.lean` |
| 4, strict gap | `no_three_point_kernel_gap` | `FejesToth/NoGoDim4/Gap.lean` |
| 4, without measurability | `no_three_point_kernel_any` | `FejesToth/NoGoDim4/Gap.lean` |

The names are in the namespace `FejesToth`, those from `DiscreteAsymptotic/` in `FejesToth.Discrete`, and
those from `NoGoDim4/` in `FejesToth.NoGo`.

## Repository structure

| Path | Content |
|---|---|
| `FejesToth.lean` | root module of the core library (imports only) |
| `FejesToth/Statement.lean` | definitions and statements of the results in `R^3` and `R^2` |
| `FejesToth/Solution.lean` | final theorems for results 1 and 2 |
| `FejesToth/AuditExtras.lean` | sharpness statements and the converse decomposition |
| `FejesToth/Reduction.lean`, `PSDKernel.lean`, `Master.lean` | three-point reduction |
| `FejesToth/Kernel.lean`, `KernelContinuity.lean` | the kernel and its integer tables |
| `FejesToth/Rounding.lean`, `Certificate.lean`, `CertificateCheck.lean`, `PSD.lean`, `FourierBlocks.lean` | positivity of the kernel |
| `FejesToth/Identities.lean`, `EqualityTriples.lean` | identities and equality cases |
| `FejesToth/SphericalTrig.lean`, `TriangleFlow.lean`, `FrameProof.lean`, `ClusterProof.lean` | triangles, variations, local analysis |
| `FejesToth/CertChecker.lean` | certificate checker in integer arithmetic |
| `FejesToth/Cert*Sound.lean`, `CertRun.lean` and related modules | soundness of the checker |
| `FejesToth/SinTable/` | verification of the sine table |
| `FejesToth/Certs/` | 60 certificate modules `Shard01`, ..., `Shard60`, combined in `Cover` |
| `FejesToth/CyclicProof.lean` | the pointwise inequality and its equality cases |
| `FejesToth/EqualitySupport.lean`, `EqualityMeasures.lean` | classification of the optimal measures |
| `FejesToth/Dim2.lean` | the planar case |
| `FejesToth/NoGoDim4.lean`, `FejesToth/NoGoDim4/` | result 4 |
| `FejesToth/DiscreteAsymptotic.lean`, `FejesToth/DiscreteAsymptotic/` | result 3 |
| `paper/fejes_toth_r3.tex` | the paper, a single self-contained LaTeX file |
| `workspace/s13_axioms_check.lean`, `workspace/s13_library_walk.lean` | axioms, definitions, traversal of all constants |
| `src/check_fejes_toth_paper.py` | consistency check of paper and README against the Lean sources |

| Part | Root module | Modules | Constants | Replayed by `leanchecker` |
|---|---|---|---|---|
| core library | `FejesToth` | 106 | 3957 | 105 |
| sharpness and converse | `FejesToth.AuditExtras` | 1 | 26 | 1 |
| result 4 | `FejesToth.NoGoDim4` | 28 | 873 | 27 |
| result 3 | `FejesToth.DiscreteAsymptotic` | 38 | 778 | 37 |
| total | | 173 | 5634 | 170 |

The three modules that are not replayed contain only imports. The certificate for result 1 has 684 subtrees
with 39249 leaves in total.

## Building

Requirements: [elan](https://github.com/leanprover/elan) and Python 3. The toolchain is
`leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`.

The 60 modules in `FejesToth/Certs/` are checked by evaluation in the kernel, and each needs its own
memory. Build them one at a time to limit memory use:

```bash
lake exe cache get
lake build FejesToth.CertChecker
for i in $(seq -w 1 60); do lake build FejesToth.Certs.Shard$i; done
lake build FejesToth
lake build FejesToth.AuditExtras
lake build FejesToth.NoGoDim4
lake build FejesToth.DiscreteAsymptotic
```

In PowerShell the loop is

```powershell
1..60 | ForEach-Object { lake build ("FejesToth.Certs.Shard{0:d2}" -f $_) }
```

## Verification

**Statement.** The SHA256 hash of `FejesToth/Statement.lean` is

```
801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9
```

**Axioms.** All results depend only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The library contains no `sorry` and does not use `native_decide`. The first command prints
the axioms of the main theorems and the definitions behind them; the second one visits all constants of the
library and everything they use:

```bash
lake env lean workspace/s13_axioms_check.lean
lake env lean workspace/s13_library_walk.lean
```

**Replay.** `leanchecker` checks the compiled declarations of a module again in the kernel. All 170 modules
with declarations were accepted. Pass one module at a time:

```bash
lake env leanchecker FejesToth.Solution
lake env leanchecker FejesToth.NoGoDim4.Gap
lake env leanchecker FejesToth.DiscreteAsymptotic.Main
```

The argument is a prefix, so `leanchecker FejesToth` replays all modules in one process. This needs more
than 16 GB of memory and is not recommended.

**Paper.** The tables, constants, theorem names, module names and module counts in the paper and in this
file are compared with the Lean sources by

```bash
python src/check_fejes_toth_paper.py
```

The script also checks the structure of the LaTeX source and tests itself on damaged copies. With Node.js
and the package `katex` in `workspace/logs/katex`, it parses every formula of the paper:

```bash
npm install --prefix workspace/logs/katex katex@0.16
```

## License

MIT License. See [LICENSE](LICENSE) for details.
