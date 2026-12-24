# Sums of angles between lines in R^3

This repository contains a Lean 4 formalization, and an accompanying paper, on a problem posed by
L. Fejes Toth in 1959: how large can the sum of the pairwise non-obtuse angles between `M` lines
through the origin of `R^3` be?

For unit vectors `x`, `y` let `theta(x, y) = arccos |<x, y>|` be the angle between the lines they span.

## Results

1. **Integral bound.** For every Borel probability measure `mu` on the unit sphere `S^2`, the double
   integral of `theta` with respect to `mu x mu` is at most `pi/3`.
2. **Discrete bound.** For `M` divisible by 3 and unit vectors `x_1, ..., x_M`, the sum of
   `theta(x_i, x_j)` over all ordered pairs is at most `(pi/3) M^2`, and the sum over `i < j` is at most
   `(pi/6) M^2`. Both bounds are attained by an orthonormal frame with each vector repeated `M/3` times.
   The upper bounds also hold for every other `M`, but there they are not attained by the conjectured
   configurations.
3. **Optimal measures.** Equality holds in (1) if and only if, as a measure on lines,
   `mu = (1/3) delta_e + (2/3) nu`, where `nu` is a probability measure on the lines orthogonal to `e`
   that is invariant under the quarter turn about `e`.
4. **Plane.** For probability measures on the unit circle the double integral is at most `pi/4`.

| Result | Lean name (namespace `FejesToth`) | File |
|---|---|---|
| 1 | `target_integral_bound` | `FejesToth/Solution.lean` |
| 1 and 2 together | `target_proof` | `FejesToth/Solution.lean` |
| 2, all `M` | `discrete_of_integral` | `FejesToth/Reduction.lean` |
| 2, attainment | `exists_equality` | `FejesToth/Reduction.lean` |
| 3 | `optimal_measure_classification` | `FejesToth/Solution.lean` |
| 4 | `targetIntegralDim2` | `FejesToth/Solution.lean` |

The analogous problem in dimension at least 4, and the exact discrete maximum in `R^3` when 3 does not
divide `M`, are not settled here.

## Repository structure

| Path | Content |
|---|---|
| `FejesToth.lean` | root module (imports only) |
| `FejesToth/Statement.lean` | definitions and statements of the results |
| `FejesToth/Solution.lean` | the final theorems |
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
| `paper/fejes_toth_r3.tex` | the paper |
| `src/s9_audit.py`, `scripts/audit_lean.py` | audit of statement, axioms and forbidden constructs |
| `src/check_fejes_toth_paper.py` | consistency check of paper and README against the Lean sources |

The library has 106 modules: the root and 105 files under `FejesToth/`. The certificate has 684 subtrees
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
```

In PowerShell the loop is

```powershell
1..60 | ForEach-Object { lake build ("FejesToth.Certs.Shard{0:d2}" -f $_) }
```

On a machine with enough memory, `lake build FejesToth` alone is sufficient.

## Verification

**Statement.** The SHA256 hash of `FejesToth/Statement.lean` is

```
801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9
```

**Axioms.** All results depend only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The library contains no `sorry` and does not use `native_decide`. To print the axioms:

```bash
lake env lean workspace/s9_axioms_check.lean
```

**Audit.** The following script checks the hash of the statement, the axioms and forbidden constructs.
The environment variable raises its memory limit for a Lean process to 8 GB, which is needed to import
the library.

```bash
AUTOMATH_LEAN_MEMORY_MB=8192 python src/s9_audit.py --mode full --lean-root . --mod-name FejesToth \
  --stmt-hash 801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9 --strict-lint \
  --out-json audit.json
```

**Replay.** `leanchecker` checks the compiled declarations of a module again in the kernel. All 105
modules with declarations were accepted. Pass one module at a time:

```bash
lake env leanchecker FejesToth.Solution
```

The argument is a prefix, so `leanchecker FejesToth` replays all modules in one process. This needs more
than 16 GB of memory and is not recommended.

**Paper.** The tables, constants, theorem names and module names in the paper and in this file are
compared with the Lean sources by

```bash
python src/check_fejes_toth_paper.py
```

## Licence

No licence has been chosen yet. <!-- [LICENCE PLACEHOLDER] -->
