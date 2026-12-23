# Fejes Tóth Step 4: Lean 4 Analytic Shell Foundation (`SphericalTrig`, `DyadicInterval`, `TrigMonotone`, `ClusterProof`, `Coverage`)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\fejes_toth` (NEVER touch `D:\AutoMath\recht_re4`!).
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `fejes_s3_dyadic_box_engine` is building the pure-`Int` dyadic lookup tables & compact leaf certificates inside `src/s3_*` and `workspace/s3_*`.
  - You are the **SOLE owner** of `lake build`, `FejesToth/` (NEW modules only!), `src/s4_*`, `workspace/s4_*`, `workspace/step4_*`.
  - **DO NOT modify any of the 16 already-compiled foundation modules** (`Statement.lean`, `PSDKernel.lean`, `Reduction.lean`, `Rounding.lean`, `Dim2.lean`, `Kernel.lean`, `Certificate.lean`, `CertificateCheck.lean`, `PSD.lean`, `FourierBlocks.lean`, `Identities.lean`, `Master.lean`, `EqualityTriples.lean`, `KernelContinuity.lean`, `EqualitySupport.lean`, `EqualityMeasures.lean`).
  - **DO NOT touch** `src/s1_*`, `src/s3_*`, `workspace/s1_*`, `workspace/s3_*`, `duet_verifier/`, or `duet_referee/`.

## Verified Foundation Already Compiled (Read & Import Directly!)
- `FejesToth/Master.lean` ALREADY proves `targetProp_of_cyclic (h : CyclicInequality) : TargetProp`, where:
  `CyclicInequality := ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → 0 ≤ deficit x y z`.
- `FejesToth/Identities.lean` ALREADY proves all 5 boundary identities `I1`–`I5` (`decide +kernel`).
- `FejesToth/Kernel.lean`, `PSD.lean`, `EqualityMeasures.lean` are ALL 100% compiled with 0 `sorry`, 0 `native_decide`, 0 warnings!
- Also read `workspace/step1_inner_shell_referee_report.md` and `workspace/duet_chanH_hostile_referee.md` for the exact repaired formulas of Regions 1–14, the Cluster inequalities (Regions 5 & 6), and the 5-way Coverage proof!

## Concrete Unconditional Zero-`sorry` Modules to Build in Step 4
Build these clean, composable modules with **ZERO `sorry`, ZERO `native_decide`, ZERO warnings, ONLY `{Classical.choice, Quot.sound, propext}`**:

1. **`FejesToth/SphericalTrig.lean`**:
   - For any 3 unit vectors `x, y, z : E3`:
     - Show `deficit x y z` is completely invariant under permutations and sign flips of `(x, y, z)`, so WLOG we may sort `0 ≤ a ≤ b ≤ c ≤ π / 2` and fix sign type `σ ∈ {+1, -1}` (product of signs of inner products).
     - Handle all degenerate triples (`a = 0`, coplanar `A = 0` or `C = π`, or orthogonal apex `b = c = π / 2`) directly using `FejesToth/Identities.lean` (`deficit x y z = 0`).
     - Prove the exact spherical law of cosines `cos A = (σ cos a - cos b cos c) / (sin b sin c)` and the exact half-angle identities (`sin(e/2)`, `tan((x-y)/2) = (cos y - cos x)/(sin x + sin y)`, `cos B + cos C <= tan(a/2)(tan q + tan r)`)!
     - Prove convexity of the feasible side-triple set for each type `σ` (needed for the exterior mean-value bound!).

2. **`FejesToth/TrigMonotone.lean`**:
   - Elementary Mathlib proofs of monotonicity & bounds needed across the 14 shell factorizations:
     - `sin x / x` decreasing on `(0, π/2]`, `tan x / x` increasing on `(0, π/2)`, `asin y / y` increasing on `(0, 1]`, `atan y / y` decreasing on `(0, ∞)`,
     - Exact Taylor remainder bounds for `sin`, `cos`, `asin`, `atan`, `sqrt` on any interval `[x_0, x_0 + δ]` so that ANY piecewise-linear/quadratic dyadic lookup table is verified soundly!

3. **`FejesToth/DyadicInterval.lean`**:
   - Clean, ultra-fast pure-`Int` fixed-point dyadic interval library (`structure DIv where lo hi : ℤ`, parameterized by bit shift `B : ℕ`, meaning `[lo / 2^B, hi / 2^B]`),
   - Soundness theorems for exact pure-`Int` `add`, `sub`, `mul`, `div`, `sqrt`, `min`, `max`, `abs`, and generic **lookup-table enclosure soundness** (`evalTable_sound`: given a table of `(c0, c1, err : ℤ)` whose entries satisfy the exact Taylor remainder check, `evalTable` returns a provably sound `DIv` enclosure in 2–4 integer ops — ZERO `Rat`, ZERO `native_decide`!)!
   - Also implement the exact pure-`Int` kernel evaluator `evalKernelDIv` and its soundness theorem against `FejesToth.kernel`!

4. **`FejesToth/ClusterProof.lean`**:
   - **Prove Regions 5 & 6 (Cluster near `(0, π/2, π/2)`) COMPLETELY UNCONDITIONALLY IN LEAN 4!**
   - Remember from Step 1 & Channel H: Regions 5 & 6 take **ONLY ONE BOX EACH** (`g1 >= 30.4`, `g2 >= 30.4` in type `+`; `g >= 53.7` in type `-` — valid even at compressed radii `a0 <= 0.13, q0 <= 0.13, s0 <= 0.14` with `g >= 19.8` and `41.6`!). Proving Regions 5 & 6 unconditionally in Lean 4 closes the ONLY inequality-based shell region permanently!

5. **`FejesToth/Coverage.lean`**:
   - Prove the clean parameterized 5-way case-split theorem (taking clean rational radii `a0, w0, r0, s0, q0, X0` as parameters or matching Step 1's clean bounds) showing every legal unit triple `(x, y, z)` falls into one of the 14 shell domains or the exterior domain!

## Verification Requirements
1. Update `FejesToth.lean` to import the newly built modules ONLY AFTER each passes `lake build` with 0 warnings and 0 `sorry`.
2. Run `$env:AUTOMATH_LEAN_MEMORY_MB='4096'; $env:LEAN_NUM_THREADS='8'; lake build FejesToth` — confirm exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`, and ONLY `{Classical.choice, Quot.sound, propext}` via `#print axioms`!
3. Write concise factual report to `workspace/step4_report.md` and `workspace/step4_verdict.json`. Do NOT `git commit` or `git push`.
