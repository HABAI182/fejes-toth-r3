# Fejes Tóth Step 2: Initialize Lean 4 Project `D:\AutoMath\fejes_toth` & Formalize Part 1 (Reduction, `d=2`, Equality Measures) + Part 2 (21-Row Exact Kernel, PSD & Identities I1–I5)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\fejes_toth` (completely independent of `D:\AutoMath\recht_re4` — NEVER modify anything in `recht_re4`!).
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `s1_inner_shell_hostile_referee` is running pure-Python/C++ shell auditing in `src/s1_*` and `workspace/s1_*`.
  - You are the **SOLE owner** of `lake`, `lakefile.toml`, `FejesToth.lean`, `FejesToth/*`, `src/s2_*`, `workspace/s2_*`, `workspace/step2_*`.
  - **DO NOT touch** `src/s1_*`, `workspace/s1_*`, `duet_verifier/`, or `duet_referee/`.

## Mission
Build the rock-solid, zero-`sorry`, zero-`native_decide` Lean 4 foundation for **L. Fejes Tóth's 1959 Angle-Sum Conjecture in `R^3`** (`v4.36.0` / Mathlib `v4.36.0`):

### Phase A — Clean Project Initialization (Zero Bloat on `C:`!)
1. `lean-toolchain` and `lake-manifest.json` (matching `v4.36.0`) have already been copied into `D:\AutoMath\fejes_toth\`.
2. Create a clean `lakefile.toml` (matching `D:\AutoMath\recht_re4\lakefile.toml`'s exact Mathlib `v4.36.0` setup, naming the library `FejesToth`) and run `lake exe cache get` (using existing `D:`/`~/.cache` Mathlib oleans — verify it does NOT rebuild Mathlib from scratch!).
3. Read `workspace/duet_chanG_complete_proof.md`, `workspace/duet_chanH_hostile_referee.md`, `duet_verifier/proof/verify4.py`, `duet_verifier/proof/identities.py`, and `duet_referee/ref/psd.py`.

### Phase B — Freeze `FejesToth/Statement.lean`
Define cleanly in Mathlib `v4.36.0`:
- Projective line angle between unit vectors `x, y : EuclideanSpace ℝ (Fin 3)` (or `Fin d`, `‖x‖ = 1`, `‖y‖ = 1`):
  `lineAngle x y := Real.arccos |inner ℝ x y|` (in `[0, π / 2]`).
- **Discrete 1959 form (`3 | M`)**: For every `M : ℕ` with `3 ∣ M` and every `M`-tuple of unit vectors `x : Fin M → EuclideanSpace ℝ (Fin 3)`,
  `∑ i : Fin M, ∑ j : Fin M, lineAngle (x i) (x j) ≤ (Real.pi / 3) * (M : ℝ) ^ 2`
  (and equivalently the unordered pair sum `∑ i < j, lineAngle (x i) (x j) ≤ Real.pi * (M : ℝ) ^ 2 / 6`, attaining equality on repeated orthonormal frames!).
- **Integral form (all finite / Borel probability measures on the unit sphere `S^2`)**:
  State cleanly for any finite probability measure `μ` on `Sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (or `MeasureTheory.IsProbabilityMeasure μ` supported on unit vectors):
  `∫ x, ∫ y, lineAngle x y ∂μ ∂μ ≤ Real.pi / 3`!
- **Discrete-to-Integral & `d = 2` theorem**: Include `hypotheses_nonvacuous` and equality attainment on the standard orthonormal basis `{e_0, e_1, e_2}`!
- **Important**: In Step 2, we are building the modular foundation (`Statement.lean`, `Reduction.lean`, `Dim2.lean`, `Kernel.lean`, `PSD.lean`, `Identities.lean`, `EqualityMeasures.lean`). Keep **ZERO `sorry`** in every committed/compiled module! (For the final `TargetProp` in `Solution.lean`, wait until the cyclic inequality `F >= 0` is formalized in Step 3+; in Step 2 prove the **conditional master theorem** `theorem integral_bound_of_kernel_cyclic : (∀ x y z, F x y z ≥ 0) → TargetIntegralBound` AND prove ALL unconditional theorems below with ZERO `sorry`!)

### Phase C — Unconditional Zero-`sorry` Lean 4 Modules to Build & Audit in Step 2
1. **`FejesToth/Reduction.lean`**:
   - Proves the exact 3-point reduction unconditionally: for ANY continuous/measurable symmetric PSD kernel `K_x(y, z)` satisfying `K_x(y, z) + K_y(x, z) + K_z(x, y) ≤ π - θ(x, y) - θ(y, z) - θ(x, z)`, every probability measure `μ` satisfies `∬ θ dμ dμ ≤ π / 3` (and hence every `M`-tuple of unit vectors satisfies `∑_{i<j} θ_{ij} ≤ π M^2 / 6`, exact for `3 ∣ M`!).
2. **`FejesToth/Dim2.lean`**:
   - Proves the `d = 2` case unconditionally (`∬ θ dμ dμ ≤ π / 4` via Fourier series `π/4 - θ(t) = ∑_{k odd} (2 / (π k^2)) cos(2kt)` or elementary finite-measure reduction!).
3. **`FejesToth/Kernel.lean`**:
   - Defines the exact 21-row integer tables `V, C, R` (denom `6000`, `h = π / 8`) and the exact kernel `K_x(y, z)` on unit vectors in `ℝ^3`,
   - Proves **exact well-definedness on lines** (`K(±x; ±y, ±z) = K(x; y, z)` and exact continuity across `α = 0, π/8, π/4, 3π/8, π/2`!).
4. **`FejesToth/PSD.lean`**:
   - Proves **unconditionally that `K_x(y, z)` is PSD on `S^2 × S^2` for every fixed `x`** (via the exact stochastic/Hilbert-space factorization: even/odd Brownian bridge `br(U, S) C + br(U, 1-S) R = cov_+(C+R) + cov_-(C-R)` + triangle-function nonnegative Fourier weights in `Δ` + exact integer/`Q(2 cos(π/8))` PSD proof of ALL 27 Fourier blocks `V^(m), (C+R)^(m), (C-R)^(m)` for `m = 0..8` — ZERO `native_decide`, ZERO floats!).
5. **`FejesToth/Identities.lean`**:
   - Proves all 5 exact boundary identities **I1–I5** unconditionally on every cell (`α, β, Δ`) using exact rational/integer `decide +kernel` + piecewise-linear algebra!
6. **`FejesToth/EqualityMeasures.lean`** (if turns permit):
   - Proves Channel H's bonus classification: assuming `F ≥ 0` and `F(x, y, z) = 0 ↔` coplanar or orthogonal-apex `(e; n, n')`, any probability measure attaining `∬ θ dμ dμ = π / 3` has the exact form `μ = (1/3) δ_e + (2/3) ν` with `ν` supported on `e^⊥` and `90°`-rotation invariant!

## Verification Requirements
1. Build with `$env:AUTOMATH_LEAN_MEMORY_MB='4096'; $env:LEAN_NUM_THREADS='8'; lake build FejesToth`.
2. Confirm ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO warnings, and ONLY `{Classical.choice, Quot.sound, propext}` via `#print axioms` on every main theorem!
3. Save SHA256 of `FejesToth/Statement.lean` to `workspace/s2_statement_sha256.txt`.
4. Write concise factual report to `workspace/step2_report.md` and `workspace/step2_verdict.json`. Do NOT `git commit` or `git push`.
