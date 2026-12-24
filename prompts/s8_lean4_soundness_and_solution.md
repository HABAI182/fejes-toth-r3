# Step 8: Prove `CertSoundness` and Close `FejesToth/Solution.lean` (`target_proof : TargetProp`)

Working directory: `D:\AutoMath\fejes_toth` (Windows PowerShell, 30 CPU cores, **32 GB RAM**, Lean 4 `v4.36.0` / Mathlib `v4.36.0`).
Language requirement: **100% pure English** in all files, comments, logs, and reports.

## 1. Verified Current State (Already Compiled, Audited, and Committed at `e5ae968`)
- **`FejesToth.lean` (21 Mathlib modules)**: compiles cleanly (`5,804 jobs`, 0 errors, 0 `sorry`, 0 `native_decide`), including `Statement` (**FROZEN**, SHA256 `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`), `PSD`, `FourierBlocks`, `Identities`, `Master` (`targetProp_of_cyclic : CyclicInequality -> TargetProp`), `EqualityMeasures`, `SphericalTrig`, `TrigMonotone`, `Coverage`, `ClusterProof`, and `DyadicInterval`.
- **`FejesToth/CertChecker.lean` + `FejesToth/Certs/Shard01.lean .. Shard60.lean` + `FejesToth/Certs/Cover.lean`**:
  - **ALL 60 `decide +kernel` shards AND `FejesToth.Certs.Cover` are ALREADY COMPILED and `.olean`-cached** (`Build completed successfully (125 jobs)`, `FORBIDDEN_HITS=0`, ZERO `sorry`, ZERO `native_decide`)!
  - **DO NOT MODIFY `FejesToth/CertChecker.lean` or `FejesToth/Certs/*`** unless an actual soundness bug makes it unavoidable! Leaving `CertChecker.lean` untouched keeps all 60 shards 100% cached so every `lake build` is fast!
  - **CRITICAL RAM GUARD**: This machine has 30 CPU cores and 32 GB RAM. Running unconstrained `lake build` on >6 certificate shards at once will OOM! Since all 60 shards are already cached, building new soundness modules (`lake build FejesToth.CertTablesSound`, `lake build FejesToth.CertSoundness`, `lake build FejesToth.Solution`) only compiles 1 file at a time and is completely RAM-safe. If you ever need to rebuild shards, batch at most 4 shards per `lake build` call.

## 2. Your Mission: Complete the Soundness Proof and Close `FejesToth/Solution.lean`
Check `FejesToth/Certs/Cover.lean` first (note: verify whether `region9` is exported in `Cover.lean` or lives in one of the shards, and verify how `region0 .. region9` partition/reduce the full spherical-triangle domain of `CyclicInequality`).

Build and bank the remaining Lean 4 modules cleanly and incrementally — **import each module in `FejesToth.lean` as soon as it compiles cleanly**, so all progress is preserved even if a timeout or rate limit occurs:

1. **`FejesToth/CertTablesSound.lean`**:
   - Prove soundness of the bit-packed lookup tables `sinG`, `cosG`, and `xs` in `FejesToth/CertChecker.lean` against `Real.sin`, `Real.cos`, and `x / Real.sin (x * pi / 8)` (reusing Taylor lemmas from `DyadicInterval.lean` / `TrigMonotone.lean` + `decide +kernel` checks over the table indices).
   - Verify `lake build FejesToth.CertTablesSound` (0 errors, 0 `sorry`, 0 `native_decide`) and add `public import FejesToth.CertTablesSound` to `FejesToth.lean`.

2. **`FejesToth/CertArithSound.lean`**:
   - Prove soundness of `Iv` interval arithmetic (`add`, `sub`, `neg`, `mul`, `div`, `capOne`, `ofI`, `pt`, etc.), `ker` and `total` (connecting to `FejesToth.kernel` and `FejesToth.deficit` and their directional derivatives along each smooth piece!), and the generic `Cov` induction (`Cov.run`, `Cov.s0`, `Cov.s1`, `Cov.s2`).
   - Verify `lake build FejesToth.CertArithSound` and add to `FejesToth.lean`.

3. **`FejesToth/CertSoundness.lean` (and `FejesToth/CyclicProof.lean`)**:
   - Prove soundness of `leaf` (`kind = 0` infeasible, `kind = 1` value bound `0 < deficit`, `kind = 2` directional-derivative strict positivity ruling out local minima in the box, `kind = 3` cluster bound reusing `ClusterProof.lean` or direct algebra) and `leaf5`.
   - Prove the global compactness / boundary-reduction argument: by compactness of `(S^2)^3` and continuity of `deficit` (already in `KernelContinuity.lean`!), `deficit` attains its global minimum at some `(x0, y0, z0)`. Show every candidate minimizer lies in one of the certified regions `region0 .. region9` (up to symmetry/sign-flip of unit vectors in `RP^2`), and every leaf in `Cov` either gives `0 <= deficit` directly (`kind = 1`, `kind = 3`), is infeasible (`kind = 0`), or admits a feasible variation along which `deficit` strictly decreases (`kind = 2`), contradicting minimality!
   - Deduce **`theorem cyclic_inequality : CyclicInequality`** unconditionally!
   - Verify `lake build FejesToth.CyclicProof` and add to `FejesToth.lean`.

4. **`FejesToth/Solution.lean`**:
   - Import `FejesToth.Master`, `FejesToth.CyclicProof`, `FejesToth.EqualityMeasures`, `FejesToth.Dim2`.
   - Prove and export:
     ```lean
     theorem target_proof : TargetProp := targetProp_of_cyclic cyclic_inequality
     ```
     plus `theorem target_integral_bound : TargetIntegralBound := integral_bound_of_kernel_cyclic cyclic_inequality`.
   - Add `public import FejesToth.CertChecker`, `public import FejesToth.Certs.Cover`, and `public import FejesToth.Solution` to `FejesToth.lean`.

5. **Full Zero-Trust Verification**:
   - Run `lake build FejesToth` (0 errors, 0 `sorry`, 0 `native_decide`).
   - Verify `FejesToth/Statement.lean` SHA256 is unchanged (`801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`).
   - Check `#print axioms FejesToth.target_proof` (and `FejesToth.optimal_measure_classification`): MUST depend ONLY on `{propext, Classical.choice, Quot.sound}`.
   - Run `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint` (inspect its exact CLI options first) and save output.
   - Write `workspace/step8_report.md` and `workspace/step8_verdict.json`.

## 3. Non-Negotiable Red Lines
- **NEVER** modify `FejesToth/Statement.lean`.
- **ZERO** `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` in proof-critical paths, or custom `axiom` anywhere in `FejesToth/`.
- **NEVER** touch `C:` or `D:\AutoMath\recht_re4`.
- Before exiting (even if approaching turn limit), ensure `FejesToth.lean` compiles cleanly (`lake build FejesToth` exit 0) and write `workspace/step8_report.md` and `workspace/step8_verdict.json`.
