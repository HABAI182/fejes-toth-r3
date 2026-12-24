# Step 9: Final Closing Sprint — Complete `CertLeaf`, `CyclicProof`, `FejesToth/Solution.lean`, and Full Zero-Trust Lean 4 Audit

Working directory: `D:\AutoMath\fejes_toth` (Windows PowerShell, 30 CPU cores, **32 GB RAM**, Lean 4 `v4.36.0` / Mathlib `v4.36.0`).
Language requirement: **100% pure English** in all files, comments, logs, and reports.

## 1. Verified Current State (Already Compiled & Cached — YOU ARE AT THE 1-YARD LINE!)
Step 8 hit the 5h rate limit right while finishing `FejesToth/CertLeaf.lean` (33 KB, already drafted on disk with 0 `sorry`).
During the cooldown, we already rebuilt and verified **ALL 60 `decide +kernel` shards + `FejesToth.Certs.Cover`** against your tightened `FejesToth/CertChecker.lean` (`Build completed successfully (125 jobs)`, `FORBIDDEN_HITS=0`)!
Already compiled, `.olean`-cached, and committed:
- All 21 base modules in `FejesToth.lean` (including frozen `Statement.lean` SHA256 `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`, `PSD`, `FourierBlocks`, `Identities`, `Master`, `EqualityMeasures`, `SphericalTrig`, `TrigMonotone`, `Coverage`, `ClusterProof`, `DyadicInterval`)
- `FejesToth/CertChecker.lean` + ALL 60 shards `FejesToth/Certs/Shard01..Shard60.lean` + `FejesToth/Certs/Cover.lean` (100% `.olean`-cached!)
- All 8 new soundness modules from Step 8:
  - `FejesToth/SinTable/*` + `FejesToth/CertSinTable.lean`
  - `FejesToth/CertTablesSound.lean`
  - `FejesToth/CertArithSound.lean`
  - `FejesToth/CertLoops.lean`
  - `FejesToth/CertTotal.lean`
  - `FejesToth/TriangleFlow.lean`
  - `FejesToth/CertFlow.lean`
  - `FejesToth/CertCand.lean`
- Draft already on disk: `FejesToth/CertLeaf.lean` (33 KB, `forbidden=0`).

## 2. CRITICAL RAM & CACHE GUARD
- **DO NOT MODIFY `FejesToth/CertChecker.lean` or `FejesToth/Certs/*`** unless a genuine soundness bug leaves no other choice (all 60 shards are already freshly compiled and `.olean`-cached against the current `CertChecker.lean`!).
- **NEVER** run unconstrained `lake build` if multiple `Certs.Shard*` modules are stale (30 parallel `decide +kernel` jobs OOM the 32 GB laptop!). If you ever must rebuild shards, batch at most 4 shards per `lake build` call.

## 3. Your Mission: Finish the Last Mile and Pass Full Zero-Trust Audit
1. **Finish & Compile `FejesToth/CertLeaf.lean`**:
   - Run `lake build FejesToth.CertLeaf`, fix any remaining compilation errors (ZERO `sorry`, ZERO `native_decide`).
   - Add `CertArithSound`, `CertLoops`, `CertTotal`, `TriangleFlow`, `CertFlow`, `CertCand`, `CertLeaf` to `FejesToth.lean` as soon as they compile.
2. **Write & Compile `FejesToth/CyclicProof.lean`**:
   - Combine `FejesToth.CertLeaf`, `FejesToth.Certs.Cover`, `FejesToth.KernelContinuity`, `FejesToth.ClusterProof` (if needed), and compactness of `(S^2)^3` to prove:
     ```lean
     theorem cyclic_inequality : CyclicInequality
     ```
   - Verify `lake build FejesToth.CyclicProof` (0 errors, 0 `sorry`, 0 `native_decide`).
3. **Write & Compile `FejesToth/Solution.lean`**:
   - Import `FejesToth.Master`, `FejesToth.CyclicProof`, `FejesToth.EqualityMeasures`, `FejesToth.Dim2`.
   - Prove and export:
     ```lean
     theorem target_proof : TargetProp := targetProp_of_cyclic cyclic_inequality
     theorem target_integral_bound : TargetIntegralBound := integral_bound_of_kernel_cyclic cyclic_inequality
     ```
   - Ensure `FejesToth.lean` imports `FejesToth.Solution` (plus `FejesToth.CertChecker`, `FejesToth.Certs.Cover`, and all soundness modules).
4. **Full Zero-Trust Verification**:
   - Run `lake build FejesToth` (must exit 0 with 0 errors and 0 `sorry`).
   - Verify `FejesToth/Statement.lean` SHA256 is unchanged (`801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`).
   - Run `#print axioms FejesToth.target_proof`, `#print axioms FejesToth.target_integral_bound`, `#print axioms FejesToth.optimal_measure_classification`, and `#print axioms FejesToth.targetIntegralDim2`: ALL must depend ONLY on `{propext, Classical.choice, Quot.sound}`!
   - Inspect and run `D:\python\python.exe scripts\audit_lean.py --mode full` (or check its exact CLI flags / `--strict-lint` and ensure FULL PASS).
   - Write `workspace/step9_report.md` and `workspace/step9_verdict.json` with exact build output, axioms, SHA256, and audit verdict.

## 4. Non-Negotiable Red Lines
- **NEVER** modify `FejesToth/Statement.lean`.
- **ZERO** `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` in proof-critical paths, or custom `axiom` anywhere in `FejesToth/`.
- **NEVER** touch `C:` or `D:\AutoMath\recht_re4`.
