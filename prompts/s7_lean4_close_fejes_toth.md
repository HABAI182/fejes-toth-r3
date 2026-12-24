# Step 7: Close `FejesToth/Solution.lean` (`target_proof : TargetProp`) in Lean 4 (Zero `sorry`, Zero `native_decide`)

Working directory: `D:\AutoMath\fejes_toth` (Windows PowerShell, 30 CPU cores, Lean 4 `v4.36.0` / Mathlib `v4.36.0`).
Language requirement: **100% pure English** in all files, comments, logs, and reports.

## 1. Verified Current State (Already Compiled & Committed)
`lake build FejesToth` currently succeeds (5,804 jobs, 0 errors, 0 `sorry`, 0 `native_decide`, only standard axioms `{propext, Classical.choice, Quot.sound}`).
The following 21 modules are already compiled and imported in `FejesToth.lean`:
- `FejesToth.Statement` (**FROZEN**, SHA256 `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9` — **NEVER MODIFY**)
- `FejesToth.PSDKernel`, `Reduction`, `Rounding`, `Dim2`, `Kernel`, `Certificate`, `CertificateCheck`, `PSD`, `FourierBlocks`, `Identities`, `Master` (`targetProp_of_cyclic : CyclicInequality -> TargetProp`)
- `FejesToth.EqualityTriples`, `KernelContinuity`, `EqualitySupport`, `EqualityMeasures` (full optimal-measure classification!)
- `FejesToth.SphericalTrig`, `TrigMonotone`, `Coverage` (full 16-chart coverage of unit-vector triples: 2 exterior + 14 shell regions!), `ClusterProof` (Regions 5 & 6 proved unconditionally!), `DyadicInterval` (`DIv`, arithmetic soundness, `evalTable_sound`, `evalKernelDIv_kernel`, `evalKernelPi_kernel` — just compiled in Step 5!).

## 2. Three Complete Verified Certificate Sets Already on Disk — DO NOT Rebuild C++ Generators!
Step 5 timed out at 3600s after compiling `DyadicInterval.lean` and engineering a super-fast Lean 4 kernel evaluator (`seqI`/`seqN` strict evaluation + bit-packed `Tr.get` lookup trees + bit-packed `Nat` certificate streams, benchmarked at **6.3s per 100-leaf shard** in `workspace/s5_scratch/bench/b_run.lean`).
We ALREADY have three complete, 0-uncleared certificate sets on disk:
1. **`workspace/s3_certs/`** (38,206 leaves across the 16 charts of `Coverage.lean`, pure interval enclosure ONLY — zero slope/calculus/MVT lemmas needed! Uses `workspace/s3_trig_tables.json` 3,047 entries, 100% verified by `src/s3_int_mirror_verify.py` & `src/s3_int_table_check.py`).
2. **`workspace/s6_certs/`** (**15,057 leaves**, 112.8 KB, 7.83M integer mults, 2.54x smaller than `s3_certs`, on the exact same 16 charts of `Coverage.lean` and exact same `workspace/s3_trig_tables.json`; uses centered slopes + multipliers + sine-law slopes + clipping + kernel-node cuts, 100% verified by `src/s6_int_mirror_verify.py` and `workspace/step6_report.md`).
3. **`workspace/s5_scratch/cert/r0.txt .. r9.txt`** (39,339 leaves across 10 boundary-reduced regions `r0..r9`, uses `kind=1` value + `kind=2` directional-derivative monotonicity elimination + `kind=3` cluster, only `sin`/`cos` tables; Lean kernel checker already prototyped in `workspace/s5_scratch/bench/`).

## 3. Your Mandate: Choose the Fastest Clean Path and CLOSE THE PROOF
1. **Quick Architectural Decision (first 5 minutes max — DO NOT build new C++ generators!)**:
   - Evaluate which path gets us to a **100%-complete, zero-`sorry`, zero-`native_decide` `FejesToth/Solution.lean`** fastest and cleanest:
     - **Path A (Recommended if `decide +kernel` speed is fast)**: Reuse our **already-compiled** `Coverage.lean` + `SphericalTrig.lean` + `TrigMonotone.lean` + `ClusterProof.lean` + `DyadicInterval.lean`, combined with Step 5's `seqI`/`seqN` + bit-packed `Tr.get` + bit-packed `Nat` cert stream + 20-30 parallel shard Lean files (`lake build` uses all 30 CPU cores!).
       - Sub-choice A1 (`s3_certs`, 38,206 leaves): ZERO extra slope/calculus soundness proofs (pure interval arithmetic already in `DyadicInterval.lean`!), ~1-3 min wall-clock across 30 cores if ~60ms/leaf.
       - Sub-choice A2 (`s6_certs`, 15,057 leaves): 2.54x fewer leaves (~30-60s wall-clock across 30 cores!), requires only 6 short elementary algebraic/convexity soundness lemmas (`workspace/step6_report.md`).
     - **Path B (`workspace/s5_scratch/cert/r0..r9`, 39,339 leaves)**: Choose Path B ONLY if you are confident you can cleanly prove BOTH the 10-region spherical-triangle decomposition AND the directional-derivative monotonicity elimination (`kind=2`) in Lean 4 faster and cleaner than Path A!
   - Pick ONE path immediately after at most a 2-minute benchmark, and execute it end-to-end without wavering.

2. **Incremental Bankable Milestones (Anti-Timeout Discipline)**:
   - Do NOT leave everything in `workspace/s5_scratch/`. Put every finished, compiling piece directly into `FejesToth/` and import it in `FejesToth.lean` as soon as it compiles!
   - Milestone 1: Formalize and prove soundness of the trig lookup table module (`FejesToth/TrigTables.lean`, checked by `decide +kernel` with zero `sorry`). Verify `lake build FejesToth.TrigTables`.
   - Milestone 2: Formalize the fast kernel certificate checker and prove its soundness theorem connecting `check ... = true` to `0 <= deficit x y z` (e.g. `FejesToth/CertChecker.lean` + `FejesToth/CertSoundness.lean`). Verify `lake build`.
   - Milestone 3: Generate parallel sharded certificate Lean modules (e.g., `FejesToth/Certs/Shard01.lean` ... `ShardNN.lean`, sized so each shard typechecks in ~10-45s via `decide +kernel` and `lake build` compiles them in parallel across all 30 cores!).
   - Milestone 4: Assemble `FejesToth/CyclicProof.lean` (`theorem cyclic_inequality : CyclicInequality`) and `FejesToth/Solution.lean`:
     ```lean
     theorem target_proof : TargetProp := targetProp_of_cyclic cyclic_inequality
     ```
     (Also re-export or verify `optimal_measure_classification` from `EqualityMeasures.lean`.)
   - Milestone 5: Full Zero-Trust Verification:
     - Run `lake build FejesToth` (0 errors, 0 warnings if possible, 0 `sorry`).
     - Verify `Statement.lean` SHA256 is unchanged (`801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`).
     - Run `#print axioms FejesToth.target_proof` (and `FejesToth.optimal_measure_classification` / `FejesToth.targetIntegralDim2`): MUST depend ONLY on `{propext, Classical.choice, Quot.sound}`.
     - Run `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint` (or check its exact CLI flags first) and record its full JSON output.

## 4. Non-Negotiable Quality Red Lines
- **NEVER** modify `FejesToth/Statement.lean`.
- **ZERO** `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` in proof-critical paths, or custom `axiom` anywhere in `FejesToth/`.
- **NEVER** bloat `C:` — keep all temporary files in `D:\AutoMath\fejes_toth\workspace\`.
- Before finishing (or if approaching turn limit), ensure `FejesToth.lean` compiles cleanly (`lake build FejesToth` exit 0) and write `workspace/step7_report.md` and `workspace/step7_verdict.json` summarizing exact status, timing, leaf counts, axioms, and audit results.
