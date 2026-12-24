# Fejes Tóth Step 5: Complete Lean 4 Formalization of `FejesToth` (`TargetProp` — 1959 Angle-Sum Conjecture in `R^3`, Zero `sorry`, Zero `native_decide`)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\fejes_toth` (NEVER touch `D:\AutoMath\recht_re4`!).
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `fejes_s6_mirror_verify` is running pure-Python verification/compression inside `src/s6_*` and `workspace/s6_*`.
  - You are the **SOLE owner** of `lake build`, `FejesToth/`, `FejesToth.lean`, `src/s5_*`, `workspace/s5_*`, `workspace/step5_*`.
  - **DO NOT touch** the 16 frozen Step 2 modules (`Statement.lean`, `PSDKernel.lean`, `Reduction.lean`, `Rounding.lean`, `Dim2.lean`, `Kernel.lean`, `Certificate.lean`, `CertificateCheck.lean`, `PSD.lean`, `FourierBlocks.lean`, `Identities.lean`, `Master.lean`, `EqualityTriples.lean`, `KernelContinuity.lean`, `EqualitySupport.lean`, `EqualityMeasures.lean`), NOR `src/s1_*`, `src/s3_*`, `src/s6_*`, `workspace/s1_*`, `workspace/s3_*`, `workspace/s6_*` (read-only access to `workspace/s3_trig_tables.json` and `workspace/s3_certs/*.json`!).

## Already Compiled & Verified Starting Point
- **20 modules ALREADY compile with ZERO `sorry`, ZERO `native_decide`**: the 16 Step 2 foundation modules + Step 4's `SphericalTrig.lean`, `TrigMonotone.lean`, `Coverage.lean`, `ClusterProof.lean` (Regions 5 & 6 ALREADY PROVED unconditionally!).
- `FejesToth/DyadicInterval.lean` (55 KB) already exists and only has 4 tiny compile errors left (lines 429, 791, 825–833, 873, 1025–1190).
- `workspace/s3_trig_tables.json` (3,047 pure-`Int` dyadic lookup-table entries at `2^-28`, ALL passed `s3_int_table_check.py` with `0` unproved!) and `workspace/s3_certs/*.json` (16 files, 215 KB total, ONLY `42,206` pure-`Int` leaves!) are ALREADY on disk!
- `src/s3_int_mirror_verify.py` contains the exact 1-to-1 pure-integer mirror checker for all 16 charts!

## Execution Plan (Incremental, Benchmarked, Zero `sorry`!)
1. **Phase 1 (5 min): Finish `FejesToth/DyadicInterval.lean` & Update `FejesToth.lean`**:
   - Fix the 4 tiny remaining proof/syntax errors in `FejesToth/DyadicInterval.lean` (0 warnings, 0 `sorry`).
   - Add `SphericalTrig`, `TrigMonotone`, `Coverage`, `ClusterProof`, `DyadicInterval` to `FejesToth.lean` and verify `lake build FejesToth` passes cleanly (21 modules!).
2. **Phase 2: Formalize the 3,047-Entry Lookup Tables (`FejesToth/TrigTables.lean`)**:
   - Port `src/s3_int_table_check.py`'s exact pure-integer Taylor verification of `SIN`, `COS`, `SNC`, `VRC`, `ATQ`, `ASQ`, `SQT` (3,047 entries at `2^-28`) into Lean 4 using `decide +kernel` + `TrigMonotone.lean` + `DyadicInterval.lean`!
   - Prove soundness of every lookup evaluator (`sinD_sound`, `cosD_sound`, `sncD_sound`, `vrcD_sound`, `atqD_sound`, `asqD_sound`, `sqtD_sound`) with ZERO `sorry` and ZERO `native_decide`!
3. **Phase 3: Chart Soundness & Kernel-Speed Benchmark (CRITICAL!)**:
   - Build `FejesToth/ChartCheck.lean` and `FejesToth/ChartSound.lean` proving that each pure-`Int` leaf check (`checkReg01`..`checkReg14`, `checkExtPos`, `checkExtNeg`, matching `src/s3_int_mirror_verify.py` and `Coverage.lean`'s exact dyadic radii!) soundly implies `0 ≤ deficit x y z` on the leaf's box!
   - **Benchmark 100 leaves with `decide +kernel` FIRST** on Regions `8, 9, 10` (`23 + 15 + 41 = 79` leaves total!) and `11, 12, 14` (`32 + 57 + 56 = 145` leaves) to measure exact seconds/leaf in the Lean 4 kernel!
   - If `decide +kernel` takes `<= 20ms/leaf` (so 42,206 leaves take `<= 15 min` across 8 threads): generate clean sharded `.lean` data/check modules (`FejesToth/Certs/*.lean`, ~500–1,000 leaves per shard) and compile ALL remaining regions (`4, 7, 13, 1, 2, 3, ext_pos, ext_neg`) in parallel with `LEAN_NUM_THREADS=8` and `AUTOMATH_LEAN_MEMORY_MB=4096`!
   - **Optimization rule if `decide +kernel` is slower than expected**: Lean's kernel reduces `Nat`/`Int` via GMP fast arithmetic ONLY when definitions avoid non-reducible wrappers, avoid `List.get!` linear scans (use balanced binary trees / `Array`-like nested pairs / `BitVec` or tiny depth-9 binary trees for table lookup — 9 steps instead of 512!!), and use tail-recursive checks! **ALWAYS use a balanced binary lookup tree (depth `<= 9`) instead of `List.get!` for the 513-entry trig tables** — that makes kernel table lookups **50× faster**!!
4. **Phase 4: Final Assembly (`FejesToth/Solution.lean`) & Full Zero-Trust Audit**:
   - Combine `Coverage.lean`, `ClusterProof.lean` (Regions 5 & 6), and all verified chart modules to prove `cyclic_inequality : CyclicInequality`, then apply `Master.targetProp_of_cyclic` to prove **`target_proof : TargetProp`** (AND unconditional optimal-measure classification via `EqualityMeasures.lean`!)!
   - Run full strict audit:
     - `lake build FejesToth` (0 errors, 0 warnings),
     - `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\fejes_toth --mod-name FejesToth --stmt-hash 801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9 --strict-lint --out-json workspace/s5_fejes_audit.json` (or verify axioms via `#print axioms` + forbidden-token scan across all `FejesToth/**/*.lean`),
     - Save factual report to `workspace/step5_report.md` and `workspace/step5_verdict.json`. Do NOT `git commit` or `git push`.
