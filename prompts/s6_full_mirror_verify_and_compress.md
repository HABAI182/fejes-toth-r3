# Fejes Tóth Step 6: Full-Tree Pure-Integer Mirror Verification, Negative Controls & Further Leaf/Op Compression

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\fejes_toth` (NEVER touch `D:\AutoMath\recht_re4`!).
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `fejes_s5_lean4_close_proof` is the SOLE owner of `lake` and `FejesToth/`.
  - You own ONLY `src/s6_*`, `workspace/s6_*`, `workspace/step6_*`.
  - **DO NOT run `lake` or touch any `.lean` files, `FejesToth/`, `lakefile.*`, or `.lake/`!**
  - Read-only inputs: `src/s3_*`, `workspace/s3_certs/`, `workspace/s3_trig_tables.json`.

## Mission
Step 3 generated `42,206` pure-`Int` leaves across 16 certificate files (`workspace/s3_certs/`, 215 KB total) and passed `s3_table_audit.py`, `s3_int_table_check.py`, and `s3_leaf_audit.py`, but hit the 5h quota cap right before running its full-tree pure-integer mirror verifier (`src/s3_int_mirror_verify.py`) and negative-control suite!

1. **Mission 1 — Complete Full-Tree Pure-Integer Audit (All 42,206 Leaves!)**:
   - Run `src/s3_int_mirror_verify.py`, `src/s3_bitexact_audit.py`, `src/s3_containment_audit.py`, `src/s3_coverage_audit.py`, and `src/s3_negative_controls.py` (using multiprocessing across our 30 cores if `s3_int_mirror_verify.py` is single-threaded — write a thin wrapper `src/s6_run_all_audits.py` without modifying `src/s3_*`!).
   - Verify **100% of all 42,206 leaves pass with ZERO uncleared leaves**, ZERO floats, ZERO libm calls, exact bit-for-bit agreement with `s3_native`, AND all negative controls rejected!
   - If ANY bug or failure turns up in `src/s3_int_mirror_verify.py` or any of the 16 cert files, report it loudly and produce a clean repaired certificate set in `workspace/s6_certs/`!
2. **Mission 2 — Can We Compress `42,206` Leaves Even Further (Toward `10,000–20,000` Leaves for Blazing-Fast Lean 4 `decide +kernel`)?**:
   - Notice `ext_pos` (`14,032` leaves), `reg01` (`6,119`), `reg03` (`4,817`), `ext_neg` (`5,029`), `reg02` (`4,433`) make up **82%** of all 42,206 leaves!
   - Investigate in `src/s6_compress_study.py` / C++ (MSVC 14.44) whether tuning split-axis selection (splitting along the coordinate with largest sensitivity `|df/dx_i| * width_i` instead of round-robin/longest-edge!), or slightly larger shell radii, or tighter midpoint/mean-value bounds cuts the total leaf count by another **2×–4×** (e.g., down to `10,000–20,000` leaves!) with the EXACT same 3,047-entry `2^-28` trig tables!
   - If a strictly smaller verified certificate set is achieved (and passes 100% of the exact pure-`int` mirror verifier + coverage + negative controls!), save it cleanly to `workspace/s6_certs/` so Step 5 can switch straight to the even smaller tree!
3. **Report**:
   - Write concise factual summary to `workspace/step6_report.md` and `workspace/step6_verdict.json` (exact pass/fail of every audit script, total leaves, total `Int` ops/leaf, runtime, and whether `workspace/s6_certs/` improves on `workspace/s3_certs/`). Do NOT touch `FejesToth/` or `git`.
