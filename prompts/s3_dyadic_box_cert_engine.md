# Fejes Tóth Step 3: Pure-Integer Dyadic Box-Certificate Engine & Exact Lookup-Table Enclosures for Fast Lean 4 `decide +kernel`

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\fejes_toth` (NEVER touch `D:\AutoMath\recht_re4`!).
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `s2_lean4_foundation_and_psd` is currently the SOLE owner of `lake` and `FejesToth/`.
  - You own ONLY `src/s3_*`, `workspace/s3_*`, `workspace/step3_*`.
  - **DO NOT run `lake` or touch any `.lean` files inside `FejesToth/`!** Pure Python / C++ (`MSVC 14.44` already on this machine!) certificate design, generation, and exact integer verification only.
  - Read-only inputs: `workspace/step1_inner_shell_referee_report.md`, `workspace/step1_verdict.json`, `src/s1_*`, `duet_verifier/proof/`.

## Breakthrough Starting Point from Step 1
Step 1 independently audited ALL 14 shell regions + exterior (`PASS` / wording-only `PASS_WITH_REPAIR`, 0 math flaws), built a library-free verifier (`src/s1_native`), and compressed the proof tree **125×** from `8,914,792` boxes down to **`75,577` leaves at 24-bit precision** (with Regions 5, 6, 8, 9, 10 taking ONLY `1 + 1 + 23 + 25 + 49 = 99` leaves total!).
Step 1 identified the ONLY bottleneck for Lean 4 `decide +kernel`:
- Currently ~4,100 interval mul/div ops per leaf, with **78% inside elementary trig enclosures (`sin`, `cos`, `asin`, `atan`)**, AND chart endpoints (`a0, w0, r0, ...`) were still 53-bit doubles instead of clean rationals/dyadics.

## Mission: Build the 100% Pure-Integer, Lean-4-Ready Certificate Engine!
1. **Clean Dyadic Endpoints & Units of `h = pi / 8`**:
   - Convert ALL region boundaries (`w0`, `w1`, `a0`, `ac`, `al`, `r0`, `s0`, `q0`, `xf`) into **exact small dyadic multiples of `h = pi / 8` or exact small dyadic rationals** (e.g. `k / 2^6`), and verify **EXACT coverage** of all legal triples in `[0, pi/2]^3` (for both types `+` and `-`) with ZERO holes (analytic proof + boundary test)!
2. **Once-Proved Dyadic Lookup Tables for `sin`, `cos`, `sqrt`, `asin`, `atan` (Eliminating the 78% Trig Bottleneck!)**:
   - Design compact, 100%-sound **piecewise-linear or piecewise-quadratic dyadic-integer lookup tables** for `sin(t)`, `cos(t)`, `asin(t)`, `atan(t)`, `sqrt(t)` (e.g., 256 or 512 uniform dyadic intervals on `[0, pi/2]` or `[0, 1]`, with exact integer Taylor remainder error bounds — each table entry is simply `(c0, c1, err)` in fixed-point `Int` with scale `2^B`, e.g., `B = 26` or `B = 28`!).
   - **CRITICAL FOR LEAN 4**: Every table entry `(c0, c1, err)` must be **provably sound via an elementary low-degree Taylor inequality in Mathlib** (e.g. `|sin(x) - (sin(x_k) + cos(x_k)(x - x_k) - (1/2)sin(x_k)(x - x_k)^2)| <= (1/6)|x - x_k|^3`), AND the table lookup itself costs only **2–4 integer multiplications per trig call** instead of a degree-9 Taylor sum — a **5–10× speedup inside Lean 4 `decide +kernel`**!!
   - Independently verify EVERY single entry of every lookup table against 100-digit `mpmath.iv` with strict outward margin (`0` violations)!
3. **Export Complete Compact Pure-Integer Certificate Trees (All 14 Regions + Exterior `+`/`-`)**:
   - Using `src/s1_native` (or a clean C++ generator `src/s3_gen_certs.cpp` compiled with MSVC 14.44, matching the EXACT pure-integer fixed-point `Int` arithmetic and lookup tables from Task 2!), generate the complete, minimal, **100% exact pure-integer dyadic certificate trees** covering ALL 14 shell regions + exterior `+`/`-`:
     - Save compact per-region certificate files in `workspace/s3_certs/` (`reg05.json`, `reg06.json`, `reg08.json`, `reg09.json`, `reg10.json`, ..., `ext_pos.json`, `ext_neg.json` — binary/compact integer list format!).
     - Optimize split heuristics (and check whether tighter mean-value or 2nd-order lookup tables reduce the total leaf count even further below `75,577`, e.g., toward `30,000–50,000` leaves!).
4. **1-to-1 Pure-Integer Lean-Mirror Verifier (`src/s3_int_mirror_verify.py`, Stdlib Only, ZERO Floats!)**:
   - Write a **clean, minimal, 100% pure-integer (`int` ONLY — NO `float`, NO `math.sin`, NO `numpy`, ONLY `+`, `-`, `*`, `//`, `>>`, `min`, `max`!)** Python verifier mirroring the EXACT checker function we will write in Lean 4!
   - Run it on:
     - **100% of the small regions (`5, 6, 8, 9, 10, 11, 12` — < 250 leaves!)**, AND
     - **100% of ALL exported leaves across ALL 14 regions + exterior** (using multiprocessing across our 30 cores if Python needs ~10–30s, or report exact full-tree runtime AND exact ops/leaf!),
     - Confirm **0 uncleared leaves** AND confirm negative controls (perturbing a leaf bound or breaking a table entry fails!).
   - Report exact **ops per leaf**, **total leaf count**, **total file size**, and **exact Lean 4 module sharding blueprint** (e.g., how many `.lean` files to split the leaves into so `lake build` compiles cleanly in parallel with `LEAN_NUM_THREADS=8` and `AUTOMATH_LEAN_MEMORY_MB=4096`)!

## Deliverables
1. `src/s3_*` (C++ cert generator + lookup-table builder + 100%-pure-`int` stdlib mirror verifier `src/s3_int_mirror_verify.py`, all executed, exit 0)
2. Exported pure-`Int` dyadic certificate files in `workspace/s3_certs/` + lookup tables in `workspace/s3_trig_tables.json`
3. Concise factual report `workspace/step3_report.md` and `workspace/step3_verdict.json`. Do NOT touch `FejesToth/` or run `lake`.
