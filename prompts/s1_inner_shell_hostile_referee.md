# Fejes Tóth Step 1: Independent Zero-Trust Hostile Audit of Inner Shell Formulas (`regions.h`) & Local Rigorous Directed-Rounding Verification

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\fejes_toth` (completely independent of `D:\AutoMath\recht_re4` — NEVER touch `recht_re4`!).
- **PARALLEL SAFETY (CRITICAL)**: A sibling worker (`s2_lean4_foundation_and_psd`) is initializing Lean 4 and building `FejesToth/` simultaneously.
  - You own ONLY `src/s1_*`, `workspace/s1_*`, `workspace/step1_*`.
  - **DO NOT run `lake` or touch any `.lean` files, `FejesToth/`, `lakefile.*`, or `.lake/`!**
  - **DO NOT touch** `duet_verifier/` or `duet_referee/` (read-only inputs!).

## Background (Read First!)
We have a newly constructed computer-assisted proof of **L. Fejes Tóth's 1959 Integral Angle-Sum Conjecture in `R^3`** (`iint theta(x, y) dmu(x) dmu(y) <= pi/3`, settling all `3 | M` exact discrete cases + complete classification of all optimal measures):
- Full write-up: `workspace/duet_chanG_complete_proof.md`
- First hostile referee report (by Claude Duet Channel H): `workspace/duet_chanH_hostile_referee.md`
- Complete unpacked verifier archive: `duet_verifier/proof/` (`regions.h`, `ker.h`, `iv.h`, `table.h`, `ext.cpp`, `shell.cpp`, `verify4.py`, `identities.py`, `run_all.sh`)
- Channel H's referee scripts: `duet_referee/ref/` (`myext.cpp`, `psd.py`, `cluster.py`, `cover.cpp`, etc.)

**What Channel H ALREADY verified vs what STILL MUST BE INDEPENDENTLY AUDITED**:
- Channel H independently verified: (1) Kernel well-definedness on `RP^2` + exact PSD of all 27 Fourier blocks in `Q(2 cos(pi/8))`, (2) Cluster inequality (regions 5 & 6) coefficients, (3) Exterior + OUTER HALF of the shell via an independent directed-rounding code (`7,602,178` boxes, `0` uncleared).
- **WHAT REMAINS UN-AUDITED (YOUR CORE MISSION!)**:
  1. **Every single one of the 14 inner-shell region formulas in `duet_verifier/proof/regions.h`** (regions 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14) — Channel H tested them numerically at 11.8M points but did **NOT** symbolically re-prove every single one of the 14 region factorizations and interval enclosures!
  2. **Rigorous local execution on THIS machine (30-core Windows CPU)**: Check whether the padding in `iv.h` (`2^-51` relative + `1e-14` transcendental) is mathematically sound against IEEE-754 + libm worst-case ulp bounds, AND write an **independent, zero-padding-trust, hardware-directed-rounding (or exact rational / `mpmath.iv` / rigorous Taylor polynomial)** verifier that checks ALL 14 inner-shell regions (with halved shell radii `a0=0.05, w0=0.19, X0=0.2, r0=0.02` matching Channel H's `myext.cpp` OR full shell radii!) locally on this machine!

## Concrete Missions
1. **Mission 1 — Line-by-Line Symbolic & Mathematical Hostile Audit of ALL 14 Regions (`regions.h` + `ker.h` + `iv.h`)**:
   - Read `duet_verifier/proof/regions.h`, `ker.h`, `iv.h`, `params.h`, `ext.cpp`, `shell.cpp` in full.
   - For EVERY region `r in {1..14}`:
     - Independently re-derive the exact algebraic/trigonometric factorization of `F` (e.g., `F / (a w)`, `F / a`, `F / rho`, `F / (X_1 X_2)`) from the exact 21-row table and exact identities I1–I5,
     - Check EVERY sign, cell boundary, ridge hull, division guard, corner coordinate transform, and domain overlap!
     - Explicitly verify whether ANY subtle bug, missing ridge, invalid division, or unsound interval bound exists in `regions.h`, `ker.h`, `iv.h`, or `ext.cpp`!
     - If ANY flaw or gap is found, report it brutally honestly AND produce the exact repaired formula + verify the repair!
2. **Mission 2 — Independent Local Execution of the Full 8.9M-Box Verification on This Workstation**:
   - Check what C/C++ compiler toolchain (e.g., MSYS2/MinGW/Visual Studio Build Tools/Python `numba`/Cython/Zig/LLVM/Elan clang + headers) is available on this Windows machine (do NOT install giant packages onto `C:`; if a clean C++ compiler or `numba` is already available or tiny, use it!).
   - Run BOTH:
     - `duet_verifier/proof/identities.py` & `verify4.py` + `duet_referee/ref/psd.py` & `cluster.py`, AND
     - Compile/run the full shell + exterior verification (`shell.cpp` + `ext.cpp` AND Channel H's independent `myext.cpp`) locally if a C++ toolchain is present (or build a fast multi-core Python/`numba` independent interval verifier if no C++ stdlib is installed — report clearly what ran locally!).
3. **Mission 3 — Exact Rational / Lean-4-Ready Box-Certificate Compression Plan**:
   - Remember our ultimate goal is **100% zero-`sorry` Lean 4 formalization** of Fejes Tóth's 1959 integral conjecture in `R^3`!
   - Analyze how many boxes are ACTUALLY needed if we optimize the shell radii / mean-value bounds / rational polynomial enclosures of `sin`, `cos`, `arcsin`, `arctan` (can `8,914,792` boxes be compressed to `< 500,000` or `< 100,000` pure-rational / dyadic-`Int` boxes suitable for Lean 4 `decide +kernel`, OR what is the exact minimal box count per region?).
   - Test this quantitatively in `src/s1_box_compression_analysis.py` so our Lean 4 team knows the exact cleanest path to close the full Lean 4 proof!

## Deliverables
1. `src/s1_*.py` (independent symbolic/exact audit scripts + box-compression analysis, all exit 0)
2. Concise, uncompromising hostile referee report **`workspace/step1_inner_shell_referee_report.md`** and **`workspace/step1_verdict.json`** (per-region verdict `PASS` / `PASS_WITH_REPAIR` / `FAIL` for all 14 regions + `iv.h` + `ker.h` + `ext.cpp` + local execution summary + Lean 4 box-compression roadmap). Do NOT touch `FejesToth/` or run `lake` or `git`.
