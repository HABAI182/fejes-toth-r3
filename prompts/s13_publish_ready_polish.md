You are an expert Lean 4 (v4.36.0) mathematician, mathematical expositor, and publication engineer working in `D:\AutoMath\fejes_toth`.
Use 100% pure English in all code, comments, LaTeX, README, and output.

## Mission (Step 13 — Final Publication Polish & Overleaf/Zenodo Release Packaging for `fejes-toth-r3`)

We now have THREE complete, zero-sorry, `leanchecker`-verified Lean 4 pillars in this repository:
1. **Core $\mathbb{R}^3$ Theorem + Optimal Measure Classification** (106 core modules, `FejesToth/Statement.lean` FROZEN at SHA256 `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`, `FejesToth/Solution.lean`).
2. **Unconditional $d \ge 4$ Three-Point No-Go Dichotomy** (`FejesToth/NoGoDim4.lean` + `FejesToth/NoGoDim4/`, 27 modules).
3. **Unconditional Asymptotic Discrete Theorem for ALL $M \ge M_0$** (`FejesToth/DiscreteAsymptotic.lean` + `FejesToth/DiscreteAsymptotic/`, 38 modules, proving `target_discrete_large_M`, `target_discrete_pairs_large_M`, `three_circles`, `three_circles_pairs`, `axis_equator`).

Read these three audit/reference files in `workspace/` before editing anything:
- `workspace/duet_chanQ_zero_trust_lean_audit.md` and `workspace/duet_chanQ_lean_audit/unpacked/` (`Audit.lean`, `Audit2.lean`, `Audit3.lean`, `README.txt`) — our independent zero-trust hostile Lean audit!
- `workspace/duet_chanN_next_flagship.md` (Part 1: web-verified exact bibliography for all references!).
- `paper/fejes_toth_r3.tex`, `README.md`, and `src/check_fejes_toth_paper.py`.

## Hard Safety Rules (Non-Negotiable)
- **DO NOT MODIFY** `FejesToth/Statement.lean` (SHA256 MUST stay `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`!), `FejesToth/CertChecker.lean`, or `FejesToth/Certs/*` (already cached; NEVER rebuild `FejesToth.Certs.*` shards!).
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` in any `.lean` file.
- ONLY `[propext, Classical.choice, Quot.sound]` across all exported theorems.
- Every new/modified Lean module MUST pass `lake build <mod>` (0 errors, 0 project warnings) AND `lake env leanchecker <mod>` one module per process!

---

## Part 1: Channel Q's Surgical Lean 4 Upgrades (High Value, Fast)

1. **Strict Gap Theorem in `FejesToth/NoGoDim4/` (`Gap.lean`, re-exported by `FejesToth/NoGoDim4.lean`)**:
   - Prove unconditionally for every `d ≥ 4`:
     ```lean
     theorem no_three_point_kernel_gap (d : ℕ) (hd : 4 ≤ d) :
         ∃ ε : ℝ, 0 < ε ∧ ¬ ∃ K : Sp d → Sp d → Sp d → ℝ,
           Measurable (fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) ∧
           (∀ x, IsPSDKernel (K x)) ∧
           ∀ x y z, K x y z + K y x z + K z x y ≤
             3 * (Cd d + ε) - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
               lineAngle (y : EuclideanSpace ℝ (Fin d)) z - lineAngle (x : EuclideanSpace ℝ (Fin d)) z
     ```
     AND the measurability-free corollary (see Channel Q's `nogo_any_iff_gap` in `workspace/duet_chanQ_lean_audit/unpacked/`!):
     ```lean
     theorem no_three_point_kernel_any (d : ℕ) (hd : 4 ≤ d) :
         ¬ ∃ K : Sp d → Sp d → Sp d → ℝ,
           (∀ x, IsPSDKernel (K x)) ∧
           ∀ x y z, K x y z + K y x z + K z x y ≤
             3 * Cd d - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
               lineAngle (y : EuclideanSpace ℝ (Fin d)) z - lineAngle (x : EuclideanSpace ℝ (Fin d)) z
     ```
     (Note: our `NoGoDim4` certificate ALREADY has a strictly negative numerical gap `value(d=4) < 0` and strictly negative slope `< 0`! Use that strict margin directly — or if averaging approximate kernels at `C_d + ε` gives the clean perturbation bound on the finite certificate, prove `no_three_point_kernel_gap` cleanly without any `sorry`! Even if `ε_d` is obtained by compactness/perturbation or explicit rational margin from the existing strict inequality in `Assembly.lean`, make sure it is 100% unconditional and uses ONLY `[propext, Classical.choice, Quot.sound]`!)
2. **Audit Polish Helpers (`FejesToth/AuditExtras.lean`)**:
   - Create a small standalone module `FejesToth/AuditExtras.lean` (do NOT edit frozen `Statement.lean`!) proving and exporting:
     - `isFrameMixture_of_decomposes` (the exact converse to `IsFrameMixture.decomposition` on symmetric Borel sets, adapting Channel Q's `Audit*.lean`!)
     - `dim2_sharp` (attaining `π / 4` in `ℝ²`, proving `TargetIntegralDim2` is sharp!)
     - `floor_attained` (for every `M`, copies of an orthonormal frame attain `π * ⌊M² / 3⌋` ordered sum and `(π / 2) * ⌊M² / 3⌋` unordered sum, proving `target_discrete_large_M` is sharp!).
   - Build `FejesToth.NoGoDim4` and `FejesToth.AuditExtras`, verify `#print axioms`, and run `lake env leanchecker` on every new/modified module!

---

## Part 2: Publication-Grade Update of `paper/fejes_toth_r3.tex` (100% Overleaf-Ready for Zenodo DOI!)

Update `paper/fejes_toth_r3.tex` so that uploading this **SINGLE `.tex` file** to Overleaf compiles cleanly to a publication-grade PDF on the first click with ZERO missing files, ZERO placeholders, and ZERO overclaims:

1. **Author & Metadata (ZERO Placeholders!)**:
   - Author: `Bailian He`
   - Affiliation: `Zhejiang University`
   - Email: `hebailian@zju.edu.cn`
   - Code repository: `\url{https://github.com/HABAI182/fejes-toth-r3}`
   - License / Date: December 2026 (remove ALL `[AUTHOR]`, `[AFFILIATION]`, `[EMAIL]`, `[DOI]`, `[LICENSE]`, `[CITATION TO VERIFY]`, `TODO`, `TBD`, `PLACEHOLDER` strings completely!).
2. **Complete, Accurate Scientific Scope (Strictly Following Channel Q's Precision Wording!)**:
   - Abstract & Main Theorems clearly state ALL verified Lean 4 results with 100% precision:
     1. **Theorem 1 (Integral Bound & $3 \mid M$ Discrete Conjecture in $\mathbb{R}^3$, plus $\mathbb{R}^2$ sharpness)**: For every Borel probability measure $\mu$ on $S^2$, $\iint \theta(x,y)\,d\mu(x)\,d\mu(y) \le \pi/3$ (`target_integral_bound`, `target_proof`), hence $\sum_{1\le i<j\le M} \theta(x_i,x_j) \le \frac{\pi}{6} M^2$ for all $M$ (sharp whenever $3 \mid M$, and within additive $\pi/6$ for all $M$). Also $\pi/4$ in $\mathbb{R}^2$ (`targetIntegralDim2`, sharp via `dim2_sharp`).
     2. **Theorem 2 (Complete Classification of Optimal Measures)**: Equality $\iint \theta\,d\mu\,d\mu = \pi/3$ holds iff, **as a measure on lines (i.e., on symmetric Borel sets)**, $\mu = \frac{1}{3}\delta_{\pm e} + \frac{2}{3}\nu$ with $\nu$ supported on $e^\perp$ and invariant under a quarter-turn about $e$ (`optimal_measure_classification`, `IsFrameMixture.decomposition`, `isFrameMixture_of_decomposes`). Explicitly note that minimizers are NOT unique (continuous family + non-frame discrete maximizers such as $M = 6$ pole-twice + 4 equiangular equatorial lines).
     3. **Theorem 3 (Asymptotic Discrete Conjecture for All Large $M$ & Exact Special Families)**:
        - Unconditional Lean 4 proof of `target_discrete_large_M` and `target_discrete_pairs_large_M`: there exists $M_0 \in \mathbb{N}$ such that for ALL $M \ge M_0$ (with or without $3 \mid M$), $\sum_{1 \le i < j \le M} \theta(x_i, x_j) \le \frac{\pi}{2}\lfloor M^2/3 \rfloor$ (sharp for every $M$ via `floor_attained`). Explicitly note $M_0$ is non-effective (compactness proof), and combined with Ben-Av–Chen–Goldberger–Okoudjou (arXiv:2612.31643, $M \le 7$), only the finite range $8 \le M < M_0$ with $3 \nmid M$ remains open!
        - Unconditional Lean 4 proofs for ALL $M \ge 1$ on three mutually orthogonal great circles (`three_circles`, `three_circles_frame`, `three_circles_pairs`) and on an axis plus its equator (`axis_equator`).
        - Cleanly summarize the proof architecture of `FejesToth.DiscreteAsymptotic` (weak-* compactness + `optimal_measure_classification` + uniform near-set reduction + non-cross Case I + near-frame Case II).
     4. **Theorem 4 (Unconditional $d \ge 4$ Three-Point No-Go Dichotomy & Strict Gap)**:
        - For $d \ge 3$, an exact jointly Borel three-point PSD kernel at $C_d = \frac{(d-1)\pi}{2d}$ exists **iff $d = 3$** (`no_three_point_kernel`, `three_point_kernel_iff`).
        - **Strict gap & measurability-free no-go** (`no_three_point_kernel_gap`, `no_three_point_kernel_any`): for every $d \ge 4$, there exists $\varepsilon_d > 0$ such that no Borel three-point PSD kernel achieves $C_d + \varepsilon_d$, and no arbitrary (even non-measurable) three-point PSD kernel achieves $C_d$. Clearly state scope: this rules out the three-point PSD certificate method for $d \ge 4$ without deciding the $d \ge 4$ conjecture itself.
        - Cleanly describe the exact certificate (10 line triples + $2\times 2$ integer matrices $Y_0, Y_\pi$, Haar averaging over $O(d)$ eliminating Gleason's theorem, Funk–Hecke/Legendre expansion with Laplace tail from $m \ge 1598$, negative value at $d = 4$ and negative slope in $d$).
   - **Self-contained Overleaf LaTeX**:
     - Use ONLY standard TeX Live / Overleaf packages (`amsmath, amssymb, amsthm, mathtools, booktabs, hyperref, geometry, microtype, enumitem`).
     - Embed the complete, 100% Channel-N-verified `thebibliography` right inside `paper/fejes_toth_r3.tex` (`FejesToth1959`, `FodorVighZarnocz2016`, `BachocVallentin2008`, `BilykDai2019`, `BilykMatzke2019`, `BGMPV2021`, `LimMcCann2021` or `LimMcCannFT2021`, `LimMcCannPTRF2022`, `BFGMPV2022`, `BGMPVframe2022`, `BenAvChenGoldbergerOkoudjou2026`). Double-check that EVERY `\cite{...}` key exists in `thebibliography` and EVERY `\bibitem` is cited (no undefined or unused refs)!
     - Include an accurate, complete Lean 4 module inventory table and verification summary matching exact current file counts, `leanchecker` counts, and axiom audit results!

---

## Part 3: Update `README.md` & `src/check_fejes_toth_paper.py` -> 100% PASS

1. Update `README.md` with the exact same verified results, author (`Bailian He, Zhejiang University, hebailian@zju.edu.cn`), module counts, and exact reproduction commands (`lake build`, `leanchecker`, `#print axioms`, `src/check_fejes_toth_paper.py`).
2. Update `src/check_fejes_toth_paper.py` so it verifies ALL sections of `paper/fejes_toth_r3.tex` and `README.md`:
   - Exact module counts across ALL directories (`FejesToth/` core + `NoGoDim4/` + `DiscreteAsymptotic/` + `AuditExtras.lean`),
   - Every Lean identifier named in the paper exists and type-checks,
   - All 189 `V, C, R` integers match `Kernel.lean`,
   - Every `\cite{...}` resolves to a `\bibitem{...}` and ZERO placeholder tokens (`[CITATION`, `TODO`, `TBD`, `PLACEHOLDER`, `[AUTHOR`, `[EMAIL`, `[AFFILIATION`, `[DOI`, `[LICENSE`) remain in `paper/fejes_toth_r3.tex` or `README.md`,
   - Balanced LaTeX environments/braces and 100% KaTeX formula check (0 errors),
   - All negative controls pass!
3. Run `D:\python\python.exe src\check_fejes_toth_paper.py` and verify **100% PASS (0 failures)**!
4. Write a concise final release summary to `workspace/step13_release_report.md` and `workspace/step13_release_verdict.json`.
