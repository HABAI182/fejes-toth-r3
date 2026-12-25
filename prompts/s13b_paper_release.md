You are an expert Lean 4 mathematician and publication engineer working in `D:\AutoMath\fejes_toth`.
Use 100% pure English in all code, comments, LaTeX, README, and output.

## Mission (Step 13b — Final Overleaf/Zenodo Paper & README Release for `fejes-toth-r3`)

Part 1 of Step 13 is ALREADY COMPLETE AND BUILT (`lake build FejesToth.NoGoDim4 FejesToth.AuditExtras` passed with exit 0, 0 forbidden tokens!):
- `FejesToth/NoGoDim4/Gap.lean`: proves `FejesToth.NoGo.no_three_point_kernel_gap` (strict positive gap $\varepsilon_d > 0$ for every $d \ge 4$) and `FejesToth.NoGo.no_three_point_kernel_any` (measurability-free no-go for every $d \ge 4$).
- `FejesToth/AuditExtras.lean`: proves `FejesToth.isFrameMixture_of_decomposes`, `FejesToth.dim2_sharp`, and `FejesToth.floor_attained`.

DO NOT modify `FejesToth/Statement.lean` (SHA256 MUST stay `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`), `FejesToth/CertChecker.lean`, or `FejesToth/Certs/*`!

### Step 1: Quick Independent Audit of New/Modified Lean Files (~2 min)
1. Run `#print axioms` on:
   - `FejesToth.NoGo.no_three_point_kernel_gap`
   - `FejesToth.NoGo.no_three_point_kernel_any`
   - `FejesToth.NoGo.no_three_point_kernel`
   - `FejesToth.NoGo.three_point_kernel_iff`
   - `FejesToth.isFrameMixture_of_decomposes`
   - `FejesToth.dim2_sharp`
   - `FejesToth.floor_attained`
   Confirm ALL depend ONLY on `[propext, Classical.choice, Quot.sound]`.
2. Run `lake env leanchecker` ONE module per process on: `FejesToth.AuditExtras`, `FejesToth.NoGoDim4.Gap`, `FejesToth.NoGoDim4.Main`, `FejesToth.NoGoDim4.Assembly`, `FejesToth.NoGoDim4.Averaging`, `FejesToth.NoGoDim4.Identities`, `FejesToth.NoGoDim4.Radial` — confirm 7/7 PASS!
3. Also verify `#print` with full names on `FejesToth.TargetProp`, `FejesToth.IsFrameMixture`, `FejesToth.NoGo.IsThreePointKernel`, `FejesToth.Discrete.target_discrete_large_M`, `FejesToth.Discrete.target_discrete_pairs_large_M` (per Channel Q's checklist!).

### Step 2: Update `paper/fejes_toth_r3.tex` (100% Overleaf-Ready for Zenodo DOI!)
Read `paper/fejes_toth_r3.tex`, `workspace/duet_chanN_next_flagship.md` (Part 1 web-verified bibliography), and `workspace/duet_chanQ_zero_trust_lean_audit.md` (exact wording precautions!).

Update `paper/fejes_toth_r3.tex` so that uploading THIS SINGLE `.tex` FILE to Overleaf compiles cleanly to a publication-grade PDF on the first click:
1. **Author & Metadata (ZERO Placeholders!)**:
   - Author: `Bailian He`
   - Affiliation: `Zhejiang University`
   - Email: `hebailian@zju.edu.cn`
   - Date: `December 2026`
   - Repository: `\url{https://github.com/HABAI182/fejes-toth-r3}`
   - Remove ALL placeholder tokens (`[AUTHOR]`, `[AFFILIATION]`, `[EMAIL]`, `[DOI]`, `[LICENSE]`, `[CITATION TO VERIFY]`, `TODO`, `TBD`, `PLACEHOLDER`, `FIXME`).
2. **All Four Lean-Verified Main Theorems (100% Channel-Q-Compliant Precision Wording!)**:
   - **Theorem 1 (Integral Bound & $3 \mid M$ Discrete Conjecture in $\mathbb{R}^3$, plus $\mathbb{R}^2$ sharpness)**: `target_integral_bound`, `target_proof`, `targetIntegralDim2`, `dim2_sharp`. Explicitly state: settles the integral form for ALL Borel probability measures on $S^2$, the exact discrete conjecture whenever $3 \mid M$, and holds up to additive $\pi/6$ (unordered pairs) for all $M$.
   - **Theorem 2 (Complete Classification of Optimal Measures)**: `optimal_measure_classification`, `IsFrameMixture.decomposition`, `isFrameMixture_of_decomposes`. Explicitly state: equality holds iff, **as a measure on lines (on symmetric Borel sets)**, $\mu = \frac{1}{3}\delta_{\pm e} + \frac{2}{3}\nu$ with $\nu$ supported on $e^\perp$ and invariant under a quarter-turn about $e$. Explicitly note optimal measures and discrete maximizers are NOT unique (e.g., $M = 6$ pole twice + 4 equiangular lines on $e^\perp$).
   - **Theorem 3 (Asymptotic Discrete Bound for All Large $M$ & Exact Special Families)**: `target_discrete_large_M`, `target_discrete_pairs_large_M`, `floor_attained`, `three_circles`, `three_circles_frame`, `three_circles_pairs`, `axis_equator`. Explicitly note $M_0$ is non-effective (compactness argument); combined with Ben-Av–Chen–Goldberger–Okoudjou (arXiv:2612.31643, $M \le 7$), only the finite range $8 \le M < M_0$ with $3 \nmid M$ remains open! Summarize the Lean proof architecture (`FejesToth.DiscreteAsymptotic`: 38 modules, compactness + optimal classification + uniform near-set reduction + non-cross Case I + near-frame Case II).
   - **Theorem 4 (Unconditional $d \ge 4$ Three-Point No-Go Dichotomy, Strict Gap & Measurability-Free No-Go)**: `no_three_point_kernel`, `three_point_kernel_iff`, `no_three_point_kernel_gap`, `no_three_point_kernel_any`. Explicitly state: for $d \ge 3$, an exact three-point PSD kernel exists iff $d = 3$; for every $d \ge 4$ there is a strict positive gap $\varepsilon_d > 0$ blocking approximate Borel kernels at $C_d + \varepsilon_d$, and even without measurability no exact three-point kernel exists at $C_d$. Clearly state scope: this rules out the three-point PSD certificate method for $d \ge 4$ without deciding the $d \ge 4$ conjecture itself. Summarize the exact certificate (10 triples, $Y_0, Y_\pi$, $O(d)$ Haar averaging avoiding Gleason, Funk–Hecke/Legendre with Laplace tail $m \ge 1598$, negative value at $d = 4$ and negative slope).
3. **100% Web-Verified Embedded `thebibliography`**:
   - Use ONLY Channel N's verified exact citations (`FejesToth1959`, `FodorVighZarnocz2016`, `BachocVallentin2008`, `BilykDai2019`, `BilykMatzke2019`, `BGMPV2021`, `LimMcCannFT2021`, `LimMcCannPTRF2022`, `BFGMPV2022`, `BGMPVframe2022`, `BenAvChenGoldbergerOkoudjou2026`). Every `\cite` must exist and every `\bibitem` must be cited!
   - Keep ALL 189 exact `V, C, R` integers matching `Kernel.lean` intact!
   - Use ONLY standard Overleaf-safe LaTeX packages (`amsmath, amssymb, amsthm, mathtools, booktabs, hyperref, geometry, microtype, enumitem`). NO external `.bib` or image files required!
4. **Accurate Lean 4 Module Inventory & Verification Summary**:
   - Exact current module counts across core `FejesToth/` (106 + `AuditExtras.lean`), `NoGoDim4/` (28 modules), and `DiscreteAsymptotic/` (38 modules), exact total files, `leanchecker` counts, and standard axioms `[propext, Classical.choice, Quot.sound]`.

### Step 3: Update `README.md` & `src/check_fejes_toth_paper.py` -> 100% PASS
1. Update `README.md` to match the final verified repository (all 4 theorem pillars, author `Bailian He, Zhejiang University, hebailian@zju.edu.cn`, exact module counts, exact reproduction commands, zero placeholders).
2. Update `src/check_fejes_toth_paper.py` to check:
   - Exact module counts across ALL directories (core + `AuditExtras` + `NoGoDim4` + `DiscreteAsymptotic`),
   - All 189 `V, C, R` integers match `Kernel.lean`,
   - Every Lean constant/module named in the paper exists in the source tree,
   - Zero unresolved placeholder strings (`[CITATION`, `TODO`, `TBD`, `PLACEHOLDER`, `FIXME`, `[AUTHOR`, `[EMAIL`, `[AFFILIATION`, `[DOI`, `[LICENSE`) in `paper/fejes_toth_r3.tex` and `README.md`,
   - Every `\cite{...}` resolves to a `\bibitem{...}` and every `\bibitem` is cited,
   - Balanced LaTeX environments and braces, 100% KaTeX formula validation (0 errors),
   - All damaged-copy negative controls caught!
3. Run `D:\python\python.exe src\check_fejes_toth_paper.py` and confirm **100% PASS (0 failures)**!
4. Write `workspace/step13_release_report.md` and `workspace/step13_release_verdict.json`.
