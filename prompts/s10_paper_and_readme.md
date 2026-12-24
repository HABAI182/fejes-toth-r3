# Step 10: Publication-Grade arXiv LaTeX Paper, README, and Automated Consistency Audit for `D:\AutoMath\fejes_toth`

Working directory: `D:\AutoMath\fejes_toth` (Windows PowerShell, Lean 4 `v4.36.0` / Mathlib `v4.36.0`).
Language requirement: **100% pure English** in ALL files, comments, LaTeX, scripts, and reports. Do NOT generate any Chinese files or text.

## 1. Verified Ground Truth (Strictly Stick to Lean 4 Verified Results!)
The repository `D:\AutoMath\fejes_toth` (`https://github.com/HABAI182/fejes-toth-r3`) contains a complete, zero-`sorry`, zero-`native_decide`, `leanchecker`-verified (105/105 modules) Lean 4 formalization of L. Fejes Tóth's 1959 angle-sum conjecture in $\mathbb{R}^3$:
- `FejesToth/Statement.lean` (FROZEN, SHA256 `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`):
  - `TargetIntegralBound`: $\iint_{S^2 \times S^2} \theta(x, y)\, d\mu(x)\, d\mu(y) \le \pi/3$ for every Borel probability measure $\mu$ on $S^2$, where $\theta(x, y) = \arccos|\langle x, y \rangle| \in [0, \pi/2]$.
  - `TargetDiscrete` and `TargetDiscretePairs`: for every $M$ with $3 \mid M$ and unit vectors $x_1, \dots, x_M \in S^2$, $\sum_{i < j} \theta(x_i, x_j) \le \pi M^2 / 6$ (sharp for all $3 \mid M$, and within $\pi/6$ of the discrete conjecture for $3 \nmid M$).
  - `TargetIntegralDim2`: $\iint_{S^1 \times S^1} \theta(x, y)\, d\mu(x)\, d\mu(y) \le \pi/4$.
  - `hypotheses_nonvacuous`: standard orthonormal frame attains equality in both discrete and integral forms.
- `FejesToth/Solution.lean`:
  - `target_proof : TargetProp`
  - `target_integral_bound : TargetIntegralBound`
  - `optimal_measure_classification`: equality $\iint \theta\, d\mu\, d\mu = \pi/3$ holds iff `IsFrameMixture μ`, i.e., $\mu = \frac{1}{3}\delta_e + \frac{2}{3}\nu$ for some $e \in \mathbb{RP}^2$ and a $\pi/2$-rotation-invariant Borel probability measure $\nu$ supported on $e^\perp$.
  - `targetIntegralDim2 : TargetIntegralDim2`
- All proved using ONLY standard Lean axioms `{propext, Classical.choice, Quot.sound}` across all 106 Lean modules (`5,972` Lake jobs, `FORBIDDEN_HITS = 0`, 60 `decide +kernel` shards covering 39,339 leaves with strict kernel evaluation + directional-derivative/value/cluster/frame elimination).

## 2. Your Mission (4 Deliverables)
1. **Extract Exact Facts from the Actual Codebase First**:
   - Inspect `FejesToth/Statement.lean`, `FejesToth/Kernel.lean`, `FejesToth/PSD.lean`, `FejesToth/FourierBlocks.lean`, `FejesToth/Identities.lean`, `FejesToth/EqualityMeasures.lean`, `FejesToth/Dim2.lean`, `FejesToth/CertChecker.lean`, `FejesToth/Certs/Cover.lean`, `FejesToth/CyclicProof.lean`, `FejesToth/Solution.lean`, `FejesToth/FrameProof.lean`, `FejesToth/ClusterProof.lean`, `workspace/step9_report.md`, and `workspace/step9_verdict.json`.
   - Record every exact parameter (grid step $h = \pi/8$, denominator $6000$, exact integer tables $V, C, R$ from `Kernel.lean`, exact count of Fourier blocks from `FourierBlocks.lean`, exact module count = 106, exact shard count = 60, exact leaf count across `r0..r9`, exact `Statement.lean` SHA256, exact Lean/Mathlib toolchain version).
   - Do NOT include unrefereed claims from `duet_nogo_d4/` as proved main theorems in the paper (you may add at most a brief 1-paragraph "Future directions / higher dimensions" remark noting $d \ge 4$ and discrete $3 \nmid M$ remain open or under separate investigation, without citing unverified numbers).

2. **Write Publication-Grade arXiv LaTeX Paper: `paper/fejes_toth_r3.tex`** (`math.MG` / `math.FA` / `math.CO` style):
   - Clean, self-contained `amsart` or `article` LaTeX manuscript with:
     - Abstract, Introduction (historical background: L. Fejes Tóth 1959, planar $d=2$ case, Bilyk–Matzke / Glazyrin / spherical energy context, recent Ben-Av et al. Dec 2026 `arXiv:2612.31643` settling discrete $M \le 7$, and our complete resolution of the integral conjecture, exact discrete $3 \mid M$ case, and complete classification of all equality measures in $\mathbb{R}^3$).
     - Explicit statement of Main Theorems (Theorem 1: integral bound & discrete $3 \mid M$ corollary; Theorem 2: complete classification of all equality measures $\mu = \frac{1}{3}\delta_e + \frac{2}{3}\nu$; Theorem 3: unconditional planar bound).
     - Full mathematical exposition of the three-point PSD kernel $K_x(y, z)$: exact integer table definition ($h = \pi/8$, denominator $6000$, piecewise-linear $V$ + Brownian-bridge $C, R$), exact angular Fourier block decomposition (all 27 blocks $\le 2 \times 2$ in $\mathbb{Q}(\sqrt{2}, \sqrt{2+\sqrt{2}})$ / `FourierBlocks.lean`), forced identities I1–I5 (`Identities.lean`).
     - Proof of the pointwise cyclic inequality $F(x, y, z) \ge 0$ (and strictness $F > 0$ outside equality triples): compactness & global-minimum reduction (`CyclicProof.lean`), local analytic bounds near the orthonormal frame (`FrameProof.lean`) and degenerate clusters (`ClusterProof.lean`), and the bit-packed pure-integer fixed-point certificate tree (`CertChecker.lean`, 10 regions `r0..r9`, 60 parallel `decide +kernel` shards, `CertSoundness` chain).
     - Complete proof of the equality-measure classification (`EqualityTriples.lean`, `KernelContinuity.lean`, `EqualitySupport.lean`, `EqualityMeasures.lean`).
     - Dedicated Lean 4 Verification & Reproducibility section (listing exact file map, `Statement.lean` SHA256, axiom audit, `leanchecker` 105/105 replay, RAM-safe build instructions for 60 shards).
     - Clean BibTeX / `thebibliography` entries (verify every citation date/title carefully; mark author/DOI/repo metadata with clean `[AUTHOR PLACEHOLDER]` comments where needed).
     - Clean sober prose: ZERO hype, ZERO AI/LLM/benchmark/agent/pipeline self-references!

3. **Write Clean Repository `README.md`**:
   - Concise, accurate overview of the theorems proved, exact repository structure, reproduction commands (`lake build` with RAM-safe shard-batch note, `src/s9_audit.py`, `leanchecker`), `Statement.lean` SHA256, and verified axiom summary.

4. **Write & Run Automated Consistency & Hygiene Verifier `src/check_fejes_toth_paper.py`**:
   - Cross-check EVERY exact integer entry of $V, C, R$ in `paper/fejes_toth_r3.tex` directly against `FejesToth/Kernel.lean`!
   - Cross-check EVERY named Lean theorem/module referenced in `paper/fejes_toth_r3.tex` and `README.md` against actual files and declarations in `FejesToth/`!
   - Verify balanced LaTeX braces/environments, zero undefined `\ref`/`\eqref`/`\cite`, zero forbidden hype/AI/meta tokens, and exact `Statement.lean` SHA256 match.
   - Run `D:\python\python.exe src\check_fejes_toth_paper.py` and iterate until **100% PASS (0 failures)**.
   - Write `workspace/step10_report.md` and `workspace/step10_verdict.json`.

## 3. Non-Negotiable Red Lines
- **NEVER** modify `FejesToth/Statement.lean` or any compiled `.lean` file under `FejesToth/`!
- **100% pure English** everywhere.
- **ZERO** modifications to `D:\AutoMath\recht_re4` or `C:`.
