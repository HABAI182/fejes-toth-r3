# Zenodo Preprint & GitHub v1.0.0 Release Metadata — `fejes-toth-r3`

> **Strict Precision Notice**: All wording below follows the independent zero-trust Lean 4 audit (`Channel Q`) verbatim — zero overclaims, exact mathematical scope.

---

## 1. Zenodo Upload Fields (Preprint)

- **Upload file**: `paper/fejes_toth_r3.pdf` (21 pages, 243 KB, compiled cleanly with Tectonic 0.17.0, 0 undefined references, 0 overfull lines, 21/21 pages visually verified)
- **Resource type**: `Publication` -> `Preprint`
- **Publication date**: `2026-12-25`
- **Title**:
  `The Fejes Tóth problem on sums of angles between lines in R^3`
- **Creators / Author**:
  - Family name: `He`
  - Given name: `Bailian`
  - Affiliation: `Zhejiang University`
  - Email (in paper): `hebailian@zju.edu.cn`
- **Description / Abstract** (verbatim from `paper/fejes_toth_r3.tex`):
  > In 1959 L. Fejes Tóth asked for the maximum of the sum of the pairwise non-obtuse angles formed by M lines through the origin of R^3, and conjectured that it is attained by distributing the lines as evenly as possible over the axes of an orthonormal frame. We prove the integral form of this conjecture: the double integral of arccos|<x, y>| with respect to mu x mu is at most pi/3 for every Borel probability measure mu on the unit sphere S^2. Hence the discrete conjecture holds whenever 3 divides M, and it holds for every M up to an additive error of pi/6. We determine all optimal measures: as measures on lines they are (1/3) delta_e + (2/3) nu, where nu lives on the lines orthogonal to e and is invariant under the quarter turn about e. From this classification we deduce by a compactness argument that the discrete conjecture holds for all sufficiently large M; the threshold is not explicit. The integral bound is proved with an explicit piecewise polynomial three-point kernel with integer coefficients. For d >= 4 we show that no three-point certificate of this kind gives the conjectured constant (d-1)pi/(2d), and that Borel certificates stay above it by a positive amount. This is a statement about the method; the conjecture in dimension d >= 4 remains open. All four main theorems have been formally verified in Lean 4 (173 modules, 5,634 constants, 170/170 modules replayed by leanchecker, zero sorry, zero native_decide, standard axioms only).
- **Keywords** (one per tag):
  - `Fejes Toth conjecture`
  - `sums of angles`
  - `lines in space`
  - `positive definite kernels`
  - `three-point bounds`
  - `energy minimization`
  - `formal verification`
  - `Lean 4`
- **Suggested License**:
  - Preprint (Zenodo): `Creative Commons Attribution 4.0 International (CC-BY-4.0)` (recommended default for math preprints)
- **Related identifiers**:
  - Relation: `Is supplemented by`
  - Identifier: `https://github.com/HABAI182/fejes-toth-r3`
  - Resource type: `Software`
  - Companion 4-point No-Go formalization (`d >= 18`): `https://github.com/HABAI182/fejes-nogo4pt` (private backup ready)

---

## 2. GitHub Release Notes (`v1.0.0`, for `HABAI182/fejes-toth-r3`)

### Release Title
`v1.0.0 — Lean 4 Formalization of L. Fejes Tóth's 1959 Angle-Sum Problem in R^3 (Integral, 3|M, M >= M0, Classification, and d >= 4 Three-Point No-Go)`

### Release Body
```markdown
This release accompanies the preprint *"The Fejes Tóth problem on sums of angles between lines in $\mathbb{R}^3$"* by Bailian He (Zhejiang University, `hebailian@zju.edu.cn`), containing the complete Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) formalization of all four main theorems.

### Main Formalized Theorems
1. **Theorem 1 (Integral Bound & $3 \mid M$ Discrete Conjecture in $\mathbb{R}^3$, plus $\mathbb{R}^2$ Sharpness)**:
   - `FejesToth.target_integral_bound`, `FejesToth.target_proof`: $\iint_{S^2 \times S^2} \theta(x, y)\,d\mu(x)\,d\mu(y) \le \pi/3$ for every Borel probability measure $\mu$ on $S^2$, settling the discrete conjecture whenever $3 \mid M$ and up to additive $\pi/6$ for all $M$.
   - `FejesToth.targetIntegralDim2`, `FejesToth.dim2_sharp`: $\pi/4$ sharp bound on $S^1$.
2. **Theorem 2 (Complete Classification of Optimal Measures)**:
   - `FejesToth.optimal_measure_classification`, `FejesToth.IsFrameMixture.decomposition`, `FejesToth.isFrameMixture_of_decomposes`: equality holds iff, as a measure on lines (symmetric Borel sets), $\bar{\mu} = \frac{1}{3}\delta_{[e]} + \frac{2}{3}\nu$ with $\nu$ supported on $e^\perp$ and invariant under a quarter-turn about $e$.
3. **Theorem 3 (Asymptotic Discrete Bound for All Large $M$ & Exact Special Families)**:
   - `FejesToth.Discrete.target_discrete_large_M`, `FejesToth.Discrete.target_discrete_pairs_large_M`: there exists $M_0$ such that for all $M \ge M_0$ (with or without $3 \mid M$), $\sum_{1 \le i < j \le M} \theta(x_i, x_j) \le \frac{\pi}{2}\lfloor M^2/3 \rfloor$ (sharp via `FejesToth.floor_attained`). Combined with Ben-Av et al. (`arXiv:2612.31643`, $M \le 7$), only $8 \le M < M_0$ with $3 \nmid M$ remains open.
   - `FejesToth.Discrete.three_circles`, `three_circles_pairs`, `axis_equator`: exact for every $M \ge 1$.
4. **Theorem 4 (Unconditional $d \ge 4$ Three-Point No-Go Dichotomy & Strict Gap)**:
   - `FejesToth.NoGo.three_point_kernel_iff`, `no_three_point_kernel`, `no_three_point_kernel_gap`, `no_three_point_kernel_any`: for $d \ge 3$, a Borel three-point PSD certificate at $C_d = \frac{(d-1)\pi}{2d}$ exists iff $d = 3$; for every $d \ge 4$, Borel certificates stay strictly above $C_d$ by some $\varepsilon_d > 0$, and no three-point certificate exists at $C_d$ even without measurability.

### Verification Summary
- **Frozen statement SHA-256 (`FejesToth/Statement.lean`)**: `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`
- **Library size**: 173 Lean modules, 5,634 constants, 39,249 integer interval-arithmetic certificate leaves across 60 `decide +kernel` shards
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only across all 5,634 constants (`workspace/s13_library_walk.lean`)
- **Zero forbidden constructs**: 0 `sorry`, 0 `axiom`, 0 `native_decide`
- **Independent second-kernel replay**: 170 / 170 declaration modules accepted by `leanchecker`
- **Paper & README consistency audit**: 75 / 75 checks pass, 38 / 38 damaged-copy negative controls caught, 1,562 / 1,562 KaTeX formulas clean (`src/check_fejes_toth_paper.py`)
```
