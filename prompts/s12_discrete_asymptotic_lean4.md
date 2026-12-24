You are an expert Lean 4 (v4.36.0) and Mathlib mathematician working in `D:\AutoMath\fejes_toth`.
Use 100% pure English in all code, comments, files, and output.

## Mission: Formalize the Asymptotic Discrete Fejes Toth Theorem ($M \ge M_0$, ALL $M$ including $3 \nmid M$) in Lean 4

Our repository already has a complete, audited Lean 4 proof of:
1. `FejesToth/Statement.lean` (FROZEN — DO NOT MODIFY!) and `FejesToth/Solution.lean`:
   - `target_integral_bound`: for any probability measure $\mu$ on $S^2$, $\iint \theta(x,y)\,d\mu(x)\,d\mu(y) \le \pi/3$.
   - `optimal_measure_classification`: equality holds iff $\mu$ is supported on $\{e\} \cup e^\perp$ for some unit vector $e$ with $\mu(\{\pm e\}) = 1/3$ and $\mu(e^\perp) = 2/3$ (check the exact statement in `FejesToth/Solution.lean` and `FejesToth/Equality.lean`!).
2. `FejesToth/NoGoDim4/` (COMPLETE & AUDITED — DO NOT MODIFY!):
   - `FejesToth.NoGo.no_three_point_kernel` and `three_point_kernel_iff`.

Now read our two audited mathematical proof documents in this repo:
- `workspace/duet_chanI_3nmidm_discrete.md` (the original proof of Theorem A on three coordinate great circles + the asymptotic discrete theorem for $3 \nmid M$, $M \ge M_0$).
- `workspace/duet_chanL_3nmidm_referee.md` (the hostile referee report `PASS_WITH_REPAIR` supplying all 8 exact, non-circular patches needed to make the proof 100% airtight!).

## Hard Requirements (Non-Negotiable)

1. **STRICT ISOLATION**:
   - Create ONLY new files under `FejesToth/DiscreteAsymptotic/` and root module `FejesToth/DiscreteAsymptotic.lean` (plus optional scratch scripts under `workspace/s12_run/`).
   - **DO NOT MODIFY** any existing tracked `.lean` file in `FejesToth/` (including `Statement.lean`, `Solution.lean`, `Certs/*`, `NoGoDim4/*`), `lakefile.toml`, or `paper/`.
   - **NEVER** run `lake build` on `FejesToth.Certs.*` (already cached; rebuilding shards risks OOM on 32 GB RAM). Build ONLY `lake build FejesToth.DiscreteAsymptotic`.

2. **TARGET THEOREMS** (in `FejesToth.DiscreteAsymptotic`):
   - **Milestone 1 (Unconditional for ALL $M$) — Theorem A (Three Coordinate Great Circles)**:
     For any finite multiset / indexed family $x : \mathrm{Fin}\, M \to S^2$ (matching `Sphere2` / `lineAngle` from `FejesToth.Statement`) such that every $x_i$ is orthogonal to at least one of the three standard basis vectors $e_1, e_2, e_3$ (i.e., lies in $e_1^\perp \cup e_2^\perp \cup e_3^\perp$),
     $$\sum_{i, j : \mathrm{Fin}\, M} \theta(x_i, x_j) \le \pi \cdot \left\lfloor \frac{M^2}{3} \right\rfloor$$
     (equivalently, $\sum_{i < j} \theta(x_i, x_j) \le \frac{\pi}{2}\lfloor M^2 / 3 \rfloor$, which equals $\frac{\pi}{6}(M^2 - 1)$ whenever $3 \nmid M$ and $\frac{\pi}{6} M^2$ whenever $3 \mid M$!).
     Verify exact factor of 2 against `TargetDiscrete` / `TargetDiscretePairs` in `FejesToth/Statement.lean`!
   - **Milestone 2 (Main Theorem) — Unconditional Asymptotic Discrete Fejes Toth Theorem**:
     ```lean
     theorem target_discrete_large_M :
         ∃ M₀ : ℕ, ∀ (M : ℕ) (x : Fin M → Sphere2), M₀ ≤ M →
           ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3))
             ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ)
     ```
     (and also export the exact ordered-pair corollary `target_discrete_pairs_large_M` matching `TargetDiscretePairs` in `FejesToth/Statement.lean`!).
     Note: when $3 \mid M$, this follows immediately from `target_integral_bound`; the real work is $3 \nmid M$ using Channel I + Channel L's 8-patch proof!

3. **ZERO-TRUST LEAN HYGIENE**:
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` (even avoid those words in identifiers/comments if easy, and definitely zero in code).
   - ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]` checked via `#print axioms`.
   - `lake build FejesToth.DiscreteAsymptotic` must exit 0 with ZERO errors and ZERO warnings in new files.
   - Run `lake env leanchecker <mod>` one module per process on every new module with declarations and verify 0 failures.

## Engineering Strategy

1. First read `FejesToth/Statement.lean`, `FejesToth/Solution.lean`, `FejesToth/Equality.lean`, `workspace/duet_chanI_3nmidm_discrete.md`, and `workspace/duet_chanL_3nmidm_referee.md` carefully.
2. Design a clean, modular file architecture under `FejesToth/DiscreteAsymptotic/`:
   - `Defs.lean`: basic definitions, discrete sum / excess, $\lfloor M^2/3 \rfloor$ arithmetic, $3 \mid M$ immediate reduction.
   - `ThreeCircles.lean`: complete unconditional proof of **Theorem A** (quarter-turn cut argument + Case 1/2/3 on $e_1^\perp \cup e_2^\perp \cup e_3^\perp$). Prove and compile this completely first!
   - `Stability.lean`: weak-* compactness on $S^2$ (Prokhorov / Banach–Alaoglu in Mathlib) + `optimal_measure_classification` -> quantitative stability: any sequence of counterexamples has empirical measures converging (up to rotation) to $\frac{1}{3}\delta_{e_1} + \frac{2}{3}\nu$ with $\mathrm{supp}(\nu) \subset e_1^\perp$.
   - `CaseNonCross.lean`: Case I (away from an orthonormal frame) using Channel L's Patch 1 (signed heights) and Patch 2 (independent quarter-turn cut $Q \le 2C\cdot\mathrm{Loss}$).
   - `CaseNearFrame.lean`: Case II (near a balanced orthonormal frame) using Channel L's Patches 3–8 (pair estimates restricted to $\varepsilon \le 0.1$, strays routed via (c), gap $\ell \ge (0.01-o(1))n^2 g$, clean analytic Slack Lemma $\mathbb{E}\min(|\Delta X|,|\Delta Y|) \ge 0.3556\,\mathbb{E}\min(|X|,|Y|)$, quantile/domination at level $1/L_1$, non-circular constant order $L, L_1, \beta, \varepsilon, \varepsilon', M_0$).
   - `Main.lean` + `FejesToth/DiscreteAsymptotic.lean`: assemble the full unconditional theorem `target_discrete_large_M` and `target_discrete_pairs_large_M`.
3. If you encounter any subtle Mathlib API friction (e.g., Prokhorov / weak-* convergence of probability measures on compact metric spaces), check Mathlib's `MeasureTheory.Measure.ProbabilityMeasure` (which is already compact in Mathlib!). Keep proofs clean, elementary, and well-factored so every module compiles quickly.
4. At the end, write a concise verification report to `workspace/step12_report.md` and `workspace/step12_verdict.json` documenting every theorem proved, axioms, build exit status, and `leanchecker` counts.
