You are an expert Lean 4 (v4.36.0) and Mathlib mathematician working in `D:\AutoMath\fejes_toth`.
Use 100% pure English in all code, comments, files, and output.

## Mission (Step 12b): Complete Milestone 2 — Unconditional `target_discrete_large_M` and `target_discrete_pairs_large_M`

Step 12 ALREADY proved and verified (0 `sorry`, 0 warnings, 13/13 `leanchecker` pass, ONLY `[propext, Classical.choice, Quot.sound]`) 14 modules under `FejesToth/DiscreteAsymptotic/`:
- Milestone 1 (`three_circles`, `three_circles_frame`, `three_circles_pairs`, `axis_equator`, `discrete_defect`, `discrete_of_dvd`)
- All compactness/stability/landscape/dichotomy reductions (`violating_limit`, `mixture_dichotomy`, `violating_structure`, `tendsto_uniform`)
- Key local building blocks (`cluster_energy`, `lineAngle_heights_le`, `same_le`, `cross_le`, `cross_le'`, `circle_same_strict`, `table_product`, `table_linear`).

Now read:
- `workspace/step12_report.md` and `workspace/step12_proof_plan.md` (the blueprint written in Step 12)
- `workspace/duet_chanI_3nmidm_discrete.md` and `workspace/duet_chanL_3nmidm_referee.md` (the hostile-refereed 8-patch proof — pay special attention to Patches 1–8 if any detail in `step12_proof_plan.md` needs tightening!).

## Target Theorems to Finish and Export from `FejesToth.DiscreteAsymptotic`

In namespace `FejesToth.Discrete` (imported by `FejesToth/DiscreteAsymptotic.lean`):

1. **`target_discrete_large_M`**:
   ```lean
   theorem target_discrete_large_M :
       ∃ M₀ : ℕ, ∀ (M : ℕ) (x : Fin M → Sphere2), M₀ ≤ M →
         ∑ i : Fin M, ∑ j : Fin M, lineAngle (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3))
           ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ)
   ```
   (Verify exact type signature matches `FejesToth/DiscreteAsymptotic/Defs.lean` and `FejesToth/Statement.lean`!)

2. **`target_discrete_pairs_large_M`**:
   The unordered-pair corollary matching `TargetDiscretePairs` in `FejesToth/Statement.lean`:
   ```lean
   theorem target_discrete_pairs_large_M :
       ∃ M₀ : ℕ, ∀ (M : ℕ) (x : Fin M → Sphere2), M₀ ≤ M →
         (∑ i : Fin M, ∑ j : Fin M with i < j, lineAngle (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3)))
           ≤ (Real.pi / 2) * ((M ^ 2 / 3 : ℕ) : ℝ)
   ```
   (Use the exact Finset filter/sum convention already used in `three_circles_pairs` and `TargetDiscretePairs`!)

## Hard Rules (Non-Negotiable)

1. **STRICT ISOLATION**:
   - Work ONLY inside `FejesToth/DiscreteAsymptotic/` and `FejesToth/DiscreteAsymptotic.lean` (plus optional scratch scripts under `workspace/s12_run/`).
   - **DO NOT MODIFY** any existing core module (`Statement.lean`, `Solution.lean`, `Certs/*`, `NoGoDim4/*`), `lakefile.toml`, or `paper/`.
   - **NEVER** run `lake build` on `FejesToth.Certs.*` (already cached). Build ONLY `lake build FejesToth.DiscreteAsymptotic`.

2. **ZERO-TRUST HYGIENE**:
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` in any `.lean` file.
   - ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]` verified via `#print axioms` on `target_discrete_large_M` and `target_discrete_pairs_large_M`.
   - `lake build FejesToth.DiscreteAsymptotic` must exit 0 with ZERO errors and ZERO warnings in new/modified files.
   - Run `lake env leanchecker <mod>` one module per process on EVERY module in `FejesToth.DiscreteAsymptotic.*` with declarations and verify 0 failures.

3. **BUILD & CHECK INCREMENTALLY**:
   - Complete **Case I** (`CaseNonCross.lean`) first and compile it (`lake build FejesToth.DiscreteAsymptotic.CaseNonCross`).
   - Complete **Case II** (`CaseNearFrame.lean`) next — whether via the streamlined level-by-level counting in `step12_proof_plan.md` OR via Channel L's 8-patch Slack Lemma / domination proof, whichever is cleaner and 100% rigorous in Lean 4! Compile it (`lake build FejesToth.DiscreteAsymptotic.CaseNearFrame`).
   - Assemble `Main.lean` + re-export from `FejesToth/DiscreteAsymptotic.lean`, compile `lake build FejesToth.DiscreteAsymptotic`, run `#print axioms` and one-module-per-process `leanchecker`.
   - Write final results to `workspace/step12b_report.md` and `workspace/step12b_verdict.json`.
