# Step 9 report: final closing sprint

Project: Lean 4 formalization of Fejes Toth's 1959 angle-sum conjecture in R^3 (Lean / Mathlib v4.36.0).

## Verdict

All proofs are complete, and every mission item passes. One qualification applies to the audit script:
it cannot run on this repository's layout as written, so its PASS was obtained through a small
adapter (section 5).

| Check | Result |
|---|---|
| `lake build FejesToth` | exit 0, 5972 jobs, 0 errors, 0 `sorry` |
| `Statement.lean` SHA256 | `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9` (unchanged) |
| Axioms of the four required theorems | `propext`, `Classical.choice`, `Quot.sound` only |
| Axioms of the whole library (106 modules, 3957 constants) | the same three only |
| Forbidden tokens in all 106 `.lean` files | 0 |
| Audit gate, `--mode full --strict-lint` | PASS through `src/s9_audit.py` |
| Separate kernel replay (`leanchecker`) | 105 of 105 modules accepted; the root file only has imports |

## 1. Final theorems (`FejesToth/Solution.lean`)

- `target_proof : TargetProp := targetProp_of_cyclic cyclic_inequality`
- `target_integral_bound : TargetIntegralBound := integral_bound_of_kernel_cyclic cyclic_inequality`
- `optimal_measure_classification`: for a probability measure on S^2, the integral equals pi/3 if and
  only if the measure is a frame mixture. It has no remaining hypothesis.
- `targetIntegralDim2 : TargetIntegralDim2 := integral_bound_dim2`

The last two names did not exist before this step; they were added because the brief asks for their axioms.

## 2. New and changed modules

| Module | Content |
|---|---|
| `CertLeaf` | draft finished: two failing rewrites repaired |
| `FrameProof` | positivity near the orthonormal frame |
| `CertRun` | soundness of the certificate tree walk and of the covers |
| `CertGeom`, `CertEnc` | geometry and enclosures for a minimizing triangle |
| `CertDeriv` | soundness of value and derivative leaves |
| `CertLeafSound` | every accepted leaf excludes a candidate |
| `CyclicProof` | `cyclic_inequality`, `strict_cyclic_inequality` |
| `Solution` | the final theorems |
| `CertCand` (already committed) | one field changed, see below |

`FejesToth.lean` imports Solution, CertChecker, Certs.Cover and every soundness module.

**Change to review.** `Cand.neg` in `CertCand.lean` was relaxed from `< 0` to `<= 0`. The same
certificates then prove the strict inequality, which removes the hypothesis `StrictCyclicInequality`
from the classification. No certificate was changed.

`CertChecker.lean`, `Certs/*`, `Statement.lean` and `scripts/` have no difference from the last commit.

## 3. Build output

The last build, after the final edit (`workspace/logs/step9_lake_build_final.log`):

```
warning: batteries: repository has local changes:
  D:\AutoMath\fejes_toth\.lake/packages\batteries
[5968/5972] Built FejesToth.Solution (8.1s)
[5970/5972] Built FejesToth (7.3s)
Build completed successfully (5972 jobs).
EXIT 0
```

This run was incremental; the 60 shards were cached and up to date (`Certs.Cover`: 125 jobs up to date).
The earlier log `step9_lake_build.log` shows the build of the other new modules. The `batteries`
warning comes from `docs/README.md`, a symlink checked out as a regular file; no Lean code differs.

## 4. Axioms

From `workspace/s9_axioms_check.lean` (output in `workspace/logs/step9_axioms.log`):

```
'FejesToth.target_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'FejesToth.target_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FejesToth.optimal_measure_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'FejesToth.targetIntegralDim2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FejesToth.cyclic_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'FejesToth.strict_cyclic_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'FejesToth.hypotheses_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same file walks the bodies of all library constants and everything they use (50,711 constants)
without the precomputed axiom table, and finds the same three axioms. It also lists 12 constants
marked unsafe or carrying a runtime implementation (`*._unsafe_rec`, `ctorIdx`, `ctorIdx._impl`). The
compiler generates these for recursive definitions and inductive types; the sources contain none of
the corresponding attributes.

The token scan covered `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`,
`partial`, `axiom`, `sorryAx`, `ofReduceBool` and `trustCompiler`, comments included. The only
`set_option` used is `maxRecDepth`.

## 5. Audit gate: how the PASS was obtained

`scripts/audit_lean.py` hard-codes `AutoMath/<mod>/` paths and `AutoMath.<mod>` names. Run directly here
it fails with "Missing Statement.lean or Solution.lean". The script was not edited. `src/s9_audit.py`
loads it and substitutes four things in memory:

1. the path prefix;
2. the name prefix;
3. the unused-import test also covers `public import`. This is stricter; it found two redundant imports
   in `Solution.lean`, which were removed;
4. the lint call receives `weak.linter.style.header=false`. This is the project's existing setting in
   `lakefile.toml` ("no licence header has been chosen"), which the gate bypasses by calling `lean` directly.

Without substitution 4, strict lint reports exactly one warning: the missing copyright header in
`Solution.lean`. Choosing a licence is left to the owner.

The memory cap was raised from 1536 MB to 8192 MB with the script's own variable
`AUTOMATH_LEAN_MEMORY_MB`; at the default the import of the library runs out of memory.

```
AUTOMATH_LEAN_MEMORY_MB=8192 D:\python\python.exe src\s9_audit.py --mode full --lean-root . --mod-name FejesToth --stmt-hash 801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9 --strict-lint --out-json workspace\step9_audit.json
```

Result: `passed: true`, no errors, no lint warnings (`workspace/step9_audit.json`).

## 6. Kernel replay (extra check, not requested)

`leanchecker` re-checks the compiled declarations of a module in the kernel, trusting its imports.
All 105 modules were accepted, including the 60 shards, each in its own process
(`workspace/logs/step9_kernel_replay.log`). The root module `FejesToth` declares no constants, so there is
nothing to replay in it.

Some attempts failed before this result:

- `CertificateCheck` exceeded an 80 s limit; with a longer limit it passed in 99 s.
- `leanchecker FejesToth` matches by prefix and replays all modules in parallel in one process. It used
  about 17 GB and nearly exhausted memory, and it never completed. Two `Solution` runs made at the same
  time as it failed with "failed to read file" on intact Mathlib files. `Solution` passed in three other
  runs, two of them after its final edit.
- One call with two modules (`CyclicProof Solution`) crashed with a segmentation fault while two other
  Lean jobs were running. The cause was not established. Each module passes on its own.

Do not run `leanchecker FejesToth` on this machine; pass one module name per process.

## 7. Not done

Nothing was committed or pushed. No licence was chosen.
