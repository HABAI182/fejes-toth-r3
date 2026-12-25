# Step 13 report: paper, README and checker for the release

**Verdict: PASS, with four open items for the author.** Nothing was committed or pushed.

## Open items

1. **Citations.** The 11 entries agree with the Channel N records (volume, year, pages, DOI or arXiv number). They were not
   rechecked online, because web search was denied in this session. Channel N read arXiv:2612.31643 through a mirror and asked
   for one check of its author line on arXiv; the volume and page details of several entries came from a CV, not from the
   publishers. The descriptions of earlier results in the introduction were not compared with the papers either.
2. **TeX engine.** The paper was compiled with Tectonic 0.17.0 (XeTeX), not with pdfLaTeX or on Overleaf.
3. **Licence.** The repository has none; Zenodo asks for one. The README says that no licence has been chosen.
4. **Commit.** The paper refers to `workspace/s13_axioms_check.lean` and `workspace/s13_library_walk.lean`. These two files,
   `FejesToth/AuditExtras.lean` and `FejesToth/NoGoDim4/Gap.lean` are still untracked and must be part of the release commit.

## Checks

| Check | Result |
|---|---|
| `#print axioms`, 22 theorems including the seven requested | only `propext`, `Classical.choice`, `Quot.sound` |
| Traversal of all 5634 constants in 173 modules | the same three axioms, nothing missing |
| Definitions printed with full names | as stated in the paper; no second definition with the same short name |
| `leanchecker`, the seven requested modules | 7/7 |
| `leanchecker`, all of `NoGoDim4` and `AuditExtras` | 28/28 |
| `leanchecker`, core and `DiscreteAsymptotic` | 105/105 and 37/37, recorded in steps 9 and 12; not repeated |
| `lake build --no-build` on the four roots | up to date |
| Forbidden tokens in the Lean sources, comments excluded | 0 |
| `Statement.lean`, `CertChecker.lean`, `Certs/` | unchanged |
| `src/check_fejes_toth_paper.py` | 75 checks, 0 failures, 0 skipped; 38 of 38 damaged copies rejected |
| KaTeX | 1562 formulas, 0 errors |
| LaTeX | 21 pages, no undefined references, no overfull lines |

All 27 modules of `NoGoDim4` with declarations were replayed, because the last changes had rebuilt their compiled files.

## Where the paper differs from the brief

1. **Range of the mode check.** The Lean proof checks modes `m < 2000` and uses the Laplace tail from `m = 2000`. The number
   1598 is the point from which the tail estimate would suffice; it comes from a separate computation, and the paper says so.
2. **`Y_pi` is not positive semidefinite.** Only `Y_0 + Y_pi` and `Y_0 - Y_pi` are. The paper states this.
3. **Lean and Mathlib** are cited by URL in the text, because the bibliography was limited to the 11 listed entries.
4. **Proofs given in outline.** The paper proves the statement on three orthogonal circles completely. For the large `M`
   theorem and for the no-go theorem it describes the structure and refers to the Lean proof. The near-frame case has no
   written proof outside Lean, and no person has reviewed it.
5. **Not formalized**, and marked as such in the paper: the corollary on discrete equality cases, the example with six lines,
   the numerical values of `T_0` and `T_1`, the number 1598, and the remark on constants below `C_d + eps_d`.

## Files

Changed: `paper/fejes_toth_r3.tex`, `README.md`, `src/check_fejes_toth_paper.py`.
New: `workspace/s13_axioms_check.lean`, `workspace/s13_library_walk.lean`, this report and `step13_release_verdict.json`.
The checker now runs its damaged copies by default. It needs Node.js and `katex` for the formula check and reports a skip without them.
