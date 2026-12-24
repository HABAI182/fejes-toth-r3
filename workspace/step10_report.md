# Step 10 report: paper, README and consistency checker

## Verdict

The three files are written and the checker passes: 58 checks, 0 failures. Two items are open and must be
closed before submission: **no citation has been verified**, and **the paper has not been compiled**.

| Item | Result |
|---|---|
| `src/check_fejes_toth_paper.py` | 58 checks, 0 failures |
| Damaged copies (altered table entry, name, count, hash, reference, ...) | 18 of 18 rejected |
| `Statement.lean` SHA256 | unchanged, as expected |
| `FejesToth/`, `FejesToth.lean`, `lakefile.toml`, `lean-toolchain` | no difference from the last commit |
| Citations | not verified |
| LaTeX compilation | not done, no TeX engine on this machine |

## Open items

1. **Citations.** Web search and page fetching were denied by the permission mode. All 10 bibliography
   entries were written from memory and are marked `[CITATION TO VERIFY]` in the source. The statements about
   earlier work in the introduction have the same status. For `arXiv:2612.31643` the title, the full author
   list and the claim "M <= 7" come only from the brief; the entry has author and title placeholders.
2. **Compilation.** Neither `pdflatex`, `tectonic` nor `latexmk` was found. As a partial substitute, all 1242
   formulas were parsed with KaTeX without error, and the checker tests braces, environments, math mode,
   references, citations, control sequences and table columns. Page layout and line breaks are untested.
3. **Placeholders.** Author, date, arXiv/DOI, repository snapshot and licence.

## Differences between the brief and the Lean sources

The paper and README follow the sources.

1. The certificate has **39249** leaves in **9** regions, not 39339 in 10. The unused file for a tenth region
   has 90 lines, which is the difference.
2. The Lean blocks for `V` are 5x5, not 2x2. The paper proves by hand that they have rank at most two, using
   a linear relation between the table rows. The relation is checked exactly for all entries. The paper
   states that this argument is not part of the formal proof.
3. There is no module `CertSoundness`. The soundness proof is spread over 12 modules, listed in the paper.
4. For `M` not divisible by 3, the gap of `pi/6` to the conjectured value is elementary arithmetic and not a
   Lean theorem. The paper says so, and says the same for the corollary on discrete equality cases.
5. The classification is stated for measures on lines. As a statement about measures on the sphere it would
   be false, since mass can be divided between `e` and `-e`.

## What was run in this step

- `lake build FejesToth`: exit 0. The build was already up to date, so the shards were not checked again.
- `lake env lean workspace/s9_axioms_check.lean`: only `propext`, `Classical.choice`, `Quot.sound`; 106 modules,
  3957 constants.
- `src/s9_audit.py --mode full --strict-lint` with 8192 MB: passed.
- `leanchecker` on the single module `FejesToth.Kernel`, to test the documented command. The figure of 105 of
  105 modules comes from the Step 9 log, which has 105 lines, all with exit status 0. It was not repeated.
- Decoding of all 684 certificate trees: leaf counts per region and kind as in the paper.
- Identities I1 to I5, the relation for `V` and the local formulas for the deficit: exact rational arithmetic.
- The remainder bounds in the frame lemma were expanded exactly. This corrected a wrong bound in a draft of
  the paper. The Lean proof was not affected.

## For the owner

The commit already contains `prompts/`, `scripts/quota_claude.py` and working reports in `workspace/`. They
describe the internal working process, are not mentioned in the README, and are visible if the repository is
public. Nothing was committed, pushed or removed in this step.
