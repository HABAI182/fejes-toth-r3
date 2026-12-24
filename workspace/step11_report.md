# Step 11: the d >= 4 three-point No-Go theorem

## Result

`FejesToth.NoGo.no_three_point_kernel : ∀ d, 4 ≤ d → ¬ ∃ K, IsThreePointKernel d K`

`IsThreePointKernel d K` (`FejesToth/NoGoDim4/Averaging.lean:35`) says that `K` is jointly Borel
measurable, every `K x` is a positive semidefinite kernel, and for all unit vectors

`K x y z + K y x z + K z x y ≤ 3 C_d - θ(x,y) - θ(y,z) - θ(x,z)`, with `C_d = (d-1)π/(2d)`.

The theorem has no further hypotheses. It rules out this type of certificate; it says nothing about
whether the Fejes Tóth bound itself holds for d >= 4.

The definition is not vacuous: `three_point_kernel_iff` proves that, for d >= 3, such a kernel exists
if and only if d = 3. The d = 3 witness is the kernel of the existing formalization.

## Phase 1: numerical verification

| Run | Result |
|---|---|
| `verify4.py kernel4_w14.npz` | PASS. 60261 quadruples; max slack 2.2e-09 on 317 equality quadruples; min slack 0.000774 elsewhere; min eigenvalue/trace -3.3e-17 |
| `partA_J.py` TEST 1 | PASS. J2 leaves 0 free parameters; J4 and J5 agree to 9e-14 (d = 4, 5, 6) |
| `partA_J.py` TEST 2 and `partA.total` | PASS, but only through a stand-in: `flint` is not installed, so the unmodified sources ran against an mpmath interval shim (`workspace/s11_run/shim/flint.py`). total(4) = -0.00132867187, slope = -0.00033514974 per dimension |
| `partA.py` main program | NOT RUN (needs `flint`). Replaced by the next row |
| `workspace/s11_run/modes.py` (integer intervals) | PASS. Modes 0..3000 positive definite; the Laplace tail closes from m = 1598 |

Details: `workspace/step11_local_verify.json`.

## Phase 2: structure of the Lean proof

| Files | Content |
|---|---|
| `Averaging`, `SphereMeasure` | `|K| ≤ 9 C_d` without a boundedness assumption; averaging over signs and Haar measure on O(d) |
| `Cauchy` | the bounded frame equation H(s)+H(t)+H(r) = W on s+t+r = 1 forces H to be affine |
| `Identities`, `Values` | equality on frames; J1 to J6 and the folding identity |
| `Radial` | reduction to a 2x2 block kernel on S^2, its pole values, positivity, and the triple inequality |
| `Legendre`, `LegendreBounds`, `Gram`, `FunkHecke`, `PSDTest`, `NullSets`, `Expansion` | Legendre expansion on S^2, exclusion of interior jumps, Laplace bound |
| `Dual` | the dual certificate inequality |
| `CertEval`, `CertData`, `CertModes`, `CertStates`, `Shards/S0-S3`, `Cert` | integer certificate: 20 interior terms, modes 0..1999 by `decide +kernel`, Laplace tail from 2000 |
| `Assembly` | the ten line triples; T0 < 0 and T1 < 0, giving a contradiction for every d >= 4 |
| `Dim3`, `Main` | satisfiability at d = 3; final theorems |

## Deviations from the requested plan

1. **Gleason's theorem is not used or assumed.** After averaging, the frame functions depend only on
   `⟨n,u⟩²`, so the frame condition becomes a one-variable Cauchy equation. The requested fallback
   theorems `no_three_point_kernel_of_gleason` and `no_three_point_kernel_of_J2` were therefore not
   written: the unconditional theorem is stronger than both.
2. **J2 to J6 are proved for the averaged kernel**, not for an arbitrary `K`. That is all the proof needs.
3. **The mode range is 0..1999**, not 0..1600, with the tail estimate starting at 2000.

## Final checks

| Check | Result |
|---|---|
| `lake build FejesToth.NoGoDim4` | success, 0 errors, 0 warnings from the new files |
| Forbidden tokens in the 27 new files | FORBIDDEN_HITS = 0 |
| `#print axioms` | `propext`, `Classical.choice`, `Quot.sound` only |
| `leanchecker`, one module per process | 26/26 modules with declarations pass (the root only re-exports) |
| `lake build FejesToth` (existing library) | success |
| Tracked files | none modified |
| SHA256 of `FejesToth/Statement.lean` | `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`, unchanged |
| `src/check_fejes_toth_paper.py`, clean export of HEAD | 58/58 |
| `src/check_fejes_toth_paper.py`, working tree | **56/58, two failures** |

In the first `leanchecker` pass six modules failed with file-read or process-spawn errors because
four replays at once exhausted memory. Five passed when rerun two at a time. The sixth was the root,
whose name is a prefix of all the others and so loads them all into one process. Its two theorems were
moved to `Main.lean`, which passes.

## Open item: the paper checker

The checker counts every `.lean` file below `FejesToth/` recursively. The new directory therefore
breaks "module counts" and "file map of the paper lists every module". The requirement to place the
files in `FejesToth/NoGoDim4/` and the requirement to keep the checker green and unchanged cannot both
hold. The checker and the paper were left untouched. Two ways to resolve it:

* exclude `NoGoDim4` in the two checks of `src/check_fejes_toth_paper.py`; or
* add the new modules to the paper's file map and update its module counts.
