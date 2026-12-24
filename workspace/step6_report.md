# Step 6: full-tree audit of `s3_certs`, and a smaller certificate set `s6_certs`

Nothing here is checked in Lean. `lake`, `FejesToth/`, git history and all `s3_*` files were not touched.

## Result

| | `s3_certs` | `s6_certs` | ratio |
|---|---|---|---|
| leaves | 38,206 | **15,057** | 2.54 |
| uncleared leaves | 0 | 0 | |
| integer multiplications, all leaves | 21,026,891 | **7,831,294** | 2.69 |
| integer divisions, all leaves | 2,002,952 | 774,673 | 2.59 |
| multiplications per leaf | 550 | 520 | 1.06 |
| Python mirror, one process | 11.8 s | 5.4 s | 2.2 |
| certificate size | 215 KB | 113 KB | 1.91 |
| checker | `s3_int_mirror_verify.py` | `s6_int_mirror_verify.py` | |

**`s6_certs` is not a drop-in replacement.** It needs the s6 checker; the s3 checker rejects it. The tables, chart constants, chart domains and hand-over tests are the same as in step 3.

## Two problems found in step 3

1. **The leaf count is 38,206, not 42,206.** Headers and a direct count of the 16 files agree. The five large files match the prompt; only the quoted total is off, by exactly 4,000. The commit message of `b160c65` has the same wrong number.
2. **`s3_negative_controls.py` exits 1.** The control is at fault, not the certificates. It perturbs the kernel tables and requires failures in every chart, but charts 8, 9 and 10 never read the tables: their kernel constants are literals in `frame()`. (Charts 5 and 6 do not read them either; the control skips those.) The replacement `s6_cert_audit.py kernel` changes each literal, and each of the 189 distinct table entries by one unit. All changes are detected, for the s3 and the s6 checker. No repaired s3 certificate set was needed.

Also, no step 3 audit samples charts 5 and 6. `s6_cert_audit.py cluster` now does (no violations).

## Mission 1: step 3 audits (unmodified scripts, run from a hash-checked copy)

| script | exit | result |
|---|---|---|
| `s3_int_mirror_verify` | 0 | 38,206 leaves, 0 uncleared |
| `s3_bitexact_audit` | 0 | 0 differing bounds against the C++ generator |
| `s3_leaf_audit` | 0 | 94,035 points, 0 violations |
| `s3_containment_audit` | 0 | 0 violations |
| `s3_coverage_audit` | 0 | 11,746,663 legal triples, 0 holes, all 15 deletion controls fire |
| `s3_int_table_check` | 0 | every table entry proved |
| `s3_table_audit` | 0 | 3,047 entries, 0 violations |
| `s3_negative_controls` | **1** | faulty control, see above; its other gated controls pass, purity scan clean |

All eight together take 28 s (`src/s6_run_all_audits.py`).

## Mission 2: what made the trees smaller

Split-axis tuning was not the lever: the s3 generator already splits by slope width times box width, with lookahead. The gain comes from a stronger leaf test:

- **Centred slopes.** Each term carries its value at a centre `c` and slopes relative to `c`. One pass gives value and slopes, and one factor of each product is a point.
- **Multipliers.** Prove `F - k g > 0`, where `g >= 0` at every legal point the chart is responsible for. The tree no longer traces curved chart boundaries.
- **The term `-2(a+b-4)^+/(a w)` in charts 1, 11, 12** carries slopes instead of being charged as worst-case noise. With greedy trees, chart 1 went from about 6,000 to 2,250 leaves from this and one other change made just before it (cutting `w` at kernel nodes gave the first 8%).
- **Sine-law angle slopes** in the exterior: `dA_i/dx_i = 1/(sin x_p sin A_q)`.
- **Clipping** a box to `a<=b<=c`, `c<=a+b`, `a<=A0` and similar before the bound.
- **Kernel-node cuts** for the angle `w` (charts 1, 2, 11, 12) and `D` (chart 13).

Tried and rejected:

- A sequential mean-value bound halved the leaves but left the total operation count almost unchanged. Leaf count alone is a misleading target.
- Monotone reduction to a face: 1-3%, not worth another lemma.
- Retuned radii: about 2% of the cost (`s6_compress_study.py`), so the step 3 constants stay.

Leaves per chart (s3 -> s6): ext_pos 14032 -> 6218, ext_neg 5029 -> 2450, 1: 6119 -> 1980, 2: 4433 -> 1685, 3: 4817 -> 1454, 13: 1946 -> 616, 7: 947 -> 309, 4: 657 -> 260, 12: 57 -> 19, 14: 56 -> 35, 10: 41 -> 7, 11: 32 -> 10, 8: 23 -> 5, 9: 15 -> 7, 5 and 6: 1 each.

## Audits of `s6_certs` (all pass)

| audit | result |
|---|---|
| `s6_int_mirror_verify.py` | 15,057 leaves, 0 uncleared; standard library, integers only |
| bit-exact against C++ | 0 differing bounds |
| leaf audit, 40 digits, 2 seeds | 81,205 legal points, 0 violations |
| `s3_containment_audit.py` on the new engine, 60 digits | 0 violations |
| negative controls | all fire: damaged trees 108/108, damaged leaves 96/96, dropped multipliers 1,566/1,618, merged siblings accepted only 62/5,162 |
| kernel controls | 189/189 table entries and 9/9 literals detected |
| coverage, table proof | step 3 results apply; the `frozen` audit confirms equal constants and domains |

During development a bug of mine dropped two angle slopes and gave a false 3,475 leaves for `ext_pos`. The containment audit reports 1,333 violations on that build (`s6_containment_on_buggy_build.log`). It is fixed in the shipped version.

## What step 5 needs if it switches

The reference is `src/s6_int_mirror_verify.py`; its header defines the leaf codes. Codes 0-4 are unchanged except for the node masks of charts 1, 2, 11, 12, 13. Beyond the step 3 checker, Lean needs:

1. The slope invariant in the form `S(x)-S(y) = sum q_i (x_i-y_i)` for `x` in the box and `y` in a subset `Y`, with the product, quotient, square root and square rules. The s3 rule is the case `Y` = box.
2. The chain rule for kernel sites that meet several cells (`site`).
3. The multiplier step: `F - k g > 0` and `g >= 0` imply `F > 0`.
4. Clipping: each rule is a one-line consequence of legality or of the hand-over rules.
5. The sine-law derivative formulas on non-degenerate triangles.
6. `(a+b-4)/(a w) <= E` when `c <= 4`.

The soundness of these six points is supported by the audits above and by the short arguments in the source comments. It has not been proved formally.

## Reproduce

```
python src/s6_run_all_audits.py                      # step 3 audits; exits 1 because of the faulty control
src\s6_native\build.bat s6_cgen s6_cgen              # MSVC
python src/s6_generate.py                            # rewrites workspace/s6_certs, about 1 min
python src/s6_int_mirror_verify.py                   # under 1 s on 28 processes
python src/s6_cert_audit.py                          # all s6 audits
```
