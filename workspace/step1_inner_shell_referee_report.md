# Step 1 — Hostile referee report: inner shell (`regions.h`, 14 regions), `iv.h`, `ker.h`, `ext.cpp`

**Verdict: no mathematical or computational flaw found. All 14 regions, `ker.h`, `iv.h`, `ext.cpp` survive.** Regions 3 and 5 and `ext.cpp` need sentences added to the write-up; no formula or constant changes.
An independently written verifier (own formulas for the implicit quantities, hardware round-up, no libm) closes the complete case analysis, all 14 shells and the exterior, with 0 uncleared boxes, at the author's radii and at compressed radii.
**Status: computer-assisted proof, checked twice; not formally verified.** PSD of the kernel, reduction and equality cases are Channel H's scope; here only their scripts were re-run.

## 1. What ran on this machine (Ryzen 9 8945HX, Windows 11, MSVC 14.44 Build Tools, nothing installed)
| run | boxes / nodes | uncleared |
|---|---|---|
| author `shell.cpp` + `ext.cpp`, unmodified, `/fp:precise` | **8,914,792** (4,339,859 certified; every per-region count equals `run.log`) | 0 |
| Channel H `myext.cpp`, full radii | 483,858 | 0 |
| Channel H `myext.cpp`, halved radii | 7,602,178 | 0 |
| **own verifier, author's radii**: 14 shells 36,616 + exterior 551,766 | 588,382 | 0 |
| **own verifier, compressed radii**: 14 shells 77,558 + exterior 65,546 | 143,104 (71,560 leaves) | 0 |
| own verifier, compressed, 2^-24 grid, Taylor degree <= 9 | 151,138 (75,577 leaves) | 0 |

`identities.py`, `verify4.py`, `ivtest.py`, `psd.py`, `cluster.py`, `strict.py` pass (`psd.py`: `/root` paths patched; `ivtest.py`: exe path patched). Input directories are byte-identical before/after (SHA-256).

## 2. How each formula was attacked
1. **Exact symbolic audit** (`s1_symbolic_audit.py`, 2,612 exact identities): I1–I5, `slope`, normalised `slope`, `Dq`, `nodeE`, `Ex`, the `C4` polynomial and the cluster expansions as polynomial identities on *every* cell and *every* branch of every `min`; base-term bookkeeping with an arbitrary `tau`; all trigonometric steps modulo sin²+cos²=1. Formulas in this script are transcribed by hand; the link to the compiled code is item 2.
2. **70-digit containment audit of the compiled code** (`s1_containment_audit.py`): author's `regions.h` on 35,247 informative legal points plus boxes around them, against F computed straight from its definition: 0 violations, no legal point wrongly skipped.
3. **Independent verifier** (`src/s1_native`): closed forms such as tan((x−y)/2)=(cos y−cos x)/(sin x+sin y) replace the author's fixed-point iterations; mean-value bounds by automatic differentiation replace first-order intervals. It passes the same 70-digit audit (52,758 informative points over both sets of radii, 0 violations) and rejects deliberately false claims in all 12 other shell charts and both exterior types (regions 5 and 6, one-box linear bounds, were not tested this way).
4. **Coverage audit** (`s1_coverage_audit.py`): 8.9M boundary-weighted legal triples, both sets of radii, 0 holes; deleting any one chart (8–10 as a block) does produce holes, so the test has power.

Independence limits: the *factorisations* are the same (they are forced by the zeros of F), and both programs read the same integer table (matched to `cert4.json` and to H's typed table). Items 2 and 4 are sampling; the proofs are items 1, 3 and the arguments below.

## 3. Per-region findings
Notation: e = side deficit, E = e/(aw), Xav = mean Delta-slope, Dq = [K(a,c,B)−K(0,c)]/a.

| region | identity re-derived | points attacked | verdict |
|---|---|---|---|
| 1, 11, 12 (type +, flat) | F/(aw) = (A/w)Xav/a + (B/w)Xav/a + Xav/a + E(m−1) − 2(a+b−π/2)⁺/(aw) | a+b>π/2 branch: 0 <= excess <= e because c <= π/2; ratios b/a, c/a, (π/2−b)/a at a→0; chart 11 needs a<=0.152 < 0.2 | PASS |
| 2 (type −, flat) | F/(aw) = … + E(m−3) | b+c, a+c, a+b >= π/2; a smallest WLOG; (π/2−b)/a = 1−m−Ew | PASS |
| 3 (type +, small a) | F/a = 1.128 s₁ − 1 + (A/a)Xav − Dq(c,B) − Dq(b,C) | B >= π/3 > 1.0; b >= c WLOG; **see note** | PASS_WITH_REPAIR (comment) |
| 13, 14 | same, corner charts | hand-over to region 5 needs s₁<=s₀, q<=q₀, a<=a₀: all tested | PASS |
| 4 (type −, small a) | F/a = 1.128 δ − 1 + … | B >= π/2 always (cos b' <= 0); C = π − C_vec | PASS |
| 5 (cluster +) | 750F/a >= g₁s₁ + g₂U | **see note** | PASS_WITH_REPAIR (write-up) |
| 6 (cluster −) | 750F/a >= g·δ | the dropped terms (102, 175.5, 333) are all >= 0 | PASS |
| 7 (perpendicular apex) | F/ρ | sign of angle deviations, both K-slopes at 90°, node term at Delta=90, straddling A=90° is refused, A-range 0.05997 > 0.059 | PASS |
| 8, 9, 10 (frame) | (6000/π)F/(XY) | coefficients 558, 140, 46, 175.5/24, 333/−213 on both sides of 90°; Z/(XY) <= h·sP·sQ/sR when the last angle is obtuse | PASS |

**Note, region 3.** `Dq` and the `tau(b−c)` term assume a <= π/8. The comment "returns F/a" is false beyond that: 44 of 44 sampled misses outside the contract have a > π/8. `shell.cpp` stays sound, because it only claims points with a <= 0.1 and an enclosure over a larger box still contains those. Repair: state "valid for a <= π/8, used for a <= a0".

**Note, region 5.** The `213·th·(2tan q+tan r)` term needs the case split the write-up omits. If B<90°, both deviations are at most asin of tan(a/2)(tan q+tan r)-type terms. If B>90°, N_C <= N_B + u·(cosB+cosC)/h, and the +333·min(S,W)N_B term absorbs 213·min(S,U)N_C since U<=W. I re-derived this, agreeing with H's repair. All loss terms increase in (a,q,s₁), so **one box suffices**: at the author's radii the smaller of my two bounds is 30.4 (region 5) and region 6 gives 53.7; at the compressed radii 19.8 and 41.6.

**Harmless code remarks.** `C5p`'s fallback `(sa.lo>0?cq:I(1))` would be wrong if reached, but sinc(a)>0 makes it unreachable. `u0.lo==u0.lo?…` in `slope` is a dead NaN test.

## 4. `iv.h`, `ker.h`, `ext.cpp`
- **`iv.h`: PASS.** With u=2⁻⁵³ the padding is sound because (1+u)³(1−4u)<1 and (1−u)³(1+4u)>1 (checked exactly): the margin is only one u, but it is a proof. The 1e-14 and 1e-12 pads rest on libm accuracy, which IEEE-754 does not guarantee. Measured here: at most 3.8e-16 absolute (0.85 ulp), a margin of at least 27. That is sampling, not proof; the independent verifier does not need it.
- **`ker.h`: PASS.** All cells and branches exact.
- **`ext.cpp`: PASS_WITH_REPAIR (write-up).** The mean-value step needs the segment midpoint→point to be feasible. Argument to add: the feasible set of each type is convex (linear inequalities); if a box contains both a feasible and an infeasible point it contains a degenerate one, where each angle is 0 or π, so sin A is not bounded away from 0 and the mean-value branch is not taken.
- **Coverage (proof).** The exterior discards only: a<=a₀ → B>=1.0 (type +) or B>=π/2 (type −), then 3/13/14/5 or 4/6, and 1/11/12 or 2 once B>=π−w₀; a>=π/2−X₀h → 8–10; b>=π/2−r₀ → 7; largest angle >=π−w₀ → 1/11/12 or 2. Charts 1|11|12 and 3|13|14 split at q=π/2−(middle side) against q₀ and a.

## 5. Bugs found in *my own* verifier while testing
The 70-digit audit caught two errors after I added a sharper tau-ridge bound: a wrong reflection of tau beyond 90° (used in the proof path) and an evaluation path returning slope 0 (I believe only the test mode reached it; it now fails closed). All results above were produced after both fixes. I also removed a vacuous check from my symbolic script.

## 6. Lean 4 roadmap
**Box count is solved: 8,914,792 → 71,560 leaves** (75,577 with 24-bit arithmetic; still closes at 22 bits with 81,689; fails at 21).

| charts | leaves (double) | | charts | leaves |
|---|---|---|---|---|
| 1 / 11 / 12 | 9,006 / 58 / 78 | | 5, 6 | 1 + 1 |
| 2 | 8,965 | | 7 | 5,965 |
| 3 / 13 / 14 | 7,049 / 4,616 / 526 | | 8 / 9 / 10 | 23 / 25 / 49 |
| 4 | 2,424 | | exterior + / − | 26,127 / 6,647 |

- Where it came from: mean-value bounds (region 4: 2,739,812 → 2,199 nodes; region 7: 4,126,388 → 15,653, same radii), then larger shells (exterior 551,766 → 65,546 nodes).
- Radii (`src/s1_compressed_config.json`): w₀=0.6 (0.36 when a<=a₀), a₀=0.27, cluster/apex split a=0.13, r₀=0.05, s₀=0.14, q₀=0.13, X₀=0.5. These are near a one-at-a-time optimum: no tested change saves more than 1%. **Counts are achieved upper bounds, not proven minima.**
- **The bottleneck is now arithmetic per box.** The leaves cost 3.1·10⁸ interval multiplications/divisions (about 4,100 each), and 78% of all such work is inside sin/cos/atan/asin. I expect plain `decide +kernel` on this to be too slow, but have not benchmarked it. `native_decide` adds a compiler-trust axiom.
- Recommended order: (1) work in units of π/8, so kernel cells are integers and the table is exact; (2) use coordinates in which trig depends on one variable, with a once-proved table of dyadic sin/cos enclosures; (3) export the split tree plus centre and test type per leaf, so Lean only checks; (4) benchmark 100 leaves in the kernel before formalising all charts; (5) start with 5, 6, 8, 9, 10: 99 leaves in total.
- Caveat: the 24-bit figure simulates outward rounding of every interval operation; chart end-points such as a₀·8/π are still 53-bit doubles and must become rationals.
- Analytic lemmas needed: the identities of `s1_symbolic_audit.py`, the coverage argument, the two cluster inequalities, monotonicity of sinc, atan(y)/y, asin(y)/y.

## 7. Reproduce
`src/s1_native/build.bat`, then `python src/s1_*.py` (each exits 0). `s1_run_originals.py` uses MSVC builds of the copies in `workspace/s1_run/{orig,ref}`. Logs: `workspace/s1_run/logs/`.
