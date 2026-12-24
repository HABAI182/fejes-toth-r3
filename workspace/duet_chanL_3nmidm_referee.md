Part 1B. Exact patches
Patch 1 (heights). In height and longitude coordinates the sphere's metric is dh² + cos²h dγ² ≤ dh² + dγ². So θ(w, w′) ≤ √(γ² + Δh²) always, opposite signs included. In your corner γ = π/2 − ε², h = −h′ = ε, the gain is ε² and the bound allows (4/π)ε². The text should say that heights are signed, after choosing representatives with angle γ ≤ π/2.
Patch 2 (cut constants and the choice of e).
At one cut, the gain divided by a·b_j is at most [(a/b)/(½ + c)]·x(1 − x) + [b_j/a]·y(1 − y).
Since a/b → ½, the first factor tends to 1/(1 + 2c). The second is at most (1 − 2c)(1 + o(1)). Both are below 1 − c.
Let A = Σ|u − u′| over pairs near e, and Q = M(Σ|u| + Σ|h|). The cuts give A + ΣG ≤ (1 − c)Loss + τQ, with τ as small as we like.
The choice of e gives a·Σ|u| ≤ 2A(1 + o(1)). The triangle inequality gives a·Σ|h| ≤ Loss + b·Σ|u|.
So Q ≤ C(Loss + τQ), and therefore Q ≤ 2C·Loss. That closes the apparent circle.
Patch 3 (pair estimates). Estimate (a) is false for large coordinates.
Counterexample: take x on arc 12 and y on arc 13, both at angle π/4 from e₁. Then err = −0.131, but (a) claims at most −0.393. For x and y at equal angles r it holds only up to r = 0.138.
Fix: state (a) and (b) for coordinates ≤ ε ≤ 0.1, and send every pair with a stray through (c).
Worst constants found [numerical, 5 million pairs per scale]: C = 1.1 in (a), 0.77 in (b), 1.64 in (c). The proof only needs some finite C.
Patch 4 (gap).
Write u for the coordinate of cluster i toward j, and v for minus the coordinate of cluster j toward i. A rotation moves u and v by the same amount, so it can't close a gap. This settles your opposite-sign worry.
At the minimising R, 0 is a median of the two clusters together, up to O(ε′n).
If 0 is not a 0.45-quantile of both, then every cut inside the gap has n_i − n_j ≥ (0.2 − o(1))n.
That loses (0.04 + 0.01 + 0.01)n²/6 = 0.01n², so ℓ ≥ (0.01 − o(1))·n²g.
The slack lemma must then be used with a small fixed multiplier, so that shifting by g costs less than ℓ.
Patch 5 (slack lemma, clean proof). Let q be the quantile level. At a cut (±t, ±t), let α, β, γ, δ be the masses of the four quadrants, with α the corner beyond both cuts. The quantiles give α + β ≤ 1 − q and α + γ ≤ 1 − q. Then
αδ + βγ ≥ [2√2(1 − q) − (3 − 4q)]·α, which is 0.3556·α at q = 0.45.
Integrate over t and add the four sign patterns. Each pair is counted at most twice, so
E min(|ΔX|, |ΔY|) ≥ 0.3556·E min(|X|, |Y|).
My adversary over atomic distributions got the ratio down to 0.68, never below the bound.
Part 1B, continued. Patches for the finishing step
Patch 6 (strays that aren't dangerous). The −0.33·n·μ_x bound is right only with the 0.45-quantile on the smaller-coordinate axis pair, and the text doesn't say so.
With the quantile: the supremum is −0.336.
Without it: the total can be +0.207·n·μ_x. Take x at angle π/4, with the whole third cluster at −μ_x/cos(π/4) on that axis pair.
Patch 7 (dangerous, main axis, m_x > L₁κ). Three facts must be written out.
μ_x is far smaller than m_x. Dangerous means n/L points have third coordinate ≥ μ_x/(L·m_x), and all but ε′n coordinates are ≤ ε′. So μ_x ≤ Lε′m_x. Without this, the same-cluster term √(ρ² + μ²) − ρ can reach 0.414·μ, which beats the margin 0.061.
Domination must be used at level 1/L₁, not β. At level β the cost is about βn²κ and the gain is only cβ²n²κ, which fails. At level 1/L₁ the cost is at most 2βn·C·n·μ_max and the gain is at least c·n²·μ_max/L₁³. So β ≤ c′/L₁³ is enough.
The remaining points give at most (0.55/√2 − 0.45)·n·μ_x = −0.061·n·μ_x, plus (C/L₁)·n·μ_x. I confirmed −0.061 with the exact cut law. In general any quantile level above √2 − 1 = 0.4142 works.
Patch 8 (no double counting). Remove the strays and the at most 2βn special points from the slack sum first. The quantile drops only to 0.45 − O(β + ε′), still above 0.4142. The special points then pay for themselves by patches 6 and 7.
Domination lemma, proof. Let axis pairs 12 and 13 each have ≥ βn points beyond λ.
If cluster 1 has ≥ βn/4 of each, the table in patch 5 gives slack ≥ cβ²n²λ.
If not, say cluster 1 has fewer than βn/4 on 12. Then cluster 2 has more than 3βn/4, and at least 3βn/8 of them on one side. The cells differ by about βn/4 for every cut in (0, λ), so ℓ ≥ cβ²n²λ.
Order of constants. Choose L, then L₁ ≥ CL, β ≤ c/L₁³, ε ≤ 0.003, ε′ ≤ c·min(β²/L₁, ε/L₁), then M₀. Each constant depends only on earlier ones. Slack and ℓ are used six times: small error terms, strays, points that aren't dangerous, domination at β, domination at 1/L₁, and the gap. Each use takes a fixed small fraction, so the total fits.
Verdict on Part 1: PASS_WITH_REPAIR. S(X) ≤ (π/6)(M² − 1) holds for all M ≥ M₀ with 3 ∤ M, given your integral theorem and its equality classification.
Part 2A. Trying to break (TR) [numerical]
I maximised min_T Δ(T) by annealed ascent. Starts were random, near balanced and unbalanced frames, near {e} ∪ e^⊥, clustered, and near cube axes.
Table
M	starts	best min_T Δ	best local maximum below 0
4, 5	20,000 each	2e-15	none seen
6	20,000	−5e-14	−1.2566
7	20,000	2e-15	−1.5708
8	35,000	2e-15	none seen
9	20,000	−3e-9	−1.1220
10	35,000	−2e-9	−1.5708
11	35,000	−2e-15	none seen
12	20,000	−6e-9	−1.0472
13	11,000	−6e-9	−1.1026
14, 17	5,000 each	−5e-15	none seen
16	5,000	−1e-8	−1.5390
19, 20, 25	1,500 each	2e-15	−1.5708 or lower
The supremum looks like exactly 0, and the best configurations always had S = f(M).
Symmetric codes. All are clearly negative.
Table
Lines	M	min_T Δ
Icosahedral 6	6	−0.851
Icosahedral 10	10	−1.672
Icosahedral 15	15	−2.513
Icosahedral 31	31	−5.195
Cube 3 + 4	7	−1.295
Cube 3 + 6	9	−1.047
Cube 4 + 6	10	−0.441
Cube 3 + 4 + 6	13	−1.103
Regular cones with up to 3 axis lines never went above 0 either, for M = 7, 8, 10, 11 and 13.
Infinitesimal test. A counterexample at large M would have to be a tiny perturbation of a frame (see Part 2B). I therefore maximised the first-order problem separately, for cluster sizes from (1,1,1) to (6,6,6), including unequal ones. The supremum was 0 every time.
Part 2B. What I can prove about (TR)
Fact 0. Averaging over all triples proves (TR) whenever S ≤ (π/6)·M(M − 1)(M − 3/2)/(M − 2) = (π/6)(M² − M/2 + ½ + 1/(M − 2)). So a violator must be within about πM/12 of the integral bound.
Lemma P (planar pairs, every b ≥ 2) [proved]. Let b lines lie in a plane with pairwise angles γ, and let δ′ = πb²/8 − Σγ. There is a random pair of distinct lines, each line equally likely, with
E(π/2 − γ) ≤ 4δ′/b.
Proof.
For a quarter-turn cut at φ, let F(φ) be the difference of the two cell counts. It is an integer, F(φ + π/2) = −F(φ), and δ′ = (π/8)·mean(F²).
π/2 − γ(y, z) is the distance from z to y turned by 90°. F jumps by −2 at each line and by +2 at each turned line. So −F/2 is a flow that carries the lines to the turned lines, at cost at most (π/2)·mean|F|.
Matched first in, first out, no line is paired with itself when b ≥ 2. That would need a quarter turn free of all other markers.
So E(π/2 − γ) ≤ (π/2b)·mean|F| ≤ (π/2b)·mean(F²) = 4δ′/b, because |F| ≤ F² for integers. ∎
Theorem B [proved]. (TR) holds for every M ≥ 3 and every X ⊂ {e} ∪ e^⊥.
Proof. With a ≥ 1 lines at e and b ≥ 2 in e^⊥, take T = {e, y, z} with (y, z) from Lemma P. The average of Δ(T) is E(π/2 − γ) − 4δ′/b ≤ 0. If a = 0 or b ≤ 1, use Fact 0. ∎
Theorem C [proved, given your integral theorem]. Let X_M violate (TR), with M → ∞. Then every weak limit of the X_M is a balanced orthonormal frame.
Proof.
By Fact 0 the energy tends to π/3, so a limit is ⅓δ_e + ⅔ν.
Averaging over the triples that contain x gives P(x) ≥ πM/3 − O(1) for every x. So every line is within o(1) of the equality set.
Suppose ν is not a cross. Take z uniform among the a lines near e. Take (w, w′) from Lemma P, applied to the directions of the b lines near e^⊥.
The constant terms add to exactly πM − 3π/2. What remains is at most E(π/2 − γ) − 4δ′/b − (c/a)·Loss, by the Case I cut inequality. The tilts change the perimeter by o(1)·(c/a)·Loss.
So the average of Δ(T) is ≤ 0, a contradiction. ∎
Theorem D (balanced frames, first order) [proved]. Take three clusters of m lines near a frame, so that on each axis pair the two clusters have the same multiset of coordinates. Then some T has first-order Δ(T) ≤ 0.
Proof. Follow equal coordinates x₁ → x₂ → x₃ → x₁′, and let x₂′ and x₃″ be the points matched to x₁′ and x₁. The triples (x₁, x₂, x₃), (x₁′, x₂, x₃), (x₁′, x₂′, x₃) and (x₁, x₂, x₃″) each miss on a single axis pair. Let κ be the smallest miss. In that triple, each of the three clusters saves at least (2 − √2)κ, because √(p² + q²) ≤ |p| + |q| − (2 − √2)·min(|p|, |q|). So Δ ≤ κ − 3(2 − √2)κ = −0.757κ. ∎
Part 2C. Why the natural proofs fail, and what is left
No-go 1: remove every line equally often [exact]. This stronger version would be a neat matching statement, but it is false at M = 5. Take a double line y, y and three lines at 60° in y^⊥. Then S = 4π = f(5), and the best uniform random triple has mean perimeter 19π/15. The version needs 13π/10, so it misses by π/30. It also fails numerically at M = 7 and 8. I found no failure at M = 6 and 9.
No-go 2: any argument valid for real weights [exact construction, checked numerically]. (TR) is false if lines may carry non-integer weights. Put weights 0.4, 0.8, …, 0.8, 0.4 near e₁ and 0.8 near e₂, interleaved at spacing d along the circle e₁e₂. Put the matching weight on e₃. At total weight 14.4 every triple has Δ ≥ +0.2d. So your kernel inequality alone, or any fixed weighting of it, can't prove (TR). The proof has to use that each line counts as a whole one.
No-go 3: one random 3-cell cut for all configurations [proved]. Theorem A would extend to every X if some random partition of all lines into 3 cells had P(separated) ≥ 2θ/π for every pair. Then orthogonal lines would always be separated, which gives a proper 3-colouring of the orthogonality graph. The Kochen–Specker theorem forbids that. My script confirms it on Peres' 33 lines.
Your suggested choices of T
Maximum perimeter: fails at M = 6. On the circle e₁e₂ put lines at 0 and 1.1d, and at 90° + d and 90° + 2.1d, plus a double e₃. With d = 0.01 the maximum-perimeter triple has Δ = +0.001, while the best triple has Δ = −0.019.
Weighting by perimeter or by the kernel: if the argument also works for real weights, no-go 2 applies.
Status
3 | M: proved, by your theorem.
3 ∤ M, M ≥ M₀: proved, with the repairs in Part 1.
3 ∤ M, 8 ≤ M < M₀: open.
(TR): open in general, and proved in the cases of Part 2B.
What is left for large M. Near a frame, (TR) splits into three one-dimensional matching problems, one per axis pair. Each one alone works, by the argument of Lemma P. The missing step is a single triple that serves all three when the coordinates don't match exactly. Theorem D settles the exactly matched case.
I suggest attacking that gluing step next, since Theorem C says every large counterexample must live there. It would give (TR) for large M only. The range from 8 up to that threshold would still need an explicit constant or a new idea.
To rerun everything, unpack the archive and run sh run_all.sh. It took under 2 minutes here.