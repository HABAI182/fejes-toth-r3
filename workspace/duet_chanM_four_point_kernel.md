
channel-m-four-point-kernel
H
 
There is one true cutoff dimension for four-point kernels, and it is at most 17.
Part 1. The no-go theorem
1.1 Dimension lemma [proved]
If an exact k-point kernel exists in Rd, one exists in Rd−1. So each k has a single cutoff D(k), and one bad dimension kills all higher ones.
Proof for k = 4. Let Cd=2d(d−1)π and let F≥0 be the slack in Rd. Fix a unit e and take x1,…,x4⊥e. Independently, set yi=xi with probability p=dd−1, and yi=e otherwise. Define
Kx1,x2′(x3,x4)=p−2EKy1,y2(y3,y4).
For fixed y1,y2 the average over y3,y4 is PSD in (x3,x4), so K′ is PSD.
E∑θ(yi,yj)=p2∑θ(xi,xj)+6p(1−p)π.
6Cd−6p(1−p)π=6p2Cd−1.
Hence EF(y)=p2[6Cd−1−∑θ−∑K′]≥0. ∎
It also works on finite angle sets containing 0° and 90°. So a pass in d=17 is a pass in d=4,…,16 on the same set.
Known values: D(2)=2 and D(3)=3, from your theorem and the three-point no-go.
1.2 Theorem [proved, computer certificate]
No exact four-point Borel kernel exists in Rd for any d≥18.
An exact kernel is bounded (the earlier argument uses only Cd), so average it over O(d).
Any four lines lying in two orthogonal planes are in the support of an equality measure. So 6Cd−∑θ−∑K=0 on all of them, and Kx,wμ=0.
The certificate gives an integer λq to each of 979 such quadruples on a 6° grid in d=18, with two properties:
∑qλq(6Cd−∑θ)=−10100093π<0, exactly.
∑qλq∑K is a sum of traces ⟨A,S⟩ with S⪰0 and all 34 matrices A≻0 on the allowed subspace.
By step 2 the two sums must be equal. One is negative and the other is not. Contradiction. ∎
Then 1.1 gives every d≥18.
$ python3 nogo4_verify.py cert_d18.json
d=18 N=15 quads 979, max|lam| 9374483
(1) sum lam*(6C-sum theta) = pi * (-100093/10) = -31445.1
(2) 34 blocks positive definite in ball arithmetic; smallest pivot 78.7
CERTIFICATE VERIFIED

It runs in under a second. Part (1) is rational arithmetic and part (2) uses 300-bit Arb balls. A compact version with 119 quadruples on a 15° grid does the same for d≥20.
Bookkeeping check: I built random invariant kernels from actual vectors in R5, R7 and R18. Their sums match the certificate's index formulas to 10−14. A second, older program finds the same obstruction.
1.3 Why equality cases stop at 18 [numerical]
I treated d as a real number and looked for where the equality conditions turn contradictory:
Table
Grid step	22.5°	18°	15°	11.25°	10°	9°	7.5°	6°
critical d	22.7	20.5	19.5	18.6	18.4	18.3	18.1	17.9
The values fit 17.5+c⋅step2. So equality conditions alone should never reach d=17. At d=17 they are still compatible with positivity on a 3.75° grid.
Gleason does apply to every pair x ≠ w once d ≥ 5, but it does not force a contradiction.
Part 2. Gleason-forced identities for d ≥ 5
2.1 The formulas [proved, checked to 1e-13]
Let a=θ(x,w), let P be the plane through x,w, let n,n′⊥P with δ=θ(n,n′), and put D=2dπ.
For any frame n1,…,nd−2 of P⊥, equality measures give ∑iKx,w(⋅,ni) independent of the frame. Since dimP⊥≥3, Gleason gives
Kx,w(n,n′)=α(a)+β(a)cos2δfor every pair x,w.
With q=α(0), the equality conditions then force:
Table
Quantity	Forced value
α(90°)	−D
β(0)	D−(d−1)q
β(90°)	(d+1)D+q
α(a)+α(90°−a)	q−D
β(a)+β(90°−a)	(d+2)D−(d−2)q
The mixed term is determined completely:
Kx,n(w,n′)=41[π−d3π−a−δ−α(a)−α(δ)−β(a)cos2δ−β(δ)cos2a].
2.2 Why this doesn't kill d = 5
In the three-point problem, Gleason fixed the last free function. Here three things stay free:
the number q
the parts of α and β that are odd about 45°
everything inside a single plane, where Gleason says nothing
Free parameters left after all equality conditions and Gleason [numerical]:
Table
Step	30°	22.5°	18°	15°	11.25°	9°
d=5	15	23	47	63	129	225
The count grows quadratically and is the same for d=5, 8 and 18 at every step I compared.
2.3 What does get tight as d grows [proved]
Positivity needs M(a)=(d−2)α(a)+β(a)≥0, while the formulas force
M(a)+M(90°−a)=d2π.
This budget shrinks like 1/d. It squeezes the kernel, and I think it's what makes high dimensions fail (that last step is my reading, not a proof).
So your proposed theorem changes shape: Gleason alone gives no four-point no-go at d=5. A no-go for 5≤d≤17 would need a different obstruction, and I found none.
Four-point kernels survived every break attempt, even in dimension 17.
Part 3. Trying to break them
3.1 Pairs of nearly equal angles [numerical]
This is where three-point kernels in R4 give themselves away. The entries are the best margin t∗ on non-equality quadruples, with equality exact. Complements, 0° and 90° are always included.
Table
Angles	3-pt, d=3 (works)	3-pt, d=4 (fails)	4-pt, d=4	4-pt, d=5	4-pt, d=10	4-pt, d=17
5, 5.2	0.143	0.0013	0.369	0.319	0.184	0.129
10, 10.4	0.307	0.0055	0.519	0.359	0.208	0.166
20, 21	0.472	0.023	0.815	0.651	0.469	0.397
5, 5.02	not run	not run	0.252	0.138	0.094	0.080
1, 1.04	not run	not run	0.076	0.067	0.054	0.050
2, 2.1	not run	not run	0.151	0.132	0.107	0.089
0.1, 1	not run	not run	0.0054	0.0048	0.0046	0.0046
A failing kernel's margin collapses with the difference of the two angles. Four-point margins stay comparable to the angles themselves in every dimension tested. That is the pattern of the case that works.
3.2 Larger sets, all in d = 17 [numerical]
By the dimension lemma, each pass also covers d=4 to 16.
Table
Angles (plus complements, 0°, 90°)	Quadruples	Smallest slack found
5, 5.2, 10.2 (kills 3-pt in R4)	1,952	0.057
1, 2, 2.1	2,056	0.0070
5, 5.1, 45	961	0.023
2, 2.1, 5, 5.1	8,109	0.010
1, 15, 30, 45	3,680	0.0065
3, 19.5, 22.5, 25.5, 45	12,331	0.036
These runs only asked for a small positive margin, so the slacks are not optimal values. The sets include all quadruples with those angles, so near-coplanar and near-orthogonal ones and both equality families are covered.
Independent check: for the first row I rebuilt all 1,952 quadruples from vectors in R17. The equality error is 2.5⋅10−9 and the smallest slack elsewhere is 0.057.
3.3 Do non-equality cases lower the cutoff?
Not on the coarse grids. With all quadrupl

--- [PART 2] ---

es included, the 22.5° grid still passes at d=22.6 and the 18° grid at d=20.4, right up to the equality-only thresholds in Part 1.
3.4 What this does and doesn't show
Proved: 3≤D(4)≤17.
Suggested by the numbers: D(4) is well above 4.
Not shown: that an exact kernel exists in any d≥4. Passing finite sets is necessary, not sufficient.
I did not run your whole list of angles as one set, because it has too many quadruples for this machine. I split it into the overlapping sets above.
A simple global kernel in R⁴ isn't in hand: the natural piecewise-linear design fails at all three step sizes I tried.
Part 4. Simple kernels in R⁴, and the verdicts
4.1 How many azimuthal modes are needed? [numerical]
Table
Modes used	5, 5.2	5, 5.2, 10.2	your 14 angles (60,261 quadruples)
0 to 1	infeasible	infeasible	not run
0 to 2	0.3691	0.3286	feasible, slack ≥ 0.0043
0 to 3	0.3691	0.3286	not run
0 to 4, 6, 8	0.3691	not run	not run
M = 2 is the minimum, and higher modes gain almost nothing. So the azimuth can be explicit:
Kx,w(y,z)=S0+S1cosΔ+S2cos2Δ,
where each Sm depends only on the angles to x and w.
4.2 No fully smooth closed form [proved]
If K were continuously differentiable in the angles, ∑K would be too. On four lines in one plane ∑K=6C−∑θ exactly, and that has a corner whenever two lines meet. So polynomials in cosa,sina,a can't work without ∣⋅∣-type terms.
4.3 A piecewise-linear kernel that is exact on the whole equality set
Construction [proved, checked numerically]. Round all positions to a grid of step h with shared random shifts, and average a finite table over the rounding. Averages of PSD kernels are PSD. If the table satisfies equality at grid points, the kernel satisfies it at every equality quadruple. On 3,000 random off-grid ones the error was at most 1.5⋅10−8.
So only the inequality is left. I minimized the worst violation v (slack ≥ −v everywhere) by cutting planes with random sampling and local descent:
Table
Step h	Unknowns (all modes)	v, modes 0 to 2	v, all modes	Worst slack found
45°	90	at least 0.59	0.606	−0.616
30°	1,165	0.167	0.141	−0.240
22.5°	6,781	0.077	at least 0.014	−0.110
Each v is a lower bound on the violation for that design, so none of the three can be exact.
The violation falls roughly like h3. That is convergence, not exactness at a finite step. In R³, 22.5° was already exact.
The worst quadruples are spread out, not clustered near equality. An example has angles 25, 68, 81, 42, 82 and 82°.
The 22.5° search used about 3.5 million slack evaluations. I used adaptive random descent, not L-BFGS, because the slack has corners.
The 22.5° all-mode number comes from a single round, so its true value is probably higher.
4.4 Verdicts
(a) Four-point no-go for all d ≥ 5: NO-GO as stated. It is proved for d≥18. For 5≤d≤17 it's open, and all my evidence points the other way.
(b) Global four-point proof in R⁴:
Piecewise-linear table plus box search: NO-GO. No table was exact. The R³ check took 8.9 million boxes in 3 variables, and the same resolution in 6 would take about 1014.
Four-point method itself: still open. Nothing found rules it out.
4.5 What I'd do next
I suggest dropping the table and working with the three-mode form in 4.1. Its azimuth is explicit, and the formulas in Part 2 already fix much of it. The goal would be to guess S0,S1,S2 in closed form from high-precision solutions.
If that stalls, the d≥18 theorem and the dimension lemma stand on their own and would fit well beside the three-point no-go.
The archive has every script, both certificates and a README.

Ft4pt.tar
GZ

Message



ChatTasksMake
