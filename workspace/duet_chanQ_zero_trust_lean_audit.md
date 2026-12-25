=== step_1347.json ===
Verdict: no FAIL. Every statement you pasted in full says what it should, but the paper must avoid three overclaims.
Component 1 (integral and discrete bounds): PASS_WITH_MINOR_CAVEAT. It isn't the whole 1959 conjecture.
Component 2 (optimal measures): PASS_WITH_MINOR_CAVEAT. The decomposition holds for measures on lines, not on the sphere.
Component 3 (three-point no-go): PASS_WITH_MINOR_CAVEAT. It excludes exact Borel certificates, not approximate ones.
Component 4 (discrete modules): PASS_WITH_MINOR_CAVEAT on the complete statements. violating_structure was cut off in your paste, so I give no verdict on it.
What I did: I built Lean 4.38.0-rc2 and Mathlib in the sandbox, retyped your definitions and proved my own audit lemmas against them. They have no sorry and use only the three standard axioms.
What I didn't do: I did not compile your project, so "compiles, zero sorry, leanchecker clean" is your report, not my check. I also worked on your earlier proof channels, so this is not an outside referee.
The four components and the publication wording follow in five messages. The Lean files are attached.

Lean audit.tar
GZ
Download
Component 1: PASS_WITH_MINOR_CAVEAT
"[Lean]" marks what I machine-checked myself.
Angle: lineAngle = arccos|⟨x,y⟩| always lies in [0, π/2] and is unchanged by x → −x. [Lean]
Measures: the quantifier covers every Measure S2 with total mass 1. S2 carries its Borel σ-algebra [Lean], and there is no evenness, continuity, symmetry or finite-support condition.
Bochner junk value: a non-integrable function would integrate to 0 and make the bound trivial. That can't happen here: θ is integrable on μ×μ, and the iterated integral equals the product integral. [Lean]
Integral constant: π/3 is right, and hypotheses_nonvacuous attains it.
TargetDiscrete: (π/3)M² is right for ordered pairs. The diagonal contributes 0.
TargetDiscretePairs: πM²/6 is right for unordered pairs. The two forms are equivalent. [Lean]
Planar constant: π/4 is right and attained. [Lean] Your excerpt has no sharpness lemma for it, so you could take dim2_sharp from my file.
Domain traps: repeated lines are allowed, as they must be. M = 0 is harmless. Unit norm is assumed only where needed.
Hidden hypotheses: none. target_proof : TargetProp has no arguments, so the cyclic inequality is discharged. IsPSDKernel and the kernel appear only in the proof, so they can't weaken the statement.
Caveat: the conjecture is stated for every number of lines M (Bilyk and Matzke, Conjecture 1.1). Your Lean theorem settles the integral form and the case 3 | M. For other M, the bound (π/6)M² on unordered pairs exceeds the conjectured value by exactly π/6.
Suggested fix: the docstrings "Fejes Tóth's 1959 angle-sum conjecture in ℝ³" and "The full target in ℝ³" should say "integral form, and discrete form for 3 | M".
Component 2: PASS_WITH_MINOR_CAVEAT
optimal_measure_classification is an unconditional "if and only if" for every Borel probability measure on S². I found no loophole.
Antipodal asymmetry: handled. Only the total mass of {e, −e} is fixed, so 1/3 at +e and 0 at −e is allowed. The equator condition tests only sets with A = −A, so ν may be lopsided. A random non-even example gave π/3 to within 6·10⁻¹⁰.
Mass elsewhere: impossible. 1/3 + 2/3 uses the whole probability, and poles and equator are disjoint.
μ.real trap: toReal sends ∞ to 0, but μ is a probability measure, so this can't occur.
Quarter turn: IsQuarterTurn forces J² = −1 on e^⊥, so J is a true ±90° rotation there. [Lean] The sign doesn't matter on lines.
Test sets: A ranges over symmetric Borel sets of ℝ³. Every symmetric Borel subset of S² arises this way, so nothing is lost. [Lean]
Null sets: no "almost everywhere" clause is hidden. The conditions are exact equalities of masses.
Independent check by hand: with p the equator mass, π/3 − E = (3π/4)(p − 2/3)² + (Fourier terms ≥ 0). The Fourier terms vanish exactly when the equator part is quarter-turn invariant on lines. This matches your energy formula.
The paper can claim, as Lean theorems:
Every Borel probability measure on S² has mean line angle at most π/3, and this is sharp.
For 3 | M, any M lines in ℝ³ have angle sum at most πM²/6 over unordered pairs. This is the conjectured value.
For every M, the conjectured bound holds up to an additive π/6 over unordered pairs.
Equality in (1) holds exactly when, as a measure on lines, μ = (1/3)δ_e + (2/3)ν, with ν on e^⊥ and invariant under a quarter turn about e.
For d ≥ 4 there is no jointly Borel family of PSD kernels satisfying the three-point inequality exactly at C_d. For d = 3 there is one.
For every M, the conjectured bound holds when all lines lie on three mutually orthogonal great circles, or on one axis and its equator.
Don't write:
"We prove Fejes Tóth's 1959 conjecture", without "integral form, and 3 | M".
"The orthonormal frame is the unique maximizer".
"μ = (1/3)δ_e + (2/3)ν on S²", without "as measures on lines".
"Three-point bounds cannot prove the conjecture for d ≥ 4", until the gap theorem is in Lean or its hand proof is in the paper.
"The conjecture holds for all large M", as a Lean result.
Suggested abstract sentence: "We prove the integral form of Fejes Tóth's conjecture in ℝ³, and hence the discrete conjecture whenever the number of lines is divisible by three, and we classify all optimal measures. The proofs are formalized in Lean 4."
Before submission:
Add the gap theorem. It is the most valuable change.
Add the decomposition converse, dim2_sharp and floor_attained from my file.
Correct the two docstrings.
Run #print with full names on TargetProp, IsFrameMixture, IsThreePointKernel and Violates. This rules out a second definition with the same short name in a nested namespace, which excerpts can't show.
Have someone outside rebuild from a cle

=== step_1353.json ===
optimal_measure_classification is an unconditional "if and only if" for every Borel probability measure on S². I found no loophole.
Antipodal asymmetry: handled. Only the total mass of {e, −e} is fixed, so 1/3 at +e and 0 at −e is allowed. The equator condition tests only sets with A = −A, so ν may be lopsided. A random non-even example gave π/3 to within 6·10⁻¹⁰.
Mass elsewhere: impossible. 1/3 + 2/3 uses the whole probability, and poles and equator are disjoint.
μ.real trap: toReal sends ∞ to 0, but μ is a probability measure, so this can't occur.
Quarter turn: IsQuarterTurn forces J² = −1 on e^⊥, so J is a true ±90° rotation there. [Lean] The sign doesn't matter on lines.
Test sets: A ranges over symmetric Borel sets of ℝ³. Every symmetric Borel subset of S² arises this way, so nothing is lost. [Lean]
Null sets: no "almost everywhere" clause is hidden. The conditions are exact equalities of masses.
Independent check by hand: with p the equator mass, π/3 − E = (3π/4)(p − 2/3)² + (Fourier terms ≥ 0). The Fourier terms vanish exactly when the equator part is quarter-turn invariant on lines. This matches your energy formula.
Caveat 1: μ = (1/3)δ_e + (2/3)ν is false as an equality of measures on S². For example, μ may put its pole mass at −e. It is true on symmetric Borel sets, which means on the projective plane.
Caveat 2: IsFrameMixture.decomposition gives only one direction. The converse is true, and I proved it for your exact conclusion. [Lean] Adding isFrameMixture_of_decomposes lets the paper state the decomposition itself as the classification.
Caveat 3: the maximizer is far from unique. For M = 6, two copies of the pole plus four lines at 0°, 45°, 90° and 135° on the equator are also optimal. Don't write "only the orthonormal frame".
Caveat 4: IsFrameMixture alone doesn't say that μ is a probability measure. Always state that hypothesis beside it.
Component 3: PASS_WITH_MINOR_CAVEAT, and this one matters most
Constant and orientation: C_d = (d−1)π/(2d) is right, and 3·C_3 = π. Integrating the inequality against μ³ gives ∬θ ≤ C_d, so it is the right certificate.
Symmetry in IsPSDKernel: it is imposed, and it costs nothing. If K_x has only nonnegative quadratic forms, (K_x(y,z) + K_x(z,y))/2 satisfies the same inequality, as one sees by averaging the cases (x,y,z) and (z,y,x). [Lean]
Boundedness: not assumed. |K| ≤ 9C follows from the definition, with no measurability used. [Lean]
Continuity, O(d)-invariance, evenness, Gleason: none appears in the statement.
Non-vacuity: real. three_point_kernel_iff has an actual witness at d = 3. Since kernel_psd type-checks there, it is the same PSD predicate.
The hypothesis 3 ≤ d: kernels also exist for d = 1 [Lean] and d = 2, where K_x(y,z) = π/4 − θ(y,z) works. So write "for d ≥ 3, if and only if d = 3".
The caveat: joint Borel measurability is standard, but it is not free. I proved this equivalence. [Lean]
There is no exact kernel at C, even without measurability ⟺ for some ε > 0, there is no Borel kernel at C + ε.
⇐ Round x, y, z to a countable dense set. An arbitrary kernel at C becomes a Borel kernel at C + ε.
⇒ Kernels at C + 1/n have a pointwise ultralimit at C. The limit keeps everything except measurability.
So your theorem excludes a Borel certificate exactly at C_d. As stated, it does not exclude certificates at C_d + 1/n for every n, and those would still prove the conjecture in dimension d. It therefore doesn't show that "the three-point method fails for d ≥ 4".
Exact fix: export th

=== step_1351.json ===
Component 3: PASS_WITH_MINOR_CAVEAT, and this one matters most
Constant and orientation: C_d = (d−1)π/(2d) is right, and 3·C_3 = π. Integrating the inequality against μ³ gives ∬θ ≤ C_d, so it is the right certificate.
Symmetry in IsPSDKernel: it is imposed, and it costs nothing. If K_x has only nonnegative quadratic forms, (K_x(y,z) + K_x(z,y))/2 satisfies the same inequality, as one sees by averaging the cases (x,y,z) and (z,y,x). [Lean]
Boundedness: not assumed. |K| ≤ 9C follows from the definition, with no measurability used. [Lean]
Continuity, O(d)-invariance, evenness, Gleason: none appears in the statement.
Non-vacuity: real. three_point_kernel_iff has an actual witness at d = 3. Since kernel_psd type-checks there, it is the same PSD predicate.
The hypothesis 3 ≤ d: kernels also exist for d = 1 [Lean] and d = 2, where K_x(y,z) = π/4 − θ(y,z) works. So write "for d ≥ 3, if and only if d = 3".
The caveat: joint Borel measurability is standard, but it is not free. I proved this equivalence. [Lean]
There is no exact kernel at C, even without measurability ⟺ for some ε > 0, there is no Borel kernel at C + ε.
⇐ Round x, y, z to a countable dense set. An arbitrary kernel at C becomes a Borel kernel at C + ε.
⇒ Kernels at C + 1/n have a pointwise ultralimit at C. The limit keeps everything except measurability.
So your theorem excludes a Borel certificate exactly at C_d. As stated, it does not exclude certificates at C_d + 1/n for every n, and those would still prove the conjecture in dimension d. It therefore doesn't show that "the three-point method fails for d ≥ 4".
Exact fix: export the stronger theorem:
theorem no_three_point_kernel_gap (d : ℕ) (hd : 4 ≤ d) :
    ∃ ε > 0, ¬ ∃ K : Sp d → Sp d → Sp d → ℝ,
      Measurable (fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) ∧
      (∀ x, IsPSDKernel (K x)) ∧ ∀ x y z,
        K x y z + K y x z + K z x y ≤ 3 * (Cd d + ε)
          - lineAngle (x : EuclideanSpace ℝ (Fin d)) y
          - lineAngle (y : EuclideanSpace ℝ (Fin d)) z
          - lineAngle (x : EuclideanSpace ℝ (Fin d)) z

With nogo_any_iff_gap from my file, it also removes measurability entirely.
Is the gap true? My notes from the earlier d ≥ 4 channels record a hand proof, not in Lean. The likely route is to average each approximate kernel, take limits of the coefficients, then use your final certificate, whose sign is strict. I haven't checked that route against your Assembly file.
Component 4: PASS_WITH_MINOR_CAVEAT on complete statements, no verdict on violating_structure
Factor of 2: aligned everywhere. Ordered sums use π⌊M²/3⌋ and unordered sums use (π/2)⌊M²/3⌋. For 3 | M these equal your two targets. [Lean] (M ^ 2 / 3 : ℕ) is floor division, as intended. Copies of the frame attain π⌊M²/3⌋ for every M, so the constant is the right one. [Lean]
three_circles, three_circles_frame, three_circles_pairs: correct for every M. The hypothesis is that each line lies on one of three mutually orthogonal great circles, from one common frame.
axis_equator: correct for every M, and it allows both e and −e.
discrete_defect: correct. For 3 ∤ M it is the same as the integral bound, so it isn't extra information. In unordered pairs the defect is π/6.
discrete_of_dvd: exactly TargetDiscrete.
sum_le_all, potential_gt: correct. I rederived π(M−1)/3 by deleting one point.
emp: a genuine probability measure, with M > 0 required.
lineAngle_heights_le: true if lift e a s = cos s·a + sin s·e. Its definition wasn't in the paste.
noncross_limit: the shape is right, and it doesn't even need M → ∞. Its strength depends on NonCross, which I haven't seen.
About 60,000 random configurations with M ≤ 13 gave no violation of the defect, three-circle, axis or height bounds.
Conditional by design: violating_structure assumes violators exist for arbitrarily large M. If the conjecture holds for large M, that hypothesis is false. So call it a structure lemma for a contradiction argument, not an unconditional result about configurations.
What is still open in Lean: the excerpt has two cases. noncross_limit handles the non-cross case. The near-frame case has no theorem yet, so "for all M ≥ M₀" is not proved in Lean.
To close my gaps, please paste:
The end of violating_structure, after IsQuarterTurn e J ∧.
The definitions of Violates, NonCross, lift and layer.
The key check is that the second case of violating_structure delivers exactly NonCross μ e J for the same μ, e and J. Violates x should unfold to π⌊M²/3⌋ < angleSum x.
Publication readiness: Components 1 to 3 are ready once the wording below is used. Component 4 is ready only as partial results.
The paper can claim, as Lean theorems:
Every Borel probability measure on S² has mean line angle at most π/3, and this is sharp.
For 3 | M, any M lines in ℝ³ have angle sum at most πM²/6 over unordered pairs. This is the conjectured value.
For every M, the conjectured bound holds up to an additive π/6 over unordered pairs.
Equality in (1) holds exactly when, as a measure on lines, μ = (1/3)δ_e + (2/3)ν, with ν on e^⊥ and invariant under a quarter turn about e.
For d ≥ 4 there is no jointly Borel family of PSD kernels satisfying the three-point inequality exactly at C_d. For d = 3 there is one.
For every M, the conjectured bound holds when all lines lie on three mutually orthogonal great circles, or on one axis and its equator.
Don't write:
"We prove Fejes Tóth's 1959 conjecture", without "integral form, and 3 | M".
"The orthonormal frame is the unique maximizer".
"μ = (1/3)δ_e + (2/3)ν on S²", without "as measures on lines".
"Three-point bounds cannot prove the conjecture for d ≥ 4", until the gap theorem is in Lean or its hand proof is in the paper.
"The conjecture holds for all large M", as a Lean result.
Suggested abstract sentence: "We prove the integral form of Fejes

=== step_1343.json ===


Everything
Tasks
Make
Channels

recht-re-weak-var
mdo-n5-attack
weak-var-k2-proof
open-conjecture-scout
m6-threshold-and-priority
m6-ncsos-and-threshold
weak-var-k2-and-k0
erdos-and-bn-deep-scout
m6-uniform-and-unified-paper
weak-var-k2-proof-and-k3
m6-lean4-and-m7-phase
m7-ncsos-and-threshold
recht-re-asymptotic-scaling
m6-lean4-dyadic-sdd-design
unified-paper-m4-to-m7-draft
weak-var-k2-large-n-attack
m8-threshold-and-paper-audit
final-priority-check-m8-and-k2
weak-var-general-k-tighten
next-mainline-2026-selection
weak-var-chana-hostile-referee
refined-bmv-phase1-uniform-kernel
refined-bmv-even-m-uniform-theory
uncrowded-flagship-scout-dec2026
fejes-toth-three-point-kernel
fejes-toth-r3-hostile-referee
fejes-toth-3nmidm-discrete
fejes-toth-r4-to-r8-kernel
fejes-toth-r4-nogo-referee
channel-l-hostile-referee
channel-m-four-point-kernel
channel-m-four-point-kernelimportant-env
channel-n-next-flagship
channel-o-pframe-intervals
channel-p-finite-m-gap-gate
channel-q-zero-trust-lean-audit
Sessions
Show all
No active sessions
HHABAI·Pro
channel-q-zero-trust-lean-audit


 
The caveat: joint Borel measurability is standard, but it is not free. I proved this equivalence. [Lean]
There is no exact kernel at C, even without measurability ⟺ for some ε > 0, there is no Borel kernel at C + ε.
⇐ Round x, y, z to a countable dense set. An arbitrary kernel at C becomes a Borel kernel at C + ε.
⇒ Kernels at C + 1/n have a pointwise ultralimit at C. The limit keeps everything except measurability.
So your theorem excludes a Borel certificate exactly at C_d. As stated, it does not exclude certificates at C_d + 1/n for every n, and those would still prove the conjecture in dimension d. It therefore doesn't show that "the three-point method fails for d ≥ 4".
Exact fix: export the stronger theorem:
theorem no_three_point_kernel_gap (d : ℕ) (hd : 4 ≤ d) :
    ∃ ε > 0, ¬ ∃ K : Sp d → Sp d → Sp d → ℝ,
      Measurable (fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) ∧
      (∀ x, IsPSDKernel (K x)) ∧ ∀ x y z,
        K x y z + K y x z + K z x y ≤ 3 * (Cd d + ε)
          - lineAngle (x : EuclideanSpace ℝ (Fin d)) y
          - lineAngle (y : EuclideanSpace ℝ (Fin d)) z
          - lineAngle (x : EuclideanSpace ℝ (Fin d)) z

With nogo_any_iff_gap from my file, it also removes measurability entirely.
Is the gap true? My notes from the earlier d ≥ 4 channels record a hand proof, not in Lean. The likely route is to average each approximate kernel, take limits of the coefficients, then use your final certificate, whose sign is strict. I haven't checked that route against your Assembly file.
Component 4: PASS_WITH_MINOR_CAVEAT on complete statements, no verdict on violating_structure
Factor of 2: aligned everywhere. Ordered sums use π⌊M²/3⌋ and unordered sums use (π/2)⌊M²/3⌋. For 3 | M these equal your two targets. [Lean] (M ^ 2 / 3 : ℕ) is floor division, as intended. Copies of the frame attain π⌊M²/3⌋ for every M, so the constant is the right one. [Lean]
three_circles, three_circles_frame, three_circles_pairs: correct for every M. The hypothesis is that each line lies on one of three mutually orthogonal great circles, from one common frame.
axis_equator: correct for every M, and it allows both e and −e.
discrete_defect: correct. For 3 ∤ M it is the same as the integral bound, so it isn't extra information. In unordered pairs the defect is π/6.
discrete_of_dvd: exactly TargetDiscrete.
sum_le_all, potential_gt: correct. I rederived π(M−1)/3 by deleting one point.
emp: a genuine probability measure, with M > 0 required.
lineAngle_heights_le: true if lift e a s = cos s·a + sin s·e. Its definition wasn't in the paste.
noncross_limit: the shape is right, and it doesn't even need M → ∞. Its strength depends on NonCross, which I haven't seen.
About 60,000 random configurations with M ≤ 13 gave no violation of the defect, three-circle, axis or height bounds.
Conditional by design: violating_structure assumes violators exist for arbitrarily large M. If the conjecture holds for large M, that hypothesis is false. So call it a structure lemma for a contradiction argument, not an unconditional result about configurations.
What is still open in Lean: the excerpt has two cases. noncross_limit handles the non-cross case. The near-frame case has no theorem yet, so "for all M ≥ M₀" is not proved in Lean.
To close my gaps, please paste:
The end of violating_structure, after IsQuarterTurn e J ∧.
The definitions of Violates, NonCross, lift and layer.
The key check is that the second case of violating_structure delivers exactly NonCross μ e J for the same μ, e and J. Violates x should unfold to π⌊M²/3⌋ < angleSum x.
Publication readiness: Components 1 to 3 are ready once the wording below is used. Component 4 is ready only as partial results.
The paper can claim, as Lean theorems:
Every Borel probability measure on S² has mean line angle at most π/3, and this is sharp.
For 3 | M, any M lines in ℝ³ have angle sum at most πM²/6 over unordered pairs. This is the conjectured value.
For every M, the conjectured bound holds up to an additive π/6 over unordered pairs.
Equality in (1) holds exactly when, as a measure on lines, μ = (1/3)δ_e + (2/3)ν, with ν on e^⊥ and invariant under a quarter turn about e.
For d ≥ 4 there is no jointly Borel family of PSD kernels satisfying the three-point inequality exactly at C_d. For d = 3 there is one.
For every M, the conjectured bound holds when all lines lie on three mutually orthogonal great circles, or on one axis and its equator.
Don't write:
"We prove Fejes Tóth's 1959 conjecture", without "integral form, and 3 | M".
"The orthonormal frame is the unique maximizer".
"μ = (1/3)δ_e + (2/3)ν on S²", without "as measures on lines".
"Three-point bounds cannot prove the conjecture for d ≥ 4", u

=== step_1345.json ===
ntil the gap theorem is in Lean or its hand proof is in the paper.
"The conjecture holds for all large M", as a Lean result.
Suggested abstract sentence: "We prove the integral form of Fejes Tóth's conjecture in ℝ³, and hence the discrete conjecture whenever the number of lines is divisible by three, and we classify all optimal measures. The proofs are formalized in Lean 4."
Before submission:
Add the gap theorem. It is the most valuable change.
Add the decomposition converse, dim2_sharp and floor_attained from my file.
Correct the two docstrings.
Run #print with full names on TargetProp, IsFrameMixture, IsThreePointKernel and Violates. This rules out a second definition with the same short name in a nested namespace, which excerpts can't show.
Have someone outside rebuild from a clean checkout and rerun the axiom check.
Message #channel-q-zero-trust-lean-audit


