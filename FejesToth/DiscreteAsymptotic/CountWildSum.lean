module

public import FejesToth.DiscreteAsymptotic.CountWild

/-!
# The sum of the errors of a wild point
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma sum_perm {i j k : Fin 3} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (f : Fin 3 → ℝ) :
    ∑ m, f m = f i + f j + f k := by
  rw [Fin.sum_univ_three]; exact sum_sq_perm h1 h2 h3 f

lemma abs_sub_signed {s l v w : ℝ} (hs : s = 1 ∨ s = -1) (hv : v = s * l) :
    |v - w| = |l - s * w| ∧ |v + w| = |l - -s * w| := by
  rw [hv]
  rcases hs with rfl | rfl
  · constructor <;> congr 1 <;> ring
  · constructor
    · rw [← abs_neg]; congr 1; ring
    · rw [← abs_neg]; congr 1; ring

namespace Conf

namespace Tight

variable {M : ℕ} {X : Conf M} {N e δ : ℝ} (T : X.Tight N e δ)

include T

open Classical in
/-- **The total error of a wild point.** -/
theorem wild_sum {a : Fin M} (ha : X.Wld N a) :
    N * ∑ m, ∑ b ∈ X.ccl0 N e m, X.er a b ≤
      -(1 / 100) * (N ^ 2 * X.l a) + 5 * (N * ∑ m, ∑ b ∈ X.ccl0 N e m, X.l b) + X.R e +
        12 * (N ^ 2 * volume.real (X.exc (1 / 1000 * N))) -
        1 / 10 ^ 6 * (N * ∑ m, ∑ b ∈ X.ccl0 N e m, X.sepPair e a b) := by
  have hN := T.N_pos
  have he := T.e_pos
  have he1 := T.e_le
  obtain ⟨h0, h1, h2⟩ := ha
  have hq := X.q_le a
  have hq0 : 0 < X.q a := by linarith
  have hls : X.l a ≤ 1 / 100 := by linarith
  have hw := X.wild h0 h1
  have a1 := (X.rep a).ij; have a2 := (X.rep a).ik; have a3 := (X.rep a).jk
  have good := T.good_count h0 hls hq0
  have hR := X.R_nonneg e
  set V := volume.real (X.exc (1 / 1000 * N)) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  set l := X.l a with hl
  set q := X.q a with hqdef
  obtain ⟨s, hs, hs1, -⟩ := sign_cases (X.p a (X.j a))
  change X.p a (X.j a) = s * l at hs1
  -- the three clusters
  rw [sum_perm a1 a2 a3, sum_perm a1 a2 a3, sum_perm a1 a2 a3]
  set I := X.ccl0 N e (X.i a) with hI
  set J := X.ccl0 N e (X.j a) with hJ
  set K := X.ccl0 N e (X.k a) with hK
  obtain ⟨i1, i2, -⟩ := T.ccl0_card (X.i a)
  obtain ⟨j1, j2, -⟩ := T.ccl0_card (X.j a)
  obtain ⟨k1, k2, -⟩ := T.ccl0_card (X.k a)
  rw [← hI] at i1 i2
  rw [← hJ] at j1 j2
  rw [← hK] at k1 k2
  -- own cluster
  have tI : ∑ b ∈ I, X.er a b ≤ -((1 - q) * (I.card * l -
      2 * ∑ b ∈ I, clamp (s * X.p b (X.j a)) l + ∑ b ∈ I, clamp (s * X.p b (X.j a)) (2 * l))) +
      I.card * (l / 500) + 5 * ∑ b ∈ I, X.l b - 1 / 10 ^ 6 * ∑ b ∈ I, X.sepPair e a b +
      4 * l * (N / 10 ^ 13) := by
    have c1 : ∑ b ∈ I, above (q / 10 ^ 4) |X.p b (X.k a)| ≤ N / 10 ^ 13 :=
      (cnt_mono_set (X.ccl0_subset N e (X.i a)) (fun b => |X.p b (X.k a)|) (q / 10 ^ 4)).trans h2
    have c2 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 4 * l)
    refine le_trans (Finset.sum_le_sum fun b hb => X.er_wild_same hw (X.mem_ccl0.1 hb).1.symm
      (by linarith) (X.mem_ccl0.1 hb).2.1) ?_
    have c3 (b : Fin M) : min |X.p a (X.j a) - X.p b (X.j a)| (X.l a) =
        l - 2 * clamp (s * X.p b (X.j a)) l + clamp (s * X.p b (X.j a)) (2 * l) := by
      rw [(abs_sub_signed hs hs1).1, ← hl, tent_eq h0]
    simp_rw [c3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linarith
  -- third axis
  have tJ : ∑ b ∈ J, X.er a b ≤ (1 - q) * (J.card * l -
      2 * ∑ b ∈ J, clamp (-s * X.p b (X.i a)) l + ∑ b ∈ J, clamp (-s * X.p b (X.i a)) (2 * l)) +
      q * (∑ b ∈ J, clamp (1 * X.p b (X.k a)) (l / q) +
        ∑ b ∈ J, clamp (-1 * X.p b (X.k a)) (l / q)) +
      J.card * (l / 500) + 5 * ∑ b ∈ J, X.l b -
      l / 2 * ∑ b ∈ J, (if X.Gd a b then (1 : ℝ) else 0) := by
    refine le_trans (Finset.sum_le_sum fun b hb => X.er_wild_third hw (X.mem_ccl0.1 hb).1
      ((X.mem_ccl0.1 hb).2.1.trans (by linarith))) ?_
    have c3 (b : Fin M) : min |X.p a (X.j a) + X.p b (X.i a)| (X.l a) =
        l - 2 * clamp (-s * X.p b (X.i a)) l + clamp (-s * X.p b (X.i a)) (2 * l) := by
      rw [(abs_sub_signed hs hs1).2, ← hl, tent_eq h0]
    simp_rw [c3, ← hl, ← hqdef, min_mul_abs_eq hq0 h0]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  -- leaning axis
  have tK : ∑ b ∈ K, X.er a b ≤ -(q * (∑ b ∈ K, clamp (1 * X.p b (X.j a)) (l / q) +
        ∑ b ∈ K, clamp (-1 * X.p b (X.j a)) (l / q))) +
      K.card * (l / 500) + 5 * ∑ b ∈ K, X.l b := by
    refine le_trans (Finset.sum_le_sum fun b hb => X.er_wild_lean hw (X.mem_ccl0.1 hb).1
      ((X.mem_ccl0.1 hb).2.1.trans (by linarith))) ?_
    simp_rw [← hl, ← hqdef, min_mul_abs_eq hq0 h0]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  have sJ : ∑ b ∈ J, X.sepPair e a b = 0 := Finset.sum_eq_zero fun b hb => by
    rw [sepPair, ite_eq_right fun h => a1 (h.2.2.trans (X.mem_ccl0.1 hb).1)]
  have sK : ∑ b ∈ K, X.sepPair e a b = 0 := Finset.sum_eq_zero fun b hb => by
    rw [sepPair, ite_eq_right fun h => a2 (h.2.2.trans (X.mem_ccl0.1 hb).1)]
  rw [sJ, sK, add_zero, add_zero]
  -- balance
  have b1 := T.clamp_bal a1 hs h0.le (by linarith)
  have b2 := T.clamp_bal a1.symm (neg_sign hs) (h' := 2 * l) (by linarith) (by linarith)
  have hlq : l / q ≤ 1 / 2 := by rw [div_le_iff₀ hq0]; linarith
  have b3 := T.clamp_bal a3 (σ := 1) (Or.inl rfl) (h' := l / q) (by positivity) hlq
  have b4 := T.clamp_bal a3 (σ := -1) (Or.inr rfl) (h' := l / q) (by positivity) hlq
  rw [neg_neg] at b2 b4
  rw [← hI, ← hJ, ← hVdef] at b1 b2
  rw [← hJ, ← hK, ← hVdef] at b3 b4
  have hNl : 0 < N * l := by positivity
  have hNV : 0 ≤ N * V := by positivity
  have d1 := mul_le_mul_of_nonneg_right j2 h0.le
  have d2 := mul_le_mul_of_nonneg_right i1 h0.le
  have d3 := mul_le_mul_of_nonneg_right i2 h0.le
  have d4 := mul_le_mul_of_nonneg_right k2 h0.le
  have t1 : (J.card * l - 2 * ∑ b ∈ J, clamp (-s * X.p b (X.i a)) l +
      ∑ b ∈ J, clamp (-s * X.p b (X.i a)) (2 * l)) - (I.card * l -
      2 * ∑ b ∈ I, clamp (s * X.p b (X.j a)) l + ∑ b ∈ I, clamp (s * X.p b (X.j a)) (2 * l)) ≤
      45 / 10000 * (N * l) + 6 * (N * V) := by linarith
  have t2 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ 1 - q)
  have t3 : (1 - q) * (45 / 10000 * (N * l) + 6 * (N * V)) ≤
      1 * (45 / 10000 * (N * l) + 6 * (N * V)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have t4 : (∑ b ∈ J, clamp (1 * X.p b (X.k a)) (l / q) +
        ∑ b ∈ J, clamp (-1 * X.p b (X.k a)) (l / q)) -
      (∑ b ∈ K, clamp (1 * X.p b (X.j a)) (l / q) +
        ∑ b ∈ K, clamp (-1 * X.p b (X.j a)) (l / q)) ≤
      22 / 10000 * N * (l / q) + 4 * (N * V) := by linarith
  have t5 := mul_le_mul_of_nonneg_left t4 hq0.le
  have t6 : q * (22 / 10000 * N * (l / q) + 4 * (N * V)) =
      22 / 10000 * (N * l) + q * (4 * (N * V)) := by field_simp
  have t7 : q * (4 * (N * V)) ≤ 1 / 2 * (4 * (N * V)) :=
    mul_le_mul_of_nonneg_right hq (by positivity)
  have total : ∑ b ∈ I, X.er a b + ∑ b ∈ J, X.er a b + ∑ b ∈ K, X.er a b ≤
      13 / 1000 * (N * l) + 8 * (N * V) +
      5 * (∑ b ∈ I, X.l b + ∑ b ∈ J, X.l b + ∑ b ∈ K, X.l b) -
      l / 2 * ∑ b ∈ J, (if X.Gd a b then (1 : ℝ) else 0) -
      1 / 10 ^ 6 * ∑ b ∈ I, X.sepPair e a b := by linarith
  have fin := mul_le_mul_of_nonneg_left total hN.le
  have hNN : 0 ≤ N ^ 2 * l := by positivity
  have hNV' : 0 ≤ N ^ 2 * V := by positivity
  linarith

end Tight

end Conf

end FejesToth.Discrete
