module

public import FejesToth.DiscreteAsymptotic.ConfPairs
public import FejesToth.DiscreteAsymptotic.CountDom

/-!
# The total error of a wild point

`wild_sum`: the sum of the errors of a wild point against all points near the axes that are not wild
is negative, up to small multiples of the separated pairs and the unbalanced levels.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- The tent function of the level counts. -/
lemma tent_eq {l : ℝ} (hl : 0 < l) (v : ℝ) :
    min |l - v| l = l - 2 * clamp v l + clamp v (2 * l) := by
  unfold clamp
  rcases le_total v 0 with h | h
  · rw [min_eq_left (by linarith : v ≤ l), min_eq_left (by linarith : v ≤ 2 * l), max_eq_right h,
      abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring
  rcases le_total v l with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith : v ≤ 2 * l), max_eq_left h,
      abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    ring
  rw [min_eq_right h1, max_eq_left hl.le, abs_of_nonpos (by linarith)]
  rcases le_total v (2 * l) with h2 | h2
  · rw [min_eq_left h2, max_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h2, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring

lemma min_mul_abs_eq {q l : ℝ} (hq : 0 < q) (hl : 0 < l) (v : ℝ) :
    min (q * |v|) l = q * (clamp (1 * v) (l / q) + clamp (-1 * v) (l / q)) := by
  have h0 : 0 < l / q := by positivity
  have h1 {w : ℝ} (hw : 0 ≤ w) : min (q * w) l = q * clamp w (l / q) := by
    rw [clamp, max_eq_left (le_min hw h0.le), mul_min_of_nonneg _ _ hq.le]
    congr 1; field_simp
  have h2 {w : ℝ} (hw : w ≤ 0) : clamp w (l / q) = 0 := by
    rw [clamp, max_eq_right ((min_le_left _ _).trans hw)]
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, h1 h, one_mul, h2 (w := -1 * v) (by linarith), add_zero]
  · rw [abs_of_nonpos h, h1 (by linarith), h2 (w := 1 * v) (by linarith), zero_add,
      neg_one_mul]

namespace Conf

variable {M : ℕ} (X : Conf M)

open Classical in
/-- The points of a cluster near the axis which are not wild. -/
noncomputable def ccl0 (N e : ℝ) (m : Fin 3) : Finset (Fin M) :=
  (X.ccl e m).filter fun a => ¬X.Wld N a

open Classical in
lemma mem_ccl0 {N e : ℝ} {m : Fin 3} {a : Fin M} :
    a ∈ X.ccl0 N e m ↔ X.i a = m ∧ X.q a ≤ e ∧ ¬X.Wld N a := by
  rw [ccl0, Finset.mem_filter, mem_ccl, and_assoc]

lemma ccl0_subset (N e : ℝ) (m : Fin 3) : X.ccl0 N e m ⊆ X.cl m := fun _ ha =>
  X.mem_cl.2 (X.mem_ccl0.1 ha).1

namespace Tight

variable {X} {N e δ : ℝ} (T : X.Tight N e δ)

include T

open Classical in
lemma ccl0_card (m : Fin 3) : (1 - 1 / 10 ^ 11) * N ≤ (X.ccl0 N e m).card ∧
    ((X.ccl0 N e m).card : ℝ) ≤ (1 + 1 / 10 ^ 11) * N ∧
    ∀ f t, cnt (X.cl m) f t ≤ cnt (X.ccl0 N e m) f t + 1 / 10 ^ 11 * N := by
  have hN := T.N_pos
  obtain ⟨c1, c2⟩ := T.ccl_card m
  have h1 := X.card_wild_le hN.le
  have h2 : ((X.ccl e m).filter fun a => ¬¬X.Wld N a).card ≤
      (Finset.univ.filter fun a => X.Wld N a).card :=
    Finset.card_le_card fun a ha => by simpa using (Finset.mem_filter.1 ha).2
  have h2' : (((X.ccl e m).filter fun a => ¬¬X.Wld N a).card : ℝ) ≤ N / 10 ^ 12 :=
    (Nat.cast_le.2 h2).trans h1
  have h3 : ((X.ccl0 N e m).card : ℝ) + ((X.ccl e m).filter fun a => ¬¬X.Wld N a).card =
      (X.ccl e m).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := X.ccl e m) fun a => ¬X.Wld N a
  have h4 : (0 : ℝ) ≤ ((X.ccl e m).filter fun a => ¬¬X.Wld N a).card := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, fun f t => ?_⟩
  have h5 := T.cnt_ccl m f t
  have h6 := cnt_filter_ge (X.ccl e m) (fun a => ¬X.Wld N a) f t
  have h7 := T.δN
  change _ ≤ cnt (X.ccl0 N e m) f t + _ at h6
  linarith

/-- Comparison of clamped sums over two clusters. -/
lemma clamp_bal {m n : Fin 3} (h : m ≠ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {h' : ℝ} (h0 : 0 ≤ h')
    (h1 : h' ≤ 1 / 2) :
    ∑ a ∈ X.ccl0 N e m, clamp (σ * X.p a n) h' ≤ ∑ a ∈ X.ccl0 N e n, clamp (-σ * X.p a m) h' +
      11 / 10000 * N * h' + 2 * N * volume.real (X.exc (1 / 1000 * N)) := by
  have hN := T.N_pos
  refine layer_le h0 (by positivity) (X.measurableSet_exc _)
    (X.volume_exc_ne_top (1 / 1000 * N)) (fun t ht hE => ?_) (by positivity) ?_
  · have h2 := X.cnt_lt ⟨ht.1, ht.2.trans_le h1⟩ hE h hσ
    have h3 := (T.ccl0_card n).2.2 (fun a => -σ * X.p a m) t
    have h4 := cnt_mono_set (X.ccl0_subset N e m) (fun a => σ * X.p a n) t
    linarith
  · have := (T.ccl0_card m).2.1
    linarith

open Classical in
/-- Many points are on the near side, or there are many separated pairs. -/
lemma good_count {a : Fin M} (h0 : 0 < X.l a) (h1 : X.l a ≤ 1 / 100) (hq : 0 < X.q a) :
    N ^ 2 * X.l a / 20 ≤ N * X.l a * ∑ b ∈ X.ccl0 N e (X.j a), (if X.Gd a b then (1 : ℝ) else 0) +
      X.R e + N ^ 2 * volume.real (X.exc (1 / 1000 * N)) := by
  have hN := T.N_pos
  have hR := X.R_nonneg e
  have hE : 0 ≤ volume.real (X.exc (1 / 1000 * N)) := measureReal_nonneg
  have a1 := (X.rep a).ij; have a2 := (X.rep a).ik; have a3 := (X.rep a).jk
  set G := ∑ b ∈ X.ccl0 N e (X.j a), (if X.Gd a b then (1 : ℝ) else 0) with hG
  by_cases hc : N / 20 ≤ G
  · have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ N * X.l a)
    have : 0 ≤ N ^ 2 * volume.real (X.exc (1 / 1000 * N)) := by positivity
    linarith
  push Not at hc
  obtain ⟨s, hs, hs1, -⟩ := sign_cases (X.p a (X.j a))
  obtain ⟨s', hs', hs1', -⟩ := sign_cases (X.p a (X.k a))
  have hss : s * s' = 1 ∨ s * s' = -1 := by
    rcases hs with h | h <;> rcases hs' with h' | h' <;> rw [h, h'] <;> norm_num
  set I := X.ccl e (X.j a) with hI
  have hsub : I ⊆ X.cl (X.j a) := Finset.filter_subset _ _
  obtain ⟨c1, c2⟩ := T.ccl_card (X.j a)
  have main := sep_ge (κ := Unit) {()} I (fun _ b => -s * X.p b (X.i a))
    (fun _ b => -(s * s') * X.p b (X.k a))
    (fun b c => min |X.p b (X.i a) - X.p c (X.i a)| |X.p b (X.k a) - X.p c (X.k a)|)
    (fun _ _ b c => by rw [abs_signed_sub (neg_sign hs), abs_signed_sub (neg_sign hss)])
    (h := X.l a / 4) (C := N ^ 2 / 5) (by positivity) (by positivity) (X.measurableSet_exc _)
    (X.volume_exc_ne_top (1 / 1000 * N)) (ψ := fun _ => N ^ 2 / 5) (integrable_const _)
    (fun _ _ => le_rfl) fun t ht htE => by
      have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans (by linarith)⟩
      rw [Finset.sum_singleton]
      have m1 := (cnt_mono_set hsub (fun b => -s * X.p b (X.i a)) t).trans
        (T.margin ht' htE a1.symm (neg_sign hs))
      have m2 := (cnt_mono_set hsub (fun b => -(s * s') * X.p b (X.k a)) t).trans
        (T.margin ht' htE a3 (neg_sign hss))
      obtain ⟨a', b', c', d, ha, hb, hc', hd, q1, q2, q3, q4, -, q6⟩ :=
        quad_table I (fun b => -s * X.p b (X.i a)) (fun b => -(s * s') * X.p b (X.k a)) t
      have hdG : d ≤ G + N / 10 ^ 12 := by
        have e1 : d ≤ ∑ b ∈ I, ((if ¬X.Wld N b then (if X.Gd a b then (1 : ℝ) else 0) else 0) +
            if X.Wld N b then (1 : ℝ) else 0) := by
          rw [q6]
          refine Finset.sum_le_sum fun b _ => ?_
          have u0 : (0 : ℝ) ≤ if X.Gd a b then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have u1 := above_le_one t (-s * X.p b (X.i a))
          have u2 := above_le_one t (-(s * s') * X.p b (X.k a))
          have u3 := above_nonneg t (-s * X.p b (X.i a))
          have u4 := above_nonneg t (-(s * s') * X.p b (X.k a))
          by_cases w : X.Wld N b
          · rw [ite_eq_right (not_not.2 w), ite_eq_left w, zero_add]
            exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
          rw [ite_eq_left w, ite_eq_right w, add_zero]
          by_cases f1 : t < -s * X.p b (X.i a)
          · rw [above, ite_eq_left f1, sub_self, zero_mul]; exact u0
          by_cases f2 : t < -(s * s') * X.p b (X.k a)
          · rw [above.eq_def t (-(s * s') * X.p b (X.k a)), ite_eq_left f2, sub_self, mul_zero]
            exact u0
          have g : X.Gd a b := by
            have v1 : -s * X.p b (X.i a) ≤ X.l a / 4 := (not_lt.1 f1).trans ht.2.le
            have v2 : -(s * s') * X.p b (X.k a) ≤ X.l a / 4 := (not_lt.1 f2).trans ht.2.le
            have w1 := mul_le_mul_of_nonneg_left v1 h0.le
            have w2 := mul_le_mul_of_nonneg_left v2 (by positivity : 0 ≤ X.l a * X.q a)
            constructor
            · change -(X.p a (X.j a) * X.p b (X.i a)) ≤ X.l a * (X.l a / 4)
              rw [hs1]
              change -(s * X.l a * X.p b (X.i a)) ≤ _
              linarith
            · change -(X.p a (X.j a) * X.p a (X.k a) * X.p b (X.k a)) ≤
                X.l a * X.q a * (X.l a / 4)
              rw [hs1, hs1']
              change -(s * X.l a * (s' * X.q a) * X.p b (X.k a)) ≤ _
              linarith
          rw [ite_eq_left g]
          exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
        have e5 : ∑ b ∈ I, (if X.Wld N b then (1 : ℝ) else 0) =
            ((I.filter fun b => X.Wld N b).card : ℝ) := Finset.sum_boole _ _
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, e5] at e1
        have e2 := X.card_wild_le hN.le
        have e3 : ((I.filter fun b => X.Wld N b).card : ℝ) ≤
            (Finset.univ.filter fun b => X.Wld N b).card :=
          Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
        have e4 : ∑ b ∈ I.filter (fun b => ¬X.Wld N b), (if X.Gd a b then (1 : ℝ) else 0) = G := rfl
        rw [e4] at e1
        linarith
      have r1 : 2 / 5 * N ≤ b' := by linarith
      have r2 : 2 / 5 * N ≤ c' := by linarith
      have r3 := mul_le_mul r1 r2 (by positivity) hb
      have r4 : 0 ≤ a' * d := by positivity
      change N ^ 2 / 5 ≤ 2 * quad I (fun b => -s * X.p b (X.i a))
        (fun b => -(s * s') * X.p b (X.k a)) t
      rw [q1]
      linarith [sq_nonneg N]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by positivity), smul_eq_mul, sub_zero,
    Finset.card_singleton, Nat.cast_one, one_mul] at main
  have e1 : ∑ b ∈ I, ∑ c ∈ I, min |X.p b (X.i a) - X.p c (X.i a)|
      |X.p b (X.k a) - X.p c (X.k a)| = X.Rcl e (X.j a) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ =>
      (X.gap_eq (X.mem_ccl.1 hb).1 a1.symm a3 a2 c).symm
  rw [e1] at main
  have h6 := X.Rcl_le e (X.j a)
  have h7 : 0 ≤ N ^ 2 * volume.real (X.exc (1 / 1000 * N)) := by positivity
  have h8 : 0 ≤ N * X.l a * G := by
    have : 0 ≤ G := Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
    positivity
  linarith

end Tight

end Conf

end FejesToth.Discrete
