module

public import FejesToth.DiscreteAsymptotic.Count

/-!
# Points that are not wild

A point is wild if its smallest coordinate is positive but tiny compared to its main coordinate, and
almost all points of its cluster have a much smaller coordinate in the main direction.

* `card_wild_le`: there are few wild points;
* `inter_sum_le`: the interaction of a point that is not wild with the cluster of its smallest
  coordinate is controlled by the separated pairs and the unbalanced levels.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

namespace Conf

variable {M : ℕ} (X : Conf M)

/-- Wild points. -/
def Wld (N : ℝ) (a : Fin M) : Prop :=
  0 < X.l a ∧ X.l a ≤ X.q a / 10 ^ 8 ∧
    cnt (X.cl (X.i a)) (fun b => |X.p b (X.k a)|) (X.q a / 10 ^ 4) ≤ N / 10 ^ 13

open Classical in
lemma card_wild_le {N : ℝ} (hN : 0 ≤ N) :
    ((Finset.univ.filter fun a => X.Wld N a).card : ℝ) ≤ N / 10 ^ 12 := by
  have h1 (s : Fin 3 × Fin 3) :
      (((Finset.univ.filter fun a => X.Wld N a).filter fun a => (X.i a, X.k a) = s).card : ℝ) ≤
        N / 10 ^ 13 := by
    set S := (Finset.univ.filter fun a => X.Wld N a).filter fun a => (X.i a, X.k a) = s with hS
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h]; simpa using by positivity
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S X.q h
    have hmem {b : Fin M} (hb : b ∈ S) : X.Wld N b ∧ X.i b = s.1 ∧ X.k b = s.2 := by
      rw [hS, Finset.mem_filter, Finset.mem_filter, Prod.ext_iff] at hb
      exact ⟨hb.1.2, hb.2.1, hb.2.2⟩
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hmem ha
    refine le_trans ?_ a3
    have hsub : S ⊆ X.cl (X.i a) := fun b hb => X.mem_cl.2 ((hmem hb).2.1.trans a4.symm)
    refine le_trans ?_ (cnt_mono_set hsub _ _)
    rw [cnt, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have h2 := hmin b hb
    have h3 : |X.p b (X.k a)| = X.q b := by rw [a5, ← (hmem hb).2.2]; rfl
    rw [above, ite_eq_left (by rw [h3]; linarith)]; simp
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => (X.i a, X.k a)) (t := Finset.univ)
    (by simp), Nat.cast_sum]
  refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
  simp
  linarith

namespace Tight

variable {X} {N e δ : ℝ} (T : X.Tight N e δ)

include T

/-- Two populated coordinates of one cluster force many separated pairs. -/
lemma two_dirs {m n r : Fin 3} (h1 : m ≠ n) (h2 : m ≠ r) (h3 : n ≠ r) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 2) (hm : ∀ t < s, N / 10 ^ 13 ≤ cnt (X.cl m) (fun b => |X.p b r|) t)
    (hn : ∀ t < s, N / 10 ^ 13 ≤ cnt (X.cl n) (fun b => |X.p b r|) t) :
    N ^ 2 * s ≤ 160 * 10 ^ 26 * X.Rcl e r +
      N ^ 2 * volume.real (X.exc (1 / (8 * 10 ^ 13) * N)) := by
  have hN := T.N_pos
  obtain ⟨c1, c2⟩ := T.ccl_card r
  have hδ := T.δN
  set I := X.ccl e r with hI
  set E := X.exc (1 / (8 * 10 ^ 13) * N) with hE
  have hC0 : (0 : ℝ) ≤ N ^ 2 / (40 * 10 ^ 26) := by positivity
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hsg (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]
  have side {m' : Fin 3} (h : m' ≠ r) {t : ℝ} (ht : t ∈ Ioo 0 s) (htE : t ∉ E)
      (hc : N / 10 ^ 13 ≤ cnt (X.cl m') (fun b => |X.p b r|) t) :
      ∃ b, N / (4 * 10 ^ 13) ≤ cnt I (fun a => sg b * X.p a m') t := by
    have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans_le hs⟩
    have g1 := cnt_abs_le (X.cl m') (fun b => X.p b r) t
    have g2 := X.cnt_lt ht' htE h (σ := 1) (Or.inl rfl)
    have g3 := X.cnt_lt ht' htE h (σ := -1) (Or.inr rfl)
    have g4 := T.cnt_ccl r (fun a => -1 * X.p a m') t
    have g5 := T.cnt_ccl r (fun a => - -1 * X.p a m') t
    rcases le_total (N / (2 * 10 ^ 13)) (cnt (X.cl m') (fun b => 1 * X.p b r) t) with h | h
    · refine ⟨false, ?_⟩
      simp only [sg, Bool.false_eq_true, ite_false]
      linarith
    · refine ⟨true, ?_⟩
      simp only [sg, ite_true]
      rw [neg_neg] at g5 g3
      linarith
  have main := sep_ge (Finset.univ : Finset (Bool × Bool)) I (fun b a => sg b.1 * X.p a m)
    (fun b a => sg b.2 * X.p a n) (fun a b => min |X.p a m - X.p b m| |X.p a n - X.p b n|)
    (fun b _ a a' => by rw [abs_signed_sub (hsg _), abs_signed_sub (hsg _)]) hs0 hC0
    (X.measurableSet_exc _) (X.volume_exc_ne_top (1 / (8 * 10 ^ 13) * N))
    (ψ := fun _ => N ^ 2 / (40 * 10 ^ 26)) (integrable_const _) (fun _ _ => le_rfl)
    fun t ht htE => by
      have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans_le hs⟩
      have htE' : t ∉ X.exc (1 / 1000 * N) := fun h => htE (X.exc_mono (by linarith) h)
      obtain ⟨b, hb⟩ := side h2 ht htE (hm t ht.2)
      obtain ⟨b', hb'⟩ := side h3 ht htE (hn t ht.2)
      refine le_trans ?_ (Finset.single_le_sum (f := fun s : Bool × Bool =>
        2 * quad I (fun a => sg s.1 * X.p a m) (fun a => sg s.2 * X.p a n) t)
        (fun s _ => mul_nonneg zero_le_two (quad_nonneg _ _ _ _)) (Finset.mem_univ (b, b')))
      have hsub : I ⊆ X.cl r := Finset.filter_subset _ _
      have m1 := (cnt_mono_set hsub (fun a => sg b * X.p a m) t).trans
        (T.margin ht' htE' h2.symm (hsg b))
      have m2 := (cnt_mono_set hsub (fun a => sg b' * X.p a n) t).trans
        (T.margin ht' htE' h3.symm (hsg b'))
      obtain ⟨a, b1, c, d, ha, hb1, hc, hd, q1, q2, q3, q4, -⟩ :=
        quad_table I (fun a => sg b * X.p a m) (fun a => sg b' * X.p a n) t
      have t0 := table_product ha hb1 hc hd
      rw [← q1] at t0
      rw [q2] at hb m1
      rw [q3] at hb' m2
      rw [q4] at c1 c2
      have hq := quad_nonneg I (fun a => sg b * X.p a m) (fun a => sg b' * X.p a n) t
      change N ^ 2 / (40 * 10 ^ 26) ≤
        2 * quad I (fun a => sg b * X.p a m) (fun a => sg b' * X.p a n) t
      have u1 : N / (4 * 10 ^ 13) * (48 / 100 * N) ≤ (a + b1) * (c + d) :=
        mul_le_mul hb (by linarith) (by positivity) (by positivity)
      have u2 : N / (4 * 10 ^ 13) * (48 / 100 * N) ≤ (a + c) * (b1 + d) :=
        mul_le_mul hb' (by linarith) (by positivity) (by positivity)
      have u3 := mul_le_mul u1 u2 (by positivity) (by positivity)
      have u4 : (a + b1 + c + d) ^ 2 ≤ (101 / 100 * N) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have u5 := mul_le_mul_of_nonneg_left u4 hq
      have u6 : (0 : ℝ) < N ^ 2 := by positivity
      have u7 := u3.trans (t0.trans u5)
      refine le_of_mul_le_mul_right ?_ u6
      have u8 : 0 ≤ N ^ 2 * N ^ 2 := by positivity
      generalize quad I (fun a => sg b * X.p a m) (fun a => sg b' * X.p a n) t = Q at *
      ring_nf at u7 u8 ⊢
      linarith
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hs0, smul_eq_mul, sub_zero] at main
  have e1 : ∑ a ∈ I, ∑ b ∈ I, min |X.p a m - X.p b m| |X.p a n - X.p b n| = X.Rcl e r :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
      (X.gap_eq (X.mem_ccl.1 ha).1 h2.symm h3.symm h1 b).symm
  rw [e1] at main
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at main
  push_cast at main
  rw [← hE] at main
  linarith

/-- **Interaction of a point that is not wild.** -/
theorem inter_sum_le {a : Fin M} (haq : X.q a ≤ e) (ha : ¬X.Wld N a) :
    N * ∑ b ∈ X.ccl e (X.j a), min (X.l a) (X.q a * |X.p b (X.k a)|) ≤
      4 / 10 ^ 13 * (N ^ 2 * X.l a) + 1 / 10 ^ 13 * X.R e +
        1 / 10 ^ 40 * (N ^ 2 * volume.real (X.exc (1 / (8 * 10 ^ 13) * N))) := by
  have hN := T.N_pos
  have he := T.e_pos
  have he1 := T.e_le
  have hl := X.l_nonneg a
  have hq := X.q_nonneg a
  have hR := X.R_nonneg e
  have hE : 0 ≤ volume.real (X.exc (1 / (8 * 10 ^ 13) * N)) := measureReal_nonneg
  obtain ⟨c1, c2⟩ := T.ccl_card (X.j a)
  have hij := (X.rep a).ij; have hik := (X.rep a).ik; have hjk := (X.rep a).jk
  set J := X.ccl e (X.j a) with hJ
  have hRE : 0 ≤ 1 / 10 ^ 13 * X.R e +
      1 / 10 ^ 40 * (N ^ 2 * volume.real (X.exc (1 / (8 * 10 ^ 13) * N))) := by positivity
  have hpb {b : Fin M} (hb : b ∈ J) : |X.p b (X.k a)| ≤ e := by
    obtain ⟨b1, b2⟩ := X.mem_ccl.1 hb
    exact (X.abs_p_le (by rw [b1]; exact hjk.symm)).trans b2
  -- a uniform bound for the summands suffices
  have unif {v : ℝ} (hv : 0 ≤ v)
      (h : ∀ b ∈ J, min (X.l a) (X.q a * |X.p b (X.k a)|) ≤ v) :
      ∑ b ∈ J, min (X.l a) (X.q a * |X.p b (X.k a)|) ≤ 11 / 10 * N * v := by
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hv
  have hNl : 0 ≤ N ^ 2 * X.l a := by positivity
  rcases hl.eq_or_lt with h0 | h0
  · have := unif le_rfl fun b _ => (min_le_left _ _).trans h0.symm.le
    have := mul_le_mul_of_nonneg_left this hN.le
    linarith
  by_cases ht : X.l a ≤ X.q a / 10 ^ 8
  swap
  · push Not at ht
    have h1 := unif (v := X.l a / 10 ^ 50) (by positivity) fun b hb => by
      refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left ((hpb hb).trans he1) hq).trans ?_)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hN.le
    linarith
  have hc : N / 10 ^ 13 < cnt (X.cl (X.i a)) (fun b => |X.p b (X.k a)|) (X.q a / 10 ^ 4) := by
    by_contra! hcon
    exact ha ⟨h0, ht, hcon⟩
  have hq0 : 0 < X.q a := by linarith
  set s1 := X.l a / 10 ^ 13 / X.q a with hs1
  have hs1' : X.q a * s1 = X.l a / 10 ^ 13 := by rw [hs1]; field_simp
  have hs10 : 0 < s1 := by positivity
  rcases le_total (cnt J (fun b => |X.p b (X.k a)|) s1) (N / 10 ^ 13) with h | h
  · have h1 : ∑ b ∈ J, min (X.l a) (X.q a * |X.p b (X.k a)|) ≤
        ∑ b ∈ J, (X.l a / 10 ^ 13 + X.l a * above s1 |X.p b (X.k a)|) := by
      refine Finset.sum_le_sum fun b _ => ?_
      unfold above
      split_ifs with h2
      · refine (min_le_left _ _).trans ?_; linarith
      · refine (min_le_right _ _).trans ?_
        rw [mul_zero, add_zero, ← hs1']
        exact mul_le_mul_of_nonneg_left (not_lt.1 h2) hq
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h hl
    have h3 := mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ X.l a / 10 ^ 13)
    change _ ≤ _ + X.l a * cnt J (fun b => |X.p b (X.k a)|) s1 at h1
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h3 h2)) hN.le
    linarith
  · have hex : s1 < e := by
      by_contra! hcon
      have : cnt J (fun b => |X.p b (X.k a)|) s1 = 0 :=
        Finset.sum_eq_zero fun b hb => by
          rw [above, ite_eq_right (not_lt.2 ((hpb hb).trans hcon))]
      rw [this] at h
      have : 0 < N / 10 ^ 13 := by positivity
      linarith
    have h1 := T.two_dirs hij hik hjk (s := min (X.q a / 10 ^ 4) s1)
      (le_min (by positivity) hs10.le)
      ((min_le_right _ _).trans (by linarith))
      (fun t ht => hc.le.trans (cnt_antitone _ _ (ht.le.trans (min_le_left _ _))))
      (fun t ht => h.trans ((cnt_antitone _ _ (ht.le.trans (min_le_right _ _))).trans
        (cnt_mono_set (Finset.filter_subset _ _) _ _)))
    have h2 : X.l a ≤ min (X.q a / 10 ^ 4) s1 / 10 ^ 42 := by
      have e1 : X.l a = X.q a * s1 * 10 ^ 13 := by rw [hs1']; ring
      rcases min_cases (X.q a / 10 ^ 4) s1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, e1]
      · have := mul_le_mul_of_nonneg_left (hex.le.trans he1) hq
        linarith
      · have := mul_le_mul_of_nonneg_right (haq.trans he1) hs10.le
        linarith
    have h3 := unif hl fun b _ => min_le_left _ _
    have h4 := mul_le_mul_of_nonneg_left h3 hN.le
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg N)
    have h6 := X.Rcl_le e (X.k a)
    have h7 : 0 ≤ N ^ 2 * volume.real (X.exc (1 / (8 * 10 ^ 13) * N)) := by positivity
    linarith

end Tight

end Conf

end FejesToth.Discrete
