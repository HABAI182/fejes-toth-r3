module

public import FejesToth.DiscreteAsymptotic.CountWildSum

/-!
# Families near a frame with balanced medians satisfy the bound

`cross_finite`: for a family satisfying `Tight`, the sum of all pair errors is at most the excess of
the expected number of pairs in a common cell.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

namespace Conf

variable {M : ℕ} (X : Conf M)

lemma er_sep {a b : Fin M} {e : ℝ} (he : e ≤ 1 / 1000) :
    X.er a b ≤ 3 * X.l a + 3 * X.l b - 1 / 10 ^ 6 * X.sepPair e a b := by
  unfold sepPair
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    have h4 := X.er_same h3 h1 h2 he
    have h5 := X.gap_nonneg a b
    have h6 := mul_le_mul_of_nonneg_right (by linarith : 10 * e ≤ 1)
      (add_nonneg (X.l_nonneg a) (X.l_nonneg b))
    linarith [X.l_nonneg a, X.l_nonneg b]
  · have := X.er_crude a b; linarith

lemma itr_nonneg (a b : Fin M) : 0 ≤ X.itr a b := by
  unfold itr inter
  split_ifs
  · positivity
  · exact le_rfl

lemma er_core {a b : Fin M} {e : ℝ} (he : e ≤ 1 / 1000) (ha : X.q a ≤ e)
    (hb : X.q b ≤ e) :
    X.er a b ≤ 4 * (X.itr a b + X.itr b a) + 10 * e * (X.l a + X.l b) -
      1 / 10 ^ 6 * X.sepPair e a b := by
  have h1 := X.itr_nonneg a b
  have h2 := X.itr_nonneg b a
  by_cases h : X.i a = X.i b
  · have h3 := X.er_same h ha hb he
    have h4 := X.gap_nonneg a b
    rw [sepPair, ite_eq_left ⟨ha, hb, h⟩]
    linarith
  · rw [sepPair, ite_eq_right fun h' => h h'.2.2]
    have := X.er_cross h ha hb he
    linarith

open Classical in
/-- The points near the axes which are not wild. -/
noncomputable def tame (N e : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun a => X.q a ≤ e ∧ ¬X.Wld N a

open Classical in
lemma mem_tame {N e : ℝ} {a : Fin M} : a ∈ X.tame N e ↔ X.q a ≤ e ∧ ¬X.Wld N a := by
  rw [tame, Finset.mem_filter]; simp

open Classical in
lemma sum_ccl0 (N e : ℝ) (f : Fin M → ℝ) :
    ∑ m, ∑ b ∈ X.ccl0 N e m, f b = ∑ b ∈ X.tame N e, f b := by
  rw [← Finset.sum_fiberwise (X.tame N e) X.i]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  rw [mem_ccl0, Finset.mem_filter, mem_tame]
  tauto

namespace Tight

variable {X} {N e δ : ℝ} (T : X.Tight N e δ)

include T

lemma far_wild {a : Fin M} (h : e < X.q a) (h0 : 0 < X.l a) : X.Wld N a := by
  have h1 := T.near a
  have he := T.e_pos
  refine ⟨h0, by linarith, ?_⟩
  have h2 : cnt (X.cl (X.i a)) (fun b => |X.p b (X.k a)|) (X.q a / 10 ^ 4) ≤
      (((X.cl (X.i a)).filter fun b => e / 10 ^ 4 < X.q b).card : ℝ) := by
    rw [cnt, ← Finset.sum_boole]
    refine Finset.sum_le_sum fun b hb => ?_
    unfold above
    by_cases h3 : X.q a / 10 ^ 4 < |X.p b (X.k a)|
    · have h4 : |X.p b (X.k a)| ≤ X.q b :=
        X.abs_p_le (by rw [X.mem_cl.1 hb]; exact (X.rep a).ik.symm)
      rw [ite_eq_left h3, ite_eq_left (by linarith)]
    · rw [ite_eq_right h3]; split_ifs <;> norm_num
  have h3 := T.card_far (P := fun b => e / 10 ^ 4 < X.q b) (fun _ h => h) (X.cl (X.i a))
  have h4 := T.δN
  have := T.N_pos
  linarith

/-- Total error of a point outside the tame set against the tame set. -/
lemma outer_sum {a : Fin M} (ha : a ∉ X.tame N e) :
    N * ∑ b ∈ X.tame N e, X.er a b ≤
      -(1 / 100) * (N ^ 2 * X.l a) + 5 * (N * ∑ b ∈ X.tame N e, X.l b) + X.R e +
        12 * (N ^ 2 * volume.real (X.exc (1 / 1000 * N))) -
        1 / 10 ^ 6 * (N * ∑ b ∈ X.tame N e, X.sepPair e a b) := by
  have hN := T.N_pos
  by_cases hw : X.Wld N a
  · have := T.wild_sum hw
    rwa [sum_ccl0, sum_ccl0, sum_ccl0] at this
  have hq : e < X.q a := by
    by_contra! hcon
    exact ha (X.mem_tame.2 ⟨hcon, hw⟩)
  have hl : X.l a = 0 := by
    by_contra hcon
    exact hw (T.far_wild hq (lt_of_le_of_ne (X.l_nonneg a) (Ne.symm hcon)))
  have h1 : ∑ b ∈ X.tame N e, X.sepPair e a b = 0 := Finset.sum_eq_zero fun b _ => by
    rw [sepPair, ite_eq_right fun h => not_lt.2 h.1 hq]
  have h2 : ∑ b ∈ X.tame N e, X.er a b ≤ 3 * ∑ b ∈ X.tame N e, X.l b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have := X.er_crude a b
    rw [hl] at this; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hN.le
  have h4 : 0 ≤ N * ∑ b ∈ X.tame N e, X.l b :=
    mul_nonneg hN.le (Finset.sum_nonneg fun b _ => X.l_nonneg b)
  have h5 := X.R_nonneg e
  have h6 : 0 ≤ N ^ 2 * volume.real (X.exc (1 / 1000 * N)) := by positivity
  rw [h1, hl]
  linarith

lemma itr_sum {a : Fin M} (ha : a ∈ X.tame N e) : N * ∑ b ∈ X.tame N e, X.itr a b ≤
    4 / 10 ^ 13 * (N ^ 2 * X.l a) + 1 / 10 ^ 13 * X.R e +
      1 / 10 ^ 40 * (N ^ 2 * volume.real (X.exc (1 / (8 * 10 ^ 13) * N))) := by
  obtain ⟨h1, h2⟩ := X.mem_tame.1 ha
  refine le_trans (mul_le_mul_of_nonneg_left ?_ T.N_pos.le) (T.inter_sum_le h1 h2)
  have e1 : ∑ b ∈ X.tame N e, X.itr a b = ∑ b ∈ (X.tame N e).filter (fun b => X.i b = X.j a),
      min (X.l a) (X.q a * |X.p b (X.k a)|) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun b _ => rfl
  rw [e1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ =>
    le_min (X.l_nonneg a) (mul_nonneg (X.q_nonneg a) (abs_nonneg _))
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
  exact X.mem_ccl.2 ⟨h4, (X.mem_tame.1 h3).1⟩

open Classical in
lemma card_outer : (((X.tame N e)ᶜ).card : ℝ) ≤ 2 / 10 ^ 12 * N := by
  have hN := T.N_pos
  have he := T.e_pos
  have h1 : (X.tame N e)ᶜ ⊆ (Finset.univ.filter fun a => X.Wld N a) ∪
      Finset.univ.filter fun a => e < X.q a := by
    intro a ha
    rw [Finset.mem_compl, mem_tame, not_and_or, not_not, not_le] at ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ha.symm
  have h2 : (((X.tame N e)ᶜ).card : ℝ) ≤ (Finset.univ.filter fun a => X.Wld N a).card +
      (Finset.univ.filter fun a => e < X.q a).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := X.card_wild_le hN.le
  have h4 := T.card_far (P := fun b => e < X.q b) (fun a h => by linarith) Finset.univ
  have h5 := T.δN
  linarith

/-- **The sum of all pair errors is at most the excess.** -/
theorem sum_er_le : ∑ a, ∑ b, X.er a b ≤
    X.total - ((M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ)) := by
  classical
  have hN := T.N_pos
  have hN' := T.hN
  have he := T.e_pos
  have he1 := T.e_le
  have hR := X.R_nonneg e
  have hst := T.card_far (P := fun b => e < X.q b) (fun a h => by linarith) Finset.univ
  have x1 := X.exc_le (ρ := 1 / 1000) he.le (by linarith) T.size hst (by linarith [T.δ_le])
    (by linarith) hN.le
  have x2 := X.exc_le (ρ := 1 / (8 * 10 ^ 13)) he.le (by linarith) T.size hst
    (by linarith [T.δ_le]) (by linarith) hN.le
  set Q := X.total - ((M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ)) with hQ
  set V := volume.real (X.exc (1 / 1000 * N)) with hV
  set V' := volume.real (X.exc (1 / (8 * 10 ^ 13) * N)) with hV'
  have hV0 : 0 ≤ N ^ 2 * V := mul_nonneg (sq_nonneg N) measureReal_nonneg
  have hV0' : 0 ≤ N ^ 2 * V' := mul_nonneg (sq_nonneg N) measureReal_nonneg
  set C := X.tame N e with hC
  set LC := ∑ a ∈ C, X.l a with hLC
  set LU := ∑ a ∈ Cᶜ, X.l a with hLU
  have hLC0 : 0 ≤ LC := Finset.sum_nonneg fun a _ => X.l_nonneg a
  have hLU0 : 0 ≤ LU := Finset.sum_nonneg fun a _ => X.l_nonneg a
  have hu := T.card_outer
  rw [← hC] at hu
  set u : ℝ := ((Cᶜ).card : ℝ) with hu'
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  have hc : (C.card : ℝ) ≤ 3 * N := by
    rw [← T.hM]; exact_mod_cast (Finset.card_le_univ C).trans_eq (Fintype.card_fin M)
  -- the smallest coordinates of tame points
  have hL : N * LC ≤ 60 * X.R e + 18 * (N ^ 2 * V) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hN.le) T.sum_l_le
    rw [hLC, hC, ← sum_ccl0]
    exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun a _ _ => X.l_nonneg a
  -- tame pairs
  have s1 : ∑ a ∈ C, ∑ b ∈ C, X.er a b ≤ 8 * ∑ a ∈ C, ∑ b ∈ C, X.itr a b +
      10 * e * (2 * (C.card * LC)) - 1 / 10 ^ 6 * ∑ a ∈ C, ∑ b ∈ C, X.sepPair e a b := by
    have h1 : ∑ a ∈ C, ∑ b ∈ C, X.er a b ≤ ∑ a ∈ C, ∑ b ∈ C,
        (4 * (X.itr a b + X.itr b a) + 10 * e * (X.l a + X.l b) -
          1 / 10 ^ 6 * X.sepPair e a b) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        X.er_core (by linarith) (X.mem_tame.1 ha).1 (X.mem_tame.1 hb).1
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_comm (f := fun a b => X.itr b a)]
    ring
  have s2 : N * ∑ a ∈ C, ∑ b ∈ C, X.itr a b ≤ 4 / 10 ^ 13 * (N ^ 2 * LC) +
      3 * N * (1 / 10 ^ 13 * X.R e + 1 / 10 ^ 40 * (N ^ 2 * V')) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a ha => T.itr_sum ha).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 1 / 10 ^ 13 * X.R e + 1 / 10 ^ 40 * (N ^ 2 * V'))
    rw [← hC, ← hLC, ← hV']
    linarith
  -- mixed pairs
  have s3 : N * ∑ a ∈ Cᶜ, ∑ b ∈ C, X.er a b ≤ -(1 / 100) * (N ^ 2 * LU) +
      u * (5 * (N * LC) + X.R e + 12 * (N ^ 2 * V)) -
      1 / 10 ^ 6 * (N * ∑ a ∈ Cᶜ, ∑ b ∈ C, X.sepPair e a b) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a ha => T.outer_sum (Finset.mem_compl.1 ha)).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    linarith
  -- outer pairs
  have s4 : ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, X.er a b ≤ 6 * (u * LU) -
      1 / 10 ^ 6 * ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, X.sepPair e a b := by
    have h1 : ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, X.er a b ≤ ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ,
        (3 * X.l a + 3 * X.l b - 1 / 10 ^ 6 * X.sepPair e a b) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => X.er_sep (by linarith)
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have split (f : Fin M → Fin M → ℝ) (hf : ∀ a b, f a b = f b a) : ∑ a, ∑ b, f a b =
      ∑ a ∈ C, ∑ b ∈ C, f a b + 2 * ∑ a ∈ Cᶜ, ∑ b ∈ C, f a b + ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, f a b := by
    have h1 (a : Fin M) : ∑ b, f a b = ∑ b ∈ C, f a b + ∑ b ∈ Cᶜ, f a b :=
      (Finset.sum_add_sum_compl C _).symm
    have h2 : ∑ a ∈ C, ∑ b ∈ Cᶜ, f a b = ∑ a ∈ Cᶜ, ∑ b ∈ C, f a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hf b a
    rw [← Finset.sum_add_sum_compl C]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [h2]; ring
  have e1 := split X.er X.er_comm
  have e2 : X.R e = _ := split (X.sepPair e) (X.sepPair_comm e)
  -- conclusion
  have g1 : u * (5 * (N * LC) + X.R e + 12 * (N ^ 2 * V)) ≤
      2 / 10 ^ 12 * N * (5 * (N * LC) + X.R e + 12 * (N ^ 2 * V)) :=
    mul_le_mul_of_nonneg_right hu (by positivity)
  have g2 : u * LU ≤ 2 / 10 ^ 12 * N * LU := mul_le_mul_of_nonneg_right hu hLU0
  have g3 : 10 * e * (2 * (C.card * LC)) ≤ 1 / 10 ^ 50 * (N * LC) := by
    have h1 := mul_le_mul_of_nonneg_right hc hLC0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 20 * e)
    have h3 := mul_le_mul_of_nonneg_right he1 (by positivity : 0 ≤ 60 * (N * LC))
    have : 0 ≤ N * LC := by positivity
    linarith
  rw [e1]
  generalize ∑ a ∈ C, ∑ b ∈ C, X.er a b = S1 at *
  generalize ∑ a ∈ Cᶜ, ∑ b ∈ C, X.er a b = S2 at *
  generalize ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, X.er a b = S3 at *
  generalize ∑ a ∈ C, ∑ b ∈ C, X.itr a b = I1 at *
  generalize ∑ a ∈ C, ∑ b ∈ C, X.sepPair e a b = P1 at *
  generalize ∑ a ∈ Cᶜ, ∑ b ∈ C, X.sepPair e a b = P2 at *
  generalize ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, X.sepPair e a b = P3 at *
  have k1 : I1 ≤ 4 / 10 ^ 13 * (N * LC) +
      3 * (1 / 10 ^ 13 * X.R e + 1 / 10 ^ 40 * (N ^ 2 * V')) := by
    refine le_of_mul_le_mul_left (s2.trans (le_of_eq ?_)) hN
    ring
  have k2 : S2 ≤ -(1 / 100) * (N * LU) +
      2 / 10 ^ 12 * (5 * (N * LC) + X.R e + 12 * (N ^ 2 * V)) - 1 / 10 ^ 6 * P2 := by
    refine le_of_mul_le_mul_left ((s3.trans (sub_le_sub_right (add_le_add le_rfl g1) _)).trans
      (le_of_eq ?_)) hN
    ring
  have hNLU : 0 ≤ N * LU := by positivity
  have hNLC : 0 ≤ N * LC := by positivity
  have hQ0 : 0 ≤ Q := by linarith
  linarith

end Tight

end Conf

end FejesToth.Discrete
