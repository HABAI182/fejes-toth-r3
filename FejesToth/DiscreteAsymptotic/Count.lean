module

public import FejesToth.DiscreteAsymptotic.Excess

/-!
# Families concentrated near a frame with balanced medians

`Tight X N e δ` collects the hypotheses on a family of `M = 3 N` points: every point is very close
to a coordinate circle, almost all points are very close to the axes, the clusters have almost equal
size and `0` is almost a median of each pair of clusters.

`sum_l_le`: the sum of the smallest coordinates of the points near the axes is bounded by the
separated pairs `R` and the unbalanced levels.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma pair_perm {m n r : Fin 3} (h1 : m ≠ n) (h2 : m ≠ r) (h3 : n ≠ r) (f : Fin 3 → ℝ) :
    min (f (m + 1)) (f (m + 2)) = min (f n) (f r) := by
  fin_cases m <;> fin_cases n <;> fin_cases r <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact rfl |
      exact min_comm _ _

lemma sign_cases (v : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ v = s * |v| ∧ s * v = |v| := by
  rcases le_total 0 v with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring, by rw [abs_of_nonneg h]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring, by rw [abs_of_nonpos h]; ring⟩

section

variable {α : Type*}

lemma cnt_antitone (I : Finset α) (f : α → ℝ) {s t : ℝ} (h : s ≤ t) : cnt I f t ≤ cnt I f s := by
  refine Finset.sum_le_sum fun a _ => ?_
  unfold above
  split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num

lemma cnt_filter_ge (I : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℝ) (t : ℝ) :
    cnt I f t ≤ cnt (I.filter P) f t + (I.filter fun a => ¬P a).card := by
  have h := Finset.sum_filter_add_sum_filter_not I P fun a => above t (f a)
  have h2 := cnt_le (I.filter fun a => ¬P a) f t
  unfold cnt at *
  linarith

lemma cnt_mono_set {I J : Finset α} (h : I ⊆ J) (f : α → ℝ) (t : ℝ) : cnt I f t ≤ cnt J f t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => above_nonneg _ _

/-- The quadrant counts and the two margins. -/
lemma quad_table (I : Finset α) (f g : α → ℝ) (t : ℝ) : ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    0 ≤ d ∧ quad I f g t = a * d + b * c ∧ cnt I f t = a + b ∧ cnt I g t = a + c ∧
    (I.card : ℝ) = a + b + c + d ∧ a = ∑ x ∈ I, above t (f x) * above t (g x) ∧
    d = ∑ x ∈ I, (1 - above t (f x)) * (1 - above t (g x)) := by
  have a1 (x : α) := above_nonneg t (f x)
  have a2 (x : α) := above_nonneg t (g x)
  have b1 (x : α) := sub_nonneg.2 (above_le_one t (f x))
  have b2 (x : α) := sub_nonneg.2 (above_le_one t (g x))
  refine ⟨∑ x ∈ I, above t (f x) * above t (g x), ∑ x ∈ I, above t (f x) * (1 - above t (g x)),
    ∑ x ∈ I, (1 - above t (f x)) * above t (g x),
    ∑ x ∈ I, (1 - above t (f x)) * (1 - above t (g x)),
    Finset.sum_nonneg fun x _ => mul_nonneg (a1 x) (a2 x),
    Finset.sum_nonneg fun x _ => mul_nonneg (a1 x) (b2 x),
    Finset.sum_nonneg fun x _ => mul_nonneg (b1 x) (a2 x),
    Finset.sum_nonneg fun x _ => mul_nonneg (b1 x) (b2 x), rfl, ?_, ?_, ?_, rfl, rfl⟩
  · rw [cnt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [cnt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp_rw [← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by push_cast; ring

lemma quad_nonneg (I : Finset α) (f g : α → ℝ) (t : ℝ) : 0 ≤ quad I f g t := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h, -⟩ := quad_table I f g t
  rw [h]; positivity

lemma cnt_abs_le (I : Finset α) (f : α → ℝ) (t : ℝ) :
    cnt I (fun a => |f a|) t ≤ cnt I (fun a => 1 * f a) t + cnt I (fun a => -1 * f a) t := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := above_nonneg t (1 * f a)
  have h2 := above_nonneg t (-1 * f a)
  change above t |f a| ≤ above t (1 * f a) + above t (-1 * f a)
  rcases abs_cases (f a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [one_mul] at *; linarith
  · rw [neg_one_mul] at *; linarith

lemma abs_signed_sub {s : ℝ} (hs : s = 1 ∨ s = -1) (v w : ℝ) : |s * v - s * w| = |v - w| := by
  rw [← mul_sub, abs_mul]
  rcases hs with rfl | rfl <;> norm_num

end

namespace Conf

variable {M : ℕ} (X : Conf M)

/-- Hypotheses on the family. -/
structure Tight (N e δ : ℝ) : Prop where
  hM : (M : ℝ) = 3 * N
  hN : 10 ^ 16 ≤ N
  e_pos : 0 < e
  e_le : e ≤ 1 / 10 ^ 60
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ 1 / 10 ^ 15
  near : ∀ a, X.l a ≤ e / 10 ^ 8
  far : ((Finset.univ.filter fun a => e / 10 ^ 4 < X.q a).card : ℝ) ≤ δ * N
  size : ∀ m, |((X.cl m).card : ℝ) - N| ≤ δ * N
  med : ∀ m n σ, m ≠ n → (σ = 1 ∨ σ = -1) →
    cnt (X.cl m) (fun a => σ * X.p a n) 0 + cnt (X.cl n) (fun a => -σ * X.p a m) 0 ≤ (1 + δ) * N

/-- The points of a cluster near the axis. -/
noncomputable def ccl (e : ℝ) (m : Fin 3) : Finset (Fin M) := (X.cl m).filter fun a => X.q a ≤ e

lemma mem_ccl {e : ℝ} {m : Fin 3} {a : Fin M} : a ∈ X.ccl e m ↔ X.i a = m ∧ X.q a ≤ e := by
  rw [ccl, Finset.mem_filter, mem_cl]

/-- The separation of two points of one cluster. -/
noncomputable def gap (a b : Fin M) : ℝ :=
  min |X.p a (X.i a + 1) - X.p b (X.i a + 1)| |X.p a (X.i a + 2) - X.p b (X.i a + 2)|

lemma gap_eq {a : Fin M} {m n r : Fin 3} (hm : X.i a = m) (h1 : m ≠ n) (h2 : m ≠ r) (h3 : n ≠ r)
    (b : Fin M) : X.gap a b = min |X.p a n - X.p b n| |X.p a r - X.p b r| := by
  rw [gap, hm]
  exact pair_perm h1 h2 h3 fun s => |X.p a s - X.p b s|

lemma gap_nonneg (a b : Fin M) : 0 ≤ X.gap a b := le_min (abs_nonneg _) (abs_nonneg _)

/-- Separated pairs of one cluster near the axis. -/
noncomputable def sepPair (e : ℝ) (a b : Fin M) : ℝ :=
  if X.q a ≤ e ∧ X.q b ≤ e ∧ X.i a = X.i b then X.gap a b else 0

lemma sepPair_nonneg (e : ℝ) (a b : Fin M) : 0 ≤ X.sepPair e a b := by
  unfold sepPair; split_ifs
  · exact X.gap_nonneg a b
  · exact le_rfl

lemma gap_comm {a b : Fin M} (h : X.i a = X.i b) : X.gap a b = X.gap b a := by
  unfold gap; rw [h, abs_sub_comm, abs_sub_comm (X.p a (X.i b + 2))]

lemma sepPair_comm (e : ℝ) (a b : Fin M) : X.sepPair e a b = X.sepPair e b a := by
  unfold sepPair
  by_cases h : X.i a = X.i b
  · rw [X.gap_comm h]
    simp only [h, and_true]
    congr 1; exact propext and_comm
  · have h' : ¬X.i b = X.i a := fun e => h e.symm
    simp [h, h']

/-- The sum over all separated pairs. -/
noncomputable def R (e : ℝ) : ℝ := ∑ a, ∑ b, X.sepPair e a b

/-- The sum over the separated pairs of one cluster. -/
noncomputable def Rcl (e : ℝ) (m : Fin 3) : ℝ := ∑ a ∈ X.ccl e m, ∑ b ∈ X.ccl e m, X.gap a b

lemma Rcl_nonneg (e : ℝ) (m : Fin 3) : 0 ≤ X.Rcl e m :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => X.gap_nonneg a b

lemma sum_Rcl (e : ℝ) : ∑ m, X.Rcl e m = X.R e := by
  have h1 (a : Fin M) : ∑ b, X.sepPair e a b =
      if X.q a ≤ e then ∑ b ∈ X.ccl e (X.i a), X.gap a b else 0 := by
    split_ifs with h
    · rw [ccl, cl, Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold sepPair
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨-, h2, h3⟩; exact ⟨h3.symm, h2⟩
      · rintro ⟨h2, h3⟩; exact ⟨h, h3, h2.symm⟩
    · refine Finset.sum_eq_zero fun b _ => ?_
      unfold sepPair; rw [ite_eq_right fun h2 => h h2.1]
  unfold R
  simp_rw [h1]
  rw [← Finset.sum_fiberwise Finset.univ X.i]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Rcl, ccl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(X.mem_cl.1 ha), ccl]

lemma Rcl_le (e : ℝ) (m : Fin 3) : X.Rcl e m ≤ X.R e := by
  rw [← sum_Rcl]
  exact Finset.single_le_sum (fun m _ => X.Rcl_nonneg e m) (Finset.mem_univ m)

lemma R_nonneg (e : ℝ) : 0 ≤ X.R e := (X.Rcl_nonneg e 0).trans (X.Rcl_le e 0)

lemma exc_mono {θ θ' : ℝ} (h : θ' ≤ θ) : X.exc θ ⊆ X.exc θ' := fun _ ⟨h1, m, n, σ, h2, h3, h4⟩ =>
  ⟨h1, m, n, σ, h2, h3, h.trans h4⟩

/-- Balance outside the exceptional levels. -/
lemma cnt_lt {θ t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) (hE : t ∉ X.exc θ) {m n : Fin 3} (h : m ≠ n)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cnt (X.cl m) (fun a => σ * X.p a n) t < cnt (X.cl n) (fun a => -σ * X.p a m) t + θ := by
  by_contra! hcon
  exact hE ⟨ht, m, n, σ, h, hσ, by rw [bal]; linarith⟩

lemma neg_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num

lemma cnt_lt' {θ t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) (hE : t ∉ X.exc θ) {m n : Fin 3} (h : m ≠ n)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cnt (X.cl n) (fun a => -σ * X.p a m) t < cnt (X.cl m) (fun a => σ * X.p a n) t + θ := by
  have := X.cnt_lt ht hE h.symm (neg_sign hσ)
  rwa [neg_neg] at this

namespace Tight

variable {X} {N e δ : ℝ} (T : X.Tight N e δ)

include T

lemma N_pos : 0 < N := lt_of_lt_of_le (by norm_num) T.hN

lemma δN : 0 ≤ δ * N ∧ δ * N ≤ N / 10 ^ 15 := by
  refine ⟨mul_nonneg T.δ_nonneg T.N_pos.le, ?_⟩
  have := mul_le_mul_of_nonneg_right T.δ_le T.N_pos.le
  linarith

lemma card_far {P : Fin M → Prop} [DecidablePred P] (hP : ∀ a, P a → e / 10 ^ 4 < X.q a)
    (I : Finset (Fin M)) : ((I.filter P).card : ℝ) ≤ δ * N := by
  refine le_trans ?_ T.far
  exact Nat.cast_le.2 (Finset.card_le_card fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hP a (Finset.mem_filter.1 ha).2⟩)

lemma ccl_card (m : Fin 3) : (1 - 1 / 10 ^ 14) * N ≤ (X.ccl e m).card ∧
    ((X.ccl e m).card : ℝ) ≤ (1 + 1 / 10 ^ 14) * N := by
  have h1 := abs_le.1 (T.size m)
  have h2 := T.δN
  have h3 : ((X.ccl e m).card : ℝ) + ((X.cl m).filter fun a => ¬X.q a ≤ e).card =
      (X.cl m).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := X.cl m) fun a => X.q a ≤ e
  have h4 := T.card_far (P := fun a => ¬X.q a ≤ e) (fun a ha => by
    have := T.e_pos; push Not at ha; linarith) (X.cl m)
  have h5 : (0 : ℝ) ≤ ((X.cl m).filter fun a => ¬X.q a ≤ e).card := Nat.cast_nonneg _
  constructor <;> linarith

lemma cnt_ccl (m : Fin 3) (f : Fin M → ℝ) (t : ℝ) :
    cnt (X.cl m) f t ≤ cnt (X.ccl e m) f t + δ * N := by
  have h4 := T.card_far (P := fun a => ¬X.q a ≤ e) (fun a ha => by
    have := T.e_pos; push Not at ha; linarith) (X.cl m)
  exact (cnt_filter_ge (X.cl m) (fun a => X.q a ≤ e) f t).trans (by rw [ccl]; linarith)

/-- Neither cut leaves much more than half of a cluster beyond it. -/
lemma margin {t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) (hE : t ∉ X.exc (1 / 1000 * N)) {m n : Fin 3}
    (h : m ≠ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cnt (X.cl m) (fun a => σ * X.p a n) t ≤ 51 / 100 * N := by
  have h1 := X.cnt_lt ht hE h hσ
  have h2 := T.med m n σ h hσ
  have h3 := cnt_antitone (X.cl m) (fun a => σ * X.p a n) ht.1.le
  have h4 := cnt_antitone (X.cl n) (fun a => -σ * X.p a m) ht.1.le
  have := T.δN; have := T.N_pos
  linarith

/-- The smallest coordinates of one cluster. -/
lemma sum_l_ccl (m : Fin 3) : N * ∑ a ∈ X.ccl e m, X.l a ≤
    60 * X.Rcl e m + 6 * (N ^ 2 * volume.real (X.exc (1 / 1000 * N))) := by
  obtain ⟨n, r, h1, h2, h3⟩ : ∃ n r, m ≠ n ∧ m ≠ r ∧ n ≠ r :=
    (by decide : ∀ m : Fin 3, ∃ n r, m ≠ n ∧ m ≠ r ∧ n ≠ r) m
  have hN := T.N_pos
  obtain ⟨c1, c2⟩ := T.ccl_card m
  set I := X.ccl e m with hI
  set E := X.exc (1 / 1000 * N) with hEdef
  set c : ℝ := (I.card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hsub : I ⊆ X.cl m := Finset.filter_subset _ _
  -- one pair of signs
  have key {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
      2 / 25 * c * ∑ a ∈ I, clamp (min (s * X.p a n) (s' * X.p a r)) (1 / 2) ≤
        X.Rcl e m + 2 / 25 * c * c * volume.real E := by
    have h := sep_ge (κ := Unit) {()} I (fun _ a => s * X.p a n) (fun _ a => s' * X.p a r)
      (fun a b => min |X.p a n - X.p b n| |X.p a r - X.p b r|)
      (fun _ _ a b => by rw [abs_signed_sub hs, abs_signed_sub hs']) (h := 1 / 2)
      (C := 2 / 25 * c * c) (by norm_num) (by positivity) (X.measurableSet_exc _)
      (X.volume_exc_ne_top (1 / 1000 * N))
      (ψ := fun t => 2 / 25 * c * cnt I (fun a => min (s * X.p a n) (s' * X.p a r)) t)
      ((integrable_cnt _ _ _).const_mul _)
      (fun t _ => mul_le_mul_of_nonneg_left (cnt_le _ _ _) (by positivity)) (fun t ht hE => by
        rw [Finset.sum_singleton]
        have g1 := (cnt_mono_set (hsub : I ⊆ X.cl m) (fun a => s * X.p a n) t).trans
          (T.margin ht hE h1 hs)
        have g2 := (cnt_mono_set (hsub : I ⊆ X.cl m) (fun a => s' * X.p a r) t).trans
          (T.margin ht hE h2 hs')
        obtain ⟨a, b, c', d, ha, hb, hc', hd, q1, q2, q3, q4, q5, -⟩ :=
          quad_table I (fun a => s * X.p a n) (fun a => s' * X.p a r) t
        have t0 := table_linear ha hb hc' hd (by rw [← q4, ← q2]; linarith)
          (by rw [← q4, ← q3]; linarith)
        rw [← q4, ← q1] at t0
        have e4 : cnt I (fun a => min (s * X.p a n) (s' * X.p a r)) t = a := by
          rw [q5]
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold above
          simp only [lt_min_iff]
          split_ifs <;> simp_all
        change 2 / 25 * c * cnt I (fun a => min (s * X.p a n) (s' * X.p a r)) t ≤ _
        rw [e4]
        linarith)
    rw [integral_const_mul, integral_cnt] at h
    refine h.trans (le_of_eq ?_)
    rw [Finset.card_singleton, Nat.cast_one, one_mul, Rcl]
    congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
    exact (X.gap_eq (X.mem_ccl.1 ha).1 h1 h2 h3 b).symm
  have k1 := key (Or.inl rfl) (Or.inl rfl)
  have k2 := key (Or.inl rfl) (Or.inr rfl)
  have k3 := key (Or.inr rfl) (Or.inl rfl)
  have k4 := key (Or.inr rfl) (Or.inr rfl)
  have hsum : ∑ a ∈ I, X.l a ≤ ∑ a ∈ I, clamp (min (1 * X.p a n) (1 * X.p a r)) (1 / 2) +
      ∑ a ∈ I, clamp (min (1 * X.p a n) (-1 * X.p a r)) (1 / 2) +
      ∑ a ∈ I, clamp (min (-1 * X.p a n) (1 * X.p a r)) (1 / 2) +
      ∑ a ∈ I, clamp (min (-1 * X.p a n) (-1 * X.p a r)) (1 / 2) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have hi := (X.mem_ccl.1 ha).1
    have hn := X.abs_p_le (a := a) (m := n) (by rw [hi]; exact h1.symm)
    have hr := X.abs_p_le (a := a) (m := r) (by rw [hi]; exact h2.symm)
    have hq := X.q_le a
    have c0 (v : ℝ) : 0 ≤ clamp v (1 / 2) := le_max_right _ _
    have hl : X.l a ≤ min |X.p a n| |X.p a r| := by
      have := X.l_le_q a
      have a1 := (X.rep a).ij
      rw [hi] at a1
      have a2 := (X.rep a).ik
      rw [hi] at a2
      refine le_min ?_ ?_
      · rcases cell_cases a1 a2 (X.rep a).jk n with h | h | h
        · exact absurd h.symm h1
        · rw [h]; exact le_rfl
        · rw [h]; exact this
      · rcases cell_cases a1 a2 (X.rep a).jk r with h | h | h
        · exact absurd h.symm h2
        · rw [h]; exact le_rfl
        · rw [h]; exact this
    have fin {v : ℝ} (hv : v = min |X.p a n| |X.p a r|) : X.l a ≤ clamp v (1 / 2) := by
      rw [hv]
      refine hl.trans (le_trans (le_min le_rfl ?_) (le_max_left _ _))
      exact (min_le_left _ _).trans (hn.trans hq)
    have p1 := c0 (min (1 * X.p a n) (1 * X.p a r))
    have p2 := c0 (min (1 * X.p a n) (-1 * X.p a r))
    have p3 := c0 (min (-1 * X.p a n) (1 * X.p a r))
    have p4 := c0 (min (-1 * X.p a n) (-1 * X.p a r))
    obtain ⟨s, hs, -, hs1⟩ := sign_cases (X.p a n)
    obtain ⟨s', hs', -, hs1'⟩ := sign_cases (X.p a r)
    have f := fin (v := min (s * X.p a n) (s' * X.p a r)) (by rw [hs1, hs1'])
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> linarith
  have hv : 0 ≤ volume.real E := measureReal_nonneg
  have hR := X.Rcl_nonneg e m
  have hL : 0 ≤ ∑ a ∈ I, X.l a := Finset.sum_nonneg fun a _ => X.l_nonneg a
  have hs1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / 25 * c)
  have hs2 : 2 / 25 * c * ∑ a ∈ I, X.l a ≤ 4 * X.Rcl e m + 8 / 25 * (c * c) * volume.real E := by
    linarith
  have hs3 : c * c ≤ 11 / 10 * N ^ 2 := by
    have : c * c ≤ (1 + 1 / 10 ^ 14) * N * ((1 + 1 / 10 ^ 14) * N) :=
      mul_le_mul c2 c2 hc0 (by positivity)
    nlinarith [sq_nonneg N]
  have hs4 := mul_le_mul_of_nonneg_right hs3 hv
  have hs6 : 0 ≤ N ^ 2 * volume.real E := by positivity
  have hs5 := mul_le_mul_of_nonneg_right (show 9 / 10 * N ≤ c by linarith) hL
  linarith

/-- **The sum of the smallest coordinates.** -/
theorem sum_l_le : N * ∑ m, ∑ a ∈ X.ccl e m, X.l a ≤
    60 * X.R e + 18 * (N ^ 2 * volume.real (X.exc (1 / 1000 * N))) := by
  rw [Finset.mul_sum, ← sum_Rcl, Finset.mul_sum]
  have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => T.sum_l_ccl m
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp
  ring

end Tight

end Conf

end FejesToth.Discrete
