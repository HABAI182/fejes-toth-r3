module

public import FejesToth.DiscreteAsymptotic.PairLip
public import FejesToth.DiscreteAsymptotic.Levels

/-!
# Unbalanced levels raise the number of pairs in a common cell

`Conf M` is a family of `M` points with a chosen cluster and leaning axis for every point. If the
numbers of points of two clusters beyond a cut differ by at least `ρ M / 3` for a set of levels of
measure `λ`, the expected number of pairs in a common cell exceeds the integral minimum by at least
`ρ² (M / 3)² λ / 100`.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- A family of points near a frame. -/
structure Conf (M : ℕ) where
  /-- the coordinates -/
  x : Fin M → Fin 3 → ℝ
  /-- the cluster -/
  i : Fin M → Fin 3
  /-- the axis of the smallest coordinate -/
  j : Fin M → Fin 3
  /-- the leaning axis -/
  k : Fin M → Fin 3
  rep : ∀ a, Rep (i a) (j a) (k a) (x a)

namespace Conf

variable {M : ℕ} (X : Conf M)

/-- Coordinates in quarter turns. -/
noncomputable def p (a : Fin M) (m : Fin 3) : ℝ := ang (X.x a m)

/-- The smallest coordinate. -/
noncomputable def l (a : Fin M) : ℝ := |X.p a (X.j a)|

/-- The leaning coordinate. -/
noncomputable def q (a : Fin M) : ℝ := |X.p a (X.k a)|

/-- The random cell. -/
noncomputable def cel (a : Fin M) : (Fin 3 → ℝ) → Fin 3 := cell (X.i a) (X.j a) (X.k a) (X.x a)

/-- The clusters. -/
def cl (m : Fin 3) : Finset (Fin M) := Finset.univ.filter fun a => X.i a = m

lemma mem_cl {m : Fin 3} {a : Fin M} : a ∈ X.cl m ↔ X.i a = m := by simp [cl]

lemma l_le_q (a : Fin M) : X.l a ≤ X.q a := by
  unfold l q p; rw [abs_ang, abs_ang]; exact ang_mono (X.rep a).lean

lemma l_nonneg (a : Fin M) : 0 ≤ X.l a := abs_nonneg _

lemma q_nonneg (a : Fin M) : 0 ≤ X.q a := abs_nonneg _

lemma q_le (a : Fin M) : X.q a ≤ 1 / 2 := (X.rep a).halfK

lemma abs_p_le {a : Fin M} {m : Fin 3} (h : m ≠ X.i a) : |X.p a m| ≤ X.q a := by
  rcases cell_cases (X.rep a).ij (X.rep a).ik (X.rep a).jk m with h1 | h1 | h1
  · exact absurd h1 h
  · rw [h1]; exact X.l_le_q a
  · rw [h1]; exact le_rfl

lemma isCell {a : Fin M} {m n r : Fin 3} (hm : X.i a = m) (h1 : m ≠ n) (h2 : m ≠ r)
    (h3 : n ≠ r) : IsCell m n r (X.x a) (X.cel a) := by
  have h := Discrete.isCell (X.rep a)
  have a1 := (X.rep a).ij; have a2 := (X.rep a).ik; have a3 := (X.rep a).jk
  unfold cel
  subst hm
  rcases cell_cases h1 h2 h3 (X.j a) with e | e | e <;>
    rcases cell_cases h1 h2 h3 (X.k a) with e' | e' | e'
  all_goals first | exact absurd e.symm a1 | exact absurd e'.symm a2 |
    exact absurd (e.trans e'.symm) a3 | rw [e, e'] at h ⊢
  · exact h
  · exact h.symm

/-- The number of ordered pairs in a common cell. -/
noncomputable def common (τ : Fin 3 → ℝ) : ℝ :=
  ∑ a, ∑ b, if X.cel a τ = X.cel b τ then (1 : ℝ) else 0

/-- The sum of the probabilities that two points share a cell. -/
noncomputable def total : ℝ := ∑ a, ∑ b, psame (X.cel a) (X.cel b)

lemma integrable_ind (a b : Fin M) :
    Integrable (fun τ => if X.cel a τ = X.cel b τ then (1 : ℝ) else 0) cubeLaw := by
  have hm : MeasurableSet {τ | X.cel a τ = X.cel b τ} :=
    measurableSet_eq_fun (measurable_cell _ _ _ _) (measurable_cell _ _ _ _)
  refine Integrable.of_bound ((Measurable.ite hm measurable_const
    measurable_const).aestronglyMeasurable) 1 (.of_forall fun τ => ?_)
  split_ifs <;> simp

lemma integrable_common : Integrable X.common cubeLaw :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => X.integrable_ind a b

lemma integral_common : ∫ τ, X.common τ ∂cubeLaw = X.total := by
  unfold common total
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => X.integrable_ind a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => X.integrable_ind a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm : MeasurableSet {τ | X.cel a τ = X.cel b τ} :=
    measurableSet_eq_fun (measurable_cell _ _ _ _) (measurable_cell _ _ _ _)
  rw [psame, ← integral_indicator_one hm]
  exact integral_congr_ae (.of_forall fun τ => by simp [indicator_apply])

/-- The number of points in a cell. -/
noncomputable def num (m : Fin 3) (τ : Fin 3 → ℝ) : ℝ :=
  ∑ a, if X.cel a τ = m then (1 : ℝ) else 0

lemma common_eq (τ : Fin 3 → ℝ) : X.common τ = ∑ m, X.num m τ ^ 2 := by
  have e (a b : Fin M) : (if X.cel a τ = X.cel b τ then (1 : ℝ) else 0) =
      ∑ m, (if X.cel a τ = m then (1 : ℝ) else 0) * (if X.cel b τ = m then (1 : ℝ) else 0) := by
    simp [eq_comm]
  unfold common num
  simp_rw [e, sq, Finset.sum_mul_sum]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

lemma sum_num (τ : Fin 3 → ℝ) : ∑ m, X.num m τ = M := by
  unfold num
  rw [Finset.sum_comm]
  simp

/-- The balance of two clusters beyond a level. -/
noncomputable def bal (m n : Fin 3) (σ t : ℝ) : ℝ :=
  cnt (X.cl m) (fun a => σ * X.p a n) t - cnt (X.cl n) (fun a => -σ * X.p a m) t

lemma measurable_bal (m n : Fin 3) (σ : ℝ) : Measurable (X.bal m n σ) :=
  (measurable_cnt _ _).sub (measurable_cnt _ _)

lemma flip_iff {o σ v t : ℝ} (ho : o = 1 ∨ o = -1) (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) :
    Flip (o * v) (o * σ * t) ↔ t < σ * v := by
  unfold Flip
  rcases ho with rfl | rfl <;> rcases hσ with rfl | rfl <;> constructor <;> intro h <;>
    first
    | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)

lemma not_flip {v t : ℝ} (h : |v| < |t|) : ¬Flip v t := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rw [abs_of_pos h1, abs_of_pos (h1.trans h2)] at h; linarith
  · rw [abs_of_neg h2, abs_of_neg (h1.trans h2)] at h; linarith

lemma orient_cases (m n : Fin 3) : orient m n = 1 ∨ orient m n = -1 := by
  unfold orient; split_ifs <;> simp

/-- The difference of two cell counts at an unbalanced level. -/
lemma num_sub_ge {m n r : Fin 3} (h1 : m ≠ n) (h2 : m ≠ r) (h3 : n ≠ r) {σ t e : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) {τ : Fin 3 → ℝ} (hr : τ r = orient m n * σ * t)
    (hm : e < |τ m|) (hn : e < |τ n|) :
    2 * X.bal m n σ t - (X.cl m).card + (X.cl n).card -
      2 * (Finset.univ.filter fun a => e < X.q a).card ≤ X.num n τ - X.num m τ := by
  classical
  have key (a : Fin M) : 2 * ((if X.i a = m then above t (σ * X.p a n) else 0) -
      (if X.i a = n then above t (-σ * X.p a m) else 0)) - (if X.i a = m then 1 else 0) +
      (if X.i a = n then 1 else 0) - 2 * (if e < X.q a then 1 else 0) ≤
      (if X.cel a τ = n then (1 : ℝ) else 0) - (if X.cel a τ = m then (1 : ℝ) else 0) := by
    by_cases hq : e < X.q a
    · have a1 := above_nonneg t (-σ * X.p a m)
      have a2 := above_le_one t (σ * X.p a n)
      have a3 := above_nonneg t (σ * X.p a n)
      have a4 := above_le_one t (-σ * X.p a m)
      rw [ite_eq_left hq]
      by_cases b1 : X.i a = m
      · rw [ite_eq_left b1, ite_eq_right (by rw [b1]; exact h1), ite_eq_left b1,
          ite_eq_right (by rw [b1]; exact h1)]
        split_ifs <;> linarith
      · rw [ite_eq_right b1, ite_eq_right b1]
        split_ifs <;> linarith
    push Not at hq
    have hs {s : Fin 3} (hs : s ≠ X.i a) : |X.p a s| ≤ e := (X.abs_p_le hs).trans hq
    rw [ite_eq_right (not_lt.2 hq)]
    rcases cell_cases h1 h2 h3 (X.i a) with hi | hi | hi
    · have c := X.isCell hi h1 h2 h3
      have nr : X.cel a τ ≠ r := fun h => not_flip (by
        rw [abs_orient_mul]; exact (hs (by rw [hi]; exact h2.symm)).trans_lt hn) (c.toK τ h)
      have ft := flip_iff (v := X.p a n) (orient_cases m n) hσ ht
      rw [← hr] at ft
      rw [ite_eq_left hi, ite_eq_right (by rw [hi]; exact h1), ite_eq_left hi,
        ite_eq_right (by rw [hi]; exact h1)]
      by_cases hf : t < σ * X.p a n
      · have hc : X.cel a τ = n := by
          rcases cell_cases h1 h2 h3 (X.cel a τ) with h | h | h
          · exact absurd (ft.2 hf) (c.stay τ h).1
          · exact h
          · exact absurd h nr
        rw [above, ite_eq_left hf, ite_eq_left hc,
          ite_eq_right (by rw [hc]; exact h1.symm)]; norm_num
      · have hc : X.cel a τ = m := by
          rcases cell_cases h1 h2 h3 (X.cel a τ) with h | h | h
          · exact h
          · exact absurd (ft.1 (c.toJ τ h)) hf
          · exact absurd h nr
        rw [above, ite_eq_right hf, ite_eq_right (by rw [hc]; exact h1), ite_eq_left hc]; norm_num
    · have c := X.isCell hi h1.symm h3 h2
      have nr : X.cel a τ ≠ r := fun h => not_flip (by
        rw [abs_orient_mul]; exact (hs (by rw [hi]; exact h3.symm)).trans_lt hm) (c.toK τ h)
      have ft := flip_iff (v := X.p a m) (σ := -σ) (orient_cases n m)
        (by rcases hσ with h | h <;> rw [h] <;> norm_num) ht
      rw [orient_swap h1, neg_mul_neg, ← hr, ← orient_swap h1] at ft
      rw [ite_eq_right (by rw [hi]; exact h1.symm), ite_eq_left hi,
        ite_eq_right (by rw [hi]; exact h1.symm),
        ite_eq_left hi]
      by_cases hf : t < -σ * X.p a m
      · have hc : X.cel a τ = m := by
          rcases cell_cases h1 h2 h3 (X.cel a τ) with h | h | h
          · exact h
          · exact absurd (ft.2 hf) (c.stay τ h).1
          · exact absurd h nr
        rw [above, ite_eq_left hf, ite_eq_right (by rw [hc]; exact h1), ite_eq_left hc]; norm_num
      · have hc : X.cel a τ = n := by
          rcases cell_cases h1 h2 h3 (X.cel a τ) with h | h | h
          · exact absurd (ft.1 (c.toJ τ h)) hf
          · exact h
          · exact absurd h nr
        rw [above, ite_eq_right hf, ite_eq_left hc,
          ite_eq_right (by rw [hc]; exact h1.symm)]; norm_num
    · have c := X.isCell hi h2.symm h3.symm h1
      have nm : X.cel a τ ≠ m := fun h => not_flip (by
        rw [abs_orient_mul]; exact (hs (by rw [hi]; exact h2)).trans_lt hn) (c.toJ τ h)
      have nn : X.cel a τ ≠ n := fun h => not_flip (by
        rw [abs_orient_mul]; exact (hs (by rw [hi]; exact h3)).trans_lt hm) (c.toK τ h)
      rw [ite_eq_right (by rw [hi]; exact h2.symm), ite_eq_right (by rw [hi]; exact h3.symm),
        ite_eq_right (by rw [hi]; exact h2.symm), ite_eq_right (by rw [hi]; exact h3.symm),
          ite_eq_right nm,
        ite_eq_right nn]; norm_num
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  refine le_trans (le_of_eq ?_) h
  rw [bal, cnt, cnt, cl, cl, Finset.sum_filter, Finset.sum_filter, Finset.sum_boole,
    Finset.sum_boole, Finset.sum_boole]

/-- The unbalanced levels. -/
def exc (θ : ℝ) : Set ℝ :=
  {t | t ∈ Ioo 0 (1 / 2) ∧ ∃ m n σ, m ≠ n ∧ (σ = 1 ∨ σ = -1) ∧ θ ≤ X.bal m n σ t}

/-- The unbalanced levels of one pair of clusters and one sign. -/
def excOne (θ : ℝ) (s : (Fin 3 × Fin 3) × Bool) : Set ℝ :=
  {t | t ∈ Ioo 0 (1 / 2) ∧ s.1.1 ≠ s.1.2 ∧ θ ≤ X.bal s.1.1 s.1.2 (if s.2 then 1 else -1) t}

lemma measurableSet_excOne (θ : ℝ) (s : (Fin 3 × Fin 3) × Bool) :
    MeasurableSet (X.excOne θ s) :=
  measurableSet_Ioo.inter ((MeasurableSet.const _).inter
    (measurableSet_le measurable_const (X.measurable_bal _ _ _)))

lemma exc_eq (θ : ℝ) : X.exc θ = ⋃ s, X.excOne θ s := by
  ext t
  simp only [exc, excOne, mem_ofPred_eq, mem_iUnion, Prod.exists, Bool.exists_bool]
  constructor
  · rintro ⟨h, m, n, σ, h1, rfl | rfl, h2⟩
    · exact ⟨m, n, Or.inr ⟨h, h1, by simpa using h2⟩⟩
    · exact ⟨m, n, Or.inl ⟨h, h1, by simpa using h2⟩⟩
  · rintro ⟨m, n, ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩⟩
    · exact ⟨h, m, n, -1, h1, Or.inr rfl, by simpa using h2⟩
    · exact ⟨h, m, n, 1, h1, Or.inl rfl, by simpa using h2⟩

lemma measurableSet_exc (θ : ℝ) : MeasurableSet (X.exc θ) := by
  rw [exc_eq]; exact MeasurableSet.iUnion fun s => X.measurableSet_excOne θ s

lemma exc_subset (θ : ℝ) : X.exc θ ⊆ Ioo 0 (1 / 2) := fun _ h => h.1

lemma volume_exc_ne_top (θ : ℝ) : volume (X.exc θ) ≠ ⊤ :=
  ((measure_mono (X.exc_subset θ)).trans_lt (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne

lemma cutLaw_signed {c : ℝ} (hc : c = 1 ∨ c = -1) {A : Set ℝ} (hA : A ⊆ Ioo 0 (1 / 2)) :
    volume.real A ≤ cutLaw.real {s | c * s ∈ A} := by
  have h1 : {s | c * s ∈ A} ⊆ Ioo (-(1 / 2)) (1 / 2) := by
    intro s hs
    have := hA hs
    rcases hc with rfl | rfl <;> constructor <;> linarith [this.1, this.2]
  rw [cutLaw, measureReal_def, measureReal_def, Measure.restrict_eq_self _ h1]
  have h2 := Real.volume_preimage_mul_left (a := c) (by rcases hc with rfl | rfl <;> norm_num) A
  have h3 : |c⁻¹| = 1 := by rcases hc with rfl | rfl <;> norm_num
  rw [h3, ENNReal.ofReal_one, one_mul] at h2
  exact (congrArg ENNReal.toReal h2).ge

/-- One pair of clusters. -/
lemma excOne_le {N e δ ρ : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100)
    (hcl : ∀ m, |((X.cl m).card : ℝ) - N| ≤ δ * N)
    (hst : ((Finset.univ.filter fun a => e < X.q a).card : ℝ) ≤ δ * N) (hδ : 4 * δ ≤ ρ)
    (hρ : 3 ≤ ρ * N) (hN0 : 0 ≤ N) (s : (Fin 3 × Fin 3) × Bool) :
    (ρ * N) ^ 2 * volume.real (X.excOne (ρ * N) s) ≤
      5 * (X.total - ((M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ))) := by
  set B := (M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ) with hB
  have hF (τ : Fin 3 → ℝ) : 0 ≤ X.common τ - B := sub_nonneg.2 (three_cells M fun a => X.cel a τ)
  have hI : Integrable (fun τ => X.common τ - B) cubeLaw :=
    X.integrable_common.sub (integrable_const _)
  have hI2 : ∫ τ, (X.common τ - B) ∂cubeLaw = X.total - B := by
    rw [integral_sub X.integrable_common (integrable_const _), X.integral_common]; simp
  have hT : 0 ≤ X.total - B := by rw [← hI2]; exact integral_nonneg hF
  obtain ⟨⟨m, n⟩, b⟩ := s
  by_cases h1 : m = n
  · have : X.excOne (ρ * N) ((m, n), b) = ∅ := by
      ext t; simp [excOne, h1]
    rw [this]; simpa using hT
  obtain ⟨r, h2, h3⟩ : ∃ r, m ≠ r ∧ n ≠ r := (by decide : ∀ m n : Fin 3, ∃ r, m ≠ r ∧ n ≠ r) m n
  set σ : ℝ := if b then 1 else -1 with hσ'
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσ']; split_ifs <;> simp
  have hc : orient m n * σ = 1 ∨ orient m n * σ = -1 := by
    rcases orient_cases m n with h | h <;> rcases hσ with h' | h' <;> rw [h, h'] <;> norm_num
  have hcc : orient m n * σ * (orient m n * σ) = 1 := by
    rcases hc with h | h <;> rw [h] <;> norm_num
  set A := X.excOne (ρ * N) ((m, n), b) with hA
  set S := {s | orient m n * σ * s ∈ A} with hS
  have hAS : volume.real A ≤ cutLaw.real S := cutLaw_signed hc fun t ht => ht.1
  have hsmall : cutLaw.real {t | |t| ≤ e} ≤ 2 * e := by
    refine (cutLaw_real_le (a := -e) (b := e) (by linarith) fun t ht => abs_le.1 ht).trans_eq ?_
    ring
  have hgood : {τ : Fin 3 → ℝ | τ r ∈ S ∧ e < |τ m| ∧ e < |τ n|} ⊆
      {τ | (ρ * N) ^ 2 * (2 / 5) ≤ X.common τ - B} := by
    rintro τ ⟨g1, g2, g3⟩
    have g4 : orient m n * σ * τ r ∈ A := g1
    have h5 := X.num_sub_ge h1 h2 h3 hσ g4.1.1 (τ := τ)
      (by rw [← mul_assoc, hcc, one_mul]) g2 g3
    have h6 : ρ * N ≤ X.bal m n σ (orient m n * σ * τ r) := g4.2.2
    have h7 := abs_le.1 (hcl m)
    have h8 := abs_le.1 (hcl n)
    have h9 : 4 * δ * N ≤ ρ * N := mul_le_mul_of_nonneg_right hδ hN0
    have h10 : ρ * N ≤ X.num n τ - X.num m τ := by linarith
    have h11 := pow_le_pow_left₀ (by linarith) h10 2
    have h12 := X.sum_num τ
    have h13 := floor_ge M
    have h14 : X.num m τ + X.num n τ + X.num r τ = M := by
      rw [← h12, Fin.sum_univ_three]
      exact (sum_sq_perm h1 h2 h3 fun a => X.num a τ).symm
    have h15 : X.common τ = X.num m τ ^ 2 + X.num n τ ^ 2 + X.num r τ ^ 2 := by
      rw [common_eq, Fin.sum_univ_three]
      exact sum_sq_perm h1 h2 h3 fun a => X.num a τ ^ 2
    change _ ≤ X.common τ - B
    have h16 : (3 : ℝ) ^ 2 ≤ (ρ * N) ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
    have h17 : (M : ℝ) ^ 2 = (X.num m τ + X.num n τ + X.num r τ) ^ 2 := by rw [h14]
    rw [h15, hB]
    linarith [sq_nonneg (X.num m τ + X.num n τ - 2 * X.num r τ)]
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall hF) hI ((ρ * N) ^ 2 * (2 / 5))
  rw [hI2] at hmk
  have hp1 := measureReal_mono (μ := cubeLaw) hgood
  have hp2 : cutLaw.real S ≤ cubeLaw.real {τ : Fin 3 → ℝ | τ r ∈ S ∧ e < |τ m| ∧ e < |τ n|} +
      cutLaw.real S * (2 * e) + cutLaw.real S * (2 * e) := by
    rw [← cube_slab r]
    have : {τ : Fin 3 → ℝ | τ r ∈ S} ⊆ ({τ | τ r ∈ S ∧ e < |τ m| ∧ e < |τ n|} ∪
        {τ | τ r ∈ S ∧ τ m ∈ {t | |t| ≤ e}}) ∪ {τ | τ r ∈ S ∧ τ n ∈ {t | |t| ≤ e}} := by
      intro τ hτ
      by_cases a1 : e < |τ m|
      · by_cases a2 : e < |τ n|
        · exact Or.inl (Or.inl ⟨hτ, a1, a2⟩)
        · exact Or.inr ⟨hτ, not_lt.1 a2⟩
      · exact Or.inl (Or.inr ⟨hτ, not_lt.1 a1⟩)
    refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_)) ?_))
    · rw [cube_box h2.symm, cube_slab]
      exact mul_le_mul_of_nonneg_left hsmall measureReal_nonneg
    · rw [cube_box h3.symm, cube_slab]
      exact mul_le_mul_of_nonneg_left hsmall measureReal_nonneg
  have hS0 : 0 ≤ cutLaw.real S := measureReal_nonneg
  have hp3 : cutLaw.real S * (2 * e) ≤ cutLaw.real S * (2 * (1 / 100)) :=
    mul_le_mul_of_nonneg_left (by linarith) hS0
  have hp4 : volume.real A ≤ 25 / 24 * cubeLaw.real {τ | (ρ * N) ^ 2 * (2 / 5) ≤
    X.common τ - B} := by linarith
  have hp5 := mul_le_mul_of_nonneg_left hp4 (sq_nonneg (ρ * N))
  linarith

/-- **Excess.** -/
theorem exc_le {N e δ ρ : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100)
    (hcl : ∀ m, |((X.cl m).card : ℝ) - N| ≤ δ * N)
    (hst : ((Finset.univ.filter fun a => e < X.q a).card : ℝ) ≤ δ * N) (hδ : 4 * δ ≤ ρ)
    (hρ : 3 ≤ ρ * N) (hN0 : 0 ≤ N) :
    (ρ * N) ^ 2 * volume.real (X.exc (ρ * N)) ≤
      90 * (X.total - ((M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ))) := by
  rw [exc_eq]
  have h1 := measureReal_iUnion_fintype_le (μ := volume) (X.excOne (ρ * N))
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ρ * N))
  refine h2.trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun s _ =>
    X.excOne_le he0 he hcl hst hδ hρ hN0 s).trans (le_of_eq ?_)
  simp
  ring

end Conf

end FejesToth.Discrete
