module

public import FejesToth.DiscreteAsymptotic.CrossFinite
public import FejesToth.DiscreteAsymptotic.FrameNear

/-!
# Case II: the limit is a cross

In an optimal frame a large family close to a cross satisfies `Conf.Tight`, so
`Conf.Tight.sum_er_le` gives the discrete bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

/-- Every unit vector has, up to sign, a cluster, a smallest and a leaning coordinate. -/
lemma exists_rep {x : Fin 3 → ℝ} (hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    ∃ (i j k : Fin 3) (y : Fin 3 → ℝ), Rep i j k y ∧ (y = x ∨ y = -x) := by
  have key (i j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (h4 : |x j| ≤ |x k|)
      (h5 : |x k| ≤ |x i|) :
      ∃ (i j k : Fin 3) (y : Fin 3 → ℝ), Rep i j k y ∧ (y = x ∨ y = -x) := by
    have hs : x i ^ 2 + x j ^ 2 + x k ^ 2 = 1 := by
      rw [← sum_sq_perm h1 h2 h3 fun m => x m ^ 2]; exact hn
    rcases le_total 0 (x i) with h | h
    · exact ⟨i, j, k, x, ⟨h1, h2, h3, hs, h4, by rwa [abs_of_nonneg h] at h5⟩, Or.inl rfl⟩
    · refine ⟨i, j, k, -x, ⟨h1, h2, h3, by simpa using hs, by simpa using h4, ?_⟩, Or.inr rfl⟩
      simpa [abs_of_nonpos h] using h5
  rcases le_total |x 0| |x 1| with h1 | h1 <;> rcases le_total |x 1| |x 2| with h2 | h2 <;>
    rcases le_total |x 0| |x 2| with h3 | h3
  · exact key 2 0 1 (by decide) (by decide) (by decide) h1 h2
  · exact key 2 0 1 (by decide) (by decide) (by decide) h1 h2
  · exact key 1 0 2 (by decide) (by decide) (by decide) h3 h2
  · exact key 1 2 0 (by decide) (by decide) (by decide) h3 h1
  · exact key 2 1 0 (by decide) (by decide) (by decide) h1 h3
  · exact key 0 1 2 (by decide) (by decide) (by decide) h2 h3
  · exact key 0 2 1 (by decide) (by decide) (by decide) h2 h1
  · exact key 0 2 1 (by decide) (by decide) (by decide) h2 h1

section

variable {i j k : Fin 3} {z : Fin 3 → ℝ}

lemma Rep.le_i (h : Rep i j k z) (m : Fin 3) : |z m| ≤ z i := by
  rcases cell_cases h.ij h.ik h.jk m with e | e | e <;> rw [e]
  · rw [abs_of_nonneg ((abs_nonneg _).trans h.dom)]
  · exact h.lean.trans h.dom
  · exact h.dom

lemma Rep.two_le (h : Rep i j k z) {m : Fin 3} (hm : m ≠ i) : z i ^ 2 + |z m| ^ 2 ≤ 1 := by
  rw [sq_abs]
  have h1 := h.norm
  rcases cell_cases h.ij h.ik h.jk m with e | e | e
  · exact absurd e hm
  · rw [e]; linarith [sq_nonneg (z k)]
  · rw [e]; linarith [sq_nonneg (z j)]

lemma Rep.core_small (h : Rep i j k z) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hc : 1 - 2 * t ^ 2 ≤ z i) {m : Fin 3} (hm : m ≠ i) : |z m| ≤ 2 * t := by
  have h1 := h.two_le hm
  have h2 : 0 ≤ 1 - 2 * t ^ 2 := by nlinarith
  have h3 := pow_le_pow_left₀ h2 hc 2
  refine le_of_sq_le_sq ?_ (by positivity : (0 : ℝ) ≤ 2 * t)
  nlinarith [sq_nonneg (t ^ 2)]

/-- The first order contribution of a point. -/
lemma kick_point (h : Rep i j k z) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) {m n : Fin 3}
    (hmn : m ≠ n) : kick (z m) (z n) + kick (z n) (-z m) ≤
      (if i = m then 1 - 2 * above 0 (z n) else 0) + (if i = n then 1 - 2 * above 0 (-z m) else 0) +
        4 * t + 3 * (if 1 - 2 * t ^ 2 ≤ z i then 0 else 1) := by
  have k1 := kick_le (z m) (z n)
  have k2 := kick_le (z n) (-z m)
  rw [abs_neg] at k2
  have a1 := above_le_one 0 (z n)
  have a2 := above_le_one 0 (-z m)
  have o1 := h.abs_le_one m
  have o2 := h.abs_le_one n
  by_cases hc : 1 - 2 * t ^ 2 ≤ z i
  · rw [ite_eq_left hc]
    have hpos : 0 < z i := by
      have h1 := h.le_i j; have h2 := h.le_i k
      by_contra! hcon
      have h3 : z i = 0 := le_antisymm hcon ((abs_nonneg _).trans h1)
      have h4 := h.norm
      rw [h3] at h1 h2 h4
      rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2] at h4
      norm_num at h4
    have ht2 : t ^ 2 ≤ t := by nlinarith
    by_cases e1 : i = m
    · subst e1
      have hs := h.core_small ht ht1 hc hmn.symm
      rw [ite_eq_left rfl, ite_eq_right hmn]
      have e2 : kick (z i) (z n) = z n := by rw [kick, ite_eq_left hpos]
      have h5 := le_abs_self (z n)
      rw [e2]
      unfold kick above
      rcases lt_trichotomy (z n) 0 with h6 | h6 | h6
      · rw [ite_eq_right h6.not_gt, ite_eq_left h6, ite_eq_right h6.not_gt]
        linarith [le_abs_self (z i)]
      · rw [h6]; simp only [lt_irrefl, ite_false, abs_neg]; linarith
      · rw [ite_eq_left h6, ite_eq_left h6]; linarith
    by_cases e2 : i = n
    · subst e2
      have hs := h.core_small ht ht1 hc hmn
      rw [ite_eq_right hmn.symm, ite_eq_left rfl]
      have e2 : kick (z i) (-z m) = -z m := by rw [kick, ite_eq_left hpos]
      have h5 := neg_le_abs (z m)
      rw [e2]
      unfold kick above
      rcases lt_trichotomy (z m) 0 with h6 | h6 | h6
      · rw [ite_eq_right h6.not_gt, ite_eq_left h6, ite_eq_left (by linarith)]
        linarith
      · rw [h6]; simp only [lt_irrefl, ite_false, neg_zero]; linarith
      · rw [ite_eq_left h6, ite_eq_right (by linarith)]; linarith [le_abs_self (z i)]
    · rw [ite_eq_right e1, ite_eq_right e2]
      linarith [h.core_small ht ht1 hc (Ne.symm e1), h.core_small ht ht1 hc (Ne.symm e2)]
  · rw [ite_eq_right hc]
    split_ifs with e1 e2 e2
    · exact absurd (e1.symm.trans e2) hmn
    all_goals linarith

end

lemma above_ang {v : ℝ} (hv : |v| ≤ 1) : above 0 (ang v) = above 0 v := by
  obtain ⟨c, hc, h⟩ := ang_pos_mul hv
  rw [h, above, above]
  simp only [mul_pos_iff_of_pos_left hc]

lemma sum_ite_cl {M : ℕ} (X : Conf M) (m : Fin 3) (f : Fin M → ℝ) :
    ∑ a, (if X.i a = m then 1 - 2 * f a else 0) = (X.cl m).card - 2 * ∑ a ∈ X.cl m, f a := by
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Conf.cl]

open Classical in
/-- **A family close to a cross is tight in its optimal frame.** -/
theorem tight_of_frame {M : ℕ} (hM : 3 * 10 ^ 16 ≤ M) {x : Fin M → Sphere2}
    {c : OrthonormalBasis (Fin 3) ℝ E3} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 10 ^ 70)
    (hc : ∀ d : Fin 3 → E3, Orthonormal ℝ d → spread x c ≤ spread x d)
    (h1 : ∀ a, ∃ i, |(inner ℝ (c i) (x a : E3) : ℝ)| ≤ 2 * t)
    (h2 : ∀ i, (1 / 3 - t) * M ≤ ((Finset.univ.filter fun a =>
      1 - 2 * t ^ 2 ≤ |(inner ℝ (c i) (x a : E3) : ℝ)|).card : ℝ))
    (X : Conf M) (hX : ∀ a, (X.x a = fun m => inner ℝ (c m) (x a : E3)) ∨
      X.x a = -fun m => inner ℝ (c m) (x a : E3)) :
    X.Tight ((M : ℝ) / 3) (1 / 10 ^ 60) (1 / 10 ^ 15) := by
  have hMR : (3 * 10 ^ 16 : ℝ) ≤ M := by exact_mod_cast hM
  have hR : (0 : ℝ) < M := by linarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hth : t ≤ 1 / 2 := by linarith
  have habs (a m) : |X.x a m| = |(inner ℝ (c m) (x a : E3) : ℝ)| := by
    rcases hX a with h | h <;> rw [h]
    exact abs_neg _
  let core : Fin M → Prop := fun a => 1 - 2 * t ^ 2 ≤ X.x a (X.i a)
  -- shares
  have g1 (m) : (1 / 3 - t) * M ≤ (((X.cl m).filter core).card : ℝ) := by
    refine (h2 m).trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_))
    have h3 := (Finset.mem_filter.1 ha).2
    rw [← habs] at h3
    have h4 := (X.rep a).le_i m
    refine Finset.mem_filter.2 ⟨X.mem_cl.2 ?_, h3.trans h4⟩
    by_contra h5
    have h6 := (X.rep a).two_le (Ne.symm h5)
    nlinarith
  have g2 (m) : ((X.cl m).card : ℝ) = ((X.cl m).filter core).card +
      ((X.cl m).filter fun a => ¬core a).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := X.cl m) core).symm
  have g3 (S : Finset (Fin M)) : ∑ m, ((S.filter fun a => X.i a = m).card : ℝ) = S.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := X.i) (s := S) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
  have g4 : ∑ m, ((X.cl m).card : ℝ) = M := by
    have := g3 Finset.univ
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have g5 : ((Finset.univ.filter fun a => ¬core a).card : ℝ) ≤ 3 * t * M := by
    have e1 := g3 (Finset.univ.filter fun a => ¬core a)
    have e2 (m) : ((Finset.univ.filter fun a => ¬core a).filter fun a => X.i a = m) =
        (X.cl m).filter fun a => ¬core a := by
      rw [Conf.cl, Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr fun _ _ => and_comm
    simp_rw [e2] at e1
    have e3 := g4
    simp_rw [g2] at e3
    rw [Finset.sum_add_distrib, e1] at e3
    have e4 := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 3))) => g1 m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e4
    push_cast at e4
    linarith
  have g6 (m) : (1 / 3 - t) * M ≤ ((X.cl m).card : ℝ) :=
    (g1 m).trans (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _)))
  have g7 (m) : ((X.cl m).card : ℝ) ≤ (1 / 3 + 2 * t) * M := by
    obtain ⟨n, r, h3, h4, h5⟩ : ∃ n r : Fin 3, m ≠ n ∧ m ≠ r ∧ n ≠ r := by
      revert m; decide
    have e := g4
    rw [sum_perm h3 h4 h5] at e
    linarith [g6 n, g6 r]
  have htM : t * M ≤ 1 / 10 ^ 70 * M := mul_le_mul_of_nonneg_right ht1 hR.le
  -- medians
  have hmed (m n : Fin 3) (hmn : m ≠ n) :
      cnt (X.cl m) (fun a => X.p a n) 0 + cnt (X.cl n) (fun a => -X.p a m) 0 ≤
        (1 + 1 / 10 ^ 15) * (M / 3) := by
    have f1 := first_order hc hmn
    have f2 : ∑ a, (kick (inner ℝ (c m) (x a : E3)) (inner ℝ (c n) (x a : E3)) +
        kick (inner ℝ (c n) (x a : E3)) (-inner ℝ (c m) (x a : E3))) =
        ∑ a, (kick (X.x a m) (X.x a n) + kick (X.x a n) (-X.x a m)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases hX a with h | h <;> rw [h]
      simp only [Pi.neg_apply]
      rw [kick_neg, kick_neg]
    rw [f2] at f1
    have f3 := f1.trans (Finset.sum_le_sum fun a _ => kick_point (X.rep a) ht.le hth hmn)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum (f := fun a => if 1 - 2 * t ^ 2 ≤ X.x a (X.i a) then (0 : ℝ) else 1),
      sum_ite_cl X m fun a => above 0 (X.x a n), sum_ite_cl X n fun a => above 0 (-X.x a m)] at f3
    have f4 : ∑ a, (if 1 - 2 * t ^ 2 ≤ X.x a (X.i a) then (0 : ℝ) else 1) =
        (Finset.univ.filter fun a => ¬core a).card := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : 1 - 2 * t ^ 2 ≤ X.x a (X.i a)
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
      · rw [ite_eq_right h, ite_eq_left h]
    rw [f4] at f3
    have f5 : cnt (X.cl m) (fun a => X.p a n) 0 = ∑ a ∈ X.cl m, above 0 (X.x a n) :=
      Finset.sum_congr rfl fun a _ => above_ang ((X.rep a).abs_le_one n)
    have f6 : cnt (X.cl n) (fun a => -X.p a m) 0 = ∑ a ∈ X.cl n, above 0 (-X.x a m) :=
      Finset.sum_congr rfl fun a _ => by
        change above 0 (-ang _) = _
        rw [← ang_neg]
        exact above_ang ((abs_neg _).trans_le ((X.rep a).abs_le_one m))
    rw [f5, f6]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at f3
    linarith [g7 m, g7 n]
  refine ⟨by ring, by linarith, by positivity, le_rfl, by positivity, le_rfl, fun a => ?_, ?_,
    fun m => ?_, fun m n σ hmn hσ => ?_⟩
  · obtain ⟨m, hm⟩ := h1 a
    rw [← habs] at hm
    have h3 : |X.x a (X.j a)| ≤ |X.x a m| := by
      rcases cell_cases (X.rep a).ij (X.rep a).ik (X.rep a).jk m with e | e | e <;> rw [e]
      · exact ((X.rep a).lean.trans (X.rep a).dom).trans (le_abs_self _)
      · exact (X.rep a).lean
    have h4 : X.l a ≤ |X.x a (X.j a)| := abs_ang_le ((X.rep a).abs_le_one _)
    linarith
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) (g5.trans (by linarith))
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hcore => ?_⟩
    have h3 := (X.rep a).core_small ht.le hth hcore (X.rep a).ik.symm
    have h4 : X.q a ≤ |X.x a (X.k a)| := abs_ang_le ((X.rep a).abs_le_one _)
    linarith [(Finset.mem_filter.1 ha).2]
  · rw [abs_le]; constructor <;> linarith [g6 m, g7 m]
  · rcases hσ with rfl | rfl
    · simpa only [one_mul, neg_mul] using hmed m n hmn
    · rw [add_comm]
      simpa only [one_mul, neg_mul, neg_neg] using hmed n m hmn.symm

open Classical in
/-- **Families close to a cross satisfy the bound.** -/
theorem cross_family {M : ℕ} (hM : 3 * 10 ^ 16 ≤ M) {x : Fin M → Sphere2}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {s : ℝ} (hs : s = (1 / 10 ^ 70) ^ 2 / 70)
    (h1 : ∀ a, ∃ i, |(inner ℝ (b i) (x a : E3) : ℝ)| ≤ s)
    (h2 : ∀ i, (1 / 3 - s) * M ≤ ((Finset.univ.filter fun a =>
      1 - s ^ 2 / 2 ≤ |(inner ℝ (b i) (x a : E3) : ℝ)|).card : ℝ)) :
    angleSum x ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  obtain ⟨c, hc⟩ := exists_min_frame x
  obtain ⟨k1, k2⟩ := frame_near (by omega) hc (by positivity) (by norm_num) hs h1 h2
  have hn (a : Fin M) : ‖c.repr (x a : E3)‖ = 1 := by rw [c.repr.norm_map, norm_coe]
  choose i j k y hy hyx using fun a => exists_rep (norm_sq_coord (hn a))
  let X : Conf M := ⟨y, i, j, k, hy⟩
  have hrep (a) : ((c.repr (x a : E3) : E3) : Fin 3 → ℝ) = fun m => inner ℝ (c m) (x a : E3) :=
    funext fun m => c.repr_apply_apply _ _
  have T := tight_of_frame hM (by positivity) le_rfl hc k1 k2 X fun a => by
    rw [← hrep a]; exact hyx a
  have h3 := T.sum_er_le
  have e1 : ∑ a, ∑ b', X.er a b' = X.total - ∑ a, ∑ b', ang |dot (X.x a) (X.x b')| := by
    unfold Conf.er err Conf.total
    simp_rw [Finset.sum_sub_distrib]
  have e2 (a a' : Fin M) : lineAngle (x a : E3) (x a' : E3) =
      Real.pi / 2 * (1 - ang |dot (X.x a) (X.x a')|) := by
    have e3 : lineAngle (x a : E3) (x a' : E3) =
        lineAngle (c.repr (x a : E3)) (c.repr (x a' : E3)) := by
      rw [lineAngle, lineAngle, c.repr.inner_map_map]
    rw [e3, lineAngle_eq_ang]
    have e4 : |dot (y a) (y a')| = |dot (c.repr (x a : E3)) (c.repr (x a' : E3))| := by
      rcases hyx a with h | h <;> rcases hyx a' with h' | h' <;> rw [h, h'] <;>
        simp only [dot, Pi.neg_apply, neg_mul, mul_neg, neg_neg]
      all_goals rw [← abs_neg]; congr 1; ring
    change _ = Real.pi / 2 * (1 - ang |dot (y a) (y a')|)
    rw [e4]
  unfold angleSum
  simp_rw [e2, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h5 : Real.pi / 2 * ((M : ℝ) * M - ∑ a, ∑ b', ang |dot (X.x a) (X.x b')|) ≤
      Real.pi / 2 * (2 * ((M ^ 2 / 3 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Case II.** -/
theorem cross_limit {l : Filter ℕ} {M : ℕ → ℕ} {hM : ∀ n, 0 < M n}
    {x : ∀ n, Fin (M n) → Sphere2} {μ : ProbabilityMeasure Sphere2}
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hl : l ≤ atTop) (hn : ∀ n, n ≤ M n)
    (hb : ∀ i, (μ : Measure Sphere2).real (poles (b i)) = 1 / 3)
    (hlim : Tendsto (fun n => emp (hM n) (x n)) l (𝓝 μ))
    (hnear : ∀ δ > 0, ∀ᶠ n in l, ∀ a, ∃ i, |(inner ℝ (b i) (x n a : E3) : ℝ)| < δ) :
    ∀ᶠ n in l, ¬Violates (x n) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 / 10 ^ 70) ^ 2 / 70 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hF (i : Fin 3) : IsClosed {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2} :=
    isClosed_le (continuous_const.inner continuous_subtype_val).abs continuous_const
  have hm (i : Fin 3) : (μ : Measure Sphere2).real
      {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2} < 2 / 3 + s := by
    have h1 : {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2} ⊆
        (poles (b i))ᶜ := by
      intro v (hv : _ ≤ _) hp
      have h2 : |(inner ℝ (b i) (v : E3) : ℝ)| = 1 := by
        rcases hp with h | h <;> rw [h]
        · rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
        · rw [inner_neg_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
      rw [h2] at hv
      linarith [sq_pos_of_pos hs0]
    have h3 := measureReal_mono (μ := (μ : Measure Sphere2)) h1
    rw [probReal_compl_eq_one_sub (measurableSet_poles _), hb i] at h3
    linarith
  filter_upwards [hl (eventually_ge_atTop (3 * 10 ^ 16)), hnear s hs0,
    eventually_all.2 fun i => eventually_card_le hlim (hF i) (hm i)] with n h1 h2 h3
  rw [Violates, not_lt]
  refine cross_family (h1.trans (hn n)) hs (fun a => (h2 a).imp fun i hi => hi.le) fun i => ?_
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (M n))))
    fun a => x n a ∈ {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2}
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h5 : (((Finset.univ.filter fun a => x n a ∈
      {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2}).card : ℝ)) +
      (Finset.univ.filter fun a => ¬x n a ∈
        {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2}).card = M n := by
    exact_mod_cast h4
  have h6 : ((Finset.univ.filter fun a => ¬x n a ∈
      {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2}).card : ℝ) ≤
      ((Finset.univ.filter fun a =>
        1 - s ^ 2 / 2 ≤ |(inner ℝ (b i) (x n a : E3) : ℝ)|).card : ℝ) := by
    refine Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)
    have h7 : ¬|(inner ℝ (b i) (x n a : E3) : ℝ)| ≤ 1 - s ^ 2 / 2 := (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h7).le⟩
  have h7 : (((Finset.univ.filter fun a => x n a ∈
      {v : Sphere2 | |(inner ℝ (b i) (v : E3) : ℝ)| ≤ 1 - s ^ 2 / 2}).card : ℝ)) ≤
      (2 / 3 + s) * M n := h3 i
  linarith

end FejesToth.Discrete
