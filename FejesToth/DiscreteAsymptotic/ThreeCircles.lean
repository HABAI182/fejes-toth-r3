module

public import FejesToth.DiscreteAsymptotic.Cells
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Theorem A: three coordinate great circles

If every vector of a finite family lies on one of the three coordinate great circles, then its angle
sum over ordered pairs is at most `π ⌊M ^ 2 / 3⌋`. No divisibility hypothesis is needed.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace FejesToth.Discrete

/-! ### Integrality -/

/-- The number of ordered pairs in a common cell of a partition into three cells. -/
lemma three_cells (M : ℕ) (c : Fin M → Fin 3) :
    (M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ) ≤ ∑ x, ∑ y, if c x = c y then (1 : ℝ) else 0 := by
  let n : Fin 3 → ℕ := fun a => (univ.filter fun x => c x = a).card
  have h1 : ∑ x, ∑ y, (if c x = c y then (1 : ℝ) else 0) = ∑ a, (n a : ℝ) ^ 2 := by
    have e (x : Fin M) : ∑ y, (if c x = c y then (1 : ℝ) else 0) = n (c x) := by
      simp [n, Finset.sum_boole, eq_comm]
    simp_rw [e]
    rw [← Finset.sum_fiberwise univ c]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]]
    simp [n, sq]
  have h2 : n 0 + n 1 + n 2 = M := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)
    simpa [Fin.sum_univ_three, n] using this.symm
  have h3 : n 0 * n 1 + n 0 * n 2 + n 1 * n 2 ≤ M ^ 2 / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), ← h2]
    zify
    nlinarith [sq_nonneg ((n 0 : ℤ) - n 1), sq_nonneg ((n 0 : ℤ) - n 2),
      sq_nonneg ((n 1 : ℤ) - n 2)]
  have h3' : (n 0 * n 1 + n 0 * n 2 + n 1 * n 2 : ℝ) ≤ ((M ^ 2 / 3 : ℕ) : ℝ) := by exact_mod_cast h3
  have h2' : (n 0 + n 1 + n 2 : ℝ) = M := by exact_mod_cast h2
  rw [h1, Fin.sum_univ_three, ← h2']
  linarith

/-- Averaged form of `three_cells`. -/
lemma sum_psame_ge {M : ℕ} (c : Fin M → (Fin 3 → ℝ) → Fin 3) (hc : ∀ x, Measurable (c x)) :
    (M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ) ≤ ∑ x, ∑ y, psame (c x) (c y) := by
  have hm (x y : Fin M) : MeasurableSet {τ | c x τ = c y τ} :=
    measurableSet_eq_fun (hc x) (hc y)
  have hi (x y : Fin M) :
      Integrable (fun τ => if c x τ = c y τ then (1 : ℝ) else 0) cubeLaw := by
    refine Integrable.of_bound ((Measurable.ite (hm x y) measurable_const
      measurable_const).aestronglyMeasurable) 1 (.of_forall fun τ => ?_)
    split_ifs <;> simp
  have e (x y : Fin M) :
      psame (c x) (c y) = ∫ τ, (if c x τ = c y τ then (1 : ℝ) else 0) ∂cubeLaw := by
    rw [psame, ← integral_indicator_one (hm x y)]
    exact integral_congr_ae (.of_forall fun τ => by simp [indicator_apply])
  simp_rw [e]
  have h1 : ∑ x, ∑ y, ∫ τ, (if c x τ = c y τ then (1 : ℝ) else 0) ∂cubeLaw =
      ∫ τ, ∑ x, ∑ y, (if c x τ = c y τ then (1 : ℝ) else 0) ∂cubeLaw := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    exact Finset.sum_congr rfl fun x _ => (integral_finsetSum _ fun y _ => hi x y).symm
  rw [h1]
  calc _ = ∫ _ : Fin 3 → ℝ, ((M : ℝ) ^ 2 - 2 * ((M ^ 2 / 3 : ℕ) : ℝ)) ∂cubeLaw := by simp
    _ ≤ _ := integral_mono (integrable_const _)
      (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y)
      fun τ => three_cells M fun x => c x τ

/-! ### Pairs on the circles -/

lemma sn_one_sub_ang {i j k : Fin 3} {x : Fin 3 → ℝ} (hx : Rep i j k x) (h0 : x j = 0) :
    sn (1 - |ang (x k)|) = x i := by
  have h1 : |x k| ≤ 1 := hx.dom.trans hx.le_one
  have h2 := sn_sq_add |ang (x k)|
  rw [abs_ang, sn_ang (by rwa [abs_abs]), sq_abs] at h2
  rw [abs_ang]
  have h3 := hx.norm
  rw [h0] at h3
  have h4 : 0 ≤ sn (1 - ang |x k|) :=
    sn_nonneg (by linarith [ang_le_one |x k|]) (by linarith [ang_nonneg (abs_nonneg (x k))])
  exact (sq_eq_sq₀ h4 hx.pos).1 (by linarith)

lemma sn_abs_ang {t : ℝ} (h : |t| ≤ 1) : sn |ang t| = |t| := by
  rw [abs_ang, sn_ang (by rwa [abs_abs])]

lemma sn_ang_abs_le {i j k : Fin 3} {x : Fin 3 → ℝ} (hx : Rep i j k x) : |x k| ≤ 1 :=
  hx.dom.trans hx.le_one

/-- Same cluster, same circle. -/
lemma circle_same {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : Rep i j k x) (hy : Rep i j k y)
    (hx0 : x j = 0) (hy0 : y j = 0) (hyx : |ang (y k)| ≤ |ang (x k)|) :
    psame (cell i j k x) (cell i j k y) ≤ ang |dot x y| := by
  have h := same_le hx (isCell hy) hy.halfJ hyx
  rw [hx0, hy0, ang_zero, sub_zero, abs_zero, mul_zero, mul_zero, sub_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  have hd : |ang (x k) - ang (y k)| ≤ 1 := by
    have := abs_sub (ang (x k)) (ang (y k)); linarith [hx.halfK, hy.halfK]
  have e : dot x y = sn (1 - |ang (x k) - ang (y k)|) := by
    rw [dot_eq hx.ij hx.ik hx.jk, hx0, zero_mul, add_zero, ← sn_one_sub_ang hx hx0,
      ← sn_one_sub_ang hy hy0, sn_one_sub, sn_one_sub, sn_one_sub]
    have e1 (t : ℝ) : Real.cos (Real.pi / 2 * |t|) = Real.cos (Real.pi / 2 * t) := by
      rw [← Real.cos_abs (Real.pi / 2 * t), abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    rw [e1, e1, e1, mul_sub, Real.cos_sub]
    have hs (z : Fin 3 → ℝ) (hz : Rep i j k z) : Real.sin (Real.pi / 2 * ang (z k)) = z k :=
      sn_ang (sn_ang_abs_le hz)
    rw [hs x hx, hs y hy]
  rw [e, abs_of_nonneg (sn_nonneg (by linarith) (by linarith [abs_nonneg (ang (x k) - ang (y k))])),
    ang_sn (by rw [abs_of_nonneg] <;> linarith [abs_nonneg (ang (x k) - ang (y k))])]

/-- Same cluster, different circles. -/
lemma circle_same' {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : Rep i j k x) (hy : Rep i k j y)
    (hx0 : x j = 0) (hy0 : y k = 0) :
    psame (cell i j k x) (cell i k j y) ≤ ang |dot x y| := by
  have h := same_le hx (isCell hy).symm hy.halfK (by rw [hy0, ang_zero, abs_zero]; positivity)
  rw [hx0, hy0, ang_zero, sub_zero, abs_zero, zero_sub, abs_neg, zero_mul, add_zero, sub_zero] at h
  have h1 := hx.halfK
  have h2 := hy.halfK
  have h3 := mul_le_ang (p := 1 - |ang (x k)|) (q := 1 - |ang (y j)|) (by linarith)
    (by linarith [abs_nonneg (ang (x k))]) (by linarith) (by linarith [abs_nonneg (ang (y j))])
  rw [sn_one_sub_ang hx hx0, sn_one_sub_ang hy hy0] at h3
  rw [dot_eq hx.ij hx.ik hx.jk, hx0, hy0, zero_mul, mul_zero, add_zero, add_zero,
    abs_of_nonneg (mul_nonneg hx.pos hy.pos)]
  linarith

/-- Different clusters `i`, `j` with the first point on the circle through `k`. -/
lemma circle_cross {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : Rep i j k x) (hx0 : x j = 0)
    (hy : (Rep j k i y ∧ y k = 0) ∨ (Rep j i k y ∧ y i = 0)) {d : (Fin 3 → ℝ) → Fin 3}
    (hd : IsCell j i k y d) :
    psame (cell i j k x) d ≤ ang |dot x y| := by
  have hk0 := abs_nonneg (ang (x k))
  have hk1 := hx.halfK
  rcases hy with ⟨hy, hy0⟩ | ⟨hy, hy0⟩
  · have h := cross_le' hx hd hy.halfK
    rw [hx0, hy0, ang_zero, zero_add, abs_zero, mul_zero, add_zero] at h
    have h3 := mul_le_ang (p := 1 - |ang (x k)|) (q := |ang (y i)|) (by linarith) (by linarith)
      (abs_nonneg _) (by linarith [hy.halfK])
    rw [sn_one_sub_ang hx hx0, sn_abs_ang (sn_ang_abs_le hy)] at h3
    rw [dot_eq hx.ij hx.ik hx.jk, hx0, hy0, zero_mul, mul_zero, add_zero, add_zero, abs_mul,
      abs_of_nonneg hx.pos]
    exact h.trans h3
  · have h := cross_le' hx hd hy.halfJ
    rw [hx0, hy0, ang_zero, zero_add, abs_zero, mul_zero, zero_add] at h
    have h3 := mul_le_ang (p := |ang (x k)|) (q := |ang (y k)|) hk0 (by linarith)
      (abs_nonneg _) (by linarith [hy.halfK])
    rw [sn_abs_ang (sn_ang_abs_le hx), sn_abs_ang (sn_ang_abs_le hy)] at h3
    rw [dot_eq hx.ij hx.ik hx.jk, hx0, hy0, zero_mul, mul_zero, zero_add, zero_add, abs_mul]
    exact h.trans h3

/-- Different clusters `i`, `k`, both points on the circle through `i` and `k`. -/
lemma circle_arc {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : Rep i j k x) (hy : Rep k j i y)
    (hx0 : x j = 0) (hy0 : y j = 0) :
    psame (cell i j k x) (cell k j i y) ≤ ang |dot x y| := by
  have h := cross_le hx.ik hx.ij hx.jk.symm (isCell hx).symm (isCell hy).symm hx.halfK hy.halfK
  rw [hx0, ang_zero, abs_zero, zero_mul, add_zero] at h
  refine h.trans (le_of_eq ?_)
  have e : dot x y = sn (ang (x k) + ang (y i)) := by
    rw [dot_eq hx.ij hx.ik hx.jk, hx0, zero_mul, add_zero, ← sn_one_sub_ang hx hx0,
      ← sn_one_sub_ang hy hy0, sn_one_sub, sn_one_sub]
    have e1 (t : ℝ) : Real.cos (Real.pi / 2 * |t|) = Real.cos (Real.pi / 2 * t) := by
      rw [← Real.cos_abs (Real.pi / 2 * t), abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    rw [e1, e1, sn, mul_add, Real.sin_add]
    have h1 : Real.sin (Real.pi / 2 * ang (x k)) = x k := sn_ang (sn_ang_abs_le hx)
    have h2 : Real.sin (Real.pi / 2 * ang (y i)) = y i := sn_ang (sn_ang_abs_le hy)
    rw [h1, h2]; ring
  have hle : |ang (x k) + ang (y i)| ≤ 1 := by
    have := abs_add_le (ang (x k)) (ang (y i)); linarith [hx.halfK, hy.halfK]
  rw [e, ← abs_ang, ang_sn hle]

/-- A point on a coordinate circle with its cluster and leaning axis. -/
structure CircleRep (i j k : Fin 3) (x : Fin 3 → ℝ) : Prop extends Rep i j k x where
  zero : x j = 0

/-- **Pair inequality on the three circles.** -/
theorem circle_pair {i j k i' j' k' : Fin 3} {x y : Fin 3 → ℝ} (hx : CircleRep i j k x)
    (hy : CircleRep i' j' k' y) :
    psame (cell i j k x) (cell i' j' k' y) ≤ ang |dot x y| := by
  have hc : (i' = i ∧ j' = j ∧ k' = k) ∨ (i' = i ∧ j' = k ∧ k' = j) ∨
      (i' = j ∧ j' = k ∧ k' = i) ∨ (i' = j ∧ j' = i ∧ k' = k) ∨
      (i' = k ∧ j' = j ∧ k' = i) ∨ (i' = k ∧ j' = i ∧ k' = j) := by
    have a := hx.ij; have b := hx.ik; have c := hx.jk
    have a' := hy.ij; have b' := hy.ik; have c' := hy.jk
    rcases cell_cases a b c i' with h | h | h <;> rcases cell_cases a b c j' with h1 | h1 | h1 <;>
      rcases cell_cases a b c k' with h2 | h2 | h2 <;> simp_all
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases le_total |ang (y k')| |ang (x k')| with h | h
    · exact circle_same hx.toRep hy.toRep hx.zero hy.zero h
    · rw [psame_comm, dot_comm]
      exact circle_same hy.toRep hx.toRep hy.zero hx.zero h
  · exact circle_same' hx.toRep hy.toRep hx.zero hy.zero
  · exact circle_cross hx.toRep hx.zero (Or.inl ⟨hy.toRep, hy.zero⟩) (isCell hy.toRep).symm
  · exact circle_cross hx.toRep hx.zero (Or.inr ⟨hy.toRep, hy.zero⟩) (isCell hy.toRep)
  · exact circle_arc hx.toRep hy.toRep hx.zero hy.zero
  · rw [psame_comm, dot_comm]
    exact circle_cross hy.toRep hy.zero (Or.inl ⟨hx.toRep, hx.zero⟩) (isCell hx.toRep).symm

/-! ### Passage to unit vectors -/

/-- Every nonzero sign choice has a representative; `x` or `-x` is near some axis. -/
lemma exists_circleRep {x : Fin 3 → ℝ} (hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1)
    (h0 : ∃ a, x a = 0) :
    ∃ (i j k : Fin 3) (y : Fin 3 → ℝ), CircleRep i j k y ∧ (y = x ∨ y = -x) := by
  obtain ⟨j, hj⟩ := h0
  have key (i k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k)
      (hs : x i ^ 2 + x j ^ 2 + x k ^ 2 = 1) (hle : |x k| ≤ |x i|) :
      ∃ (i j k : Fin 3) (y : Fin 3 → ℝ), CircleRep i j k y ∧ (y = x ∨ y = -x) := by
    rcases le_total 0 (x i) with h | h
    · refine ⟨i, j, k, x, ⟨⟨h1, h2, h3, hs, ?_, ?_⟩, hj⟩, Or.inl rfl⟩
      · rw [hj, abs_zero]; positivity
      · rwa [abs_of_nonneg h] at hle
    · refine ⟨i, j, k, -x, ⟨⟨h1, h2, h3, ?_, ?_, ?_⟩, ?_⟩, Or.inr rfl⟩
      · simpa using hs
      · simp [hj]
      · simpa [abs_of_nonpos h] using hle
      · simp [hj]
  have key2 (i k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k)
      (hs : x i ^ 2 + x j ^ 2 + x k ^ 2 = 1) :
      ∃ (i j k : Fin 3) (y : Fin 3 → ℝ), CircleRep i j k y ∧ (y = x ∨ y = -x) := by
    rcases le_total |x k| |x i| with h | h
    · exact key i k h1 h2 h3 hs h
    · exact key k i h3.symm h2.symm h1.symm (by linarith) h
  fin_cases j
  · exact key2 1 2 (by decide) (by decide) (by decide) (by simpa using by linarith)
  · exact key2 0 2 (by decide) (by decide) (by decide) (by simpa using by linarith)
  · exact key2 0 1 (by decide) (by decide) (by decide) (by simpa using by linarith)

lemma inner_eq_dot (x y : E3) : (inner ℝ x y : ℝ) = dot x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, dot]; ring

lemma norm_sq_coord {x : E3} (h : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq x
  rw [h, Fin.sum_univ_three] at this
  simpa using this.symm

lemma lineAngle_eq_ang (x y : E3) : lineAngle x y = Real.pi / 2 * (1 - ang |dot x y|) := by
  rw [lineAngle, inner_eq_dot, Real.arccos, ang]; field_simp

/-- The angle sum in terms of the cuts, given a pair inequality. -/
lemma sum_lineAngle_le {M : ℕ} (x : Fin M → E3) (c : Fin M → (Fin 3 → ℝ) → Fin 3)
    (hc : ∀ a, Measurable (c a))
    (h : ∑ a, ∑ b, psame (c a) (c b) ≤ ∑ a, ∑ b, ang |dot (x a) (x b)|) :
    ∑ a, ∑ b, lineAngle (x a) (x b) ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  have h1 := sum_psame_ge c hc
  simp_rw [lineAngle_eq_ang, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hp := Real.pi_pos
  have : Real.pi / 2 * ((M : ℝ) * M - ∑ a, ∑ b, ang |dot (x a) (x b)|) ≤
      Real.pi / 2 * (2 * ((M ^ 2 / 3 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Theorem A** (three coordinate great circles), for every number `M` of lines. -/
theorem three_circles {M : ℕ} (x : Fin M → E3) (hx : ∀ a, ‖x a‖ = 1)
    (h0 : ∀ a, ∃ i : Fin 3, x a i = 0) :
    ∑ a, ∑ b, lineAngle (x a) (x b) ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  choose i j k y hy hyx using fun a => exists_circleRep (norm_sq_coord (hx a)) (h0 a)
  refine sum_lineAngle_le x (fun a => cell (i a) (j a) (k a) (y a))
    (fun a => measurable_cell _ _ _ _) ?_
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  refine (circle_pair (hy a) (hy b)).trans_eq ?_
  have e : |dot (y a) (y b)| = |dot (x a) (x b)| := by
    rcases hyx a with h | h <;> rcases hyx b with h' | h' <;> rw [h, h'] <;>
      simp only [dot, Pi.neg_apply, neg_mul, mul_neg, neg_neg]
    all_goals rw [← abs_neg]; congr 1; ring
  rw [e]

/-- The unordered-pair form of an ordered-pair bound. -/
lemma pairs_of_ordered {M : ℕ} (x : Fin M → E3) (hx : ∀ a, ‖x a‖ = 1) {B : ℝ}
    (h : ∑ a, ∑ b, lineAngle (x a) (x b) ≤ 2 * B) :
    ∑ p : Fin M × Fin M with p.1 < p.2, lineAngle (x p.1) (x p.2) ≤ B := by
  have hs (a b : Fin M) : lineAngle (x a) (x b) = lineAngle (x b) (x a) := by
    rw [lineAngle, lineAngle, real_inner_comm]
  have hd (a : Fin M) : lineAngle (x a) (x a) = 0 := by
    rw [lineAngle, real_inner_self_eq_norm_sq, hx a]; simp
  have e : ∑ a, ∑ b, lineAngle (x a) (x b) =
      2 * ∑ p : Fin M × Fin M with p.1 < p.2, lineAngle (x p.1) (x p.2) := by
    rw [← Fintype.sum_prod_type' (f := fun a b => lineAngle (x a) (x b))]
    have h1 : ∑ p : Fin M × Fin M, lineAngle (x p.1) (x p.2) =
        ∑ p : Fin M × Fin M, ((if p.1 < p.2 then lineAngle (x p.1) (x p.2) else 0) +
          (if p.2 < p.1 then lineAngle (x p.2) (x p.1) else 0)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, h.le]
      · simp [h, hd]
      · simp [h, h.le, hs p.1 p.2]
    rw [h1, Finset.sum_add_distrib, Finset.sum_filter, two_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => rfl
  linarith

/-- **Theorem A** for an arbitrary orthonormal frame. -/
theorem three_circles_frame {M : ℕ} (b : OrthonormalBasis (Fin 3) ℝ E3) (x : Fin M → E3)
    (hx : ∀ a, ‖x a‖ = 1) (h0 : ∀ a, ∃ i : Fin 3, (inner ℝ (b i) (x a) : ℝ) = 0) :
    ∑ a, ∑ c, lineAngle (x a) (x c) ≤ Real.pi * ((M ^ 2 / 3 : ℕ) : ℝ) := by
  have h := three_circles (fun a => b.repr (x a)) (fun a => by rw [b.repr.norm_map, hx a])
    fun a => by simpa [b.repr_apply_apply] using h0 a
  simpa [lineAngle, b.repr.inner_map_map] using h

/-- **Theorem A**, unordered pairs. -/
theorem three_circles_pairs {M : ℕ} (x : Fin M → E3) (hx : ∀ a, ‖x a‖ = 1)
    (h0 : ∀ a, ∃ i : Fin 3, x a i = 0) :
    ∑ p : Fin M × Fin M with p.1 < p.2, lineAngle (x p.1) (x p.2) ≤
      Real.pi / 2 * ((M ^ 2 / 3 : ℕ) : ℝ) :=
  pairs_of_ordered x hx (by have := three_circles x hx h0; linarith)

/-- The value of the bound when `3 ∤ M`. -/
lemma floor_of_not_dvd {M : ℕ} (h : ¬3 ∣ M) : ((M ^ 2 / 3 : ℕ) : ℝ) = ((M : ℝ) ^ 2 - 1) / 3 := by
  have h1 : M ^ 2 % 3 = 1 := by
    have : M % 3 = 1 ∨ M % 3 = 2 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have h2 : 3 * (M ^ 2 / 3) + 1 = M ^ 2 := by omega
  have h3 : (3 * ((M ^ 2 / 3 : ℕ) : ℝ) + 1) = (M : ℝ) ^ 2 := by exact_mod_cast h2
  linarith

/-- The value of the bound when `3 ∣ M`. -/
lemma floor_of_dvd {M : ℕ} (h : 3 ∣ M) : ((M ^ 2 / 3 : ℕ) : ℝ) = (M : ℝ) ^ 2 / 3 := by
  obtain ⟨k, rfl⟩ := h
  have : (3 * k) ^ 2 / 3 = 3 * k ^ 2 := by
    rw [show (3 * k) ^ 2 = 3 * (3 * k ^ 2) by ring]; simp
  rw [this]; push_cast; ring

/-- For all `M`, the bound lies within `1 / 3` of `M ^ 2 / 3`. -/
lemma floor_ge (M : ℕ) : ((M : ℝ) ^ 2 - 1) / 3 ≤ ((M ^ 2 / 3 : ℕ) : ℝ) := by
  by_cases h : 3 ∣ M
  · rw [floor_of_dvd h]; linarith
  · rw [floor_of_not_dvd h]

end FejesToth.Discrete
