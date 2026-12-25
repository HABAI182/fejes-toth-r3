module

public import FejesToth.DiscreteAsymptotic.EmpCount
public import FejesToth.DiscreteAsymptotic.CountWildSum

/-!
# Optimal frames

For a finite family there is an orthonormal frame minimizing the sum of all absolute coordinates.
Rotating the optimal frame about one of its axes gives a first order condition, which says that `0`
is almost a median of each pair of clusters.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FejesToth.Discrete

variable {M : ℕ}

/-- The sum of all absolute coordinates in a frame. -/
noncomputable def spread (x : Fin M → Sphere2) (c : Fin 3 → E3) : ℝ :=
  ∑ a, ∑ m, |(inner ℝ (c m) (x a : E3) : ℝ)|

lemma exists_min_frame (x : Fin M → Sphere2) : ∃ b : OrthonormalBasis (Fin 3) ℝ E3,
    ∀ c : Fin 3 → E3, Orthonormal ℝ c → spread x b ≤ spread x c := by
  let K : Set (Fin 3 → E3) := {c | Orthonormal ℝ c}
  have hK : IsClosed K := by
    have e : K = ⋂ i, ⋂ j,
        {c : Fin 3 → E3 | (inner ℝ (c i) (c j) : ℝ) = if i = j then 1 else 0} := by
      ext c; simp only [K, mem_ofPred_eq, orthonormal_iff_ite, mem_iInter]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hK
      ((Metric.isBounded_closedBall (x := (0 : Fin 3 → E3)) (r := 1)).subset fun c hc => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hc.1 i).le
  have hc : Continuous fun c : Fin 3 → E3 => spread x c :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun m _ =>
      ((continuous_apply m).inner continuous_const).abs
  obtain ⟨c, hc1, hc2⟩ := hKc.exists_isMinOn
    ⟨_, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal⟩ hc.continuousOn
  have hon : Orthonormal ℝ c := hc1
  let B := basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hB : ⇑B = c := coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hb : ⇑(B.toOrthonormalBasis (by rw [hB]; exact hon)) = c := by simp [hB]
  exact ⟨B.toOrthonormalBasis (by rw [hB]; exact hon), fun d hd => by rw [hb]; exact hc2 hd⟩

/-- The one-sided derivative of `|cos θ u + sin θ v|` at `0`. -/
noncomputable def kick (u v : ℝ) : ℝ := if 0 < u then v else if u < 0 then -v else |v|

lemma kick_neg (u v : ℝ) : kick (-u) (-v) = kick u v := by
  unfold kick
  rcases lt_trichotomy u 0 with h | rfl | h
  · simp [h, h.le]
  · simp
  · simp [h, h.le]

lemma kick_le (u v : ℝ) : kick u v ≤ |v| := by
  unfold kick
  split_ifs
  · exact le_abs_self v
  · exact neg_le_abs v
  · exact le_rfl

lemma abs_rot_le {u v C S : ℝ} (hC1 : C ≤ 1) (hS : 0 ≤ S)
    (h : u ≠ 0 → S * |v| ≤ C * |u|) : |C * u + S * v| ≤ |u| + S * kick u v := by
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self v) hS
  have h2 := mul_le_mul_of_nonneg_left (neg_abs_le v) hS
  have h3 := mul_le_mul_of_nonneg_right hC1 (abs_nonneg u)
  unfold kick
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · have h4 := h h0.ne
    rw [ite_eq_right h0.not_gt, ite_eq_left h0]
    rw [abs_of_neg h0] at *
    rw [abs_of_nonpos (by linarith)]; linarith
  · simp [abs_mul, abs_of_nonneg hS]
  · have h4 := h h0.ne'
    rw [ite_eq_left h0]
    rw [abs_of_pos h0] at *
    rw [abs_of_nonneg (by linarith)]; linarith

/-- A frame rotated in the plane of the axes `m` and `n`. -/
noncomputable def rot (b : Fin 3 → E3) (m n : Fin 3) (C S : ℝ) : Fin 3 → E3 := fun s =>
  if s = m then C • b m + S • b n else if s = n then C • b n - S • b m else b s

lemma rot_orthonormal {b : Fin 3 → E3} (hb : Orthonormal ℝ b) {m n : Fin 3} (hmn : m ≠ n)
    {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) : Orthonormal ℝ (rot b m n C S) := by
  have hi := orthonormal_iff_ite.1 hb
  have hnm := hmn.symm
  rw [orthonormal_iff_ite]
  intro i j
  unfold rot
  by_cases h1 : i = m <;> by_cases h2 : i = n <;> by_cases h3 : j = m <;> by_cases h4 : j = n
  all_goals try first
    | exact absurd (h1.symm.trans h2) hmn
    | exact absurd (h3.symm.trans h4) hmn
  all_goals
    simp only [h1, h2, h3, h4, hmn, hnm, ite_true, ite_false, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hi,
      eq_comm (a := m) (b := j), eq_comm (a := n) (b := j)]
  all_goals first | linear_combination h | ring

/-- **First order condition** for an optimal frame. -/
theorem first_order {x : Fin M → Sphere2} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : ∀ c : Fin 3 → E3, Orthonormal ℝ c → spread x b ≤ spread x c) {m n : Fin 3}
    (hmn : m ≠ n) :
    0 ≤ ∑ a, (kick (inner ℝ (b m) (x a : E3)) (inner ℝ (b n) (x a : E3)) +
      kick (inner ℝ (b n) (x a : E3)) (-inner ℝ (b m) (x a : E3))) := by
  set y : Fin M → Fin 3 → ℝ := fun a s => inner ℝ (b s) (x a : E3) with hy
  have hy1 (a s) : |y a s| ≤ 1 := inner_abs_le_one (b.norm_eq_one s) (norm_coe _)
  have ev : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a s, y a s ≠ 0 → Real.sin θ < Real.cos θ * |y a s| := by
    rw [eventually_all]; intro a
    rw [eventually_all]; intro s
    by_cases h0 : y a s = 0
    · exact .of_forall fun θ h => absurd h0 h
    · have h1 : Continuous fun θ : ℝ => Real.cos θ * |y a s| - Real.sin θ := by fun_prop
      have h2 := (h1.tendsto 0).eventually_const_lt (u := 0) (by simpa using h0)
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with θ h3 _
      linarith
  obtain ⟨θ, h1, h2, h3⟩ := (ev.and (Ioo_mem_nhdsGT (zero_lt_one))).exists
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith [Real.pi_gt_three])
  have hC : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])
  have hC1 := Real.cos_le_one θ
  obtain ⟨r, hmr, hnr⟩ : ∃ r : Fin 3, m ≠ r ∧ n ≠ r := by
    revert hmn; revert m n; decide
  have h4 := hb _ (rot_orthonormal b.orthonormal hmn (Real.cos_sq_add_sin_sq θ))
  have key (a : Fin M) : ∑ s, |(inner ℝ (rot b m n (Real.cos θ) (Real.sin θ) s) (x a : E3) : ℝ)| ≤
      ∑ s, |y a s| + Real.sin θ * (kick (y a m) (y a n) + kick (y a n) (-y a m)) := by
    rw [sum_perm hmn hmr hnr, sum_perm hmn hmr hnr]
    have e1 : (inner ℝ (rot b m n (Real.cos θ) (Real.sin θ) m) (x a : E3) : ℝ) =
        Real.cos θ * y a m + Real.sin θ * y a n := by
      rw [rot, ite_eq_left rfl, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have e2 : (inner ℝ (rot b m n (Real.cos θ) (Real.sin θ) n) (x a : E3) : ℝ) =
        Real.cos θ * y a n + Real.sin θ * -y a m := by
      rw [rot, ite_eq_right hmn.symm, ite_eq_left rfl, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left]
      ring
    have e3 : rot b m n (Real.cos θ) (Real.sin θ) r = b r := by
      rw [rot, ite_eq_right hmr.symm, ite_eq_right hnr.symm]
    rw [e1, e2, e3]
    have k1 := abs_rot_le (u := y a m) (v := y a n) hC1 hS.le fun h0 =>
      (mul_le_of_le_one_right hS.le (hy1 a n)).trans (h1 a m h0).le
    have k2 := abs_rot_le (u := y a n) (v := -y a m) hC1 hS.le fun h0 =>
      (mul_le_of_le_one_right hS.le ((abs_neg _).trans_le (hy1 a m))).trans (h1 a n h0).le
    have e4 : |(inner ℝ (b r) (x a : E3) : ℝ)| = |y a r| := rfl
    rw [e4]
    linarith
  have h5 := h4.trans (Finset.sum_le_sum fun a _ => key a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h5
  have h6 : spread x b = ∑ a, ∑ s, |y a s| := rfl
  rw [h6] at h5
  exact nonneg_of_mul_nonneg_right (by linarith) hS

end FejesToth.Discrete
