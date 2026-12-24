module

public import FejesToth.DiscreteAsymptotic.Cuts

/-!
# Cells and the probability that two points share a cell

`Rep i j k x`: the unit vector `x` is closest to axis `i`, leans towards axis `k`, and has smallest
coordinate `x j`. The random cell of `x` is `cell i j k x τ`. The bounds `same_le`, `cross_le` and
`cross_le'` control the probability that two points share a cell.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

/-- Cyclic orientation of a pair of axes. -/
def orient (i j : Fin 3) : ℝ := if j = i + 1 then 1 else -1

lemma orient_swap {i j : Fin 3} (h : i ≠ j) : orient j i = -orient i j := by
  fin_cases i <;> fin_cases j <;> simp_all [orient]

lemma abs_orient (i j : Fin 3) : |orient i j| = 1 := by
  unfold orient; split_ifs <;> simp

lemma abs_orient_mul (i j : Fin 3) (t : ℝ) : |orient i j * t| = |t| := by
  rw [abs_mul, abs_orient, one_mul]

/-- `x` is a unit vector near axis `i`, leaning towards axis `k`. -/
structure Rep (i j k : Fin 3) (x : Fin 3 → ℝ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  norm : x i ^ 2 + x j ^ 2 + x k ^ 2 = 1
  lean : |x j| ≤ |x k|
  dom : |x k| ≤ x i

lemma abs_ang_le_half {t : ℝ} (h : 2 * t ^ 2 ≤ 1) : |ang t| ≤ 1 / 2 := by
  have hs : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : |t| ≤ √2 / 2 := abs_le_of_sq_le_sq (by linarith) (by positivity)
  have h2 : ang (√2 / 2) = 1 / 2 := by
    have : √2 / 2 = sn (1 / 2) := by
      rw [sn, show Real.pi / 2 * (1 / 2) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    rw [this, ang_sn (by rw [abs_of_nonneg] <;> norm_num)]
  rw [abs_ang, ← h2]
  exact ang_mono h1

namespace Rep

variable {i j k : Fin 3} {x : Fin 3 → ℝ}

lemma pos (h : Rep i j k x) : 0 ≤ x i := (abs_nonneg _).trans h.dom

lemma halfK (h : Rep i j k x) : |ang (x k)| ≤ 1 / 2 := by
  apply abs_ang_le_half
  have h1 : x k ^ 2 ≤ x i ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h.dom).1]) (abs_le.1 h.dom).2
  linarith [h.norm, sq_nonneg (x j)]

lemma halfJ (h : Rep i j k x) : |ang (x j)| ≤ 1 / 2 := by
  refine le_trans ?_ h.halfK
  rw [abs_ang, abs_ang]; exact ang_mono h.lean

lemma le_one (h : Rep i j k x) : x i ≤ 1 := by
  by_contra! h1
  have : 1 < x i ^ 2 := by nlinarith
  linarith [h.norm, sq_nonneg (x j), sq_nonneg (x k)]

end Rep

open Classical in
/-- The random cell of a point. -/
noncomputable def cell (i j k : Fin 3) (x τ : Fin 3 → ℝ) : Fin 3 :=
  if Flip (orient i k * ang (x k)) (τ j) then k
  else if Flip (orient i j * ang (x j)) (τ k) then j else i

lemma measurable_cell (i j k : Fin 3) (x : Fin 3 → ℝ) : Measurable (cell i j k x) := by
  classical
  unfold cell
  have h (a : Fin 3) (v : ℝ) : MeasurableSet {τ : Fin 3 → ℝ | Flip v (τ a)} :=
    measurable_pi_apply (X := fun _ : Fin 3 => ℝ) a (measurableSet_flip v)
  exact Measurable.ite (h j _) measurable_const
    (Measurable.ite (h k _) measurable_const measurable_const)

/-- Properties of a cell function that do not depend on the leaning direction. -/
structure IsCell (i j k : Fin 3) (x : Fin 3 → ℝ) (c : (Fin 3 → ℝ) → Fin 3) : Prop where
  toJ : ∀ τ, c τ = j → Flip (orient i j * ang (x j)) (τ k)
  toK : ∀ τ, c τ = k → Flip (orient i k * ang (x k)) (τ j)
  stay : ∀ τ, c τ = i →
    ¬Flip (orient i j * ang (x j)) (τ k) ∧ ¬Flip (orient i k * ang (x k)) (τ j)

lemma IsCell.symm {i j k : Fin 3} {x : Fin 3 → ℝ} {c : (Fin 3 → ℝ) → Fin 3}
    (h : IsCell i j k x c) : IsCell i k j x c :=
  ⟨h.toK, h.toJ, fun τ e => (h.stay τ e).symm⟩

lemma isCell {i j k : Fin 3} {x : Fin 3 → ℝ} (h : Rep i j k x) :
    IsCell i j k x (cell i j k x) := by
  have h1 := h.ij; have h2 := h.ik; have h3 := h.jk
  refine ⟨fun τ e => ?_, fun τ e => ?_, fun τ e => ?_⟩ <;> unfold cell at e <;>
    split_ifs at e with a b <;> simp_all

lemma cell_cases {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : Fin 3) :
    a = i ∨ a = j ∨ a = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> simp_all

/-- The probability that two points share a cell. -/
noncomputable def psame (c d : (Fin 3 → ℝ) → Fin 3) : ℝ := cubeLaw.real {τ | c τ = d τ}

lemma psame_comm (c d : (Fin 3 → ℝ) → Fin 3) : psame c d = psame d c := by
  unfold psame; congr 1; ext τ; exact eq_comm

lemma flip_zero (t : ℝ) : ¬Flip 0 t := by unfold Flip; rintro (h | h) <;> linarith [h.1, h.2]

lemma flip_prob {v : ℝ} (hv : |v| ≤ 1 / 2) : cutLaw.real {t | Flip v t} = |v| := by
  have h := sep_prob hv (w := 0) (by norm_num)
  rw [sub_zero] at h
  rw [← h]; congr 1; ext t; simp [Sep, flip_zero]

lemma noflip_prob {v : ℝ} (hv : |v| ≤ 1 / 2) : cutLaw.real {t | ¬Flip v t} = 1 - |v| := by
  rw [← flip_prob hv]
  exact probReal_compl_eq_one_sub (measurableSet_flip v)

/-- Points of different clusters, general bound. -/
lemma cross_le {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y : Fin 3 → ℝ}
    {c d : (Fin 3 → ℝ) → Fin 3} (hc : IsCell i j k x c) (hd : IsCell j i k y d)
    (h1 : |ang (x j)| ≤ 1 / 2) (h2 : |ang (y i)| ≤ 1 / 2) :
    psame c d ≤ |ang (x j) + ang (y i)| + |ang (x k)| * |ang (y k)| := by
  have hsub : {τ | c τ = d τ} ⊆
      {τ | τ k ∈ {t | Sep (orient i j * ang (x j)) (orient j i * ang (y i)) t}} ∪
      {τ | τ j ∈ {t | Flip (orient i k * ang (x k)) t} ∧
        τ i ∈ {t | Flip (orient j k * ang (y k)) t}} := by
    intro τ hτ
    have hτ' : c τ = d τ := hτ
    rcases cell_cases hij hik hjk (c τ) with h | h | h
    · exact Or.inl (Or.inr ⟨hd.toJ τ (hτ' ▸ h), (hc.stay τ h).1⟩)
    · exact Or.inl (Or.inl ⟨hc.toJ τ h, (hd.stay τ (hτ' ▸ h)).1⟩)
    · exact Or.inr ⟨hc.toK τ h, hd.toK τ (hτ' ▸ h)⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [cube_slab, sep_prob (by rwa [abs_orient_mul]) (by rwa [abs_orient_mul]), orient_swap hij,
      show orient i j * ang (x j) - -orient i j * ang (y i) =
        orient i j * (ang (x j) + ang (y i)) by ring, abs_orient_mul]
  · rw [cube_box hij.symm]
    refine mul_le_mul ((flip_prob_le _).trans_eq (abs_orient_mul _ _ _))
      ((flip_prob_le _).trans_eq (abs_orient_mul _ _ _)) measureReal_nonneg (abs_nonneg _)

/-- Points of different clusters, when the first one leans to the third axis. -/
lemma cross_le' {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : Rep i j k x)
    {d : (Fin 3 → ℝ) → Fin 3} (hd : IsCell j i k y d) (h2 : |ang (y i)| ≤ 1 / 2) :
    psame (cell i j k x) d ≤
      (1 - |ang (x k)|) * |ang (x j) + ang (y i)| + |ang (x k)| * |ang (y k)| := by
  have hij := hx.ij; have hik := hx.ik; have hjk := hx.jk
  have hc := isCell hx
  have hK (τ : Fin 3 → ℝ) (h : cell i j k x τ ≠ k) : ¬Flip (orient i k * ang (x k)) (τ j) := by
    intro hf; exact h (by simp [cell, hf])
  have hsub : {τ | cell i j k x τ = d τ} ⊆
      {τ | τ j ∈ {t | ¬Flip (orient i k * ang (x k)) t} ∧
        τ k ∈ {t | Sep (orient i j * ang (x j)) (orient j i * ang (y i)) t}} ∪
      {τ | τ j ∈ {t | Flip (orient i k * ang (x k)) t} ∧
        τ i ∈ {t | Flip (orient j k * ang (y k)) t}} := by
    intro τ hτ
    have hτ' : cell i j k x τ = d τ := hτ
    rcases cell_cases hij hik hjk (cell i j k x τ) with h | h | h
    · exact Or.inl ⟨hK τ (by rw [h]; exact hik), Or.inr ⟨hd.toJ τ (hτ' ▸ h), (hc.stay τ h).1⟩⟩
    · exact Or.inl ⟨hK τ (by rw [h]; exact hjk), Or.inl ⟨hc.toJ τ h, (hd.stay τ (hτ' ▸ h)).1⟩⟩
    · exact Or.inr ⟨hc.toK τ h, hd.toK τ (hτ' ▸ h)⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [cube_box hjk, noflip_prob (by rw [abs_orient_mul]; exact hx.halfK), abs_orient_mul,
      sep_prob (by rw [abs_orient_mul]; exact hx.halfJ) (by rwa [abs_orient_mul]),
      orient_swap hij, show orient i j * ang (x j) - -orient i j * ang (y i) =
        orient i j * (ang (x j) + ang (y i)) by ring, abs_orient_mul]
  · rw [cube_box hij.symm]
    refine mul_le_mul ((flip_prob_le _).trans_eq (abs_orient_mul _ _ _))
      ((flip_prob_le _).trans_eq (abs_orient_mul _ _ _)) measureReal_nonneg (abs_nonneg _)

/-- One cut and two points on the same side or on different sides of `0`. -/
lemma both_neither {v w : ℝ} (hv : |v| ≤ 1 / 2) (hwv : |w| ≤ |v|) :
    ∃ B N : ℝ, cutLaw.real {t | Flip v t ∧ Flip w t} ≤ B ∧
      cutLaw.real {t | ¬Flip v t ∧ ¬Flip w t} ≤ N ∧ B + N = 1 - |v - w| ∧ N ≤ 1 - |v| ∧
      1 - |v| - |w| ≤ N ∧ 0 ≤ B ∧ B ≤ |w| := by
  have hw := hwv.trans hv
  refine ⟨cutLaw.real {t | Flip v t ∧ Flip w t}, cutLaw.real {t | ¬Flip v t ∧ ¬Flip w t}, le_rfl,
    le_rfl, ?_, ?_, ?_, measureReal_nonneg, ?_⟩
  · rw [← agree_prob hv hw, ← measureReal_union]
    · congr 1; ext t; simp only [mem_union, mem_ofPred_eq, Sep]; tauto
    · rw [Set.disjoint_left]; rintro t h1 h2; exact h2.1 h1.1
    · exact (measurableSet_flip v).compl.inter (measurableSet_flip w).compl
  · rw [← noflip_prob hv]; exact measureReal_mono fun t ht => ht.1
  · have h1 : cutLaw.real {t | ¬Flip v t} ≤
        cutLaw.real {t | ¬Flip v t ∧ ¬Flip w t} + cutLaw.real {t | Flip w t} := by
      refine (measureReal_mono fun t ht => ?_).trans (measureReal_union_le _ _)
      by_cases h : Flip w t
      · exact Or.inr h
      · exact Or.inl ⟨ht, h⟩
    rw [noflip_prob hv, flip_prob hw] at h1; linarith
  · rw [← flip_prob hw]; exact measureReal_mono fun t ht => ht.2

/-- Points of the same cluster. The first point leans to axis `k` and dominates there. -/
lemma same_le {i j k : Fin 3} {x y : Fin 3 → ℝ} (hx : Rep i j k x)
    {d : (Fin 3 → ℝ) → Fin 3} (hd : IsCell i j k y d) (hy : |ang (y j)| ≤ 1 / 2)
    (hyx : |ang (y k)| ≤ |ang (x k)|) :
    psame (cell i j k x) d ≤ 1 - |ang (x k) - ang (y k)| -
      (1 - |ang (x k)| - |ang (y k)|) * |ang (x j) - ang (y j)| + |ang (y k)| * |ang (y j)| := by
  have hij := hx.ij; have hik := hx.ik; have hjk := hx.jk
  have hc := isCell hx
  have hK (τ : Fin 3 → ℝ) (h : cell i j k x τ ≠ k) : ¬Flip (orient i k * ang (x k)) (τ j) := by
    intro hf; exact h (by simp [cell, hf])
  obtain ⟨B, N, hB, hN, hBN, hN1, hN2, hB0, -⟩ := both_neither
    (v := orient i k * ang (x k)) (w := orient i k * ang (y k))
    (by rw [abs_orient_mul]; exact hx.halfK) (by rwa [abs_orient_mul, abs_orient_mul])
  rw [← mul_sub, abs_orient_mul] at hBN
  rw [abs_orient_mul] at hN1 hN2
  rw [abs_orient_mul] at hN2
  have hsub : {τ | cell i j k x τ = d τ} ⊆
      ({τ | τ j ∈ {t | Flip (orient i k * ang (x k)) t ∧ Flip (orient i k * ang (y k)) t}} ∪
      {τ | τ j ∈ {t | ¬Flip (orient i k * ang (x k)) t ∧ ¬Flip (orient i k * ang (y k)) t} ∧
        τ k ∈ {t | ¬Sep (orient i j * ang (x j)) (orient i j * ang (y j)) t}}) ∪
      {τ | τ j ∈ {t | Flip (orient i k * ang (y k)) t} ∧
        τ k ∈ {t | Flip (orient i j * ang (y j)) t}} := by
    intro τ hτ
    have hτ' : cell i j k x τ = d τ := hτ
    rcases cell_cases hij hik hjk (cell i j k x τ) with h | h | h
    · have h1 := hc.stay τ h
      have h2 := hd.stay τ (hτ' ▸ h)
      exact Or.inl (Or.inr ⟨⟨h1.2, h2.2⟩, by simp only [mem_ofPred_eq, Sep]; tauto⟩)
    · have h1 := hc.toJ τ h
      have h2 := hd.toJ τ (hτ' ▸ h)
      have h3 := hK τ (by rw [h]; exact hjk)
      by_cases h4 : Flip (orient i k * ang (y k)) (τ j)
      · exact Or.inr ⟨h4, h2⟩
      · exact Or.inl (Or.inr ⟨⟨h3, h4⟩, by simp only [mem_ofPred_eq, Sep]; tauto⟩)
    · exact Or.inl (Or.inl ⟨hc.toK τ h, hd.toK τ (hτ' ▸ h)⟩)
  have hu : |ang (x j) - ang (y j)| ≤ 1 := by
    have := abs_sub (ang (x j)) (ang (y j)); linarith [hx.halfJ]
  have h1 : psame (cell i j k x) d ≤
      B + N * (1 - |ang (x j) - ang (y j)|) + |ang (y k)| * |ang (y j)| := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
    · rw [cube_slab]; exact hB
    · rw [cube_box hjk, agree_prob (by rw [abs_orient_mul]; exact hx.halfJ)
        (by rwa [abs_orient_mul]), ← mul_sub, abs_orient_mul]
      exact mul_le_mul_of_nonneg_right hN (by linarith)
    · rw [cube_box hjk]
      exact mul_le_mul ((flip_prob_le _).trans_eq (abs_orient_mul _ _ _))
        ((flip_prob_le _).trans_eq (abs_orient_mul _ _ _)) measureReal_nonneg (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hN2 (abs_nonneg (ang (x j) - ang (y j)))
  linarith

/-- The dot product. -/
def dot (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

lemma dot_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x y : Fin 3 → ℝ) :
    dot x y = x i * y i + x j * y j + x k * y k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [dot] <;> ring

lemma dot_comm (x y : Fin 3 → ℝ) : dot x y = dot y x := by unfold dot; ring

end FejesToth.Discrete
