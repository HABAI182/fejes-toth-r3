module

public import FejesToth.EqualityTriples
public import FejesToth.Dim2
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The support of an optimal measure

If the deficit is nonnegative and vanishes only on coplanar triples and on orthogonal triples
`(e; n, n')`, then the support of a measure attaining `∬ θ = π / 3` lies in `{e, -e} ∪ e^⊥` for
some unit vector `e`.
-/

@[expose] public section

open MeasureTheory

namespace FejesToth

/-- `x` is orthogonal to `y` and `z`. -/
def OrthApex (x y z : E3) : Prop := (inner ℝ x y : ℝ) = 0 ∧ (inner ℝ x z : ℝ) = 0

/-- A triple is coplanar or has an orthogonal apex. -/
def EqualityTriple (x y z : E3) : Prop :=
  CoplanarTriple x y z ∨ OrthApex x y z ∨ OrthApex y x z ∨ OrthApex z x y

/-- The deficit vanishes only on the equality triples. -/
def StrictCyclicInequality : Prop :=
  ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → deficit x y z = 0 → EqualityTriple x y z

lemma norm_S2 (v : S2) : ‖(v : E3)‖ = 1 := by simp

/-! ### Linear algebra -/

lemma eq_or_neg_of_coord {b : OrthonormalBasis (Fin 3) ℝ E3} {t : E3} (ht : ‖t‖ = 1)
    (h1 : (inner ℝ (b 1) t : ℝ) = 0) (h2 : (inner ℝ (b 2) t : ℝ) = 0) : t = b 0 ∨ t = -b 0 := by
  have e : t = (inner ℝ (b 0) t : ℝ) • b 0 := by
    conv_lhs => rw [← b.sum_repr' t]
    simp [Fin.sum_univ_three, h1, h2]
  have hn := congrArg norm e
  rw [norm_smul, ht, b.orthonormal.1 0, mul_one, Real.norm_eq_abs] at hn
  rcases abs_choice (inner ℝ (b 0) t : ℝ) with h | h
  · left; rw [e, ← h, ← hn, one_smul]
  · right
    have : (inner ℝ (b 0) t : ℝ) = -1 := by linarith
    rw [e, this]; simp

lemma inner_perp (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3} (w : E3)
    (hv : (inner ℝ (b 0) v : ℝ) = 0) : (inner ℝ v w : ℝ) =
      inner ℝ (b 1) v * inner ℝ (b 1) w + inner ℝ (b 2) v * inner ℝ (b 2) w := by
  rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three, real_inner_comm (b 0) v, hv,
    real_inner_comm (b 1) v, real_inner_comm (b 2) v]
  ring

/-- Two distinct lines of the plane `c^⊥` determine the line of `c`. -/
lemma eq_or_neg_of_perp {a b c t : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ht : ‖t‖ = 1)
    (hca : (inner ℝ c a : ℝ) = 0) (hcb : (inner ℝ c b : ℝ) = 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hta : (inner ℝ t a : ℝ) = 0) (htb : (inner ℝ t b : ℝ) = 0) : t = c ∨ t = -c := by
  obtain ⟨B, rfl⟩ := exists_basis hc
  have na : (inner ℝ a a : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have nb : (inner ℝ b b : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  rw [real_inner_comm, inner_perp B t hca] at hta
  rw [real_inner_comm, inner_perp B t hcb] at htb
  have na' := na
  have nb' := nb
  rw [inner_perp B a hca] at na'
  rw [inner_perp B b hcb] at nb'
  have hiab := inner_perp B b hca
  have hdet : (inner ℝ (B 1) a : ℝ) * inner ℝ (B 2) b - inner ℝ (B 2) a * inner ℝ (B 1) b ≠ 0 := by
    intro h0
    have hsq : (inner ℝ a b : ℝ) ^ 2 = 1 := by
      rw [hiab]
      linear_combination (inner ℝ (B 1) b * inner ℝ (B 1) b + inner ℝ (B 2) b * inner ℝ (B 2) b) *
        na' + nb' -
          ((inner ℝ (B 1) a : ℝ) * inner ℝ (B 2) b - inner ℝ (B 2) a * inner ℝ (B 1) b) * h0
    have hf : ((inner ℝ a b : ℝ) - 1) * (inner ℝ a b + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 hf with h | h
    · exact hab ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) ha hb).1 (by linarith))
    · refine hab' ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) ha (by rwa [norm_neg])).1 ?_)
      rw [inner_neg_right]; linarith
  refine eq_or_neg_of_coord ht (mul_left_cancel₀ hdet ?_) (mul_left_cancel₀ hdet ?_)
  · linear_combination (inner ℝ (B 2) b : ℝ) * hta - inner ℝ (B 2) a * htb
  · linear_combination (inner ℝ (B 1) a : ℝ) * htb - inner ℝ (B 1) b * hta

/-- A unit vector coplanar with two distinct lines of `c^⊥` is orthogonal to `c`. -/
lemma perp_of_coplanar {a b c t : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hca : (inner ℝ c a : ℝ) = 0) (hcb : (inner ℝ c b : ℝ) = 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (h : CoplanarTriple t a b) : (inner ℝ c t : ℝ) = 0 := by
  obtain ⟨n, hn, h1, h2, h3⟩ := h
  rcases eq_or_neg_of_perp ha hb hc hn hca hcb hab hab' h2 h3 with rfl | rfl
  · exact h1
  · simpa using h1

/-- One step of the classification: if two distinct lines of `c^⊥` lie in `S`, neither orthogonal
pairs with a third point off `{c, -c} ∪ c^⊥`, then that third point does not exist. -/
lemma mem_frame_of_triple {a b c t : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ht : ‖t‖ = 1) (hca : (inner ℝ c a : ℝ) = 0) (hcb : (inner ℝ c b : ℝ) = 0) (hab : a ≠ b)
    (hab' : a ≠ -b) (h : EqualityTriple t a b) :
    (t = c ∨ t = -c ∨ (inner ℝ c t : ℝ) = 0) ∨ OrthApex a t b ∨ OrthApex b t a := by
  rcases h with h | h | h | h
  · exact Or.inl (Or.inr (Or.inr (perp_of_coplanar ha hb hc hca hcb hab hab' h)))
  · rcases eq_or_neg_of_perp ha hb hc ht hca hcb hab hab' h.1 h.2 with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- If `a ⟂ b` lie in `c^⊥` and `t ⟂ a` is neither `±c` nor in `c^⊥`, then `a` is an apex. -/
private lemma switch_apex {S : Set E3} (hS : ∀ v ∈ S, ‖v‖ = 1)
    (hT : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, EqualityTriple x y z) {a c t : E3} (haS : a ∈ S)
    (hcS : c ∈ S) (htS : t ∈ S) (hca : (inner ℝ c a : ℝ) = 0) (hta : (inner ℝ a t : ℝ) = 0)
    (h1 : t ≠ c) (h2 : t ≠ -c) (h3 : (inner ℝ c t : ℝ) ≠ 0) :
    ∀ v ∈ S, v = a ∨ v = -a ∨ (inner ℝ a v : ℝ) = 0 := by
  intro v hv
  have hac : (inner ℝ a c : ℝ) = 0 := by rw [real_inner_comm, hca]
  rcases mem_frame_of_triple (hS t htS) (hS c hcS) (hS a haS) (hS v hv) hta hac h1 h2
    (hT v hv t htS c hcS) with h | h | h
  · exact h
  · exact absurd (by rw [real_inner_comm]; exact h.2) h3
  · exact absurd h.2 h3

/-- **Classification of the support.** A spanning set of unit vectors all of whose triples are
equality triples lies in `{e, -e} ∪ e^⊥` for one of its members `e`. -/
theorem exists_axis {S : Set E3} (hS : ∀ v ∈ S, ‖v‖ = 1)
    (hT : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, EqualityTriple x y z)
    (hspan : ∀ n : E3, (∀ v ∈ S, (inner ℝ n v : ℝ) = 0) → n = 0) :
    ∃ e ∈ S, ∀ v ∈ S, v = e ∨ v = -e ∨ (inner ℝ e v : ℝ) = 0 := by
  have htop : Submodule.span ℝ S = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro n hn
    refine hspan n fun v hv => ?_
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hv) hn
  obtain ⟨f, hf, hfs, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have h3 : Module.finrank ℝ (Submodule.span ℝ S) = 3 := by rw [htop]; simp
  -- a noncoplanar triple `x, y, z` of members of `S`
  obtain ⟨g, hg, hgs, hgi⟩ : ∃ g : Fin 3 → E3, (∀ i, g i ∈ S) ∧
      Submodule.span ℝ (Set.range g) = ⊤ ∧ LinearIndependent ℝ g := by
    replace hfs := hfs.trans htop
    revert f
    rw [h3]
    exact fun f hf hfi hfs => ⟨f, hf, hfs, hfi⟩
  have hnc : ¬ CoplanarTriple (g 0) (g 1) (g 2) := by
    rintro ⟨n, hn, h0, h1, h2⟩
    have hmem : n ∈ (Submodule.span ℝ (Set.range g))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        exacts [h0, h1, h2]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
    rw [hgs, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem] at hn
  have hne {i j : Fin 3} (hij : i ≠ j) : g i ≠ g j := hgi.injective.ne hij
  have hne' {i j : Fin 3} (hij : i ≠ j) : g i ≠ -g j := by
    intro h
    have hp : LinearIndependent ℝ ![g i, g j] := by
      have := hgi.comp ![i, j] (by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
      convert this using 1
      ext a; fin_cases a <;> rfl
    have := LinearIndependent.pair_iff.1 hp 1 1 (by rw [h]; simp)
    exact one_ne_zero this.1
  -- an orthogonal apex `c` with two distinct lines `a, b` in `c^⊥`
  obtain ⟨a, haS, b, hbS, c, hcS, hca, hcb, hab, hab'⟩ : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      (inner ℝ c a : ℝ) = 0 ∧ (inner ℝ c b : ℝ) = 0 ∧ a ≠ b ∧ a ≠ -b := by
    rcases hT _ (hg 0) _ (hg 1) _ (hg 2) with h | h | h | h
    · exact (hnc h).elim
    · exact ⟨_, hg 1, _, hg 2, _, hg 0, h.1, h.2, hne (by decide), hne' (by decide)⟩
    · exact ⟨_, hg 0, _, hg 2, _, hg 1, h.1, h.2, hne (by decide), hne' (by decide)⟩
    · exact ⟨_, hg 0, _, hg 1, _, hg 2, h.1, h.2, hne (by decide), hne' (by decide)⟩
  by_cases hall : ∀ v ∈ S, v = c ∨ v = -c ∨ (inner ℝ c v : ℝ) = 0
  · exact ⟨c, hcS, hall⟩
  · push Not at hall
    obtain ⟨t, htS, h1, h2, h3⟩ := hall
    rcases mem_frame_of_triple (hS a haS) (hS b hbS) (hS c hcS) (hS t htS) hca hcb hab hab'
      (hT t htS a haS b hbS) with (h | h | h) | h | h
    · exact (h1 h).elim
    · exact (h2 h).elim
    · exact (h3 h).elim
    · exact ⟨a, haS, switch_apex hS hT haS hcS htS hca h.1 h1 h2 h3⟩
    · exact ⟨b, hbS, switch_apex hS hT hbS hcS htS hcb h.1 h1 h2 h3⟩

/-! ### Topology and measure -/

lemma isClosed_inner_eq_zero {Y : Type*} [TopologicalSpace Y] {f g : Y → E3} (hf : Continuous f)
    (hg : Continuous g) : IsClosed {p | (inner ℝ (f p) (g p) : ℝ) = 0} :=
  isClosed_eq (hf.inner hg) continuous_const

lemma isClosed_orthApex {Y : Type*} [TopologicalSpace Y] {f g h : Y → E3} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : IsClosed {p | OrthApex (f p) (g p) (h p)} :=
  (isClosed_inner_eq_zero hf hg).inter (isClosed_inner_eq_zero hf hh)

lemma isClosed_coplanar {Y : Type*} [TopologicalSpace Y] {f g h : Y → E3} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : IsClosed {p | CoplanarTriple (f p) (g p) (h p)} := by
  have k : Continuous fun q : S2 × Y => (q.1 : E3) := continuous_subtype_val.comp continuous_fst
  have hZ := (isClosed_inner_eq_zero k (hf.comp continuous_snd)).inter
    ((isClosed_inner_eq_zero k (hg.comp continuous_snd)).inter
      (isClosed_inner_eq_zero k (hh.comp continuous_snd)))
  convert isClosedMap_snd_of_compactSpace _ hZ using 1
  ext p
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨(⟨n, by simpa using hn⟩, p), h, rfl⟩
  · rintro ⟨⟨n, q⟩, h, rfl⟩
    exact ⟨n, norm_S2 n, h⟩

lemma isClosed_equalityTriple :
    IsClosed {p : S2 × S2 × S2 | EqualityTriple p.1 p.2.1 p.2.2} := by
  have c1 : Continuous fun p : S2 × S2 × S2 => (p.1 : E3) :=
    continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun p : S2 × S2 × S2 => (p.2.1 : E3) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have c3 : Continuous fun p : S2 × S2 × S2 => (p.2.2 : E3) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (isClosed_coplanar c1 c2 c3).union ((isClosed_orthApex c1 c2 c3).union
    ((isClosed_orthApex c2 c1 c3).union (isClosed_orthApex c3 c1 c2)))

/-- If a closed relation holds almost everywhere for the product measure, it holds on the
support. -/
lemma support_triple {μ : Measure S2} [IsProbabilityMeasure μ] {C : Set (S2 × S2 × S2)}
    (hC : IsClosed C) (h : ∀ᵐ p ∂μ.prod (μ.prod μ), p ∈ C) {x y z : S2} (hx : x ∈ μ.support)
    (hy : y ∈ μ.support) (hz : z ∈ μ.support) : (x, y, z) ∈ C := by
  by_contra hn
  have ho : Cᶜ ∈ nhds (x, y, z) := hC.isOpen_compl.mem_nhds hn
  rw [mem_nhds_prod_iff] at ho
  obtain ⟨U, hU, V, hV, hUV⟩ := ho
  rw [mem_nhds_prod_iff] at hV
  obtain ⟨V1, hV1, V2, hV2, hV12⟩ := hV
  rw [Measure.mem_support_iff_forall] at hx hy hz
  have h0 : (μ.prod (μ.prod μ)) (U ×ˢ V1 ×ˢ V2) = 0 :=
    measure_mono_null ((Set.prod_mono le_rfl hV12).trans hUV) h
  rw [Measure.prod_prod, Measure.prod_prod] at h0
  exact (mul_ne_zero (hx U hU).ne' (mul_ne_zero (hy V1 hV1).ne' (hz V2 hV2).ne')) h0

lemma nice_lineAngle : Nice fun x y _ : S2 => lineAngle (x : E3) (y : E3) :=
  ⟨measurable_lineAngle_sphere.comp (f := fun p : S2 × S2 × S2 => (p.1, p.2.1)) (by fun_prop),
    _, fun _ _ _ => abs_lineAngle_le _ _⟩

lemma Nice.const_sub {X : Type*} [MeasurableSpace X] {f : X → X → X → ℝ} (h : Nice f) (c : ℝ) :
    Nice fun x y z => c - f x y z := by
  obtain ⟨hm, C, hC⟩ := h
  exact ⟨hm.const_sub c, |c| + C, fun x y z => (abs_sub _ _).trans (by linarith [hC x y z])⟩

/-- The deficit is bounded and jointly measurable on the sphere. -/
lemma nice_deficit : Nice fun x y z : S2 => deficit x y z := by
  have t1 := nice_lineAngle
  have t2 := t1.swap23
  have t3 := t2.swap12
  have k1 := nice_kernel
  have k2 := k1.swap12
  have k3 := k2.swap23
  have h := (((t1.add t3).add t2).add ((k1.add k2).add k3)).const_sub Real.pi
  have e : (fun x y z : S2 => deficit x y z) = fun x y z : S2 => Real.pi -
      (lineAngle (x : E3) y + lineAngle (y : E3) z + lineAngle (x : E3) z +
        (kernel x y z + kernel y x z + kernel z x y)) := by
    funext x y z
    rw [deficit]; ring
  rw [e]
  exact h

/-- A measure attaining the bound has zero deficit almost everywhere. -/
lemma ae_equalityTriple (hF : CyclicInequality) (hS : StrictCyclicInequality) (μ : Measure S2)
    [IsProbabilityMeasure μ]
    (heq : ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3) :
    ∀ᵐ p ∂μ.prod (μ.prod μ), p ∈ {p : S2 × S2 × S2 | EqualityTriple p.1 p.2.1 p.2.2} := by
  have h1 := integral_deficit μ
  have h2 := I3_nonneg_of_psd (μ := μ) nice_kernel kernel_psd
  have hn := nice_deficit
  have h0 : ∀ p : S2 × S2 × S2, 0 ≤ deficit p.1 p.2.1 p.2.2 := fun p =>
    hF _ _ _ (norm_S2 _) (norm_S2 _) (norm_S2 _)
  rw [heq, I3_eq hn] at h1
  have h3 : ∫ p : S2 × S2 × S2, deficit p.1 p.2.1 p.2.2 ∂μ.prod (μ.prod μ) = 0 :=
    le_antisymm (by rw [h1]; linarith) (integral_nonneg h0)
  have h4 := (integral_eq_zero_iff_of_nonneg h0 hn.integrable).1 h3
  filter_upwards [h4] with p hp
  exact hS _ _ _ (norm_S2 _) (norm_S2 _) (norm_S2 _) hp

lemma measurable_lineAngle : Measurable fun q : E3 × E3 => lineAngle q.1 q.2 :=
  (continuous_lineAngle (d := 3)).measurable

/-- The planar bound for a measurable family of unit vectors in the plane `(b 0)^⊥`. -/
lemma integral_le_planar_map (b : OrthonormalBasis (Fin 3) ℝ E3) (μ : Measure S2)
    [IsProbabilityMeasure μ] {r : S2 → E3} (hrm : Measurable r) (hr1 : ∀ v, ‖r v‖ = 1)
    (hr0 : ∀ v, (inner ℝ (b 0) (r v) : ℝ) = 0) :
    ∫ x : S2, ∫ y : S2, lineAngle (r x) (r y) ∂μ ∂μ ≤ Real.pi / 4 := by
  have h2 : Measurable fun q : S2 × S2 => (r q.1, r q.2) :=
    (hrm.comp measurable_fst).prodMk (hrm.comp measurable_snd)
  have h3 : Measurable (Function.uncurry fun x y : S2 => lineAngle (r x) (r y)) := by
    have h := measurable_lineAngle.comp h2
    exact h
  exact integral_le_of_psd (θ := fun x y : S2 => lineAngle (r x) (r y)) μ h3
    (fun x y => abs_lineAngle_le _ _)
    (planar_psd r (fun v => toC b (r v)) (fun v => by rw [norm_toC b (hr0 v), hr1])
      fun v w => (inner_toC b _ (hr0 v)).symm)

/-- A measure whose support is contained in a plane has mean angle at most `π / 4`. -/
lemma integral_le_of_planar (μ : Measure S2) [IsProbabilityMeasure μ] {n : E3} (hn : ‖n‖ = 1)
    (h : ∀ᵐ v : S2 ∂μ, (inner ℝ n (v : E3) : ℝ) = 0) :
    ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ ≤ Real.pi / 4 := by
  obtain ⟨b, rfl⟩ := exists_basis hn
  -- replace vectors off the plane by a fixed vector in the plane
  let r : S2 → E3 := fun v => if (inner ℝ (b 0) (v : E3) : ℝ) = 0 then v else b 1
  have hb1 : (inner ℝ (b 0) (b 1) : ℝ) = 0 := b.orthonormal.2 (by decide)
  have hr0 (v : S2) : (inner ℝ (b 0) (r v) : ℝ) = 0 := by
    simp only [r]; split_ifs with hv
    exacts [hv, hb1]
  have hr1 (v : S2) : ‖r v‖ = 1 := by
    simp only [r]; split_ifs
    exacts [norm_S2 v, b.orthonormal.1 1]
  have hrm : Measurable r := by
    refine Measurable.ite ?_ measurable_subtype_coe measurable_const
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hrae : ∀ᵐ v ∂μ, r v = v := by
    filter_upwards [h] with v hv
    simp only [r, hv, ite_true]
  have e : ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ =
      ∫ x, ∫ y, lineAngle (r x) (r y) ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hrae] with x hx
    refine integral_congr_ae ?_
    filter_upwards [hrae] with y hy
    rw [hx, hy]
  rw [e]
  exact integral_le_planar_map b μ hrm hr1 hr0

/-- The support of an optimal measure lies in `{e, -e} ∪ e^⊥`. -/
theorem exists_axis_of_optimal (hF : CyclicInequality) (hS : StrictCyclicInequality)
    (μ : Measure S2) [IsProbabilityMeasure μ]
    (heq : ∫ x : S2, ∫ y : S2, lineAngle (x : E3) (y : E3) ∂μ ∂μ = Real.pi / 3) :
    ∃ e : E3, ‖e‖ = 1 ∧
      ∀ᵐ v : S2 ∂μ, ((v : E3) = e ∨ (v : E3) = -e) ∨ (inner ℝ e (v : E3) : ℝ) = 0 := by
  have hae := ae_equalityTriple hF hS μ heq
  have hsupp : ∀ᵐ v ∂μ, v ∈ μ.support := Measure.support_mem_ae
  let S : Set E3 := (fun v : S2 => (v : E3)) '' μ.support
  have hS1 : ∀ v ∈ S, ‖v‖ = 1 := by rintro _ ⟨v, _, rfl⟩; exact norm_S2 v
  have hT : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, EqualityTriple x y z := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact support_triple isClosed_equalityTriple hae hx hy hz
  have hspan : ∀ n : E3, (∀ v ∈ S, (inner ℝ n v : ℝ) = 0) → n = 0 := by
    intro n hn
    by_contra h0
    have hpos : 0 < ‖n‖ := norm_pos_iff.2 h0
    have h1 : ‖(‖n‖⁻¹ : ℝ) • n‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have h2 := integral_le_of_planar μ h1 (by
      filter_upwards [hsupp] with v hv
      rw [real_inner_smul_left, hn _ ⟨v, hv, rfl⟩, mul_zero])
    rw [heq] at h2
    linarith [Real.pi_pos]
  obtain ⟨e, heS, he⟩ := exists_axis hS1 hT hspan
  refine ⟨e, hS1 e heS, ?_⟩
  filter_upwards [hsupp] with v hv
  rcases he _ ⟨v, hv, rfl⟩ with h | h | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

end FejesToth
