module

public import FejesToth.NoGoDim4.Assembly
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The strict gap, and the No-Go theorem without measurability

* `no_exact_limit`: invariant Borel kernels do not exist at constants decreasing to `C_d`;
* `no_three_point_kernel_gap`: for `d ≥ 4` some `ε > 0` admits no Borel kernel at `C_d + ε`;
* `no_three_point_kernel_any`: for `d ≥ 4` there is no kernel at `C_d`, measurable or not.

A pointwise ultralimit of kernels at `C_d + 1 / (m + 1)` is an exact kernel which need not be
measurable. This does no harm: measurability serves only to prove the dual inequality, which
involves finitely many values and therefore passes to the limit. The number `ε` is not explicit.
-/

@[expose] public section

open Real Filter Topology

namespace FejesToth.NoGo

open InvKernel

variable {n : ℕ}

/-- The dual inequality passes to pointwise limits. -/
lemma DualIneq.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f₀ f₁ f₂ : ι → ℝ → ℝ}
    {γ₀ γ₁ γ₂ : ℝ → ℝ} (h₀ : ∀ t, Tendsto (fun m => f₀ m t) l (𝓝 (γ₀ t)))
    (h₁ : ∀ t, Tendsto (fun m => f₁ m t) l (𝓝 (γ₁ t)))
    (h₂ : ∀ t, Tendsto (fun m => f₂ m t) l (𝓝 (γ₂ t)))
    (h : ∀ m, DualIneq (f₀ m) (f₁ m) (f₂ m)) : DualIneq γ₀ γ₁ γ₂ := by
  have hsum (T : List Term) : Tendsto
      (fun m => (T.map fun t => t.w0 * f₀ m t.c + t.w1 * f₁ m t.c + t.w2 * f₂ m t.c).sum) l
      (𝓝 (T.map fun t => t.w0 * γ₀ t.c + t.w1 * γ₁ t.c + t.w2 * γ₂ t.c).sum) := by
    induction T with
    | nil => simp
    | cons t T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((((h₀ _).const_mul _).add ((h₁ _).const_mul _)).add ((h₂ _).const_mul _)).add ih
  exact le_of_tendsto_of_tendsto' (hsum terms)
    (((((h₀ 1).const_mul _).add ((h₁ 1).const_mul _)).add ((h₂ 1).const_mul _)).add
      ((((h₀ (-1)).const_mul _).add ((h₁ (-1)).const_mul _)).add ((h₂ (-1)).const_mul _))) h

/-- Invariant kernels cannot exist at all the constants `C_d + 1 / (m + 1)`. -/
theorem no_exact_limit {k : ℕ → Vec n → Vec n → Vec n → ℝ}
    (h : ∀ m : ℕ, InvKernelAt n (Cd (n + 4) + 1 / ((m : ℝ) + 1)) (k m)) : False := by
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  set B : ℝ := 9 * (Cd (n + 4) + 1) with hB
  have hb (x y z : Vec n) (m : ℕ) : |k m x y z| ≤ B := by
    refine ((h m).bound x y z).trans ?_
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
    rw [hB]; linarith
  have hL (x y z : Vec n) : ∃ L, Tendsto (fun m => k m x y z) l (𝓝 L) := by
    obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
      (l.map fun m => k m x y z)
      (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' fun m => abs_le.1 (hb x y z m))))
    exact ⟨L, hL⟩
  choose L hL using hL
  have hinv : InvKernel n L := by
    refine ⟨⟨fun x => ⟨fun y z => ?_, fun N y c => ?_⟩, fun g x y z hx hy hz => ?_,
      fun x y z hx hy hz => ?_, fun x y z hx hy hz => ?_, ⟨B, fun x y z => ?_⟩⟩,
      fun x y z hx hy hz => ?_⟩
    · exact tendsto_nhds_unique (hL x y z) ((hL x z y).congr fun m => ((h m).psd x).1 _ _)
    · exact ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hL x (y i) (y j)).const_mul (c i * c j)) fun m => ((h m).psd x).2 N y c
    · exact tendsto_nhds_unique (hL _ _ _)
        ((hL x y z).congr fun m => ((h m).inv g x y z hx hy hz).symm)
    · exact tendsto_nhds_unique (hL _ _ _)
        ((hL x y z).congr fun m => ((h m).neg₁ x y z hx hy hz).symm)
    · exact tendsto_nhds_unique (hL _ _ _)
        ((hL x y z).congr fun m => ((h m).neg₂ x y z hx hy hz).symm)
    · exact le_of_tendsto' (hL x y z).abs fun m => hb x y z m
    · have t1 := ((hL x y z).add (hL y x z)).add (hL z x y)
      have t2 : Tendsto (fun m : ℕ => 3 * (Cd (n + 4) + 1 / ((m : ℝ) + 1)) - lineAngle x y -
          lineAngle y z - lineAngle x z) l (𝓝 (3 * (Cd (n + 4) + 0) - lineAngle x y -
          lineAngle y z - lineAngle x z)) :=
        ((((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl).const_add _).const_mul 3
          |>.sub_const _).sub_const _).sub_const _
      have := le_of_tendsto_of_tendsto' t1 t2 fun m => (h m).ineq x y z hx hy hz
      simpa using this
  have hcen (a b t : ℝ) : Tendsto (fun m => cen (k m) a b t) l (𝓝 (Gam L a b t)) := by
    rw [← hinv.cen_eq]
    unfold cen kap
    exact (((hL _ _ _).sub (hL _ _ _)).sub (hL _ _ _)).add (hL _ _ _)
  exact hinv.false (DualIneq.of_tendsto (hcen _ _) (hcen _ _) (hcen _ _) fun m => (h m).dualIneq)

/-- **Strict gap.**  For `d ≥ 4` there is `ε > 0` such that no jointly Borel three-point kernel
exists even at the constant `C_d + ε`. -/
theorem no_three_point_kernel_gap (d : ℕ) (hd : 4 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ ∃ K : Sp d → Sp d → Sp d → ℝ,
      Measurable (fun p : Sp d × Sp d × Sp d => K p.1 p.2.1 p.2.2) ∧
      (∀ x, IsPSDKernel (K x)) ∧
      ∀ x y z, K x y z + K y x z + K z x y ≤
        3 * (Cd d + ε) - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
          lineAngle (y : EuclideanSpace ℝ (Fin d)) z -
          lineAngle (x : EuclideanSpace ℝ (Fin d)) z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  by_contra! hcon
  have h (m : ℕ) : ∃ k, InvKernelAt n (Cd (n + 4) + 1 / ((m : ℝ) + 1)) k := by
    obtain ⟨K, hK⟩ := hcon (1 / ((m : ℝ) + 1)) (by positivity)
    exact exists_invKernelAt hK
  choose k hk using h
  exact no_exact_limit hk

/-- Rounding to a countable dense set: a kernel without any measurability gives a jointly Borel
kernel at every larger constant. -/
theorem borel_of_any {d : ℕ} {C ε : ℝ} (hε : 0 < ε) {K : Sp d → Sp d → Sp d → ℝ}
    (hp : ∀ x, IsPSDKernel (K x)) (hi : ∀ x y z, K x y z + K y x z + K z x y ≤
      3 * C - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
        lineAngle (y : EuclideanSpace ℝ (Fin d)) z - lineAngle (x : EuclideanSpace ℝ (Fin d)) z) :
    ∃ K', IsThreePointKernelAt d (C + ε) K' := by
  rcases isEmpty_or_nonempty (Sp d) with he | hne
  · exact ⟨fun x => he.elim x, measurable_of_empty _, fun x => he.elim x, fun x => he.elim x⟩
  have hc : Continuous (fun p : Sp d × Sp d => lineAngle (p.1 : EuclideanSpace ℝ (Fin d)) p.2) :=
    Real.continuous_arccos.comp (continuous_abs.comp
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)))
  have huc := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  let D := TopologicalSpace.denseSeq (Sp d)
  have hD (x : Sp d) : ∃ m, dist x (D m) < δ :=
    (TopologicalSpace.denseRange_denseSeq (Sp d)).exists_dist_lt x hδ
  classical
  let r : Sp d → ℕ := fun x => Nat.find (hD x)
  have hr (x : Sp d) : dist x (D (r x)) < δ := Nat.find_spec (hD x)
  have mr : Measurable r := measurable_find hD fun m =>
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
  refine ⟨fun x y z => K (D (r x)) (D (r y)) (D (r z)), ?_, fun x => ⟨fun y z => (hp _).1 _ _,
    fun N y c => (hp _).2 N (fun i => D (r (y i))) c⟩, fun x y z => ?_⟩
  · have g : Measurable (fun q : ℕ × ℕ × ℕ => K (D q.1) (D q.2.1) (D q.2.2)) :=
      measurable_of_countable _
    exact g.comp ((mr.comp measurable_fst).prodMk
      ((mr.comp (measurable_fst.comp measurable_snd)).prodMk
        (mr.comp (measurable_snd.comp measurable_snd))))
  · have h0 := hi (D (r x)) (D (r y)) (D (r z))
    have cl (u v : Sp d) : lineAngle (u : EuclideanSpace ℝ (Fin d)) v - ε <
        lineAngle (D (r u) : EuclideanSpace ℝ (Fin d)) (D (r v)) := by
      have := hd (a := (u, v)) (b := (D (r u), D (r v))) (by
        rw [Prod.dist_eq]; exact max_lt (hr u) (hr v))
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.2]
    have h1 := cl x y
    have h2 := cl y z
    have h3 := cl x z
    linarith

/-- **The No-Go theorem without measurability.** -/
theorem no_three_point_kernel_any (d : ℕ) (hd : 4 ≤ d) :
    ¬ ∃ K : Sp d → Sp d → Sp d → ℝ,
      (∀ x, IsPSDKernel (K x)) ∧
      ∀ x y z, K x y z + K y x z + K z x y ≤
        3 * Cd d - lineAngle (x : EuclideanSpace ℝ (Fin d)) y -
          lineAngle (y : EuclideanSpace ℝ (Fin d)) z -
          lineAngle (x : EuclideanSpace ℝ (Fin d)) z := by
  rintro ⟨K, hp, hi⟩
  obtain ⟨ε, hε, h⟩ := no_three_point_kernel_gap d hd
  exact h (borel_of_any hε hp hi)

end FejesToth.NoGo
