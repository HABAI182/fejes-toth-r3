module

public import FejesToth.CertLoops
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# One-sided derivatives through the pieces of the kernel

`flow_contra`: if a path starts at a minimum of the deficit, then the certified derivative of the
piecewise polynomial kernel sum cannot be positive.  No differentiability of the kernel is needed:
one triple of pieces is visited at arbitrarily small times, and its polynomials are smooth.
-/

@[expose] public section

namespace FejesToth.Chk

open Real Filter Topology

lemma hasDerivAt_poly (c : ℕ → ℤ) {u v w : ℝ → ℝ} {du dv dw t : ℝ} (hu : HasDerivAt u du t)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun t => poly c (u t) (v t) (w t)) (dpoly c (u t) (v t) (w t) du dv dw) t := by
  have h1 := hw.const_mul (c 1 : ℝ)
  have h2 := hv.const_mul (c 2 : ℝ)
  have h3 := (hv.mul hw).const_mul (c 3 : ℝ)
  have h4 := hu.const_mul (c 4 : ℝ)
  have h5 := (hu.mul hw).const_mul (c 5 : ℝ)
  have h6 := (hu.mul hv).const_mul (c 6 : ℝ)
  have h7 := ((hu.mul hv).mul hw).const_mul (c 7 : ℝ)
  have h := ((((((h1.const_add (c 0 : ℝ)).add h2).add h3).add h4).add h5).add h6).add h7
  refine h.congr_deriv ?_
  unfold dpoly
  simp only [Pi.mul_apply]
  ring

/-- A path which visits the closed set `{In}` at arbitrarily small times starts in it. -/
lemma In.of_frequently {p : Pc} {u v d : ℝ → ℝ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hd : ContinuousAt d 0) (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), p.In (u t) (v t) (d t)) :
    p.In (u 0) (v 0) (d 0) := by
  obtain ⟨t, ht⟩ := h.exists
  have tu : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := hu.tendsto.mono_left nhdsWithin_le_nhds
  have tv : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := hv.tendsto.mono_left nhdsWithin_le_nhds
  have td : Tendsto d (𝓝[>] 0) (𝓝 (d 0)) := hd.tendsto.mono_left nhdsWithin_le_nhds
  have key {f g : ℝ → ℝ} {a b : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (hg : Tendsto g (𝓝[>] 0) (𝓝 b))
      (hfg : ∀ t, p.In (u t) (v t) (d t) → f t ≤ g t) : a ≤ b := by
    by_contra hc
    exact h ((hg.eventually_lt hf (not_le.1 hc)).mono fun t ht h => absurd (hfg t h) (not_le.2 ht))
  have cf (i : ℕ) : Continuous (foldU i) := by unfold foldU; split_ifs <;> fun_prop
  have fu : Tendsto (fun t => foldU p.i (u t - p.i)) (𝓝[>] 0) (𝓝 (foldU p.i (u 0 - p.i))) :=
    ((cf _).tendsto _).comp (tu.sub_const _)
  have fv : Tendsto (fun t => foldU p.j (v t - p.j)) (𝓝[>] 0) (𝓝 (foldU p.j (v 0 - p.j))) :=
    ((cf _).tendsto _).comp (tv.sub_const _)
  have hc (c : ℝ) : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
  refine ⟨ht.hi, ht.hj, ht.hk, key (hc _) tu fun t h => h.x0, key tu (hc _) fun t h => h.x1,
    key (hc _) tv fun t h => h.y0, key tv (hc _) fun t h => h.y1, key (hc _) td fun t h => h.d0,
    key td (hc _) fun t h => h.d1, ?_, ?_⟩
  · split_ifs with h1
    · exact key fv fu fun t h => by have := h.diag.1; rwa [ite_eq_left h1] at this
    · exact key fu fv fun t h => by have := h.diag.1; rwa [ite_eq_right h1] at this
  · split_ifs with h1
    · exact key (hc _) (fu.add fv) fun t h => by have := h.diag.2; rwa [ite_eq_left h1] at this
    · exact key (fu.add fv) (hc _) fun t h => by have := h.diag.2; rwa [ite_eq_right h1] at this

/-- A piece as a tuple. -/
def Pc.code (p : Pc) : ℕ × ℕ × ℕ × Bool × Bool := (p.i, p.j, p.k, p.m1, p.m2)

lemma finite_pieces : {p : Pc | p.i < 4 ∧ p.j < 4 ∧ p.k < 8}.Finite := by
  have h := Finset.finite_toSet (Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 8 ×ˢ
    (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
  refine Set.Finite.of_finite_image (f := Pc.code) (h.subset ?_) ?_
  · rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    simp [Pc.code, h1, h2, h3]
  · rintro ⟨i, j, k, m1, m2⟩ - ⟨i', j', k', m1', m2'⟩ - h
    simpa [Pc.code] using h

/-- Pigeonhole: a finite choice made at small times is made frequently. -/
lemma exists_frequently {α β : Type*} {f : Filter α} [f.NeBot] {s : Set β} (hs : s.Finite)
    {P : β → α → Prop} (h : ∃ᶠ a in f, ∃ b ∈ s, P b a) : ∃ b ∈ s, ∃ᶠ a in f, P b a := by
  by_contra hc
  push Not at hc
  have h1 : ∀ᶠ a in f, ∀ b ∈ s, ¬P b a :=
    (hs.eventually_all).2 fun b hb => by simpa [Filter.Frequently] using hc b hb
  exact h (h1.mono fun a ha ⟨b, hb, hP⟩ => ha b hb hP)

/-- **The derivative criterion.**  Along a path through triples of pieces, the sum of the side term
and the three kernel terms cannot be maximal at the start if its derivative is positive for every
admissible triple of pieces. -/
theorem flow_contra {J : Pc → Pc → Pc → Prop}
    {u1 v1 d1 u2 v2 d2 u3 v3 d3 l : ℝ → ℝ} {u1' v1' d1' u2' v2' d2' u3' v3' d3' l' : ℝ}
    (hu1 : HasDerivAt u1 u1' 0) (hv1 : HasDerivAt v1 v1' 0) (hd1 : HasDerivAt d1 d1' 0)
    (hu2 : HasDerivAt u2 u2' 0) (hv2 : HasDerivAt v2 v2' 0) (hd2 : HasDerivAt d2 d2' 0)
    (hu3 : HasDerivAt u3 u3' 0) (hv3 : HasDerivAt v3 v3' 0) (hd3 : HasDerivAt d3 d3' 0)
    (hl : HasDerivAt l l' 0)
    (hfit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p1 p2 p3, J p1 p2 p3 ∧ p1.In (u1 t) (v1 t) (d1 t) ∧
      p2.In (u2 t) (v2 t) (d2 t) ∧ p3.In (u3 t) (v3 t) (d3 t))
    (hcert : ∀ p1 p2 p3, J p1 p2 p3 → p1.In (u1 0) (v1 0) (d1 0) → p2.In (u2 0) (v2 0) (d2 0) →
      p3.In (u3 0) (v3 0) (d3 0) → 0 < l' +
        dpoly (fl p1.c) (u1 0 - p1.i) (v1 0 - p1.j) (d1 0 - p1.k) u1' v1' d1' +
        dpoly (fl p2.c) (u2 0 - p2.i) (v2 0 - p2.j) (d2 0 - p2.k) u2' v2' d2' +
        dpoly (fl p3.c) (u3 0 - p3.i) (v3 0 - p3.j) (d3 0 - p3.k) u3' v3' d3')
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), l t + 48000 / π * (cellK (u1 t) (v1 t) (d1 t) +
      cellK (u2 t) (v2 t) (d2 t) + cellK (u3 t) (v3 t) (d3 t)) ≤
        l 0 + 48000 / π * (cellK (u1 0) (v1 0) (d1 0) +
          cellK (u2 0) (v2 0) (d2 0) + cellK (u3 0) (v3 0) (d3 0))) : False := by
  have hfin := finite_pieces
  obtain ⟨⟨p1, p2, p3⟩, -, hP⟩ := exists_frequently (hfin.prod (hfin.prod hfin))
    (P := fun (q : Pc × Pc × Pc) t => J q.1 q.2.1 q.2.2 ∧ q.1.In (u1 t) (v1 t) (d1 t) ∧
      q.2.1.In (u2 t) (v2 t) (d2 t) ∧ q.2.2.In (u3 t) (v3 t) (d3 t))
    (hfit.mono fun t ⟨p1, p2, p3, hJ, i1, i2, i3⟩ => ⟨(p1, p2, p3),
      ⟨⟨i1.hi, i1.hj, i1.hk⟩, ⟨i2.hi, i2.hj, i2.hk⟩, i3.hi, i3.hj, i3.hk⟩,
        hJ, i1, i2, i3⟩).frequently
  simp only at hP
  obtain ⟨-, hJ, -⟩ := hP.exists
  have j1 := In.of_frequently hu1.continuousAt hv1.continuousAt hd1.continuousAt
    (hP.mono fun t h => h.2.1)
  have j2 := In.of_frequently hu2.continuousAt hv2.continuousAt hd2.continuousAt
    (hP.mono fun t h => h.2.2.1)
  have j3 := In.of_frequently hu3.continuousAt hv3.continuousAt hd3.continuousAt
    (hP.mono fun t h => h.2.2.2)
  have hpos := hcert p1 p2 p3 hJ j1 j2 j3
  have D := ((hl.add (hasDerivAt_poly (fl p1.c) (hu1.sub_const (p1.i : ℝ))
    (hv1.sub_const (p1.j : ℝ)) (hd1.sub_const (p1.k : ℝ)))).add
      (hasDerivAt_poly (fl p2.c) (hu2.sub_const (p2.i : ℝ))
    (hv2.sub_const (p2.j : ℝ)) (hd2.sub_const (p2.k : ℝ)))).add
      (hasDerivAt_poly (fl p3.c) (hu3.sub_const (p3.i : ℝ))
    (hv3.sub_const (p3.j : ℝ)) (hd3.sub_const (p3.k : ℝ)))
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => by
    simpa using (Set.mem_Ioi.1 ht).ne'
  have hs := D.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  have h1 := hs.eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨-, i1, i2, i3⟩, ⟨h3, h4⟩, h5⟩ := (hP.and_eventually ((h1.and h2).and hmin)).exists
  rw [slope_def_field, sub_zero] at h3
  have h6 := (div_pos_iff_of_pos_right h4).1 h3
  simp only [Pi.add_apply] at h6
  have e1 := cell_poly i1
  have e2 := cell_poly i2
  have e3 := cell_poly i3
  have f1 := cell_poly j1
  have f2 := cell_poly j2
  have f3 := cell_poly j3
  linarith

end FejesToth.Chk
