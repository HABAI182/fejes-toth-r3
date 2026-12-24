module

public import FejesToth.CertTotal
public import FejesToth.CertFlow
public import FejesToth.TriangleFlow

/-!
# Minimal triangles and their variations

`Cand` describes a triangle of least deficit, at most zero, on one of the surfaces
`0`: generic, `1`: `a = b`, `2`: `c = b`, `3`: `c = π - b`, `4`: `b = π / 2`.
The sides are moved with constant rates along the surface; `Cand.flow`, `Cand.flow_one` and
`Cand.flow_four` say that a positive certified derivative contradicts minimality.
-/

@[expose] public section

namespace FejesToth.Chk

open Real Filter Topology

/-- Reflection of a side or an angle if the sign is `-1`. -/
noncomputable def co (side : Bool) (t : ℝ) : ℝ := bif side then π - t else t

/-- The sign of a triangle. -/
def sgB (side : Bool) : ℝ := bif side then -1 else 1

/-- Radians to cell units. -/
noncomputable def cu (t : ℝ) : ℝ := t / (π / 8)

lemma cu_le {s t : ℝ} : cu s ≤ cu t ↔ s ≤ t := div_le_div_iff_of_pos_right (by positivity)
lemma cu_lt {s t : ℝ} : cu s < cu t ↔ s < t := div_lt_div_iff_of_pos_right (by positivity)
lemma cu_zero : cu 0 = 0 := by simp [cu]
lemma cu_half : cu (π / 2) = 4 := by have := pi_ne_zero; unfold cu; field_simp; norm_num
lemma cu_pi : cu π = 8 := by have := pi_ne_zero; unfold cu; field_simp
lemma cu_add (s t : ℝ) : cu (s + t) = cu s + cu t := add_div _ _ _
lemma cu_sub (s t : ℝ) : cu (s - t) = cu s - cu t := sub_div _ _ _

lemma triS_eq (side : Bool) (a b c A B C : ℝ) :
    triS side a b c A B C = triF a b (co side c) (co side A) (co side B) C := by cases side <;> rfl

/-- The deficit in cell units. -/
lemma triS_cell (side : Bool) (a b c A B C : ℝ) : 48000 / π * triS side a b c A B C =
    48000 - (6000 * (cu a + cu b + cu (co side c)) + 48000 / π *
      (cellK (cu b) (cu (co side c)) (cu (co side A)) +
        cellK (cu a) (cu (co side c)) (cu (co side B)) +
        cellK (cu a) (cu b) (cu C))) := by
  rw [triS_eq, triF]
  simp only [kernelR, cu]
  have := pi_ne_zero
  field_simp
  ring

/-- The position on the surfaces. -/
def Shp (side : Bool) (surf : ℕ) (a b c : ℝ) : Prop :=
  match surf with
  | 0 => a < b ∧ b < π / 2 ∧ if side = true then c < π - b else b < c
  | 1 => a = b ∧ b < π / 2
  | 2 => a < b ∧ b < π / 2 ∧ c = b ∧ side = false
  | 3 => a < b ∧ b < π / 2 ∧ c = π - b ∧ side = true
  | 4 => a < π / 2 ∧ b = π / 2 ∧ side = false
  | _ => False

/-- The sign is `-1` if and only if the side `c` is obtuse. -/
def SideOf (side : Bool) (c : ℝ) : Prop := if side = true then π / 2 < c else c < π / 2

/-- A triangle of least deficit on a surface, the deficit being at most zero. -/
structure Cand (side : Bool) (surf : ℕ) (a b c A B C : ℝ) : Prop where
  sph : Sph a b c A B C
  shp : Shp side surf a b c
  hs : SideOf side c
  ord1 : surf = 1 → if side = true then c ≤ π - b else b ≤ c
  ord4 : surf = 4 → a ≤ c
  neg : triS side a b c A B C ≤ 0
  min : ∀ x y z : E3, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → triS side a b c A B C ≤ deficit x y z

/-- Consequences of the position in cell units. -/
structure CellShp (side : Bool) (surf : ℕ) (x y z A B C : ℝ) : Prop where
  x0 : 0 < x
  y4 : y ≤ 4
  z4 : z < 4
  xy : surf ≠ 1 → x < y
  s0 : surf = 0 → y < z ∧ z < x + y
  s1 : surf = 1 → x = y ∧ A = B
  s2 : surf = 2 → y = z ∧ B = C ∧ side = false
  s3 : surf = 3 → y = z
  s4 : surf = 4 → side = false ∧ z < y ∧ 4 < x + z ∧ 4 < x + y
  sum : side = true → 4 < x + y
  sum2 : side = true → surf ≠ 1 → 2 * (4 - z) ≤ x
  z0 : 0 < z
  A0 : 0 < A ∧ A < 8
  B0 : 0 < B ∧ B < 8
  C0 : 0 < C ∧ C < 8

lemma sph_triangle {a b c A B C : ℝ} (h : Sph a b c A B C) : c < a + b := by
  by_contra hc
  have h1 := cos_le_cos_of_nonneg_of_le_pi (add_nonneg h.a0.le h.b0.le) h.c1.le (not_lt.1 hc)
  have h2 := h.cosC
  rw [cos_add] at h1
  have h3 : -1 < cos C := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h.C0.le le_rfl h.C1
  nlinarith [mul_pos h.sa h.sb]

lemma cellShp {side : Bool} {surf : ℕ} {a b c A B C : ℝ} (h : Sph a b c A B C)
    (hs : Shp side surf a b c) (hc : SideOf side c) :
    CellShp side surf (cu a) (cu b) (cu (co side c)) (cu (co side A)) (cu (co side B)) (cu C) := by
  have hp := pi_pos
  have e4 := cu_half
  have e8 := cu_pi
  have e0 := cu_zero
  have hb : b ≤ π / 2 := by
    match surf, hs with
    | 0, h => exact h.2.1.le
    | 1, h => exact h.2.le
    | 2, h => exact h.2.1.le
    | 3, h => exact h.2.1.le
    | 4, h => exact h.2.1.le
  have ha : a ≤ π / 2 := by
    match surf, hs with
    | 0, h => linarith [h.1]
    | 1, h => linarith [h.1]
    | 2, h => linarith [h.1]
    | 3, h => linarith [h.1]
    | 4, h => exact h.1.le
  have tr := sph_triangle h
  have an {t : ℝ} (h0 : 0 < t) (h1 : t < π) : 0 < cu t ∧ cu t < 8 := by
    rw [← e0, ← e8]; exact ⟨cu_lt.2 h0, cu_lt.2 h1⟩
  have an' {t : ℝ} (h0 : 0 < t) (h1 : t < π) : 0 < cu (co side t) ∧ cu (co side t) < 8 := by
    cases side
    · exact an h0 h1
    · exact an (t := π - t) (by linarith) (by linarith)
  refine ⟨(an h.a0 h.a1).1, e4 ▸ cu_le.2 hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (an' h.c0 h.c1).1,
    an' h.A0 h.A1, an' h.B0 h.B1, an h.C0 h.C1⟩
  · rw [← e4, cu_lt]
    cases side
    · simpa [SideOf, co] using hc
    · simp only [SideOf, ite_true] at hc
      simp only [co, Bool.cond_true]; linarith
  · intro h1
    rw [cu_lt]
    match surf, hs with
    | 0, h => exact h.1
    | 1, _ => exact absurd rfl h1
    | 2, h => exact h.1
    | 3, h => exact h.1
    | 4, h => linarith [h.1, h.2.1]
  · rintro rfl
    obtain ⟨-, -, h3⟩ := hs
    rw [← cu_add, cu_lt, cu_lt]
    cases side
    · exact ⟨by simpa [co] using h3, tr⟩
    · simp only [SideOf, ite_true] at hc h3
      simp only [co, Bool.cond_true]
      constructor <;> linarith
  · rintro rfl
    obtain ⟨h1, -⟩ := hs
    subst h1
    have : A = B := by rw [h.A_eq, h.B_eq]
    rw [this]; exact ⟨rfl, rfl⟩
  · rintro rfl
    obtain ⟨-, -, h3, h4⟩ := hs
    subst h3 h4
    have : B = C := by rw [h.B_eq, h.C_eq]
    rw [← this]; exact ⟨rfl, rfl, rfl⟩
  · rintro rfl
    obtain ⟨-, -, h3, h4⟩ := hs
    subst h3 h4
    simp [co]
  · rintro rfl
    obtain ⟨h1, h3, h4⟩ := hs
    subst h3 h4
    simp only [SideOf, Bool.false_eq_true, ite_false] at hc
    have tr' := sph_triangle h.swap23
    have q := h.a0
    refine ⟨rfl, cu_lt.2 hc, ?_, ?_⟩ <;> rw [← cu_add, ← e4, cu_lt]
    · simpa [co] using tr'
    · linarith
  · rintro rfl
    simp only [SideOf, ite_true] at hc
    rw [← cu_add, ← e4, cu_lt]; linarith
  · rintro rfl h1
    simp only [SideOf, ite_true] at hc
    have hcb : c ≤ π - b := by
      match surf, hs with
      | 0, h => have := h.2.2; simp only [ite_true] at this; exact this.le
      | 1, _ => exact absurd rfl h1
      | 2, h => exact absurd h.2.2.2 (by simp)
      | 3, h => exact h.2.2.1.le
      | 4, h => exact absurd h.2.2 (by simp)
    have h2 : 2 * (4 - cu (co true c)) = cu (2 * (π / 2 - (π - c))) := by
      rw [← e4, co, Bool.cond_true, ← cu_sub]; unfold cu; ring
    rw [h2, cu_le]; linarith

/-! ### Constant-speed variations -/

/-- The rates `α, β, δ` of the sides keep the surface. -/
def RateOn (surf : ℕ) (α β δ : ℝ) : Prop :=
  (surf = 1 → α = β) ∧ (surf = 2 → δ = β) ∧ (surf = 3 → δ = -β) ∧ (surf = 4 → β = 0)

/-- Rate of the angle `A` (cell units of time and angle). -/
noncomputable def rA (c A B α β γ : ℝ) : ℝ :=
  (α * sin B - β * (sin A * cos c) - γ * cos B) / sin c

/-- Rate of the angle `B`. -/
noncomputable def rB (a b c A B α β γ : ℝ) : ℝ :=
  (β * sin A - α * (sin B * cos c) - γ * (sin b / sin a * cos A)) / sin c

/-- A variation of a triangle along its surface, in cell units. -/
theorem Cand.path {side : Bool} {surf : ℕ} {a b c A B C : ℝ} (h : Cand side surf a b c A B C)
    {α β γ δ : ℝ} (hδ : δ = α * cos B + β * cos A + γ * sin B) (hr : RateOn surf α β δ) :
    ∃ X Y Z fA fB fC : ℝ → ℝ,
      (HasDerivAt X α 0 ∧ HasDerivAt Y β 0 ∧ HasDerivAt Z (sgB side * δ) 0 ∧
        HasDerivAt fA (sgB side * rA c A B α β γ) 0 ∧
        HasDerivAt fB (sgB side * rB a b c A B α β γ) 0 ∧ HasDerivAt fC (γ / sin a) 0) ∧
      (X 0 = cu a ∧ Y 0 = cu b ∧ Z 0 = cu (co side c) ∧ fA 0 = cu (co side A) ∧
        fB 0 = cu (co side B) ∧ fC 0 = cu C) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), CellShp side surf (X t) (Y t) (Z t) (fA t) (fB t) (fC t) ∧
        6000 * (X t + Y t + Z t) + 48000 / π * (cellK (Y t) (Z t) (fA t) +
          cellK (X t) (Z t) (fB t) + cellK (X t) (Y t) (fC t)) ≤
        6000 * (X 0 + Y 0 + Z 0) + 48000 / π * (cellK (Y 0) (Z 0) (fA 0) +
          cellK (X 0) (Z 0) (fB 0) + cellK (X 0) (Y 0) (fC 0)) := by
  have hp := pi_pos
  have hS := h.sph
  have lin (u r : ℝ) : HasDerivAt (fun t : ℝ => u + π / 8 * r * t) (π / 8 * r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (π / 8 * r)).const_add u
  have ha := lin a α
  have hb := lin b β
  have hc := lin c δ
  have z (u r : ℝ) : u + π / 8 * r * 0 = u := by ring
  set fa : ℝ → ℝ := fun t => a + π / 8 * α * t with hfa
  set fb : ℝ → ℝ := fun t => b + π / 8 * β * t with hfb
  set fc : ℝ → ℝ := fun t => c + π / 8 * δ * t with hfc
  have ea : fa 0 = a := z a α
  have eb : fb 0 = b := z b β
  have ec : fc 0 = c := z c δ
  have dA := hS.hasDerivAt_A ha hb hc ea eb ec
  have dB := hS.swap12.hasDerivAt_A hb ha hc eb ea ec
  have dC := hS.swap23.swap12.hasDerivAt_A hc ha hb ec ea eb
  have pa := hS.sa; have pb := hS.sb; have pc := hS.sc
  have pA := hS.sA; have pB := hS.sB; have pC := hS.sC
  have du := hS.dual
  have s1 := hS.sine_law
  have s2 := hS.sine_law'
  have s3 := hS.swap12.sine_law'
  have dA' : HasDerivAt (fun t => ang (fa t) (fb t) (fc t))
      (π / 8 * rA c A B α β γ) 0 := by
    refine dA.congr_deriv ?_
    rw [rA, hδ, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (π / 8 * (α * sin B - β * (sin A * cos c) - γ * cos B)) * s3 -
      π / 8 * α * sin c * sin_sq_add_cos_sq B - π / 8 * β * sin c * du
  have dB' : HasDerivAt (fun t => ang (fb t) (fa t) (fc t))
      (π / 8 * rB a b c A B α β γ) 0 := by
    refine dB.congr_deriv ?_
    have e : sin b / sin a = sin B / sin A := by
      rw [div_eq_div_iff pa.ne' pA.ne']; linarith
    rw [rB, hδ, e, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    have e2 : sin B / sin A * cos A * sin A = sin B * cos A := by field_simp
    refine mul_right_cancel₀ pA.ne' ?_
    linear_combination (π / 8 * (β * sin A - α * (sin B * cos c) -
      γ * (sin B / sin A * cos A)) * sin A) * s2 -
      π / 8 * β * sin c * sin A * sin_sq_add_cos_sq A - π / 8 * α * sin c * sin A * du +
      π / 8 * γ * sin A * sin c * e2
  have dC' : HasDerivAt (fun t => ang (fc t) (fa t) (fb t)) (π / 8 * (γ / sin a)) 0 := by
    refine dC.congr_deriv ?_
    rw [hδ]; field_simp; ring
  have vA : ang (fa 0) (fb 0) (fc 0) = A := by rw [ea, eb, ec, ← hS.A_eq]
  have vB : ang (fb 0) (fa 0) (fc 0) = B := by rw [ea, eb, ec, ← hS.B_eq]
  have vC : ang (fc 0) (fa 0) (fb 0) = C := by rw [ea, eb, ec, ← hS.C_eq]
  have cud {f : ℝ → ℝ} {r : ℝ} (h : HasDerivAt f (π / 8 * r) 0) :
      HasDerivAt (fun t => cu (f t)) r 0 := by
    refine (h.div_const (π / 8)).congr_deriv ?_
    field_simp
  have cod {f : ℝ → ℝ} {r : ℝ} (hf : HasDerivAt f (π / 8 * r) 0) :
      HasDerivAt (fun t => cu (co side (f t))) (sgB side * r) 0 := by
    refine cud ?_
    cases side
    · simpa [co, sgB] using hf
    · simpa [co, sgB] using hf.const_sub π
  refine ⟨fun t => cu (fa t), fun t => cu (fb t), fun t => cu (co side (fc t)),
    fun t => cu (co side (ang (fa t) (fb t) (fc t))),
    fun t => cu (co side (ang (fb t) (fa t) (fc t))), fun t => cu (ang (fc t) (fa t) (fb t)),
    ⟨cud ha, cud hb, cod hc, cod dA', cod dB', cud dC'⟩,
    ⟨congrArg cu ea, congrArg cu eb, congrArg (fun t => cu (co side t)) ec,
      congrArg (fun t => cu (co side t)) vA, congrArg (fun t => cu (co side t)) vB,
      congrArg cu vC⟩, ?_⟩
  -- the triangle stays nondegenerate and on its surface
  have ev {f : ℝ → ℝ} {r u v : ℝ} (hf : HasDerivAt f r 0) (hu : u < f 0 ∧ f 0 < v) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), u < f t ∧ f t < v :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioo_mem_nhds hu.1 hu.2)
  have ev0 {f g : ℝ → ℝ} {r s : ℝ} (hf : HasDerivAt f r 0) (hg : HasDerivAt g s 0)
      (hu : f 0 < g 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < g t :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hu
  have E1 := (ev ha (by rw [ea]; exact ⟨hS.a0, hS.a1⟩)).and
    ((ev hb (by rw [eb]; exact ⟨hS.b0, hS.b1⟩)).and (ev hc (by rw [ec]; exact ⟨hS.c0, hS.c1⟩)))
  have E2 := (ev dA' (by rw [vA]; exact ⟨hS.A0, hS.A1⟩)).and
    ((ev dB' (by rw [vB]; exact ⟨hS.B0, hS.B1⟩)).and (ev dC' (by rw [vC]; exact ⟨hS.C0, hS.C1⟩)))
  have cst (u : ℝ) : HasDerivAt (fun _ : ℝ => u) 0 0 := hasDerivAt_const _ _
  have E3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), SideOf side (fc t) := by
    have := h.hs
    cases side
    · simp only [SideOf, Bool.false_eq_true, ite_false] at this ⊢
      exact ev0 hc (cst _) (by simpa only [ec] using this)
    · simp only [SideOf, ite_true] at this ⊢
      exact ev0 (cst _) hc (by simpa only [ec] using this)
  have E4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Shp side surf (fa t) (fb t) (fc t) := by
    obtain ⟨r1, r2, r3, r4⟩ := hr
    match surf, h.shp with
    | 0, ⟨h1, h2, h3⟩ =>
      have q1 := ev0 ha hb (by rwa [ea, eb])
      have q2 := ev0 hb (cst (π / 2)) (by simpa only [eb] using h2)
      have q3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), if side = true then fc t < π - fb t else fb t < fc t := by
        cases side
        · simp only [Bool.false_eq_true, ite_false] at h3 ⊢
          exact ev0 hb hc (by rwa [eb, ec])
        · simp only [ite_true] at h3 ⊢
          exact ev0 hc (hb.const_sub π) (by rwa [eb, ec])
      exact (q1.and (q2.and q3)).mono fun t h => h
    | 1, ⟨h1, h2⟩ =>
      have q2 := ev0 hb (cst (π / 2)) (by simpa only [eb] using h2)
      exact q2.mono fun t h => ⟨by rw [hfa, hfb]; simp only [h1, r1 rfl], h⟩
    | 2, ⟨h1, h2, h3, h4⟩ =>
      have q1 := ev0 ha hb (by rwa [ea, eb])
      have q2 := ev0 hb (cst (π / 2)) (by simpa only [eb] using h2)
      exact (q1.and q2).mono fun t h =>
        ⟨h.1, h.2, by rw [hfc, hfb]; simp only [h3, r2 rfl], h4⟩
    | 3, ⟨h1, h2, h3, h4⟩ =>
      have q1 := ev0 ha hb (by rwa [ea, eb])
      have q2 := ev0 hb (cst (π / 2)) (by simpa only [eb] using h2)
      exact (q1.and q2).mono fun t h =>
        ⟨h.1, h.2, by rw [hfc, hfb]; simp only [h3, r3 rfl]; ring, h4⟩
    | 4, ⟨h1, h2, h3⟩ =>
      have q1 := ev0 ha (cst (π / 2)) (by simpa only [ea] using h1)
      exact q1.mono fun t h => ⟨h, by rw [hfb]; simp only [h2, r4 rfl]; ring, h3⟩
  filter_upwards [E1, E2, E3, E4] with t ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ ⟨hA, hB, hC⟩ h3 h4
  have hT := sph_of_ang a0 a1 b0 b1 c0 c1 hA hB hC
  refine ⟨cellShp hT h4 h3, ?_⟩
  have hb4 : fb t ≤ π / 2 := by
    match surf, h4 with
    | 0, h => exact h.2.1.le
    | 1, h => exact h.2.le
    | 2, h => exact h.2.1.le
    | 3, h => exact h.2.1.le
    | 4, h => exact h.2.1.le
  have ha4 : fa t ≤ π / 2 := by
    match surf, h4 with
    | 0, h => linarith [h.1]
    | 1, h => linarith [h.1]
    | 2, h => linarith [h.1]
    | 3, h => linarith [h.1]
    | 4, h => exact h.1.le
  obtain ⟨x, y, z, hx, hy, hz, hd⟩ := exists_unit (side := side) hT ha4 hb4 (by
    cases side
    · simp only [SideOf, Bool.false_eq_true, ite_false] at h3 ⊢; exact h3.le
    · exact h3)
  have hm := h.min x y z hx hy hz
  rw [hd] at hm
  have h5 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 48000 / π by positivity)
  rw [triS_cell, triS_cell] at h5
  simp only [ea, eb, ec, ← hS.A_eq, ← hS.B_eq, ← hS.C_eq]
  linarith

/-- **Minimality contradicts a positive derivative**, surfaces `0, 2, 3`. -/
theorem Cand.flow {side : Bool} {surf : ℕ} {a b c A B C : ℝ} (h : Cand side surf a b c A B C)
    (hs : surf = 0 ∨ surf = 2 ∨ surf = 3)
    {α β γ δ : ℝ} (hδ : δ = α * cos B + β * cos A + γ * sin B) (hr : RateOn surf α β δ)
    {small : Prop} (hsm : small → cu a < 1 / 3)
    (hcert : ∀ p1 p2 p3 : Pc, Joint side surf small p1 p2 p3 →
      p1.In (cu b) (cu (co side c)) (cu (co side A)) →
      p2.In (cu a) (cu (co side c)) (cu (co side B)) → p3.In (cu a) (cu b) (cu C) →
      0 < 6000 * (α + β + sgB side * δ) +
        dpoly (fl p1.c) (cu b - p1.i) (cu (co side c) - p1.j) (cu (co side A) - p1.k) β
          (sgB side * δ) (sgB side * rA c A B α β γ) +
        dpoly (fl p2.c) (cu a - p2.i) (cu (co side c) - p2.j) (cu (co side B) - p2.k) α
          (sgB side * δ) (sgB side * rB a b c A B α β γ) +
        dpoly (fl p3.c) (cu a - p3.i) (cu b - p3.j) (cu C - p3.k) α β (γ / sin a)) : False := by
  obtain ⟨X, Y, Z, fA, fB, fC, ⟨dX, dY, dZ, dA, dB, dC⟩, ⟨eX, eY, eZ, eA, eB, eC⟩, hev⟩ :=
    h.path hδ hr
  have hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), small → X t ≤ 1 / 3 := by
    by_cases hs : small
    · have := (dX.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
        (gt_mem_nhds (show X 0 < 1 / 3 by rw [eX]; exact hsm hs))
      exact this.mono fun t h _ => h.le
    · exact .of_forall fun t h => absurd h hs
  refine flow_contra (J := Joint side surf small) dY dZ dA dX dZ dB dX dY dC
    (((dX.add dY).add dZ).const_mul 6000) ?_ ?_ (hev.mono fun t ht => ht.2)
  · filter_upwards [hev, hx] with t ⟨ht, _⟩ hx
    refine exists_joint hs ht.x0 (ht.xy ?_) ht.y4 ht.z4.le ht.s0 ht.s2 ht.s3 ht.sum hx
      ⟨ht.A0.1.le, ht.A0.2.le⟩ ⟨ht.B0.1.le, ht.B0.2.le⟩ ⟨ht.C0.1.le, ht.C0.2.le⟩
    rcases hs with rfl | rfl | rfl <;> norm_num
  · rw [eX, eY, eZ, eA, eB, eC]
    exact hcert

/-- Minimality contradicts a positive derivative, surface `a = b`. -/
theorem Cand.flow_one {side : Bool} {a b c A B C : ℝ} (h : Cand side 1 a b c A B C)
    {α γ δ : ℝ} (hδ : δ = α * cos B + α * cos A + γ * sin B)
    (hcert : ∀ p1 p3 : Pc, p3.i = p3.j → p3.m1 = false →
      p1.In (cu b) (cu (co side c)) (cu (co side A)) → p3.In (cu b) (cu b) (cu C) →
      0 < 6000 * (α + α + sgB side * δ) +
        2 * dpoly (fl p1.c) (cu b - p1.i) (cu (co side c) - p1.j) (cu (co side A) - p1.k) α
          (sgB side * δ) (sgB side * rA c A B α α γ) +
        dpoly (fl p3.c) (cu b - p3.i) (cu b - p3.j) (cu C - p3.k) α α (γ / sin a)) : False := by
  obtain ⟨X, Y, Z, fA, fB, fC, ⟨dX, dY, dZ, dA, dB, dC⟩, ⟨eX, eY, eZ, eA, eB, eC⟩, hev⟩ :=
    h.path hδ ⟨fun _ => rfl, by norm_num, by norm_num, by norm_num⟩
  have hab : a = b := h.shp.1
  have hAB : A = B := by rw [h.sph.A_eq, h.sph.B_eq, hab]
  refine flow_contra (J := fun p1 p2 p3 => p2 = p1 ∧ p3.i = p3.j ∧ p3.m1 = false)
    dY dZ dA dX dZ dB dX dY dC
    (((dX.add dY).add dZ).const_mul 6000) ?_ ?_ (hev.mono fun t ht => ht.2)
  · filter_upwards [hev] with t ⟨ht, _⟩
    obtain ⟨e1, e2⟩ := ht.s1 rfl
    obtain ⟨j, hj⟩ := exists_Cell (n := 4) (x := Y t) (by norm_num) (by linarith [ht.x0])
      (by push_cast; exact ht.y4)
    obtain ⟨l, hl⟩ := exists_Cell (n := 4) (x := Z t) (by norm_num) ht.z0.le
      (by push_cast; exact ht.z4.le)
    obtain ⟨p1, i1, -⟩ := exists_piece hj hl ht.A0.1.le ht.A0.2.le
    obtain ⟨p3, i3, c1, c2, c3⟩ := exists_piece_diag hj ht.C0.1.le ht.C0.2.le
    exact ⟨p1, p1, p3, ⟨rfl, by rw [c1, c2], c3⟩, i1, by rwa [e1, ← e2], by rwa [e1]⟩
  · rw [eX, eY, eZ, eA, eB, eC]
    rintro p1 p2 p3 ⟨h0, h1, h2⟩ i1 - i3
    rw [h0]
    rw [hab] at i3
    have hq := hcert p1 p3 h1 h2 i1 i3
    have e : rB a b c A B α α γ = rA c A B α α γ := by
      have := h.sph.sb
      rw [rA, rB, hab, hAB, div_self this.ne']; ring
    rw [← hAB, hab] at hq
    rw [e, ← hAB, hab]
    linarith

/-- Minimality contradicts a positive derivative, surface `b = π / 2`. -/
theorem Cand.flow_four {a b c A B C : ℝ} (h : Cand false 4 a b c A B C)
    {α γ δ : ℝ} (hδ : δ = α * cos B + 0 * cos A + γ * sin B)
    (hcert : ∀ p1 p2 p3 : Pc, p1.In (cu c) (cu b) (cu A) → p2.In (cu a) (cu c) (cu B) →
      p3.In (cu a) (cu b) (cu C) → 0 < 6000 * (α + 0 + δ) +
        dpoly (fl p1.c) (cu c - p1.i) (cu b - p1.j) (cu A - p1.k) δ 0 (rA c A B α 0 γ) +
        dpoly (fl p2.c) (cu a - p2.i) (cu c - p2.j) (cu B - p2.k) α δ (rB a b c A B α 0 γ) +
        dpoly (fl p3.c) (cu a - p3.i) (cu b - p3.j) (cu C - p3.k) α 0 (γ / sin a)) : False := by
  obtain ⟨X, Y, Z, fA, fB, fC, ⟨dX, dY, dZ, dA, dB, dC⟩, ⟨eX, eY, eZ, eA, eB, eC⟩, hev⟩ :=
    h.path hδ ⟨by norm_num, by norm_num, by norm_num, fun _ => rfl⟩
  simp only [sgB, Bool.cond_false, one_mul] at dZ dA dB
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 6000 * (X t + Y t + Z t) + 48000 / π *
      (cellK (Z t) (Y t) (fA t) + cellK (X t) (Z t) (fB t) + cellK (X t) (Y t) (fC t)) ≤
      6000 * (X 0 + Y 0 + Z 0) + 48000 / π *
        (cellK (Z 0) (Y 0) (fA 0) + cellK (X 0) (Z 0) (fB 0) + cellK (X 0) (Y 0) (fC 0)) :=
    hev.mono fun t ht => by rw [cellK_comm (Z t), cellK_comm (Z 0)]; exact ht.2
  refine flow_contra (J := fun _ _ _ => True) dZ dY dA dX dZ dB dX dY dC
    (((dX.add dY).add dZ).const_mul 6000) ?_ ?_ hev2
  · filter_upwards [hev] with t ⟨ht, _⟩
    have hxy := ht.xy (by norm_num)
    have x0 := ht.x0
    have y4 := ht.y4
    obtain ⟨i, hi⟩ := exists_Cell (n := 4) (x := X t) (by norm_num) x0.le
      (by push_cast; linarith)
    obtain ⟨j, hj⟩ := exists_Cell (n := 4) (x := Y t) (by norm_num) (by linarith)
      (by push_cast; exact ht.y4)
    obtain ⟨l, hl⟩ := exists_Cell (n := 4) (x := Z t) (by norm_num) ht.z0.le
      (by push_cast; exact ht.z4.le)
    obtain ⟨p1, i1, -⟩ := exists_piece hl hj ht.A0.1.le ht.A0.2.le
    obtain ⟨p2, i2, -⟩ := exists_piece hi hl ht.B0.1.le ht.B0.2.le
    obtain ⟨p3, i3, -⟩ := exists_piece hi hj ht.C0.1.le ht.C0.2.le
    exact ⟨p1, p2, p3, trivial, i1, i2, i3⟩
  · rw [eX, eY, eZ, eA, eB, eC]
    exact fun p1 p2 p3 _ i1 i2 i3 => hcert p1 p2 p3 i1 i2 i3

end FejesToth.Chk
