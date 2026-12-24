module

public import FejesToth.CertGeom

/-!
# Leaves with a kernel sum

* `val_false`: a positive lower bound of the deficit contradicts `Cand.neg`;
* `rates_sound`: the rates of a derivative leaf enclose the rates of a variation of the triangle;
* `der_false`: a positive derivative contradicts `Cand.min`.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

section Common

variable {lam side : Bool} {surf : ℕ} {a b c A B C : ℝ} {X : Box6}

/-- The box of the reflected triangle. -/
lemma Enc.box (E : Enc X a b c A B C) (h : Cand side surf a b c A B C) :
    BoxIn side X (cu a) (cu b) (cu (co side c)) (cu (co side A)) (cu (co side B)) (cu C) :=
  ⟨E.a, E.b, inW_rf E.c h.sph.c1, inW_rf E.A h.sph.A1, inW_rf E.B h.sph.B1, E.C⟩

/-- **Value leaves.** -/
theorem val_false (h : Cand side surf a b c A B C) (E : Enc X a b c A B C)
    (hk : pos (Int.add (total side surf X none none none) 51539607552000) = true) : False := by
  have T := pos_iff.1 hk
  rw [iadd_eq] at T
  have T' : (-51539607552000 : ℝ) < (total side surf X none none none : ℤ) := by
    exact_mod_cast (by omega : -51539607552000 < total side surf X none none none)
  have hb := E.box h
  have cs := cellShp h.sph h.shp h.hs
  have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 48000 / π by positivity) h.neg
  rw [triS_cell] at hn
  have y0 : 0 ≤ cu b := by rw [← cu_zero]; exact cu_le.2 h.sph.b0.le
  by_cases h1 : surf = 1
  · subst h1
    obtain ⟨e1, e2⟩ := cs.s1 rfl
    obtain ⟨j, hj⟩ := exists_Cell (n := 4) (x := cu b) (by norm_num) y0 (by exact_mod_cast cs.y4)
    obtain ⟨l, hl⟩ := exists_Cell (n := 4) (x := cu (co side c)) (by norm_num) cs.z0.le
      (by exact_mod_cast cs.z4.le)
    obtain ⟨p1, i1, -⟩ := exists_piece hj hl cs.A0.1.le cs.A0.2.le
    obtain ⟨p3, i3, c1, c2, c3⟩ := exists_piece_diag hj cs.C0.1.le cs.C0.2.le
    rw [e1] at hb
    have k := total_le_one (R1 := none) (R2 := none) (R3 := none) hb ⟨by rw [c1, c2], c3⟩
      (fun hs => by have := cs.sum hs; rwa [e1] at this) i1 i3
    have k1 := pieceV_none (F := ⟨0, 0, 0⟩) i1 hb.b.1 hb.c.1 hb.A.1
    have k3 := pieceV_none (F := ⟨0, 0, r3 side 1⟩) i3 hb.a.1 hb.b.1 hb.C.1
    have k' : ((total side 1 X none none none : ℤ) : ℝ) ≤
        2 * (pieceV none ⟨0, 0, 0⟩ X.b (rf side X.c) (rf side X.A) p1 : ℤ) +
          (pieceV none ⟨0, 0, r3 side 1⟩ X.a X.b X.C p3 : ℤ) := by exact_mod_cast k
    rw [← e2, e1] at hn
    linarith
  by_cases h4 : surf = 4
  · subst h4
    obtain ⟨hsd, g1, g2, g3⟩ := cs.s4 rfl
    subst hsd
    obtain ⟨i, hi⟩ := exists_Cell (n := 4) (x := cu a) (by norm_num) cs.x0.le
      (by push_cast; linarith [cs.xy h1, cs.y4])
    obtain ⟨j, hj⟩ := exists_Cell (n := 4) (x := cu b) (by norm_num) y0 (by exact_mod_cast cs.y4)
    obtain ⟨l, hl⟩ := exists_Cell (n := 4) (x := cu (co false c)) (by norm_num) cs.z0.le
      (by exact_mod_cast cs.z4.le)
    obtain ⟨p1, i1, -⟩ := exists_piece hl hj cs.A0.1.le cs.A0.2.le
    obtain ⟨p2, i2, -⟩ := exists_piece hi hl cs.B0.1.le cs.B0.2.le
    obtain ⟨p3, i3, -⟩ := exists_piece hi hj cs.C0.1.le cs.C0.2.le
    have k := total_le_four (R1 := none) (R2 := none) (R3 := none) hb g1 (cs.xy h1) g2 g3 i1 i2 i3
    have hc : InW X.c (cu (co false c)) := hb.c
    have hA : InW X.A (cu (co false A)) := hb.A
    have hB : InW X.B (cu (co false B)) := hb.B
    have k1 := pieceV_none (F := ⟨0, 0, 0⟩) i1 hc.1 hb.b.1 hA.1
    have k2 := pieceV_none (F := ⟨0, 0, 1⟩) i2 hb.a.1 hc.1 hB.1
    have k3 := pieceV_none (F := ⟨0, 0, 1⟩) i3 hb.a.1 hb.b.1 hb.C.1
    have k' : ((total false 4 X none none none : ℤ) : ℝ) ≤
        (pieceV none ⟨0, 0, 0⟩ X.c X.b X.A p1 : ℤ) + (pieceV none ⟨0, 0, 1⟩ X.a X.c X.B p2 : ℤ) +
          (pieceV none ⟨0, 0, 1⟩ X.a X.b X.C p3 : ℤ) := by exact_mod_cast k
    rw [cellK_comm (cu b) (cu (co false c))] at hn
    linarith
  · have hs : surf = 0 ∨ surf = 2 ∨ surf = 3 := by have := h.cases; omega
    obtain ⟨p1, p2, p3, J, i1, i2, i3⟩ := exists_joint (small := X.a.hi ≤ 341) hs cs.x0 (cs.xy h1)
      cs.y4 cs.z4.le cs.s0 cs.s2 cs.s3 cs.sum (fun hsm => by
        have h5 := hb.a.1.2
        have h6 : (X.a.hi : ℝ) ≤ 341 := by exact_mod_cast hsm
        linarith) ⟨cs.A0.1.le, cs.A0.2.le⟩ ⟨cs.B0.1.le, cs.B0.2.le⟩ ⟨cs.C0.1.le, cs.C0.2.le⟩
    have k := total_le (R1 := none) (R2 := none) (R3 := none) hb hs J i1 i2 i3
    have k1 := pieceV_none (F := ⟨0, 0, 0⟩) i1 hb.b.1 hb.c.1 hb.A.1
    have k2 := pieceV_none (F := ⟨0, 0, r2 side surf⟩) i2 hb.a.1 hb.c.1 hb.B.1
    have k3 := pieceV_none (F := ⟨0, 0, r3 side surf⟩) i3 hb.a.1 hb.b.1 hb.C.1
    have k' : ((total side surf X none none none : ℤ) : ℝ) ≤
        (pieceV none ⟨0, 0, 0⟩ X.b (rf side X.c) (rf side X.A) p1 : ℤ) +
          (pieceV none ⟨0, 0, r2 side surf⟩ X.a (rf side X.c) (rf side X.B) p2 : ℤ) +
            (pieceV none ⟨0, 0, r3 side surf⟩ X.a X.b X.C p3 : ℤ) := by exact_mod_cast k
    linarith

/-! ### Rates -/

/-- The numbers enclosed by the rates of a derivative leaf. -/
structure RtS (side : Bool) (surf : ℕ) (X : Box6) (R : Rt) (a b c A B α β γ δ : ℝ) : Prop where
  mα : InI R.α α
  mβ : InI R.β β
  dc : InI R.dc δ
  e : δ = α * cos B + β * cos A + γ * sin B
  on : RateOn surf α β δ
  dA : InI R.dA ((if Nat.blt X.b.hi 512 = true then cu b else 1) * rA c A B α β γ)
  dB : InI R.dB ((if Nat.blt X.a.hi 512 = true then cu a else 1) * rB a b c A B α β γ)
  dC : InI R.dC ((if Nat.blt X.a.hi 512 = true then cu a else 1) * (γ / sin a))

lemma blt_iff {m n : ℕ} : Nat.blt m n = true ↔ m < n := by simp [Nat.blt]

/-- The rate `γ` of a derivative leaf. -/
def gmG (surf : ℕ) (X : Box6) (q : ℕ) : Iv :=
  bif Nat.beq surf 2 then
    (((ofI (Int.subNatNat (q >>> 119 % 128) 32)).mul (one.sub (cosG X.A))).sub
      ((ofI (Int.subNatNat (q >>> 112 % 128) 32)).mul (cosG X.B))).div (sinG X.B)
  else ofI (Int.subNatNat (q >>> 126 % 128) 32)

/-- Rates of the sides. -/
lemma sides_sound (h : Cand side surf a b c A B C) (h1 : InI (cosG X.A) (cos A))
    (h2 : InI (sinG X.B) (sin B)) (h3 : InI (cosG X.B) (cos B)) (lam : Bool) (Sa Sb N sC : Iv)
    (q : ℕ) (k1 : surf = 2 → pos (sinG X.B).lo = true)
    (k2 : surf = 3 → pos (one.add (cosG X.A)).lo = true) :
    ∃ α β γ δ : ℝ, InI (rts lam surf X Sa Sb N sC q).α α ∧ InI (rts lam surf X Sa Sb N sC q).β β ∧
      InI (gmG surf X q) γ ∧ InI (rts lam surf X Sa Sb N sC q).dc δ ∧
        δ = α * cos B + β * cos A + γ * sin B ∧ RateOn surf α β δ := by
  have hB := h.sph.sB.ne'
  have hA : 1 + cos A ≠ 0 := by linarith [h.cos_A_pos]
  have m0 := inI_ofI (Int.subNatNat (q >>> 112 % 128) 32)
  have m1 := inI_ofI (Int.subNatNat (q >>> 119 % 128) 32)
  have m2 := inI_ofI (Int.subNatNat (q >>> 126 % 128) 32)
  generalize hn0 : ((Int.subNatNat (q >>> 112 % 128) 32 : ℤ) : ℝ) = n0 at m0
  generalize hn1 : ((Int.subNatNat (q >>> 119 % 128) 32 : ℤ) : ℝ) = n1 at m1
  generalize hn2 : ((Int.subNatNat (q >>> 126 % 128) 32 : ℤ) : ℝ) = n2 at m2
  refine ⟨n0, ?_⟩
  rcases h.cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨n1, n2, _, m0, m1, m2, ((m0.mul h3).add (m1.mul h1)).add (m2.mul h2), rfl,
      by norm_num [RateOn]⟩
  · exact ⟨n0, n2, _, m0, m0, m2, ((m0.mul h3).add (m0.mul h1)).add (m2.mul h2), rfl,
      by norm_num [RateOn]⟩
  · refine ⟨n1, (n1 * (1 - cos A) - n0 * cos B) / sin B, n1, m0, m1,
      ((m1.mul (inI_one.sub h1)).sub (m0.mul h3)).div h2 (k1 rfl), m1, ?_, by norm_num [RateOn]⟩
    field_simp; ring
  · have q := (((m0.mul h3).add (m2.mul h2)).div (inI_one.add h1) (k2 rfl)).neg
    refine ⟨_, n2, _, m0, q, m2, q.neg, ?_, by norm_num [RateOn]⟩
    field_simp; ring
  · exact ⟨0, n2, _, m0, inI_zero, m2, ((m0.mul h3).add (inI_zero.mul h1)).add (m2.mul h2), rfl,
      by norm_num [RateOn]⟩

private lemma cond_iv {t : Bool} {I J : Iv} {x y : ℝ} (h1 : t = true → InI I x)
    (h2 : t = false → InI J y) : InI (bif t then I else J) (if t = true then x else y) := by
  cases t
  · exact h2 rfl
  · exact h1 rfl

theorem rates_sound (h : Cand side surf a b c A B C) (E : Enc X a b c A B C) {Sa Sb : Iv}
    (S : Scal lam a b (scl lam b) Sa Sb) (q : ℕ)
    (hk : kd lam surf X Sa (nG (cosG X.a) (cosG X.b) Sa Sb (cosG X.C)) (sinG X.C) = true) :
    ∃ α β γ δ : ℝ, RtS side surf X (rts lam surf X Sa Sb
      (nG (cosG X.a) (cosG X.b) Sa Sb (cosG X.C)) (sinG X.C) q) a b c A B α β γ δ := by
  have hs := h.sph
  have Ga := E.a.g hs.a1.le
  have Gb := E.b.g hs.b1.le
  have Gc := E.c.g hs.c1.le
  have GA := E.A.g hs.A1.le
  have GB := E.B.g hs.B1.le
  have GC := E.C.g hs.C1.le
  simp only [kd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff,
    blt_iff] at hk
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := hk
  obtain ⟨α, β, γ, δ, mα, mβ, mγ, mδ, e, on⟩ := sides_sound h (cosG_sound GA) (sinG_sound GB)
    (cosG_sound GB) lam Sa Sb (nG (cosG X.a) (cosG X.b) Sa Sb (cosG X.C)) (sinG X.C) q
    (fun h => d1.resolve_left (not_not_intro h)) (fun h => d2.resolve_left (not_not_intro h))
  obtain ⟨R, hR⟩ : ∃ R, R = rts lam surf X Sa Sb
    (nG (cosG X.a) (cosG X.b) Sa Sb (cosG X.C)) (sinG X.C) q := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Iv, G = gmG surf X q := ⟨_, rfl⟩
  rw [← hR] at mα mβ mδ
  rw [← hG] at mγ
  have s0 := S.s0
  have pa := hs.sa
  have pb := hs.sb
  have pc := hs.sc
  -- the numerators
  have nA := ((mα.mul (sinG_sound GB)).sub (mβ.mul ((sinG_sound GA).mul (cosG_sound Gc)))).sub
    (mγ.mul (cosG_sound GB))
  have nB := (mβ.mul (sinG_sound GA)).sub (mα.mul ((sinG_sound GB).mul (cosG_sound Gc)))
  -- the scaled sine of `c`
  obtain ⟨Sc, hSc⟩ : ∃ Sc : Iv, Sc = bif lam then
    ((nG (cosG X.a) (cosG X.b) Sa Sb (cosG X.C)).mul (cosG X.A)).add
      ((Sa.mul (sinG X.C)).mul (sinG X.A)) else sinG X.c := ⟨_, rfl⟩
  have mc : InI Sc (sin c / scl lam b) := by
    rw [hSc]
    cases lam
    · simp only [scl, Bool.cond_false, div_one]; exact sinG_sound Gc
    · rw [Bool.cond_true]
      have m := ((nG_sound (cosG_sound Ga) (cosG_sound Gb) S.ha S.hb (cosG_sound GC)).mul
        (cosG_sound GA)).add ((S.ha.mul (sinG_sound GC)).mul (sinG_sound GA))
      have e : (sin b / scl true b * cos a - cos b * (sin a / scl true b * cos C)) * cos A +
          sin a / scl true b * sin C * sin A = sin c / scl true b := by
        have e1 := hs.five
        have e2 := hs.sine_law'
        have e3 := sin_sq_add_cos_sq A
        field_simp
        linear_combination -cos A * e1 - sin A * e2 + sin c * e3
      rwa [e] at m
  have d4 : pos Sc.lo = true := by rw [hSc]; exact d4
  have rab {u : ℝ} : u / scl lam b / (sin c / scl lam b) = u / sin c := by field_simp
  have ra : InI (capOne (Sa.div Sc)) (sin a / sin c) := by
    have m := S.ha.div mc d4
    rw [rab] at m
    exact m.capOne ((div_le_one pc).2 h.sin_a_le)
  obtain ⟨rb, hrb⟩ : ∃ rb : Iv, rb = bif Nat.beq surf 4 then Sb.div Sc else capOne (Sb.div Sc) :=
    ⟨_, rfl⟩
  have mb : InI rb (sin b / sin c) := by
    have m := S.hb.div mc d4
    rw [rab] at m
    rw [hrb]
    cases h4 : Nat.beq surf 4
    · refine m.capOne ((div_le_one pc).2 (h.sin_b_le fun h => ?_))
      rw [beq_iff.2 h] at h4; cases h4
    · exact m
  have pc' : ¬(X.a.hi < 512 ∧ X.b.hi < 512) → pos (sinG X.c).lo = true := d3.resolve_left
  refine ⟨α, β, γ, δ, ?_⟩
  rw [← hR]
  refine ⟨mα, mβ, mδ, e, on, ?_, ?_, ?_⟩
  · have eR : R.dA = bif Nat.blt X.b.hi 512 then (xs X.b).mul (rb.mul
        (((R.α.mul (sinG X.B)).sub (R.β.mul ((sinG X.A).mul (cosG X.c)))).sub (G.mul (cosG X.B))))
      else (((R.α.mul (sinG X.B)).sub (R.β.mul ((sinG X.A).mul (cosG X.c)))).sub
        (G.mul (cosG X.B))).div (sinG X.c) := by rw [hR, hG, hrb, hSc]; rfl
    rw [eR, ite_mul, one_mul]
    refine cond_iv (fun h1 => ?_) (fun h1 => ?_)
    · have h2 := blt_iff.1 h1
      have m := (xs_sound Gb hs.b0 (by omega)).mul (mb.mul nA)
      refine (congrArg _ ?_).mp m
      rw [rA, cu]; field_simp
    · refine nA.div (sinG_sound Gc) (pc' fun h2 => ?_)
      rw [blt_iff.2 h2.2] at h1; cases h1
  · have eR : R.dB = bif Nat.blt X.a.hi 512 then (xs X.a).mul (((capOne (Sa.div Sc)).mul
        ((R.β.mul (sinG X.A)).sub (R.α.mul ((sinG X.B).mul (cosG X.c))))).sub
          (G.mul (rb.mul (cosG X.A))))
      else (((R.β.mul (sinG X.A)).sub (R.α.mul ((sinG X.B).mul (cosG X.c)))).sub
        (G.mul ((Sb.div Sa).mul (cosG X.A)))).div (sinG X.c) := by rw [hR, hG, hrb, hSc]; rfl
    rw [eR, ite_mul, one_mul]
    refine cond_iv (fun h1 => ?_) (fun h1 => ?_)
    · have h2 := blt_iff.1 h1
      have m := (xs_sound Ga hs.a0 (by omega)).mul
        ((ra.mul nB).sub (mγ.mul (mb.mul (cosG_sound GA))))
      refine (congrArg _ ?_).mp m
      rw [rB, cu]; field_simp
    · have h2 : ¬X.a.hi < 512 := fun h2 => by rw [blt_iff.2 h2] at h1; cases h1
      obtain ⟨-, d6⟩ := d5.resolve_left h2
      have m := S.hb.div S.ha d6
      have e : sin b / scl lam b / (sin a / scl lam b) = sin b / sin a := by field_simp
      rw [e] at m
      exact (nB.sub (mγ.mul (m.mul (cosG_sound GA)))).div (sinG_sound Gc) (pc' fun h => h2 h.1)
  · have eR : R.dC = bif Nat.blt X.a.hi 512 then G.mul (xs X.a) else G.div (sinG X.a) := by
      rw [hR, hG]; rfl
    rw [eR, ite_mul, one_mul]
    refine cond_iv (fun h1 => ?_) (fun h1 => ?_)
    · have h2 := blt_iff.1 h1
      have m := mγ.mul (xs_sound Ga hs.a0 (by omega))
      refine (congrArg _ ?_).mp m
      rw [cu]; field_simp
    · have h2 : ¬X.a.hi < 512 := fun h2 => by rw [blt_iff.2 h2] at h1; cases h1
      exact mγ.div (sinG_sound Ga) (d5.resolve_left h2).1

/-! ### Derivative leaves -/

lemma sI_sound {I : Iv} {x : ℝ} (h : InI I x) : InI (sI side I) (sgB side * x) := by
  cases side
  · simpa [sI, sgB] using h
  · simpa [sI, sgB] using h.neg

/-- A rate with the flag for a small first side. -/
lemma rate_sound {Y : Gv} {t dx dy dd : ℝ} {Dx Dy D : Iv} (hY : InL Y (cu t)) (h0 : 0 < t)
    (h1 : InI Dx dx) (h2 : InI Dy dy)
    (h3 : InI D ((if Nat.blt Y.hi 512 = true then cu t else 1) * dd)) :
    Rate.Sound ⟨Nat.blt Y.hi 512, Dx, Dy, D⟩ (cu t) dx dy dd := by
  refine ⟨h1, h2, ?_⟩
  cases h4 : Nat.blt Y.hi 512
  · simpa [h4] using h3
  · have h5 : (Y.hi : ℝ) ≤ 511 := by exact_mod_cast Nat.lt_succ_iff.1 (blt_iff.1 h4)
    simp only [ite_true]
    refine ⟨by rw [← cu_zero]; exact cu_lt.2 h0, by linarith [hY.2], by simpa [h4] using h3⟩

private lemma finish {T L V1 V2 V3 : ℤ} {l d1 d2 d3 : ℝ} (hk : 0 < T + 6000 * L * 1048576)
    (hT : T ≤ V1 + V2 + V3) (hL : (L : ℝ) ≤ l * 1073741824)
    (h1 : (V1 : ℝ) ≤ 1125899906842624 * d1) (h2 : (V2 : ℝ) ≤ 1125899906842624 * d2)
    (h3 : (V3 : ℝ) ≤ 1125899906842624 * d3) : 0 < 6000 * l + d1 + d2 + d3 := by
  have hk' : (0 : ℝ) < T + 6000 * L * 1048576 := by exact_mod_cast hk
  have hT' : (T : ℝ) ≤ V1 + V2 + V3 := by exact_mod_cast hT
  linarith

/-- **Derivative leaves.** -/
theorem der_false (h : Cand side surf a b c A B C) (E : Enc X a b c A B C) {R : Rt}
    {α β γ δ : ℝ} (Q : RtS side surf X R a b c A B α β γ δ) (hb4 : surf = 4 → 512 ≤ X.b.hi)
    (hk : kD side surf X R = true) : False := by
  have hb := E.box h
  have cs := cellShp h.sph h.shp h.hs
  have hs := h.sph
  have mc := sI_sound (side := side) Q.dc
  have mA : InI (sI side R.dA) ((if Nat.blt X.b.hi 512 = true then cu b else 1) *
      (sgB side * rA c A B α β γ)) := by
    have := sI_sound (side := side) Q.dA
    rwa [mul_left_comm] at this
  have mB : InI (sI side R.dB) ((if Nat.blt X.a.hi 512 = true then cu a else 1) *
      (sgB side * rB a b c A B α β γ)) := by
    have := sI_sound (side := side) Q.dB
    rwa [mul_left_comm] at this
  have hL := (inI_iff.1 ((Q.mα.add Q.mβ).add mc)).1
  have S1 := rate_sound hb.b.1 hs.b0 Q.mβ mc mA
  have S2 := rate_sound hb.a.1 hs.a0 Q.mα mc mB
  have S3 := rate_sound hb.a.1 hs.a0 Q.mα Q.mβ Q.dC
  have hk := pos_iff.1 hk
  by_cases h1 : surf = 1
  · subst h1
    have hαβ := Q.on.1 rfl
    subst hαβ
    obtain ⟨e1, e2⟩ := cs.s1 rfl
    refine h.flow_one Q.e fun p1 p3 g1 g2 i1 i3 => ?_
    rw [e1] at hb S3
    have T := total_le_one (R1 := some ⟨Nat.blt X.b.hi 512, R.β, sI side R.dc, sI side R.dA⟩)
      (R2 := some ⟨Nat.blt X.a.hi 512, R.α, sI side R.dc, sI side R.dB⟩)
      (R3 := some ⟨Nat.blt X.a.hi 512, R.α, R.β, R.dC⟩) hb ⟨g1, g2⟩
      (fun hs => by have := cs.sum hs; rwa [e1] at this) i1 i3
    have V1 := pieceV_some (F := ⟨0, 0, 0⟩) i1 hb.b.1 hb.c.1 hb.A.1 S1 (by norm_num)
    have V3 := pieceV_some (F := ⟨0, 0, r3 side 1⟩) i3 hb.a.1 hb.b.1 hb.C.1 S3
      (by cases side <;> norm_num [r3])
    have := finish hk (T.trans_eq (by rw [two_mul])) hL V1 V1 V3
    linarith
  by_cases h4 : surf = 4
  · subst h4
    have hβ := Q.on.2.2.2 rfl
    subst hβ
    have hsd := h.side_four
    subst hsd
    obtain ⟨-, g1, g2, g3⟩ := cs.s4 rfl
    refine h.flow_four Q.e fun p1 p2 p3 i1 i2 i3 => ?_
    have h5 : Nat.blt X.b.hi 512 = false := by
      rw [← Bool.not_eq_true, blt_iff]; have := hb4 rfl; omega
    have S1' : Rate.Sound ⟨false, sI false R.dc, ⟨0, 0⟩, sI false R.dA⟩ (cu c) (sgB false * δ) 0
        (sgB false * rA c A B α 0 γ) := by
      refine ⟨mc, inI_zero, ?_⟩
      simpa [h5] using mA
    have T := total_le_four (R1 := some ⟨false, sI false R.dc, ⟨0, 0⟩, sI false R.dA⟩)
      (R2 := some ⟨Nat.blt X.a.hi 512, R.α, sI false R.dc, sI false R.dB⟩)
      (R3 := some ⟨Nat.blt X.a.hi 512, R.α, R.β, R.dC⟩) hb g1 (cs.xy h1) g2 g3 i1 i2 i3
    have hc : InW X.c (cu c) := hb.c
    have hA : InW X.A (cu A) := hb.A
    have hB : InW X.B (cu B) := hb.B
    have V1 := pieceV_some (F := ⟨0, 0, 0⟩) i1 hc.1 hb.b.1 hA.1 S1' (by norm_num)
    have V2 := pieceV_some (F := ⟨0, 0, 1⟩) i2 hb.a.1 hc.1 hB.1 S2 (by norm_num)
    have V3 := pieceV_some (F := ⟨0, 0, 1⟩) i3 hb.a.1 hb.b.1 hb.C.1 S3 (by norm_num)
    have := finish hk T hL V1 V2 V3
    simpa only [sgB, Bool.cond_false, one_mul] using this
  · have hsf : surf = 0 ∨ surf = 2 ∨ surf = 3 := by have := h.cases; omega
    refine h.flow hsf Q.e Q.on (small := X.a.hi ≤ 341) (fun hsm => by
      have h5 := hb.a.1.2
      have h6 : (X.a.hi : ℝ) ≤ 341 := by exact_mod_cast hsm
      linarith) fun p1 p2 p3 J i1 i2 i3 => ?_
    have e4 : Nat.beq surf 4 = false := by rcases hsf with rfl | rfl | rfl <;> rfl
    rw [e4, Bool.cond_false] at hk
    have T := total_le (R1 := some ⟨Nat.blt X.b.hi 512, R.β, sI side R.dc, sI side R.dA⟩)
      (R2 := some ⟨Nat.blt X.a.hi 512, R.α, sI side R.dc, sI side R.dB⟩)
      (R3 := some ⟨Nat.blt X.a.hi 512, R.α, R.β, R.dC⟩) hb hsf J i1 i2 i3
    have V1 := pieceV_some (F := ⟨0, 0, 0⟩) i1 hb.b.1 hb.c.1 hb.A.1 S1 (by norm_num)
    have V2 := pieceV_some (F := ⟨0, 0, r2 side surf⟩) i2 hb.a.1 hb.c.1 hb.B.1 S2 (by
      intro hr
      cases side
      · simp [r2, e4] at hr
      · exact cs.sum2 rfl h1)
    have V3 := pieceV_some (F := ⟨0, 0, r3 side surf⟩) i3 hb.a.1 hb.b.1 hb.C.1 S3
      (by cases side <;> simp [r3, e4])
    exact finish hk T hL V1 V2 V3

end Common

end FejesToth.Chk
