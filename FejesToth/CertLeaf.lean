module

public import FejesToth.CertCand

/-!
# The parts of a leaf of the box checker

`leaf` is split into named parts, `leaf_eq`; each part is proved sound separately.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

/-! ### The parts -/

/-- Range of `a`. -/
def aG (lam : Bool) (surf : ℕ) (P B : Gv) (q : ℕ) : Gv :=
  bif lam then (bif Nat.beq surf 1 then B else ⟨hn q 6, hn q 7⟩) else P
/-- Range of `b`. -/
def bG (surf : ℕ) (B : Gv) (q : ℕ) : Gv := bif Nat.beq surf 3 then ⟨hn q 6, hn q 7⟩ else B
/-- Range of `C`. -/
def CG (surf : ℕ) (C0 : Gv) (q : ℕ) : Gv := bif Nat.beq surf 2 then ⟨hn q 2, hn q 3⟩ else C0
/-- Range of `A`. -/
def AG (q : ℕ) : Gv := ⟨hn q 0, hn q 1⟩
/-- Range of `B`. -/
def BG (surf q : ℕ) : Gv := bif Nat.beq surf 1 then AG q else ⟨hn q 2, hn q 3⟩
/-- Range of `c`. -/
def cG (surf : ℕ) (b : Gv) (q : ℕ) : Gv :=
  match surf with | 2 => b | 3 => refl b | _ => ⟨hn q 4, hn q 5⟩
/-- Scaled sine of `a`. -/
def SaG (lam : Bool) (P a : Gv) : Iv :=
  bif lam then ⟨Int.ofNat (P.lo * 1048576), Int.ofNat (P.hi * 1048576)⟩ else sinG a
/-- Scaled sine of `b`. -/
def SbG (lam : Bool) (b : Gv) : Iv := bif lam then one else sinG b
/-- Enclosure of `cos c`. -/
def csG (a b C : Gv) : Iv :=
  ((cosG a).mul (cosG b)).add ((sinG a).mul ((sinG b).mul (cosG C)))
/-- Enclosure of the scaled `sin c cos A`. -/
def nG (ca cb Sa Sb cC : Iv) : Iv := (Sb.mul ca).sub (cb.mul (Sa.mul cC))

/-- Frame or cluster. -/
def k3 (lam side : Bool) (surf : ℕ) (a b C : Gv) : Bool :=
  (bif Nat.beq surf 1 then Nat.ble 3994 b.lo else !lam && Nat.ble 3994 a.lo) ||
    (Nat.ble a.hi 417 && (match surf with
      | 0 => !side && !lam && Nat.ble 3679 b.lo && Nat.ble C.hi 4433
      | 2 => !lam && Nat.ble 3679 b.lo
      | 4 => pos (Int.sub 161061273 (cosG C).hi)
      | _ => false))

/-- Infeasible box. -/
def k0 (lam side : Bool) (surf : ℕ) (a b C : Gv) (Sa Sb : Iv) : Bool :=
  !lam && (Nat.beq surf 0 || Nat.beq surf 2) && Nat.ble b.hi a.lo ||
    !lam && Nat.beq surf 3 && Nat.ble 4096 a.lo ||
    (Nat.beq surf 1 || !lam && (Nat.beq surf 0 || Nat.beq surf 4)) &&
      ((Nat.ble surf 1 && (bif side then nonneg (csG a b C).lo else
          nonneg (Int.neg (csG a b C).hi))) ||
      (Nat.ble surf 1 && (pos (Int.sub (csG a b C).lo (cosG b).hi) ||
        pos (Int.sub (Int.neg (cosG b).hi) (csG a b C).hi))) ||
      Nat.beq surf 4 && pos (Int.sub (csG a b C).lo (cosG a).hi) ||
      pos (Int.neg (nG (cosG a) (cosG b) Sa Sb (cosG C)).hi) ||
      (!Nat.beq surf 4 && pos (Int.neg (nG (cosG b) (cosG a) Sb Sa (cosG C)).hi)))

/-- Check of the range of `A`. -/
def kA (lam : Bool) (a A : Gv) (Sa Sb ca cb cC sC : Iv) : Bool :=
  let SL := bif lam then ⟨Sa.lo, Sa.lo⟩ else sinG (pt a.lo)
  let SH := bif lam then ⟨Sa.hi, Sa.hi⟩ else sinG (pt a.hi)
  let caL := bif lam then ca else cosG (pt a.lo)
  let caH := bif lam then ca else cosG (pt a.hi)
  (Nat.beq A.lo 0 || below A.lo (nG caL cb SL Sb cC) (SL.mul sC)) &&
    (Nat.beq A.hi 4096 || above A.hi (nG caH cb SH Sb cC) (SH.mul sC))

/-- Check of the range of `B`, or of `C` on the surface `c = b`. -/
def kB (lam : Bool) (surf : ℕ) (b Bh C : Gv) (Sa Sb ca cb cC sC : Iv) : Bool :=
  bif Nat.beq surf 1 then true else
    bif Nat.beq surf 2 then
      (Nat.beq C.lo 2730 ||
          pos (((cosG (pt C.lo)).mul ((one.add ca).mul Sb)).sub (Sa.mul cb)).lo) &&
        (Nat.beq C.hi 4096 || pos ((Sa.mul cb).sub ((cosG (pt C.hi)).mul ((one.add ca).mul Sb))).lo)
    else
      let bL := bif lam then b else pt b.lo; let bH := bif lam then b else pt b.hi
      let SbL := bif lam then one else sinG bL; let SbH := bif lam then one else sinG bH
      (Nat.beq Bh.lo 0 || (Nat.beq surf 4 && Nat.beq Bh.lo 4096) ||
        below Bh.lo (nG (cosG bL) ca SbL Sa cC) (SbL.mul sC)) &&
      ((!Nat.beq surf 4 && Nat.beq Bh.hi 4096) || Nat.beq Bh.hi 8192 ||
        above Bh.hi (nG (cosG bH) ca SbH Sa cC) (SbH.mul sC))

/-- Check of the range of `b` on the surface `c = π - b`, or of `a` for a small box. -/
def ke (lam : Bool) (surf : ℕ) (a b : Gv) (Sa ca sa sb cC : Iv) : Bool :=
  bif Nat.beq surf 3 then
    (Nat.beq b.hi 4096 || pos (((sinG (pt b.hi)).mul (sa.mul cC.neg)).sub
      ((cosG (pt b.hi)).mul (one.add ca))).lo) &&
      pos (((cosG (pt b.lo)).mul (one.add ca)).sub ((sinG (pt b.lo)).mul (sa.mul cC.neg))).lo
  else bif lam && !Nat.beq surf 1 then
    Nat.ble a.lo a.hi && Nat.ble a.hi 4096 && pos ((sinG (pt a.hi)).sub (Sa.mul sb)).lo &&
      (Nat.beq a.lo 0 || pos ((Sa.mul sb).sub (sinG (pt a.lo))).lo)
  else true

/-- Check of the range of `c`. -/
def kc (side : Bool) (surf : ℕ) (a b c : Gv) (cs : Iv) : Bool :=
  bif Nat.beq surf 2 || Nat.beq surf 3 then true else
    let t := bif Nat.beq surf 1 then 1 else 0
    (Nat.ble c.lo (bif Nat.beq surf 4 then a.lo - 1 else bif side then 4096 else b.lo - t) ||
      pos ((cosG (pt c.lo)).sub cs).lo) &&
    (Nat.ble (bif side then 8192 - b.lo + t else 4096) c.hi || pos (cs.sub (cosG (pt c.hi))).lo)

/-- The rates of a derivative leaf. -/
structure Rt where
  α : Iv
  β : Iv
  γ : Iv
  dc : Iv
  dA : Iv
  dB : Iv
  dC : Iv

/-- The rates of a derivative leaf. -/
def rts (lam : Bool) (surf : ℕ) (X : Box6) (Sa Sb N sC : Iv) (q : ℕ) : Rt :=
  let sA := sinG X.A; let cA := cosG X.A; let sB := sinG X.B; let cB := cosG X.B
  let cc := cosG X.c; let sc := sinG X.c
  let α := ofI (Int.subNatNat (q >>> 112 % 128) 32)
  let g1 := ofI (Int.subNatNat (q >>> 119 % 128) 32)
  let g2 := ofI (Int.subNatNat (q >>> 126 % 128) 32)
  let γ := bif Nat.beq surf 2 then ((g1.mul (one.sub cA)).sub (α.mul cB)).div sB else g2
  let β := match surf with
    | 1 => α | 3 => (((α.mul cB).add (γ.mul sB)).div (one.add cA)).neg | 4 => ⟨0, 0⟩ | _ => g1
  let dc := match surf with
    | 2 => β | 3 => β.neg | _ => ((α.mul cB).add (β.mul cA)).add (γ.mul sB)
  let nA := ((α.mul sB).sub (β.mul (sA.mul cc))).sub (γ.mul cB)
  let nB := (β.mul sA).sub (α.mul (sB.mul cc))
  let Sc := bif lam then (N.mul cA).add ((Sa.mul sC).mul sA) else sc
  let qa := Nat.blt X.a.hi 512; let qb := Nat.blt X.b.hi 512
  let rb := bif Nat.beq surf 4 then Sb.div Sc else capOne (Sb.div Sc)
  ⟨α, β, γ, dc, bif qb then (xs X.b).mul (rb.mul nA) else nA.div sc,
    bif qa then (xs X.a).mul (((capOne (Sa.div Sc)).mul nB).sub (γ.mul (rb.mul cA))) else
      (nB.sub (γ.mul ((Sb.div Sa).mul cA))).div sc,
    bif qa then γ.mul (xs X.a) else γ.div (sinG X.a)⟩

/-- The denominators are positive. -/
def kd (lam : Bool) (surf : ℕ) (X : Box6) (Sa N sC : Iv) : Bool :=
  let qa := Nat.blt X.a.hi 512; let qb := Nat.blt X.b.hi 512
  let Sc := bif lam then (N.mul (cosG X.A)).add ((Sa.mul sC).mul (sinG X.A)) else sinG X.c
  (!Nat.beq surf 2 || pos (sinG X.B).lo) && (!Nat.beq surf 3 || pos (one.add (cosG X.A)).lo) &&
    ((qa && qb) || pos (sinG X.c).lo) && pos Sc.lo && (qa || (pos (sinG X.a).lo && pos Sa.lo))

/-- Negation if the sign is `-1`. -/
def sI (side : Bool) (I : Iv) : Iv := bif side then I.neg else I

/-- The derivative check. -/
def kD (side : Bool) (surf : ℕ) (X : Box6) (R : Rt) : Bool :=
  let R1 : Rate := bif Nat.beq surf 4 then ⟨false, sI side R.dc, ⟨0, 0⟩, sI side R.dA⟩ else
    ⟨Nat.blt X.b.hi 512, R.β, sI side R.dc, sI side R.dA⟩
  pos (Int.add (total side surf X (some R1)
    (some ⟨Nat.blt X.a.hi 512, R.α, sI side R.dc, sI side R.dB⟩)
    (some ⟨Nat.blt X.a.hi 512, R.α, R.β, R.dC⟩))
      (Int.mul (Int.mul 6000 ((R.α.add R.β).add (sI side R.dc)).lo) 1048576))

/-- The six ranges of a leaf. -/
def boxG (lam : Bool) (surf : ℕ) (P B C0 : Gv) (q : ℕ) : Box6 :=
  ⟨aG lam surf P B q, bG surf B q, cG surf (bG surf B q) q, AG q, BG surf q, CG surf C0 q⟩

/-- The checks common to the leaves of kinds `1` and `2`. -/
def kX (lam side : Bool) (surf : ℕ) (X : Box6) (Sa Sb : Iv) : Bool :=
  kA lam X.a X.A Sa Sb (cosG X.a) (cosG X.b) (cosG X.C) (sinG X.C) &&
    kB lam surf X.b X.B X.C Sa Sb (cosG X.a) (cosG X.b) (cosG X.C) (sinG X.C) &&
    ke lam surf X.a X.b Sa (cosG X.a) (sinG X.a) (sinG X.b) (cosG X.C) &&
    kc side surf X.a X.b X.c (csG X.a X.b X.C)

theorem leaf_eq (lam side : Bool) (surf : ℕ) (P B C0 : Gv) (code : ℕ) :
    leaf lam side surf P B C0 code =
      (let X := boxG lam surf P B C0 (code / 8)
      let Sa := SaG lam P X.a
      let Sb := SbG lam X.b
      let N := nG (cosG X.a) (cosG X.b) Sa Sb (cosG X.C)
      bif Nat.beq (code % 8) 3 then k3 lam side surf X.a X.b X.C else
      bif Nat.beq (code % 8) 0 then k0 lam side surf X.a X.b X.C Sa Sb else
      kX lam side surf X Sa Sb &&
        bif Nat.beq (code % 8) 1 then
          pos (Int.add (total side surf X none none none) 51539607552000)
        else kd lam surf X Sa N (sinG X.C) &&
          kD side surf X (rts lam surf X Sa Sb N (sinG X.C) (code / 8))) := by
  rfl

/-! ### Membership of the computed ranges -/

lemma rad_eq_or (n : ℕ) : rad n = n * (π / 8192) ∧ n ≤ 8192 ∨ rad n = π ∧ 8192 ≤ n := by
  rcases le_total n 8192 with h | h
  · exact .inl ⟨rad_of_le h, h⟩
  · exact .inr ⟨rad_of_ge h, h⟩

lemma cu_mul (t : ℝ) : 1024 * cu t * (π / 8192) = t := by
  have := pi_ne_zero; unfold cu; field_simp; ring

lemma inG_of_inL {X : Gv} {t : ℝ} (h : InL X (cu t)) (h1 : t ≤ π) : InG X t := by
  have hp : 0 < π / 8192 := by positivity
  have e := cu_mul t
  have l1 := mul_le_mul_of_nonneg_right h.1 hp.le
  have l2 := mul_le_mul_of_nonneg_right h.2 hp.le
  rw [e] at l1 l2
  constructor
  · rcases rad_eq_or X.lo with ⟨h2, -⟩ | ⟨h2, h3⟩
    · rwa [h2]
    · rw [h2]
      have h4 : (8192 : ℝ) ≤ X.lo := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_right h4 hp.le
      linarith
  · rcases rad_eq_or X.hi with ⟨h2, -⟩ | ⟨h2, h3⟩
    · rwa [h2]
    · rwa [h2]

lemma inW_of_rad {X : Gv} {t : ℝ} (h : rad X.lo < t ∧ t < rad X.hi) : InW X (cu t) := by
  have hp : 0 < π / 8192 := by positivity
  have e := cu_mul t
  obtain ⟨h1, h2⟩ := h
  have l1 : (X.lo : ℝ) < 1024 * cu t := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    rw [e]
    rcases rad_eq_or X.lo with ⟨h3, -⟩ | ⟨h3, h4⟩
    · rwa [← h3]
    · have := rad_le_pi X.hi; linarith
  have l2 : 1024 * cu t < (X.hi : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    rw [e]
    rcases rad_eq_or X.hi with ⟨h3, -⟩ | ⟨h3, h4⟩
    · rwa [← h3]
    · have h5 : (8192 : ℝ) ≤ X.hi := by exact_mod_cast h4
      have := mul_le_mul_of_nonneg_right h5 hp.le
      linarith
  exact ⟨⟨l1.le, l2.le⟩, fun _ => ⟨fun _ => l1, fun _ => l2⟩⟩

lemma InW.refl {X : Gv} {x : ℝ} (h : InW X x) (h8 : x < 8) :
    InW (Chk.refl X) (8 - x) := by
  obtain ⟨⟨l1, l2⟩, hw⟩ := h
  have a1 : X.lo ≤ 8192 := by
    have : (X.lo : ℝ) ≤ 8192 := by linarith
    exact_mod_cast this
  have c1 : ((8192 - X.lo : ℕ) : ℝ) = 8192 - X.lo := by rw [Nat.cast_sub a1]; norm_num
  have c2 : ((8192 - X.hi : ℕ) : ℝ) = 8192 - X.hi ∨ 8192 ≤ X.hi ∧ 8192 - X.hi = 0 := by
    rcases le_total X.hi 8192 with h | h
    · left; rw [Nat.cast_sub h]; norm_num
    · right; exact ⟨h, Nat.sub_eq_zero_of_le h⟩
  refine ⟨⟨?_, ?_⟩, fun hlt => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · simp only [Chk.refl]
    rcases c2 with h | ⟨-, h⟩ <;> rw [h]
    · linarith
    · push_cast; linarith
  · simp only [Chk.refl]; rw [c1]; linarith
  · simp only [Chk.refl] at hlt hd ⊢
    rcases c2 with h | ⟨-, h⟩ <;> rw [h]
    · rcases le_total X.hi 8192 with h3 | h3
      · have := (hw (by omega)).2 (by omega)
        linarith
      · rw [← h, Nat.sub_eq_zero_of_le h3]; push_cast; linarith
    · push_cast; linarith
  · simp only [Chk.refl] at hlt hd ⊢
    rw [c1]
    have := (hw (by omega)).1 (by omega)
    linarith

lemma cu_co (side : Bool) (t : ℝ) : cu (co side t) = bif side then 8 - cu t else cu t := by
  cases side
  · rfl
  · simp only [co, Bool.cond_true]; rw [cu_sub, cu_pi]

lemma inW_rf {side : Bool} {X : Gv} {t : ℝ} (h : InW X (cu t)) (h1 : t < π) :
    InW (rf side X) (cu (co side t)) := by
  rw [cu_co]
  cases side
  · exact h
  · exact h.refl (by rw [← cu_pi]; exact cu_lt.2 h1)

/-! ### Comparisons of angles -/

lemma ang_low {s A θ : ℝ} (hs : 0 < s) (A0 : 0 < A) (t1 : θ ≤ π)
    (h : 0 < cos θ * (s * sin A) - sin θ * (s * cos A)) : θ < A := by
  by_contra hc
  have h1 : 0 < s * sin (A - θ) := by rw [sin_sub]; linarith
  have h2 : sin (A - θ) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  nlinarith

lemma ang_upp {s A θ : ℝ} (hs : 0 < s) (A1 : A < π) (t0 : 0 ≤ θ)
    (h : 0 < sin θ * (s * cos A) - cos θ * (s * sin A)) : A < θ := by
  by_contra hc
  have h1 : 0 < s * sin (θ - A) := by rw [sin_sub]; linarith
  have h2 : sin (θ - A) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  nlinarith

lemma sinus_low {P Q u v : ℝ} (hQ : 0 ≤ Q) (u0 : 0 ≤ u) (huv : u ≤ v) (v0 : 0 < v) (v1 : v < π)
    (h : 0 < sin u * P - cos u * Q) : 0 < sin v * P - cos v * Q := by
  rcases u0.eq_or_lt with rfl | u0
  · simp at h; linarith
  have su : 0 < sin u := sin_pos_of_pos_of_lt_pi u0 (by linarith)
  have sv : 0 < sin v := sin_pos_of_pos_of_lt_pi v0 v1
  have sd : 0 ≤ sin (v - u) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : (sin v * P - cos v * Q) * sin u = (sin u * P - cos u * Q) * sin v +
      Q * sin (v - u) := by rw [sin_sub]; ring
  refine pos_of_mul_pos_left ?_ su.le
  rw [e]; positivity

lemma sinus_upp {P Q u v : ℝ} (hQ : 0 ≤ Q) (u0 : 0 < u) (huv : u ≤ v) (v1 : v ≤ π)
    (h : 0 < cos v * Q - sin v * P) : 0 < cos u * Q - sin u * P := by
  rcases v1.eq_or_lt with rfl | v1
  · simp at h; linarith
  have su : 0 < sin u := sin_pos_of_pos_of_lt_pi u0 (by linarith)
  have sv : 0 < sin v := sin_pos_of_pos_of_lt_pi (by linarith) v1
  have sd : 0 ≤ sin (v - u) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : (cos u * Q - sin u * P) * sin v = (cos v * Q - sin v * P) * sin u +
      Q * sin (v - u) := by rw [sin_sub]; ring
  refine pos_of_mul_pos_left ?_ sv.le
  rw [e]; positivity

section Angles

variable {a b c A B C θ : ℝ}

/-- A lower bound for `A`, checked at the lower end of the range of `a`. -/
lemma kang_low (h : Sph a b c A B C) {u : ℝ} (u0 : 0 ≤ u) (hu : u ≤ a) (t0 : 0 ≤ θ) (t1 : θ ≤ π)
    (H : 0 < cos θ * (sin u * sin C) - sin θ * (sin b * cos u - cos b * (sin u * cos C))) :
    θ < A := by
  have ht := sin_nonneg_of_nonneg_of_le_pi t0 t1
  have h1 := sinus_low (P := cos θ * sin C + sin θ * cos b * cos C) (Q := sin θ * sin b)
    (mul_nonneg ht h.sb.le) u0 hu h.a0 h.a1 (by linarith)
  refine ang_low h.sc h.A0 t1 ?_
  have e1 := h.five
  have e2 := h.sine_law'
  have e : cos θ * (sin c * sin A) - sin θ * (sin c * cos A) =
      sin a * (cos θ * sin C + sin θ * cos b * cos C) - cos a * (sin θ * sin b) := by
    linear_combination cos θ * e2 - sin θ * e1
  rwa [e]

/-- An upper bound for `A`, checked at the upper end of the range of `a`. -/
lemma kang_upp (h : Sph a b c A B C) {v : ℝ} (hv : a ≤ v) (v1 : v ≤ π) (t0 : 0 ≤ θ) (t1 : θ ≤ π)
    (H : 0 < sin θ * (sin b * cos v - cos b * (sin v * cos C)) - cos θ * (sin v * sin C)) :
    A < θ := by
  have ht := sin_nonneg_of_nonneg_of_le_pi t0 t1
  have h1 := sinus_upp (P := cos θ * sin C + sin θ * cos b * cos C) (Q := sin θ * sin b)
    (mul_nonneg ht h.sb.le) h.a0 hv v1 (by linarith)
  refine ang_upp h.sc h.A1 t0 ?_
  have e1 := h.five
  have e2 := h.sine_law'
  have e : sin θ * (sin c * cos A) - cos θ * (sin c * sin A) =
      cos a * (sin θ * sin b) - sin a * (cos θ * sin C + sin θ * cos b * cos C) := by
    linear_combination -cos θ * e2 + sin θ * e1
  rwa [e]

/-- A lower bound for `A` in terms of `l = sin a / sin b`. -/
lemma kang_low_lam (h : Sph a b c A B C) (ha : a ≤ π / 2) {l : ℝ} (l0 : 0 ≤ l)
    (hl : l ≤ sin a / sin b) (t0 : 0 ≤ θ) (t1 : θ ≤ π)
    (H : 0 < cos θ * (l * sin C) - sin θ * (1 * cos a - cos b * (l * cos C))) : θ < A := by
  have ht := sin_nonneg_of_nonneg_of_le_pi t0 t1
  have ca : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.a0, pi_pos]) ha
  have pb := h.sb
  have h1 : 0 < l * (cos θ * sin C + sin θ * cos b * cos C) := by nlinarith [mul_nonneg ht ca]
  have hP : 0 < cos θ * sin C + sin θ * cos b * cos C := by
    by_contra hc; nlinarith
  have h2 := mul_le_mul_of_nonneg_right hl hP.le
  have h3 : 0 < sin a / sin b * (cos θ * sin C + sin θ * cos b * cos C) - sin θ * cos a := by
    linarith
  refine ang_low (s := sin c / sin b) (div_pos h.sc pb) h.A0 t1 ?_
  have e1 := h.five
  have e2 := h.sine_law'
  have e : cos θ * (sin c / sin b * sin A) - sin θ * (sin c / sin b * cos A) =
      sin a / sin b * (cos θ * sin C + sin θ * cos b * cos C) - sin θ * cos a := by
    field_simp
    linear_combination cos θ * e2 - sin θ * e1
  rwa [e]

/-- An upper bound for `A` in terms of `l = sin a / sin b`. -/
lemma kang_upp_lam (h : Sph a b c A B C) (ha : a ≤ π / 2) {l : ℝ} (hl : sin a / sin b ≤ l)
    (t0 : 0 ≤ θ) (t1 : θ ≤ π)
    (H : 0 < sin θ * (1 * cos a - cos b * (l * cos C)) - cos θ * (l * sin C)) : A < θ := by
  have ht := sin_nonneg_of_nonneg_of_le_pi t0 t1
  have ca : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.a0, pi_pos]) ha
  have pb := h.sb
  have pl : 0 < sin a / sin b := div_pos h.sa pb
  have h3 : 0 < sin θ * cos a - sin a / sin b * (cos θ * sin C + sin θ * cos b * cos C) := by
    rcases le_or_gt 0 (cos θ * sin C + sin θ * cos b * cos C) with hP | hP
    · have h2 := mul_le_mul_of_nonneg_right hl hP
      linarith
    · nlinarith [mul_nonneg ht ca]
  refine ang_upp (s := sin c / sin b) (div_pos h.sc pb) h.A1 t0 ?_
  have e1 := h.five
  have e2 := h.sine_law'
  have e : sin θ * (sin c / sin b * cos A) - cos θ * (sin c / sin b * sin A) =
      sin θ * cos a - sin a / sin b * (cos θ * sin C + sin θ * cos b * cos C) := by
    field_simp
    linear_combination -cos θ * e2 + sin θ * e1
  rwa [e]

end Angles

/-! ### Soundness of the comparisons -/

lemma below_sound {θ : ℕ} {N D : Iv} {n d : ℝ} (h : below θ N D = true) (hN : InI N n)
    (hD : InI D d) : 0 < cos (rad θ) * d - sin (rad θ) * n :=
  (((cosG_sound (inG_pt θ)).mul hD).sub ((sinG_sound (inG_pt θ)).mul hN)).pos h

lemma above_sound {θ : ℕ} {N D : Iv} {n d : ℝ} (h : above θ N D = true) (hN : InI N n)
    (hD : InI D d) : 0 < sin (rad θ) * n - cos (rad θ) * d :=
  (((sinG_sound (inG_pt θ)).mul hN).sub ((cosG_sound (inG_pt θ)).mul hD)).pos h

lemma nG_sound {ca cb Sa Sb cC : Iv} {x y u v z : ℝ} (h1 : InI ca x) (h2 : InI cb y)
    (h3 : InI Sa u) (h4 : InI Sb v) (h5 : InI cC z) :
    InI (nG ca cb Sa Sb cC) (v * x - y * (u * z)) :=
  (h4.mul h1).sub (h2.mul (h3.mul h5))

/-- The enclosures of `sin a / s` and `sin b / s`; `s = sin b` for a small box, else `s = 1`. -/
structure Scal (lam : Bool) (a b s : ℝ) (Sa Sb : Iv) : Prop where
  s0 : 0 < s
  hl : lam = true → s = sin b
  hn : lam = false → s = 1
  ha : InI Sa (sin a / s)
  hb : InI Sb (sin b / s)
  l0 : lam = true → 0 ≤ Sa.lo

lemma inI_lo {I : Iv} : InI ⟨I.lo, I.lo⟩ ((I.lo : ℝ) / 1073741824) := by
  rw [inI_iff]; constructor <;> · simp only; field_simp; rfl

lemma inI_hi {I : Iv} : InI ⟨I.hi, I.hi⟩ ((I.hi : ℝ) / 1073741824) := by
  rw [inI_iff]; constructor <;> · simp only; field_simp; rfl

lemma InI.lo_le {I : Iv} {x : ℝ} (h : InI I x) : (I.lo : ℝ) / 1073741824 ≤ x := by
  rw [div_le_iff₀ (by norm_num)]; exact (inI_iff.1 h).1

lemma InI.le_hi {I : Iv} {x : ℝ} (h : InI I x) : x ≤ (I.hi : ℝ) / 1073741824 := by
  rw [le_div_iff₀ (by norm_num)]; exact (inI_iff.1 h).2

section Checks

variable {lam side : Bool} {surf : ℕ} {a b c A B C s : ℝ} {Sa Sb ca cb cC sC : Iv}
  {Xa Xb Xc XA XB XC : Gv}

theorem kA_sound (h : Sph a b c A B C) (ha : InG Xa a) (ha2 : a ≤ π / 2) (hA2 : A < π / 2)
    (hS : Scal lam a b s Sa Sb) (h1 : InI ca (cos a)) (h2 : InI cb (cos b)) (h3 : InI cC (cos C))
    (h4 : InI sC (sin C)) (hk : kA lam Xa XA Sa Sb ca cb cC sC = true) :
    rad XA.lo < A ∧ A < rad XA.hi := by
  simp only [kA, Bool.and_eq_true, Bool.or_eq_true, beq_iff] at hk
  obtain ⟨k1, k2⟩ := hk
  have hsb := hS.hb
  constructor
  · rcases k1 with k1 | k1
    · rw [k1, rad_zero]; exact h.A0
    · cases lam
      · have hs := hS.hn rfl
        rw [hs, div_one] at hsb
        have := below_sound k1 (nG_sound (cosG_sound (inG_pt Xa.lo)) h2
          (sinG_sound (inG_pt Xa.lo)) hsb h3) ((sinG_sound (inG_pt Xa.lo)).mul h4)
        exact kang_low h (rad_nonneg _) ha.1 (rad_nonneg _) (rad_le_pi _) this
      · have hs := hS.hl rfl
        have hsa := hS.ha
        rw [hs, div_self h.sb.ne'] at hsb
        rw [hs] at hsa
        have := below_sound k1 (nG_sound h1 h2 inI_lo hsb h3) (inI_lo.mul h4)
        have l0 : (0 : ℝ) ≤ Sa.lo := by exact_mod_cast hS.l0 rfl
        exact kang_low_lam h ha2 (by positivity) hsa.lo_le (rad_nonneg _) (rad_le_pi _) this
  · rcases k2 with k2 | k2
    · rw [k2, rad_half]; exact hA2
    · cases lam
      · have hs := hS.hn rfl
        rw [hs, div_one] at hsb
        have := above_sound k2 (nG_sound (cosG_sound (inG_pt Xa.hi)) h2
          (sinG_sound (inG_pt Xa.hi)) hsb h3) ((sinG_sound (inG_pt Xa.hi)).mul h4)
        exact kang_upp h ha.2 (rad_le_pi _) (rad_nonneg _) (rad_le_pi _) this
      · have hs := hS.hl rfl
        have hsa := hS.ha
        rw [hs, div_self h.sb.ne'] at hsb
        rw [hs] at hsa
        have := above_sound k2 (nG_sound h1 h2 inI_hi hsb h3) (inI_hi.mul h4)
        exact kang_upp_lam h ha2 hsa.le_hi (rad_nonneg _) (rad_le_pi _) this

theorem kB_sound (h : Sph a b c A B C) (hb : InG Xb b) (hs : surf = 0 ∨ surf = 3 ∨ surf = 4)
    (hB : if surf = 4 then π / 2 < B else B < π / 2)
    (hS : Scal lam a b s Sa Sb) (h1 : InI ca (cos a)) (h3 : InI cC (cos C))
    (h4 : InI sC (sin C)) (hk : kB lam surf Xb XB XC Sa Sb ca cb cC sC = true) :
    rad XB.lo < B ∧ B < rad XB.hi := by
  have q1 : Nat.beq surf 1 = false := by rcases hs with rfl | rfl | rfl <;> rfl
  have q2 : Nat.beq surf 2 = false := by rcases hs with rfl | rfl | rfl <;> rfl
  simp only [kB, q1, q2, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff,
    Bool.not_eq_true', ← Bool.not_eq_true] at hk
  obtain ⟨k1, k2⟩ := hk
  have hsa := hS.ha
  have e1 := h.swap12.five
  have e2 := h.swap12.sine_law'
  constructor
  · rcases k1 with (k1 | k1) | k1
    · rw [k1, rad_zero]; exact h.B0
    · rw [ite_eq_left k1.1] at hB
      rw [k1.2, rad_half]; exact hB
    · cases lam
      · have hs := hS.hn rfl
        rw [hs, div_one] at hsa
        have := below_sound k1 (nG_sound (cosG_sound (inG_pt Xb.lo)) h1
          (sinG_sound (inG_pt Xb.lo)) hsa h3) ((sinG_sound (inG_pt Xb.lo)).mul h4)
        exact kang_low h.swap12 (rad_nonneg _) hb.1 (rad_nonneg _) (rad_le_pi _) this
      · have hs := hS.hl rfl
        rw [hs] at hsa
        have := below_sound k1 (nG_sound (cosG_sound hb) h1 inI_one hsa h3) (inI_one.mul h4)
        refine ang_low (s := sin c / sin b) (div_pos h.sc h.sb) h.B0 (rad_le_pi _) ?_
        have pb := h.sb
        refine lt_of_lt_of_eq this ?_
        field_simp
        linear_combination -cos (rad XB.lo) * e2 + sin (rad XB.lo) * e1
  · rcases k2 with (k2 | k2) | k2
    · rw [ite_eq_right k2.1] at hB
      rw [k2.2, rad_half]; exact hB
    · rw [k2, rad_top]; exact h.B1
    · cases lam
      · have hs := hS.hn rfl
        rw [hs, div_one] at hsa
        have := above_sound k2 (nG_sound (cosG_sound (inG_pt Xb.hi)) h1
          (sinG_sound (inG_pt Xb.hi)) hsa h3) ((sinG_sound (inG_pt Xb.hi)).mul h4)
        exact kang_upp h.swap12 hb.2 (rad_le_pi _) (rad_nonneg _) (rad_le_pi _) this
      · have hs := hS.hl rfl
        rw [hs] at hsa
        have := above_sound k2 (nG_sound (cosG_sound hb) h1 inI_one hsa h3) (inI_one.mul h4)
        refine ang_upp (s := sin c / sin b) (div_pos h.sc h.sb) h.B1 (rad_nonneg _) ?_
        have pb := h.sb
        refine lt_of_lt_of_eq this ?_
        field_simp
        linear_combination cos (rad XB.hi) * e2 - sin (rad XB.hi) * e1

/-- The base angle on the surface `c = b`. -/
theorem kB_two (h : Sph a b b A C C) (hC : π / 3 ≤ C) (hC2 : C < π / 2)
    (hS : Scal lam a b s Sa Sb) (h1 : InI ca (cos a)) (h2 : InI cb (cos b))
    (hk : kB lam 2 Xb XB XC Sa Sb ca cb cC sC = true) : rad XC.lo < C ∧ C < rad XC.hi := by
  have q1 : Nat.beq 2 1 = false := rfl
  have q2 : Nat.beq 2 2 = true := rfl
  simp only [kB, q1, q2, Bool.cond_false, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff] at hk
  obtain ⟨k1, k2⟩ := hk
  have s0 := hS.s0
  have pa := h.sa
  have pb := h.sb
  have hca : 0 < 1 + cos a := by
    have : -1 < cos a := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h.a0.le le_rfl h.a1
    linarith
  -- `cos C (1 + cos a) sin b = sin a cos b`
  have e : cos C * ((1 + cos a) * (sin b / s)) = sin a / s * cos b := by
    have h5 := h.cosC
    have h6 := sin_sq_add_cos_sq a
    have h7 : sin a * (cos C * ((1 + cos a) * sin b)) = sin a * (sin a * cos b) := by
      linear_combination (1 + cos a) * h5 - cos b * h6
    have h8 := mul_left_cancel₀ pa.ne' h7
    field_simp
    linarith
  have ht : 0 < (1 + cos a) * (sin b / s) := by positivity
  have hp := pi_pos
  constructor
  · rcases k1 with k1 | k1
    · rw [k1, rad_of_le (by norm_num)]; push_cast; linarith
    · have := (((cosG_sound (inG_pt XC.lo)).mul ((inI_one.add h1).mul hS.hb)).sub
        (hS.ha.mul h2)).pos k1
      rw [← e, ← sub_mul] at this
      have h9 := pos_of_mul_pos_left this ht.le
      by_contra hc
      have := cos_le_cos_of_nonneg_of_le_pi h.C0.le (rad_le_pi _) (not_lt.1 hc)
      linarith
  · rcases k2 with k2 | k2
    · rw [k2, rad_half]; exact hC2
    · have := ((hS.ha.mul h2).sub
        ((cosG_sound (inG_pt XC.hi)).mul ((inI_one.add h1).mul hS.hb))).pos k2
      rw [← e, ← sub_mul] at this
      have h9 := pos_of_mul_pos_left this ht.le
      by_contra hc
      have := cos_le_cos_of_nonneg_of_le_pi (rad_nonneg _) h.C1.le (not_lt.1 hc)
      linarith

/-- The range of `a` for a small box. -/
theorem ke_lam (h : Sph a b c A B C) (ha2 : a ≤ π / 2) (hs : surf = 0 ∨ surf = 2)
    (hS : Scal true a b s Sa Sb) {sa sb : Iv} (h2 : InI sb (sin b))
    (hk : ke true surf Xa Xb Sa ca sa sb cC = true) :
    (rad Xa.lo < a ∧ a < rad Xa.hi) ∧ Xa.hi ≤ 4096 := by
  have q1 : Nat.beq surf 1 = false := by rcases hs with rfl | rfl <;> rfl
  have q2 : Nat.beq surf 3 = false := by rcases hs with rfl | rfl <;> rfl
  simp only [ke, q1, q2, Bool.cond_false, Bool.not_false, Bool.and_self, Bool.cond_true,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff, ble_iff] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  have e : sin a / s * sin b = sin a := by
    rw [hS.hl rfl]; have := h.sb; field_simp
  have hsa := hS.ha.mul h2
  rw [e] at hsa
  have hp := pi_pos
  have r1 : rad Xa.hi ≤ π / 2 := by rw [← rad_half]; exact rad_mono k2
  have r2 : rad Xa.lo ≤ π / 2 := by rw [← rad_half]; exact rad_mono (k1.trans k2)
  refine ⟨⟨?_, ?_⟩, k2⟩
  · rcases k4 with k4 | k4
    · rw [k4, rad_zero]; exact h.a0
    · have := (hsa.sub (sinG_sound (inG_pt Xa.lo))).pos k4
      by_contra hc
      have := sin_mono h.a0.le (not_lt.1 hc) r2
      linarith
  · have := ((sinG_sound (inG_pt Xa.hi)).sub hsa).pos k3
    by_contra hc
    have := sin_mono (rad_nonneg _) (not_lt.1 hc) ha2
    linarith

/-- The range of `b` on the surface `c = π - b`. -/
theorem ke_three (h : Sph a b (π - b) A B C) (hb2 : b < π / 2) {sa sb : Iv}
    (h1 : InI ca (cos a)) (h2 : InI sa (sin a)) (h3 : InI cC (cos C))
    (hk : ke lam 3 Xa Xb Sa ca sa sb cC = true) : rad Xb.lo < b ∧ b < rad Xb.hi := by
  have q2 : Nat.beq 3 3 = true := rfl
  simp only [ke, q2, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff] at hk
  obtain ⟨k1, k2⟩ := hk
  have pa := h.sa
  have pb := h.sb
  have hca : 0 < 1 + cos a := by
    have : -1 < cos a := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h.a0.le le_rfl h.a1
    linarith
  -- `-sin a cos C sin b = (1 + cos a) cos b`
  have e : sin a * -cos C = (1 + cos a) * cos b / sin b := by
    have h5 := h.cosC
    rw [cos_pi_sub] at h5
    rw [eq_div_iff pb.ne']; linarith
  have r (t : ℝ) : sin t * (sin a * -cos C) - cos t * (1 + cos a) =
      (1 + cos a) / sin b * sin (t - b) := by
    rw [e, sin_sub]; field_simp
  have hq : 0 < (1 + cos a) / sin b := by positivity
  constructor
  · have := (((cosG_sound (inG_pt Xb.lo)).mul (inI_one.add h1)).sub
      ((sinG_sound (inG_pt Xb.lo)).mul (h2.mul h3.neg))).pos k2
    have h6 : 0 < (1 + cos a) / sin b * sin (b - rad Xb.lo) := by
      rw [← neg_sub (rad Xb.lo) b, sin_neg]; linarith [r (rad Xb.lo)]
    have h7 := pos_of_mul_pos_right h6 hq.le
    by_contra hc
    have := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : b - rad Xb.lo ≤ 0)
      (by linarith [rad_le_pi Xb.lo, h.b0])
    linarith
  · rcases k1 with k1 | k1
    · rw [k1, rad_half]; exact hb2
    · have := (((sinG_sound (inG_pt Xb.hi)).mul (h2.mul h3.neg)).sub
        ((cosG_sound (inG_pt Xb.hi)).mul (inI_one.add h1))).pos k1
      rw [r] at this
      have h7 := pos_of_mul_pos_right this hq.le
      by_contra hc
      have := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : rad Xb.hi - b ≤ 0)
        (by linarith [rad_nonneg Xb.hi, h.b1])
      linarith

theorem csG_sound (h : Sph a b c A B C) (ha : InG Xa a) (hb : InG Xb b) (hC : InG XC C) :
    InI (csG Xa Xb XC) (cos c) := by
  have := ((cosG_sound ha).mul (cosG_sound hb)).add
    ((sinG_sound ha).mul ((sinG_sound hb).mul (cosG_sound hC)))
  have e : cos a * cos b + sin a * (sin b * cos C) = cos c := by linarith [h.cosC]
  rwa [e] at this

lemma rad_lt {m n : ℕ} (h : m < n) (hm : m < 8192) : rad m < rad n := by
  refine lt_of_lt_of_le ?_ (rad_mono h)
  rw [rad_of_le hm.le, rad_of_le hm]
  have : 0 < π / 8192 := by positivity
  push_cast; linarith

/-- The range of `c`. -/
theorem kc_sound (h : Cand side surf a b c A B C) (hs : surf = 0 ∨ surf = 1 ∨ surf = 4)
    (ha : InG Xa a) (hb : InG Xb b) {cs : Iv} (hcs : InI cs (cos c))
    (hk : kc side surf Xa Xb Xc cs = true) : rad Xc.lo < c ∧ c < rad Xc.hi := by
  have hp := pi_pos
  have q1 : (Nat.beq surf 2 || Nat.beq surf 3) = false := by rcases hs with rfl | rfl | rfl <;> rfl
  simp only [kc, q1, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, ble_iff] at hk
  obtain ⟨k1, k2⟩ := hk
  have hh := h.hs
  have sm {t : ℝ} (ht : t < π) {n : ℕ} (h : rad n ≤ t) : n < 8192 := by
    by_contra hc
    rw [rad_of_ge (not_lt.1 hc)] at h; linarith
  -- a range which starts strictly below the start of the range of a smaller side
  have pred {n : ℕ} {t : ℝ} (ht : t ≤ c) (h1 : rad n ≤ t) (h2 : Xc.lo ≤ n - 1) :
      rad Xc.lo < c := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : Xc.lo = 0 := by omega
      rw [this, rad_zero]; exact h.sph.c0
    · have h3 := sm h.sph.c1 (h1.trans ht)
      exact (rad_lt (by omega) (by omega)).trans_le (h1.trans ht)
  have clo : cos c < cos (rad Xc.lo) → rad Xc.lo < c := by
    intro hlt
    by_contra hc
    have := cos_le_cos_of_nonneg_of_le_pi h.sph.c0.le (rad_le_pi _) (not_lt.1 hc)
    linarith
  have chi : cos (rad Xc.hi) < cos c → c < rad Xc.hi := by
    intro hlt
    by_contra hc
    have := cos_le_cos_of_nonneg_of_le_pi (rad_nonneg _) h.sph.c1.le (not_lt.1 hc)
    linarith
  constructor
  · rcases k1 with k1 | k1
    · rcases hs with rfl | rfl | rfl
      · obtain ⟨-, -, h3⟩ := h.shp
        cases side
        · simp only [Bool.false_eq_true, ite_false] at h3
          exact ((rad_mono k1).trans hb.1).trans_lt h3
        · exact (rad_mono k1).trans_lt (by change rad 4096 < c; rw [rad_half]; exact hh)
      · cases side
        · exact pred (by simpa using h.ord1 rfl) hb.1 k1
        · exact (rad_mono k1).trans_lt (by change rad 4096 < c; rw [rad_half]; exact hh)
      · exact pred (h.ord4 rfl) ha.1 k1
    · have := ((cosG_sound (inG_pt Xc.lo)).sub hcs).pos k1
      exact clo (by linarith)
  · rcases k2 with k2 | k2
    · cases side
      · refine lt_of_lt_of_le ?_ (rad_mono k2)
        rw [Bool.cond_false, rad_half]; simpa [SideOf] using hh
      · rw [Bool.cond_true] at k2
        have hb1 := hb.1
        rcases hs with rfl | rfl | rfl
        · obtain ⟨-, -, h3⟩ := h.shp
          simp only [ite_true] at h3
          refine lt_of_lt_of_le ?_ (rad_mono k2)
          change c < rad (8192 - Xb.lo)
          rw [rad_sub]; linarith
        · have h3 := h.ord1 rfl
          simp only [ite_true] at h3
          have k3 : 8192 - Xb.lo + 1 ≤ Xc.hi := k2
          rcases Nat.eq_zero_or_pos Xb.lo with h0 | h0
          · rw [rad_of_ge (by omega)]; exact h.sph.c1
          · refine lt_of_le_of_lt ?_ (rad_lt (m := 8192 - Xb.lo) (by omega) (by omega))
            rw [rad_sub]; linarith
        · exact absurd h.shp.2.2 (by simp)
    · have := (hcs.sub (cosG_sound (inG_pt Xc.hi))).pos k2
      exact chi (by linarith)

end Checks

end FejesToth.Chk
