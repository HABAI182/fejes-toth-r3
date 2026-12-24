module

public import FejesToth.CertLoops

/-!
# Soundness of the sum of the three kernel terms

* `exists_piece`, `adm_of`: every point lies in a piece which satisfies the side conditions;
* `total_le`, `total_le_one`, `total_le_four`: `total` is a lower bound over all joint pieces;
* `cov_sound`: induction over certificate trees.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

/-! ### Pieces through a point -/

lemma exists_diag (i j : ℕ) (x y : ℝ) : ∃ m1 m2, Diag i j m1 m2 x y := by
  unfold Diag
  rcases le_total (foldU i (x - i)) (foldU j (y - j)) with h1 | h1 <;>
    rcases le_total (foldU i (x - i) + foldU j (y - j)) 1 with h2 | h2
  · exact ⟨false, false, by simpa using h1, by simpa using h2⟩
  · exact ⟨false, true, by simpa using h1, by simpa using h2⟩
  · exact ⟨true, false, by simpa using h1, by simpa using h2⟩
  · exact ⟨true, true, by simpa using h1, by simpa using h2⟩

/-- The closed cell `i` contains `x`. -/
def Cell (n i : ℕ) (x : ℝ) : Prop := i < n ∧ (i : ℝ) ≤ x ∧ x ≤ i + 1

lemma exists_Cell {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) : ∃ i, Cell n i x := by
  obtain ⟨i, hi, u, u0, u1, rfl⟩ := exists_cell hn h0 h1
  exact ⟨i, hi, by linarith, by linarith⟩

lemma exists_piece {i j : ℕ} {x y d : ℝ} (hx : Cell 4 i x) (hy : Cell 4 j y) (d0 : 0 ≤ d)
    (d8 : d ≤ 8) : ∃ p : Pc, p.In x y d ∧ p.i = i ∧ p.j = j := by
  obtain ⟨k, hk, w0, w1⟩ := exists_Cell (n := 8) (by norm_num) d0 (by exact_mod_cast d8)
  obtain ⟨m1, m2, h⟩ := exists_diag i j x y
  exact ⟨⟨i, j, k, m1, m2⟩, ⟨hx.1, hy.1, hk, hx.2.1, hx.2.2, hy.2.1, hy.2.2, w0, w1, h⟩, rfl, rfl⟩

/-- On the diagonal `x = y` the piece can be chosen in a diagonal cell, below the diagonal. -/
lemma exists_piece_diag {i : ℕ} {x d : ℝ} (hx : Cell 4 i x) (d0 : 0 ≤ d) (d8 : d ≤ 8) :
    ∃ p : Pc, p.In x x d ∧ p.i = i ∧ p.j = i ∧ p.m1 = false := by
  obtain ⟨k, hk, w0, w1⟩ := exists_Cell (n := 8) (by norm_num) d0 (by exact_mod_cast d8)
  obtain ⟨m2, h⟩ : ∃ m2, Diag i i false m2 x x := by
    unfold Diag
    rcases le_total (foldU i (x - i) + foldU i (x - i)) 1 with h2 | h2
    · exact ⟨false, by simp, by simpa using h2⟩
    · exact ⟨true, by simp, by simpa using h2⟩
  exact ⟨⟨i, i, k, false, m2⟩, ⟨hx.1, hx.1, hk, hx.2.1, hx.2.2, hx.2.1, hx.2.2, w0, w1, h⟩,
    rfl, rfl, rfl⟩

/-- Side conditions which come from strict inequalities hold on every piece. -/
theorem adm_of {o r : ℕ} {x y d : ℝ} {p : Pc} (hp : p.In x y d)
    (ho : o = 0 ∨ o = 1 ∧ x < y ∨ o = 2 ∧ p.i = p.j ∧ p.m1 = false)
    (hr : r = 0 ∨ 4 < x + y) : adm ⟨o, 0, r⟩ p.i p.j p.m1 p.m2 = true := by
  obtain ⟨hi, hj, -, x0, x1, y0, y1, -, -, g1, -⟩ := hp
  obtain ⟨i, j, k, m1, m2⟩ := p
  simp only at *
  have h1 : (match (motive := ℕ → Bool) o with
      | 0 => true
      | 1 => bif Nat.beq i j then Bool.beq m1 (Nat.ble 2 i) else Nat.ble i j
      | _ => Nat.beq i j && Bool.beq m1 false) = true := by
    clear hr
    rcases ho with rfl | ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
    · rfl
    · by_cases hij : i = j
      · subst hij
        simp only [beq_eq_decide, decide_true, Bool.cond_true]
        rw [ble_eq_decide]
        unfold foldU at g1
        by_cases h2 : i ≤ 1
        · rw [decide_eq_false (by omega)]
          simp only [h2, ite_true] at g1
          cases m1
          · rfl
          · simp only [ite_true] at g1; linarith
        · rw [decide_eq_true (by omega)]
          simp only [h2, ite_false] at g1
          cases m1
          · simp only [Bool.false_eq_true, ite_false] at g1; linarith
          · rfl
      · have h3 : i < j + 1 := by
          have : (i : ℝ) < j + 1 := by linarith
          exact_mod_cast this
        simp only [beq_eq_decide, hij, decide_false, Bool.cond_false]
        rw [ble_iff]; omega
    · subst h; subst h'
      simp only [beq_eq_decide, decide_true, Bool.true_and]; rfl
  have h2 : (bif Nat.beq r 0 then true else
      bif Nat.beq (i + j) 3 then Bool.beq m1 (Nat.ble i 1) else Nat.ble 3 (i + j)) = true := by
    rcases hr with rfl | h
    · rfl
    · cases Nat.beq r 0
      · rw [Bool.cond_false]
        have h3 : 2 < i + j := by
          have : (2 : ℝ) < i + j := by linarith
          exact_mod_cast this
        by_cases h4 : i + j = 3
        · simp only [beq_eq_decide, h4, decide_true, Bool.cond_true]
          rw [ble_eq_decide]
          have h4' : (i : ℝ) + j = 3 := by exact_mod_cast h4
          unfold foldU at g1
          by_cases h2 : i ≤ 1
          · rw [decide_eq_true h2]
            have h5 : ¬j ≤ 1 := by omega
            simp only [h2, h5, ite_true, ite_false] at g1
            cases m1
            · simp only [Bool.false_eq_true, ite_false] at g1; linarith
            · rfl
          · rw [decide_eq_false h2]
            have h5 : j ≤ 1 := by omega
            simp only [h2, h5, ite_true, ite_false] at g1
            cases m1
            · rfl
            · simp only [ite_true] at g1; linarith
        · simp only [beq_eq_decide, h4, decide_false, Bool.cond_false]
          rw [ble_iff]; omega
      · rfl
  simp only [adm, Bool.and_eq_true]
  exact ⟨⟨h1, trivial⟩, h2⟩

/-! ### Zones for a small first side -/

/-- The zone of `y` relative to a small `x`: `v ≤ x`, `x ≤ v ≤ 1 - x`, `1 - x ≤ v`. -/
def zn (j : ℕ) (m1 m2 : Bool) : ℕ :=
  bif !m1 && !m2 then 1 else bif Bool.beq m1 (!(Nat.ble 2 j)) then 0 else 2

lemma zn_le (j : ℕ) (m1 m2 : Bool) : zn j m1 m2 ≤ 2 := by
  unfold zn; cases m1 <;> cases m2 <;> cases Nat.ble 2 j <;> decide

lemma zone_of {j k : ℕ} {m1 m2 : Bool} {x y d : ℝ} (hp : (⟨0, j, k, m1, m2⟩ : Pc).In x y d)
    (hx : x < 1 / 2) : (m1 && m2) = false ∧
      ((zn j m1 m2 = 0 ∧ y - j ≤ x) ∨ (zn j m1 m2 = 1 ∧ x ≤ y - j ∧ y - j ≤ 1 - x) ∨
        (zn j m1 m2 = 2 ∧ 1 - x ≤ y - j)) := by
  obtain ⟨g1, g2⟩ := hp.diag
  simp only [foldU, Nat.zero_le, ite_true, Nat.cast_zero, sub_zero] at g1 g2
  unfold zn
  rw [ble_eq_decide]
  by_cases hj : j ≤ 1
  · rw [decide_eq_false (by omega)]
    simp only [hj, ite_true] at g1 g2
    cases m1 <;> cases m2 <;> simp only [ite_true, Bool.false_eq_true, ite_false] at g1 g2
    · exact ⟨rfl, .inr (.inl ⟨rfl, by linarith, by linarith⟩)⟩
    · exact ⟨rfl, .inr (.inr ⟨rfl, by linarith⟩)⟩
    · exact ⟨rfl, .inl ⟨rfl, by linarith⟩⟩
    · linarith
  · rw [decide_eq_true (by omega)]
    simp only [hj, ite_false] at g1 g2
    cases m1 <;> cases m2 <;> simp only [ite_true, Bool.false_eq_true, ite_false] at g1 g2
    · exact ⟨rfl, .inr (.inl ⟨rfl, by linarith, by linarith⟩)⟩
    · exact ⟨rfl, .inl ⟨rfl, by linarith⟩⟩
    · exact ⟨rfl, .inr (.inr ⟨rfl, by linarith⟩)⟩
    · linarith

lemma adm_zone {o r j : ℕ} {m1 m2 : Bool} (hm : (m1 && m2) = false)
    (h : adm ⟨o, 0, r⟩ 0 j m1 m2 = true) : adm ⟨o, zn j m1 m2 + 1, r⟩ 0 j m1 m2 = true := by
  simp only [adm, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  unfold zn
  cases m1 <;> cases m2 <;> cases Nat.ble 2 j <;> first | rfl | exact absurd hm (by decide)

/-- If `y < z < y + x` with `x ≤ 1 / 3`, then `z` lies in the zone of `y` or in the next one. -/
theorem zone_step {j j' n n' : ℕ} {x y z : ℝ} (hx : x ≤ 1 / 3) (h1 : y < z) (h2 : z < y + x)
    (y0 : (j : ℝ) ≤ y) (y1 : y ≤ j + 1) (z0 : (j' : ℝ) ≤ z) (z1 : z ≤ j' + 1)
    (hy : (n = 0 ∧ y - j ≤ x) ∨ (n = 1 ∧ x ≤ y - j ∧ y - j ≤ 1 - x) ∨ (n = 2 ∧ 1 - x ≤ y - j))
    (hz : (n' = 0 ∧ z - j' ≤ x) ∨ (n' = 1 ∧ x ≤ z - j' ∧ z - j' ≤ 1 - x) ∨
      (n' = 2 ∧ 1 - x ≤ z - j')) : 3 * j + n ≤ 3 * j' + n' ∧ 3 * j' + n' ≤ 3 * j + n + 1 := by
  have a1 : j < j' + 1 := by
    have : (j : ℝ) < j' + 1 := by linarith
    exact_mod_cast this
  have a2 : j' < j + 2 := by
    have : (j' : ℝ) < j + 2 := by linarith
    exact_mod_cast this
  rcases (by omega : j' = j ∨ j' = j + 1) with rfl | rfl
  · rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy⟩ <;>
      rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz, hz'⟩ | ⟨rfl, hz⟩ <;>
        first | omega | (exfalso; linarith)
  · push_cast at z0 z1 hz
    rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy⟩ <;>
      rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz, hz'⟩ | ⟨rfl, hz⟩ <;>
        first | omega | (exfalso; linarith)

/-! ### The sum -/

/-- Order flag of the first kernel term. -/
def o1 (surf : ℕ) : ℕ := match surf with | 1 => 0 | 2 => 2 | 3 => 2 | _ => 1
/-- Order flag of the second kernel term. -/
def o2 (surf : ℕ) : ℕ := match surf with | 1 => 0 | 4 => 0 | _ => 1
/-- Order flag of the third kernel term. -/
def o3 (surf : ℕ) : ℕ := match surf with | 1 => 2 | _ => 1
/-- Sum flag of the second kernel term. -/
def r2 (side : Bool) (surf : ℕ) : ℕ := bif side then 2 else bif Nat.beq surf 4 then 1 else 0
/-- Sum flag of the third kernel term. -/
def r3 (side : Bool) (surf : ℕ) : ℕ := bif side || Nat.beq surf 4 then 1 else 0
/-- Reflection of a range if the sign is `-1`. -/
def rf (side : Bool) (X : Gv) : Gv := bif side then refl X else X

/-- The branch of `total` without a joint treatment of the zones. -/
def totalB (side : Bool) (surf : ℕ) (X : Box6) (R1 R2 R3 : Option Rate) : ℤ :=
  let K1 := bif Nat.beq surf 4 then
      ker R1 ⟨o1 surf, 0, 0⟩ (rng 3 (rf side X.c)) (rng 3 X.b) (rf side X.c) X.b (rf side X.A)
    else ker R1 ⟨o1 surf, 0, 0⟩ (rng 3 X.b) (rng 3 (rf side X.c)) X.b (rf side X.c) (rf side X.A)
  let K3 := ker R3 ⟨o3 surf, 0, r3 side surf⟩ (rng 3 X.a) (rng 3 X.b) X.a X.b X.C
  bif Nat.beq surf 1 then 2 * K1 + K3 else K1 + ker R2 ⟨o2 surf, 0, r2 side surf⟩ (rng 3 X.a)
    (rng 3 (rf side X.c)) X.a (rf side X.c) (rf side X.B) + K3

/-- The joint branch of `total`. -/
def totalS (side : Bool) (surf : ℕ) (X : Box6) (R1 R2 R3 : Option Rate) : ℤ :=
  loop (fun j =>
    loop (fun z =>
      bif (match z with
        | 0 => Nat.ble (loc X.b j).lo X.a.hi
        | 1 => Nat.ble X.a.lo (loc X.b j).hi && Nat.ble ((loc X.b j).lo + X.a.lo) 1024
        | _ => Nat.ble 1024 ((loc X.b j).hi + X.a.hi)) then
        ker R3 ⟨o3 surf, z + 1, r3 side surf⟩ (0, 0) (j, 0) X.a X.b X.C +
          loop (fun e =>
            bif Nat.ble (rng 3 (rf side X.c)).1 ((3 * j + z + e) / 3) &&
                Nat.ble ((3 * j + z + e) / 3)
                  ((rng 3 (rf side X.c)).1 + (rng 3 (rf side X.c)).2) then
              ker R1 ⟨o1 surf, 0, 0⟩ (j, 0) ((3 * j + z + e) / 3, 0) X.b (rf side X.c)
                  (rf side X.A) +
                ker R2 ⟨o2 surf, (3 * j + z + e) % 3 + 1, r2 side surf⟩ (0, 0)
                  ((3 * j + z + e) / 3, 0) X.a (rf side X.c) (rf side X.B)
            else big) (bif Nat.beq surf 2 then 0 else 1) 0
      else big) 2 0) (rng 3 X.b).2 (rng 3 X.b).1

lemma total_eq (side : Bool) (surf : ℕ) (X : Box6) (R1 R2 R3 : Option Rate) :
    total side surf X R1 R2 R3 =
      bif Nat.ble X.a.hi 341 && (Nat.beq surf 0 || Nat.beq surf 2) then
        totalS side surf X R1 R2 R3 else totalB side surf X R1 R2 R3 := rfl

/-- The ranges enclose the sides and the angles, in cell units. -/
structure BoxIn (side : Bool) (X : Box6) (x y z A B C : ℝ) : Prop where
  a : InW X.a x
  b : InW X.b y
  c : InW (rf side X.c) z
  A : InW (rf side X.A) A
  B : InW (rf side X.B) B
  C : InW X.C C

/-- The compatibility conditions on the pieces of the three kernel terms, for the surfaces
`0, 2, 3`. -/
structure Joint (side : Bool) (surf : ℕ) (small : Prop) (p1 p2 p3 : Pc) : Prop where
  h1 : adm ⟨o1 surf, 0, 0⟩ p1.i p1.j p1.m1 p1.m2 = true
  h2 : adm ⟨o2 surf, 0, r2 side surf⟩ p2.i p2.j p2.m1 p2.m2 = true
  h3 : adm ⟨o3 surf, 0, r3 side surf⟩ p3.i p3.j p3.m1 p3.m2 = true
  e1 : small → p1.i = p3.j ∧ p1.j = p2.j
  e2 : small → surf = 2 → p2 = p3
  e3 : small → surf = 0 → 3 * p3.j + zn p3.j p3.m1 p3.m2 ≤ 3 * p2.j + zn p2.j p2.m1 p2.m2 ∧
    3 * p2.j + zn p2.j p2.m1 p2.m2 ≤ 3 * p3.j + zn p3.j p3.m1 p3.m2 + 1

/-- `S` is at most the bound on the three pieces. -/
def BoundOn (side : Bool) (surf : ℕ) (X : Box6) (R1 R2 R3 : Option Rate) (p1 p2 p3 : Pc)
    (S : ℤ) : Prop :=
  S ≤ pieceV R1 ⟨0, 0, 0⟩ X.b (rf side X.c) (rf side X.A) p1 +
    pieceV R2 ⟨0, 0, r2 side surf⟩ X.a (rf side X.c) (rf side X.B) p2 +
      pieceV R3 ⟨0, 0, r3 side surf⟩ X.a X.b X.C p3

lemma pieceV_flag (R : Option Rate) (o z o' z' r : ℕ) (X Y D : Gv) (p : Pc) :
    pieceV R ⟨o, z, r⟩ X Y D p = pieceV R ⟨o', z', r⟩ X Y D p := by cases R <;> rfl

lemma cell_rng {X : Gv} {x : ℝ} (h : InW X x) {i : ℕ} (hi : i < 4) (h0 : (i : ℝ) ≤ x)
    (h1 : x ≤ i + 1) : (rng 3 X).1 ≤ i ∧ i ≤ (rng 3 X).1 + (rng 3 X).2 :=
  rng_sound h h0 h1 (by omega)

theorem totalB_le {side : Bool} {surf : ℕ} {X : Box6} {R1 R2 R3 : Option Rate}
    {x y z A B C : ℝ} {small : Prop} {p1 p2 p3 : Pc} (hb : BoxIn side X x y z A B C)
    (hs : surf = 0 ∨ surf = 2 ∨ surf = 3) (hj : Joint side surf small p1 p2 p3)
    (i1 : p1.In y z A) (i2 : p2.In x z B) (i3 : p3.In x y C) :
    BoundOn side surf X R1 R2 R3 p1 p2 p3 (totalB side surf X R1 R2 R3) := by
  have k1 := ker_le (R := R1) i1 hb.b.1 hb.c.1 hb.A hj.h1 (cell_rng hb.b i1.hi i1.x0 i1.x1)
    (cell_rng hb.c i1.hj i1.y0 i1.y1)
  have k2 := ker_le (R := R2) i2 hb.a.1 hb.c.1 hb.B hj.h2 (cell_rng hb.a i2.hi i2.x0 i2.x1)
    (cell_rng hb.c i2.hj i2.y0 i2.y1)
  have k3 := ker_le (R := R3) i3 hb.a.1 hb.b.1 hb.C hj.h3 (cell_rng hb.a i3.hi i3.x0 i3.x1)
    (cell_rng hb.b i3.hj i3.y0 i3.y1)
  rw [pieceV_flag _ _ _ 0 0] at k1 k2 k3
  have e4 : Nat.beq surf 4 = false := by rcases hs with rfl | rfl | rfl <;> rfl
  have e1 : Nat.beq surf 1 = false := by rcases hs with rfl | rfl | rfl <;> rfl
  simp only [BoundOn, totalB, e4, e1, Bool.cond_false]
  linarith

theorem totalS_le {side : Bool} {surf : ℕ} {X : Box6} {R1 R2 R3 : Option Rate}
    {x y z A B C : ℝ} {small : Prop} {p1 p2 p3 : Pc} (hb : BoxIn side X x y z A B C)
    (hs : surf = 0 ∨ surf = 2) (hj : Joint side surf small p1 p2 p3) (ha : small)
    (hx : x < 1 / 2) (i1 : p1.In y z A) (i2 : p2.In x z B) (i3 : p3.In x y C) :
    BoundOn side surf X R1 R2 R3 p1 p2 p3 (totalS side surf X R1 R2 R3) := by
  obtain ⟨c1, c2⟩ := hj.e1 ha
  have z0 {p : Pc} (h : (p.i : ℝ) ≤ x) : p.i = 0 := by
    by_contra h1
    have : (1 : ℝ) ≤ p.i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
    linarith
  have hi2 := z0 i2.x0
  have hi3 := z0 i3.x0
  obtain ⟨i, j, k3, m1, m2⟩ := p3
  obtain ⟨i', j', k2, m1', m2'⟩ := p2
  simp only at hi2 hi3 c1 c2
  subst hi2 hi3
  obtain ⟨q3, w3⟩ := zone_of i3 hx
  obtain ⟨q2, -⟩ := zone_of i2 hx
  have a3 := adm_zone q3 hj.h3
  have a2 := adm_zone q2 hj.h2
  have k1 := ker_le (R := R1) (ri := (p1.i, 0)) (rj := (p1.j, 0)) i1 hb.b.1 hb.c.1 hb.A hj.h1
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have k2 := ker_le (R := R2) (ri := (0, 0)) (rj := (j', 0)) i2 hb.a.1 hb.c.1 hb.B a2
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have k3 := ker_le (R := R3) (ri := (0, 0)) (rj := (j, 0)) i3 hb.a.1 hb.b.1 hb.C a3
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  rw [c1, c2] at k1
  rw [pieceV_flag _ _ _ 0 0] at k1 k2 k3
  -- the step between the zones
  obtain ⟨e, he, hz⟩ : ∃ e, e ≤ (bif Nat.beq surf 2 then 0 else 1) ∧
      3 * j' + zn j' m1' m2' = 3 * j + zn j m1 m2 + e := by
    rcases hs with rfl | rfl
    · have h := hj.e3 ha rfl
      simp only at h
      refine ⟨3 * j' + zn j' m1' m2' - (3 * j + zn j m1 m2), ?_, by omega⟩
      change _ ≤ 1
      omega
    · have h := hj.e2 ha rfl
      simp only [Pc.mk.injEq] at h
      obtain ⟨-, rfl, -, rfl, rfl⟩ := h
      exact ⟨0, le_rfl, rfl⟩
  have n2 := zn_le j' m1' m2'
  have n3 := zn_le j m1 m2
  have rj := cell_rng hb.b i3.hj i3.y0 i3.y1
  have rj' := cell_rng hb.c i2.hj i2.y0 i2.y1
  simp only at rj rj'
  have lv := loc_sound hb.b.1 i3.y0 i3.y1
  have lx := hb.a.1
  simp only at lv
  refine (loop_le _ _ _ j rj.1 rj.2).trans ?_
  refine (loop_le _ 2 0 (zn j m1 m2) (Nat.zero_le _) (by omega)).trans ?_
  have hc : (match (motive := ℕ → Bool) zn j m1 m2 with
        | 0 => Nat.ble (loc X.b j).lo X.a.hi
        | 1 => Nat.ble X.a.lo (loc X.b j).hi && Nat.ble ((loc X.b j).lo + X.a.lo) 1024
        | _ => Nat.ble 1024 ((loc X.b j).hi + X.a.hi)) = true := by
    obtain ⟨l1, l2⟩ := lv
    obtain ⟨l3, l4⟩ := lx
    rcases w3 with ⟨h, h1⟩ | ⟨h, h1, h2⟩ | ⟨h, h1⟩ <;> rw [h]
    · simp only [ble_iff]
      have : ((loc X.b j).lo : ℝ) ≤ X.a.hi := by linarith
      exact_mod_cast this
    · simp only [Bool.and_eq_true, ble_iff]
      constructor
      · have : (X.a.lo : ℝ) ≤ (loc X.b j).hi := by linarith
        exact_mod_cast this
      · have : ((loc X.b j).lo : ℝ) + X.a.lo ≤ 1024 := by linarith
        exact_mod_cast this
    · simp only [ble_iff]
      have : (1024 : ℝ) ≤ (loc X.b j).hi + X.a.hi := by linarith
      exact_mod_cast this
  refine le_trans (le_of_eq (congrArg (fun b => bif b then _ else big) hc)) ?_
  rw [Bool.cond_true]
  have k0 := loop_le (fun e =>
            bif Nat.ble (rng 3 (rf side X.c)).1 ((3 * j + zn j m1 m2 + e) / 3) &&
                Nat.ble ((3 * j + zn j m1 m2 + e) / 3)
                  ((rng 3 (rf side X.c)).1 + (rng 3 (rf side X.c)).2) then
              ker R1 ⟨o1 surf, 0, 0⟩ (j, 0) ((3 * j + zn j m1 m2 + e) / 3, 0) X.b (rf side X.c)
                  (rf side X.A) +
                ker R2 ⟨o2 surf, (3 * j + zn j m1 m2 + e) % 3 + 1, r2 side surf⟩ (0, 0)
                  ((3 * j + zn j m1 m2 + e) / 3, 0) X.a (rf side X.c) (rf side X.B)
            else big) (bif Nat.beq surf 2 then 0 else 1) 0 e (Nat.zero_le _) (by omega)
  have hd : (3 * j + zn j m1 m2 + e) / 3 = j' := by omega
  have hm : (3 * j + zn j m1 m2 + e) % 3 = zn j' m1' m2' := by omega
  have hr : (Nat.ble (rng 3 (rf side X.c)).1 j' &&
      Nat.ble j' ((rng 3 (rf side X.c)).1 + (rng 3 (rf side X.c)).2)) = true := by
    simp only [Bool.and_eq_true, ble_iff]; exact rj'
  simp only [hd, hm, hr, Bool.cond_true] at k0
  linarith

/-- **The sum of the kernel terms**, surfaces `0, 2, 3`. -/
theorem total_le {side : Bool} {surf : ℕ} {X : Box6} {R1 R2 R3 : Option Rate}
    {x y z A B C : ℝ} {p1 p2 p3 : Pc} (hb : BoxIn side X x y z A B C)
    (hs : surf = 0 ∨ surf = 2 ∨ surf = 3) (hj : Joint side surf (X.a.hi ≤ 341) p1 p2 p3)
    (i1 : p1.In y z A) (i2 : p2.In x z B) (i3 : p3.In x y C) :
    BoundOn side surf X R1 R2 R3 p1 p2 p3 (total side surf X R1 R2 R3) := by
  rw [total_eq]
  cases h : (Nat.ble X.a.hi 341 && (Nat.beq surf 0 || Nat.beq surf 2))
  · exact totalB_le hb hs hj i1 i2 i3
  · simp only [Bool.and_eq_true, Bool.or_eq_true, ble_iff, beq_iff] at h
    refine totalS_le hb h.2 hj h.1 ?_ i1 i2 i3
    have h1 := hb.a.1.2
    have h2 : (X.a.hi : ℝ) ≤ 341 := by exact_mod_cast h.1
    linarith

/-- The sum of the kernel terms on the surface `a = b`: the first two terms agree. -/
theorem total_le_one {side : Bool} {X : Box6} {R1 R2 R3 : Option Rate} {x z A B C : ℝ}
    {p1 p3 : Pc} (hb : BoxIn side X x x z A B C)
    (h3 : p3.i = p3.j ∧ p3.m1 = false) (hr : side = true → 4 < x + x)
    (i1 : p1.In x z A) (i3 : p3.In x x C) : total side 1 X R1 R2 R3 ≤
      2 * pieceV R1 ⟨0, 0, 0⟩ X.b (rf side X.c) (rf side X.A) p1 +
        pieceV R3 ⟨0, 0, r3 side 1⟩ X.a X.b X.C p3 := by
  have a1 := adm_of (o := 0) (r := 0) i1 (.inl rfl) (.inl rfl)
  have a3 := adm_of (o := 2) (r := r3 side 1) i3 (.inr (.inr ⟨rfl, h3⟩))
    (by cases side; exacts [.inl rfl, .inr (hr rfl)])
  have k1 := ker_le (R := R1) i1 hb.b.1 hb.c.1 hb.A a1 (cell_rng hb.b i1.hi i1.x0 i1.x1)
    (cell_rng hb.c i1.hj i1.y0 i1.y1)
  have k3 := ker_le (R := R3) i3 hb.a.1 hb.b.1 hb.C a3 (cell_rng hb.a i3.hi i3.x0 i3.x1)
    (cell_rng hb.b i3.hj i3.y0 i3.y1)
  rw [pieceV_flag _ _ _ 0 0] at k1 k3
  have e : total side 1 X R1 R2 R3 = 2 * ker R1 ⟨0, 0, 0⟩ (rng 3 X.b) (rng 3 (rf side X.c)) X.b
      (rf side X.c) (rf side X.A) +
        ker R3 ⟨2, 0, r3 side 1⟩ (rng 3 X.a) (rng 3 X.b) X.a X.b X.C := by
    rw [total_eq]
    have : (Nat.beq 1 0 || Nat.beq 1 2) = false := rfl
    rw [this, Bool.and_false]; rfl
  rw [e]; linarith

/-- The sum of the kernel terms on the surface `b = π / 2`, where `c < b`. -/
theorem total_le_four {X : Box6} {R1 R2 R3 : Option Rate} {x y z A B C : ℝ} {p1 p2 p3 : Pc}
    (hb : BoxIn false X x y z A B C) (hzy : z < y) (hxy : x < y) (hxz : 4 < x + z)
    (hxy' : 4 < x + y) (i1 : p1.In z y A) (i2 : p2.In x z B) (i3 : p3.In x y C) :
    total false 4 X R1 R2 R3 ≤ pieceV R1 ⟨0, 0, 0⟩ X.c X.b X.A p1 +
      pieceV R2 ⟨0, 0, 1⟩ X.a X.c X.B p2 + pieceV R3 ⟨0, 0, 1⟩ X.a X.b X.C p3 := by
  have a1 := adm_of (o := 1) (r := 0) i1 (.inr (.inl ⟨rfl, hzy⟩)) (.inl rfl)
  have a2 := adm_of (o := 0) (r := 1) i2 (.inl rfl) (.inr hxz)
  have a3 := adm_of (o := 1) (r := 1) i3 (.inr (.inl ⟨rfl, hxy⟩)) (.inr hxy')
  have hc : InW X.c z := hb.c
  have hA : InW X.A A := hb.A
  have hB : InW X.B B := hb.B
  have k1 := ker_le (R := R1) i1 hc.1 hb.b.1 hA a1 (cell_rng hc i1.hi i1.x0 i1.x1)
    (cell_rng hb.b i1.hj i1.y0 i1.y1)
  have k2 := ker_le (R := R2) i2 hb.a.1 hc.1 hB a2 (cell_rng hb.a i2.hi i2.x0 i2.x1)
    (cell_rng hc i2.hj i2.y0 i2.y1)
  have k3 := ker_le (R := R3) i3 hb.a.1 hb.b.1 hb.C a3 (cell_rng hb.a i3.hi i3.x0 i3.x1)
    (cell_rng hb.b i3.hj i3.y0 i3.y1)
  rw [pieceV_flag _ _ _ 0 0] at k1 k2 k3
  have e : total false 4 X R1 R2 R3 = ker R1 ⟨1, 0, 0⟩ (rng 3 X.c) (rng 3 X.b) X.c X.b X.A +
      ker R2 ⟨0, 0, 1⟩ (rng 3 X.a) (rng 3 X.c) X.a X.c X.B +
        ker R3 ⟨1, 0, 1⟩ (rng 3 X.a) (rng 3 X.b) X.a X.b X.C := by
    rw [total_eq]
    have : (Nat.beq 4 0 || Nat.beq 4 2) = false := rfl
    rw [this, Bool.and_false]; rfl
  rw [e]; linarith

/-- Joint pieces exist on the surfaces `0, 2, 3`. -/
theorem exists_joint {side : Bool} {surf : ℕ} {small : Prop} {x y z A B C : ℝ}
    (hs : surf = 0 ∨ surf = 2 ∨ surf = 3) (x0 : 0 < x) (hxy : x < y) (hy : y ≤ 4)
    (hz : z ≤ 4) (h0 : surf = 0 → y < z ∧ z < x + y) (h2 : surf = 2 → y = z ∧ B = C ∧ side = false)
    (h3 : surf = 3 → y = z) (hr : side = true → 4 < x + y) (ha : small → x ≤ 1 / 3)
    (hA : 0 ≤ A ∧ A ≤ 8) (hB : 0 ≤ B ∧ B ≤ 8) (hC : 0 ≤ C ∧ C ≤ 8) :
    ∃ p1 p2 p3, Joint side surf small p1 p2 p3 ∧ p1.In y z A ∧ p2.In x z B ∧ p3.In x y C := by
  have hyz : y ≤ z := by
    rcases hs with rfl | rfl | rfl
    exacts [(h0 rfl).1.le, (h2 rfl).1.le, (h3 rfl).le]
  obtain ⟨i, hi⟩ := exists_Cell (n := 4) (x := x) (by norm_num) x0.le (by push_cast; linarith)
  obtain ⟨j, hj⟩ := exists_Cell (n := 4) (x := y) (by norm_num) (by linarith)
    (by push_cast; linarith)
  obtain ⟨p3, i3, c3, c3'⟩ := exists_piece hi hj hC.1 hC.2
  have a3 : adm ⟨o3 surf, 0, r3 side surf⟩ p3.i p3.j p3.m1 p3.m2 = true := by
    refine adm_of i3 (.inr (.inl ⟨by rcases hs with rfl | rfl | rfl <;> rfl, hxy⟩)) ?_
    cases side
    · left; rcases hs with rfl | rfl | rfl <;> rfl
    · exact .inr (hr rfl)
  have a2 {p2 : Pc} (i2 : p2.In x z B) :
      adm ⟨o2 surf, 0, r2 side surf⟩ p2.i p2.j p2.m1 p2.m2 = true := by
    refine adm_of i2 (.inr (.inl ⟨by rcases hs with rfl | rfl | rfl <;> rfl, by linarith⟩)) ?_
    cases side
    · left; rcases hs with rfl | rfl | rfl <;> rfl
    · exact .inr (by linarith [hr rfl])
  by_cases h : surf = 0
  · subst h
    obtain ⟨g1, g2⟩ := h0 rfl
    obtain ⟨l, hl⟩ := exists_Cell (n := 4) (x := z) (by norm_num) (by linarith)
      (by push_cast; linarith)
    obtain ⟨p1, i1, c1, c1'⟩ := exists_piece hj hl hA.1 hA.2
    obtain ⟨p2, i2, c2, c2'⟩ := exists_piece hi hl hB.1 hB.2
    refine ⟨p1, p2, p3, ⟨adm_of i1 (.inr (.inl ⟨rfl, g1⟩)) (.inl rfl), a2 i2, a3,
      fun _ => ⟨by rw [c1, c3'], by rw [c1', c2']⟩, fun _ h => absurd h (by norm_num),
      fun hsm _ => ?_⟩, i1, i2, i3⟩
    have hx := ha hsm
    have z0 {p : Pc} (h : (p.i : ℝ) ≤ x) : p.i = 0 := by
      by_contra h1
      have : (1 : ℝ) ≤ p.i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      linarith
    have q2 := z0 i2.x0
    have q3 := z0 i3.x0
    obtain ⟨i', j', k', m1', m2'⟩ := p2
    obtain ⟨i'', j'', k'', m1'', m2''⟩ := p3
    simp only at q2 q3
    subst q2 q3
    exact zone_step hx g1 (by linarith) i3.y0 i3.y1 i2.y0 i2.y1 (zone_of i3 (by linarith)).2
      (zone_of i2 (by linarith)).2
  · have e : y = z := by
      rcases hs with rfl | rfl | rfl
      exacts [absurd rfl h, (h2 rfl).1, h3 rfl]
    subst e
    obtain ⟨p1, i1, c1, c1', c1''⟩ := exists_piece_diag hj hA.1 hA.2
    have a1 : adm ⟨o1 surf, 0, 0⟩ p1.i p1.j p1.m1 p1.m2 = true := by
      refine adm_of i1 (.inr (.inr ⟨?_, by rw [c1, c1'], c1''⟩)) (.inl rfl)
      rcases hs with rfl | rfl | rfl
      exacts [absurd rfl h, rfl, rfl]
    by_cases h' : surf = 2
    · subst h'
      obtain ⟨-, rfl, rfl⟩ := h2 rfl
      exact ⟨p1, p3, p3, ⟨a1, a2 i3, a3, fun _ => ⟨by rw [c1, c3'], by rw [c1', c3']⟩,
        fun _ _ => rfl, fun _ h => absurd h (by norm_num)⟩, i1, i3, i3⟩
    · obtain ⟨p2, i2, c2, c2'⟩ := exists_piece hi hj hB.1 hB.2
      exact ⟨p1, p2, p3, ⟨a1, a2 i2, a3, fun _ => ⟨by rw [c1, c3'], by rw [c1', c2']⟩,
        fun _ h => absurd h h', fun _ h0 => absurd h0 h⟩, i1, i2, i3⟩

end FejesToth.Chk
