module

public import FejesToth.CertArithSound

/-!
# Soundness of the kernel bounds of the box checker

* `lo4_sound`, `vl_sound`, `gr_sound`: bounds for the value and for the directional derivative of
  the kernel polynomial on a piece;
* `ok_of`: a piece which meets the box and satisfies the side conditions is not skipped;
* `rng_sound`, `ker_le`: the loops visit every piece which contains a point of the box.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

/-- The number `x`, in cell units, lies in the closed range `X`. -/
def InL (X : Gv) (x : ℝ) : Prop := (X.lo : ℝ) ≤ 1024 * x ∧ 1024 * x ≤ X.hi

lemma InL.compl {X : Gv} {x : ℝ} (h : InL X x) (h1 : x ≤ 1) :
    InL ⟨1024 - X.hi, 1024 - X.lo⟩ (1 - x) := by
  constructor
  · rcases le_total X.hi 1024 with h2 | h2
    · rw [Nat.cast_sub h2]; push_cast; linarith [h.2]
    · rw [Nat.sub_eq_zero_of_le h2]; push_cast; linarith
  · have h2 : X.lo ≤ 1024 := by
      have : (X.lo : ℝ) ≤ 1024 := by linarith [h.1]
      exact_mod_cast this
    rw [Nat.cast_sub h2]; push_cast; linarith [h.1]

/-! ### Multilinear bounds -/

lemma aff_ge {m p q l h t : ℝ} (h1 : m ≤ p + q * l) (h2 : m ≤ p + q * h) (hl : l ≤ t)
    (hh : t ≤ h) : m ≤ p + q * t := by
  rcases le_total 0 q with hq | hq
  · linarith [mul_le_mul_of_nonneg_left hl hq]
  · linarith [mul_le_mul_of_nonpos_left hh hq]

lemma lin2_cast (c0 c1 c2 c3 : ℤ) (v w : ℕ) : (lin2 c0 c1 c2 c3 v w : ℝ) =
    1048576 * c0 + 1024 * (c1 * v + c2 * w) + c3 * (v * w) := by
  have : lin2 c0 c1 c2 c3 v w = (c0 * 1024 + (c1 * (v : ℤ) + c2 * (w : ℤ))) * 1024 +
    c3 * ((v * w : ℕ) : ℤ) := rfl
  rw [this]; push_cast; ring

lemma mlo_sound {d : Iv} {δ : ℝ} (hd : InI d δ) (x : ℤ) :
    (mlo x d : ℝ) ≤ x * δ * 1073741824 := by
  rw [inI_iff] at hd
  rw [mlo, nonneg_iff]
  by_cases h : 0 ≤ x
  · rw [decide_eq_true h, Bool.cond_true, imul_eq]
    have h' : (0 : ℝ) ≤ x := by exact_mod_cast h
    push_cast; linarith [mul_le_mul_of_nonneg_left hd.1 h']
  · rw [decide_eq_false h, Bool.cond_false, imul_eq]
    have h' : (x : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast; linarith [mul_le_mul_of_nonpos_left hd.2 h']

/-- The bilinear form with coefficients `c` times a rate, bounded by its corner values. -/
theorem lo4_sound {V W : Gv} {d : Iv} {v w δ : ℝ} (hv : InL V v) (hw : InL W w) (hd : InI d δ)
    (c0 c1 c2 c3 : ℤ) : (lo4 c0 c1 c2 c3 V W d : ℝ) ≤
      1125899906842624 * ((c0 + c1 * v + c2 * w + c3 * (v * w)) * δ) := by
  have key (a b : ℕ) (h : lo4 c0 c1 c2 c3 V W d ≤ mlo (lin2 c0 c1 c2 c3 a b) d) :
      (lo4 c0 c1 c2 c3 V W d : ℝ) ≤
        (1048576 * c0 + 1024 * (c1 * a + c2 * b) + c3 * (a * b)) * δ * 1073741824 := by
    rw [← lin2_cast]
    exact (Int.cast_le.2 h).trans (mlo_sound hd _)
  have k1 := key V.lo W.lo (by
    simp only [lo4, imin_eq]; exact (min_le_left _ _).trans (min_le_left _ _))
  have k2 := key V.lo W.hi (by
    simp only [lo4, imin_eq]; exact (min_le_left _ _).trans (min_le_right _ _))
  have k3 := key V.hi W.lo (by
    simp only [lo4, imin_eq]; exact (min_le_right _ _).trans (min_le_left _ _))
  have k4 := key V.hi W.hi (by
    simp only [lo4, imin_eq]; exact (min_le_right _ _).trans (min_le_right _ _))
  generalize ((lo4 c0 c1 c2 c3 V W d : ℤ) : ℝ) = m at *
  have e (a b : ℝ) : (1048576 * c0 + 1024 * (c1 * a + c2 * b) + c3 * (a * b)) * δ * 1073741824 =
      ((1048576 * c0 + 1024 * c2 * b) * δ * 1073741824) +
        ((1024 * c1 + c3 * b) * δ * 1073741824) * a := by ring
  have e' (a b : ℝ) : (1048576 * c0 + 1024 * (c1 * a + c2 * b) + c3 * (a * b)) * δ * 1073741824 =
      ((1048576 * c0 + 1024 * c1 * a) * δ * 1073741824) +
        ((1024 * c2 + c3 * a) * δ * 1073741824) * b := by ring
  have q1 : m ≤ (1048576 * c0 + 1024 * (c1 * (1024 * v) + c2 * W.lo) + c3 * ((1024 * v) * W.lo)) *
      δ * 1073741824 := by
    rw [e] at k1 k3 ⊢; exact aff_ge k1 k3 hv.1 hv.2
  have q2 : m ≤ (1048576 * c0 + 1024 * (c1 * (1024 * v) + c2 * W.hi) + c3 * ((1024 * v) * W.hi)) *
      δ * 1073741824 := by
    rw [e] at k2 k4 ⊢; exact aff_ge k2 k4 hv.1 hv.2
  rw [e'] at q1 q2
  have q3 := aff_ge q1 q2 hw.1 hw.2
  rw [← e'] at q3
  linarith

lemma cor_cast (c : ℕ) (u v w : ℕ) : (cor c u v w : ℝ) =
    1073741824 * poly (fl c) (u / 1024) (v / 1024) (w / 1024) := by
  have : cor c u v w = lin2 (fl c 0) (fl c 4) (fl c 2) (fl c 6) u v * 1024 +
    lin2 (fl c 1) (fl c 5) (fl c 3) (fl c 7) u v * (w : ℤ) := rfl
  rw [this]; push_cast [lin2_cast]; unfold poly; ring

lemma aff_le {m p q l h t : ℝ} (h1 : p + q * l ≤ m) (h2 : p + q * h ≤ m) (hl : l ≤ t)
    (hh : t ≤ h) : p + q * t ≤ m := by
  have := aff_ge (m := -m) (p := -p) (q := -q) (by linarith) (by linarith) hl hh
  linarith

/-- The value of the kernel polynomial plus the side term, bounded by its corner values. -/
theorem vl_sound {i j : ℕ} {U V W : Gv} {u v w : ℝ} (hu : InL U u) (hv : InL V v) (hw : InL W w)
    (c : ℕ) : 1073741824 * (poly (fl c) u v w + 3000 * ((i + u) + (j + v))) ≤
      (vl i j U V W c : ℝ) := by
  have key (a b e : ℕ) (h : Int.add (cor c a b e)
      (Int.ofNat (3145728000 * (1024 * (i + j) + a + b))) ≤ vl i j U V W c) :
      1073741824 * (poly (fl c) (a / 1024) (b / 1024) (e / 1024) +
        3000 * ((i + (a / 1024 : ℝ)) + (j + (b / 1024 : ℝ)))) ≤ (vl i j U V W c : ℝ) := by
    refine le_trans (le_of_eq ?_) (Int.cast_le.2 h)
    have : Int.add (cor c a b e) (Int.ofNat (3145728000 * (1024 * (i + j) + a + b))) =
      cor c a b e + ((3145728000 * (1024 * (i + j) + a + b) : ℕ) : ℤ) := rfl
    rw [this]; push_cast [cor_cast]; ring
  have k1 := key U.lo V.lo W.lo (by
    simp only [vl, imax_eq]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have k2 := key U.lo V.lo W.hi (by
    simp only [vl, imax_eq]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have k3 := key U.lo V.hi W.lo (by
    simp only [vl, imax_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have k4 := key U.lo V.hi W.hi (by
    simp only [vl, imax_eq]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have k5 := key U.hi V.lo W.lo (by
    simp only [vl, imax_eq]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have k6 := key U.hi V.lo W.hi (by
    simp only [vl, imax_eq]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have k7 := key U.hi V.hi W.lo (by
    simp only [vl, imax_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have k8 := key U.hi V.hi W.hi (by
    simp only [vl, imax_eq]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  generalize ((vl i j U V W c : ℤ) : ℝ) = m at *
  have bd {X : Gv} {x : ℝ} (h : InL X x) : (X.lo / 1024 : ℝ) ≤ x ∧ x ≤ X.hi / 1024 := by
    constructor <;> linarith [h.1, h.2]
  have eu (a b e : ℝ) : 1073741824 * (poly (fl c) a b e + 3000 * ((i + a) + (j + b))) =
      1073741824 * (poly (fl c) 0 b e + 3000 * (i + (j + b))) + 1073741824 *
        (fl c 4 + fl c 5 * e + fl c 6 * b + fl c 7 * (b * e) + 3000) * a := by unfold poly; ring
  have ev (a b e : ℝ) : 1073741824 * (poly (fl c) a b e + 3000 * ((i + a) + (j + b))) =
      1073741824 * (poly (fl c) a 0 e + 3000 * ((i + a) + j)) + 1073741824 *
        (fl c 2 + fl c 3 * e + fl c 6 * a + fl c 7 * (a * e) + 3000) * b := by unfold poly; ring
  have ew (a b e : ℝ) : 1073741824 * (poly (fl c) a b e + 3000 * ((i + a) + (j + b))) =
      1073741824 * (poly (fl c) a b 0 + 3000 * ((i + a) + (j + b))) + 1073741824 *
        (fl c 1 + fl c 3 * b + fl c 5 * a + fl c 7 * (a * b)) * e := by unfold poly; ring
  have su {b e : ℝ} (h1 : 1073741824 * (poly (fl c) (U.lo / 1024) b e +
      3000 * ((i + (U.lo / 1024 : ℝ)) + (j + b))) ≤ m) (h2 : 1073741824 *
        (poly (fl c) (U.hi / 1024) b e + 3000 * ((i + (U.hi / 1024 : ℝ)) + (j + b))) ≤ m) :
      1073741824 * (poly (fl c) u b e + 3000 * ((i + u) + (j + b))) ≤ m := by
    rw [eu] at h1 h2 ⊢; exact aff_le h1 h2 (bd hu).1 (bd hu).2
  have sv {e : ℝ} (h1 : 1073741824 * (poly (fl c) u (V.lo / 1024) e +
      3000 * ((i + u) + (j + (V.lo / 1024 : ℝ)))) ≤ m) (h2 : 1073741824 *
        (poly (fl c) u (V.hi / 1024) e + 3000 * ((i + u) + (j + (V.hi / 1024 : ℝ)))) ≤ m) :
      1073741824 * (poly (fl c) u v e + 3000 * ((i + u) + (j + v))) ≤ m := by
    rw [ev] at h1 h2 ⊢; exact aff_le h1 h2 (bd hv).1 (bd hv).2
  have f1 := sv (su k1 k5) (su k3 k7)
  have f2 := sv (su k2 k6) (su k4 k8)
  rw [ew] at f1 f2 ⊢
  exact aff_le f1 f2 (bd hw).1 (bd hw).2

/-! ### Directional derivatives -/

/-- The derivative of `poly c` in the direction `(dx, dy, dd)`. -/
noncomputable def dpoly (c : ℕ → ℤ) (u v w dx dy dd : ℝ) : ℝ :=
  (c 4 + c 6 * v + c 5 * w + c 7 * (v * w)) * dx + (c 2 + c 6 * u + c 3 * w + c 7 * (u * w)) * dy +
    (c 1 + c 5 * u + c 3 * v + c 7 * (u * v)) * dd

theorem gr_sound {F : Fl} {X U V W : Gv} {j : ℕ} {m1 m2 : Bool} {c : ℕ} {Dx Dy D : Iv}
    {u v w dx dy dd : ℝ} (hu : InL U u) (hv : InL V v) (hw : InL W w) (hx : InI Dx dx)
    (hy : InI Dy dy) (hd : InI D dd) : (gr false F X j U V W m1 m2 c Dx Dy D : ℝ) ≤
      1125899906842624 * dpoly (fl c) u v w dx dy dd := by
  have h1 := lo4_sound hv hw hx (fl c 4) (fl c 6) (fl c 5) (fl c 7)
  have h2 := lo4_sound hu hw hy (fl c 2) (fl c 6) (fl c 3) (fl c 7)
  have h3 := lo4_sound hu hv hd (fl c 1) (fl c 5) (fl c 3) (fl c 7)
  simp only [gr, Bool.cond_false, iadd_eq]
  push_cast
  unfold dpoly
  linarith

/-- Does the angle coefficient at `u = 0` belong to `S = v`? -/
def esel (j : ℕ) (m1 m2 : Bool) : Bool :=
  bif m1 then !(Nat.ble 2 j) else bif m2 then Nat.ble 2 j else false

/-- The angle coefficient at `u = 0`. -/
def kap (j : ℕ) (m1 m2 : Bool) (c : ℕ) : ℤ :=
  bif m1 || m2 then (bif esel j m1 m2 then fl c 3 else fl c 1) else 0

set_option maxRecDepth 100000 in
lemma kap_table : ∀ j < 4, ∀ k < 8, ∀ m1 m2 : Bool, (m1 && m2) = false →
    fl (pc 0 j k (nb m1) (nb m2)) 1 =
      (if esel j m1 m2 then 0 else kap j m1 m2 (pc 0 j k (nb m1) (nb m2))) ∧
    fl (pc 0 j k (nb m1) (nb m2)) 3 = (if esel j m1 m2 then kap j m1 m2 (pc 0 j k (nb m1) (nb m2))
      else -kap j m1 m2 (pc 0 j k (nb m1) (nb m2))) := by decide +kernel

lemma ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp

lemma ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h]; simpa using h
  · rw [decide_eq_false h, ← Bool.not_eq_true]; simpa using h

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by simp

lemma beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · rw [decide_eq_true h]; simpa using h
  · rw [decide_eq_false h, ← Bool.not_eq_true]; simpa using h

/-- The derivative bound for a small first side `x`; `D` encloses `x` times the angular rate. -/
theorem gr_sound_ratio {F : Fl} {X U V W : Gv} {j k : ℕ} (hj : j < 4) (hk : k < 8) {m1 m2 : Bool}
    {Dx Dy D : Iv} {u v w dx dy dd : ℝ} (h0 : 0 < u) (hu2 : u < 1 / 2) (hX : InL X u)
    (hu : InL U u) (hv : InL V v)
    (hw : InL W w) (v0 : 0 ≤ v) (v1 : v ≤ 1) (hx : InI Dx dx) (hy : InI Dy dy)
    (hd : InI D (u * dd)) (hg : Diag 0 j m1 m2 u (j + v))
    (hr : F.rt = 2 → j = 3 → 2 * (1 - v) ≤ u) :
    (gr true F X j U V W m1 m2 (pc 0 j k (nb m1) (nb m2)) Dx Dy D : ℝ) ≤
      1125899906842624 * dpoly (fl (pc 0 j k (nb m1) (nb m2))) u v w dx dy dd := by
  have hm12 : (m1 && m2) = false := by
    obtain ⟨g1, g2⟩ := hg
    cases m1 <;> cases m2 <;> try rfl
    exfalso
    simp only [ite_true, foldU, Nat.zero_le, Nat.cast_zero, sub_zero] at g1 g2
    linarith
  obtain ⟨t1, t3⟩ := kap_table j hj k hk m1 m2 hm12
  generalize pc 0 j k (nb m1) (nb m2) = c at *
  have h1 := lo4_sound hv hw hx (fl c 4) (fl c 6) (fl c 5) (fl c 7)
  have h2 := lo4_sound hu hw hy (fl c 2) (fl c 6) (fl c 3) (fl c 7)
  -- the short side `s` of the ratio
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = if esel j m1 m2 then v else 1 - v := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; split_ifs <;> linarith
  obtain ⟨S, hS⟩ : ∃ S : Gv, S = bif esel j m1 m2 then V else ⟨1024 - V.hi, 1024 - V.lo⟩ :=
    ⟨_, rfl⟩
  have hSs : InL S s := by
    rw [hS, hs]; cases esel j m1 m2
    · simpa using hv.compl v1
    · simpa using hv
  -- the coefficient of the angular rate
  have hc : (fl c 1 : ℝ) + fl c 3 * v = kap j m1 m2 c * s := by
    rw [t1, t3, hs]; split_ifs <;> push_cast <;> ring
  have hk0 : (m1 || m2) = false → kap j m1 m2 c = 0 := by intro h; rw [kap, h]; rfl
  have hsu : (m1 || m2) = true → s ≤ u := by
    intro hm
    obtain ⟨g1, g2⟩ := hg
    simp only [foldU, Nat.zero_le, ite_true, Nat.cast_zero, sub_zero, add_sub_cancel_left] at g1 g2
    rw [hs, esel, ble_eq_decide]
    by_cases hj1 : j ≤ 1
    · have hd1 : decide (2 ≤ j) = false := by simp; omega
      simp only [hj1, ite_true, hd1] at g1 g2 ⊢
      cases m1 <;> cases m2 <;> simp_all
    · have hd1 : decide (2 ≤ j) = true := by simp; omega
      simp only [hj1, ite_false, hd1] at g1 g2 ⊢
      cases m1 <;> cases m2 <;> simp_all
      linarith
  obtain ⟨R, hR⟩ : ∃ R : Gv, R = bif m1 || m2 then ⟨S.lo * 1024 / X.hi,
      min (bif Nat.beq F.rt 2 && m1 && Nat.beq j 3 then 512 else 1024)
        (bif Nat.beq X.lo 0 then 1024 else (S.hi * 1024 + X.lo - 1) / X.lo)⟩ else ⟨0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨r, hr0⟩ : ∃ r : ℝ, r = if (m1 || m2) = true then s / u else 0 := ⟨_, rfl⟩
  have hRr : InL R r := by
    rw [hR, hr0]
    cases hm : (m1 || m2)
    · simp [InL]
    · simp only [Bool.cond_true, ite_true]
      have hsu := hsu hm
      have hXhi : (0 : ℝ) < X.hi := by linarith [hX.2]
      constructor
      · refine Nat.cast_div_le.trans ?_
        rw [div_le_iff₀ hXhi]
        have e : 1024 * (s / u) * X.hi = 1024 * s * (X.hi / u) := by ring
        have e2 : (1024 : ℝ) ≤ X.hi / u := by rw [le_div_iff₀ h0]; exact hX.2
        rw [e]; push_cast
        exact mul_le_mul hSs.1 e2 (by norm_num) (by positivity)
      · have hle : 1024 * (s / u) ≤ 1024 := by
          have : s / u ≤ 1 := by rw [div_le_one h0]; exact hsu
          linarith
        rw [Nat.cast_min]
        refine le_min ?_ ?_
        · cases hb : (Nat.beq F.rt 2 && m1 && Nat.beq j 3)
          · simpa using hle
          · simp only [Bool.and_eq_true, beq_iff] at hb
            obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
            have h4 := hr hb1 hb3
            have h5 : s = 1 - v := by
              rw [hs, esel, hb2, hb3]; simp
            have : s / u ≤ 1 / 2 := by rw [div_le_iff₀ h0, h5]; linarith
            rw [Bool.cond_true]
            push_cast; linarith
        · cases hb : Nat.beq X.lo 0
          · have hX0 : 0 < X.lo := by
              rw [beq_eq_decide, decide_eq_false_iff_not] at hb; omega
            have hX0' : (0 : ℝ) < X.lo := by exact_mod_cast hX0
            have h6 : S.hi * 1024 ≤ (S.hi * 1024 + X.lo - 1) / X.lo * X.lo := by
              have h7 := Nat.lt_div_mul_add (a := S.hi * 1024 + X.lo - 1) hX0
              omega
            have h6' : (S.hi : ℝ) * 1024 ≤ ((S.hi * 1024 + X.lo - 1) / X.lo : ℕ) * X.lo := by
              exact_mod_cast h6
            rw [Bool.cond_false]
            refine le_of_mul_le_mul_right (le_trans ?_ h6') hX0'
            have e : 1024 * (s / u) * X.lo = 1024 * s * (X.lo / u) := by ring
            have e2 : X.lo / u ≤ 1024 := by rw [div_le_iff₀ h0]; exact hX.1
            rw [e]
            exact mul_le_mul hSs.2 e2 (by positivity) (by positivity)
          · simpa using hle
  have h3 := lo4_sound hv hRr hd (fl c 5) (fl c 7) (kap j m1 m2 c) 0
  have hgr : gr true F X j U V W m1 m2 c Dx Dy D =
      lo4 (fl c 4) (fl c 6) (fl c 5) (fl c 7) V W Dx +
        lo4 (fl c 2) (fl c 6) (fl c 3) (fl c 7) U W Dy +
        lo4 (fl c 5) (fl c 7) (kap j m1 m2 c) 0 V R D := by
    rw [hR, hS]; rfl
  have hkr : (kap j m1 m2 c : ℝ) * r * u = kap j m1 m2 c * s := by
    rw [hr0]
    split_ifs with hm
    · field_simp
    · rw [hk0 (by simpa using hm)]; simp
  have e3 : ((fl c 5 : ℝ) + fl c 7 * v + kap j m1 m2 c * r + ((0 : ℤ) : ℝ) * (v * r)) * (u * dd) =
      (fl c 1 + fl c 5 * u + fl c 3 * v + fl c 7 * (u * v)) * dd := by
    linear_combination dd * hkr - dd * hc
  rw [e3] at h3
  rw [hgr]; push_cast
  unfold dpoly
  linarith

/-! ### Loops over the cells -/

/-- The number `x` lies in the range `X`; cell walls at the ends of a proper range are excluded. -/
def InW (X : Gv) (x : ℝ) : Prop :=
  InL X x ∧ (X.lo < X.hi → (1024 ∣ X.lo → (X.lo : ℝ) < 1024 * x) ∧
    (1024 ∣ X.hi → 1024 * x < X.hi))

lemma loop_le (f : ℕ → ℤ) : ∀ n s m : ℕ, s ≤ m → m ≤ s + n → loop f n s ≤ f m := by
  intro n
  induction n with
  | zero => intro s m h1 h2; obtain rfl : m = s := by omega
            exact le_rfl
  | succ n ih =>
    intro s m h1 h2
    rw [loop, imin_eq, seqN_eq]
    rcases h1.eq_or_lt with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (s + 1) m (by omega) (by omega))

/-- The range of cells contains every closed cell through the point. -/
theorem rng_sound {n i : ℕ} {X : Gv} {x : ℝ} (h : InW X x) (h0 : (i : ℝ) ≤ x) (h1 : x ≤ i + 1)
    (hn : i ≤ n) : (rng n X).1 ≤ i ∧ i ≤ (rng n X).1 + (rng n X).2 := by
  obtain ⟨⟨l1, l2⟩, hw⟩ := h
  have a1 : X.lo ≤ 1024 * (i + 1) := by
    have : (X.lo : ℝ) ≤ 1024 * (i + 1) := by linarith
    exact_mod_cast this
  have a2 : 1024 * i ≤ X.hi := by
    have : (1024 * i : ℝ) ≤ X.hi := by linarith
    exact_mod_cast this
  have a3 : X.lo ≤ X.hi := by
    have : (X.lo : ℝ) ≤ X.hi := by linarith
    exact_mod_cast this
  have a4 : X.lo < X.hi → X.lo = 1024 * (i + 1) → False := by
    intro h2 h3
    have h4 := (hw h2).1 ⟨_, h3⟩
    rw [h3] at h4; push_cast at h4; linarith
  have a5 : X.lo < X.hi → X.hi = 1024 * i → False := by
    intro h2 h3
    have h4 := (hw h2).2 ⟨_, h3⟩
    rw [h3] at h4; push_cast at h4; linarith
  rw [rng]
  cases hb : (Nat.beq X.lo X.hi && Nat.beq (X.lo % 1024) 0)
  · have hb' : ¬(X.lo = X.hi ∧ X.lo % 1024 = 0) := by
      rw [← beq_iff, ← beq_iff, ← Bool.and_eq_true, hb]; simp
    simp only [Bool.cond_false]
    have b1 : X.lo ≠ 1024 * (i + 1) := by
      intro h2
      rcases a3.lt_or_eq with h3 | h3
      · exact a4 h3 h2
      · exact hb' ⟨h3, by omega⟩
    have b2 : X.hi ≠ 1024 * i := by
      intro h2
      rcases a3.lt_or_eq with h3 | h3
      · exact a5 h3 h2
      · exact hb' ⟨h3, by omega⟩
    omega
  · simp only [Bool.and_eq_true, beq_iff] at hb
    obtain ⟨b1, b2⟩ := hb
    simp only [Bool.cond_true]
    cases hc : (Nat.beq X.lo 0 || Nat.beq (X.lo / 1024) (n + 1))
    · rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, beq_iff, beq_iff] at hc
      simp only [Bool.cond_false]; omega
    · simp only [Bool.or_eq_true, beq_iff] at hc
      simp only [Bool.cond_true]; omega

lemma loc_sound {i : ℕ} {X : Gv} {x : ℝ} (h : InL X x) (h0 : (i : ℝ) ≤ x) (h1 : x ≤ i + 1) :
    InL (loc X i) (x - i) := by
  obtain ⟨l1, l2⟩ := h
  have a2 : 1024 * i ≤ X.hi := by
    have : (1024 * i : ℝ) ≤ X.hi := by linarith
    exact_mod_cast this
  simp only [loc, seqN_eq]
  constructor
  · rcases le_total (1024 * i) X.lo with h2 | h2
    · rw [Nat.cast_sub h2]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h2]; push_cast; linarith
  · rw [Nat.cast_min, Nat.cast_sub a2]
    push_cast
    exact le_min (by linarith) (by linarith)

/-! ### Side conditions of the pieces -/

/-- The side conditions of a piece: order of the two sides, zone, and position of the sum. -/
def adm (F : Fl) (i j : ℕ) (m1 m2 : Bool) : Bool :=
  let fi := Nat.ble 2 i; let fj := Nat.ble 2 j
  (match F.ord with
    | 0 => true
    | 1 => bif Nat.beq i j then Bool.beq m1 fi else Nat.ble i j
    | _ => Nat.beq i j && Bool.beq m1 false) &&
  (match F.z with
    | 0 => true
    | 1 => Bool.beq m1 (Bool.not fj) && Bool.beq m2 fj
    | 2 => Bool.beq m1 false && Bool.beq m2 false
    | _ => Bool.beq m1 fj && Bool.beq m2 (Bool.not fj)) &&
  (bif Nat.beq F.rt 0 then true else
    bif Nat.beq (i + j) 3 then Bool.beq m1 (Nat.ble i 1) else Nat.ble 3 (i + j))

/-- The folded range. -/
def fold (i : ℕ) (U : Gv) : Gv :=
  ⟨bif Nat.ble 2 i then 1024 - U.hi else U.lo, bif Nat.ble 2 i then 1024 - U.lo else U.hi⟩

lemma fold_sound {i : ℕ} {U : Gv} {u : ℝ} (h : InL U u) (h1 : u ≤ 1) :
    InL (fold i U) (foldU i u) := by
  unfold fold foldU
  rw [ble_eq_decide]
  by_cases hi : i ≤ 1
  · rw [decide_eq_false (by omega), ite_eq_left hi]; exact h
  · rw [decide_eq_true (by omega), ite_eq_right hi]; exact h.compl h1

lemma ok_of {F : Fl} {i j : ℕ} {U V : Gv} {m1 m2 : Bool} {x y : ℝ} (hu : InL U (x - i))
    (hv : InL V (y - j)) (u1 : x ≤ i + 1) (v1 : y ≤ j + 1) (hd : Diag i j m1 m2 x y)
    (ha : adm F i j m1 m2 = true) : ok F i j U V m1 m2 = true := by
  have e : ok F i j U V m1 m2 = ((bif m1 then Nat.ble (fold j V).lo (fold i U).hi
      else Nat.ble (fold i U).lo (fold j V).hi) &&
      (bif m2 then Nat.ble 1024 ((fold i U).hi + (fold j V).hi) else
        Nat.ble ((fold i U).lo + (fold j V).lo) 1024) && adm F i j m1 m2) := by
    simp only [ok, adm, fold, Bool.and_assoc]
    rfl
  rw [e, ha, Bool.and_true]
  obtain ⟨p1, p2⟩ := fold_sound (i := i) hu (by linarith)
  obtain ⟨q1, q2⟩ := fold_sound (i := j) hv (by linarith)
  obtain ⟨g1, g2⟩ := hd
  rw [Bool.and_eq_true]
  constructor
  · cases m1
    · simp only [Bool.false_eq_true, ite_false] at g1
      rw [Bool.cond_false, ble_iff]
      have : ((fold i U).lo : ℝ) ≤ (fold j V).hi := by linarith
      exact_mod_cast this
    · simp only [ite_true] at g1
      rw [Bool.cond_true, ble_iff]
      have : ((fold j V).lo : ℝ) ≤ (fold i U).hi := by linarith
      exact_mod_cast this
  · cases m2
    · simp only [Bool.false_eq_true, ite_false] at g2
      rw [Bool.cond_false, ble_iff]
      have : ((fold i U).lo : ℝ) + (fold j V).lo ≤ 1024 := by linarith
      exact_mod_cast this
    · simp only [ite_true] at g2
      rw [Bool.cond_true, ble_iff]
      have : (1024 : ℝ) ≤ (fold i U).hi + (fold j V).hi := by linarith
      exact_mod_cast this

/-! ### One kernel term -/

/-- Soundness of the rates handed to `gr`; with the flag `q` the first side is small and the
angular rate is multiplied by it. -/
def Rate.Sound (r : Rate) (x dx dy dd : ℝ) : Prop :=
  InI r.dx dx ∧ InI r.dy dy ∧
    if r.q = true then 0 < x ∧ x < 1 / 2 ∧ InI r.d (x * dd) else InI r.d dd

/-- The bound of the checker on one piece. -/
def pieceV (R : Option Rate) (F : Fl) (X Y D : Gv) (p : Pc) : ℤ :=
  match R with
  | none => -vl p.i p.j (loc X p.i) (loc Y p.j) (loc D p.k) p.c
  | some r => gr r.q F X p.j (loc X p.i) (loc Y p.j) (loc D p.k) p.m1 p.m2 p.c r.dx r.dy r.d

theorem ker_le {R : Option Rate} {F : Fl} {ri rj : ℕ × ℕ} {X Y D : Gv} {x y d : ℝ} {p : Pc}
    (hp : p.In x y d) (hX : InL X x) (hY : InL Y y) (hD : InW D d)
    (hF : adm F p.i p.j p.m1 p.m2 = true) (hi : ri.1 ≤ p.i ∧ p.i ≤ ri.1 + ri.2)
    (hj : rj.1 ≤ p.j ∧ p.j ≤ rj.1 + rj.2) : ker R F ri rj X Y D ≤ pieceV R F X Y D p := by
  have hk := rng_sound (n := 7) hD hp.d0 hp.d1 (by have := hp.hk; omega)
  refine (loop_le _ _ _ p.i hi.1 hi.2).trans ?_
  refine (loop_le _ _ _ p.j hj.1 hj.2).trans ?_
  refine (loop_le _ _ _ p.k hk.1 hk.2).trans ?_
  have hok := ok_of (loc_sound hX hp.x0 hp.x1) (loc_sound hY hp.y0 hp.y1) hp.x1 hp.y1 hp.diag hF
  have e : piece R F X p.i p.j p.k (loc X p.i) (loc Y p.j) (loc D p.k) p.m1 p.m2 =
      pieceV R F X Y D p := by
    rw [piece, hok, Bool.cond_true, seqN_eq]; cases R <;> rfl
  rw [← e]
  simp only [imin_eq]
  generalize hm1 : p.m1 = m1
  generalize hm2 : p.m2 = m2
  cases m1 <;> cases m2
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem pieceV_none {F : Fl} {X Y D : Gv} {x y d : ℝ} {p : Pc} (hp : p.In x y d)
    (hX : InL X x) (hY : InL Y y) (hD : InL D d) : (pieceV none F X Y D p : ℝ) ≤
      -(1073741824 * (48000 / π * cellK x y d + 3000 * (x + y))) := by
  have h := vl_sound (i := p.i) (j := p.j) (loc_sound hX hp.x0 hp.x1) (loc_sound hY hp.y0 hp.y1)
    (loc_sound hD hp.d0 hp.d1) p.c
  rw [← cell_poly hp] at h
  simp only [pieceV]
  push_cast
  linarith

theorem pieceV_some {r : Rate} {F : Fl} {X Y D : Gv} {x y d dx dy dd : ℝ} {p : Pc}
    (hp : p.In x y d) (hX : InL X x) (hY : InL Y y) (hD : InL D d) (hr : r.Sound x dx dy dd)
    (h2 : F.rt = 2 → 2 * (4 - y) ≤ x) : (pieceV (some r) F X Y D p : ℝ) ≤
      1125899906842624 * dpoly (fl p.c) (x - p.i) (y - p.j) (d - p.k) dx dy dd := by
  obtain ⟨r1, r2, r3⟩ := hr
  have lx := loc_sound hX hp.x0 hp.x1
  have ly := loc_sound hY hp.y0 hp.y1
  have ld := loc_sound hD hp.d0 hp.d1
  obtain ⟨q, rx, ry, rd⟩ := r
  simp only [pieceV] at *
  cases q
  · exact gr_sound lx ly ld r1 r2 (by simpa using r3)
  · simp only [ite_true] at r3
    obtain ⟨x0, x1, r3⟩ := r3
    have hi : p.i = 0 := by
      have h1 := hp.x0
      by_contra h
      have : (1 : ℝ) ≤ p.i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
    obtain ⟨i, j, k, m1, m2⟩ := p
    simp only at hi
    subst hi
    have hy := hp.y0
    have hy' := hp.y1
    have hg := hp.diag
    simp only [Pc.c, Nat.cast_zero, sub_zero] at *
    refine gr_sound_ratio hp.hj hp.hk x0 x1 hX lx ly ld (by linarith) (by linarith) r1 r2 r3
      (by rwa [add_sub_cancel]) ?_
    intro h3 h4
    have := h2 h3
    have h5 : j = 3 := h4
    rw [h5]; push_cast; linarith

end FejesToth.Chk
