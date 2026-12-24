module

public import FejesToth.CertSinTable

/-!
# Soundness of the packed tables of the box checker

* `InI I x`: the real `x` lies in the fixed-point interval `I`, in units of `2 ^ (-30)`;
* `rad n`: the angle `n π / 8192`, clipped at `π`;
* `sn_bounds`: the packed table is the integer part of `2 ^ 30 sin (k π / 8192)`;
* `sinG_sound`, `cosG_sound`, `xs_sound`: enclosures on a range of angles.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

/-! ### Strict evaluation and integer primitives -/

@[simp] lemma seqI_eq {α : Type} (x : ℤ) (f : ℤ → α) : seqI x f = f x := by
  unfold seqI; split <;> rfl

@[simp] lemma seqN_eq {α : Type} (x : ℕ) (f : ℕ → α) : seqN x f = f x := by
  unfold seqN; split <;> rfl

@[simp] lemma mk_eq (a b : ℤ) : mk a b = ⟨a, b⟩ := by simp [mk]

lemma iadd_eq (a b : ℤ) : Int.add a b = a + b := rfl

lemma isub_eq (a b : ℤ) : Int.sub a b = a - b := rfl

lemma imul_eq (a b : ℤ) : Int.mul a b = a * b := rfl

lemma ineg_eq (a : ℤ) : Int.neg a = -a := rfl

lemma nonneg_iff (a : ℤ) : nonneg a = decide (0 ≤ a) := by
  cases a <;> simp [nonneg]

lemma pos_iff {a : ℤ} : pos a = true ↔ 0 < a := by
  match a with
  | .ofNat 0 => simp [pos]
  | .ofNat (n + 1) => simp only [pos, true_iff]; exact Int.natCast_succ_pos n
  | .negSucc n => simp [pos]

lemma imin_eq (a b : ℤ) : imin a b = min a b := by
  rw [imin]
  rcases le_total a b with h | h
  · rw [nonneg_iff, min_eq_left h, decide_eq_true (show 0 ≤ Int.sub b a from sub_nonneg.2 h)]; rfl
  · rw [min_eq_right h]
    rcases h.eq_or_lt with rfl | h
    · generalize nonneg _ = x; cases x <;> rfl
    · rw [nonneg_iff, decide_eq_false (show ¬0 ≤ Int.sub b a from not_le.2 (sub_neg.2 h))]; rfl

lemma imax_eq (a b : ℤ) : imax a b = max a b := by
  rw [imax]
  rcases le_total a b with h | h
  · rw [nonneg_iff, max_eq_right h, decide_eq_true (show 0 ≤ Int.sub b a from sub_nonneg.2 h)]; rfl
  · rw [max_eq_left h]
    rcases h.eq_or_lt with rfl | h
    · generalize nonneg _ = x; cases x <;> rfl
    · rw [nonneg_iff, decide_eq_false (show ¬0 ≤ Int.sub b a from not_le.2 (sub_neg.2 h))]; rfl

lemma fdiv_eq (n : ℤ) {m : ℤ} (hm : 0 < m) : fdiv n m = n / m := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    have h0 : 0 < m := by exact_mod_cast hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (Int.negSucc_ediv n (by positivity)).symm

lemma cdiv_eq (n : ℤ) {m : ℤ} (hm : 0 < m) : cdiv n m = DIv.cdiv n m := by
  rw [cdiv, fdiv_eq _ hm]; rfl

lemma shr_eq (n : ℤ) : shr n = DIv.shr 30 n := by
  have h : shr n = fdiv n 1073741824 := by cases n <;> rfl
  rw [h, fdiv_eq _ (by norm_num), DIv.shr, DIv.one]; norm_num

lemma shrU_eq (n : ℤ) : shrU n = DIv.shrU 30 n := by
  rw [shrU, shr_eq]; rfl

/-! ### Membership -/

/-- The real `x` lies in the interval `I`, in units of `2 ^ (-30)`. -/
def InI (I : Iv) (x : ℝ) : Prop := DIv.Mem 30 ⟨I.lo, I.hi⟩ x

lemma inI_iff {I : Iv} {x : ℝ} :
    InI I x ↔ (I.lo : ℝ) ≤ x * 1073741824 ∧ x * 1073741824 ≤ (I.hi : ℝ) := by
  unfold InI DIv.Mem; norm_num

/-- The angle `n π / 8192`, clipped at `π`. -/
noncomputable def rad (n : ℕ) : ℝ := (min n 8192 : ℕ) * (π / 8192)

lemma rad_nonneg (n : ℕ) : 0 ≤ rad n := by unfold rad; positivity

lemma rad_mono {m n : ℕ} (h : m ≤ n) : rad m ≤ rad n := by
  unfold rad
  have : ((min m 8192 : ℕ) : ℝ) ≤ (min n 8192 : ℕ) := by exact_mod_cast min_le_min_right _ h
  exact mul_le_mul_of_nonneg_right this (by positivity)

lemma rad_of_le {n : ℕ} (h : n ≤ 8192) : rad n = n * (π / 8192) := by rw [rad, min_eq_left h]

lemma rad_of_ge {n : ℕ} (h : 8192 ≤ n) : rad n = π := by
  rw [rad, min_eq_right h]; push_cast; ring

lemma rad_zero : rad 0 = 0 := by simp [rad]

lemma rad_half : rad 4096 = π / 2 := by rw [rad_of_le (by norm_num)]; push_cast; ring

lemma rad_top : rad 8192 = π := rad_of_ge le_rfl

lemma rad_le_pi (n : ℕ) : rad n ≤ π := by
  rcases le_total n 8192 with h | h
  · rw [← rad_top]; exact rad_mono h
  · exact (rad_of_ge h).le

lemma rad_sub (n : ℕ) : rad (8192 - n) = π - rad n := by
  rcases le_total n 8192 with h | h
  · rw [rad_of_le (Nat.sub_le _ _), rad_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [rad_of_ge h, Nat.sub_eq_zero_of_le h, rad_zero, sub_self]

lemma rad_lt_rad {m n : ℕ} (h : rad m < rad n) : m < n := by
  by_contra hn; exact absurd (rad_mono (not_lt.1 hn)) (not_le.2 h)

/-! ### The sine table -/

lemma angD_sound (k : ℕ) : (angD k).Mem 64 (k * (π / 8192)) := by
  have h := DIv.divNat_sound (k := 8192) (by norm_num)
    (DIv.smul_sound (k : ℤ) (DIv.piD_sound (B := 64)))
  have e : ((k : ℤ) : ℝ) * π / (8192 : ℕ) = k * (π / 8192) := by push_cast; ring
  rwa [e] at h

lemma sn_zero : sn 0 = 0 := by decide +kernel

lemma checkSn_sound {k : ℕ} (h : checkSn k = true) :
    (sn k : ℝ) ≤ sin (k * (π / 8192)) * 1073741824 ∧
      sin (k * (π / 8192)) * 1073741824 ≤ sn k + 1 := by
  simp only [checkSn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · obtain rfl : k = 0 := Nat.eq_of_beq_eq_true h
    simp [sn_zero]
  have hs := DIv.sinT_sound 16 h1 (angD_sound k)
  have h2' := (Int.cast_le (R := ℝ).2 h2).trans hs.1
  have h3' := hs.2.trans (Int.cast_le (R := ℝ).2 h3)
  push_cast at h2' h3'
  norm_num at h2' h3'
  constructor <;> linarith

/-- **The sine table**: `sn k` is the integer part of `2 ^ 30 sin (k π / 8192)`. -/
theorem sn_bounds {k : ℕ} (hk : k ≤ 4096) : (sn k : ℝ) ≤ sin (rad k) * 1073741824 ∧
    sin (rad k) * 1073741824 ≤ sn k + 1 := by
  rcases hk.lt_or_eq with h | rfl
  · rw [rad_of_le (by omega)]
    exact checkSn_sound (table_ok h)
  · rw [rad_half, sin_pi_div_two]
    have : sn 4096 = 1073741824 := by decide +kernel
    rw [this]; norm_num

lemma sn_of_ge {k : ℕ} (hk : 4096 ≤ k) : sn k = 1073741824 := by
  have h : Nat.ble 4096 k = true := by simpa using hk
  rw [sn, h]; rfl

/-! ### Ranges of angles -/

lemma sn_nonneg (k : ℕ) : 0 ≤ sn k := by
  rcases le_total 4096 k with h | h
  · rw [sn_of_ge h]; norm_num
  · unfold sn; cases Nat.ble 4096 k
    · exact Int.natCast_nonneg _
    · norm_num

/-- For an arbitrary index the table is the sine at the index clipped at `4096`. -/
lemma sn_clip (k : ℕ) : (sn k : ℝ) ≤ sin (rad (min k 4096)) * 1073741824 ∧
    sin (rad (min k 4096)) * 1073741824 ≤ sn k + 1 := by
  rcases le_total k 4096 with h | h
  · rw [min_eq_left h]; exact sn_bounds h
  · have := sn_bounds (le_refl 4096)
    rw [min_eq_right h, sn_of_ge h]
    rwa [sn_of_ge le_rfl] at this

lemma sin_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ π / 2) : sin x ≤ sin y :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 h

/-- The sine at `rad (8192 - n)`. -/
lemma sin_rad_sub (n : ℕ) : sin (rad (8192 - n)) = sin (rad n) := by rw [rad_sub, sin_pi_sub]

lemma cosLo_le (k : ℕ) : (cosLo k : ℝ) ≤ cos (rad k) * 1073741824 := by
  unfold cosLo
  rcases le_or_gt k 4096 with h | h
  · rw [show Nat.ble k 4096 = true by simpa using h]
    have h1 := (sn_bounds (Nat.sub_le 4096 k)).1
    have e : rad (4096 - k) = π / 2 - rad k := by
      rw [rad_of_le (by omega), rad_of_le (by omega), Nat.cast_sub h]; push_cast; ring
    rw [e, sin_pi_div_two_sub] at h1
    rw [Bool.cond_true]; exact h1
  · rw [show Nat.ble k 4096 = false by
      rw [← Bool.not_eq_true]; simpa using h]
    have h1 := (sn_clip (k - 4096)).2
    have e : rad (min (k - 4096) 4096) = rad k - π / 2 := by
      rcases le_total k 8192 with h2 | h2
      · rw [min_eq_left (by omega), rad_of_le (by omega), rad_of_le h2, Nat.cast_sub h.le]
        push_cast; ring
      · rw [min_eq_right (by omega), rad_half, rad_of_ge h2]; ring
    rw [e, sin_sub_pi_div_two] at h1
    rw [Bool.cond_false, ineg_eq, iadd_eq]
    push_cast; linarith

lemma le_cosHi (k : ℕ) : cos (rad k) * 1073741824 ≤ (cosHi k : ℝ) := by
  unfold cosHi
  rcases le_or_gt k 4096 with h | h
  · rw [show Nat.ble k 4096 = true by simpa using h]
    have h1 := (sn_bounds (Nat.sub_le 4096 k)).2
    have e : rad (4096 - k) = π / 2 - rad k := by
      rw [rad_of_le (by omega), rad_of_le (by omega), Nat.cast_sub h]; push_cast; ring
    rw [e, sin_pi_div_two_sub] at h1
    rw [Bool.cond_true, iadd_eq]
    push_cast; exact h1
  · rw [show Nat.ble k 4096 = false by
      rw [← Bool.not_eq_true]; simpa using h]
    have h1 := (sn_clip (k - 4096)).1
    have e : rad (min (k - 4096) 4096) = rad k - π / 2 := by
      rcases le_total k 8192 with h2 | h2
      · rw [min_eq_left (by omega), rad_of_le (by omega), rad_of_le h2, Nat.cast_sub h.le]
        push_cast; ring
      · rw [min_eq_right (by omega), rad_half, rad_of_ge h2]; ring
    rw [e, sin_sub_pi_div_two] at h1
    rw [Bool.cond_false, ineg_eq]
    push_cast; linarith

/-- The angle `x` lies in the closed range `X`. -/
def InG (X : Gv) (x : ℝ) : Prop := rad X.lo ≤ x ∧ x ≤ rad X.hi

lemma InG.nonneg {X : Gv} {x : ℝ} (h : InG X x) : 0 ≤ x := (rad_nonneg _).trans h.1

lemma InG.le_pi {X : Gv} {x : ℝ} (h : InG X x) : x ≤ π := h.2.trans (rad_le_pi _)

lemma inG_pt (n : ℕ) : InG (pt n) (rad n) := ⟨le_rfl, le_rfl⟩

theorem cosG_sound {X : Gv} {x : ℝ} (h : InG X x) : InI (cosG X) (cos x) := by
  rw [inI_iff, cosG, mk_eq]
  have h1 := cos_le_cos_of_nonneg_of_le_pi h.nonneg (rad_le_pi _) h.2
  have h2 := cos_le_cos_of_nonneg_of_le_pi (rad_nonneg _) h.le_pi h.1
  exact ⟨(cosLo_le _).trans (by linarith), le_trans (by linarith) (le_cosHi _)⟩

private lemma sn_le_of_ge {n : ℕ} (hn : 4096 ≤ n) {x : ℝ} (h1 : π / 2 ≤ x) (h2 : x ≤ rad n) :
    (sn (8192 - n) : ℝ) ≤ sin x * 1073741824 := by
  have h3 := (sn_bounds (show 8192 - n ≤ 4096 by omega)).1
  have h4 := sin_mono (x := rad (8192 - n)) (y := π - x) (rad_nonneg _)
    (by rw [rad_sub]; linarith) (by linarith)
  rw [sin_pi_sub] at h4
  linarith

theorem sinG_sound {X : Gv} {x : ℝ} (h : InG X x) : InI (sinG X) (sin x) := by
  have hlt {a b : ℕ} (h : ¬a ≤ b) : Nat.ble a b = false := by
    rw [← Bool.not_eq_true]; simpa using h
  rw [inI_iff, sinG]
  by_cases c1 : X.hi ≤ 4096
  · rw [show Nat.ble X.hi 4096 = true by simpa using c1]
    simp only [Bool.cond_true, mk_eq]
    have hx : x ≤ π / 2 := h.2.trans (by rw [← rad_half]; exact rad_mono c1)
    have hlo : X.lo ≤ 4096 := by
      by_contra hc
      have h5 := (rad_mono (not_le.1 hc)).trans h.1
      rw [rad_of_le (by norm_num)] at h5
      push_cast at h5
      linarith [pi_pos]
    have h1 := (sn_bounds hlo).1
    have h2 := (sn_bounds c1).2
    have h3 := sin_mono (rad_nonneg _) h.1 hx
    have h4 := sin_mono h.nonneg h.2 (by rw [← rad_half]; exact rad_mono c1)
    constructor
    · linarith
    · rw [iadd_eq]; push_cast; linarith
  rw [hlt c1]
  by_cases c2 : 4096 ≤ X.lo
  · rw [show Nat.ble 4096 X.lo = true by simpa using c2]
    simp only [Bool.cond_true, Bool.cond_false, mk_eq]
    have hx : π / 2 ≤ x := le_trans (by rw [← rad_half]; exact rad_mono c2) h.1
    refine ⟨sn_le_of_ge (by omega) hx h.2, ?_⟩
    have h2 := (sn_bounds (show 8192 - X.lo ≤ 4096 by omega)).2
    have h4 := sin_mono (x := π - x) (y := rad (8192 - X.lo)) (by linarith [h.le_pi])
      (by rw [rad_sub]; linarith [h.1]) (by rw [← rad_half]; exact rad_mono (by omega))
    rw [sin_pi_sub] at h4
    rw [iadd_eq]; push_cast; linarith
  · rw [hlt c2]
    simp only [Bool.cond_false, mk_eq, imin_eq]
    constructor
    · rw [Int.cast_min]
      rcases le_total x (π / 2) with hx | hx
      · have h1 := (sn_bounds (show X.lo ≤ 4096 by omega)).1
        have h3 := sin_mono (rad_nonneg _) h.1 hx
        exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (sn_le_of_ge (by omega) hx h.2)
    · have := sin_le_one x
      push_cast; linarith

/-! ### The quotient `x / sin x` -/

lemma div_sin_mono {x y : ℝ} (h0 : 0 < x) (h : x ≤ y) (h1 : y ≤ π / 2) :
    x / sin x ≤ y / sin y := by
  have hp := pi_pos
  have h2 := sin_div_strictAntiOn.antitoneOn ⟨h0, by linarith⟩ ⟨h0.trans_le h, by linarith⟩ h
  have s1 : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have s2 : 0 < sin y := sin_pos_of_pos_of_lt_pi (h0.trans_le h) (by linarith)
  rw [div_le_div_iff₀ (h0.trans_le h) h0] at h2
  rw [div_le_div_iff₀ s1 s2]
  linarith

/-- Enclosure of `(x / h) / sin x`, `h = π / 8`. -/
theorem xs_sound {X : Gv} {x : ℝ} (h : InG X x) (h0 : 0 < x) (h1 : X.hi ≤ 4096) :
    InI (xs X) (x / (π / 8) / sin x) := by
  have hp := pi_pos
  have hx : x ≤ π / 2 := h.2.trans (by rw [← rad_half]; exact rad_mono h1)
  have sx : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hlo : X.lo ≤ 4096 := by
    by_contra hc
    have h5 := (rad_mono (not_le.1 hc)).trans h.1
    rw [rad_of_le (by norm_num)] at h5
    push_cast at h5
    linarith [pi_pos]
  rw [inI_iff, xs, mk_eq]
  constructor
  · by_cases hz : X.lo = 0
    · rw [hz]
      change ((2734261102 : ℤ) : ℝ) ≤ _
      have h2 : 1 ≤ x / sin x := by rw [le_div_iff₀ sx, one_mul]; exact sin_le h0.le
      have h3 : (2734261102 : ℝ) ≤ 1 / (π / 8) * 1073741824 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith [pi_lt_d20]
      have e : x / (π / 8) / sin x = 1 / (π / 8) * (x / sin x) := by field_simp
      rw [e]
      have h4 : 1 / (π / 8) * 1 ≤ 1 / (π / 8) * (x / sin x) := by gcongr
      push_cast; linarith
    · rw [show Nat.beq X.lo 0 = false by rw [← Bool.not_eq_true]; simpa using hz]
      have hn : 0 < Int.add (sn X.lo) 1 := by
        have := sn_nonneg X.lo; change 0 < sn X.lo + 1; omega
      have hr : rad X.lo = X.lo * (π / 8192) := rad_of_le (by omega)
      have r0 : 0 < rad X.lo := by
        rw [hr]; have : 0 < X.lo := Nat.pos_of_ne_zero hz
        positivity
      have h2 := div_sin_mono r0 h.1 hx
      have s2 : 0 < sin (rad X.lo) :=
        sin_pos_of_pos_of_lt_pi r0 (by linarith [h.1])
      have h3 := (sn_bounds hlo).2
      rw [Bool.cond_false, fdiv_eq _ hn]
      have h4 := DIv.div_floor_le (n := Int.mul (Int.ofNat X.lo) 1125899906842624) hn
      have hn' : (0 : ℝ) < ((Int.add (sn X.lo) 1 : ℤ) : ℝ) := by exact_mod_cast hn
      rw [← le_div_iff₀ hn'] at h4
      refine h4.trans ?_
      have e1 : ((Int.mul (Int.ofNat X.lo) 1125899906842624 : ℤ) : ℝ) =
          X.lo * 1125899906842624 := by
        change ((X.lo * 1125899906842624 : ℤ) : ℝ) = _; push_cast; ring
      have e2 : ((Int.add (sn X.lo) 1 : ℤ) : ℝ) = sn X.lo + 1 := by
        change ((sn X.lo + 1 : ℤ) : ℝ) = _; push_cast; ring
      rw [e1, e2]
      calc _ ≤ X.lo * 1125899906842624 / (sin (rad X.lo) * 1073741824) := by gcongr
        _ = rad X.lo / sin (rad X.lo) * (1073741824 / (π / 8)) := by
          rw [hr]; field_simp; norm_num
        _ ≤ x / sin x * (1073741824 / (π / 8)) := by gcongr
        _ = _ := by field_simp
  · have hz : X.hi ≠ 0 := by
      intro hz
      have := h.2
      rw [hz, rad_zero] at this
      linarith
    rw [show Nat.beq X.hi 0 = false by rw [← Bool.not_eq_true]; simpa using hz]
    have hr : rad X.hi = X.hi * (π / 8192) := rad_of_le (by omega)
    have r0 : 0 < rad X.hi := h0.trans_le h.2
    have r1 : rad X.hi ≤ π / 2 := by rw [← rad_half]; exact rad_mono h1
    have h2 := div_sin_mono h0 h.2 r1
    have s2 : 0 < sin (rad X.hi) := sin_pos_of_pos_of_lt_pi r0 (by linarith)
    obtain ⟨h3, h3'⟩ := sn_bounds h1
    have hn : 0 < sn X.hi := by
      have q1 := sin_mono (rad_nonneg 1) (rad_mono (Nat.pos_of_ne_zero hz)) r1
      have q2 := (sn_bounds (show 1 ≤ 4096 by norm_num)).1
      have q3 : sn 1 = 411774 := by decide +kernel
      rw [q3] at q2
      push_cast at q2
      have : (0 : ℝ) < sn X.hi := by linarith
      exact_mod_cast this
    rw [Bool.cond_false, cdiv_eq _ hn]
    have h4 := DIv.le_cdiv_mul (n := Int.mul (Int.ofNat X.hi) 1125899906842624) hn
    have hn' : (0 : ℝ) < ((sn X.hi : ℤ) : ℝ) := by exact_mod_cast hn
    rw [← div_le_iff₀ hn'] at h4
    refine le_trans ?_ h4
    have e1 : ((Int.mul (Int.ofNat X.hi) 1125899906842624 : ℤ) : ℝ) =
        X.hi * 1125899906842624 := by
      change ((X.hi * 1125899906842624 : ℤ) : ℝ) = _; push_cast; ring
    rw [e1]
    calc _ = x / sin x * (1073741824 / (π / 8)) := by field_simp
      _ ≤ rad X.hi / sin (rad X.hi) * (1073741824 / (π / 8)) := by gcongr
      _ = X.hi * 1125899906842624 / (sin (rad X.hi) * 1073741824) := by
          rw [hr]; field_simp; norm_num
      _ ≤ _ := by gcongr

end FejesToth.Chk
