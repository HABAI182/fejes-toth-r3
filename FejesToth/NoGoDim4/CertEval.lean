module

public import FejesToth.DyadicInterval

/-!
# Verified evaluation of closed real expressions

A small expression language over the integers, `π`, the field operations, sine and cosine, with a
strict integer interval evaluator built on the sound dyadic arithmetic of `DyadicInterval`.
-/

@[expose] public section

namespace FejesToth.NoGo

/-- Strict evaluation of an integer in the kernel. -/
def forceI {α : Type} (x : Int) (f : Int → α) : α :=
  match x with
  | .ofNat 0 => f 0
  | .ofNat (n + 1) => f (.ofNat (n + 1))
  | .negSucc 0 => f (-1)
  | .negSucc (n + 1) => f (.negSucc (n + 1))

@[simp] lemma forceI_eq {α : Type} (x : ℤ) (f : ℤ → α) : forceI x f = f x := by
  unfold forceI; split <;> rfl

/-- Strict evaluation of an interval. -/
def forceD {α : Type} (I : DIv) (f : DIv → α) : α :=
  forceI I.lo fun a => forceI I.hi fun b => f ⟨a, b⟩

@[simp] lemma forceD_eq {α : Type} (I : DIv) (f : DIv → α) : forceD I f = f I := by
  simp [forceD]

/-- `DIv.hornerD` with strict intermediate results. -/
def hornerS (B : ℕ) (S : DIv) : ℕ → ℕ → DIv
  | 0, _ => DIv.pt 0
  | n + 1, m => forceD (hornerS B S n (m + 2)) fun H => forceD (DIv.mul B S H) fun P =>
      forceD (P.divNat ((m + 1) * (m + 2))) fun Q => forceD ((DIv.ofInt B 1).sub Q) id

lemma hornerS_eq (B : ℕ) (S : DIv) (n : ℕ) : ∀ m, hornerS B S n m = DIv.hornerD B S n m := by
  induction n with
  | zero => intro m; rfl
  | succ n ih => intro m; simp [hornerS, DIv.hornerD, ih]

/-- Closed real expressions. -/
inductive Ex where
  | z (n : ℤ)
  | pi
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | sin (a : Ex)
  | cos (a : Ex)

namespace Ex

/-- The real value. -/
noncomputable def eval : Ex → ℝ
  | z n => n
  | pi => Real.pi
  | add a b => a.eval + b.eval
  | sub a b => a.eval - b.eval
  | mul a b => a.eval * b.eval
  | div a b => a.eval / b.eval
  | sin a => Real.sin a.eval
  | cos a => Real.cos a.eval

/-- Number of fractional bits. -/
abbrev prec : ℕ := 120

/-- Interval evaluation, `none` if a side condition fails. -/
def iv : Ex → Option DIv
  | z n => some (DIv.ofInt prec n)
  | pi => some (DIv.piD prec)
  | add a b => match a.iv, b.iv with
    | some I, some J => forceD (I.add J) some
    | _, _ => none
  | sub a b => match a.iv, b.iv with
    | some I, some J => forceD (I.sub J) some
    | _, _ => none
  | mul a b => match a.iv, b.iv with
    | some I, some J => forceD (DIv.mul prec I J) some
    | _, _ => none
  | div a b => match a.iv, b.iv with
    | some I, some J => if 0 < J.lo then forceD (DIv.div prec I J) some else none
    | _, _ => none
  | sin a => match a.iv with
    | some I => if I.small prec then forceD (DIv.mul prec I I) fun S =>
        forceD (hornerS prec S 20 1) fun H =>
          forceD ((DIv.mul prec I H).widen (DIv.tailBound prec 41)) some else none
    | none => none
  | cos a => match a.iv with
    | some I => if I.small prec then forceD (DIv.mul prec I I) fun S =>
        forceD (hornerS prec S 20 0) fun H =>
          forceD (H.widen (DIv.tailBound prec 40)) some else none
    | none => none

/-- **Soundness** of interval evaluation. -/
theorem iv_sound : ∀ (e : Ex) {I : DIv}, e.iv = some I → I.Mem prec e.eval
  | z n, I, h => by
    simp only [iv, Option.some.injEq] at h; subst h; exact DIv.ofInt_sound n
  | pi, I, h => by
    simp only [iv, Option.some.injEq] at h; subst h; exact DIv.piD_sound
  | add a b, I, h => by
    simp only [iv, forceD_eq] at h
    split at h
    · rename_i I₁ I₂ h1 h2
      cases h; exact DIv.add_sound (iv_sound a h1) (iv_sound b h2)
    · cases h
  | sub a b, I, h => by
    simp only [iv, forceD_eq] at h
    split at h
    · rename_i I₁ I₂ h1 h2
      cases h; exact DIv.sub_sound (iv_sound a h1) (iv_sound b h2)
    · cases h
  | mul a b, I, h => by
    simp only [iv, forceD_eq] at h
    split at h
    · rename_i I₁ I₂ h1 h2
      cases h; exact DIv.mul_sound (iv_sound a h1) (iv_sound b h2)
    · cases h
  | div a b, I, h => by
    simp only [iv, forceD_eq] at h
    split at h
    · rename_i I₁ I₂ h1 h2
      split_ifs at h with h3
      cases h; exact DIv.div_sound (iv_sound a h1) (iv_sound b h2) h3
    · cases h
  | sin a, I, h => by
    simp only [iv, forceD_eq, hornerS_eq] at h
    split at h
    · rename_i I₁ h1
      split_ifs at h with h3
      cases h; exact DIv.sinT_sound 20 h3 (iv_sound a h1)
    · cases h
  | cos a, I, h => by
    simp only [iv, forceD_eq, hornerS_eq] at h
    split at h
    · rename_i I₁ h1
      split_ifs at h with h3
      cases h; exact DIv.cosT_sound 20 h3 (iv_sound a h1)
    · cases h

/-- Certified negativity. -/
def isNeg (e : Ex) : Bool := match e.iv with
  | some I => decide (I.hi < 0)
  | none => false

theorem isNeg_sound {e : Ex} (h : e.isNeg = true) : e.eval < 0 := by
  unfold isNeg at h
  split at h
  · rename_i I hI
    have h1 := (iv_sound e hI).2
    have h2 : (I.hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
    have h3 : (0 : ℝ) < 2 ^ prec := by positivity
    by_contra hne
    push Not at hne
    linarith [mul_nonneg hne h3.le]
  · cases h

/-- Certified approximation: `|e - C / 2 ^ 60| ≤ 2 ^ 10 / 2 ^ 60`. -/
def near (e : Ex) (C : ℤ) : Bool := match e.iv with
  | some I => decide ((C - 1024) * 2 ^ 60 ≤ I.lo) && decide (I.hi ≤ (C + 1024) * 2 ^ 60)
  | none => false

theorem near_sound {e : Ex} {C : ℤ} (h : e.near C = true) :
    |(C : ℝ) / 2 ^ 60 - e.eval| ≤ 1024 / 2 ^ 60 := by
  unfold near at h
  split at h
  · rename_i I hI
    obtain ⟨h1, h2⟩ := iv_sound e hI
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h3 : (((C - 1024) * 2 ^ 60 : ℤ) : ℝ) ≤ I.lo := by exact_mod_cast h.1
    have h4 : (I.hi : ℝ) ≤ (((C + 1024) * 2 ^ 60 : ℤ) : ℝ) := by exact_mod_cast h.2
    push_cast at h3 h4
    have e1 : (2 : ℝ) ^ prec = 2 ^ 60 * 2 ^ 60 := by norm_num [prec]
    rw [e1] at h1 h2
    have hp : (0 : ℝ) < 2 ^ 60 := by positivity
    have h5 : (C : ℝ) - 1024 ≤ e.eval * 2 ^ 60 :=
      le_of_mul_le_mul_right (by linarith) hp
    have h6 : e.eval * 2 ^ 60 ≤ (C : ℝ) + 1024 :=
      le_of_mul_le_mul_right (by linarith) hp
    have e2 : (C : ℝ) / 2 ^ 60 - e.eval = (C - e.eval * 2 ^ 60) / 2 ^ 60 := by field_simp
    rw [e2, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, abs_le]
    constructor <;> linarith
  · cases h

end Ex

end FejesToth.NoGo
