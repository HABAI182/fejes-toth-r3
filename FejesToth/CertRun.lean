module

public import FejesToth.CertLoops

/-!
# Soundness of the certificate trees

If the checker accepts a tree over a box, then every point of the box lies in an accepted leaf.
Cell walls inside a proper range are visited by degenerate boxes.
-/

@[expose] public section

namespace FejesToth.Chk

/-- Membership in the first range: a ratio of sines if `lam`, else an angle. -/
def Pin (lam : Bool) (P : Gv) (x : ℝ) : Prop := if lam = true then InL P x else InW P x

/-- The point lies in some leaf box accepted by `lf`. -/
def Hit (lf : Gv → Gv → Gv → ℕ → Bool) (lam : Bool) (x y z : ℝ) : Prop :=
  ∃ P B C code, lf P B C code = true ∧ Pin lam P x ∧ InW B y ∧ InW C z

lemma ins_iff {X : Gv} {z : ℕ} : ins X z = true ↔ X.lo < z ∧ z < X.hi := by
  simp [ins, Nat.blt]

lemma InW.split {X : Gv} {x : ℝ} {z : ℕ} (h : InW X x) (hz : ins X z = true) :
    InW ⟨X.lo, z⟩ x ∨ InW ⟨z, X.hi⟩ x ∨ (Nat.beq (z % 1024) 0 = true ∧ InW ⟨z, z⟩ x) := by
  obtain ⟨h1, h2⟩ := ins_iff.1 hz
  obtain ⟨⟨l1, l2⟩, hw⟩ := h
  obtain ⟨w1, w2⟩ := hw (h1.trans h2)
  rcases lt_trichotomy (1024 * x) (z : ℝ) with h3 | h3 | h3
  · exact .inl ⟨⟨l1, h3.le⟩, fun _ => ⟨w1, fun _ => h3⟩⟩
  · by_cases h4 : z % 1024 = 0
    · exact .inr (.inr ⟨beq_iff.2 h4, ⟨h3.ge, h3.le⟩, fun h => absurd h (lt_irrefl _)⟩)
    · exact .inl ⟨⟨l1, h3.le⟩, fun _ => ⟨w1, fun h => absurd (Nat.mod_eq_zero_of_dvd h) h4⟩⟩
  · exact .inr (.inl ⟨⟨h3.le, l2⟩, fun _ => ⟨fun _ => h3, w2⟩⟩)

lemma Pin.split {lam : Bool} {X : Gv} {x : ℝ} {z : ℕ} (h : Pin lam X x) (hz : ins X z = true) :
    Pin lam ⟨X.lo, z⟩ x ∨ Pin lam ⟨z, X.hi⟩ x ∨
      ((!lam && Nat.beq (z % 1024) 0) = true ∧ Pin lam ⟨z, z⟩ x) := by
  cases lam
  · simp only [Pin, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and] at h ⊢
    exact h.split hz
  · simp only [Pin, ite_true] at h ⊢
    rcases le_total (1024 * x) (z : ℝ) with h3 | h3
    · exact .inl ⟨h.1, h3⟩
    · exact .inr (.inl ⟨h3, h.2⟩)

private lemma chain {q r : ℕ} (h : (bif Nat.beq q 0 then 0 else r) ≠ 0) : q ≠ 0 ∧ r ≠ 0 := by
  cases hq : Nat.beq q 0
  · rw [hq] at h
    exact ⟨fun h0 => by simp [h0] at hq, h⟩
  · rw [hq] at h; exact absurd rfl h

private lemma chain' {q r : ℕ} {b : Bool} (h : (bif Nat.beq q 0 || b then q else r) ≠ 0) :
    q ≠ 0 ∧ (b = false → r ≠ 0) := by
  cases hq : Nat.beq q 0
  · refine ⟨fun h0 => by simp [h0] at hq, fun hb => ?_⟩
    rwa [hq, hb] at h
  · rw [hq] at h; exact absurd (beq_iff.1 hq) h

/-- Soundness of the traversal of an encoded tree. -/
theorem run_sound {lf : Gv → Gv → Gv → ℕ → Bool} {lam : Bool} {K : ℕ} {x y z : ℝ} :
    ∀ (n : ℕ) (P B C : Gv) (p : ℕ), run lf lam K n P B C p ≠ 0 →
      Pin lam P x → InW B y → InW C z → Hit lf lam x y z := by
  intro n
  induction n with
  | zero => intro P B C p h; exact absurd rfl h
  | succ n ih =>
    intro P B C p h hP hB hC
    rw [run, seqN_eq] at h
    generalize (K >>> p) % 87112285931760246646623899502532662132736 = code at h
    cases h1 : Nat.blt (code % 8) 4
    · rw [h1, Bool.cond_false, seqN_eq] at h
      generalize code / 32 % 8192 = w at h
      split at h
      · cases h2 : ins P w
        · rw [h2] at h; exact absurd rfl h
        rw [h2] at h
        simp only [Bool.not_true, Bool.cond_false, seqN_eq] at h
        obtain ⟨g1, g2⟩ := chain h
        rw [Bool.or_assoc] at g2
        obtain ⟨g3, g4⟩ := chain' g2
        rcases hP.split h2 with h3 | h3 | ⟨h4, h3⟩
        · exact ih _ _ _ _ g1 h3 hB hC
        · exact ih _ _ _ _ g3 h3 hB hC
        · refine ih _ _ _ _ (g4 ?_) h3 hB hC
          cases lam
          · simpa using h4
          · simp at h4
      · cases h2 : ins B w
        · rw [h2] at h; exact absurd rfl h
        rw [h2] at h
        simp only [Bool.not_true, Bool.cond_false, seqN_eq] at h
        obtain ⟨g1, g2⟩ := chain h
        obtain ⟨g3, g4⟩ := chain' g2
        rcases hB.split h2 with h3 | h3 | ⟨h4, h3⟩
        · exact ih _ _ _ _ g1 hP h3 hC
        · exact ih _ _ _ _ g3 hP h3 hC
        · exact ih _ _ _ _ (g4 (by rw [h4]; rfl)) hP h3 hC
      · cases h2 : ins C w
        · rw [h2] at h; exact absurd rfl h
        rw [h2] at h
        simp only [Bool.not_true, Bool.cond_false, seqN_eq] at h
        obtain ⟨g1, g2⟩ := chain h
        obtain ⟨g3, g4⟩ := chain' g2
        rcases hC.split h2 with h3 | h3 | ⟨h4, h3⟩
        · exact ih _ _ _ _ g1 hP hB h3
        · exact ih _ _ _ _ g3 hP hB h3
        · exact ih _ _ _ _ (g4 (by rw [h4]; rfl)) hP hB h3
    · rw [h1, Bool.cond_true] at h
      cases h2 : lf P B C code
      · rw [h2] at h; exact absurd rfl h
      · exact ⟨P, B, C, code, h2, hP, hB, hC⟩

/-- **Soundness of the covering relation.** -/
theorem Cov.sound {lf : Gv → Gv → Gv → ℕ → Bool} {lam : Bool} {P B C : Gv}
    (h : Cov lf lam P B C) {x y z : ℝ} (hP : Pin lam P x) (hB : InW B y) (hC : InW C z) :
    Hit lf lam x y z := by
  induction h with
  | run n K p P B C h =>
    exact run_sound n P B C p (fun h0 => by rw [beq_iff.2 h0] at h; cases h) hP hB hC
  | s0 a b w B C h0 h1 h2 h3 i1 i2 i3 =>
    rcases hP.split h0 with h | h | ⟨h4, h⟩
    exacts [i1 h hB hC, i2 h hB hC, i3 h4 h hB hC]
  | s1 a b w P C h0 h1 h2 h3 i1 i2 i3 =>
    rcases hB.split h0 with h | h | ⟨h4, h⟩
    exacts [i1 hP h hC, i2 hP h hC, i3 h4 hP h hC]
  | s2 a b w P B h0 h1 h2 h3 i1 i2 i3 =>
    rcases hC.split h0 with h | h | ⟨h4, h⟩
    exacts [i1 hP hB h, i2 hP hB h, i3 h4 hP hB h]

end FejesToth.Chk
