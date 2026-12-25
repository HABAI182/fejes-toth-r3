module

public import FejesToth.DiscreteAsymptotic.PairCross
public import FejesToth.DiscreteAsymptotic.PairWildCross
public import FejesToth.DiscreteAsymptotic.Count

/-!
# The pair estimates for the points of a family
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

namespace Conf

variable {M : ℕ} (X : Conf M)

/-- The pair error of two points of a family. -/
noncomputable def er (a b : Fin M) : ℝ := err (X.x a) (X.cel a) (X.x b) (X.cel b)

lemma er_comm (a b : Fin M) : X.er a b = X.er b a := err_comm _ _ _ _

lemma er_crude (a b : Fin M) : X.er a b ≤ 3 * X.l a + 3 * X.l b := err_le (X.rep a) (X.rep b)

lemma perm_cases {i j k j' k' : Fin 3} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (h1' : i ≠ j')
    (h2' : i ≠ k') (h3' : j' ≠ k') : (j' = j ∧ k' = k) ∨ (j' = k ∧ k' = j) := by
  rcases cell_cases h1 h2 h3 j' with h | h | h <;>
    rcases cell_cases h1 h2 h3 k' with h' | h' | h' <;> simp_all

/-- Two points of one cluster near the axis. -/
lemma er_same {a b : Fin M} {e : ℝ} (h : X.i a = X.i b) (ha : X.q a ≤ e) (hb : X.q b ≤ e)
    (he : e ≤ 1 / 1000) :
    X.er a b ≤ -(1 / 20) * X.gap a b + 10 * e * (X.l a + X.l b) := by
  have key {a b : Fin M} (h : X.i a = X.i b) (ha : X.q a ≤ e) (hb : X.q b ≤ e)
      (hab : X.q b ≤ X.q a) :
      X.er a b ≤ -(1 / 20) * X.gap a b + 10 * e * (X.l a + X.l b) := by
    have a1 := (X.rep a).ij; have a2 := (X.rep a).ik; have a3 := (X.rep a).jk
    have b1 := (X.rep b).ij; have b2 := (X.rep b).ik; have b3 := (X.rep b).jk
    have hd := X.isCell h.symm a1 a2 a3
    rw [X.gap_eq rfl a1 a2 a3]
    have hc : Core (X.i a) (X.j a) (X.k a) e (X.x b) ∧
        (|ang (X.x b (X.j a))| ≤ X.l b ∨ |ang (X.x b (X.k a))| ≤ X.l b) := by
      have hr := (X.rep b).core hb
      rw [← h] at hr b1 b2
      rcases perm_cases a1 a2 a3 b1 b2 b3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by rwa [h1, h2] at hr, Or.inl ?_⟩
        rw [← h1]; exact le_rfl
      · refine ⟨by rw [h1, h2] at hr; exact hr.symm, Or.inr ?_⟩
        rw [← h1]; exact le_rfl
    exact core_same_aux (X.rep a) ha hc.1 he hd hc.2
      ((X.abs_p_le (by rw [← h]; exact a1.symm)).trans hab)
      ((X.abs_p_le (by rw [← h]; exact a2.symm)).trans hab)
  rcases le_total (X.q b) (X.q a) with hab | hab
  · exact key h ha hb hab
  · have := key h.symm hb ha hab
    rw [X.er_comm, X.gap_comm h]; linarith

/-- The interaction of two points. -/
noncomputable def itr (a b : Fin M) : ℝ := inter (X.j a) (X.k a) (X.i b) (X.x a) (X.x b)

/-- Two points near different axes. -/
lemma er_cross {a b : Fin M} {e : ℝ} (h : X.i a ≠ X.i b) (ha : X.q a ≤ e) (hb : X.q b ≤ e)
    (he : e ≤ 1 / 1000) :
    X.er a b ≤ 4 * (X.itr a b + X.itr b a) + 10 * e * (X.l a + X.l b) :=
  core_cross (X.rep a) (X.rep b) h.symm ha hb he

/-- Hypotheses of `Wild` for a point of a family. -/
lemma wild {a : Fin M} (h0 : 0 < X.l a) (h1 : X.l a ≤ X.q a / 10 ^ 8) :
    Wild (X.i a) (X.j a) (X.k a) (X.x a) := ⟨X.rep a, h0, h1⟩

lemma er_wild_same {a b : Fin M} (hw : Wild (X.i a) (X.j a) (X.k a) (X.x a)) (h : X.i a = X.i b)
    {e : ℝ} (he : e ≤ 1 / 1000) (hb : X.q b ≤ e) :
    X.er a b ≤ -((1 - X.q a) * min |X.p a (X.j a) - X.p b (X.j a)| (X.l a)) + X.l a / 500 +
      5 * X.l b - 1 / 10 ^ 6 * X.sepPair e a b +
      4 * X.l a * above (X.q a / 10 ^ 4) |X.p b (X.k a)| := by
  have a1 := (X.rep a).ij; have a2 := (X.rep a).ik; have a3 := (X.rep a).jk
  have hl := X.l_nonneg a; have hlb := X.l_nonneg b
  have hq := X.q_le a
  have hs : X.sepPair e a b ≤ X.gap a b := by
    unfold sepPair; split_ifs
    · exact le_rfl
    · exact X.gap_nonneg a b
  have hs0 := X.sepPair_nonneg e a b
  by_cases hc : X.q a / 10 ^ 4 < |X.p b (X.k a)|
  · rw [above, ite_eq_left hc]
    have hm := min_le_right |X.p a (X.j a) - X.p b (X.j a)| (X.l a)
    have hm0 : 0 ≤ min |X.p a (X.j a) - X.p b (X.j a)| (X.l a) := le_min (abs_nonneg _) hl
    have hm1 := mul_le_mul_of_nonneg_right (by linarith [X.q_nonneg a] : 1 - X.q a ≤ 1) hm0
    by_cases ha : X.q a ≤ e
    · have h1 := X.er_same h ha hb he
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 10 * e ≤ 1 / 100)
        (add_nonneg hl hlb)
      linarith
    · have h0 : X.sepPair e a b = 0 := by
        rw [sepPair, ite_eq_right fun h => ha h.1]
      have h1 := X.er_crude a b
      rw [h0]; linarith
  · rw [above, ite_eq_right hc]
    have hr := X.rep b
    rw [← h] at hr
    have h1 := wild_same hw hr (not_lt.1 hc)
    have h2 : X.er a b = err (X.x a) (cell (X.i a) (X.j a) (X.k a) (X.x a)) (X.x b)
        (cell (X.i a) (X.j b) (X.k b) (X.x b)) := by rw [er, cel, cel, ← h]
    have h3 := X.gap_eq (a := a) rfl a1 a2 a3 b
    unfold p at h3
    rw [← h3] at h1
    rw [h2]
    unfold l q p at *
    linarith

lemma er_wild_lean {a b : Fin M} (hw : Wild (X.i a) (X.j a) (X.k a) (X.x a)) (h : X.i b = X.k a)
    (hb : X.q b ≤ 1 / 10 ^ 6) :
    X.er a b ≤ -min (X.q a * |X.p b (X.j a)|) (X.l a) + X.l a / 500 + 5 * X.l b := by
  have hr := X.rep b
  rw [h] at hr
  have h1 := wild_lean hw hr hb
  have h2 : X.er a b = err (X.x a) (cell (X.i a) (X.j a) (X.k a) (X.x a)) (X.x b)
      (cell (X.k a) (X.j b) (X.k b) (X.x b)) := by rw [er, cel, cel, h]
  have hl := X.l_nonneg a
  rw [h2]
  unfold l q p at *
  linarith

/-- The point `b` is on the near side of `a`. -/
def Gd (a b : Fin M) : Prop := Good (X.i a) (X.j a) (X.k a) (X.x a) (X.x b)

open Classical in
lemma er_wild_third {a b : Fin M} (hw : Wild (X.i a) (X.j a) (X.k a) (X.x a)) (h : X.i b = X.j a)
    (hb : X.q b ≤ 1 / 10 ^ 4) :
    X.er a b ≤ (1 - X.q a) * min |X.p a (X.j a) + X.p b (X.i a)| (X.l a) +
      min (X.q a * |X.p b (X.k a)|) (X.l a) + X.l a / 500 + 5 * X.l b -
        X.l a / 2 * (if X.Gd a b then 1 else 0) := by
  have hr := X.rep b
  rw [h] at hr
  have h1 := wild_third hw hr hb
  have h2 : X.er a b = err (X.x a) (cell (X.i a) (X.j a) (X.k a) (X.x a)) (X.x b)
      (cell (X.j a) (X.j b) (X.k b) (X.x b)) := by rw [er, cel, cel, h]
  have hl := X.l_nonneg a
  rw [h2]
  have h3 : X.l a / 2 * (if X.Gd a b then 1 else 0) =
      if Good (X.i a) (X.j a) (X.k a) (X.x a) (X.x b) then |ang (X.x a (X.j a))| / 2 else 0 := by
    unfold Gd l p
    split_ifs <;> ring
  rw [h3]
  unfold l q p at *
  linarith

end Conf

end FejesToth.Discrete
