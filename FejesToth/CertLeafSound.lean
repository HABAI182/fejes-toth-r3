module

public import FejesToth.CertEnc
public import FejesToth.CertDeriv

/-!
# Soundness of a leaf

`leaf_false`: no minimal triangle lies in an accepted leaf box.
-/

@[expose] public section

namespace FejesToth.Chk

open Real

theorem leaf_false {lam side : Bool} {surf : ℕ} {P Y Z : Gv} {a b c A B C : ℝ} {code : ℕ}
    (h : Ctx lam side surf P Y Z a b c A B C) (hk : leaf lam side surf P Y Z code = true) :
    False := by
  rw [leaf_eq] at hk
  dsimp only at hk
  cases k3' : Nat.beq (code % 8) 3
  swap
  · rw [k3', Bool.cond_true] at hk
    exact k3_false h hk
  rw [k3', Bool.cond_false] at hk
  cases k0' : Nat.beq (code % 8) 0
  swap
  · rw [k0', Bool.cond_true] at hk
    exact k0_false h hk
  rw [k0', Bool.cond_false, Bool.and_eq_true] at hk
  obtain ⟨hX, hk⟩ := hk
  have hc := h.cand
  have E := enc_of h hX
  cases k1' : Nat.beq (code % 8) 1
  swap
  · rw [k1', Bool.cond_true] at hk
    exact val_false hc E hk
  rw [k1', Bool.cond_false, Bool.and_eq_true] at hk
  obtain ⟨hd, hk⟩ := hk
  have S := scal_of (lam := lam) (P := P) hc.sph.sb (fun _ => E.a.g hc.sph.a1.le)
    (E.b.g hc.sph.b1.le) h.hP1
  obtain ⟨α, β, γ, δ, Q⟩ := rates_sound hc E S (code / 8) hd
  refine der_false hc E Q (fun h4 => ?_) hk
  subst h4
  have h1 := E.b.1.2
  rw [hc.shp.2.1, cu_half] at h1
  have h2 : ((512 : ℕ) : ℝ) ≤ (boxG lam 4 P Y Z (code / 8)).b.hi := by push_cast; linarith
  exact_mod_cast h2

end FejesToth.Chk
