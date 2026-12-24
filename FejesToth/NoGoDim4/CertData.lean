module

public import FejesToth.NoGoDim4.CertEval

/-!
# Certificate data

The five side lengths `5°, 5.2°, 85°, 84.8°, 90°`, the interior terms contributed by the ten line
triples (in the order of the triples), and the ten integer weights.
-/

@[expose] public section

namespace FejesToth.NoGo

/-- The five side lengths. -/
def sideE : ℕ → Ex
  | 0 => .div .pi (.z 36)
  | 1 => .div (.mul (.z 13) .pi) (.z 450)
  | 2 => .sub (.div .pi (.z 2)) (.div .pi (.z 36))
  | 3 => .sub (.div .pi (.z 2)) (.div (.mul (.z 13) .pi) (.z 450))
  | _ => .div .pi (.z 2)

/-- Cosine of the dihedral angle between the sides `p` and `q`, opposite to `r`. -/
def dihE (p q r : Ex) : Ex :=
  .div (.sub (.cos r) (.mul (.cos p) (.cos q))) (.mul (.sin p) (.sin q))

/-- One interior term: the height is `∓ cos` of a dihedral angle, `w0, w1, w2` are the weights on
the `(0,0)`, off-diagonal and `(1,1)` entries, `C` is `2 ^ 60` times the height, rounded, and
`J / 1000` bounds the reciprocal of its sine. -/
structure Item where
  neg : Bool
  p : ℕ
  q : ℕ
  r : ℕ
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  C : ℤ
  J : ℤ

/-- The height as an expression. -/
def Item.ex (t : Item) : Ex :=
  if t.neg then .sub (.z 0) (dihE (sideE t.p) (sideE t.q) (sideE t.r))
  else dihE (sideE t.p) (sideE t.q) (sideE t.r)

/-- The interior terms of the ten triples. -/
def items : List Item := [
  ⟨true, 0, 2, 2, 5524, 0, 0, -4403972847829795, 1002⟩,
  ⟨false, 2, 2, 0, -2762, 0, 0, 1148500709298193158, 11432⟩,
  ⟨true, 0, 2, 3, 4154, 0, 0, -50572273812746273, 1002⟩,
  ⟨true, 0, 3, 2, 0, 4154, 0, 41601602058746395, 1002⟩,
  ⟨false, 2, 3, 0, 0, -4154, 0, 1148506411819889122, 11439⟩,
  ⟨true, 0, 3, 3, 0, 6114, 0, -4581084109519742, 1002⟩,
  ⟨false, 3, 3, 0, 0, 0, -3057, 1148497953990091009, 11428⟩,
  ⟨true, 1, 2, 2, 0, 11664, 0, -4580369169351728, 1002⟩,
  ⟨false, 2, 2, 1, -5832, 0, 0, 1148140220038770938, 10993⟩,
  ⟨true, 1, 2, 3, 0, 2050, 0, -48977566658530947, 1002⟩,
  ⟨true, 1, 3, 2, 0, 0, 2050, 39646456419727924, 1002⟩,
  ⟨false, 2, 3, 1, 0, -2050, 0, 1148145810238566512, 11000⟩,
  ⟨true, 1, 2, 4, 0, 60654, 0, 1108347910796145824, 3633⟩,
  ⟨true, 1, 3, 3, 0, 0, 9610, -4764574429152405, 1002⟩,
  ⟨false, 3, 3, 1, 0, 0, -4805, 1148137240051870546, 10990⟩,
  ⟨false, 2, 2, 3, -10369, 0, 0, 96467294079211122, 1005⟩,
  ⟨false, 2, 3, 2, 0, -20738, 0, 92104740621316555, 1005⟩,
  ⟨false, 2, 3, 3, 0, -6618, 0, 96145202112215336, 1005⟩,
  ⟨false, 3, 3, 2, 0, 0, -3309, 91767127233668060, 1005⟩,
  ⟨false, 3, 3, 3, 0, 0, -9018, 95808847658921328, 1005⟩]

end FejesToth.NoGo
