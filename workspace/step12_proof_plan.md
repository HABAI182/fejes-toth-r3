# Step 12: simplified proof of the remaining cases (blueprint for Lean)

Status: hand proof with numerical checks of the pair estimates (`workspace/s12_run/pairs.py`, `vpairs.py`). NOT formalized unless a Lean
theorem is named. It replaces Patches 5-8 of `duet_chanL_3nmidm_referee.md` by an argument with fewer constants.

## Notation
Units of a quarter turn: `ang t = (2/pi) arcsin t`. `Rep i j k x`: x is near axis i, leans to k, smallest coordinate x_j.
`q = ang x_k`, `l = ang x_j`, `mu_x = |l|`. `psame` = probability that the random cells (`cell`) agree.
`E(x,y) = psame - ang |<x,y>|`. Goal: `sum_{x,y} E <= 2 L`, `2 L = 2 floor(M^2/3) - E[#ordered separated pairs] >= 0`.
`n = M/3`, `u = |l-l'|`, `v = |q-q'|`.

## Reduction (Lean: `violating_limit`)
Violating families have a weak limit mu which is a frame mixture, and the potential of mu is >= pi/3 - o(1) at EVERY point.
`potential_le` then puts every point near {e} u e^perp, or (cross case) near three coordinate circles.
First normalise each family by a rotation minimising sum_x (|x_0|+|x_1|+|x_2|) over orthonormal frames.

## Case I (the limit is not a cross)
Pick e among the points near the axis with least distance sum. Cover the equator by finitely many line-metric balls with null boundary
and mass < 1/3 (possible at each point because no line of the equator has mass 1/3). In each cell j use the weighted one-dimensional energy
inequality `sum_{z,w}|a_z - c_w| >= (b/a) sum_{z<z'}|a-a'| + (a/b) sum_{w<w'}|c-c'|`. Sum over cells. The coefficient of the first sum is
> 1 because the integral of |<v,.>| over the equator exceeds 1/3, and of the second because each b_j < (1/3-c)M. Pairs across cells are few.

## Case II (near a cross): pair estimates
| name | statement | Lean / numerical evidence |
|---|---|---|
| psame bounds | `same_le`, `cross_le`, `cross_le'` | proved in `Cells.lean` |
| G0 | E <= 0 on the circles | proved: `circle_pair` |
| G0' | same cluster, different circles: E <= -min/20 | from `mul_add_le_ang` in `Trig.lean`; numerically true with 1/10, false with 1/5 |
| G1 | E(x,y) <= E(x',y') + K(mu_x+mu_y), x' the projection to the circle | sup 1.614 |
| G2 | same cluster, coordinates <= eps: E <= -0.3 min(u,v) + K eps (mu_x+mu_y) | K < 0.06 |
| G3 | clusters i,j, small: E <= K(\|x_k y_k\| + \|x_k y_i\| + \|y_k x_j\|) | sup 1.042 |
| G4 | x with l << q, x' with q' << q: E <= -(1-q)(l - l'^+)^+ + small l | excess 0.006 l at ratio 1/300 |
| G5 | same x, z near axis k: E <= small l + K mu_z | sup < 0 with K = 1 |
| G6 | same x, y near axis j: E - (1-q)(l-lam^+)^+ <= -(1-small) l (good) or 3/4 l (bad), up to K mu_y | -0.966, 0.707 |

## Case II: counting
* `D_ij(t)` = flips i->j minus flips j->i at cut t; `Exc` = {t : some |D_ij(t)| >= eta n}. Then `L >= c eta^2 n^2 |Exc|`.
* `R2` = sum over same-cluster ordered pairs of min(u,v) >= integral over t of the number of pairs separated by both cuts at level t.
* Table: quadrant counts a,b,c,d give `ad+bc >= (a+b)(c+d)(a+c)(b+d)/n^2`, and `ad+bc >= c0 a n` when both margins are <= 0.6 n.
  With frame minimality (pooled medians 0) this gives, level by level, `n sum mu_x <= K (R2 + n^2 |Exc|)` with K absolute. No gap lemma.
* `kappa_ij` = the (beta n)-quantile of |coordinates| on axis pair ij. Wild: main coordinate > Lambda kappa. At most 3 beta n points are wild.
  Domination: `n^2 min(kappa_ij, kappa_ik) <= K_beta (R2 + n^2 |Exc|)`, by the table at each level t < min.
* Core-core cross terms (G3): products of coordinates on two different axis pairs, <= Lambda^2 n^2 kappa kappa', absorbed since kappa <= eps.
* Wild x versus core: matching the clusters i and j level by level turns G4+G6 into
  `sum_y E(x,y) <= -c n mu_x + K sum_y mu_y + (K_eta/n)(R2 + n^2|Exc|)`; bad points number <= (1/2+2 eta) n unless R2 or Exc pays.
* Wild-wild: G1. Order of constants: zeta, eta, beta, Lambda, eps, M_0.
