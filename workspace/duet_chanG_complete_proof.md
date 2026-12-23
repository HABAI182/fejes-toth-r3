# Claude Duet Channel G — Complete Computer-Assisted Proof of Fejes Tóth's 1959 Integral Angle-Sum Conjecture in `R^3`
- **URL**: `https://claude.ai/duet/chan_01HLvf34TCWZs3eFoTqxERVv`
- **Harvested**: 2026-12-23 15:46 UTC+8
- **Status**: COMPLETED — **8,914,792 boxes, 0 uncleared** (20s on 4 cores, same totals from `g++` and `clang++`); **UNREFEREED & NOT YET IN LEAN 4**!

## Main Theorem
For every Borel probability measure `mu` on lines in `R^3` (`RP^2`),
`iint theta(x, y) dmu(x) dmu(y) <= pi / 3`.
In particular, for every `M` divisible by `3`, the sum of pairwise non-obtuse angles among `M` lines in `R^3` is at most `(pi/2) * (M^2 / 3) = pi M^2 / 6` (settling L. Fejes Tóth's 1959 conjecture for all `3 | M`, and within `pi/6` for `3 \nmid M`).

## Part 1: Reduction, `d = 2`, and Forced Relations for `d = 3`
- **Reduction**: If `K_x(y, z)` is symmetric PSD in `(y, z)` for each `x`, and `K_x(y, z) + K_y(x, z) + K_z(x, y) <= pi - theta(x, y) - theta(y, z) - theta(x, z)` for all `x, y, z`, integrating against `mu^3` gives `iint theta <= pi/3`.
- **`d = 2`**: `pi/4 - theta(t) = sum_{k odd} (2 / (pi k^2)) cos(2kt)` (all positive); equality iff `mu` is invariant under a 90-degree turn.
- **`d = 3` forced relations**: On all coplanar triples and all orthogonal triples `(e; n, n')`, equality holds and `W` is determined by one antisymmetric function `tau(pi/2 - t) = -tau(t)`:
  - `W_x(y, y) = tau(xy)`
  - `W_x(y, z) = (1/2)(tau(xy) + tau(xz)) - tau(yz)` (coplanar)
  - `W_e(n, n') = 2 tau(nn')`, `W_n(e, n') = -tau(nn')` (`e perp n, n'`)
  - Choice: piecewise linear `tau(22.5 deg) = -2pi/125`, `tau(67.5 deg) = +2pi/125`.

## Part 2: 21-Row Exact Integer Kernel (`h = pi/8`, denom `6000`) & Positivity
- `K = pi Lin[V](alpha, beta, Delta) +- (pi/4) [br(U, S) C_{IJ}(Delta*) + br(U, 1-S) R_{IJ}(Delta*)]`, `br(p, q) = min(p, q) - p q`.
- Exact integer tables `V, C, R` (21 rows, denom `6000`) in `duet_verifier/proof/` (and `src/ft4.py`).
- **PSD proof**: `br(U, S) C + br(U, 1-S) R = cov_+(C+R) + cov_-(C-R)` via even/odd Brownian bridge parts; linear interpolation in `Delta` multiplies Fourier transform by nonnegative triangle kernel; frame relation `V_{4-a,b}(k+8) + V_{a,b}(k) + V_{4,b}(k+4) = 0` reduces `V` to `<= 2x2` blocks; smallest certified pivot/determinant `1.58e-4` (`verify4.py`, 30 digits).
- **Exact identities (I1–I5)** verified in rational arithmetic (`identities.py`) on every cell cut along ridges `alpha +- beta in h Z`.

## Part 3: Shell Closure (14 Regions) & Exterior
- Constants: `a_0 = 0.1`, `w_0 = 0.38`, `q_0 = s_0 = 0.14`, `r_0 = 0.04`, frame radius `X_0 h = 0.4 * pi/8`.
- (a) Near coplanar: type `+` (regions 1, 11, 12) & type `-` (region 2): exact identity for `F/(aw) > 0`.
- (b) Small side `a <= 0.1`, not flat: type `+` (regions 3, 13, 14) & type `-` (region 4): exact identity for `F/a > 0`; Cluster near `(0, pi/2, pi/2)` (regions 5, 6): lower bound `750 F / a >= g_1 s + g_2 U` (`g_1, g_2 >= 30.4` type `+`; `g >= 64.7` type `-`).
- (c) Near orthogonal apex (region 7): exact identity for `F/rho > 0` (`a_0 <= a <= pi/2 - X_0 h`).
- (d) Orthonormal frame (regions 8, 9, 10): exact identity `F = X_1 X_2 G`, `G > 0` on `[0, X_0] x [0, 1]^2`.
- (e) Exterior (`ext.cpp`): `16^3` sorted grid on `[0, pi/2]^3`, direct interval + mean-value gradient bound.
- **Box counts (TOTAL 8,914,792 boxes, 0 uncleared)**:
  - Regions 1,11,12: `113,252` | Region 2: `138,708` | Regions 3,13,14: `1,114,886` | Region 4: `2,739,812`
  - Regions 5,6: `8,192` | Region 7: `4,126,388` | Regions 8,9,10: `20,790` | Exterior: `652,764`.
- **Rounding**: Relative padding `2^-51` on `+, -, *, /, sqrt` and `>= 1e-14` on library calls (to be independently audited & upgraded to strict hardware `fesetround` / exact rational Lean 4 verification!).
- **Verifier archive unpacked into**: `D:\AutoMath\fejes_toth\duet_verifier\`.
