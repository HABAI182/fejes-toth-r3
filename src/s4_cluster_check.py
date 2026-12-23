"""s4_cluster_check.py : float sanity check of the hand-derived cluster constants used in FejesToth/ClusterProof.lean (not part of any proof)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from ft4 import K
pi = np.pi; h = pi / 8; R = np.random.default_rng(1); n = 2000000; M = 0.14
ac = lambda x: np.arccos(np.clip(x, -1, 1))
def F(sg, a, b, c):
    ca, cb, cc, sa, sb, sc = np.cos(a), np.cos(b), np.cos(c), np.sin(a), np.sin(b), np.sin(c)
    A = ac((sg * ca - cb * cc) / (sb * sc)); B = ac((sg * cb - ca * cc) / (sa * sc)); C = ac((sg * cc - ca * cb) / (sa * sb))
    return 6000 / pi * (pi - a - b - c - K(b, c, A) - K(a, c, B) - K(a, b, C)), A, B, C
a = M * R.random(n)**.5 + 1e-3; a = np.minimum(a, M); s = M * R.random(n)
q = M * R.random(n); r = q - s * a; ok = r >= 0          # b = pi/2-q <= c = pi/2-r
a, s, q, r = a[ok], s[ok], q[ok], r[ok]
f, A, B, C = F(1, a, pi / 2 - q, pi / 2 - r); S, W, U = a / h, q / h, r / h; D = W - U
g = f - 30 * D - 10 * S * U
print('type +: min(F6 - 30D - 10SU) =', g.min(), ' min F6/(D+SU) =', (f / (D + S * U + 1e-12)).min())
t = R.random(len(a)); q, r = np.maximum(t, 1 - t) * s * a, np.minimum(t, 1 - t) * s * a
f, A, B, C = F(-1, a, pi / 2 - q, pi / 2 - r); print('type -: min F6/(U+W) =', (f / (s * a / h + 1e-12)).min())
