# ft4.py : exact 4-step three-point kernel for R^3. Integers are numerators over 6000; columns are Delta = 0, 22.5, ..., 180 deg
import numpy as np

pi, h = np.pi, np.pi / 8
Vt = """00 2000 2000 2000 2000 2000 2000 2000 2000 2000
01 1202 1202 1202 1202 1202 1202 1202 1202 1202
02 500 500 500 500 500 500 500 500 500
03 -202 -202 -202 -202 -202 -202 -202 -202 -202
04 -1000 -1000 -1000 -1000 -1000 -1000 -1000 -1000 -1000
11 2096 1842 1392 852 462 306 384 516 596
12 1202 1080 762 372 53 -126 -161 -124 -106
13 500 440 217 -60 -356 -606 -791 -886 -1000
14 -106 -246 -601 -956 -1096 -956 -601 -246 -106
22 2000 1548 1110 420 -250 -641 -860 -827 -1000
23 1106 845 411 -95 -553 -593 -512 -359 -202
24 500 221 -250 -721 -1000 -721 -250 221 500
33 1904 1372 690 -82 -750 -628 -318 46 404
34 1106 688 101 -486 -904 -486 101 688 1106
44 2000 1442 500 -442 -1000 -442 500 1442 2000"""
Ct = """00 6768 5514 3780 1332 0 -852 -504 -408 0
01 -768 -210 -1032 -114 -36 1188 606 924 0
11 6768 2730 1974 -1230 1824 1614 3132 -1116 0"""
Rt = """00 0 294 222 426 -48 -180 -660 -552 -768
01 0 -372 678 -66 0 -1320 -678 -888 0
11 0 2190 852 2604 -1032 216 -1500 1800 768"""


def tab(t, n):
    T = np.zeros((n, n, 9))
    for l in t.split("\n"):
        p = l.split()
        a, b = int(p[0][0]), int(p[0][1])
        T[a, b] = T[b, a] = np.array(p[1:], float) / 6000
    return T


V, C, R = tab(Vt, 5), tab(Ct, 2), tab(Rt, 2)


def cell(x, n):
    j = np.minimum((x / h).astype(int), n - 1)
    return j, x / h - j


def K(a, b, D):  # a=theta(x,y), b=theta(x,z), D=angle at x; K = M - W
    (i, u), (j, v), (k, w) = cell(a, 4), cell(b, 4), cell(D, 8)
    r = sum(
        cu * cv * ((1 - w) * V[i + p, j + q, k] + w * V[i + p, j + q, k + 1])
        for p, cu in ((0, 1 - u), (1, u))
        for q, cv in ((0, 1 - v), (1, v))
    )
    fi, fj = i > 1, j > 1
    I, J = np.where(fi, 3 - i, i), np.where(fj, 3 - j, j)
    U, S = np.where(fi, 1 - u, u), np.where(fj, 1 - v, v)
    m = fi != fj
    k, w = cell(np.where(m, pi - D, D), 8)
    br = lambda p, q: np.minimum(p, q) - p * q
    L = (
        br(U, S) * ((1 - w) * C[I, J, k] + w * C[I, J, k + 1])
        + br(U, 1 - S) * ((1 - w) * R[I, J, k] + w * R[I, J, k + 1])
    )
    return pi * r + np.where(m, -1, 1) * pi / 4 * L


def slack(X, Y, Z):  # pi - perimeter - cyclic sum of K ; must be >= 0
    th = lambda p, q: np.arctan2(np.linalg.norm(np.cross(p, q), axis=1), abs((p * q).sum(1)))

    def an(x, y, z):
        y = np.where((x * y).sum(1) < 0, -1, 1)[:, None] * y
        z = np.where((x * z).sum(1) < 0, -1, 1)[:, None] * z
        n1, n2 = np.cross(x, y), np.cross(x, z)
        return np.arctan2(np.linalg.norm(np.cross(n1, n2), axis=1), (n1 * n2).sum(1))

    a, b, c = th(Y, Z), th(X, Z), th(X, Y)
    return pi - a - b - c - K(b, c, an(X, Y, Z)) - K(a, c, an(Y, X, Z)) - K(a, b, an(Z, X, Y))


if __name__ == "__main__":
    ks = np.minimum(np.arange(16), 16 - np.arange(16))
    ft = lambda T, m: (T[:, :, ks] * np.cos(m * np.arange(16) * h)).sum(2)
    print("min PSD eigenvalue", min(min(np.linalg.eigvalsh(ft(T, m)).min() for m in range(9)) for T in (V, C + R, C - R)))
    r = np.random.default_rng(0)
    U = lambda n: (lambda v: v / np.linalg.norm(v, axis=1)[:, None])(r.normal(size=(n, 3)))
    print("min slack on 1e6 random triples", slack(U(10**6), U(10**6), U(10**6)).min())
    t = r.uniform(0, pi, (3, 10**5))
    P = [np.stack([np.cos(s), np.sin(s), 0 * s], 1) for s in t]
    print("max |slack| on coplanar triples", abs(slack(*P)).max())
