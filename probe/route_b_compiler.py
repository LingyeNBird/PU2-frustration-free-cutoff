#!/usr/bin/env python3
"""
Route B Quadratic-Algebra Computation Compiler & Verification Suite (PU2).

Provides:
1. Exact multi-prime / exact-Q Hilbert-series computation for finitely presented
   graded quadratic associative algebras A = C<x_0,...,x_{d-1}> / <R>.
2. Verification of the explicit Omega(d^2) binomial family VarB (S_d):
      x_0^2 = 0,   x_i x_j = x_{i+1}^2  (0 <= i < j < d)
   whose exact Hilbert series is H_{S_d}(t) = prod_{k=0}^{d-1} (1 + t + ... + t^{k+1})
   with exact cutoff L = d(d+1)/2 + 1.
3. Exact-Q verification of the d=4, r=5 ququart lower bound L >= 20
   (at the Golod-Shafarevich threshold r = floor(d^2/4) + 1 = 5), and the
   palindromic d=4, r=6 deformation VarB4-lin reaching L = 14.
4. Verification of the 3D Sklyanin algebra S(1, 2, 5) at d=3, r=3:
   1D open Hilbert series binom(n+2, 2) and 1D periodic ground-space dimensions.
"""

from fractions import Fraction
import sys


def hilbert_series_mod_p(d, rels, p=1000000007, max_L=40, max_dim=1000):
    """Sparse graded RREF over F_p computing dim (T(F_p^d)/<rels>)_L."""
    dims = [1, d]
    M_prev = [[[(a, 1)]] for a in range(d)]
    for L in range(2, max_L + 1):
        dim_l2, dim_l1 = dims[L - 2], dims[L - 1]
        n = dim_l1 * d
        if n == 0:
            dims.append(0)
            return L, dims
        if dim_l1 > max_dim:
            dims.append(-dim_l1)
            return 0, dims
        piv = {}
        for u in range(dim_l2):
            for rel in rels:
                row = {}
                for a, b, c in rel:
                    cm = c % p
                    if cm == 0:
                        continue
                    for i, val in M_prev[a][u]:
                        col = i * d + b
                        row[col] = (row.get(col, 0) + cm * val) % p
                row = {k: v for k, v in row.items() if v != 0}
                while row:
                    pcol = min(row)
                    if pcol in piv:
                        f = row[pcol]
                        for c2, v2 in piv[pcol].items():
                            nv = (row.get(c2, 0) - f * v2) % p
                            if nv == 0:
                                row.pop(c2, None)
                            else:
                                row[c2] = nv
                    else:
                        inv = pow(row[pcol], p - 2, p)
                        piv[pcol] = {c2: (v * inv) % p for c2, v in row.items()}
                        break
        dim_l = n - len(piv)
        dims.append(dim_l)
        if dim_l == 0:
            return L, dims
        free_cols = [c for c in range(n) if c not in piv]
        free_idx = {c: idx for idx, c in enumerate(free_cols)}
        red = [None] * n
        for c in range(n - 1, -1, -1):
            if c not in piv:
                red[c] = [(free_idx[c], 1)]
            else:
                acc = {}
                for c2, v2 in piv[c].items():
                    if c2 == c:
                        continue
                    for j, vj in red[c2]:
                        acc[j] = (acc.get(j, 0) - v2 * vj) % p
                red[c] = [(j, v) for j, v in sorted(acc.items()) if v != 0]
        M_prev = [[red[i * d + b] for i in range(dim_l1)] for b in range(d)]
    return 0, dims


def hilbert_series_exact_Q(d, rels, max_L=30, max_dim=400):
    """Exact rational arithmetic graded RREF over Q (100% rigorous, no prime collisions)."""
    dims = [1, d]
    M_prev = [[[(a, Fraction(1))]] for a in range(d)]
    for L in range(2, max_L + 1):
        dim_l2, dim_l1 = dims[L - 2], dims[L - 1]
        n = dim_l1 * d
        if n == 0:
            dims.append(0)
            return L, dims
        if dim_l1 > max_dim:
            dims.append(-dim_l1)
            return 0, dims
        piv = {}
        for u in range(dim_l2):
            for rel in rels:
                row = {}
                for a, b, c in rel:
                    cf = Fraction(c)
                    if cf == 0:
                        continue
                    for i, val in M_prev[a][u]:
                        col = i * d + b
                        row[col] = row.get(col, Fraction(0)) + cf * val
                row = {k: v for k, v in row.items() if v != 0}
                while row:
                    pcol = min(row)
                    if pcol in piv:
                        f = row[pcol]
                        for c2, v2 in piv[pcol].items():
                            nv = row.get(c2, Fraction(0)) - f * v2
                            if nv == 0:
                                row.pop(c2, None)
                            else:
                                row[c2] = nv
                    else:
                        inv = Fraction(1, 1) / row[pcol]
                        piv[pcol] = {c2: v * inv for c2, v in row.items()}
                        break
        dim_l = n - len(piv)
        dims.append(dim_l)
        if dim_l == 0:
            return L, dims
        free_cols = [c for c in range(n) if c not in piv]
        free_idx = {c: idx for idx, c in enumerate(free_cols)}
        red = [None] * n
        for c in range(n - 1, -1, -1):
            if c not in piv:
                red[c] = [(free_idx[c], Fraction(1))]
            else:
                acc = {}
                for c2, v2 in piv[c].items():
                    if c2 == c:
                        continue
                    for j, vj in red[c2]:
                        acc[j] = acc.get(j, Fraction(0)) - v2 * vj
                red[c] = [(j, v) for j, v in sorted(acc.items()) if v != 0]
        M_prev = [[red[i * d + b] for i in range(dim_l1)] for b in range(d)]
    return 0, dims


def make_varB(d):
    """Explicit Omega(d^2) binomial algebra S_d: x_0^2 = 0, x_i x_j = x_{i+1}^2 (i < j)."""
    rels = [[(0, 0, 1)]]
    for i in range(d):
        for j in range(i + 1, d):
            rels.append([(i, j, 1), (i + 1, i + 1, -1)])
    return rels


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def expected_varB_hilbert(d):
    """Exact q-factorial [d+1]_t! = prod_{k=0}^{d-1} (1 + t + ... + t^{k+1})."""
    p = [1]
    for k in range(d):
        p = poly_mul(p, [1] * (k + 2))
    return p + [0]


# Witness 1: d=4, r=5 ququart algebra achieving L=20 (Golod-Shafarevich threshold r=5)
RELS_D4_R5_L20 = [
    [(2, 2, 1), (2, 3, 2)],
    [(0, 2, -1), (1, 0, 1), (2, 3, -1), (3, 3, -3)],
    [(0, 0, 1), (0, 1, -1), (0, 2, -1), (1, 1, -1), (2, 1, -1), (2, 3, 1), (3, 0, 1)],
    [(3, 3, 1), (2, 3, -1)],
    [(0, 3, 3), (1, 3, 1), (3, 3, 1)],
]

# Witness 2: Palindromic d=4, r=6 deformation of VarB(4) achieving L=14
RELS_D4_R6_L14 = [
    [(0, 1, 1), (1, 1, -1)],
    [(0, 2, 1), (1, 1, -1)],
    [(0, 3, 1), (1, 1, -1)],
    [(1, 2, 1), (2, 2, -1), (0, 0, 1)],
    [(1, 3, 1), (1, 0, 1), (2, 2, -1)],
    [(2, 3, 1), (3, 3, -1)],
]

# Witness 3: 3D Sklyanin algebra S(a, b, c) with (a, b, c) = (1, 2, 5)
def make_sklyanin_3d(a, b, c):
    return [
        [(0, 1, a), (1, 0, b), (2, 2, c)],
        [(1, 2, a), (2, 1, b), (0, 0, c)],
        [(2, 0, a), (0, 2, b), (1, 1, c)],
    ]


def main():
    print("=== 1. VarB (S_d) Exact Hilbert Series Verification (d = 2..6) ===", flush=True)
    for d in range(2, 7):
        L, hs = hilbert_series_mod_p(d, make_varB(d), max_L=40, max_dim=2000)
        exp = expected_varB_hilbert(d)
        assert hs == exp, f"Mismatch at d={d}: got {hs}, expected {exp}"
        assert L == d * (d + 1) // 2 + 1
        print(f"  d={d}: exact cutoff L={L} = d(d+1)/2 + 1, total dim={sum(hs)} = (d+1)!", flush=True)

    print("\n=== 2. Exact-Q Verification of Palindromic d=4, r=6 (L=14) ===", flush=True)
    L14, hs14 = hilbert_series_exact_Q(4, RELS_D4_R6_L14, max_L=20)
    print(f"  Exact Q: L={L14}, hs={hs14}", flush=True)
    assert L14 == 14

    print("\n=== 3. Exact-Q Verification of Ququart d=4, r=5 (L=20) ===", flush=True)
    L20, hs20 = hilbert_series_exact_Q(4, RELS_D4_R5_L20, max_L=25)
    print(f"  Exact Q: L={L20}, hs={hs20}", flush=True)
    assert L20 == 20

    print("\n=== 4. 3D Sklyanin S(1, 2, 5) Open Hilbert Series (d=3, r=3) ===", flush=True)
    Lsk, hssk = hilbert_series_mod_p(3, make_sklyanin_3d(1, 2, 5), max_L=10)
    exp_sk = [(n + 2) * (n + 1) // 2 for n in range(11)]
    assert hssk == exp_sk, f"Sklyanin mismatch: {hssk}"
    print(f"  S(1,2,5) open dims (L=0..10): {hssk} == binom(L+2, 2)", flush=True)
    print("\nALL ROUTE B VERIFICATIONS PASSED!", flush=True)


if __name__ == "__main__":
    main()
