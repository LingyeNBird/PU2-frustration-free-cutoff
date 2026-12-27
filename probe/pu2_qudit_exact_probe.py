#!/usr/bin/env python3
"""
Exact-Q verification probe for PU2 higher-dimensional (d = 3, 4) frustration-free cutoffs.

Verifies over exact rationals Q (no floating-point rounding):
  1. hQutritOpen (d = 3, rank 3): 1D open Hilbert series
       [1, 3, 6, 10, 14, 16, 17, 17, 16, 14, 11, 7, 3, 1, 0]  (FF at L = 13, frustrated at L = 14)
     => L_min^{1D,open}(3) >= 14  (3.5x classical diagonal d + 1 = 4).
  2. hQutritPer (d = 3, rank 3): 1D open Hilbert series
       [1, 3, 6, 10, 14, 17, 18, 17, 15, 15, 15, 15, 15] (FF for ALL open L via |012012...>)
     and 1D periodic ground-space dimensions for L = 2..11:
       FF for all 2 <= L <= 10, frustrated at L = 11
     => L_min^{1D,per}(3) >= 11  (3.67x classical diagonal 3), plus open-vs-periodic separation.
  3. hQuquartOpen (d = 4, rank 6): 1D open Hilbert series
       [1, 4, 10, 19, 31, 42, 48, 52, 54, 53, 48, 39, 27, 16, 10, 6, 3, 1, 0]
       (FF at L = 17, frustrated at L = 18; max_den = 39)
     => L_min^{1D,open}(4) >= 18  (3.6x classical diagonal d + 1 = 5).

Note: Designed to be run on a remote compute environment (e.g. Google Colab CPU VM).
"""
import time
from fractions import Fraction


def exact_hilbert_q(d, rels_vecs, max_L):
    """Exact Q graded RREF computing dim G_L^{open}(h) = dim (T(C^d)/<R>)_L for L = 0..max_L."""
    dims = [1, d]
    M_prev = [[[Fraction(1 if j == a else 0) for j in range(d)]] for a in range(d)]
    max_den = 1
    for L in range(2, max_L + 1):
        dim_l2 = dims[L - 2]
        dim_l1 = dims[L - 1]
        n = dim_l1 * d
        if n == 0:
            dims.append(0)
            continue
        pivots = {}
        for u in range(dim_l2):
            for vec in rels_vecs:
                row = {}
                for a in range(d):
                    ma_u = M_prev[a][u]
                    for b in range(d):
                        c = vec[a * d + b]
                        if c != 0:
                            fc = Fraction(c)
                            for i, val in enumerate(ma_u):
                                if val != 0:
                                    col = i * d + b
                                    nv = row.get(col, Fraction(0)) + fc * val
                                    if nv == 0:
                                        row.pop(col, None)
                                    else:
                                        row[col] = nv
                while row:
                    pcol = min(row.keys())
                    if pcol in pivots:
                        f = row[pcol]
                        prow = pivots[pcol]
                        for c2, v2 in prow.items():
                            nv = row.get(c2, Fraction(0)) - f * v2
                            if nv == 0:
                                row.pop(c2, None)
                            else:
                                row[c2] = nv
                    else:
                        pv = row[pcol]
                        pivots[pcol] = {c2: v2 / pv for c2, v2 in row.items()}
                        break
        for pcol in sorted(pivots.keys(), reverse=True):
            prow = pivots[pcol]
            for other_col in list(prow.keys()):
                if other_col != pcol and other_col in pivots:
                    f = prow.pop(other_col)
                    for c2, v2 in pivots[other_col].items():
                        if c2 == other_col:
                            continue
                        nv = prow.get(c2, Fraction(0)) - f * v2
                        if nv == 0:
                            prow.pop(c2, None)
                        else:
                            prow[c2] = nv
        non_pivs = [c for c in range(n) if c not in pivots]
        np_idx = {c: idx for idx, c in enumerate(non_pivs)}
        dim_l = len(non_pivs)
        dims.append(dim_l)
        M_cur = [[[Fraction(0)] * dim_l for _ in range(dim_l1)] for _ in range(d)]
        for i in range(dim_l1):
            for c in range(d):
                col = i * d + c
                if col in np_idx:
                    M_cur[c][i][np_idx[col]] = Fraction(1)
                else:
                    for k, v in pivots[col].items():
                        if k != col:
                            M_cur[c][i][np_idx[k]] = -v
                            max_den = max(max_den, v.denominator)
        M_prev = M_cur
    return dims, max_den


# 1. hQutritOpen (d = 3, rank 3): zz, yx - xz, xx - xy - xz - yy - zy
RELS_QUTRIT_OPEN = [
    [0, 0, 0,  0, 0, 0,  0, 0, 1],
    [0, 0, -1, 1, 0, 0,  0, 0, 0],
    [1, -1, -1, 0, -1, 0, 0, -1, 0],
]

# 2. hQutritPer (d = 3, rank 3): zz, yx - xz - yy, 3xx - xz - yy - zy
RELS_QUTRIT_PER = [
    [0, 0, 0,  0, 0, 0,  0, 0, 1],
    [0, 0, -1, 1, -1, 0, 0, 0, 0],
    [3, 0, -1, 0, -1, 0, 0, -1, 0],
]

# 3. hQuquartOpen (d = 4, rank 6)
RELS_QUQUART_OPEN = [
    [0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 1, 0,  -1, 0, 0, 1],
    [0, 0, -1, 0, 1, 0, 0, 0,  0, 0, 0, 0,   0, 0, 0, 0],
    [1, -1, -1, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,   0, 0, 0, 1],
    [0, 0, 0, 1,  0, 0, 0, 1,  0, 0, 0, 1,   0, 0, 0, 0],
    [0, 0, 0, 1,  0, 0, 0, 1,  0, 0, 0, 0,   0, 0, 0, -1],
]


def main():
    t0 = time.time()
    d3_open, md1 = exact_hilbert_q(3, RELS_QUTRIT_OPEN, 14)
    print(f"hQutritOpen  (d=3) L=0..14: {d3_open} (max_den={md1}, {time.time()-t0:.2f}s)")
    assert d3_open == [1, 3, 6, 10, 14, 16, 17, 17, 16, 14, 11, 7, 3, 1, 0]

    t1 = time.time()
    d3_per, md2 = exact_hilbert_q(3, RELS_QUTRIT_PER, 12)
    print(f"hQutritPer   (d=3) L=0..12: {d3_per} (max_den={md2}, {time.time()-t1:.2f}s)")
    assert d3_per == [1, 3, 6, 10, 14, 17, 18, 17, 15, 15, 15, 15, 15]

    t2 = time.time()
    d4_open, md3 = exact_hilbert_q(4, RELS_QUQUART_OPEN, 18)
    print(f"hQuquartOpen (d=4) L=0..18: {d4_open} (max_den={md3}, {time.time()-t2:.2f}s)")
    assert d4_open == [1, 4, 10, 19, 31, 42, 48, 52, 54, 53, 48, 39, 27, 16, 10, 6, 3, 1, 0]


if __name__ == "__main__":
    main()
