#!/usr/bin/env python3
"""
Fast Colab probe: extend hQutritPer (d=3, r=3, periodic cutoff 11) to d=4 by adding a 4th
generator x_3 with sparse integer relations in the x_3-ideal (so all 2<=L<=10 stay FF
automatically!), searching for a compact d=4 periodic cutoff >= 12 (beating 11!).
"""
import random
import time

# hQutritPer relations on {0, 1, 2}:
BASE_RELS = [
    [(2, 2, 1)],
    [(1, 0, 1), (0, 2, -1), (1, 1, -1)],
    [(0, 0, 3), (0, 2, -1), (1, 1, -1), (2, 1, -1)],
]

def periodic_dims_mod_p(d, rels, max_L=15, p=1000000007, max_open_dim=350):
    """
    Compute dim of 1D periodic ground space G_L^{per} for L=2..max_L!
    Wait: G_L^{per} is the dual of A_L / [A_{L-1}, ...], specifically:
    A_L^{open} has right-multiplication matrices M[a] : A_{L-1} -> A_L.
    A periodic ground state is a linear functional phi on A_L^{open} that ALSO satisfies
    all wrap-around relations: for each rel = sum c_{a,b} a b, and every word u of length L-2,
    sum c_{a,b} phi(b u a) = 0!
    Wait: we can build left- and right-mult or simply compute dim of the wrap-around quotient!
    Let's track basis words of A_L^{open} (length L) by their first letter and middle (L-2) and last letter!
    Actually, for periodic: we need for each u in basis(A_{L-2}) and each rel sum c_{a,b} a b,
    the vector sum c_{a,b} [b * u * a] in A_L^{open}!
    To compute [b * u * a] fast:
      - We have right-mult R[L-1][a] : A_{L-1} -> A_L.
      - We also maintain left-mult Lmat[L-2][b] : A_{L-2} -> A_{L-1}!
      Then [b * u * a] = R[L-1][a] (Lmat[L-2][b] (u))!!
    Let's verify that!
      Lmat[0][b](1) = e_b in A_1.
      By induction, given Lmat[k][b] : A_k -> A_{k+1} and R[k][a] : A_k -> A_{k+1}:
      For basis element e_v of A_{k+1}, pick a representation e_v = e_u * a (using free_cols of step k+1!).
      Then b * e_v = (b * e_u) * a = R[k+1][a](Lmat[k][b](u))!!
    SO FAST!! O(dim^2) per degree!!
    """
    dims = [1, d]
    # R_mats[k][a] maps basis of A_k to sparse vec in A_{k+1}
    R_mats = [[[(a, 1)]] for a in range(d)]  # k=0: A_0 -> A_1
    L_mats = [[[(a, 1)]] for a in range(d)]  # k=0: A_0 -> A_1
    per_dims = {}

    for L in range(2, max_L + 1):
        dim_l2, dim_l1 = dims[L - 2], dims[L - 1]
        n = dim_l1 * d
        if dim_l1 == 0:
            per_dims[L] = 0
            return per_dims, dims
        if dim_l1 > max_open_dim:
            return per_dims, dims
        # Build open quotient A_L = (A_{L-1} x d) / <A_{L-2} * rels>
        piv = {}
        for u in range(dim_l2):
            for rel in rels:
                row = {}
                for a, b, c in rel:
                    cm = c % p
                    if cm == 0: continue
                    for i, val in R_mats[a][u]:
                        col = i * d + b
                        row[col] = (row.get(col, 0) + cm * val) % p
                row = {k: v for k, v in row.items() if v != 0}
                while row:
                    pcol = min(row)
                    if pcol in piv:
                        f = row[pcol]
                        for c2, v2 in piv[pcol].items():
                            nv = (row.get(c2, 0) - f * v2) % p
                            if nv == 0: row.pop(c2, None)
                            else: row[c2] = nv
                    else:
                        inv = pow(row[pcol], p - 2, p)
                        piv[pcol] = {c2: (v * inv) % p for c2, v in row.items()}
                        break
        dim_l = n - len(piv)
        dims.append(dim_l)
        if dim_l == 0:
            per_dims[L] = 0
            return per_dims, dims
        free_cols = [c for c in range(n) if c not in piv]
        free_idx = {c: ii for ii, c in enumerate(free_cols)}
        red = [None] * n
        for c in range(n - 1, -1, -1):
            if c not in piv:
                red[c] = [(free_idx[c], 1)]
            else:
                acc = {}
                for c2, v2 in piv[c].items():
                    if c2 == c: continue
                    for j, vj in red[c2]:
                        acc[j] = (acc.get(j, 0) - v2 * vj) % p
                red[c] = [(j, v) for j, v in sorted(acc.items()) if v != 0]
        R_new = [[red[i * d + b] for i in range(dim_l1)] for b in range(d)]

        # Compute wrap-around relations in A_L: for u in 0..dim_l2-1 and rel: sum c * R_new[a](L_mats[b][u])
        wpiv = {}
        for u in range(dim_l2):
            for rel in rels:
                row = {}
                for a, b, c in rel:
                    cm = c % p
                    if cm == 0: continue
                    for i, v1 in L_mats[b][u]:
                        for j, v2 in R_new[a][i]:
                            row[j] = (row.get(j, 0) + cm * v1 * v2) % p
                row = {k: v for k, v in row.items() if v != 0}
                while row:
                    pcol = min(row)
                    if pcol in wpiv:
                        f = row[pcol]
                        for c2, v2 in wpiv[pcol].items():
                            nv = (row.get(c2, 0) - f * v2) % p
                            if nv == 0: row.pop(c2, None)
                            else: row[c2] = nv
                    else:
                        inv = pow(row[pcol], p - 2, p)
                        wpiv[pcol] = {c2: (v * inv) % p for c2, v in row.items()}
                        break
        per_dims[L] = dim_l - len(wpiv)

        # Build L_new[b] : A_{L-1} -> A_L using free_cols of previous step!
        # Wait: we need prev_free_cols! Let's compute L_new for A_{L-1} -> A_L:
        # Actually, L_mats currently maps A_{L-2} -> A_{L-1}.
        # To build L_next : A_{L-1} -> A_L, we just know how each basis vector i of A_{L-1}
        # was formed as (u, a) in prev_free_cols!
        if L == 2:
            # Basis of A_1 is just single letters 0..d-1, so b * (a) = R_new[a][b]!
            L_next = [[R_new[a][b] for a in range(d)] for b in range(d)]
        else:
            L_next = []
            for b in range(d):
                mat_b = []
                for col in prev_free_cols:
                    u_prev, a_prev = col // d, col % d
                    # b * (e_{u_prev} * a_prev) = (b * e_{u_prev}) * a_prev = R_new[a_prev](L_mats[b][u_prev])
                    acc = {}
                    for i, v1 in L_mats[b][u_prev]:
                        for j, v2 in R_new[a_prev][i]:
                            acc[j] = (acc.get(j, 0) + v1 * v2) % p
                    mat_b.append([(j, v) for j, v in sorted(acc.items()) if v != 0])
                L_next.append(mat_b)

        prev_free_cols = free_cols
        R_mats = R_new
        L_mats = L_next

    return per_dims, dims


def main():
    # Sanity check on hQutritPer (d=3): should be nonzero for 2..10, 0 at 11!
    pd3, od3 = periodic_dims_mod_p(3, BASE_RELS, max_L=12)
    print("Sanity hQutritPer (d=3): per_dims =", pd3, flush=True)
    assert all(pd3[L] > 0 for L in range(2, 11)) and pd3[11] == 0

    # Search sparse x_3-ideal extensions of hQutritPer (d=4)!
    # Keep x_3^2 = 0, plus 3-4 relations involving x_3 (so total r=6 or 7, small open_dim!).
    rng = random.Random(12345)
    x3_pairs = [(i, 3) for i in range(3)] + [(3, i) for i in range(3)]
    best_L = 11
    best_rels = None
    t0 = time.time()
    trials = 0
    while time.time() - t0 < 25.0:
        trials += 1
        # Always include x_3^2 = 0; add 2 or 3 random sparse {-1, 0, 1} relations on x3_pairs
        n_extra = rng.choice([2, 3])
        extra = [[(3, 3, 1)]]
        for _ in range(n_extra):
            k = rng.choice([1, 2, 3])
            chosen = rng.sample(x3_pairs, k)
            rel = [(a, b, rng.choice([-1, 1])) for (a, b) in chosen]
            extra.append(rel)
        rels = BASE_RELS + extra
        pd, od = periodic_dims_mod_p(4, rels, max_L=18, max_open_dim=180)
        # Find first L >= 2 with pd[L] == 0
        first_zero = None
        for L in range(2, 19):
            if L not in pd:
                break
            if pd[L] == 0:
                first_zero = L
                break
        if first_zero is not None and first_zero > best_L:
            best_L = first_zero
            best_rels = extra
            print(f"  [trial {trials}] NEW d=4 PERIODIC RECORD L={first_zero}! extra={extra}", flush=True)
            print(f"    per_dims={pd}", flush=True)
            print(f"    open_dims={od}", flush=True)
    print(f"Done {trials} trials in {time.time()-t0:.1f}s. Best d=4 periodic first_zero = {best_L}", flush=True)


if __name__ == "__main__":
    main()
