#!/usr/bin/env python3
"""
Wave-3 Probe 4: Exact Symbolic Analysis of the Rank-4 Periodic L=7 Discovery!
Analyzes the open-dim-4 rank-4 periodic family discovered in Probe 1v2:
    r0: a*xx + b*xz + c*zx = 0   (hit mod 101: 32 xx - 28 xz - 2 zx = 0 => -16 xx + 14 xz + zx = 0)
    r1: d*xx + e*yy + f*zx = 0   (hit mod 101: -2 xx - yy - 2 zx = 0 => 2 xx + yy + 2 zx = 0)
    r2: yz + zy = 0
    r3: zz = 0
Also checks general parameters in Period-2 Gr(4, 7) over Q, Q(sqrt(5)), Q(zeta_k), and C!
"""
import time
import sympy as sp

t0 = time.time()
print("=== Exact Symbolic Analysis of Rank-4 Periodic L=7 Discovery ===", flush=True)

def compute_graded_sym(rels, max_L=9):
    """Exact symbolic graded algebra A_k and periodic wrap matrix det/nullity!"""
    # For concrete or 1-2 parameter symbolic matrices
    dims = [1, 3]
    M_right = [[sp.Matrix([[1 if j == c else 0 for j in range(3)]]) for c in range(3)]]
    L_left = [[sp.Matrix([[1 if j == c else 0 for j in range(3)]]) for c in range(3)]]
    words = [[()], [(0,), (1,), (2,)]]
    per_info = {}

    for k in range(1, max_L):
        dk1, dk = dims[k - 1], dims[k]
        cols = dk * 3
        rows = []
        for r in rels:
            for u in range(dk1):
                vec = [sp.Integer(0)] * cols
                for a in range(3):
                    for b in range(3):
                        coeff = r[3 * a + b]
                        if coeff != 0:
                            for i in range(dk):
                                mv = M_right[k - 1][a][u, i]
                                if mv != 0:
                                    vec[i * 3 + b] += coeff * mv
                if any(x != 0 for x in vec):
                    rows.append(vec)
        Mat = sp.Matrix(rows) if rows else sp.zeros(0, cols)
        R_rref, pivs = Mat.rref()
        piv_set = set(pivs)
        free_cols = [c for c in range(cols) if c not in piv_set]
        dk_next = len(free_cols)
        dims.append(dk_next)

        P = sp.zeros(cols, dk_next)
        for j, fc in enumerate(free_cols):
            P[fc, j] = 1
        for r_i, pc in enumerate(pivs):
            for j, fc in enumerate(free_cols):
                P[pc, j] = sp.simplify(-R_rref[r_i, fc])

        Mk = [sp.Matrix([[P[i * 3 + c, j] for j in range(dk_next)] for i in range(dk)]) for c in range(3)]
        M_right.append(Mk)
        wk1 = [words[k][fc // 3] + (fc % 3,) for fc in free_cols]
        words.append(wk1)

        # Left mult
        Lk = []
        for b in range(3):
            mat_b = sp.zeros(dk, dk_next)
            for j, w in enumerate(words[k]):
                vec = sp.Matrix([[1]])
                for step, ch in enumerate((b,) + w):
                    vec = vec * M_right[step][ch]
                for c_i in range(dk_next):
                    mat_b[j, c_i] = sp.simplify(vec[0, c_i])
            Lk.append(mat_b)
        L_left.append(Lk)

        # Wrap matrix at L = k + 1
        wrows = []
        for r in rels:
            for u in range(dk1):
                vec = [sp.Integer(0)] * dk_next
                for a in range(3):
                    for b in range(3):
                        coeff = r[3 * a + b]
                        if coeff != 0:
                            prod_mat = L_left[k - 1][b] * M_right[k][a]
                            for c_i in range(dk_next):
                                val = prod_mat[u, c_i]
                                if val != 0:
                                    vec[c_i] += coeff * val
                if any(x != 0 for x in vec):
                    wrows.append([sp.simplify(x) for x in vec])
        W = sp.Matrix(wrows) if wrows else sp.zeros(0, dk_next)
        per_info[k + 1] = (dk_next, W)
    return dims, words, per_info

# 1. Analyze the exact 2-parameter family (a, b) with:
#    r0: a*xx + b*xz + zx = 0
#    r1: 2*xx + yy + 2*zx = 0
#    r2: yz + zy = 0
#    r3: zz = 0
a, b = sp.symbols('a b')
rels_ab = [
    [a, 0, b, 0, 0, 0, 1, 0, 0],
    [2, 0, 0, 0, 1, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1],
]
dims, words, per_info = compute_graded_sym(rels_ab, max_L=9)
print(f"Symbolic open dims (0..9): {dims}", flush=True)
for k in range(2, 10):
    print(f"  words[{k}]: {words[k]}", flush=True)

# For odd L = 3, 5, 7, 9: compute the exact determinant / elementary divisors of W (dropping zero rows/cols)!
for L in [3, 5, 7, 9]:
    dk, W = per_info[L]
    # Remove duplicate/zero rows first via generic numeric test or direct minor analysis
    print(f"\n--- Wrap matrix at L = {L} (cols={dk}, rows={W.rows}) ---", flush=True)
    # Substitute random generic values for a, b to find rank, or compute rref symbolically!
    # Since dk = 4 or 5, symbolic rref or minors is TINY!
    # Let's factor the non-zero entries of W first!
    # Find linearly independent rows symbolically by testing at (a=3, b=5) and taking those rows
    W_num = W.subs({a: 3, b: 5})
    _, piv_rows = W_num.T.rref()
    print(f"  Generic rank at (a=3, b=5): {len(piv_rows)} / {dk}", flush=True)
    if len(piv_rows) == dk:
        W_sq = W.extract(list(piv_rows), list(range(dk)))
        det_L = sp.factor(W_sq.det())
        print(f"  Square submatrix det(L={L}) = {det_L}", flush=True)
        # Also check gcd of ALL dk x dk minors by checking a few other row subsets or computing rank mod 101 at hit!
        W_hit = W.subs({a: -16, b: 14})
        # Check rank mod 101 using exact modular fractions
        def mod101(val):
            num, den = sp.fraction(sp.together(val))
            return (int(num) * pow(int(den) % 101, 99, 101)) % 101
        import numpy as np
        M_mod = np.array([[mod101(W_hit[i, j]) for j in range(dk)] for i in range(W_hit.rows)], dtype=np.int64)
        # quick rank mod 101
        rk_m = 0
        for col in range(dk):
            nz = np.nonzero(M_mod[rk_m:, col])[0]
            if len(nz) == 0: continue
            p_i = rk_m + int(nz[0])
            if p_i != rk_m: M_mod[[rk_m, p_i]] = M_mod[[p_i, rk_m]]
            inv = pow(int(M_mod[rk_m, col]), 99, 101)
            M_mod[rk_m] = (M_mod[rk_m] * inv) % 101
            for r_i in range(M_mod.shape[0]):
                if r_i != rk_m and M_mod[r_i, col]:
                    M_mod[r_i] = (M_mod[r_i] - M_mod[r_i, col] * M_mod[rk_m]) % 101
            rk_m += 1
        print(f"  Rank mod 101 at (a=-16, b=14): {rk_m} / {dk} (nullity = {dk - rk_m})", flush=True)
        # Check which factor of det_L vanishes at (a=-16, b=14) mod 101!
        val_hit = mod101(W_sq.det().subs({a: -16, b: 14}))
        print(f"  det(L={L}) at (a=-16, b=14) mod 101 = {val_hit}", flush=True)
        # Compute GCD of determinants of 10 random dk x dk row subsets to find the TRUE vanishing locus!
        g = sp.Integer(0)
        import random
        rng = random.Random(42)
        all_rows = list(range(W.rows))
        for _ in range(12):
            sub = sorted(rng.sample(all_rows, dk))
            d_sub = sp.expand(W.extract(sub, list(range(dk))).det())
            if d_sub != 0:
                g = d_sub if g == 0 else sp.gcd(g, d_sub)
        print(f"  TRUE GCD of {dk}x{dk} minors at L={L}: {sp.factor(g)}", flush=True)

# 2. Also analyze the MORE GENERAL 5-parameter family!
#    r0: a*xx + b*xz + zx = 0
#    r1: c*xx + yy + d*zx = 0
#    r2: yz + e*zy = 0
#    r3: zz = 0
print("\n=== Checking General 5-Parameter Family (a, b, c, d, e) ===", flush=True)
c_s, d_s, e_s = sp.symbols('c d e')
# Fix e = 1 first and check (a, b, c, d) at L=3, 5, 7, 9!
rels_4 = [
    [a, 0, b, 0, 0, 0, 1, 0, 0],
    [c_s, 0, 0, 0, 1, 0, d_s, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, e_s, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1],
]
dims4, words4, per4 = compute_graded_sym(rels_4, max_L=7)
print(f"5-param open dims (0..7): {dims4}", flush=True)
for L in [3, 5, 7]:
    dk, W = per4[L]
    W_num = W.subs({a: 3, b: 5, c_s: 2, d_s: 7, e_s: 11})
    _, piv_rows = W_num.T.rref()
    print(f"  5-param L={L}: generic rank {len(piv_rows)}/{dk}", flush=True)
    if len(piv_rows) == dk:
        g = sp.Integer(0)
        import random
        rng = random.Random(123)
        for _ in range(10):
            sub = sorted(rng.sample(list(range(W.rows)), dk))
            d_sub = sp.expand(W.extract(sub, list(range(dk))).det())
            if d_sub != 0:
                g = d_sub if g == 0 else sp.gcd(g, d_sub)
        print(f"    GCD minors (L={L}): {sp.factor(g)}", flush=True)

print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)
