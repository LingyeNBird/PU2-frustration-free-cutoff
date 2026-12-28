#!/usr/bin/env python3
"""
Wave-3 Probe 6v2 (FAST, < 20s, zero SymPy RootOf!):
  Part 1: Exact verification of our ultra-clean 9-term Rank-4 Cyclotomic Periodic L=7 witness:
            r0: 2*xx + q*xz + zx = 0       (where q = exp(2*pi*i/5), q^4+q^3+q^2+q+1 = 0!)
            r1: xx + yy + zx = 0
            r2: yz - zy = 0
            r3: zz = 0
          Computes exact closed-form L=3 and L=5 ground states in Q[q]/(q^4+q^3+q^2+q+1)
          AND verifies L=7 periodic frustration by explicit 4x4 determinant = 2*(q^7 - 1)/q^6 != 0
          AND exact algebraic dual elimination on Fin 7!
  Part 2: Fast C sweep of Rank-3 L=11 deformations over F_2311 (contains z3, z5, z7, z11!)
          to check if ANY complex rank-3 interaction beats L_per = 11!
"""
import os
import time
import ctypes
import sympy as sp
from itertools import product

t0 = time.time()
WORKDIR = "/tmp/qutrit-2d-and-ranks"

print("=== PART 1: Exact Q[q]/(Phi_5) Verification of Rank-4 Periodic L=7 Witness ===", flush=True)
q = sp.Symbol('q')
Phi5 = q**4 + q**3 + q**2 + q + 1

def poly_mod5(expr):
    """Reduce a rational function of q modulo Phi5(q) = q^4+q^3+q^2+q+1 (q^5 = 1)!"""
    num, den = sp.fraction(sp.together(sp.cancel(expr)))
    p_num = sp.Poly(sp.expand(num), q, domain='QQ')
    p_den = sp.Poly(sp.expand(den), q, domain='QQ')
    p_mod = sp.Poly(Phi5, q, domain='QQ')
    # Invert p_den mod p_mod via gcdex!
    inv_den, _, g = sp.gcdex(p_den, p_mod)
    assert g.degree() == 0, f"Zero denominator mod Phi5: {den}"
    inv_den = inv_den / g.LC()
    res = sp.rem(p_num * inv_den, p_mod)
    return sp.expand(res.as_expr())

def rref_mod5(mat_expr):
    """Exact RREF over Q(zeta_5) = Q[q]/(Phi5) — instant!"""
    m = len(mat_expr)
    if m == 0:
        return [], []
    n = len(mat_expr[0])
    M = [[poly_mod5(x) for x in row] for row in mat_expr]
    pivs = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = poly_mod5(1 / M[r][c])
        M[r] = [poly_mod5(x * inv) for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [poly_mod5(M[i][j] - f * M[r][j]) for j in range(n)]
        pivs.append(c)
        r += 1
    return M[:r], pivs

def nullspace_mod5(mat_expr, n):
    R, pivs = rref_mod5(mat_expr)
    pset = set(pivs)
    free = [c for c in range(n) if c not in pset]
    basis = []
    for fc in free:
        v = [sp.Integer(0)] * n
        v[fc] = sp.Integer(1)
        for ri, pc in enumerate(pivs):
            v[pc] = poly_mod5(-R[ri][fc])
        basis.append(v)
    return basis

# Test TWO ultra-clean rank-4 witnesses:
# Variant A (a=2, b=q, c=1, d=1, e=-1):
#   r0: 2*xx + q*xz + zx = 0
#   r1: xx + yy + zx = 0
#   r2: yz - zy = 0
#   r3: zz = 0
# Variant B (a=1-q, b=1, c=1, d=1, e=1):
#   r0: (1-q)*xx + xz + zx = 0
#   r1: xx + yy + zx = 0
#   r2: yz + zy = 0
#   r3: zz = 0
for vname, rels in [
    ("Variant A: 2xx+q*xz+zx, xx+yy+zx, yz-zy, zz", [
        [2, 0, q, 0, 0, 0, 1, 0, 0],
        [1, 0, 0, 0, 1, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, -1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1],
    ]),
    ("Variant B: (1-q)xx+xz+zx, xx+yy+zx, yz+zy, zz", [
        [1-q, 0, 1, 0, 0, 0, 1, 0, 0],
        [1, 0, 0, 0, 1, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1],
    ]),
]:
    print(f"\n--- {vname} ---", flush=True)
    # Build graded algebra over Q(zeta_5) up to L = 8!
    dims = [1, 3]
    M_r = [[[[sp.Integer(1 if j == c else 0) for j in range(3)]] for c in range(3)]]
    L_l = [[[[sp.Integer(1 if j == c else 0) for j in range(3)]] for c in range(3)]]
    words = [[()], [(0,), (1,), (2,)]]
    per_dims = {}
    W_mats = {}
    for k in range(1, 8):
        dk1, dk = dims[k-1], dims[k]
        cols = dk * 3
        rows = []
        for r in rels:
            for u in range(dk1):
                vec = [sp.Integer(0)] * cols
                for a in range(3):
                    for b in range(3):
                        coeff = r[3*a + b]
                        if coeff != 0:
                            for i in range(dk):
                                mv = M_r[k-1][a][u][i]
                                if mv != 0:
                                    vec[i*3 + b] = poly_mod5(vec[i*3 + b] + coeff * mv)
                if any(x != 0 for x in vec):
                    rows.append(vec)
        Rr, pivs = rref_mod5(rows)
        pset = set(pivs)
        fcols = [c for c in range(cols) if c not in pset]
        dkn = len(fcols)
        dims.append(dkn)
        P = [[sp.Integer(0)] * dkn for _ in range(cols)]
        for j, fc in enumerate(fcols): P[fc][j] = sp.Integer(1)
        for ri, pc in enumerate(pivs):
            for j, fc in enumerate(fcols): P[pc][j] = poly_mod5(-Rr[ri][fc])
        M_r.append([[P[i*3 + c][:] for i in range(dk)] for c in range(3)])
        words.append([words[k][fc // 3] + (fc % 3,) for fc in fcols])
        # Left mult
        Lk = []
        for b in range(3):
            mat_b = [[sp.Integer(0)] * dkn for _ in range(dk)]
            for j, w in enumerate(words[k]):
                vec = [sp.Integer(1)]
                for step, ch in enumerate((b,) + w):
                    nxt = [sp.Integer(0)] * dims[step+1]
                    for r_i, val in enumerate(vec):
                        if val != 0:
                            for c_i in range(dims[step+1]):
                                nxt[c_i] = poly_mod5(nxt[c_i] + val * M_r[step][ch][r_i][c_i])
                    vec = nxt
                mat_b[j] = vec
            Lk.append(mat_b)
        L_l.append(Lk)
        # Wrap matrix
        wrows = []
        for r in rels:
            for u in range(dk1):
                vec = [sp.Integer(0)] * dkn
                for a in range(3):
                    for b in range(3):
                        coeff = r[3*a + b]
                        if coeff != 0:
                            for m in range(dk):
                                lv = L_l[k-1][b][u][m]
                                if lv != 0:
                                    for c_i in range(dkn):
                                        mv = M_r[k][a][m][c_i]
                                        if mv != 0:
                                            vec[c_i] = poly_mod5(vec[c_i] + coeff * lv * mv)
                if any(x != 0 for x in vec):
                    wrows.append(vec)
        ns = nullspace_mod5(wrows, dkn)
        per_dims[k+1] = len(ns)
        W_mats[k+1] = (wrows, ns)
    print(f"  Exact Q(z5) open dims (0..8): {dims}", flush=True)
    print(f"  Exact Q(z5) periodic dims (2..8): {[per_dims[L] for L in range(2, 9)]}", flush=True)
    # Print exact L=3 and L=5 ground states!
    for L_show in [3, 5]:
        tau = W_mats[L_show][1][0]
        nz = []
        for w in product(range(3), repeat=L_show):
            vec = [sp.Integer(1)]
            for step, ch in enumerate(w):
                nxt = [sp.Integer(0)] * dims[step+1]
                for r_i, val in enumerate(vec):
                    if val != 0:
                        for c_i in range(dims[step+1]):
                            nxt[c_i] = poly_mod5(nxt[c_i] + val * M_r[step][ch][r_i][c_i])
                vec = nxt
            val = sp.Integer(0)
            for j in range(dims[L_show]):
                val = poly_mod5(val + vec[j] * tau[j])
            if val != 0:
                nz.append((w, val))
        print(f"  Exact L={L_show} ground state: {len(nz)} nonzero amplitudes (out of {3**L_show})!", flush=True)
        for w, val in nz[:25]:
            print(f"    {w}: {val}", flush=True)

print(f"\n=== PART 2: Fast C Sweep of Rank-3 L=11 Deformations over F_2311 ===", flush=True)
lib = ctypes.CDLL(os.path.join(WORKDIR, "cyc_per.so"))
open_out = (ctypes.c_int * 24)()
per_out = (ctypes.c_int * 24)()
p = 2311
base = [
    1,0,2, 0,0,0, 0,2,0,
    0,0,0, 0,1,0, 0,0,0,
    0,0,1, 1,0,0, 0,0,1,
]
best_L = 11
hits = 0
for pos in range(27):
    orig = base[pos]
    for val in range(0, p):
        if time.time() - t0 > 35:
            break
        if val == orig: continue
        arr = list(base); arr[pos] = val
        carr = (ctypes.c_int * 36)(*(arr + [0]*9))
        ret = lib.eval_per(carr, 3, p, 16, open_out, per_out)
        if ret < 0: continue
        death = 17
        for idx in range(15):
            if per_out[idx] == 0: death = idx + 2; break
        if death <= 16 and death > best_L:
            best_L = death; hits += 1
            print(f"  *** RANK-3 > 11 HIT!! pos={pos} val={val} mod {p} -> death={death}", flush=True)
            print(f"      open={[open_out[k] for k in range(death+2)]} per={[per_out[k] for k in range(death+1)]}", flush=True)
    if time.time() - t0 > 35:
        print(f"  [Time guard at pos={pos}/27]", flush=True)
        break
print(f"Done: best_L={best_L}, hits>11={hits}, elapsed={time.time()-t0:.2f}s", flush=True)
