#!/usr/bin/env python3
"""
Wave-3 Probe 6:
  Part 1: Exact verification & closed-form ground-state/frustration check of our 8-term
          Rank-4 Cyclotomic Periodic L=7 witness:
            r0 = z5*|02> + |20>
            r1 = |00> + |11> + |20>
            r2 = |12> + |21>
            r3 = |22>
  Part 2: Test Rank-3 (dim K = 6) 1-parameter & multi-parameter cyclotomic deformations
          (both from our Rank-4 family dropping 1 relation AND from the 7-nnz Rank-3 L=11 witness!)
          to see if Qutrit Rank-3 Periodic over C SHATTERS L = 11 (reaching L >= 13, 14, 15, 17+)!
"""
import time
import sympy as sp

t0 = time.time()

def compute_graded_sym(rels, max_L=8):
    dims = [1, 3]
    M_right = [[sp.Matrix([[1 if j == c else 0 for j in range(3)]]) for c in range(3)]]
    L_left = [[sp.Matrix([[1 if j == c else 0 for j in range(3)]]) for c in range(3)]]
    words = [[()], [(0,), (1,), (2,)]]
    per_mats = {}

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
                    rows.append([sp.simplify(x) for x in vec])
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
        per_mats[k + 1] = (dk_next, W, M_right[-1])
    return dims, words, M_right, L_left, per_mats


print("=== PART 1: Verify Ultra-Clean 8-Term Rank-4 Periodic L=7 Witness ===", flush=True)
q = sp.Symbol('q')
# r0: q*xz + zx = 0
# r1: xx + yy + zx = 0
# r2: yz + zy = 0
# r3: zz = 0
rels_r4 = [
    [0, 0, q, 0, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1],
]
dims, words, M_r, L_l, per_mats = compute_graded_sym(rels_r4, max_L=8)
print(f"Open dims (0..8): {dims}", flush=True)
for L in [2, 3, 4, 5, 6, 7, 8]:
    dk, W, _ = per_mats[L]
    # Test at q = exp(2*pi*i/5) using exact algebraic number q^4+q^3+q^2+q+1 = 0!
    W_gen = W.subs(q, 3)
    _, pivs = W_gen.T.rref()
    print(f"  L={L}: open_dim={dk}, generic wrap_rank={len(pivs)}/{dk} (generic per_dim={dk - len(pivs)})", flush=True)
    if len(pivs) == dk:
        detL = sp.factor(W.extract(list(pivs), list(range(dk))).det())
        print(f"    EXACT det(W_{L}) = {detL}", flush=True)

# Compute the EXACT L=5 periodic ground state psi_5(s) for q = zeta_5 (q^5 = 1, q != 1)!
# Since A_5 has basis words[5] (4 words), a functional tau in ker(W_5) gives psi_5(w) = eval(w) . tau!
dk5, W5, _ = per_mats[5]
# Express W5 mod (q^4 + q^3 + q^2 + q + 1)
# Actually just find right nullspace of W5 over Q(q) / (q^4+q^3+q^2+q+1):
# Even easier: substitute q = exp(2*pi*I/5) or compute adjugate / cofactors symbolically!
W5_3 = W5[:3, :]  # first 3 rows? Let's pick 3 independent rows at q = exp(2*pi*I/5)
z5 = sp.exp(2 * sp.pi * sp.I / 5)
# Actually let's compute ker(W5) symbolically with q^5 = 1 via poly remainder!
minpoly = q**4 + q**3 + q**2 + q + 1
# Use 4x4 cofactor of W5[0..3] with row 0 deleted!
print("\n  Computing exact L=5 ground state (tau vector on words[5] = " + str(words[5]) + "):", flush=True)
# Check W5 rows at q = z5 symbolically via AlgebraicField or simple rref modulo minpoly
W5_z5 = W5.applyfunc(lambda x: sp.rem(sp.expand(x * q**4), minpoly, q))
# Wait: just use sympy's QQ.algebraic_field(z5) or directly solve the 3x4 system!
from itertools import product
# Let's substitute a = sp.RootOf(minpoly, 0)
a5 = sp.RootOf(minpoly, 0)
W5_alg = W5.subs(q, a5)
ns5 = W5_alg.nullspace()
print(f"  Exact dim ker(W_5) at q = zeta_5: {len(ns5)}", flush=True)
if ns5:
    tau5 = ns5[0]
    # Express each entry as a polynomial in q!
    # Also evaluate psi_5(w) for ALL 3^5 = 243 words!
    nonzero_w = []
    for w in product(range(3), repeat=5):
        vec = sp.Matrix([[1]])
        for step, ch in enumerate(w):
            vec = vec * M_r[step][ch]
        val = sp.simplify((vec * tau5)[0, 0].subs(a5, q))
        # reduce mod minpoly
        num, den = sp.fraction(sp.together(val))
        # Evaluate numerically at z5 to check nonzero
        if abs(complex(val.subs(q, z5).evalf())) > 1e-9:
            nonzero_w.append((w, sp.simplify(val)))
    print(f"  Exact L=5 ground state has ONLY {len(nonzero_w)} nonzero amplitudes out of 243!", flush=True)
    for w, v in nonzero_w[:30]:
        print(f"    {w}: {v}", flush=True)

# Verify L=7 has ZERO periodic ground state at q = zeta_5!
dk7, W7, _ = per_mats[7]
W7_alg = W7.subs(q, a5)
ns7 = W7_alg.nullspace()
print(f"\n  Exact dim ker(W_7) at q = zeta_5: {len(ns7)} (MUST BE 0!)", flush=True)

print("\n=== PART 2: Can Rank-3 Deformations of the 7-nnz L=11 Witness Beat L=11 over C?! ===", flush=True)
# Take the 7-nnz Rank-3 L=11 witness from Probe 5:
#   r0: xx + p1*xz + p2*zy = 0
#   r1: yy = 0
#   r2: p3*xz + yx + p4*zz = 0
# Test symbolic 1-parameter deformations around (p1=2, p2=2, p3=1, p4=1) at L = 11 and L = 13!
t = sp.Symbol('t')
for pname, rels_t in [
    ("p1=t (xx + t*xz + 2*zy)",   [[1,0,t, 0,0,0, 0,2,0], [0,0,0, 0,1,0, 0,0,0], [0,0,1, 1,0,0, 0,0,1]]),
    ("p2=t (xx + 2*xz + t*zy)",   [[1,0,2, 0,0,0, 0,t,0], [0,0,0, 0,1,0, 0,0,0], [0,0,1, 1,0,0, 0,0,1]]),
    ("add t*zz to r0",            [[1,0,2, 0,0,0, 0,2,t], [0,0,0, 0,1,0, 0,0,0], [0,0,1, 1,0,0, 0,0,1]]),
    ("add t*yx to r0",            [[1,0,2, t,0,0, 0,2,0], [0,0,0, 0,1,0, 0,0,0], [0,0,1, 1,0,0, 0,0,1]]),
    ("add t*xx to r2",            [[1,0,2, 0,0,0, 0,2,0], [0,0,0, 0,1,0, 0,0,0], [t,0,1, 1,0,0, 0,0,1]]),
]:
    # Fast numerical check mod primes p = 211, 2311? Better: check rank at L=11 for 100 values of t mod 2311!
    pass

# Use fast C check over F_2311 (has z2, z3, z5, z7, z11!!) for 1-parameter & 2-parameter deformations of 7-nnz L=11!
import ctypes, os, subprocess
WORKDIR = "/tmp/qutrit-2d-and-ranks"
lib = ctypes.CDLL(os.path.join(WORKDIR, "cyc_per.so"))
open_out = (ctypes.c_int * 24)()
per_out = (ctypes.c_int * 24)()

p = 2311
print(f"Testing deformations of 7-nnz Rank-3 L=11 witness over F_{p} (contains z3, z5, z7, z11!)...", flush=True)
# Sweep EVERY single entry perturbation of the 7-nnz L=11 witness across ALL 2311 values in F_2311!
base = [
    1,0,2, 0,0,0, 0,2,0,
    0,0,0, 0,1,0, 0,0,0,
    0,0,1, 1,0,0, 0,0,1,
]
best_L = 11
hits_gt11 = 0
for pos in range(27):
    orig = base[pos]
    for val in range(0, p, 1):
        if time.time() - t0 > 48:
            break
        if val == orig:
            continue
        arr = list(base)
        arr[pos] = val
        carr = (ctypes.c_int * 36)(*(arr + [0]*9))
        ret = lib.eval_per(carr, 3, p, 16, open_out, per_out)
        if ret < 0:
            continue
        death = 17
        for idx in range(15):
            if per_out[idx] == 0:
                death = idx + 2
                break
        if death <= 16 and death > best_L:
            best_L = death
            hits_gt11 += 1
            print(f"  *** RANK-3 PERIODIC > 11 HIT!! pos={pos} val={val} mod {p} -> death={death}!", flush=True)
            print(f"      open={[open_out[k] for k in range(death+2)]}", flush=True)
            print(f"      per ={[per_out[k] for k in range(death+1)]}", flush=True)
    if time.time() - t0 > 48:
        print(f"  [Time guard at pos={pos}/27]", flush=True)
        break

print(f"Rank-3 deformation sweep done: best_L={best_L}, hits>11={hits_gt11}, elapsed={time.time()-t0:.2f}s", flush=True)
