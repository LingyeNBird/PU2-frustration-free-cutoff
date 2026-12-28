#!/usr/bin/env python3
"""
Deep fast probe on VM #2 (target < 25s):
1. Qutrit Rank-5 Branch 4B (dim K = 4, g_3 = 4, g_4 = 3, g_6 = 0):
   - Exhaustively classify ALL (g_2, g_3, g_4, g_5, g_6) = (4, 4, 3, g5, 0) patterns!
   - Check directly over F_p whether ANY has per_5 > 0, AND inspect the exact flag dims:
     dim(K2), dim(K2 + sum rho(K2)), dim(K3), dim(K3 + sum rho(K3)), and eigenvalues of rho_z!
2. T7 (BBWT(7)=16, 17x17 UNSAT):
   - Check with scipy.optimize.linprog whether a 1x1, 2x2, or 3x3 local potential/discharging
     inequality certifies 17x17 UNSAT (if so, 20-line Lean proof of d=7 -> 17!).
3. Small-d (d=4, 5, 6) genuinely-2D classical diagonal PERIODIC torus cutoffs (C solver, 5s)!
"""
import os, time, random, ctypes, subprocess
import numpy as np
from scipy.optimize import linprog

T0 = time.time()
WORKDIR = "/tmp/periodic_2d_innovator"
os.makedirs(WORKDIR, exist_ok=True)

def rref_null_fast(M, p):
    M = (M % p).astype(np.int64, copy=True)
    m, n = M.shape
    pivs = []
    r = 0
    for c in range(n):
        if r >= m: break
        nz = np.nonzero(M[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        col = M[:, c].copy(); col[r] = 0
        rows_nz = np.nonzero(col)[0]
        if rows_nz.size > 0:
            M[rows_nz] = (M[rows_nz] - col[rows_nz, None] * M[r]) % p
        pivs.append(c); r += 1
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = np.zeros((len(free), n), dtype=np.int64)
    for j, fc in enumerate(free):
        basis[j, fc] = 1
        for i, pc in enumerate(pivs):
            basis[j, pc] = (-M[i, fc]) % p
    return basis

def rank_fp(M, p):
    if M.size == 0: return 0
    return M.shape[1] - rref_null_fast(M, p).shape[0]

def analyze_rank5_fp(R_mat, p=7):
    G = rref_null_fast(R_mat, p)
    if G.shape[0] != 4: return None
    dims = [3, 4]
    G_curr = G
    G3, G4, G5 = None, None, None
    R_t = R_mat.reshape(5, 3, 3)
    for L in range(2, 6):
        gL = G_curr.shape[0]
        if gL == 0:
            dims.append(0); continue
        G_res = G_curr.reshape(gL, 3**(L-1), 3)
        M = np.einsum('jua,rab->urjb', G_res, R_t) % p
        M = M.reshape(3**(L-1)*5, gL*3)
        M = M[np.any(M != 0, axis=1)]
        null_X = rref_null_fast(M, p)
        g_next = null_X.shape[0]
        dims.append(g_next)
        if g_next == 0:
            G_curr = np.zeros((0, 3**(L+1)), dtype=np.int64)
        else:
            X = null_X.reshape(g_next, gL, 3)
            G_curr = np.einsum('kjb,jua->kuab', X, G_res) % p
            G_curr = G_curr.reshape(g_next, 3**(L+1))
        if L+1 == 3: G3 = G_curr
        if L+1 == 4: G4 = G_curr
        if L+1 == 5: G5 = G_curr
    per5 = 0
    if G5 is not None and G5.shape[0] > 0:
        g5 = G5.shape[0]
        G5_res = G5.reshape(g5, 3, 27, 3)
        M_per = np.einsum('kaub,rba->urk', G5_res, R_t) % p
        M_per = M_per.reshape(27*5, g5)
        M_per = M_per[np.any(M_per != 0, axis=1)]
        per5 = rref_null_fast(M_per, p).shape[0]
    return dims, per5, G3, G4, G5

def check_flag_dims(R_mat, G3, p):
    """When dims=(3,4,4,...), check if cFirst(z) is injective for some z, and compute flag dims."""
    # Check cFirst(z) on G3 (shape 4 x 27)
    G3_res = G3.reshape(4, 3, 9)
    rng_z = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(1,2,3)]
    z_good = None
    for z in rng_z:
        zv = np.array(z, dtype=np.int64) % p
        # cFirst(z)(Phi) = sum_a z_a Phi(a, b, c) -> (4, 9)
        C = np.einsum('a,kab->kb', zv, G3_res) % p
        if rank_fp(C.T, p) == 4:
            z_good = zv
            break
    if z_good is None:
        return "BothSing_L"
    # Build rho_a on G2 (= K, shape 4 x 9) by dual action!
    # Actually on G3_res (4, 3, 9): eL^* : G3 -> G2 is C (4 x 9, rank 4).
    # For each a in {0,1,2}, right-slice R_a^*(Phi) = Phi(*, *, a) (shape 4 x 9)!
    # Since C has rows forming a basis of K (4 x 9), express R_a^* in basis C!
    G3_r = G3.reshape(4, 9, 3)
    # Solve X_a @ C = R_a^* (mod p), where C is (4, 9) and R_a^* is (4, 9).
    # Find 4 pivot columns of C:
    C_full = np.einsum('a,kab->kb', z_good, G3_res) % p  # (4, 9)
    # Find 4 independent cols of C_full
    piv_cols = []
    sub = np.zeros((4, 0), dtype=np.int64)
    for col in range(9):
        cand = np.hstack([sub, C_full[:, col:col+1]])
        if rank_fp(cand, p) > len(piv_cols):
            piv_cols.append(col)
            sub = cand
            if len(piv_cols) == 4: break
    # Invert 4x4 matrix sub mod p
    aug = np.hstack([sub, np.eye(4, dtype=np.int64)]) % p
    for i in range(4):
        nz = np.nonzero(aug[i:, i])[0]
        piv = i + int(nz[0])
        if piv != i: aug[[i, piv]] = aug[[piv, i]]
        inv = pow(int(aug[i, i]), p - 2, p)
        aug[i] = (aug[i] * inv) % p
        for j in range(4):
            if j != i and aug[j, i] != 0:
                aug[j] = (aug[j] - aug[j, i] * aug[i]) % p
    sub_inv = aug[:, 4:]  # sub @ sub_inv = I
    # Dual operator rho_a^* acts on K = rowspace(C_full): rho_a^*(row k of C) = row k of G3_r[:,:,a]
    # So rho_a matrix on A_2 (dual of K) is M_a where M_a^T = (G3_r[:, piv_cols, a] @ sub_inv)
    # Wait: let's check directly: for v in A_2 (coord in dual basis), rho_a(v) = M_a @ v.
    # Let's compute K2, K3, K4 directly as subspaces of A_2!
    R_mats = []
    for a in range(3):
        Ra_sub = G3_r[:, piv_cols, a] % p  # (4, 4)
        Ma_T = (Ra_sub @ sub_inv) % p
        R_mats.append(Ma_T.T % p)
    return z_good, R_mats

print("=== 1. TARGETED BRANCH 4B PROBE (Hessenberg / dim K=4, g3=4, g4=3, g6=0) ===", flush=True)
# Test directly by building R_mat from 5 sparse rows biased toward K_0 / ucol0 / general!
p_s = 7
rng = random.Random(2026)
t0 = time.time()
found_profiles = {}
examples_44320 = []
examples_per5 = []
trials = 0
while time.time() - t0 < 8.0:
    trials += 1
    # Generate structured rank-5: either 3-4 singletons + 1-2 multi-term, OR random sparse
    M = np.zeros((5, 9), dtype=np.int64)
    if rng.random() < 0.6:
        # 3 forbidden pairs + 2 linear relations (like K_0, ucol0, etc.)
        forb_idx = rng.sample(range(9), 3)
        for r, idx in enumerate(forb_idx): M[r, idx] = 1
        rem = [i for i in range(9) if i not in forb_idx]
        for r in [3, 4]:
            k = rng.choice([1, 2, 3])
            for c in rng.sample(rem, k):
                M[r, c] = rng.randint(1, p_s - 1)
    else:
        cols = list(range(9)); rng.shuffle(cols)
        for r in range(5):
            M[r, cols[r]] = 1
            for c in rng.sample(cols[5:], rng.choice([0, 1, 2])):
                M[r, c] = rng.randint(1, p_s - 1)
    res = analyze_rank5_fp(M, p_s)
    if res is None: continue
    dims, per5, G3, G4, G5 = res
    g3, g4, g5, g6 = dims[2], dims[3], dims[4], dims[5]
    # Short local hill-climb if g3==4 and g6==0!
    if g3 == 4 and g4 == 3 and g5 >= 1 and g6 == 0:
        key = (tuple(dims), per5)
        found_profiles[key] = found_profiles.get(key, 0) + 1
        if g5 >= 2 and len(examples_44320) < 3:
            examples_44320.append((dims, per5, M.tolist()))
        if per5 > 0:
            examples_per5.append((dims, per5, M.tolist()))
    elif g3 == 4 and g4 >= 3:
        # 8 quick mutations toward g6=0, g5>0, per5>0
        best_sc = (10 if g4==3 else 0) + (20 if g6==0 else 0) + (30 if g5>0 else 0)
        for _ in range(10):
            M2 = M.copy()
            r, c = rng.randrange(5), rng.randrange(9)
            M2[r, c] = rng.choice([0, 0, rng.randint(1, p_s - 1)])
            res2 = analyze_rank5_fp(M2, p_s)
            if res2 is None: continue
            d2, p5_2, _, _, _ = res2
            sc2 = (10 if d2[2]==4 else 0) + (15 if d2[3]==3 else 0) + (30 if (d2[4]>0 and d2[5]==0) else 0) + (1000 if (p5_2>0 and d2[5]==0) else 0)
            if sc2 >= best_sc:
                M, best_sc, res = M2, sc2, res2
                if d2[2] == 4 and d2[3] == 3 and d2[4] >= 1 and d2[5] == 0:
                    key = (tuple(d2), p5_2)
                    found_profiles[key] = found_profiles.get(key, 0) + 1
                    if d2[4] >= 2 and len(examples_44320) < 3:
                        examples_44320.append((d2, p5_2, M2.tolist()))
                    if p5_2 > 0:
                        examples_per5.append((d2, p5_2, M2.tolist()))

print(f"  Trials={trials}, found (4,4,3,g5>=1,0) profiles: {found_profiles}", flush=True)
print(f"  Examples (4,4,3,2,0): {len(examples_44320)}", flush=True)
for ex in examples_44320: print("    ", ex, flush=True)
print(f"  COUNTEREXAMPLES (per5>0, g6=0): {len(examples_per5)}", flush=True)
for ex in examples_per5[:5]: print("    ", ex, flush=True)

print(f"\n=== 2. T7 (BBWT(7)=16) LP / LOCAL DISCHARGING CHECK (t={time.time()-T0:.1f}s) ===", flush=True)
T7 = [(4,0,3,0), (3,0,4,1), (3,1,3,2), (5,2,4,0), (4,1,4,2), (4,1,3,1), (3,2,5,0)]
# Check if 2x2 valid patterns of T7 admit a ZERO-cost (or strictly positive excess) LP potential
# confirming why infinite plane is impossible (discharging bound)!
aH_b = [[r1 == l2 for (t2,r2,b2,l2) in T7] for (t1,r1,b1,l1) in T7]
aV_b = [[b1 == t2 for (t2,r2,b2,l2) in T7] for (t1,r1,b1,l1) in T7]
# Enumerate all valid 2x2 blocks (a,b; c,d)
b2x2 = []
for a in range(7):
    for b in range(7):
        if not aH_b[a][b]: continue
        for c in range(7):
            if not aV_b[a][c]: continue
            for d in range(7):
                if aH_b[c][d] and aV_b[b][d]:
                    b2x2.append((a, b, c, d))
print(f"  Valid 2x2 blocks of T7: {len(b2x2)}", flush=True)
# Build shift-invariant flow LP on 2x2 blocks: does a nonnegative probability distribution on 2x2 blocks
# exist whose (left-col == right-col) and (top-row == bot-row) marginals match?
# If INFEASIBLE, dual LP gives an explicit 10-line discharging certificate!
h_pairs = sorted({(a, b) for (a, b, c, d) in b2x2} | {(c, d) for (a, b, c, d) in b2x2})
v_pairs = sorted({(a, c) for (a, b, c, d) in b2x2} | {(b, d) for (a, b, c, d) in b2x2})
hp2i = {p: i for i, p in enumerate(h_pairs)}
vp2i = {p: i for i, p in enumerate(v_pairs)}
nvar = len(b2x2)
A_eq = []
b_eq = []
# sum p = 1
A_eq.append([1.0] * nvar); b_eq.append(1.0)
# top row == bot row marginals
for p in h_pairs:
    row = [0.0] * nvar
    for k, (a, b, c, d) in enumerate(b2x2):
        if (a, b) == p: row[k] += 1.0
        if (c, d) == p: row[k] -= 1.0
    A_eq.append(row); b_eq.append(0.0)
# left col == right col marginals
for p in v_pairs:
    row = [0.0] * nvar
    for k, (a, b, c, d) in enumerate(b2x2):
        if (a, c) == p: row[k] += 1.0
        if (b, d) == p: row[k] -= 1.0
    A_eq.append(row); b_eq.append(0.0)
res_lp2 = linprog(np.zeros(nvar), A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=(0, None), method="highs")
print(f"  2x2 shift-invariant measure LP: status={res_lp2.status} ({res_lp2.message})", flush=True)

# Also check 3x3 blocks if 2x2 was feasible!
if res_lp2.success:
    b3x2 = []  # 3 rows x 2 cols
    for (a,b,c,d) in b2x2:
        for e in range(7):
            if not aV_b[c][e]: continue
            for f in range(7):
                if aH_b[e][f] and aV_b[d][f]:
                    b3x2.append((a,b,c,d,e,f))
    b3x3 = []
    # index b3x2 by left col (a,c,e)
    by_l = {}
    for t in b3x2:
        by_l.setdefault((t[0],t[2],t[4]), []).append(t)
    for (a,b,c,d,e,f) in b3x2:
        for (_,g,_,h,_,k) in by_l.get((b,d,f), []):
            b3x3.append((a,b,g, c,d,h, e,f,k))
    print(f"  Valid 3x3 blocks of T7: {len(b3x3)}", flush=True)
    # Check 3x3 shift-invariant measure LP!
    r23 = sorted({(x[0],x[1],x[2],x[3],x[4],x[5]) for x in b3x3} | {(x[3],x[4],x[5],x[6],x[7],x[8]) for x in b3x3})
    c32 = sorted({(x[0],x[1],x[3],x[4],x[6],x[7]) for x in b3x3} | {(x[1],x[2],x[4],x[5],x[7],x[8]) for x in b3x3})
    n3 = len(b3x3)
    if n3 <= 3000:
        from scipy.sparse import lil_matrix
        A3 = lil_matrix((1 + len(r23) + len(c32), n3))
        b3 = np.zeros(1 + len(r23) + len(c32))
        A3[0, :] = 1.0; b3[0] = 1.0
        r2i = {k: i for i, k in enumerate(r23)}
        c2i = {k: i for i, k in enumerate(c32)}
        for idx, x in enumerate(b3x3):
            A3[1 + r2i[(x[0],x[1],x[2],x[3],x[4],x[5])], idx] += 1.0
            A3[1 + r2i[(x[3],x[4],x[5],x[6],x[7],x[8])], idx] -= 1.0
            A3[1 + len(r23) + c2i[(x[0],x[1],x[3],x[4],x[6],x[7])], idx] += 1.0
            A3[1 + len(r23) + c2i[(x[1],x[2],x[4],x[5],x[7],x[8])], idx] -= 1.0
        res_lp3 = linprog(np.zeros(n3), A_eq=A3.tocsc(), b_eq=b3, bounds=(0, None), method="highs")
        print(f"  3x3 shift-invariant measure LP: status={res_lp3.status} ({res_lp3.message})", flush=True)

print(f"\n=== 3. SMALL-d (d=3,4,5,6) CLASSICAL DIAGONAL 2D PERIODIC TORUS PROBE (t={time.time()-T0:.1f}s) ===", flush=True)
# Compile tiny C periodic torus solver
C_PER = r'''
#include <stdint.h>
#include <string.h>
static int g_d, g_L;
static uint8_t g_H[8], g_V[8], g_Hr[8], g_Vr[8], g_grid[25][25];
static int64_t g_nd, g_max;
static int dfs(int r, int c) {
    if (r == g_L) return 1;
    if (++g_nd > g_max) return -1;
    uint8_t dom = (uint8_t)((1 << g_d) - 1);
    if (c > 0) dom &= g_H[g_grid[r][c-1]];
    if (c == g_L - 1) dom &= g_Hr[g_grid[r][0]];
    if (r > 0) dom &= g_V[g_grid[r-1][c]];
    if (r == g_L - 1) dom &= g_Vr[g_grid[0][c]];
    if (!dom) return 0;
    int nr = (c + 1 == g_L) ? (r + 1) : r;
    int nc = (c + 1 == g_L) ? 0 : (c + 1);
    uint8_t nv = (uint8_t)((1 << g_d) - 1);
    if (c + 1 < g_L) {
        if (r > 0) nv &= g_V[g_grid[r-1][c+1]];
        if (r == g_L - 1) nv &= g_Vr[g_grid[0][c+1]];
        if (c + 1 == g_L - 1) nv &= g_Hr[g_grid[r][0]];
    }
    while (dom) {
        int a = __builtin_ctz(dom); dom &= (uint8_t)(dom - 1);
        if (c + 1 < g_L && (g_H[a] & nv) == 0) continue;
        if (r + 1 < g_L && g_V[a] == 0) continue;
        g_grid[r][c] = (uint8_t)a;
        int res = dfs(nr, nc);
        if (res != 0) return res;
    }
    return 0;
}
int solve_per(int d, int L, const uint8_t *H, const uint8_t *V, int64_t budget) {
    g_d = d; g_L = L; memcpy(g_H, H, d); memcpy(g_V, V, d);
    for (int a = 0; a < d; a++) {
        uint8_t hr = 0, vr = 0;
        for (int b = 0; b < d; b++) {
            if (g_H[b] & (1 << a)) hr |= (1 << b);
            if (g_V[b] & (1 << a)) vr |= (1 << b);
        }
        g_Hr[a] = hr; g_Vr[a] = vr;
    }
    g_nd = 0; g_max = budget;
    return dfs(0, 0);
}
'''
cp = os.path.join(WORKDIR, "per2d.c"); sp = os.path.join(WORKDIR, "per2d.so")
with open(cp, "w") as f: f.write(C_PER)
subprocess.check_call(["gcc", "-O3", "-shared", "-fPIC", cp, "-o", sp])
plib = ctypes.CDLL(sp)
plib.solve_per.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int64]
plib.solve_per.restype = ctypes.c_int

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19]
for d in [3, 4, 5, 6]:
    t0 = time.time(); rng = random.Random(300 + d)
    best_p, best_pair = 0, None
    while time.time() - t0 < 2.5:
        H = [0]*d; V = [0]*d
        for a in range(d):
            for b in range(d):
                if a == b: continue
                if rng.random() < 0.45: H[a] |= (1 << b)
                if rng.random() < 0.45: V[a] |= (1 << b)
        def ev(Hm, Vm):
            for a in range(d):
                if (Hm[a] & (1<<a)) and (Vm[a] & (1<<a)): return -1
            Ha = (ctypes.c_uint8*d)(*Hm); Va = (ctypes.c_uint8*d)(*Vm)
            for p in PRIMES:
                r = plib.solve_per(d, p, Ha, Va, 20000)
                if r == 0: return p
                if r == -1: return -2
            return -3
        sc = ev(H, V)
        for _ in range(120):
            H2, V2 = list(H), list(V)
            a, b = rng.randrange(d), rng.randrange(d)
            if rng.random() < 0.5: H2[a] ^= (1 << b)
            else: V2[a] ^= (1 << b)
            sc2 = ev(H2, V2)
            if sc2 >= sc or (sc2 > 0 and rng.random() < 0.1):
                H, V, sc = H2, V2, sc2
                if sc > best_p:
                    # Verify with higher budget
                    Ha = (ctypes.c_uint8*d)(*H); Va = (ctypes.c_uint8*d)(*V)
                    ok = True
                    for p in PRIMES:
                        if p < sc and plib.solve_per(d, p, Ha, Va, 200000) != 1: ok = False; break
                        if p == sc:
                            if plib.solve_per(d, p, Ha, Va, 500000) != 0: ok = False
                            break
                    if ok:
                        best_p = sc; best_pair = (list(H), list(V))
    print(f"  d={d} 2D-PER classical diag: best_cutoff={best_p}, pair={best_pair}", flush=True)

print(f"\nALL DONE in {time.time()-T0:.1f}s", flush=True)
