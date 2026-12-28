#!/usr/bin/env python3
import os, sys, time, random, ctypes, subprocess
import numpy as np

WORKDIR = "/tmp/periodic_2d_innovator"
os.makedirs(WORKDIR, exist_ok=True)
T_START = time.time()

print("=== 1. FAST SEAMLIFT(h_open) MOD-P CHECK (d0=2 -> d=8, L=2..5) ===", flush=True)
def build_seamlift_int(d0, R_open_int):
    d = 3 * d0 + 2
    C0 = lambda x: x
    C1 = lambda x: d0 + x
    C2 = lambda x: 2 * d0 + x
    S, Sp = 3 * d0, 3 * d0 + 1
    allowed_tags = {
        ('S','0'), ('Sp','1'), ('Sp','2'),
        ('0','0'), ('0','S'), ('0','Sp'),
        ('1','1'), ('1','2'),
        ('2','0'), ('2','Sp'),
    }
    def tag(s):
        if s < d0: return '0'
        if s < 2*d0: return '1'
        if s < 3*d0: return '2'
        return 'S' if s == S else 'Sp'
    forb = set()
    for a in range(d):
        for b in range(d):
            if (tag(a), tag(b)) not in allowed_tags:
                forb.add((a, b))
    rels = []
    for x in range(d0):
        rels.append([(S*d + C0(x), 1), (Sp*d + C2(x), -1)])
    for x in range(d0):
        for y in range(d0):
            rels.append([(C2(x)*d + C0(y), 1), (C1(x)*d + C2(y), -1)])
    for r in R_open_int:
        for fA, fB in [(C0,C0),(C1,C1),(C1,C2),(C2,C0)]:
            nz = [(fA(x)*d + fB(y), int(r[x*d0 + y])) for x in range(d0) for y in range(d0) if r[x*d0+y] != 0]
            if len(nz) == 1:
                idx, _ = nz[0]
                forb.add((idx // d, idx % d))
            elif len(nz) > 1:
                rels.append(nz)
    return d, forb, rels

def mod_p_per_nullity(d, forb, rels, L, p=1000003):
    adj = [[b for b in range(d) if (a, b) not in forb] for a in range(d)]
    words = []
    def dfs(path):
        if len(path) == L:
            if (path[-1], path[0]) not in forb:
                words.append(tuple(path))
            return
        for nxt in adj[path[-1]]:
            path.append(nxt); dfs(path); path.pop()
    for a in range(d): dfs([a])
    nw = len(words)
    if nw == 0: return 0, 0
    w2i = {w: i for i, w in enumerate(words)}
    eqs = {}
    def add_eq(vec):
        while vec:
            c = min(vec)
            v = vec[c] % p
            if v == 0:
                del vec[c]; continue
            if c in eqs:
                piv = eqs[c]
                for k, pv in piv.items():
                    nv = (vec.get(k, 0) - v * pv) % p
                    if nv == 0: vec.pop(k, None)
                    else: vec[k] = nv
            else:
                inv = pow(int(v), p - 2, p)
                eqs[c] = {k: (int(val) * inv) % p for k, val in vec.items()}
                return
    for bond in range(L):
        u, v = bond, (bond + 1) % L
        other = [k for k in range(L) if k != u and k != v]
        bgs = {tuple(w[k] for k in other) for w in words}
        for bg in bgs:
            base = [0] * L
            for pos, val in zip(other, bg): base[pos] = val
            for rel in rels:
                vec = {}
                for idx, coeff in rel:
                    a, b = divmod(idx, d)
                    base[u] = a; base[v] = b
                    wi = w2i.get(tuple(base))
                    if wi is not None:
                        vec[wi] = (vec.get(wi, 0) + coeff) % p
                vec = {k: val for k, val in vec.items() if val != 0}
                if vec: add_eq(vec)
    return nw, nw - len(eqs)

R_q = [[1,0,0,0], [0,0,1,-1]]
d8, forb8, rels8 = build_seamlift_int(2, R_q)
for L in [2, 3, 4, 5]:
    nw, nul = mod_p_per_nullity(d8, forb8, rels8, L)
    print(f"  seamLift(h_open) d=8 L={L}: valid_words={nw}, per_dim={nul}", flush=True)

print(f"\n=== 2. QUTRIT RANK-5 BRANCH 4B PERIODIC-5 PROBE (t={time.time()-T_START:.1f}s) ===", flush=True)
def rref_null_fast(M, p):
    """Vectorized numpy RREF nullspace over F_p."""
    M = (M % p).astype(np.int64, copy=True)
    m, n = M.shape
    pivs = []
    r = 0
    for c in range(n):
        if r >= m: break
        nz = np.nonzero(M[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        col = M[:, c].copy()
        col[r] = 0
        rows_nz = np.nonzero(col)[0]
        if rows_nz.size > 0:
            M[rows_nz] = (M[rows_nz] - col[rows_nz, None] * M[r]) % p
        pivs.append(c)
        r += 1
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = np.zeros((len(free), n), dtype=np.int64)
    for j, fc in enumerate(free):
        basis[j, fc] = 1
        for i, pc in enumerate(pivs):
            basis[j, pc] = (-M[i, fc]) % p
    return basis

def check_rank5_fp(R_mat, p=13):
    G = rref_null_fast(R_mat, p)
    if G.shape[0] != 4: return None
    dims = [3, 4]
    G_curr = G
    G5 = None
    R_t = R_mat.reshape(5, 3, 3)
    for L in range(2, 6):
        gL = G_curr.shape[0]
        if gL == 0:
            dims.append(0)
            continue
        G_res = G_curr.reshape(gL, 3 ** (L - 1), 3)
        M = np.einsum('jua,rab->urjb', G_res, R_t) % p
        M = M.reshape(3 ** (L - 1) * 5, gL * 3)
        M = M[np.any(M != 0, axis=1)]
        null_X = rref_null_fast(M, p)
        g_next = null_X.shape[0]
        dims.append(g_next)
        if g_next == 0:
            G_curr = np.zeros((0, 3 ** (L + 1)), dtype=np.int64)
        else:
            X = null_X.reshape(g_next, gL, 3)
            G_curr = np.einsum('kjb,jua->kuab', X, G_res) % p
            G_curr = G_curr.reshape(g_next, 3 ** (L + 1))
        if L + 1 == 5:
            G5 = G_curr
    per5 = 0
    if G5 is not None and G5.shape[0] > 0:
        g5 = G5.shape[0]
        G5_res = G5.reshape(g5, 3, 27, 3)
        M_per = np.einsum('kaub,rba->urk', G5_res, R_t) % p
        M_per = M_per.reshape(27 * 5, g5)
        M_per = M_per[np.any(M_per != 0, axis=1)]
        per5 = rref_null_fast(M_per, p).shape[0]
    return dims, per5

R_k0 = np.array([[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,1,-1,0],[1,0,0,-1,0,0,-1,0,0]], dtype=np.int64)
R_ucol = np.array([[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,1,0],[1,0,0,1,0,0,1,0,0]], dtype=np.int64)
print("  K_0 (F_101):", check_rank5_fp(R_k0 % 101, 101), flush=True)
print("  ucol0 (F_101):", check_rank5_fp(R_ucol % 101, 101), flush=True)

# Targeted SA over F_5, F_13, F_29 (8s budget!) looking for (g5>0, g6=0, per5>0)
for p_s in [5, 13, 29]:
    t0 = time.time()
    rng = random.Random(1000 + p_s)
    hits_g5_0, hits_443, hits_per5 = 0, 0, 0
    g5_hist = {}
    trials = 0
    while time.time() - t0 < 3.5:
        trials += 1
        M = np.zeros((5, 9), dtype=np.int64)
        cols = list(range(9)); rng.shuffle(cols)
        for r in range(5):
            M[r, cols[r]] = 1
            for c in rng.sample(cols[5:], rng.choice([0,1,1,2])):
                M[r, c] = rng.randint(1, p_s - 1)
        def sc_fn(mat):
            res = check_rank5_fp(mat, p_s)
            if res is None: return -100, None
            dims, per5 = res
            g3, g4, g5, g6 = dims[2], dims[3], dims[4], dims[5]
            if g5 > 0 and g6 == 0 and per5 > 0:
                return 10000, res
            s = (10 if g3==4 else 0) + (10 if g4==3 else 0) + (50 if (g5>0 and g6==0) else 0) + (10 if g6==0 else 0)
            return s, res
        sc, res = sc_fn(M)
        for _ in range(25):
            if sc >= 10000: break
            M2 = M.copy()
            r, c = rng.randrange(5), rng.randrange(9)
            M2[r, c] = rng.choice([0, 0, rng.randint(1, p_s - 1)])
            sc2, res2 = sc_fn(M2)
            if sc2 >= sc or rng.random() < 0.15:
                M, sc, res = M2, sc2, res2
        if res is not None:
            dims, per5 = res
            if dims[4] > 0 and dims[5] == 0:
                hits_g5_0 += 1
                key = tuple(dims)
                g5_hist[key] = g5_hist.get(key, 0) + 1
                if dims[2] == 4 and dims[3] == 3: hits_443 += 1
                if per5 > 0:
                    hits_per5 += 1
                    print(f"  !!! COUNTEREXAMPLE F_{p_s}: dims={dims}, per5={per5}, M={M.tolist()}", flush=True)
    print(f"  F_{p_s}: trials={trials}, hits(g5>0,g6=0)={hits_g5_0}, hits(4,4,3,*,0)={hits_443}, HITS(per5>0,g6=0)={hits_per5}", flush=True)
    print(f"    top dim profiles: {sorted(g5_hist.items(), key=lambda x: -x[1])[:6]}", flush=True)

print(f"\n=== 3. BBWT(7) = 16 (CUTOFF 17) WANG TILE ANALYSIS (t={time.time()-T_START:.1f}s) ===", flush=True)
# Tiles [T, R, B, L] from #84:
T7 = [(4,0,3,0), (3,0,4,1), (3,1,3,2), (5,2,4,0), (4,1,4,2), (4,1,3,1), (3,2,5,0)]
# Build C solver for exact rectangle H x W tiling of T7!
C_CODE = r'''
#include <stdint.h>
#include <string.h>
static int g_H, g_W;
static uint8_t adjH[7], adjV[7];
static uint8_t grid[25][25];
static int64_t nodes, max_nodes;
static int dfs(int r, int c) {
    if (r == g_H) return 1;
    if (++nodes > max_nodes) return -1;
    uint8_t dom = 0x7F;
    if (c > 0) dom &= adjH[grid[r][c-1]];
    if (r > 0) dom &= adjV[grid[r-1][c]];
    if (!dom) return 0;
    int nr = (c + 1 == g_W) ? (r + 1) : r;
    int nc = (c + 1 == g_W) ? 0 : (c + 1);
    uint8_t next_v = (c + 1 < g_W && r > 0) ? adjV[grid[r-1][c+1]] : 0x7F;
    while (dom) {
        int a = __builtin_ctz(dom);
        dom &= (uint8_t)(dom - 1);
        if (c + 1 < g_W && (adjH[a] & next_v) == 0) continue;
        if (r + 1 < g_H && adjV[a] == 0) continue;
        grid[r][c] = (uint8_t)a;
        int res = dfs(nr, nc);
        if (res != 0) return res;
    }
    return 0;
}
int solve_rect(int H, int W, const uint8_t *aH, const uint8_t *aV, int64_t budget, uint8_t *out, int64_t *out_nodes) {
    g_H = H; g_W = W;
    memcpy(adjH, aH, 7); memcpy(adjV, aV, 7);
    nodes = 0; max_nodes = budget;
    int res = dfs(0, 0);
    *out_nodes = nodes;
    if (res == 1 && out) {
        for (int r = 0; r < H; r++)
            for (int c = 0; c < W; c++)
                out[r * W + c] = grid[r][c];
    }
    return res;
}
'''
c_file = os.path.join(WORKDIR, "t7.c")
so_file = os.path.join(WORKDIR, "t7.so")
with open(c_file, "w") as f: f.write(C_CODE)
subprocess.check_call(["gcc", "-O3", "-shared", "-fPIC", c_file, "-o", so_file])
lib = ctypes.CDLL(so_file)
lib.solve_rect.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int64, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_int64)]
lib.solve_rect.restype = ctypes.c_int

aH = [0]*7; aV = [0]*7
for i, (t1,r1,b1,l1) in enumerate(T7):
    for j, (t2,r2,b2,l2) in enumerate(T7):
        if r1 == l2: aH[i] |= (1 << j)
        if b1 == t2: aV[i] |= (1 << j)
aH_c = (ctypes.c_uint8 * 7)(*aH)
aV_c = (ctypes.c_uint8 * 7)(*aV)
nd = ctypes.c_int64(0)
buf = (ctypes.c_uint8 * (20*20))()

for H, W in [(16,16), (17,17), (17,10), (17,12), (17,14), (17,16), (16,17), (10,17), (12,17), (14,17), (8,17), (6,17), (5,17)]:
    res = lib.solve_rect(H, W, aH_c, aV_c, 20_000_000, buf, ctypes.byref(nd))
    print(f"  T7 {H:2d}x{W:2d}: res={res} (nodes={nd.value})", flush=True)
    if H == 16 and W == 16 and res == 1:
        print("  16x16 tiling:")
        for r in range(16):
            print("    " + "".join(str(buf[r*16+c]) for c in range(16)), flush=True)

print(f"\nDONE in {time.time()-T_START:.1f}s", flush=True)
