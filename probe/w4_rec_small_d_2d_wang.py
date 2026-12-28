#!/usr/bin/env python3
"""
Wave 4 probe on Colab VM #2:
Small-d (d = 4, 5, 6) genuinely 2D (h_V != 0) classical diagonal (adjH, adjV)
open square AND periodic torus cutoff breakthroughs!

Uses fast bitmask / C SAT-style backtracking + simulated annealing to search for
(adjH, adjV) on d = 4, 5, 6 colors with HUGE finite 2D open cutoffs (shattering
bin2D's 2^(floor(d/4))+1 = 3 and 1D diagonal's d+1 = 5, 6, 7) AND large 2D
periodic torus cutoffs (FF at all 2 <= L < P, frustrated at P)!
"""
import os
import time
import ctypes
import random
import subprocess
import numpy as np

WORKDIR = "/tmp/periodic_2d_innovator"
os.makedirs(WORKDIR, exist_ok=True)

C_SRC = r'''
#include <stdint.h>
#include <string.h>

/* Fast 2D open square L x L tiling solver for d <= 8 using row-by-row backtracking
 * with forward-checking bitmasks (each cell has a d-bit domain).
 * Returns: 1 if tileable, 0 if UNSAT, -1 if node budget exceeded.
 */
static int g_d, g_L;
static uint8_t g_H[8], g_V[8];      /* g_H[a] = bitmask of allowed right neighbors of a */
static uint8_t g_Hrev[8], g_Vrev[8];
static uint8_t g_grid[32][32];
static int64_t g_nodes, g_max_nodes;

static int dfs_open(int r, int c) {
    if (r == g_L) return 1;
    if (++g_nodes > g_max_nodes) return -1;
    uint8_t dom = (uint8_t)((1 << g_d) - 1);
    if (c > 0) dom &= g_H[g_grid[r][c - 1]];
    if (r > 0) dom &= g_V[g_grid[r - 1][c]];
    if (!dom) return 0;
    /* Lookahead: ensure next cell on right (if c+1<L and r>0) has a valid choice! */
    int nr = (c + 1 == g_L) ? (r + 1) : r;
    int nc = (c + 1 == g_L) ? 0 : (c + 1);
    uint8_t next_v = (c + 1 < g_L && r > 0) ? g_V[g_grid[r - 1][c + 1]] : (uint8_t)((1 << g_d) - 1);
    uint8_t down_ok = (r + 1 < g_L) ? 1 : 0;
    while (dom) {
        int a = __builtin_ctz(dom);
        dom &= (uint8_t)(dom - 1);
        if (c + 1 < g_L) {
            if ((g_H[a] & next_v) == 0) continue;
        }
        if (down_ok && g_V[a] == 0) continue;
        g_grid[r][c] = (uint8_t)a;
        int res = dfs_open(nr, nc);
        if (res != 0) return res;
    }
    return 0;
}

int solve_2d_open(int d, int L, const uint8_t *H_mask, const uint8_t *V_mask, int64_t max_nodes, uint8_t *out_grid) {
    g_d = d; g_L = L;
    memcpy(g_H, H_mask, d);
    memcpy(g_V, V_mask, d);
    g_nodes = 0; g_max_nodes = max_nodes;
    int res = dfs_open(0, 0);
    if (res == 1 && out_grid) {
        for (int r = 0; r < L; r++)
            for (int c = 0; c < L; c++)
                out_grid[r * L + c] = g_grid[r][c];
    }
    return res;
}

/* Fast periodic L x L torus tiling solver with wrap constraints! */
static int dfs_per(int r, int c) {
    if (r == g_L) return 1;
    if (++g_nodes > g_max_nodes) return -1;
    uint8_t dom = (uint8_t)((1 << g_d) - 1);
    if (c > 0) dom &= g_H[g_grid[r][c - 1]];
    if (c == g_L - 1) dom &= g_Hrev[g_grid[r][0]];
    if (r > 0) dom &= g_V[g_grid[r - 1][c]];
    if (r == g_L - 1) dom &= g_Vrev[g_grid[0][c]];
    if (!dom) return 0;
    int nr = (c + 1 == g_L) ? (r + 1) : r;
    int nc = (c + 1 == g_L) ? 0 : (c + 1);
    uint8_t next_v = (uint8_t)((1 << g_d) - 1);
    if (c + 1 < g_L) {
        if (r > 0) next_v &= g_V[g_grid[r - 1][c + 1]];
        if (r == g_L - 1) next_v &= g_Vrev[g_grid[0][c + 1]];
        if (c + 1 == g_L - 1) next_v &= g_Hrev[g_grid[r][0]];
    }
    while (dom) {
        int a = __builtin_ctz(dom);
        dom &= (uint8_t)(dom - 1);
        if (c + 1 < g_L && (g_H[a] & next_v) == 0) continue;
        if (r + 1 < g_L && g_V[a] == 0) continue;
        g_grid[r][c] = (uint8_t)a;
        int res = dfs_per(nr, nc);
        if (res != 0) return res;
    }
    return 0;
}

int solve_2d_periodic(int d, int L, const uint8_t *H_mask, const uint8_t *V_mask, int64_t max_nodes, uint8_t *out_grid) {
    g_d = d; g_L = L;
    memcpy(g_H, H_mask, d);
    memcpy(g_V, V_mask, d);
    for (int a = 0; a < d; a++) {
        uint8_t hr = 0, vr = 0;
        for (int b = 0; b < d; b++) {
            if (g_H[b] & (1 << a)) hr |= (1 << b);
            if (g_V[b] & (1 << a)) vr |= (1 << b);
        }
        g_Hrev[a] = hr; g_Vrev[a] = vr;
    }
    g_nodes = 0; g_max_nodes = max_nodes;
    int res = dfs_per(0, 0);
    if (res == 1 && out_grid) {
        for (int r = 0; r < L; r++)
            for (int c = 0; c < L; c++)
                out_grid[r * L + c] = g_grid[r][c];
    }
    return res;
}

/* Quick check for any 1D/2D periodic witness up to small p x q (to instantly reject infinite-tiling sets!) */
int has_small_periodic_tiling(int d, const uint8_t *H_mask, const uint8_t *V_mask, int max_p) {
    /* First check constant (1x1): */
    for (int a = 0; a < d; a++) {
        if ((H_mask[a] & (1 << a)) && (V_mask[a] & (1 << a))) return 1;
    }
    /* Check 1 x p (vertically constant, horiz cycle <= max_p) or p x 1 */
    uint8_t vh[8] = {0}, hv[8] = {0};
    for (int a = 0; a < d; a++) {
        if (V_mask[a] & (1 << a)) vh[a] = H_mask[a];
        if (H_mask[a] & (1 << a)) hv[a] = V_mask[a];
    }
    /* Cycle detection in vh and hv */
    for (int mode = 0; mode < 2; mode++) {
        uint8_t *adj = (mode == 0) ? vh : hv;
        for (int s = 0; s < d; s++) {
            uint8_t reach = adj[s];
            for (int step = 1; step <= d; step++) {
                if (reach & (1 << s)) return 1;
                uint8_t nxt = 0;
                for (int u = 0; u < d; u++) if (reach & (1 << u)) nxt |= adj[u];
                reach = nxt;
            }
        }
    }
    /* Check 2x2, 2x3, 3x2, 3x3, 4x4 periodic */
    for (int L = 2; L <= max_p; L++) {
        if (solve_2d_periodic(d, L, H_mask, V_mask, 5000, NULL) == 1) return 1;
    }
    return 0;
}
'''

c_path = os.path.join(WORKDIR, "wang2d.c")
so_path = os.path.join(WORKDIR, "wang2d.so")
with open(c_path, "w") as f:
    f.write(C_SRC)
subprocess.check_call(["gcc", "-O3", "-shared", "-fPIC", c_path, "-o", so_path])
lib = ctypes.CDLL(so_path)
lib.solve_2d_open.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int64, ctypes.POINTER(ctypes.c_uint8)]
lib.solve_2d_open.restype = ctypes.c_int
lib.solve_2d_periodic.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int64, ctypes.POINTER(ctypes.c_uint8)]
lib.solve_2d_periodic.restype = ctypes.c_int
lib.has_small_periodic_tiling.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int]
lib.has_small_periodic_tiling.restype = ctypes.c_int

def to_arr(masks):
    return (ctypes.c_uint8 * len(masks))(*masks)

def eval_open_cutoff(d, H, V, maxL=20, budget=200000):
    Ha, Va = to_arr(H), to_arr(V)
    if lib.has_small_periodic_tiling(d, Ha, Va, 4):
        return -1  # infinite!
    # Also check 1D-infinite (Wait: has_small_periodic already checked 1xp and px1)
    # Check increasing L until UNSAT!
    last_sat = 0
    for L in range(2, maxL + 1):
        res = lib.solve_2d_open(d, L, Ha, Va, budget, None)
        if res == 1:
            last_sat = L
        elif res == 0:
            return L  # exact cutoff: FF at L-1, frustrated at L!
        else:
            return -2  # budget exceeded (likely infinite or huge)
    return -3  # still SAT at maxL

def search_2d_open(d, n_restarts=150, steps=400, maxL=20, seed=1):
    rng = random.Random(seed)
    best_cut = 0
    best_pair = None
    t0 = time.time()
    for restart in range(n_restarts):
        if time.time() - t0 > 18.0:
            break
        # Random sparse graph avoiding (a,a) in both H and V
        H = [0] * d
        V = [0] * d
        for a in range(d):
            for b in range(d):
                if rng.random() < 0.35:
                    H[a] |= (1 << b)
                if rng.random() < 0.35:
                    V[a] |= (1 << b)
        def score(Hm, Vm):
            c = eval_open_cutoff(d, Hm, Vm, maxL=maxL, budget=40000)
            if c > 0:
                return c * 100, c
            if c == -1:
                return -10, c
            return -20, c
        sc, cut = score(H, V)
        for st in range(steps):
            H2, V2 = list(H), list(V)
            if rng.random() < 0.5:
                a = rng.randrange(d); b = rng.randrange(d)
                H2[a] ^= (1 << b)
            else:
                a = rng.randrange(d); b = rng.randrange(d)
                V2[a] ^= (1 << b)
            sc2, cut2 = score(H2, V2)
            if sc2 >= sc or (sc2 > 0 and rng.random() < 0.08):
                H, V, sc, cut = H2, V2, sc2, cut2
                if cut > best_cut:
                    # Verify with higher budget!
                    c_ver = eval_open_cutoff(d, H, V, maxL=maxL + 5, budget=2000000)
                    if c_ver > best_cut:
                        best_cut = c_ver
                        best_pair = (list(H), list(V))
                        print(f"  [d={d} OPEN NEW BEST] cutoff={best_cut} (FF at {best_cut-1}x{best_cut-1}, FRUST at {best_cut}x{best_cut}) H={H} V={V}", flush=True)
    return best_cut, best_pair

print("=== SEARCHING GENUINELY-2D CLASSICAL DIAGONAL OPEN CUTOFFS (d = 4, 5, 6) ===", flush=True)
for d in [4, 5, 6]:
    best_cut, best_pair = search_2d_open(d, n_restarts=200, steps=350, maxL=22, seed=100 + d)
    print(f"FINAL d={d} OPEN: best_cutoff={best_cut}, pair={best_pair}", flush=True)

# Also search 2D periodic torus cutoffs at d = 4, 5, 6!
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23]
def eval_per_cutoff(d, H, V, budget=80000):
    Ha, Va = to_arr(H), to_arr(V)
    # Check 1x1 first (if 1x1 SAT, FF for all L -> infinite!)
    for a in range(d):
        if (H[a] & (1 << a)) and (V[a] & (1 << a)):
            return -1
    for p in PRIMES:
        res = lib.solve_2d_periodic(d, p, Ha, Va, budget, None)
        if res == 0:
            return p  # FF at all smaller primes (hence all 2 <= L < p), frustrated at p!
        elif res == -1:
            return -2
    return -3

def search_2d_periodic(d, n_restarts=120, steps=250, seed=1):
    rng = random.Random(seed)
    best_p = 0
    best_pair = None
    t0 = time.time()
    for restart in range(n_restarts):
        if time.time() - t0 > 12.0:
            break
        H = [0] * d
        V = [0] * d
        for a in range(d):
            for b in range(d):
                if a == b: continue
                if rng.random() < 0.45:
                    H[a] |= (1 << b)
                if rng.random() < 0.45:
                    V[a] |= (1 << b)
        sc = eval_per_cutoff(d, H, V, budget=30000)
        for st in range(steps):
            H2, V2 = list(H), list(V)
            if rng.random() < 0.5:
                a = rng.randrange(d); b = rng.randrange(d)
                H2[a] ^= (1 << b)
            else:
                a = rng.randrange(d); b = rng.randrange(d)
                V2[a] ^= (1 << b)
            sc2 = eval_per_cutoff(d, H2, V2, budget=30000)
            if sc2 >= sc or (sc2 > 0 and rng.random() < 0.1):
                H, V, sc = H2, V2, sc2
                if sc > best_p:
                    sc_ver = eval_per_cutoff(d, H, V, budget=1000000)
                    if sc_ver > best_p:
                        best_p = sc_ver
                        best_pair = (list(H), list(V))
                        print(f"  [d={d} PER NEW BEST] cutoff={best_p} H={H} V={V}", flush=True)
    return best_p, best_pair

print("\n=== SEARCHING GENUINELY-2D CLASSICAL DIAGONAL PERIODIC CUTOFFS (d = 4, 5, 6) ===", flush=True)
for d in [4, 5, 6]:
    best_p, best_pair = search_2d_periodic(d, n_restarts=120, steps=250, seed=200 + d)
    print(f"FINAL d={d} PER: best_cutoff={best_p}, pair={best_pair}", flush=True)
