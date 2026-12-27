#!/usr/bin/env python3
"""
Route A: Three targeted checks on Colab:
1. Extract the 512 rank-6 (dim K = 3) F_2 periodic L=4 witnesses and test exact Q lifting
   (plus sign flips {-1, 0, 1} over Q / F_101)!
2. Targeted SA over F_101 for rank-4 (dim K = 5) and rank-5 (dim K = 4) 1D periodic cutoffs
   (can rank-4 beat L=5? can rank-5 beat L=5?).
3. Test 2D square lattice (h_H = Sym^2, h_V) via exact commutative multigraded quotient A_{M, N}(h_V)!
   Specifically check M=2 (rank-5 h_V), M=3 (rank-4 h_V), M=4 (rank-3 h_V) for large N_0!
"""
import subprocess, ctypes, time
from fractions import Fraction

t0 = time.time()

c_src = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>

static int mod_inv(int a, int p) {
    a %= p; if (a < 0) a += p;
    int t = 0, nt = 1, r = p, nr = a;
    while (nr) { int q = r / nr; int tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
    return t < 0 ? t + p : t;
}

static int rref_mod(int *A, int rows, int cols, int p, int *pivs) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (A[i * cols + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < cols; j++) { int t = A[r*cols+j]; A[r*cols+j] = A[piv*cols+j]; A[piv*cols+j] = t; }
        int inv = mod_inv(A[r*cols+c], p);
        for (int j = c; j < cols; j++) A[r*cols+j] = (A[r*cols+j] * inv) % p;
        for (int i = 0; i < rows; i++) if (i != r && A[i*cols+c] != 0) {
            int f = A[i*cols+c];
            for (int j = c; j < cols; j++) {
                int v = A[i*cols+j] - f * A[r*cols+j];
                v %= p; if (v < 0) v += p;
                A[i*cols+j] = v;
            }
        }
        pivs[r++] = c;
    }
    return r;
}

#define MAX_D 70
#define MAX_L 12

int eval_per(const int *rels, int r_rows, int p, int max_L, int *open_out, int *per_out) {
    int dims[MAX_L + 2];
    dims[0] = 1; dims[1] = 3;
    open_out[0] = 1; open_out[1] = 3;
    static int M[MAX_L][3][MAX_D][MAX_D];
    static int Lm[MAX_L][3][MAX_D][MAX_D];
    static int mat[2000 * (MAX_D * 3)];
    int pivs[MAX_D * 3], is_piv[MAX_D * 3], free_idx[MAX_D * 3];
    static int P[MAX_D * 3][MAX_D];
    int word_parent[MAX_L + 1][MAX_D], word_char[MAX_L + 1][MAX_D];

    for (int c = 0; c < 3; c++) {
        memset(M[0][c][0], 0, 3 * sizeof(int));
        memset(Lm[0][c][0], 0, 3 * sizeof(int));
        M[0][c][0][c] = 1; Lm[0][c][0][c] = 1;
        word_parent[1][c] = 0; word_char[1][c] = c;
    }

    for (int k = 1; k < max_L; k++) {
        int dk1 = dims[k-1], dk = dims[k];
        if (dk == 0) {
            for (int l = k; l < max_L; l++) { open_out[l+1] = 0; per_out[l-1] = 0; }
            return k;
        }
        int cols = dk * 3;
        int nrows = 0;
        for (int ri = 0; ri < r_rows; ri++) {
            for (int u = 0; u < dk1; u++) {
                int *row = &mat[nrows * cols];
                memset(row, 0, cols * sizeof(int));
                int nz = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int coeff = rels[ri * 9 + 3*a + b];
                        if (!coeff) continue;
                        for (int i = 0; i < dk; i++) {
                            int mv = M[k-1][a][u][i];
                            if (mv) {
                                int v = (row[i*3 + b] + coeff * mv) % p;
                                if (v < 0) v += p;
                                row[i*3 + b] = v;
                                nz = 1;
                            }
                        }
                    }
                }
                if (nz) nrows++;
            }
        }
        int rk = rref_mod(mat, nrows, cols, p, pivs);
        int dk_next = cols - rk;
        open_out[k+1] = dk_next;
        if (dk_next > MAX_D) return -1;
        dims[k+1] = dk_next;
        memset(is_piv, 0, cols * sizeof(int));
        for (int i = 0; i < rk; i++) is_piv[pivs[i]] = 1;
        int nf = 0;
        for (int c = 0; c < cols; c++) if (!is_piv[c]) {
            word_parent[k+1][nf] = c / 3;
            word_char[k+1][nf] = c % 3;
            free_idx[nf++] = c;
        }
        for (int r = 0; r < cols; r++) memset(P[r], 0, dk_next * sizeof(int));
        for (int j = 0; j < dk_next; j++) P[free_idx[j]][j] = 1;
        for (int i = 0; i < rk; i++) {
            int pc = pivs[i];
            for (int j = 0; j < dk_next; j++) {
                int v = p - mat[i*cols + free_idx[j]];
                if (v == p) v = 0;
                P[pc][j] = v;
            }
        }
        for (int c = 0; c < 3; c++)
            for (int i = 0; i < dk; i++)
                memcpy(M[k][c][i], P[i*3 + c], dk_next * sizeof(int));

        for (int b = 0; b < 3; b++) {
            for (int j = 0; j < dk; j++) {
                int par = word_parent[k][j];
                int ch = word_char[k][j];
                for (int c_i = 0; c_i < dk_next; c_i++) {
                    long long s = 0;
                    for (int m = 0; m < dk; m++)
                        s += (long long)Lm[k-1][b][par][m] * M[k][ch][m][c_i];
                    Lm[k][b][j][c_i] = (int)(s % p);
                }
            }
        }

        int wrows = 0;
        for (int ri = 0; ri < r_rows; ri++) {
            for (int u = 0; u < dk1; u++) {
                int *row = &mat[wrows * dk_next];
                memset(row, 0, dk_next * sizeof(int));
                int nz = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int coeff = rels[ri * 9 + 3*a + b];
                        if (!coeff) continue;
                        for (int m = 0; m < dk; m++) {
                            int lv = Lm[k-1][b][u][m];
                            if (!lv) continue;
                            for (int c_i = 0; c_i < dk_next; c_i++) {
                                int mv = M[k][a][m][c_i];
                                if (mv) {
                                    int v = (row[c_i] + coeff * lv * mv) % p;
                                    if (v < 0) v += p;
                                    row[c_i] = v;
                                    nz = 1;
                                }
                            }
                        }
                    }
                }
                if (nz) wrows++;
            }
        }
        int wrk = rref_mod(mat, wrows, dk_next, p, pivs);
        per_out[k - 1] = dk_next - wrk;
    }
    return max_L;
}

/* Collect all rank-6 F_2 periodic L=4 witnesses (max 512) and test them mod 101 with sign flips! */
int collect_f2_r6_per4(int *out_rels, int max_out) {
    int rels[54], open_out[16], per_out[16];
    int found = 0;
    for (int f0 = 0; f0 < 9; f0++)
    for (int f1 = f0 + 1; f1 < 9; f1++)
    for (int f2 = f1 + 1; f2 < 9; f2++) {
        int is_free[9] = {0};
        is_free[f0] = is_free[f1] = is_free[f2] = 1;
        int piv_cols[6], np = 0;
        for (int c = 0; c < 9; c++) if (!is_free[c]) piv_cols[np++] = c;
        int fcols[3] = {f0, f1, f2};
        int pos_r[18], pos_c[18], nbits = 0;
        for (int i = 0; i < 6; i++)
            for (int j = 0; j < 3; j++)
                if (fcols[j] > piv_cols[i]) { pos_r[nbits] = i; pos_c[nbits] = fcols[j]; nbits++; }
        int total = 1 << nbits;
        for (int mask = 0; mask < total; mask++) {
            memset(rels, 0, sizeof(rels));
            for (int i = 0; i < 6; i++) rels[i*9 + piv_cols[i]] = 1;
            for (int b = 0; b < nbits; b++)
                if ((mask >> b) & 1) rels[pos_r[b]*9 + pos_c[b]] = 1;
            eval_per(rels, 6, 2, 5, open_out, per_out);
            if (per_out[0] > 0 && per_out[1] > 0 && per_out[2] == 0) {
                if (found < max_out) {
                    memcpy(&out_rels[found * 54], rels, 54 * sizeof(int));
                }
                found++;
            }
        }
    }
    return found;
}

/* Simple PRNG for SA over F_p for periodic cutoff by rank r */
static uint64_t rng_s = 0x123456789abcdefULL;
static uint32_t xrnd(void) {
    rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17;
    return (uint32_t)rng_s;
}

void sa_periodic_rank(int r_rows, int p, int n_restarts, int steps_per_restart, int max_L, int *best_L_out, int *best_rels_out, int *hist_out) {
    int rels[54], cand[54], open_out[16], per_out[16];
    int best_L = 0;
    for (int rst = 0; rst < n_restarts; rst++) {
        /* Random sparse r_rows x 9 matrix in RREF with random pivots & sparse entries */
        memset(rels, 0, sizeof(rels));
        int perm[9] = {0,1,2,3,4,5,6,7,8};
        for (int i = 8; i > 0; i--) { int j = xrnd() % (i+1); int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
        /* Sort first r_rows as pivots */
        for (int i = 0; i < r_rows; i++)
            for (int j = i+1; j < r_rows; j++)
                if (perm[i] > perm[j]) { int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
        for (int i = 0; i < r_rows; i++) {
            rels[i*9 + perm[i]] = 1;
            for (int j = r_rows; j < 9; j++) {
                if (perm[j] > perm[i] && (xrnd() % 3 == 0)) {
                    int v = (xrnd() % 5 == 0) ? (int)(xrnd() % (p - 1) + 1) : ((xrnd() & 1) ? 1 : p - 1);
                    rels[i*9 + perm[j]] = v;
                }
            }
        }
        int cur_score = -100;
        for (int st = 0; st < steps_per_restart; st++) {
            memcpy(cand, rels, r_rows * 9 * sizeof(int));
            if (st > 0) {
                /* Mutate 1 or 2 entries in non-pivot columns */
                int nmut = (xrnd() % 4 == 0) ? 2 : 1;
                for (int m = 0; m < nmut; m++) {
                    int ri = xrnd() % r_rows;
                    int ci = xrnd() % 9;
                    int mode = xrnd() % 4;
                    if (mode == 0) cand[ri*9 + ci] = 0;
                    else if (mode == 1) cand[ri*9 + ci] = 1;
                    else if (mode == 2) cand[ri*9 + ci] = p - 1;
                    else cand[ri*9 + ci] = xrnd() % p;
                }
            }
            /* Check exact rank == r_rows */
            int tmp[54], pv[9];
            memcpy(tmp, cand, r_rows * 9 * sizeof(int));
            if (rref_mod(tmp, r_rows, 9, p, pv) != r_rows) continue;

            int ret = eval_per(cand, r_rows, p, max_L, open_out, per_out);
            if (ret < 0) continue;
            int death = max_L + 1;
            for (int idx = 0; idx < max_L - 1; idx++) {
                if (per_out[idx] == 0) { death = idx + 2; break; }
            }
            if (death <= max_L) {
                hist_out[death]++;
                if (death > best_L) {
                    best_L = death;
                    memcpy(best_rels_out, cand, r_rows * 9 * sizeof(int));
                }
            }
            /* Score: reward finite death L, or small open/per dim for surviving */
            int sc = (death <= max_L) ? (death * 100 - open_out[death]) : (200 - per_out[max_L - 2] * 5);
            if (sc >= cur_score || (xrnd() % 20 == 0)) {
                memcpy(rels, cand, r_rows * 9 * sizeof(int));
                cur_score = sc;
            }
        }
    }
    *best_L_out = best_L;
}
'''

with open("/tmp/route_a_check3.c", "w") as f:
    f.write(c_src)
subprocess.run(["gcc", "-O3", "-shared", "-fPIC", "/tmp/route_a_check3.c", "-o", "/tmp/route_a_check3.so"], check=True)
lib = ctypes.CDLL("/tmp/route_a_check3.so")

# 1. Inspect the 512 rank-6 F_2 periodic L=4 witnesses and test lifting to Q / F_101!
out_rels = (ctypes.c_int * (512 * 54))()
nfound = lib.collect_f2_r6_per4(out_rels, 512)
print(f"Collected {nfound} rank-6 F_2 periodic L=4 witnesses.")

# Test each of the 512 as {0, 1} over F_101, AND test all sign flips {+1, -1} on first 64 (and sparsest)!
open_out = (ctypes.c_int * 16)()
per_out = (ctypes.c_int * 16)()
lift_hits = []
by_nnz = []
for idx in range(nfound):
    r = [out_rels[idx * 54 + j] for j in range(54)]
    nnz = sum(r)
    by_nnz.append((nnz, idx, r))
by_nnz.sort(key=lambda x: x[0])
print(f"Sparsest rank-6 F_2 per-L=4 nnz distribution (min..max): {by_nnz[0][0]}..{by_nnz[-1][0]}")

# Check all 512 directly mod 101 (with +1) AND check all sign flips of free entries for sparsest 100!
direct_101 = defaultdict(int) if False else {}
for nnz, idx, r in by_nnz:
    arr = (ctypes.c_int * 54)(*r)
    lib.eval_per(arr, 6, 101, 6, open_out, per_out)
    d = 7
    for k in range(5):
        if per_out[k] == 0:
            d = k + 2; break
    direct_101[d] = direct_101.get(d, 0) + 1
    if d == 4 and len(lift_hits) < 3:
        lift_hits.append(("direct+1", nnz, r, [open_out[k] for k in range(6)], [per_out[k] for k in range(5)]))
print(f"Direct +1 lift of all 512 mod 101 periodic death dist: {direct_101}")

# Also test ALL sign flips of the non-pivot 1s for the 50 sparsest ones mod 101!
sign_lift_hits = 0
for nnz, idx, r in by_nnz[:50]:
    # find non-pivot 1s (actually any 1 after the first 1 in each row)
    free_pos = []
    for row in range(6):
        seen_first = False
        for col in range(9):
            if r[row*9 + col] == 1:
                if seen_first:
                    free_pos.append(row*9 + col)
                else:
                    seen_first = True
    if len(free_pos) <= 10:
        for mask in range(1 << len(free_pos)):
            rc = list(r)
            for b, pos in enumerate(free_pos):
                if (mask >> b) & 1:
                    rc[pos] = 100  # -1 mod 101
            arr = (ctypes.c_int * 54)(*rc)
            lib.eval_per(arr, 6, 101, 6, open_out, per_out)
            if per_out[0] > 0 and per_out[1] > 0 and per_out[2] == 0:
                sign_lift_hits += 1
                if len(lift_hits) < 5:
                    lift_hits.append(("signflip", nnz, rc, [open_out[k] for k in range(6)], [per_out[k] for k in range(5)]))
print(f"Sign-flip lifts mod 101 found (in 50 sparsest): {sign_lift_hits}")
for kind, nnz, r, od, pd in lift_hits:
    rows = [[(x - 101 if x > 50 else x) for x in r[i*9:(i+1)*9]] for i in range(6)]
    print(f"  LIFT ({kind}, nnz={nnz}): open={od} per={pd}")
    for row in rows:
        print(f"    {row}")

# Print one of the F_2 ones just to see WHY it died at L=4 over F_2!
print("Example sparsest F_2 rank-6 per-L=4:")
nnz0, idx0, r0 = by_nnz[0]
arr0 = (ctypes.c_int * 54)(*r0)
lib.eval_per(arr0, 6, 2, 6, open_out, per_out)
print(f"  Over F_2: open={[open_out[k] for k in range(6)]} per={[per_out[k] for k in range(5)]}")
lib.eval_per(arr0, 6, 101, 6, open_out, per_out)
print(f"  Over F_101 (+1): open={[open_out[k] for k in range(6)]} per={[per_out[k] for k in range(5)]}")
for i in range(6):
    print("   ", r0[i*9:(i+1)*9])

# 2. Targeted SA mod 101 for rank 6, 5, 4 periodic!
print("\n================ Targeted SA mod 101 for Periodic Ranks 6, 5, 4 ================")
for r_rows, restarts, steps, maxL in [(6, 400, 300, 7), (5, 400, 300, 9), (4, 400, 300, 11)]:
    best_L = ctypes.c_int(0)
    best_rels = (ctypes.c_int * 54)()
    hist = (ctypes.c_int * 16)()
    lib.sa_periodic_rank(r_rows, 101, restarts, steps, maxL, ctypes.byref(best_L), best_rels, hist)
    dist = {d: hist[d] for d in range(2, maxL + 1) if hist[d] > 0}
    print(f"  SA periodic rank r={r_rows} (dim K={9-r_rows}) mod 101: best_L={best_L.value}, dist={dist}")
    if best_L.value >= 4:
        lib.eval_per(best_rels, r_rows, 101, maxL, open_out, per_out)
        print(f"    best open={[open_out[k] for k in range(maxL+1)]}")
        print(f"    best per ={[per_out[k] for k in range(maxL-1)]}")
        for i in range(r_rows):
            row = [(best_rels[i*9+j] - 101 if best_rels[i*9+j] > 50 else best_rels[i*9+j]) for j in range(9)]
            print(f"    {row}")

# 3. Quick exact test of 2D (h_H = Sym^2, h_V) via commutative multigraded quotient A_{M, N}(h_V)!
print("\n================ 2D (Sym^2 x h_V) Multigraded Nullstellensatz Test ================")
# For M=2 rows and degree (N, N): monomials in x=(x0,x1,x2) of deg N (dim C(N+2,2)) x monomials in y of deg N!
# Relation r(x, y) multiplied by deg (N-1, N-1) monomials gives r_V * C(N+1,2)^2 equations in C(N+2,2)^2 variables!
# Wait: let's check M=2 with rank-5 h_V (5 bilinear equations on P^2 x P^2, generically empty!) for N=1..8 mod 101!
import numpy as np

def sym_monomials(deg):
    mons = []
    for a in range(deg + 1):
        for b in range(deg + 1 - a):
            mons.append((a, b, deg - a - b))
    return mons

def test_2d_sym_M2(rels_mod, p=101, max_N=7):
    dims_N = []
    for N in range(1, max_N + 1):
        mN = sym_monomials(N)
        mN1 = sym_monomials(N - 1)
        idxN = {m: i for i, m in enumerate(mN)}
        dN = len(mN)
        dN1 = len(mN1)
        tot_cols = dN * dN
        rows = []
        for r in rels_mod:
            terms = [(a, b, r[3*a + b]) for a in range(3) for b in range(3) if r[3*a + b] != 0]
            for mx in mN1:
                for my in mN1:
                    row = [0] * tot_cols
                    for a, b, coeff in terms:
                        nx = list(mx); nx[a] += 1
                        ny = list(my); ny[b] += 1
                        col = idxN[tuple(nx)] * dN + idxN[tuple(ny)]
                        row[col] = (row[col] + coeff) % p
                    rows.append(row)
        # Rank mod p
        A = np.array(rows, dtype=np.int64)
        # Fast Gaussian elim mod p
        nrows, ncols = A.shape
        rk = 0
        for c in range(ncols):
            piv = -1
            for i in range(rk, nrows):
                if A[i, c] != 0:
                    piv = i; break
            if piv < 0: continue
            if piv != rk:
                A[[rk, piv]] = A[[piv, rk]]
            inv = pow(int(A[rk, c]), p - 2, p)
            A[rk, c:] = (A[rk, c:] * inv) % p
            nz = np.nonzero(A[rk + 1:, c])[0] + rk + 1
            if len(nz):
                A[nz, c:] = (A[nz, c:] - np.outer(A[nz, c], A[rk, c:])) % p
            rk += 1
        dims_N.append(tot_cols - rk)
        if tot_cols - rk == 0:
            break
    return dims_N

rng = np.random.default_rng(42)
best_M2 = []
for trial in range(5):
    rels = rng.integers(0, 101, size=(5, 9)).tolist()
    dN = test_2d_sym_M2(rels, 101, max_N=6)
    best_M2.append(dN)
print("Generic rank-5 h_V with h_H=Sym^2, M=2 rows, dim A_{2, N} for N=1..:", best_M2)

# Also test our rank-5 L=6 open witness and rank-5 periodic L=5 witness with h_H=Sym^2!
r5_per = [
    [1,0,0, 0,0,0, 0,0,100],
    [0,0,0, 1,0,0, 0,0,0],
    [0,0,0, 0,1,0, 0,0,0],
    [0,0,0, 0,0,1, 0,0,1],
    [0,0,0, 0,0,0, 0,1,0],
]
print("Rank-5 periodic witness with h_H=Sym^2, M=2 rows:", test_2d_sym_M2(r5_per, 101, max_N=6))
print(f"Total elapsed: {time.time() - t0:.2f}s")
