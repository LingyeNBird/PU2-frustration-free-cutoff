#!/usr/bin/env python3
"""
Wave-3 Probe 1v2: Targeted Qutrit (d=3) Rank-4 Periodic Cutoff (> 5, aiming >= 6, 7, 8+)!
Three laser-focused algebraic strata:
  1. Period-3 product-state stratum Gr(4, 6) (cols {0,2,3,4,7,8}; automatically open-FF all L & per-FF L=2,3,6,9,...)
     + seeding directly from hQutritPer + 4th relation!
  2. Period-2 product-state stratum Gr(4, 7) (cols {0,2,4,5,6,7,8}; automatically open-FF all L & per-FF even L=2,4,6,8,...)
  3. General Gr(4, 9) Parallel-Tempering SA (MAX_D=110) + seeding from rank-4 open L=8 algebras!
"""
import os
import time
import ctypes
import subprocess
from fractions import Fraction

WORKDIR = "/tmp/qutrit-2d-and-ranks"
os.makedirs(WORKDIR, exist_ok=True)

C_SRC = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>

static int P = 101;
static int INV[4096];

static void init_mod(int p) {
    P = p;
    INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++)
        INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

static uint64_t rng_s = 0x202612271745ULL;
static inline uint32_t xrnd(void) {
    rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17;
    return (uint32_t)rng_s;
}

static int rref_mod(int *A, int rows, int cols, int *pivs) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (A[i * cols + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j < cols; j++) {
                int t = A[r * cols + j]; A[r * cols + j] = A[piv * cols + j]; A[piv * cols + j] = t;
            }
        }
        int inv = INV[A[r * cols + c]];
        for (int j = c; j < cols; j++)
            A[r * cols + j] = (int)((int64_t)A[r * cols + j] * inv % P);
        for (int i = 0; i < rows; i++) {
            if (i != r && A[i * cols + c] != 0) {
                int f = A[i * cols + c];
                for (int j = c; j < cols; j++) {
                    int v = (int)((A[i * cols + j] - (int64_t)f * A[r * cols + j]) % P);
                    if (v < 0) v += P;
                    A[i * cols + j] = v;
                }
            }
        }
        pivs[r++] = c;
    }
    return r;
}

#define MAX_D 110
#define MAX_L 14

static int M_arr[MAX_L][3][MAX_D][MAX_D];
static int Lm_arr[MAX_L][3][MAX_D][MAX_D];
static int mat_buf[3600 * (MAX_D * 3)];
static int P_proj[MAX_D * 3][MAX_D];

int eval_per(const int *rels, int r_rows, int p, int max_L, int *open_out, int *per_out) {
    if (p != P || INV[1] != 1) init_mod(p);
    int dims[MAX_L + 2];
    dims[0] = 1; dims[1] = 3;
    open_out[0] = 1; open_out[1] = 3;
    int pivs[MAX_D * 3], is_piv[MAX_D * 3], free_idx[MAX_D * 3];
    int word_parent[MAX_L + 1][MAX_D], word_char[MAX_L + 1][MAX_D];

    for (int c = 0; c < 3; c++) {
        memset(M_arr[0][c][0], 0, 3 * sizeof(int));
        memset(Lm_arr[0][c][0], 0, 3 * sizeof(int));
        M_arr[0][c][0][c] = 1; Lm_arr[0][c][0][c] = 1;
        word_parent[1][c] = 0; word_char[1][c] = c;
    }

    for (int k = 1; k < max_L; k++) {
        int dk1 = dims[k - 1], dk = dims[k];
        if (dk == 0) {
            for (int l = k; l < max_L; l++) { open_out[l + 1] = 0; per_out[l - 1] = 0; }
            return k;
        }
        int cols = dk * 3;
        int nrows = 0;
        for (int ri = 0; ri < r_rows; ri++) {
            for (int u = 0; u < dk1; u++) {
                int *row = &mat_buf[nrows * cols];
                memset(row, 0, cols * sizeof(int));
                int nz = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int coeff = rels[ri * 9 + 3 * a + b];
                        if (!coeff) continue;
                        for (int i = 0; i < dk; i++) {
                            int mv = M_arr[k - 1][a][u][i];
                            if (mv) {
                                int v = (int)((row[i * 3 + b] + (int64_t)coeff * mv) % P);
                                if (v < 0) v += P;
                                row[i * 3 + b] = v;
                                nz = 1;
                            }
                        }
                    }
                }
                if (nz) nrows++;
            }
        }
        int rk = rref_mod(mat_buf, nrows, cols, pivs);
        int dk_next = cols - rk;
        open_out[k + 1] = dk_next;
        if (dk_next > MAX_D) return -1;
        dims[k + 1] = dk_next;
        if (dk_next == 0) {
            per_out[k - 1] = 0;
            for (int l = k + 1; l < max_L; l++) { open_out[l + 1] = 0; per_out[l - 1] = 0; }
            return k + 1;
        }
        memset(is_piv, 0, cols * sizeof(int));
        for (int i = 0; i < rk; i++) is_piv[pivs[i]] = 1;
        int nf = 0;
        for (int c = 0; c < cols; c++) if (!is_piv[c]) {
            word_parent[k + 1][nf] = c / 3;
            word_char[k + 1][nf] = c % 3;
            free_idx[nf++] = c;
        }
        for (int r = 0; r < cols; r++) memset(P_proj[r], 0, dk_next * sizeof(int));
        for (int j = 0; j < dk_next; j++) P_proj[free_idx[j]][j] = 1;
        for (int i = 0; i < rk; i++) {
            int pc = pivs[i];
            for (int j = 0; j < dk_next; j++) {
                int v = P - mat_buf[i * cols + free_idx[j]];
                if (v == P) v = 0;
                P_proj[pc][j] = v;
            }
        }
        for (int c = 0; c < 3; c++)
            for (int i = 0; i < dk; i++)
                memcpy(M_arr[k][c][i], P_proj[i * 3 + c], dk_next * sizeof(int));

        for (int b = 0; b < 3; b++) {
            for (int j = 0; j < dk; j++) {
                int par = word_parent[k][j];
                int ch = word_char[k][j];
                for (int c_i = 0; c_i < dk_next; c_i++) {
                    int64_t s = 0;
                    for (int m = 0; m < dk; m++)
                        s += (int64_t)Lm_arr[k - 1][b][par][m] * M_arr[k][ch][m][c_i];
                    Lm_arr[k][b][j][c_i] = (int)(s % P);
                }
            }
        }

        int wrows = 0;
        for (int ri = 0; ri < r_rows; ri++) {
            for (int u = 0; u < dk1; u++) {
                int *row = &mat_buf[wrows * dk_next];
                memset(row, 0, dk_next * sizeof(int));
                int nz = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int coeff = rels[ri * 9 + 3 * a + b];
                        if (!coeff) continue;
                        for (int m = 0; m < dk; m++) {
                            int lv = Lm_arr[k - 1][b][u][m];
                            if (!lv) continue;
                            for (int c_i = 0; c_i < dk_next; c_i++) {
                                int mv = M_arr[k][a][m][c_i];
                                if (mv) {
                                    int v = (int)((row[c_i] + (int64_t)coeff * lv * mv) % P);
                                    if (v < 0) v += P;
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
        int wrk = rref_mod(mat_buf, wrows, dk_next, pivs);
        per_out[k - 1] = dk_next - wrk;
    }
    return max_L;
}

/* Search within a subset of allowed columns `cols_allowed[0..n_cols-1]`! */
int search_stratum(int p, const int *cols_allowed, int n_cols, int n_trials, int sa_steps,
                   int max_L, int min_death, int max_hits,
                   int *hits_L, int *hits_rels, int *hist_out) {
    init_mod(p);
    int rels[36], cand[36], open_out[20], per_out[20];
    int nhits = 0;

    for (int tr = 0; tr < n_trials; tr++) {
        memset(rels, 0, sizeof(rels));
        /* Pick 4 pivot columns from cols_allowed */
        int perm[9];
        for (int i = 0; i < n_cols; i++) perm[i] = cols_allowed[i];
        for (int i = n_cols - 1; i > 0; i--) {
            int j = xrnd() % (i + 1);
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++)
                if (perm[i] > perm[j]) { int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
        for (int i = 0; i < 4; i++) {
            rels[i * 9 + perm[i]] = 1;
            for (int j = 4; j < n_cols; j++) {
                if (xrnd() % 2 == 0) {
                    int m = xrnd() % 5;
                    int v = (m == 0) ? (int)(xrnd() % (p - 1) + 1) :
                            (m == 1) ? 1 : (m == 2) ? p - 1 : (m == 3) ? 2 : p - 2;
                    rels[i * 9 + perm[j]] = v;
                }
            }
        }
        int cur_sc = -10000;
        for (int st = 0; st < sa_steps; st++) {
            memcpy(cand, rels, sizeof(cand));
            if (st > 0) {
                int nmut = (xrnd() % 4 == 0) ? 2 : 1;
                for (int m = 0; m < nmut; m++) {
                    int ri = xrnd() % 4;
                    int ci = cols_allowed[xrnd() % n_cols];
                    int r5 = xrnd() % 6;
                    if (r5 <= 1) cand[ri * 9 + ci] = 0;
                    else if (r5 == 2) cand[ri * 9 + ci] = 1;
                    else if (r5 == 3) cand[ri * 9 + ci] = p - 1;
                    else if (r5 == 4) cand[ri * 9 + ci] = (xrnd() & 1) ? 2 : p - 2;
                    else cand[ri * 9 + ci] = xrnd() % p;
                }
            }
            int tmp[36], pv[9];
            memcpy(tmp, cand, sizeof(tmp));
            if (rref_mod(tmp, 4, 9, pv) != 4) continue;

            int ret = eval_per(cand, 4, p, max_L, open_out, per_out);
            if (ret < 0) continue;
            int death = max_L + 1;
            for (int idx = 0; idx < max_L - 1; idx++) {
                if (per_out[idx] == 0) { death = idx + 2; break; }
            }
            if (death <= max_L) {
                hist_out[death]++;
                if (death >= min_death && nhits < max_hits) {
                    hits_L[nhits] = death;
                    memcpy(&hits_rels[nhits * 36], cand, sizeof(cand));
                    nhits++;
                }
            }
            /* Smooth score: reward surviving up to higher L AND having small per_out at next L! */
            int sc;
            if (death <= max_L) {
                sc = death * 300;
            } else {
                /* Still alive at max_L! Reward small per_out[4] (L=6) or per_out[5] (L=7) */
                int min_hi = 999;
                for (int idx = 4; idx < max_L - 1; idx++)
                    if (per_out[idx] < min_hi) min_hi = per_out[idx];
                sc = 1550 - min_hi * 40;
            }
            if (sc >= cur_sc || (xrnd() % 8 == 0)) {
                memcpy(rels, cand, sizeof(cand));
                cur_sc = sc;
            }
        }
    }
    return nhits;
}

/* Test hQutritPer + 1 extra relation (sparse + random) */
int seed_from_hQutritPer(int p, int n_rand, int max_L, int *best_L_out, int *best_rels_out, int *hist_out) {
    init_mod(p);
    int base[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,p-1,0, 0,0,0,
        3,0,p-1, 0,p-1,0, 0,p-1,0
    };
    int rels[36], open_out[20], per_out[20];
    memcpy(rels, base, 27 * sizeof(int));
    int best_L = 0;

    /* Also test ALL 4th relations in the period-3 6-column subspace {0,2,3,4,7,8} + general 9-col! */
    int cols6[6] = {0, 2, 3, 4, 7, 8};
    for (int t = 0; t < n_rand; t++) {
        memset(&rels[27], 0, 9 * sizeof(int));
        if (t < n_rand / 2) {
            for (int k = 0; k < 6; k++)
                if (xrnd() % 2 == 0)
                    rels[27 + cols6[k]] = (xrnd() % 3 == 0) ? (int)(xrnd() % p) : ((xrnd() & 1) ? 1 : p - 1);
        } else {
            int nt = 1 + (xrnd() % 5);
            for (int k = 0; k < nt; k++)
                rels[27 + (xrnd() % 9)] = (xrnd() % 3 == 0) ? (int)(xrnd() % p) : ((xrnd() & 1) ? 1 : p - 1);
        }
        int tmp[36], pv[9];
        memcpy(tmp, rels, sizeof(tmp));
        if (rref_mod(tmp, 4, 9, pv) != 4) continue;
        int ret = eval_per(rels, 4, p, max_L, open_out, per_out);
        if (ret < 0) continue;
        int death = max_L + 1;
        for (int idx = 0; idx < max_L - 1; idx++) {
            if (per_out[idx] == 0) { death = idx + 2; break; }
        }
        if (death <= max_L) {
            hist_out[death]++;
            if (death > best_L) {
                best_L = death;
                memcpy(best_rels_out, rels, sizeof(rels));
            }
        }
    }
    *best_L_out = best_L;
    return best_L;
}
'''

c_path = os.path.join(WORKDIR, "rank4_per_v2.c")
so_path = os.path.join(WORKDIR, "rank4_per_v2.so")
with open(c_path, "w") as f:
    f.write(C_SRC)
subprocess.run(["gcc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path], check=True)
lib = ctypes.CDLL(so_path)

t0 = time.time()
open_out = (ctypes.c_int * 20)()
per_out = (ctypes.c_int * 20)()

# 0. Sanity check hQutritPer (rank 3 -> should die at L=11!)
hper = (ctypes.c_int * 27)(
    0,0,0, 0,0,0, 0,0,1,
    0,0,100, 1,100,0, 0,0,0,
    3,0,100, 0,100,0, 0,100,0
)
lib.eval_per(hper, 3, 101, 13, open_out, per_out)
print(f"[SANITY hQutritPer] open={[open_out[k] for k in range(13)]}", flush=True)
print(f"[SANITY hQutritPer] per ={[per_out[k] for k in range(12)]}", flush=True)

# 1. Seed from hQutritPer + 4th relation!
best_L = ctypes.c_int(0)
best_rels = (ctypes.c_int * 36)()
hist = (ctypes.c_int * 20)()
lib.seed_from_hQutritPer(101, 25000, 12, ctypes.byref(best_L), best_rels, hist)
print(f"\n[1. hQutritPer + 4th rel] best_L={best_L.value} dist={ {d: hist[d] for d in range(2, 13) if hist[d] > 0} }", flush=True)
if best_L.value >= 6:
    lib.eval_per(best_rels, 4, 101, 12, open_out, per_out)
    print(f"  open={[open_out[k] for k in range(12)]} per={[per_out[k] for k in range(11)]}", flush=True)
    for i in range(4):
        print("  ", [(best_rels[i*9+j] - 101 if best_rels[i*9+j] > 50 else best_rels[i*9+j]) for j in range(9)], flush=True)

# 2. Stratum searches!
strata = [
    ("Period-3 Gr(4,6)", [0, 2, 3, 4, 7, 8], 1200, 200),
    ("Period-2 Gr(4,7)", [0, 2, 4, 5, 6, 7, 8], 1200, 200),
    ("General  Gr(4,9) smooth-SA", [0, 1, 2, 3, 4, 5, 6, 7, 8], 1200, 250),
]
MAX_H = 30
for name, cols, n_tr, steps in strata:
    t1 = time.time()
    carr = (ctypes.c_int * len(cols))(*cols)
    hits_L = (ctypes.c_int * MAX_H)()
    hits_rels = (ctypes.c_int * (MAX_H * 36))()
    hist = (ctypes.c_int * 20)()
    nh = lib.search_stratum(101, carr, len(cols), n_tr, steps, 12, 6, MAX_H, hits_L, hits_rels, hist)
    dist = {d: hist[d] for d in range(2, 13) if hist[d] > 0}
    print(f"\n[2. {name}] ({time.time()-t1:.2f}s) hits(>=6)={nh} dist={dist}", flush=True)
    best_items = []
    for h in range(nh):
        r = [hits_rels[h*36+j] for j in range(36)]
        rows = [[(x - 101 if x > 50 else x) for x in r[i*9:(i+1)*9]] for i in range(4)]
        nnz = sum(1 for row in rows for x in row if x != 0)
        best_items.append((hits_L[h], nnz, rows))
    best_items.sort(key=lambda x: (-x[0], x[1]))
    seen = set()
    shown = 0
    for L, nnz, rows in best_items:
        key = tuple(tuple(row) for row in rows)
        if key in seen:
            continue
        seen.add(key)
        arr101 = (ctypes.c_int * 36)(*[(x % 101) for row in rows for x in row])
        lib.eval_per(arr101, 4, 101, 12, open_out, per_out)
        od101 = [open_out[k] for k in range(13)]
        pd101 = [per_out[k] for k in range(11)]
        arr61 = (ctypes.c_int * 36)(*[(x % 61) for row in rows for x in row])
        lib.eval_per(arr61, 4, 61, 12, open_out, per_out)
        pd61 = [per_out[k] for k in range(11)]
        print(f"  HIT L={L} nnz={nnz} lift_ok={pd101==pd61}: open={od101[:L+2]} per={pd101[:L+1]}", flush=True)
        for row in rows:
            print(f"    {row}", flush=True)
        shown += 1
        if shown >= 5:
            break

print(f"\nTotal elapsed: {time.time()-t0:.2f}s", flush=True)
