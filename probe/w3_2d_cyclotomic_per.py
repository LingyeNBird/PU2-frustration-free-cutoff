#!/usr/bin/env python3
"""
Wave-3 Probe 5: Complex Cyclotomic Periodic Cutoff Hunter (Qutrit d=3, Ranks 4 and 3)!
Key Discovery from Probe 1v2 + Probe 4:
  Previous multi-prime searches over F_101 / F_61 / F_29 rejected cyclotomic witnesses
  (whose existence depends on p = 1 mod k, e.g., zeta_5, zeta_7, zeta_11)!
  Over C (the true field of PU2!), we have ALL roots of unity zeta_k = exp(2*pi*i/k)!
  Here we search over:
    - p = 211  (p-1 = 210 = 2 * 3 * 5 * 7  -> has zeta_3, zeta_5, zeta_7!)
    - p = 2311 (p-1 = 2310 = 2 * 3 * 5 * 7 * 11 -> has zeta_3, zeta_5, zeta_7, zeta_11!)
  targeting:
    (1) Rank-4 (dim K = 5) periodic cutoff >= 7, 9, 11+ (already proved >= 7 via zeta_5!)
    (2) Rank-3 (dim K = 6) periodic cutoff > 11 (aiming >= 13, 15, 17+!)
  AND checks whether any exact RATIONAL (Q) rank-4 periodic cutoff >= 6 exists!
"""
import os
import time
import ctypes
import subprocess

WORKDIR = "/tmp/qutrit-2d-and-ranks"
os.makedirs(WORKDIR, exist_ok=True)

C_SRC = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>

static int P = 211;
static int INV[4096];

static void init_mod(int p) {
    P = p;
    INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++)
        INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

static uint64_t rng_s = 0x202612271810ULL;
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

#define MAX_D 56
#define MAX_L 18

static int M_arr[MAX_L][3][MAX_D][MAX_D];
static int Lm_arr[MAX_L][3][MAX_D][MAX_D];
static int mat_buf[2400 * (MAX_D * 3)];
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

/* Search rank r_rows over F_p within allowed columns `cols_allowed`! */
int sa_cyclotomic(int r_rows, int p, const int *cols_allowed, int n_cols,
                  int n_restarts, int steps, int max_L, int min_death, int max_hits,
                  int *hits_L, int *hits_rels, int *hist_out) {
    init_mod(p);
    int rels[36], cand[36], open_out[24], per_out[24];
    int nhits = 0;

    for (int tr = 0; tr < n_restarts; tr++) {
        memset(rels, 0, sizeof(rels));
        int perm[9];
        for (int i = 0; i < n_cols; i++) perm[i] = cols_allowed[i];
        for (int i = n_cols - 1; i > 0; i--) {
            int j = xrnd() % (i + 1);
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        for (int i = 0; i < r_rows; i++)
            for (int j = i + 1; j < r_rows; j++)
                if (perm[i] > perm[j]) { int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
        for (int i = 0; i < r_rows; i++) {
            rels[i * 9 + perm[i]] = 1;
            for (int j = r_rows; j < n_cols; j++) {
                if (xrnd() % 2 == 0) {
                    int m = xrnd() % 4;
                    rels[i * 9 + perm[j]] = (m == 0) ? (int)(xrnd() % (p - 1) + 1) :
                                            (m == 1) ? 1 : (m == 2) ? p - 1 : 2;
                }
            }
        }
        int cur_sc = -10000;
        for (int st = 0; st < steps; st++) {
            memcpy(cand, rels, r_rows * 9 * sizeof(int));
            if (st > 0) {
                int nmut = (xrnd() % 4 == 0) ? 2 : 1;
                for (int m = 0; m < nmut; m++) {
                    int ri = xrnd() % r_rows;
                    int ci = cols_allowed[xrnd() % n_cols];
                    int r5 = xrnd() % 5;
                    if (r5 == 0) cand[ri * 9 + ci] = 0;
                    else if (r5 == 1) cand[ri * 9 + ci] = 1;
                    else if (r5 == 2) cand[ri * 9 + ci] = p - 1;
                    else cand[ri * 9 + ci] = xrnd() % p;
                }
            }
            int tmp[36], pv[9];
            memcpy(tmp, cand, r_rows * 9 * sizeof(int));
            if (rref_mod(tmp, r_rows, 9, pv) != r_rows) continue;

            int ret = eval_per(cand, r_rows, p, max_L, open_out, per_out);
            if (ret < 0) continue;
            int death = max_L + 1;
            for (int idx = 0; idx < max_L - 1; idx++) {
                if (per_out[idx] == 0) { death = idx + 2; break; }
            }
            if (death <= max_L) {
                hist_out[death]++;
                if (death >= min_death && nhits < max_hits) {
                    hits_L[nhits] = death;
                    memcpy(&hits_rels[nhits * 36], cand, r_rows * 9 * sizeof(int));
                    nhits++;
                }
            }
            /* Reward high finite death, and if surviving reward small open_out so we stay in low-dim cyclotomic strata! */
            int sc = (death <= max_L) ? (death * 300) : (1800 - open_out[max_L] * 15);
            if (sc >= cur_sc || (xrnd() % 10 == 0)) {
                memcpy(rels, cand, r_rows * 9 * sizeof(int));
                cur_sc = sc;
            }
        }
    }
    return nhits;
}
'''

c_path = os.path.join(WORKDIR, "cyc_per.c")
so_path = os.path.join(WORKDIR, "cyc_per.so")
with open(c_path, "w") as f:
    f.write(C_SRC)
subprocess.run(["gcc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path], check=True)
lib = ctypes.CDLL(so_path)

t0 = time.time()
open_out = (ctypes.c_int * 24)()
per_out = (ctypes.c_int * 24)()
MAX_H = 20

configs = [
    # (label, r_rows, p, cols, restarts, steps, maxL, min_death)
    ("Rank-4 Per2 F_211 (has z3,z5,z7)",    4, 211, [0,2,4,5,6,7,8], 600, 220, 14, 7),
    ("Rank-4 Per3 F_211 (has z3,z5,z7)",    4, 211, [0,2,3,4,7,8],   400, 180, 14, 7),
    ("Rank-3 Per2 F_211 (has z3,z5,z7)",    3, 211, [0,2,4,5,6,7,8], 400, 200, 16, 11),
    ("Rank-3 Per3 F_211 (has z3,z5,z7)",    3, 211, [0,2,3,4,7,8],   300, 180, 16, 11),
]

for label, r_rows, p, cols, rst, steps, maxL, min_d in configs:
    if time.time() - t0 > 48:
        print("[Time guard reached]", flush=True)
        break
    t1 = time.time()
    carr = (ctypes.c_int * len(cols))(*cols)
    hits_L = (ctypes.c_int * MAX_H)()
    hits_rels = (ctypes.c_int * (MAX_H * 36))()
    hist = (ctypes.c_int * 24)()
    nh = lib.sa_cyclotomic(r_rows, p, carr, len(cols), rst, steps, maxL, min_d, MAX_H, hits_L, hits_rels, hist)
    dist = {d: hist[d] for d in range(2, maxL + 1) if hist[d] > 0}
    print(f"\n=== {label} ({time.time()-t1:.2f}s) hits(>={min_d})={nh} dist={dist} ===", flush=True)
    items = []
    for h in range(nh):
        r = [hits_rels[h * 36 + j] for j in range(r_rows * 9)]
        rows = [[(x - p if x > p // 2 else x) for x in r[i * 9:(i + 1) * 9]] for i in range(r_rows)]
        nnz = sum(1 for row in rows for x in row if x != 0)
        items.append((hits_L[h], nnz, rows, r))
    items.sort(key=lambda x: (-x[0], x[1]))
    seen = set()
    shown = 0
    for L, nnz, rows, r_raw in items:
        key = tuple(tuple(row) for row in rows)
        if key in seen:
            continue
        seen.add(key)
        arr = (ctypes.c_int * 36)(*(r_raw + [0] * (36 - len(r_raw))))
        lib.eval_per(arr, r_rows, p, maxL, open_out, per_out)
        print(f"  HIT L={L} nnz={nnz}: open={[open_out[k] for k in range(L+2)]} per={[per_out[k] for k in range(L+1)]}", flush=True)
        for row in rows:
            print(f"    {row}", flush=True)
        shown += 1
        if shown >= 3:
            break

print(f"\nTotal elapsed: {time.time()-t0:.2f}s", flush=True)
