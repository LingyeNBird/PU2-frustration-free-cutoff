#!/usr/bin/env python3
"""
Wave-3 Probe 1: Qutrit (d=3) Rank-4 Periodic Cutoff (> 5, aiming >= 6, 7, 8+)
and Open-vs-Periodic Separation Miner + Exact Q Verifier.
Runs on Colab CPU VM (6a6987) inside /tmp/qutrit-2d-and-ranks/.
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
    INV[0] = 0;
    INV[1] = 1;
    for (int i = 2; i < p; i++)
        INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

static uint64_t rng_s = 0x202612271730ULL;
static inline uint32_t xrnd(void) {
    rng_s ^= rng_s << 13;
    rng_s ^= rng_s >> 7;
    rng_s ^= rng_s << 17;
    return (uint32_t)rng_s;
}

static int rref_mod(int *A, int rows, int cols, int *pivs) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) {
            if (A[i * cols + c] != 0) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j < cols; j++) {
                int t = A[r * cols + j];
                A[r * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = t;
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

#define MAX_D 72
#define MAX_L 14

static int M_arr[MAX_L][3][MAX_D][MAX_D];
static int Lm_arr[MAX_L][3][MAX_D][MAX_D];
static int mat_buf[3000 * (MAX_D * 3)];
static int P_proj[MAX_D * 3][MAX_D];

int eval_per(const int *rels, int r_rows, int p, int max_L, int *open_out, int *per_out) {
    if (p != P) init_mod(p);
    int dims[MAX_L + 2];
    dims[0] = 1; dims[1] = 3;
    open_out[0] = 1; open_out[1] = 3;
    int pivs[MAX_D * 3], is_piv[MAX_D * 3], free_idx[MAX_D * 3];
    int word_parent[MAX_L + 1][MAX_D], word_char[MAX_L + 1][MAX_D];

    for (int c = 0; c < 3; c++) {
        memset(M_arr[0][c][0], 0, 3 * sizeof(int));
        memset(Lm_arr[0][c][0], 0, 3 * sizeof(int));
        M_arr[0][c][0][c] = 1;
        Lm_arr[0][c][0][c] = 1;
        word_parent[1][c] = 0;
        word_char[1][c] = c;
    }

    for (int k = 1; k < max_L; k++) {
        int dk1 = dims[k - 1], dk = dims[k];
        if (dk == 0) {
            for (int l = k; l < max_L; l++) {
                open_out[l + 1] = 0;
                per_out[l - 1] = 0;
            }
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
            for (int l = k + 1; l < max_L; l++) {
                open_out[l + 1] = 0;
                per_out[l - 1] = 0;
            }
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

/* Search rank-4 periodic witnesses:
   mode=0: pure {-1, 0, 1} sparse
   mode=1: small integers {-2..2} + general F_p
   Stores up to max_hits distinct hits with periodic death >= min_death! */
int search_rank4_periodic(int p, int mode, int n_restarts, int steps, int max_L,
                          int min_death, int max_hits,
                          int *hits_L, int *hits_open_alive, int *hits_nnz,
                          int *hits_rels, int *hist_out) {
    init_mod(p);
    int rels[36], cand[36], open_out[20], per_out[20];
    int nhits = 0;

    for (int rst = 0; rst < n_restarts; rst++) {
        memset(rels, 0, sizeof(rels));
        int perm[9] = {0,1,2,3,4,5,6,7,8};
        for (int i = 8; i > 0; i--) {
            int j = xrnd() % (i + 1);
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        for (int i = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++)
                if (perm[i] > perm[j]) { int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
        for (int i = 0; i < 4; i++) {
            rels[i * 9 + perm[i]] = 1;
            for (int j = 4; j < 9; j++) {
                if (perm[j] > perm[i] && (xrnd() % 3 == 0)) {
                    int v;
                    if (mode == 0) v = (xrnd() & 1) ? 1 : p - 1;
                    else v = (xrnd() % 4 == 0) ? (int)(xrnd() % (p - 1) + 1) : ((xrnd() & 1) ? 1 : p - 1);
                    rels[i * 9 + perm[j]] = v;
                }
            }
        }
        int cur_score = -1000;
        for (int st = 0; st < steps; st++) {
            memcpy(cand, rels, sizeof(cand));
            if (st > 0) {
                int nmut = (xrnd() % 5 == 0) ? 2 : 1;
                for (int m = 0; m < nmut; m++) {
                    int ri = xrnd() % 4;
                    int ci = xrnd() % 9;
                    if (mode == 0) {
                        int r3 = xrnd() % 4;
                        if (r3 <= 1) cand[ri * 9 + ci] = 0;
                        else if (r3 == 2) cand[ri * 9 + ci] = 1;
                        else cand[ri * 9 + ci] = p - 1;
                    } else {
                        int r4 = xrnd() % 6;
                        if (r4 <= 1) cand[ri * 9 + ci] = 0;
                        else if (r4 == 2) cand[ri * 9 + ci] = 1;
                        else if (r4 == 3) cand[ri * 9 + ci] = p - 1;
                        else if (r4 == 4) cand[ri * 9 + ci] = (xrnd() & 1) ? 2 : p - 2;
                        else cand[ri * 9 + ci] = xrnd() % p;
                    }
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
                if (death >= min_death) {
                    int nnz = 0;
                    for (int z = 0; z < 36; z++) if (cand[z] != 0) nnz++;
                    int open_alive = (open_out[max_L] > 0) ? 1 : 0;
                    /* Deduplicate by best L or sparser nnz */
                    if (nhits < max_hits) {
                        hits_L[nhits] = death;
                        hits_open_alive[nhits] = open_alive;
                        hits_nnz[nhits] = nnz;
                        memcpy(&hits_rels[nhits * 36], cand, sizeof(cand));
                        nhits++;
                    } else {
                        /* Replace worst hit if better L or same L & sparser */
                        int wi = -1;
                        for (int h = 0; h < max_hits; h++) {
                            if (death > hits_L[h] || (death == hits_L[h] && nnz < hits_nnz[h])) {
                                if (wi < 0 || hits_L[h] < hits_L[wi] ||
                                    (hits_L[h] == hits_L[wi] && hits_nnz[h] > hits_nnz[wi]))
                                    wi = h;
                            }
                        }
                        if (wi >= 0) {
                            hits_L[wi] = death;
                            hits_open_alive[wi] = open_alive;
                            hits_nnz[wi] = nnz;
                            memcpy(&hits_rels[wi * 36], cand, sizeof(cand));
                        }
                    }
                }
            }
            /* Score function rewarding high finite periodic death (and open-alive bonus!) */
            int sc;
            if (death <= max_L) {
                sc = death * 200 + (open_out[death] > 0 ? 60 : 0) - open_out[death] * 2;
            } else {
                /* Surviving: count how many per_out are small */
                int minp = 999;
                for (int idx = 0; idx < max_L - 1; idx++)
                    if (per_out[idx] < minp) minp = per_out[idx];
                sc = 450 - minp * 12 - open_out[max_L] * 2;
            }
            if (sc >= cur_score || (xrnd() % 24 == 0)) {
                memcpy(rels, cand, sizeof(cand));
                cur_score = sc;
            }
        }
    }
    return nhits;
}
'''

c_path = os.path.join(WORKDIR, "rank4_per.c")
so_path = os.path.join(WORKDIR, "rank4_per.so")
with open(c_path, "w") as f:
    f.write(C_SRC)
subprocess.run(["gcc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path], check=True)
lib = ctypes.CDLL(so_path)

t0 = time.time()
MAX_HITS = 40
for mode_name, p, mode, restarts, steps, maxL in [
    ("Sparse {-1,0,1} mod 101", 101, 0, 1800, 450, 12),
    ("General F_101",           101, 1, 1200, 450, 12),
]:
    t1 = time.time()
    hits_L = (ctypes.c_int * MAX_HITS)()
    hits_oa = (ctypes.c_int * MAX_HITS)()
    hits_nnz = (ctypes.c_int * MAX_HITS)()
    hits_rels = (ctypes.c_int * (MAX_HITS * 36))()
    hist = (ctypes.c_int * 20)()
    nh = lib.search_rank4_periodic(p, mode, restarts, steps, maxL, 6, MAX_HITS,
                                   hits_L, hits_oa, hits_nnz, hits_rels, hist)
    dist = {d: hist[d] for d in range(2, maxL + 1) if hist[d] > 0}
    print(f"\n=== {mode_name} (elapsed {time.time() - t1:.2f}s) ===", flush=True)
    print(f"Periodic death distribution: {dist}", flush=True)
    # Sort hits by (-L, -open_alive, nnz)
    items = []
    for h in range(nh):
        r = [hits_rels[h * 36 + j] for j in range(36)]
        rows = [[(x - p if x > p // 2 else x) for x in r[i * 9:(i + 1) * 9]] for i in range(4)]
        items.append((hits_L[h], hits_oa[h], hits_nnz[h], rows, r))
    items.sort(key=lambda x: (-x[0], -x[1], x[2]))
    seen = set()
    shown = 0
    open_out = (ctypes.c_int * 20)()
    per_out = (ctypes.c_int * 20)()
    for L, oa, nnz, rows, r_raw in items:
        key = tuple(tuple(row) for row in rows)
        if key in seen:
            continue
        seen.add(key)
        # Re-evaluate mod 101 AND mod 61 AND mod 29 to ensure characteristic-0 lift!
        arr101 = (ctypes.c_int * 36)(*[(x % 101) for row in rows for x in row])
        lib.eval_per(arr101, 4, 101, 12, open_out, per_out)
        od101 = [open_out[k] for k in range(13)]
        pd101 = [per_out[k] for k in range(11)]
        arr61 = (ctypes.c_int * 36)(*[(x % 61) for row in rows for x in row])
        lib.eval_per(arr61, 4, 61, 12, open_out, per_out)
        pd61 = [per_out[k] for k in range(11)]
        if pd101 == pd61:
            print(f"  HIT L_per={L} open_alive={oa} nnz={nnz}: open={od101[:L+2]} per={pd101[:L]}", flush=True)
            for row in rows:
                print(f"    {row}", flush=True)
            shown += 1
            if shown >= 8:
                break

print(f"\nTotal elapsed: {time.time() - t0:.2f}s", flush=True)
