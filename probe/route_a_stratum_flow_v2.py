#!/usr/bin/env python3
"""
Route A — Target A2 (v2):
  1. Fast C Line-Sweep Determinantal Stratum Climber over F_p for 1D Open d=3 (target: death > 14, ideally >= 18!)
  2. Fast C Exact 1D Periodic Engine + Line-Sweep Climber over F_p for d=3 (target: periodic death > 11!)
  3. Continuous Complex SVD Determinantal Stratum Flow (SciPy/NumPy) + Exact Rational/Algebraic Snapper (SymPy/mpmath)
  4. Exact Rational / Number-Field Verification of any new record found!
"""
import os
import sys
import time
import json
import subprocess
import numpy as np

C_ENGINE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P = 101;
static int INV[65536];

static void init_mod(int p) {
    P = p;
    INV[0] = 0;
    INV[1] = 1;
    for (int i = 2; i < p; i++) {
        INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
    }
}

static uint64_t rng_state = 202612271045ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }

#define MAX_L 50
#define MAX_DIM 72
#define MAX_COLS (MAX_DIM * 3)

/* Right-multiplication matrices: R_mat[a][u][j] for degree k-1 -> k (u < d_{k-1}, j < d_k) */
static int R_prev[3][MAX_DIM][MAX_DIM];
static int R_cur[3][MAX_DIM][MAX_DIM];
/* Left-multiplication matrices (for periodic): L_prev[b][u][j], L_cur[b][u][j] */
static int L_prev[3][MAX_DIM][MAX_DIM];
static int L_cur[3][MAX_DIM][MAX_DIM];
/* Basis provenance: basis element u of B_{k-1} is B_{k-2}[prev_v[u]] * e_{prev_c[u]} */
static int prev_v[MAX_DIM], prev_c[MAX_DIM];
static int cur_v[MAX_DIM], cur_c[MAX_DIM];

static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS];
static int row_buf[MAX_COLS];

/* Wrap-around elimination workspace (width <= MAX_DIM) */
static int per_piv[MAX_DIM][MAX_DIM];
static uint8_t per_has_piv[MAX_DIM];
static int per_row[MAX_DIM];
static int tmp_lr[3][3][MAX_DIM];

/* Compute exact rank of r x 9 relation matrix R mod P */
static int rank_R(int r, const int *R) {
    int M[9][9];
    for (int i = 0; i < r; i++)
        for (int j = 0; j < 9; j++) {
            int v = R[i * 9 + j] % P;
            if (v < 0) v += P;
            M[i][j] = v;
        }
    int rk = 0;
    for (int c = 0; c < 9 && rk < r; c++) {
        int f = -1;
        for (int i = rk; i < r; i++) if (M[i][c]) { f = i; break; }
        if (f < 0) continue;
        for (int j = 0; j < 9; j++) { int t = M[rk][j]; M[rk][j] = M[f][j]; M[f][j] = t; }
        int inv = INV[M[rk][c]];
        for (int j = 0; j < 9; j++) M[rk][j] = (int)((int64_t)M[rk][j] * inv % P);
        for (int i = 0; i < r; i++) if (i != rk && M[i][c]) {
            int fac = M[i][c];
            for (int j = 0; j < 9; j++) {
                int nv = (int)((M[i][j] - (int64_t)fac * M[rk][j]) % P);
                if (nv < 0) nv += P;
                M[i][j] = nv;
            }
        }
        rk++;
    }
    return rk;
}

/* Put r x 9 matrix R into canonical RREF mod P; returns rank */
static int rref_R(int r, int *R) {
    for (int i = 0; i < r * 9; i++) {
        int v = R[i] % P;
        if (v < 0) v += P;
        R[i] = v;
    }
    int rk = 0;
    for (int c = 0; c < 9 && rk < r; c++) {
        int f = -1;
        for (int i = rk; i < r; i++) if (R[i * 9 + c]) { f = i; break; }
        if (f < 0) continue;
        for (int j = 0; j < 9; j++) { int t = R[rk * 9 + j]; R[rk * 9 + j] = R[f * 9 + j]; R[f * 9 + j] = t; }
        int inv = INV[R[rk * 9 + c]];
        for (int j = 0; j < 9; j++) R[rk * 9 + j] = (int)((int64_t)R[rk * 9 + j] * inv % P);
        for (int i = 0; i < r; i++) if (i != rk && R[i * 9 + c]) {
            int fac = R[i * 9 + c];
            for (int j = 0; j < 9; j++) {
                int nv = (int)((R[i * 9 + j] - (int64_t)fac * R[rk * 9 + j]) % P);
                if (nv < 0) nv += P;
                R[i * 9 + j] = nv;
            }
        }
        rk++;
    }
    return rk;
}

/* Fast 1D open Hilbert series for d = 3, r relations (r x 9) mod P.
   Returns:
     L >= 2 if dim A_L == 0 (first death),
     -1 if survives to maxL,
     -2 if dim exceeds max_dim. */
static int hilbert_open_d3(int r, const int *R, int maxL, int max_dim, int *dims) {
    dims[0] = 1;
    dims[1] = 3;
    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++)
            R_prev[a][0][j] = (a == j) ? 1 : 0;

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = dims[L - 2];
        int dim_l1 = dims[L - 1];
        int n = dim_l1 * 3;
        if (n > MAX_COLS) return -2;
        memset(has_piv, 0, n);
        int n_pivs = 0;

        for (int u = 0; u < dim_l2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * 9;
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < 3; a++) {
                    const int *ma_u = R_prev[a][u];
                    for (int b = 0; b < 3; b++) {
                        int c = vec[a * 3 + b];
                        if (!c) continue;
                        for (int i = 0; i < dim_l1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * 3 + b;
                            row_buf[col] = (int)((row_buf[col] + (int64_t)c * v) % P);
                            any = 1;
                        }
                    }
                }
                if (!any) continue;
                for (int col = 0; col < n; col++) {
                    int val = row_buf[col];
                    if (!val) continue;
                    if (has_piv[col]) {
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) {
                            int pv = prow[c2];
                            if (pv) {
                                int nv = (int)((row_buf[c2] - (int64_t)val * pv) % P);
                                if (nv < 0) nv += P;
                                row_buf[c2] = nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++)
                            prow[c2] = (int)((int64_t)row_buf[c2] * inv % P);
                        has_piv[col] = 1;
                        n_pivs++;
                        break;
                    }
                }
            }
        }
        int dim_l = n - n_pivs;
        dims[L] = dim_l;
        if (dim_l == 0) return L;
        if (dim_l > max_dim) return -2;
        if (L == maxL) return -1;

        for (int pcol = n - 1; pcol >= 0; pcol--) {
            if (!has_piv[pcol]) continue;
            int *prow = piv_row[pcol];
            for (int other = pcol + 1; other < n; other++) {
                int f = prow[other];
                if (!f || !has_piv[other]) continue;
                prow[other] = 0;
                int *orow = piv_row[other];
                for (int c2 = other + 1; c2 < n; c2++) {
                    int ov = orow[c2];
                    if (ov) {
                        int nv = (int)((prow[c2] - (int64_t)f * ov) % P);
                        if (nv < 0) nv += P;
                        prow[c2] = nv;
                    }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has_piv[c] ? -1 : cnt++;
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++)
                memset(R_cur[a][i], 0, dim_l * sizeof(int));
        for (int i = 0; i < dim_l1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) {
                    R_cur[c][i][np_idx[col]] = 1;
                } else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0)
                            R_cur[c][i][np_idx[k]] = P - v;
                    }
                }
            }
        }
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++)
                memcpy(R_prev[a][i], R_cur[a][i], dim_l * sizeof(int));
    }
    return -1;
}

/* Exact 1D Periodic ground-space dimensions for d = 3, r relations mod P!
   Computes open_dims[0..L] and per_dims[2..L].
   Returns:
     smallest L in [2..maxL] with per_dims[L] == 0,
     -1 if per_dims[L] > 0 for all 2 <= L <= maxL,
     -2 if open_dims[L] > max_dim before per_dims hits 0. */
static int hilbert_periodic_d3(int r, const int *R, int maxL, int max_dim, int *open_dims, int *per_dims) {
    open_dims[0] = 1;
    open_dims[1] = 3;
    per_dims[0] = 1;
    per_dims[1] = 3;
    for (int a = 0; a < 3; a++) {
        for (int j = 0; j < 3; j++) {
            R_prev[a][0][j] = (a == j) ? 1 : 0;
            L_prev[a][0][j] = (a == j) ? 1 : 0;
        }
    }
    for (int u = 0; u < 3; u++) {
        prev_v[u] = 0;
        prev_c[u] = u;
    }

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = open_dims[L - 2];
        int dim_l1 = open_dims[L - 1];
        int n = dim_l1 * 3;
        if (n > MAX_COLS) return -2;
        memset(has_piv, 0, n);
        int n_pivs = 0;

        for (int u = 0; u < dim_l2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * 9;
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < 3; a++) {
                    const int *ma_u = R_prev[a][u];
                    for (int b = 0; b < 3; b++) {
                        int c = vec[a * 3 + b];
                        if (!c) continue;
                        for (int i = 0; i < dim_l1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * 3 + b;
                            row_buf[col] = (int)((row_buf[col] + (int64_t)c * v) % P);
                            any = 1;
                        }
                    }
                }
                if (!any) continue;
                for (int col = 0; col < n; col++) {
                    int val = row_buf[col];
                    if (!val) continue;
                    if (has_piv[col]) {
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) {
                            int pv = prow[c2];
                            if (pv) {
                                int nv = (int)((row_buf[c2] - (int64_t)val * pv) % P);
                                if (nv < 0) nv += P;
                                row_buf[c2] = nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++)
                            prow[c2] = (int)((int64_t)row_buf[c2] * inv % P);
                        has_piv[col] = 1;
                        n_pivs++;
                        break;
                    }
                }
            }
        }
        int dim_l = n - n_pivs;
        open_dims[L] = dim_l;
        if (dim_l == 0) {
            per_dims[L] = 0;
            return L;
        }
        if (dim_l > max_dim) return -2;

        /* Back-substitute pivots */
        for (int pcol = n - 1; pcol >= 0; pcol--) {
            if (!has_piv[pcol]) continue;
            int *prow = piv_row[pcol];
            for (int other = pcol + 1; other < n; other++) {
                int f = prow[other];
                if (!f || !has_piv[other]) continue;
                prow[other] = 0;
                int *orow = piv_row[other];
                for (int c2 = other + 1; c2 < n; c2++) {
                    int ov = orow[c2];
                    if (ov) {
                        int nv = (int)((prow[c2] - (int64_t)f * ov) % P);
                        if (nv < 0) nv += P;
                        prow[c2] = nv;
                    }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) {
            if (has_piv[c]) {
                np_idx[c] = -1;
            } else {
                np_idx[c] = cnt;
                cur_v[cnt] = c / 3;
                cur_c[cnt] = c % 3;
                cnt++;
            }
        }
        /* Build R_cur[a][i][j] (dim_l1 x dim_l) */
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++)
                memset(R_cur[a][i], 0, dim_l * sizeof(int));
        for (int i = 0; i < dim_l1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) {
                    R_cur[c][i][np_idx[col]] = 1;
                } else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0)
                            R_cur[c][i][np_idx[k]] = P - v;
                    }
                }
            }
        }

        /* Compute periodic wrap-around rank at length L:
           For each w < dim_l2:
             [e_b * w * e_a]_{A_L} = L_prev[b][w] * R_cur[a] (in F_P^{dim_l})
           Wrap-around relation (rho, w):
             sum_{a,b} R[rho, 3*a + b] * [e_b * w * e_a]_{A_L} = 0 */
        memset(per_has_piv, 0, dim_l);
        int per_pivs = 0;
        for (int w = 0; w < dim_l2 && per_pivs < dim_l; w++) {
            for (int b = 0; b < 3; b++) {
                const int *lb_w = L_prev[b][w];
                for (int a = 0; a < 3; a++) {
                    int *dst = tmp_lr[a][b];
                    memset(dst, 0, dim_l * sizeof(int));
                    for (int i = 0; i < dim_l1; i++) {
                        int v = lb_w[i];
                        if (!v) continue;
                        const int *ra_i = R_cur[a][i];
                        for (int j = 0; j < dim_l; j++) {
                            int rv = ra_i[j];
                            if (rv) dst[j] = (int)((dst[j] + (int64_t)v * rv) % P);
                        }
                    }
                }
            }
            for (int ri = 0; ri < r && per_pivs < dim_l; ri++) {
                const int *vec = R + ri * 9;
                memset(per_row, 0, dim_l * sizeof(int));
                int any = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int c = vec[a * 3 + b];
                        if (!c) continue;
                        const int *src = tmp_lr[a][b];
                        for (int j = 0; j < dim_l; j++) {
                            if (src[j]) {
                                per_row[j] = (int)((per_row[j] + (int64_t)c * src[j]) % P);
                                any = 1;
                            }
                        }
                    }
                }
                if (!any) continue;
                for (int col = 0; col < dim_l; col++) {
                    int val = per_row[col];
                    if (!val) continue;
                    if (per_has_piv[col]) {
                        int *prow = per_piv[col];
                        for (int c2 = col; c2 < dim_l; c2++) {
                            int pv = prow[c2];
                            if (pv) {
                                int nv = (int)((per_row[c2] - (int64_t)val * pv) % P);
                                if (nv < 0) nv += P;
                                per_row[c2] = nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = per_piv[col];
                        for (int c2 = col; c2 < dim_l; c2++)
                            prow[c2] = (int)((int64_t)per_row[c2] * inv % P);
                        per_has_piv[col] = 1;
                        per_pivs++;
                        break;
                    }
                }
            }
        }
        int pdim = dim_l - per_pivs;
        per_dims[L] = pdim;
        if (pdim == 0) return L;
        if (L == maxL) return -1;

        /* Update L_cur[b][u][j] = L_prev[b][prev_v[u]] * R_cur[prev_c[u]] */
        for (int b = 0; b < 3; b++) {
            for (int u = 0; u < dim_l1; u++) {
                int v_u = prev_v[u];
                int c_u = prev_c[u];
                const int *lb_vu = L_prev[b][v_u];
                int *dst = L_cur[b][u];
                memset(dst, 0, dim_l * sizeof(int));
                for (int i = 0; i < dim_l1; i++) {
                    int lv = lb_vu[i];
                    if (!lv) continue;
                    const int *rc_i = R_cur[c_u][i];
                    for (int j = 0; j < dim_l; j++) {
                        int rv = rc_i[j];
                        if (rv) dst[j] = (int)((dst[j] + (int64_t)lv * rv) % P);
                    }
                }
            }
        }
        for (int a = 0; a < 3; a++) {
            for (int i = 0; i < dim_l1; i++) {
                memcpy(R_prev[a][i], R_cur[a][i], dim_l * sizeof(int));
                memcpy(L_prev[a][i], L_cur[a][i], dim_l * sizeof(int));
            }
        }
        memcpy(prev_v, cur_v, dim_l * sizeof(int));
        memcpy(prev_c, cur_c, dim_l * sizeof(int));
    }
    return -1;
}

static void print_R(const char *tag, int p, int r, const int *R, int L, const int *dims, const int *pdims) {
    int Rc[36];
    memcpy(Rc, R, r * 9 * sizeof(int));
    rref_R(r, Rc);
    printf("%s p=%d r=%d L=%d R=[", tag, p, r, L);
    for (int i = 0; i < r; i++) {
        if (i) printf(";");
        for (int j = 0; j < 9; j++) {
            if (j) printf(",");
            printf("%d", Rc[i * 9 + j]);
        }
    }
    printf("] open=[");
    int lim = (L > 0 && L < MAX_L) ? L : 16;
    for (int k = 0; k <= lim; k++) printf("%s%d", k ? "," : "", dims[k]);
    printf("]");
    if (pdims) {
        printf(" per=[");
        for (int k = 2; k <= lim; k++) printf("%s%d", k > 2 ? "," : "", pdims[k]);
        printf("]");
    }
    printf("\n");
    fflush(stdout);
}

/* Self-test known records */
static void self_test(void) {
    init_mod(101);
    /* hQutritOpen: zz, yx-xz, xx-xy-xz-yy-zy */
    int R_open[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,100, 1,0,0, 0,0,0,
        1,100,100, 0,100,0, 0,100,0
    };
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    int Lo = hilbert_open_d3(3, R_open, 25, 64, dims);
    printf("SELFTEST_OPEN p=101 L=%d (expect 14) dims=", Lo);
    for (int k = 0; k <= (Lo > 0 ? Lo : 15); k++) printf("%s%d", k ? "," : "", dims[k]);
    printf("\n");

    /* hQutritPer: zz, yx-xz-yy, 3xx-xz-yy-zy */
    int R_per[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,100, 1,100,0, 0,0,0,
        3,0,100, 0,100,0, 0,100,0
    };
    int Lp = hilbert_periodic_d3(3, R_per, 20, 64, dims, pdims);
    printf("SELFTEST_PER p=101 L=%d (expect 11) open=", Lp);
    for (int k = 0; k <= (Lp > 0 ? Lp : 15); k++) printf("%s%d", k ? "," : "", dims[k]);
    printf(" per=");
    for (int k = 2; k <= (Lp > 0 ? Lp : 15); k++) printf("%s%d", k > 2 ? "," : "", pdims[k]);
    printf("\n");
    fflush(stdout);
}

/* Line-sweep climber for 1D OPEN d=3 rank 3 over F_p */
static void search_open_linesweep(int p, int n_restarts, int sweeps_per_restart, int maxL, int max_dim) {
    init_mod(p);
    int best_L = 0;
    int best_R[27];
    int dims[MAX_L + 1], best_dims[MAX_L + 1];

    /* Known seed: hQutritOpen mod p */
    int R_seed_open[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,0,0, 0,0,0,
        1,p-1,p-1, 0,p-1,0, 0,p-1,0
    };
    /* Known seed: hQutritPer mod p */
    int R_seed_per[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,p-1,0, 0,0,0,
        3%p,0,p-1, 0,p-1,0, 0,p-1,0
    };
    /* AS-regular / commutative seed: xy-yx, yz-zy, zx-xz */
    int R_seed_comm[27] = {
        0,1,0, p-1,0,0, 0,0,0,
        0,0,0, 0,0,1, 0,p-1,0,
        0,0,p-1, 0,0,0, 1,0,0
    };

    /* Phase A: Exhaustive 1-entry and 2-entry line sweeps around hQutritOpen! */
    int R_cur_s[27], R_try[27];
    memcpy(R_cur_s, R_seed_open, sizeof(R_cur_s));
    int L0 = hilbert_open_d3(3, R_cur_s, maxL, max_dim, dims);
    if (L0 > best_L) { best_L = L0; memcpy(best_R, R_cur_s, sizeof(best_R)); memcpy(best_dims, dims, sizeof(best_dims)); }

    for (int pos = 0; pos < 27; pos++) {
        memcpy(R_try, R_seed_open, sizeof(R_try));
        for (int t = 0; t < p; t++) {
            R_try[pos] = t;
            if (rank_R(3, R_try) < 3) continue;
            int L = hilbert_open_d3(3, R_try, maxL, max_dim, dims);
            if (L >= 15) {
                print_R("HIT_OPEN_1STEP", p, 3, R_try, L, dims, NULL);
            }
            if (L > best_L) { best_L = L; memcpy(best_R, R_try, sizeof(best_R)); memcpy(best_dims, dims, sizeof(best_dims)); }
        }
    }

    /* Phase B: Multi-restart Line-Sweep Determinantal Stratum Climber */
    for (int rs = 0; rs < n_restarts; rs++) {
        int cur[27];
        if (rs == 0) {
            memcpy(cur, R_seed_open, sizeof(cur));
        } else if (rs == 1) {
            memcpy(cur, R_seed_per, sizeof(cur));
            /* Small perturbation to break infinite tail */
            cur[rand_mod(27)] = rand_mod(p);
        } else if (rs == 2) {
            memcpy(cur, R_seed_comm, sizeof(cur));
            cur[rand_mod(27)] = rand_mod(p);
            cur[rand_mod(27)] = rand_mod(p);
        } else if (rs % 4 == 0) {
            /* Start from hQutritOpen + 2 random mutations */
            memcpy(cur, R_seed_open, sizeof(cur));
            for (int k = 0; k < 2; k++) cur[rand_mod(27)] = rand_mod(p);
        } else if (rs % 4 == 1) {
            /* Family A: r0 = zz (guaranteed d3 >= 10), random r1, r2 */
            memset(cur, 0, sizeof(cur));
            cur[8] = 1;
            for (int i = 9; i < 27; i++) cur[i] = (rand_mod(3) == 0) ? rand_mod(p) : 0;
            if (rank_R(3, cur) < 3) { for (int i = 9; i < 27; i++) cur[i] = rand_mod(p); }
        } else if (rs % 4 == 2) {
            /* Family C: r0 = zz, r1 = yx - c*xz + sparse, r2 = random */
            memset(cur, 0, sizeof(cur));
            cur[8] = 1;
            cur[9 + 3] = 1; cur[9 + 2] = (p - 1 - rand_mod(3) + p) % p;
            if (rand_mod(2)) cur[9 + rand_mod(9)] = rand_mod(p);
            for (int i = 18; i < 27; i++) cur[i] = rand_mod(p);
        } else {
            /* Completely general random rank-3 subspace */
            for (int i = 0; i < 27; i++) cur[i] = rand_mod(p);
        }

        int cur_L = hilbert_open_d3(3, cur, maxL, max_dim, dims);
        int cur_score = (cur_L > 0) ? cur_L * 1000 + dims[cur_L - 1] * 10 : (cur_L == -1 ? 4000 : 1000);

        for (int sw = 0; sw < sweeps_per_restart; sw++) {
            int delta[27];
            memset(delta, 0, sizeof(delta));
            int mode = rand_mod(5);
            if (mode == 0) {
                /* 1-entry line */
                delta[rand_mod(27)] = 1;
            } else if (mode == 1) {
                /* 2-entry line */
                delta[rand_mod(27)] = 1;
                delta[rand_mod(27)] = 1 + rand_mod(p - 1);
            } else if (mode == 2) {
                /* Single-row dense line (keep other 2 rows intact!) */
                int row = (rand_mod(3) == 0) ? rand_mod(3) : (1 + rand_mod(2));
                for (int j = 0; j < 9; j++) delta[row * 9 + j] = rand_mod(p);
            } else if (mode == 3) {
                /* Keep r0 intact, dense on r1, r2 */
                for (int i = 9; i < 27; i++) delta[i] = rand_mod(p);
            } else {
                /* Full dense line in F_p^{3x9} */
                for (int i = 0; i < 27; i++) delta[i] = rand_mod(p);
            }

            int best_t = -1;
            int best_t_score = cur_score;
            int best_t_L = cur_L;

            /* Sweep ALL t in {1..p-1} along cur + t*delta! */
            int max_t = (p <= 101) ? p - 1 : 96;
            for (int ti = 1; ti <= max_t; ti++) {
                int t = (p <= 101) ? ti : (1 + rand_mod(p - 1));
                for (int i = 0; i < 27; i++) {
                    int v = (int)((cur[i] + (int64_t)t * delta[i]) % P);
                    R_try[i] = v;
                }
                if (rank_R(3, R_try) < 3) continue;
                int L = hilbert_open_d3(3, R_try, maxL, max_dim, dims);
                if (L >= 15) {
                    print_R("HIT_OPEN", p, 3, R_try, L, dims, NULL);
                }
                if (L > best_L) {
                    best_L = L;
                    memcpy(best_R, R_try, sizeof(best_R));
                    memcpy(best_dims, dims, sizeof(best_dims));
                }
                int sc = 0;
                if (L > 0) {
                    sc = L * 1000 + dims[L - 1] * 10 + dims[3];
                } else if (L == -1 && dims[maxL] <= 10 && dims[maxL] <= dims[maxL - 5]) {
                    /* Slowly-decaying / borderline infinite: sometimes a great stepping stone! */
                    sc = 11500 - dims[maxL] * 50;
                }
                if (sc > best_t_score || (sc == best_t_score && rand_mod(4) == 0)) {
                    best_t_score = sc;
                    best_t = t;
                    best_t_L = L;
                }
            }
            if (best_t > 0) {
                for (int i = 0; i < 27; i++)
                    cur[i] = (int)((cur[i] + (int64_t)best_t * delta[i]) % P);
                cur_score = best_t_score;
                cur_L = best_t_L;
            }
        }
    }
    printf("OPEN_SUMMARY p=%d best_L=%d\n", p, best_L);
    if (best_L >= 14) print_R("BEST_OPEN", p, 3, best_R, best_L, best_dims, NULL);
    fflush(stdout);
}

/* Line-sweep climber for 1D PERIODIC d=3 (r=3 and r=4) over F_p */
static void search_periodic_linesweep(int p, int r, int n_restarts, int sweeps_per_restart, int maxL, int max_dim) {
    init_mod(p);
    int best_L = 0;
    int best_R[36];
    int odims[MAX_L + 1], pdims[MAX_L + 1];
    int best_odims[MAX_L + 1], best_pdims[MAX_L + 1];

    int R_seed_per[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,p-1,0, 0,0,0,
        3%p,0,p-1, 0,p-1,0, 0,p-1,0
    };
    int R_seed_open[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,0,0, 0,0,0,
        1,p-1,p-1, 0,p-1,0, 0,p-1,0
    };

    int n_ent = r * 9;
    int R_try[36];

    /* If r == 3, exhaustively sweep all 27 single-entry lines around hQutritPer! */
    if (r == 3) {
        int L0 = hilbert_periodic_d3(3, R_seed_per, maxL, max_dim, odims, pdims);
        if (L0 > best_L) {
            best_L = L0;
            memcpy(best_R, R_seed_per, 27 * sizeof(int));
            memcpy(best_odims, odims, sizeof(odims));
            memcpy(best_pdims, pdims, sizeof(pdims));
        }
        for (int pos = 0; pos < 27; pos++) {
            memcpy(R_try, R_seed_per, 27 * sizeof(int));
            for (int t = 0; t < p; t++) {
                R_try[pos] = t;
                if (rank_R(3, R_try) < 3) continue;
                int L = hilbert_periodic_d3(3, R_try, maxL, max_dim, odims, pdims);
                if (L >= 12) {
                    print_R("HIT_PER_1STEP", p, 3, R_try, L, odims, pdims);
                }
                if (L > best_L) {
                    best_L = L;
                    memcpy(best_R, R_try, 27 * sizeof(int));
                    memcpy(best_odims, odims, sizeof(odims));
                    memcpy(best_pdims, pdims, sizeof(pdims));
                }
            }
        }
    }

    for (int rs = 0; rs < n_restarts; rs++) {
        int cur[36];
        if (r == 3 && rs == 0) {
            memcpy(cur, R_seed_per, 27 * sizeof(int));
        } else if (r == 3 && rs == 1) {
            memcpy(cur, R_seed_open, 27 * sizeof(int));
        } else if (r == 3 && rs % 3 == 0) {
            memcpy(cur, R_seed_per, 27 * sizeof(int));
            for (int k = 0; k < 2; k++) cur[rand_mod(27)] = rand_mod(p);
        } else if (rs % 3 == 1) {
            /* r0 = zz + sparse random */
            memset(cur, 0, n_ent * sizeof(int));
            cur[8] = 1;
            for (int i = 9; i < n_ent; i++) cur[i] = (rand_mod(2) == 0) ? rand_mod(p) : 0;
            if (rank_R(r, cur) < r) for (int i = 9; i < n_ent; i++) cur[i] = rand_mod(p);
        } else {
            for (int i = 0; i < n_ent; i++) cur[i] = rand_mod(p);
        }

        int cur_L = hilbert_periodic_d3(r, cur, maxL, max_dim, odims, pdims);
        int cur_score = (cur_L > 0) ? cur_L * 1000 : 2000;

        for (int sw = 0; sw < sweeps_per_restart; sw++) {
            int delta[36];
            memset(delta, 0, n_ent * sizeof(int));
            int mode = rand_mod(4);
            if (mode == 0) {
                delta[rand_mod(n_ent)] = 1;
            } else if (mode == 1) {
                delta[rand_mod(n_ent)] = 1;
                delta[rand_mod(n_ent)] = 1 + rand_mod(p - 1);
            } else if (mode == 2) {
                int row = rand_mod(r);
                for (int j = 0; j < 9; j++) delta[row * 9 + j] = rand_mod(p);
            } else {
                for (int i = 0; i < n_ent; i++) delta[i] = rand_mod(p);
            }

            int best_t = -1;
            int best_t_score = cur_score;
            int max_t = (p <= 61) ? p - 1 : 60;
            for (int ti = 1; ti <= max_t; ti++) {
                int t = (p <= 61) ? ti : (1 + rand_mod(p - 1));
                for (int i = 0; i < n_ent; i++)
                    R_try[i] = (int)((cur[i] + (int64_t)t * delta[i]) % P);
                if (rank_R(r, R_try) < r) continue;
                int L = hilbert_periodic_d3(r, R_try, maxL, max_dim, odims, pdims);
                if (L >= 12) {
                    print_R("HIT_PER", p, r, R_try, L, odims, pdims);
                }
                if (L > best_L) {
                    best_L = L;
                    memcpy(best_R, R_try, n_ent * sizeof(int));
                    memcpy(best_odims, odims, sizeof(odims));
                    memcpy(best_pdims, pdims, sizeof(pdims));
                }
                int sc = 0;
                if (L > 0) sc = L * 1000 + pdims[L - 1] * 10;
                else if (L == -1) sc = 5500;
                if (sc > best_t_score || (sc == best_t_score && rand_mod(4) == 0)) {
                    best_t_score = sc;
                    best_t = t;
                }
            }
            if (best_t > 0) {
                for (int i = 0; i < n_ent; i++)
                    cur[i] = (int)((cur[i] + (int64_t)best_t * delta[i]) % P);
                cur_score = best_t_score;
            }
        }
    }
    printf("PER_SUMMARY p=%d r=%d best_L=%d\n", p, r, best_L);
    if (best_L >= 10) print_R("BEST_PER", p, r, best_R, best_L, best_odims, best_pdims);
    fflush(stdout);
}

int main(int argc, char **argv) {
    self_test();
    const char *mode = (argc > 1) ? argv[1] : "all";

    if (strcmp(mode, "open") == 0 || strcmp(mode, "all") == 0) {
        int primes[] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 71, 89, 101};
        int np = (int)(sizeof(primes) / sizeof(primes[0]));
        for (int i = 0; i < np; i++) {
            int p = primes[i];
            int restarts = (p <= 29) ? 140 : (p <= 61 ? 80 : 50);
            int sweeps = (p <= 29) ? 45 : 30;
            search_open_linesweep(p, restarts, sweeps, 36, 60);
        }
    }

    if (strcmp(mode, "per") == 0 || strcmp(mode, "all") == 0) {
        int primes[] = {3, 5, 7, 11, 13, 17, 19, 29, 43, 61};
        int np = (int)(sizeof(primes) / sizeof(primes[0]));
        for (int i = 0; i < np; i++) {
            int p = primes[i];
            int restarts = (p <= 19) ? 120 : 60;
            int sweeps = (p <= 19) ? 40 : 25;
            search_periodic_linesweep(p, 3, restarts, sweeps, 26, 48);
        }
        /* Also check rank 4 periodic! */
        int primes4[] = {3, 5, 7, 13, 29};
        for (int i = 0; i < 5; i++) {
            search_periodic_linesweep(primes4[i], 4, 80, 30, 24, 44);
        }
    }
    return 0;
}
"""


def compile_and_run_c(mode="all", workdir="/tmp/route_a_v2"):
    os.makedirs(workdir, exist_ok=True)
    c_path = os.path.join(workdir, "stratum_v2.c")
    bin_path = os.path.join(workdir, "stratum_v2")
    with open(c_path, "w") as f:
        f.write(C_ENGINE)
    t0 = time.time()
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    print(f"[C] Compiled stratum_v2 in {time.time() - t0:.2f}s", flush=True)
    t1 = time.time()
    proc = subprocess.Popen([bin_path, mode], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    hits_open = []
    hits_per = []
    for line in proc.stdout:
        line = line.rstrip("\n")
        print(line, flush=True)
        if line.startswith("HIT_OPEN") or line.startswith("BEST_OPEN"):
            hits_open.append(line)
        elif line.startswith("HIT_PER") or line.startswith("BEST_PER"):
            hits_per.append(line)
    proc.wait()
    print(f"[C] Finished mode={mode} in {time.time() - t1:.2f}s (open_hits={len(hits_open)}, per_hits={len(hits_per)})", flush=True)
    return hits_open, hits_per


def exact_rational_check(R_list, maxL=30, check_periodic=False):
    """Exact verification over Q using SymPy/Fraction via fast exact multi-prime + Q check."""
    from fractions import Fraction
    r = len(R_list)
    R = [[Fraction(x) for x in row] for row in R_list]
    dims = [1, 3]
    # R_prev[a] is d_{L-2} x d_{L-1}
    R_prev = [[[Fraction(1 if a == j else 0) for j in range(3)]] for a in range(3)]
    L_prev = [[[Fraction(1 if a == j else 0) for j in range(3)]] for a in range(3)]
    prev_v = [0, 0, 0]
    prev_c = [0, 1, 2]
    per_dims = [1, 3]

    for L in range(2, maxL + 1):
        d2, d1 = dims[L - 2], dims[L - 1]
        n = d1 * 3
        pivs = {}
        for u in range(d2):
            for ri in range(r):
                vec = R[ri]
                row = [Fraction(0)] * n
                any_nz = False
                for a in range(3):
                    ma_u = R_prev[a][u]
                    for b in range(3):
                        c = vec[a * 3 + b]
                        if not c:
                            continue
                        for i in range(d1):
                            v = ma_u[i]
                            if v:
                                row[i * 3 + b] += c * v
                                any_nz = True
                if not any_nz:
                    continue
                for col in range(n):
                    val = row[col]
                    if not val:
                        continue
                    if col in pivs:
                        prow = pivs[col]
                        for c2 in range(col, n):
                            if prow[c2]:
                                row[c2] -= val * prow[c2]
                    else:
                        inv = Fraction(1, 1) / val
                        pivs[col] = [row[c2] * inv for c2 in range(n)]
                        break
        dim_l = n - len(pivs)
        dims.append(dim_l)
        if dim_l == 0:
            per_dims.append(0)
            return L, dims, per_dims
        if dim_l > 60:
            return -2, dims, per_dims

        # Back-substitute
        for pcol in sorted(pivs.keys(), reverse=True):
            prow = pivs[pcol]
            for other in range(pcol + 1, n):
                f = prow[other]
                if f and other in pivs:
                    prow[other] = Fraction(0)
                    orow = pivs[other]
                    for c2 in range(other + 1, n):
                        if orow[c2]:
                            prow[c2] -= f * orow[c2]

        np_cols = [c for c in range(n) if c not in pivs]
        np_map = {c: idx for idx, c in enumerate(np_cols)}
        cur_v = [c // 3 for c in np_cols]
        cur_c = [c % 3 for c in np_cols]

        R_cur = [[[Fraction(0)] * dim_l for _ in range(d1)] for _ in range(3)]
        for i in range(d1):
            for c in range(3):
                col = i * 3 + c
                if col in np_map:
                    R_cur[c][i][np_map[col]] = Fraction(1)
                else:
                    prow = pivs[col]
                    for k in range(col + 1, n):
                        if prow[k] and k in np_map:
                            R_cur[c][i][np_map[k]] = -prow[k]

        if check_periodic:
            per_pivs = {}
            for w in range(d2):
                tmp = [[[Fraction(0)] * dim_l for _ in range(3)] for _ in range(3)]
                for b in range(3):
                    lb_w = L_prev[b][w]
                    for a in range(3):
                        dst = tmp[a][b]
                        for i in range(d1):
                            lv = lb_w[i]
                            if not lv:
                                continue
                            ra_i = R_cur[a][i]
                            for j in range(dim_l):
                                if ra_i[j]:
                                    dst[j] += lv * ra_i[j]
                for ri in range(r):
                    vec = R[ri]
                    prow_cur = [Fraction(0)] * dim_l
                    any_nz = False
                    for a in range(3):
                        for b in range(3):
                            c = vec[a * 3 + b]
                            if not c:
                                continue
                            src = tmp[a][b]
                            for j in range(dim_l):
                                if src[j]:
                                    prow_cur[j] += c * src[j]
                                    any_nz = True
                    if not any_nz:
                        continue
                    for col in range(dim_l):
                        val = prow_cur[col]
                        if not val:
                            continue
                        if col in per_pivs:
                            pr = per_pivs[col]
                            for c2 in range(col, dim_l):
                                if pr[c2]:
                                    prow_cur[c2] -= val * pr[c2]
                        else:
                            inv = Fraction(1, 1) / val
                            per_pivs[col] = [prow_cur[c2] * inv for c2 in range(dim_l)]
                            break
            pdim = dim_l - len(per_pivs)
            per_dims.append(pdim)
            if pdim == 0:
                return L, dims, per_dims

            L_cur = [[[Fraction(0)] * dim_l for _ in range(d1)] for _ in range(3)]
            for b in range(3):
                for u in range(d1):
                    v_u, c_u = prev_v[u], prev_c[u]
                    lb_vu = L_prev[b][v_u]
                    dst = L_cur[b][u]
                    for i in range(d1):
                        lv = lb_vu[i]
                        if not lv:
                            continue
                        rc_i = R_cur[c_u][i]
                        for j in range(dim_l):
                            if rc_i[j]:
                                dst[j] += lv * rc_i[j]
            L_prev = L_cur
            prev_v, prev_c = cur_v, cur_c
        R_prev = R_cur
    return -1, dims, per_dims


def svd_hilbert_profile(R_mat, maxL=22, tol=1e-7, max_dim=48):
    """Continuous complex/real SVD Hilbert profile & minimum singular values at each L."""
    r = R_mat.shape[0]
    dims = [1, 3]
    svals = {}
    # M_prev[a] has shape (d_{L-2}, d_{L-1}) representing right-mult by e_a in orthonormal basis
    M_prev = [np.zeros((1, 3), dtype=R_mat.dtype) for _ in range(3)]
    for a in range(3):
        M_prev[a][0, a] = 1.0

    for L in range(2, maxL + 1):
        d2, d1 = dims[L - 2], dims[L - 1]
        n = d1 * 3
        rows = []
        for u in range(d2):
            for ri in range(r):
                vec = R_mat[ri]
                row = np.zeros(n, dtype=R_mat.dtype)
                for a in range(3):
                    ma_u = M_prev[a][u]
                    for b in range(3):
                        c = vec[a * 3 + b]
                        if c != 0:
                            row[b::3] += c * ma_u
                rows.append(row)
        C = np.vstack(rows)  # (d2 * r, 3 * d1)
        _, S, Vh = np.linalg.svd(C, full_matrices=True)
        svals[L] = S
        # Count rank
        smax = S[0] if len(S) > 0 else 1.0
        rk = int(np.sum(S > tol * max(1.0, smax)))
        dim_l = n - rk
        dims.append(dim_l)
        if dim_l == 0:
            return L, dims, svals
        if dim_l > max_dim:
            return -2, dims, svals
        # Nullspace basis columns are rows of Vh[rk:]^H -> shape (n, dim_l)
        # Wait: C * v = 0 iff Vh[rk:].conj().T = nullspace basis Q_null of shape (3*d1, dim_l)
        # Right multiplication in dual basis: row vector x in A_{L-1} maps to x * M_cur[c] in A_L
        # where M_cur[c][i, j] = Q_null[i*3 + c, j] (Wait: A_L is quotient C^n / rowspace(C) = nullspace(C)!)
        # Projection onto orth complement of rowspace(C) is Q_null @ Q_null^H; coordinates in Q_null basis are e_col^T @ Q_null = Q_null[col, :]!
        Q_null = Vh[rk:].conj().T  # shape (3*d1, dim_l)
        M_cur = [Q_null[c::3, :] for c in range(3)]  # each (d1, dim_l)
        M_prev = M_cur
    return -1, dims, svals


def complex_stratum_flow_from_seed(R_seed, target_L=15, n_trials=20, complex_mode=True):
    """
    Determinantal Stratum Flow: starting near R_seed (e.g. hQutritOpen, L=14),
    minimize sigma_min(C_L) over R (real or complex) to force dim A_L >= 1 while keeping dim A_{L+1} = 0!
    """
    from scipy.optimize import minimize

    print(f"\n[SVD-FLOW] Starting stratum flow (target_L={target_L}, complex={complex_mode})", flush=True)
    L0, dims0, sv0 = svd_hilbert_profile(R_seed, maxL=20)
    print(f"[SVD-FLOW] Seed profile: L={L0}, dims={dims0}", flush=True)

    # Keep r0 = zz fixed (or free!), parameterize rows 1 and 2 (or all 3 rows)
    rng = np.random.default_rng(20261227)
    best_hits = []

    for trial in range(n_trials):
        # Fix r0 = zz (codim-1 stratum d3 >= 10), optimize 18 entries of r1, r2 (36 real params if complex)
        scale = 0.08 if trial < n_trials // 2 else 0.35
        if complex_mode:
            x0 = np.concatenate([R_seed[1:].ravel().real, R_seed[1:].ravel().imag])
            x0 = x0 + rng.normal(0, scale, size=x0.shape)
        else:
            x0 = R_seed[1:].ravel().real + rng.normal(0, scale, size=18)

        def unpack(x):
            R = np.zeros((3, 9), dtype=np.complex128 if complex_mode else np.float64)
            R[0, 8] = 1.0
            if complex_mode:
                R[1:] = (x[:18] + 1j * x[18:]).reshape(2, 9)
            else:
                R[1:] = x.reshape(2, 9)
            # Normalize rows 1, 2 to unit norm to prevent scaling collapse
            for ri in (1, 2):
                nm = np.linalg.norm(R[ri])
                if nm > 1e-12:
                    R[ri] /= nm
            return R

        # Stepwise loss: enforce target Hilbert dimensions up to target_L!
        # For hQutritOpen: dims = [1, 3, 6, 10, 14, 16, 17, 17, 16, 14, 11, 7, 3, 1, 0]
        # To survive to target_L >= 15, we want the bottom singular value at EVERY degree k=3..target_L
        # where dim needs to be kept >= d_k to be 0!
        def loss(x):
            R = unpack(x)
            # Use fixed loose tol to follow the branch, extract smallest singular values
            # Compute iteratively keeping top nullspace dimensions guided by dims0!
            r = 3
            M_prev = [np.zeros((1, 3), dtype=R.dtype) for _ in range(3)]
            for a in range(3):
                M_prev[a][0, a] = 1.0
            d2, d1 = 1, 3
            tot = 0.0
            for L in range(2, target_L + 1):
                n = d1 * 3
                rows = []
                for u in range(d2):
                    for ri in range(r):
                        vec = R[ri]
                        row = np.zeros(n, dtype=R.dtype)
                        for a in range(3):
                            ma_u = M_prev[a][u]
                            for b in range(3):
                                c = vec[a * 3 + b]
                                if c != 0:
                                    row[b::3] += c * ma_u
                        rows.append(row)
                C = np.vstack(rows)
                _, S, Vh = np.linalg.svd(C, full_matrices=True)
                smax = S[0] if len(S) > 0 else 1.0
                # Target dimension at degree L:
                if L < len(dims0) - 1:
                    d_target = dims0[L]
                else:
                    d_target = 1  # Force survival at L = 14, 15, ...
                rk_target = n - d_target
                if rk_target < len(S):
                    # Penalize the singular values that must vanish so dim >= d_target!
                    tail = S[rk_target:] / max(1.0, smax)
                    tot += float(np.sum(tail * tail))
                # Advance using exact rk_target nullspace so the objective is smooth!
                Q_null = Vh[rk_target:].conj().T
                M_prev = [Q_null[c::3, :] for c in range(3)]
                d2, d1 = d1, d_target
            return tot

        res = minimize(loss, x0, method="BFGS", options={"maxiter": 180, "gtol": 1e-11})
        R_opt = unpack(res.x)
        L_opt, d_opt, _ = svd_hilbert_profile(R_opt, maxL=24, tol=1e-6)
        if res.fun < 1e-10 or L_opt >= target_L:
            print(f"[SVD-FLOW] trial={trial} loss={res.fun:.3e} L_opt={L_opt} dims={d_opt}", flush=True)
            if L_opt >= target_L:
                best_hits.append((L_opt, res.fun, d_opt, R_opt))
    return best_hits


def parse_and_lift_hits(hits, check_periodic=False):
    """Try simple small-rational reconstruction of any mod-p hit and verify over exact Q!"""
    import re
    verified = []
    seen = set()
    for line in hits:
        m = re.search(r"p=(\d+)\s+r=(\d+)\s+L=(\d+)\s+R=\[([^\]]+)\]", line)
        if not m:
            continue
        p = int(m.group(1))
        r = int(m.group(2))
        Lp = int(m.group(3))
        rows_str = m.group(4).split(";")
        R_mod = [[int(x) for x in row.split(",")] for row in rows_str]
        key = (p, tuple(tuple(row) for row in R_mod))
        if key in seen:
            continue
        seen.add(key)

        # Rational reconstruction (extended Euclidean / centered mod p)
        from fractions import Fraction
        def rat_recon(a, m):
            a = a % m
            if a == 0:
                return Fraction(0)
            # Check small signed integers first
            if a <= 12:
                return Fraction(a)
            if m - a <= 12:
                return Fraction(a - m)
            # Extended Euclidean rational reconstruction: |num|, den < sqrt(m/2)
            r0, r1 = m, a
            t0, t1 = 0, 1
            lim = int((m / 2) ** 0.5)
            while r1 > lim:
                q = r0 // r1
                r0, r1 = r1, r0 - q * r1
                t0, t1 = t1, t0 - q * t1
            if t1 < 0:
                r1, t1 = -r1, -t1
            if t1 != 0 and abs(r1) <= lim and t1 <= lim:
                return Fraction(r1, t1)
            return Fraction(a if a <= m // 2 else a - m)

        R_q = [[rat_recon(x, p) for x in row] for row in R_mod]
        Lq, dims_q, pdims_q = exact_rational_check(R_q, maxL=28, check_periodic=check_periodic)
        tag = "PER" if check_periodic else "OPEN"
        if (not check_periodic and Lq >= 15) or (check_periodic and Lq >= 12):
            print(f"\n*** EXACT Q RECORD ({tag})!! L_Q={Lq} (from p={p}, L_p={Lp}) ***", flush=True)
            print(f"    R_Q = {[[str(x) for x in row] for row in R_q]}", flush=True)
            print(f"    open_dims = {dims_q}", flush=True)
            if check_periodic:
                print(f"    per_dims  = {pdims_q[2:]}", flush=True)
            verified.append((Lq, R_q, dims_q, pdims_q))
        else:
            print(f"[RECON-{tag}] p={p} L_p={Lp} -> L_Q={Lq} (R_q={[[str(x) for x in row] for row in R_q]})", flush=True)
    return verified


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    hits_open, hits_per = compile_and_run_c(mode=mode)
    if hits_open:
        print("\n=== Rational Reconstruction & Exact Q Check (1D Open hits) ===", flush=True)
        parse_and_lift_hits([h for h in hits_open if h.startswith("HIT_OPEN")], check_periodic=False)
    if hits_per:
        print("\n=== Rational Reconstruction & Exact Q Check (1D Periodic hits) ===", flush=True)
        parse_and_lift_hits([h for h in hits_per if h.startswith("HIT_PER")], check_periodic=True)

    if mode in ("svd", "all"):
        R_open_np = np.array([
            [0, 0, 0, 0, 0, 0, 0, 0, 1],
            [0, 0, -1, 1, 0, 0, 0, 0, 0],
            [1, -1, -1, 0, -1, 0, 0, -1, 0],
        ], dtype=np.float64)
        complex_stratum_flow_from_seed(R_open_np, target_L=15, n_trials=16, complex_mode=False)
        complex_stratum_flow_from_seed(R_open_np.astype(np.complex128), target_L=15, n_trials=16, complex_mode=True)
