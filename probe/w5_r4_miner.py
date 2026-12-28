#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Deep Extreme Specimen Miner for General Qutrits d=3, r=4 (and r=3).
Compiles a fast C engine on VM B and runs:
  1. Exact open + periodic Hilbert verification on known witnesses.
  2. Empirical baseline census over F_3, F_5, F_11, F_29 for d=3, r=4.
  3. Multi-strategy SA / Evolutionary / g3-stratified / Algebraic-seeded mining for d=3, r=4 (1D open).
  4. Deep 1D Periodic record hunt for d=3, r=4 (hunting L_per >= 8 over cyclotomic primes).
  5. Quick d=3, r=3 open (>14) and periodic (>11) record sweep.
  6. Exports a diverse, stratified specimen library to /tmp/r4_specimen_miner/r4_specimens.json.
"""
import ctypes
import json
import os
import subprocess
import time
import numpy as np

WORKDIR = "/tmp/r4_specimen_miner"
os.makedirs(WORKDIR, exist_ok=True)

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P = 7;
static int INV[4096];

void init_mod(int p) {
    P = p;
    INV[0] = 0;
    INV[1] = 1;
    for (int i = 2; i < p; i++) {
        INV[i] = (p - (int)((1LL * (p / i) * INV[p % i]) % p)) % p;
    }
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
void seed_rng(uint64_t s) { rng_state = s ? s : 0x123456789abcdefULL; }
static inline uint64_t xr64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

#define MAX_DIM 96
#define MAX_COLS (MAX_DIM * 3)
#define MAX_L 26

static int mat_R[MAX_L][3][MAX_DIM][MAX_DIM];
static int mat_L[MAX_L][3][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS];
static int np_col_of[MAX_DIM];
static int row_buf[MAX_COLS];

/* Rank of m x n matrix mod P */
int rank_mat(int m, int n, const int *A) {
    int M[16][16];
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++) {
            int v = A[i * n + j] % P;
            M[i][j] = v < 0 ? v + P : v;
        }
    int r = 0;
    for (int c = 0; c < n && r < m; c++) {
        int piv = -1;
        for (int i = r; i < m; i++) if (M[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < n; j++) { int t = M[r][j]; M[r][j] = M[piv][j]; M[piv][j] = t; }
        int inv = INV[M[r][c]];
        for (int j = c; j < n; j++) M[r][j] = (M[r][j] * inv) % P;
        for (int i = r + 1; i < m; i++) {
            int f = M[i][c];
            if (!f) continue;
            for (int j = c; j < n; j++) {
                int v = (M[i][j] - f * M[r][j]) % P;
                M[i][j] = v < 0 ? v + P : v;
            }
        }
        r++;
    }
    return r;
}

/* Canonical RREF of r x 9 matrix mod P; returns rank */
int rref_mat(int m, int n, const int *A, int *out) {
    int M[16][16];
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++) {
            int v = A[i * n + j] % P;
            M[i][j] = v < 0 ? v + P : v;
        }
    int r = 0;
    for (int c = 0; c < n && r < m; c++) {
        int piv = -1;
        for (int i = r; i < m; i++) if (M[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = 0; j < n; j++) { int t = M[r][j]; M[r][j] = M[piv][j]; M[piv][j] = t; }
        int inv = INV[M[r][c]];
        for (int j = c; j < n; j++) M[r][j] = (M[r][j] * inv) % P;
        for (int i = 0; i < m; i++) {
            if (i == r || !M[i][c]) continue;
            int f = M[i][c];
            for (int j = c; j < n; j++) {
                int v = (M[i][j] - f * M[r][j]) % P;
                M[i][j] = v < 0 ? v + P : v;
            }
        }
        r++;
    }
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++)
            out[i * n + j] = M[i][j];
    return r;
}

/* Compute open Hilbert dims[0..maxL] (and optionally periodic per_dims[0..maxPerL]).
   Returns open_death (smallest L<=maxL with dim_L==0), or -1 if survived to maxL, or -2 if dim > max_dim. */
int eval_R(int r, const int *R, int maxL, int maxPerL, int max_dim, int *dims_out, int *per_out) {
    const int d = 3;
    int dims[MAX_L + 1];
    dims[0] = 1;
    dims[1] = 3;
    if (dims_out) { dims_out[0] = 1; dims_out[1] = 3; }
    if (per_out) { per_out[0] = 1; per_out[1] = 3; }

    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) {
            mat_R[0][a][0][j] = (a == j) ? 1 : 0;
            mat_L[0][a][0][j] = (a == j) ? 1 : 0;
        }

    for (int L = 2; L <= maxL; L++) {
        int dm2 = dims[L - 2];
        int dm1 = dims[L - 1];
        int n = dm1 * 3;
        if (n > MAX_COLS) {
            if (dims_out) for (int t = L; t <= maxL; t++) dims_out[t] = -1;
            if (per_out) for (int t = L; t <= maxPerL; t++) per_out[t] = -1;
            return -2;
        }
        memset(has_piv, 0, n);
        int n_pivs = 0;
        for (int u = 0; u < dm2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * 9;
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < 3; a++) {
                    const int *ma_u = mat_R[L - 2][a][u];
                    for (int b = 0; b < 3; b++) {
                        int c = vec[a * 3 + b];
                        if (!c) continue;
                        for (int i = 0; i < dm1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * 3 + b;
                            row_buf[col] = (row_buf[col] + c * v) % P;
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
                                int nv = (row_buf[c2] - val * pv) % P;
                                row_buf[c2] = nv < 0 ? nv + P : nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) prow[c2] = (row_buf[c2] * inv) % P;
                        has_piv[col] = 1;
                        n_pivs++;
                        break;
                    }
                }
            }
        }
        int dl = n - n_pivs;
        dims[L] = dl;
        if (dims_out) dims_out[L] = dl;
        if (dl == 0) {
            if (dims_out) for (int t = L + 1; t <= maxL; t++) dims_out[t] = 0;
            if (per_out) for (int t = L; t <= maxPerL; t++) per_out[t] = 0;
            return L;
        }
        if (dl > max_dim) {
            if (dims_out) for (int t = L + 1; t <= maxL; t++) dims_out[t] = -1;
            if (per_out) for (int t = L; t <= maxPerL; t++) per_out[t] = -1;
            return -2;
        }

        int need_next = (L < maxL) || (per_out && L <= maxPerL);
        if (!need_next) return -1;

        /* Back-substitute pivot rows */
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
                        int nv = (prow[c2] - f * ov) % P;
                        prow[c2] = nv < 0 ? nv + P : nv;
                    }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) {
            if (has_piv[c]) np_idx[c] = -1;
            else { np_col_of[cnt] = c; np_idx[c] = cnt++; }
        }
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dm1; i++)
                memset(mat_R[L - 1][a][i], 0, dl * sizeof(int));
        for (int i = 0; i < dm1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) {
                    mat_R[L - 1][c][i][np_idx[col]] = 1;
                } else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0) mat_R[L - 1][c][i][np_idx[k]] = (P - v) % P;
                    }
                }
            }
        }

        /* Periodic wrap check at length L using mat_L[L-2] and mat_R[L-1] */
        if (per_out && L <= maxPerL) {
            memset(has_piv, 0, dl);
            int wpivs = 0;
            for (int u = 0; u < dm2 && wpivs < dl; u++) {
                for (int ri = 0; ri < r && wpivs < dl; ri++) {
                    const int *vec = R + ri * 9;
                    memset(row_buf, 0, dl * sizeof(int));
                    int any = 0;
                    for (int a = 0; a < 3; a++) {
                        for (int b = 0; b < 3; b++) {
                            int c = vec[a * 3 + b];
                            if (!c) continue;
                            const int *lb_u = mat_L[L - 2][b][u];
                            for (int m = 0; m < dm1; m++) {
                                int lv = lb_u[m];
                                if (!lv) continue;
                                int clv = (c * lv) % P;
                                const int *ra_m = mat_R[L - 1][a][m];
                                for (int j = 0; j < dl; j++) {
                                    int rv = ra_m[j];
                                    if (rv) {
                                        row_buf[j] = (row_buf[j] + clv * rv) % P;
                                        any = 1;
                                    }
                                }
                            }
                        }
                    }
                    if (!any) continue;
                    for (int col = 0; col < dl; col++) {
                        int val = row_buf[col];
                        if (!val) continue;
                        if (has_piv[col]) {
                            int *prow = piv_row[col];
                            for (int c2 = col; c2 < dl; c2++) {
                                int pv = prow[c2];
                                if (pv) {
                                    int nv = (row_buf[c2] - val * pv) % P;
                                    row_buf[c2] = nv < 0 ? nv + P : nv;
                                }
                            }
                        } else {
                            int inv = INV[val];
                            int *prow = piv_row[col];
                            for (int c2 = col; c2 < dl; c2++) prow[c2] = (row_buf[c2] * inv) % P;
                            has_piv[col] = 1;
                            wpivs++;
                            break;
                        }
                    }
                }
            }
            per_out[L] = dl - wpivs;

            /* Build mat_L[L-1] if needed for L+1 <= maxPerL */
            if (L < maxPerL) {
                for (int b = 0; b < 3; b++) {
                    for (int j = 0; j < dl; j++) {
                        int col = np_col_of[j];
                        int u = col / 3;
                        int ch = col % 3;
                        int *dst = mat_L[L - 1][b][j];
                        memset(dst, 0, dl * sizeof(int));
                        /* b * (e_u * ch) = (b * e_u) * ch = row u of mat_L[L-2][b] right-mult by mat_R[L-1][ch] */
                        /* wait: j indexes A_L, wait: mat_L[L-1] maps A_{L-1} -> A_L!
                           Let's be careful: here L is the length we JUST finished!
                           We need mat_L[L-1][b] : A_{L-1} -> A_L (size dm1 x dl).
                           At step L-1, basis vector i of A_{L-1} came from np_col_of of step L-1!
                           Aha! Better: compute mat_L[L-1] from mat_L[L-2] using prev_np_col! */
                    }
                }
            }
        }
    }
    return -1;
}

/* Clean, bug-free version with explicit prev_np_col saved per degree! */
static int np_col_hist[MAX_L + 1][MAX_DIM];

int eval_R_full(int r, const int *R, int maxL, int maxPerL, int max_dim, int *dims_out, int *per_out) {
    int dims[MAX_L + 1];
    dims[0] = 1; dims[1] = 3;
    if (dims_out) { dims_out[0] = 1; dims_out[1] = 3; }
    if (per_out) { per_out[0] = 1; per_out[1] = 3; }
    for (int i = 0; i < 3; i++) np_col_hist[1][i] = i;

    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) {
            mat_R[0][a][0][j] = (a == j) ? 1 : 0;
            mat_L[0][a][0][j] = (a == j) ? 1 : 0;
        }

    for (int L = 2; L <= maxL; L++) {
        int dm2 = dims[L - 2];
        int dm1 = dims[L - 1];
        int n = dm1 * 3;
        if (n > MAX_COLS) {
            if (dims_out) for (int t = L; t <= maxL; t++) dims_out[t] = -1;
            if (per_out) for (int t = L; t <= maxPerL; t++) per_out[t] = -1;
            return -2;
        }
        memset(has_piv, 0, n);
        int n_pivs = 0;
        for (int u = 0; u < dm2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * 9;
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < 3; a++) {
                    const int *ma_u = mat_R[L - 2][a][u];
                    for (int b = 0; b < 3; b++) {
                        int c = vec[a * 3 + b];
                        if (!c) continue;
                        for (int i = 0; i < dm1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * 3 + b;
                            row_buf[col] = (row_buf[col] + c * v) % P;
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
                                int nv = (row_buf[c2] - val * pv) % P;
                                row_buf[c2] = nv < 0 ? nv + P : nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) prow[c2] = (row_buf[c2] * inv) % P;
                        has_piv[col] = 1;
                        n_pivs++;
                        break;
                    }
                }
            }
        }
        int dl = n - n_pivs;
        dims[L] = dl;
        if (dims_out) dims_out[L] = dl;
        if (dl == 0) {
            if (dims_out) for (int t = L + 1; t <= maxL; t++) dims_out[t] = 0;
            if (per_out) for (int t = L; t <= maxPerL; t++) per_out[t] = 0;
            return L;
        }
        if (dl > max_dim) {
            if (dims_out) for (int t = L + 1; t <= maxL; t++) dims_out[t] = -1;
            if (per_out) for (int t = L; t <= maxPerL; t++) per_out[t] = -1;
            return -2;
        }

        int need_next = (L < maxL) || (per_out && L <= maxPerL);
        if (!need_next) return -1;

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
                        int nv = (prow[c2] - f * ov) % P;
                        prow[c2] = nv < 0 ? nv + P : nv;
                    }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) {
            if (has_piv[c]) np_idx[c] = -1;
            else { np_col_hist[L][cnt] = c; np_idx[c] = cnt++; }
        }
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dm1; i++)
                memset(mat_R[L - 1][a][i], 0, dl * sizeof(int));
        for (int i = 0; i < dm1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) {
                    mat_R[L - 1][c][i][np_idx[col]] = 1;
                } else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0) mat_R[L - 1][c][i][np_idx[k]] = (P - v) % P;
                    }
                }
            }
        }

        if (per_out && L <= maxPerL) {
            /* Wrap constraint at length L: sum r_{a,b} (b * u * a) for u in A_{L-2}.
               b * u is row u of mat_L[L-2][b] (in A_{L-1}); then right-mult by mat_R[L-1][a] (into A_L). */
            memset(has_piv, 0, dl);
            int wpivs = 0;
            for (int u = 0; u < dm2 && wpivs < dl; u++) {
                for (int ri = 0; ri < r && wpivs < dl; ri++) {
                    const int *vec = R + ri * 9;
                    memset(row_buf, 0, dl * sizeof(int));
                    int any = 0;
                    for (int a = 0; a < 3; a++) {
                        for (int b = 0; b < 3; b++) {
                            int c = vec[a * 3 + b];
                            if (!c) continue;
                            const int *lb_u = mat_L[L - 2][b][u];
                            for (int m = 0; m < dm1; m++) {
                                int lv = lb_u[m];
                                if (!lv) continue;
                                int clv = (c * lv) % P;
                                const int *ra_m = mat_R[L - 1][a][m];
                                for (int j = 0; j < dl; j++) {
                                    int rv = ra_m[j];
                                    if (rv) {
                                        row_buf[j] = (row_buf[j] + clv * rv) % P;
                                        any = 1;
                                    }
                                }
                            }
                        }
                    }
                    if (!any) continue;
                    for (int col = 0; col < dl; col++) {
                        int val = row_buf[col];
                        if (!val) continue;
                        if (has_piv[col]) {
                            int *prow = piv_row[col];
                            for (int c2 = col; c2 < dl; c2++) {
                                int pv = prow[c2];
                                if (pv) {
                                    int nv = (row_buf[c2] - val * pv) % P;
                                    row_buf[c2] = nv < 0 ? nv + P : nv;
                                }
                            }
                        } else {
                            int inv = INV[val];
                            int *prow = piv_row[col];
                            for (int c2 = col; c2 < dl; c2++) prow[c2] = (row_buf[c2] * inv) % P;
                            has_piv[col] = 1;
                            wpivs++;
                            break;
                        }
                    }
                }
            }
            per_out[L] = dl - wpivs;

            /* Build mat_L[L-1] : A_{L-1} -> A_L for next step!
               Each basis element i of A_{L-1} has np_col_hist[L-1][i] = u * 3 + ch (with u in A_{L-2}).
               So b * e_i = (b * e_u) * ch = mat_L[L-2][b][u] @ mat_R[L-1][ch]. */
            if (L < maxPerL) {
                for (int b = 0; b < 3; b++) {
                    for (int i = 0; i < dm1; i++) {
                        int col = np_col_hist[L - 1][i];
                        int u = col / 3;
                        int ch = col % 3;
                        int *dst = mat_L[L - 1][b][i];
                        memset(dst, 0, dl * sizeof(int));
                        const int *lb_u = mat_L[L - 2][b][u];
                        for (int m = 0; m < dm1; m++) {
                            int lv = lb_u[m];
                            if (!lv) continue;
                            const int *rc_m = mat_R[L - 1][ch][m];
                            for (int j = 0; j < dl; j++) {
                                int rv = rc_m[j];
                                if (rv) dst[j] = (dst[j] + lv * rv) % P;
                            }
                        }
                    }
                }
            }
        }
    }
    return -1;
}

/* Check if K = R^perp has ANY fixed point u (x) u over F_p (exact F_p check, fast!). */
int has_fp_fixed_pt(int r, const int *R) {
    /* Iterate projective points u in P^2(F_p): (1,*,*), (0,1,*), (0,0,1) */
    for (int mode = 0; mode < 3; mode++) {
        int u[3] = {0, 0, 0};
        if (mode == 2) {
            u[2] = 1;
            int ok = 1;
            for (int ri = 0; ri < r; ri++) if (R[ri * 9 + 8] % P != 0) { ok = 0; break; }
            if (ok) return 1;
        } else if (mode == 1) {
            u[1] = 1;
            for (int c = 0; c < P; c++) {
                u[2] = c;
                int ok = 1;
                for (int ri = 0; ri < r; ri++) {
                    const int *v = R + ri * 9;
                    int s = (v[4] + (v[5] + v[7]) * c + v[8] * c * c) % P;
                    if (s != 0) { ok = 0; break; }
                }
                if (ok) return 1;
            }
        } else {
            u[0] = 1;
            for (int b = 0; b < P; b++) {
                for (int c = 0; c < P; c++) {
                    int ok = 1;
                    for (int ri = 0; ri < r; ri++) {
                        const int *v = R + ri * 9;
                        int s = (v[0] + (v[1] + v[3]) * b + (v[2] + v[6]) * c
                                 + v[4] * b * b + (v[5] + v[7]) * b * c + v[8] * c * c) % P;
                        if (s != 0) { ok = 0; break; }
                    }
                    if (ok) return 1;
                }
            }
        }
    }
    return 0;
}

/* Random full-rank r x 9 relation matrix with optional sparsity */
void rand_R(int r, int *R, int sparse_mode) {
    while (1) {
        if (sparse_mode == 0) {
            for (int i = 0; i < r * 9; i++) R[i] = xr64() % P;
        } else if (sparse_mode == 1) {
            /* Sparse 1..3 nonzeros per row */
            memset(R, 0, r * 9 * sizeof(int));
            for (int i = 0; i < r; i++) {
                int nnz = 1 + (xr64() % 3);
                for (int t = 0; t < nnz; t++) {
                    int col = xr64() % 9;
                    R[i * 9 + col] = 1 + (xr64() % (P - 1));
                }
            }
        } else if (sparse_mode == 2) {
            /* Rank-1 seeded rows (1 or 2 rank-1 matrices + sparse rows) */
            memset(R, 0, r * 9 * sizeof(int));
            int n_r1 = 1 + (xr64() % 3);
            if (n_r1 > r) n_r1 = r;
            for (int i = 0; i < n_r1; i++) {
                int u[3], v[3];
                for (int k = 0; k < 3; k++) { u[k] = xr64() % P; v[k] = xr64() % P; }
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++)
                        R[i * 9 + a * 3 + b] = (u[a] * v[b]) % P;
            }
            for (int i = n_r1; i < r; i++) {
                int nnz = 2 + (xr64() % 4);
                for (int t = 0; t < nnz; t++)
                    R[i * 9 + (xr64() % 9)] = 1 + (xr64() % (P - 1));
            }
        } else {
            /* Compression / singular-pencil seeded: e.g. 2x3 block or upper-triangular-ish */
            memset(R, 0, r * 9 * sizeof(int));
            for (int i = 0; i < r; i++) {
                for (int j = 0; j < 9; j++) {
                    if (j % 3 == 2 && i < 2) continue; /* zero last col in first 2 rows */
                    if (xr64() % 3 == 0) R[i * 9 + j] = 1 + (xr64() % (P - 1));
                }
            }
        }
        if (rank_mat(r, 9, R) == r) return;
    }
}

void mutate_R(int r, const int *R_in, int *R_out) {
    memcpy(R_out, R_in, r * 9 * sizeof(int));
    int mtype = xr64() % 12;
    if (mtype < 6) {
        int i = xr64() % r;
        int j = xr64() % 9;
        if (xr64() % 3 == 0) R_out[i * 9 + j] = 0;
        else if (P <= 7 || xr64() % 2 == 0) R_out[i * 9 + j] = (R_out[i * 9 + j] + 1 + (xr64() % (P - 1))) % P;
        else {
            int delta = (int)(xr64() % 5) - 2;
            if (delta == 0) delta = 1;
            int nv = (R_out[i * 9 + j] + delta) % P;
            R_out[i * 9 + j] = nv < 0 ? nv + P : nv;
        }
    } else if (mtype < 9) {
        for (int t = 0; t < 2; t++) {
            int i = xr64() % r;
            int j = xr64() % 9;
            R_out[i * 9 + j] = (xr64() % 3 == 0) ? 0 : (1 + (xr64() % (P - 1)));
        }
    } else if (mtype < 11) {
        /* Row op + single entry tweak */
        int i = xr64() % r, j = xr64() % r;
        if (i == j) j = (i + 1) % r;
        int c = 1 + (xr64() % (P - 1));
        for (int k = 0; k < 9; k++) R_out[i * 9 + k] = (R_out[i * 9 + k] + c * R_out[j * 9 + k]) % P;
        int col = xr64() % 9;
        R_out[i * 9 + col] = (R_out[i * 9 + col] + 1) % P;
    } else {
        /* Replace one row with rank-1 tensor */
        int i = xr64() % r;
        int u[3], v[3];
        for (int k = 0; k < 3; k++) { u[k] = xr64() % P; v[k] = xr64() % P; }
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                R_out[i * 9 + a * 3 + b] = (u[a] * v[b]) % P;
    }
}

/* Batch SA for open death maximization (optionally constrained to target_g3 > 0).
   Harvests up to max_hits specimens with death >= harvest_minL (or barely-infinite if mode==2).
   mode: 0 = general open max, 1 = periodic max (open finite or infinite), 2 = barely-infinite harvest */
int run_sa_batch(
    int p, int r, int mode, int target_g3,
    int n_restarts, int n_steps, int maxL, int maxPerL,
    int harvest_minL, int max_hits,
    const int *seeds, int n_seeds,
    int *out_R, int *out_meta, int *out_dims, int *out_per,
    int *hist_out
) {
    init_mod(p);
    int n_hits = 0;
    int R[36], R2[36], dims[MAX_L + 1], per[MAX_L + 1];
    int best_val = 0;

    for (int rs = 0; rs < n_restarts; rs++) {
        if (rs < n_seeds) {
            memcpy(R, seeds + rs * r * 9, r * 9 * sizeof(int));
            for (int k = 0; k < r * 9; k++) { R[k] %= p; if (R[k] < 0) R[k] += p; }
            if (rank_mat(r, 9, R) != r) rand_R(r, R, rs % 4);
        } else {
            rand_R(r, R, rs % 4);
        }

        int cur_score = -1000000;
        for (int st = 0; st <= n_steps; st++) {
            if (st == 0) memcpy(R2, R, r * 9 * sizeof(int));
            else {
                mutate_R(r, R, R2);
                if (rank_mat(r, 9, R2) != r) continue;
            }
            int od = eval_R_full(r, R2, maxL, (mode == 1 ? maxPerL : 0), 64, dims, (mode == 1 ? per : NULL));
            int g3 = dims[3];
            int score = -100000;
            int save = 0;

            if (mode == 0) {
                /* Open death maximization */
                if (od > 0 && od < 32) hist_out[od]++;
                if (target_g3 > 0 && g3 != target_g3) {
                    score = -5000 - abs(g3 - target_g3) * 100;
                } else if (od > 0) {
                    int hsum = 0;
                    for (int t = 2; t < od; t++) hsum += dims[t];
                    score = od * 1000 + dims[od - 1] * 10 + hsum;
                    if (od >= harvest_minL) save = 1;
                    if (od > best_val) best_val = od;
                } else if (od == -1) {
                    /* Barely-infinite stepping stone! */
                    int tail = dims[maxL];
                    score = (tail <= 4) ? (2500 - tail * 200) : -2000;
                } else {
                    score = -4000;
                }
            } else if (mode == 1) {
                /* Periodic first frustration maximization! */
                int fp = 0;
                for (int L = 2; L <= maxPerL; L++) {
                    if (per[L] == 0) { fp = L; break; }
                    if (per[L] < 0) { fp = -1; break; }
                }
                if (fp > 0 && fp < 32) hist_out[fp]++;
                if (fp > 0) {
                    score = fp * 2000 + (od < 0 ? 500 : od * 20) + per[fp - 1] * 5;
                    if (fp >= harvest_minL) save = 1;
                    if (fp > best_val) best_val = fp;
                } else if (fp == 0) {
                    /* Survived all periodic lengths up to maxPerL: keep small-tail as stepping stone */
                    int tail = per[maxPerL];
                    score = (tail <= 3) ? (3000 - tail * 300) : -2000;
                } else {
                    score = -4000;
                }
            } else {
                /* mode == 2: Hunt barely-infinite (od == -1, small tail dims[maxL] in 1..6) */
                if (od == -1 && dims[maxL] > 0 && dims[maxL] <= 8) {
                    int fp_fix = has_fp_fixed_pt(r, R2);
                    int tail = dims[maxL];
                    /* Bonus for NO F_p fixed point and small tail! */
                    score = 5000 + (fp_fix ? 0 : 3000) - tail * 300 + (dims[3] <= 5 ? 500 : 0);
                    if (tail <= 6 && (!fp_fix || tail <= 3)) save = 1;
                } else if (od > 0) {
                    score = od * 300;
                } else {
                    score = -3000;
                }
            }

            if (save && n_hits < max_hits) {
                /* Compute periodic dims too if not already computed */
                int full_per[MAX_L + 1];
                if (mode != 1) {
                    eval_R_full(r, R2, maxL, maxPerL, 64, dims, full_per);
                } else {
                    memcpy(full_per, per, (maxPerL + 1) * sizeof(int));
                }
                int rref_buf[36];
                rref_mat(r, 9, R2, rref_buf);
                /* Check duplicate rref among existing hits */
                int dup = 0;
                for (int h = 0; h < n_hits; h++) {
                    if (memcmp(out_R + h * r * 9, rref_buf, r * 9 * sizeof(int)) == 0) { dup = 1; break; }
                }
                if (!dup) {
                    memcpy(out_R + n_hits * r * 9, rref_buf, r * 9 * sizeof(int));
                    int fp = 0;
                    for (int L = 2; L <= maxPerL; L++) {
                        if (full_per[L] == 0) { fp = L; break; }
                        if (full_per[L] < 0) { fp = -1; break; }
                    }
                    out_meta[n_hits * 4 + 0] = p;
                    out_meta[n_hits * 4 + 1] = od;
                    out_meta[n_hits * 4 + 2] = fp;
                    out_meta[n_hits * 4 + 3] = dims[3];
                    memcpy(out_dims + n_hits * (maxL + 1), dims, (maxL + 1) * sizeof(int));
                    memcpy(out_per + n_hits * (maxPerL + 1), full_per, (maxPerL + 1) * sizeof(int));
                    n_hits++;
                }
            }

            if (st == 0 || score >= cur_score || (xr64() % 100 < 6 && score > -3000)) {
                memcpy(R, R2, r * 9 * sizeof(int));
                cur_score = score;
            }
        }
    }
    return n_hits;
}

/* Random baseline census for r=4 */
void random_census(int p, int r, int n_samples, int maxL, int maxPerL, int *od_hist, int *g3_hist, int *g3_max_od) {
    init_mod(p);
    int R[36], dims[MAX_L + 1], per[MAX_L + 1];
    for (int s = 0; s < n_samples; s++) {
        rand_R(r, R, 0);
        int od = eval_R_full(r, R, maxL, maxPerL, 64, dims, per);
        int g3 = dims[3];
        if (g3 >= 0 && g3 < 20) g3_hist[g3]++;
        if (od > 0 && od < 32) {
            od_hist[od]++;
            if (g3 >= 0 && g3 < 20 && od > g3_max_od[g3]) g3_max_od[g3] = od;
        } else if (od == -1) {
            od_hist[0]++; /* index 0 = survived to maxL */
        } else {
            od_hist[31]++; /* index 31 = dim > 64 */
        }
    }
}
"""

def compile_lib():
    c_path = os.path.join(WORKDIR, "w5_r4_miner.c")
    so_path = os.path.join(WORKDIR, "libw5_r4_miner.so")
    with open(c_path, "w") as f:
        f.write(C_SRC)
    subprocess.check_call(["gcc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path])
    lib = ctypes.CDLL(so_path)
    lib.init_mod.argtypes = [ctypes.c_int]
    lib.seed_rng.argtypes = [ctypes.c_uint64]
    lib.eval_R_full.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
    ]
    lib.eval_R_full.restype = ctypes.c_int
    lib.run_sa_batch.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int)
    ]
    lib.run_sa_batch.restype = ctypes.c_int
    lib.random_census.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
    ]
    return lib

def main():
    t0 = time.time()
    lib = compile_lib()
    lib.seed_rng(2026122801)
    print(f"[compile] C engine compiled in {time.time()-t0:.2f}s", flush=True)

    # 1. Sanity verification of known witnesses
    print("\n=== 1. SANITY CHECK ON KNOWN WITNESSES ===", flush=True)
    R_r4_open = np.array([
        [1,0,0, 0,0,0, 0,0,0],
        [0,1,0, 0,1,0, 0,-1,0],
        [0,0,0, 0,0,1, 0,0,0],
        [0,0,0, 0,0,0, 1,0,1],
    ], dtype=np.int32)
    # hQutritRank4Cyc(q=2 mod 31, since 2^5 = 32 = 1 mod 31!)
    R_r4_cyc31 = np.array([
        [2,0,2, 0,0,0, 1,0,0],
        [1,0,0, 0,1,0, 1,0,0],
        [0,0,0, 0,0,1, 0,30,0],
        [0,0,0, 0,0,0, 0,0,1],
    ], dtype=np.int32)
    R_r3_open = np.array([
        [0,0,0, 0,0,0, 0,0,1],
        [0,0,-1, 1,0,0, 0,0,0],
        [1,-1,-1, 0,-1,0, 0,-1,0],
    ], dtype=np.int32)

    for name, p, R_arr, maxL, maxPerL in [
        ("hQutritRank4Open (mod 101)", 101, R_r4_open, 12, 10),
        ("hQutritRank4Cyc(q=2, ord=5 mod 31)", 31, R_r4_cyc31, 12, 10),
        ("hQutritOpen r=3 (mod 101)", 101, R_r3_open, 16, 12),
    ]:
        lib.init_mod(p)
        R_m = np.ascontiguousarray((R_arr % p).astype(np.int32))
        dims = np.zeros(maxL + 1, dtype=np.int32)
        per = np.zeros(maxPerL + 1, dtype=np.int32)
        od = lib.eval_R_full(
            R_m.shape[0], R_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            maxL, maxPerL, 64,
            dims.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            per.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
        )
        print(f"  {name}: od={od} | open={dims.tolist()} | per={per[2:].tolist()}", flush=True)

    # 2. Random baseline census for d=3, r=4
    print("\n=== 2. RANDOM BASELINE CENSUS (d=3, r=4) ===", flush=True)
    for p, nsamp in [(3, 25000), (5, 25000), (11, 25000), (29, 25000)]:
        od_h = np.zeros(32, dtype=np.int32)
        g3_h = np.zeros(20, dtype=np.int32)
        g3_m = np.zeros(20, dtype=np.int32)
        lib.random_census(
            p, 4, nsamp, 14, 0,
            od_h.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            g3_h.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            g3_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
        )
        od_str = {L: int(od_h[L]) for L in range(2, 20) if od_h[L] > 0}
        g3_str = {g: f"{int(g3_h[g])}(maxL={int(g3_m[g])})" for g in range(20) if g3_h[g] > 0}
        print(f"  F_{p:2d} ({nsamp}): deaths={od_str} surv={int(od_h[0])} big={int(od_h[31])} | g3={g3_str}", flush=True)

    # Build algebraic seeds for r=4:
    # (a) hQutritRank4Open, (b) hQutritRank4Cyc, (c) Koszul duals of r=5 witnesses!
    # hQutritRank5Open has R (5x9) -> its K is 4x9, so using K as R gives Koszul dual of hQutritRank5Open!
    # Also include monomial/binomial seeds.
    def make_seeds(p):
        seeds = []
        seeds.append((R_r4_open % p).astype(np.int32))
        seeds.append((R_r4_cyc31 % p).astype(np.int32))
        # Seed: K of hQutritAntiSym is dim 3; add 1 relation -> dim 4 R = [so_3, rank-1]
        seeds.append((np.array([
            [0,1,0, -1,0,0, 0,0,0],
            [0,0,1, 0,0,0, -1,0,0],
            [0,0,0, 0,0,1, 0,-1,0],
            [1,0,0, 0,0,0, 0,0,0],
        ]) % p).astype(np.int32))
        # Seed: 4 monomials avoiding fixed points? Wait: diag 00, 11, 22 + 12
        seeds.append((np.array([
            [1,0,0, 0,0,0, 0,0,0],
            [0,0,0, 0,1,0, 0,0,0],
            [0,0,0, 0,0,0, 0,0,1],
            [0,0,0, 0,0,1, 0,0,0],
        ]) % p).astype(np.int32))
        return np.ascontiguousarray(np.array(seeds, dtype=np.int32))

    specimens = []

    def harvest(label, p, r, mode, target_g3, nr, ns, maxL, maxPerL, minL, max_hits):
        ts = time.time()
        seeds = make_seeds(p) if r == 4 else np.zeros((0, r, 9), dtype=np.int32)
        out_R = np.zeros((max_hits, r, 9), dtype=np.int32)
        out_meta = np.zeros((max_hits, 4), dtype=np.int32)
        out_dims = np.zeros((max_hits, maxL + 1), dtype=np.int32)
        out_per = np.zeros((max_hits, maxPerL + 1), dtype=np.int32)
        hist = np.zeros(32, dtype=np.int32)
        nh = lib.run_sa_batch(
            p, r, mode, target_g3, nr, ns, maxL, maxPerL, minL, max_hits,
            seeds.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), seeds.shape[0],
            out_R.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            out_meta.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            out_dims.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            out_per.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            hist.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
        )
        hdict = {L: int(hist[L]) for L in range(2, 30) if hist[L] > 0}
        max_h = max(hdict.keys()) if hdict else 0
        print(f"  [{label:26s}] p={p:3d} t={time.time()-ts:4.1f}s hits={nh:3d} max={max_h:2d} hist={hdict}", flush=True)
        for i in range(nh):
            specimens.append({
                "tag": label,
                "p": int(out_meta[i, 0]),
                "r": r,
                "open_death": int(out_meta[i, 1]),
                "per_death": int(out_meta[i, 2]),
                "g3": int(out_meta[i, 3]),
                "open_dims": out_dims[i].tolist(),
                "per_dims": out_per[i].tolist(),
                "R": out_R[i].tolist(),
            })
        return max_h, nh

    # 3. DEEP OPEN MINING FOR d=3, r=4 across primes
    print("\n=== 3. DEEP OPEN SA MINING FOR d=3, r=4 ===", flush=True)
    for p, nr, ns in [
        (2, 1500, 140),
        (3, 2500, 180),
        (5, 2500, 180),
        (7, 2000, 180),
        (11, 2000, 180),
        (29, 1500, 180),
        (31, 1500, 180),
        (61, 1200, 180),
    ]:
        harvest(f"r4_open_F{p}", p, 4, 0, 0, nr, ns, 14, 10, 6, 40)

    # 4. g3-STRATIFIED OPEN MINING FOR d=3, r=4 (testing g3 = 3, 4, 5, 6, 7, 8!)
    print("\n=== 4. g3-STRATIFIED OPEN SA FOR d=3, r=4 ===", flush=True)
    for g3_t in [3, 4, 5, 6, 7, 8]:
        for p in [3, 5, 11]:
            harvest(f"r4_g3={g3_t}_F{p}", p, 4, 0, g3_t, 600, 150, 14, 10, 5, 15)

    # 5. DEEP 1D PERIODIC RECORD HUNT FOR d=3, r=4 (hunting L_per >= 8!)
    print("\n=== 5. DEEP 1D PERIODIC SA HUNT FOR d=3, r=4 (target L_per >= 8!) ===", flush=True)
    for p, nr, ns in [
        (3, 400, 120),
        (5, 400, 120),
        (7, 500, 130),
        (11, 500, 130),
        (29, 500, 130),
        (31, 600, 140),
        (61, 500, 130),
        (211, 400, 130),
    ]:
        harvest(f"r4_per_F{p}", p, 4, 1, 0, nr, ns, 12, 11, 6, 20)

    # 6. BARELY-INFINITE HARVEST FOR d=3, r=4
    print("\n=== 6. BARELY-INFINITE HARVEST FOR d=3, r=4 ===", flush=True)
    for p in [3, 5, 7, 11, 31]:
        harvest(f"r4_bareinf_F{p}", p, 4, 2, 0, 600, 130, 14, 10, 0, 20)

    # 7. QUICK SWEEP FOR d=3, r=3 (open > 14, per > 11?)
    print("\n=== 7. QUICK RECORD SWEEP FOR d=3, r=3 (open > 14, per > 11?) ===", flush=True)
    for p, nr, ns in [(3, 800, 180), (5, 800, 180), (7, 600, 180), (11, 600, 180), (29, 500, 180)]:
        harvest(f"r3_open_F{p}", p, 3, 0, 0, nr, ns, 18, 12, 12, 10)
    for p, nr, ns in [(5, 250, 120), (11, 250, 120), (31, 250, 120)]:
        harvest(f"r3_per_F{p}", p, 3, 1, 0, nr, ns, 15, 13, 10, 10)

    # Summarize & save stratified specimen library
    r4_specs = [s for s in specimens if s["r"] == 4]
    r3_specs = [s for s in specimens if s["r"] == 3]

    # Deduplicate r4_specs by (p, R)
    seen = set()
    uniq_r4 = []
    for s in r4_specs:
        key = (s["p"], tuple(tuple(row) for row in s["R"]))
        if key not in seen:
            seen.add(key)
            uniq_r4.append(s)

    print(f"\n=== SUMMARY (total time {time.time()-t0:.1f}s) ===", flush=True)
    print(f"Total unique r=4 harvested: {len(uniq_r4)}, r=3 harvested: {len(r3_specs)}", flush=True)

    # Breakdown of r=4 open finite deaths by (L_open, open_dims profile)
    by_od = {}
    for s in uniq_r4:
        od = s["open_death"]
        by_od.setdefault(od, []).append(s)
    for od in sorted(by_od.keys()):
        lst = by_od[od]
        shapes = {}
        for s in lst:
            h = tuple(s["open_dims"][:max(od + 1, 10)] if od > 0 else s["open_dims"][:12])
            shapes[h] = shapes.get(h, 0) + 1
        top_shapes = sorted(shapes.items(), key=lambda x: -x[1])[:8]
        print(f"  open_death={od:2d} (count={len(lst):3d}): top Hilbert shapes = {top_shapes}", flush=True)

    # Check periodic records for r=4!
    per_recs = sorted([s for s in uniq_r4 if s["per_death"] >= 7], key=lambda x: (-x["per_death"], x["open_death"]))
    print(f"\nTop r=4 periodic-death >= 7 hits ({len(per_recs)}):", flush=True)
    for s in per_recs[:15]:
        print(f"  p={s['p']:3d} per_death={s['per_death']} open_death={s['open_death']} open={s['open_dims'][:11]} per={s['per_dims'][2:11]}", flush=True)

    # Check r=3 top hits
    if r3_specs:
        r3_od = max((s["open_death"] for s in r3_specs if s["open_death"] > 0), default=0)
        r3_pd = max((s["per_death"] for s in r3_specs if s["per_death"] > 0), default=0)
        print(f"\nTop r=3: max_open_death={r3_od}, max_per_death={r3_pd}", flush=True)
        for s in sorted(r3_specs, key=lambda x: (-max(x["open_death"], 0), -max(x["per_death"], 0)))[:5]:
            print(f"  p={s['p']} od={s['open_death']} pd={s['per_death']} open={s['open_dims'][:16]} per={s['per_dims'][2:13]}", flush=True)

    # Save full harvested library to JSON on VM B!
    out_path = os.path.join(WORKDIR, "r4_specimens.json")
    with open(out_path, "w") as f:
        json.dump({"r4": uniq_r4, "r3": r3_specs}, f)
    print(f"\nSaved {len(uniq_r4)} r=4 + {len(r3_specs)} r=3 specimens to {out_path}", flush=True)

if __name__ == "__main__":
    main()
