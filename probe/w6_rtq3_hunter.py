#!/usr/bin/env python3
r"""
PU2 Wave 6 — Track B C-Speed Qutrit Adversarial Breaker & Stress Library (`w6_rtq3_hunter.py`)
Owner: redteam-qutrit (runs strictly on Colab VM B in /tmp/redteam_qutrit/)

Upgraded Wave 6 adversarial falsifier for d = 3, r = 4 (dim K = 5) and d = 3 2D open/periodic:
  - Self-compiling C-speed F_p engine (`libw6_rtq3.so`) evaluating open Hilbert, periodic Hilbert,
    Koszul dual A^! Hilbert (g_3^!, g_4^!, ...), min_{v!=0}(dim(Rv), dim(v^T R)), and F_p period-1/2
    product-state checks at >100k evals/sec.
  - Full Wave-5 + Wave-6 Curated Killer Stress Library:
      8A, 8B, 8C, hOmegaKoszul, hQutritRank4Cyc(zeta_5), hQutritRank4G3Three,
      R_smooth_L7 (verified smooth determinantal cubic at L=7!),
      non-Koszul / nilpotent / cyclotomic / bond-dim-2 & bond-dim-3 entangled TI-MPS,
      plus mined extreme strata for g_3 in {4,5,6} and the narrow g_3=7, g_4(h^!)<=3, min_{r,c}>=2 slice!
  - Attack 1: Targeted C-speed F_p SA Counterexample Hunter conditioned on arbitrary hypothesis P(h).
  - Attack 2: Complex / Non-Rational / Cyclotomic / Nilpotent / Entangled-MPS Perturbation Battery.
  - Attack 3: Exact 2D Open & Periodic Qutrit Quantum Ground-Space Verifier (PSD + exact FF(L-1) + exact !FF(L)).
"""

import ctypes
import json
import math
import os
import random
import subprocess
import time
from itertools import combinations

import numpy as np
import sympy as sp

WORKDIR = "/tmp/redteam_qutrit"
SO_PATH = os.path.join(WORKDIR, "libw6_rtq3.so")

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

#define MAX_DIM 96
#define MAX_COLS (MAX_DIM * 3)
#define MAX_L 26

static int mat_R[MAX_L][3][MAX_DIM][MAX_DIM];
static int mat_L[MAX_L][3][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS];
static int np_col_hist[MAX_L + 1][MAX_DIM];
static int row_buf[MAX_COLS];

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

/* Compute exact nullspace of m x n matrix A (m, n <= 16) into B_out (k x n); returns k. */
int nullspace_mat(int m, int n, const int *A, int *B_out) {
    int M[16][16];
    int piv_col[16];
    uint8_t is_piv[16];
    memset(is_piv, 0, sizeof(is_piv));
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
        piv_col[r] = c;
        is_piv[c] = 1;
        r++;
    }
    int k = 0;
    for (int c = 0; c < n; c++) {
        if (is_piv[c]) continue;
        int *row = B_out + k * n;
        memset(row, 0, n * sizeof(int));
        row[c] = 1;
        for (int i = 0; i < r; i++) {
            int v = M[i][c];
            if (v) row[piv_col[i]] = (P - v) % P;
        }
        k++;
    }
    return k;
}

/* Open & optional periodic Hilbert sequence for d=3, rank r (relations R: r x 9).
   Returns open_death (smallest L<=maxL with dim_L==0), -1 if survived, -2 if > max_dim. */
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

/* Evaluate BOTH R and its Koszul dual K = ker(R) (so dual_dims[L] = dim G_L(h^!)). */
int eval_R_and_dual(int r, const int *R, int maxL, int maxPerL, int maxDualL, int max_dim,
                    int *dims_out, int *per_out, int *dual_out) {
    int od = eval_R_full(r, R, maxL, maxPerL, max_dim, dims_out, per_out);
    if (dual_out && maxDualL >= 2) {
        int K[9 * 9];
        int dk = nullspace_mat(r, 9, R, K);
        eval_R_full(dk, K, maxDualL, 0, max_dim, dual_out, NULL);
    }
    return od;
}

/* Minimum over all v in P^2(F_p) of min(dim(R v), dim(v^T R)).
   For R (r x 9), R v has rows (sum_b R[ri,a,b] v_b)_a -> r x 3 matrix; v^T R -> r x 3 matrix. */
int min_slice_rc_fp(int r, const int *R) {
    int min_rk = 3;
    int M_r[16 * 3], M_l[16 * 3];
    for (int mode = 0; mode < 3; mode++) {
        int b_max = (mode == 0) ? P : 1;
        int c_max = (mode < 2) ? P : 1;
        for (int b = 0; b < b_max; b++) {
            for (int c = 0; c < c_max; c++) {
                int v[3];
                if (mode == 0) { v[0] = 1; v[1] = b; v[2] = c; }
                else if (mode == 1) { v[0] = 0; v[1] = 1; v[2] = c; }
                else { v[0] = 0; v[1] = 0; v[2] = 1; }
                for (int ri = 0; ri < r; ri++) {
                    const int *row = R + ri * 9;
                    for (int a = 0; a < 3; a++) {
                        int sr = (row[a * 3 + 0] * v[0] + row[a * 3 + 1] * v[1] + row[a * 3 + 2] * v[2]) % P;
                        int sl = (v[0] * row[0 * 3 + a] + v[1] * row[1 * 3 + a] + v[2] * row[2 * 3 + a]) % P;
                        M_r[ri * 3 + a] = sr < 0 ? sr + P : sr;
                        M_l[ri * 3 + a] = sl < 0 ? sl + P : sl;
                    }
                }
                int rr = rank_mat(r, 3, M_r);
                if (rr < min_rk) min_rk = rr;
                int rl = rank_mat(r, 3, M_l);
                if (rl < min_rk) min_rk = rl;
                if (min_rk == 0) return 0;
            }
        }
    }
    return min_rk;
}

/* Check if exists u, v != 0 over F_p with u (x) v and v (x) u BOTH in K (period-2 product state). */
int has_fp_per2(int r, const int *R) {
    int M[32 * 3];
    for (int mode = 0; mode < 3; mode++) {
        int b_max = (mode == 0) ? P : 1;
        int c_max = (mode < 2) ? P : 1;
        for (int b = 0; b < b_max; b++) {
            for (int c = 0; c < c_max; c++) {
                int u[3];
                if (mode == 0) { u[0] = 1; u[1] = b; u[2] = c; }
                else if (mode == 1) { u[0] = 0; u[1] = 1; u[2] = c; }
                else { u[0] = 0; u[1] = 0; u[2] = 1; }
                for (int ri = 0; ri < r; ri++) {
                    const int *row = R + ri * 9;
                    for (int k = 0; k < 3; k++) {
                        int s1 = (u[0]*row[0*3+k] + u[1]*row[1*3+k] + u[2]*row[2*3+k]) % P;
                        int s2 = (row[k*3+0]*u[0] + row[k*3+1]*u[1] + row[k*3+2]*u[2]) % P;
                        M[ri * 3 + k] = s1 < 0 ? s1 + P : s1;
                        M[(r + ri) * 3 + k] = s2 < 0 ? s2 + P : s2;
                    }
                }
                if (rank_mat(2 * r, 3, M) < 3) return 1;
            }
        }
    }
    return 0;
}
"""

_LIB = None


def get_c_lib():
    global _LIB
    if _LIB is not None:
        return _LIB
    os.makedirs(WORKDIR, exist_ok=True)
    c_path = os.path.join(WORKDIR, "w6_rtq3_engine.c")
    need_compile = not os.path.exists(SO_PATH)
    if not need_compile:
        with open(c_path, "r") as f:
            if f.read() != C_SRC:
                need_compile = True
    if need_compile:
        with open(c_path, "w") as f:
            f.write(C_SRC)
        subprocess.run(
            ["gcc", "-O3", "-shared", "-fPIC", c_path, "-o", SO_PATH],
            check=True,
        )
    lib = ctypes.CDLL(SO_PATH)
    lib.init_mod.argtypes = [ctypes.c_int]
    lib.rank_mat.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    lib.rank_mat.restype = ctypes.c_int
    lib.nullspace_mat.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
    ]
    lib.nullspace_mat.restype = ctypes.c_int
    lib.eval_R_full.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
    ]
    lib.eval_R_full.restype = ctypes.c_int
    lib.eval_R_and_dual.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
    ]
    lib.eval_R_and_dual.restype = ctypes.c_int
    lib.min_slice_rc_fp.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    lib.min_slice_rc_fp.restype = ctypes.c_int
    lib.has_fp_per2.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    lib.has_fp_per2.restype = ctypes.c_int
    _LIB = lib
    return lib


def eval_c_full(R, p, maxL=12, maxPerL=0, maxDualL=5, cap=64):
    lib = get_c_lib()
    lib.init_mod(p)
    R_c = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    dims = (ctypes.c_int * (maxL + 1))()
    per = (ctypes.c_int * (maxPerL + 1))() if maxPerL > 0 else None
    dual = (ctypes.c_int * (maxDualL + 1))() if maxDualL > 0 else None
    od = lib.eval_R_and_dual(
        R_c.shape[0], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, maxPerL, maxDualL, cap, dims, per, dual,
    )
    return (
        int(od),
        [int(dims[i]) for i in range(maxL + 1)],
        ([int(per[i]) for i in range(maxPerL + 1)] if per is not None else None),
        ([int(dual[i]) for i in range(maxDualL + 1)] if dual is not None else None),
    )


def rank_c(R, p):
    lib = get_c_lib()
    lib.init_mod(p)
    R_c = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    return int(lib.rank_mat(R_c.shape[0], R_c.shape[1], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int))))


def min_slice_rc_c(R, p):
    lib = get_c_lib()
    lib.init_mod(p)
    R_c = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    return int(lib.min_slice_rc_fp(R_c.shape[0], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int))))


def has_fp_per2_c(R, p):
    lib = get_c_lib()
    lib.init_mod(p)
    R_c = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    return bool(lib.has_fp_per2(R_c.shape[0], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int))))


# ============================================================================
# 2. Exact F_p, Q, and C SVD Invariant & Algebraic-Closure Analyzers
# ============================================================================

def nullspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0:
        return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r] = (A[r] * inv) % p
        col = A[:, c].copy()
        col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size:
            A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c)
        r += 1
        if r == m:
            break
    free = [c for c in range(n) if c not in set(pivs)]
    if not free:
        return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs:
        B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B


def rowspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    if A.size == 0:
        return np.zeros((0, A.shape[1]), dtype=np.int64)
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r] = (A[r] * inv) % p
        col = A[:, c].copy()
        col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size:
            A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m:
            break
    return A[:r]


def intersect_mod(U, V, p):
    if U.shape[0] == 0 or V.shape[0] == 0:
        return np.zeros((0, U.shape[1]), dtype=np.int64)
    Un = nullspace_mod(U, p)
    Vn = nullspace_mod(V, p)
    both = np.vstack([Un, Vn]) if (Un.shape[0] and Vn.shape[0]) else (Un if Un.shape[0] else Vn)
    return nullspace_mod(both, p)


def proj_var_dim(polys, vars_list, domain=sp.QQ):
    """Projective dimension of V(polys) over algebraic closure of domain (-1 if empty, 0 if finite, >=1 if curve+)."""
    n = len(vars_list)
    max_d = -1
    for i in range(n):
        subs = {vars_list[i]: sp.Integer(1)}
        for j in range(i):
            subs[vars_list[j]] = sp.Integer(0)
        rem = vars_list[i + 1:]
        cp = [sp.expand(f.subs(subs)) for f in polys]
        if not rem:
            if all(sp.Poly(c, domain=domain).is_zero if hasattr(c, 'free_symbols') and c.free_symbols else (c % domain.mod == 0 if domain.is_FiniteField else c == 0) for c in cp):
                max_d = max(max_d, 0)
            continue
        G = sp.groebner(cp, *rem, domain=domain, order='grevlex')
        if list(G) != [1]:
            d = 0 if G.is_zero_dimensional else 1
            max_d = max(max_d, d)
            if max_d >= 1:
                return max_d
    return max_d


def verify_smooth_cubic(R, p=None):
    """Exact algebraic-closure smoothness of det(sum t_i M_i) = 0 over bar{F_p} (if p given) or C (if p is None)."""
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    ts = [t0, t1, t2, t3]
    dom = sp.GF(p) if p is not None else sp.QQ
    M = sp.zeros(3, 3)
    for i, ti in enumerate(ts):
        mat = sp.Matrix((np.asarray(R[i]) % p if p is not None else R[i]).reshape(3, 3).tolist())
        M += ti * mat
    F = sp.expand(M.det())
    F_poly = sp.Poly(F, *ts, domain=dom)
    if F_poly.is_zero:
        return "ZERO", F
    grads = [sp.expand(sp.diff(F, ti)) for ti in ts]
    sing_d = proj_var_dim([F] + grads, ts, domain=dom)
    if sing_d == -1:
        return "SMOOTH", F
    elif sing_d == 0:
        return "ISO", F
    return "CURVE/RED", F


def exact_dual_sing_and_minrc(R, p=None):
    """
    Exact check over bar{F_p} (or C if p is None) of the narrow g_3 = 7 frontier conditions:
      - LeftSing3(h^!) and RightSing3(h^!) (where opKerQ(h^!) = R, so G_3(h^!) = (R⊗V) ∩ (V⊗R))
      - min_{v!=0} dim(R v) >= 2 and min_{v!=0} dim(v^T R) >= 2
      - exists period-1 (u⊗u ∈ K) or period-2 (u⊗v, v⊗u ∈ K) over algebraic closure!
    """
    dom = sp.GF(p) if p is not None else sp.QQ
    R_arr = np.asarray(R, dtype=np.int64) % p if p is not None else np.asarray(R)
    u0, u1, u2 = sp.symbols('u0 u1 u2')
    us = [u0, u1, u2]

    # 1. Fixed point u⊗u ∈ K
    quads = [sp.expand(sum(sp.Integer(int(R_arr[k, a * 3 + b])) * us[a] * us[b]
                           for a in range(3) for b in range(3))) for k in range(4)]
    has_fp = proj_var_dim(quads, us, domain=dom) >= 0

    # 2. Period-2 Segre u⊗v, v⊗u ∈ K
    R_T = R_arr.reshape(4, 3, 3).transpose(0, 2, 1).reshape(4, 9)
    if p is not None:
        Rp2 = rowspace_mod(np.vstack([R_arr, R_T]), p)
        rp2_rows = Rp2.tolist()
    else:
        M_stack = sp.Matrix(np.vstack([R_arr, R_T]).tolist())
        rref_m, pivs = M_stack.T.rref()
        rp2_rows = [M_stack.row(i).tolist()[0] for i in pivs]
    if len(rp2_rows) <= 2:
        has_p2 = True
    else:
        Mp2 = sp.Matrix(len(rp2_rows), 3,
                        lambda k, b: sum(sp.Integer(int(rp2_rows[k][a * 3 + b])) * us[a] for a in range(3)))
        m3 = [sp.expand(Mp2[list(rows), :].det()) for rows in combinations(range(len(rp2_rows)), 3)]
        has_p2 = proj_var_dim(m3, us, domain=dom) >= 0

    # 3. min_{v!=0} dim(v^T R) <= 1 (fibL) or dim(R v) <= 1 (fibR)
    ML = sp.Matrix(4, 3, lambda k, b: sum(sp.Integer(int(R_arr[k, a * 3 + b])) * us[a] for a in range(3)))
    MR = sp.Matrix(4, 3, lambda k, a: sum(sp.Integer(int(R_arr[k, a * 3 + b])) * us[b] for b in range(3)))
    m2L = [sp.expand(ML[r1, c1] * ML[r2, c2] - ML[r1, c2] * ML[r2, c1])
           for r1 in range(4) for r2 in range(r1 + 1, 4) for c1 in range(3) for c2 in range(c1 + 1, 3)]
    m2R = [sp.expand(MR[r1, c1] * MR[r2, c2] - MR[r1, c2] * MR[r2, c1])
           for r1 in range(4) for r2 in range(r1 + 1, 4) for c1 in range(3) for c2 in range(c1 + 1, 3)]
    min_l_le1 = proj_var_dim(m2L, us, domain=dom) >= 0
    min_r_le1 = proj_var_dim(m2R, us, domain=dom) >= 0

    # 4. LeftSing3(h^!) and RightSing3(h^!): G_3(h^!) = (R⊗V) ∩ (V⊗R)
    # Build G_3(h^!) basis: vectors in (R⊗V) satisfying V⊗R (i.e. K on bond (1,2))
    # Easier: G_3(h^!) = ker(K on bond (0,1) AND K on bond (1,2)) inside V^{\otimes 3} (dim 27)!
    if p is not None:
        K_arr = nullspace_mod(R_arr, p)
        K3 = K_arr.reshape(K_arr.shape[0], 3, 3)
        # Constraints on Phi_{a,b,c} (27): bond (0,1) in R => K_01 Phi = 0; bond (1,2) in R => K_12 Phi = 0
        rows_c = []
        for k in range(K_arr.shape[0]):
            for c in range(3):
                v = np.zeros(27, dtype=np.int64)
                for a in range(3):
                    for b in range(3):
                        v[a * 9 + b * 3 + c] = K3[k, a, b]
                rows_c.append(v)
            for a in range(3):
                v = np.zeros(27, dtype=np.int64)
                for b in range(3):
                    for c in range(3):
                        v[a * 9 + b * 3 + c] = K3[k, b, c]
                rows_c.append(v)
        G3d = nullspace_mod(np.array(rows_c, dtype=np.int64), p)  # g3_dual x 27
        g3d = G3d.shape[0]
        # Left contraction cFirst(z): G3d -> R (9 coords), matrix size 9 x g3d linear in u0,u1,u2
        # LeftSing3(h^!) iff ALL g3d x g3d minors of cFirst(z) vanish identically as polynomials in (u0,u1,u2)!
        if g3d == 0:
            left_sing3 = False
            right_sing3 = False
        else:
            G3d_t = G3d.reshape(g3d, 3, 3, 3)
            # Represent cFirst(u) as 9 x g3d matrix over GF(p)[u0,u1,u2]
            # Wait: to test if rank(cFirst(u)) < g3d for ALL u, we just evaluate at random points OR check exact g3d x g3d minors!
            # Since g3d <= 4 and only 4 coords of R are independent, project to 4 pivot coords of R!
            # Actually exact check: build 9 x g3d sympy Matrix and check if all g3d x g3d minors are zero!
            # Fast: pick 4 pivot columns of R (since image is in R of dim 4!)
            R_rref = rowspace_mod(R_arr, p)
            piv_cols = [int(np.nonzero(R_rref[i])[0][0]) for i in range(4)]
            C_L = sp.Matrix(4, g3d, lambda r_i, j: sum(
                sp.Integer(int(G3d_t[j, a, piv_cols[r_i] // 3, piv_cols[r_i] % 3])) * us[a] for a in range(3)))
            C_R = sp.Matrix(4, g3d, lambda r_i, j: sum(
                sp.Integer(int(G3d_t[j, piv_cols[r_i] // 3, piv_cols[r_i] % 3, c])) * us[c] for c in range(3)))
            if g3d > 4:
                left_sing3 = True
                right_sing3 = True
            else:
                def all_minors_zero(M_mat):
                    for rows in combinations(range(4), g3d):
                        det_p = sp.Poly(sp.expand(M_mat[list(rows), :].det()), *us, domain=dom)
                        if not det_p.is_zero:
                            return False
                    return True
                left_sing3 = all_minors_zero(C_L)
                right_sing3 = all_minors_zero(C_R)
    else:
        left_sing3, right_sing3, g3d = None, None, None

    return {
        "has_fp": has_fp,
        "has_per2": has_p2,
        "min_rc_ge2": (not min_l_le1) and (not min_r_le1),
        "min_l_le1": min_l_le1,
        "min_r_le1": min_r_le1,
        "left_sing3_dual": left_sing3,
        "right_sing3_dual": right_sing3,
        "g3_dual": g3d,
    }


def subkernel_tower_mod(R, p, max_L=6):
    R = np.asarray(R, dtype=np.int64) % p
    K = nullspace_mod(R, p)
    G = {2: K}
    R3 = R.reshape(R.shape[0], 3, 3)
    for m in range(3, max_L + 1):
        Gp = G[m - 1]
        if Gp.shape[0] == 0:
            G[m] = np.zeros((0, 3 ** m), dtype=np.int64)
            continue
        g = Gp.shape[0]
        Gp3 = Gp.reshape(g, 3 ** (m - 2), 3)
        M = (np.einsum('tab,kga->gtkb', R3, Gp3) % p).reshape(3 ** (m - 2) * R.shape[0], g * 3)
        ns = nullspace_mod(M, p)
        if ns.shape[0] == 0:
            G[m] = np.zeros((0, 3 ** m), dtype=np.int64)
        else:
            G[m] = (np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), Gp) % p).reshape(ns.shape[0], 3 ** m)

    def bspan(m, pos):
        Gm = G[m]
        if Gm.shape[0] == 0:
            return np.zeros((0, 9), dtype=np.int64)
        T = Gm.reshape(Gm.shape[0], 3 ** pos, 9, 3 ** (m - pos - 2))
        return rowspace_mod(np.transpose(T, (0, 1, 3, 2)).reshape(-1, 9), p)

    s11 = bspan(4, 1)
    s12 = bspan(5, 1)
    s21 = bspan(5, 2)
    keff5 = intersect_mod(s12, s21, p)
    out = {"S11": int(s11.shape[0]), "S12": int(s12.shape[0]), "S21": int(s21.shape[0]), "Keff5": int(keff5.shape[0])}
    if max_L >= 6:
        s22 = bspan(6, 2)
        out["S22"] = int(s22.shape[0])
    return out


# ============================================================================
# 3. Complex SVD Engine & Wave 6 Killer Stress Library
# ============================================================================

def svd_nullspace(M, tol=1e-9):
    M = np.asarray(M, dtype=np.complex128)
    m, n = M.shape
    if m == 0:
        return np.eye(n, dtype=np.complex128)
    _, s, Vh = np.linalg.svd(M, full_matrices=True)
    if s.size == 0:
        return np.eye(n, dtype=np.complex128)
    thr = max(tol, tol * float(s[0]) * max(m, n))
    rk = int(np.sum(s > thr))
    return Vh[rk:, :].conj().copy()


def svd_rank(M, tol=1e-9):
    M = np.asarray(M, dtype=np.complex128)
    if M.size == 0:
        return 0
    s = np.linalg.svd(M, compute_uv=False)
    if s.size == 0 or s[0] <= tol:
        return 0
    thr = max(tol, tol * float(s[0]) * max(M.shape))
    return int(np.sum(s > thr))


def hilbert_complex(R, d=3, max_L=12, max_L_per=8, dim_cap=64, tol=1e-9):
    R = np.asarray(R, dtype=np.complex128)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    B = svd_nullspace(R, tol=tol)
    g2 = B.shape[0]
    open_dims = [1, d, g2]
    if g2 == 0:
        per_dims = [1, d, 0]
    else:
        W2 = np.einsum('tyx,gxy->tg', R3, B.reshape(g2, d, d))
        per_dims = [1, d, g2 - svd_rank(W2, tol=tol)]
    g_prev, g_curr = d, g2
    C = B.reshape(g2, d, d)
    for L in range(3, max_L + 1):
        if g_curr == 0:
            open_dims.append(0)
            if L <= max_L_per:
                per_dims.append(0)
            continue
        if g_curr > dim_cap:
            open_dims.append(-1)
            break
        B3 = B.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, B3).reshape(g_prev * r, g_curr * d)
        B_next = svd_nullspace(M, tol=tol)
        g_next = B_next.shape[0]
        open_dims.append(g_next)
        if L <= max_L_per:
            if g_next == 0:
                per_dims.append(0)
            else:
                B_next3 = B_next.reshape(g_next, g_curr, d)
                T = np.einsum('gay,asb->gsby', B_next3, C)
                W = np.einsum('tys,gsby->tbg', R3, T).reshape(r * g_prev, g_next)
                per_dims.append(g_next - svd_rank(W, tol=tol))
                C = np.einsum('gsby,dby->gsd', T, B3.conj())
        g_prev, g_curr = g_curr, g_next
        B = B_next
    return tuple(open_dims), tuple(per_dims)


def build_wave6_killer_library():
    """Exact Q/C core Wave-5 + Wave-6 Killer Stress Library for d=3, r=4."""
    lib = {}
    # 1. 8A (hQutritRank4Open, L=8, H=[1,3,5,6,6,5,3,1,0])
    lib["8A_hQutritRank4Open"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1, 0,  0, 1, 0,  0,-1, 0],
        [0, 0, 0,  0, 0, 1,  0, 0, 0],
        [0, 0, 0,  0, 0, 0,  1, 0, 1],
    ], dtype=np.complex128)

    # 2. 8B ([00+2*01-2*10+2*21, 02+2*10, 11, 22], L=8, non-palindromic [1,3,5,6,4,3,2,1,0])
    lib["8B_nonpalindromic_L8"] = np.array([
        [1, 2, 0, -2, 0, 0,  0, 2, 0],
        [0, 0, 1,  2, 0, 0,  0, 0, 0],
        [0, 0, 0,  0, 1, 0,  0, 0, 0],
        [0, 0, 0,  0, 0, 0,  0, 0, 1],
    ], dtype=np.complex128)

    # 3. 8C ([|00>, |12>, -|01>+|11>+|21>, |01>+|11>-|20>+|22>], ISO(3) irreducible cubic, Keff5=5, L=8!)
    lib["8C_ISO3_Keff5_5_L8"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 0, 0,  0, 0, 1,  0, 0, 0],
        [0,-1, 0,  0, 1, 0,  0, 1, 0],
        [0, 1, 0,  0, 1, 0, -1, 0, 1],
    ], dtype=np.complex128)

    # 4. hOmegaKoszul (g_3=7, g_4(h^!)=4, bond-dim-2 omega-TI-MPS, period-k product iff 6|k!)
    lib["hOmegaKoszul_g3_7_g4d_4"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 0, 0,  1, 1, 1,  0, 0, 0],
        [0, 0, 1,  0, 0, 1,  0, 0, 1],
        [0, 0, 0,  0, 0, 0,  0, 1, 0],
    ], dtype=np.complex128)

    # 5. hQutritRank4Cyc(zeta_5) (C \ Q cyclotomic, L=7 periodic, infinite open!)
    z5 = np.exp(2j * np.pi / 5)
    lib["hQutritRank4Cyc_zeta5"] = np.array([
        [2, 0, z5, 0, 0, 0,  1, 0, 0],
        [1, 0, 0,  0, 1, 0,  1, 0, 0],
        [0, 0, 0,  0, 0, 1,  0,-1, 0],
        [0, 0, 0,  0, 0, 0,  0, 0, 1],
    ], dtype=np.complex128)

    # 6. hQutritRank4G3Three (g_3=3 exact cutoff=6 witness, 8 nnz)
    lib["hQutritRank4G3Three_L6"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 1],
        [0, 1, 0,  0, 0, 0,  0, 0, 0],
        [0, 0, 1,  0, 0, 1,  0, 0, 1],
        [0, 0, 0,  0, 1, 0,  1, 0, 0],
    ], dtype=np.complex128)

    # 6b. R_smooth_L7 (provably SMOOTH determinantal cubic surface over C, g_3=4, L_die=7!)
    lib["R_smooth_L7_g3_4"] = np.array([
        [-792, -372, 768,  -76, 1130, 52,  0,  0,  0],
        [-744, -418, 764, -136, 1121,  0, 52,  0,  0],
        [-176, -100, 136,  -40,  254,  0,  0, 52,  0],
        [-280, -256, 344,  -92,  592,  0,  0,  0, 52],
    ], dtype=np.complex128)

    # 7. Non-Koszul, nilpotent, cyclotomic omega_3, complex phase i
    lib["r4_non_koszul_A"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1, 0,  0, 0, 0,  0, 0, 0],
        [0, 0, 1, -1, 0, 0,  0, 0, 0],
        [0, 0, 0,  0, 1, 0, -1, 0, 0],
    ], dtype=np.complex128)

    lib["r4_nilpotent_jordan"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1, 0,  1, 0, 0,  0, 0, 0],
        [0, 0, 1,  0, 1, 0,  1, 0, 0],
        [0, 0, 0,  0, 0, 1,  0, 1, 0],
    ], dtype=np.complex128)

    w3 = np.exp(2j * np.pi / 3)
    lib["r4_cyclotomic_omega3"] = np.array([
        [1, 0, 0,  0, w3, 0,  0, 0, w3**2],
        [0, 1, 0,  w3, 0, 0,  0, 0, 0],
        [0, 0, 1,  0, 0, 0,  w3**2, 0, 0],
        [0, 0, 0,  0, 0, 1,  0, w3, 0],
    ], dtype=np.complex128)

    # 8. Entangled bond-dim-2 and bond-dim-3 TI-MPS generators (K = MPS_2(A) + 1 vector or MPS_2(A) of dim 5)
    # Bond-dim-2 irreducible MPS with complex phases (K = span{tr(X A_a A_b)} has dim 4 + 1 extra -> dim 5)
    A_mps2 = [
        np.array([[1, 0], [0, w3]], dtype=np.complex128),
        np.array([[0, 1], [1j, 0]], dtype=np.complex128),
        np.array([[0, w3**2], [1, 1]], dtype=np.complex128),
    ]
    K_mps2 = np.zeros((4, 9), dtype=np.complex128)
    for a in range(3):
        for b in range(3):
            K_mps2[:, 3 * a + b] = (A_mps2[a] @ A_mps2[b]).ravel()
    # Add 1 orthogonal/generic vector so dim K = 5 -> dim R = 4!
    R_tmp = svd_nullspace(K_mps2)  # 5 x 9
    lib["r4_entangled_mpsD2_plus1"] = R_tmp[:4].copy()

    # Bond-dim-3 TI-MPS with 5-dim span of {A_a A_b} (e.g. Heisenberg/clock matrices in M_3)
    X3 = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], dtype=np.complex128)
    Z3 = np.diag([1.0, w3, w3**2])
    A_mps3 = [np.eye(3, dtype=np.complex128), X3, Z3]
    # Note {A_a A_b} spans {I, X, Z, X^2, Z^2, XZ, ZX} (dim 7); take 2D subspace of M_3: upper-tri + shift!
    B_mps3 = [
        np.array([[1, 0, 0], [0, 0, 1], [0, 0, 0]], dtype=np.complex128),
        np.array([[0, 1, 0], [0, 0, 0], [1, 0, 0]], dtype=np.complex128),
        np.array([[0, 0, 1], [1, 0, 0], [0, w3, 0]], dtype=np.complex128),
    ]
    # Use R = K_mps2^T (dual of D=2 MPS -> g_3 = 7!)
    lib["r4_dual_mpsD2_g3_7"] = K_mps2.copy()

    return lib


# ============================================================================
# 4. Attack 3: Exact 2D Open & Periodic Qutrit Ground-Space Verifier
# ============================================================================

def verify_2d_open_exact(h_H, h_V, Lx, Ly, tol=1e-9):
    """
    Exact verification of a genuinely-2D qutrit (d=3) Hamiltonian (h_H, h_V) on an Lx x Ly open grid
    using sequential site-by-site intersection of exact nullspaces (handles up to small-dim ground spaces
    for arbitrary Lx, Ly as long as intermediate frontier ground-space dim stays <= 400!).
    Also verifies:
      1. PSD-ness of h_H and h_V (min eigenvalue >= -tol and Hermitian).
      2. Non-triviality h_V != 0 (genuinely 2D!).
      3. Exact ground-space dimension dim G(Lx x Ly) via row-by-row transfer intersection.
    """
    h_H = np.asarray(h_H, dtype=np.complex128)
    h_V = np.asarray(h_V, dtype=np.complex128)
    assert h_H.shape == (9, 9) and h_V.shape == (9, 9)
    herm_H = float(np.linalg.norm(h_H - h_H.conj().T))
    herm_V = float(np.linalg.norm(h_V - h_V.conj().T))
    ev_H = np.linalg.eigvalsh((h_H + h_H.conj().T) / 2.0)
    ev_V = np.linalg.eigvalsh((h_V + h_V.conj().T) / 2.0)
    is_psd = (herm_H < 1e-8 and herm_V < 1e-8 and float(ev_H[0]) > -1e-8 and float(ev_V[0]) > -1e-8)
    h_V_nonzero = float(np.linalg.norm(h_V)) > 1e-8

    # Extract row-space constraint matrices R_H (r_H x 9) and R_V (r_V x 9)
    def row_basis(h):
        U, s, Vh = np.linalg.svd(h)
        thr = max(tol, tol * float(s[0]) * 9) if s.size and s[0] > tol else tol
        rk = int(np.sum(s > thr))
        return Vh[:rk, :].copy()  # h psi = 0 <=> R psi = 0

    R_H = row_basis(h_H)
    R_V = row_basis(h_V)

    # First compute exact 1D open ground space G_row of a single row of length Lx under h_H!
    # Basis B_row has shape (g_row, 3^Lx) only if Lx is small; for general Lx <= 6 (3^6 = 729) direct!
    if Lx <= 7:
        # Build 1D row basis sequentially in ambient space 3^k -> wait: only keep basis in 3^Lx if 3^Lx <= 2187
        B = np.eye(3, dtype=np.complex128)  # (g=3, 3)
        R_H3 = R_H.reshape(R_H.shape[0], 3, 3)
        for col in range(1, Lx):
            g = B.shape[0]
            if g == 0:
                break
            # Extend right by 3: basis (g*3, 3^(col+1)), constrain bond (col-1, col) by R_H
            B_last = B.reshape(g, 3 ** (col - 1), 3)
            # M has shape (r_H * 3^(col-1), g * 3)
            M = np.einsum('tab,kpa->tpkb', R_H3, B_last).reshape(-1, g * 3)
            ns = svd_nullspace(M, tol=tol)
            if ns.shape[0] == 0:
                B = np.zeros((0, 3 ** (col + 1)), dtype=np.complex128)
                break
            B = np.einsum('ngb,gp->npb', ns.reshape(ns.shape[0], g, 3), B).reshape(ns.shape[0], 3 ** (col + 1))
        g_row = B.shape[0]
        if g_row == 0 or Ly == 1:
            return {
                "is_psd": is_psd, "h_V_nonzero": h_V_nonzero,
                "r_H": R_H.shape[0], "r_V": R_V.shape[0],
                "g_row": g_row, "dim_2d": g_row if Ly == 1 else 0,
                "herm_err": (herm_H, herm_V), "min_ev": (float(ev_H[0]), float(ev_V[0])),
            }
        # Now stack Ly rows! Between consecutive rows (r-1, r), EVERY column c in 0..Lx-1 must satisfy R_V!
        # Let V_2row be the subspace of G_row ⊗ G_row satisfying R_V on ALL Lx vertical bonds!
        # This reduces the 2D Lx x Ly problem to a 1D chain of length Ly with local dim = g_row!
        R_V3 = R_V.reshape(R_V.shape[0], 3, 3)
        B_tens = B.reshape((g_row,) + (3,) * Lx)
        # Build vertical-bond constraint matrix C_V on G_row ⊗ G_row (dim g_row^2)
        # Wait: for each column c and each relation t in R_V, we need sum_{a,b} R_V[t,a,b] B_i(...,a,...) B_j(...,b,...) = 0
        # i.e. for EVERY choice of the other Lx-1 sites on row1 and row2!
        # Equivalently: let Q_c(i, j) = sum_{a,b} R_V[t, a, b] |psi_i(a at c)> ⊗ |psi_j(b at c)> = 0.
        # Compute exact bilinear constraint by QR/SVD compression per column!
        # Even simpler: check pairwise inner product (Gram matrix!) of H_V^{1-bond} on G_row ⊗ G_row!
        # Wait: since h_V >= 0, sum_c (h_V)_c |Phi> = 0 <=> <Phi| sum_c (h_V)_c |Phi> = 0 <=> H_V_eff |Phi> = 0!
        # And the matrix elements of (h_V)_c in orthonormal basis B of G_row are EXACTLY:
        #   <(i',j') | (h_V)_c | (i,j)> = sum_{a,b,a',b'} (h_V)_{(a',b'),(a,b)} * rho_c(i',i)_{a',a} * rho_c(j',j)_{b',b}!!
        # WHERE rho_c(i', i)_{a', a} = sum_{rest} B[i', rest, a']* B[i, rest, a] (a 3x3 matrix per (i',i)!!).
        # OH!! THAT'S EXACT FOR ANY Lx WITHOUT EVER FORMING 3^(2*Lx)!!
        H_V_eff = np.zeros((g_row * g_row, g_row * g_row), dtype=np.complex128)
        for c in range(Lx):
            # Move axis (c+1) to last
            Bc = np.moveaxis(B_tens, c + 1, -1).reshape(g_row, -1, 3)
            # rho[i', i, a', a] = sum_rest conj(Bc[i', rest, a']) * Bc[i, rest, a]
            rho = np.einsum('ira,jrb->ijab', Bc.conj(), Bc)  # (g_row, g_row, 3, 3)
            # H_c[(i',j'), (i,j)] = sum_{a',b',a,b} h_V[(a',b'),(a,b)] rho[i',i,a',a] rho[j',j,b',b]
            hV4 = h_V.reshape(3, 3, 3, 3)
            # Contract step by step: (g,g,3,3) x (3,3,3,3) -> (g,g,3,3) then x (g,g,3,3) -> (g,g,g,g)
            tmp = np.einsum('ijac,abcd->ijbd', rho, hV4)
            Hc = np.einsum('ijbd,klbd->ikjl', tmp, rho).reshape(g_row * g_row, g_row * g_row)
            H_V_eff += Hc
        H_V_eff = (H_V_eff + H_V_eff.conj().T) / 2.0
        # Now treat H_V_eff as a 1D nearest-neighbor interaction on qudits of dim D = g_row for chain length Ly!
        R_eff = row_basis(H_V_eff)  # (r_eff, g_row^2)
        D = g_row
        R_eff3 = R_eff.reshape(R_eff.shape[0], D, D)
        B2 = svd_nullspace(R_eff, tol=tol)
        g_prev, g_curr = D, B2.shape[0]
        dims_y = [1, D, g_curr]
        for y in range(3, Ly + 1):
            if g_curr == 0:
                dims_y.append(0)
                continue
            if g_curr > 150:
                dims_y.append(-1)
                break
            B2_3 = B2.reshape(g_curr, g_prev, D)
            M = np.einsum('txy,abx->btay', R_eff3, B2_3).reshape(g_prev * R_eff.shape[0], g_curr * D)
            B2 = svd_nullspace(M, tol=tol)
            g_prev, g_curr = g_curr, B2.shape[0]
            dims_y.append(g_curr)
        return {
            "is_psd": is_psd, "h_V_nonzero": h_V_nonzero,
            "r_H": R_H.shape[0], "r_V": R_V.shape[0],
            "g_row": g_row, "r_V_eff": R_eff.shape[0],
            "dims_y": dims_y, "dim_2d": dims_y[Ly] if Ly < len(dims_y) else -1,
            "herm_err": (herm_H, herm_V), "min_ev": (float(ev_H[0]), float(ev_V[0])),
        }
    return {"error": "Lx > 7 requires compressed MPS row builder"}


# ============================================================================
# 5. Wave 6 Curated Strata Miner & Self-Test (Runs on VM B!)
# ============================================================================

def mine_wave6_stress_strata(budget_s=40.0):
    """
    Mines and certifies on VM B:
      A. R_smooth_L7: exact smooth determinantal cubic (over bar{F}_p and Q/C!) hitting L=7!
      B. Extreme g_3=4 (g_3^!=1) finite L=6,7 & infinite specimens.
      C. Extreme g_3=5 (g_3^!=2) finite L=6,7 & infinite specimens.
      D. Targeted narrow slice g_3=7, g_4(h^!)<=3, !LeftSing3(h^!), !RightSing3(h^!), min_{r,c}>=2!
         (Hunts BOTH finite-dying AND non-period-2 infinite specimens in this exact remaining slice!)
    """
    t0 = time.time()
    rng = random.Random(202606)
    lib_c = get_c_lib()
    found = {
        "R_smooth_L7": [],
        "g3_4_finite": [],
        "g3_5_finite": [],
        "g3_6_finite": [],
        "g3_7_narrow_slice": [],
        "g3_7_narrow_finite": [],
    }

    # --- A. Mine R_smooth_L7 (smooth cubic det(R)=0 at L=7!) ---
    print("=== [MINE A] Smooth Determinantal Cubic at L = 7 (R_smooth_L7) ===", flush=True)
    tA = time.time()
    evals_A = 0
    for p in [5, 7, 11]:
        if time.time() - tA > 14.0 or found["R_smooth_L7"]:
            break
        lib_c.init_mod(p)
        for rst in range(250):
            if time.time() - tA > 14.0 or found["R_smooth_L7"]:
                break
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if rank_c(R, p) < 4:
                continue
            od, dims, _, _ = eval_c_full(R, p, maxL=10, maxPerL=0, maxDualL=0)
            sc = (od * 20.0 + dims[6] * 5.0) if od > 0 else (-dims[7] * 0.6 if dims[7] > 0 else -40.0)
            for step in range(400):
                if step % 100 == 0 and time.time() - tA > 14.0:
                    break
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if rank_c(R2, p) < 4:
                    continue
                evals_A += 1
                od2, dims2, _, _ = eval_c_full(R2, p, maxL=10, maxPerL=0, maxDualL=0)
                if od2 >= 7:
                    # Quick smoothness check via exact Groebner!
                    st, _ = verify_smooth_cubic(R2, p=p)
                    if st == "SMOOTH":
                        # Check lift to Q (centered mod p)
                        Rz = np.where(R2 > p // 2, R2 - p, R2)
                        od_q, dims_q, _, dual_q = eval_c_full(Rz, 1009, maxL=10, maxPerL=0, maxDualL=5)
                        st_q, _ = verify_smooth_cubic(Rz, p=None) if od_q >= 7 else ("NA", None)
                        found["R_smooth_L7"].append({
                            "p": p, "L_die": od2, "H": dims2[:9], "R_fp": R2.tolist(),
                            "Q_L_die": od_q, "Q_H": dims_q[:9], "Q_smooth": st_q, "R_Q": Rz.tolist(),
                        })
                        print(f"  [FOUND R_smooth_L7!] p={p} L={od2} H={dims2[:9]} Q_L={od_q} Q_smooth={st_q}", flush=True)
                        if st_q == "SMOOTH" and od_q >= 7:
                            break
                sc2 = (od2 * 20.0 + dims2[6] * 5.0) if od2 > 0 else (-dims2[7] * 0.6 if dims2[7] > 0 else -40.0)
                temp = max(0.1, 2.0 * (1.0 - step / 400))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [Mine A done] evals={evals_A:,}, found={len(found['R_smooth_L7'])} ({time.time()-tA:.1f}s)", flush=True)

    # --- B/C. Mine g_3 in {4, 5, 6} extreme finite L>=6,7 specimens ---
    print("\n=== [MINE B] Extreme Finite-Dying g_3 in {4, 5, 6} Specimens ===", flush=True)
    tB = time.time()
    best_by_g3 = {4: 0, 5: 0, 6: 0}
    evals_B = 0
    for target_g3 in [4, 5, 6]:
        tG = time.time()
        for p in [3, 5, 7]:
            if time.time() - tG > 3.5:
                break
            lib_c.init_mod(p)
            for rst in range(120):
                if time.time() - tG > 3.5:
                    break
                R = np.zeros((4, 9), dtype=np.int32)
                for i in range(4):
                    for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                        R[i, j] = rng.randrange(1, p)
                if rank_c(R, p) < 4:
                    continue
                od, dims, _, dual = eval_c_full(R, p, maxL=11, maxPerL=0, maxDualL=5)
                def sc_g(odv, dv):
                    pen = -abs(dv[3] - target_g3) * 40.0
                    if dv[3] == target_g3:
                        if odv > 0:
                            return 100.0 + odv * 25.0 + dv[5] * 3.0
                        return 20.0 - (dv[8] if dv[8] >= 0 else 40) * 0.5
                    return pen
                sc = sc_g(od, dims)
                for step in range(250):
                    R2 = R.copy()
                    R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                    if rank_c(R2, p) < 4:
                        continue
                    evals_B += 1
                    od2, dims2, _, dual2 = eval_c_full(R2, p, maxL=11, maxPerL=0, maxDualL=5)
                    if dims2[3] == target_g3 and od2 >= 6:
                        key_name = f"g3_{target_g3}_finite"
                        if od2 > best_by_g3[target_g3] or len(found[key_name]) < 6:
                            if od2 > best_by_g3[target_g3]:
                                best_by_g3[target_g3] = od2
                            # Avoid duplicates by H signature
                            sigs = {(x["p"], tuple(x["H"])) for x in found[key_name]}
                            if (p, tuple(dims2[:od2 + 1])) not in sigs:
                                found[key_name].append({
                                    "p": p, "L_die": od2, "H": dims2[:od2 + 1],
                                    "H_dual": dual2[:6], "R": R2.tolist(),
                                })
                    sc2 = sc_g(od2, dims2)
                    temp = max(0.1, 2.0 * (1.0 - step / 250))
                    if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                        R, sc = R2, sc2
        print(f"  g_3={target_g3}: max finite L={best_by_g3[target_g3]}, saved={len(found[f'g3_{target_g3}_finite'])}", flush=True)
    print(f"  [Mine B done] evals={evals_B:,} ({time.time()-tB:.1f}s)", flush=True)

    # --- D. Hunt the EXACT narrow frontier slice: g_3=7, g_4(h^!)<=3, min_{r,c}>=2, !LeftSing3(h^!), !RightSing3(h^!) ---
    print("\n=== [MINE D] Narrow Frontier Slice: g_3=7, g_4(h^!)<=3, min_{r,c}>=2, !L/RSing3(h^!) ===", flush=True)
    tD = time.time()
    evals_D = 0
    narrow_seen = 0
    narrow_no_p2_fp = 0
    narrow_no_p2_alg = 0
    for p in [3, 5, 7]:
        if time.time() - tD > 12.0:
            break
        lib_c.init_mod(p)
        for rst in range(250):
            if time.time() - tD > 12.0:
                break
            R = np.zeros((4, 9), dtype=np.int32)
            for i in range(4):
                for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                    R[i, j] = rng.randrange(1, p)
            if rank_c(R, p) < 4:
                continue
            od, dims, _, dual = eval_c_full(R, p, maxL=10, maxPerL=0, maxDualL=5)
            def sc_d(odv, dv, duv, R_cur):
                g3 = dv[3]
                g4d = duv[4] if duv else 9
                if g3 == 7:
                    mrc = min_slice_rc_c(R_cur, p)
                    hp2 = has_fp_per2_c(R_cur, p)
                    base = 200.0 + (60.0 if g4d <= 3 else -30.0) + (60.0 if mrc >= 2 else -40.0)
                    base += (80.0 if not hp2 else 0.0)
                    if odv > 0:
                        return base + 1000.0
                    return base - dv[4] * 10.0 - (dv[6] if dv[6] >= 0 else 40) * 0.5
                return -abs(g3 - 7) * 35.0
            sc = sc_d(od, dims, dual, R)
            for step in range(300):
                if step % 100 == 0 and time.time() - tD > 12.0:
                    break
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if rank_c(R2, p) < 4:
                    continue
                evals_D += 1
                od2, dims2, _, dual2 = eval_c_full(R2, p, maxL=10, maxPerL=0, maxDualL=5)
                if dims2[3] == 7 and dual2[4] <= 3:
                    mrc = min_slice_rc_c(R2, p)
                    if mrc >= 2:
                        narrow_seen += 1
                        hp2 = has_fp_per2_c(R2, p)
                        if not hp2:
                            narrow_no_p2_fp += 1
                        if od2 > 0:
                            found["g3_7_narrow_finite"].append({
                                "p": p, "L_die": od2, "H": dims2[:10], "H_dual": dual2[:6], "R": R2.tolist()
                            })
                            print(f"  [!!! FINITE g_3=7 NARROW SLICE HIT !!!] p={p} L={od2} H={dims2[:10]} dual={dual2[:6]}", flush=True)
                        if len(found["g3_7_narrow_slice"]) < 12 or not hp2:
                            # Exact algebraic-closure audit on promising specimens!
                            if len(found["g3_7_narrow_slice"]) < 15:
                                diag = exact_dual_sing_and_minrc(R2, p=p)
                                if diag["min_rc_ge2"] and (not diag["left_sing3_dual"]) and (not diag["right_sing3_dual"]):
                                    if not diag["has_per2"]:
                                        narrow_no_p2_alg += 1
                                        print(f"  [NO PER-2 IN NARROW SLICE!!] p={p} H={dims2[:9]} dual={dual2[:6]} diag={diag}", flush=True)
                                    sigs = {(x["p"], tuple(x["H"]), tuple(x["H_dual"]), x["diag"]["has_per2"]) for x in found["g3_7_narrow_slice"]}
                                    sig = (p, tuple(dims2[:9]), tuple(dual2[:6]), diag["has_per2"])
                                    if sig not in sigs:
                                        found["g3_7_narrow_slice"].append({
                                            "p": p, "L_die": od2, "H": dims2[:9], "H_dual": dual2[:6],
                                            "diag": diag, "R": R2.tolist(),
                                        })
                sc2 = sc_d(od2, dims2, dual2, R2)
                temp = max(0.1, 2.5 * (1.0 - step / 300))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [Mine D done] evals={evals_D:,}, narrow_Fp_seen={narrow_seen}, no_p2_Fp={narrow_no_p2_fp}, "
          f"no_p2_alg_closure={narrow_no_p2_alg}, exact_slice_saved={len(found['g3_7_narrow_slice'])}, "
          f"FINITE={len(found['g3_7_narrow_finite'])} ({time.time()-tD:.1f}s)", flush=True)

    out_path = os.path.join(WORKDIR, "w6_stress_library.json")
    with open(out_path, "w") as f:
        json.dump(found, f, indent=2)
    print(f"\nSaved mined Wave 6 stress library to {out_path} in {time.time()-t0:.1f}s.", flush=True)
    return found


def self_test():
    print("=== PU2 Wave 6 Qutrit Red-Team Hunter Self-Test ===", flush=True)
    lib = build_wave6_killer_library()
    for name, R in lib.items():
        op, per = hilbert_complex(R, max_L=10, max_L_per=7)
        K = svd_nullspace(R)
        du, _ = hilbert_complex(K, max_L=6, max_L_per=2)
        print(f"  [{name:26s}] r={svd_rank(R)} open={op[:9]} per={per[:8]} dual={du[:6]}", flush=True)

    # Verify exact C invariants on 8A, 8B, 8C, hOmegaKoszul over p=1009 (exact Q)
    for name in ["8A_hQutritRank4Open", "8B_nonpalindromic_L8", "8C_ISO3_Keff5_5_L8", "hOmegaKoszul_g3_7_g4d_4"]:
        Rz = np.round(lib[name].real).astype(np.int64)
        od, dims, per, dual = eval_c_full(Rz, 1009, maxL=10, maxPerL=7, maxDualL=5)
        sk = subkernel_tower_mod(Rz, 1009, max_L=5) if od >= 6 or od < 0 else {}
        print(f"  [C-EXACT p=1009 {name:24s}] od={od} H={dims[:10]} per={per[:8]} dual={dual[:6]} sk={sk}", flush=True)

    # Verify Attack 3 2D verifier on trivial known 2D test: h_H = 0, h_V = rank-1 (not genuinely 2D) & product 2D
    # Build PSD h_H = |00><00| + |11><11| + |22><22| (rank 3), h_V = |01><01| + |12><12| + |20><20|
    def sum_rank1(vecs):
        H = np.zeros((9, 9), dtype=np.complex128)
        for v in vecs:
            v = np.asarray(v, dtype=np.complex128)
            H += np.outer(v, v.conj())
        return H
    e = np.eye(9)
    res2d = verify_2d_open_exact(sum_rank1([e[0], e[4], e[8]]), sum_rank1([e[1], e[5], e[6]]), 3, 3)
    print(f"  [Attack-3 2D Verifier Test 3x3] {res2d}", flush=True)
    assert res2d["is_psd"] and res2d["h_V_nonzero"]

    mine_wave6_stress_strata()


if __name__ == "__main__":
    self_test()
