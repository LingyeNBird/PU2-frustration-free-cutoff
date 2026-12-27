#!/usr/bin/env python3
"""
Route A — Target A2 (v3): Laser-Guided Determinantal Stratum Cartographer & Algebraic Record Hunter
for d = 3 (qutrits):
  Exp 1: High-prime (p = 10007) exact 1-parameter & 2-parameter stratum scan around hQutritOpen (L=14)
         and hQutritPer (per L=11), mapping the exact moduli family F_14 & searching for det C_14(t) = 0 roots!
  Exp 2: Exhaustive/broad census of high-syzygy (r0, r1) pairs (zz + sparse binomial/trinomial) paired with
         random & line-swept r2 over F_101 and F_1009, recording ALL distinct Hilbert series with open L >= 13
         or periodic L >= 10!
  Exp 3: Simulated Annealing / Basin-Hopping Line-Sweep over Gr(3, 9)(F_p) (both unrestricted & r0=zz stratum)
         for 1D Open (target >= 15) and 1D Periodic via Bounded-Growth Open-Infinite Mining (target >= 12)!
  Exp 4: Exact 2D Classical Diagonal Qutrit (d = 3) square-lattice cutoff census!
  Exp 5: Exact Rational / Algebraic (Number-Field / Hensel + PSLQ) lifting & verification of every new record!
"""
import os
import sys
import time
import subprocess

C_V3 = r"""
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

static uint64_t rng_state = 202612271135ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }

#define MAX_L 56
#define MAX_DIM 72
#define MAX_COLS (MAX_DIM * 3)

static int R_prev[3][MAX_DIM][MAX_DIM];
static int R_cur[3][MAX_DIM][MAX_DIM];
static int L_prev[3][MAX_DIM][MAX_DIM];
static int L_cur[3][MAX_DIM][MAX_DIM];
static int prev_v[MAX_DIM], prev_c[MAX_DIM];
static int cur_v[MAX_DIM], cur_c[MAX_DIM];

static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS];
static int row_buf[MAX_COLS];

static int per_piv[MAX_DIM][MAX_DIM];
static uint8_t per_has_piv[MAX_DIM];
static int per_row[MAX_DIM];
static int tmp_lr[3][3][MAX_DIM];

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

static int hilbert_periodic_d3(int r, const int *R, int maxL, int max_dim, int *open_dims, int *per_dims) {
    open_dims[0] = 1; open_dims[1] = 3;
    per_dims[0] = 1; per_dims[1] = 3;
    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) {
            R_prev[a][0][j] = (a == j) ? 1 : 0;
            L_prev[a][0][j] = (a == j) ? 1 : 0;
        }
    for (int u = 0; u < 3; u++) { prev_v[u] = 0; prev_c[u] = u; }

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = open_dims[L - 2], dim_l1 = open_dims[L - 1];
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
        if (dim_l == 0) { per_dims[L] = 0; return L; }
        if (dim_l > max_dim) return -2;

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
            if (has_piv[c]) np_idx[c] = -1;
            else { np_idx[c] = cnt; cur_v[cnt] = c / 3; cur_c[cnt] = c % 3; cnt++; }
        }
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++)
                memset(R_cur[a][i], 0, dim_l * sizeof(int));
        for (int i = 0; i < dim_l1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) R_cur[c][i][np_idx[col]] = 1;
                else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0) R_cur[c][i][np_idx[k]] = P - v;
                    }
                }
            }
        }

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
                for (int a = 0; a < 3; a++)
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

        for (int b = 0; b < 3; b++) {
            for (int u = 0; u < dim_l1; u++) {
                int v_u = prev_v[u], c_u = prev_c[u];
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
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++) {
                memcpy(R_prev[a][i], R_cur[a][i], dim_l * sizeof(int));
                memcpy(L_prev[a][i], L_cur[a][i], dim_l * sizeof(int));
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

/* EXP 1: Exact 10007-prime stratum scan around hQutritOpen & hQutritPer! */
static void exp1_stratum_cartography(void) {
    int p = 10007;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];

    printf("\n=== EXP 1A: Exact 1-param lines around hQutritOpen mod %d ===\n", p);
    int R_open[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,0,0, 0,0,0,
        1,p-1,p-1, 0,p-1,0, 0,p-1,0
    };
    int R_try[27];
    for (int pos = 0; pos < 27; pos++) {
        memcpy(R_try, R_open, sizeof(R_try));
        int hist[60]; memset(hist, 0, sizeof(hist));
        int n_inf = 0, n_bail = 0, max_fin = 0;
        for (int t = 0; t < p; t++) {
            R_try[pos] = t;
            if (rank_R(3, R_try) < 3) continue;
            int L = hilbert_open_d3(3, R_try, 32, 56, dims);
            if (L > 0) {
                if (L < 60) hist[L]++;
                if (L > max_fin) max_fin = L;
                if (L >= 15) print_R("EXP1A_HIT_OPEN", p, 3, R_try, L, dims, NULL);
            } else if (L == -1) {
                n_inf++;
            } else {
                n_bail++;
            }
        }
        /* Only print interesting lines where max_fin >= 14 or multiple deaths appear */
        printf("  pos=%2d (row %d col %d): max_fin=%2d inf=%d bail=%d dist=", pos, pos/9, pos%9, max_fin, n_inf, n_bail);
        for (int k = 2; k <= 32; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        fflush(stdout);
    }

    printf("\n=== EXP 1B: Exact 1-param lines around hQutritPer mod %d (periodic) ===\n", p);
    int R_per[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,p-1,0, 0,0,0,
        3,0,p-1, 0,p-1,0, 0,p-1,0
    };
    for (int pos = 0; pos < 27; pos++) {
        memcpy(R_try, R_per, sizeof(R_try));
        int hist[60]; memset(hist, 0, sizeof(hist));
        int n_inf = 0, n_bail = 0, max_fin = 0;
        for (int t = 0; t < 2000; t++) {
            R_try[pos] = (t < 1000) ? t : (p - (t - 999));
            if (rank_R(3, R_try) < 3) continue;
            int L = hilbert_periodic_d3(3, R_try, 28, 48, dims, pdims);
            if (L > 0) {
                if (L < 60) hist[L]++;
                if (L > max_fin) max_fin = L;
                if (L >= 12) print_R("EXP1B_HIT_PER", p, 3, R_try, L, dims, pdims);
            } else if (L == -1) n_inf++;
            else n_bail++;
        }
        printf("  pos=%2d (row %d col %d): max_per=%2d inf=%d bail=%d dist=", pos, pos/9, pos%9, max_fin, n_inf, n_bail);
        for (int k = 2; k <= 28; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        fflush(stdout);
    }
}

/* EXP 2: Random/stratified survey of the 7-param r2 family for (zz, yx - xz) + 1000 sparse (r0, r1) pairs! */
static void exp2_syzygy_families(void) {
    int p = 1009;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    int hist_open[60], hist_per[60];
    memset(hist_open, 0, sizeof(hist_open));
    memset(hist_per, 0, sizeof(hist_per));

    printf("\n=== EXP 2A: Survey of (zz, yx-xz, r2) with sparse & dense r2 mod %d ===\n", p);
    int best_open = 0, best_per = 0;
    /* Mask patterns for r2 (which entries are nonzero) */
    for (int trial = 0; trial < 40000; trial++) {
        int R[27];
        memset(R, 0, sizeof(R));
        R[8] = 1; /* zz */
        R[9 + 3] = 1; R[9 + 2] = p - 1; /* yx - xz */
        if (trial < 15000) {
            /* Random sparse mask of 3..6 nonzero entries in r2 (excluding zz, xz) */
            int k_nz = 3 + rand_mod(4);
            int cols[7] = {0, 1, 3, 4, 5, 6, 7};
            for (int j = 0; j < k_nz; j++) {
                int c = cols[rand_mod(7)];
                R[18 + c] = (trial < 7500) ? ((rand_mod(2) ? 1 : p - 1)) : (1 + rand_mod(p - 1));
            }
        } else if (trial < 30000) {
            /* Include a 3rd term in r1 as well! e.g. yx - xz + a * (yy or xy or yz or zx or zy) */
            int c1 = rand_mod(8);
            R[9 + c1] = (rand_mod(2) ? 1 : p - 1) * (1 + rand_mod(5));
            int k_nz = 3 + rand_mod(5);
            for (int j = 0; j < k_nz; j++) R[18 + rand_mod(8)] = (trial < 22500) ? (rand_mod(2) ? 1 : p - 1) : (1 + rand_mod(p - 1));
        } else {
            /* Completely general r2 with random sparse r1 (2-3 terms) and r0 = zz */
            int k1 = 2 + rand_mod(2);
            for (int j = 0; j < k1; j++) R[9 + rand_mod(8)] = (rand_mod(2) ? 1 : p - 1);
            int k2 = 3 + rand_mod(5);
            for (int j = 0; j < k2; j++) R[18 + rand_mod(8)] = (rand_mod(2) ? 1 : p - 1);
        }
        if (rank_R(3, R) < 3) continue;
        int Lo = hilbert_open_d3(3, R, 34, 52, dims);
        if (Lo > 0) {
            if (Lo < 60) hist_open[Lo]++;
            if (Lo >= 14) {
                if (Lo > best_open) best_open = Lo;
                if (Lo >= 15 || trial < 5000) print_R("EXP2A_OPEN", p, 3, R, Lo, dims, NULL);
            }
        } else if (Lo == -1 && dims[34] <= 24) {
            /* Bounded-growth open-infinite -> CHECK PERIODIC!! */
            int Lp = hilbert_periodic_d3(3, R, 30, 48, dims, pdims);
            if (Lp > 0) {
                if (Lp < 60) hist_per[Lp]++;
                if (Lp > best_per) best_per = Lp;
                if (Lp >= 11) print_R("EXP2A_PER", p, 3, R, Lp, dims, pdims);
            }
        }
    }
    printf("EXP2A open_dist (best=%d):", best_open);
    for (int k = 2; k <= 34; k++) if (hist_open[k]) printf(" %d:%d", k, hist_open[k]);
    printf("\nEXP2A per_dist (best=%d):", best_per);
    for (int k = 2; k <= 30; k++) if (hist_per[k]) printf(" %d:%d", k, hist_per[k]);
    printf("\n");
    fflush(stdout);

    /* EXP 2B: General sparse {-1,0,1} AND {-2,-1,0,1,2,3} mining across ALL (r0, r1, r2) with 1D open + periodic! */
    printf("\n=== EXP 2B: Massive Sparse & Bounded-Growth Periodic + Open Miner (120,000 samples mod %d) ===\n", p);
    memset(hist_open, 0, sizeof(hist_open));
    memset(hist_per, 0, sizeof(hist_per));
    best_open = 0; best_per = 0;
    int n_bounded_inf = 0;
    for (int trial = 0; trial < 120000; trial++) {
        int R[27];
        memset(R, 0, sizeof(R));
        int pat = trial % 6;
        if (pat == 0) {
            /* 1 monomial + 2 sparse (small coeffs in {-2,-1,1,2,3}) */
            R[rand_mod(9)] = 1;
            for (int r = 1; r < 3; r++) {
                int nt = 2 + rand_mod(4);
                for (int j = 0; j < nt; j++) {
                    int vals[5] = {1, p-1, 2, p-2, 3};
                    R[r * 9 + rand_mod(9)] = vals[rand_mod(5)];
                }
            }
        } else if (pat == 1) {
            /* 2 monomials + 1 dense/sparse */
            R[rand_mod(9)] = 1;
            R[9 + rand_mod(9)] = 1;
            int nt = 3 + rand_mod(5);
            for (int j = 0; j < nt; j++) R[18 + rand_mod(9)] = 1 + rand_mod(p - 1);
        } else if (pat == 2) {
            /* 1 rank-1 + 2 sparse {-1,1} */
            R[8] = 1;
            int nt1 = 2 + rand_mod(3);
            int nt2 = 3 + rand_mod(4);
            for (int j = 0; j < nt1; j++) R[9 + rand_mod(8)] = rand_mod(2) ? 1 : p - 1;
            for (int j = 0; j < nt2; j++) R[18 + rand_mod(8)] = rand_mod(2) ? 1 : p - 1;
        } else if (pat == 3) {
            /* Perturbations of hQutritPer's structure (zz, yx-xz+a*yy+b*..., c*xx+...) */
            R[8] = 1;
            R[9 + 3] = 1; R[9 + 2] = p - 1;
            R[9 + rand_mod(8)] = (rand_mod(2) ? 1 : p - 1) * (1 + rand_mod(3));
            for (int j = 0; j < 4 + rand_mod(3); j++) {
                int vals[6] = {1, p-1, 2, p-2, 3, p-3};
                R[18 + rand_mod(8)] = vals[rand_mod(6)];
            }
        } else if (pat == 4) {
            /* 3 sparse binomials/trinomials (no pure monomial!) */
            for (int r = 0; r < 3; r++) {
                int nt = 2 + rand_mod(3);
                for (int j = 0; j < nt; j++) R[r * 9 + rand_mod(9)] = rand_mod(2) ? 1 : p - 1;
            }
        } else {
            /* Periodic-product-state preserving: forbid ONLY vectors orthogonal to |012012..> (01, 12, 20)!
               Wait: a state |012012...> uses pairs (0,1), (1,2), (2,0) -> indices 1, 5, 6!
               If R vanishes on (0,1), (1,2), (2,0) (i.e. cols 1, 5, 6 are zero!), then |012012...> is ALWAYS open-FF!
               Wait: in hQutritPer, cols 1 (xy), 5 (yz), 6 (zx) ARE ALL ZERO!!
               OH!! THAT'S WHY hQutritPer ALLOWS |012012...>!!
               Mine the ENTIRE subspace of R supported on the 6 remaining monomials {xx, xz, yx, yy, zy, zz}! */
            int keep[6] = {0, 2, 3, 4, 7, 8};
            int vals[7] = {1, p-1, 2, p-2, 3, p-3, 4};
            for (int r = 0; r < 3; r++) {
                int nt = 1 + rand_mod(4);
                for (int j = 0; j < nt; j++) {
                    int col = keep[rand_mod(6)];
                    R[r * 9 + col] = (trial % 12 < 6) ? vals[rand_mod(7)] : (1 + rand_mod(p - 1));
                }
            }
        }
        if (rank_R(3, R) < 3) continue;
        int Lo = hilbert_open_d3(3, R, 34, 52, dims);
        if (Lo > 0) {
            if (Lo < 60) hist_open[Lo]++;
            if (Lo > best_open) best_open = Lo;
            if (Lo >= 15) print_R("EXP2B_HIT_OPEN", p, 3, R, Lo, dims, NULL);
            else if (Lo == 14) {
                /* Check if Hilbert series differs from hQutritOpen! */
                if (dims[5] != 16 || dims[6] != 17 || dims[13] != 1)
                    print_R("EXP2B_NEW14_OPEN", p, 3, R, Lo, dims, NULL);
            }
        } else if (Lo == -1 && dims[34] <= 26) {
            n_bounded_inf++;
            int Lp = hilbert_periodic_d3(3, R, 32, 48, dims, pdims);
            if (Lp > 0) {
                if (Lp < 60) hist_per[Lp]++;
                if (Lp > best_per) best_per = Lp;
                if (Lp >= 12) print_R("EXP2B_HIT_PER", p, 3, R, Lp, dims, pdims);
                else if (Lp >= 10) print_R("EXP2B_PER10+", p, 3, R, Lp, dims, pdims);
            }
        }
    }
    printf("EXP2B open_dist (best=%d):", best_open);
    for (int k = 2; k <= 34; k++) if (hist_open[k]) printf(" %d:%d", k, hist_open[k]);
    printf("\nEXP2B bounded_inf=%d per_dist (best=%d):", n_bounded_inf, best_per);
    for (int k = 2; k <= 32; k++) if (hist_per[k]) printf(" %d:%d", k, hist_per[k]);
    printf("\n");
    fflush(stdout);
}

/* EXP 3: Dedicated Period-3 / Period-2 / General-Support Periodic Miner (cols {xx, xz, yx, yy, zy, zz} etc.)
   plus Basin-Hopping Line-Sweep for BOTH Open (>=15) and Periodic (>=12)! */
static void exp3_periodic_and_open_basin(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];

    printf("\n=== EXP 3A: Deep Periodic Basin-Hopping inside {0,2,3,4,7,8} (|012012...> preserved!) & 7-col strata ===\n");
    /* If cols {1, 5, 6} are zero, |012012...> is ALWAYS a periodic ground state at L = 3, 6, 9, 12, ...!
       So ANY periodic death MUST occur at L not divisible by 3 (2,4,5,7,8,10,11,13,14,16,17,19,20,22,23,...)!!
       AND what if we preserve |00120012...> (period 4: pairs 00, 01, 12, 20 -> cols 0, 1, 5, 6 zero -> 5 cols left)?
       Or preserve |0101...> (period 2: pairs 01, 10 -> cols 1, 3 zero -> 7 cols left!)?
       Test ALL THREE periodic-cycle support families!! */
    int masks[4][9] = {
        {1,0,1, 1,1,0, 0,1,1}, /* Period-3 cycle 0->1->2->0 preserved: 6 cols (hQutritPer lives here!) */
        {1,0,1, 0,1,1, 1,1,1}, /* Period-2 cycle 0->1->0 preserved: 7 cols */
        {0,0,1, 1,1,0, 0,1,1}, /* Period-4 cycle 0->0->1->2->0 preserved: 5 cols */
        {1,1,1, 1,1,1, 1,1,1}  /* Unrestricted 9 cols */
    };
    const char *mnames[4] = {"cyc3(6col)", "cyc2(7col)", "cyc4(5col)", "all(9col)"};

    for (int mi = 0; mi < 4; mi++) {
        int cols[9], nc = 0;
        for (int j = 0; j < 9; j++) if (masks[mi][j]) cols[nc++] = j;
        int best_L = 0;
        int hist[40]; memset(hist, 0, sizeof(hist));

        /* 60 restarts of simulated annealing + line-sweep inside this column support */
        for (int rs = 0; rs < 60; rs++) {
            int cur[27]; memset(cur, 0, sizeof(cur));
            if (mi == 0 && rs < 5) {
                /* Seed near hQutritPer with random perturbation inside cyc3 */
                cur[8] = 1;
                cur[9+3] = 1; cur[9+2] = p-1; cur[9+4] = p-1;
                cur[18+0] = 3; cur[18+2] = p-1; cur[18+4] = p-1; cur[18+7] = p-1;
                if (rs > 0) {
                    for (int k = 0; k < 2; k++)
                        cur[rand_mod(3)*9 + cols[rand_mod(nc)]] = rand_mod(p);
                }
            } else {
                for (int r = 0; r < 3; r++) {
                    int nt = (r == 0 && rand_mod(2)) ? 1 : (2 + rand_mod(nc - 1));
                    for (int j = 0; j < nt; j++)
                        cur[r*9 + cols[rand_mod(nc)]] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(4));
                }
            }
            if (rank_R(3, cur) < 3) continue;
            int cur_L = hilbert_periodic_d3(3, cur, 30, 44, dims, pdims);
            int cur_sc = (cur_L > 0) ? cur_L * 1000 : (cur_L == -1 ? 4500 : 1000);

            for (int sw = 0; sw < 35; sw++) {
                int delta[27]; memset(delta, 0, sizeof(delta));
                int mode = rand_mod(3);
                if (mode == 0) delta[rand_mod(3)*9 + cols[rand_mod(nc)]] = 1;
                else if (mode == 1) {
                    delta[rand_mod(3)*9 + cols[rand_mod(nc)]] = 1;
                    delta[rand_mod(3)*9 + cols[rand_mod(nc)]] = 1 + rand_mod(p-1);
                } else {
                    int row = rand_mod(3);
                    for (int k = 0; k < nc; k++) delta[row*9 + cols[k]] = rand_mod(p);
                }
                int best_t = -1, best_sc = -1;
                int R_try[27];
                for (int t = 1; t < p; t++) {
                    for (int i = 0; i < 27; i++) R_try[i] = (cur[i] + t * delta[i]) % p;
                    if (rank_R(3, R_try) < 3) continue;
                    int L = hilbert_periodic_d3(3, R_try, 30, 44, dims, pdims);
                    if (L > 0 && L < 40) hist[L]++;
                    if (L > best_L) best_L = L;
                    if (L >= 12) print_R("EXP3A_HIT_PER", p, 3, R_try, L, dims, pdims);
                    int sc = (L > 0) ? (L * 1000 + pdims[L-1] * 10) : (L == -1 ? 5000 : 500);
                    if (sc > best_sc) { best_sc = sc; best_t = t; }
                }
                /* Basin-hopping acceptance: accept better, OR accept slightly worse with prob 1/5 */
                if (best_t > 0 && (best_sc >= cur_sc || (best_sc >= cur_sc - 2500 && rand_mod(5) == 0))) {
                    for (int i = 0; i < 27; i++) cur[i] = (cur[i] + best_t * delta[i]) % p;
                    cur_sc = best_sc;
                }
            }
        }
        printf("  mask=%s best_per=%d dist=", mnames[mi], best_L);
        for (int k = 2; k <= 30; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        fflush(stdout);
    }

    printf("\n=== EXP 3B: Basin-Hopping 1D Open Line-Sweep across p in {17, 29, 43, 61, 101} ===\n");
    int primes[] = {17, 29, 43, 61, 101};
    for (int pi = 0; pi < 5; pi++) {
        int pp = primes[pi];
        init_mod(pp);
        int best_L = 0;
        int hist[45]; memset(hist, 0, sizeof(hist));
        for (int rs = 0; rs < 60; rs++) {
            int cur[27]; memset(cur, 0, sizeof(cur));
            if (rs < 15) {
                /* Start from hQutritOpen + random 1-2 entry jump to escape local optimum */
                cur[8] = 1;
                cur[9+3] = 1; cur[9+2] = pp-1;
                cur[18+0] = 1; cur[18+1] = pp-1; cur[18+2] = pp-1; cur[18+4] = pp-1; cur[18+7] = pp-1;
                cur[18 + rand_mod(8)] = rand_mod(pp);
                if (rs >= 5) cur[9 + rand_mod(8)] = rand_mod(pp);
            } else if (rs < 40) {
                /* r0 = zz + sparse/random r1, r2 */
                cur[8] = 1;
                for (int i = 9; i < 27; i++) cur[i] = (rand_mod(3) == 0) ? rand_mod(pp) : 0;
            } else {
                for (int i = 0; i < 27; i++) cur[i] = rand_mod(pp);
            }
            if (rank_R(3, cur) < 3) continue;
            int cur_L = hilbert_open_d3(3, cur, 38, 56, dims);
            int cur_sc = (cur_L > 0) ? cur_L * 1000 : 3000;

            for (int sw = 0; sw < 35; sw++) {
                int delta[27]; memset(delta, 0, sizeof(delta));
                int m = rand_mod(4);
                if (m == 0) delta[rand_mod(27)] = 1;
                else if (m == 1) { delta[rand_mod(27)] = 1; delta[rand_mod(27)] = 1 + rand_mod(pp-1); }
                else if (m == 2) { int r = 1 + rand_mod(2); for (int j=0; j<9; j++) delta[r*9+j] = rand_mod(pp); }
                else { for (int i=0; i<27; i++) delta[i] = rand_mod(pp); }

                int best_t = -1, best_sc = -1;
                int R_try[27];
                for (int t = 1; t < pp; t++) {
                    for (int i = 0; i < 27; i++) R_try[i] = (cur[i] + t * delta[i]) % pp;
                    if (rank_R(3, R_try) < 3) continue;
                    int L = hilbert_open_d3(3, R_try, 38, 56, dims);
                    if (L > 0 && L < 45) hist[L]++;
                    if (L > best_L) best_L = L;
                    if (L >= 15) print_R("EXP3B_HIT_OPEN", pp, 3, R_try, L, dims, NULL);
                    int sc = (L > 0) ? (L * 1000 + dims[L-1] * 10) : (L == -1 && dims[38] <= 12 ? 12500 : 1000);
                    if (sc > best_sc) { best_sc = sc; best_t = t; }
                }
                if (best_t > 0 && (best_sc >= cur_sc || (best_sc >= cur_sc - 3000 && rand_mod(4) == 0))) {
                    for (int i = 0; i < 27; i++) cur[i] = (cur[i] + best_t * delta[i]) % pp;
                    cur_sc = best_sc;
                }
            }
        }
        printf("  open p=%3d best_L=%2d dist(>=10):", pp, best_L);
        for (int k = 10; k <= 38; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        fflush(stdout);
    }
}

/* EXP 4: Exhaustive 2D Classical Diagonal Qutrit (d = 3) Square-Lattice Cutoff Census!
   Each pair (H, V) is two 3x3 boolean adjacency matrices (9 bits each, 512 x 512 = 262,144 pairs).
   Test frustration-freeness on L x L grid up to L = 8 via exact row-transfer bitmask DP (3^L states for L<=8)! */
static int check_2d_diag_d3(int maskH, int maskV, int maxL) {
    /* Precompute valid horizontal rows of length L */
    for (int L = 2; L <= maxL; L++) {
        int n_states = 1;
        for (int i = 0; i < L; i++) n_states *= 3;
        /* Only store valid horizontal rows */
        static int valid[6561];
        static uint8_t cur_dp[6561], nxt_dp[6561];
        int nv = 0;
        for (int s = 0; s < n_states; s++) {
            int tmp = s, prev = tmp % 3; tmp /= 3;
            int ok = 1;
            for (int i = 1; i < L; i++) {
                int c = tmp % 3; tmp /= 3;
                if (!((maskH >> (prev * 3 + c)) & 1)) { ok = 0; break; }
                prev = c;
            }
            if (ok) { valid[nv] = s; cur_dp[nv] = 1; nv++; }
        }
        if (nv == 0) return L;
        /* Run L-1 vertical steps */
        for (int row = 1; row < L; row++) {
            memset(nxt_dp, 0, nv);
            int any = 0;
            for (int i = 0; i < nv; i++) {
                if (!cur_dp[i]) continue;
                int s1 = valid[i];
                for (int j = 0; j < nv; j++) {
                    if (nxt_dp[j]) continue;
                    int s2 = valid[j];
                    int a = s1, b = s2, ok = 1;
                    for (int c = 0; c < L; c++) {
                        if (!((maskV >> ((a % 3) * 3 + (b % 3))) & 1)) { ok = 0; break; }
                        a /= 3; b /= 3;
                    }
                    if (ok) { nxt_dp[j] = 1; any = 1; }
                }
            }
            if (!any) return L;
            memcpy(cur_dp, nxt_dp, nv);
        }
    }
    return -1;
}

static void exp4_2d_classical_d3(void) {
    printf("\n=== EXP 4: Exhaustive 2D Classical Diagonal Qutrit (d = 3) Square-Lattice Cutoff ===\n");
    /* Prune: if H and V share a common self-loop (0->0, 1->1, or 2->2), infinite!
       Also skip H > V by symmetry (H <-> V transposes the grid). */
    int hist[12]; memset(hist, 0, sizeof(hist));
    int best_L = 0, best_H = 0, best_V = 0;
    for (int H = 0; H < 512; H++) {
        for (int V = H; V < 512; V++) {
            /* Common self-loop -> constant tiling works for all L! */
            if (((H & V) & 0x111) != 0) continue;
            /* Fast check L <= 5 first */
            int L = check_2d_diag_d3(H, V, 5);
            if (L == -1) {
                /* Check if it survives L=6,7,8 or actually dies! */
                L = check_2d_diag_d3(H, V, 7);
            }
            if (L > 0) {
                hist[L]++;
                if (L > best_L) { best_L = L; best_H = H; best_V = V; }
                if (L >= 5) printf("  2D_DIAG_HIT L=%d H=0x%03x V=0x%03x\n", L, H, V);
            } else {
                hist[11]++;
            }
        }
    }
    printf("2D_DIAG_D3 best_finite_L=%d (H=0x%03x, V=0x%03x) dist=", best_L, best_H, best_V);
    for (int k = 2; k <= 7; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
    printf(" surv7=%d\n", hist[11]);
    fflush(stdout);
}

int main(void) {
    exp1_stratum_cartography();
    exp2_syzygy_families();
    exp3_periodic_and_open_basin();
    exp4_2d_classical_d3();
    return 0;
}
"""


def main():
    workdir = "/tmp/route_a_v3"
    os.makedirs(workdir, exist_ok=True)
    c_path = os.path.join(workdir, "stratum_v3.c")
    bin_path = os.path.join(workdir, "stratum_v3")
    with open(c_path, "w") as f:
        f.write(C_V3)
    t0 = time.time()
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    print(f"[C] Compiled stratum_v3 in {time.time() - t0:.2f}s", flush=True)
    t1 = time.time()
    proc = subprocess.Popen([bin_path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    hits_open, hits_per = [], []
    for line in proc.stdout:
        line = line.rstrip("\n")
        print(line, flush=True)
        if "HIT_OPEN" in line or "NEW14_OPEN" in line:
            hits_open.append(line)
        if "HIT_PER" in line:
            hits_per.append(line)
    proc.wait()
    print(f"\n[DONE] stratum_v3 finished in {time.time() - t1:.2f}s | open_hits={len(hits_open)} per_hits={len(hits_per)}", flush=True)

    # Exact Q rational reconstruction & verification on any hits!
    if hits_open or hits_per:
        sys.path.insert(0, "/content/pu2_route_a")
        from route_a_stratum_flow_v2 import parse_and_lift_hits
        if hits_open:
            print("\n=== Verifying 1D Open Hits over Exact Q ===", flush=True)
            parse_and_lift_hits(hits_open, check_periodic=False)
        if hits_per:
            print("\n=== Verifying 1D Periodic Hits over Exact Q ===", flush=True)
            parse_and_lift_hits(hits_per, check_periodic=True)


if __name__ == "__main__":
    main()
