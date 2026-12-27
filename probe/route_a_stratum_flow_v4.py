#!/usr/bin/env python3
"""
Route A — Target A2 (v4):
  Part 1: Inspect ALL special roots (inf & bail) along 1-param lines of hQutritOpen & hQutritPer up to L = 64!
  Part 2: Exact 2D Moduli Plane Scans around hQutritOpen (e.g. a*xx - xy - xz + b*yy + c*zy, ALL 101x101 points!)
          and around hQutritPer (ALL 101x101 points in key 2D planes!).
  Part 3: Non-Monomial / Deformed Artin-Schelter Regular / Sklyanin / Dense Gr(3,9) high-syzygy search
          (specifically targeting d_3 >= 10 WITHOUT rank-1 relations!).
  Part 4: Dedicated Period-3/2/4 Periodic Basin-Hopping + Open Basin-Hopping + Exhaustive 2D Classical Diagonal d=3!
"""
import os
import sys
import time
import subprocess

C_V4 = r"""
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
    for (int i = 2; i < p; i++)
        INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

static uint64_t rng_state = 202612271150ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }

#define MAX_L 66
#define MAX_DIM 96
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
        for (int j = 0; j < 9; j++) { int v = R[i*9+j] % P; if (v < 0) v += P; M[i][j] = v; }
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
            for (int j = 0; j < 9; j++) { int nv = (int)((M[i][j] - (int64_t)fac * M[rk][j]) % P); if (nv < 0) nv += P; M[i][j] = nv; }
        }
        rk++;
    }
    return rk;
}

static int rref_R(int r, int *R) {
    for (int i = 0; i < r * 9; i++) { int v = R[i] % P; if (v < 0) v += P; R[i] = v; }
    int rk = 0;
    for (int c = 0; c < 9 && rk < r; c++) {
        int f = -1;
        for (int i = rk; i < r; i++) if (R[i*9+c]) { f = i; break; }
        if (f < 0) continue;
        for (int j = 0; j < 9; j++) { int t = R[rk*9+j]; R[rk*9+j] = R[f*9+j]; R[f*9+j] = t; }
        int inv = INV[R[rk*9+c]];
        for (int j = 0; j < 9; j++) R[rk*9+j] = (int)((int64_t)R[rk*9+j] * inv % P);
        for (int i = 0; i < r; i++) if (i != rk && R[i*9+c]) {
            int fac = R[i*9+c];
            for (int j = 0; j < 9; j++) { int nv = (int)((R[i*9+j] - (int64_t)fac * R[rk*9+j]) % P); if (nv < 0) nv += P; R[i*9+j] = nv; }
        }
        rk++;
    }
    return rk;
}

static int hilbert_open_d3(int r, const int *R, int maxL, int max_dim, int *dims) {
    dims[0] = 1; dims[1] = 3;
    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) R_prev[a][0][j] = (a == j) ? 1 : 0;

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = dims[L - 2], dim_l1 = dims[L - 1], n = dim_l1 * 3;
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
                            if (pv) { int nv = (int)((row_buf[c2] - (int64_t)val * pv) % P); if (nv < 0) nv += P; row_buf[c2] = nv; }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) prow[c2] = (int)((int64_t)row_buf[c2] * inv % P);
                        has_piv[col] = 1; n_pivs++; break;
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
                    if (ov) { int nv = (int)((prow[c2] - (int64_t)f * ov) % P); if (nv < 0) nv += P; prow[c2] = nv; }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has_piv[c] ? -1 : cnt++;
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++) memset(R_cur[a][i], 0, dim_l * sizeof(int));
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
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++) memcpy(R_prev[a][i], R_cur[a][i], dim_l * sizeof(int));
    }
    return -1;
}

static int hilbert_periodic_d3(int r, const int *R, int maxL, int max_dim, int *open_dims, int *per_dims) {
    open_dims[0] = 1; open_dims[1] = 3; per_dims[0] = 1; per_dims[1] = 3;
    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) { R_prev[a][0][j] = (a == j) ? 1 : 0; L_prev[a][0][j] = (a == j) ? 1 : 0; }
    for (int u = 0; u < 3; u++) { prev_v[u] = 0; prev_c[u] = u; }

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = open_dims[L - 2], dim_l1 = open_dims[L - 1], n = dim_l1 * 3;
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
                            if (pv) { int nv = (int)((row_buf[c2] - (int64_t)val * pv) % P); if (nv < 0) nv += P; row_buf[c2] = nv; }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) prow[c2] = (int)((int64_t)row_buf[c2] * inv % P);
                        has_piv[col] = 1; n_pivs++; break;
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
                    if (ov) { int nv = (int)((prow[c2] - (int64_t)f * ov) % P); if (nv < 0) nv += P; prow[c2] = nv; }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) {
            if (has_piv[c]) np_idx[c] = -1;
            else { np_idx[c] = cnt; cur_v[cnt] = c / 3; cur_c[cnt] = c % 3; cnt++; }
        }
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++) memset(R_cur[a][i], 0, dim_l * sizeof(int));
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
                            if (src[j]) { per_row[j] = (int)((per_row[j] + (int64_t)c * src[j]) % P); any = 1; }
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
                            if (pv) { int nv = (int)((per_row[c2] - (int64_t)val * pv) % P); if (nv < 0) nv += P; per_row[c2] = nv; }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = per_piv[col];
                        for (int c2 = col; c2 < dim_l; c2++) prow[c2] = (int)((int64_t)per_row[c2] * inv % P);
                        per_has_piv[col] = 1; per_pivs++; break;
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
        for (int j = 0; j < 9; j++) { if (j) printf(","); printf("%d", Rc[i * 9 + j]); }
    }
    printf("] open=[");
    int lim = (L > 0 && L < MAX_L) ? L : 22;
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

/* PART 1: Inspect the exact special roots (inf & bail) of pos=18,22,25 around hQutritOpen mod 10007 up to L=60! */
static void part1_special_roots(void) {
    int p = 10007;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    int R_open[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,0,0, 0,0,0,
        1,p-1,p-1, 0,p-1,0, 0,p-1,0
    };
    printf("=== PART 1: Special roots on 1-param lines pos=18,22,25 of hQutritOpen mod %d (up to L=60) ===\n", p);
    int interesting[3] = {18, 22, 25};
    for (int ii = 0; ii < 3; ii++) {
        int pos = interesting[ii];
        int R_try[27]; memcpy(R_try, R_open, sizeof(R_try));
        for (int t = 0; t < p; t++) {
            R_try[pos] = t;
            if (rank_R(3, R_try) < 3) continue;
            int L = hilbert_open_d3(3, R_try, 60, 90, dims);
            if (L != 14) {
                printf("  pos=%d t=%d (signed=%d): L=%d dims=", pos, t, t <= p/2 ? t : t-p, L);
                int lim = (L > 0) ? L : 24;
                for (int k = 0; k <= lim; k++) printf("%s%d", k ? "," : "", dims[k]);
                printf("\n");
                if (L == -1 && dims[24] <= 30) {
                    int Lp = hilbert_periodic_d3(3, R_try, 30, 60, dims, pdims);
                    printf("     -> periodic L=%d per=", Lp);
                    int pl = (Lp > 0) ? Lp : 20;
                    for (int k = 2; k <= pl; k++) printf("%s%d", k > 2 ? "," : "", pdims[k]);
                    printf("\n");
                }
                fflush(stdout);
            }
        }
    }
}

/* PART 2: Exact 2D Moduli Plane Scans around hQutritOpen (b, c in F_101^2) and (r2_xy, r2_yy), etc.! */
static void part2_moduli_planes(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    printf("\n=== PART 2A: Exact 2D Plane (b*yy + c*zy) in r2 of hQutritOpen mod %d (101x101) ===\n", p);
    int hist[60]; memset(hist, 0, sizeof(hist));
    int n_inf = 0, n_bail = 0, max_fin = 0;
    int R[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,0,0, 0,0,0,
        1,p-1,p-1, 0,0,0, 0,0,0
    };
    for (int b = 0; b < p; b++) {
        R[22] = b;
        for (int c = 0; c < p; c++) {
            R[25] = c;
            int L = hilbert_open_d3(3, R, 40, 64, dims);
            if (L > 0) {
                if (L < 60) hist[L]++;
                if (L > max_fin) max_fin = L;
                if (L >= 15) print_R("PART2A_HIT_OPEN", p, 3, R, L, dims, NULL);
            } else if (L == -1) {
                n_inf++;
                /* Also check periodic on EVERY inf point in this 2D plane! */
                if (dims[40] <= 24) {
                    int Lp = hilbert_periodic_d3(3, R, 30, 50, dims, pdims);
                    if (Lp >= 12) print_R("PART2A_HIT_PER", p, 3, R, Lp, dims, pdims);
                }
            } else n_bail++;
        }
    }
    printf("PART2A (b*yy, c*zy): max_fin=%d inf=%d bail=%d dist=", max_fin, n_inf, n_bail);
    for (int k = 2; k <= 40; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
    printf("\n");

    printf("\n=== PART 2B: Exact 2D Plane (r1_yy = a, r2_xx = b) & (r2_xy = a, r2_yx = b) around hQutritOpen mod %d ===\n", p);
    int pairs[4][2] = {{13, 18}, {13, 22}, {19, 21}, {18, 24}};
    for (int pi = 0; pi < 4; pi++) {
        int p1 = pairs[pi][0], p2 = pairs[pi][1];
        int R0[27] = {
            0,0,0, 0,0,0, 0,0,1,
            0,0,p-1, 1,0,0, 0,0,0,
            1,p-1,p-1, 0,p-1,0, 0,p-1,0
        };
        memset(hist, 0, sizeof(hist)); n_inf = 0; n_bail = 0; max_fin = 0;
        for (int a = 0; a < p; a++) {
            R0[p1] = a;
            for (int b = 0; b < p; b++) {
                R0[p2] = b;
                if (rank_R(3, R0) < 3) continue;
                int L = hilbert_open_d3(3, R0, 36, 60, dims);
                if (L > 0) {
                    if (L < 60) hist[L]++;
                    if (L > max_fin) max_fin = L;
                    if (L >= 15) print_R("PART2B_HIT_OPEN", p, 3, R0, L, dims, NULL);
                } else if (L == -1) {
                    n_inf++;
                    if (dims[36] <= 24) {
                        int Lp = hilbert_periodic_d3(3, R0, 30, 50, dims, pdims);
                        if (Lp >= 12) print_R("PART2B_HIT_PER", p, 3, R0, Lp, dims, pdims);
                    }
                } else n_bail++;
            }
        }
        printf("  plane (%d,%d): max_fin=%d inf=%d bail=%d dist(>=10)=", p1, p2, max_fin, n_inf, n_bail);
        for (int k = 10; k <= 36; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        fflush(stdout);
    }
}

/* PART 3: Non-Monomial / Deformed Artin-Schelter Regular / Sklyanin / Dense Gr(3,9) Search! */
static void part3_nonmonomial_and_asregular(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    printf("\n=== PART 3: Deformed AS-Regular / Sklyanin / Commutative & Dense d3>=10 Search mod %d ===\n", p);
    int hist_open[60], hist_per[60];
    memset(hist_open, 0, sizeof(hist_open));
    memset(hist_per, 0, sizeof(hist_per));
    int best_open = 0, best_per = 0;

    /* 3A: Deformed Sklyanin / Quantum P^2 / Commutative families:
       r0 = a*xy + b*yx + c*zz (+ perturbations)
       r1 = a*yz + b*zy + c*xx (+ perturbations)
       r2 = a*zx + b*xz + c*yy (+ perturbations)
       (Exact Sklyanin algebra has Hilbert 1,3,6,10,15,21,28... for ALL generic (a,b,c)!)
       Breaking cyclic symmetry by 1-4 entries creates high-syzygy non-monomial finite-death algebras! */
    for (int trial = 0; trial < 40000; trial++) {
        int R[27]; memset(R, 0, sizeof(R));
        int mode = trial % 4;
        if (mode == 0) {
            /* Perturbed Sklyanin */
            int a = 1 + rand_mod(p - 1), b = 1 + rand_mod(p - 1), c = rand_mod(p);
            R[1] = a; R[3] = b; R[8] = c;
            R[9+5] = a; R[9+7] = b; R[9+0] = c;
            R[18+6] = a; R[18+2] = b; R[18+4] = c;
            int npert = 1 + rand_mod(4);
            for (int k = 0; k < npert; k++) R[rand_mod(27)] = rand_mod(p);
        } else if (mode == 1) {
            /* Perturbed q-commutative (xy - q1 yx, yz - q2 zy, zx - q3 xz) + 1..3 terms */
            R[1] = 1; R[3] = (p - 1 - rand_mod(5) + p) % p;
            R[9+5] = 1; R[9+7] = (p - 1 - rand_mod(5) + p) % p;
            R[18+6] = 1; R[18+2] = (p - 1 - rand_mod(5) + p) % p;
            int npert = 1 + rand_mod(4);
            for (int k = 0; k < npert; k++) R[rand_mod(27)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(3));
        } else if (mode == 2) {
            /* Perturbed nilpotent / Heisenberg / Jordan-plane: xy - yx - xx, yz - zy - yy, ... */
            R[1] = 1; R[3] = p - 1; R[0] = rand_mod(3) - 1; if (R[0] < 0) R[0] += p;
            R[9+5] = 1; R[9+7] = p - 1; R[9+4] = rand_mod(3) - 1; if (R[9+4] < 0) R[9+4] += p;
            R[18+6] = 1; R[18+2] = p - 1; R[18+8] = rand_mod(3) - 1; if (R[18+8] < 0) R[18+8] += p;
            int npert = 1 + rand_mod(3);
            for (int k = 0; k < npert; k++) R[rand_mod(27)] = rand_mod(p);
        } else {
            /* Perturbed Type-H / 2-generator+1-rank1 or rank-2 skew pairs */
            for (int r = 0; r < 3; r++) {
                int nt = 2 + rand_mod(4);
                for (int k = 0; k < nt; k++) R[r*9 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2));
            }
        }
        if (rank_R(3, R) < 3) continue;
        int Lo = hilbert_open_d3(3, R, 34, 54, dims);
        if (Lo > 0) {
            if (Lo < 60) hist_open[Lo]++;
            if (Lo > best_open) best_open = Lo;
            if (Lo >= 13) print_R("PART3_OPEN13+", p, 3, R, Lo, dims, NULL);
        } else if (Lo == -1 && dims[34] <= 24) {
            int Lp = hilbert_periodic_d3(3, R, 30, 48, dims, pdims);
            if (Lp > 0) {
                if (Lp < 60) hist_per[Lp]++;
                if (Lp > best_per) best_per = Lp;
                if (Lp >= 11) print_R("PART3_PER11+", p, 3, R, Lp, dims, pdims);
            }
        }
    }
    printf("PART3 open_dist (best=%d):", best_open);
    for (int k = 2; k <= 34; k++) if (hist_open[k]) printf(" %d:%d", k, hist_open[k]);
    printf("\nPART3 per_dist (best=%d):", best_per);
    for (int k = 2; k <= 30; k++) if (hist_per[k]) printf(" %d:%d", k, hist_per[k]);
    printf("\n");
    fflush(stdout);
}

/* PART 4A: Period-3/2/4/General Periodic Basin-Hopping */
static void part4_periodic_and_2d(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    printf("\n=== PART 4A: Periodic Basin-Hopping across cyc3/cyc2/cyc4/all mod %d ===\n", p);
    int masks[4][9] = {
        {1,0,1, 1,1,0, 0,1,1},
        {1,0,1, 0,1,1, 1,1,1},
        {0,0,1, 1,1,0, 0,1,1},
        {1,1,1, 1,1,1, 1,1,1}
    };
    const char *mnames[4] = {"cyc3(6col)", "cyc2(7col)", "cyc4(5col)", "all(9col)"};

    for (int mi = 0; mi < 4; mi++) {
        int cols[9], nc = 0;
        for (int j = 0; j < 9; j++) if (masks[mi][j]) cols[nc++] = j;
        int best_L = 0, hist[40]; memset(hist, 0, sizeof(hist));
        for (int rs = 0; rs < 40; rs++) {
            int cur[27]; memset(cur, 0, sizeof(cur));
            if (mi == 0 && rs < 6) {
                cur[8] = 1;
                cur[9+3] = 1; cur[9+2] = p-1; cur[9+4] = p-1;
                cur[18+0] = 3; cur[18+2] = p-1; cur[18+4] = p-1; cur[18+7] = p-1;
                if (rs > 0) for (int k=0; k<2; k++) cur[rand_mod(3)*9 + cols[rand_mod(nc)]] = rand_mod(p);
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
            for (int sw = 0; sw < 25; sw++) {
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
                    if (L >= 12) print_R("PART4A_HIT_PER", p, 3, R_try, L, dims, pdims);
                    int sc = (L > 0) ? (L * 1000 + pdims[L-1] * 10) : (L == -1 ? 5000 : 500);
                    if (sc > best_sc) { best_sc = sc; best_t = t; }
                }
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

    /* PART 4B: Exhaustive 2D Classical Diagonal Qutrit (d = 3) Square-Lattice Cutoff! */
    printf("\n=== PART 4B: Exhaustive 2D Classical Diagonal Qutrit (d = 3) Square-Lattice Cutoff ===\n");
    int hist2[12]; memset(hist2, 0, sizeof(hist2));
    int best_L = 0, best_H = 0, best_V = 0;
    for (int H = 0; H < 512; H++) {
        for (int V = H; V < 512; V++) {
            if (((H & V) & 0x111) != 0) continue;
            /* Check L = 2..6 */
            int died = -1;
            for (int L = 2; L <= 6; L++) {
                int n_states = 1; for (int i=0; i<L; i++) n_states *= 3;
                static int valid[729];
                static uint8_t cur_dp[729], nxt_dp[729];
                int nv = 0;
                for (int s = 0; s < n_states; s++) {
                    int tmp = s, prev = tmp % 3; tmp /= 3; int ok = 1;
                    for (int i = 1; i < L; i++) {
                        int c = tmp % 3; tmp /= 3;
                        if (!((H >> (prev * 3 + c)) & 1)) { ok = 0; break; }
                        prev = c;
                    }
                    if (ok) { valid[nv] = s; cur_dp[nv] = 1; nv++; }
                }
                if (nv == 0) { died = L; break; }
                int ok_grid = 1;
                for (int row = 1; row < L; row++) {
                    memset(nxt_dp, 0, nv);
                    int any = 0;
                    for (int i = 0; i < nv; i++) {
                        if (!cur_dp[i]) continue;
                        int s1 = valid[i];
                        for (int j = 0; j < nv; j++) {
                            if (nxt_dp[j]) continue;
                            int a = s1, b = valid[j], ok = 1;
                            for (int c = 0; c < L; c++) {
                                if (!((V >> ((a % 3) * 3 + (b % 3))) & 1)) { ok = 0; break; }
                                a /= 3; b /= 3;
                            }
                            if (ok) { nxt_dp[j] = 1; any = 1; }
                        }
                    }
                    if (!any) { ok_grid = 0; break; }
                    memcpy(cur_dp, nxt_dp, nv);
                }
                if (!ok_grid) { died = L; break; }
            }
            if (died > 0) {
                hist2[died]++;
                if (died > best_L) { best_L = died; best_H = H; best_V = V; }
                if (died >= 5) printf("  2D_DIAG_HIT L=%d H=0x%03x V=0x%03x\n", died, H, V);
            } else {
                hist2[11]++;
            }
        }
    }
    printf("2D_DIAG_D3 best_finite_L=%d (H=0x%03x, V=0x%03x) dist=", best_L, best_H, best_V);
    for (int k = 2; k <= 6; k++) if (hist2[k]) printf(" %d:%d", k, hist2[k]);
    printf(" surv6=%d\n", hist2[11]);
    fflush(stdout);
}

int main(void) {
    part1_special_roots();
    part2_moduli_planes();
    part3_nonmonomial_and_asregular();
    part4_periodic_and_2d();
    return 0;
}
"""


def main():
    workdir = "/tmp/route_a_v4"
    os.makedirs(workdir, exist_ok=True)
    c_path = os.path.join(workdir, "stratum_v4.c")
    bin_path = os.path.join(workdir, "stratum_v4")
    with open(c_path, "w") as f:
        f.write(C_V4)
    t0 = time.time()
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    print(f"[C] Compiled stratum_v4 in {time.time() - t0:.2f}s", flush=True)
    t1 = time.time()
    proc = subprocess.Popen([bin_path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout:
        print(line, end="", flush=True)
    proc.wait()
    print(f"\n[DONE] stratum_v4 finished in {time.time() - t1:.2f}s", flush=True)


if __name__ == "__main__":
    main()
