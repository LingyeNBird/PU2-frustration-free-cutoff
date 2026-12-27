#!/usr/bin/env python3
"""
Route A — Target A2 (v5):
  Part 1: Exact Cubic-Syzygy (d_3 >= 10) Dense Non-Monomial Rank-3 Algebra Miner via
          fixed points of T_{x,y,z} = sum_k B_{x,k} T_{y,z,k} for B in SL_3(F_p) and det(B - I) = 0
          (plus rank-2 syzygies and generic pair perturbations), testing BOTH 1D open and 1D periodic!
  Part 2: Systematic r0 = xy (non-nilpotent rank-1) and r0 = zz (nilpotent rank-1) orbit survey
          across ALL sparse & dense r1, r2 over F_101 and F_1009, testing BOTH 1D open and 1D periodic!
  Part 3: High-prime (p = 1009) 1-parameter line sweeps around EVERY distinct L >= 12 open algebra
          and EVERY distinct L >= 9 periodic algebra discovered!
"""
import os
import sys
import time
import subprocess

C_V5 = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P = 101;
static int INV[65536];

static void init_mod(int p) {
    P = p; INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++) INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

static uint64_t rng_state = 202612271210ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }

#define MAX_L 50
#define MAX_DIM 72
#define MAX_COLS (MAX_DIM * 3)

static int R_prev[3][MAX_DIM][MAX_DIM], R_cur[3][MAX_DIM][MAX_DIM];
static int L_prev[3][MAX_DIM][MAX_DIM], L_cur[3][MAX_DIM][MAX_DIM];
static int prev_v[MAX_DIM], prev_c[MAX_DIM], cur_v[MAX_DIM], cur_c[MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS], row_buf[MAX_COLS];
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
    int Rc[36]; memcpy(Rc, R, r * 9 * sizeof(int)); rref_R(r, Rc);
    printf("%s p=%d r=%d L=%d R=[", tag, p, r, L);
    for (int i = 0; i < r; i++) {
        if (i) printf(";");
        for (int j = 0; j < 9; j++) { if (j) printf(","); printf("%d", Rc[i * 9 + j]); }
    }
    printf("] open=[");
    int lim = (L > 0 && L < MAX_L) ? L : 18;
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

/* Compute nullspace basis of 27x27 matrix A mod P: returns nullity, basis rows in null_b[0..nullity-1][27] */
static int nullspace_27(int A[27][27], int null_b[27][27]) {
    int piv_col[27];
    uint8_t is_piv[27]; memset(is_piv, 0, 27);
    int rk = 0;
    for (int c = 0; c < 27 && rk < 27; c++) {
        int f = -1;
        for (int i = rk; i < 27; i++) if (A[i][c]) { f = i; break; }
        if (f < 0) continue;
        for (int j = 0; j < 27; j++) { int t = A[rk][j]; A[rk][j] = A[f][j]; A[f][j] = t; }
        int inv = INV[A[rk][c]];
        for (int j = 0; j < 27; j++) A[rk][j] = (int)((int64_t)A[rk][j] * inv % P);
        for (int i = 0; i < 27; i++) if (i != rk && A[i][c]) {
            int fac = A[i][c];
            for (int j = 0; j < 27; j++) { int nv = (int)((A[i][j] - (int64_t)fac * A[rk][j]) % P); if (nv < 0) nv += P; A[i][j] = nv; }
        }
        piv_col[rk] = c; is_piv[c] = 1; rk++;
    }
    int n_null = 0;
    for (int c = 0; c < 27; c++) {
        if (is_piv[c]) continue;
        memset(null_b[n_null], 0, 27 * sizeof(int));
        null_b[n_null][c] = 1;
        for (int r = 0; r < rk; r++) {
            int v = A[r][c];
            if (v) null_b[n_null][piv_col[r]] = (P - v) % P;
        }
        n_null++;
    }
    return n_null;
}

/* PART 1: Dense Cubic-Syzygy Algebra Miner:
   Solve T_{x,y,z} = sum_k B_{x,k} T_{y,z,k} for general B in SL_3(F_p) and det(B - I) = 0,
   giving 100% general DENSE non-monomial rank-3 algebras with d_3 >= 10! */
static void part1_cubic_syzygy_miner(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    printf("=== PART 1: General Dense Cubic-Syzygy (d_3 >= 10) Miner via T = B*cyc(T) mod %d ===\n", p);
    int hist_open[55], hist_per[55];
    memset(hist_open, 0, sizeof(hist_open));
    memset(hist_per, 0, sizeof(hist_per));
    int best_open = 0, best_per = 0, tested = 0;
    int saved_open[32][27], n_saved_open = 0;

    for (int b_idx = 0; b_idx < 1200; b_idx++) {
        int B[3][3];
        if (b_idx % 3 == 0) {
            /* Random upper/lower/general SL_3 matrix: generate via elementary matrices */
            B[0][0]=1; B[0][1]=0; B[0][2]=0;
            B[1][0]=0; B[1][1]=1; B[1][2]=0;
            B[2][0]=0; B[2][1]=0; B[2][2]=1;
            int nsteps = 2 + rand_mod(5);
            for (int s = 0; s < nsteps; s++) {
                int r1 = rand_mod(3), r2 = (r1 + 1 + rand_mod(2)) % 3;
                int c = (b_idx < 400) ? (rand_mod(2) ? 1 : p-1) : (1 + rand_mod(p-1));
                for (int j = 0; j < 3; j++) B[r1][j] = (B[r1][j] + c * B[r2][j]) % p;
            }
            /* Random diagonal with det = 1 */
            int d0 = 1 + rand_mod(p-1), d1 = 1 + rand_mod(p-1);
            int d2 = INV[(d0 * d1) % p];
            for (int j = 0; j < 3; j++) { B[0][j] = B[0][j]*d0%p; B[1][j] = B[1][j]*d1%p; B[2][j] = B[2][j]*d2%p; }
        } else if (b_idx % 3 == 1) {
            /* Matrix with eigenvalue 1 (and arbitrary other eigenvalues, including singular/nilpotent!) */
            /* Start with diag(1, a, b) + upper triangular, then conjugate by random invertible */
            int a = rand_mod(p), b = rand_mod(p);
            int M[3][3] = {{1, rand_mod(p), rand_mod(p)}, {0, a, rand_mod(p)}, {0, 0, b}};
            if (b_idx % 6 == 1) { M[0][1]=rand_mod(3)-1; if(M[0][1]<0)M[0][1]+=p; M[0][2]=0; M[1][2]=rand_mod(3)-1; if(M[1][2]<0)M[1][2]+=p; M[1][1]=rand_mod(5); M[2][2]=rand_mod(5); }
            /* Random conjugation? Skip full inv, just row/col elementary conjugations E * M * E^{-1} */
            memcpy(B, M, sizeof(B));
            for (int s = 0; s < 3; s++) {
                int r1 = rand_mod(3), r2 = (r1 + 1 + rand_mod(2)) % 3;
                int c = 1 + rand_mod(p-1);
                /* B <- E B E^{-1}: row r1 += c * row r2, then col r2 -= c * col r1 */
                for (int j = 0; j < 3; j++) B[r1][j] = (B[r1][j] + c * B[r2][j]) % p;
                for (int i = 0; i < 3; i++) { int v = (B[i][r2] - c * B[i][r1]) % p; if (v < 0) v += p; B[i][r2] = v; }
            }
        } else {
            /* Sparse / Jordan / permutation-like B with det=1 or eig=1 */
            memset(B, 0, sizeof(B));
            B[0][0] = 1; B[1][2] = 1; B[2][1] = (rand_mod(2) ? 1 : p-1);
            B[rand_mod(3)][rand_mod(3)] = rand_mod(p);
        }

        /* Build 27x27 linear system: T[x*9+y*3+z] - sum_k B[x][k] * T[y*9+z*3+k] = 0 */
        int A[27][27]; memset(A, 0, sizeof(A));
        for (int x = 0; x < 3; x++)
            for (int y = 0; y < 3; y++)
                for (int z = 0; z < 3; z++) {
                    int row = x * 9 + y * 3 + z;
                    A[row][row] = (A[row][row] + 1) % p;
                    for (int k = 0; k < 3; k++) {
                        int col = y * 9 + z * 3 + k;
                        int v = (A[row][col] - B[x][k]) % p;
                        if (v < 0) v += p;
                        A[row][col] = v;
                    }
                }
        int null_b[27][27];
        int nn = nullspace_27(A, null_b);
        if (nn == 0) continue;

        /* Sample 20 random tensors T in the eigenspace -> R[z, x*3+y] = T[x*9+y*3+z] */
        for (int t_i = 0; t_i < 20; t_i++) {
            int T[27]; memset(T, 0, sizeof(T));
            for (int k = 0; k < nn; k++) {
                int coeff = (t_i < 8 && nn > 2) ? (rand_mod(3) == 0 ? rand_mod(p) : 0) : rand_mod(p);
                if (!coeff) continue;
                for (int idx = 0; idx < 27; idx++) T[idx] = (T[idx] + coeff * null_b[k][idx]) % p;
            }
            int R[27];
            for (int z = 0; z < 3; z++)
                for (int x = 0; x < 3; x++)
                    for (int y = 0; y < 3; y++)
                        R[z * 9 + x * 3 + y] = T[x * 9 + y * 3 + z];
            if (rank_R(3, R) < 3) continue;
            tested++;
            int Lo = hilbert_open_d3(3, R, 36, 56, dims);
            if (Lo > 0) {
                if (Lo < 55) hist_open[Lo]++;
                if (Lo > best_open) best_open = Lo;
                if (Lo >= 12) {
                    print_R("PART1_OPEN12+", p, 3, R, Lo, dims, NULL);
                    if (n_saved_open < 32) { memcpy(saved_open[n_saved_open++], R, sizeof(R)); }
                }
            } else if (Lo == -1 && dims[36] <= 24) {
                int Lp = hilbert_periodic_d3(3, R, 30, 48, dims, pdims);
                if (Lp > 0) {
                    if (Lp < 55) hist_per[Lp]++;
                    if (Lp > best_per) best_per = Lp;
                    if (Lp >= 10) print_R("PART1_PER10+", p, 3, R, Lp, dims, pdims);
                }
            }
        }
    }
    printf("PART1 tested=%d best_open=%d dist=", tested, best_open);
    for (int k = 2; k <= 36; k++) if (hist_open[k]) printf(" %d:%d", k, hist_open[k]);
    printf("\nPART1 best_per=%d per_dist=", best_per);
    for (int k = 2; k <= 30; k++) if (hist_per[k]) printf(" %d:%d", k, hist_per[k]);
    printf("\n");
    fflush(stdout);

    /* Line-sweep every saved dense L >= 12 hit! */
    if (n_saved_open > 0) {
        printf("\n=== PART 1B: Exhaustive 1-entry line sweeps around %d saved dense L>=12 hits mod %d ===\n", n_saved_open, p);
        for (int si = 0; si < n_saved_open; si++) {
            int R_try[27];
            for (int pos = 0; pos < 27; pos++) {
                memcpy(R_try, saved_open[si], sizeof(R_try));
                for (int t = 0; t < p; t++) {
                    R_try[pos] = t;
                    if (rank_R(3, R_try) < 3) continue;
                    int L = hilbert_open_d3(3, R_try, 36, 56, dims);
                    if (L >= 15) print_R("PART1B_HIT_OPEN15+", p, 3, R_try, L, dims, NULL);
                }
            }
        }
    }
}

/* PART 2: Systematic r0 = xy (non-nilpotent rank-1!) AND r0 = zz orbit survey! */
static void part2_xy_and_zz_orbits(void) {
    int p = 1009;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    printf("\n=== PART 2: Exhaustive/Broad r0 = xy (non-nilpotent) & r0 = zz high-syzygy survey mod %d ===\n", p);
    int hist_open[55], hist_per[55];
    memset(hist_open, 0, sizeof(hist_open));
    memset(hist_per, 0, sizeof(hist_per));
    int best_open = 0, best_per = 0;
    int saved_12[24][27], n_saved_12 = 0;

    /* Test r0 = xy (col 1) with ALL sparse binomial/trinomial r1 (especially overlapping y* or *x!) + random r2 */
    for (int trial = 0; trial < 80000; trial++) {
        int R[27]; memset(R, 0, sizeof(R));
        if (trial < 40000) {
            /* r0 = xy (col 1) */
            R[1] = 1;
            int mode = trial % 4;
            if (mode == 0) {
                /* r1 = yz + a*... (gives overlap (xy)z = x(yz) -> d3 >= 10!) */
                R[9 + 5] = 1; /* yz */
                if (rand_mod(2)) R[9 + rand_mod(9)] = rand_mod(2) ? 1 : p-1;
                int k2 = 3 + rand_mod(5);
                for (int j = 0; j < k2; j++) R[18 + rand_mod(9)] = (trial % 8 < 4) ? (rand_mod(2) ? 1 : p-1) : (1 + rand_mod(p-1));
            } else if (mode == 1) {
                /* r1 = zx + a*... (overlap z(xy) = (zx)y -> d3 >= 10!) */
                R[9 + 6] = 1; /* zx */
                if (rand_mod(2)) R[9 + rand_mod(9)] = rand_mod(2) ? 1 : p-1;
                int k2 = 3 + rand_mod(5);
                for (int j = 0; j < k2; j++) R[18 + rand_mod(9)] = (trial % 8 < 4) ? (rand_mod(2) ? 1 : p-1) : (1 + rand_mod(p-1));
            } else if (mode == 2) {
                /* r1 = binomial involving y or x: e.g. yx - xz, yz - xy, yy - zx, etc. */
                R[9 + rand_mod(9)] = 1; R[9 + rand_mod(9)] = p - 1;
                if (rand_mod(3) == 0) R[9 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1);
                int k2 = 3 + rand_mod(5);
                for (int j = 0; j < k2; j++) R[18 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2));
            } else {
                /* r0 = xy, r1 = yz, r2 = dense! (2 overlaps!) */
                R[9 + 5] = 1;
                for (int j = 0; j < 9; j++) R[18 + j] = (rand_mod(3) == 0) ? 0 : (1 + rand_mod(p-1));
            }
        } else {
            /* r0 = zz (col 8), r1 = general 2-4 term, r2 = general 3-7 term (small & arbitrary coeffs) */
            R[8] = 1;
            int k1 = 2 + rand_mod(3);
            for (int j = 0; j < k1; j++) R[9 + rand_mod(8)] = (trial < 60000) ? ((rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2))) : (1 + rand_mod(p-1));
            int k2 = 3 + rand_mod(5);
            for (int j = 0; j < k2; j++) R[18 + rand_mod(8)] = (trial < 60000) ? ((rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2))) : (1 + rand_mod(p-1));
        }
        if (rank_R(3, R) < 3) continue;
        int Lo = hilbert_open_d3(3, R, 36, 54, dims);
        if (Lo > 0) {
            if (Lo < 55) hist_open[Lo]++;
            if (Lo > best_open) best_open = Lo;
            if (Lo >= 15) print_R("PART2_HIT_OPEN15+", p, 3, R, Lo, dims, NULL);
            else if (Lo >= 12 && Lo != 14) {
                if (n_saved_12 < 24) {
                    memcpy(saved_12[n_saved_12++], R, sizeof(R));
                    print_R("PART2_OPEN12_13", p, 3, R, Lo, dims, NULL);
                }
            } else if (Lo == 14 && (dims[5] != 16 || dims[6] != 17 || dims[13] != 1)) {
                print_R("PART2_NEW14", p, 3, R, Lo, dims, NULL);
            }
        } else if (Lo == -1 && dims[36] <= 24) {
            int Lp = hilbert_periodic_d3(3, R, 32, 48, dims, pdims);
            if (Lp > 0) {
                if (Lp < 55) hist_per[Lp]++;
                if (Lp > best_per) best_per = Lp;
                if (Lp >= 12) print_R("PART2_HIT_PER12+", p, 3, R, Lp, dims, pdims);
                else if (Lp >= 10 && Lp != 11) print_R("PART2_PER10", p, 3, R, Lp, dims, pdims);
            }
        }
    }
    printf("PART2 open_dist (best=%d):", best_open);
    for (int k = 2; k <= 36; k++) if (hist_open[k]) printf(" %d:%d", k, hist_open[k]);
    printf("\nPART2 per_dist (best=%d):", best_per);
    for (int k = 2; k <= 32; k++) if (hist_per[k]) printf(" %d:%d", k, hist_per[k]);
    printf("\n");
    fflush(stdout);

    /* Sweep ALL 27 single-entry lines mod 101 around EVERY saved L=12/13 hit! */
    if (n_saved_12 > 0) {
        init_mod(101);
        printf("\n=== PART 3: Exhaustive 1-entry line sweeps mod 101 around %d distinct L=12/13 hits ===\n", n_saved_12);
        for (int si = 0; si < n_saved_12; si++) {
            int base[27];
            for (int i = 0; i < 27; i++) {
                int v = saved_12[si][i];
                if (v > 504) v -= 1009;
                v %= 101; if (v < 0) v += 101;
                base[i] = v;
            }
            int R_try[27];
            int best_s = 0;
            for (int pos = 0; pos < 27; pos++) {
                memcpy(R_try, base, sizeof(R_try));
                for (int t = 0; t < 101; t++) {
                    R_try[pos] = t;
                    if (rank_R(3, R_try) < 3) continue;
                    int L = hilbert_open_d3(3, R_try, 36, 56, dims);
                    if (L > best_s) best_s = L;
                    if (L >= 15) print_R("PART3_HIT_OPEN15+", 101, 3, R_try, L, dims, NULL);
                    else if (L == 13) print_R("PART3_OPEN13", 101, 3, R_try, L, dims, NULL);
                }
            }
            printf("  seed %2d: max_1step_L = %d\n", si, best_s);
            fflush(stdout);
        }
    }
}

int main(void) {
    part1_cubic_syzygy_miner();
    part2_xy_and_zz_orbits();
    return 0;
}
"""


def main():
    workdir = "/tmp/route_a_v5"
    os.makedirs(workdir, exist_ok=True)
    c_path = os.path.join(workdir, "stratum_v5.c")
    bin_path = os.path.join(workdir, "stratum_v5")
    with open(c_path, "w") as f:
        f.write(C_V5)
    t0 = time.time()
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    print(f"[C] Compiled stratum_v5 in {time.time() - t0:.2f}s", flush=True)
    t1 = time.time()
    proc = subprocess.Popen([bin_path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout:
        print(line, end="", flush=True)
    proc.wait()
    print(f"\n[DONE] stratum_v5 finished in {time.time() - t1:.2f}s", flush=True)


if __name__ == "__main__":
    main()
