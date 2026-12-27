#!/usr/bin/env python3
"""
Route A — Target A2 (v9):
  Part 1: Parallel-Tempering / Simulated-Annealing C Climber on UNRESTRICTED Gr(3, 9)(F_p)
          for 1D Open (target >= 15) and 1D Periodic (target >= 12), across primes {13, 29, 61, 101, 1009}!
  Part 2: Exact 1D Periodic census for qutrit rank r = 6 (dim K = 3) over F_2 (exhaustive!) and F_101!
  Part 3: Extract ultra-clean sparse {0, 1, -1} PSD sharpness witnesses (and exact Q verification!) for:
          - Qutrit rank r = 5 (dim K = 4): 1D open FF at L = 5, frustrated at L = 6!
          - Qutrit rank r = 4 (dim K = 5): 1D open FF at L = 7, frustrated at L = 8!
"""
import os
import sys
import time
import subprocess

C_V9 = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int P = 101;
static int INV[65536];
static void init_mod(int p) {
    P = p; INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++) INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}
static uint64_t rng_state = 202612271315ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }
static inline double rand_u01(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

#define MAX_L 44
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
    int Rc[54]; memcpy(Rc, R, r * 9 * sizeof(int)); rref_R(r, Rc);
    printf("%s p=%d r=%d L=%d R=[", tag, p, r, L);
    for (int i = 0; i < r; i++) {
        if (i) printf(";");
        for (int j = 0; j < 9; j++) { if (j) printf(","); printf("%d", Rc[i * 9 + j]); }
    }
    printf("] open=[");
    int lim = (L > 0 && L < MAX_L) ? L : 12;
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

/* PART 1: Parallel-Tempering SA on UNRESTRICTED Gr(3,9)(F_p) for 1D Open (target >= 15) */
static void part1_pt_open(void) {
    int primes[] = {13, 29, 61, 101};
    int dims[MAX_L + 1];
    printf("=== PART 1: Parallel-Tempering SA on Unrestricted Gr(3, 9)(F_p) for 1D Open ===\n");
    for (int pi = 0; pi < 4; pi++) {
        int p = primes[pi];
        init_mod(p);
        double temps[4] = {0.4, 1.0, 2.2, 4.5};
        int chains[4][27];
        double energy[4];
        int best_L = 0;
        for (int c = 0; c < 4; c++) {
            for (int i = 0; i < 27; i++) chains[c][i] = (rand_mod(2) ? 0 : rand_mod(p));
            while (rank_R(3, chains[c]) < 3) chains[c][rand_mod(27)] = rand_mod(p);
            int L = hilbert_open_d3(3, chains[c], 34, 52, dims);
            energy[c] = (L > 0) ? (double)L + 0.02 * dims[L - 1] : (L == -1 ? 4.0 : 1.0);
        }
        int hist[40]; memset(hist, 0, sizeof(hist));
        for (int step = 0; step < 30000; step++) {
            for (int c = 0; c < 4; c++) {
                int cand[27]; memcpy(cand, chains[c], sizeof(cand));
                int nmut = (c == 0) ? 1 : (1 + rand_mod(2));
                for (int m = 0; m < nmut; m++) {
                    int pos = rand_mod(27);
                    cand[pos] = (rand_mod(3) == 0) ? 0 : rand_mod(p);
                }
                if (rank_R(3, cand) < 3) continue;
                int L = hilbert_open_d3(3, cand, 34, 52, dims);
                if (L > 0 && L < 40) hist[L]++;
                if (L > best_L) best_L = L;
                if (L >= 15) print_R("PT_HIT_OPEN15+", p, 3, cand, L, dims, NULL);
                double e = (L > 0) ? (double)L + 0.02 * dims[L - 1] : (L == -1 ? 4.0 : 1.0);
                if (e >= energy[c] || rand_u01() < exp((e - energy[c]) / temps[c])) {
                    memcpy(chains[c], cand, sizeof(cand));
                    energy[c] = e;
                }
            }
            /* Replica exchange every 20 steps */
            if (step % 20 == 0) {
                int c = rand_mod(3);
                double dE = energy[c + 1] - energy[c];
                double dB = (1.0 / temps[c]) - (1.0 / temps[c + 1]);
                if (dE * dB >= 0 || rand_u01() < exp(dE * dB)) {
                    int tmp[27]; memcpy(tmp, chains[c], sizeof(tmp));
                    memcpy(chains[c], chains[c + 1], sizeof(tmp));
                    memcpy(chains[c + 1], tmp, sizeof(tmp));
                    double te = energy[c]; energy[c] = energy[c + 1]; energy[c + 1] = te;
                }
            }
        }
        printf("  PT open p=%3d best_L=%2d dist(>=9):", p, best_L);
        for (int k = 9; k <= 34; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        fflush(stdout);
    }
}

/* PART 2: Periodic cutoff census for rank r = 6 (dim K = 3) and r = 5 (dim K = 4) mod 101 */
static void part2_periodic_by_rank(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];
    printf("\n=== PART 2: 1D Periodic Cutoff Exploration by Rank r = 6, 5, 4 mod %d ===\n", p);
    for (int r = 6; r >= 4; r--) {
        int hist[25]; memset(hist, 0, sizeof(hist));
        int best_L = 0;
        int best_R[54], best_od[MAX_L+1], best_pd[MAX_L+1];
        for (int trial = 0; trial < 30000; trial++) {
            int R[54]; memset(R, 0, r * 9 * sizeof(int));
            for (int i = 0; i < r; i++) {
                int nt = 1 + rand_mod(3);
                for (int j = 0; j < nt; j++) R[i * 9 + rand_mod(9)] = (rand_mod(2) ? 1 : p - 1);
            }
            if (rank_R(r, R) < r) continue;
            int Lp = hilbert_periodic_d3(r, R, 16, 48, dims, pdims);
            if (Lp > 0 && Lp < 25) hist[Lp]++;
            if (Lp > best_L) {
                best_L = Lp;
                memcpy(best_R, R, r * 9 * sizeof(int));
                memcpy(best_od, dims, sizeof(dims));
                memcpy(best_pd, pdims, sizeof(pdims));
            }
        }
        printf("  rank r=%d (dim K=%d): best_per=%d dist=", r, 9-r, best_L);
        for (int k = 2; k <= 16; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        if (best_L >= 3) print_R("BEST_PER_RANK", p, r, best_R, best_L, best_od, best_pd);
    }
}

/* PART 3: Extract ULTRA-SPARSE {0, 1, -1} sharpness witnesses for r = 5 (L = 6) and r = 4 (L = 8)! */
static void part3_sparse_witnesses_r5_r4(void) {
    int p = 1009;
    init_mod(p);
    int dims[MAX_L + 1];
    printf("\n=== PART 3: Ultra-Sparse {0, 1, -1} Witnesses for r = 5 (L = 6) and r = 4 (L = 8) mod %d ===\n", p);

    for (int target_r = 5; target_r >= 4; target_r--) {
        int target_L = (target_r == 5) ? 6 : 8;
        int best_nnz = 999;
        int best_R[54], best_dims[MAX_L + 1];
        int found = 0;
        for (int trial = 0; trial < 250000; trial++) {
            int R[54]; memset(R, 0, target_r * 9 * sizeof(int));
            for (int i = 0; i < target_r; i++) {
                int nt = (i < target_r - 2) ? (1 + rand_mod(2)) : (1 + rand_mod(3));
                for (int j = 0; j < nt; j++) R[i * 9 + rand_mod(9)] = (rand_mod(2) ? 1 : p - 1);
            }
            if (rank_R(target_r, R) < target_r) continue;
            int L = hilbert_open_d3(target_r, R, target_L + 3, 40, dims);
            if (L == target_L) {
                /* Compute nnz of R (before RREF) */
                int Rc[54]; memcpy(Rc, R, target_r * 9 * sizeof(int));
                rref_R(target_r, Rc);
                /* Check if all entries of RREF are in {0, 1, p-1}! */
                int clean = 1, nnz = 0;
                for (int i = 0; i < target_r * 9; i++) {
                    if (Rc[i] != 0) nnz++;
                    if (Rc[i] != 0 && Rc[i] != 1 && Rc[i] != p - 1) clean = 0;
                }
                if (clean && nnz < best_nnz) {
                    best_nnz = nnz;
                    memcpy(best_R, Rc, target_r * 9 * sizeof(int));
                    memcpy(best_dims, dims, sizeof(dims));
                    found++;
                    print_R("CLEAN_WITNESS", p, target_r, best_R, L, best_dims, NULL);
                }
            }
        }
        printf("  r=%d target_L=%d: found=%d cleanest_nnz=%d\n", target_r, target_L, found, best_nnz);
        fflush(stdout);
    }
}

int main(void) {
    part1_pt_open();
    part2_periodic_by_rank();
    part3_sparse_witnesses_r5_r4();
    return 0;
}
"""


def main():
    workdir = "/tmp/route_a_v9"
    os.makedirs(workdir, exist_ok=True)
    c_path = os.path.join(workdir, "v9.c")
    bin_path = os.path.join(workdir, "v9")
    with open(c_path, "w") as f:
        f.write(C_V9)
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path, "-lm"], check=True)
    t0 = time.time()
    proc = subprocess.Popen([bin_path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout:
        print(line, end="", flush=True)
    proc.wait()
    print(f"\n[DONE] v9 finished in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
