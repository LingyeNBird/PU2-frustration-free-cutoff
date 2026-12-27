#!/usr/bin/env python3
"""
Route A — Target A2 (v8):
  Part 1: Check 1D PERIODIC death on hQutritOpen, its ENTIRE 2D moduli space (b*yy + c*zy),
          and ALL open-finite L=12..14 algebras (previously skipped by Lo == -1 filter!!).
  Part 2: Unfiltered 1D PERIODIC Miner up to MAX_DIM = 110 (capturing ALL linearly-growing
          open-infinite algebras like 4L-2, 3L, 2L+1 that were previously bailed out at dim=24/44!!),
          targeting periodic death >= 12 (beating hQutritPer's 11)!
  Part 3: Fast C 1D Alternating Staircase (H, V, H, V, ...) Explorer for pairs (h_H, h_V) where
          BOTH h_H and h_V are 1D-infinite!
"""
import os
import sys
import time
import subprocess

C_V8 = r"""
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
static uint64_t rng_state = 202612271255ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }

#define MAX_L 44
#define MAX_DIM 108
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

/* Alternating 1D chain: bond (k, k+1) uses R_even (rE rels) for even k, R_odd (rO rels) for odd k! */
static int hilbert_alt_d3(int rE, const int *RE, int rO, const int *RO, int maxL, int max_dim, int *dims) {
    dims[0] = 1; dims[1] = 3;
    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) R_prev[a][0][j] = (a == j) ? 1 : 0;
    for (int L = 2; L <= maxL; L++) {
        /* Last bond is (L-2, L-1): even if (L-2)%2 == 0 else odd! */
        int r = ((L - 2) % 2 == 0) ? rE : rO;
        const int *R = ((L - 2) % 2 == 0) ? RE : RO;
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

int main(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1], pdims[MAX_L + 1];

    printf("=== PART 1: Periodic Death of hQutritOpen & its ENTIRE 2D Moduli Plane (b*yy + c*zy) mod %d ===\n", p);
    int R_open[27] = {
        0,0,0, 0,0,0, 0,0,1,
        0,0,p-1, 1,0,0, 0,0,0,
        1,p-1,p-1, 0,p-1,0, 0,p-1,0
    };
    int Lp0 = hilbert_periodic_d3(3, R_open, 20, 96, dims, pdims);
    print_R("HQUTRITOPEN_PER", p, 3, R_open, Lp0, dims, pdims);

    int hist[45]; memset(hist, 0, sizeof(hist));
    int best_p1 = 0;
    int R[27]; memcpy(R, R_open, sizeof(R));
    for (int b = 0; b < p; b++) {
        R[22] = b;
        for (int c = 0; c < p; c++) {
            R[25] = c;
            int Lp = hilbert_periodic_d3(3, R, 24, 96, dims, pdims);
            if (Lp > 0 && Lp < 45) hist[Lp]++;
            if (Lp > best_p1) best_p1 = Lp;
            if (Lp >= 12) print_R("PART1_HIT_PER12+", p, 3, R, Lp, dims, pdims);
        }
    }
    printf("PART1 2D plane best_per=%d dist=", best_p1);
    for (int k = 2; k <= 24; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
    printf("\n");
    fflush(stdout);

    printf("\n=== PART 2: Unfiltered Linear/Polynomial-Growth Periodic Miner (MAX_DIM=100, 60,000 samples mod %d) ===\n", p);
    memset(hist, 0, sizeof(hist));
    int best_p2 = 0;
    for (int trial = 0; trial < 60000; trial++) {
        memset(R, 0, sizeof(R));
        int pat = trial % 5;
        if (pat == 0) {
            /* r0 = zz, r1 = sparse, r2 = sparse */
            R[8] = 1;
            for (int j = 0; j < 2 + rand_mod(3); j++) R[9 + rand_mod(8)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(3));
            for (int j = 0; j < 3 + rand_mod(4); j++) R[18 + rand_mod(8)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(3));
        } else if (pat == 1) {
            /* cyc3 support {0,2,3,4,7,8} (preserves |012012...>) */
            int keep[6] = {0, 2, 3, 4, 7, 8};
            for (int r = 0; r < 3; r++)
                for (int j = 0; j < 1 + rand_mod(4); j++)
                    R[r*9 + keep[rand_mod(6)]] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(4));
        } else if (pat == 2) {
            /* Perturbed hQutritPer + 1..3 entries anywhere (including cols 1,5,6!) */
            R[8] = 1; R[9+3] = 1; R[9+2] = p-1; R[9+4] = p-1;
            R[18+0] = 3; R[18+2] = p-1; R[18+4] = p-1; R[18+7] = p-1;
            for (int k = 0; k < 1 + rand_mod(3); k++) R[rand_mod(27)] = rand_mod(p);
        } else if (pat == 3) {
            /* r0 = xy, r1 = sparse, r2 = sparse */
            R[1] = 1;
            for (int j = 0; j < 2 + rand_mod(3); j++) R[9 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2));
            for (int j = 0; j < 3 + rand_mod(4); j++) R[18 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2));
        } else {
            /* Pure 2-3 term sparse with no forced monomial */
            for (int r = 0; r < 3; r++)
                for (int j = 0; j < 2 + rand_mod(3); j++)
                    R[r*9 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1) * (1 + rand_mod(2));
        }
        if (rank_R(3, R) < 3) continue;
        int Lp = hilbert_periodic_d3(3, R, 24, 96, dims, pdims);
        if (Lp > 0 && Lp < 45) hist[Lp]++;
        if (Lp > best_p2) best_p2 = Lp;
        if (Lp >= 12) print_R("PART2_HIT_PER12+", p, 3, R, Lp, dims, pdims);
        else if (Lp == 10 || (Lp == 11 && dims[8] != 15)) print_R("PART2_NEW_PER10_11", p, 3, R, Lp, dims, pdims);
    }
    printf("PART2 best_per=%d dist=", best_p2);
    for (int k = 2; k <= 24; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
    printf("\n");
    fflush(stdout);

    printf("\n=== PART 3: Alternating 1D Staircase (H, V, H, V, ...) with BOTH h_H, h_V 1D-infinite ===\n");
    /* Test pairs (RE, RO) where BOTH RE and RO have rank 2 (GUARANTEED 1D-infinite!) or rank 3 1D-infinite! */
    int hist_alt[50]; memset(hist_alt, 0, sizeof(hist_alt));
    int best_alt_r2 = 0, best_alt_r3 = 0;
    for (int trial = 0; trial < 30000; trial++) {
        int RE[27], RO[27];
        memset(RE, 0, sizeof(RE)); memset(RO, 0, sizeof(RO));
        int r = (trial < 10000) ? 2 : 3;
        for (int i = 0; i < r; i++) {
            for (int j = 0; j < 1 + rand_mod(4); j++) RE[i*9 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1);
            for (int j = 0; j < 1 + rand_mod(4); j++) RO[i*9 + rand_mod(9)] = (rand_mod(2) ? 1 : p-1);
        }
        if (rank_R(r, RE) < r || rank_R(r, RO) < r) continue;
        int La = hilbert_alt_d3(r, RE, r, RO, 42, 64, dims);
        if (La > 0) {
            if (r == 2) {
                if (La > best_alt_r2) best_alt_r2 = La;
                if (La >= 10) { printf("ALT_R2 L=%d dims=", La); for(int k=0;k<=La;k++)printf("%s%d",k?",":"",dims[k]); printf("\n"); fflush(stdout); }
            } else {
                /* Verify BOTH RE and RO are 1D-infinite (survive to L=18)! */
                int dE[MAX_L+1], dO[MAX_L+1];
                int LE = hilbert_alt_d3(3, RE, 3, RE, 18, 64, dE);
                int LO = hilbert_alt_d3(3, RO, 3, RO, 18, 64, dO);
                if (LE < 0 && LO < 0) {
                    if (La < 50) hist_alt[La]++;
                    if (La > best_alt_r3) best_alt_r3 = La;
                    if (La >= 18) {
                        printf("ALT_R3_BOTH_INF L=%d dims=", La);
                        for (int k = 0; k <= La; k++) printf("%s%d", k ? "," : "", dims[k]);
                        printf("\n"); fflush(stdout);
                    }
                }
            }
        }
    }
    printf("PART3 best_alt(r=2)=%d best_alt(r=3,both_1D_inf)=%d dist=", best_alt_r2, best_alt_r3);
    for (int k = 2; k <= 42; k++) if (hist_alt[k]) printf(" %d:%d", k, hist_alt[k]);
    printf("\n");
    fflush(stdout);
    return 0;
}
"""


def main():
    workdir = "/tmp/route_a_v8"
    os.makedirs(workdir, exist_ok=True)
    c_path = os.path.join(workdir, "v8.c")
    bin_path = os.path.join(workdir, "v8")
    with open(c_path, "w") as f:
        f.write(C_V8)
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    t0 = time.time()
    proc = subprocess.Popen([bin_path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout:
        print(line, end="", flush=True)
    proc.wait()
    print(f"\n[DONE] v8 finished in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
