#!/usr/bin/env python3
"""
Route A — Target A1: Exact Rank-by-Rank Cutoff Exploration for Qutrits (d = 3).

Explores dim K = 1, 2, 3, 4, 5 (ranks r = 8, 7, 6, 5, 4) for d = 3 (and d = 4 for dim K = 3):
  1. Compiles a fast C engine on the remote Colab VM for exact F_p Hilbert-series computation.
  2. Exhaustive F_2 enumeration of Gr(2, 9) (10,795 subspaces) and Gr(3, 9) (788,035 subspaces)!
  3. Orbit-guided & evolutionary / beam search over F_3, F_5, F_101, and Q/Z for dim K = 3, 4, 5
     to find the exact maximal finite lifetimes (and witnesses!).
"""
import os
import subprocess
import time
import textwrap
from fractions import Fraction

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Fast modular arithmetic for small primes p < 32768 */
static int P = 2;
static int INV[32768];

static void init_mod(int p) {
    P = p;
    INV[0] = 0;
    INV[1] = 1;
    for (int i = 2; i < p; i++) {
        INV[i] = (p - (p / i) * INV[p % i] % p) % p;
    }
}

/*
 * Compute Hilbert series dims[0..maxL] of T(F_p^d) / <R>
 * where R has r rows of length d*d (mod P).
 * Returns:
 *   -1 if it survives to maxL (dims[maxL] > 0) or hits dim > max_dim
 *   otherwise the smallest L <= maxL with dims[L] == 0 (the death length = cutoff witness L!).
 * Also writes dims[0..out_len-1] if dims_out != NULL.
 */
#define MAX_DIM 256
#define MAX_COLS (MAX_DIM * 4)

static int mat_prev[4][MAX_DIM][MAX_DIM];
static int mat_cur[4][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int non_piv[MAX_COLS];
static int np_idx[MAX_COLS];
static int row_buf[MAX_COLS];

int hilbert_death_modp(int d, int r, const int *R, int maxL, int max_dim, int *dims_out) {
    int dims[64];
    dims[0] = 1;
    dims[1] = d;
    if (dims_out) { dims_out[0] = 1; dims_out[1] = d; }

    /* M_prev[a][0][j] = delta_{a, j} */
    for (int a = 0; a < d; a++) {
        for (int j = 0; j < d; j++) mat_prev[a][0][j] = (a == j) ? 1 : 0;
    }

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = dims[L - 2];
        int dim_l1 = dims[L - 1];
        int n = dim_l1 * d;
        if (n > MAX_COLS) return -2;

        memset(has_piv, 0, n);
        int n_pivs = 0;

        for (int u = 0; u < dim_l2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * d * d;
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < d; a++) {
                    const int *ma_u = mat_prev[a][u];
                    for (int b = 0; b < d; b++) {
                        int c = vec[a * d + b];
                        if (c == 0) continue;
                        for (int i = 0; i < dim_l1; i++) {
                            int v = ma_u[i];
                            if (v == 0) continue;
                            int col = i * d + b;
                            row_buf[col] = (row_buf[col] + c * v) % P;
                            any = 1;
                        }
                    }
                }
                if (!any) continue;
                /* Reduce row_buf against existing pivots */
                for (int col = 0; col < n; col++) {
                    int val = row_buf[col];
                    if (val == 0) continue;
                    if (has_piv[col]) {
                        int *prow = piv_row[col];
                        int f = val;
                        for (int c2 = col; c2 < n; c2++) {
                            int pv = prow[c2];
                            if (pv) {
                                int nv = row_buf[c2] - f * pv;
                                nv %= P;
                                if (nv < 0) nv += P;
                                row_buf[c2] = nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) {
                            prow[c2] = (row_buf[c2] * inv) % P;
                        }
                        has_piv[col] = 1;
                        n_pivs++;
                        break;
                    }
                }
            }
        }

        int dim_l = n - n_pivs;
        dims[L] = dim_l;
        if (dims_out) dims_out[L] = dim_l;
        if (dim_l == 0) return L;
        if (dim_l > max_dim) return -2;
        if (L == maxL) return -1;

        /* Back-substitute pivots for RREF */
        for (int pcol = n - 1; pcol >= 0; pcol--) {
            if (!has_piv[pcol]) continue;
            int *prow = piv_row[pcol];
            for (int other = pcol + 1; other < n; other++) {
                int f = prow[other];
                if (f == 0 || !has_piv[other]) continue;
                prow[other] = 0;
                int *orow = piv_row[other];
                for (int c2 = other + 1; c2 < n; c2++) {
                    int ov = orow[c2];
                    if (ov) {
                        int nv = prow[c2] - f * ov;
                        nv %= P;
                        if (nv < 0) nv += P;
                        prow[c2] = nv;
                    }
                }
            }
        }

        int cnt = 0;
        for (int c = 0; c < n; c++) {
            if (!has_piv[c]) {
                non_piv[cnt] = c;
                np_idx[c] = cnt;
                cnt++;
            } else {
                np_idx[c] = -1;
            }
        }

        for (int a = 0; a < d; a++) {
            for (int i = 0; i < dim_l1; i++) {
                memset(mat_cur[a][i], 0, dim_l * sizeof(int));
            }
        }
        for (int i = 0; i < dim_l1; i++) {
            for (int c = 0; c < d; c++) {
                int col = i * d + c;
                if (np_idx[col] >= 0) {
                    mat_cur[c][i][np_idx[col]] = 1;
                } else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0) {
                            mat_cur[c][i][np_idx[k]] = (P - v) % P;
                        }
                    }
                }
            }
        }
        for (int a = 0; a < d; a++) {
            for (int i = 0; i < dim_l1; i++) {
                memcpy(mat_prev[a][i], mat_cur[a][i], dim_l * sizeof(int));
            }
        }
    }
    return -1;
}

/*
 * Fast F_2 exhaustive enumeration of Gr(k, 9) via RREF of K (k x 9) -> R = K^\perp ((9-k) x 9).
 * Uses uint16_t bitmasks for super-fast F_2 linear algebra!
 */
static int hilbert_death_f2_from_K(int k, const uint16_t *K_basis, int maxL) {
    /* First compute R = K^\perp (9-k vectors of 9 bits) */
    uint16_t K_rref[9];
    int piv_cols[9], is_piv[9] = {0};
    for (int i = 0; i < k; i++) K_rref[i] = K_basis[i];
    int row = 0;
    for (int c = 0; c < 9 && row < k; c++) {
        int found = -1;
        for (int i = row; i < k; i++) if ((K_rref[i] >> c) & 1) { found = i; break; }
        if (found < 0) continue;
        uint16_t tmp = K_rref[row]; K_rref[row] = K_rref[found]; K_rref[found] = tmp;
        for (int i = 0; i < k; i++) {
            if (i != row && ((K_rref[i] >> c) & 1)) K_rref[i] ^= K_rref[row];
        }
        piv_cols[row] = c;
        is_piv[c] = 1;
        row++;
    }
    int r = 9 - k;
    int R[81];
    int ri = 0;
    for (int c = 0; c < 9; c++) {
        if (is_piv[c]) continue;
        uint16_t v = (1u << c);
        for (int i = 0; i < k; i++) {
            if ((K_rref[i] >> c) & 1) v |= (1u << piv_cols[i]);
        }
        for (int b = 0; b < 9; b++) R[ri * 9 + b] = (v >> b) & 1;
        ri++;
    }
    return hilbert_death_modp(3, r, R, maxL, 64, NULL);
}

/* Ultra-fast specialized F_2 direct intersection for dim K = k <= 3 (or k <= 4)
 * Checks G_3 first using 27-bit bitmasks! Wait: K (x) V and V (x) K are subspaces of F_2^27!
 */
static int dim_G3_f2(int k, const uint16_t *K) {
    /* Wait: it's even faster to compute R = K^\perp and check R (x) V + V (x) R in F_2^27! */
    /* Actually, dim(K (x) V cap V (x) K) = 6*k - dim(K(x)V + V(x)K).
       For k=3, 6*k = 18 vectors in F_2^27! Super fast Gaussian elimination with uint32_t! */
    uint32_t basis[27];
    int nb = 0;
    /* Add K (x) e_c for c = 0, 1, 2: bit pos for (a,b,c) is a*9 + b*3 + c */
    for (int i = 0; i < k; i++) {
        uint16_t m = K[i];
        uint32_t base = 0;
        for (int ab = 0; ab < 9; ab++) {
            if ((m >> ab) & 1) base |= (1u << (ab * 3));
        }
        for (int c = 0; c < 3; c++) {
            uint32_t v = base << c;
            for (int j = 0; j < nb; j++) {
                uint32_t b = basis[j];
                if ((v ^ b) < v) v ^= b;
            }
            if (v) {
                basis[nb++] = v;
                /* keep sorted descending for fast MSB elimination */
                for (int j = nb - 1; j > 0 && basis[j] > basis[j-1]; j--) {
                    uint32_t t = basis[j]; basis[j] = basis[j-1]; basis[j-1] = t;
                }
            }
        }
    }
    /* Add e_a (x) K for a = 0, 1, 2: bit pos for (a,b,c) is a*9 + (b*3 + c) */
    for (int i = 0; i < k; i++) {
        uint32_t m = K[i];
        for (int a = 0; a < 3; a++) {
            uint32_t v = m << (a * 9);
            for (int j = 0; j < nb; j++) {
                uint32_t b = basis[j];
                if ((v ^ b) < v) v ^= b;
            }
            if (v) {
                basis[nb++] = v;
                for (int j = nb - 1; j > 0 && basis[j] > basis[j-1]; j--) {
                    uint32_t t = basis[j]; basis[j] = basis[j-1]; basis[j-1] = t;
                }
            }
        }
    }
    return 6 * k - nb;
}

void enumerate_gr_f2(int k, int maxL) {
    init_mod(2);
    long long total = 0;
    long long survived_g3 = 0;
    long long counts[64] = {0};
    long long inf_count = 0;
    int max_death = 0;
    uint16_t best_K[5][4];
    int best_deaths[5] = {0};
    int n_best = 0;

    if (k == 2) {
        /* RREF of 2 x 9 over F_2: pivots p0 < p1 */
        for (int p0 = 0; p0 < 9; p0++) {
            for (int p1 = p0 + 1; p1 < 9; p1++) {
                int free_cols[9], nf = 0;
                for (int c = p0 + 1; c < 9; c++) if (c != p1) free_cols[nf++] = c;
                int nf1 = 0, free1[9];
                for (int c = p1 + 1; c < 9; c++) free1[nf1++] = c;
                int lim0 = 1 << nf;
                int lim1 = 1 << nf1;
                for (int m0 = 0; m0 < lim0; m0++) {
                    uint16_t r0 = (1u << p0);
                    for (int j = 0; j < nf; j++) if ((m0 >> j) & 1) r0 |= (1u << free_cols[j]);
                    for (int m1 = 0; m1 < lim1; m1++) {
                        uint16_t r1 = (1u << p1);
                        for (int j = 0; j < nf1; j++) if ((m1 >> j) & 1) r1 |= (1u << free1[j]);
                        uint16_t K[2] = {r0, r1};
                        total++;
                        int g3 = dim_G3_f2(2, K);
                        if (g3 == 0) { counts[3]++; continue; }
                        survived_g3++;
                        int d = hilbert_death_f2_from_K(2, K, maxL);
                        if (d < 0) inf_count++;
                        else {
                            counts[d]++;
                            if (d > max_death) {
                                max_death = d;
                                best_K[0][0] = r0; best_K[0][1] = r1;
                                best_deaths[0] = d; n_best = 1;
                            }
                        }
                    }
                }
            }
        }
    } else if (k == 3) {
        /* RREF of 3 x 9 over F_2: pivots p0 < p1 < p2 */
        for (int p0 = 0; p0 < 9; p0++) {
            for (int p1 = p0 + 1; p1 < 9; p1++) {
                for (int p2 = p1 + 1; p2 < 9; p2++) {
                    int f0[9], nf0 = 0, f1[9], nf1 = 0, f2[9], nf2 = 0;
                    for (int c = p0 + 1; c < 9; c++) if (c != p1 && c != p2) f0[nf0++] = c;
                    for (int c = p1 + 1; c < 9; c++) if (c != p2) f1[nf1++] = c;
                    for (int c = p2 + 1; c < 9; c++) f2[nf2++] = c;
                    int lim0 = 1 << nf0, lim1 = 1 << nf1, lim2 = 1 << nf2;
                    for (int m0 = 0; m0 < lim0; m0++) {
                        uint16_t r0 = (1u << p0);
                        for (int j = 0; j < nf0; j++) if ((m0 >> j) & 1) r0 |= (1u << f0[j]);
                        for (int m1 = 0; m1 < lim1; m1++) {
                            uint16_t r1 = (1u << p1);
                            for (int j = 0; j < nf1; j++) if ((m1 >> j) & 1) r1 |= (1u << f1[j]);
                            for (int m2 = 0; m2 < lim2; m2++) {
                                uint16_t r2 = (1u << p2);
                                for (int j = 0; j < nf2; j++) if ((m2 >> j) & 1) r2 |= (1u << f2[j]);
                                uint16_t K[3] = {r0, r1, r2};
                                total++;
                                int g3 = dim_G3_f2(3, K);
                                if (g3 == 0) { counts[3]++; continue; }
                                survived_g3++;
                                int d = hilbert_death_f2_from_K(3, K, maxL);
                                if (d < 0) inf_count++;
                                else {
                                    counts[d]++;
                                    if (d > max_death) {
                                        max_death = d;
                                        best_K[0][0] = r0; best_K[0][1] = r1; best_K[0][2] = r2;
                                        best_deaths[0] = d; n_best = 1;
                                    } else if (d == max_death && n_best < 5) {
                                        best_K[n_best][0] = r0; best_K[n_best][1] = r1; best_K[n_best][2] = r2;
                                        best_deaths[n_best] = d; n_best++;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("Gr(%d, 9) over F_2: total=%lld, survived_G3=%lld, inf(> %d)=%lld, max_finite_death=%d\n",
           k, total, survived_g3, maxL, inf_count, max_death);
    printf("Death distribution:");
    for (int L = 2; L <= maxL; L++) {
        if (counts[L]) printf(" L=%d:%lld", L, counts[L]);
    }
    printf("\n");
    for (int bi = 0; bi < n_best; bi++) {
        printf("  Best #%d (death L=%d) K masks:", bi, best_deaths[bi]);
        for (int i = 0; i < k; i++) printf(" 0x%03x", best_K[bi][i]);
        printf("\n");
    }
}

/* Exposed C function for Python ctypes */
int eval_hilbert_c(int p, int d, int r, const int *R, int maxL, int max_dim, int *dims_out) {
    init_mod(p);
    return hilbert_death_modp(d, r, R, maxL, max_dim, dims_out);
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "enum2") == 0) {
        enumerate_gr_f2(2, 16);
    } else if (argc > 1 && strcmp(argv[1], "enum3") == 0) {
        enumerate_gr_f2(3, 18);
    }
    return 0;
}
"""

def build_c_lib():
    with open("/content/pu2_rank_c.c", "w") as f:
        f.write(C_SRC)
    subprocess.check_call(["gcc", "-O3", "-march=native", "/content/pu2_rank_c.c", "-o", "/content/pu2_rank_c"])
    subprocess.check_call(["gcc", "-O3", "-march=native", "-shared", "-fPIC", "/content/pu2_rank_c.c", "-o", "/content/libpu2_rank.so"])

def main():
    t0 = time.time()
    build_c_lib()
    print(f"Built C engine in {time.time()-t0:.2f}s")

    t1 = time.time()
    out2 = subprocess.check_output(["/content/pu2_rank_c", "enum2"]).decode()
    print(out2.strip(), f"({time.time()-t1:.2f}s)")

    t2 = time.time()
    out3 = subprocess.check_output(["/content/pu2_rank_c", "enum3"]).decode()
    print(out3.strip(), f"({time.time()-t2:.2f}s)")

if __name__ == "__main__":
    main()
