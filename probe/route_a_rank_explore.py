#!/usr/bin/env python3
"""
Route A — Target A1 Deep Exploration for dim K = 3, 4, 5 (ranks r = 6, 5, 4) in d = 3 (and d = 4).

1. Exhaustive F_2 census of Gr(4, 9) and Gr(5, 9) and Gr(6, 9) (all remaining ranks!).
2. Detailed orbit & structural classification of all L=5 witnesses in Gr(3, 9)/F_2.
3. Intensive evolutionary + structured search over F_3, F_5, F_7, F_101 for:
   - d = 3, dim K = 3 (rank 6): can ANY subspace beat death L = 5?
   - d = 4, dim K = 3 (rank 13): can ANY subspace beat death L = 5?
   - d = 3, dim K = 4 (rank 5): what is max finite death L?
   - d = 3, dim K = 5 (rank 4): what is max finite death L?
   - d = 3, dim K = 6 (rank 3): sanity check / warmup for Target A2!
"""
import ctypes
import subprocess
import time
import numpy as np

C_EXPLORE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P = 101;
static int INV[32768];

static void init_mod(int p) {
    P = p;
    INV[0] = 0;
    INV[1] = 1;
    for (int i = 2; i < p; i++) {
        INV[i] = (p - (p / i) * INV[p % i] % p) % p;
    }
}

/* xorshift64 RNG */
static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}

#define MAX_DIM 160
#define MAX_COLS (MAX_DIM * 4)

static int mat_prev[4][MAX_DIM][MAX_DIM];
static int mat_cur[4][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS];
static int row_buf[MAX_COLS];

/* Compute Hilbert series mod P from relation matrix R (r x d^2).
   Returns smallest L <= maxL with dim_L == 0, or -1 if survives to maxL, or -2 if dim > max_dim. */
int hilbert_death_R(int d, int r, const int *R, int maxL, int max_dim, int *dims_out) {
    int dims[64];
    dims[0] = 1;
    dims[1] = d;
    if (dims_out) { dims_out[0] = 1; dims_out[1] = d; }
    for (int a = 0; a < d; a++)
        for (int j = 0; j < d; j++) mat_prev[a][0][j] = (a == j) ? 1 : 0;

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
                        if (!c) continue;
                        for (int i = 0; i < dim_l1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * d + b;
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
                                if (nv < 0) nv += P;
                                row_buf[c2] = nv;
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
        int dim_l = n - n_pivs;
        dims[L] = dim_l;
        if (dims_out) dims_out[L] = dim_l;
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
                        int nv = (prow[c2] - f * ov) % P;
                        if (nv < 0) nv += P;
                        prow[c2] = nv;
                    }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has_piv[c] ? -1 : cnt++;
        for (int a = 0; a < d; a++)
            for (int i = 0; i < dim_l1; i++)
                memset(mat_cur[a][i], 0, dim_l * sizeof(int));
        for (int i = 0; i < dim_l1; i++) {
            for (int c = 0; c < d; c++) {
                int col = i * d + c;
                if (np_idx[col] >= 0) {
                    mat_cur[c][i][np_idx[col]] = 1;
                } else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0) mat_cur[c][i][np_idx[k]] = (P - v) % P;
                    }
                }
            }
        }
        for (int a = 0; a < d; a++)
            for (int i = 0; i < dim_l1; i++)
                memcpy(mat_prev[a][i], mat_cur[a][i], dim_l * sizeof(int));
    }
    return -1;
}

/* Compute R = K^\perp from K (k x d2) mod P, returns actual rank of K */
int perp_from_K(int d2, int k, const int *K_in, int *R_out) {
    int M[16][16];
    for (int i = 0; i < k; i++)
        for (int j = 0; j < d2; j++) {
            int v = K_in[i * d2 + j] % P;
            if (v < 0) v += P;
            M[i][j] = v;
        }
    int piv_col[16], is_piv[16] = {0};
    int row = 0;
    for (int c = 0; c < d2 && row < k; c++) {
        int found = -1;
        for (int i = row; i < k; i++) if (M[i][c]) { found = i; break; }
        if (found < 0) continue;
        for (int j = 0; j < d2; j++) { int t = M[row][j]; M[row][j] = M[found][j]; M[found][j] = t; }
        int inv = INV[M[row][c]];
        for (int j = 0; j < d2; j++) M[row][j] = (M[row][j] * inv) % P;
        for (int i = 0; i < k; i++) {
            if (i != row && M[i][c]) {
                int f = M[i][c];
                for (int j = 0; j < d2; j++) {
                    int nv = (M[i][j] - f * M[row][j]) % P;
                    if (nv < 0) nv += P;
                    M[i][j] = nv;
                }
            }
        }
        piv_col[row] = c;
        is_piv[c] = 1;
        row++;
    }
    int ri = 0;
    for (int c = 0; c < d2; c++) {
        if (is_piv[c]) continue;
        int *rvec = R_out + ri * d2;
        memset(rvec, 0, d2 * sizeof(int));
        rvec[c] = 1;
        for (int i = 0; i < row; i++) {
            if (M[i][c]) rvec[piv_col[i]] = (P - M[i][c]) % P;
        }
        ri++;
    }
    return row;
}

/* Fast F_2 check of dim G_3 for k x 9 bitmask */
static int dim_G3_f2(int k, const uint16_t *K) {
    uint32_t basis[27];
    int nb = 0;
    for (int i = 0; i < k; i++) {
        uint16_t m = K[i];
        uint32_t base = 0;
        for (int ab = 0; ab < 9; ab++) if ((m >> ab) & 1) base |= (1u << (ab * 3));
        for (int c = 0; c < 3; c++) {
            uint32_t v = base << c;
            for (int j = 0; j < nb; j++) { uint32_t b = basis[j]; if ((v ^ b) < v) v ^= b; }
            if (v) {
                basis[nb++] = v;
                for (int j = nb - 1; j > 0 && basis[j] > basis[j-1]; j--) {
                    uint32_t t = basis[j]; basis[j] = basis[j-1]; basis[j-1] = t;
                }
            }
        }
    }
    for (int i = 0; i < k; i++) {
        uint32_t m = K[i];
        for (int a = 0; a < 3; a++) {
            uint32_t v = m << (a * 9);
            for (int j = 0; j < nb; j++) { uint32_t b = basis[j]; if ((v ^ b) < v) v ^= b; }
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

static int hilbert_death_f2_K(int k, const uint16_t *K_basis, int maxL) {
    uint16_t K_rref[9];
    int piv_cols[9], is_piv[9] = {0};
    for (int i = 0; i < k; i++) K_rref[i] = K_basis[i];
    int row = 0;
    for (int c = 0; c < 9 && row < k; c++) {
        int found = -1;
        for (int i = row; i < k; i++) if ((K_rref[i] >> c) & 1) { found = i; break; }
        if (found < 0) continue;
        uint16_t tmp = K_rref[row]; K_rref[row] = K_rref[found]; K_rref[found] = tmp;
        for (int i = 0; i < k; i++) if (i != row && ((K_rref[i] >> c) & 1)) K_rref[i] ^= K_rref[row];
        piv_cols[row] = c; is_piv[c] = 1; row++;
    }
    int r = 9 - k;
    int R[81];
    int ri = 0;
    for (int c = 0; c < 9; c++) {
        if (is_piv[c]) continue;
        uint16_t v = (1u << c);
        for (int i = 0; i < k; i++) if ((K_rref[i] >> c) & 1) v |= (1u << piv_cols[i]);
        for (int b = 0; b < 9; b++) R[ri * 9 + b] = (v >> b) & 1;
        ri++;
    }
    return hilbert_death_R(3, r, R, maxL, 128, NULL);
}

/* Exhaustive F_2 enumeration for Gr(k, 9) using recursive RREF generator! */
static long long g_total, g_inf, g_counts[64];
static int g_max_death, g_k, g_maxL;
static uint16_t g_best_K[6][9];
static int g_n_best;
static int g_pivs[9];
static uint16_t g_rows[9];

static void rec_rows(int idx) {
    if (idx == g_k) {
        g_total++;
        if (g_k <= 4 && dim_G3_f2(g_k, g_rows) == 0) {
            g_counts[3]++;
            return;
        }
        int d = hilbert_death_f2_K(g_k, g_rows, g_maxL);
        if (d < 0) g_inf++;
        else {
            g_counts[d]++;
            if (d > g_max_death) {
                g_max_death = d;
                memcpy(g_best_K[0], g_rows, g_k * sizeof(uint16_t));
                g_n_best = 1;
            } else if (d == g_max_death && g_n_best < 5) {
                memcpy(g_best_K[g_n_best], g_rows, g_k * sizeof(uint16_t));
                g_n_best++;
            }
        }
        return;
    }
    int p = g_pivs[idx];
    int fcols[9], nf = 0;
    for (int c = p + 1; c < 9; c++) {
        int is_p = 0;
        for (int j = idx + 1; j < g_k; j++) if (g_pivs[j] == c) { is_p = 1; break; }
        if (!is_p) fcols[nf++] = c;
    }
    int lim = 1 << nf;
    for (int m = 0; m < lim; m++) {
        uint16_t r = (1u << p);
        for (int j = 0; j < nf; j++) if ((m >> j) & 1) r |= (1u << fcols[j]);
        g_rows[idx] = r;
        rec_rows(idx + 1);
    }
}

static void rec_pivs(int idx, int start) {
    if (idx == g_k) {
        rec_rows(0);
        return;
    }
    for (int c = start; c <= 9 - (g_k - idx); c++) {
        g_pivs[idx] = c;
        rec_pivs(idx + 1, c + 1);
    }
}

void enum_gr_f2_any(int k, int maxL) {
    init_mod(2);
    g_total = 0; g_inf = 0; g_max_death = 0; g_k = k; g_maxL = maxL; g_n_best = 0;
    memset(g_counts, 0, sizeof(g_counts));
    rec_pivs(0, 0);
    printf("Gr(%d, 9) [rank r=%d] over F_2: total=%lld, inf(>%d)=%lld, max_finite_death=%d\n",
           k, 9 - k, g_total, maxL, g_inf, g_max_death);
    printf("  Deaths:");
    for (int L = 2; L <= maxL; L++) if (g_counts[L]) printf(" L=%d:%lld", L, g_counts[L]);
    printf("\n");
    for (int bi = 0; bi < g_n_best; bi++) {
        printf("  Best #%d (death=%d):", bi, g_max_death);
        for (int i = 0; i < k; i++) printf(" 0x%03x", g_best_K[bi][i]);
        printf("\n");
    }
    fflush(stdout);
}

/*
 * Fast evolutionary / beam search over F_p for dim K = k in dimension d!
 * Key trick to escape the generic dim G_3 = 0 desert:
 *   - Half the seeds come from random sparse K (density 1..3 nonzeros per matrix)
 *   - Half the seeds come from "chained rank-1 / low-rank" K (e.g. u0 x v0, v0 x v1, ...)
 *   - Fitness function rewards:
 *       (1) finite death length L (primary!)
 *       (2) among infinite ones, penalize high growth; actually keep BOTH high finite death AND near-dying!
 *       (3) specifically, for small death L, reward larger dim G_{L-1} so mutations can push death to L+1!
 */
void evo_search_modp(int p, int d, int k, int maxL, int n_restarts, int steps_per_restart, uint64_t seed) {
    init_mod(p);
    rng_state = seed;
    int d2 = d * d;
    int r_target = d2 - k;
    int best_death = 0;
    int best_K[16 * 16];
    int best_dims[64];
    int hist[64] = {0};

    int K[16 * 16], K2[16 * 16], R[16 * 16], dims[64];

    for (int rs = 0; rs < n_restarts; rs++) {
        /* Initialize K with structured sparse / chain / random seed */
        memset(K, 0, sizeof(K));
        int mode = rs % 4;
        if (mode == 0) {
            /* Sparse random entries: 1 to 3 nonzeros per basis vector */
            for (int i = 0; i < k; i++) {
                int nnz = 1 + (xorshift64() % 3);
                for (int t = 0; t < nnz; t++) {
                    int pos = xorshift64() % d2;
                    int val = 1 + (xorshift64() % (p - 1));
                    K[i * d2 + pos] = val;
                }
            }
        } else if (mode == 1) {
            /* Chain of rank-1 tensors + sparse perturbations */
            int vs[8][4];
            for (int t = 0; t <= k && t < 8; t++)
                for (int j = 0; j < d; j++) vs[t][j] = (xorshift64() % 3 == 0) ? (xorshift64() % p) : 0;
            for (int t = 0; t <= k && t < 8; t++) vs[t][t % d] = 1;
            for (int i = 0; i < k; i++) {
                for (int a = 0; a < d; a++)
                    for (int b = 0; b < d; b++)
                        K[i * d2 + a * d + b] = (vs[i][a] * vs[i + 1][b]) % P;
                /* small perturbation */
                if (xorshift64() % 2 == 0) {
                    int pos = xorshift64() % d2;
                    K[i * d2 + pos] = (K[i * d2 + pos] + 1 + (xorshift64() % (p - 1))) % P;
                }
            }
        } else if (mode == 2) {
            /* Start from random MPS/state slices: pick random chain of length 5, take 2-site slices */
            int s[6];
            for (int t = 0; t < 6; t++) s[t] = xorshift64() % d;
            for (int i = 0; i < k; i++) {
                int a = s[i % 5], b = s[(i + 1) % 5];
                K[i * d2 + a * d + b] = 1;
                if (xorshift64() % 2 == 0) {
                    int pos = xorshift64() % d2;
                    K[i * d2 + pos] = (K[i * d2 + pos] + 1 + (xorshift64() % (p - 1))) % P;
                }
            }
        } else {
            /* Upper-triangular / nilpotent biased matrices (high chance of finite long death!) */
            for (int i = 0; i < k; i++) {
                int nnz = 1 + (xorshift64() % 4);
                for (int t = 0; t < nnz; t++) {
                    int a = xorshift64() % d;
                    int b = xorshift64() % d;
                    if (a > b && (xorshift64() % 3 != 0)) { int tmp = a; a = b; b = tmp; }
                    K[i * d2 + a * d + b] = 1 + (xorshift64() % (p - 1));
                }
            }
        }

        int rk = perp_from_K(d2, k, K, R);
        if (rk != k) continue;
        int cur_d = hilbert_death_R(d, r_target, R, maxL, 128, dims);
        int cur_score = (cur_d > 0) ? (cur_d * 1000 + dims[cur_d - 1]) : -100;
        if (cur_d > 0 && cur_d < 64) hist[cur_d]++;
        if (cur_d > best_death) {
            best_death = cur_d;
            memcpy(best_K, K, k * d2 * sizeof(int));
            memcpy(best_dims, dims, (cur_d + 1) * sizeof(int));
        }

        for (int st = 0; st < steps_per_restart; st++) {
            memcpy(K2, K, k * d2 * sizeof(int));
            /* Mutate 1 or 2 entries, or add a scalar multiple of one row to another */
            int mut = xorshift64() % 10;
            if (mut < 6) {
                int i = xorshift64() % k;
                int pos = xorshift64() % d2;
                if (xorshift64() % 3 == 0) K2[i * d2 + pos] = 0;
                else if (p <= 7 || xorshift64() % 2 == 0) K2[i * d2 + pos] = (K2[i * d2 + pos] + 1 + (xorshift64() % (p - 1))) % P;
                else {
                    /* small +-1, +-2 step mod p */
                    int delta = (int)(xorshift64() % 5) - 2;
                    if (delta == 0) delta = 1;
                    int nv = (K2[i * d2 + pos] + delta) % P;
                    if (nv < 0) nv += P;
                    K2[i * d2 + pos] = nv;
                }
            } else if (mut < 9) {
                /* Mutate 2 entries */
                for (int q = 0; q < 2; q++) {
                    int i = xorshift64() % k;
                    int pos = xorshift64() % d2;
                    K2[i * d2 + pos] = (xorshift64() % 3 == 0) ? 0 : (1 + (xorshift64() % (p - 1)));
                }
            } else {
                /* Replace one row with linear combination + perturbation */
                int i = xorshift64() % k;
                int j = xorshift64() % k;
                int c = 1 + (xorshift64() % (p - 1));
                for (int pos = 0; pos < d2; pos++)
                    K2[i * d2 + pos] = (K2[i * d2 + pos] + c * K2[j * d2 + pos]) % P;
                int pos = xorshift64() % d2;
                K2[i * d2 + pos] = (K2[i * d2 + pos] + 1) % P;
            }

            int rk2 = perp_from_K(d2, k, K2, R);
            if (rk2 != k) continue;
            int nd = hilbert_death_R(d, r_target, R, maxL, 128, dims);
            if (nd > 0 && nd < 64) hist[nd]++;
            if (nd > best_death) {
                best_death = nd;
                memcpy(best_K, K2, k * d2 * sizeof(int));
                memcpy(best_dims, dims, (nd + 1) * sizeof(int));
            }
            int nscore;
            if (nd > 0) {
                nscore = nd * 1000 + dims[nd - 1];
            } else if (nd == -1) {
                /* Surviving to maxL: if dims[maxL] is small and shrinking, keep occasionally as stepping stone! */
                nscore = (dims[maxL] <= dims[maxL - 1]) ? (500 - dims[maxL]) : -500;
            } else {
                nscore = -1000;
            }
            if (nscore >= cur_score || (xorshift64() % 100 < 5 && nscore > -500)) {
                memcpy(K, K2, k * d2 * sizeof(int));
                cur_d = nd;
                cur_score = nscore;
            }
        }
    }

    printf("EVO(p=%d, d=%d, dimK=%d [r=%d]): max_finite_death=%d\n", p, d, k, r_target, best_death);
    printf("  Hist:");
    for (int L = 2; L <= maxL; L++) if (hist[L]) printf(" L=%d:%d", L, hist[L]);
    printf("\n");
    if (best_death > 0) {
        printf("  Best Hilbert [0..%d]:", best_death);
        for (int L = 0; L <= best_death; L++) printf(" %d", best_dims[L]);
        printf("\n  Best K basis:\n");
        for (int i = 0; i < k; i++) {
            printf("    [");
            for (int j = 0; j < d2; j++) printf("%s%d", j ? "," : "", best_K[i * d2 + j]);
            printf("]\n");
        }
    }
    fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc < 2) return 0;
    if (strcmp(argv[1], "enum_f2") == 0) {
        int k = atoi(argv[2]);
        int maxL = atoi(argv[3]);
        enum_gr_f2_any(k, maxL);
    } else if (strcmp(argv[1], "evo") == 0) {
        int p = atoi(argv[2]);
        int d = atoi(argv[3]);
        int k = atoi(argv[4]);
        int maxL = atoi(argv[5]);
        int nr = atoi(argv[6]);
        int ns = atoi(argv[7]);
        evo_search_modp(p, d, k, maxL, nr, ns, 123456789ULL + p * 10007 + d * 101 + k);
    }
    return 0;
}
"""

def main():
    with open("/content/pu2_explore.c", "w") as f:
        f.write(C_EXPLORE)
    subprocess.check_call(["gcc", "-O3", "-march=native", "/content/pu2_explore.c", "-o", "/content/pu2_explore"])

    # 1. Exhaustive F_2 for Gr(4, 9) (r=5) and Gr(5, 9) (r=4) and Gr(6, 9) (r=3)!
    for k, maxL in [(4, 18), (5, 22), (6, 26)]:
        t0 = time.time()
        print(f"\n=== Exhaustive F_2 Gr({k}, 9) (rank {9-k}) ===", flush=True)
        out = subprocess.check_output(["/content/pu2_explore", "enum_f2", str(k), str(maxL)]).decode()
        print(out.strip(), f"({time.time()-t0:.2f}s)", flush=True)

    # 2. Evolutionary search over F_3, F_5, F_101 for dim K = 3 (d=3 and d=4), dim K = 4, dim K = 5!
    jobs = [
        # (p, d, k, maxL, restarts, steps)
        (3, 3, 3, 18, 4000, 150),
        (5, 3, 3, 18, 4000, 150),
        (101, 3, 3, 18, 4000, 150),
        (3, 4, 3, 18, 3000, 150),
        (101, 4, 3, 18, 3000, 150),
        (3, 3, 4, 20, 4000, 150),
        (5, 3, 4, 20, 4000, 150),
        (101, 3, 4, 20, 4000, 150),
        (3, 3, 5, 24, 4000, 200),
        (5, 3, 5, 24, 4000, 200),
        (101, 3, 5, 24, 4000, 200),
    ]
    for p, d, k, maxL, nr, ns in jobs:
        t0 = time.time()
        out = subprocess.check_output(
            ["/content/pu2_explore", "evo", str(p), str(d), str(k), str(maxL), str(nr), str(ns)]
        ).decode()
        print(f"\n--- ({time.time()-t0:.2f}s) ---\n" + out.strip(), flush=True)

if __name__ == "__main__":
    main()
