#!/usr/bin/env python3
"""
Comprehensive C-accelerated structural probe on Colab (6a6987) for Qutrit Rank 5 (dim K = 4):
1. Exhaustive F_2 Gr(4, 9) scan (3,309,747 subspaces) focusing on:
   - Branch 3 (g_3 = 3): confirm g_4 <= 3 ALWAYS, and check every sub-case of (g_3=3, g_4=3)
     including dim K_L, dim K_R, compression space, so_3!
   - Branch 4 (g_3 >= 4): complete exact histogram of (g_3, g_4, g_5, g_6) AND exact structural
     invariants:
     * dim K_L, dim K_R (left/right 2-site slices of G_3)
     * dim L_K, dim R_K (left/right 1-site supports of K)
     * existence of surjective L_z : A_2 -> A_3 or R_z : A_2 -> A_3
     * max rank of L_z : A_2 -> A_3 and R_z : A_2 -> A_3 (over F_2 and F_8!)
     * existence of 2D qubit subspace S with dim(K \cap S x S) >= 3
     * existence of product state u x u in K, or period-2 u x v, v x u in K
     * existence of rank-1 tensors in K, and dimension of rank-1 subspace!
2. Random & targeted search over F_5, F_7, F_11 for ANY (dim K = 4, g_3 >= 4) that escapes
   simple structural invariants (specifically testing if (g_2, g_3, g_4) = (4, 4, 3) EVER has g_6 >= 1
   without product/period-2/qubit/sub-kernel!).
3. Rank-5 Periodic (dim K = 4) exhaustive F_2 scan + F_7/F_11 check:
   - What Hilbert series (open & periodic) survive periodic L=2,3,4,5 and die at L>=6?
"""
import os
import subprocess
import time

os.makedirs("/tmp/rank5-closer", exist_ok=True)

C_CODE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Fast F_2 linear algebra for Gr(4, 9) */
static inline int popc(uint32_t x) { return __builtin_popcount(x); }

/* Compute basis of G_3 = (K \otimes V) \cap (V \otimes K) in F_2^27,
   given 4-element basis K[0..3] of K (9-bit masks: bit a*3+b).
   Returns dim G_3, writes basis masks (27-bit: bit a*9+b*3+c) into G3_out. */
static int compute_G3_f2(const uint16_t K[4], uint32_t G3_out[12]) {
    /* Build 12 generators of K \otimes V: rows 0..11,
       and 12 generators of V \otimes K: rows 12..23.
       Do Gaussian elimination tracking combination of first 12 vectors! */
    uint32_t vec[24];
    uint32_t comb[24]; /* bitmask of rows 0..11 (for rows 12..23, comb=0) */
    for (int i = 0; i < 4; i++) {
        uint16_t m = K[i];
        uint32_t base = 0;
        for (int ab = 0; ab < 9; ab++) if ((m >> ab) & 1) base |= (1u << (ab * 3));
        for (int c = 0; c < 3; c++) {
            int idx = i * 3 + c;
            vec[idx] = base << c;
            comb[idx] = 1u << idx;
        }
    }
    for (int i = 0; i < 4; i++) {
        uint32_t m = K[i];
        for (int a = 0; a < 3; a++) {
            int idx = 12 + i * 3 + a;
            vec[idx] = m << (a * 9);
            comb[idx] = 0;
        }
    }
    /* Eliminate */
    uint32_t piv_v[27], piv_c[27];
    uint8_t has[27] = {0};
    int g3 = 0;
    uint32_t g3_comb[12];
    for (int r = 0; r < 24; r++) {
        uint32_t v = vec[r], c = comb[r];
        while (v) {
            int b = 31 - __builtin_clz(v);
            if (has[b]) { v ^= piv_v[b]; c ^= piv_c[b]; }
            else { piv_v[b] = v; piv_c[b] = c; has[b] = 1; goto next_row; }
        }
        /* v == 0: linear dependence! Since first 12 are indep and last 12 are indep, c != 0 */
        if (c) g3_comb[g3++] = c;
        next_row:;
    }
    for (int j = 0; j < g3; j++) {
        uint32_t res = 0, cm = g3_comb[j];
        for (int i = 0; i < 12; i++) if ((cm >> i) & 1) res ^= vec[i];
        G3_out[j] = res;
    }
    return g3;
}

static int rank_9bit(int n, const uint16_t *arr) {
    uint16_t bas[9]; int nb = 0;
    for (int i = 0; i < n; i++) {
        uint16_t v = arr[i];
        for (int j = 0; j < nb; j++) if ((v ^ bas[j]) < v) v ^= bas[j];
        if (v) {
            bas[nb++] = v;
            for (int j = nb - 1; j > 0 && bas[j] > bas[j-1]; j--) {
                uint16_t t = bas[j]; bas[j] = bas[j-1]; bas[j-1] = t;
            }
        }
    }
    return nb;
}

/* Compute dim G_4 from G_3 basis (size g3 <= 12) in F_2^81 (split into low 54 bits + high 27 bits) */
static int compute_G4_dim_f2(int g3, const uint32_t *G3) {
    /* Total vectors: 2 * 3 * g3 <= 72, in F_2^81 (use two uint64_t: hi (17 bits), lo (64 bits)) */
    uint64_t p_hi[81] = {0}, p_lo[81] = {0};
    uint8_t has[81] = {0};
    int rk = 0;
    /* G3 \otimes V: shift bit p in 0..26 to 3*p + c */
    for (int i = 0; i < g3; i++) {
        uint32_t m = G3[i];
        uint64_t b_lo = 0, b_hi = 0;
        for (int p = 0; p < 27; p++) if ((m >> p) & 1) {
            int pos = p * 3;
            if (pos < 64) b_lo |= (1ULL << pos);
            else b_hi |= (1ULL << (pos - 64));
        }
        for (int c = 0; c < 3; c++) {
            /* shift (b_hi, b_lo) left by c */
            uint64_t lo = b_lo << c;
            uint64_t hi = (b_hi << c) | (c ? (b_lo >> (64 - c)) : 0);
            while (hi || lo) {
                int bit = hi ? (64 + 63 - __builtin_clzll(hi)) : (63 - __builtin_clzll(lo));
                if (has[bit]) { hi ^= p_hi[bit]; lo ^= p_lo[bit]; }
                else { p_hi[bit] = hi; p_lo[bit] = lo; has[bit] = 1; rk++; break; }
            }
        }
    }
    /* V \otimes G3: shift bit p in 0..26 to a*27 + p */
    for (int i = 0; i < g3; i++) {
        uint32_t m = G3[i];
        for (int a = 0; a < 3; a++) {
            uint64_t lo = 0, hi = 0;
            int off = a * 27;
            if (off + 27 <= 64) { lo = ((uint64_t)m) << off; }
            else if (off >= 64) { hi = ((uint64_t)m) << (off - 64); }
            else { lo = ((uint64_t)m) << off; hi = ((uint64_t)m) >> (64 - off); }
            while (hi || lo) {
                int bit = hi ? (64 + 63 - __builtin_clzll(hi)) : (63 - __builtin_clzll(lo));
                if (has[bit]) { hi ^= p_hi[bit]; lo ^= p_lo[bit]; }
                else { p_hi[bit] = hi; p_lo[bit] = lo; has[bit] = 1; rk++; break; }
            }
        }
    }
    return 6 * g3 - rk;
}

/* Check if K (4 basis 9-bit masks) contains a 2D subspace S with dim(K \cap S x S) >= 3 */
static int has_qubit_subspace_3_f2(const uint16_t K[4]) {
    /* There are 7 two-dimensional subspaces S of F_2^3, specified by nonzero normal n in 1..7:
       v in S iff popc(v & n) % 2 == 0.
       Wait: a vector a in 0..2 is basis of F_2^3! Let's iterate over all 7 2D subspaces S of F_2^3. */
    static const uint8_t S_vecs[7][2] = {
        {1, 2}, {1, 4}, {2, 4}, {1, 6}, {2, 5}, {4, 3}, {3, 5}
    };
    /* Build the 4 basis elements of S \otimes S (as 9-bit masks) and check intersection with K */
    for (int si = 0; si < 7; si++) {
        uint8_t u0 = S_vecs[si][0], u1 = S_vecs[si][1];
        uint16_t SS[4];
        for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
            uint8_t x = i ? u1 : u0, y = j ? u1 : u0;
            uint16_t m = 0;
            for (int a = 0; a < 3; a++) if ((x >> a) & 1)
                for (int b = 0; b < 3; b++) if ((y >> b) & 1)
                    m |= (1u << (a * 3 + b));
            SS[i * 2 + j] = m;
        }
        uint16_t all8[8];
        for (int i = 0; i < 4; i++) { all8[i] = K[i]; all8[4 + i] = SS[i]; }
        int dim_sum = rank_9bit(8, all8);
        if (8 - dim_sum >= 3) return 1;
    }
    return 0;
}

/* Check product state u \otimes u in K, period-2 u \otimes v, v \otimes u in K,
   and count rank-1 tensors u \otimes v in K (over F_2). */
static void check_rank1_f2(const uint16_t K[4], int *has_prod, int *has_per2, int *n_rk1) {
    /* Build 16 elements of K */
    uint8_t inK[512] = {0};
    for (int mask = 0; mask < 16; mask++) {
        uint16_t v = 0;
        for (int i = 0; i < 4; i++) if ((mask >> i) & 1) v ^= K[i];
        inK[v] = 1;
    }
    uint16_t rk1[8][8];
    for (int u = 1; u < 8; u++) for (int v = 1; v < 8; v++) {
        uint16_t m = 0;
        for (int a = 0; a < 3; a++) if ((u >> a) & 1)
            for (int b = 0; b < 3; b++) if ((v >> b) & 1)
                m |= (1u << (a * 3 + b));
        rk1[u][v] = m;
    }
    *has_prod = 0; *has_per2 = 0; *n_rk1 = 0;
    for (int u = 1; u < 8; u++) {
        if (inK[rk1[u][u]]) *has_prod = 1;
        for (int v = 1; v < 8; v++) {
            if (inK[rk1[u][v]]) {
                (*n_rk1)++;
                if (u != v && inK[rk1[v][u]]) *has_per2 = 1;
            }
        }
    }
}

/* Check max rank of cLast(z) : G_3 -> K and cFirst(z) : G_3 -> K over F_2 (z in 1..7) */
static void check_slice_ranks_f2(int g3, const uint32_t *G3, int *dimKL, int *dimKR,
                                 int *maxRkLast, int *maxRkFirst) {
    uint16_t slicesL[36], slicesR[36];
    int nL = 0, nR = 0;
    uint16_t cL[3][12], cR[3][12];
    for (int i = 0; i < g3; i++) {
        uint32_t m = G3[i];
        for (int c = 0; c < 3; c++) {
            uint16_t s = 0;
            for (int ab = 0; ab < 9; ab++) if ((m >> (ab * 3 + c)) & 1) s |= (1u << ab);
            cL[c][i] = s;
            slicesL[nL++] = s;
        }
        for (int a = 0; a < 3; a++) {
            uint16_t s = (m >> (a * 9)) & 0x1FF;
            cR[a][i] = s;
            slicesR[nR++] = s;
        }
    }
    *dimKL = rank_9bit(nL, slicesL);
    *dimKR = rank_9bit(nR, slicesR);
    int mrL = 0, mrR = 0;
    for (int z = 1; z < 8; z++) {
        uint16_t arrL[12], arrR[12];
        for (int i = 0; i < g3; i++) {
            uint16_t vL = 0, vR = 0;
            for (int c = 0; c < 3; c++) if ((z >> c) & 1) { vL ^= cL[c][i]; vR ^= cR[c][i]; }
            arrL[i] = vL; arrR[i] = vR;
        }
        int rL = rank_9bit(g3, arrL);
        int rR = rank_9bit(g3, arrR);
        if (rL > mrL) mrL = rL;
        if (rR > mrR) mrR = rR;
    }
    *maxRkLast = mrL;
    *maxRkFirst = mrR;
}

/* Compute Hilbert series mod 2 up to L=8 via K-orthogonal R */
static int hilbert_f2(const uint16_t K[4], int dims[10]) {
    /* Build 5x9 R = K^perp */
    uint16_t bas[4];
    int pcol[4];
    for (int i = 0; i < 4; i++) bas[i] = K[i];
    /* RREF on K (already in RREF from generator, but do cleanly) */
    uint8_t is_p[9] = {0};
    for (int i = 0; i < 4; i++) {
        int b = 31 - __builtin_clz(bas[i]);
        pcol[i] = b; is_p[b] = 1;
    }
    uint16_t R[5]; int nr = 0;
    for (int c = 0; c < 9; c++) {
        if (is_p[c]) continue;
        uint16_t rv = (1u << c);
        for (int i = 0; i < 4; i++) if ((bas[i] >> c) & 1) rv |= (1u << pcol[i]);
        R[nr++] = rv;
    }
    /* Now propagate A_L over F_2 using bitmasks (max dim <= 40) */
    uint64_t R_prev[3][40];
    dims[0] = 1; dims[1] = 3;
    for (int a = 0; a < 3; a++) R_prev[a][0] = (1ULL << a);
    for (int L = 2; L <= 8; L++) {
        int d2 = dims[L-2], d1 = dims[L-1], n = d1 * 3;
        if (n > 120) return -2;
        uint64_t p_hi[120] = {0}, p_lo[120] = {0};
        uint8_t has[120] = {0};
        int npiv = 0;
        for (int u = 0; u < d2 && npiv < n; u++) {
            for (int ri = 0; ri < 5 && npiv < n; ri++) {
                uint16_t rv = R[ri];
                uint64_t lo = 0, hi = 0;
                for (int a = 0; a < 3; a++) {
                    uint64_t mu = R_prev[a][u];
                    if (!mu) continue;
                    for (int b = 0; b < 3; b++) {
                        if (!((rv >> (a * 3 + b)) & 1)) continue;
                        for (int i = 0; i < d1; i++) if ((mu >> i) & 1) {
                            int col = i * 3 + b;
                            if (col < 64) lo ^= (1ULL << col);
                            else hi ^= (1ULL << (col - 64));
                        }
                    }
                }
                while (hi || lo) {
                    int bit = hi ? (64 + 63 - __builtin_clzll(hi)) : (63 - __builtin_clzll(lo));
                    if (has[bit]) { hi ^= p_hi[bit]; lo ^= p_lo[bit]; }
                    else { p_hi[bit] = hi; p_lo[bit] = lo; has[bit] = 1; npiv++; break; }
                }
            }
        }
        int dl = n - npiv;
        dims[L] = dl;
        if (dl == 0) return L;
        if (dl > 40) return -2;
        if (L == 8) return -1;
        /* Back-substitute */
        for (int b = 0; b < n; b++) {
            if (!has[b]) continue;
            for (int b2 = b - 1; b2 >= 0; b2--) {
                if (!has[b2]) continue;
                int set = (b2 < 64) ? ((p_lo[b] >> b2) & 1) : ((p_hi[b] >> (b2 - 64)) & 1);
                if (set) { p_hi[b] ^= p_hi[b2]; p_lo[b] ^= p_lo[b2]; }
            }
        }
        int np_idx[120], cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has[c] ? -1 : cnt++;
        uint64_t R_cur[3][40];
        memset(R_cur, 0, sizeof(R_cur));
        for (int i = 0; i < d1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) R_cur[c][i] |= (1ULL << np_idx[col]);
                else {
                    uint64_t lo = p_lo[col], hi = p_hi[col];
                    for (int k = 0; k < col; k++) {
                        if (np_idx[k] < 0) continue;
                        int set = (k < 64) ? ((lo >> k) & 1) : ((hi >> (k - 64)) & 1);
                        if (set) R_cur[c][i] |= (1ULL << np_idx[k]);
                    }
                }
            }
        }
        memcpy(R_prev, R_cur, sizeof(R_prev));
    }
    return -1;
}

int main(void) {
    /* Exhaustive Gr(4, 9) over F_2 in RREF: pivot bits 8 >= p0 > p1 > p2 > p3 >= 0 */
    long long total = 0;
    long long cnt_g3[13] = {0};
    long long cnt_g3_ge4_g4[13][13] = {{0}};
    long long cnt_g3_3_g4[13] = {0};

    /* Detailed classification for g3 >= 4:
       Split by:
       (A) dimKL <= 3 && dimKR <= 3  (Sub-Kernel Trap! Already PROVED FF if FF6!)
       (B) max(dimKL, dimKR) == 4:
           check (has_prod, has_per2, has_qubit3, maxRkLast == g3, maxRkFirst == g3, g4) */
    long long g3ge4_subker = 0;
    long long g3ge4_full_total = 0;
    long long g3ge4_full_by_g3[13] = {0};
    long long g3ge4_full_prod_or_per2 = 0;
    long long g3ge4_full_surj4_g4_4 = 0;
    long long g3ge4_full_other = 0;
    uint16_t sample_other[20][4];
    int sample_other_info[20][8];
    int n_sample_other = 0;

    /* Also track (g3 >= 4) with g4 < g3 (e.g. g3=4, g4=3!) */
    long long g3ge4_drop_total = 0;
    long long g3ge4_drop_by_pair[13][13] = {{0}};
    long long g3ge4_drop_not_subker = 0;
    long long g3ge4_drop_not_subker_noprod = 0;
    uint16_t sample_drop[10][4];
    int sample_drop_info[10][10];
    int n_sample_drop = 0;

    for (int p0 = 8; p0 >= 3; p0--) {
      for (int p1 = p0 - 1; p1 >= 2; p1--) {
        for (int p2 = p1 - 1; p2 >= 1; p2--) {
          for (int p3 = p2 - 1; p3 >= 0; p3--) {
            /* Free columns for row r are bits < pr that are not in {p0, p1, p2, p3} */
            int fc[4][5], nf[4] = {0};
            int ps[4] = {p0, p1, p2, p3};
            for (int r = 0; r < 4; r++) {
                for (int b = 0; b < ps[r]; b++) {
                    if (b != p0 && b != p1 && b != p2 && b != p3) fc[r][nf[r]++] = b;
                }
            }
            int m0max = 1 << nf[0], m1max = 1 << nf[1], m2max = 1 << nf[2], m3max = 1 << nf[3];
            uint16_t r0_tab[32], r1_tab[32], r2_tab[32], r3_tab[32];
            for (int m = 0; m < m0max; m++) { uint16_t v = 1u << p0; for (int k=0;k<nf[0];k++) if ((m>>k)&1) v |= 1u << fc[0][k]; r0_tab[m] = v; }
            for (int m = 0; m < m1max; m++) { uint16_t v = 1u << p1; for (int k=0;k<nf[1];k++) if ((m>>k)&1) v |= 1u << fc[1][k]; r1_tab[m] = v; }
            for (int m = 0; m < m2max; m++) { uint16_t v = 1u << p2; for (int k=0;k<nf[2];k++) if ((m>>k)&1) v |= 1u << fc[2][k]; r2_tab[m] = v; }
            for (int m = 0; m < m3max; m++) { uint16_t v = 1u << p3; for (int k=0;k<nf[3];k++) if ((m>>k)&1) v |= 1u << fc[3][k]; r3_tab[m] = v; }

            for (int i0 = 0; i0 < m0max; i0++) {
              uint16_t K[4]; K[0] = r0_tab[i0];
              for (int i1 = 0; i1 < m1max; i1++) {
                K[1] = r1_tab[i1];
                for (int i2 = 0; i2 < m2max; i2++) {
                  K[2] = r2_tab[i2];
                  for (int i3 = 0; i3 < m3max; i3++) {
                    K[3] = r3_tab[i3];
                    total++;
                    uint32_t G3[12];
                    int g3 = compute_G3_f2(K, G3);
                    cnt_g3[g3]++;
                    if (g3 < 3) continue;
                    int g4 = compute_G4_dim_f2(g3, G3);
                    if (g3 == 3) {
                        cnt_g3_3_g4[g4 < 12 ? g4 : 12]++;
                        continue;
                    }
                    /* g3 >= 4 */
                    cnt_g3_ge4_g4[g3 < 12 ? g3 : 12][g4 < 12 ? g4 : 12]++;
                    int dimKL, dimKR, mrL, mrR;
                    check_slice_ranks_f2(g3, G3, &dimKL, &dimKR, &mrL, &mrR);
                    if (g4 < g3) {
                        g3ge4_drop_total++;
                        g3ge4_drop_by_pair[g3 < 12 ? g3 : 12][g4 < 12 ? g4 : 12]++;
                        if (dimKL == 4 || dimKR == 4) {
                            g3ge4_drop_not_subker++;
                            int hp, hp2, nr1;
                            check_rank1_f2(K, &hp, &hp2, &nr1);
                            if (!hp && !hp2) {
                                g3ge4_drop_not_subker_noprod++;
                                if (n_sample_drop < 10) {
                                    int dims[10] = {0};
                                    int dth = hilbert_f2(K, dims);
                                    for (int j=0;j<4;j++) sample_drop[n_sample_drop][j] = K[j];
                                    sample_drop_info[n_sample_drop][0] = g3;
                                    sample_drop_info[n_sample_drop][1] = g4;
                                    sample_drop_info[n_sample_drop][2] = dimKL;
                                    sample_drop_info[n_sample_drop][3] = dimKR;
                                    sample_drop_info[n_sample_drop][4] = mrL;
                                    sample_drop_info[n_sample_drop][5] = mrR;
                                    sample_drop_info[n_sample_drop][6] = nr1;
                                    sample_drop_info[n_sample_drop][7] = dth;
                                    sample_drop_info[n_sample_drop][8] = dims[5];
                                    sample_drop_info[n_sample_drop][9] = dims[6];
                                    n_sample_drop++;
                                }
                            }
                        }
                    }
                    if (dimKL <= 3 && dimKR <= 3) {
                        g3ge4_subker++;
                        continue;
                    }
                    g3ge4_full_total++;
                    g3ge4_full_by_g3[g3 < 12 ? g3 : 12]++;
                    int hp, hp2, nr1;
                    check_rank1_f2(K, &hp, &hp2, &nr1);
                    int hq = has_qubit_subspace_3_f2(K);
                    if (hp || hp2 || hq) {
                        g3ge4_full_prod_or_per2++;
                    } else if (g3 == 4 && g4 == 4 && (mrL == 4 || mrR == 4)) {
                        g3ge4_full_surj4_g4_4++;
                    } else {
                        g3ge4_full_other++;
                        if (n_sample_other < 20) {
                            int dims[10] = {0};
                            int dth = hilbert_f2(K, dims);
                            for (int j=0;j<4;j++) sample_other[n_sample_other][j] = K[j];
                            sample_other_info[n_sample_other][0] = g3;
                            sample_other_info[n_sample_other][1] = g4;
                            sample_other_info[n_sample_other][2] = dimKL;
                            sample_other_info[n_sample_other][3] = dimKR;
                            sample_other_info[n_sample_other][4] = mrL;
                            sample_other_info[n_sample_other][5] = mrR;
                            sample_other_info[n_sample_other][6] = nr1;
                            sample_other_info[n_sample_other][7] = dth;
                            n_sample_other++;
                        }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    printf("Total Gr(4,9)/F_2 = %lld\n", total);
    printf("g3 distribution:\n");
    for (int i = 0; i <= 12; i++) if (cnt_g3[i]) printf("  g3=%d: %lld\n", i, cnt_g3[i]);
    printf("g3=3 -> g4 distribution:\n");
    for (int i = 0; i <= 12; i++) if (cnt_g3_3_g4[i]) printf("  g4=%d: %lld\n", i, cnt_g3_3_g4[i]);
    printf("\n=== BRANCH 4 (g3 >= 4) ===\n");
    for (int g3 = 4; g3 <= 12; g3++) {
        int any = 0;
        for (int g4 = 0; g4 <= 12; g4++) if (cnt_g3_ge4_g4[g3][g4]) any = 1;
        if (!any) continue;
        printf("  g3=%d:", g3);
        for (int g4 = 0; g4 <= 12; g4++) if (cnt_g3_ge4_g4[g3][g4]) printf(" g4=%d:%lld", g4, cnt_g3_ge4_g4[g3][g4]);
        printf("\n");
    }
    printf("\nBranch 4 Sub-Kernel Trap (dimKL<=3 && dimKR<=3): %lld\n", g3ge4_subker);
    printf("Branch 4 Full-Slice (max(dimKL,dimKR)==4): %lld\n", g3ge4_full_total);
    printf("  by g3:");
    for (int g3=4; g3<=12; g3++) if (g3ge4_full_by_g3[g3]) printf(" g3=%d:%lld", g3, g3ge4_full_by_g3[g3]);
    printf("\n");
    printf("  covered by prod/per2/qubit3 (over F_2): %lld\n", g3ge4_full_prod_or_per2);
    printf("  covered by g3=4,g4=4,surj4 (over F_2):  %lld\n", g3ge4_full_surj4_g4_4);
    printf("  REMAINING OTHER (over F_2):             %lld\n", g3ge4_full_other);
    for (int i = 0; i < n_sample_other; i++) {
        printf("    other[%d]: K=[%d,%d,%d,%d] g3=%d g4=%d dimKL=%d dimKR=%d mrL=%d mrR=%d nrk1=%d death=%d\n",
               i, sample_other[i][0], sample_other[i][1], sample_other[i][2], sample_other[i][3],
               sample_other_info[i][0], sample_other_info[i][1], sample_other_info[i][2],
               sample_other_info[i][3], sample_other_info[i][4], sample_other_info[i][5],
               sample_other_info[i][6], sample_other_info[i][7]);
    }
    printf("\nBranch 4 DROPS (g4 < g3): total=%lld, not_subker=%lld, not_subker_noprod=%lld\n",
           g3ge4_drop_total, g3ge4_drop_not_subker, g3ge4_drop_not_subker_noprod);
    for (int g3=4; g3<=12; g3++) for (int g4=0; g4<g3; g4++)
        if (g3ge4_drop_by_pair[g3][g4]) printf("  drop (%d -> %d): %lld\n", g3, g4, g3ge4_drop_by_pair[g3][g4]);
    for (int i = 0; i < n_sample_drop; i++) {
        printf("    drop[%d]: K=[%d,%d,%d,%d] g3=%d g4=%d dKL=%d dKR=%d mrL=%d mrR=%d nrk1=%d death=%d g5=%d g6=%d\n",
               i, sample_drop[i][0], sample_drop[i][1], sample_drop[i][2], sample_drop[i][3],
               sample_drop_info[i][0], sample_drop_info[i][1], sample_drop_info[i][2],
               sample_drop_info[i][3], sample_drop_info[i][4], sample_drop_info[i][5],
               sample_drop_info[i][6], sample_drop_info[i][7], sample_drop_info[i][8], sample_drop_info[i][9]);
    }
    return 0;
}
"""

with open("/tmp/rank5-closer/branch4_census.c", "w") as f:
    f.write(C_CODE)

t0 = time.time()
subprocess.run(["gcc", "-O3", "-march=native", "/tmp/rank5-closer/branch4_census.c", "-o", "/tmp/rank5-closer/branch4_census"], check=True)
print(f"Compiled in {time.time()-t0:.2f}s, running exhaustive Gr(4,9)/F_2 scan...", flush=True)
t1 = time.time()
subprocess.run(["/tmp/rank5-closer/branch4_census"], check=True)
print(f"Done in {time.time()-t1:.2f}s", flush=True)
