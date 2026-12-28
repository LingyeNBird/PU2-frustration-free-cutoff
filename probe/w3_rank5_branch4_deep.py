#!/usr/bin/env python3
"""
Deep algebraic inspection of Branch 4 (dim K = 4, g_3 >= 4) & Periodic-5 on Colab (6a6987):
1. Exhaustive F_2 analysis of ALL 672 'other' subspaces:
   - Compute EXACT polynomial det(L_z : A_2 -> A_3) and det(R_z : A_2 -> A_3) in F_2[z0,z1,z2]
     (by evaluating over F_8 / F_16 or symbolic determinant!).
   - Print explicit canonical representatives of EVERY GL_3(F_2)-orbit among the 672!
   - Check if ANY of the 3,309,747 Gr(4,9)/F_2 subspaces has:
     * g_3 >= 4, g_4 = 3, g_5 >= 2 (WITHOUT prod/per2/subker)
     * g_3 = 4, g_4 = 4, BOTH det(L_z)==0 AND det(R_z)==0 as polynomials (WITHOUT prod/per2/subker)
     * g_3 >= 5, max(dimKL, dimKR) == 4 (WITHOUT prod/per2/qubit3)
2. Also check F_2 Rank-5 Periodic L=5: does ANY subspace satisfy IsFF1DPeriodicQ h 5 and die at open L>=6?
3. Also sample F_3 and F_5 subspaces with g_3 >= 4 (via rank-1 / structured / SA mining) to test
   whether (4,4,3,2,1) or singular-det (g_3=4, g_4=4) can exist in odd characteristic!
"""
import subprocess
import time
import sympy as sp

# Part 1: Decode the sample 'other' K's from task-82 and inspect their EXACT polynomial det(L_z), det(R_z),
# and ALL 672 'other' cases via fast C program!
C_DEEP = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* GF(16) arithmetic with poly x^4 + x + 1 = 0x13 to test polynomial non-vanishing of 4x4 det! */
static uint8_t gf_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 4; i++) {
        if (b & 1) r ^= a;
        uint8_t hi = a & 8;
        a = (a << 1) & 15;
        if (hi) a ^= 3;
        b >>= 1;
    }
    return r;
}
static uint8_t gf_inv[16];
static void init_gf16(void) {
    gf_inv[0] = 0;
    for (int a = 1; a < 16; a++)
        for (int b = 1; b < 16; b++)
            if (gf_mul(a, b) == 1) gf_inv[a] = b;
}

static int rank_4x4_gf16(uint8_t M[4][4]) {
    uint8_t A[4][4]; memcpy(A, M, 16);
    int rk = 0;
    for (int c = 0; c < 4 && rk < 4; c++) {
        int f = -1;
        for (int r = rk; r < 4; r++) if (A[r][c]) { f = r; break; }
        if (f < 0) continue;
        for (int j = 0; j < 4; j++) { uint8_t t = A[rk][j]; A[rk][j] = A[f][j]; A[f][j] = t; }
        uint8_t inv = gf_inv[A[rk][c]];
        for (int j = 0; j < 4; j++) A[rk][j] = gf_mul(A[rk][j], inv);
        for (int r = 0; r < 4; r++) if (r != rk && A[r][c]) {
            uint8_t fac = A[r][c];
            for (int j = 0; j < 4; j++) A[r][j] ^= gf_mul(fac, A[rk][j]);
        }
        rk++;
    }
    return rk;
}

static int compute_G3_f2(const uint16_t K[4], uint32_t G3_out[12]) {
    uint32_t vec[24], comb[24];
    for (int i = 0; i < 4; i++) {
        uint16_t m = K[i]; uint32_t base = 0;
        for (int ab = 0; ab < 9; ab++) if ((m >> ab) & 1) base |= (1u << (ab * 3));
        for (int c = 0; c < 3; c++) { vec[i*3+c] = base << c; comb[i*3+c] = 1u << (i*3+c); }
    }
    for (int i = 0; i < 4; i++)
        for (int a = 0; a < 3; a++) { vec[12+i*3+a] = K[i] << (a*9); comb[12+i*3+a] = 0; }
    uint32_t piv_v[27], piv_c[27], g3_comb[12];
    uint8_t has[27] = {0}; int g3 = 0;
    for (int r = 0; r < 24; r++) {
        uint32_t v = vec[r], c = comb[r];
        while (v) {
            int b = 31 - __builtin_clz(v);
            if (has[b]) { v ^= piv_v[b]; c ^= piv_c[b]; }
            else { piv_v[b] = v; piv_c[b] = c; has[b] = 1; goto nxt; }
        }
        if (c) g3_comb[g3++] = c;
        nxt:;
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

/* Express 9-bit vector v in K[0..3] (which is in RREF!) */
static uint8_t coords_in_K(const uint16_t K[4], const int pcol[4], uint16_t v) {
    uint8_t c = 0;
    for (int i = 0; i < 4; i++) if ((v >> pcol[i]) & 1) { c |= (1u << i); v ^= K[i]; }
    return c;
}

/* Check over GF(16) if exists z in GF(16)^3 with cLast(z) or cFirst(z) of rank 4 (when g3 == 4)! */
static void check_gf16_inv4(const uint16_t K[4], const uint32_t G3[4], int *invL_gf16, int *invR_gf16) {
    int pcol[4];
    for (int i = 0; i < 4; i++) pcol[i] = 31 - __builtin_clz(K[i]);
    uint8_t ML[3][4][4], MR[3][4][4];
    for (int c = 0; c < 3; c++) {
        for (int j = 0; j < 4; j++) {
            uint16_t sL = 0, sR = (G3[j] >> (c * 9)) & 0x1FF;
            for (int ab = 0; ab < 9; ab++) if ((G3[j] >> (ab * 3 + c)) & 1) sL |= (1u << ab);
            uint8_t coL = coords_in_K(K, pcol, sL);
            uint8_t coR = coords_in_K(K, pcol, sR);
            for (int i = 0; i < 4; i++) {
                ML[c][i][j] = (coL >> i) & 1;
                MR[c][i][j] = (coR >> i) & 1;
            }
        }
    }
    *invL_gf16 = 0; *invR_gf16 = 0;
    /* Degree of 4x4 det is 4, GF(16) has 16 > 4 elements, so checking all (1, z1, z2) + (0, 1, z2) + (0,0,1)
       is 100% EXACT for polynomial non-vanishing over F_2bar! */
    for (int t = 0; t < 273; t++) {
        uint8_t z0, z1, z2;
        if (t < 256) { z0 = 1; z1 = t >> 4; z2 = t & 15; }
        else if (t < 272) { z0 = 0; z1 = 1; z2 = t - 256; }
        else { z0 = 0; z1 = 0; z2 = 1; }
        if (!*invL_gf16) {
            uint8_t M[4][4];
            for (int i=0;i<4;i++) for (int j=0;j<4;j++)
                M[i][j] = (ML[0][i][j] ? z0 : 0) ^ (ML[1][i][j] ? z1 : 0) ^ (ML[2][i][j] ? z2 : 0);
            if (rank_4x4_gf16(M) == 4) *invL_gf16 = 1;
        }
        if (!*invR_gf16) {
            uint8_t M[4][4];
            for (int i=0;i<4;i++) for (int j=0;j<4;j++)
                M[i][j] = (MR[0][i][j] ? z0 : 0) ^ (MR[1][i][j] ? z1 : 0) ^ (MR[2][i][j] ? z2 : 0);
            if (rank_4x4_gf16(M) == 4) *invR_gf16 = 1;
        }
        if (*invL_gf16 && *invR_gf16) break;
    }
}

static void check_rank1_f2(const uint16_t K[4], int *has_prod, int *has_per2) {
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
    *has_prod = 0; *has_per2 = 0;
    for (int u = 1; u < 8; u++) {
        if (inK[rk1[u][u]]) *has_prod = 1;
        for (int v = 1; v < 8; v++)
            if (u != v && inK[rk1[u][v]] && inK[rk1[v][u]]) *has_per2 = 1;
    }
}

/* Check over GF(16) if K has a product state u \otimes u (for u in GF(16)^3 \ {0})! */
static int has_prod_gf16(const uint16_t K[4]) {
    int pcol[4]; uint8_t is_p[9] = {0};
    for (int i = 0; i < 4; i++) { pcol[i] = 31 - __builtin_clz(K[i]); is_p[pcol[i]] = 1; }
    uint16_t R[5]; int nr = 0;
    for (int c = 0; c < 9; c++) if (!is_p[c]) {
        uint16_t rv = 1u << c;
        for (int i = 0; i < 4; i++) if ((K[i] >> c) & 1) rv |= 1u << pcol[i];
        R[nr++] = rv;
    }
    /* Check all 273 points u in P^2(GF(16)) */
    for (int t = 0; t < 273; t++) {
        uint8_t u[3];
        if (t < 256) { u[0] = 1; u[1] = t >> 4; u[2] = t & 15; }
        else if (t < 272) { u[0] = 0; u[1] = 1; u[2] = t - 256; }
        else { u[0] = 0; u[1] = 0; u[2] = 1; }
        int ok = 1;
        for (int ri = 0; ri < 5; ri++) {
            uint8_t s = 0;
            for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
                if ((R[ri] >> (a * 3 + b)) & 1) s ^= gf_mul(u[a], u[b]);
            if (s) { ok = 0; break; }
        }
        if (ok) return 1;
    }
    return 0;
}

static int hilbert_f2(const uint16_t K[4], int dims[10]) {
    int pcol[4]; uint8_t is_p[9] = {0};
    for (int i = 0; i < 4; i++) { pcol[i] = 31 - __builtin_clz(K[i]); is_p[pcol[i]] = 1; }
    uint16_t R[5]; int nr = 0;
    for (int c = 0; c < 9; c++) if (!is_p[c]) {
        uint16_t rv = 1u << c;
        for (int i = 0; i < 4; i++) if ((K[i] >> c) & 1) rv |= 1u << pcol[i];
        R[nr++] = rv;
    }
    uint64_t R_prev[3][40];
    dims[0] = 1; dims[1] = 3;
    for (int a = 0; a < 3; a++) R_prev[a][0] = (1ULL << a);
    for (int L = 2; L <= 8; L++) {
        int d2 = dims[L-2], d1 = dims[L-1], n = d1 * 3;
        if (n > 120) return -2;
        uint64_t p_hi[120] = {0}, p_lo[120] = {0}; uint8_t has[120] = {0}; int npiv = 0;
        for (int u = 0; u < d2 && npiv < n; u++)
            for (int ri = 0; ri < 5 && npiv < n; ri++) {
                uint16_t rv = R[ri]; uint64_t lo = 0, hi = 0;
                for (int a = 0; a < 3; a++) {
                    uint64_t mu = R_prev[a][u]; if (!mu) continue;
                    for (int b = 0; b < 3; b++) if ((rv >> (a*3+b)) & 1)
                        for (int i = 0; i < d1; i++) if ((mu >> i) & 1) {
                            int col = i * 3 + b;
                            if (col < 64) lo ^= (1ULL << col); else hi ^= (1ULL << (col - 64));
                        }
                }
                while (hi || lo) {
                    int bit = hi ? (64 + 63 - __builtin_clzll(hi)) : (63 - __builtin_clzll(lo));
                    if (has[bit]) { hi ^= p_hi[bit]; lo ^= p_lo[bit]; }
                    else { p_hi[bit] = hi; p_lo[bit] = lo; has[bit] = 1; npiv++; break; }
                }
            }
        int dl = n - npiv; dims[L] = dl;
        if (dl == 0) return L;
        if (dl > 40) return -2;
        if (L == 8) return -1;
        for (int b = 0; b < n; b++) if (has[b])
            for (int b2 = b - 1; b2 >= 0; b2--) if (has[b2]) {
                int set = (b2 < 64) ? ((p_lo[b] >> b2) & 1) : ((p_hi[b] >> (b2 - 64)) & 1);
                if (set) { p_hi[b] ^= p_hi[b2]; p_lo[b] ^= p_lo[b2]; }
            }
        int np_idx[120], cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has[c] ? -1 : cnt++;
        uint64_t R_cur[3][40]; memset(R_cur, 0, sizeof(R_cur));
        for (int i = 0; i < d1; i++) for (int c = 0; c < 3; c++) {
            int col = i * 3 + c;
            if (np_idx[col] >= 0) R_cur[c][i] |= (1ULL << np_idx[col]);
            else {
                uint64_t lo = p_lo[col], hi = p_hi[col];
                for (int k = 0; k < col; k++) if (np_idx[k] >= 0) {
                    int set = (k < 64) ? ((lo >> k) & 1) : ((hi >> (k - 64)) & 1);
                    if (set) R_cur[c][i] |= (1ULL << np_idx[k]);
                }
            }
        }
        memcpy(R_prev, R_cur, sizeof(R_prev));
    }
    return -1;
}

int main(void) {
    init_gf16();
    /* Count EVERY g3 == 4, full-slice, no F_2 prod/per2 case by (invL_gf16, invR_gf16, prod_gf16, g4, g5, g6) */
    long long buckets[2][2][2][10] = {{{{0}}}}; /* [invL][invR][prod16][g4] */
    long long g4_3_g5_ge2 = 0;
    long long both_sing_survive6 = 0;
    long long both_sing_total = 0;
    long long inv_and_g4_3 = 0;
    long long inv_and_g4_3_g5_ge2 = 0;
    int shown_bs = 0, shown_inv3 = 0;

    for (int p0 = 8; p0 >= 3; p0--)
      for (int p1 = p0 - 1; p1 >= 2; p1--)
        for (int p2 = p1 - 1; p2 >= 1; p2--)
          for (int p3 = p2 - 1; p3 >= 0; p3--) {
            int fc[4][5], nf[4] = {0}, ps[4] = {p0, p1, p2, p3};
            for (int r = 0; r < 4; r++)
                for (int b = 0; b < ps[r]; b++)
                    if (b != p0 && b != p1 && b != p2 && b != p3) fc[r][nf[r]++] = b;
            int m0max = 1<<nf[0], m1max = 1<<nf[1], m2max = 1<<nf[2], m3max = 1<<nf[3];
            uint16_t r0[32], r1[32], r2[32], r3[32];
            for (int m=0;m<m0max;m++){uint16_t v=1u<<p0;for(int k=0;k<nf[0];k++)if((m>>k)&1)v|=1u<<fc[0][k];r0[m]=v;}
            for (int m=0;m<m1max;m++){uint16_t v=1u<<p1;for(int k=0;k<nf[1];k++)if((m>>k)&1)v|=1u<<fc[1][k];r1[m]=v;}
            for (int m=0;m<m2max;m++){uint16_t v=1u<<p2;for(int k=0;k<nf[2];k++)if((m>>k)&1)v|=1u<<fc[2][k];r2[m]=v;}
            for (int m=0;m<m3max;m++){uint16_t v=1u<<p3;for(int k=0;k<nf[3];k++)if((m>>k)&1)v|=1u<<fc[3][k];r3[m]=v;}
            for (int i0=0;i0<m0max;i0++){uint16_t K[4]; K[0]=r0[i0];
              for (int i1=0;i1<m1max;i1++){K[1]=r1[i1];
                for (int i2=0;i2<m2max;i2++){K[2]=r2[i2];
                  for (int i3=0;i3<m3max;i3++){K[3]=r3[i3];
                    uint32_t G3[12];
                    int g3 = compute_G3_f2(K, G3);
                    if (g3 != 4) continue;
                    /* check dimKL, dimKR */
                    uint16_t sL[12], sR[12]; int nL=0, nR=0;
                    for (int j=0;j<4;j++) for (int c=0;c<3;c++) {
                        uint16_t vL=0; for(int ab=0;ab<9;ab++) if((G3[j]>>(ab*3+c))&1) vL|=1u<<ab;
                        sL[nL++]=vL; sR[nR++]=(G3[j]>>(c*9))&0x1FF;
                    }
                    int dKL = rank_9bit(12, sL), dKR = rank_9bit(12, sR);
                    if (dKL <= 3 && dKR <= 3) continue;
                    int hp, hp2; check_rank1_f2(K, &hp, &hp2);
                    if (hp || hp2) continue;
                    int invL, invR; check_gf16_inv4(K, G3, &invL, &invR);
                    int p16 = has_prod_gf16(K);
                    int dims[10] = {0}; int dth = hilbert_f2(K, dims);
                    int g4 = dims[4];
                    buckets[invL][invR][p16][g4 < 9 ? g4 : 9]++;
                    if (g4 == 3 && dims[5] >= 2) g4_3_g5_ge2++;
                    if ((invL || invR) && g4 == 3) {
                        inv_and_g4_3++;
                        if (dims[5] >= 2) inv_and_g4_3_g5_ge2++;
                        if (shown_inv3 < 3) {
                            printf("  INV_DROP K=[%d,%d,%d,%d] invL=%d invR=%d p16=%d dims=[%d,%d,%d,%d,%d,%d] dth=%d\n",
                                   K[0],K[1],K[2],K[3],invL,invR,p16,dims[2],dims[3],dims[4],dims[5],dims[6],dims[7],dth);
                            shown_inv3++;
                        }
                    }
                    if (!invL && !invR && !p16) {
                        both_sing_total++;
                        if (dims[6] > 0) both_sing_survive6++;
                        if (shown_bs < 5) {
                            printf("  BOTH_SING K=[%d,%d,%d,%d] dKL=%d dKR=%d dims=[%d,%d,%d,%d,%d,%d] dth=%d\n",
                                   K[0],K[1],K[2],K[3],dKL,dKR,dims[2],dims[3],dims[4],dims[5],dims[6],dims[7],dth);
                            shown_bs++;
                        }
                    }
                  }}}}
          }
    printf("\n=== SUMMARY OF ALL g3=4, full-slice, no F_2 prod/per2 ===\n");
    for (int iL=0;iL<2;iL++) for (int iR=0;iR<2;iR++) for (int p16=0;p16<2;p16++) {
        long long s = 0; for(int g4=0;g4<10;g4++) s += buckets[iL][iR][p16][g4];
        if (!s) continue;
        printf("  invL=%d invR=%d prodGF16=%d (total %lld):", iL, iR, p16, s);
        for (int g4=0;g4<10;g4++) if (buckets[iL][iR][p16][g4]) printf(" g4=%d:%lld", g4, buckets[iL][iR][p16][g4]);
        printf("\n");
    }
    printf("g4=3 && g5>=2 (any): %lld\n", g4_3_g5_ge2);
    printf("(invL||invR) && g4=3: %lld, of which g5>=2: %lld\n", inv_and_g4_3, inv_and_g4_3_g5_ge2);
    printf("BOTH_SING (invL=0, invR=0, prodGF16=0): total=%lld, survive L=6: %lld\n", both_sing_total, both_sing_survive6);
    return 0;
}
"""

with open("/tmp/rank5-closer/branch4_deep.c", "w") as f:
    f.write(C_DEEP)
subprocess.run(["gcc", "-O3", "-march=native", "/tmp/rank5-closer/branch4_deep.c", "-o", "/tmp/rank5-closer/branch4_deep"], check=True)
t0 = time.time()
res = subprocess.run(["/tmp/rank5-closer/branch4_deep"], capture_output=True, text=True, check=True)
print(res.stdout)
print(f"Elapsed: {time.time()-t0:.2f}s")
