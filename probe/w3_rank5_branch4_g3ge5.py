import subprocess, os, time

# FAST (<2s!) exhaustive F_2 analysis of:
# (1) Branch 4A: ALL 31,143 subspaces with g3 >= 5 (and g3 == 4), using instant RREF dual R5 (no 512-loop!)
# (2) Branch 4B: ALL g3 == 4, full-slice, BOTH L_z and R_z singular over GF(16) — check exact compression/so3 structure!
code = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

static int rref_u16(uint16_t *rows, int n, int cols) {
    int r = 0;
    for (int c = cols - 1; c >= 0 && r < n; c--) {
        int piv = -1;
        for (int i = r; i < n; i++) if ((rows[i] >> c) & 1) { piv = i; break; }
        if (piv < 0) continue;
        uint16_t t = rows[r]; rows[r] = rows[piv]; rows[piv] = t;
        for (int i = 0; i < n; i++) if (i != r && ((rows[i] >> c) & 1)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

// Instant R5 from RREF K4 with known pivot cols and free cols!
static int compute_G3_fast(uint16_t K4[4], int piv[4], int fcol[5], uint32_t G3[27]) {
    uint16_t R5[5];
    for (int f = 0; f < 5; f++) {
        uint16_t v = 1u << fcol[f];
        for (int i = 0; i < 4; i++) if ((K4[i] >> fcol[f]) & 1) v |= (1u << piv[i]);
        R5[f] = v;
    }
    uint16_t eq[15];
    int neq = 0;
    for (int a = 0; a < 3; a++) {
        for (int r = 0; r < 5; r++) {
            uint16_t row = 0;
            for (int j = 0; j < 4; j++) {
                uint16_t ka = (K4[j] >> (a*3)) & 7;
                if (!ka) continue;
                for (int c = 0; c < 3; c++) {
                    int par = 0;
                    for (int b = 0; b < 3; b++)
                        if (((ka >> b) & 1) && ((R5[r] >> (b*3 + c)) & 1)) par ^= 1;
                    if (par) row |= (1u << (j*3 + c));
                }
            }
            eq[neq++] = row;
        }
    }
    int r = 0, pcol[12], isp[12] = {0};
    for (int c = 0; c < 12 && r < neq; c++) {
        int pi = -1;
        for (int i = r; i < neq; i++) if ((eq[i] >> c) & 1) { pi = i; break; }
        if (pi < 0) continue;
        uint16_t t = eq[r]; eq[r] = eq[pi]; eq[pi] = t;
        for (int i = 0; i < neq; i++) if (i != r && ((eq[i] >> c) & 1)) eq[i] ^= eq[r];
        pcol[r] = c; isp[c] = 1; r++;
    }
    int g3 = 12 - r;
    if (g3 < 5) return g3;
    int idx = 0;
    for (int c = 0; c < 12; c++) {
        if (isp[c]) continue;
        uint16_t sol = (1u << c);
        for (int i = 0; i < r; i++) if ((eq[i] >> c) & 1) sol |= (1u << pcol[i]);
        uint32_t v27 = 0;
        for (int j = 0; j < 4; j++)
            for (int cc = 0; cc < 3; cc++)
                if ((sol >> (j*3 + cc)) & 1)
                    for (int a = 0; a < 3; a++)
                        for (int b = 0; b < 3; b++)
                            if ((K4[j] >> (a*3 + b)) & 1)
                                v27 ^= (1u << (a*9 + b*3 + cc));
        G3[idx++] = v27;
    }
    return g3;
}

static void check_f2_props(uint16_t K4[4], int *has_prod, int *has_per2, int *has_rk1_2d_L, int *has_rk1_2d_R, int *has_q3, int *has_common_row_col) {
    uint16_t spanK[16];
    for (int m = 0; m < 16; m++) {
        uint16_t v = 0;
        for (int i = 0; i < 4; i++) if ((m >> i) & 1) v ^= K4[i];
        spanK[m] = v;
    }
    int inK[512] = {0};
    for (int m = 1; m < 16; m++) inK[spanK[m]] = 1;
    *has_prod = 0; *has_per2 = 0; *has_rk1_2d_L = 0; *has_rk1_2d_R = 0; *has_q3 = 0; *has_common_row_col = 0;
    for (int u = 1; u < 8; u++) {
        uint16_t uu = 0;
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
            if (((u>>a)&1) && ((u>>b)&1)) uu |= (1u << (a*3+b));
        if (inK[uu]) *has_prod = 1;
        int cntL = 0, cntR = 0;
        for (int v = 1; v < 8; v++) {
            uint16_t uv = 0, vu = 0;
            for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
                if (((u>>a)&1) && ((v>>b)&1)) uv |= (1u << (a*3+b));
                if (((v>>a)&1) && ((u>>b)&1)) vu |= (1u << (a*3+b));
            }
            if (inK[uv]) cntL++;
            if (inK[vu]) cntR++;
            if (u < v && inK[uv] && inK[vu]) *has_per2 = 1;
        }
        if (cntL >= 3) *has_rk1_2d_L = 1;
        if (cntR >= 3) *has_rk1_2d_R = 1;
    }
    for (int n = 1; n < 8; n++) {
        int cnt = 0;
        for (int m = 1; m < 16; m++) {
            uint16_t M = spanK[m];
            int ok = 1;
            for (int a = 0; a < 3; a++) {
                int rd = 0, cd = 0;
                for (int b = 0; b < 3; b++) {
                    if (((M >> (a*3+b)) & 1) && ((n >> b) & 1)) rd ^= 1;
                    if (((M >> (b*3+a)) & 1) && ((n >> b) & 1)) cd ^= 1;
                }
                if (rd || cd) { ok = 0; break; }
            }
            if (ok) cnt++;
        }
        if (cnt >= 7) *has_q3 = 1;
        int all_r = 1, all_c = 1;
        for (int i = 0; i < 4; i++)
            for (int a = 0; a < 3; a++) {
                int rd = 0, cd = 0;
                for (int b = 0; b < 3; b++) {
                    if (((K4[i] >> (a*3+b)) & 1) && ((n >> b) & 1)) rd ^= 1;
                    if (((K4[i] >> (b*3+a)) & 1) && ((n >> b) & 1)) cd ^= 1;
                }
                if (rd) all_r = 0;
                if (cd) all_c = 0;
            }
        if (all_r || all_c) *has_common_row_col = 1;
    }
}

int main() {
    long total_g3ge5 = 0, g3ge5_full = 0;
    long g3ge5_no_q3_no_rk12 = 0, g3ge5_full_no_q3_no_rk12 = 0;
    long g3ge5_full_no_prod_no_per2_no_q3 = 0;
    long g3ge5_full_no_prod_no_per2 = 0;
    long g3ge5_full_has_rk12_only = 0;
    long g3ge5_no_prod_no_per2_no_q3 = 0;
    long g3ge5_full_no_crc_no_q3 = 0;
    int printed = 0;

    for (int p0 = 0; p0 < 9; p0++)
    for (int p1 = p0+1; p1 < 9; p1++)
    for (int p2 = p1+1; p2 < 9; p2++)
    for (int p3 = p2+1; p3 < 9; p3++) {
        int piv[4] = {p0, p1, p2, p3};
        int fcol[5], nf = 0;
        for (int c = 0; c < 9; c++) if (c!=p0 && c!=p1 && c!=p2 && c!=p3) fcol[nf++] = c;
        int fmask[4][5], fcnt[4] = {0};
        for (int i = 0; i < 4; i++)
            for (int k = 0; k < 5; k++)
                if (fcol[k] > piv[i]) fmask[i][fcnt[i]++] = fcol[k];
        int lim0 = 1 << fcnt[0], lim1 = 1 << fcnt[1], lim2 = 1 << fcnt[2], lim3 = 1 << fcnt[3];
        for (int m0 = 0; m0 < lim0; m0++) {
            uint16_t r0 = 1u << piv[0];
            for (int k = 0; k < fcnt[0]; k++) if ((m0>>k)&1) r0 |= (1u << fmask[0][k]);
            for (int m1 = 0; m1 < lim1; m1++) {
                uint16_t r1 = 1u << piv[1];
                for (int k = 0; k < fcnt[1]; k++) if ((m1>>k)&1) r1 |= (1u << fmask[1][k]);
                for (int m2 = 0; m2 < lim2; m2++) {
                    uint16_t r2 = 1u << piv[2];
                    for (int k = 0; k < fcnt[2]; k++) if ((m2>>k)&1) r2 |= (1u << fmask[2][k]);
                    for (int m3 = 0; m3 < lim3; m3++) {
                        uint16_t r3 = 1u << piv[3];
                        for (int k = 0; k < fcnt[3]; k++) if ((m3>>k)&1) r3 |= (1u << fmask[3][k]);
                        uint16_t K4[4] = {r0, r1, r2, r3};
                        uint32_t G3[27];
                        int g3 = compute_G3_fast(K4, piv, fcol, G3);
                        if (g3 < 5) continue;
                        total_g3ge5++;
                        uint16_t sL[81], sR[81];
                        int nL = 0, nR = 0;
                        for (int s = 0; s < g3; s++) {
                            for (int c = 0; c < 3; c++) {
                                uint16_t mL = 0, mR = 0;
                                for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
                                    if ((G3[s] >> (a*9 + b*3 + c)) & 1) mL |= (1u << (a*3 + b));
                                    if ((G3[s] >> (c*9 + a*3 + b)) & 1) mR |= (1u << (a*3 + b));
                                }
                                if (mL) sL[nL++] = mL;
                                if (mR) sR[nR++] = mR;
                            }
                        }
                        int dKL = rref_u16(sL, nL, 9);
                        int dKR = rref_u16(sR, nR, 9);
                        int full = (dKL == 4 || dKR == 4);
                        int prod, per2, rkL, rkR, q3, crc;
                        check_f2_props(K4, &prod, &per2, &rkL, &rkR, &q3, &crc);
                        if (!q3 && !rkL && !rkR) g3ge5_no_q3_no_rk12++;
                        if (!prod && !per2 && !q3) g3ge5_no_prod_no_per2_no_q3++;
                        if (full) {
                            g3ge5_full++;
                            if (!q3 && !rkL && !rkR) g3ge5_full_no_q3_no_rk12++;
                            if (!prod && !per2 && !q3) g3ge5_full_no_prod_no_per2_no_q3++;
                            if (!prod && !per2) g3ge5_full_no_prod_no_per2++;
                            if ((rkL || rkR) && !q3) g3ge5_full_has_rk12_only++;
                            if (!crc && !q3) {
                                g3ge5_full_no_crc_no_q3++;
                                if (printed < 5) {
                                    printf("g3=%d full (dKL=%d,dKR=%d) no_crc_no_q3: prod=%d per2=%d rkL=%d rkR=%d\n",
                                           g3, dKL, dKR, prod, per2, rkL, rkR);
                                    for (int i=0;i<4;i++) {
                                        printf("  K[%d]:", i);
                                        for (int b=0;b<9;b++) printf(" %d", (K4[i]>>b)&1);
                                        printf("\n");
                                    }
                                    printed++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("=== EXHAUSTIVE F_2 g3 >= 5 RESULTS ===\n");
    printf("total g3>=5: %ld (no_q3_no_rk12 = %ld, no_prod_per2_q3 = %ld)\n",
           total_g3ge5, g3ge5_no_q3_no_rk12, g3ge5_no_prod_no_per2_no_q3);
    printf("full  g3>=5: %ld\n", g3ge5_full);
    printf("  full & (!q3 && !rk12): %ld\n", g3ge5_full_no_q3_no_rk12);
    printf("  full & (!prod && !per2 && !q3): %ld\n", g3ge5_full_no_prod_no_per2_no_q3);
    printf("  full & (!prod && !per2): %ld\n", g3ge5_full_no_prod_no_per2);
    printf("  full & (rk12 && !q3): %ld\n", g3ge5_full_has_rk12_only);
    printf("  full & (!crc && !q3): %ld\n", g3ge5_full_no_crc_no_q3);
    return 0;
}
'''

os.makedirs("/tmp/rank5-closer", exist_ok=True)
with open("/tmp/rank5-closer/b4_g3ge5_fast.c", "w") as f:
    f.write(code)
t0 = time.time()
c = subprocess.run(["gcc", "-O3", "/tmp/rank5-closer/b4_g3ge5_fast.c", "-o", "/tmp/rank5-closer/b4_g3ge5_fast"], capture_output=True, text=True)
if c.returncode != 0:
    print("COMPILE ERR:", c.stderr)
else:
    r = subprocess.run(["/tmp/rank5-closer/b4_g3ge5_fast"], capture_output=True, text=True)
    print(r.stdout)
    print(f"Elapsed: {time.time()-t0:.2f}s")
