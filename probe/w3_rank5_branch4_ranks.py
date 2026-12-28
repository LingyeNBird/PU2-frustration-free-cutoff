import subprocess, os, time

code = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Exhaustive F_2 analysis of:
// (A) g3 >= 5: max rank of cFirst(z) and cLast(z) over GF(16) (exact!), rank-1 count, etc.
// (B) g3 == 4, full-slice, BOTH cFirst(z) and cLast(z) singular over GF(16): max rank of cFirst(z) and cLast(z)!
//     Also check whether K ALWAYS has rk1_2d or qubit3 or common left/right kernel of K!

// GF(16) arithmetic: x^4 + x + 1 = 0 (poly 0x13)
static uint8_t gf_mul[16][16];
static uint8_t gf_inv[16];
static void init_gf16() {
    for (int a = 0; a < 16; a++)
        for (int b = 0; b < 16; b++) {
            int p = 0, aa = a, bb = b;
            for (int i = 0; i < 4; i++) {
                if (bb & 1) p ^= aa;
                aa <<= 1;
                if (aa & 16) aa ^= 0x13;
                bb >>= 1;
            }
            gf_mul[a][b] = p;
            if (p == 1) gf_inv[a] = b;
        }
}

static int rank_gf16(uint8_t *A, int rows, int cols) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (A[i*cols + c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < cols; j++) { uint8_t t = A[r*cols+j]; A[r*cols+j] = A[piv*cols+j]; A[piv*cols+j] = t; }
        uint8_t iv = gf_inv[A[r*cols+c]];
        for (int j = c; j < cols; j++) A[r*cols+j] = gf_mul[A[r*cols+j]][iv];
        for (int i = 0; i < rows; i++) {
            if (i == r || !A[i*cols+c]) continue;
            uint8_t f = A[i*cols+c];
            for (int j = c; j < cols; j++) A[i*cols+j] ^= gf_mul[f][A[r*cols+j]];
        }
        r++;
    }
    return r;
}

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

static int compute_G3_fast(uint16_t K4[4], int piv[4], int fcol[5], uint16_t G3_sol[12], uint32_t G3[12]) {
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
    if (g3 < 4) return g3;
    int idx = 0;
    for (int c = 0; c < 12; c++) {
        if (isp[c]) continue;
        uint16_t sol = (1u << c);
        for (int i = 0; i < r; i++) if ((eq[i] >> c) & 1) sol |= (1u << pcol[i]);
        G3_sol[idx] = sol;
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

// Compute max rank over GF(16) of cLast(z): G3 -> K (g3 x 4) and cFirst(z): G3 -> K (g3 x 4)
// Use random/deterministic 40 triples in GF(16)^3 (wait: degree <= 4, over GF(16) 15 points on random lines + grid catches non-vanishing with certainty!)
static void max_ranks_gf16(uint16_t K4[4], int piv[4], uint16_t G3_sol[12], uint32_t G3[12], int g3,
                           int *max_rkL, int *max_rkR) {
    // cLast(e_c): matrix D[c][s][j] = (G3_sol[s] >> (j*3 + c)) & 1 (g3 x 4)
    // cFirst(e_a): matrix C[a][s][j]: since K4 is in RREF with pivot cols piv[0..3],
    // the j-th coord of (b,c)->Phi_s(a,b,c) in basis K4 is SIMPLY Phi_s(a, piv[j]/3, piv[j]%3)!!
    uint8_t D[3][12][4], C[3][12][4];
    for (int c = 0; c < 3; c++)
        for (int s = 0; s < g3; s++)
            for (int j = 0; j < 4; j++) {
                D[c][s][j] = (G3_sol[s] >> (j*3 + c)) & 1;
                int pb = piv[j] / 3, pc = piv[j] % 3;
                C[c][s][j] = (G3[s] >> (c*9 + pb*3 + pc)) & 1;
            }
    // Evaluate on 25 triples covering GF(16)^3: (1, t, t^2) for t=0..15, (0, 1, t) for t=0..7, (0,0,1), plus 10 pairs
    int mrL = 0, mrR = 0;
    uint8_t Z[35][3];
    int nz = 0;
    for (int t = 0; t < 16; t++) { Z[nz][0]=1; Z[nz][1]=t; Z[nz][2]=gf_mul[t][t]; nz++; }
    for (int t = 0; t < 16; t++) { Z[nz][0]=1; Z[nz][1]=gf_mul[t][3]; Z[nz][2]=gf_mul[t][gf_mul[t][t]]; nz++; }
    Z[nz][0]=0; Z[nz][1]=1; Z[nz][2]=0; nz++;
    Z[nz][0]=0; Z[nz][1]=0; Z[nz][2]=1; nz++;
    Z[nz][0]=0; Z[nz][1]=1; Z[nz][2]=2; nz++;

    uint8_t A[12 * 4];
    for (int zi = 0; zi < nz && (mrL < 4 || mrR < 4); zi++) {
        uint8_t z0 = Z[zi][0], z1 = Z[zi][1], z2 = Z[zi][2];
        if (mrL < 4) {
            for (int s = 0; s < g3; s++)
                for (int j = 0; j < 4; j++)
                    A[s*4+j] = (D[0][s][j]?z0:0) ^ (D[1][s][j]?z1:0) ^ (D[2][s][j]?z2:0);
            int rk = rank_gf16(A, g3, 4);
            if (rk > mrL) mrL = rk;
        }
        if (mrR < 4) {
            for (int s = 0; s < g3; s++)
                for (int j = 0; j < 4; j++)
                    A[s*4+j] = (C[0][s][j]?z0:0) ^ (C[1][s][j]?z1:0) ^ (C[2][s][j]?z2:0);
            int rk = rank_gf16(A, g3, 4);
            if (rk > mrR) mrR = rk;
        }
    }
    *max_rkL = mrL; *max_rkR = mrR;
}

int main() {
    init_gf16();
    long g3ge5_rk[5][5] = {{0}};
    long g3ge5_full_rk[5][5] = {{0}};
    long g3eq4_full_both_sing = 0;
    long g3eq4_bs_rk[5][5] = {{0}};
    long g3eq4_bs_no_rk12_no_q3 = 0;
    long g3eq4_bs_rk33_no_comp = 0;
    int printed_bs = 0;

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
                        uint16_t G3_sol[12]; uint32_t G3[12];
                        int g3 = compute_G3_fast(K4, piv, fcol, G3_sol, G3);
                        if (g3 < 4) continue;
                        uint16_t sL[81], sR[81];
                        int nL = 0, nR = 0;
                        for (int s = 0; s < g3; s++)
                            for (int c = 0; c < 3; c++) {
                                uint16_t mL = 0, mR = 0;
                                for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) {
                                    if ((G3[s] >> (a*9 + b*3 + c)) & 1) mL |= (1u << (a*3 + b));
                                    if ((G3[s] >> (c*9 + a*3 + b)) & 1) mR |= (1u << (a*3 + b));
                                }
                                if (mL) sL[nL++] = mL;
                                if (mR) sR[nR++] = mR;
                            }
                        int dKL = rref_u16(sL, nL, 9);
                        int dKR = rref_u16(sR, nR, 9);
                        int full = (dKL == 4 || dKR == 4);
                        int mrL, mrR;
                        max_ranks_gf16(K4, piv, G3_sol, G3, g3, &mrL, &mrR);
                        if (g3 >= 5) {
                            g3ge5_rk[mrL][mrR]++;
                            if (full) g3ge5_full_rk[mrL][mrR]++;
                        } else if (full && mrL < 4 && mrR < 4) {
                            g3eq4_full_both_sing++;
                            g3eq4_bs_rk[mrL][mrR]++;
                            // Check if K has rk1_2d or q3
                            uint16_t spanK[16]; int inK[512] = {0};
                            for (int m = 0; m < 16; m++) {
                                uint16_t v = 0;
                                for (int i = 0; i < 4; i++) if ((m >> i) & 1) v ^= K4[i];
                                spanK[m] = v;
                                if (m) inK[v] = 1;
                            }
                            int rk12 = 0, q3 = 0;
                            for (int u = 1; u < 8; u++) {
                                int cL = 0, cR = 0;
                                for (int v = 1; v < 8; v++) {
                                    uint16_t uv = 0, vu = 0;
                                    for (int a=0;a<3;a++) for (int b=0;b<3;b++) {
                                        if (((u>>a)&1)&&((v>>b)&1)) uv |= 1u<<(a*3+b);
                                        if (((v>>a)&1)&&((u>>b)&1)) vu |= 1u<<(a*3+b);
                                    }
                                    if (inK[uv]) cL++;
                                    if (inK[vu]) cR++;
                                }
                                if (cL >= 3 || cR >= 3) rk12 = 1;
                            }
                            for (int n = 1; n < 8; n++) {
                                int cnt = 0;
                                for (int m = 1; m < 16; m++) {
                                    uint16_t M = spanK[m]; int ok = 1;
                                    for (int a=0;a<3;a++) {
                                        int rd=0, cd=0;
                                        for (int b=0;b<3;b++) {
                                            if (((M>>(a*3+b))&1)&&((n>>b)&1)) rd^=1;
                                            if (((M>>(b*3+a))&1)&&((n>>b)&1)) cd^=1;
                                        }
                                        if (rd||cd) { ok=0; break; }
                                    }
                                    if (ok) cnt++;
                                }
                                if (cnt >= 7) q3 = 1;
                            }
                            if (!rk12 && !q3) {
                                g3eq4_bs_no_rk12_no_q3++;
                                if (printed_bs < 5) {
                                    printf("g3=4 BOTH_SING NO rk12/q3: dKL=%d dKR=%d mrL=%d mrR=%d\n", dKL, dKR, mrL, mrR);
                                    for (int i=0;i<4;i++) {
                                        printf("  K[%d]:", i);
                                        for (int b=0;b<9;b++) printf(" %d", (K4[i]>>b)&1);
                                        printf("\n");
                                    }
                                    printed_bs++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("=== g3 >= 5 MAX RANKS (mrL, mrR) ===\n");
    for (int i=0;i<=4;i++) for (int j=0;j<=4;j++)
        if (g3ge5_rk[i][j]) printf("  (%d,%d): total=%ld, full=%ld\n", i, j, g3ge5_rk[i][j], g3ge5_full_rk[i][j]);
    printf("=== g3 == 4 FULL BOTH_SING (total=%ld, no_rk12_no_q3=%ld) ===\n", g3eq4_full_both_sing, g3eq4_bs_no_rk12_no_q3);
    for (int i=0;i<=4;i++) for (int j=0;j<=4;j++)
        if (g3eq4_bs_rk[i][j]) printf("  (%d,%d): %ld\n", i, j, g3eq4_bs_rk[i][j]);
    return 0;
}
'''

os.makedirs("/tmp/rank5-closer", exist_ok=True)
with open("/tmp/rank5-closer/b4_ranks.c", "w") as f:
    f.write(code)
t0 = time.time()
c = subprocess.run(["gcc", "-O3", "/tmp/rank5-closer/b4_ranks.c", "-o", "/tmp/rank5-closer/b4_ranks"], capture_output=True, text=True)
if c.returncode != 0:
    print("COMPILE ERR:", c.stderr)
else:
    r = subprocess.run(["/tmp/rank5-closer/b4_ranks"], capture_output=True, text=True)
    print(r.stdout)
    print(f"Elapsed: {time.time()-t0:.2f}s")
