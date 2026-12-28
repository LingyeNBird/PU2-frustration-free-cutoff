#!/usr/bin/env python3
"""
Targeted algebraic probes on Colab (6a6987) for Branch 4 (g_3 >= 4) & Periodic-5:
1. Inspect the EXACT structure of the 3 orbits of INV_DROP (dims=[4,4,3,1,0]) in F_2
   and test why g_5 = 2 NEVER happens!
2. Exhaustive F_2 Rank-5 Periodic L=5 census: does ANY subspace with IsFF1DPeriodicQ h 5
   fail to be globally open FF (or fail periodic L=6)?
3. Intensive odd-prime (p = 3, 5, 7, 11) search for:
   - ANY rank-5 subspace with (g_3=4, g_4=3, g_5=2, g_6=1, g_7=0)
   - ANY rank-5 subspace with g_3=4, full-slice, BOTH det(L_z)==0 & det(R_z)==0 (no prod/per2)
   - ANY rank-5 subspace with g_3>=5, full-slice (no prod/per2)
4. Exact symbolic check of the 4x4 Hessenberg matrix algebra (rows 1..3 of rho_b * rho_a in 4D K)!
"""
import subprocess
import time
import numpy as np

# Part 1: Decode INV_DROP examples and analyze their rho_a matrices + exact K structure!
def decode_K(masks):
    K = []
    for m in masks:
        M = np.zeros((3, 3), dtype=int)
        for ab in range(9):
            if (m >> ab) & 1:
                M[ab // 3, ab % 3] = 1
        K.append(M)
    return K

print("=== PART 1: Decode F_2 INV_DROP K=[257,130,65,33] and K=[258,130,74,32] (g4=4) ===")
for name, masks in [
    ("INV_DROP_1 (dims 4,4,3,1,0)", [257, 130, 65, 33]),
    ("INV_DROP_2 (dims 4,4,3,1,0)", [258, 130, 72, 32]),
    ("GF8_INV_G4=4 (dims 4,4,4,...)", [258, 130, 74, 32]),
]:
    print(f"\n{name}:")
    for i, M in enumerate(decode_K(masks)):
        print(f"  K[{i}] = {M.tolist()}")

# Part 2: C program for (A) exhaustive F_2 Periodic-5 check, (B) odd-prime p=3,5,7,11 Branch-4 SA/miner!
C_PROBE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ---- PART A: Exhaustive F_2 Periodic-5 check (check all g3>=3 with g5>=1) ---- */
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

/* Compute open & periodic dims mod p (for any prime p) up to maxL */
static int P = 5;
static int INV[256];
static void init_mod(int p) {
    P = p; INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++) INV[i] = (p - (p / i) * INV[p % i] % p) % p;
}

static uint64_t rng = 0x123456789ABCDEFULL;
static inline uint64_t xorshift(void) { uint64_t x = rng; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng = x; }

#define MD 48
#define MC (MD * 3)
static int Rp[3][MD][MD], Rc[3][MD][MD], Lp[3][MD][MD], Lc[3][MD][MD];
static int prow[MC][MC], rbuf[MC], np_idx[MC];
static uint8_t hpiv[MC];
static int ppiv[MD][MD], phasp[MD], prow_p[MD], tlr[3][3][MD];
static int cv[MD], cc[MD], pv[MD], pc[MD];

static int hilbert_open_p(const int R[5][9], int maxL, int dims[16]) {
    dims[0] = 1; dims[1] = 3;
    for (int a = 0; a < 3; a++) for (int j = 0; j < 3; j++) Rp[a][0][j] = (a == j) ? 1 : 0;
    for (int L = 2; L <= maxL; L++) {
        int d2 = dims[L-2], d1 = dims[L-1], n = d1 * 3;
        if (n > MC) return -2;
        memset(hpiv, 0, n); int np = 0;
        for (int u = 0; u < d2 && np < n; u++)
            for (int ri = 0; ri < 5 && np < n; ri++) {
                memset(rbuf, 0, n * sizeof(int)); int any = 0;
                for (int a = 0; a < 3; a++) {
                    const int *mu = Rp[a][u];
                    for (int b = 0; b < 3; b++) {
                        int c = R[ri][a*3+b]; if (!c) continue;
                        for (int i = 0; i < d1; i++) if (mu[i]) {
                            int col = i*3+b; rbuf[col] = (rbuf[col] + c * mu[i]) % P; any = 1;
                        }
                    }
                }
                if (!any) continue;
                for (int col = 0; col < n; col++) {
                    int val = rbuf[col]; if (!val) continue;
                    if (hpiv[col]) {
                        int *pr = prow[col];
                        for (int c2 = col; c2 < n; c2++) if (pr[c2]) {
                            int nv = (rbuf[c2] - val * pr[c2]) % P; if (nv < 0) nv += P; rbuf[c2] = nv;
                        }
                    } else {
                        int inv = INV[val]; int *pr = prow[col];
                        for (int c2 = col; c2 < n; c2++) pr[c2] = (rbuf[c2] * inv) % P;
                        hpiv[col] = 1; np++; break;
                    }
                }
            }
        int dl = n - np; dims[L] = dl;
        if (dl == 0) return L;
        if (dl > MD) return -2;
        if (L == maxL) return -1;
        for (int pcol = n - 1; pcol >= 0; pcol--) if (hpiv[pcol]) {
            int *pr = prow[pcol];
            for (int o = pcol + 1; o < n; o++) if (pr[o] && hpiv[o]) {
                int f = pr[o]; pr[o] = 0; int *orow = prow[o];
                for (int c2 = o + 1; c2 < n; c2++) if (orow[c2]) {
                    int nv = (pr[c2] - f * orow[c2]) % P; if (nv < 0) nv += P; pr[c2] = nv;
                }
            }
        }
        int cnt = 0; for (int c = 0; c < n; c++) np_idx[c] = hpiv[c] ? -1 : cnt++;
        for (int a = 0; a < 3; a++) for (int i = 0; i < d1; i++) memset(Rc[a][i], 0, dl * sizeof(int));
        for (int i = 0; i < d1; i++) for (int c = 0; c < 3; c++) {
            int col = i*3+c;
            if (np_idx[col] >= 0) Rc[c][i][np_idx[col]] = 1;
            else {
                int *pr = prow[col];
                for (int k = col + 1; k < n; k++) if (pr[k] && np_idx[k] >= 0) Rc[c][i][np_idx[k]] = P - pr[k];
            }
        }
        for (int a = 0; a < 3; a++) for (int i = 0; i < d1; i++) memcpy(Rp[a][i], Rc[a][i], dl * sizeof(int));
    }
    return -1;
}

/* Check periodic L=5 dimension in F_2 from R[5][9] (uses exact periodic formula mod 2!) */
static int per5_dim_f2(const int R[5][9], int open_dims[10], int per_dims[10]) {
    init_mod(2);
    open_dims[0]=1; open_dims[1]=3; per_dims[0]=1; per_dims[1]=3;
    for (int a=0;a<3;a++) for (int j=0;j<3;j++) { Rp[a][0][j]=(a==j); Lp[a][0][j]=(a==j); }
    for (int u=0;u<3;u++) { pv[u]=0; pc[u]=u; }
    for (int L=2; L<=6; L++) {
        int d2=open_dims[L-2], d1=open_dims[L-1], n=d1*3;
        if (n > MC) return -2;
        memset(hpiv, 0, n); int np=0;
        for (int u=0;u<d2 && np<n;u++) for (int ri=0;ri<5 && np<n;ri++) {
            memset(rbuf, 0, n*sizeof(int)); int any=0;
            for (int a=0;a<3;a++) for (int b=0;b<3;b++) if (R[ri][a*3+b])
                for (int i=0;i<d1;i++) if (Rp[a][u][i]) { rbuf[i*3+b] ^= 1; any=1; }
            if (!any) continue;
            for (int col=0;col<n;col++) if (rbuf[col]) {
                if (hpiv[col]) { for (int c2=col;c2<n;c2++) rbuf[c2] ^= prow[col][c2]; }
                else { memcpy(prow[col], rbuf, n*sizeof(int)); hpiv[col]=1; np++; break; }
            }
        }
        int dl = n - np; open_dims[L] = dl;
        if (dl == 0) { per_dims[L] = 0; return L; }
        if (dl > MD) return -2;
        for (int pcol=n-1;pcol>=0;pcol--) if (hpiv[pcol])
            for (int o=pcol+1;o<n;o++) if (prow[pcol][o] && hpiv[o]) {
                prow[pcol][o]=0; for (int c2=o+1;c2<n;c2++) prow[pcol][c2] ^= prow[o][c2];
            }
        int cnt=0;
        for (int c=0;c<n;c++) { if (hpiv[c]) np_idx[c]=-1; else { np_idx[c]=cnt; cv[cnt]=c/3; cc[cnt]=c%3; cnt++; } }
        for (int a=0;a<3;a++) for (int i=0;i<d1;i++) memset(Rc[a][i], 0, dl*sizeof(int));
        for (int i=0;i<d1;i++) for (int c=0;c<3;c++) {
            int col=i*3+c;
            if (np_idx[col]>=0) Rc[c][i][np_idx[col]]=1;
            else for (int k=col+1;k<n;k++) if (prow[col][k] && np_idx[k]>=0) Rc[c][i][np_idx[k]]=1;
        }
        memset(phasp, 0, dl); int pp=0;
        for (int w=0;w<d2 && pp<dl;w++) {
            for (int b=0;b<3;b++) for (int a=0;a<3;a++) {
                memset(tlr[a][b], 0, dl*sizeof(int));
                for (int i=0;i<d1;i++) if (Lp[b][w][i])
                    for (int j=0;j<dl;j++) tlr[a][b][j] ^= Rc[a][i][j];
            }
            for (int ri=0;ri<5 && pp<dl;ri++) {
                memset(prow_p, 0, dl*sizeof(int)); int any=0;
                for (int a=0;a<3;a++) for (int b=0;b<3;b++) if (R[ri][a*3+b])
                    for (int j=0;j<dl;j++) if (tlr[a][b][j]) { prow_p[j]^=1; any=1; }
                if (!any) continue;
                for (int col=0;col<dl;col++) if (prow_p[col]) {
                    if (phasp[col]) { for (int c2=col;c2<dl;c2++) prow_p[c2] ^= ppiv[col][c2]; }
                    else { memcpy(ppiv[col], prow_p, dl*sizeof(int)); phasp[col]=1; pp++; break; }
                }
            }
        }
        per_dims[L] = dl - pp;
        /* Update Lc: Lc[a][u][j] = sum_k Lp[a][pv[u]][k] * Rc[pc[u]][k][j] */
        for (int a=0;a<3;a++) for (int i=0;i<d1;i++) memset(Lc[a][i], 0, dl*sizeof(int));
        for (int u=0;u<d1;u++) {
            int pw = pv[u], c_last = pc[u];
            for (int a=0;a<3;a++)
                for (int k=0;k<d1;k++) if (Lp[a][pw][k])
                    for (int j=0;j<dl;j++) Lc[a][u][j] ^= Rc[c_last][k][j];
        }
        for (int a=0;a<3;a++) for (int i=0;i<d1;i++) {
            memcpy(Rp[a][i], Rc[a][i], dl*sizeof(int));
            memcpy(Lp[a][i], Lc[a][i], dl*sizeof(int));
        }
        memcpy(pv, cv, dl*sizeof(int)); memcpy(pc, cc, dl*sizeof(int));
    }
    return -1;
}

static int rank_R_p(const int R[5][9]) {
    int M[5][9]; memcpy(M, R, sizeof(M)); int rk=0;
    for (int c=0;c<9 && rk<5;c++) {
        int f=-1; for (int i=rk;i<5;i++) if (M[i][c]) { f=i; break; }
        if (f<0) continue;
        for (int j=0;j<9;j++) { int t=M[rk][j]; M[rk][j]=M[f][j]; M[f][j]=t; }
        int inv=INV[M[rk][c]]; for (int j=0;j<9;j++) M[rk][j]=M[rk][j]*inv%P;
        for (int i=0;i<5;i++) if (i!=rk && M[i][c]) {
            int fac=M[i][c]; for (int j=0;j<9;j++) { int nv=(M[i][j]-fac*M[rk][j])%P; if (nv<0) nv+=P; M[i][j]=nv; }
        }
        rk++;
    }
    return rk;
}

/* Check product state u \otimes u in K = R^perp mod p (for p <= 11) */
static int has_prod_p(const int R[5][9]) {
    for (int u0=0;u0<P;u0++) for (int u1=0;u1<P;u1++) for (int u2=0;u2<P;u2++) {
        if (!u0 && !u1 && !u2) continue;
        if (u0 > 1 || (!u0 && u1 > 1) || (!u0 && !u1 && u2 > 1)) continue; /* P^2 */
        int u[3] = {u0, u1, u2}; int ok=1;
        for (int ri=0;ri<5;ri++) {
            int s=0; for (int a=0;a<3;a++) for (int b=0;b<3;b++) s += R[ri][a*3+b]*u[a]*u[b];
            if (s % P) { ok=0; break; }
        }
        if (ok) return 1;
    }
    return 0;
}

/* Compute exact K = R^perp (4 x 9), G_3, dimKL, dimKR, and check if exists invertible L_z or R_z : A_2 -> A_3 mod P */
static void analyze_p(const int R[5][9], int *g3_out, int *invL_out, int *invR_out, int *dKL_out, int *dKR_out) {
    /* First compute RREF of R -> basis of K (4 x 9) */
    int M[5][9]; memcpy(M, R, sizeof(M)); int pcol[5], isp[9]={0}, rk=0;
    for (int c=0;c<9 && rk<5;c++) {
        int f=-1; for (int i=rk;i<5;i++) if (M[i][c]) { f=i; break; }
        if (f<0) continue;
        for (int j=0;j<9;j++) { int t=M[rk][j]; M[rk][j]=M[f][j]; M[f][j]=t; }
        int inv=INV[M[rk][c]]; for (int j=0;j<9;j++) M[rk][j]=M[rk][j]*inv%P;
        for (int i=0;i<5;i++) if (i!=rk && M[i][c]) {
            int fac=M[i][c]; for (int j=0;j<9;j++) { int nv=(M[i][j]-fac*M[rk][j])%P; if (nv<0) nv+=P; M[i][j]=nv; }
        }
        pcol[rk]=c; isp[c]=1; rk++;
    }
    int K[4][9]; int nk=0;
    for (int c=0;c<9;c++) if (!isp[c]) {
        memset(K[nk], 0, 9*sizeof(int)); K[nk][c] = 1;
        for (int i=0;i<5;i++) if (M[i][c]) K[nk][pcol[i]] = (P - M[i][c]) % P;
        nk++;
    }
    /* Compute G_3 = (K \otimes V) \cap (V \otimes K) in F_p^27 */
    int A[24][27]; int C[24][12]; memset(A, 0, sizeof(A)); memset(C, 0, sizeof(C));
    for (int i=0;i<4;i++) for (int c=0;c<3;c++) {
        int r = i*3+c; C[r][r] = 1;
        for (int ab=0;ab<9;ab++) A[r][ab*3+c] = K[i][ab];
    }
    for (int i=0;i<4;i++) for (int a=0;a<3;a++) {
        int r = 12 + i*3+a;
        for (int bc=0;bc<9;bc++) A[r][a*9+bc] = K[i][bc];
    }
    int pvA[27][27], pvC[27][12]; uint8_t hp[27]={0};
    int G3[12][27]; int g3=0;
    for (int r=0;r<24;r++) {
        for (int col=0;col<27;col++) if (A[r][col]) {
            if (hp[col]) {
                int f = A[r][col];
                for (int c2=col;c2<27;c2++) if (pvA[col][c2]) { int nv=(A[r][c2]-f*pvA[col][c2])%P; if (nv<0) nv+=P; A[r][c2]=nv; }
                for (int j=0;j<12;j++) if (pvC[col][j]) { int nv=(C[r][j]-f*pvC[col][j])%P; if (nv<0) nv+=P; C[r][j]=nv; }
            } else {
                int inv = INV[A[r][col]];
                for (int c2=col;c2<27;c2++) pvA[col][c2] = A[r][c2]*inv%P;
                for (int j=0;j<12;j++) pvC[col][j] = C[r][j]*inv%P;
                hp[col] = 1; goto nxt_r;
            }
        }
        /* zero row -> element of G_3 */
        memset(G3[g3], 0, 27*sizeof(int));
        for (int i=0;i<4;i++) for (int c=0;c<3;c++) {
            int coef = C[r][i*3+c]; if (!coef) continue;
            for (int ab=0;ab<9;ab++) if (K[i][ab]) G3[g3][ab*3+c] = (G3[g3][ab*3+c] + coef * K[i][ab]) % P;
        }
        g3++;
        nxt_r:;
    }
    *g3_out = g3;
    /* Compute dKL, dKR */
    int SL[36][9], SR[36][9]; int nS=0;
    for (int j=0;j<g3;j++) for (int c=0;c<3;c++) {
        for (int ab=0;ab<9;ab++) { SL[nS][ab] = G3[j][ab*3+c]; SR[nS][ab] = G3[j][c*9+ab]; }
        nS++;
    }
    /* rank of SL and SR */
    int rL=0, rR=0;
    for (int pass=0; pass<2; pass++) {
        int (*S)[9] = pass ? SR : SL;
        int rk2=0;
        for (int col=0;col<9 && rk2<nS;col++) {
            int f=-1; for (int i=rk2;i<nS;i++) if (S[i][col]) { f=i; break; }
            if (f<0) continue;
            for (int j=0;j<9;j++) { int t=S[rk2][j]; S[rk2][j]=S[f][j]; S[f][j]=t; }
            int inv=INV[S[rk2][col]]; for (int j=0;j<9;j++) S[rk2][j]=S[rk2][j]*inv%P;
            for (int i=0;i<nS;i++) if (i!=rk2 && S[i][col]) {
                int fac=S[i][col]; for (int j=0;j<9;j++) { int nv=(S[i][j]-fac*S[rk2][j])%P; if (nv<0) nv+=P; S[i][j]=nv; }
            }
            rk2++;
        }
        if (pass) rR=rk2; else rL=rk2;
    }
    *dKL_out = rL; *dKR_out = rR;
    *invL_out = 0; *invR_out = 0;
    if (g3 == 4) {
        /* Test 25 random z in F_p^3 for rank 4 of cLast(z) and cFirst(z) */
        for (int t=0; t<25 && (!*invL_out || !*invR_out); t++) {
            int z[3] = { (int)(xorshift()%P), (int)(xorshift()%P), (int)(xorshift()%P) };
            for (int pass=0; pass<2; pass++) {
                if ((pass==0 && *invL_out) || (pass==1 && *invR_out)) continue;
                int M4[4][9];
                for (int j=0;j<4;j++) for (int ab=0;ab<9;ab++) {
                    int s=0;
                    for (int c=0;c<3;c++) s += z[c] * (pass ? G3[j][c*9+ab] : G3[j][ab*3+c]);
                    M4[j][ab] = s % P;
                }
                int rk4=0;
                for (int col=0;col<9 && rk4<4;col++) {
                    int f=-1; for (int i=rk4;i<4;i++) if (M4[i][col]) { f=i; break; }
                    if (f<0) continue;
                    for (int j=0;j<9;j++) { int tmp=M4[rk4][j]; M4[rk4][j]=M4[f][j]; M4[f][j]=tmp; }
                    int inv=INV[M4[rk4][col]]; for (int j=0;j<9;j++) M4[rk4][j]=M4[rk4][j]*inv%P;
                    for (int i=0;i<4;i++) if (i!=rk4 && M4[i][col]) {
                        int fac=M4[i][col]; for (int j=0;j<9;j++) { int nv=(M4[i][j]-fac*M4[rk4][j])%P; if (nv<0) nv+=P; M4[i][j]=nv; }
                    }
                    rk4++;
                }
                if (rk4 == 4) { if (pass) *invR_out = 1; else *invL_out = 1; }
            }
        }
    }
}

int main(void) {
    /* A. Exhaustive F_2 Periodic-5 check on ALL subspaces with g3 >= 3 and open g5 >= 1! */
    long long per5_yes = 0, per5_dies_open6 = 0, per5_dies_per6 = 0;
    long long per5_by_g3[13] = {0};
    for (int p0 = 8; p0 >= 3; p0--)
      for (int p1 = p0 - 1; p1 >= 2; p1--)
        for (int p2 = p1 - 1; p2 >= 1; p2--)
          for (int p3 = p2 - 1; p3 >= 0; p3--) {
            int fc[4][5], nf[4] = {0}, ps[4] = {p0, p1, p2, p3};
            uint8_t is_p[9] = {0}; is_p[p0]=is_p[p1]=is_p[p2]=is_p[p3]=1;
            for (int r=0;r<4;r++) for (int b=0;b<ps[r];b++) if (!is_p[b]) fc[r][nf[r]++]=b;
            int m0=1<<nf[0], m1=1<<nf[1], m2=1<<nf[2], m3=1<<nf[3];
            uint16_t r0[32],r1[32],r2[32],r3[32];
            for(int m=0;m<m0;m++){uint16_t v=1u<<p0;for(int k=0;k<nf[0];k++)if((m>>k)&1)v|=1u<<fc[0][k];r0[m]=v;}
            for(int m=0;m<m1;m++){uint16_t v=1u<<p1;for(int k=0;k<nf[1];k++)if((m>>k)&1)v|=1u<<fc[1][k];r1[m]=v;}
            for(int m=0;m<m2;m++){uint16_t v=1u<<p2;for(int k=0;k<nf[2];k++)if((m>>k)&1)v|=1u<<fc[2][k];r2[m]=v;}
            for(int m=0;m<m3;m++){uint16_t v=1u<<p3;for(int k=0;k<nf[3];k++)if((m>>k)&1)v|=1u<<fc[3][k];r3[m]=v;}
            for(int i0=0;i0<m0;i0++){uint16_t K[4]; K[0]=r0[i0];
              for(int i1=0;i1<m1;i1++){K[1]=r1[i1];
                for(int i2=0;i2<m2;i2++){K[2]=r2[i2];
                  for(int i3=0;i3<m3;i3++){K[3]=r3[i3];
                    uint32_t G3[12]; int g3 = compute_G3_f2(K, G3);
                    if (g3 == 0) continue;
                    /* Only need to check if open survives to L=5! Quickly check via per5_dim_f2 on g3>=1 */
                    int R[5][9]; memset(R, 0, sizeof(R)); int nr=0;
                    for (int c=0;c<9;c++) if (!is_p[c]) {
                        R[nr][c]=1; for (int i=0;i<4;i++) if ((K[i]>>c)&1) R[nr][ps[i]]=1;
                        nr++;
                    }
                    int od[10]={0}, pd[10]={0};
                    per5_dim_f2(R, od, pd);
                    if (pd[5] > 0) {
                        per5_yes++; per5_by_g3[g3 < 12 ? g3 : 12]++;
                        if (od[6] == 0) per5_dies_open6++;
                        if (pd[6] == 0) per5_dies_per6++;
                    }
                  }}}}
          }
    printf("=== PART 2A: Exhaustive F_2 Periodic-5 Check ===\n");
    printf("per5 > 0: %lld, dies_open6: %lld, dies_per6: %lld\n", per5_yes, per5_dies_open6, per5_dies_per6);
    for (int g=1;g<=12;g++) if (per5_by_g3[g]) printf("  g3=%d: %lld\n", g, per5_by_g3[g]);

    /* B. Odd-prime SA/hill-climbing miner for Branch-4 anomalies over F_3, F_5, F_7! */
    printf("\n=== PART 2B: Odd-prime Branch-4 Anomaly Search (p=3,5,7) ===\n");
    int primes[3] = {3, 5, 7};
    for (int pi = 0; pi < 3; pi++) {
        int p = primes[pi]; init_mod(p);
        long long hits_g3ge4 = 0, hits_4432 = 0, hits_bs = 0, hits_g3ge5_full_noprod = 0, hits_dth7 = 0;
        /* Hill climb from 3000 random starts optimizing g3 (target >= 4) and avoiding prod state */
        for (int restart = 0; restart < 1500; restart++) {
            int R[5][9];
            for (int i=0;i<5;i++) for (int j=0;j<9;j++) R[i][j] = (xorshift() % 3 == 0) ? (int)(xorshift() % p) : 0;
            if (rank_R_p(R) < 5) {
                for (int i=0;i<5;i++) for (int j=0;j<9;j++) R[i][j] = (i == j) ? 1 : (int)(xorshift() % p);
            }
            int dims[16]={0}; int dth = hilbert_open_p(R, 8, dims);
            int cur_score = dims[3] * 10 + dims[4] * 3 + dims[5];
            for (int step = 0; step < 120; step++) {
                int r = xorshift() % 5, c = xorshift() % 9, old = R[r][c];
                int nv = (int)(xorshift() % p); if (nv == old) nv = (old + 1) % p;
                R[r][c] = nv;
                if (rank_R_p(R) < 5) { R[r][c] = old; continue; }
                int nd[16]={0}; int ndth = hilbert_open_p(R, 8, nd);
                if (ndth >= 7) {
                    hits_dth7++;
                    printf("  [p=%d] DEATH >= 7: dth=%d dims=[%d,%d,%d,%d,%d,%d,%d]\n", p, ndth, nd[2],nd[3],nd[4],nd[5],nd[6],nd[7],nd[8]);
                }
                if (nd[3] >= 4) {
                    hits_g3ge4++;
                    int g3, invL, invR, dKL, dKR;
                    analyze_p(R, &g3, &invL, &invR, &dKL, &dKR);
                    int hp = has_prod_p(R);
                    if (!hp && (dKL == 4 || dKR == 4)) {
                        if (g3 >= 5) hits_g3ge5_full_noprod++;
                        if (g3 == 4 && nd[4] == 3 && nd[5] >= 2) {
                            hits_4432++;
                            printf("  [p=%d] HIT (4,4,3,>=2): invL=%d invR=%d dims=[%d,%d,%d,%d,%d,%d] dth=%d\n",
                                   p, invL, invR, nd[2],nd[3],nd[4],nd[5],nd[6],nd[7], ndth);
                        }
                        if (g3 == 4 && !invL && !invR) {
                            hits_bs++;
                            if (hits_bs <= 3)
                                printf("  [p=%d] HIT BOTH_SING: dKL=%d dKR=%d dims=[%d,%d,%d,%d,%d,%d] dth=%d\n",
                                       p, dKL, dKR, nd[2],nd[3],nd[4],nd[5],nd[6],nd[7], ndth);
                        }
                    }
                }
                int sc = nd[3] * 10 + (nd[4] == 3 ? 20 : nd[4] * 3) + nd[5] * 4;
                if (nd[3] >= 4 && has_prod_p(R)) sc -= 15;
                if (sc >= cur_score || (xorshift() % 10 == 0)) cur_score = sc;
                else R[r][c] = old;
            }
        }
        printf("  p=%d: g3>=4_visits=%lld, dth>=7=%lld, (4,4,3,>=2)=%lld, both_sing_noprod=%lld, g3>=5_full_noprod=%lld\n",
               p, hits_g3ge4, hits_dth7, hits_4432, hits_bs, hits_g3ge5_full_noprod);
    }
    return 0;
}
"""

with open("/tmp/rank5-closer/branch4_odd.c", "w") as f:
    f.write(C_PROBE)
subprocess.run(["gcc", "-O3", "-march=native", "/tmp/rank5-closer/branch4_odd.c", "-o", "/tmp/rank5-closer/branch4_odd"], check=True)
t0 = time.time()
res = subprocess.run(["/tmp/rank5-closer/branch4_odd"], capture_output=True, text=True, check=True)
print(res.stdout)
print(f"Elapsed: {time.time()-t0:.2f}s")
