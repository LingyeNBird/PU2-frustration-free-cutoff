import subprocess, os, time

code = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P;
static inline int modp(int x) { int r = x % P; return r < 0 ? r + P : r; }
static int inv_tab[16];
static void init_inv(int p) {
    P = p;
    inv_tab[0] = 0;
    for (int a = 1; a < p; a++)
        for (int b = 1; b < p; b++)
            if ((a * b) % p == 1) inv_tab[a] = b;
}

static int rref_rank(int *A, int rows, int cols) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (A[i*cols + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < cols; j++) { int t = A[r*cols+j]; A[r*cols+j] = A[piv*cols+j]; A[piv*cols+j] = t; }
        int iv = inv_tab[A[r*cols + c]];
        for (int j = c; j < cols; j++) A[r*cols+j] = (A[r*cols+j] * iv) % P;
        for (int i = 0; i < rows; i++) {
            if (i == r || A[i*cols+c] == 0) continue;
            int f = A[i*cols+c];
            for (int j = c; j < cols; j++) {
                int v = A[i*cols+j] - f * A[r*cols+j];
                A[i*cols+j] = modp(v);
            }
        }
        r++;
    }
    return r;
}

static int nullspace(int *A, int rows, int cols, int *N) {
    int *B = (int*)malloc(rows * cols * sizeof(int));
    memcpy(B, A, rows * cols * sizeof(int));
    int piv_col[256], is_piv[256];
    memset(is_piv, 0, cols * sizeof(int));
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (B[i*cols + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < cols; j++) { int t = B[r*cols+j]; B[r*cols+j] = B[piv*cols+j]; B[piv*cols+j] = t; }
        int iv = inv_tab[B[r*cols + c]];
        for (int j = c; j < cols; j++) B[r*cols+j] = (B[r*cols+j] * iv) % P;
        for (int i = 0; i < rows; i++) {
            if (i == r || B[i*cols+c] == 0) continue;
            int f = B[i*cols+c];
            for (int j = c; j < cols; j++) B[i*cols+j] = modp(B[i*cols+j] - f * B[r*cols+j]);
        }
        piv_col[r] = c;
        is_piv[c] = 1;
        r++;
    }
    int nfree = 0;
    for (int c = 0; c < cols; c++) {
        if (is_piv[c]) continue;
        memset(N + nfree * cols, 0, cols * sizeof(int));
        N[nfree * cols + c] = 1;
        for (int i = 0; i < r; i++) {
            if (B[i*cols + c] != 0) N[nfree * cols + piv_col[i]] = (P - B[i*cols + c]) % P;
        }
        nfree++;
    }
    free(B);
    return nfree;
}

static int next_G(int *G, int g, int *R5, int *Gnext) {
    if (g == 0) return 0;
    int rows = 5 * g, cols = 3 * g;
    int *M = (int*)calloc(rows * cols, sizeof(int));
    for (int s = 0; s < g; s++) {
        for (int c = 0; c < 3; c++) {
            int col = s * 3 + c;
            for (int b = 0; b < 3; b++) {
                int v = G[s * 3 + b];
                if (v == 0) continue;
                for (int r = 0; r < 5; r++) {
                    int rv = R5[r * 9 + b * 3 + c];
                    if (rv) M[(r * g + s) * cols + col] = (M[(r * g + s) * cols + col] + v * rv) % P;
                }
            }
        }
    }
    // Wait: G has dimension g and lives in V^{L}, here we only need the LAST 1 site?
    // NO! To compute G_{L+1} from G_L we need the full basis of G_L in V^L? No, just G_L's last-site vectors!
    // Wait: G_{L+1} = (G_L otimes V) cap (V^{L-1} otimes K) = ker(R5 applied to sites (L-1, L)).
    // That depends on the (L-2)-site prefix too! So we must track prefix indices!
    free(M);
    return 0;
}

// Clean exact G_3, G_4, G_5, G_6 via iterative subspaces in dim 9, 27, 81...
// Actually G_{L+1} lives inside G_L otimes V (dim 3*g_L)!
// Represent G_L as a basis B_L of size g_L inside G_{L-1} otimes V (size 3*g_{L-1}).
// Wait: we only need the map pi_L : G_L -> G_{L-1} otimes V, and the last-2-sites projection?
// Actually, to check site (L-1, L) in K on Psi = sum_j c_{j,c} Phi_j otimes e_c:
// We need Phi_j's LAST site, AND its (L-2) prefix!
// Even simpler: keep B_L as g_L vectors in 3^{L-2} x 3? Wait, for L=3 it's 27; for L=4 inside G_3 x 3 (dim <= 3*9 = 27),
// Wait: for a vector v = sum_{j=0}^{g_3-1} sum_c x_{j,c} Phi_j otimes e_c in G_3 otimes V:
// Bond (2,3) killed by R5 means for EVERY prefix (a,b) in 3x3 and EVERY r in 0..4:
//   sum_{j, c} x_{j, c} * (sum_u Phi_j(a,b,u) * R5[r, u, c]) = 0!
// Since Phi_j has prefix in G_2 (wait, (a,b) spans a 4D space K!), we only need to evaluate at the 4 basis coords of G_2, or all 9 (a,b)!
// Better: represent Phi_j in G_L by its coordinates in (G_{L-2} otimes V) otimes V = G_{L-2} otimes V^2!
// YES! Every step:
//   Given map T_L : G_L -> G_{L-1} x V (an array of size g_L x (3 * g_{L-1})):
//   A state in G_L x V has coords x[s, c] (s < g_L, c < 3).
//   Its expansion in G_{L-1} x V x V is: sum_s x[s, c] * T_L[s, (t, b)] on (t, b, c) where t < g_{L-1}!
//   Constraint: for every t < g_{L-1} and every r < 5:
//     sum_{s, b, c} x[s, c] * T_L[s, t*3 + b] * R5[r, b*3 + c] = 0!
//   That's a (5 * g_{L-1}) x (3 * g_L) linear system! EXACT and TINY (<= 40 x 24)!
static int step_G(int *T_prev, int g_prev, int g_prev2, int *R5, int *T_next) {
    if (g_prev == 0) return 0;
    int rows = 5 * g_prev2;
    int cols = 3 * g_prev;
    int *M = (int*)calloc(rows * cols, sizeof(int));
    for (int t = 0; t < g_prev2; t++) {
        for (int r = 0; r < 5; r++) {
            int row = t * 5 + r;
            for (int s = 0; s < g_prev; s++) {
                for (int b = 0; b < 3; b++) {
                    int tv = T_prev[s * (3 * g_prev2) + t * 3 + b];
                    if (tv == 0) continue;
                    for (int c = 0; c < 3; c++) {
                        int rv = R5[r * 9 + b * 3 + c];
                        if (rv == 0) continue;
                        int col = s * 3 + c;
                        M[row * cols + col] = (M[row * cols + col] + tv * rv) % P;
                    }
                }
            }
        }
    }
    int g_next = nullspace(M, rows, cols, T_next);
    free(M);
    return g_next;
}

// Check if K contains a 2D rank-1 subspace (u otimes Y or X otimes v), or a 2D qubit subspace dim(K cap SxS)>=3,
// or rank-1 over F_p (exact), or product state / period-2 over F_p.
static void analyze_K(int *K4, int *dims_out, int *invL_out, int *invR_out,
                      int *dimKL_out, int *dimKR_out, int *has_rk1_2d, int *has_qubit3, int *n_rk1_fp) {
    int R5[5 * 9];
    int nr = nullspace(K4, 4, 9, R5);
    if (nr != 5) { dims_out[0] = -1; return; }
    // G_2 is K4 inside G_1 x V where G_1 = V (dim 3), so T_2 has g_prev=4, g_prev2=3, T_2 = K4!
    int T3[27 * 12], T4[36 * 36], T5[36 * 36], T6[36 * 36];
    int g2 = 4;
    int g3 = step_G(K4, 4, 3, R5, T3);
    int g4 = (g3 > 0 && g3 <= 12) ? step_G(T3, g3, 4, R5, T4) : 0;
    int g5 = (g4 > 0 && g4 <= 12) ? step_G(T4, g4, g3, R5, T5) : 0;
    int g6 = (g5 > 0 && g5 <= 12) ? step_G(T5, g5, g4, R5, T6) : 0;
    dims_out[0] = g2; dims_out[1] = g3; dims_out[2] = g4; dims_out[3] = g5; dims_out[4] = g6;

    // Check cLast(z): G_3 -> G_2 (size 4 x g3, stored in T3: T3[s, j*3 + c] is coeff of K_j otimes e_c!)
    // Wait: T3[s, j*3 + c] IS LITERALLY cLast(e_c)(Phi_s) in G_2-basis j!!
    // And cFirst(e_a): G_3 -> G_2:
    // Phi_s(a, b, c) = sum_j T3[s, j*3 + c] * K4[j, a*3 + b].
    // For fixed a, the matrix M_{b, c} = sum_j T3[s, j*3 + c] * K4[j, a*3 + b] lies in K = rowspace(K4)!
    // Let's compute dimKL (image of cLast), dimKR (image of cFirst), and invertibility of cLast(z), cFirst(z) when g3==4!
    int matL[12 * 4]; // rows = (s, c), cols = j in 0..3
    int nrL = 0;
    for (int s = 0; s < g3; s++)
        for (int c = 0; c < 3; c++) {
            for (int j = 0; j < 4; j++) matL[nrL * 4 + j] = T3[s * 12 + j * 3 + c];
            nrL++;
        }
    *dimKL_out = (g3 > 0) ? rref_rank(matL, nrL, 4) : 0;

    int matR[36 * 9];
    int nrR = 0;
    for (int s = 0; s < g3; s++)
        for (int a = 0; a < 3; a++) {
            for (int b = 0; b < 3; b++)
                for (int c = 0; c < 3; c++) {
                    int val = 0;
                    for (int j = 0; j < 4; j++) val = (val + T3[s * 12 + j * 3 + c] * K4[j * 9 + a * 3 + b]) % P;
                    matR[nrR * 9 + b * 3 + c] = val;
                }
            nrR++;
        }
    *dimKR_out = (g3 > 0) ? rref_rank(matR, nrR, 9) : 0;

    *invL_out = 0; *invR_out = 0;
    if (g3 == 4) {
        // Test all z in F_p^3 (Wait: for P=3,5,7, 3-var degree-4 poly could still vanish on F_p only if P<=3, check F_p first)
        for (int z0 = 0; z0 < P && !(*invL_out); z0++)
        for (int z1 = 0; z1 < P && !(*invL_out); z1++)
        for (int z2 = 0; z2 < P && !(*invL_out); z2++) {
            if (!z0 && !z1 && !z2) continue;
            int Z[3] = {z0, z1, z2};
            int A[16];
            for (int s = 0; s < 4; s++)
                for (int j = 0; j < 4; j++) {
                    int v = 0;
                    for (int c = 0; c < 3; c++) v = (v + Z[c] * T3[s * 12 + j * 3 + c]) % P;
                    A[s * 4 + j] = v;
                }
            if (rref_rank(A, 4, 4) == 4) *invL_out = 1;
        }
        // Similarly for cFirst(z): 4 x 9 matrix of rank 4
        for (int z0 = 0; z0 < P && !(*invR_out); z0++)
        for (int z1 = 0; z1 < P && !(*invR_out); z1++)
        for (int z2 = 0; z2 < P && !(*invR_out); z2++) {
            if (!z0 && !z1 && !z2) continue;
            int Z[3] = {z0, z1, z2};
            int A[36];
            for (int s = 0; s < 4; s++)
                for (int bc = 0; bc < 9; bc++) {
                    int b = bc / 3, c = bc % 3, v = 0;
                    for (int a = 0; a < 3; a++) {
                        int za = Z[a];
                        if (!za) continue;
                        for (int j = 0; j < 4; j++)
                            v = (v + za * T3[s * 12 + j * 3 + c] * K4[j * 9 + a * 3 + b]) % P;
                    }
                    A[s * 9 + bc] = v;
                }
            if (rref_rank(A, 4, 9) == 4) *invR_out = 1;
        }
    }

    // Check 2D rank-1 subspace (u otimes Y in K or X otimes v in K) over F_p:
    *has_rk1_2d = 0;
    *n_rk1_fp = 0;
    // Enumerate projective points u in P^2(F_p)
    int pts[100][3], npts = 0;
    for (int a = 0; a < P; a++)
    for (int b = 0; b < P; b++)
    for (int c = 0; c < P; c++) {
        if (!a && !b && !c) continue;
        int lead = a ? a : (b ? b : c);
        if (lead != 1) continue;
        pts[npts][0] = a; pts[npts][1] = b; pts[npts][2] = c;
        npts++;
    }
    for (int i = 0; i < npts; i++) {
        // Test dim(K cap (u otimes V)): vectors v in V s.t. R5 * (u otimes v) = 0
        int M1[15], M2[15];
        for (int r = 0; r < 5; r++)
            for (int c = 0; c < 3; c++) {
                int s1 = 0, s2 = 0;
                for (int a = 0; a < 3; a++) {
                    s1 = (s1 + pts[i][a] * R5[r * 9 + a * 3 + c]) % P;
                    s2 = (s2 + pts[i][a] * R5[r * 9 + c * 3 + a]) % P;
                }
                M1[r * 3 + c] = s1;
                M2[r * 3 + c] = s2;
            }
        int d1 = 3 - rref_rank(M1, 5, 3);
        int d2 = 3 - rref_rank(M2, 5, 3);
        if (d1 >= 2 || d2 >= 2) *has_rk1_2d = 1;
        // Count rank-1 lines in K: for each u, (P^d1 - 1)/(P - 1) lines v
        if (d1 == 1) (*n_rk1_fp) += 1;
        else if (d1 == 2) (*n_rk1_fp) += (P + 1);
        else if (d1 == 3) (*n_rk1_fp) += (P*P + P + 1);
    }
    // Check 2D qubit subspace S <= F_p^3 (equivalently normal n in P^2(F_p)) with dim(K cap SxS) >= 3:
    *has_qubit3 = 0;
    for (int i = 0; i < npts; i++) {
        // S = n^perp (dim 2). Find basis s0, s1 of S.
        int Nmat[3] = {pts[i][0], pts[i][1], pts[i][2]};
        int Sbas[6];
        nullspace(Nmat, 1, 3, Sbas);
        // Check dim(K cap SxS): vectors c in F_p^4 s.t. R5 * (sum c_{ij} s_i otimes s_j) = 0
        int M[20];
        for (int r = 0; r < 5; r++)
            for (int p1 = 0; p1 < 2; p1++)
            for (int p2 = 0; p2 < 2; p2++) {
                int s = 0;
                for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    s = (s + Sbas[p1*3+a] * Sbas[p2*3+b] * R5[r*9 + a*3 + b]) % P;
                M[r * 4 + p1*2 + p2] = s;
            }
        int dq = 4 - rref_rank(M, 5, 4);
        if (dq >= 3) { *has_qubit3 = 1; break; }
    }
}

static unsigned int rng_state = 123456789u;
static inline unsigned int xrand() {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 17; rng_state ^= rng_state << 5;
    return rng_state;
}

int main() {
    // Part A: Search over p=3, 5 for g3>=5 full-slice AND (4,4,3,2) AND check invariants!
    int primes[2] = {3, 5};
    for (int pi = 0; pi < 2; pi++) {
        init_inv(primes[pi]);
        int n_g3ge5_full = 0, n_g3ge5_no_rk1_2d = 0, n_g3ge5_no_q3_no_rk1 = 0;
        int n_4432 = 0, n_4433 = 0, n_4431 = 0, n_4430 = 0;
        int n_4433_both_inv = 0;
        int n_4433_has_rk1_2d = 0, n_4433_has_q3 = 0;
        int n_g3ge5_printed = 0, n_4432_printed = 0, n_4433_printed = 0;

        for (int trial = 0; trial < 4000; trial++) {
            int K[36];
            // Random 4x9 full-rank
            do {
                for (int i = 0; i < 36; i++) K[i] = xrand() % P;
                int tmp[36]; memcpy(tmp, K, sizeof(K));
                if (rref_rank(tmp, 4, 9) == 4) break;
            } while (1);

            int dims[5], invL, invR, dKL, dKR, rk12, q3, nrk1;
            analyze_K(K, dims, &invL, &invR, &dKL, &dKR, &rk12, &q3, &nrk1);
            int cur_score = dims[1] * 10 + (dims[1] == 4 && dims[2] == 3 ? 5 : 0) + (dims[1] == 4 && dims[2] == 3 && dims[3] == 2 ? 50 : 0);

            for (int step = 0; step < 300; step++) {
                int K2[36]; memcpy(K2, K, sizeof(K));
                int row = xrand() % 4, col = xrand() % 9;
                K2[row*9 + col] = (K2[row*9 + col] + 1 + (xrand() % (P - 1))) % P;
                int tmp[36]; memcpy(tmp, K2, sizeof(K2));
                if (rref_rank(tmp, 4, 9) < 4) continue;
                int d2[5], iL, iR, kL, kR, r2, qq, nr;
                analyze_K(K2, d2, &iL, &iR, &kL, &kR, &r2, &qq, &nr);
                int full = (kL == 4 || kR == 4);
                int sc = d2[1] * 10 + (full ? 3 : 0);
                if (d2[1] == 4 && d2[2] == 3) sc += 15;
                if (d2[1] == 4 && d2[2] == 3 && d2[3] == 2) sc += 100;
                if (d2[1] >= 5 && full && !r2 && !qq) sc += 80;
                if (sc >= cur_score || (xrand() % 10 == 0)) {
                    memcpy(K, K2, sizeof(K));
                    cur_score = sc;
                    if (d2[1] >= 5 && full) {
                        n_g3ge5_full++;
                        if (!r2) n_g3ge5_no_rk1_2d++;
                        if (!r2 && !qq) {
                            n_g3ge5_no_q3_no_rk1++;
                            if (n_g3ge5_printed < 3) {
                                printf("[p=%d] g3>=5 NO rk1_2d & NO q3: dims=[%d,%d,%d,%d,%d] dKL=%d dKR=%d nrk1=%d\n",
                                       P, d2[0], d2[1], d2[2], d2[3], d2[4], kL, kR, nr);
                                for (int r=0; r<4; r++) {
                                    printf("  K[%d]:", r);
                                    for (int c=0; c<9; c++) printf(" %d", K2[r*9+c]);
                                    printf("\n");
                                }
                                n_g3ge5_printed++;
                            }
                        }
                    }
                    if (d2[1] == 4 && d2[2] == 3 && (iL || iR)) {
                        if (d2[3] == 2) {
                            n_4432++;
                            if (n_4432_printed < 3) {
                                printf("[p=%d] HIT (4,4,3,2): dims=[%d,%d,%d,%d,%d] invL=%d invR=%d rk12=%d q3=%d\n",
                                       P, d2[0], d2[1], d2[2], d2[3], d2[4], iL, iR, r2, qq);
                                n_4432_printed++;
                            }
                        } else if (d2[3] == 3) {
                            n_4433++;
                            if (iL && iR) n_4433_both_inv++;
                            if (r2) n_4433_has_rk1_2d++;
                            if (qq) n_4433_has_q3++;
                            if (n_4433_printed < 2) {
                                printf("[p=%d] EX (4,4,3,3): dims=[%d,%d,%d,%d,%d] invL=%d invR=%d rk12=%d q3=%d nrk1=%d\n",
                                       P, d2[0], d2[1], d2[2], d2[3], d2[4], iL, iR, r2, qq, nr);
                                for (int r=0; r<4; r++) {
                                    printf("  K[%d]:", r);
                                    for (int c=0; c<9; c++) printf(" %d", K2[r*9+c]);
                                    printf("\n");
                                }
                                n_4433_printed++;
                            }
                        } else if (d2[3] == 1) n_4431++;
                        else if (d2[3] == 0) n_4430++;
                    }
                }
            }
        }
        printf("=== SUMMARY p=%d ===\n", P);
        printf("  g3>=5 full: total=%d, no_rk1_2d=%d, no_rk1_2d_AND_no_q3=%d\n",
               n_g3ge5_full, n_g3ge5_no_rk1_2d, n_g3ge5_no_q3_no_rk1);
        printf("  (4,4,3,g5) with invL||invR: g5=0:%d, g5=1:%d, g5=2:%d, g5=3:%d (both_inv=%d, rk12=%d, q3=%d)\n",
               n_4430, n_4431, n_4432, n_4433, n_4433_both_inv, n_4433_has_rk1_2d, n_4433_has_q3);
    }
    return 0;
}
'''

os.makedirs("/tmp/rank5-closer", exist_ok=True)
with open("/tmp/rank5-closer/branch4_struct.c", "w") as f:
    f.write(code)
t0 = time.time()
c = subprocess.run(["gcc", "-O3", "/tmp/rank5-closer/branch4_struct.c", "-o", "/tmp/rank5-closer/branch4_struct"], capture_output=True, text=True)
if c.returncode != 0:
    print("COMPILE ERROR:", c.stderr)
else:
    r = subprocess.run(["/tmp/rank5-closer/branch4_struct"], capture_output=True, text=True)
    print(r.stdout)
    if r.stderr: print("STDERR:", r.stderr)
    print(f"Elapsed: {time.time()-t0:.2f}s")
