#!/usr/bin/env python3
"""
Route A — Target A2 (v6):
  Part A: Final 1D Open d=3 deep check on singular/rank-2 cubic syzygies (sum r_k x a_k = sum b_k x r_k
          with rank(A) <= 2 or rank(B) <= 2) AND d_3 >= 11 double-rank-1 strata + dense r2!
  Part B: 2D Square-Lattice Column-Reduction Amplification Engine (d = 3)!!
          Find 1D-infinite vertical qutrit interactions h_V with constant small column ground-space
          dimension D in {3, 4, 5, 6, 7, 8} and LOW slice-map rank dim(M) << 3D;
          pair with 1D-infinite horizontal rank-1/rank-2/rank-3 interactions h_H to get exact
          effective D-qudit interaction R_eff <= C^D x C^D, and check if 1D death of R_eff
          BEATS Wakaura's 17 x 17!!
  Part C: Alternating 1D Staircase (H, V, H, V, ...) probe for 1D-infinite pairs (h_H, h_V)!
"""
import os
import sys
import time
import subprocess
import numpy as np

C_PART_A = r"""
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
static uint64_t rng_state = 202612271230ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static inline int rand_mod(int m) { return (int)(xorshift64() % (uint64_t)m); }

#define MAX_L 48
#define MAX_DIM 68
#define MAX_COLS (MAX_DIM * 3)
static int R_prev[3][MAX_DIM][MAX_DIM], R_cur[3][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS], row_buf[MAX_COLS];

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

static int nullspace_rect(int nrow, int ncol, int A[27][27], int null_b[27][27]) {
    int piv_col[27]; uint8_t is_piv[27]; memset(is_piv, 0, 27);
    int rk = 0;
    for (int c = 0; c < ncol && rk < nrow; c++) {
        int f = -1;
        for (int i = rk; i < nrow; i++) if (A[i][c]) { f = i; break; }
        if (f < 0) continue;
        for (int j = 0; j < ncol; j++) { int t = A[rk][j]; A[rk][j] = A[f][j]; A[f][j] = t; }
        int inv = INV[A[rk][c]];
        for (int j = 0; j < ncol; j++) A[rk][j] = (int)((int64_t)A[rk][j] * inv % P);
        for (int i = 0; i < nrow; i++) if (i != rk && A[i][c]) {
            int fac = A[i][c];
            for (int j = 0; j < ncol; j++) { int nv = (int)((A[i][j] - (int64_t)fac * A[rk][j]) % P); if (nv < 0) nv += P; A[i][j] = nv; }
        }
        piv_col[rk] = c; is_piv[c] = 1; rk++;
    }
    int nn = 0;
    for (int c = 0; c < ncol; c++) {
        if (is_piv[c]) continue;
        memset(null_b[nn], 0, 27 * sizeof(int));
        null_b[nn][c] = 1;
        for (int r = 0; r < rk; r++) if (A[r][c]) null_b[nn][piv_col[r]] = (P - A[r][c]) % P;
        nn++;
    }
    return nn;
}

int main(void) {
    int p = 101;
    init_mod(p);
    int dims[MAX_L + 1];
    int hist[50]; memset(hist, 0, sizeof(hist));
    int best_L = 0, tested = 0;

    printf("=== PART A1: Rank-2 Non-Monomial Cubic Syzygy r0 x e0 + r1 x e1 = b0 x r0 + b1 x r1 + general r2 ===\n");
    for (int b_i = 0; b_i < 2000; b_i++) {
        int b0[3], b1[3];
        /* Pick b0, b1 in span{e0, e1, e2} with nontrivial intersection so linear system has solutions */
        if (b_i % 2 == 0) {
            /* b0, b1 in span{e0, e1} (2x2 matrix B2 with eig 1 or det 1) */
            int t = rand_mod(p), s = 1 + rand_mod(p - 1);
            b0[0] = 1; b0[1] = t; b0[2] = 0;
            b1[0] = 0; b1[1] = s; b1[2] = 0;
            if (b_i % 4 == 0) { b0[0] = rand_mod(p); b0[1] = rand_mod(p); b1[0] = rand_mod(p); b1[1] = (1 + p - b0[0]) % p; }
        } else {
            /* b0 = e0 + c*e2, b1 = e1 + d*e2 (shear!) */
            b0[0] = 1; b0[1] = rand_mod(3); b0[2] = rand_mod(p);
            b1[0] = rand_mod(3); b1[1] = (b_i % 3 == 0) ? 1 : rand_mod(p); b1[2] = rand_mod(p);
        }
        /* Unknowns: r0 (0..8), r1 (9..17) -> 18 unknowns, 27 eqs:
           (r0[x,y]*delta_{z,0} + r1[x,y]*delta_{z,1}) - (b0[x]*r0[y,z] + b1[x]*r1[y,z]) = 0 */
        int A[27][27]; memset(A, 0, sizeof(A));
        for (int x = 0; x < 3; x++)
            for (int y = 0; y < 3; y++)
                for (int z = 0; z < 3; z++) {
                    int row = x * 9 + y * 3 + z;
                    if (z == 0) A[row][x*3 + y] = (A[row][x*3 + y] + 1) % p;
                    if (z == 1) A[row][9 + x*3 + y] = (A[row][9 + x*3 + y] + 1) % p;
                    int c0 = y*3 + z;
                    int c1 = 9 + y*3 + z;
                    A[row][c0] = (A[row][c0] - b0[x] + p) % p;
                    A[row][c1] = (A[row][c1] - b1[x] + p) % p;
                }
        int nb[27][27];
        int nn = nullspace_rect(27, 18, A, nb);
        if (nn == 0) continue;
        for (int t = 0; t < 15; t++) {
            int R[27]; memset(R, 0, sizeof(R));
            for (int k = 0; k < nn; k++) {
                int cf = rand_mod(p);
                for (int i = 0; i < 18; i++) R[i] = (R[i] + cf * nb[k][i]) % p;
            }
            for (int j = 0; j < 9; j++) R[18 + j] = (t < 8) ? (rand_mod(3) == 0 ? 0 : (rand_mod(2) ? 1 : p-1)) : rand_mod(p);
            if (rank_R(3, R) < 3) continue;
            tested++;
            int L = hilbert_open_d3(3, R, 36, 56, dims);
            if (L > 0) {
                if (L < 50) hist[L]++;
                if (L > best_L) best_L = L;
                if (L >= 13) {
                    printf("PARTA1_HIT L=%d dims=", L);
                    for (int k = 0; k <= L; k++) printf("%s%d", k ? "," : "", dims[k]);
                    printf("\n"); fflush(stdout);
                }
            }
        }
    }
    printf("PARTA1 tested=%d best_L=%d dist=", tested, best_L);
    for (int k = 2; k <= 36; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
    printf("\n");

    printf("\n=== PART A2: Double-Rank-1 (d_3 >= 11) + Dense r2 Survey ===\n");
    int pairs[4][2] = {{8, 4}, {8, 1}, {1, 5}, {1, 3}}; /* zz+yy, zz+xy, xy+yz, xy+yx */
    const char *pnames[4] = {"zz+yy", "zz+xy", "xy+yz", "xy+yx"};
    for (int pi = 0; pi < 4; pi++) {
        memset(hist, 0, sizeof(hist)); best_L = 0;
        for (int t = 0; t < 15000; t++) {
            int R[27]; memset(R, 0, sizeof(R));
            R[pairs[pi][0]] = 1;
            R[9 + pairs[pi][1]] = 1;
            for (int j = 0; j < 9; j++) R[18 + j] = (t < 7500) ? (rand_mod(3) == 0 ? 0 : (rand_mod(2) ? 1 : p-1)) : rand_mod(p);
            if (rank_R(3, R) < 3) continue;
            int L = hilbert_open_d3(3, R, 36, 56, dims);
            if (L > 0) {
                if (L < 50) hist[L]++;
                if (L > best_L) best_L = L;
                if (L >= 12) {
                    printf("PARTA2_%s_HIT L=%d dims=", pnames[pi], L);
                    for (int k = 0; k <= L; k++) printf("%s%d", k ? "," : "", dims[k]);
                    printf("\n"); fflush(stdout);
                }
            }
        }
        printf("  %s best_L=%d dist=", pnames[pi], best_L);
        for (int k = 2; k <= 36; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
    }
    fflush(stdout);
    return 0;
}
"""


def run_part_a():
    os.makedirs("/tmp/route_a_v6", exist_ok=True)
    c_path = "/tmp/route_a_v6/part_a.c"
    bin_path = "/tmp/route_a_v6/part_a"
    with open(c_path, "w") as f:
        f.write(C_PART_A)
    subprocess.run(["gcc", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    proc = subprocess.Popen([bin_path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout:
        print(line, end="", flush=True)
    proc.wait()


def hilbert_open_mod_p(d, R_mat, p=101, maxL=35, max_dim=80):
    """General local dimension d >= 2 exact 1D open Hilbert series mod p."""
    r = len(R_mat)
    inv = [0] * p
    inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p
    dims = [1, d]
    # R_prev[a] is d_{L-2} x d_{L-1}
    R_prev = np.zeros((d, 1, d), dtype=np.int64)
    for a in range(d):
        R_prev[a, 0, a] = 1

    for L in range(2, maxL + 1):
        d2, d1 = dims[L - 2], dims[L - 1]
        n = d1 * d
        pivs = {}
        for u in range(d2):
            for ri in range(r):
                vec = R_mat[ri]
                row = np.zeros(n, dtype=np.int64)
                for a in range(d):
                    ma_u = R_prev[a, u]
                    if not np.any(ma_u):
                        continue
                    for b in range(d):
                        c = int(vec[a * d + b]) % p
                        if c:
                            row[b::d] = (row[b::d] + c * ma_u) % p
                nz = np.nonzero(row)[0]
                if len(nz) == 0:
                    continue
                for col in range(int(nz[0]), n):
                    val = int(row[col])
                    if not val:
                        continue
                    if col in pivs:
                        row[col:] = (row[col:] - val * pivs[col][col:]) % p
                    else:
                        pivs[col] = (row * inv[val]) % p
                        break
        dim_l = n - len(pivs)
        dims.append(dim_l)
        if dim_l == 0:
            return L, dims
        if dim_l > max_dim:
            return -2, dims
        if L == maxL:
            return -1, dims

        for pcol in sorted(pivs.keys(), reverse=True):
            prow = pivs[pcol]
            for other in range(pcol + 1, n):
                f = int(prow[other])
                if f and other in pivs:
                    prow[other] = 0
                    prow[other + 1:] = (prow[other + 1:] - f * pivs[other][other + 1:]) % p

        np_cols = [c for c in range(n) if c not in pivs]
        np_map = {c: idx for idx, c in enumerate(np_cols)}
        R_cur = np.zeros((d, d1, dim_l), dtype=np.int64)
        for i in range(d1):
            for c in range(d):
                col = i * d + c
                if col in np_map:
                    R_cur[c, i, np_map[col]] = 1
                else:
                    prow = pivs[col]
                    for k in range(col + 1, n):
                        v = int(prow[k])
                        if v and k in np_map:
                            R_cur[c, i, np_map[k]] = (p - v) % p
        R_prev = R_cur
    return -1, dims


def run_part_b_2d_column_amp():
    """
    Part B: Test 2D Column-Reduction Amplification for d = 3!
    Find 1D-infinite vertical qutrit interactions h_V with constant column ground-space dim D in {3, 4, 5, 6},
    compute their EXACT slice-map subspace M <= Hom(C^3, C^D) at L = 3, 4, 5,
    and check the resulting effective D-qudit interaction R_eff <= C^D x C^D for 1D-infinite rank-1/rank-2 h_H!
    """
    print("\n=== PART B: 2D Square-Lattice Column-Reduction Amplification Probe (d = 3) ===", flush=True)
    p = 101
    inv = [0] * p
    inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p

    def rref_mod(mat):
        M = mat.copy() % p
        nrow, ncol = M.shape
        rk = 0
        for c in range(ncol):
            if rk >= nrow:
                break
            f = -1
            for i in range(rk, nrow):
                if M[i, c]:
                    f = i
                    break
            if f < 0:
                continue
            if f != rk:
                M[[rk, f]] = M[[f, rk]]
            M[rk] = (M[rk] * inv[int(M[rk, c])]) % p
            for i in range(nrow):
                if i != rk and M[i, c]:
                    M[i] = (M[i] - M[i, c] * M[rk]) % p
            rk += 1
        return M[:rk], rk

    def nullspace_mod(mat):
        M = mat.copy() % p
        nrow, ncol = M.shape
        pivs = []
        is_piv = [False] * ncol
        rk = 0
        for c in range(ncol):
            if rk >= nrow:
                break
            f = -1
            for i in range(rk, nrow):
                if M[i, c]:
                    f = i
                    break
            if f < 0:
                continue
            if f != rk:
                M[[rk, f]] = M[[f, rk]]
            M[rk] = (M[rk] * inv[int(M[rk, c])]) % p
            for i in range(nrow):
                if i != rk and M[i, c]:
                    M[i] = (M[i] - M[i, c] * M[rk]) % p
            pivs.append(c)
            is_piv[c] = True
            rk += 1
        basis = []
        for c in range(ncol):
            if not is_piv[c]:
                v = np.zeros(ncol, dtype=np.int64)
                v[c] = 1
                for r_idx, pc in enumerate(pivs):
                    if M[r_idx, c]:
                        v[pc] = (p - M[r_idx, c]) % p
                basis.append(v)
        return np.array(basis, dtype=np.int64) if basis else np.zeros((0, ncol), dtype=np.int64)

    def ground_basis_1d_mod(R_V, L):
        """Exact ground-space basis of R_V on (F_p^3)^{x L} for L <= 5 (3^5 = 243)."""
        n = 3 ** L
        rows = []
        for pos in range(L - 1):
            stride_hi = 3 ** (L - 2 - pos)
            for ri in range(len(R_V)):
                vec = R_V[ri]
                for prefix in range(3 ** pos):
                    for suffix in range(stride_hi):
                        row = np.zeros(n, dtype=np.int64)
                        base = prefix * (9 * stride_hi) + suffix
                        for a in range(3):
                            for b in range(3):
                                c = int(vec[a * 3 + b]) % p
                                if c:
                                    row[base + (a * 3 + b) * stride_hi] = c
                        rows.append(row)
        return nullspace_mod(np.array(rows, dtype=np.int64))

    def slice_maps_space(basis, L):
        """Given D x 3^L ground basis, compute the subspace of 3xD slice matrices M_{r, s}^T (flattened to 3*D)."""
        D = basis.shape[0]
        maps = []
        for r in range(L):
            stride = 3 ** (L - 1 - r)
            # Group indices by everything except digit r
            for pre in range(3 ** r):
                for suf in range(stride):
                    base = pre * (3 * stride) + suf
                    # M is 3 x D: M[a, d_idx] = basis[d_idx, base + a*stride]
                    M = np.zeros((3, D), dtype=np.int64)
                    for a in range(3):
                        M[a] = basis[:, base + a * stride]
                    if np.any(M):
                        maps.append(M.ravel())
        if not maps:
            return np.zeros((0, 3 * D), dtype=np.int64), 0
        R, rk = rref_mod(np.array(maps, dtype=np.int64))
        return R, rk

    # Mine interesting constant-dim (D in {3, 4, 5, 6}) vertical qutrit interactions h_V!
    rng = np.random.default_rng(20261227)
    candidates_V = []
    # Include curated hand-crafted constant-D vertical kernels first!
    # 1) D=3 asymmetric W-state: K_V = span{|00>, |10>+2|01>, |20>+3|02>} -> R_V has 6 rels
    curated_K = [
        ("W3_asym", [[1,0,0, 0,0,0, 0,0,0], [0,2,0, 1,0,0, 0,0,0], [0,0,3, 0,0,0, 1,0,0]]),
        ("W3_jord", [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,1,0, 1,0,0]]),
        ("Bdry4",   [[1,0,0, 0,0,0, 0,0,0], [0,0,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 0,0,0], [0,0,0, 0,0,1, 0,0,0]]),
        ("W4_mix",  [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 0,0,0], [0,0,0, 0,0,0, 1,0,0]]),
        ("Per3_4",  [[0,1,0, 0,0,0, 0,0,0], [0,0,0, 0,0,1, 0,0,0], [0,0,0, 0,0,0, 1,0,0], [1,0,0, 0,0,0, 0,0,0]]),
    ]
    for name, K_rows in curated_K:
        R_V = nullspace_mod(np.array(K_rows, dtype=np.int64))
        candidates_V.append((name, R_V))

    # Also mine random sparse R_V (rank 4, 5, 6) with constant dim D in {4, 5, 6} for L = 3..12!
    for trial in range(4000):
        rkV = int(rng.choice([4, 5, 6]))
        R_V = np.zeros((rkV, 9), dtype=np.int64)
        for ri in range(rkV):
            nt = int(rng.integers(1, 4))
            for _ in range(nt):
                R_V[ri, int(rng.integers(0, 9))] = int(rng.choice([1, p - 1, 2, p - 2]))
        R_V, rk_act = rref_mod(R_V)
        if rk_act < 4:
            continue
        Lo, dims = hilbert_open_mod_p(3, R_V, p=p, maxL=10, max_dim=12)
        if Lo == -1 and 4 <= dims[10] <= 6 and dims[4] == dims[10]:
            candidates_V.append((f"rand_r{rk_act}_D{dims[10]}_{trial}", R_V))
            if len(candidates_V) >= 25:
                break

    print(f"Found {len(candidates_V)} constant-D vertical candidates; analyzing slice maps & effective D-qudit chains...", flush=True)
    for name, R_V in candidates_V:
        Lo, dims = hilbert_open_mod_p(3, R_V, p=p, maxL=10, max_dim=16)
        D = dims[5] if len(dims) > 5 else 0
        if D < 3 or D > 7 or dims[4] != dims[5]:
            continue
        B4 = ground_basis_1d_mod(R_V, 4)
        B5 = ground_basis_1d_mod(R_V, 5)
        M4, rk4 = slice_maps_space(B4, 4)
        M5, rk5 = slice_maps_space(B5, 5)
        print(f"  V={name:18s} dims={dims[:8]} D={D} slice_rk(L=4)={rk4} slice_rk(L=5)={rk5} (max={3*D})", flush=True)
        # If slice rank stabilized (rk4 == rk5) and is small enough, test 500 random rank-1 & rank-2 h_H!
        if rk4 == rk5 and rk5 <= 2 * D:
            # Build slice matrices S_k of shape (3, D)
            S_mats = [M5[k].reshape(3, D) for k in range(rk5)]
            best_eff_L = 0
            for tH in range(300):
                rkH = 1 if tH < 150 else 2
                R_H = rng.integers(0, p, size=(rkH, 9), dtype=np.int64)
                # Induce R_eff = span{ (S_i^T x S_j^T) u : u in R_H } <= F_p^{D*D}
                eff_rows = []
                for u in R_H:
                    U = u.reshape(3, 3)
                    for Si in S_mats:
                        # Si^T @ U @ Sj has shape (D, D)
                        SU = (Si.T @ U) % p
                        for Sj in S_mats:
                            W = (SU @ Sj) % p
                            if np.any(W):
                                eff_rows.append(W.ravel())
                if not eff_rows:
                    continue
                R_eff, rk_eff = rref_mod(np.array(eff_rows, dtype=np.int64))
                if rk_eff >= D * D or rk_eff == 0:
                    continue
                Leff, deff = hilbert_open_mod_p(D, R_eff, p=p, maxL=28, max_dim=48)
                if Leff > best_eff_L:
                    best_eff_L = Leff
                if Leff >= 10:
                    print(f"    *** 2D AMP HIT! V={name} D={D} rkH={rkH} rk_eff={rk_eff} -> L_2D={Leff} dims={deff}", flush=True)
            print(f"     -> tested 300 rank-1/2 h_H, best_eff_L={best_eff_L}", flush=True)


if __name__ == "__main__":
    run_part_a()
    run_part_b_2d_column_amp()
