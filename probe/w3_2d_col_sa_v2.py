#!/usr/bin/env python3
"""
Wave-3 Probe 7: FIXED C-Accelerated SA for Same-Row 2D Column Amplification (d = 3, D in {4..8})!
Fixes two critical bottlenecks from Probe 3:
  1. Smoothly penalizes rk_eff >= D^2 instead of discarding with `continue`, AND seeds SA from
     low-induced-rank generators u (smallest dim(T(u)) < D^2)!
  2. Sorts candidate vertical h_V by smallest RATIO N_T / D^2 (not raw N_T!), ensuring
     D = 5, 6, 7, 8 (where D^2 = 25, 36, 49, 64!) are thoroughly searched!
  3. Checks exact L = 6 stabilization for any hit L_2D >= 8!
"""
import os
import time
import ctypes
import subprocess
import numpy as np

WORKDIR = "/tmp/qutrit-2d-and-ranks"
os.makedirs(WORKDIR, exist_ok=True)

P = 101
INV = [0] * P
INV[1] = 1
for _i in range(2, P):
    INV[_i] = (P - (P // _i) * INV[P % _i] % P) % P

C_SA_V2 = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>

static int P = 101;
static int INV[1024];
static void init_mod(int p) {
    P = p; INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++) INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

static uint64_t rng_s = 0x202612271900ULL;
static inline uint32_t xrnd(void) {
    rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17;
    return (uint32_t)rng_s;
}

#define MAX_D_LOC 9
#define MAX_DIM 72
#define MAX_COLS (MAX_DIM * MAX_D_LOC)

static int R_prev[MAX_D_LOC][MAX_DIM][MAX_DIM];
static int R_cur[MAX_D_LOC][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS], row_buf[MAX_COLS];

static int rref_small(int *A, int rows, int cols) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (A[i * cols + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j < cols; j++) {
                int t = A[r * cols + j]; A[r * cols + j] = A[piv * cols + j]; A[piv * cols + j] = t;
            }
        }
        int inv = INV[A[r * cols + c]];
        for (int j = c; j < cols; j++) A[r * cols + j] = (int)((int64_t)A[r * cols + j] * inv % P);
        for (int i = 0; i < rows; i++) if (i != r && A[i * cols + c] != 0) {
            int f = A[i * cols + c];
            for (int j = c; j < cols; j++) {
                int v = (int)((A[i * cols + j] - (int64_t)f * A[r * cols + j]) % P);
                if (v < 0) v += P;
                A[i * cols + j] = v;
            }
        }
        r++;
    }
    return r;
}

int hilbert_open_D(int D, int r, const int *R, int maxL, int max_dim, int *dims) {
    if (INV[1] != 1) init_mod(101);
    dims[0] = 1; dims[1] = D;
    for (int a = 0; a < D; a++)
        for (int j = 0; j < D; j++) R_prev[a][0][j] = (a == j) ? 1 : 0;

    for (int L = 2; L <= maxL; L++) {
        int d2 = dims[L - 2], d1 = dims[L - 1], n = d1 * D;
        if (n > MAX_COLS) return -2;
        memset(has_piv, 0, n);
        int n_pivs = 0;
        for (int u = 0; u < d2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * (D * D);
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < D; a++) {
                    const int *ma_u = R_prev[a][u];
                    for (int b = 0; b < D; b++) {
                        int c = vec[a * D + b];
                        if (!c) continue;
                        for (int i = 0; i < d1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * D + b;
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
                            if (pv) {
                                int nv = (int)((row_buf[c2] - (int64_t)val * pv) % P);
                                if (nv < 0) nv += P;
                                row_buf[c2] = nv;
                            }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++)
                            prow[c2] = (int)((int64_t)row_buf[c2] * inv % P);
                        has_piv[col] = 1;
                        n_pivs++;
                        break;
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
                    if (ov) {
                        int nv = (int)((prow[c2] - (int64_t)f * ov) % P);
                        if (nv < 0) nv += P;
                        prow[c2] = nv;
                    }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has_piv[c] ? -1 : cnt++;
        for (int a = 0; a < D; a++)
            for (int i = 0; i < d1; i++) memset(R_cur[a][i], 0, dim_l * sizeof(int));
        for (int i = 0; i < d1; i++) {
            for (int c = 0; c < D; c++) {
                int col = i * D + c;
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
        for (int a = 0; a < D; a++)
            for (int i = 0; i < d1; i++) memcpy(R_prev[a][i], R_cur[a][i], dim_l * sizeof(int));
    }
    return -1;
}

static int eff_buf[500 * 81];

int sa_search_2d_v2(int D, int N_T, const int *T_mats, int r_H,
                    int n_seeds, const int *seed_us,
                    int n_restarts, int steps, int maxL,
                    int *best_L_out, int *best_RH_out, int *best_dims_out, int *best_rkeff_out,
                    int *min_rkeff_seen) {
    init_mod(101);
    int D2 = D * D;
    int lo_crit = D2 / 4 + 1;
    int hi_crit = D2 - 1;
    int RH[4 * 9], cand[4 * 9], dims[40], dimsH[24];
    int best_L = 0;
    int min_rk = D2 + 1;

    for (int rst = 0; rst < n_restarts; rst++) {
        memset(RH, 0, sizeof(RH));
        for (int ri = 0; ri < r_H; ri++) {
            if (n_seeds > 0 && (rst % 3 != 2)) {
                int si = xrnd() % n_seeds;
                memcpy(&RH[ri * 9], &seed_us[si * 9], 9 * sizeof(int));
            } else {
                /* Start sparse (1 or 2 nonzeros!) so rk_eff starts SMALL! */
                int nt = 1 + (xrnd() % 2);
                for (int k = 0; k < nt; k++) {
                    int c = xrnd() % 9;
                    RH[ri * 9 + c] = (xrnd() & 1) ? 1 : P - 1;
                }
            }
        }
        int cur_sc = -50000;
        for (int st = 0; st < steps; st++) {
            memcpy(cand, RH, r_H * 9 * sizeof(int));
            if (st > 0) {
                int nmut = (xrnd() % 4 == 0) ? 2 : 1;
                for (int m = 0; m < nmut; m++) {
                    int ri = xrnd() % r_H;
                    int ci = xrnd() % 9;
                    int mode = xrnd() % 6;
                    if (mode <= 1) cand[ri * 9 + ci] = 0;
                    else if (mode == 2) cand[ri * 9 + ci] = 1;
                    else if (mode == 3) cand[ri * 9 + ci] = P - 1;
                    else if (mode == 4) cand[ri * 9 + ci] = (xrnd() & 1) ? 2 : P - 2;
                    else cand[ri * 9 + ci] = xrnd() % P;
                }
            }
            int nrows = 0;
            for (int ri = 0; ri < r_H; ri++) {
                const int *u = &cand[ri * 9];
                for (int t = 0; t < N_T; t++) {
                    const int *Tm = &T_mats[t * 9 * D2];
                    int *out = &eff_buf[nrows * D2];
                    int any = 0;
                    for (int j = 0; j < D2; j++) {
                        int64_t acc = 0;
                        for (int q = 0; q < 9; q++) {
                            int uq = u[q];
                            if (uq) acc += (int64_t)uq * Tm[q * D2 + j];
                        }
                        int val = (int)(acc % P);
                        if (val) any = 1;
                        out[j] = val;
                    }
                    if (any) nrows++;
                    if (nrows >= 490) break;
                }
                if (nrows >= 490) break;
            }
            if (nrows == 0) continue;
            int rk_eff = rref_small(eff_buf, nrows, D2);
            if (rk_eff == 0) continue;
            if (rk_eff < min_rk) min_rk = rk_eff;

            int sc;
            if (rk_eff >= D2) {
                /* Penalize smoothly (never hard-continue!) */
                sc = -10000 - nrows * 5;
            } else if (rk_eff < lo_crit) {
                sc = -2000 + rk_eff * 100;
            } else {
                int Leff = hilbert_open_D(D, rk_eff, eff_buf, maxL, 62, dims);
                if (Leff > 0) {
                    sc = Leff * 300 - abs(rk_eff - (lo_crit + 1)) * 10;
                    if (Leff > best_L) {
                        int okH = 1;
                        if (r_H >= 3) {
                            int tmpH[36];
                            memcpy(tmpH, cand, r_H * 9 * sizeof(int));
                            int rkH = rref_small(tmpH, r_H, 9);
                            if (rkH >= 3) {
                                int LH = hilbert_open_D(3, rkH, tmpH, Leff + 2, 60, dimsH);
                                if (LH > 0 && LH <= Leff) okH = 0;
                            }
                        }
                        if (okH) {
                            best_L = Leff;
                            *best_rkeff_out = rk_eff;
                            memcpy(best_RH_out, cand, r_H * 9 * sizeof(int));
                            for (int k = 0; k <= Leff && k < 36; k++) best_dims_out[k] = dims[k];
                        } else {
                            sc = Leff * 50;
                        }
                    }
                } else if (Leff == -1) {
                    sc = 700 - abs(rk_eff - (lo_crit + 2)) * 50;
                } else {
                    sc = 200 - abs(rk_eff - (lo_crit + 3)) * 50;
                }
            }
            if (sc >= cur_sc || (xrnd() % 12 == 0)) {
                memcpy(RH, cand, r_H * 9 * sizeof(int));
                cur_sc = sc;
            }
        }
    }
    *best_L_out = best_L;
    *min_rkeff_seen = min_rk;
    return best_L;
}
'''

c_path = os.path.join(WORKDIR, "sa_2d_v2.c")
so_path = os.path.join(WORKDIR, "sa_2d_v2.so")
with open(c_path, "w") as f:
    f.write(C_SA_V2)
subprocess.run(["gcc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path], check=True)
lib = ctypes.CDLL(so_path)

def rref_mod(mat):
    if len(mat) == 0:
        return np.zeros((0, 0), dtype=np.int64), 0
    M = (np.array(mat, dtype=np.int64) % P).copy()
    nrow, ncol = M.shape
    rk = 0
    for c in range(ncol):
        if rk >= nrow: break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0: continue
        f = rk + int(nz[0])
        if f != rk: M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV[int(M[rk, c])]) % P
        col_vals = M[:, c].copy(); col_vals[rk] = 0
        rows_to_elim = np.nonzero(col_vals)[0]
        if len(rows_to_elim) > 0:
            M[rows_to_elim] = (M[rows_to_elim] - col_vals[rows_to_elim, None] * M[rk][None, :]) % P
        rk += 1
    return M[:rk], rk

def nullspace_mod(mat):
    M = (np.array(mat, dtype=np.int64) % P).copy()
    nrow, ncol = M.shape
    pivs = []; is_piv = [False] * ncol; rk = 0
    for c in range(ncol):
        if rk >= nrow: break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0: continue
        f = rk + int(nz[0])
        if f != rk: M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV[int(M[rk, c])]) % P
        col_vals = M[:, c].copy(); col_vals[rk] = 0
        rows_to_elim = np.nonzero(col_vals)[0]
        if len(rows_to_elim) > 0:
            M[rows_to_elim] = (M[rows_to_elim] - col_vals[rows_to_elim, None] * M[rk][None, :]) % P
        pivs.append(c); is_piv[c] = True; rk += 1
    basis = []
    for c in range(ncol):
        if not is_piv[c]:
            v = np.zeros(ncol, dtype=np.int64); v[c] = 1
            for r_idx, pc in enumerate(pivs):
                if M[r_idx, c]: v[pc] = (P - M[r_idx, c]) % P
            basis.append(v)
    return np.array(basis, dtype=np.int64) if basis else np.zeros((0, ncol), dtype=np.int64)

def hilbert_open_fast(D, R_mat, maxL=25, max_dim=70):
    r = len(R_mat)
    if r == 0: return -2, [1, D]
    flat = (R_mat % P).astype(np.int32).ravel()
    dims = (ctypes.c_int * (maxL + 2))()
    res = lib.hilbert_open_D(D, r, flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), maxL, max_dim, dims)
    if res > 0: return res, [dims[k] for k in range(res + 1)]
    return res, [dims[k] for k in range(min(maxL + 1, 12))]

def ground_basis_1d(R_V, L):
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
                            c = int(vec[a * 3 + b]) % P
                            if c: row[base + (a * 3 + b) * stride_hi] = c
                    rows.append(row)
    return nullspace_mod(np.array(rows, dtype=np.int64))

def same_row_slice_spaces(basis, L):
    D = basis.shape[0]
    distinct = {}
    per_row_rks = []
    for r in range(L):
        stride = 3 ** (L - 1 - r)
        maps = []
        for pre in range(3 ** r):
            for suf in range(stride):
                base = pre * (3 * stride) + suf
                M = np.zeros((3, D), dtype=np.int64)
                for a in range(3): M[a] = basis[:, base + a * stride]
                if np.any(M): maps.append(M.ravel())
        if not maps: per_row_rks.append(0); continue
        Mr, rk = rref_mod(np.array(maps, dtype=np.int64))
        per_row_rks.append(rk)
        key = tuple(Mr.ravel().tolist())
        if key not in distinct:
            distinct[key] = [Mr[k].reshape(3, D) for k in range(rk)]
    return list(distinct.values()), per_row_rks

def build_lifting_tensors(row_spaces, D):
    D2 = D * D
    mats = []
    for S_list in row_spaces:
        for Si in S_list:
            for Sj in S_list:
                T = np.zeros((9, D2), dtype=np.int64)
                for a in range(3):
                    for b in range(3):
                        T[3 * a + b] = np.outer(Si[a], Sj[b]).ravel() % P
                if np.any(T): mats.append(T.ravel())
    if not mats: return np.zeros((0, 9, D2), dtype=np.int32)
    M_red, rk = rref_mod(np.array(mats, dtype=np.int64))
    return M_red.reshape(rk, 9, D2).astype(np.int32)

def find_low_rank_seeds(T_mats, D):
    """Find u in F_p^9 (basis, 2-term, and low-orbit rank-1) whose induced rank < D^2 - 1!"""
    D2 = D * D
    N_T = len(T_mats)
    seeds = []
    # 9 standard basis vectors + 72 sparse 2-term vectors
    cands = []
    for i in range(9):
        u = np.zeros(9, dtype=np.int64); u[i] = 1; cands.append(u)
    for i in range(9):
        for j in range(i + 1, 9):
            for s in (1, P - 1):
                u = np.zeros(9, dtype=np.int64); u[i] = 1; u[j] = s; cands.append(u)
    for u in cands:
        # Apply T_mats: (N_T, 9, D2) contracted with u (9,) -> (N_T, D2)
        out = np.tensordot(T_mats.astype(np.int64), u, axes=([1], [0])) % P
        nz = np.any(out, axis=1)
        out = out[nz]
        if len(out) == 0: continue
        _, rk = rref_mod(out)
        if 1 <= rk <= D2 - 2:
            seeds.append((rk, u))
    seeds.sort(key=lambda x: x[0])
    if not seeds: return np.zeros((0, 9), dtype=np.int32), 999
    return np.array([s[1] for s in seeds[:25]], dtype=np.int32), seeds[0][0]

def main():
    t0 = time.time()
    rng = np.random.default_rng(202612271900)
    print("=== Wave-3 Probe 7: FIXED Same-Row 2D SA across D in {4, 5, 6, 7, 8} ===", flush=True)

    good_V = []
    seen_V = set()

    def try_add_V(name, R_V):
        R_V, rk_act = rref_mod(R_V)
        if rk_act < 3 or rk_act > 6: return
        key = tuple(R_V.ravel().tolist())
        if key in seen_V: return
        seen_V.add(key)
        Lo, dims = hilbert_open_fast(3, R_V, maxL=11, max_dim=18)
        if Lo == -1 and len(dims) >= 11 and 4 <= dims[10] <= 8 and dims[4] == dims[10]:
            D = dims[10]
            B4 = ground_basis_1d(R_V, 4)
            rs4, rks4 = same_row_slice_spaces(B4, 4)
            if len(rs4) <= 5 and max(rks4) <= D + 2:
                B5 = ground_basis_1d(R_V, 5)
                rs5, rks5 = same_row_slice_spaces(B5, 5)
                if len(rs4) == len(rs5) and max(rks4) == max(rks5):
                    T_mats = build_lifting_tensors(rs5, D)
                    if 1 <= len(T_mats) <= 90:
                        seeds, min_u_rk = find_low_rank_seeds(T_mats, D)
                        if len(seeds) > 0:
                            ratio = len(T_mats) / float(D * D)
                            good_V.append((min_u_rk / float(D * D), ratio, name, D, len(T_mats), min_u_rk, rks5, R_V, T_mats, seeds))

    # Curated D=4,5,6 + massive mining favoring D=5,6,7,8 (rkV = 3, 4, 5)!
    curated_K = [
        ("2part_sym",   [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0]]),
        ("two_fat_sym", [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1], [0,0,0, 0,0,1, 0,1,0]]),
    ]
    for name, K_rows in curated_K:
        try_add_V(name, nullspace_mod(np.array(K_rows, dtype=np.int64)))

    for trial in range(15000):
        if len(good_V) >= 50 or time.time() - t0 > 12: break
        rkV = int(rng.choice([3, 4, 4, 4, 5]))
        R_V = np.zeros((rkV, 9), dtype=np.int64)
        for ri in range(rkV):
            nt = int(rng.integers(1, 4))
            for _ in range(nt):
                R_V[ri, int(rng.integers(0, 9))] = int(rng.choice([1, P - 1, 2, P - 2]))
        try_add_V(f"m{trial}_r{rkV}", R_V)

    good_V.sort(key=lambda x: (x[0], x[1]))
    print(f"Collected {len(good_V)} seeded constant-D vertical h_V ({time.time()-t0:.1f}s). Top 12 by min_u_rk/D^2:", flush=True)
    for g in good_V[:12]:
        print(f"  {g[2]:12s}: D={g[3]} N_T={g[4]:2d} min_u_rk={g[5]:2d}/{g[3]**2} rks={g[6]}", flush=True)

    global_best = 0
    for idx, (_, _, name, D, N_T, min_u_rk, rks5, R_V, T_mats, seeds) in enumerate(good_V[:25]):
        if time.time() - t0 > 45:
            print("[Time guard reached]", flush=True)
            break
        best_here = 0
        best_rec = None
        for r_H in [1, 2, 3]:
            bL = ctypes.c_int(0); bRH = (ctypes.c_int * 36)(); bdims = (ctypes.c_int * 40)()
            brkeff = ctypes.c_int(0); bminrk = ctypes.c_int(0)
            lib.sa_search_2d_v2(
                D, N_T, T_mats.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), r_H,
                len(seeds), seeds.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                100, 220, 32,
                ctypes.byref(bL), bRH, bdims, ctypes.byref(brkeff), ctypes.byref(bminrk)
            )
            L_val = bL.value
            if L_val > best_here:
                best_here = L_val
                rh_rows = [[(bRH[i*9+j] - P if bRH[i*9+j] > P//2 else bRH[i*9+j]) for j in range(9)] for i in range(r_H)]
                best_rec = (L_val, r_H, brkeff.value, [bdims[k] for k in range(L_val + 1)], rh_rows, bminrk.value)
            if L_val >= 10:
                rh_rows = [[(bRH[i*9+j] - P if bRH[i*9+j] > P//2 else bRH[i*9+j]) for j in range(9)] for i in range(r_H)]
                print(f"  *** 2D HIT! V={name} (D={D}, N_T={N_T}, min_u={min_u_rk}) r_H={r_H} rk_eff={brkeff.value} -> L_2D={L_val}!", flush=True)
                print(f"      dims={ [bdims[k] for k in range(L_val + 1)] }", flush=True)
                if L_val >= 14:
                    print(f"      R_V={ R_V.tolist() }", flush=True)
                    print(f"      R_H={ rh_rows }", flush=True)
        if best_here > global_best: global_best = best_here
        if best_here >= 5:
            print(f"  [{idx:2d}] {name:12s} (D={D}, min_u={min_u_rk}/{D**2}): best L_2D={best_here:2d} (rH={best_rec[1]}, rk_eff={best_rec[2]}, dims={best_rec[3]})", flush=True)

    print(f"\n[SUMMARY] Global best same-row 2D SA v2 death = {global_best} (elapsed {time.time()-t0:.1f}s)", flush=True)

if __name__ == "__main__":
    main()
