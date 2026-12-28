#!/usr/bin/env python3
"""
Wave-3 Probe 2: EXACT SAME-ROW 2D Square-Lattice Column-Reduction Amplification (d = 3)
Targeting genuinely 2D anisotropic qutrit (h_H, h_V) open cutoff L > 14 (aiming >= 15, 17, 20+)!

Crucial fix over Wave-1 route_a_2d_beat17.py:
  On an L x L 2D square lattice, horizontal bonds ((r, c), (r, c+1)) ONLY couple row r of col c
  with THE SAME ROW r of col c+1!
  So for a vertical interaction h_V with constant column ground-space dimension D (L >= L_0),
  let M_r = span{ S_{r, t} : C^D -> C^3 } be the slice-map space AT ROW r ONLY.
  Then the EXACT 2D ground space is isomorphic to the 1D open D-qudit ground space:
      G_{L x L}^{2D,open}(h_H, h_V)  ~=  G_L^{1D,open}(R_eff(L)),
  where:
      R_eff(L) = sum_{r=0}^{L-1} (M_r^T x M_r^T)(R_H)  <=  C^D x C^D  (SAME-ROW sum only!!).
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

# Fast C evaluator for arbitrary D <= 10 1D open Hilbert series mod P!
C_HILB = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

static int P = 101;
static int INV[1024];
static void init_mod(int p) {
    P = p; INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++) INV[i] = (int)((int64_t)(p - p / i) * INV[p % i] % p);
}

#define MAX_D_LOC 10
#define MAX_DIM 90
#define MAX_COLS (MAX_DIM * MAX_D_LOC)

static int R_prev[MAX_D_LOC][MAX_DIM][MAX_DIM];
static int R_cur[MAX_D_LOC][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS], row_buf[MAX_COLS];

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
'''

c_path = os.path.join(WORKDIR, "hilb_D.c")
so_path = os.path.join(WORKDIR, "hilb_D.so")
with open(c_path, "w") as f:
    f.write(C_HILB)
subprocess.run(["gcc", "-O3", "-march=native", "-shared", "-fPIC", c_path, "-o", so_path], check=True)
lib = ctypes.CDLL(so_path)


def hilbert_open_fast(D, R_mat, maxL=35, max_dim=75):
    r = len(R_mat)
    if r == 0:
        return -2, [1, D]
    flat = (R_mat % P).astype(np.int32).ravel()
    dims = (ctypes.c_int * (maxL + 2))()
    res = lib.hilbert_open_D(D, r, flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), maxL, max_dim, dims)
    if res > 0:
        return res, [dims[k] for k in range(res + 1)]
    return res, [dims[k] for k in range(min(maxL + 1, 12))]


def rref_mod(mat):
    if len(mat) == 0:
        return np.zeros((0, mat.shape[1] if hasattr(mat, 'shape') and len(mat.shape) == 2 else 0), dtype=np.int64), 0
    M = (np.array(mat, dtype=np.int64) % P).copy()
    nrow, ncol = M.shape
    rk = 0
    for c in range(ncol):
        if rk >= nrow:
            break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0:
            continue
        f = rk + int(nz[0])
        if f != rk:
            M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV[int(M[rk, c])]) % P
        col_vals = M[:, c].copy()
        col_vals[rk] = 0
        rows_to_elim = np.nonzero(col_vals)[0]
        if len(rows_to_elim) > 0:
            M[rows_to_elim] = (M[rows_to_elim] - col_vals[rows_to_elim, None] * M[rk][None, :]) % P
        rk += 1
    return M[:rk], rk


def nullspace_mod(mat):
    M = (np.array(mat, dtype=np.int64) % P).copy()
    nrow, ncol = M.shape
    pivs = []
    is_piv = [False] * ncol
    rk = 0
    for c in range(ncol):
        if rk >= nrow:
            break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0:
            continue
        f = rk + int(nz[0])
        if f != rk:
            M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV[int(M[rk, c])]) % P
        col_vals = M[:, c].copy()
        col_vals[rk] = 0
        rows_to_elim = np.nonzero(col_vals)[0]
        if len(rows_to_elim) > 0:
            M[rows_to_elim] = (M[rows_to_elim] - col_vals[rows_to_elim, None] * M[rk][None, :]) % P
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
                    v[pc] = (P - M[r_idx, c]) % P
            basis.append(v)
    return np.array(basis, dtype=np.int64) if basis else np.zeros((0, ncol), dtype=np.int64)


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
                            if c:
                                row[base + (a * 3 + b) * stride_hi] = c
                    rows.append(row)
    return nullspace_mod(np.array(rows, dtype=np.int64))


def same_row_slice_spaces(basis, L):
    """
    Returns the EXACT list of DISTINCT row-wise slice-map subspaces M_r <= Hom(F_p^D, F_p^3)
    for r = 0, ..., L-1! (NO cross-row mixing!)
    """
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
                for a in range(3):
                    M[a] = basis[:, base + a * stride]
                if np.any(M):
                    maps.append(M.ravel())
        if not maps:
            per_row_rks.append(0)
            continue
        Mr, rk = rref_mod(np.array(maps, dtype=np.int64))
        per_row_rks.append(rk)
        key = tuple(Mr.ravel().tolist())
        if key not in distinct:
            distinct[key] = [Mr[k].reshape(3, D) for k in range(rk)]
    return list(distinct.values()), per_row_rks


def compute_induced_map_for_u(u_vec, row_spaces, D):
    """Exact SAME-ROW induced subspace sum_r (M_r^T x M_r^T)(u) <= F_p^{D^2}!"""
    U = u_vec.reshape(3, 3) % P
    rows = []
    for S_list in row_spaces:
        for Si in S_list:
            SU = (Si.T @ U) % P
            for Sj in S_list:
                W = (SU @ Sj) % P
                if np.any(W):
                    rows.append(W.ravel())
    if not rows:
        return np.zeros((0, D * D), dtype=np.int64), 0
    return rref_mod(np.array(rows, dtype=np.int64))


def main():
    t0 = time.time()
    rng = np.random.default_rng(202612271735)
    print("=== Wave-3 Probe 2: EXACT SAME-ROW 2D Column-Reduction Amplification (d=3) ===", flush=True)

    # 1. Curated quantum + boundary-coupled constant-D (D=4,5,6) vertical interactions h_V!
    curated_K = [
        ("2part_sym_1_1_1",     [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0]]),
        ("2part_anti_1_1_m1",   [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,P-1,0]]),
        ("2part_twist_1_m1_1",  [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, P-1,0,0], [0,0,0, 0,0,1, 0,1,0]]),
        ("2part_twist_1_2_1",   [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 2,0,0], [0,0,0, 0,0,1, 0,1,0]]),
        ("2part_twist_1_2_m1",  [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 2,0,0], [0,0,0, 0,0,1, 0,P-1,0]]),
        ("W_plus_22",           [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1], [0,0,1, 0,0,0, 1,0,0]]),
        ("2cyc_entry",          [[0,1,0, 0,0,0, 0,0,0], [0,0,0, 1,0,0, 0,0,0], [0,0,0, 0,0,0, 1,0,0], [0,0,0, 0,0,0, 0,1,0]]),
        ("W3_plus_bdry",        [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 0,0,0], [0,0,0, 0,0,0, 1,0,0]]),
        ("W4_jordan",           [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,1,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0]]),
        ("Sym_minus_11_22",     [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0], [0,0,0, 0,1,0, 0,0,1]]),
        ("two_fat_sym",         [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1], [0,0,0, 0,0,1, 0,1,0]]),
        ("two_fat_anti",        [[1,0,0, 0,0,0, 0,0,0], [0,1,0, P-1,0,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1], [0,0,0, 0,0,1, 0,1,0]]),
        ("two_fat_twist",       [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 2,0,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1], [0,0,0, 0,0,1, 0,3,0]]),
        ("two_fat_rot",         [[1,0,0, 0,0,0, 0,0,0], [0,1,1, 1,0,0, 1,0,0], [0,0,0, 0,0,0, 0,0,1], [0,0,1, 0,0,1, 1,1,0]]),
        ("jet4_sym",            [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,1,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0]]),
        ("fat3_plus_pt",        [[1,0,0, 0,0,0, 0,0,0], [0,1,0, 1,0,0, 0,0,0], [0,0,0, 0,1,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1]]),
    ]
    good_V = []
    seen_V = set()

    def try_add_V(name, R_V):
        R_V, rk_act = rref_mod(R_V)
        if rk_act < 3 or rk_act > 6:
            return
        key = tuple(R_V.ravel().tolist())
        if key in seen_V:
            return
        seen_V.add(key)
        Lo, dims = hilbert_open_fast(3, R_V, maxL=10, max_dim=16)
        if Lo == -1 and len(dims) >= 10 and 4 <= dims[9] <= 7 and dims[3] == dims[9]:
            D = dims[9]
            B4 = ground_basis_1d(R_V, 4)
            rs4, rks4 = same_row_slice_spaces(B4, 4)
            # Check total same-row complexity (sum of squared row slice ranks!)
            cost4 = sum(r * r for r in set(rks4)) * len(rs4)
            if len(rs4) <= 6 and max(rks4) <= D + 2:
                B5 = ground_basis_1d(R_V, 5)
                rs5, rks5 = same_row_slice_spaces(B5, 5)
                # Note: bases B4 and B5 might differ by GL(D), so check structural match:
                # number of distinct row spaces and multiset of row ranks stabilized!
                if len(rs4) == len(rs5) and max(rks4) == max(rks5):
                    good_V.append((name, D, rs5, rks5, R_V))
                    print(f"  [V] {name:20s}: rkV={rk_act} D={D} #row_spaces={len(rs5)} row_rks={rks5}", flush=True)

    for name, K_rows in curated_K:
        R_V = nullspace_mod(np.array(K_rows, dtype=np.int64))
        try_add_V(name, R_V)

    # 2. Mine random sparse rank-4, rank-5 vertical h_V with constant D in {4, 5, 6, 7}!
    for trial in range(15000):
        if len(good_V) >= 45:
            break
        rkV = int(rng.choice([4, 5, 5, 6]))
        R_V = np.zeros((rkV, 9), dtype=np.int64)
        for ri in range(rkV):
            nt = int(rng.integers(1, 4))
            for _ in range(nt):
                R_V[ri, int(rng.integers(0, 9))] = int(rng.choice([1, P - 1, 2, P - 2]))
        try_add_V(f"rand_{trial}", R_V)

    print(f"\nCollected {len(good_V)} clean same-row vertical h_V ({time.time()-t0:.1f}s). Searching h_H...", flush=True)

    global_best = 0
    best_hits = []
    for idx, (name, D, row_spaces, rks5, R_V) in enumerate(good_V):
        if time.time() - t0 > 65:
            print("[Time guard reached, stopping search cleanly]", flush=True)
            break
        # Precompute candidate generators u in F_p^9 (rank-1 from low-orbit vectors + sparse 2-term + random 3-term)
        all_S = [S for S_list in row_spaces for S in S_list]
        # Find low-orbit vectors a in F_p^3
        cand_vecs = [
            [1,0,0], [0,1,0], [0,0,1],
            [1,1,0], [1,P-1,0], [1,0,1], [1,0,P-1], [0,1,1], [0,1,P-1], [1,1,1]
        ]
        for S in all_S[:12]:
            for v in nullspace_mod(S.T):
                cand_vecs.append(v.tolist())
        # Deduplicate projectively
        uniq_v = []
        vseen = set()
        for v in cand_vecs:
            a = np.array(v, dtype=np.int64) % P
            nz = np.nonzero(a)[0]
            if len(nz) == 0:
                continue
            a = (a * INV[int(a[nz[0]])]) % P
            k = tuple(a.tolist())
            if k not in vseen:
                vseen.add(k)
                uniq_v.append(a)

        cand_u = []
        # Rank-1 pairs
        for a in uniq_v[:12]:
            for b in uniq_v[:12]:
                u = np.outer(a, b).ravel() % P
                Re, rke = compute_induced_map_for_u(u, row_spaces, D)
                if 1 <= rke <= D * D - 3:
                    cand_u.append((rke, u, Re))
        # Sparse 2-term & 3-term
        for i in range(9):
            for j in range(i + 1, 9):
                for sgn in (1, P - 1):
                    u = np.zeros(9, dtype=np.int64)
                    u[i] = 1; u[j] = sgn
                    Re, rke = compute_induced_map_for_u(u, row_spaces, D)
                    if 1 <= rke <= D * D - 3:
                        cand_u.append((rke, u, Re))
        # Also 40 random 3-term sparse vectors
        for _ in range(40):
            u = np.zeros(9, dtype=np.int64)
            cols = rng.choice(9, size=3, replace=False)
            for c in cols:
                u[c] = int(rng.choice([1, P - 1, 2, P - 2]))
            Re, rke = compute_induced_map_for_u(u, row_spaces, D)
            if 1 <= rke <= D * D - 3:
                cand_u.append((rke, u, Re))

        if not cand_u:
            continue
        # Deduplicate by induced R_eff subspace & sort by induced rank!
        cand_u.sort(key=lambda x: x[0])
        pool = []
        pseen = set()
        for rke, u, Re in cand_u:
            k = tuple(Re.ravel().tolist())
            if k not in pseen:
                pseen.add(k)
                pool.append((rke, u, Re))
            if len(pool) >= 60:
                break

        lo_crit = (D * D) // 4 + 1
        hi_crit = D * D - 2
        best_here = 0
        best_info = None

        # Test combinations of 1, 2, 3 generators (plus random general 2/3-row R_H!)
        for trial in range(500):
            k_pick = int(rng.choice([1, 2, 2, 3, 3]))
            if k_pick > len(pool):
                k_pick = len(pool)
            picks = rng.choice(len(pool), size=k_pick, replace=False)
            R_H_rows = [pool[pi][1] for pi in picks]
            Re_stack = np.vstack([pool[pi][2] for pi in picks])
            R_eff, rk_eff = rref_mod(Re_stack)
            if rk_eff < lo_crit or rk_eff > hi_crit:
                continue
            Leff, deff = hilbert_open_fast(D, R_eff, maxL=32, max_dim=70)
            if Leff > 0:
                if Leff > best_here:
                    LH = -1
                    if k_pick >= 3:
                        LH, _ = hilbert_open_fast(3, np.array(R_H_rows, dtype=np.int64), maxL=22, max_dim=65)
                    best_here = Leff
                    best_info = (k_pick, LH, rk_eff, deff, R_H_rows)
                if Leff >= 11:
                    LH = -1 if k_pick <= 2 else hilbert_open_fast(3, np.array(R_H_rows, dtype=np.int64), maxL=22, max_dim=65)[0]
                    print(f"  *** 2D HIT! V={name} (D={D}, #rs={len(row_spaces)}) rkH={k_pick} (L_1D_H={LH}) rk_eff={rk_eff} -> L_2D={Leff} dims={deff}", flush=True)
                    if Leff >= 14:
                        best_hits.append((Leff, name, D, LH, rk_eff, deff, R_V.tolist(), [r.tolist() for r in R_H_rows]))
                        print(f"      R_V = {R_V.tolist()}", flush=True)
                        print(f"      R_H = {[r.tolist() for r in R_H_rows]}", flush=True)

        if best_here > global_best:
            global_best = best_here
        if best_here >= 6:
            print(f"  V#{idx:2d} {name:18s} (D={D}, rks={rks5}): pool={len(pool)} best_L_2D={best_here} info={best_info[:4] if best_info else None}", flush=True)

    print(f"\n[SUMMARY] Global best same-row 2D death = {global_best} (total {time.time()-t0:.1f}s)", flush=True)
    print(f"High hits (L>=14): {len(best_hits)}", flush=True)


if __name__ == "__main__":
    main()
