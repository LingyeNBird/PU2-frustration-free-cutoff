#!/usr/bin/env python3
"""
Route A — Target A2 (v7): Exact 2D Square-Lattice Column-Reduction Amplification Engine (d = 3)
Targeting 2D square-lattice qutrit (h_H, h_V) beating Wakaura's 17 x 17!

Key Math:
  Let h_V be a 1D-infinite vertical qutrit interaction whose column ground space G_L(h_V) has
  constant dimension D in {4, 5, 6, 7, 8} for all L >= L_0, with stabilized slice-map space
  M = span{ S_k : C^D -> C^3 } (dim = rk_M).
  Then on an L x L square lattice, G_{L x L}^{2D}(h_H, h_V) == G_L^{1D,open}(R_eff) (local dim D!),
  where R_eff = span{ (S_i^T x S_j^T) u : u in R_H } <= C^D x C^D!
  Crucially, for a rank-1 relation u = a x b in R_H,
    dim span{ (S_i^T a) x (S_j^T b) } = dim(M^T a) * dim(M^T b)!
  By selecting low-orbit vectors a, b in C^3 (and general combinations in R_H of rank 1, 2, or 3),
  we tune rk_eff directly into the critical window [D^2/4 + 1, D^2/2 + 2] for D = 4, 5, 6!
"""
import os
import sys
import time
import numpy as np

P = 101
INV = [0] * P
INV[1] = 1
for _i in range(2, P):
    INV[_i] = (P - (P // _i) * INV[P % _i] % P) % P


def rref_mod(mat):
    if mat.shape[0] == 0:
        return mat, 0
    M = (mat % P).astype(np.int64, copy=True)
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
    M = (mat % P).astype(np.int64, copy=True)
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


def hilbert_open_mod(d, R_mat, maxL=35, max_dim=72):
    r = len(R_mat)
    dims = [1, d]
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
                        c = int(vec[a * d + b]) % P
                        if c:
                            row[b::d] = (row[b::d] + c * ma_u) % P
                nz = np.nonzero(row)[0]
                if len(nz) == 0:
                    continue
                for col in range(int(nz[0]), n):
                    val = int(row[col])
                    if not val:
                        continue
                    if col in pivs:
                        row[col:] = (row[col:] - val * pivs[col][col:]) % P
                    else:
                        pivs[col] = (row * INV[val]) % P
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
                    prow[other + 1:] = (prow[other + 1:] - f * pivs[other][other + 1:]) % P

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
                            R_cur[c, i, np_map[k]] = (P - v) % P
        R_prev = R_cur
    return -1, dims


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


def slice_maps_space(basis, L):
    D = basis.shape[0]
    maps = []
    for r in range(L):
        stride = 3 ** (L - 1 - r)
        for pre in range(3 ** r):
            for suf in range(stride):
                base = pre * (3 * stride) + suf
                M = np.zeros((3, D), dtype=np.int64)
                for a in range(3):
                    M[a] = basis[:, base + a * stride]
                if np.any(M):
                    maps.append(M.ravel())
    if not maps:
        return np.zeros((0, 3 * D), dtype=np.int64), 0
    return rref_mod(np.array(maps, dtype=np.int64))


def find_low_orbit_vectors(S_mats, D):
    """Find vectors a in F_p^3 with minimal dim(span{ S_i^T a })!"""
    # Test all basis & sparse vectors + random vectors in P^2(F_p)
    out = []
    vecs = [
        [1, 0, 0], [0, 1, 0], [0, 0, 1],
        [1, 1, 0], [1, P - 1, 0], [1, 0, 1], [1, 0, P - 1], [0, 1, 1], [0, 1, P - 1],
        [1, 1, 1], [1, 1, P - 1], [1, P - 1, 1], [P - 1, 1, 1],
    ]
    # Also find exact kernel vectors of each S_i^T (which give dim <= len(S)-1!)
    for S in S_mats:
        ns = nullspace_mod(S.T)
        for v in ns:
            vecs.append(v.tolist())
    # Deduplicate projectively
    seen = set()
    for v in vecs:
        arr = np.array(v, dtype=np.int64) % P
        nz = np.nonzero(arr)[0]
        if len(nz) == 0:
            continue
        arr = (arr * INV[int(arr[nz[0]])]) % P
        key = tuple(arr.tolist())
        if key in seen:
            continue
        seen.add(key)
        imgs = np.array([(S.T @ arr) % P for S in S_mats], dtype=np.int64)
        _, rk = rref_mod(imgs)
        out.append((rk, arr))
    out.sort(key=lambda x: x[0])
    return out


def main():
    rng = np.random.default_rng(202612271240)
    print("=== Hunting Constant-D (D=4,5,6) Vertical h_V with LOW Slice Rank & Low-Orbit Horizontal h_H ===", flush=True)

    good_V = []
    seen_V = set()
    for trial in range(12000):
        rkV = int(rng.choice([4, 5, 6]))
        R_V = np.zeros((rkV, 9), dtype=np.int64)
        for ri in range(rkV):
            nt = int(rng.integers(1, 4))
            for _ in range(nt):
                R_V[ri, int(rng.integers(0, 9))] = int(rng.choice([1, P - 1, 2, P - 2]))
        R_V, rk_act = rref_mod(R_V)
        if rk_act < 4:
            continue
        key = tuple(R_V.ravel().tolist())
        if key in seen_V:
            continue
        seen_V.add(key)
        Lo, dims = hilbert_open_mod(3, R_V, maxL=9, max_dim=12)
        if Lo == -1 and 4 <= dims[9] <= 6 and dims[3] == dims[9]:
            D = dims[9]
            B4 = ground_basis_1d(R_V, 4)
            M4, rk4 = slice_maps_space(B4, 4)
            if rk4 <= D + 3:
                B5 = ground_basis_1d(R_V, 5)
                M5, rk5 = slice_maps_space(B5, 5)
                if rk4 == rk5:
                    good_V.append((D, rk5, R_V, M5))
                    print(f"  [V FOUND] #{len(good_V):2d}: rkV={rk_act} D={D} slice_rk={rk5} dims={dims[:7]}", flush=True)
                    if len(good_V) >= 40:
                        break

    print(f"\nCollected {len(good_V)} low-slice-rank constant-D vertical h_V! Now testing targeted h_H...", flush=True)
    global_best = 0
    for idx, (D, rkM, R_V, M5) in enumerate(good_V):
        S_mats = [M5[k].reshape(3, D) for k in range(rkM)]
        orbits = find_low_orbit_vectors(S_mats, D)
        min_orbs = [o[0] for o in orbits[:6]]

        # Build candidate generators u in F_p^9 (both rank-1 a x b from low-orbit vectors AND sparse rank-2/3!)
        # For each generator u, precompute its induced subspace in F_p^{D^2}!
        cand_u = []
        # 1) Rank-1 u = a x b with low orbit dims
        top_vecs = [o[1] for o in orbits[:10]]
        for a in top_vecs:
            for b in top_vecs:
                u = np.outer(a, b).ravel() % P
                U = u.reshape(3, 3)
                rows = []
                for Si in S_mats:
                    SU = (Si.T @ U) % P
                    for Sj in S_mats:
                        W = (SU @ Sj) % P
                        if np.any(W):
                            rows.append(W.ravel())
                if rows:
                    Re, rke = rref_mod(np.array(rows, dtype=np.int64))
                    if 1 <= rke <= D * D - 4:
                        cand_u.append((rke, u, Re))
        # 2) Sparse 2-term u = e_i +/- e_j
        for i in range(9):
            for j in range(i + 1, 9):
                for sgn in (1, P - 1):
                    u = np.zeros(9, dtype=np.int64)
                    u[i] = 1
                    u[j] = sgn
                    U = u.reshape(3, 3)
                    rows = []
                    for Si in S_mats:
                        SU = (Si.T @ U) % P
                        for Sj in S_mats:
                            W = (SU @ Sj) % P
                            if np.any(W):
                                rows.append(W.ravel())
                    if rows:
                        Re, rke = rref_mod(np.array(rows, dtype=np.int64))
                        if 1 <= rke <= D * D - 4:
                            cand_u.append((rke, u, Re))

        if not cand_u:
            continue

        # Sort by smallest induced rank and test combinations of 1, 2, or 3 generators for R_H!
        cand_u.sort(key=lambda x: x[0])
        # Keep up to 40 diverse smallest-induced-rank generators
        pool = cand_u[:40]
        best_here = 0
        best_info = None
        lo_crit = (D * D) // 4 + 1
        hi_crit = D * D - 3

        for trial in range(400):
            k_pick = int(rng.choice([1, 2, 2, 3]))
            if k_pick > len(pool):
                k_pick = len(pool)
            picks = rng.choice(len(pool), size=k_pick, replace=False)
            R_H_rows = [pool[pi][1] for pi in picks]
            # Verify h_H is 1D-infinite (if k_pick == 3; for k_pick <= 2 it's ALWAYS 1D-infinite for d=3!)
            Re_stack = np.vstack([pool[pi][2] for pi in picks])
            R_eff, rk_eff = rref_mod(Re_stack)
            if rk_eff < lo_crit or rk_eff > hi_crit:
                continue
            Leff, deff = hilbert_open_mod(D, R_eff, maxL=30, max_dim=48)
            if Leff > 0:
                if Leff > best_here:
                    # If k_pick == 3, check if h_H itself is 1D-infinite!
                    LH = -1
                    if k_pick >= 3:
                        LH, _ = hilbert_open_mod(3, np.array(R_H_rows, dtype=np.int64), maxL=22, max_dim=50)
                    best_here = Leff
                    best_info = (k_pick, LH, rk_eff, deff, R_H_rows)
                if Leff >= 10:
                    LH = -1 if k_pick <= 2 else hilbert_open_mod(3, np.array(R_H_rows, dtype=np.int64), maxL=22, max_dim=50)[0]
                    print(f"  *** HIT! V#{idx} (D={D}, slice_rk={rkM}) rkH={k_pick} (L_1D_H={LH}) rk_eff={rk_eff} -> L_2D={Leff} dims={deff}", flush=True)
                    if Leff >= 15:
                        print(f"      R_V = {R_V.tolist()}", flush=True)
                        print(f"      R_H = {[r.tolist() for r in R_H_rows]}", flush=True)
        if best_here > global_best:
            global_best = best_here
        if best_here >= 5:
            print(f"  V#{idx:2d} (D={D}, slice_rk={rkM}, min_orbs={min_orbs}): pool={len(pool)} best_L_2D={best_here} info={best_info[:4] if best_info else None}", flush=True)

    print(f"\n[SUMMARY] Global best 2D effective death = {global_best}", flush=True)


if __name__ == "__main__":
    main()
