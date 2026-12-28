#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — 10-second Surgical Proof-Completion Check:
  1. B-H2 FINAL NAIL: Test whether ANY 3-dim V <= M_3(F_p) with no common left kernel
     and dim(so_3 * V) <= 5 exists besides V = F^3 (x) r^T (and check if any non-rank-1 V works!).
  2. B-H1 FINAL NAIL: Compute exact 4x4 matrices rho(0), rho(1), rho(2) and vector w = [z^2]
     for the fp=False Bijective-L_z(R) g_3(K)=7 examples from task-154!
"""
import random, time
import numpy as np

def rowspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    if A.size == 0: return np.zeros((0, A.shape[1]), dtype=np.int64)
    m, n = A.shape; r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m: break
    return A[:r]

def nullspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0: return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c); r += 1
        if r == m: break
    free = [c for c in range(n) if c not in set(pivs)]
    if not free: return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def main():
    t0 = time.time()
    rng = random.Random(2026)

    # 1. Test dim(so_3 * V) <= 5 for 3-dim V <= M_3 with no common left kernel!
    print("=== 1. CLASSIFYING 3-DIM V <= M_3 WITH NO COMMON LEFT KERNEL & dim(so_3 * V) <= 5 ===", flush=True)
    for p in [3, 5, 7]:
        J0 = np.array([[0,0,0],[0,0,-1],[0,1,0]], dtype=np.int64) % p
        J1 = np.array([[0,0,1],[0,0,0],[-1,0,0]], dtype=np.int64) % p
        J2 = np.array([[0,-1,0],[1,0,0],[0,0,0]], dtype=np.int64) % p
        Js = [J0, J1, J2]

        def eval_V(V):
            # V: (3, 9)
            if rowspace_mod(V, p).shape[0] < 3: return 99, True, True
            V3 = V.reshape(3, 3, 3)
            # Check common left kernel: u^T B = 0 for all B in V <=> u in left kernel of [B0 | B1 | B2] (3 x 9)
            M_left = np.hstack([V3[0], V3[1], V3[2]]) % p
            has_lker = (rowspace_mod(M_left, p).shape[0] < 3)
            # Check if V = F^3 (x) r^T (all rows of all B in V span dim <= 1!)
            rows_all = V.reshape(9, 3)
            is_common_row = (rowspace_mod(rows_all, p).shape[0] <= 1)
            # Compute dim(so_3 * V)
            prods = [(J @ V3[i] % p).reshape(9) for J in Js for i in range(3)]
            d_prod = rowspace_mod(np.array(prods, dtype=np.int64), p).shape[0]
            return d_prod, has_lker, is_common_row

        # Explicit tests:
        # (a) V = so_3 itself!
        V_so3 = np.array([J0.reshape(9), J1.reshape(9), J2.reshape(9)], dtype=np.int64)
        print(f"  F_{p} V = so_3: dim(so_3*V), has_lker, common_row = {eval_V(V_so3)}", flush=True)
        # (b) V = span{I, diag(1,1,0), E_01}?
        # (c) SA specifically hunting for dim(so_3 * V) <= 5 with has_lker=False AND is_common_row=False!
        hits = []
        seen = set()
        for rs in range(600):
            V = np.array([[rng.randrange(p) if rng.randrange(3)==0 else 0 for _ in range(9)] for _ in range(3)], dtype=np.int64)
            if rowspace_mod(V, p).shape[0] < 3: continue
            cur_d, cur_lk, cur_cr = eval_V(V)
            cur_sc = (100 - cur_d * 10) - (50 if cur_lk else 0) - (50 if cur_cr else 0)
            for _ in range(80):
                V2 = V.copy()
                V2[rng.randrange(3), rng.randrange(9)] = 0 if rng.randrange(3)==0 else rng.randrange(1, p)
                d2, lk2, cr2 = eval_V(V2)
                if d2 == 99: continue
                if d2 <= 5 and not lk2 and not cr2:
                    key = tuple(rowspace_mod(V2, p).flatten().tolist())
                    if key not in seen:
                        seen.add(key)
                        # Check max rank in V2 & dim(all rows) & dim(all cols)
                        r_dim = rowspace_mod(V2.reshape(9, 3), p).shape[0]
                        c_dim = rowspace_mod(V2.reshape(3, 3, 3).transpose(0,2,1).reshape(9, 3), p).shape[0]
                        # Check if det(V2) == 0
                        hits.append((d2, r_dim, c_dim, rowspace_mod(V2, p).tolist()))
                sc2 = (100 - d2 * 10) - (50 if lk2 else 0) - (50 if cr2 else 0)
                if sc2 >= cur_sc or rng.random() < 0.08:
                    V, cur_sc = V2, sc2
        print(f"  F_{p} SA non-trivial (has_lker=F, common_row=F, dim(so_3*V)<=5): found {len(hits)}", flush=True)
        for h in hits[:4]:
            print(f"    dim(so_3*V)={h[0]} row_span={h[1]} col_span={h[2]} V={h[3]}", flush=True)

    # 2. Compute exact 4x4 rho(0), rho(1), rho(2) and w=[z^2] for 3 fp=False Bijective-L_z(R) examples!
    print("\n=== 2. EXACT 4x4 RHO(a) & w ANATOMY OF fp=False BIJECTIVE-L_z(R) EXAMPLES ===", flush=True)
    examples = [
        ("F_5 Ex1 (H=[1,3,5,7,10,15,...])", 5, [[1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,4,0],[0,0,0,0,0,1,0,3,3]]),
        ("F_3 Ex3 (H=[1,3,5,7,9,11,...])", 3, [[1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0],[0,0,0,0,1,1,0,1,0],[0,0,0,0,0,0,0,0,1]]),
        ("F_3 Ex2 (H=[1,3,5,7,10,15,...])", 3, [[1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,2],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,1,1]]),
    ]
    for name, p, R_list in examples:
        R = np.array(R_list, dtype=np.int64) % p
        K = nullspace_mod(R, p) # 5x9 relations of A^!
        # Build A_2^! (dim 4) and A_3^! (dim 4) with right & left mult!
        # Basis of A_2^! = 4 non-pivot columns of K!
        K_rref = rowspace_mod(K, p)
        pivs = [int(np.nonzero(K_rref[i])[0][0]) for i in range(5)]
        free = [c for c in range(9) if c not in set(pivs)] # 4 basis words of A_2^!
        # Express any 9-vec in A_2^! coords (shape (9, 4)):
        P2 = np.zeros((9, 4), dtype=np.int64)
        for j, fc in enumerate(free): P2[fc, j] = 1
        for ri, pc in enumerate(pivs): P2[pc] = (-K_rref[ri, free]) % p
        # Build A_3^! (relations: K(x)V and V(x)K in 27-dim)
        rel3 = []
        for k_row in K:
            for c in range(3):
                v = np.zeros(27, dtype=np.int64)
                for ab in range(9): v[ab*3 + c] = (v[ab*3 + c] + k_row[ab]) % p
                rel3.append(v)
                v2 = np.zeros(27, dtype=np.int64)
                for ab in range(9): v2[c*9 + ab] = (v2[c*9 + ab] + k_row[ab]) % p
                rel3.append(v2)
        R3_rref = rowspace_mod(np.array(rel3, dtype=np.int64), p)
        pivs3 = [int(np.nonzero(R3_rref[i])[0][0]) for i in range(R3_rref.shape[0])]
        free3 = [c for c in range(27) if c not in set(pivs3)] # len 4!
        P3 = np.zeros((27, len(free3)), dtype=np.int64)
        for j, fc in enumerate(free3): P3[fc, j] = 1
        for ri, pc in enumerate(pivs3): P3[pc] = (-R3_rref[ri, free3]) % p
        # Find z in F_p^3 where L_z : A_2^! -> A_3^! is invertible!
        Lz_mats = []
        for a in range(3):
            M = np.zeros((4, 4), dtype=np.int64) # col j = a * basis_j
            for j, fc in enumerate(free): M[:, j] = P3[a * 9 + fc]
            Lz_mats.append(M)
        Rz_mats = []
        for c in range(3):
            M = np.zeros((4, 4), dtype=np.int64) # col j = basis_j * c
            for j, fc in enumerate(free): M[:, j] = P3[fc * 3 + c]
            Rz_mats.append(M)
        # Pick z with det(Lz) != 0
        z_good = None
        for z in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(1,2,0),(1,0,2)]:
            Lz = (z[0]*Lz_mats[0] + z[1]*Lz_mats[1] + z[2]*Lz_mats[2]) % p
            if rowspace_mod(Lz, p).shape[0] == 4:
                z_good = z; Lz_good = Lz; break
        if z_good is None:
            print(f"  {name}: no simple F_p z invertible for L_z", flush=True); continue
        # Invert Lz_good mod p
        aug = np.hstack([Lz_good, np.eye(4, dtype=np.int64)]) % p
        aug_r = rowspace_mod(aug, p)
        Lz_inv = aug_r[:, 4:] % p
        rhos = [(Lz_inv @ Rz_mats[a]) % p for a in range(3)]
        # w = [z (x) z] in A_2^!
        zz = np.zeros(9, dtype=np.int64)
        for a in range(3):
            for b in range(3): zz[a*3 + b] = (z_good[a] * z_good[b]) % p
        w = (zz @ P2) % p
        W3 = np.array([(rhos[a] @ w) % p for a in range(3)], dtype=np.int64)
        rk_W3 = rowspace_mod(W3, p).shape[0]
        # Compute ranks of rho(0), rho(1), rho(2) and check if rhos share an invariant subspace!
        rks = [rowspace_mod(rhos[a], p).shape[0] for a in range(3)]
        # Also check rank of each rho(a) restricted to W3:
        print(f"  {name}: z={z_good}, dim(span rho_a w)={rk_W3}, ranks(rho_a)={rks}, w={w.tolist()}", flush=True)
        # Check if any linear combination sum c_a rho_a has rank <= 1 or vanishes on a vector in W3!
        for a in range(3):
            print(f"    rho({a}) = {rhos[a].tolist()}", flush=True)

    print(f"\n[done] Finished in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
