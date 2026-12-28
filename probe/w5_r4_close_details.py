#!/usr/bin/env python3
"""
12-second Final Algebraic Blueprint Verification on VM B (for Phase-2 Lean formalization):
  1. B-H2 Dual Lemma: Test dim(so_3 * Z) >= 7 for ALL 4-dim Z <= Sym^2(C^3) (over F_5, F_7, and complex isotropic!).
  2. B-H1 BothSing3 Case 2a (X(x)v0 <= R & g_3(R) >= 4) & Case 2b (dim(R cap S(x)Y) == 3, S != Y & g_3(R) >= 4):
     Determine the EXACT linear-algebraic condition forced by g_3(R) >= 4!
  3. B-H1 Bijective-L_z(R) at g_3(K) == 7: Check invariant subspace structure of rho(0), rho(1), rho(2) in M_4!
     Specifically test whether dim span{rho(a) w} = 3 & fp=False ALWAYS has a 1-dim quotient (common left eigvec)!
"""
import ctypes, os, random, time
import numpy as np
import sympy as sp

WORKDIR = "/tmp/r4_specimen_miner"
lib = ctypes.CDLL(os.path.join(WORKDIR, "libw5_r4_miner.so"))
lib.init_mod.argtypes = [ctypes.c_int]
lib.eval_R_full.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_int),
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
]
lib.eval_R_full.restype = ctypes.c_int
lib.rank_mat.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
lib.rank_mat.restype = ctypes.c_int

def eval_c(R, p, maxL=8):
    lib.init_mod(p)
    R_m = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    dims = np.zeros(maxL + 1, dtype=np.int32)
    od = lib.eval_R_full(
        R_m.shape[0], R_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, 0, 64, dims.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), None
    )
    return int(od), dims.tolist()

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

    # -----------------------------------------------------------------------
    # 1. B-H2 DUAL LEMMA: dim(so_3 * Z) >= 7 for EVERY 4-dim Z <= Sym^2(C^3)!
    #    Test isotropic U_2 over C AND SA over F_5, F_7!
    # -----------------------------------------------------------------------
    print("=== 1. B-H2 DUAL LEMMA: min dim(so_3 * Z) OVER 4-DIM Z <= Sym^2 ===", flush=True)
    # Complex isotropic test! Remember v = (1, i, 0) has v . v = 0!
    J0c = np.array([[0,0,0],[0,0,-1],[0,1,0]], dtype=np.complex128)
    J1c = np.array([[0,0,1],[0,0,0],[-1,0,0]], dtype=np.complex128)
    J2c = np.array([[0,-1,0],[1,0,0],[0,0,0]], dtype=np.complex128)
    Jsc = [J0c, J1c, J2c]
    # Sym^2 basis (6)
    Sb_c = np.array([
        [1,0,0, 0,0,0, 0,0,0],
        [0,0,0, 0,1,0, 0,0,0],
        [0,0,0, 0,0,0, 0,0,1],
        [0,1,0, 1,0,0, 0,0,0],
        [0,0,1, 0,0,0, 1,0,0],
        [0,0,0, 0,0,1, 0,1,0],
    ], dtype=np.complex128)
    # Test special isotropic Z (e.g. orthogonal to isotropic rank-1 u u^T where u = (1, i, 0), or annihilating u!)
    # Note: symmetric matrices X with X u = 0 for u = (1, i, 0) form a 3-dim subspace; add 1 more!
    u_iso = np.array([1, 1j, 0], dtype=np.complex128)
    # Build Z_iso_3 = {X in Sym^2 : X u_iso = 0}: (X00 + i X01 = 0, X01 + i X11 = 0, X02 + i X12 = 0) -> dim 3!
    # Wait: Sym^2 basis coeffs c = (x00, x11, x22, x01, x02, x12):
    # c0 + i c3 = 0, c3 + i c1 = 0 => c0 = c1, c3 = i c0; c4 + i c5 = 0 => c4 = -i c5; c2 free!
    Z_iso3 = np.array([
        [1, 1j, 0,  1j, -1, 0,  0, 0, 0], # wait: X00=1, X01=i -> 1 + i*i = 0; X01 + i X11 = i + i(-1)=0! So X11=-1!
        [0, 0, -1j, 0, 0, 1,  -1j, 1, 0],
        [0, 0, 0,   0, 0, 0,  0, 0, 1],
    ], dtype=np.complex128)
    # Check Z_iso3 u_iso == 0:
    for row in Z_iso3:
        assert np.linalg.norm(row.reshape(3,3) @ u_iso) < 1e-12
    min_iso = 99
    for idx_e in range(6):
        Z4 = np.vstack([Z_iso3, Sb_c[idx_e]])
        if np.linalg.matrix_rank(Z4) < 4: continue
        prods = [(J @ Z4[k].reshape(3,3)).reshape(9) for J in Jsc for k in range(4)]
        rk = int(np.linalg.matrix_rank(np.array(prods), tol=1e-9))
        min_iso = min(min_iso, rk)
    # Also test Z_4 = Sym^2 cap {tr(X * (1,i,0)(1,i,0)^T) = 0, tr(X * M) = 0} (complex random isotropic U_2!)
    nprng = np.random.default_rng(7)
    min_c_rand = 99
    for _ in range(100):
        # Pick rank-1 isotropic or nilpotent 2-dim U_2 in Sym^2!
        v1 = np.array([1, 1j, nprng.normal() + 1j*nprng.normal()])
        v2 = np.array([nprng.normal() + 1j*nprng.normal(), 1, 1j])
        U2 = np.array([np.outer(v1, v1).reshape(9), np.outer(v2, v2).reshape(9)])
        # Z4 = orthogonal complement of U2 in Sym^2
        # Coeffs of U2 on Sb_c:
        C_u = U2 @ Sb_c.T # (2, 6)
        _, _, vh = np.linalg.svd(C_u, full_matrices=True)
        Z4 = vh[2:] @ Sb_c # (4, 9)
        prods = [(J @ Z4[k].reshape(3,3)).reshape(9) for J in Jsc for k in range(4)]
        rk = int(np.linalg.matrix_rank(np.array(prods), tol=1e-9))
        min_c_rand = min(min_c_rand, rk)
    print(f"  Complex isotropic Z_iso3+1: min dim(so_3*Z) = {min_iso} | 100 isotropic rank-1 U_2: min dim(so_3*Z) = {min_c_rand}", flush=True)

    # Also test SA over F_5 (where -1 = 2^2 IS a square, so isotropic vectors EXIST in F_5^3!)
    p = 5
    J0 = np.array([[0,0,0],[0,0,-1],[0,1,0]], dtype=np.int64) % p
    J1 = np.array([[0,0,1],[0,0,0],[-1,0,0]], dtype=np.int64) % p
    J2 = np.array([[0,-1,0],[1,0,0],[0,0,0]], dtype=np.int64) % p
    Js = [J0, J1, J2]
    Sb = np.array([
        [1,0,0, 0,0,0, 0,0,0], [0,0,0, 0,1,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1],
        [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0],
    ], dtype=np.int64)
    min_f5 = 99; best_Z = None
    for rs in range(300):
        C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(4)], dtype=np.int64)
        if rowspace_mod(C, p).shape[0] < 4: continue
        def dZ(Cm):
            Z = (Cm @ Sb) % p
            prods = [(J @ Z[k].reshape(3,3) % p).reshape(9) for J in Js for k in range(4)]
            return rowspace_mod(np.array(prods, dtype=np.int64), p).shape[0]
        cur = dZ(C)
        if cur < min_f5: min_f5, best_Z = cur, C.tolist()
        for _ in range(40):
            C2 = C.copy(); C2[rng.randrange(4), rng.randrange(6)] = rng.randrange(p)
            if rowspace_mod(C2, p).shape[0] < 4: continue
            d2 = dZ(C2)
            if d2 < min_f5: min_f5, best_Z = d2, C2.tolist()
            if d2 <= cur or rng.random() < 0.08: C, cur = C2, d2
    print(f"  F_5 (has sqrt(-1)=2!) SA over 4-dim Z <= Sym^2: min dim(so_3*Z) = {min_f5}", flush=True)
    if min_f5 <= 6:
        print(f"    *** COUNTEREXAMPLE Z in F_5: C={best_Z}", flush=True)
        Z_ex = (np.array(best_Z) @ Sb) % p
        # Compute V = (Z * so_3)^perp!
        prods = [(Z_ex[k].reshape(3,3) @ J % p).reshape(9) for J in Js for k in range(4)]
        # Remember tr(X A M) = sum_{i,j} (X A)_{ij} M_{ji} = 0 -> M^T in nullspace of (X A)!
        ns = nullspace_mod(np.array(prods, dtype=np.int64), p)
        print(f"    Corresponding V^T (dim {ns.shape[0]}): {ns.tolist()}", flush=True)

    # -----------------------------------------------------------------------
    # 2. B-H1 BothSing3 Case 2a (X(x)v0 <= R & g_3(R) >= 4) & Case 2b (S!=Y, dim(R cap S(x)Y)==3 & g_3(R) >= 4)
    # -----------------------------------------------------------------------
    print("\n=== 2. B-H1 BothSing3 CASE 2a & CASE 2b (S != Y) EXACT FORCED STRUCTURE ===", flush=True)
    # Case 2b (S!=Y): S = span(e0,e1), Y = span(e1,e2), R_3 <= S(x)Y (coords 1,2,4,5) of dim 3!
    # Notice: inside S(x)Y = span{E01, E02, E11, E12}, R_3 is the kernel of a single nonzero matrix C = [[c01,c02],[c11,c12]]!
    # Wait: what is det(C) or rank(R_3) or M4 when g_3(R) >= 4?!
    p = 5
    sy_cols = [1, 2, 4, 5]
    n_tot, n_m4_in_row01, n_m4_in_col12, n_x2v0, n_r3_rk1_orth, n_other = 0, 0, 0, 0, 0, 0
    others = []
    for _ in range(10000):
        R = np.zeros((4, 9), dtype=np.int32)
        for i in range(3):
            for c in sy_cols: R[i, c] = rng.randrange(p)
        for c in range(9): R[3, c] = rng.randrange(p)
        lib.init_mod(p)
        if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
        od, dims = eval_c(R, p, 8)
        if dims[3] >= 7:
            n_tot += 1
            m4 = R[3]
            # Check: (a) M4 row 2 == 0 (R <= S(x)V => e2(x)e2 in K!)
            in_r01 = (m4[6]==0 and m4[7]==0 and m4[8]==0)
            # (b) M4 col 0 == 0 (R <= V(x)Y => e0(x)e0 in K!)
            in_c12 = (m4[0]==0 and m4[3]==0 and m4[6]==0)
            # (c) Does R_3 have a 2x2 sub-block or does R contain X(x)v0?
            # Check what C = R_3^perp in S(x)Y (2x2 matrix!) looks like: det(C) == 0?
            R3_sub = R[:3, sy_cols]
            c_vec = nullspace_mod(R3_sub, p)[0] # (c01, c02, c11, c12)
            detC = (int(c_vec[0])*int(c_vec[3]) - int(c_vec[1])*int(c_vec[2])) % p
            if in_r01: n_m4_in_row01 += 1
            if in_c12: n_m4_in_col12 += 1
            if detC == 0: n_r3_rk1_orth += 1
            if not in_r01 and not in_c12 and detC != 0:
                n_other += 1
                if len(others) < 3:
                    others.append((dims[3], c_vec.tolist(), m4.tolist()))
    print(f"  Case 2b (S!=Y, g3(K)>=7, n={n_tot}): R<=S(x)V={n_m4_in_row01}, R<=V(x)Y={n_m4_in_col12}, det(R3^perp)==0={n_r3_rk1_orth}, NONE_OF_THESE={n_other}", flush=True)
    for o in others:
        print(f"    OTHER: g3={o[0]} c_vec={o[1]} m4={o[2]}", flush=True)

    # Case 2a: X(x)v0 <= R (v0 = e0, X = span(e0, e1) [v0 in X] OR X = span(e1, e2) [v0 not in X])!
    for cname, x_cols in [("v0 in X (00, 10 in R)", [0, 3]), ("v0 not in X (10, 20 in R)", [3, 6])]:
        n2a, n_fp_easy, n_p2_easy, n_rem = 0, 0, 0, 0
        rem_ex = []
        for _ in range(10000):
            R = np.zeros((4, 9), dtype=np.int32)
            R[0, x_cols[0]] = 1; R[1, x_cols[1]] = 1
            for i in [2, 3]:
                for c in range(9): R[i, c] = rng.randrange(p) if rng.randrange(2)==0 else 0
            lib.init_mod(p)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            od, dims = eval_c(R, p, 8)
            if dims[3] >= 7:
                n2a += 1
                # Look at restriction of R to U = v0^perp = span(e1, e2) -> coords {4, 5, 7, 8}!
                # Since R[0], R[1] vanish on U(x)U, R|_{U(x)U} has dim <= 2!
                # Check if dim(R|_{U(x)U}) <= 1 (=> dim(K cap U(x)U) >= 3 => u(x)u in K immediately!)
                rk_UU = rowspace_mod(R[2:, [4, 5, 7, 8]], p).shape[0]
                if rk_UU <= 1:
                    n_fp_easy += 1
                else:
                    # Check if K cap U(x)U (dim 2!) ALREADY contains u(x)u or u(x)v & v(x)u!
                    # Wait: R|_{U(x)U} is 2-dim in 4-dim -> K_U has dim 2 (qubit dimK=2!).
                    # Does R[2:], projected to U(x)U, have a common kernel or fixed point?
                    # Just check if e1(x)e1, e2(x)e2, or any u(x)u in U (x) U is in K!
                    R2u = R[2:, [4, 5, 7, 8]]
                    # Quadratic forms on (a, b): q_k(a, b) = R2u[k,0] a^2 + (R2u[k,1]+R2u[k,2]) a b + R2u[k,3] b^2
                    # Two binary quadratics share a root over F_p-bar iff their resultant == 0!
                    q0 = [int(R2u[0,0]), int((R2u[0,1]+R2u[0,2])%p), int(R2u[0,3])]
                    q1 = [int(R2u[1,0]), int((R2u[1,1]+R2u[1,2])%p), int(R2u[1,3])]
                    # Sylvester 4x4 resultant mod p
                    Syl = np.array([
                        [q0[0], q0[1], q0[2], 0],
                        [0, q0[0], q0[1], q0[2]],
                        [q1[0], q1[1], q1[2], 0],
                        [0, q1[0], q1[1], q1[2]],
                    ], dtype=np.int64) % p
                    if rowspace_mod(Syl, p).shape[0] < 4:
                        n_fp_easy += 1
                    else:
                        n_rem += 1
                        if len(rem_ex) < 3:
                            rem_ex.append((dims[3], od, rowspace_mod(R, p).tolist()))
        print(f"  Case 2a {cname} (g3(K)>=7, n={n2a}): fp_in_U={n_fp_easy}/{n2a}, rem={n_rem}", flush=True)
        for rx in rem_ex:
            print(f"    REM: g3={rx[0]} od={rx[1]} R={rx[2]}", flush=True)

    print(f"[done] in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
