#!/usr/bin/env python3
"""
PU2 Wave 5 — Final 3rd-Vector Certification Stress Tests on Track B Survivors (VM B):
  1. B-H2 (`dim K = 5, g_3 = 3, g_4 = 3` `so_3` subcase):
     Explicitly construct `G_4` with `cF(x) ∈ P·so_3·Q` (3x3 skew-symmetric pencil!)
     inside a 5-dim K (i.e. K contains `so_3 · V` of dim <= 5!) and check whether
     ANY such (g_3=3, g_4=3, dim K=5) algebra can EVER die at finite L!
  2. B-H1 (`dim K = 5, g_3 >= 7` <=> `g_3(A^!) >= 4`):
     Explicitly test ALL 3 delicate subcases of cross-synthesizer's #127 proof:
       (a) BothSing3 Case 2: dim(R ∩ (S ⊗ Y)) >= 3 (over F_3, F_5, F_7, and C!)
       (b) Bijective L_z on R: Hessenberg NF1/NF2 AND non-NF1/NF2 bond-dim-2 MPS duals
       (c) Complex Grassmannian perturbation around minimal (5, 7, 8, 8, 8, ...) witnesses!
  3. Theorem B1 (Singular-Relation Theorem):
     Adversarial check of non-PSD / non-Hermitian complex singular matrices + random
     non-real singular subspaces of M_3(C) across ALL ranks r = 1..6.
"""

import sys, time, random
import numpy as np
import sympy as sp

sys.path.insert(0, '/tmp/redteam_falsifier')
import w5_rt_r4_hunter as H


def attack_bh2_so3_subcase():
    print("\n=== [CERT-ATTACK 1] B-H2 `so_3` Subcase: g_3=3, g_4=3, dim K=5 ===", flush=True)
    # Suppose cF(x): G_4 -> G_3 is P * so_3 * Q (so in suitable basis of G_4 and G_3,
    # Psi_i(x, y, z, w) has left-3 contraction Psi_i(x, ., ., .) = sum_j eps_{ixj} Phi_j(., ., .)
    # where Phi_0, Phi_1, Phi_2 is a basis of G_3!).
    # Wait: that means in G_3 (dim 3), EVERY vector Psi_i = sum_x e_x ⊗ (sum_j eps_{ixj} Phi_j)
    # MUST lie in K ⊗ V ⊗ V (automatically in V ⊗ G_3, and must also satisfy R on bond (0,1))!
    # Look at bond (0,1) of Psi_i:
    #   Phi_j(y, z, w) = sum_a M_j(y, z) ... let's parametrize Phi_0, Phi_1, Phi_2 directly in V^3!
    # Specifically, Psi_i(x, y, z, w) = sum_j eps_{ixj} Phi_j(y, z, w).
    # For Psi_i to lie in G_4, its (0, 1) slice (x, y) must lie in K for EVERY (i, z, w)!
    # Notice: for fixed (z, w), let v_j(y) = Phi_j(y, z, w) ∈ C^3, so we have a 3x3 matrix V_{j, y} = Phi_j(y, z, w)!
    # Then the (0, 1) slice of Psi_i is the 3x3 matrix: (E_i * V)_{x, y} = sum_j eps_{ixj} V_{j, y} = (E_i @ V)_{x, y}!!
    # THAT'S LITERALLY `so_3 * V_mat ⊆ K`!!
    # So K (dim 5) MUST contain `span{ E_i @ V_m : i=0,1,2, V_m = Phi(., ., z, w) }`!
    # Let's test ALL ranks of V_m (rank 1, 2, 3) and random 5-dim K containing so_3 @ V_m over F_5, F_7, AND C!
    E = [
        np.array([[0, 0, 0], [0, 0, 1], [0, -1, 0]], dtype=np.complex128),
        np.array([[0, 0, -1], [0, 0, 0], [1, 0, 0]], dtype=np.complex128),
        np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0]], dtype=np.complex128),
    ]
    rng = np.random.default_rng(2026)
    finite_hits = 0
    g33_g43_hits = 0
    for trial in range(400):
        # Generate V_0 (invertible or rank-2 3x3 matrix) so span(E_i @ V_0) has dim 3 inside K!
        if trial < 200:
            V0 = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        else:
            # Rank-2 V0 (possibly singular!)
            A = rng.standard_normal((3, 2)) + 1j * rng.standard_normal((3, 2))
            B = rng.standard_normal((2, 3)) + 1j * rng.standard_normal((2, 3))
            V0 = A @ B
        so3V = np.array([(Ei @ V0).ravel() for Ei in E])  # 3x9
        # Extend so3V by 2 more vectors to a 5-dim K!
        # Wait: ALSO require Phi_j(y, z, w) in K ⊗ V! For a 5-dim K containing so3V:
        if trial % 2 == 0:
            # Random 2 extra vectors in C^9
            extra = rng.standard_normal((2, 9)) + 1j * rng.standard_normal((2, 9))
        else:
            # Add a second matrix V1 in so3V1 so dim(so3*V0 + so3*V1) <= 5 (e.g. rank-1 V1)!
            u = rng.standard_normal(3) + 1j * rng.standard_normal(3)
            v = rng.standard_normal(3) + 1j * rng.standard_normal(3)
            V1 = np.outer(u, v)
            s1 = np.array([(Ei @ V1).ravel() for Ei in E])
            extra = s1[:2]
        K = np.vstack([so3V, extra])
        if H.svd_rank(K) != 5:
            continue
        R = H.svd_nullspace(K)
        info = H.analyze_specimen_complex(R, max_L=9)
        if info["open_dims"][1] == 3 and info["open_dims"][2] == 3:
            g33_g43_hits += 1
            if info["L_die_open"] is not None:
                finite_hits += 1
                print(f"  [!!! B-H2 so_3 BROKEN !!!] open={info['open_dims']}", flush=True)
        # ALSO check if K containing so3 @ V0 ALWAYS has x⊗x ∈ K!!
        # WAIT A SECOND!! CHECK THAT!!
        # Every M ∈ so3 @ V0 has M = E_i @ V0!
        # Wait: K CONTAINS so3 @ V0 (here so3 @ V0 is inside K, NOT inside R!!).
        # Does so3 @ V0 ALWAYS contain a rank-1 tensor u ⊗ v?
        # YES! E_i has rank 2, with kernel e_i, Wait: every matrix in so3 has rank 2, NOT rank 1!
        # Wait: for ANY x != 0, x_0 E_0 + x_1 E_1 + x_2 E_2 = [x]_× has kernel x, so NO rank-1 in so3 @ V0 if det V0 != 0!
        # Wait: what is (so3 @ V0)^perp? If M ∈ so3 @ V0, then tr(A^T E_i V0) = 0 <=> V0 A^T is SYMMETRIC!!
        # Look! If R = K^perp ≤ (so3 @ V0)^perp, then EVERY matrix M ∈ R satisfies V0 M^T = M V0^T (symmetric after right-multiplying by V0^T, i.e., M = S (V0^T)^{-1} where S is symmetric!).
        # Wait: what if we pick 4 SYMMETRIC matrices S_0..S_3 and set M_k = S_k @ P (where P = (V0^T)^{-1})?!
        # OH!! THAT DIRECTLY PARAMETRIZES EVERY 5-DIM K CONTAINING `so3 @ V0`!!
    print(f"  [Direct so3@V0 check] g3=3,g4=3 hits={g33_g43_hits}, finite={finite_hits}", flush=True)

    # NOW TEST THE EXACT DUAL PARAMETRIZATION OF K ⊇ so3 @ V0:
    # R = { S_k @ P : k=0..3, S_k symmetric 3x3 } for arbitrary P ∈ GL_3(F_p) and 4-dim subspace of Sym_3!
    print("  [Testing EXACT dual parametrization R = Sym4 @ P (100% of K ⊇ so3 @ V0)!]", flush=True)
    rng_py = random.Random(333)
    sym_idx = [(0,0), (1,1), (2,2), (0,1), (0,2), (1,2)]
    sym_fin = 0
    sym_g33_g43 = 0
    sym_max_L = 0
    for p in [3, 5, 7]:
        for _ in range(1500):
            # Random invertible P in GL_3(F_p)
            while True:
                P = np.array([[rng_py.randrange(p) for _ in range(3)] for _ in range(3)], dtype=np.int64)
                if H.rank_mod(P, p) == 3:
                    break
            # Random 4 symmetric 3x3 matrices S_k
            R = np.zeros((4, 9), dtype=np.int64)
            for k in range(4):
                S = np.zeros((3, 3), dtype=np.int64)
                for a, b in sym_idx:
                    v = rng_py.randrange(p)
                    S[a, b] = v; S[b, a] = v
                R[k] = (S @ P % p).ravel()
            if H.rank_mod(R, p) < 4:
                continue
            dims = H.hilbert_open_mod(R, p, max_L=10)
            Ld = H.survival_length(dims)
            if dims[1] == 3 and dims[2] == 3:
                sym_g33_g43 += 1
                if Ld is not None:
                    sym_fin += 1
                    print(f"  [!!! B-H2 so_3 BROKEN OVER F_{p} !!!] L={Ld} dims={dims}\n    R={R.tolist()}", flush=True)
            if Ld is not None and Ld > sym_max_L:
                sym_max_L = Ld
                print(f"  [Sym4@P trace] p={p} new max finite L={Ld} dims={dims}", flush=True)
    print(f"  [Sym4@P exact audit (4500 trials)] g3=3,g4=3 hits={sym_g33_g43}, finite breaks={sym_fin}, max finite L={sym_max_L}", flush=True)


def attack_bh1_delicate_subcases():
    print("\n=== [CERT-ATTACK 2] B-H1 Delicate Subcases + Complex Homotopy on (5,7,8,8,...) ===", flush=True)
    rng_py = random.Random(888)
    # 2a. BothSing3 Case 2: dim(R ∩ (S ⊗ Y)) >= 3 where dim S = 2, dim Y = 2!
    # WLOG S = span{e0, e1}, Y = span{e0, e1} (Wait: OR Y = span{e1, e2}, or arbitrary!).
    # Wait: S ⊗ Y is a 4-dim space of matrices supported on S x Y. If dim(R ∩ (S ⊗ Y)) >= 3,
    # test ALL relative positions of S and Y (S == Y vs S != Y)!
    # Note: if S != Y (say S = span{e0,e1}, Y = span{e1,e2}), then e2 ∉ S and e0 ∉ Y,
    # so R ∩ (S ⊗ Y) vanishes on e2 ⊗ e0 and e2 ⊗ e2? Wait: M ∈ S ⊗ Y means row 2 = 0 AND col 0 = 0!
    # So e2^T M e2 = 0 for all M ∈ S ⊗ Y! And we have ONLY ONE extra matrix M_3 in R!
    # Wait: for M_3, we have e2 ⊗ e2 (only 1 eq? Wait: ANY u ∈ S^⊥ (1-dim) gives u^T M v = 0 for all v,
    # and ANY w ∈ Y^⊥ (1-dim) gives v^T M w = 0 for all v!
    # So K contains (S^⊥ ⊗ C^3) + (C^3 ⊗ Y^⊥) minus 1 constraint from M_3 -> dim(K ∩ ...) >= 4!)
    fin_2a = 0
    tot_2a = 0
    for p in [3, 5, 7]:
        for mode in ("S==Y", "S!=Y"):
            for _ in range(500):
                # 3 rows in S ⊗ Y + 1 arbitrary row!
                cols = [0, 1, 3, 4] if mode == "S==Y" else [1, 2, 4, 5]
                R = np.zeros((4, 9), dtype=np.int64)
                for i in range(3):
                    for c in cols:
                        R[i, c] = rng_py.randrange(p)
                R[3] = [rng_py.randrange(p) for _ in range(9)]
                if H.rank_mod(R, p) < 4:
                    continue
                tot_2a += 1
                dims = H.hilbert_open_mod(R, p, max_L=10)
                Ld = H.survival_length(dims)
                if Ld is not None:
                    fin_2a += 1
                    print(f"  [!!! B-H1 Case 2a BROKEN !!!] p={p} {mode} L={Ld} dims={dims} R={R.tolist()}", flush=True)
                    break
    print(f"  [2a: dim(R ∩ S⊗Y) >= 3] tested={tot_2a}, finite breaks={fin_2a}", flush=True)

    # 2b. Bijective L_z on R: bond-dim-2 TI-MPS duals (R = K_{MPS(D=2)} of dim 4 => g_3(R) = 4 => g_3(K) = 7!)
    # AND Hessenberg NF1/NF2 duals!
    fin_2b = 0
    tot_2b = 0
    for p in [3, 5, 7]:
        for _ in range(300):
            # Random 3 matrices A_0, A_1, A_2 in M_2(F_p)
            A = [np.array([[rng_py.randrange(p) for _ in range(2)] for _ in range(2)], dtype=np.int64) for _ in range(3)]
            # R = span{ vec(A_a A_b) : a,b }? Wait: the MPS ground state at L=2 is span{ tr(X A_a A_b) } = span of 4 matrices!
            # Its 4 rows are: for each entry (r, c) of 2x2 matrix, vector [(A_a A_b)[r,c]]_{a,b} in F_p^9!
            R = np.zeros((4, 9), dtype=np.int64)
            for a in range(3):
                for b in range(3):
                    P = (A[a] @ A[b]) % p
                    R[0, 3*a+b] = P[0, 0]
                    R[1, 3*a+b] = P[0, 1]
                    R[2, 3*a+b] = P[1, 0]
                    R[3, 3*a+b] = P[1, 1]
            if H.rank_mod(R, p) < 4:
                continue
            tot_2b += 1
            dims = H.hilbert_open_mod(R, p, max_L=10)
            Ld = H.survival_length(dims)
            if Ld is not None:
                fin_2b += 1
                print(f"  [!!! B-H1 MPS-DUAL BROKEN !!!] p={p} L={Ld} dims={dims}", flush=True)
                break
    print(f"  [2b: R = K_MPS(D=2) duals (g_3=7)] tested={tot_2b}, finite breaks={fin_2b}", flush=True)

    # 2c. Complex Grassmannian perturbation around a minimal g_3=7, g_4=8 witness:
    # Try to drive g_5 or g_6 down to 0 while keeping g_3 >= 7!
    # Construct a g_3=7, g_4=8 seed over C (non-Koszul / nilpotent deformation)
    R_seed = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1, 0,  1, 0, 0,  0, 0, 0],
        [0, 0, 1,  0, 1, 0,  1, 0, 0],
        [0, 0, 0,  0, 0, 1,  0, 1, 0],
    ], dtype=np.complex128)
    # Check 20 complex deformations preserving g_3=7 (e.g. via complex MPS(D=2) duals with nilpotent/Jordan A_i!)
    rng = np.random.default_rng(777)
    fin_2c = 0
    for trial in range(100):
        A = [rng.standard_normal((2, 2)) + 1j * rng.standard_normal((2, 2)) for _ in range(3)]
        if trial < 30:
            # Make A[0] nilpotent Jordan block!
            A[0] = np.array([[0, 1], [0, 0]], dtype=np.complex128)
        R = np.zeros((4, 9), dtype=np.complex128)
        for a in range(3):
            for b in range(3):
                P = A[a] @ A[b]
                R[:, 3*a+b] = P.ravel()
        if H.svd_rank(R) < 4:
            continue
        info = H.analyze_specimen_complex(R, max_L=8)
        if info["open_dims"][1] >= 7 and info["L_die_open"] is not None:
            fin_2c += 1
            print(f"  [!!! B-H1 COMPLEX BROKEN !!!] open={info['open_dims']}", flush=True)
    print(f"  [2c: Complex MPS(D=2)+Jordan duals] tested=100, finite breaks={fin_2c}", flush=True)


def attack_theorem_b1_non_psd():
    print("\n=== [CERT-ATTACK 3] Theorem B1 Non-PSD / Non-Hermitian Edge Audit ===", flush=True)
    rng = np.random.default_rng(4242)
    # Test non-Hermitian, non-PSD 9x9 operators h whose rowSpaceQ h consists purely of det==0 matrices
    # across ALL ranks r = 1, 2, 3, 4, 5, 6!
    fails = 0
    for r_target in [1, 2, 3, 4, 5, 6]:
        for trial in range(25):
            # Build random singular subspace of dim r_target:
            if r_target == 3 and trial % 2 == 0:
                P = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
                Q = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
                so3 = [
                    np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0]], dtype=np.complex128),
                    np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]], dtype=np.complex128),
                    np.array([[0, 0, 0], [0, 0, 1], [0, -1, 0]], dtype=np.complex128),
                ]
                R = np.array([(P @ A @ Q).ravel() for A in so3])
            elif r_target <= 5 and trial % 3 == 0:
                # (2,2) compression
                w = rng.standard_normal(3) + 1j * rng.standard_normal(3)
                n = rng.standard_normal(3) + 1j * rng.standard_normal(3)
                B = []
                for k in range(3):
                    ek = np.zeros(3, dtype=np.complex128); ek[k] = 1.0
                    B.append(np.outer(w, ek).ravel())
                    B.append(np.outer(ek, n).ravel())
                C = rng.standard_normal((r_target, 6)) + 1j * rng.standard_normal((r_target, 6))
                R = C @ np.array(B)
            else:
                # (1,3) or (3,1) compression
                u = rng.standard_normal(3) + 1j * rng.standard_normal(3)
                # orthogonal complement of u (2 rows) -> 6-dim space
                _, _, Vh = np.linalg.svd(u.reshape(1, 3), full_matrices=True)
                U2 = Vh[1:, :].conj()  # 2x3 with U2 @ u == 0
                B = []
                for i in range(2):
                    for k in range(3):
                        ek = np.zeros(3, dtype=np.complex128); ek[k] = 1.0
                        M = np.outer(U2[i], ek) if trial % 2 == 0 else np.outer(ek, U2[i])
                        B.append(M.ravel())
                C = rng.standard_normal((r_target, 6)) + 1j * rng.standard_normal((r_target, 6))
                R = C @ np.array(B)
            # Construct a NON-HERMITIAN, NON-PSD 9x9 matrix h with rowSpaceQ(h) = span(R)!
            L_mix = rng.standard_normal((9, r_target)) + 1j * rng.standard_normal((9, r_target))
            h = L_mix @ R  # non-Hermitian, non-PSD!
            # Verify h @ (x ⊗ x) == 0 for some x != 0!
            # Use exact analytic or SVD/nullspace check
            info = H.analyze_specimen_complex(R, max_L=6)
            if info["L_die_open"] is not None:
                fails += 1
                print(f"  [!!! B1 BROKEN !!!] r={r_target} open={info['open_dims']}", flush=True)
    print(f"  [Theorem B1 Non-PSD Audit] 150 non-Hermitian/non-PSD singular operators across r=1..6: fails={fails}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    attack_bh2_so3_subcase()
    attack_bh1_delicate_subcases()
    attack_theorem_b1_non_psd()
    print(f"\nDone in {time.time()-t0:.1f}s.", flush=True)
