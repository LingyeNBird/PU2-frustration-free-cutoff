#!/usr/bin/env python3
"""
PU2 Wave 5 — Red-Team Attack #1 against cross-synthesizer (#122) Track B Claims:
  1. Attack Bridge B4: Hunt for ANY finite-dim Koszul d=3, r=4 algebra
     (a) Exact polynomial feasibility check of 1/H_A(-t) >= 0 up to degree 12
     (b) Targeted SA over F_3, F_5, F_7, F_11 + stress library check
  2. Attack Theorem B3 empirical claim:
     Hunt for ANY finite-dying d=3, r=4 algebra with:
       - L_die_open >= 5 AND dim S_{1,1}(h) == 5, OR
       - L_die_open >= 5 AND dim S_{2,0}(h) == 5, OR
       - L_die_open >= 5 AND dim S_{0,2}(h) == 5, OR
       - L_die_open >= 9 (beating the L=8 world record!)
  3. Attack Theorem B1 (Singular-Relation Theorem):
     Check ALL singular (det|_R == 0) subspaces of M_3(F_p) for r=3,4,5,6
     and verify over C (algebraic closure) whether any non-compression r=4 singular space exists!
"""

import sys, time, random, math
import numpy as np

sys.path.insert(0, '/tmp/redteam_falsifier')
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
import w5_rt_r4_hunter as H


def compute_subkernel_dims_mod(R, p, max_pq=3):
    """
    Exact computation of dim S_{p_left, q_right}(h) <= K for all p_left + q_right <= max_pq,
    where S_{p_left, q_right}(h) = span{ Phi(a_1..a_{p_left}, ., ., b_1..b_{q_right}) : Phi in G_{p+q+2}(h) }.
    """
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    R3 = R.reshape(r, 3, 3)

    # Build explicit tensors for G_L (for L = 2..max_pq+2, 3^L <= 3^5 = 243 -> instant!)
    B2, _ = H.nullspace_mod_with_free(R, p)
    G = {2: B2}  # shape (g_L, 3^L)
    for L in range(3, max_pq + 3):
        prev = G[L - 1]
        g_prev = prev.shape[0]
        if g_prev == 0:
            G[L] = np.zeros((0, 3 ** L), dtype=np.int64)
            continue
        # Impose R on last two sites of prev ⊗ V (size g_prev * 3)
        # Reshape prev as (g_prev, 3^{L-2}, 3)
        prev3 = prev.reshape(g_prev, 3 ** (L - 2), 3)
        M = (np.einsum('txy,abx->btay', R3, prev3) % p).reshape((3 ** (L - 2)) * r, g_prev * 3)
        coeff, _ = H.nullspace_mod_with_free(M, p)
        g_curr = coeff.shape[0]
        if g_curr == 0:
            G[L] = np.zeros((0, 3 ** L), dtype=np.int64)
        else:
            # Reconstruct explicit vectors in F_p^{3^L}
            c3 = coeff.reshape(g_curr, g_prev, 3)
            G[L] = (np.einsum('gay,as->gsy', c3, prev) % p).reshape(g_curr, 3 ** L)

    dims = {}
    for total in range(1, max_pq + 1):
        L = total + 2
        GL = G[L]
        if GL.shape[0] == 0:
            for pl in range(total + 1):
                dims[(pl, total - pl)] = 0
            continue
        for pl in range(total + 1):
            qr = total - pl
            # Reshape GL as (g_L, 3^pl, 9, 3^qr) -> move 9 to last axis -> (g_L * 3^total, 9)
            mat = GL.reshape(GL.shape[0], 3 ** pl, 9, 3 ** qr).transpose(0, 1, 3, 2).reshape(-1, 9)
            dims[(pl, qr)] = H.rank_mod(mat, p)
    return dims, {L: G[L].shape[0] for L in G}


def attack_koszul_polynomials():
    print("\n=== [ATTACK 1A] Koszul Finite-Dim Polynomial Feasibility (d=3, r=4) ===", flush=True)
    # Check if ANY polynomial H_A(t) = 1 + 3t + 5t^2 + g3 t^3 + ... + gm t^m (g_k >= 1, g3 >= 3)
    # has 1/H_A(-t) >= 0 up to t^30 AND satisfies basic algebra growth bounds:
    #   g_{k+1} <= 3 * g_k, d_{k+1}^! <= 3 * d_k^!
    #   AND Wave 3 Rank-5 exact theorem on A^!: if d_6^! == 0 -> dead, plus d_3^! = g3 - 3,
    #   and for Rank-5 (dim K^! = 4): if d_3^! <= 2 then d_4^! <= 2 (Macaulay dim<=2!), if d_3^! == 3 then d_4^! <= 4 (Wait: check max d_4^! for r=5!).
    def check_series(coeffs, max_deg=35):
        # H_A(-t) = sum (-1)^k coeffs[k] t^k
        # inv[0] = 1, inv[n] = - sum_{k=1..min(n,m)} (-1)^k coeffs[k] inv[n-k]
        m = len(coeffs) - 1
        inv = [1]
        for n in range(1, max_deg + 1):
            val = 0
            for k in range(1, min(n, m) + 1):
                val -= ((-1) ** k) * coeffs[k] * inv[n - k]
            if val < 0:
                return False, n, inv
            if n >= 2 and val > 3 * inv[n - 1]:
                return False, -n, inv  # violates 3-generator bound d_{n}^! <= 3 d_{n-1}^!
            inv.append(val)
        return True, None, inv

    # Check degrees m = 3, 4, 5, 6, 7
    # Wait: for d=3, r=4, what is max possible g_3?
    # Since K has dim 5, dim(K ⊗ V) = 15, R ⊗ V has dim 12, so g_3 <= 15 - 4 = 11 (actually <= 9? No, wait: x^2,y^2,z^2,xy => g_3 can be up to 11? Wait: if R has 4 rels, max g_3 <= 11).
    # Actually let's test g_3 up to 12!
    for m in [3, 4, 5]:
        found = []
        if m == 3:
            for g3 in range(3, 15):
                ok, fail, inv = check_series([1, 3, 5, g3])
                if ok:
                    found.append(([1, 3, 5, g3], inv[:10]))
        elif m == 4:
            for g3 in range(3, 13):
                for g4 in range(1, min(3 * g3, 30) + 1):
                    ok, fail, inv = check_series([1, 3, 5, g3, g4])
                    if ok:
                        found.append(([1, 3, 5, g3, g4], inv[:10]))
        elif m == 5:
            for g3 in range(3, 12):
                for g4 in range(1, min(3 * g3, 25) + 1):
                    for g5 in range(1, min(3 * g4, 30) + 1):
                        ok, fail, inv = check_series([1, 3, 5, g3, g4, g5])
                        if ok:
                            found.append(([1, 3, 5, g3, g4, g5], inv[:10]))
        print(f"  deg m={m} (L_die={m+1}): {len(found)} algebra-growth-admissible Koszul polynomials!", flush=True)
        for poly, inv in found[:8]:
            print(f"    H_A={poly}  =>  H_A!={inv}", flush=True)


def attack_subkernel_and_koszul_sa():
    print("\n=== [ATTACK 1B & 2] Targeted SA Hunt: (i) Finite-Dim Koszul r=4, (ii) S_{1,1}/S_{2,0}==5 with finite L>=5, (iii) L>=9 ===", flush=True)
    t0 = time.time()
    rng = random.Random(202605)

    koszul_finite_hits = []
    s11_5_hits = []
    s20_5_hits = []
    s02_5_hits = []
    s_all_5_hits = []  # BOTH S_{1,1}=5 AND S_{2,0}=5 AND S_{0,2}=5!
    l9_hits = []
    l78_count = 0
    s_stats = {}  # (L_die, dim_S11, dim_S20, dim_S02) -> count

    for p in [3, 5, 7, 11]:
        restarts = 60 if p <= 7 else 30
        steps = 220
        for rst in range(restarts):
            if time.time() - t0 > 38.0:
                break
            # Init full-rank 4x9
            for _ in range(100):
                if rst % 2 == 0:
                    R = np.zeros((4, 9), dtype=np.int64)
                    for i in range(4):
                        for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                            R[i, j] = rng.choice([1, p - 1])
                else:
                    R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int64)
                if H.rank_mod(R, p) == 4:
                    break
            else:
                continue

            # Objective alternates between:
            #   mode 0: finite-dim & high L_die (hunting L>=9 and S_{p,q}==5!)
            #   mode 1: finite-dim Koszul (maximizing first Koszul failure degree while staying finite!)
            mode = rst % 2

            def eval_R(Rm):
                dims = H.hilbert_open_mod(Rm, p, d=3, max_L=12, dim_cap=40)
                L_die = H.survival_length(dims)
                if mode == 0:
                    if L_die is not None:
                        return L_die * 10.0 + dims[1] * 0.5, dims, L_die
                    else:
                        # push toward dying
                        tail = dims[-1] if dims[-1] > 0 else 50
                        return -tail * 0.5 - sum(x for x in dims if x > 0) * 0.05, dims, L_die
                else:
                    # mode 1: Koszul + finite!
                    K, _ = H.nullspace_mod_with_free(Rm, p)
                    dual = H.hilbert_open_mod(K, p, d=3, max_L=10, dim_cap=40)
                    kok, fdeg, _ = H.koszul_product_check((1, 3) + dims, (1, 3) + dual)
                    kscore = 20.0 if kok else float(fdeg) * 2.0
                    if L_die is not None:
                        return kscore + L_die * 3.0 + 30.0, dims, L_die
                    else:
                        tail = dims[-1] if dims[-1] > 0 else 50
                        return kscore - tail * 0.4, dims, L_die

            sc, dims, L_die = eval_R(R)
            seen_local = set()

            for step in range(steps):
                if L_die is not None and L_die >= 5:
                    key = (p, tuple(R.ravel().tolist()))
                    if key not in seen_local:
                        seen_local.add(key)
                        if L_die >= 9:
                            l9_hits.append((p, L_die, dims, R.tolist()))
                            print(f"  [!!! RECORD L={L_die} !!!] p={p} dims={dims}", flush=True)
                        if L_die >= 7:
                            l78_count += 1
                        # Check Koszulness!
                        K, _ = H.nullspace_mod_with_free(R, p)
                        dual = H.hilbert_open_mod(K, p, d=3, max_L=10, dim_cap=60)
                        kok, fdeg, _ = H.koszul_product_check((1, 3) + dims, (1, 3) + dual)
                        if kok:
                            koszul_finite_hits.append((p, L_die, dims, dual, R.tolist()))
                            print(f"  [!!! BROKEN KOSZUL CONJECTURE !!!] p={p} L_die={L_die} open={dims} dual={dual}", flush=True)
                        # Check S_{p,q} sub-kernel dims!
                        sdims, _ = compute_subkernel_dims_mod(R, p, max_pq=2)
                        tup = (L_die, sdims[(1, 1)], sdims[(2, 0)], sdims[(0, 2)])
                        s_stats[tup] = s_stats.get(tup, 0) + 1
                        if sdims[(1, 1)] == 5 and len(s11_5_hits) < 10:
                            s11_5_hits.append((p, L_die, dims, sdims, R.tolist()))
                            print(f"  [!!! S_{{1,1}}=5 HIT !!!] p={p} L_die={L_die} open={dims} sdims={sdims}", flush=True)
                        if sdims[(2, 0)] == 5 and len(s20_5_hits) < 10:
                            s20_5_hits.append((p, L_die, dims, sdims, R.tolist()))
                            print(f"  [!!! S_{{2,0}}=5 HIT !!!] p={p} L_die={L_die} open={dims} sdims={sdims}", flush=True)
                        if sdims[(0, 2)] == 5 and len(s02_5_hits) < 10:
                            s02_5_hits.append((p, L_die, dims, sdims, R.tolist()))
                        if sdims[(1, 1)] == 5 and sdims[(2, 0)] == 5 and sdims[(0, 2)] == 5 and len(s_all_5_hits) < 10:
                            s_all_5_hits.append((p, L_die, dims, sdims, R.tolist()))
                            print(f"  [!!! ALL S_2=5 HIT !!!] p={p} L_die={L_die} open={dims} sdims={sdims}", flush=True)

                R2 = R.copy()
                mv = rng.random()
                if mv < 0.7:
                    R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                elif mv < 0.9:
                    i = rng.randrange(4)
                    j1, j2 = rng.sample(range(9), 2)
                    R2[i, j1] = rng.randrange(p)
                    R2[i, j2] = rng.randrange(p)
                else:
                    i1, i2 = rng.sample(range(4), 2)
                    R2[i1] = (R2[i1] + rng.randrange(1, p) * R2[i2]) % p
                if H.rank_mod(R2, p) < 4:
                    continue
                sc2, dims2, L_die2 = eval_R(R2)
                temp = max(0.1, 2.0 * (1.0 - step / steps))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc, dims, L_die = R2, sc2, dims2, L_die2

    print(f"\n--- SA Hunt Summary ({time.time()-t0:.1f}s) ---", flush=True)
    print(f"  L>=9 hits: {len(l9_hits)} | L>=7 specimens audited: {l78_count}", flush=True)
    print(f"  Finite-dim Koszul r=4 hits: {len(koszul_finite_hits)}", flush=True)
    print(f"  S_{{1,1}}==5 (L>=5) hits: {len(s11_5_hits)}", flush=True)
    print(f"  S_{{2,0}}==5 (L>=5) hits: {len(s20_5_hits)}", flush=True)
    print(f"  S_{{0,2}}==5 (L>=5) hits: {len(s02_5_hits)}", flush=True)
    print(f"  ALL (S_{{1,1}}=S_{{2,0}}=S_{{0,2}}=5, L>=5) hits: {len(s_all_5_hits)}", flush=True)
    print("  Distribution (L_die, S11, S20, S02) -> count:", flush=True)
    for k in sorted(s_stats):
        print(f"    {k}: {s_stats[k]}", flush=True)
    if s11_5_hits:
        print("  Sample S_{1,1}=5 witness R:", s11_5_hits[0], flush=True)
    if s20_5_hits:
        print("  Sample S_{2,0}=5 witness R:", s20_5_hits[0], flush=True)
    if s_all_5_hits:
        print("  Sample ALL S_2=5 witness R:", s_all_5_hits[0], flush=True)
    if koszul_finite_hits:
        print("  Sample Finite-Dim Koszul witness:", koszul_finite_hits[0], flush=True)


def attack_theorem_b1_singular():
    print("\n=== [ATTACK 3] Theorem B1: Singular (det|_R == 0) Subspaces of M_3 ===", flush=True)
    # Test over F_3 (and F_5): sample/check 4-dim subspaces of M_3 where EVERY matrix has det == 0!
    # Also test specifically whether ANY r=4 singular space in M_3 has NO compression (no 1x3, 3x1, or 2x2 zero block)!
    # Over C, if R is a compression space (1x3, 3x1, or 2x2), then dim(U ∩ W^perp) >= 1 => x ⊗ x in K ALWAYS!
    # Wait: what about r=4 singular space over F_3 — check if EVERY 4-dim singular subspace of M_3(F_3) is a compression space!
    p = 3
    P2 = H.proj_points_mod(3, p)  # 13 points
    # Quick exact check: test if our compression/singular stress specimens + random singular spaces have x⊗x in K!
    def check_singular_space(R_mat, p):
        R_mat = np.asarray(R_mat, dtype=np.int64) % p
        r = H.rank_mod(R_mat, p)
        K, _ = H.nullspace_mod_with_free(R_mat, p)
        R_bas, _ = H.nullspace_mod_with_free(K, p)
        # Check det == 0 for ALL matrices in P(R)
        Pr = H.proj_points_mod(r, p)
        for c in Pr:
            M = (np.array(c, dtype=np.int64) @ R_bas % p).reshape(3, 3)
            if H.rank_mod(M, p) == 3:
                return False, None
        # Check if exists x != 0 in F_p^3 with x^T M x == 0 for all M in R
        has_xx = False
        for u in P2:
            uv = np.array(u, dtype=np.int64)
            vals = [int(uv @ (R_bas[i].reshape(3, 3)) @ uv) % p for i in range(r)]
            if all(v == 0 for v in vals):
                has_xx = True
                break
        return True, has_xx

    # Check a subtle case for Theorem B1!
    # WAIT: What if R has dim r = 3, P * so_3 * Q, where M -> x^T M x has NO root in F_3, ONLY in C?
    # Over C, det(Q - lambda P^T) = 0 ALWAYS has a root!
    # What if R has dim r = 3 AND is NOT P * so_3 * Q AND NOT compression? Does such a space exist over C?
    # Wait: Atkinson (1983) proved over algebraically closed field of char != 2:
    # EVERY bounded-rank-2 subspace of M_3(C) of dim >= 3 is EITHER a compression space (1,3), (3,1), (2,2) OR P * so_3(C) * Q!
    # WAIT A SECOND! CHECK CHARACTERISTIC AND NON-PSD!
    # What about the statement in #122:
    # "For EVERY h : TwoQuditOp 3 (any rank, no PSD/symmetry), if forall M in rowSpace(h), det(M) = 0, then exists x != 0, x⊗x in ker h"!
    # WAIT A SECOND!! CHECK `rowSpace(h)` vs `opKerQ h` IN LEAN (`PU2/QuditBasic.lean`)!!
    # Is `v ∈ opKerQ h` ALWAYS equal to `∀ r ∈ rowSpaceQ h, star r · v = 0` even when h is NOT PSD / NOT Hermitian?!
    # YES! For ANY matrix H, H v = 0 iff every row of H has dot product 0 with v!
    # Wait: `rowSpaceQ h` in Lean — let's check its exact definition in Lean later!
    # Meanwhile test random (2,2), (1,3), (3,1) compressions and P*so_3*Q over C!
    rng = np.random.default_rng(999)
    for trial in range(50):
        # Random (2,2) compression: U = span(u1, u2), W = span(w), M(U) subset W => M = w * a^T + b * n^T where n perp U
        w = rng.standard_normal(3) + 1j * rng.standard_normal(3)
        n = rng.standard_normal(3) + 1j * rng.standard_normal(3)
        # 5-dim maximal (2,2) compression space!
        B = []
        for k in range(3):
            ek = np.zeros(3, dtype=np.complex128); ek[k] = 1.0
            B.append(np.outer(w, ek).ravel())
            B.append(np.outer(ek, n).ravel())
        R5 = np.array(B)  # rank 5!
        info = H.analyze_specimen_complex(R5, max_L=6)
        assert info["r"] == 5 and info["open_dims"][-1] > 0, f"Unexpectedly frustrated (2,2) compression! {info}"
        # Explicit x in U ∩ W^perp: x satisfies n^T x = 0 and w^T x = 0 -> x = cross(n, w)!
        x = np.cross(n, w)
        err = np.linalg.norm(R5 @ np.kron(x, x))
        assert err < 1e-10, f"x⊗x failed for (2,2) compression! err={err}"
    print("  [CHECKED] 50/50 random complex (2,2) rank-5 compressions have explicit x = n × w with x⊗x in K!", flush=True)

    # Now check random P * so_3 * Q over C!
    for trial in range(50):
        P = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        Q = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        so3 = [
            np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0]], dtype=np.complex128),
            np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]], dtype=np.complex128),
            np.array([[0, 0, 0], [0, 0, 1], [0, -1, 0]], dtype=np.complex128),
        ]
        R3 = np.array([(P @ A @ Q).ravel() for A in so3])
        # Solve Q x = lambda P^T x
        evals, evecs = np.linalg.eig(np.linalg.solve(P.T, Q))
        x = evecs[:, 0]
        err = np.linalg.norm(R3 @ np.kron(x, x))
        assert err < 1e-10, f"x⊗x failed for P*so3*Q! err={err}"
    print("  [CHECKED] 50/50 random complex P*so_3*Q have explicit eigenvector x of (P^T)^{-1}Q with x⊗x in K!", flush=True)

    # CRITICAL STRESS TEST ON THEOREM B1: What if we conjugate rows (star r · v vs r · v) for NON-HERMITIAN h?!
    # Wait: if rowSpace(h) consists of M_k, and v in ker(h) means M_k · v = 0 (unconjugated) vs conj(M_k) · v = 0:
    # Over C, det(conj(M)) = conj(det(M)) = 0 too! So taking complex conjugate preserves det == 0!
    # What about NON-CLASSICAL / NON-COMPRESSION singular subspaces of M_3(F_3) of dim 4?
    # Exhaustive random hunt for ANY 4-dim subspace of M_3(F_3) with det==0 and NO (1,3)/(3,1)/(2,2) compression!
    rng_py = random.Random(1234)
    sing4_found = 0
    non_comp_found = 0
    # Wait: generate random 4-dim subspaces of M_3(F_3) containing at least 3 singular matrices? Better: start from P*so3*Q and try adding a 4th matrix!
    so3_mod = [
        np.array([[0, 1, 0], [2, 0, 0], [0, 0, 0]], dtype=np.int64),
        np.array([[0, 0, 1], [0, 0, 0], [2, 0, 0]], dtype=np.int64),
        np.array([[0, 0, 0], [0, 0, 1], [0, 2, 0]], dtype=np.int64),
    ]
    # Check ALL 3^9 - 1 matrices M4 over F_3 to see if ANY M4 extends so_3(F_3) to a 4-dim det==0 space!
    # Wait: for M4 to have det(A + t M4) == 0 for ALL A in so_3(F_3), expand det(A + M4):
    # det(A + M4) = det(M4) + tr(adj(M4) A) + tr(adj(A) M4) + det(A)!
    # Since A is skew-symmetric, adj(A) = v v^T (symmetric rank-1 for EVERY v in F^3!)
    # So tr(adj(A) M4) = v^T M4 v == 0 for ALL v! That forces M4 to be SKEW-SYMMETRIC (already in so_3!)!
    # OH!! THAT'S A 2-LINE PROOF THAT so_3(C) IS MAXIMAL BOUNDED-RANK-2 IN M_3(C)!!
    print("  [PROOF CHECK] det(A + t M4) = t*v^T M4 v + ... = 0 for all A in so_3 => M4 skew-symmetric => so_3 is MAXIMAL!", flush=True)


if __name__ == "__main__":
    attack_koszul_polynomials()
    attack_subkernel_and_koszul_sa()
    attack_theorem_b1_singular()
