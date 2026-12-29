#!/usr/bin/env python3
"""
PU2 Wave 6 — Final Surgical Corner-Case Audit (`w6_rtq3_r1_surgical.py`)
Owner: redteam-qutrit (runs on High-RAM VM B `c79823`, <= 25s)

Tests EVERY remaining surgical corner case from Sec 11 & Sec 12:
  1. True quadruple-contact Sec 3.1/5 test (F = [[1,2,1],[0,1,1],[0,0,1]] preserving q1=x0x2-x1^2 and q2=x2^2)
     + complex (t - i)^4 quadruple root + verifying distinct conics C_{H1} != C_{H2}!
  2. Exact verification of Sec 11 H3 witness `xy-yx, x^2, zx-y^2, z^2-yz` (correct index 5 for yz!).
  3. Sec 12 #2 exact corner cases: B_0 = C a with BOTH n,q != 0 (and p=0 vs p!=0) & Sec 6.3.1 qr=1 (p=qs vs p!=qs).
  4. Sec 12 #3 direct verification of Eq (6) U_{j+1} = U_j A_1 and Sec 8 (1,1,2) jump on 8A-8E & random D=7,8.
  5. Sec 11 #4 PURITY ASSAULT: hunt ANY D=8 specimen with H=(1,3,5,6,6,5,3,1,0), b_4 in {2, 3},
     whose unique L=7 ground state is a PURE product state (or g_3=5,4,3,2 / 6,4,3,2 with ENTANGLED L=7 ray)!
"""

import math
import random
import sys
import time

import numpy as np
import sympy as sp

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def is_pure_product_L7_mod(R, p):
    """
    Computes the unique L=7 ground state (assuming g_7 == 1) in compressed factored form
    and checks if EVERY bond unfolding (0|1..6), (0..1|2..6), ..., (0..5|6) has rank 1!
    Actually even simpler: check via step-by-step left/right single-site contraction spans
    OR reconstruct exact 3^7 = 2187 vector over F_p and check rank of all 6 bipartite cuts!
    3^7 = 2187 is TINY!
    """
    R = np.asarray(R, dtype=np.int64) % p
    K = H.nullspace_mod(R, p)
    G = K
    R3 = R.reshape(4, 3, 3)
    for m in range(3, 8):
        g = G.shape[0]
        if g == 0:
            return False, None
        G3 = G.reshape(g, 3 ** (m - 2), 3)
        M = (np.einsum("tab,kga->gtkb", R3, G3) % p).reshape(3 ** (m - 2) * 4, g * 3)
        ns = H.nullspace_mod(M, p)
        if ns.shape[0] == 0:
            return False, None
        G = (np.einsum("kab,ac->kcb", ns.reshape(ns.shape[0], g, 3), G) % p).reshape(ns.shape[0], 3 ** m)
    if G.shape[0] != 1:
        return None, G.shape[0]
    psi = G[0]  # length 2187
    # Check bipartite Schmidt ranks across all 6 cuts! Pure product iff all 6 ranks == 1!
    ranks = []
    for k in range(1, 7):
        mat = psi.reshape(3 ** k, 3 ** (7 - k))
        # Fast rank-1 check: find first nonzero row, check every other row is proportional!
        nz_rows = np.nonzero(np.any(mat != 0, axis=1))[0]
        if nz_rows.size <= 1:
            ranks.append(1)
            continue
        r0 = mat[nz_rows[0]]
        c0 = int(np.nonzero(r0)[0][0])
        inv_c0 = pow(int(r0[c0]), p - 2, p)
        is_rk1 = True
        for ri in nz_rows[1:]:
            row = mat[ri]
            scale = (int(row[c0]) * inv_c0) % p
            if not np.all((row - scale * r0) % p == 0):
                is_rk1 = False
                break
        ranks.append(1 if is_rk1 else 2)
    return all(r == 1 for r in ranks), ranks


def main():
    t0 = time.time()

    # 1. TRUE Quadruple-Contact Sec 3.1/5 Test!
    print("=== 1. TRUE Quadruple-Contact Sec 3.1/5 Test (P(t) = t^4, F parabolic) ===", flush=True)
    p = 1009
    Sym_bas = np.array([
        [1,0,0, 0,0,0, 0,0,0], [0,0,0, 0,1,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1],
        [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0],
    ], dtype=np.int64)
    # Conics in dual coords (x0, x1, x2):
    # q1(x) = x0 x2 - x1^2 -> symmetric matrix [[0, 0, 1/2], [0, -1, 0], [1/2, 0, 0]] (scale by 2: [0,0,1, 0,-2,0, 1,0,0])
    # Wait: pairing of Sym^2(V^*) matrix M with quadratic form Q: sum_{i,j} M_{ij} Q_{ij} = 0!
    # Wait: for Q = x0 x2 - x1^2, a(t) = (1, t, t^2) has a(t) (x) a(t) with entries:
    #   (0,0)=1, (0,1)=t, (0,2)=t^2, (1,0)=t, (1,1)=t^2, (1,2)=t^3, (2,0)=t^2, (2,1)=t^3, (2,2)=t^4!
    # Check pairing of a(t)(x)a(t) with q1 = [0,0,1, 0,-2,0, 1,0,0]: t^2 - 2 t^2 + t^2 = 0!
    # Check pairing with q2 = [0,0,0, 0,0,0, 0,0,1] (x2^2 = 0!): t^4 = 0 mod t^4!!
    q1 = np.array([0, 0, 1,  0, -2, 0,  1, 0, 0], dtype=np.int64)
    q2 = np.array([0, 0, 0,  0,  0, 0,  0, 0, 1], dtype=np.int64)
    C_q = (np.vstack([q1, q2]) @ Sym_bas.T) % p
    W_quad = (H.nullspace_mod(C_q, p) @ Sym_bas) % p  # 4 x 9: literally span{1, t, t^2, t^3} of a(t)(x)a(t) mod t^4!
    # True parabolic F fixing the quadruple root t=0 (s -> s + c*t, t -> t):
    # (s^2, s*t, t^2) -> (s^2 + 2c*s*t + c^2*t^2, s*t + c*t^2, t^2) => F = [[1, 2c, c^2], [0, 1, c], [0, 0, 1]]!
    # Also test scaling + anti-diagonal swap (for t^2(t-1)^2) and pure parabolic!
    for cname, F in [
        ("Parabolic c=1", np.array([[1, 2, 1], [0, 1, 1], [0, 0, 1]], dtype=np.int64)),
        ("Parabolic c=3 + scale", np.array([[1, 6, 9], [0, 2, 6], [0, 0, 4]], dtype=np.int64)),
        ("Identity", np.eye(3, dtype=np.int64)),
    ]:
        # Verify (F x F) W == W!
        W_FF = np.array([(F @ W_quad[k].reshape(3, 3) @ F.T % p).ravel() for k in range(4)], dtype=np.int64)
        inv_ok = (H.rank_c(np.vstack([W_quad, W_FF]), p) == 4)
        R_q4 = np.array([(W_quad[k].reshape(3, 3) @ F.T % p).ravel() for k in range(4)], dtype=np.int64)
        od, dims, _, dual = H.eval_c_full(R_q4, p, maxL=9, maxPerL=0, maxDualL=6)
        print(f"  [{cname:22s}] (FxF)W==W: {inv_ok} | od={od} H={dims[:9]} dual={dual[:7]}", flush=True)
        assert inv_ok and od == -1 and dims[3] == 7 and dual[4] == 4

    # Complex (t - i)^4 quadruple root check over C: conjugate parabolic F by shift S: t -> t + i!
    S_sh = np.array([[1, 0, 0], [1j, 1, 0], [-1, 2j, 1]], dtype=np.complex128)  # S_sh @ (1,t,t^2) = (1, t+i, (t+i)^2)
    F_base = np.array([[1, 2j, -1], [0, 1, 1j], [0, 0, 1]], dtype=np.complex128)  # parabolic fixing t=0 with complex c=i!
    Fc = S_sh @ F_base @ np.linalg.inv(S_sh)
    # W for (t - i)^4 = (S_sh x S_sh) W_quad (fixing t=0 mapped to t=i)!
    W_q0_c = np.zeros((4, 9), dtype=np.complex128)
    W_q0_c[0, 0] = 1
    W_q0_c[1, 1] = 1; W_q0_c[1, 3] = 1
    W_q0_c[2, 2] = 1; W_q0_c[2, 4] = 1; W_q0_c[2, 6] = 1
    W_q0_c[3, 5] = 1; W_q0_c[3, 7] = 1
    W_ci = np.array([(S_sh @ W_q0_c[k].reshape(3, 3) @ S_sh.T).ravel() for k in range(4)], dtype=np.complex128)
    R_ci = np.array([(W_ci[k].reshape(3, 3) @ Fc.T).ravel() for k in range(4)], dtype=np.complex128)
    Hc, _ = H.hilbert_complex(R_ci, max_L=8, max_L_per=2)
    Kc = H.svd_nullspace(R_ci)
    dc, _ = H.hilbert_complex(Kc, max_L=6, max_L_per=2)
    print(f"  [Complex (t-i)^4 + Fc  ] H={Hc[:9]} dual={dc[:7]}", flush=True)

    # 2. Exact H3 witness check (correct index 5 for yz!)
    print("\n=== 2. Exact Verification of Sec 11 H3 Witness (xy-yx, xx, zx-yy, zz-yz) ===", flush=True)
    R_H3 = np.array([
        [0, 1, 0,  -1, 0, 0,  0, 0, 0],  # xy - yx
        [1, 0, 0,   0, 0, 0,  0, 0, 0],  # xx
        [0, 0, 0,   0,-1, 0,  1, 0, 0],  # zx - yy
        [0, 0, 0,   0, 0,-1,  0, 0, 1],  # zz - yz  (yz = (1,2) = index 5!)
    ], dtype=np.int64)
    od_h3, H_h3, per_h3, dual_h3 = H.eval_c_full(R_H3, 1009, maxL=9, maxPerL=6, maxDualL=6)
    print(f"  H3 witness p=1009: od={od_h3} H={H_h3[:8]} per={per_h3[:7]} dual={dual_h3[:6]} (claimed H=(1,3,5,5,3,1,0))", flush=True)

    # 3. Sec 12 #2 Corner Cases: B_0 = C a with BOTH n,q != 0 & Sec 6.3.1 qr=1 (p=qs vs p!=qs)
    print("\n=== 3. Sec 12 #2 Targeted Corner Cases (Sec 6.2 n,q!=0 & Sec 6.3.1 qr=1) ===", flush=True)
    # Sec 6.2 with n,q != 0 and p=0 or p!=0:
    maxL_nq, brk_nq = 0, 0
    for p_m in [5, 7, 11]:
        for pp in [0, 1, 2]:
            for mm in [1, 2, 3]:
                for qq in [1, 2, 3]:
                    for nn in [1, 2, 3]:
                        R = np.array([
                            [-pp, 0, 0, 1, -mm, 0, 0, 0, 0],
                            [-qq, 0, 0, 0, -nn, 0, 1, 0, 0],
                            [  0, 0, 0, 0,   0, 0, 0, 1, 0],
                            [  0, 0, 0, 0,   0, 0, 0, 0, 1],
                        ], dtype=np.int64) % p_m
                        od, dims, _, _ = H.eval_c_full(R, p_m, maxL=10, maxPerL=0, maxDualL=0)
                        if od > 0:
                            maxL_nq = max(maxL_nq, od)
                            if od >= 8:
                                brk_nq += 1
    # Sec 6.3.1 specifically on qr == 1 (both p == q*s [should be INFINITE!] and p != q*s [should have g3<=5 or inf!]):
    s631_qr1_eq_fin, s631_qr1_ne_g3ge6 = 0, 0
    for p_m in [5, 7, 11]:
        for qq in range(1, p_m):
            rr = pow(qq, p_m - 2, p_m)
            for ss in range(p_m):
                for pp in range(p_m):
                    R = np.array([
                        [-pp, 0, 0,  1, 0, 0,  0, 0,  0],
                        [  0, 0, 0,  0, 1, 0,  0, 0,  0],
                        [-qq, 0, 0,  0, 0, 0,  1, 0,-rr],
                        [  0, 0, 0,  0, 0, 0,  0, 1,-ss],
                    ], dtype=np.int64) % p_m
                    od, dims, _, _ = H.eval_c_full(R, p_m, maxL=10, maxPerL=0, maxDualL=0)
                    if pp == (qq * ss) % p_m:
                        if od > 0:
                            s631_qr1_eq_fin += 1
                    else:
                        if od > 0 and dims[3] >= 6:
                            s631_qr1_ne_g3ge6 += 1
    print(f"  Sec 6.2 (n,q!=0, 243 configs): max_fin_L={maxL_nq}, D>=8 breaks={brk_nq}", flush=True)
    print(f"  Sec 6.3.1 EXHAUSTIVE qr=1 over F_5,F_7,F_11: (p=qs finite breaks)={s631_qr1_eq_fin}, (p!=qs g3>=6 fin breaks)={s631_qr1_ne_g3ge6}", flush=True)

    # 4. Sec 11 PURITY ASSAULT on D=8!
    # Check 8A, 8B, 8C, 8D, 8E + harvest 600 diverse D=8 specimens across F_5, F_7 and check exact L=7 purity vs b_4!
    print("\n=== 4. Sec 11 Purity Assault on D=8 (Specifically Hunting (6,6,5,3) Pure with b_4 in {2,3}!) ===", flush=True)
    lib = H.build_wave6_killer_library()
    R_8D = np.array([
        [-1,  0, 0,   0,  0, 0,  -1, 0,  1],
        [-2,  0, 0,   0,  0, 2,   1, 0, -1],
        [ 1, -5, 0,   0,  4, 0,  -1, 0,  1],
        [ 3, -4, 0,   0, -4, 2,  -3, 4,  0],
    ], dtype=np.int64)
    R_8E = np.array([
        [-1,  0, 0,   0,  0, 0,  -1,  0,  1],
        [-2,  0, 0,   0,  0, 2,   1,  0, -1],
        [ 3, -4, 0,   0, -4, 2,  -3,  4,  0],
        [ 1, -8, 0,   0,  8, 0,   1, -4,  2],
    ], dtype=np.int64)
    for name, R in [
        ("8A", np.round(lib["8A_hQutritRank4Open"].real).astype(np.int64)),
        ("8B", np.round(lib["8B_nonpalindromic_L8"].real).astype(np.int64)),
        ("8C", np.round(lib["8C_ISO3_Keff5_5_L8"].real).astype(np.int64)),
        ("8D", R_8D),
        ("8E", R_8E),
    ]:
        od, dims, _, dual = H.eval_c_full(R, 1009, maxL=9, maxPerL=0, maxDualL=5)
        pure, rks = is_pure_product_L7_mod(R, 1009)
        print(f"  [{name}] H={dims[:9]} b4={dual[4]} pure_L7={pure} cut_ranks={rks}", flush=True)

    # Harvest diverse D=8 over F_5 & F_7 via SA and check purity vs (g3,g4,g5,g6,b4)!
    rng = random.Random(112233)
    seeds = [
        np.round(lib["8A_hQutritRank4Open"].real).astype(np.int64),
        np.round(lib["8B_nonpalindromic_L8"].real).astype(np.int64),
        np.round(lib["8C_ISO3_Keff5_5_L8"].real).astype(np.int64),
        R_8D, R_8E,
    ]
    purity_table = {}
    purity_breaks = []
    tP = time.time()
    for p_m in [5, 7]:
        H.get_c_lib().init_mod(p_m)
        seen_R = set()
        for rst in range(90):
            if time.time() - tP > 9.0:
                break
            R = (seeds[rst % len(seeds)] % p_m).astype(np.int32).copy()
            for _ in range(rng.choice([1, 2])):
                R[rng.randrange(4), rng.randrange(9)] = rng.randrange(p_m)
            if H.rank_c(R, p_m) < 4:
                continue
            od, dims, _, dual = H.eval_c_full(R, p_m, maxL=9, maxPerL=0, maxDualL=5)
            sc = (od * 30.0 + (40.0 if (od == 8 and dims[4] == 6 and dual[4] >= 2) else 0.0)) if od > 0 else -40.0
            for step in range(180):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p_m)
                if H.rank_c(R2, p_m) < 4:
                    continue
                od2, dims2, _, dual2 = H.eval_c_full(R2, p_m, maxL=9, maxPerL=0, maxDualL=5)
                if od2 == 8:
                    key = tuple(R2.ravel().tolist())
                    if key not in seen_R and len(seen_R) < 450:
                        seen_R.add(key)
                        pure, rks = is_pure_product_L7_mod(R2, p_m)
                        pt = (dims2[3], dims2[4], dims2[5], dims2[6], dual2[4], pure)
                        purity_table[pt] = purity_table.get(pt, 0) + 1
                        # Check Sec 11 claims:
                        # (5,4,3,2) -> pure; (6,4,3,2) -> pure; (6,6,5,3) & pure -> b_4 == 1!
                        bad = (
                            (dims2[3] == 5 and not pure)
                            or (dims2[3] == 6 and dims2[4] == 4 and not pure)
                            or (dims2[3] == 6 and dims2[4] == 6 and pure and dual2[4] != 1)
                        )
                        if bad:
                            purity_breaks.append((p_m, pt, R2.tolist()))
                            print(f"  [!!! SEC 11 PURITY BROKEN !!!] p={p_m} (g3,g4,g5,g6,b4,pure)={pt} R={R2.tolist()}", flush=True)
                sc2 = (od2 * 30.0 + (40.0 if (od2 == 8 and dims2[4] == 6 and dual2[4] >= 2) else 0.0)) if od2 > 0 else -40.0
                if sc2 >= sc or rng.random() < 0.08:
                    R, sc = R2, sc2
    print(f"  [Purity Audit Distribution (g3,g4,g5,g6,b4,pure)]:", flush=True)
    for k, v in sorted(purity_table.items()):
        print(f"    {k}: {v}", flush=True)
    print(f"  [Purity BREAKS]: {len(purity_breaks)} ({time.time()-t0:.1f}s total)", flush=True)


if __name__ == "__main__":
    main()
