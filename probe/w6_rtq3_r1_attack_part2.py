#!/usr/bin/env python3
"""
PU2 Wave 6 — Ruthless Red-Team Attack Part 2 (`w6_rtq3_r1_attack_part2.py`)
Owner: redteam-qutrit (runs strictly on High-RAM VM B `c79823`, 8 CPUs, <= 55s total!)

Covers Attacks 4, 5, 6, 7 cleanly without SymPy loops:
  - Attack 4: Fast Sec 1 Edge Inequality + Sec 5 Narrow Slice + exact Q/C quadruple-root P(t)=t^4,
              t^2(t-1)^2, t^3(t-1), rank-2/rank-3 conics, and sheared single-line family!
  - Attack 5: Exact Q/F_p/C verification of 8E (Sec 10.3) & H3 sharp witness (Sec 11),
              PLUS 8-CPU C-speed assault on Sec 11's extra D=8 classification table
              (hunting D=8 with g_4=5, g_7>1, or ANY omitted (g3,g4,g5,g6,g7,b4) profile!).
  - Attack 6: 8-CPU parallel C-speed SA (millions of evals!) hunting:
              D >= 9 | g3=4 D>=8 | g3=5 D>=9 | H3 (R cap Lambda^2 != 0) D>=7 |
              finite (g4,g5,g6,g7)=(6,5,4,3) with G_8 != 0!
  - Attack 7: Targeted Sec 12 corner-case breaker + Complex/Cyclotomic SVD perturbation around 8A-8E!
"""

import math
import multiprocessing as mp
import os
import random
import sys
import time

import numpy as np
import sympy as sp

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def fast_cLast_rank_dual_mod(R, p):
    """Fast F_p check of max_{z in F_p^3} rank(cLast(z): G_3(h^!) -> R) and cFirst(z)."""
    R = np.asarray(R, dtype=np.int64) % p
    K = H.nullspace_mod(R, p)
    K3 = K.reshape(K.shape[0], 3, 3)
    rows_c = []
    for k in range(K.shape[0]):
        for c in range(3):
            v = np.zeros(27, dtype=np.int64)
            v[c::3] = K3[k].ravel()  # wait: a*9 + b*3 + c
            rows_c.append(v)
        for a in range(3):
            v = np.zeros(27, dtype=np.int64)
            v[a * 9:(a + 1) * 9] = K3[k].ravel()
            rows_c.append(v)
    G3d = H.nullspace_mod(np.array(rows_c, dtype=np.int64), p)
    g3d = G3d.shape[0]
    if g3d == 0:
        return 0, 0, 0
    G3t = G3d.reshape(g3d, 3, 3, 3)
    # Test 8 random z in F_p^3 (and basis vectors) for max rank of cFirst(z), cLast(z)
    zs = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [1, 2 % p, 3 % p], [1, 3 % p, 2 % p]]
    max_L, max_R = 0, 0
    for z in zs:
        zv = np.array(z, dtype=np.int64) % p
        ML = np.einsum("a,jabc->jbc", zv, G3t).reshape(g3d, 9) % p
        MR = np.einsum("c,jabc->jab", zv, G3t).reshape(g3d, 9) % p
        rL = H.rank_c(ML, p)
        rR = H.rank_c(MR, p)
        if rL > max_L:
            max_L = rL
        if rR > max_R:
            max_R = rR
        if max_L == g3d and max_R == g3d:
            break
    return g3d, max_L, max_R


# ============================================================================
# Attack 4: Fast Sec 1 Edge Inequality + Sec 5 Exact Degenerate Controls
# ============================================================================

def attack_4_fast():
    print("\n================ [ATTACK 4] Sec 1 Edge Ineq + Sec 5 Narrow Slice & Degenerate Quartics ================", flush=True)
    t0 = time.time()
    rng = random.Random(777888)
    lib = H.build_wave6_killer_library()
    R_omega = np.round(lib["hOmegaKoszul_g3_7_g4d_4"].real).astype(np.int64)

    # 4A. Exact char-0 (p=1009 & C-SVD) checks on Sec 3.1 / Sec 5 degenerate families:
    # (i) Nonreduced quartics P(t) = t^4 (quadruple root!), t^3(t-1), t^2(t-1)^2, t^2(t^2+1)
    #     WITH arbitrary invertible twists F (including Jordan blocks and non-diagonalizable F!)
    print("  [4A] Exact char-0 (p=1009 + C-SVD) nonreduced quartics & sheared single-line & rank-2/3 conics:", flush=True)
    deg_breaks = 0
    F_list = [
        ("Id", np.eye(3, dtype=np.int64)),
        ("Jordan3", np.array([[1, 1, 0], [0, 1, 1], [0, 0, 1]], dtype=np.int64)),
        ("AntiDiag", np.array([[0, 0, 1], [0, -1, 0], [1, 0, 0]], dtype=np.int64)),
        ("Shear", np.array([[1, 2, 3], [0, 1, -1], [0, 0, 2]], dtype=np.int64)),
        ("Generic", np.array([[2, 1, -1], [1, 3, 2], [-1, 1, 4]], dtype=np.int64)),
    ]
    P_list = [
        ("t^4 (quadruple!)", (0, 0, 0, 0)),
        ("t^3(t-1)", (0, 0, 0, -1)),
        ("t^2(t-1)^2", (0, 0, 1, -2)),
        ("t^2(t^2+1)", (0, 0, 1, 0)),
        ("(t^2+1)^2", (1, 0, 2, 0)),
        ("t^4-1 (distinct)", (-1, 0, 0, 0)),
    ]
    for pname, (c0, c1, c2, c3) in P_list:
        R_hank = np.zeros((4, 9), dtype=np.int64)
        R_hank[0, 2] = 1
        R_hank[1, 1] = -1; R_hank[1, 5] = 1
        R_hank[2, 0] = 1; R_hank[2, 4] = -1; R_hank[2, 8] = 1
        R_hank[3, 3] = 1; R_hank[3, 7] = -1
        R_hank[0, 6] = -c0; R_hank[1, 6] = -c1; R_hank[2, 6] = -c2; R_hank[3, 6] = -c3
        for fname, F in F_list:
            # Wait: check BOTH R = (1 x F) R_hank AND generic (1 x F) W where W = Sym^2_4!
            R_tw = np.array([(R_hank[k].reshape(3, 3) @ F).ravel() for k in range(4)], dtype=np.int64)
            od, dims, _, dual = H.eval_c_full(R_tw, 1009, maxL=9, maxPerL=0, maxDualL=5)
            # Check if generic D_3(H) >= 2!
            # Wait: for R_hank itself (F=Id), K contains K_4 = <e_i f_j + e_{i+1} f_{j+1}>,
            # so for H_0 = ker(e_2^*), dim D_3(H_0) >= 2! Does it stay >= 2 for GENERIC H?
            if dims[3] == 7 and dual[4] <= 3:
                mrc = H.min_slice_rc_c(R_tw, 1009) if False else None
                g3d, mL, mR = fast_cLast_rank_dual_mod(R_tw, 1009)
                print(f"    [ALERT!] {pname} F={fname}: od={od} H={dims[:8]} dual={dual[:6]} g3d_rk={(g3d,mL,mR)}", flush=True)
                if mL == 4 and mR == 4:
                    deg_breaks += 1
            if od > 0 and dims[3] >= 7:
                deg_breaks += 1
                print(f"    [!!! FINITE g3>=7 !!!] {pname} F={fname}: od={od} H={dims[:8]} dual={dual[:6]}", flush=True)

    # Also test Sec 3.1 directly: build K_4 + M_5 where R_tw has dim D_3(H) >= 2 for GENERIC H!
    # That's literally R = (1 x F) W with (F x F) W = W, including Jordan F and quadruple-root W!
    # Check W = annihilator of TWO conics tangent to order 4 (Wait: two distinct conics in P^2 intersect in 4 pts w/ mult,
    # e.g. x0 x2 - x1^2 = 0 and x0 x2 - x1^2 + x2^2 = 0 -> quadruple intersection at (1:0:0)!!):
    q1 = np.array([0, 0, 1,  0, -2, 0,  1, 0, 0], dtype=np.int64)  # x0 x2 - x1^2 (symmetric pairing)
    q2 = np.array([0, 0, 1,  0, -2, 0,  1, 0, 2], dtype=np.int64)  # x0 x2 - x1^2 + x2^2 (quadruple contact!)
    # W <= Sym^2(V^*) annihilating q1 and q2:
    Sym_bas = np.array([
        [1,0,0, 0,0,0, 0,0,0], [0,0,0, 0,1,0, 0,0,0], [0,0,0, 0,0,0, 0,0,1],
        [0,1,0, 1,0,0, 0,0,0], [0,0,1, 0,0,0, 1,0,0], [0,0,0, 0,0,1, 0,1,0],
    ], dtype=np.int64)
    # Pairing of Sym_bas with q1, q2 (in F_1009):
    C_q = np.vstack([q1, q2]) @ Sym_bas.T % 1009
    W_quad = (H.nullspace_mod(C_q, 1009) @ Sym_bas) % 1009  # 4 x 9
    # Any F preserving span(q1, q2) satisfies (F x F) W = W!
    # e.g. parabolic automorphism of x0 x2 - x1^2 fixing (1:0:0): F = [[1, 1, 1/2], [0, 1, 1], [0, 0, 1]] (x2 -> x2, x1 -> x1+x2, x0 -> x0+x1+x2/2)!
    inv2 = pow(2, 1007, 1009)
    F_para = np.array([[1, 1, inv2], [0, 1, 1], [0, 0, 1]], dtype=np.int64) % 1009
    R_quad4 = np.array([(W_quad[k].reshape(3, 3) @ F_para % 1009).ravel() for k in range(4)], dtype=np.int64)
    od_q4, dims_q4, _, dual_q4 = H.eval_c_full(R_quad4, 1009, maxL=9, maxPerL=0, maxDualL=5)
    print(f"    [Quadruple-contact Sec 3.1/5 test]: od={od_q4} H={dims_q4[:8]} dual={dual_q4[:6]} (claimed b4>=4!)", flush=True)
    if dual_q4[4] < 4 or od_q4 > 0:
        deg_breaks += 1

    # Also test Sec 5 single-line sheared family over p=1009 (exact char 0):
    sl_tested, sl_g37, sl_breaks = 0, 0, 0
    for _ in range(400):
        phi1 = [rng.randrange(-3, 4), rng.randrange(-3, 4)]
        phi2 = [rng.randrange(-3, 4), rng.randrange(-3, 4)]
        ell = [rng.randrange(-3, 4), rng.randrange(-3, 4)]
        # Nondegenerate P with P00=0, P01=1 (or arbitrary nondegenerate)
        P_m = [0, 1, rng.randrange(-3, 4) or 1, rng.randrange(-3, 4)]
        if P_m[2] == 0:
            P_m[2] = 1
        R_sl = np.array([
            [0, 0, 0,   0, 0, 0,   0, 0, 1],
            [0, 0, -phi1[0], 0, 0, -phi1[1], 1, 0, 0],
            [0, 0, -phi2[0], 0, 0, -phi2[1], 0, 1, 0],
            [P_m[0], P_m[1], ell[0], P_m[2], P_m[3], ell[1], 0, 0, 0],
        ], dtype=np.int64)
        sl_tested += 1
        od, dims, _, dual = H.eval_c_full(R_sl, 1009, maxL=9, maxPerL=0, maxDualL=5)
        if dims[3] == 7:
            sl_g37 += 1
            if dual[4] < 4 or od > 0:
                sl_breaks += 1
                print(f"    [!!! SEC 5 SINGLE-LINE BROKEN !!!] od={od} H={dims[:8]} dual={dual[:6]} R={R_sl.tolist()}", flush=True)
    print(f"    [Sec 5 single-line char-0] tested={sl_tested}, g3==7 hits={sl_g37}, b4<4_or_fin_BREAKS={sl_breaks}", flush=True)

    # 4B. Fast F_5, F_7 Edge Inequality & Narrow Slice sweep across 1,500+ g_3=7 systems!
    edge_checked, edge_breaks, narrow_breaks, g37_bijective = 0, 0, 0, 0
    for p in [3, 5, 7]:
        H.get_c_lib().init_mod(p)
        P2 = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, b) for b in range(p)] + [(0, 0, 1)]
        cand_Rs = [R_omega % p]
        for _ in range(300):
            A = [np.array([[rng.randrange(p) for _ in range(2)] for _ in range(2)], dtype=np.int64) for _ in range(3)]
            Rm = np.zeros((4, 9), dtype=np.int64)
            for a in range(3):
                for b in range(3):
                    Rm[:, 3 * a + b] = ((A[a] @ A[b]) % p).ravel()
            if H.rank_c(Rm, p) == 4:
                cand_Rs.append(Rm)
        # Also mutated sparse g_3=7!
        for _ in range(400):
            Rm = np.zeros((4, 9), dtype=np.int64)
            for i in range(4):
                u = [rng.randrange(p) for _ in range(3)]
                v = [rng.randrange(p) for _ in range(3)]
                for a in range(3):
                    for b in range(3):
                        Rm[i, 3 * a + b] = (u[a] * v[b]) % p
                if rng.random() < 0.5:
                    Rm[i, rng.randrange(9)] = (Rm[i, rng.randrange(9)] + rng.randrange(1, p)) % p
            if H.rank_c(Rm, p) == 4:
                cand_Rs.append(Rm)

        for R in cand_Rs:
            od, dims, _, dual = H.eval_c_full(R, p, maxL=9, maxPerL=0, maxDualL=5)
            if dims[3] != 7:
                continue
            g3d, mL, mR = fast_cLast_rank_dual_mod(R, p)
            if mR == 4:
                g37_bijective += 1
                if mL == 4 and dual[4] <= 3 and H.min_slice_rc_c(R, p) >= 2:
                    narrow_breaks += 1
                    print(f"  [!!! SEC 5 NARROW SLICE HIT !!!] p={p} od={od} H={dims[:8]} dual={dual[:6]}", flush=True)
                # Verify Edge Inequality on EVERY F_p edge!
                R3 = R.reshape(4, 3, 3)
                rplus = {}
                for u in P2:
                    uv = np.array(u, dtype=np.int64)
                    rplus[u] = H.rank_c(np.einsum("a,tab->tb", uv, R3) % p, p)
                for u in P2:
                    if rplus[u] > 2:
                        continue
                    uv = np.array(u, dtype=np.int64)
                    ker_u = H.nullspace_mod(np.einsum("a,tab->tb", uv, R3) % p, p)
                    for row in ker_u:
                        nz = int(np.nonzero(row)[0][0])
                        v = tuple(((row * pow(int(row[nz]), p - 2, p)) % p).tolist())
                        edge_checked += 1
                        if rplus[u] + rplus[v] > 4:
                            edge_breaks += 1
                            print(f"  [!!! SEC 1 EDGE INEQ BROKEN !!!] p={p} r+(u)={rplus[u]} r+(v)={rplus[v]}", flush=True)
    print(f"  [4B Fast Edge Ineq & Narrow Slice] g37_bij={g37_bijective}, edges={edge_checked:,}, "
          f"edge_breaks={edge_breaks}, narrow_breaks={narrow_breaks}, deg_breaks={deg_breaks + sl_breaks} ({time.time()-t0:.1f}s)", flush=True)
    return edge_breaks + narrow_breaks + deg_breaks + sl_breaks


# ============================================================================
# Attack 5: Verify 8E & H3 Witness + Sec 12 Edge-Case Audit
# ============================================================================

def attack_5_verify_8E_and_H3():
    print("\n================ [ATTACK 5] Exact Q/C Verification of 8E (Sec 10.3) & H3 Witness (Sec 11) ================", flush=True)
    R_8E = np.array([
        [-1,  0, 0,   0,  0, 0,  -1,  0,  1],
        [-2,  0, 0,   0,  0, 2,   1,  0, -1],
        [ 3, -4, 0,   0, -4, 2,  -3,  4,  0],
        [ 1, -8, 0,   0,  8, 0,   1, -4,  2],
    ], dtype=np.int64)
    od1, H1, per1, dual1 = H.eval_c_full(R_8E, 1009, maxL=11, maxPerL=7, maxDualL=7)
    od2, H2, _, dual2 = H.eval_c_full(R_8E, 2003, maxL=11, maxPerL=0, maxDualL=7)
    Hc, perc = H.hilbert_complex(R_8E.astype(np.complex128), max_L=10, max_L_per=7)
    st_8e, _ = H.verify_smooth_cubic(R_8E, p=None)
    # Check l (x) l in R_8E where l = (0, 4, -3)
    ell = np.array([0, 4, -3], dtype=np.int64)
    ll = np.outer(ell, ell).ravel()
    ll_in_R = (sp.Matrix(np.vstack([R_8E, ll]).tolist()).rank() == 4)
    print(f"  8E p=1009: od={od1} H={H1[:10]} per={per1[:8]} dual={dual1[:8]}", flush=True)
    print(f"  8E p=2003: od={od2} H={H2[:10]} dual={dual2[:8]} | C-SVD={Hc[:10]}", flush=True)
    print(f"  8E cubic_Q={st_8e}, (0,4,-3)^(x)2 in R_8E={ll_in_R}", flush=True)

    # Verify Sec 11 H3 witness: xy-yx, xx, zx-yy, zz-yz
    R_H3 = np.array([
        [0, 1, 0,  -1, 0, 0,  0, 0, 0],  # xy - yx
        [1, 0, 0,   0, 0, 0,  0, 0, 0],  # xx
        [0, 0, 0,   0,-1, 0,  1, 0, 0],  # zx - yy
        [0, 0, 0,   0, 0, 0,  0,-1, 1],  # zz - yz
    ], dtype=np.int64)
    od_h3, H_h3, per_h3, dual_h3 = H.eval_c_full(R_H3, 1009, maxL=9, maxPerL=6, maxDualL=6)
    print(f"  H3 witness p=1009: od={od_h3} H={H_h3[:8]} per={per_h3[:7]} dual={dual_h3[:6]}", flush=True)
    return R_8E


# ============================================================================
# Attack 6: 8-CPU Massive Parallel C-Speed Hunt for:
#   - ANY D >= 9 (cutoff > 8!)
#   - ANY g_3 = 4 with D >= 8
#   - ANY g_3 = 5 with D >= 9
#   - ANY H3 (R cap Lambda^2 != 0) with D >= 7
#   - ANY Sec 11 D=8 table counterexample: (g_3,g_4,g_5,g_6,g_7,b_4) NOT in:
#       (5,4,3,2,1, 0 or 1), (6,4,3,2,1, 3), (6,6,5,3,1, 1 or 2 or 3)!
#   - ANY finite (g_4,g_5,g_6,g_7) == (6,5,4,3) with G_8 != 0!
# ============================================================================

ALLOWED_D8 = {
    (5, 4, 3, 2, 1, 0),
    (5, 4, 3, 2, 1, 1),
    (6, 4, 3, 2, 1, 3),
    (6, 6, 5, 3, 1, 1),
    (6, 6, 5, 3, 1, 2),
    (6, 6, 5, 3, 1, 3),
}


def _worker_mega(args):
    wid, p, mode, budget_s, seed_mats = args
    rng = random.Random(2026900 + wid * 131 + p * 17)
    lib_c = H.get_c_lib()
    lib_c.init_mod(p)
    t0 = time.time()
    evals = 0
    max_L = 0
    d8_seen = 0
    d8_profiles = {}
    cutoff_breaks = []
    sec11_breaks = []
    g6543_hits = []

    while time.time() - t0 < budget_s:
        if mode == "H3_skew":
            R = np.zeros((4, 9), dtype=np.int32)
            R[0] = [0, 0, 0,  0, 0, 1,  0, p - 1, 0]
            for i in range(1, 4):
                if rng.random() < 0.5:
                    for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                        R[i, j] = rng.randrange(1, p)
                else:
                    R[i] = [rng.randrange(p) for _ in range(9)]
        elif seed_mats and rng.random() < 0.45:
            R = (np.array(seed_mats[rng.randrange(len(seed_mats))], dtype=np.int32) % p).copy()
            for _ in range(rng.choice([1, 2, 3])):
                R[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
        else:
            R = np.zeros((4, 9), dtype=np.int32)
            if rng.random() < 0.55:
                for i in range(4):
                    for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                        R[i, j] = rng.randrange(1, p)
            else:
                R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
        if H.rank_c(R, p) < 4:
            continue

        need_dual = (mode == "sec11_D8")
        od, dims, _, dual = H.eval_c_full(R, p, maxL=11, maxPerL=0, maxDualL=(5 if need_dual else 0))

        def score_fn(odv, dv, duv):
            if mode == "g3_4":
                if dv[3] != 4:
                    return -abs(dv[3] - 4) * 50.0
                return (100.0 + odv * 30.0 + dv[6] * 6.0) if odv > 0 else (10.0 - (dv[8] if dv[8] >= 0 else 40))
            elif mode == "g3_5":
                if dv[3] != 5:
                    return -abs(dv[3] - 5) * 50.0
                return (100.0 + odv * 30.0 + dv[7] * 10.0) if odv > 0 else (10.0 - (dv[8] if dv[8] >= 0 else 40))
            elif mode == "H3_skew":
                return (odv * 25.0 + dv[5] * 6.0) if odv > 0 else (-dv[8] * 0.5 if dv[8] >= 0 else -40.0)
            elif mode == "sec11_D8":
                # Hunt D=8 with unusual g_4==5, g_7>=2, or weird b_4!
                if odv >= 9:
                    return 5000.0
                if odv == 8:
                    bonus = 0.0
                    if dv[4] == 5: bonus += 200.0
                    if dv[7] >= 2: bonus += 200.0
                    if duv and (dv[3], dv[4], dv[5], dv[6], dv[7], duv[4]) not in ALLOWED_D8:
                        bonus += 1000.0
                    return 300.0 + bonus + dv[4] * 5.0 + dv[7] * 15.0
                if odv > 0:
                    return odv * 30.0 + (20.0 if dv[4] == 5 else 0.0) + dv[6] * 5.0
                return - (dv[9] if dv[9] >= 0 else 50) * 0.6
            else:  # general_L9 & (6,5,4,3)
                if odv >= 9:
                    return 5000.0
                if odv > 0:
                    b6543 = 40.0 if (dv[4] == 6 and dv[5] == 5 and dv[6] >= 4) else 0.0
                    return odv * 30.0 + dv[7] * 12.0 + b6543
                return - (dv[9] if dv[9] >= 0 else 50) * 0.6

        sc = score_fn(od, dims, dual)
        for step in range(450):
            if step % 100 == 0 and time.time() - t0 >= budget_s:
                break
            R2 = R.copy()
            i_lo = 1 if mode == "H3_skew" else 0
            if rng.random() < 0.8:
                R2[rng.randrange(i_lo, 4), rng.randrange(9)] = rng.randrange(p)
            else:
                i1, i2 = rng.sample(range(i_lo, 4), 2) if (4 - i_lo) >= 2 else (1, 2)
                R2[i1] = (R2[i1] + rng.randrange(1, p) * R2[i2]) % p
            if H.rank_c(R2, p) < 4:
                continue
            evals += 1
            od2, dims2, _, dual2 = H.eval_c_full(R2, p, maxL=11, maxPerL=0, maxDualL=(5 if need_dual else 0))
            if od2 > 0:
                if od2 > max_L:
                    max_L = od2
                if (mode == "general_L9" and od2 >= 9) or (mode == "g3_4" and dims2[3] == 4 and od2 >= 8) \
                        or (mode == "g3_5" and dims2[3] == 5 and od2 >= 9) or (mode == "H3_skew" and od2 >= 7) \
                        or (mode == "sec11_D8" and od2 >= 9):
                    cutoff_breaks.append((mode, p, od2, dims2[:od2 + 1], R2.tolist()))
                    return (wid, mode, p, evals, max_L, d8_seen, d8_profiles, cutoff_breaks, sec11_breaks, g6543_hits)
                if dims2[4] == 6 and dims2[5] == 5 and dims2[6] == 4 and dims2[7] == 3 and dims2[8] >= 1:
                    g6543_hits.append((p, od2, dims2[:od2 + 1], R2.tolist()))
                if od2 == 8:
                    d8_seen += 1
                    if not need_dual:
                        _, _, _, dual2 = H.eval_c_full(R2, p, maxL=9, maxPerL=0, maxDualL=5)
                    prof = (dims2[3], dims2[4], dims2[5], dims2[6], dims2[7], dual2[4])
                    d8_profiles[prof] = d8_profiles.get(prof, 0) + 1
                    if prof not in ALLOWED_D8 and len(sec11_breaks) < 3:
                        sec11_breaks.append((p, prof, dims2[:10], dual2[:6], R2.tolist()))
            sc2 = score_fn(od2, dims2, dual2)
            temp = max(0.08, 2.5 * (1.0 - step / 450))
            if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                R, sc = R2, sc2

    return (wid, mode, p, evals, max_L, d8_seen, d8_profiles, cutoff_breaks, sec11_breaks, g6543_hits)


def attack_6_and_7(R_8D, R_8E):
    print("\n================ [ATTACK 6] 8-CPU Parallel Mega-Hammer (Cutoff + Sec 11 D=8 Table + H3) ================", flush=True)
    lib = H.build_wave6_killer_library()
    seeds_L8 = [
        np.round(lib["8A_hQutritRank4Open"].real).astype(np.int64).tolist(),
        np.round(lib["8B_nonpalindromic_L8"].real).astype(np.int64).tolist(),
        np.round(lib["8C_ISO3_Keff5_5_L8"].real).astype(np.int64).tolist(),
        R_8D.tolist(), R_8E.tolist(),
    ]
    seeds_g3_4 = [np.round(lib["R_smooth_L7_g3_4"].real).astype(np.int64).tolist()]
    seeds_g3_5 = [R_8D.tolist(), R_8E.tolist()]

    jobs = [
        (0, 5,  "general_L9", 20.0, seeds_L8),
        (1, 7,  "general_L9", 20.0, seeds_L8),
        (2, 11, "sec11_D8",   20.0, seeds_L8),
        (3, 5,  "sec11_D8",   20.0, seeds_L8),
        (4, 7,  "sec11_D8",   20.0, seeds_L8),
        (5, 5,  "g3_4",       20.0, seeds_g3_4),
        (6, 7,  "g3_5",       20.0, seeds_g3_5),
        (7, 7,  "H3_skew",    20.0, []),
    ]
    t0 = time.time()
    with mp.Pool(8) as pool:
        results = pool.map(_worker_mega, jobs)

    tot_evals = sum(r[3] for r in results)
    tot_d8 = sum(r[5] for r in results)
    merged_d8 = {}
    all_cutoff_breaks = []
    all_sec11_breaks = []
    all_g6543 = []
    for wid, mode, p, ev, mL, d8s, d8p, cb, s11b, g65 in results:
        print(f"  Worker {wid} [{mode:10s} F_{p:2d}]: evals={ev:8,d} max_L={mL} D8_hits={d8s:5d} "
              f"cutoff_BRK={len(cb)} sec11_BRK={len(s11b)}", flush=True)
        for k, v in d8p.items():
            merged_d8[k] = merged_d8.get(k, 0) + v
        all_cutoff_breaks.extend(cb)
        all_sec11_breaks.extend(s11b)
        all_g6543.extend(g65)

    print(f"  [8-CPU TOTAL] evals={tot_evals:,} in {time.time()-t0:.1f}s | D=8 hits={tot_d8:,}", flush=True)
    print(f"  [D=8 Profile Distribution (g3,g4,g5,g6,g7,b4)]:", flush=True)
    for k, v in sorted(merged_d8.items(), key=lambda x: -x[1]):
        mark = "<<< OUTSIDE SEC 11 TABLE!" if k not in ALLOWED_D8 else ""
        print(f"    {k}: {v:,} {mark}", flush=True)
    for b in all_cutoff_breaks:
        print(f"  [!!! CUTOFF BREAK !!!] {b}", flush=True)
    for b in all_sec11_breaks[:5]:
        print(f"  [!!! SEC 11 TABLE BREAK !!!] p={b[0]} prof={b[1]} H={b[2]} dual={b[3]} R={b[4]}", flush=True)

    # Attack 7: Complex / Cyclotomic SVD Perturbation around 8A, 8B, 8C, 8D, 8E hunting L >= 9 OR Sec 11 breaks over C!
    print("\n================ [ATTACK 7] Complex / Cyclotomic SVD Perturbation (8A, 8B, 8C, 8D, 8E) ================", flush=True)
    z3 = np.exp(2j * np.pi / 3)
    z5 = np.exp(2j * np.pi / 5)
    phases = [1j, -1j, z3, z3**2, z5, 1 + 1j, 0.5 - 0.5j, 2 + 1j]
    nprng = np.random.default_rng(202699)
    c_tested, c_l9, c_s11 = 0, 0, 0
    for name, base in [
        ("8A", lib["8A_hQutritRank4Open"]),
        ("8B", lib["8B_nonpalindromic_L8"]),
        ("8C", lib["8C_ISO3_Keff5_5_L8"]),
        ("8D", R_8D.astype(np.complex128)),
        ("8E", R_8E.astype(np.complex128)),
    ]:
        for tr in range(80):
            M = base.copy()
            if tr < 40:
                nzs = list(zip(*np.nonzero(base)))
                i, j = nzs[tr % len(nzs)]
                M[i, j] = phases[tr % len(phases)] * M[i, j]
            else:
                i, j = int(nprng.integers(4)), int(nprng.integers(9))
                M[i, j] += phases[tr % len(phases)]
            if H.svd_rank(M) < 4:
                continue
            c_tested += 1
            Hc, _ = H.hilbert_complex(M, max_L=10, max_L_per=2)
            od_c = next((k for k, v in enumerate(Hc) if v == 0), -1)
            if od_c >= 9:
                c_l9 += 1
                print(f"  [!!! COMPLEX L>=9 HIT !!!] near {name}: od={od_c} H={Hc}", flush=True)
            elif od_c == 8:
                Kc = H.svd_nullspace(M)
                dc, _ = H.hilbert_complex(Kc, max_L=5, max_L_per=2)
                prof = (Hc[3], Hc[4], Hc[5], Hc[6], Hc[7], dc[4])
                if prof not in ALLOWED_D8:
                    c_s11 += 1
                    print(f"  [!!! COMPLEX SEC 11 BREAK !!!] near {name}: prof={prof} H={Hc} dual={dc}", flush=True)
    print(f"  [Complex Perturbation] tested={c_tested}, L>=9 hits={c_l9}, Sec11_breaks={c_s11}", flush=True)
    return all_cutoff_breaks, all_sec11_breaks, all_g6543, c_l9, c_s11


def main():
    t0 = time.time()
    H.get_c_lib()
    R_8D = np.array([
        [-1,  0, 0,   0,  0, 0,  -1, 0,  1],
        [-2,  0, 0,   0,  0, 2,   1, 0, -1],
        [ 1, -5, 0,   0,  4, 0,  -1, 0,  1],
        [ 3, -4, 0,   0, -4, 2,  -3, 4,  0],
    ], dtype=np.int64)
    b4 = attack_4_fast()
    R_8E = attack_5_verify_8E_and_H3()
    cb, s11b, g65, cl9, cs11 = attack_6_and_7(R_8D, R_8E)
    print(f"\n================ PART 2 SUMMARY ({time.time()-t0:.1f}s) ================", flush=True)
    print(f"  Attack 4 (Sec 1/5 + deg quartics) breaks : {b4}", flush=True)
    print(f"  Attack 6 Cutoff (D>=9/g3=4/g3=5/H3) BRK  : {len(cb)}", flush=True)
    print(f"  Attack 6 Sec 11 D=8 table breaks         : {len(s11b)}", flush=True)
    print(f"  Attack 6 (6,5,4,3, >=1) hits             : {len(g65)}", flush=True)
    print(f"  Attack 7 Complex L>=9 / Sec 11 breaks    : {cl9} / {cs11}", flush=True)


if __name__ == "__main__":
    main()
