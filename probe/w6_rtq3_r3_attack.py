#!/usr/bin/env python3
"""
PU2 Wave 6 — Track B Round-3 Ruthless Red-Team Breaker (`w6_rtq3_r3_attack.py`)
Owner: redteam-qutrit (runs strictly on High-RAM VM B `c79823`, 8 CPUs, <= 50s)

Ruthlessly attacks EVERY theorem & edge case in `_astra_exchange/reply_r4_r3.md`:
  - Attack R3-1 (§1 Move Lemma & Theorem M):
      * 8-CPU C-speed SA over F_7, F_11, F_29 specifically hunting ANY finite g_3=9 with NO predecessor plane
        violating Theorem M: d_4>=3, d_5>=2, d_6>0, g_4>=12, g_5>=13, g_6>=13, D>=19 (or D>=17 one-plane, D>=14 no-plane),
        explicitly seeding singular cubics & unique non-square product alpha(x)beta in R!
  - Attack R3-2 (§2 Theorem S & §5 (S5) & Secant Rank Deficiency):
      * Direct sweep of (S2) [incl. v=0, u=0] & (S3) [incl. s=0, k^2=1] + general g_3=10 across F_5,7,11,29 & C,
        hunting ANY g_4 != 14, g_5 < 16, g_6 < 3*g_5 - 36, g_6 < 12!
      * Also hunts ANY finite NO-PLANE g_3=10 where generic d_5 > 2 or d_6 > 0 (secant matrix rank drop)!
  - Attack R3-3 (§3 Height h<=5, Interior Jump i=m+1, §4 (T2)):
      * Computes exact height h (longest path ending at unique successor-plane source a) on finite g_3=9 one-plane systems,
        hunting h >= 6 or (h == 5 and g_6 == 12), AND tests (T2) on every audited finite system!
  - Attack R3-4 (§7 Residual Escapes & Both-Sided Branching Multi-Plane Assault):
      * Verifies §9 3-plane witness R=<x(x+y+z), y(x+2y+3z), z(x+4y+9z)> (D=5),
        AND hammers BOTH-SIDED branching g_3=9 (product & lower-triangular charts) hunting g_4 >= 12, D >= 13, or §7 escapes!
  - Attack R3-5 (Complex / Cyclotomic SVD Assault on (S2), (S3), multi-plane, & Theorem M):
      * Tests complex/cyclotomic phases on all delicate boundary cases!
"""

import math
import multiprocessing as mp
import random
import sys
import time

import numpy as np
import sympy as sp

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def rev_R(R):
    R = np.asarray(R)
    return R.reshape(R.shape[0], 3, 3).transpose(0, 2, 1).reshape(R.shape[0], 9).copy()


def has_pred_or_succ_plane_fp(R, p):
    """
    Exact check over F_p (and exact projective certificate when p >= 11, or Groebner if needed):
    A predecessor plane X b <= K exists iff exists b != 0 with rank(R b) <= 1.
    A successor plane a Y <= K exists iff exists a != 0 with rank(a^T R) <= 1.
    Returns (pred_pts_Fp, succ_pts_Fp).
    """
    R = np.asarray(R, dtype=np.int64) % p
    R3 = R.reshape(3, 3, 3)
    pred_pts, succ_pts = [], []
    P2 = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, b) for b in range(p)] + [(0, 0, 1)]
    for u in P2:
        uv = np.array(u, dtype=np.int64)
        # M_R(u): (3x3) rows R_i * u -> rank <= 1 iff u has a predecessor plane!
        Mr = np.einsum("tab,b->ta", R3, uv) % p
        if H.rank_c(Mr, p) <= 1:
            pred_pts.append(u)
        Ml = np.einsum("a,tab->tb", uv, R3) % p
        if H.rank_c(Ml, p) <= 1:
            succ_pts.append(u)
    return pred_pts, succ_pts


def cert_no_plane_alg(R, p):
    """
    Exact algebraic-closure sufficient certificate (same as Codex2's):
    2x2 minors of M(u) multiplied by all 6 binary/ternary quadrics span all 15 ternary quartics =>
    ZERO points over bar{F_p} have rank <= 1 (100% cert of NO successor plane!).
    Apply to rev_R(R) for 100% cert of NO predecessor plane!
    """
    R = np.asarray(R, dtype=np.int64) % p
    R3 = R.reshape(3, 3, 3)
    # 9 quadratic 2x2 minors of 3x3 linear matrix M(u)_{t,b} = sum_a u_a R3[t,a,b]
    # Represent ternary quadratic as 6-vector for monomials (u0^2, u1^2, u2^2, u0u1, u0u2, u1u2)
    # Actually fast: multiply two linear forms l1=(a0,a1,a2), l2=(b0,b1,b2) -> 6-vec
    def mul_lin(l1, l2):
        return np.array([
            l1[0]*l2[0], l1[1]*l2[1], l1[2]*l2[2],
            l1[0]*l2[1] + l1[1]*l2[0],
            l1[0]*l2[2] + l1[2]*l2[0],
            l1[1]*l2[2] + l1[2]*l2[1],
        ], dtype=np.int64) % p

    # Monomial index for deg 2 (6) and deg 4 (15):
    m2 = [(2,0,0), (0,2,0), (0,0,2), (1,1,0), (1,0,1), (0,1,1)]
    m4 = [(a, b, 4 - a - b) for a in range(5) for b in range(5 - a)]
    m4_idx = {t: i for i, t in enumerate(m4)}
    rows = []
    for r1 in range(3):
        for r2 in range(r1 + 1, 3):
            for c1 in range(3):
                for c2 in range(c1 + 1, 3):
                    q = (mul_lin(R3[r1, :, c1], R3[r2, :, c2]) - mul_lin(R3[r1, :, c2], R3[r2, :, c1])) % p
                    if np.all(q == 0):
                        continue
                    for ma in m2:
                        row = np.zeros(15, dtype=np.int64)
                        for idx_q, mb in enumerate(m2):
                            if q[idx_q]:
                                key = (ma[0] + mb[0], ma[1] + mb[1], ma[2] + mb[2])
                                row[m4_idx[key]] = (row[m4_idx[key]] + q[idx_q]) % p
                        rows.append(row)
    if not rows:
        return False
    return int(H.rowspace_mod(np.array(rows, dtype=np.int64), p).shape[0]) == 15


def Dn_at_z_mod(R, z, p, max_n=12):
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    R3 = R.reshape(r, 3, 3)
    z = np.asarray(z, dtype=np.int64) % p
    H_bas = H.nullspace_mod(z.reshape(1, 3), p)
    HV = np.kron(H_bas, np.eye(3, dtype=np.int64)) % p
    B = H.nullspace_mod((R @ HV.T) % p, p)
    dims = [int(B.shape[0])]
    g_prev, g_curr = 2, B.shape[0]
    for n in range(3, max_n + 1):
        if g_curr == 0:
            dims.append(0)
            break
        if g_curr > 38:
            dims.append(-1)
            break
        B3 = B.reshape(g_curr, g_prev, 3)
        M = (np.einsum("tab,kga->gtkb", R3, B3) % p).reshape(g_prev * r, g_curr * 3)
        B = H.nullspace_mod(M, p)
        g_prev, g_curr = g_curr, B.shape[0]
        dims.append(int(g_curr))
    return dims


def generic_Dn_mod(R, p, max_n=12, n_samples=6, rng=None):
    if rng is None:
        rng = random.Random(19)
    best = None
    for _ in range(n_samples):
        z = [1, rng.randrange(p), rng.randrange(p)]
        ds = Dn_at_z_mod(R, z, p, max_n=max_n)
        if best is None or tuple(ds) < tuple(best):
            best = ds
    return best


def compute_height_fp(R, a_pt, p):
    """Exact max length of an incoming path in P^2(F_p) ending at a_pt (BFS/DFS backwards)."""
    R = np.asarray(R, dtype=np.int64) % p
    R3 = R.reshape(3, 3, 3)
    def norm_pt(v):
        v = np.asarray(v, dtype=np.int64) % p
        nz = np.nonzero(v)[0]
        if nz.size == 0:
            return None
        inv = pow(int(v[nz[0]]), p - 2, p)
        return tuple(((v * inv) % p).tolist())

    def preds(v):
        vv = np.array(v, dtype=np.int64)
        Mr = np.einsum("tab,b->ta", R3, vv) % p  # (Mr @ u)[t] = sum_{a,b} u_a R[t,a,b] v_b = 0 <=> u in ker(Mr)
        ker = H.nullspace_mod(Mr, p)
        if ker.shape[0] == 0:
            return []
        if ker.shape[0] >= 2:
            return ["PLANE"]
        return [norm_pt(ker[0])]

    best_h = 0
    visited = {a_pt}
    cur = a_pt
    for step in range(1, 10):
        ps = preds(cur)
        if not ps:
            break
        if ps[0] == "PLANE":
            return 99  # predecessor plane!
        nxt = ps[0]
        if nxt in visited:
            return 98  # cycle!
        visited.add(nxt)
        best_h = step
        cur = nxt
    return best_h


# ============================================================================
# Attack R3-1, R3-2, R3-3, R3-4: 8-CPU Parallel Mega-Assault
# ============================================================================

def _worker_r3_round3(args):
    wid, p, mode, budget_s = args
    rng = random.Random(303000 + wid * 617 + p * 23)
    H.get_c_lib().init_mod(p)
    t0 = time.time()
    evals = 0
    audited = 0
    seen = set()

    breaks_M = []       # Theorem M breaks (g3=9, no pred plane: d4>=3, d5>=2, d6>0, g4>=12, g5>=13, g6>=13, D>=19 / D>=17 1-plane / D>=14 0-plane)
    breaks_S = []       # Theorem S / (S5) breaks (g3=10: g4!=14, g5<16, g6<3*g5-36, g6<12)
    breaks_T2 = []      # Test (T2) breaks!
    breaks_h = []       # Height h >= 6 or (h == 5 and g_6 == 12) at g3=9!
    secant_drops = []   # No-plane g3=10 with generic d_5 > 2 or d_6 > 0!
    both_plane_g4_ge12 = []  # Both-sided branching g3=9 with g4 >= 12 or D >= 13!
    max_D = 0
    max_h = 0

    seeds_9 = [
        [[1,0,-1, 0,0,0, 0,0,-1], [0,1,2, 0,1,0, 0,0,-1], [0,0,0, 1,0,1, 3,0,0]],
        [[1,0,0, 0,0,0, 0,1,0], [0,0,1, 0,0,0, 0,1,1], [0,0,0, 1,5,2, 0,3,1]],
        [[1,0,0,-1,0,0, 3,0,-2], [0,1,0, 0,0,0, 0,0,0], [0,0,0, 0,1,2, 0,0,2]],
    ]
    seeds_10 = [
        [[0,0,0, 0,0,0, 0,0,1], [0,0,-1, 1,0,0, 0,0,0], [1,-1,-1, 0,-1,0, 0,-1,0]],
        [[0,0,0, 0,0,0, 0,0,1], [-3,0,-3, 1,-3,2, 1,-3,0], [-1,-2,0, -3,-3,2, 2,3,0]],
    ]

    while time.time() - t0 < budget_s:
        R = np.zeros((3, 9), dtype=np.int32)
        if mode == "M_prod":
            # g_3=9 with unique non-square product |01> in R!
            R[0, 1] = 1
            for i in [1, 2]:
                for j in rng.sample(range(9), rng.choice([2, 3, 4, 5])):
                    R[i, j] = rng.randrange(1, p)
        elif mode == "M_gen":
            if rng.random() < 0.35:
                R = (np.array(seeds_9[rng.randrange(len(seeds_9))], dtype=np.int32) % p).copy()
                for _ in range(rng.choice([1, 2])):
                    R[rng.randrange(3), rng.randrange(9)] = rng.randrange(p)
            else:
                for i in range(3):
                    for j in rng.sample(range(9), rng.choice([2, 3, 4, 5])):
                        R[i, j] = rng.randrange(1, p)
        elif mode == "S_secant":
            # g_3=10 (|22> in R) hunting Theorem S / (S5) breaks OR secant rank drop (d5>2 or d6>0 without planes)!
            if rng.random() < 0.35:
                R = (np.array(seeds_10[rng.randrange(len(seeds_10))], dtype=np.int32) % p).copy()
                for _ in range(rng.choice([1, 2])):
                    R[rng.randrange(1, 3), rng.randrange(9)] = rng.randrange(p)
            else:
                R[0, 8] = 1
                for i in [1, 2]:
                    for j in rng.sample(range(9), rng.choice([3, 4, 5, 6])):
                        R[i, j] = rng.randrange(1, p)
        elif mode == "both_tri":
            # Both-sided branching g_3=9 lower-triangular chart (Sec 7):
            # all equations supported on lower triangle {(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)} = cols {0,3,4,6,7,8}!
            lt_cols = [0, 3, 4, 6, 7, 8]
            for i in range(3):
                for j in rng.sample(lt_cols, rng.choice([2, 3, 4])):
                    R[i, j] = rng.randrange(1, p)
        elif mode == "both_prod":
            # Both-sided branching g_3=9 product chart (Sec 7): e.g. 2 products or 3 products!
            for i in range(3):
                if i < 2 or rng.random() < 0.4:
                    u = [rng.randrange(p) for _ in range(3)]
                    v = [rng.randrange(p) for _ in range(3)]
                    for a in range(3):
                        for b in range(3):
                            R[i, 3*a+b] = (u[a]*v[b]) % p
                else:
                    for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                        R[i, j] = rng.randrange(1, p)

        if H.rank_c(R, p) < 3:
            continue
        od, dims, _, _ = H.eval_c_full(R, p, maxL=19, maxPerL=0, maxDualL=0, cap=40)

        def score(odv, dv):
            if mode == "S_secant":
                if dv[3] != 10:
                    return -abs(dv[3] - 10) * 60.0
                if odv > 0:
                    pen = 500.0 if (dv[4] != 14 or dv[5] < 16 or dv[6] < 3*dv[5] - 36 or dv[6] < 12) else 0.0
                    return 200.0 + odv * 35.0 + pen + dv[6] * 5.0
                return 20.0 - (dv[12] if dv[12] >= 0 else 50)
            else:
                if dv[3] != 9:
                    return -abs(dv[3] - 9) * 60.0
                if odv > 0:
                    return 200.0 + odv * 35.0 + dv[4] * 15.0 + dv[6] * 10.0
                return 20.0 - (dv[11] if dv[11] >= 0 else 50)

        sc = score(od, dims)
        for step in range(240):
            if step % 80 == 0 and time.time() - t0 >= budget_s:
                break
            R2 = R.copy()
            if mode == "M_prod":
                R2[rng.randrange(1, 3), rng.randrange(9)] = rng.randrange(p)
            elif mode == "S_secant":
                R2[rng.randrange(1, 3), rng.randrange(9)] = rng.randrange(p)
            elif mode == "both_tri":
                R2[rng.randrange(3), rng.choice([0, 3, 4, 6, 7, 8])] = rng.randrange(p)
            else:
                R2[rng.randrange(3), rng.randrange(9)] = rng.randrange(p)
            if H.rank_c(R2, p) < 3:
                continue
            evals += 1
            od2, dims2, _, _ = H.eval_c_full(R2, p, maxL=19, maxPerL=0, maxDualL=0, cap=40)
            if od2 > 0:
                g3 = dims2[3]
                if od2 > max_D:
                    max_D = od2
                # Immediate Theorem S / (S5) check on EVERY finite g_3=10 hit!
                if g3 == 10:
                    if dims2[4] != 14 or dims2[5] < 16 or dims2[6] < 3 * dims2[5] - 36 or dims2[6] < 12:
                        breaks_S.append((p, od2, dims2[:od2+1], R2.tolist()))
                        return (wid, mode, p, evals, audited, max_D, max_h, breaks_M, breaks_S, breaks_T2, breaks_h, secant_drops, both_plane_g4_ge12)
                # Immediate both-plane g3=9 g4>=12 or D>=13 check!
                if g3 == 9 and (dims2[4] >= 12 or od2 >= 13):
                    both_plane_g4_ge12.append((mode, p, od2, dims2[:od2+1], R2.tolist()))

                # Detailed audit on interesting finite specimens (up to 90 per worker)
                want_aud = (
                    (mode in ("M_prod", "M_gen") and g3 == 9 and (od2 >= 9 or dims2[4] >= 11 or dims2[6] >= 12))
                    or (mode == "S_secant" and g3 == 10 and od2 >= 7)
                    or (mode in ("both_tri", "both_prod") and g3 == 9 and od2 >= 7)
                )
                if want_aud and audited < 90:
                    key = tuple(R2.ravel().tolist())
                    if key not in seen:
                        seen.add(key)
                        audited += 1
                        no_succ = cert_no_plane_alg(R2, p)
                        no_pred = cert_no_plane_alg(rev_R(R2), p)
                        dnf = generic_Dn_mod(R2, p, max_n=12, n_samples=5, rng=rng)
                        dnr = generic_Dn_mod(rev_R(R2), p, max_n=12, n_samples=5, rng=rng)

                        if g3 == 9:
                            # Check Theorem M in any certified no-predecessor orientation!
                            for label, ok_np, ok_ns, dn_cur, Rm in [
                                ("fwd", no_pred, no_succ, dnf, R2),
                                ("rev", no_succ, no_pred, dnr, rev_R(R2)),
                            ]:
                                if ok_np:
                                    d4 = dn_cur[2] if len(dn_cur) > 2 else 0
                                    d5 = dn_cur[3] if len(dn_cur) > 3 else 0
                                    d6 = dn_cur[4] if len(dn_cur) > 4 else 0
                                    bad_M = (d4 > 2 or d5 > 1 or d6 > 0 or dims2[4] > 11 or dims2[5] > 12 or dims2[6] > 12
                                             or od2 > 18 or (ok_ns and od2 > 13) or (not ok_ns and od2 > 16))
                                    if bad_M:
                                        # Re-verify with 15 samples!
                                        dn2 = generic_Dn_mod(Rm, p, max_n=12, n_samples=15, rng=rng)
                                        d4b = dn2[2] if len(dn2) > 2 else 0
                                        d5b = dn2[3] if len(dn2) > 3 else 0
                                        d6b = dn2[4] if len(dn2) > 4 else 0
                                        if d4b > 2 or d5b > 1 or d6b > 0 or dims2[4] > 11 or dims2[5] > 12 or dims2[6] > 12 or od2 > 18 or (ok_ns and od2 > 13):
                                            breaks_M.append((p, label, (ok_np, ok_ns), od2, dims2[:od2+1], dn2, R2.tolist()))
                                    # If one-plane (ok_np and not ok_ns) and p <= 11, measure exact height h!
                                    if (not ok_ns) and p <= 11:
                                        _, succ_pts = has_pred_or_succ_plane_fp(Rm, p)
                                        if len(succ_pts) == 1:
                                            hv = compute_height_fp(Rm, succ_pts[0], p)
                                            if hv < 90:
                                                if hv > max_h:
                                                    max_h = hv
                                                if hv >= 6 or (hv == 5 and dims2[6] == 12):
                                                    breaks_h.append((p, hv, od2, dims2[:od2+1], R2.tolist()))
                        elif g3 == 10:
                            # Check secant rank deficiency when BOTH planes are certified absent!
                            if no_pred and no_succ:
                                for label, dn_cur, Rm in [("fwd", dnf, R2), ("rev", dnr, rev_R(R2))]:
                                    d5 = dn_cur[3] if len(dn_cur) > 3 else 0
                                    d6 = dn_cur[4] if len(dn_cur) > 4 else 0
                                    if d5 > 2 or d6 > 0:
                                        dn2 = generic_Dn_mod(Rm, p, max_n=12, n_samples=15, rng=rng)
                                        d5b = dn2[3] if len(dn2) > 3 else 0
                                        d6b = dn2[4] if len(dn2) > 4 else 0
                                        if (d5b > 2 or d6b > 0) and len(secant_drops) < 5:
                                            secant_drops.append((p, label, od2, dims2[:od2+1], dn2, R2.tolist()))
                        # Check Test (T2) soundness on ALL audited systems!
                        C_t = 12 if g3 == 9 else 14
                        for ok_ns, dn_cur in [(no_succ, dnf), (no_pred, dnr)]:
                            if ok_ns and 0 in dn_cur:
                                m = 2 + dn_cur.index(0)
                                if m <= C_t - 3:
                                    gm = dims2[m] if m < len(dims2) else 0
                                    gm1 = dims2[m + 1] if m + 1 < len(dims2) else 0
                                    if (gm < 2 * (C_t - m) or gm1 <= 2 * (C_t - m) - 2) and od2 > C_t:
                                        breaks_T2.append((p, g3, m, od2, dims2[:od2+1], dn_cur, R2.tolist()))

            sc2 = score(od2, dims2)
            if sc2 >= sc or rng.random() < 0.12:
                R, sc = R2, sc2

    return (wid, mode, p, evals, audited, max_D, max_h, breaks_M, breaks_S, breaks_T2, breaks_h, secant_drops, both_plane_g4_ge12)


def attack_exact_and_complex():
    print("\n================ [ATTACK R3-4b & R3-5] Exact Multi-Plane Witness + (S2)/(S3) Edge Cases & Complex ================", flush=True)
    # 1. Verify §9 multi-plane witness R = <x(x+y+z), y(x+2y+3z), z(x+4y+9z)>!
    R_3pl = np.array([
        [1, 1, 1,  0, 0, 0,  0, 0, 0],
        [0, 0, 0,  1, 2, 3,  0, 0, 0],
        [0, 0, 0,  0, 0, 0,  1, 4, 9],
    ], dtype=np.int64)
    od, dims, _, dual = H.eval_c_full(R_3pl, 1009, maxL=8, maxPerL=0, maxDualL=5)
    preds, succs = has_pred_or_succ_plane_fp(R_3pl, 11)
    print(f"  [§9 3-plane witness] D={od} H_A={dims[:7]} H_B={dual[:5]} | F_11 pred_planes={len(preds)} succ_planes={len(succs)}", flush=True)
    assert od == 5 and dims[:6] == [1, 3, 6, 9, 9, 0] and len(preds) == 3 and len(succs) == 3

    # 2. Dedicated complex & F_p assault on (S2) with v=0 / u=0 and (S3) with s=0 / k^2=1!
    rng = random.Random(202688)
    s2_edge_tested, s2_edge_brk = 0, 0
    for p in [5, 7, 11]:
        # (S2): r = x(x + u y + p_c z) + w z y, s = y^2 + x(v y + r0 z) + t z y, zz
        # Target v=0 (so t!=0 forced!) and u=0 (so p_c!=0 forced!)
        for mode_e in ["v=0", "u=0"]:
            for _ in range(1000):
                u = 0 if mode_e == "u=0" else rng.randrange(p)
                v = 0 if mode_e == "v=0" else rng.randrange(p)
                pc = rng.randrange(p)
                w = rng.randrange(1, p)
                r0 = rng.randrange(1, p)
                t = rng.randrange(p)
                if (1 - u*v) % p == 0 or (u*r0 - pc*v) % p == 0 or (v*w - t*u) % p == 0:
                    continue
                if mode_e == "v=0" and t == 0:
                    continue
                if mode_e == "u=0" and pc == 0:
                    continue
                R = np.array([
                    [0, 0, 0,   0, 0, 0,   0, 0, 1],
                    [1, u, pc,  0, 0, 0,   0, w, 0],
                    [0, v, r0,  0, 1, 0,   0, t, 0],
                ], dtype=np.int64) % p
                s2_edge_tested += 1
                od, dims, _, _ = H.eval_c_full(R, p, maxL=16, maxPerL=0, maxDualL=0, cap=40)
                if od > 0:
                    if dims[3] != 10 or dims[4] != 14 or dims[5] < 16 or dims[6] < 3*dims[5] - 36:
                        s2_edge_brk += 1
                        print(f"  [!!! (S2) {mode_e} BROKEN !!!] p={p} od={od} H={dims[:od+1]}", flush=True)
    # (S3): xy, x(x+p_c z)+y(k x+y+q z)+z(r x+s y), zz — target s=0 and k in {1, -1}!
    s3_edge_tested, s3_edge_brk = 0, 0
    for p in [5, 7, 11]:
        for mode_e in ["s=0", "k=1", "k=-1"]:
            for _ in range(1000):
                k = 1 if mode_e == "k=1" else ((p - 1) if mode_e == "k=-1" else rng.randrange(p))
                pc = rng.randrange(p)
                q = rng.randrange(p)
                r = rng.randrange(p)
                s = 0 if mode_e == "s=0" else rng.randrange(p)
                if pc == r or s == q or (pc == 0 and s == 0):
                    continue
                if (k*k) % p == 1 and q == (k*pc) % p and r == (k*s) % p:
                    continue
                R = np.array([
                    [0, 1, 0,   0, 0, 0,   0, 0, 0],
                    [1, 0, pc,  k, 1, q,   r, s, 0],
                    [0, 0, 0,   0, 0, 0,   0, 0, 1],
                ], dtype=np.int64) % p
                s3_edge_tested += 1
                od, dims, _, _ = H.eval_c_full(R, p, maxL=16, maxPerL=0, maxDualL=0, cap=40)
                if od > 0:
                    if dims[3] != 10 or dims[4] != 14 or dims[5] < 16 or dims[6] < 3*dims[5] - 36:
                        s3_edge_brk += 1
                        print(f"  [!!! (S3) {mode_e} BROKEN !!!] p={p} od={od} H={dims[:od+1]}", flush=True)
    # Complex (S2) & (S3) with i, omega_3, zeta_5!
    w3 = np.exp(2j * np.pi / 3)
    c_tested, c_brk = 0, 0
    for k_c in [1.0, -1.0, 1j, w3, 2 + 1j]:
        for s_c in [0.0, 1j, w3**2]:
            for pc_c in [1.0, 1j, -w3]:
                q_c, r_c = 1 + 1j, 2 - 1j
                if abs(pc_c - r_c) < 1e-6 or abs(s_c - q_c) < 1e-6:
                    continue
                Rc = np.array([
                    [0, 1, 0,    0, 0, 0,   0, 0, 0],
                    [1, 0, pc_c, k_c, 1, q_c, r_c, s_c, 0],
                    [0, 0, 0,    0, 0, 0,   0, 0, 1],
                ], dtype=np.complex128)
                c_tested += 1
                Hc, _ = H.hilbert_complex(Rc, max_L=10, max_L_per=2, dim_cap=30)
                od_c = next((idx for idx, val in enumerate(Hc) if val == 0), -1)
                if od_c > 0 and (Hc[3] != 10 or Hc[4] != 14 or Hc[5] < 16 or Hc[6] < 3*Hc[5] - 36):
                    c_brk += 1
                    print(f"  [!!! COMPLEX (S3) BROKEN !!!] H={Hc}", flush=True)
    print(f"  [(S2) v=0/u=0] tested={s2_edge_tested}, breaks={s2_edge_brk} | "
          f"[(S3) s=0/k=+-1] tested={s3_edge_tested}, breaks={s3_edge_brk} | [Complex (S3)] tested={c_tested}, breaks={c_brk}", flush=True)
    return s2_edge_brk + s3_edge_brk + c_brk


def main():
    t0 = time.time()
    H.get_c_lib()
    b_ex = attack_exact_and_complex()

    print("\n================ [ATTACK R3-1..4] 8-CPU Mega-Assault on Theorem M, Theorem S, (T2), Height h, & Both-Planes ================", flush=True)
    jobs = [
        (0, 11, "M_prod",    22.0),
        (1, 29, "M_prod",    22.0),
        (2, 11, "M_gen",     22.0),
        (3, 29, "M_gen",     22.0),
        (4, 11, "S_secant",  22.0),
        (5, 29, "S_secant",  22.0),
        (6, 11, "both_tri",  22.0),
        (7, 11, "both_prod", 22.0),
    ]
    with mp.Pool(8) as pool:
        results = pool.map(_worker_r3_round3, jobs)

    tot_evals = sum(r[3] for r in results)
    tot_aud = sum(r[4] for r in results)
    all_M, all_S, all_T2, all_h, all_sec, all_bp = [], [], [], [], [], []
    for (wid, mode, p, ev, aud, mD, mh, bM, bS, bT2, bh, bsec, bbp) in results:
        print(f"  W{wid} [{mode:9s} F_{p:2d}]: evals={ev:7,d} aud={aud:2d} maxD={mD:2d} max_h={mh} | "
              f"BRK(M/S/T2/h)={len(bM)}/{len(bS)}/{len(bT2)}/{len(bh)} | secant_drop={len(bsec)} both_g4>=12={len(bbp)}", flush=True)
        all_M.extend(bM); all_S.extend(bS); all_T2.extend(bT2); all_h.extend(bh)
        all_sec.extend(bsec); all_bp.extend(bbp)

    print(f"\n================ ROUND 3 SUMMARY ({time.time()-t0:.1f}s, {tot_evals:,} evals, {tot_aud} deep audits) ================", flush=True)
    print(f"  Exact/Complex (S2)/(S3) edge breaks : {b_ex}", flush=True)
    print(f"  Theorem M breaks                    : {len(all_M)}", flush=True)
    print(f"  Theorem S / (S5) breaks             : {len(all_S)}", flush=True)
    print(f"  Test (T2) breaks                    : {len(all_T2)}", flush=True)
    print(f"  Height h>=6 or (h=5 & g6=12) hits   : {len(all_h)}", flush=True)
    print(f"  No-plane g3=10 secant rank drops    : {len(all_sec)}", flush=True)
    print(f"  Both-plane g3=9 g4>=12 or D>=13     : {len(all_bp)}", flush=True)
    for tag, lst in [("THM_M", all_M), ("THM_S", all_S), ("TEST_T2", all_T2), ("HEIGHT", all_h), ("SECANT_DROP", all_sec), ("BOTH_PLANE", all_bp)]:
        for item in lst[:3]:
            print(f"  [>>> {tag} <<<] {item}", flush=True)


if __name__ == "__main__":
    main()
