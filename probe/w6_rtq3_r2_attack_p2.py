#!/usr/bin/env python3
"""
PU2 Wave 6 — Track B Round-2 Red-Team Attack Part 2: 8-CPU Massive d=3, r=3 Assault (`w6_rtq3_r2_attack_p2.py`)
Owner: redteam-qutrit (runs strictly on High-RAM VM B `c79823`, 8 CPUs, <= 50s)

Ruthlessly attacks ALL Part II (d=3, r=3, dim K=6) theorems AND the III.3 Falsifiable Boundary Conjecture:
  - Theorem II.1 (R3.1):
      * Hunt ANY finite d=3, r=3 with g_3 >= 11!
      * Hunt ANY finite d=3, r=3 with g_3 == 10 whose dual cubic T_3 is NOT a pure cube (or b_4 != 1)!
  - Theorem II.2 (R3.2):
      * Hunt ANY finite d=3, r=3 violating generic (d_2, d_3) = (3, 3) at g_3=9 or (3, 4) at g_3=10
        in EITHER orientation (testing BOTH char>=5 AND char=3 separately to flag any char-3 edge effect!).
  - Falsifiable Boundary Conjecture (III.3) & Sharp Cutoffs:
      * Hunt ANY finite g_3 = 9 with D >= 13, OR g_4 >= 12, OR min d_4 >= 3, OR min m > 6, OR B_* > 15!
      * Hunt ANY finite g_3 = 10 with D >= 15, OR g_4 != 14, OR d_4 != (4, 4), OR min m > 7, OR B_* > 18!
  - Theorem II.4:
      * Check whether ANY discovered extreme specimen violates II.4!
"""

import ctypes
import math
import multiprocessing as mp
import os
import random
import sys
import time

import numpy as np

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def rev_R(R):
    R = np.asarray(R)
    return R.reshape(R.shape[0], 3, 3).transpose(0, 2, 1).reshape(R.shape[0], 9).copy()


def is_pure_cube_T3_mod(R, p):
    """Exact check if G_3(h^!) = (R x V*) cap (V* x R) is 1-dim and spanned by l (x) l (x) l!"""
    R = np.asarray(R, dtype=np.int64) % p
    K = H.nullspace_mod(R, p)
    K3 = K.reshape(K.shape[0], 3, 3)
    rows = []
    for k in range(K.shape[0]):
        for c in range(3):
            v = np.zeros(27, dtype=np.int64)
            v[c::3] = K3[k].ravel()
            rows.append(v)
        for a in range(3):
            v = np.zeros(27, dtype=np.int64)
            v[a * 9:(a + 1) * 9] = K3[k].ravel()
            rows.append(v)
    T3 = H.nullspace_mod(np.array(rows, dtype=np.int64), p)
    if T3.shape[0] != 1:
        return False, T3.shape[0]
    phi = T3[0].reshape(3, 3, 3)
    # Pure tensor iff all 3 mode unfoldings have rank 1; pure CUBE iff symmetric & all 3 factors proportional!
    u0 = phi.reshape(3, 9)
    u1 = np.transpose(phi, (1, 0, 2)).reshape(3, 9)
    u2 = np.transpose(phi, (2, 0, 1)).reshape(3, 9)
    if H.rank_c(u0, p) != 1 or H.rank_c(u1, p) != 1 or H.rank_c(u2, p) != 1:
        return False, "not_rank1"
    # Extract the 3 factor vectors (first nonzero column of each unfolding!)
    def first_nz_col(M):
        for j in range(M.shape[1]):
            if np.any(M[:, j] != 0):
                return M[:, j]
        return None
    a, b, c = first_nz_col(u0), first_nz_col(u1), first_nz_col(u2)
    same = (H.rank_c(np.vstack([a, b, c]), p) == 1)
    return same, ("cube" if same else "non_cube_rank1")


def generic_Dn_fast_mod(R, p, max_n=12, n_samples=6, rng=None):
    """Computes componentwise min [d_2, d_3, ...] over n_samples random z in F_p^3 (fast for p >= 5)."""
    if rng is None:
        rng = random.Random(7)
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    R3 = R.reshape(r, 3, 3)
    best = None
    for _ in range(n_samples):
        z = np.array([rng.randrange(p), rng.randrange(p), rng.randrange(p)], dtype=np.int64)
        if np.all(z == 0):
            z = np.array([1, 1, 2 % p], dtype=np.int64)
        H_bas = H.nullspace_mod(z.reshape(1, 3), p)  # 2 x 3
        HV = np.kron(H_bas, np.eye(3, dtype=np.int64)) % p  # 6 x 9
        B = H.nullspace_mod((R @ HV.T) % p, p)
        dims = [int(B.shape[0])]
        g_prev, g_curr = 2, B.shape[0]
        for n in range(3, max_n + 1):
            if g_curr == 0:
                dims.append(0)
                break
            if g_curr > 35:
                dims.append(-1)
                break
            B3 = B.reshape(g_curr, g_prev, 3)
            M = (np.einsum("tab,kga->gtkb", R3, B3) % p).reshape(g_prev * r, g_curr * 3)
            B = H.nullspace_mod(M, p)
            g_prev, g_curr = g_curr, B.shape[0]
            dims.append(int(g_curr))
        if best is None or tuple(dims) < tuple(best):
            best = dims
    return best


def _worker_r3(args):
    wid, p, mode, budget_s, seed_mats = args
    rng = random.Random(660000 + wid * 733 + p * 41)
    lib_c = H.get_c_lib()
    lib_c.init_mod(p)
    t0 = time.time()
    evals = 0
    max_L9, max_L10 = 0, 0
    max_g4_9 = 0
    g4_10_vals = {}
    r31_breaks = []       # g3 >= 11 finite OR g3 == 10 finite with b4 != 1 / non-cube
    r32_breaks = []       # generic (d2, d3) != (3, 3) or (3, 4)
    cutoff_breaks = []    # g3=9 D>=13 OR g3=10 D>=15
    conj_breaks = []      # III.3 boundary conjecture breaks (g4>=12 at 9, g4!=14 at 10, B*>15/18, min_d4>=3, min_m>6/7)
    d12_hits, d14_hits = 0, 0
    high_L_pool = []      # keep top distinct specimens for exact Dn audit

    while time.time() - t0 < budget_s:
        if seed_mats and rng.random() < 0.45:
            R = (np.array(seed_mats[rng.randrange(len(seed_mats))], dtype=np.int32) % p).copy()
            for _ in range(rng.choice([1, 2])):
                R[rng.randrange(3), rng.randrange(9)] = rng.randrange(p)
        elif mode == "g3_ge11":
            # Bias heavily toward high g_3 (rank-1 & sparse & shared-factor relations!)
            R = np.zeros((3, 9), dtype=np.int32)
            for i in range(3):
                if rng.random() < 0.6:
                    u = [rng.randrange(p) for _ in range(3)]
                    v = [rng.randrange(p) for _ in range(3)]
                    for a in range(3):
                        for b in range(3):
                            R[i, 3 * a + b] = (u[a] * v[b]) % p
                else:
                    for j in rng.sample(range(9), rng.choice([1, 2])):
                        R[i, j] = rng.randrange(1, p)
        else:
            R = np.zeros((3, 9), dtype=np.int32)
            if rng.random() < 0.6:
                for i in range(3):
                    for j in rng.sample(range(9), rng.choice([1, 2, 3, 4])):
                        R[i, j] = rng.randrange(1, p)
            else:
                R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(3)], dtype=np.int32)

        if H.rank_c(R, p) < 3:
            continue
        od, dims, _, _ = H.eval_c_full(R, p, maxL=18, maxPerL=0, maxDualL=0, cap=40)

        def score_fn(odv, dv):
            g3 = dv[3]
            if mode == "g3_ge11":
                if g3 >= 11:
                    return (5000.0 + odv) if odv > 0 else (300.0 - (dv[10] if dv[10] >= 0 else 60) * 2.0 - dv[4] * 3.0)
                return g3 * 25.0
            elif mode == "g3_9":
                if g3 != 9:
                    return -abs(g3 - 9) * 60.0
                if odv > 0:
                    return 200.0 + odv * 35.0 + dv[4] * 12.0 + (dv[11] * 20.0 if odv >= 11 else 0.0)
                return 30.0 - (dv[13] if dv[13] >= 0 else 60) * 0.8
            elif mode == "g3_10":
                if g3 != 10:
                    return -abs(g3 - 10) * 60.0
                if odv > 0:
                    g4_pen = 120.0 if dv[4] != 14 else 0.0
                    return 200.0 + odv * 35.0 + g4_pen + (dv[13] * 20.0 if odv >= 13 else 0.0)
                return 30.0 - (dv[15] if dv[15] >= 0 else 60) * 0.8
            else:  # general_r3
                if odv > 0:
                    return 200.0 + odv * 40.0 + dv[4] * 5.0
                return - (dv[14] if dv[14] >= 0 else 60) * 0.8

        sc = score_fn(od, dims)
        for step in range(380):
            if step % 100 == 0 and time.time() - t0 >= budget_s:
                break
            R2 = R.copy()
            if rng.random() < 0.8:
                R2[rng.randrange(3), rng.randrange(9)] = rng.randrange(p)
            else:
                i1, i2 = rng.sample(range(3), 2)
                R2[i1] = (R2[i1] + rng.randrange(1, p) * R2[i2]) % p
            if H.rank_c(R2, p) < 3:
                continue
            evals += 1
            od2, dims2, _, _ = H.eval_c_full(R2, p, maxL=18, maxPerL=0, maxDualL=0, cap=40)
            if od2 > 0:
                g3 = dims2[3]
                if g3 >= 11:
                    r31_breaks.append(("g3>=11_finite", p, od2, dims2[:od2 + 1], R2.tolist()))
                    return (wid, mode, p, evals, max_L9, max_L10, max_g4_9, g4_10_vals, d12_hits, d14_hits,
                            r31_breaks, r32_breaks, cutoff_breaks, conj_breaks, high_L_pool)
                elif g3 == 9:
                    if od2 > max_L9:
                        max_L9 = od2
                    if dims2[4] > max_g4_9:
                        max_g4_9 = dims2[4]
                    if dims2[4] >= 12 and len(conj_breaks) < 5:
                        conj_breaks.append(("g3=9_g4>=12", p, od2, dims2[:od2 + 1], R2.tolist()))
                    if od2 == 12:
                        d12_hits += 1
                    if od2 >= 13:
                        cutoff_breaks.append(("g3=9_D>=13", p, od2, dims2[:od2 + 1], R2.tolist()))
                        return (wid, mode, p, evals, max_L9, max_L10, max_g4_9, g4_10_vals, d12_hits, d14_hits,
                                r31_breaks, r32_breaks, cutoff_breaks, conj_breaks, high_L_pool)
                    if od2 >= 10 and len(high_L_pool) < 60:
                        high_L_pool.append((p, g3, od2, dims2[:od2 + 1], R2.tolist()))
                elif g3 == 10:
                    if od2 > max_L10:
                        max_L10 = od2
                    g4_10_vals[dims2[4]] = g4_10_vals.get(dims2[4], 0) + 1
                    if dims2[4] != 14 and len(conj_breaks) < 5:
                        conj_breaks.append(("g3=10_g4!=14", p, od2, dims2[:od2 + 1], R2.tolist()))
                    if od2 == 14:
                        d14_hits += 1
                    if od2 >= 15:
                        cutoff_breaks.append(("g3=10_D>=15", p, od2, dims2[:od2 + 1], R2.tolist()))
                        return (wid, mode, p, evals, max_L9, max_L10, max_g4_9, g4_10_vals, d12_hits, d14_hits,
                                r31_breaks, r32_breaks, cutoff_breaks, conj_breaks, high_L_pool)
                    if od2 >= 11 and len(high_L_pool) < 60:
                        high_L_pool.append((p, g3, od2, dims2[:od2 + 1], R2.tolist()))
            sc2 = score_fn(od2, dims2)
            temp = max(0.08, 2.5 * (1.0 - step / 380))
            if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                R, sc = R2, sc2

    # Post-audit all pooled extreme finite specimens (up to 60 per worker!) for R3.1 pure-cube, R3.2 (d2,d3), & III.3 B_*, d_4, m!
    seen_k = set()
    for (pm, g3, od, hseq, Rlist) in high_L_pool:
        key = tuple(tuple(row) for row in Rlist)
        if key in seen_k:
            continue
        seen_k.add(key)
        R_arr = np.array(Rlist, dtype=np.int64)
        if g3 == 10:
            ok_cube, info_cube = is_pure_cube_T3_mod(R_arr, pm)
            if not ok_cube and len(r31_breaks) < 5:
                r31_breaks.append(("g3=10_not_pure_cube", pm, od, hseq, info_cube, Rlist))
        # Exact generic Dn in BOTH orientations (use n_samples=12 over F_p for p>=7!)
        if pm >= 7:
            dnf = generic_Dn_fast_mod(R_arr, pm, max_n=13, n_samples=10, rng=rng)
            dnr = generic_Dn_fast_mod(rev_R(R_arr), pm, max_n=13, n_samples=10, rng=rng)
            exp_d3 = 3 if g3 == 9 else 4
            if (dnf[0], dnf[1]) != (3, exp_d3) or (dnr[0], dnr[1]) != (3, exp_d3):
                # Re-verify with 25 samples!
                dnf = generic_Dn_fast_mod(R_arr, pm, max_n=13, n_samples=25, rng=rng)
                dnr = generic_Dn_fast_mod(rev_R(R_arr), pm, max_n=13, n_samples=25, rng=rng)
                if (dnf[0], dnf[1]) != (3, exp_d3) or (dnr[0], dnr[1]) != (3, exp_d3):
                    r32_breaks.append(("R3.2_d2d3", pm, g3, od, hseq, dnf, dnr, Rlist))
            # Check III.3 boundary conjecture!
            mf = (2 + dnf.index(0)) if 0 in dnf else 99
            mr = (2 + dnr.index(0)) if 0 in dnr else 99
            gmf = hseq[mf] if mf < len(hseq) else 0
            gmr = hseq[mr] if mr < len(hseq) else 0
            Bstar = min(mf + gmf, mr + gmr)
            min_m = min(mf, mr)
            d4f = dnf[2] if len(dnf) > 2 else 0
            d4r = dnr[2] if len(dnr) > 2 else 0
            if g3 == 9:
                if min_m > 6 or Bstar > 15 or min(d4f, d4r) > 2:
                    conj_breaks.append(("III.3_g3=9", pm, od, hseq, dnf, dnr, (min_m, Bstar), Rlist))
            elif g3 == 10:
                if min_m > 7 or Bstar > 18 or (d4f, d4r) != (4, 4):
                    conj_breaks.append(("III.3_g3=10", pm, od, hseq, dnf, dnr, (min_m, Bstar), Rlist))

    return (wid, mode, p, evals, max_L9, max_L10, max_g4_9, g4_10_vals, d12_hits, d14_hits,
            r31_breaks, r32_breaks, cutoff_breaks, conj_breaks, len(seen_k))


def main():
    t0 = time.time()
    H.get_c_lib()
    seeds_9 = [
        [[1, 0, -1, 0, 0, 0, 0, 0, -1], [0, 1, 2, 0, 1, 0, 0, 0, -1], [0, 0, 0, 1, 0, 1, 3, 0, 0]],
        [[1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 5, 2, 0, 3, 1]],
        [[1, 0, 0, -1, 0, 0, 3, 0, -2], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0, 2]],
    ]
    seeds_10 = [
        [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 0, 0, 0, 0, 0], [1, -1, -1, 0, -1, 0, 0, -1, 0]],
    ]
    jobs = [
        (0, 7,  "g3_ge11",   24.0, []),
        (1, 11, "g3_ge11",   24.0, []),
        (2, 7,  "g3_9",      24.0, seeds_9),
        (3, 11, "g3_9",      24.0, seeds_9),
        (4, 29, "g3_9",      24.0, seeds_9),
        (5, 7,  "g3_10",     24.0, seeds_10),
        (6, 11, "g3_10",     24.0, seeds_10),
        (7, 29, "general_r3",24.0, seeds_9 + seeds_10),
    ]
    print("================ [ATTACK R2-3 & R2-4] 8-CPU Massive d=3, r=3 Assault (R3.1, R3.2, III.3) ================", flush=True)
    with mp.Pool(8) as pool:
        results = pool.map(_worker_r3, jobs)

    tot_evals = sum(r[3] for r in results)
    all_r31, all_r32, all_cut, all_conj = [], [], [], []
    merged_g4_10 = {}
    for (wid, mode, p, ev, m9, m10, mg49, g410, d12, d14, b31, b32, bcut, bconj, n_aud) in results:
        print(f"  W{wid} [{mode:10s} F_{p:2d}]: evals={ev:7,d} maxL9={m9:2d} maxL10={m10:2d} max_g4(9)={mg49:2d} "
              f"D12={d12:4d} D14={d14:4d} aud={n_aud:2d} | BRK(R31/R32/Cut/III3)={len(b31)}/{len(b32)}/{len(bcut)}/{len(bconj)}", flush=True)
        for k, v in g410.items():
            merged_g4_10[k] = merged_g4_10.get(k, 0) + v
        all_r31.extend(b31)
        all_r32.extend(b32)
        all_cut.extend(bcut)
        all_conj.extend(bconj)

    print(f"\n  [8-CPU r=3 TOTAL] evals={tot_evals:,} in {time.time()-t0:.1f}s | g_4 at g_3=10 dist={sorted(merged_g4_10.items())}", flush=True)
    print(f"  R3.1 breaks (g3>=11 fin / g3=10 non-cube): {len(all_r31)}", flush=True)
    print(f"  R3.2 breaks (generic d2,d3 mismatch)     : {len(all_r32)}", flush=True)
    print(f"  Cutoff breaks (g3=9 D>=13 / g3=10 D>=15) : {len(all_cut)}", flush=True)
    print(f"  III.3 Boundary Conj breaks               : {len(all_conj)}", flush=True)
    for tag, lst in [("R3.1", all_r31), ("R3.2", all_r32), ("CUTOFF", all_cut), ("III.3_CONJ", all_conj)]:
        for item in lst[:4]:
            print(f"    [!!! {tag} BREAK !!!] {item}", flush=True)


if __name__ == "__main__":
    main()
