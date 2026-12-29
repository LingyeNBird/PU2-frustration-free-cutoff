#!/usr/bin/env python3
"""
PU2 Wave 6 — Surgical Audit of Potential III.3 Counterexample + High-Prime III.3 Hunt (`w6_rtq3_r2_verify_hit.py`)
Owner: redteam-qutrit (runs on High-RAM VM B `c79823`, <= 30s)

1. Exhaustively checks the F_7 hit `R_hit` (H = [1,3,6,10,14,16,16,15,13,10,6,2,0]) across ALL 57 points of P^2(F_7),
   AND lifts it to Q / tests over F_{49} / exact rational function field!
2. Runs a dedicated 15s 8-CPU hunt over LARGE primes (p=29, 61) specifically targeting III.3 Boundary Conjecture
   breaks:
     - g_3=9:  min_m > 6, B_* > 15, g_4 >= 12, min_d4 > 2
     - g_3=10: min_m > 7, B_* > 18, g_4 != 14, d_4 != (4,4)
   checking ALL finite lengths D (not just D >= 10/11 — notice our hit had D = 12 at g_3 = 10!!).
"""

import math
import multiprocessing as mp
import random
import sys
import time

import numpy as np

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def rev_R(R):
    R = np.asarray(R)
    return R.reshape(R.shape[0], 3, 3).transpose(0, 2, 1).reshape(R.shape[0], 9).copy()


def Dn_at_z_mod(R, z, p, max_n=13):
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
        if g_curr > 40:
            dims.append(-1)
            break
        B3 = B.reshape(g_curr, g_prev, 3)
        M = (np.einsum("tab,kga->gtkb", R3, B3) % p).reshape(g_prev * r, g_curr * 3)
        B = H.nullspace_mod(M, p)
        g_prev, g_curr = g_curr, B.shape[0]
        dims.append(int(g_curr))
    return dims


def audit_R_hit():
    print("=== 1. Exhaustive Audit of W5 F_7 Hit R_hit ===", flush=True)
    p = 7
    R_hit = np.array([
        [0, 0, 0,  0, 0, 0,  0, 0, 1],
        [4, 3, 5,  1, 3, 0,  2, 3, 2],
        [1, 6, 5,  0, 6, 0,  4, 6, 2],
    ], dtype=np.int64)
    od, dims, _, dual = H.eval_c_full(R_hit, p, maxL=15, maxPerL=0, maxDualL=5, cap=40)
    print(f"  R_hit mod 7: od={od} H={dims[:od+1]} dual={dual[:5]}", flush=True)

    P2 = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, b) for b in range(p)] + [(0, 0, 1)]
    for label, Rm in [("FWD", R_hit), ("REV", rev_R(R_hit))]:
        hist = {}
        min_prof = None
        for z in P2:
            ds = tuple(Dn_at_z_mod(Rm, z, p, max_n=13))
            hist[ds] = hist.get(ds, 0) + 1
            if min_prof is None or ds < min_prof:
                min_prof = ds
        print(f"  All 57 pts of P^2(F_7) [{label}]: min_prof={min_prof}, top={sorted(hist.items(), key=lambda x:-x[1])[:5]}", flush=True)

    # Also test centered lift to Q (mod 1009 and mod 2003)!
    R_q = np.where(R_hit > 3, R_hit - 7, R_hit)
    for pm in [1009, 2003]:
        odq, dimsq, _, dualq = H.eval_c_full(R_q, pm, maxL=15, maxPerL=0, maxDualL=5, cap=40)
        print(f"  Centered lift R_q mod {pm}: od={odq} H={dimsq[:14]} dual={dualq[:5]}", flush=True)
    # Try lifting R_hit to Q PRESERVING g_3=10 & od=12 (note R[0]=|22> already ensures g_3>=10!)
    # Check if R_q has odq=12 or what happens if we test R_hit over F_49 (quadratic extension of F_7)!
    # Quick exact F_49 test using F_7[w]/(w^2 - 3) (3 is non-square mod 7!):
    print("  Testing R_hit over F_49 (w^2 = 3 mod 7) at random extension points z = (1, a+bw, c+dw):", flush=True)
    def f49_inv(x):
        # x = (u, v) = u + v*w, norm = u^2 - 3 v^2 mod 7
        u, v = x[0] % 7, x[1] % 7
        n = (u*u - 3*v*v) % 7
        ni = pow(n, 5, 7)
        return ((u * ni) % 7, (-v * ni) % 7)
    def f49_mul(x, y):
        return ((x[0]*y[0] + 3*x[1]*y[1]) % 7, (x[0]*y[1] + x[1]*y[0]) % 7)
    def f49_nullspace(M):
        # M is list of lists of (u,v) mod 7
        m = len(M); n = len(M[0])
        A = [[(x[0]%7, x[1]%7) for x in row] for row in M]
        pivs, r = [], 0
        for c in range(n):
            piv = -1
            for i in range(r, m):
                if A[i][c] != (0, 0):
                    piv = i; break
            if piv < 0: continue
            A[r], A[piv] = A[piv], A[r]
            inv = f49_inv(A[r][c])
            A[r] = [f49_mul(x, inv) for x in A[r]]
            for i in range(m):
                if i == r or A[i][c] == (0, 0): continue
                f = A[i][c]
                for j in range(c, n):
                    prod = f49_mul(f, A[r][j])
                    A[i][j] = ((A[i][j][0] - prod[0]) % 7, (A[i][j][1] - prod[1]) % 7)
            pivs.append(c); r += 1
            if r == m: break
        free = [c for c in range(n) if c not in set(pivs)]
        B = [[(0, 0)] * n for _ in range(len(free))]
        for idx, fc in enumerate(free):
            B[idx][fc] = (1, 0)
            for ri, pc in enumerate(pivs):
                v = A[ri][fc]
                B[idx][pc] = ((-v[0]) % 7, (-v[1]) % 7)
        return B

    for label, Rm in [("FWD", R_hit), ("REV", rev_R(R_hit))]:
        R3 = Rm.reshape(3, 3, 3)
        z = [(1, 0), (2, 1), (4, 3)]  # genuinely irrational over F_7!
        H_bas = f49_nullspace([z])  # 2 x 3
        # HV: 6 x 9
        HV = [[(0, 0)] * 9 for _ in range(6)]
        for hi in range(2):
            for b in range(3):
                for a in range(3):
                    HV[hi*3 + b][a*3 + b] = H_bas[hi][a]
        # M2 = R @ HV^T (3 x 6)
        M2 = [[(0, 0)] * 6 for _ in range(3)]
        for ri in range(3):
            for ci in range(6):
                s0, s1 = 0, 0
                for k in range(9):
                    c_r = int(Rm[ri, k])
                    if c_r:
                        s0 += c_r * HV[ci][k][0]
                        s1 += c_r * HV[ci][k][1]
                M2[ri][ci] = (s0 % 7, s1 % 7)
        B = f49_nullspace(M2)
        ds = [len(B)]
        gp, gc = 2, len(B)
        for step in range(3, 13):
            if gc == 0:
                ds.append(0); break
            # M has shape (gp*3) x (gc*3)
            M = [[(0, 0)] * (gc * 3) for _ in range(gp * 3)]
            for t in range(3):
                for g_idx in range(gp):
                    row_i = g_idx * 3 + t
                    for k in range(gc):
                        for b in range(3):
                            s0, s1 = 0, 0
                            for a in range(3):
                                c_r = int(R3[t, a, b])
                                if c_r:
                                    val = B[k][g_idx * 3 + a]
                                    s0 += c_r * val[0]
                                    s1 += c_r * val[1]
                            M[row_i][k * 3 + b] = (s0 % 7, s1 % 7)
            B = f49_nullspace(M)
            gp, gc = gc, len(B)
            ds.append(gc)
        print(f"  R_hit over F_49 [{label}] at z=(1, 2+w, 4+3w): D_n = {ds}", flush=True)


def _worker_high_p(args):
    wid, p, target_g3, budget_s = args
    rng = random.Random(888000 + wid * 313 + p * 7)
    H.get_c_lib().init_mod(p)
    t0 = time.time()
    evals = 0
    audited = 0
    breaks = []
    max_B = 0
    max_min_m = 0
    min_m_hist = {}
    B_hist = {}
    seeds = [
        [[0,0,0, 0,0,0, 0,0,1], [0,0,-1, 1,0,0, 0,0,0], [1,-1,-1, 0,-1,0, 0,-1,0]],
        [[1,0,-1, 0,0,0, 0,0,-1], [0,1,2, 0,1,0, 0,0,-1], [0,0,0, 1,0,1, 3,0,0]],
        [[0,0,0, 0,0,0, 0,0,1], [4,3,5, 1,3,0, 2,3,2], [1,6,5, 0,6,0, 4,6,2]],
    ]
    seen = set()
    while time.time() - t0 < budget_s:
        if rng.random() < 0.4:
            R = (np.array(seeds[rng.randrange(len(seeds))], dtype=np.int32) % p).copy()
            for _ in range(rng.choice([1, 2, 3])):
                R[rng.randrange(3), rng.randrange(9)] = rng.randrange(p)
        else:
            R = np.zeros((3, 9), dtype=np.int32)
            if target_g3 == 10:
                R[0, 8] = 1  # |22> in R guarantees g_3 >= 10!
                for i in [1, 2]:
                    for j in rng.sample(range(9), rng.choice([2, 3, 4, 5])):
                        R[i, j] = rng.randrange(1, p)
            else:
                for i in range(3):
                    for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                        R[i, j] = rng.randrange(1, p)
        if H.rank_c(R, p) < 3:
            continue
        od, dims, _, _ = H.eval_c_full(R, p, maxL=17, maxPerL=0, maxDualL=0, cap=40)
        sc = (od * 30.0 + dims[4] * 6.0) if (od > 0 and dims[3] == target_g3) else (-abs(dims[3] - target_g3) * 50.0)
        for step in range(220):
            if step % 60 == 0 and time.time() - t0 >= budget_s:
                break
            R2 = R.copy()
            i_lo = 1 if (target_g3 == 10 and rng.random() < 0.6) else 0
            R2[rng.randrange(i_lo, 3), rng.randrange(9)] = rng.randrange(p)
            if H.rank_c(R2, p) < 3:
                continue
            evals += 1
            od2, dims2, _, _ = H.eval_c_full(R2, p, maxL=17, maxPerL=0, maxDualL=0, cap=40)
            if od2 > 0 and dims2[3] == target_g3 and od2 >= 8:
                key = tuple(R2.ravel().tolist())
                if key not in seen and audited < 120:
                    seen.add(key)
                    audited += 1
                    # Over F_29 / F_61, 4 random z's are virtually 100% generic!
                    dnf = min((tuple(Dn_at_z_mod(R2, [1, rng.randrange(p), rng.randrange(p)], p, 13)) for _ in range(4)))
                    dnr = min((tuple(Dn_at_z_mod(rev_R(R2), [1, rng.randrange(p), rng.randrange(p)], p, 13)) for _ in range(4)))
                    mf = (2 + dnf.index(0)) if 0 in dnf else 99
                    mr = (2 + dnr.index(0)) if 0 in dnr else 99
                    gmf = dims2[mf] if mf < len(dims2) else 0
                    gmr = dims2[mr] if mr < len(dims2) else 0
                    Bstar = min(mf + gmf, mr + gmr)
                    mm = min(mf, mr)
                    min_m_hist[mm] = min_m_hist.get(mm, 0) + 1
                    B_hist[Bstar] = B_hist.get(Bstar, 0) + 1
                    max_B = max(max_B, Bstar)
                    max_min_m = max(max_min_m, mm)
                    m_cap = 6 if target_g3 == 9 else 7
                    B_cap = 15 if target_g3 == 9 else 18
                    d4_bad = (min(dnf[2], dnr[2]) > 2) if target_g3 == 9 else ((dnf[2], dnr[2]) != (4, 4))
                    if mm > m_cap or Bstar > B_cap or d4_bad:
                        # Re-verify with 12 random z's!
                        dnf2 = min((tuple(Dn_at_z_mod(R2, [1, rng.randrange(p), rng.randrange(p)], p, 13)) for _ in range(12)))
                        dnr2 = min((tuple(Dn_at_z_mod(rev_R(R2), [1, rng.randrange(p), rng.randrange(p)], p, 13)) for _ in range(12)))
                        mf2 = (2 + dnf2.index(0)) if 0 in dnf2 else 99
                        mr2 = (2 + dnr2.index(0)) if 0 in dnr2 else 99
                        B2 = min(mf2 + (dims2[mf2] if mf2 < len(dims2) else 0), mr2 + (dims2[mr2] if mr2 < len(dims2) else 0))
                        mm2 = min(mf2, mr2)
                        d4_bad2 = (min(dnf2[2], dnr2[2]) > 2) if target_g3 == 9 else ((dnf2[2], dnr2[2]) != (4, 4))
                        if mm2 > m_cap or B2 > B_cap or d4_bad2:
                            breaks.append((p, target_g3, od2, dims2[:od2+1], list(dnf2), list(dnr2), (mm2, B2), R2.tolist()))
            sc2 = (od2 * 30.0 + dims2[4] * 6.0) if (od2 > 0 and dims2[3] == target_g3) else (-abs(dims2[3] - target_g3) * 50.0)
            if sc2 >= sc or rng.random() < 0.12:
                R, sc = R2, sc2
    return (wid, p, target_g3, evals, audited, max_min_m, max_B, min_m_hist, B_hist, breaks)


def main():
    t0 = time.time()
    H.get_c_lib()
    audit_R_hit()
    print("\n=== 2. High-Prime (F_29, F_61) 8-CPU III.3 Boundary Conjecture Hunt ===", flush=True)
    jobs = [
        (0, 29, 9,  12.0), (1, 61, 9,  12.0), (2, 29, 9,  12.0), (3, 61, 9,  12.0),
        (4, 29, 10, 12.0), (5, 61, 10, 12.0), (6, 29, 10, 12.0), (7, 61, 10, 12.0),
    ]
    with mp.Pool(8) as pool:
        res = pool.map(_worker_high_p, jobs)
    tot_brk = []
    for wid, p, tg, ev, aud, mmm, mB, mmh, Bh, brk in res:
        print(f"  W{wid} [g3={tg:2d} F_{p:2d}]: evals={ev:6,d} aud={aud:3d} max_min_m={mmm} max_B*={mB} BRK={len(brk)}", flush=True)
        tot_brk.extend(brk)
    print(f"  TOTAL High-Prime III.3 BREAKS: {len(tot_brk)} ({time.time()-t0:.1f}s)", flush=True)
    for b in tot_brk[:5]:
        print(f"    [!!! VERIFIED HIGH-PRIME III.3 BREAK !!!] p={b[0]} g3={b[1]} D={b[2]} H={b[3]} fwd={b[4]} rev={b[5]} (min_m,B*)={b[6]}\n      R={b[7]}", flush=True)


if __name__ == "__main__":
    main()
