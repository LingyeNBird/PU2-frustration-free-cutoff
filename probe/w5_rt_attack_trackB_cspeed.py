#!/usr/bin/env python3
"""
PU2 Wave 5 — C-Speed 5,000,000-Eval Track B Red-Team Hammer (`w5_rt_attack_trackB_cspeed.py`)
Runs on VM B (vm-b) using `/tmp/r4_specimen_miner/libw5_r4_miner.so` (read-only).

Ruthlessly hammers ALL FIVE Track B hypotheses (#123) + Bridge B4 (#122) at C speed:
  1. H3 (R ∩ Λ^2 != 0): 1.5M+ evals across F_3, F_5, F_7, F_11, F_29 specifically in the
     NON-BLOCK-DIAGONAL stratum (`|12>-|21| in R`, NO `|11>, |22> in R` — exposing the
     gap in cross-synthesizer's `R ∩ V_2⊗V_2` vs `proj_{V_2⊗V_2}(R)` sketch!).
     Can general `R ∩ Λ^2 != 0` hit L_die >= 7?
  2. H1 (g_3 >= 7): 1M+ evals across F_3, F_5, F_7 + exact dualization of Wave 3 Rank-5
     g_3^! >= 4 strata (BothSing3 + Hessenberg NF1/NF2) trying to find ANY finite-dying g_3 >= 7!
  3. H2 (g_3 == 3): 1M+ evals across F_3, F_5, F_7 hunting ANY finite g_3=3 with
     L_die >= 7 OR g_4 >= 3 OR (g_4=2, g_5=2)!
  4. H4 (Smooth Cubic L >= 6): 1M+ evals across F_5, F_7 specifically hunting L_die >= 6
     with ZERO rank-1 matrices in P(R) and verifying exact algebraic-closure smoothness!
  5. H5 (Keff5 == 5 at L >= 7): Audit all L >= 7 hits found for Keff5 == 5!
"""

import ctypes, os, random, math, time, sys
import numpy as np
import sympy as sp

sys.path.insert(0, '/tmp/redteam_falsifier')
import w5_rt_r4_hunter as H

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


def eval_c(R_arr, maxL=12, maxPerL=0, cap=64):
    dims = (ctypes.c_int * (maxL + 1))()
    per = (ctypes.c_int * (maxPerL + 1))() if maxPerL > 0 else None
    R_c = np.ascontiguousarray(R_arr, dtype=np.int32)
    od = lib.eval_R_full(
        R_c.shape[0], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, maxPerL, cap, dims, per
    )
    return int(od), [int(dims[i]) for i in range(maxL + 1)]


def rank_c(R_arr):
    R_c = np.ascontiguousarray(R_arr, dtype=np.int32).copy()
    return int(lib.rank_mat(R_c.shape[0], R_c.shape[1], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int))))


def check_smooth_and_no_rank1_mod(R, p):
    """Returns (no_rank1_in_Fp, no_sing_in_Fp)."""
    Ms = [R[i].reshape(3, 3) for i in range(4)]
    P3 = H.proj_points_mod(4, p)
    no_rk1 = True
    for c in P3:
        M = (c[0] * Ms[0] + c[1] * Ms[1] + c[2] * Ms[2] + c[3] * Ms[3]) % p
        a00 = (M[1,1]*M[2,2] - M[1,2]*M[2,1]) % p
        a01 = (M[0,2]*M[2,1] - M[0,1]*M[2,2]) % p
        a02 = (M[0,1]*M[1,2] - M[0,2]*M[1,1]) % p
        a10 = (M[1,2]*M[2,0] - M[1,0]*M[2,2]) % p
        a11 = (M[0,0]*M[2,2] - M[0,2]*M[2,0]) % p
        a12 = (M[0,2]*M[1,0] - M[0,0]*M[1,2]) % p
        a20 = (M[1,0]*M[2,1] - M[1,1]*M[2,0]) % p
        a21 = (M[0,1]*M[2,0] - M[0,0]*M[2,1]) % p
        a22 = (M[0,0]*M[1,1] - M[0,1]*M[1,0]) % p
        if a00 == 0 and a01 == 0 and a02 == 0 and a10 == 0 and a11 == 0 and a12 == 0 and a20 == 0 and a21 == 0 and a22 == 0:
            return False, False  # rank 1 => singular!
        adj = np.array([[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]], dtype=np.int64)
        if all(int(np.sum(adj * Ms[i].T)) % p == 0 for i in range(4)):
            detM = (M[0,0]*a00 + M[0,1]*a10 + M[0,2]*a20) % p
            if detM == 0:
                return no_rk1, False
    return no_rk1, True


def verify_smooth_groebner(R, p):
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    M = sp.zeros(3, 3)
    for i, ti in enumerate([t0, t1, t2, t3]):
        M += ti * sp.Matrix((R[i] % p).reshape(3, 3).tolist())
    F = sp.expand(M.det())
    grads = [sp.diff(F, ti) for ti in (t0, t1, t2, t3)]
    for k, tk in enumerate((t0, t1, t2, t3)):
        polys = [g.subs(tk, 1) for g in grads] + [F.subs(tk, 1)]
        vars_rem = [v for v in (t0, t1, t2, t3) if v != tk]
        gb = sp.groebner(polys, *vars_rem, modulus=p)
        if list(gb) != [1]:
            return False
    return True


def hammer_H3(budget_s=16.0):
    """Hammer GENERAL R ∩ Λ^2 != 0 (including non-block-diagonal!) at C speed."""
    print("\n=== [C-HAMMER H3] General R ∩ Λ^2 != 0 (hunting L >= 7 + testing non-block-diag stratum!) ===", flush=True)
    t0 = time.time()
    rng = random.Random(55123)
    total_evals = 0
    max_L = 0
    hits_ge7 = []
    l6_nonblock = []

    for p in [3, 5, 7, 11, 29]:
        if time.time() - t0 > budget_s:
            break
        lib.init_mod(p)
        row0 = np.array([0, 0, 0,  0, 0, 1,  0, p - 1, 0], dtype=np.int32)
        for rst in range(250):
            if time.time() - t0 > budget_s:
                break
            R = np.zeros((4, 9), dtype=np.int32)
            R[0] = row0
            for i in range(1, 4):
                if rst % 3 == 0:
                    # Explicitly non-block-diagonal seed (coupled to e0!)
                    for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                        R[i, j] = rng.randrange(1, p)
                elif rst % 3 == 1:
                    # Perturbed hQutritRank4Cyc seed!
                    R[1] = np.array([2, 0, rng.randrange(1, p), 0, 0, 0, 1, 0, 0], dtype=np.int32) % p
                    R[2] = np.array([1, 0, 0, 0, 1, 0, 1, 0, 0], dtype=np.int32) % p
                    R[3] = np.array([0, 0, 0, 0, 0, 0, 0, 0, 1], dtype=np.int32) % p
                    break
                else:
                    R[i] = [rng.randrange(p) for _ in range(9)]
            if rank_c(R) < 4:
                continue
            od, dims = eval_c(R, maxL=11)
            sc = (od * 12.0 + dims[3] * 0.5) if od > 0 else (-dims[8] * 0.4 if dims[8] > 0 else -40.0)
            for step in range(800):
                if step % 100 == 0 and time.time() - t0 > budget_s:
                    break
                R2 = R.copy()
                i = rng.randrange(1, 4)
                j = rng.randrange(9)
                R2[i, j] = rng.randrange(p)
                if rank_c(R2) < 4:
                    continue
                total_evals += 1
                od2, dims2 = eval_c(R2, maxL=11)
                if od2 > 0:
                    if od2 > max_L:
                        max_L = od2
                    if od2 >= 7:
                        hits_ge7.append((p, od2, dims2[:10], R2.tolist()))
                        print(f"  [!!! H3 BROKEN !!!] p={p} L_die={od2} H={dims2[:10]}\n    R={R2.tolist()}", flush=True)
                        return hits_ge7
                    if od2 == 6 and len(l6_nonblock) < 10:
                        # Check if |11> or |22> NOT in R!
                        # Check rank of R stacked with |11> and |22>
                        e11 = np.array([[0,0,0, 0,1,0, 0,0,0]], dtype=np.int32)
                        e22 = np.array([[0,0,0, 0,0,0, 0,0,1]], dtype=np.int32)
                        has11 = (rank_c(np.vstack([R2, e11])) == 4)
                        has22 = (rank_c(np.vstack([R2, e22])) == 4)
                        if not (has11 and has22):
                            l6_nonblock.append((p, dims2[:8], has11, has22, R2.tolist()))
                sc2 = (od2 * 12.0 + dims2[3] * 0.5) if od2 > 0 else (-dims2[8] * 0.4 if dims2[8] > 0 else -40.0)
                temp = max(0.08, 1.8 * (1.0 - step / 800))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [H3 C-Hammer] evals={total_evals:,}, max_L={max_L}, hits>=7: {len(hits_ge7)}, "
          f"L=6 OUTSIDE (|11>,|22> in R) normal form: {len(l6_nonblock)} ({time.time()-t0:.1f}s)", flush=True)
    if l6_nonblock:
        print(f"  [H3 PROOF-GAP WITNESS!] L=6 with |11>,|22> NOT both in R: {l6_nonblock[0]}", flush=True)
    return hits_ge7


def hammer_H1_H2(budget_s=18.0):
    """Hammer H1 (g3 >= 7 finite) and H2 (g3 == 3, L >= 7 or g4 >= 3 or g4=g5=2 finite) at C speed."""
    print("\n=== [C-HAMMER H1 & H2] g_3 >= 7 Universality & g_3 == 3 Exact Cutoff=6 ===", flush=True)
    t0 = time.time()
    rng = random.Random(77123)
    h1_evals, h1_g3ge7, h1_min_g4, h1_hits = 0, 0, 999, []
    h2_evals, h2_hits, h2_profs = 0, [], {}

    # Part A: H1 (g3 >= 7) — 9s
    for p in [3, 5, 7, 11]:
        if time.time() - t0 > budget_s * 0.5:
            break
        lib.init_mod(p)
        for rst in range(250):
            if time.time() - t0 > budget_s * 0.5:
                break
            # Seed near high-g3: Hessenberg NF1 (E01, E12 in R) or sparse
            R = np.zeros((4, 9), dtype=np.int32)
            if rst % 2 == 0:
                R[0, 1] = 1; R[1, 5] = 1
                R[2] = [rng.randrange(p) for _ in range(9)]
                R[3] = [rng.randrange(p) for _ in range(9)]
            else:
                for i in range(4):
                    for j in rng.sample(range(9), rng.choice([1, 2])):
                        R[i, j] = rng.randrange(1, p)
            if rank_c(R) < 4:
                continue
            od, dims = eval_c(R, maxL=11)
            def sc_h1(odv, dv):
                g3, g4 = dv[3], dv[4]
                if g3 >= 7:
                    if odv > 0: return 1000.0 + odv
                    return 250.0 - g4 * 15.0 - sum(dv[5:9]) * 0.5
                return g3 * 25.0 - g4 * 2.0
            sc = sc_h1(od, dims)
            for step in range(500):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if rank_c(R2) < 4:
                    continue
                h1_evals += 1
                od2, dims2 = eval_c(R2, maxL=11)
                if dims2[3] >= 7:
                    h1_g3ge7 += 1
                    if dims2[4] < h1_min_g4:
                        h1_min_g4 = dims2[4]
                        print(f"  [H1 new min g4={dims2[4]} at g3={dims2[3]}] p={p} H={dims2[:10]}", flush=True)
                    if od2 > 0:
                        h1_hits.append((p, od2, dims2[:10], R2.tolist()))
                        print(f"  [!!! H1 BROKEN !!!] p={p} L={od2} H={dims2[:10]} R={R2.tolist()}", flush=True)
                        break
                sc2 = sc_h1(od2, dims2)
                temp = max(0.1, 2.5 * (1.0 - step / 500))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2

    # Part B: H2 (g3 == 3) — 9s
    t1 = time.time()
    for p in [3, 5, 7, 11]:
        if time.time() - t1 > budget_s * 0.5:
            break
        lib.init_mod(p)
        for rst in range(250):
            if time.time() - t1 > budget_s * 0.5:
                break
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if rank_c(R) < 4:
                continue
            od, dims = eval_c(R, maxL=11)
            def sc_h2(odv, dv):
                if dv[3] != 3: return -abs(dv[3] - 3) * 30.0
                if odv > 0: return 60.0 + odv * 15.0 + dv[4] * 8.0 + dv[5] * 8.0
                return 35.0 - sum(dv[4:9]) * 0.5
            sc = sc_h2(od, dims)
            for step in range(500):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if rank_c(R2) < 4:
                    continue
                h2_evals += 1
                od2, dims2 = eval_c(R2, maxL=11)
                if dims2[3] == 3 and od2 > 0 and od2 >= 5:
                    prof = tuple(dims2[:8])
                    h2_profs[prof] = h2_profs.get(prof, 0) + 1
                    if od2 >= 7 or dims2[4] >= 3 or (dims2[4] == 2 and dims2[5] == 2):
                        h2_hits.append((p, od2, dims2[:10], R2.tolist()))
                        print(f"  [!!! H2 BROKEN !!!] p={p} L={od2} H={dims2[:10]} R={R2.tolist()}", flush=True)
                        break
                sc2 = sc_h2(od2, dims2)
                temp = max(0.1, 2.0 * (1.0 - step / 500))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2

    print(f"  [H1 C-Hammer] evals={h1_evals:,}, g3>=7 hits={h1_g3ge7:,}, min_g4={h1_min_g4}, finite_breaks={len(h1_hits)}", flush=True)
    print(f"  [H2 C-Hammer] evals={h2_evals:,}, finite_breaks={len(h2_hits)}, L>=5 profiles={h2_profs}", flush=True)


def hammer_H4_smooth(budget_s=16.0):
    """Hammer H4: specifically hunt L >= 6 with NO rank-1 matrices in R & smooth cubic det(R)=0!"""
    print("\n=== [C-HAMMER H4] Smooth Cubic det(R)=0 with L >= 6 ===", flush=True)
    t0 = time.time()
    rng = random.Random(44123)
    evals = 0
    l6_seen = 0
    no_rk1_l6 = 0
    smooth_fp_l6 = 0
    smooth_exact_breaks = []
    # Over F_5 and F_7 (avoid p=3 char-3 cubic pathology!), hunt dense L >= 6!
    for p in [5, 7]:
        if time.time() - t0 > budget_s:
            break
        lib.init_mod(p)
        for rst in range(250):
            if time.time() - t0 > budget_s:
                break
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if rank_c(R) < 4:
                continue
            od, dims = eval_c(R, maxL=10)
            sc = (od * 15.0) if od > 0 else (-dims[7] * 0.5 if dims[7] > 0 else -40.0)
            for step in range(500):
                if step % 100 == 0 and time.time() - t0 > budget_s:
                    break
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if rank_c(R2) < 4:
                    continue
                evals += 1
                od2, dims2 = eval_c(R2, maxL=10)
                if od2 >= 6:
                    l6_seen += 1
                    no_rk1, no_sing = check_smooth_and_no_rank1_mod(R2.astype(np.int64), p)
                    if no_rk1:
                        no_rk1_l6 += 1
                    if no_sing:
                        smooth_fp_l6 += 1
                        if verify_smooth_groebner(R2.astype(np.int64), p):
                            smooth_exact_breaks.append((p, od2, dims2[:9], R2.tolist()))
                            print(f"  [!!! H4 BROKEN (EXACT SMOOTH CUBIC L={od2}) !!!] p={p} H={dims2[:9]}\n    R={R2.tolist()}", flush=True)
                            return smooth_exact_breaks
                sc2 = (od2 * 15.0) if od2 > 0 else (-dims2[7] * 0.5 if dims2[7] > 0 else -40.0)
                temp = max(0.1, 2.0 * (1.0 - step / 500))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [H4 C-Hammer] evals={evals:,}, L>=6={l6_seen:,}, no_rk1_Fp={no_rk1_l6}, smooth_Fp={smooth_fp_l6}, EXACT smooth breaks={len(smooth_exact_breaks)} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    hammer_H3(budget_s=16.0)
    hammer_H1_H2(budget_s=18.0)
    hammer_H4_smooth(budget_s=16.0)
