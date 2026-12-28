#!/usr/bin/env python3
"""
PU2 Wave 5 — Ruthless Red-Team Blitz #1 on Track B Hypotheses (#122 & #123)
Runs on VM B (vm-b). Attacks ALL FIVE Track B hypotheses simultaneously:
  - Attack H1: Hunt finite-dying d=3, r=4 with g_3 >= 7 (BOTH free SA + dualized Rank-5 g_3^!>=4!)
  - Attack H2: Hunt finite-dying d=3, r=4 with g_3 == 3 and (L_die >= 7 OR g_4 >= 3 OR (g_4==2, g_5==2))
  - Attack H3: Hunt finite-dying d=3, r=4 with R ∩ Λ^2 != 0 (|12>-|21| in R) and L_die >= 7
  - Attack H4: Hunt finite-dying d=3, r=4 with SMOOTH det(R)=0 cubic in P^3 and L_die >= 6
  - Attack H5: Hunt finite-dying d=3, r=4 with dim(S_{1,2} ∩ S_{2,1}) == 5 and L_die >= 7 (G_6 != 0)
  - Attack B4: Check polynomial admissibility + SA hunt for ANY finite-dim Koszul d=3, r=4!
"""

import sys, time, random, math
import numpy as np
import sympy as sp

sys.path.insert(0, '/tmp/redteam_falsifier')
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
import w5_rt_r4_hunter as H


def fast_hilbert_mod(R, p, max_L=11, dim_cap=45):
    return H.hilbert_open_mod(R, p, d=3, max_L=max_L, dim_cap=dim_cap)


def compute_subkernels_mod(R, p, max_L=5):
    """Exact dim S_{p_l, q_r} for L = 4 (S_{1,1}) and L = 5 (S_{1,2}, S_{2,1}, and intersection Keff5)."""
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    R3 = R.reshape(r, 3, 3)
    B2, _ = H.nullspace_mod_with_free(R, p)
    G = {2: B2}
    for L in range(3, max_L + 1):
        prev = G[L - 1]
        gp = prev.shape[0]
        if gp == 0:
            G[L] = np.zeros((0, 3 ** L), dtype=np.int64)
            continue
        prev3 = prev.reshape(gp, 3 ** (L - 2), 3)
        M = (np.einsum('txy,abx->btay', R3, prev3) % p).reshape((3 ** (L - 2)) * r, gp * 3)
        coeff, _ = H.nullspace_mod_with_free(M, p)
        gc = coeff.shape[0]
        if gc == 0:
            G[L] = np.zeros((0, 3 ** L), dtype=np.int64)
        else:
            G[L] = (np.einsum('gay,as->gsy', coeff.reshape(gc, gp, 3), prev) % p).reshape(gc, 3 ** L)

    def subspace_basis(L, pl, qr):
        GL = G[L]
        if GL.shape[0] == 0:
            return np.zeros((0, 9), dtype=np.int64)
        mat = GL.reshape(GL.shape[0], 3 ** pl, 9, 3 ** qr).transpose(0, 1, 3, 2).reshape(-1, 9) % p
        # Return row-space basis via double nullspace (tiny 9 cols!)
        ns, _ = H.nullspace_mod_with_free(mat, p)
        bas, _ = H.nullspace_mod_with_free(ns, p)
        return bas

    s11 = subspace_basis(4, 1, 1)
    s12 = subspace_basis(5, 1, 2)
    s21 = subspace_basis(5, 2, 1)
    # Intersection s12 ∩ s21: ker([ns(s12); ns(s21)])
    n12, _ = H.nullspace_mod_with_free(s12, p)
    n21, _ = H.nullspace_mod_with_free(s21, p)
    keff5, _ = H.nullspace_mod_with_free(np.vstack([n12, n21]), p)
    return {
        "S11": s11.shape[0], "S12": s12.shape[0], "S21": s21.shape[0],
        "Keff5_inter": keff5.shape[0],
        "g": {L: G[L].shape[0] for L in G}
    }


def check_smooth_cubic_exact_mod(R, p):
    """
    Quick check: (1) check if any P^3(F_p) point is a singular point of det(sum t_i M_i) = 0;
    if 0 F_p singular points, return True (candidate for exact Groebner over bar{F}_p!).
    """
    R = np.asarray(R, dtype=np.int64) % p
    Ms = [R[i].reshape(3, 3) for i in range(4)]
    P3 = H.proj_points_mod(4, p)
    for c in P3:
        M = (c[0] * Ms[0] + c[1] * Ms[1] + c[2] * Ms[2] + c[3] * Ms[3]) % p
        # Compute classical adjugate (cofactor transpose) of 3x3 M mod p
        # d(det)/dt_i = tr(adj(M) * M_i)
        a00 = (M[1,1]*M[2,2] - M[1,2]*M[2,1]) % p
        a01 = (M[0,2]*M[2,1] - M[0,1]*M[2,2]) % p
        a02 = (M[0,1]*M[1,2] - M[0,2]*M[1,1]) % p
        a10 = (M[1,2]*M[2,0] - M[1,0]*M[2,2]) % p
        a11 = (M[0,0]*M[2,2] - M[0,2]*M[2,0]) % p
        a12 = (M[0,2]*M[1,0] - M[0,0]*M[1,2]) % p
        a20 = (M[1,0]*M[2,1] - M[1,1]*M[2,0]) % p
        a21 = (M[0,1]*M[2,0] - M[0,0]*M[2,1]) % p
        a22 = (M[0,0]*M[1,1] - M[0,1]*M[1,0]) % p
        adj = np.array([[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]], dtype=np.int64)
        # Note: if M is singular (det==0) AND tr(adj @ Ms[i]) == 0 for all i=0..3, then c is a singular point!
        if all(int(np.sum(adj * Ms[i].T)) % p == 0 for i in range(4)):
            # Check det(M) == 0 too (Euler identity 3*det = sum c_i grad_i => if p!=3 grad==0 implies det==0)
            detM = (M[0,0]*a00 + M[0,1]*a10 + M[0,2]*a20) % p
            if detM == 0:
                return False, c
    return True, None


def verify_smooth_groebner(R, p):
    """Exact algebraic-closure smoothness test of det(sum t_i M_i) = 0 over bar{F}_p via SymPy Groebner."""
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    M = sum(ti * sp.Matrix((R[i] % p).reshape(3, 3).tolist()) for i, ti in enumerate([t0, t1, t2, t3]))
    F = sp.expand(M.det())
    grads = [sp.diff(F, ti) for ti in (t0, t1, t2, t3)]
    # Check each affine chart t_k = 1 for common zero of grads + F over GF(p)!
    for k, tk in enumerate((t0, t1, t2, t3)):
        polys = [g.subs(tk, 1) for g in grads] + [F.subs(tk, 1)]
        vars_rem = [v for v in (t0, t1, t2, t3) if v != tk]
        gb = sp.groebner(polys, *vars_rem, modulus=p)
        if list(gb) != [1]:
            return False, f"singular_in_chart_t{k}=1", list(gb)[:3]
    return True, "SMOOTH_OVER_ALGEBRAIC_CLOSURE", []


def attack_H3_skew_symmetric(budget_s=14.0):
    print("\n=== [ATTACK H3] R ∩ Λ^2 != 0 (|12>-|21| in R): hunting L_die >= 7 ===", flush=True)
    t0 = time.time()
    rng = random.Random(30303)
    skew = np.array([0, 0, 0,  0, 0, 1,  0, -1, 0], dtype=np.int64)
    hits = []
    max_L_seen = 0
    evals = 0
    for p in [3, 5, 7, 11, 29]:
        if time.time() - t0 > budget_s:
            break
        row0 = skew % p
        for rst in range(40):
            if time.time() - t0 > budget_s:
                break
            for _ in range(50):
                R = np.zeros((4, 9), dtype=np.int64)
                R[0] = row0
                for i in range(1, 4):
                    if rst % 2 == 0:
                        for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                            R[i, j] = rng.choice([1, p - 1])
                    else:
                        R[i] = [rng.randrange(p) for _ in range(9)]
                if H.rank_mod(R, p) == 4:
                    break
            else:
                continue
            dims = fast_hilbert_mod(R, p, max_L=10)
            Ld = H.survival_length(dims)
            sc = (Ld * 10 + dims[1] * 0.5) if Ld is not None else (-dims[-1] * 0.5 if dims[-1] > 0 else -40)
            for step in range(250):
                if step % 50 == 0 and time.time() - t0 > budget_s:
                    break
                R2 = R.copy()
                i = rng.randrange(1, 4)  # keep row 0 fixed!
                if rng.random() < 0.7:
                    R2[i, rng.randrange(9)] = rng.randrange(p)
                else:
                    j1, j2 = rng.sample(range(9), 2)
                    R2[i, j1] = rng.randrange(p)
                    R2[i, j2] = rng.randrange(p)
                if H.rank_mod(R2, p) < 4:
                    continue
                evals += 1
                dims2 = fast_hilbert_mod(R2, p, max_L=10)
                Ld2 = H.survival_length(dims2)
                if Ld2 is not None:
                    if Ld2 > max_L_seen:
                        max_L_seen = Ld2
                    if Ld2 >= 7:
                        hits.append((p, Ld2, dims2, R2.tolist()))
                        print(f"  [!!! H3 BROKEN !!!] p={p} L_die={Ld2} dims={dims2}\n    R={R2.tolist()}", flush=True)
                        if len(hits) >= 3:
                            return hits
                sc2 = (Ld2 * 10 + dims2[1] * 0.5) if Ld2 is not None else (-dims2[-1] * 0.5 if dims2[-1] > 0 else -40)
                temp = max(0.08, 1.8 * (1.0 - step / 250))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [H3 Result] evals={evals}, max finite L_die={max_L_seen}, hits>=7: {len(hits)} ({time.time()-t0:.1f}s)", flush=True)
    return hits


def attack_H1_g3_ge_7(budget_s=14.0):
    print("\n=== [ATTACK H1] g_3 >= 7 Universality: hunting finite-dying g_3 >= 7 ===", flush=True)
    t0 = time.time()
    rng = random.Random(10101)
    hits = []
    min_g4_at_g3ge7 = 999
    g3ge7_count = 0
    for p in [3, 5, 7]:
        if time.time() - t0 > budget_s:
            break
        # Seed specifically on high-g3 algebras: push g3 up to 7+, then push g4, g5, ... DOWN to 0!
        for rst in range(45):
            if time.time() - t0 > budget_s:
                break
            for _ in range(50):
                # Structured seed: start near compression/nilpotent/so3+1 which ALREADY has g3=7!
                if rst % 3 == 0:
                    R = np.array([
                        [1,0,0, 0,0,0, 0,0,0],
                        [0,1,0, 1,0,0, 0,0,0],
                        [0,0,1, 0,1,0, 1,0,0],
                        [0,0,0, 0,0,1, 0,1,0],
                    ], dtype=np.int64) % p
                elif rst % 3 == 1:
                    R = np.array([
                        [0,1,0, p-1,0,0, 0,0,0],
                        [0,0,1, 0,0,0, p-1,0,0],
                        [0,0,0, 0,0,1, 0,p-1,0],
                        [1,0,0, 0,0,0, 0,0,0],
                    ], dtype=np.int64) % p
                else:
                    R = np.zeros((4, 9), dtype=np.int64)
                    for i in range(4):
                        for j in rng.sample(range(9), rng.choice([1, 2])):
                            R[i, j] = rng.choice([1, p - 1])
                if H.rank_mod(R, p) == 4:
                    break
            else:
                continue

            def score_h1(dims):
                g3 = dims[1]
                g4 = dims[2] if len(dims) > 2 else 0
                Ld = H.survival_length(dims)
                if g3 >= 7:
                    if Ld is not None:
                        return 1000.0 + Ld
                    # Strongly minimize g4 and later dims while keeping g3 >= 7!
                    tail = sum(x if x >= 0 else 60 for x in dims[2:8])
                    return 200.0 - g4 * 12.0 - tail * 0.5
                return g3 * 20.0 - g4 * 2.0

            dims = fast_hilbert_mod(R, p, max_L=10)
            sc = score_h1(dims)
            for step in range(250):
                if step % 50 == 0 and time.time() - t0 > budget_s:
                    break
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if H.rank_mod(R2, p) < 4:
                    continue
                dims2 = fast_hilbert_mod(R2, p, max_L=10)
                if dims2[1] >= 7:
                    g3ge7_count += 1
                    if dims2[2] < min_g4_at_g3ge7:
                        min_g4_at_g3ge7 = dims2[2]
                        print(f"  [H1 trace] p={p} new min g4={dims2[2]} at g3={dims2[1]}: dims={dims2}", flush=True)
                    Ld2 = H.survival_length(dims2)
                    if Ld2 is not None:
                        hits.append((p, Ld2, dims2, R2.tolist()))
                        print(f"  [!!! H1 BROKEN !!!] p={p} g3={dims2[1]} L_die={Ld2} dims={dims2}\n    R={R2.tolist()}", flush=True)
                        return hits
                sc2 = score_h1(dims2)
                temp = max(0.1, 2.5 * (1.0 - step / 250))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [H1 Result] g3>=7 audited={g3ge7_count}, min g4 seen={min_g4_at_g3ge7}, finite hits={len(hits)} ({time.time()-t0:.1f}s)", flush=True)
    return hits


def attack_H2_g3_eq_3(budget_s=12.0):
    print("\n=== [ATTACK H2] g_3 == 3 Cutoff=6 & Dim-3 Plateau: hunting finite (g3=3, L>=7 or g4>=3 or g4=g5=2) ===", flush=True)
    t0 = time.time()
    rng = random.Random(20202)
    hits = []
    profiles = {}
    for p in [3, 5, 7]:
        if time.time() - t0 > budget_s:
            break
        for rst in range(40):
            if time.time() - t0 > budget_s:
                break
            for _ in range(50):
                R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int64)
                if H.rank_mod(R, p) == 4:
                    break
            else:
                continue

            def score_h2(dims):
                g3 = dims[1]
                g4 = dims[2] if len(dims) > 2 else 0
                g5 = dims[3] if len(dims) > 3 else 0
                Ld = H.survival_length(dims)
                if g3 != 3:
                    return -abs(g3 - 3) * 20.0
                if Ld is not None:
                    return 50.0 + Ld * 15.0 + g4 * 5.0 + g5 * 5.0
                # infinite with g3=3: push slightly toward dying
                return 30.0 - sum(x if x >= 0 else 40 for x in dims[2:8]) * 0.5

            dims = fast_hilbert_mod(R, p, max_L=10)
            sc = score_h2(dims)
            for step in range(250):
                if step % 50 == 0 and time.time() - t0 > budget_s:
                    break
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if H.rank_mod(R2, p) < 4:
                    continue
                dims2 = fast_hilbert_mod(R2, p, max_L=10)
                if dims2[1] == 3:
                    Ld2 = H.survival_length(dims2)
                    if Ld2 is not None and Ld2 >= 5:
                        prof = dims2[:7]
                        profiles[prof] = profiles.get(prof, 0) + 1
                        if Ld2 >= 7 or dims2[2] >= 3 or (dims2[2] == 2 and dims2[3] == 2):
                            hits.append((p, Ld2, dims2, R2.tolist()))
                            print(f"  [!!! H2 BROKEN !!!] p={p} L_die={Ld2} dims={dims2}\n    R={R2.tolist()}", flush=True)
                            if len(hits) >= 3:
                                return hits
                sc2 = score_h2(dims2)
                temp = max(0.1, 2.0 * (1.0 - step / 250))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [H2 Result] hits={len(hits)}, finite g3=3 profiles (L>=5): {dict(list(profiles.items())[:10])} ({time.time()-t0:.1f}s)", flush=True)
    return hits


def attack_H4_H5_and_koszul(budget_s=18.0):
    print("\n=== [ATTACK H4, H5, B4] Smooth Cubic L>=6 + Keff5==5 L>=7 + Finite Koszul r=4 ===", flush=True)
    t0 = time.time()
    rng = random.Random(45454)
    h4_cands = []
    h5_hits = []
    kosz_hits = []
    seen_l6 = 0
    seen_l7 = 0
    for p in [3, 5, 7]:
        if time.time() - t0 > budget_s:
            break
        for rst in range(45):
            if time.time() - t0 > budget_s:
                break
            for _ in range(50):
                if rst % 2 == 0:
                    R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int64)
                else:
                    R = np.zeros((4, 9), dtype=np.int64)
                    for i in range(4):
                        for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                            R[i, j] = rng.randrange(1, p)
                if H.rank_mod(R, p) == 4:
                    break
            else:
                continue
            dims = fast_hilbert_mod(R, p, max_L=11)
            Ld = H.survival_length(dims)
            sc = (Ld * 12.0 + dims[1] * 0.5) if Ld is not None else (-dims[-1] * 0.5 if dims[-1] > 0 else -40)
            for step in range(220):
                if step % 50 == 0 and time.time() - t0 > budget_s:
                    break
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if H.rank_mod(R2, p) < 4:
                    continue
                dims2 = fast_hilbert_mod(R2, p, max_L=11)
                Ld2 = H.survival_length(dims2)
                if Ld2 is not None and Ld2 >= 6:
                    seen_l6 += 1
                    # Check H4: smooth cubic?
                    if p <= 5:
                        sm_fp, _ = check_smooth_cubic_exact_mod(R2, p)
                        if sm_fp:
                            ok_alg, msg, gb = verify_smooth_groebner(R2, p)
                            if ok_alg:
                                h4_cands.append((p, Ld2, dims2, R2.tolist()))
                                print(f"  [!!! H4 BROKEN (EXACT SMOOTH CUBIC L={Ld2}) !!!] p={p} dims={dims2}\n    R={R2.tolist()}", flush=True)
                    # Check B4: Koszul?
                    K2, _ = H.nullspace_mod_with_free(R2, p)
                    dual2 = H.hilbert_open_mod(K2, p, d=3, max_L=10, dim_cap=50)
                    kok, _, _ = H.koszul_product_check((1, 3) + dims2, (1, 3) + dual2)
                    if kok:
                        kosz_hits.append((p, Ld2, dims2, dual2, R2.tolist()))
                        print(f"  [!!! B4 BROKEN (FINITE KOSZUL) !!!] p={p} L={Ld2} dims={dims2} dual={dual2}", flush=True)
                    # Check H5: Keff5 == 5 with L >= 7?
                    if Ld2 >= 7:
                        seen_l7 += 1
                        sk = compute_subkernels_mod(R2, p, max_L=5)
                        if sk["Keff5_inter"] == 5 or (sk["S12"] == 5 and sk["S21"] == 5):
                            h5_hits.append((p, Ld2, dims2, sk, R2.tolist()))
                            print(f"  [!!! H5 BROKEN (Keff5=5 at L={Ld2}) !!!] p={p} dims={dims2} sk={sk}\n    R={R2.tolist()}", flush=True)
                sc2 = (Ld2 * 12.0 + dims2[1] * 0.5) if Ld2 is not None else (-dims2[-1] * 0.5 if dims2[-1] > 0 else -40)
                temp = max(0.1, 2.0 * (1.0 - step / 220))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [H4/H5/B4 Result] L>=6 audited={seen_l6}, L>=7 audited={seen_l7}, H4_smooth_breaks={len(h4_cands)}, H5_Keff5_breaks={len(h5_hits)}, B4_koszul_breaks={len(kosz_hits)} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    attack_H1_g3_ge_7(budget_s=14.0)
    attack_H2_g3_eq_3(budget_s=12.0)
    attack_H3_skew_symmetric(budget_s=14.0)
    attack_H4_H5_and_koszul(budget_s=18.0)
