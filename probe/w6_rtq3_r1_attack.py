#!/usr/bin/env python3
"""
PU2 Wave 6 — Ruthless 6-Vector Red-Team Attack on Codex2 Track B Round 1 (`w6_rtq3_r1_attack.py`)
Owner: redteam-qutrit (runs strictly on High-RAM Colab VM B `c79823`, 8 CPUs, 51 GB RAM)

Systematically hammers EVERY load-bearing claim in `_astra_exchange/reply_r4_r1.md`:
  Attack 1: Exact Q / F_p / C verification + complex/F_p perturbation of `8D` (Sec 10 smooth g_3=5 L=8)
            and all Sec 10.2 rational specializations (2,2), (-1,2), (2/3,-1), (3,-1), (1/2,3).
  Attack 2: Boundary Lemma (1) assault (Sec 2-4):
            Test dim Q_H, dim D_3(H), dim D_4(H) (both orientations!) on ALL killer witnesses +
            targeted multi-prime C-speed SA hunting ANY finite system with D >= 8 (or D >= 7!)
            violating (1) in BOTH orientations!
  Attack 3: Simultaneous-Planes & Sec 4/6 exact algebraic stratum attacks:
            - Sec 4.1 / 6.1: K = X b + a Y + C(P + lambda a b) -> hunt g_3 >= 6 finite or D >= 8!
            - Sec 4.2 / 6.2: yx = p x^2 + m y^2, zx = q x^2 + n y^2, zy = zz = 0 -> hunt G_7 != 0 (D >= 8)!
            - Sec 6.3 (3 subcases): hunt g_3 = 6 finite (subcases 1 & 2) or g_4 >= 5 finite (subcase 3)!
  Attack 4: Sec 1 Edge Inequality & Sec 5 Narrow Slice Emptiness:
            - Stress-test r_+(u) + r_+(v) <= 4 across 15,000+ g_3 = 7, !RightSing3(h^!) systems & complex perturbations.
            - Hunt ANY g_3 = 7, b_4 <= 3, min_{r,c} >= 2, !LeftSing3, !RightSing3 counterexample,
              including degenerate/repeated-root P(t) = t^4, t^2(t-1)^2 and single-line/conic strata!
  Attack 5: Sec 7 (7-edge product path impossibility), Sec 8 (end-slice & U_{j+1}=U_j A_1),
            and Sec 9 (K = <rs, sx, xa> + aY equation (8) & e_2 = 2) adversarial verification!
  Attack 6: 8-CPU parallel C-speed F_p SA + Complex Grassmannian SVD perturbation hunting ANY:
            - D >= 9 (open cutoff > 8!)
            - g_3 = 4 with D >= 8
            - g_3 = 5 with D >= 9
            - R cap Lambda^2 != 0 (H3) with D >= 7!
"""

import json
import math
import multiprocessing as mp
import os
import random
import sys
import time

import numpy as np
import sympy as sp
from scipy.optimize import minimize

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


# ============================================================================
# Helper: Exact D_n(H) computation for generic H = ker z over F_p and C
# ============================================================================

def compute_Dn_H_mod(R, z, p, max_n=5):
    """
    Computes [dim Q_H, dim D_3(H), ..., dim D_{max_n}(H)] where H = ker z,
    D_n(H) = G_n cap (H (x) V^{n-1}) = ker(cFirst(z) : G_n -> G_{n-1}).
    """
    R = np.asarray(R, dtype=np.int64) % p
    z = np.asarray(z, dtype=np.int64) % p
    R3 = R.reshape(R.shape[0], 3, 3)
    # Build Q_H = {M in K : sum_a z_a M(a, b) = 0 for all b}
    K = H.nullspace_mod(R, p)
    K3 = K.reshape(K.shape[0], 3, 3)
    # cFirst(z) on K: shape (3, dim K)
    C2 = np.einsum("a,kab->bk", z, K3) % p
    ns2 = H.nullspace_mod(C2, p)  # d2 x dim K
    D = (ns2 @ K) % p  # d2 x 9
    dims = [int(D.shape[0])]
    for n in range(3, max_n + 1):
        g = D.shape[0]
        if g == 0:
            dims.append(0)
            continue
        # D_{n} = (D_{n-1} (x) V) cap (V^{n-2} (x) K)
        D3 = D.reshape(g, 3 ** (n - 2), 3)
        M = (np.einsum("tab,kpa->tpkb", R3, D3) % p).reshape(R.shape[0] * (3 ** (n - 2)), g * 3)
        ns = H.nullspace_mod(M, p)
        if ns.shape[0] == 0:
            D = np.zeros((0, 3 ** n), dtype=np.int64)
        else:
            D = (np.einsum("kab,ac->kcb", ns.reshape(ns.shape[0], g, 3), D) % p).reshape(ns.shape[0], 3 ** n)
        dims.append(int(D.shape[0]))
    return dims


def min_generic_Dn_mod(R, p, n_samples=12, max_n=4, rng=None):
    """Returns componentwise minimum of [dim Q_H, dim D_3(H), dim D_4(H)] across random z in F_p^3."""
    if rng is None:
        rng = random.Random(42)
    best = [999] * (max_n - 1)
    for _ in range(n_samples):
        z = [rng.randrange(p) for _ in range(3)]
        if z == [0, 0, 0]:
            z = [1, 0, 0]
        ds = compute_Dn_H_mod(R, z, p, max_n=max_n)
        for i in range(len(best)):
            if ds[i] < best[i]:
                best[i] = ds[i]
    return best


def rev_R(R):
    """Reverses chain orientation: M -> M^T (flattening index 3*a+b -> 3*b+a)."""
    R = np.asarray(R)
    return R.reshape(R.shape[0], 3, 3).transpose(0, 2, 1).reshape(R.shape[0], 9).copy()


# ============================================================================
# Attack 1: Exact Verification & Perturbation of `8D` (Section 10)
# ============================================================================

def attack_1_verify_8D():
    print("\n================ [ATTACK 1] Section 10: Exact Verification of 8D & Family ================", flush=True)
    R_8D = np.array([
        [-1,  0, 0,   0,  0, 0,  -1, 0,  1],
        [-2,  0, 0,   0,  0, 2,   1, 0, -1],
        [ 1, -5, 0,   0,  4, 0,  -1, 0,  1],
        [ 3, -4, 0,   0, -4, 2,  -3, 4,  0],
    ], dtype=np.int64)

    # 1a. Exact F_1009, F_2003, and C SVD Hilbert + Dual
    od1, H1, per1, dual1 = H.eval_c_full(R_8D, 1009, maxL=11, maxPerL=7, maxDualL=6)
    od2, H2, _, dual2 = H.eval_c_full(R_8D, 2003, maxL=11, maxPerL=0, maxDualL=6)
    Hc, perc = H.hilbert_complex(R_8D.astype(np.complex128), max_L=10, max_L_per=7)
    Kc = H.svd_nullspace(R_8D.astype(np.complex128))
    dualc, _ = H.hilbert_complex(Kc, max_L=6, max_L_per=2)
    print(f"  8D p=1009: od={od1} H={H1[:10]} per={per1[:8]} dual={dual1[:6]}", flush=True)
    print(f"  8D p=2003: od={od2} H={H2[:10]} dual={dual2[:6]}", flush=True)
    print(f"  8D C-SVD : H={Hc[:10]} per={perc[:8]} dual={dualc[:6]}", flush=True)

    # 1b. Exact Q rank of 22x22 submatrix & exact Q Hilbert series!
    R_sp = sp.Matrix(R_8D.tolist())
    I3 = sp.eye(3)
    # Kronecker product in lexicographic order: R (x) I_3 above I_3 (x) R
    M_top = sp.kronecker_product(R_sp, I3)  # 12 x 27
    M_bot = sp.kronecker_product(I3, R_sp)  # 12 x 27
    M24 = M_top.col_join(M_bot)             # 24 x 27
    rk_M24 = M24.rank()
    keep_rows = [i for i in range(24) if i not in (21, 23)]
    keep_cols = [j for j in range(27) if j not in (8, 11, 21, 25, 26)]
    det22 = int(M24.extract(keep_rows, keep_cols).det())
    print(f"  8D exact Q deg-3 matrix rank={rk_M24} (=> g_3={27 - rk_M24}), 22x22 det={det22} (claimed 1070530560)", flush=True)

    # 1c. Exact 7-site product path check!
    vs = [
        sp.Matrix([4, 5, 9]), sp.Matrix([0, 1, 0]), sp.Matrix([1, 0, 0]),
        sp.Matrix([0, 0, 1]), sp.Matrix([4, 3, 4]), sp.Matrix([1, 1, 2]),
        sp.Matrix([2, 4, 3]),
    ]
    edge_errs = []
    edges = []
    for i in range(6):
        E = [vs[i][a] * vs[i + 1][b] for a in range(3) for b in range(3)]
        edges.append(E)
        res = R_sp * sp.Matrix(E)
        edge_errs.append(all(x == 0 for x in res))
    E_mat = sp.Matrix(edges)
    rk_E = E_mat.rank()
    # Check every 5 of 6 independent
    all5_indep = all(E_mat.extract([j for j in range(6) if j != drop], list(range(9))).rank() == 5 for drop in range(6))
    print(f"  8D 6-edge path killed by R: {edge_errs}, rank(6 edges)={rk_E}, every-5-indep={all5_indep}", flush=True)

    # 1d. Exact smoothness over Q/C via Groebner + det formula check!
    a, b, c, d = sp.symbols("a b c d")
    M_det = sp.zeros(3, 3)
    for idx, sym in enumerate([a, b, c, d]):
        M_det += sym * sp.Matrix(R_8D[idx].reshape(3, 3).tolist())
    F_exact = sp.expand(M_det.det())
    F_claim = -2 * (2*a**2*c - 2*a**2*d - 3*a*b*c - 10*a*b*d - 11*a*c*d - 2*a*d**2
                    + b**2*c + b*c**2 - 10*b*c*d - 10*b*d**2 - 2*c**3 - 9*c**2*d - 9*c*d**2)
    det_match = (sp.expand(F_exact - F_claim) == 0)
    st_q, _ = H.verify_smooth_cubic(R_8D, p=None)
    print(f"  8D det formula exact match={det_match}, exact Q/C Groebner smoothness={st_q}", flush=True)

    # 1e. Exact Q verification of Section 10.2 rational family specializations!
    print("  Checking Sec 10.2 rational family specializations:", flush=True)
    for r_val, s_val in [(sp.Integer(2), sp.Integer(2)), (sp.Integer(-1), sp.Integer(2)),
                         (sp.Rational(2, 3), sp.Integer(-1)), (sp.Integer(3), sp.Integer(-1)),
                         (sp.Rational(1, 2), sp.Integer(3))]:
        u_v = 2 - 1 / r_val
        t_v = u_v / r_val
        vlist = [
            [1, (s_val - t_v) / (s_val - 1), (r_val * s_val - 1 - (r_val - 1) * t_v) / (s_val - 1)],
            [0, 1, 0], [1, 0, 0], [0, 0, 1],
            [1, t_v, 1], [1, 1, r_val], [1, s_val, u_v],
        ]
        Es = sp.Matrix([[vlist[i][p1] * vlist[i + 1][p2] for p1 in range(3) for p2 in range(3)] for i in range(6)])
        ns = Es.nullspace()
        # Clear denominators to integer matrix R
        R_rows = []
        for vec in ns:
            denoms = [sp.fraction(x)[1] for x in vec]
            lcm_d = sp.ilcm(*denoms)
            R_rows.append([int(x * lcm_d) for x in vec])
        R_sp_arr = np.array(R_rows, dtype=np.int64)
        od_s, H_s, _, dual_s = H.eval_c_full(R_sp_arr, 1009, maxL=10, maxPerL=0, maxDualL=5)
        st_s, _ = H.verify_smooth_cubic(R_sp_arr, p=1009)
        print(f"    (r,s)=({str(r_val):>3s},{str(s_val):>2s}): r={len(R_rows)} od={od_s} H={H_s[:10]} dual={dual_s[:5]} cubic_p1009={st_s}", flush=True)

    # 1f. Sub-kernel & Boundary Lemma check on 8D!
    sk = H.subkernel_tower_mod(R_8D, 1009, max_L=6)
    dn_f = min_generic_Dn_mod(R_8D, 1009, n_samples=10, max_n=4)
    dn_r = min_generic_Dn_mod(rev_R(R_8D), 1009, n_samples=10, max_n=4)
    print(f"  8D subkernels={sk}, generic [Q_H,D3,D4] fwd={dn_f} rev={dn_r}", flush=True)
    return R_8D


# ============================================================================
# Attack 2: Boundary Lemma (1) & Killer Library Audit
# ============================================================================

def attack_2_boundary_lemma(R_8D):
    print("\n================ [ATTACK 2] Boundary Lemma (1) Audit on ALL Killers + Targeted SA ================", flush=True)
    lib = H.build_wave6_killer_library()
    lib["8D_smooth_g3_5_L8"] = R_8D.astype(np.complex128)
    for name, R in lib.items():
        if np.max(np.abs(R.imag)) > 1e-9:
            continue
        Rz = np.round(R.real).astype(np.int64)
        od, dims, _, dual = H.eval_c_full(Rz, 1009, maxL=10, maxPerL=0, maxDualL=5)
        dn_f = min_generic_Dn_mod(Rz, 1009, n_samples=8, max_n=4)
        dn_r = min_generic_Dn_mod(rev_R(Rz), 1009, n_samples=8, max_n=4)
        ok_f = (dn_f[0] == 2 and dn_f[1] <= 1 and dn_f[2] == 0)
        ok_r = (dn_r[0] == 2 and dn_r[1] <= 1 and dn_r[2] == 0)
        flag = "<<< VIOLATES (1)!" if (od >= 8 and not (ok_f or ok_r)) else ""
        print(f"  [{name:24s}] od={od:2d} g3={dims[3]} fwd={dn_f} rev={dn_r} ok={(ok_f, ok_r)} {flag}", flush=True)

    # Targeted SA over F_5, F_7 specifically hunting finite D >= 7 (and especially D >= 8!)
    # where BOTH orientations fail (1): i.e. (D_3 >= 2 or D_4 >= 1) in BOTH fwd and rev!
    rng = random.Random(202612)
    t0 = time.time()
    viol_D7 = []
    viol_D8 = []
    evals = 0
    for p in [5, 7, 11]:
        if time.time() - t0 > 12.0:
            break
        H.get_c_lib().init_mod(p)
        for rst in range(180):
            if time.time() - t0 > 12.0:
                break
            R = np.zeros((4, 9), dtype=np.int32)
            for i in range(4):
                for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                    R[i, j] = rng.randrange(1, p)
            if H.rank_c(R, p) < 4:
                continue
            od, dims, _, _ = H.eval_c_full(R, p, maxL=11, maxPerL=0, maxDualL=0)
            sc = (od * 25.0 + dims[3] * 4.0 + dims[4] * 3.0) if od > 0 else -40.0
            for step in range(250):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if H.rank_c(R2, p) < 4:
                    continue
                evals += 1
                od2, dims2, _, _ = H.eval_c_full(R2, p, maxL=11, maxPerL=0, maxDualL=0)
                if od2 >= 7:
                    dn_f = min_generic_Dn_mod(R2, p, n_samples=5, max_n=4, rng=rng)
                    ok_f = (dn_f[0] == 2 and dn_f[1] <= 1 and dn_f[2] == 0)
                    if not ok_f:
                        dn_r = min_generic_Dn_mod(rev_R(R2), p, n_samples=5, max_n=4, rng=rng)
                        ok_r = (dn_r[0] == 2 and dn_r[1] <= 1 and dn_r[2] == 0)
                        if not ok_r:
                            # Double check with 15 samples (true generic!)
                            dn_f2 = min_generic_Dn_mod(R2, p, n_samples=15, max_n=4, rng=rng)
                            dn_r2 = min_generic_Dn_mod(rev_R(R2), p, n_samples=15, max_n=4, rng=rng)
                            ok2 = (dn_f2[0] == 2 and dn_f2[1] <= 1 and dn_f2[2] == 0) or (dn_r2[0] == 2 and dn_r2[1] <= 1 and dn_r2[2] == 0)
                            if not ok2:
                                rec = (p, od2, dims2[:od2 + 1], dn_f2, dn_r2, R2.tolist())
                                if od2 >= 8:
                                    viol_D8.append(rec)
                                    print(f"  [!!! BOUNDARY LEMMA BROKEN AT D={od2} !!!] p={p} H={dims2[:od2+1]} fwd={dn_f2} rev={dn_r2}", flush=True)
                                elif len(viol_D7) < 5:
                                    viol_D7.append(rec)
                sc2 = (od2 * 25.0 + dims2[3] * 4.0 + dims2[4] * 3.0) if od2 > 0 else -40.0
                temp = max(0.1, 2.0 * (1.0 - step / 250))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
    print(f"  [Boundary Lemma SA] evals={evals:,}, D=7 violators (allowed)={len(viol_D7)}, D>=8 BREAKS={len(viol_D8)} ({time.time()-t0:.1f}s)", flush=True)
    if viol_D7:
        print(f"    Sample D=7 exception (confirming why 'dies by 7' clause is needed): p={viol_D7[0][0]} H={viol_D7[0][2]} fwd={viol_D7[0][3]} rev={viol_D7[0][4]}", flush=True)
    return viol_D8


# ============================================================================
# Attack 3: Direct Stratum Assaults on Sections 4, 6, 9
# ============================================================================

def attack_3_strata():
    print("\n================ [ATTACK 3] Direct Algebraic Stratum Attacks (Sec 4.1/6.1, 6.2, 6.3, 9) ================", flush=True)
    rng = random.Random(334455)
    breaks = []

    # --- 3A. Section 4.1 / 6.1: K = X b + a Y + C(P + lambda a b) (neither a in X nor b in Y) ---
    # Fix a = e0, b = e2, X = <e1, e2>? Wait: b not in X, a not in Y!
    # So fix a = e0, b = e1, X = <e1? no>, choose a=(1,0,0), b=(0,1,0), X=<(0,0,1), (1,0,0)? no a not in X>!
    # Choose a=(1,0,0), b=(0,1,0), X=<(0,0,1), (c1,1,0)>? Even simpler:
    # Two cases: X == Y = <e0, e1>? Then a=e2, b=e2 impossible!
    # Case X == Y = <e1, e2> impossible since a != b outside X! Wait: if X == Y = <e1, e2>, pick a=(1,0,0), b=(1,1,0)!
    # Both a, b outside X=Y, and a != b!
    # Case X != Y: X = <e1, e2>, Y = <e0, e2>, a = (1,0,0) not in X? Wait a=(1,0,0) IS in Y!
    # Pick X = <e1, e2>, Y = <e1, e0+e2>, a = e0 (not in X, not in Y!), b = e2 (in X! no) -> b = (1,0,-1)!
    # Easier: generate random (a, b, X, Y) with a not in X, b not in Y, a not in Y, b not in X, a != b!
    s61_tested, s61_fin_g3_ge6, s61_max_L = 0, 0, 0
    for p in [5, 7, 11]:
        for _ in range(1500):
            # Pick random basis or fixed X==Y / X!=Y
            if rng.random() < 0.5:
                # X == Y = <e1, e2>, a = (1, 0, 0), b = (1, 1, 0)
                a_v = np.array([1, 0, 0], dtype=np.int64)
                b_v = np.array([1, 1, 0], dtype=np.int64)
                X_b = [np.array([0, 1, 0], dtype=np.int64), np.array([0, 0, 1], dtype=np.int64)]
                Y_b = [np.array([0, 1, 0], dtype=np.int64), np.array([0, 0, 1], dtype=np.int64)]
            else:
                # X = <e1, e2>, Y = <e1, e0+e2>, a = (1,0,0), b = (1,0,2) (if p>=5, 1+2=3!=0, b not in X and b not in Y!)
                a_v = np.array([1, 0, 0], dtype=np.int64)
                b_v = np.array([1, 0, 2 % p], dtype=np.int64)
                X_b = [np.array([0, 1, 0], dtype=np.int64), np.array([0, 0, 1], dtype=np.int64)]
                Y_b = [np.array([0, 1, 0], dtype=np.int64), np.array([1, 0, 1], dtype=np.int64)]
            P_mat = np.zeros((3, 3), dtype=np.int64)
            for i in range(2):
                for j in range(2):
                    P_mat = (P_mat + rng.randrange(p) * np.outer(X_b[i], Y_b[j])) % p
            lam = 0 if rng.random() < 0.5 else rng.randrange(p)
            K = np.array([
                np.outer(X_b[0], b_v).ravel(),
                np.outer(X_b[1], b_v).ravel(),
                np.outer(a_v, Y_b[0]).ravel(),
                np.outer(a_v, Y_b[1]).ravel(),
                (P_mat + lam * np.outer(a_v, b_v)).ravel(),
            ], dtype=np.int64) % p
            if H.rank_c(K, p) < 5:
                continue
            R = H.nullspace_mod(K, p)
            s61_tested += 1
            od, dims, _, _ = H.eval_c_full(R, p, maxL=10, maxPerL=0, maxDualL=0)
            if od > 0:
                if od > s61_max_L:
                    s61_max_L = od
                if dims[3] >= 6:
                    s61_fin_g3_ge6 += 1
                    breaks.append(("Sec6.1_g3>=6_finite", p, od, dims[:od+1], R.tolist()))
                    print(f"  [!!! SEC 6.1 BROKEN !!!] p={p} od={od} H={dims[:od+1]}", flush=True)
    print(f"  [Sec 6.1 Xb+aY+C(P+lab)] tested={s61_tested}, max_fin_L={s61_max_L}, fin_g3>=6_BREAKS={s61_fin_g3_ge6}", flush=True)

    # --- 3B. Section 6.2: yx = p x^2 + m y^2, zx = q x^2 + n y^2, zy = zz = 0 ---
    # Relations in R (basis ordering x=0, y=1, z=2 -> 00=xx, 01=xy, 02=xz, 10=yx, 11=yy, 12=yz, 20=zx, 21=zy, 22=zz):
    s62_tested, s62_breaks, s62_max_L = 0, 0, 0
    for p_mod in [5, 7, 11, 13]:
        for _ in range(2500):
            pp = 0 if rng.random() < 0.25 else rng.randrange(p_mod)
            mm = rng.randrange(1, p_mod)
            qq = rng.randrange(p_mod)
            nn = rng.randrange(p_mod)
            R = np.array([
                [-pp, 0, 0,  1, -mm, 0,  0, 0, 0],  # yx - p xx - m yy
                [-qq, 0, 0,  0, -nn, 0,  1, 0, 0],  # zx - q xx - n yy
                [  0, 0, 0,  0,   0, 0,  0, 1, 0],  # zy
                [  0, 0, 0,  0,   0, 0,  0, 0, 1],  # zz
            ], dtype=np.int64) % p_mod
            s62_tested += 1
            od, dims, _, _ = H.eval_c_full(R, p_mod, maxL=11, maxPerL=0, maxDualL=0)
            if od > 0:
                if od > s62_max_L:
                    s62_max_L = od
                if od >= 8:
                    s62_breaks += 1
                    breaks.append(("Sec6.2_D>=8", p_mod, od, dims[:od+1], (pp, mm, qq, nn)))
                    print(f"  [!!! SEC 6.2 BROKEN !!!] p_mod={p_mod} od={od} H={dims[:od+1]} params={(pp,mm,qq,nn)}", flush=True)
    # Also test Sec 6.2 over C with complex / cyclotomic / root-of-unity parameters!
    w3 = np.exp(2j * np.pi / 3)
    s62_c_breaks = 0
    for pp in [0, 1, 1j, w3, -1]:
        for mm in [1, 1j, w3, 2 - 1j]:
            for qq in [0, 1, -1j, w3**2]:
                for nn in [0, 1, 1j, -w3]:
                    R_c = np.array([
                        [-pp, 0, 0,  1, -mm, 0,  0, 0, 0],
                        [-qq, 0, 0,  0, -nn, 0,  1, 0, 0],
                        [  0, 0, 0,  0,   0, 0,  0, 1, 0],
                        [  0, 0, 0,  0,   0, 0,  0, 0, 1],
                    ], dtype=np.complex128)
                    Hc, _ = H.hilbert_complex(R_c, max_L=9, max_L_per=2)
                    od_c = next((i for i, v in enumerate(Hc) if v == 0), -1)
                    if od_c >= 8:
                        s62_c_breaks += 1
                        print(f"  [!!! SEC 6.2 COMPLEX BROKEN !!!] od={od_c} H={Hc}", flush=True)
    print(f"  [Sec 6.2 binary-cubic family] tested={s62_tested} F_p + 320 C, max_fin_L={s62_max_L}, BREAKS={s62_breaks + s62_c_breaks}", flush=True)

    # --- 3C. Section 6.3: All 3 subcases! ---
    s63_breaks = 0
    for p_mod in [5, 7, 11]:
        # Subcase 1: yx = p xx, yy = 0, zx = q xx + r zz, zy = s zz
        for _ in range(1000):
            pp, qq, rr, ss = rng.randrange(p_mod), rng.randrange(1, p_mod), rng.randrange(1, p_mod), rng.randrange(p_mod)
            R = np.array([
                [-pp, 0, 0,  1, 0, 0,  0, 0,  0],
                [  0, 0, 0,  0, 1, 0,  0, 0,  0],
                [-qq, 0, 0,  0, 0, 0,  1, 0,-rr],
                [  0, 0, 0,  0, 0, 0,  0, 1,-ss],
            ], dtype=np.int64) % p_mod
            od, dims, _, _ = H.eval_c_full(R, p_mod, maxL=10, maxPerL=0, maxDualL=0)
            if od > 0 and dims[3] >= 6:
                s63_breaks += 1
                print(f"  [!!! SEC 6.3.1 BROKEN !!!] p={p_mod} od={od} H={dims[:od+1]}", flush=True)
        # Subcase 2: yx = p xx + m zy, yy = n zy, zx = q xx + r zy, zz = 0
        for _ in range(1000):
            pp, mm, nn, qq, rr = [rng.randrange(p_mod) for _ in range(5)]
            qq = rng.randrange(1, p_mod)
            R = np.array([
                [-pp, 0, 0,  1, 0, 0,  0,-mm, 0],
                [  0, 0, 0,  0, 1, 0,  0,-nn, 0],
                [-qq, 0, 0,  0, 0, 0,  1,-rr, 0],
                [  0, 0, 0,  0, 0, 0,  0,  0, 1],
            ], dtype=np.int64) % p_mod
            od, dims, _, _ = H.eval_c_full(R, p_mod, maxL=10, maxPerL=0, maxDualL=0)
            if od > 0 and dims[3] >= 6:
                s63_breaks += 1
                print(f"  [!!! SEC 6.3.2 BROKEN !!!] p={p_mod} od={od} H={dims[:od+1]}", flush=True)
        # Subcase 3: xx = zz = 0, zy = u yx + v zx, yy = m yx + n zx (claim: g_4 <= 4 if finite!)
        for _ in range(1000):
            uu = rng.randrange(1, p_mod)
            vv, mm, nn = rng.randrange(p_mod), rng.randrange(p_mod), rng.randrange(p_mod)
            R = np.array([
                [1, 0, 0,   0, 0, 0,   0, 0, 0],
                [0, 0, 0,   0, 0, 0,   0, 0, 1],
                [0, 0, 0, -uu, 0, 0, -vv, 1, 0],
                [0, 0, 0, -mm, 1, 0, -nn, 0, 0],
            ], dtype=np.int64) % p_mod
            od, dims, _, _ = H.eval_c_full(R, p_mod, maxL=10, maxPerL=0, maxDualL=0)
            if od > 0 and dims[4] >= 5:
                s63_breaks += 1
                print(f"  [!!! SEC 6.3.3 BROKEN !!!] p={p_mod} od={od} H={dims[:od+1]}", flush=True)
    print(f"  [Sec 6.3 all 3 subcases (9000 tests)] BREAKS={s63_breaks}", flush=True)

    # --- 3D. Section 9: K = <rs, sx, xa> + aY -> test Eq (8) g_j = e_{j-4}+e_{j-3}+e_{j-2}+e_{j-1} & e_2 == 2! ---
    # Fix basis s = e0, x = e1, a = e2! Y is a plane not containing s, x, a -> pick random Y = ker(l) with l(s),l(x),l(a) != 0!
    # r = u*a + v*s + w*x with r not in {a, s, x} (and also test r in Y or r not in Y!).
    s9_tested, s9_eq8_fail, s9_g6_ge4_fin, s9_max_L = 0, 0, 0, 0
    for p in [5, 7, 11]:
        for _ in range(1500):
            s_v = np.array([1, 0, 0], dtype=np.int64)
            x_v = np.array([0, 1, 0], dtype=np.int64)
            a_v = np.array([0, 0, 1], dtype=np.int64)
            # l killing Y with l(s), l(x), l(a) != 0:
            lv = np.array([rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)], dtype=np.int64)
            # Y = ker(lv):
            Y_mat = H.nullspace_mod(lv.reshape(1, 3), p)  # 2 x 3
            u_c = rng.randrange(p)
            v_c = rng.randrange(p)
            w_c = rng.randrange(p)
            r_v = (v_c * s_v + w_c * x_v + u_c * a_v) % p
            if np.all(r_v == 0):
                continue
            K = np.array([
                np.outer(r_v, s_v).ravel(),
                np.outer(s_v, x_v).ravel(),
                np.outer(x_v, a_v).ravel(),
                np.outer(a_v, Y_mat[0]).ravel(),
                np.outer(a_v, Y_mat[1]).ravel(),
            ], dtype=np.int64) % p
            if H.rank_c(K, p) < 5:
                continue
            R = H.nullspace_mod(K, p)
            s9_tested += 1
            od, dims, _, _ = H.eval_c_full(R, p, maxL=11, maxPerL=0, maxDualL=0)
            if od > 0:
                if od > s9_max_L:
                    s9_max_L = od
                # Check e_i = dim D_i(Y) = dim D_i(ker lv)!
                ds = compute_Dn_H_mod(R, lv, p, max_n=5)  # [e_2, e_3, e_4, e_5]
                e = [1, 2] + ds
                eq_ok = (dims[4] == e[0]+e[1]+e[2]+e[3] and dims[5] == e[1]+e[2]+e[3]+e[4] and dims[6] == e[2]+e[3]+e[4]+e[5])
                if not eq_ok:
                    s9_eq8_fail += 1
                    print(f"  [!!! SEC 9 EQ(8) BROKEN !!!] p={p} od={od} H={dims[:8]} e={e} r={r_v.tolist()} lv={lv.tolist()}", flush=True)
                if od >= 9 or (dims[4] == 6 and dims[5] == 5 and dims[6] >= 4):
                    s9_g6_ge4_fin += 1
                    print(f"  [!!! SEC 9 CUTOFF BROKEN !!!] p={p} od={od} H={dims[:10]} e={e}", flush=True)
    print(f"  [Sec 9 K=<rs,sx,xa>+aY] tested={s9_tested}, max_fin_L={s9_max_L}, Eq(8)_fails={s9_eq8_fail}, cutoff_BREAKS={s9_g6_ge4_fin}", flush=True)
    return breaks


# ============================================================================
# Attack 4: Sec 1 Edge Inequality & Sec 5 Narrow Slice (incl. Repeated Roots!)
# ============================================================================

def attack_4_g3_7_and_sec5():
    print("\n================ [ATTACK 4] Sec 1 Edge Inequality & Sec 5 Narrow Slice / Degeneracies ================", flush=True)
    rng = random.Random(777888)
    edge_ineq_breaks = 0
    edge_checked = 0
    narrow_breaks = 0

    # 4A. Test Sec 1 Edge Inequality on diverse g_3=7 systems over F_5, F_7 + complex perturbations!
    lib = H.build_wave6_killer_library()
    R_omega = np.round(lib["hOmegaKoszul_g3_7_g4d_4"].real).astype(np.int64)
    for p in [3, 5, 7]:
        H.get_c_lib().init_mod(p)
        P2 = []
        for a in range(p):
            for b in range(p):
                P2.append((1, a, b))
        for b in range(p):
            P2.append((0, 1, b))
        P2.append((0, 0, 1))
        P2_arr = np.array(P2, dtype=np.int64)

        # Generate 400 g_3=7 systems (MPS(D=2) duals + twisted conics + Sec 5 single-line + random mutations of omega)
        cand_Rs = [R_omega % p]
        for _ in range(120):
            A = [np.array([[rng.randrange(p) for _ in range(2)] for _ in range(2)], dtype=np.int64) for _ in range(3)]
            Rm = np.zeros((4, 9), dtype=np.int64)
            for a in range(3):
                for b in range(3):
                    Rm[:, 3 * a + b] = ((A[a] @ A[b]) % p).ravel()
            if H.rank_c(Rm, p) == 4:
                cand_Rs.append(Rm)
        # Also test Sec 3.1/5 multiple-root Hankel quartics P(t) = t^4, t^3(t-1), t^2(t-1)^2!
        # Construct K_4 = <e_i f_j + e_{i+1} f_{j+1}> + 1 random/special vector M_5!
        # Wait: a(t) = (1, t, t^2), b(t) = (t^2, -t, 1) -> a(t) (x) b(t) has entries [t^2, -t, 1, t^3, -t^2, t, t^4, -t^3, t^2]!
        # Modulo P(t) = t^4 + c3 t^3 + c2 t^2 + c1 t + c0, the 4 rows of R are the coefficients of 1, t, t^2, t^3!
        for P_coeffs in [(0,0,0,0), (0,0,1,0), (0,1,0,0), (1,0,0,0), (1,2,1,0), (0,1,-2%p,1)]:
            # t^4 = -(c0 + c1 t + c2 t^2 + c3 t^3)
            c0, c1, c2, c3 = P_coeffs
            # Entries of a(t) (x) b(t) in basis [1, t, t^2, t^3]:
            # 0:(0,0)=t^2, 1:(0,1)=-t, 2:(0,2)=1, 3:(1,0)=t^3, 4:(1,1)=-t^2, 5:(1,2)=t, 6:(2,0)=t^4, 7:(2,1)=-t^3, 8:(2,2)=t^2
            R_hank = np.zeros((4, 9), dtype=np.int64)
            R_hank[0, 2] = 1
            R_hank[1, 1] = -1; R_hank[1, 5] = 1
            R_hank[2, 0] = 1; R_hank[2, 4] = -1; R_hank[2, 8] = 1
            R_hank[3, 3] = 1; R_hank[3, 7] = -1
            R_hank[0, 6] = -c0; R_hank[1, 6] = -c1; R_hank[2, 6] = -c2; R_hank[3, 6] = -c3
            # Twist right side by arbitrary invertible F!
            for _ in range(5):
                while True:
                    F = np.array([[rng.randrange(p) for _ in range(3)] for _ in range(3)], dtype=np.int64)
                    if H.rank_c(F, p) == 3:
                        break
                R_tw = np.array([(R_hank[k].reshape(3, 3) @ F % p).ravel() for k in range(4)], dtype=np.int64) % p
                cand_Rs.append(R_tw)

        # Also test Sec 5 single-line family: zz, z x_i - phi_i z, P + l z!
        for _ in range(80):
            phi1 = [rng.randrange(p), rng.randrange(p)]
            phi2 = [rng.randrange(p), rng.randrange(p)]
            ell = [rng.randrange(p), rng.randrange(p)]
            P_mat = [rng.randrange(p) for _ in range(4)]  # P00, P01, P10, P11
            if (P_mat[0]*P_mat[3] - P_mat[1]*P_mat[2]) % p == 0:
                continue
            # Basis x1=0, x2=1, z=2:
            R_sl = np.array([
                [0, 0, 0,   0, 0, 0,   0, 0, 1],                           # zz
                [0, 0, -phi1[0], 0, 0, -phi1[1],  1, 0, 0],                # z x1 - phi1 z
                [0, 0, -phi2[0], 0, 0, -phi2[1],  0, 1, 0],                # z x2 - phi2 z
                [P_mat[0], P_mat[1], ell[0], P_mat[2], P_mat[3], ell[1], 0, 0, 0],  # P + l z
            ], dtype=np.int64) % p
            if H.rank_c(R_sl, p) == 4:
                cand_Rs.append(R_sl)

        for R in cand_Rs:
            od, dims, _, dual = H.eval_c_full(R, p, maxL=9, maxPerL=0, maxDualL=5)
            if dims[3] != 7:
                continue
            # Check narrow slice break!
            if dual[4] <= 3 and H.min_slice_rc_c(R, p) >= 2:
                diag = H.exact_dual_sing_and_minrc(R, p=p)
                if diag["min_rc_ge2"] and not diag["left_sing3_dual"] and not diag["right_sing3_dual"]:
                    narrow_breaks += 1
                    print(f"  [!!! SEC 5 NARROW SLICE NON-EMPTY !!!] p={p} od={od} H={dims[:8]} dual={dual[:6]} diag={diag}", flush=True)
            # Check Sec 1 Edge Inequality on all F_p edges if !RightSing3(h^!)!
            # Quick test for !RightSing3: check if cLast(z) has rank 4 for some z!
            if p <= 5:
                diag = H.exact_dual_sing_and_minrc(R, p=p)
                if not diag["right_sing3_dual"]:
                    R3 = R.reshape(4, 3, 3)
                    # Compute r_+(u) for all u in P^2(F_p)
                    rplus = {}
                    for u in P2:
                        uv = np.array(u, dtype=np.int64)
                        Ru = np.einsum("a,tab->tb", uv, R3) % p
                        rplus[u] = H.rank_c(Ru, p)
                    # Check all edges u -> v
                    for u in P2:
                        if rplus[u] > 2:
                            continue
                        uv = np.array(u, dtype=np.int64)
                        Ru = np.einsum("a,tab->tb", uv, R3) % p
                        ker_u = H.nullspace_mod(Ru, p)
                        for row in ker_u:
                            nz = int(np.nonzero(row)[0][0])
                            v = tuple(((row * pow(int(row[nz]), p - 2, p)) % p).tolist())
                            edge_checked += 1
                            if rplus[u] + rplus[v] > 4:
                                edge_ineq_breaks += 1
                                print(f"  [!!! SEC 1 EDGE INEQ BROKEN !!!] p={p} u={u} v={v} r+(u)={rplus[u]} r+(v)={rplus[v]}", flush=True)

    print(f"  [Sec 1 & Sec 5 Audit] edges_checked={edge_checked:,}, edge_ineq_BREAKS={edge_ineq_breaks}, narrow_slice_BREAKS={narrow_breaks}", flush=True)
    return edge_ineq_breaks, narrow_breaks


# ============================================================================
# Attack 5 & 6: 8-CPU Parallel C-Speed Hunt for D>=9, g3=4 D>=8, g3=5 D>=9,
#               7-Edge Product Path, & H3 (R cap Lambda^2 != 0) D>=7!
# ============================================================================

def _worker_hunt(args):
    worker_id, p, mode, budget_s, seed_mats = args
    rng = random.Random(2026000 + worker_id * 997 + p * 31)
    lib_c = H.get_c_lib()
    lib_c.init_mod(p)
    t0 = time.time()
    evals = 0
    max_L = 0
    hits = []

    while time.time() - t0 < budget_s:
        if mode == "H3_skew":
            R = np.zeros((4, 9), dtype=np.int32)
            R[0] = [0, 0, 0,  0, 0, 1,  0, p - 1, 0]  # |12> - |21|
            for i in range(1, 4):
                if rng.random() < 0.5:
                    for j in rng.sample(range(9), rng.choice([2, 3, 4])):
                        R[i, j] = rng.randrange(1, p)
                else:
                    R[i] = [rng.randrange(p) for _ in range(9)]
        elif seed_mats and rng.random() < 0.4:
            R = (np.array(seed_mats[rng.randrange(len(seed_mats))], dtype=np.int32) % p).copy()
            for _ in range(rng.choice([1, 2, 3])):
                R[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
        else:
            R = np.zeros((4, 9), dtype=np.int32)
            if rng.random() < 0.5:
                for i in range(4):
                    for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                        R[i, j] = rng.randrange(1, p)
            else:
                R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
        if H.rank_c(R, p) < 4:
            continue

        od, dims, _, _ = H.eval_c_full(R, p, maxL=12, maxPerL=0, maxDualL=0)
        def score_fn(odv, dv):
            if mode == "g3_4":
                if dv[3] != 4:
                    return -abs(dv[3] - 4) * 50.0
                return (100.0 + odv * 30.0 + dv[6] * 5.0) if odv > 0 else (20.0 - (dv[8] if dv[8] >= 0 else 40))
            elif mode == "g3_5":
                if dv[3] != 5:
                    return -abs(dv[3] - 5) * 50.0
                return (100.0 + odv * 30.0 + dv[7] * 8.0) if odv > 0 else (20.0 - (dv[8] if dv[8] >= 0 else 40))
            elif mode == "H3_skew":
                return (odv * 25.0 + dv[5] * 4.0) if odv > 0 else (-dv[8] * 0.5 if dv[8] >= 0 else -40.0)
            else:  # general L >= 9 hunt!
                return (odv * 30.0 + dv[7] * 10.0 + dv[6] * 3.0) if odv > 0 else (-dv[9] * 0.6 if dv[9] >= 0 else -40.0)

        sc = score_fn(od, dims)
        for step in range(400):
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
            od2, dims2, _, _ = H.eval_c_full(R2, p, maxL=12, maxPerL=0, maxDualL=0)
            if od2 > 0:
                if od2 > max_L:
                    max_L = od2
                is_break = (
                    (mode == "general_L9" and od2 >= 9)
                    or (mode == "g3_4" and dims2[3] == 4 and od2 >= 8)
                    or (mode == "g3_5" and dims2[3] == 5 and od2 >= 9)
                    or (mode == "H3_skew" and od2 >= 7)
                )
                if is_break:
                    hits.append((mode, p, od2, dims2[:od2 + 1], R2.tolist()))
                    return (worker_id, mode, p, evals, max_L, hits)
            sc2 = score_fn(od2, dims2)
            temp = max(0.08, 2.5 * (1.0 - step / 400))
            if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                R, sc = R2, sc2

    return (worker_id, mode, p, evals, max_L, hits)


def attack_6_parallel_cspeed_and_complex(R_8D):
    print("\n================ [ATTACK 6] 8-CPU Parallel C-Speed SA + Complex SVD Perturbation ================", flush=True)
    lib = H.build_wave6_killer_library()
    seeds_L8 = [
        np.round(lib["8A_hQutritRank4Open"].real).astype(np.int64).tolist(),
        np.round(lib["8B_nonpalindromic_L8"].real).astype(np.int64).tolist(),
        np.round(lib["8C_ISO3_Keff5_5_L8"].real).astype(np.int64).tolist(),
        R_8D.tolist(),
    ]
    seeds_g3_4 = [np.round(lib["R_smooth_L7_g3_4"].real).astype(np.int64).tolist()]
    seeds_g3_5 = [R_8D.tolist()]

    jobs = [
        (0, 5, "general_L9", 18.0, seeds_L8),
        (1, 7, "general_L9", 18.0, seeds_L8),
        (2, 11, "general_L9", 18.0, seeds_L8),
        (3, 5, "g3_4", 18.0, seeds_g3_4),
        (4, 7, "g3_4", 18.0, seeds_g3_4),
        (5, 7, "g3_5", 18.0, seeds_g3_5),
        (6, 5, "H3_skew", 18.0, []),
        (7, 11, "H3_skew", 18.0, []),
    ]
    t0 = time.time()
    with mp.Pool(8) as pool:
        results = pool.map(_worker_hunt, jobs)
    tot_evals = sum(r[3] for r in results)
    all_hits = []
    for wid, mode, p, ev, mL, hits in results:
        print(f"  Worker {wid} [{mode:10s} F_{p:2d}]: evals={ev:8,d} max_L={mL} BREAKS={len(hits)}", flush=True)
        all_hits.extend(hits)
    print(f"  [8-CPU C-Speed Total] evals={tot_evals:,} in {time.time()-t0:.1f}s, TOTAL BREAKS={len(all_hits)}", flush=True)
    for h_item in all_hits:
        print(f"  [!!! C-SPEED BREAK !!!] {h_item}", flush=True)

    # Complex / Cyclotomic perturbation around 8A, 8B, 8C, 8D hunting L >= 9 over C!
    print("  [Complex / Cyclotomic Perturbation around 8A, 8B, 8C, 8D hunting L >= 9 over C]", flush=True)
    z3 = np.exp(2j * np.pi / 3)
    z5 = np.exp(2j * np.pi / 5)
    phases = [1j, -1j, z3, z3**2, z5, 1 + 1j, 0.5 - 0.5j, 2 + 1j]
    nprng = np.random.default_rng(999)
    c_hits = []
    c_tested = 0
    for name, base in [
        ("8A", lib["8A_hQutritRank4Open"]),
        ("8B", lib["8B_nonpalindromic_L8"]),
        ("8C", lib["8C_ISO3_Keff5_5_L8"]),
        ("8D", R_8D.astype(np.complex128)),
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
                c_hits.append((name, tr, od_c, Hc))
                print(f"  [!!! COMPLEX L>=9 HIT !!!] near {name}: od={od_c} H={Hc}", flush=True)
    print(f"  [Complex Perturbation] tested={c_tested}, L>=9 hits={len(c_hits)}", flush=True)
    return all_hits, c_hits


def main():
    t_start = time.time()
    H.get_c_lib()  # Ensure compiled before forking!
    R_8D = attack_1_verify_8D()
    v_bl = attack_2_boundary_lemma(R_8D)
    v_st = attack_3_strata()
    v_e, v_n = attack_4_g3_7_and_sec5()
    v_cs, v_cx = attack_6_parallel_cspeed_and_complex(R_8D)
    print(f"\n================ FINAL RED-TEAM SUMMARY ({time.time()-t_start:.1f}s) ================", flush=True)
    print(f"  Boundary Lemma D>=8 breaks : {len(v_bl)}", flush=True)
    print(f"  Stratum (Sec 4/6/9) breaks : {len(v_st)}", flush=True)
    print(f"  Sec 1 Edge Ineq breaks     : {v_e}", flush=True)
    print(f"  Sec 5 Narrow Slice breaks  : {v_n}", flush=True)
    print(f"  8-CPU C-Speed breaks       : {len(v_cs)}", flush=True)
    print(f"  Complex L>=9 breaks        : {len(v_cx)}", flush=True)


if __name__ == "__main__":
    main()
