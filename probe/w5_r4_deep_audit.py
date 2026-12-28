#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Surgical Deep Audit of 6 Cross-Field Discoveries on d=3, r=4:
  Q1. R-Rank-1 Matrix Law & Cubic Surface det(R)=0: fix det factorization on all 61 specimens,
      check dense random L=4,5,6, and hunt specifically for rank-1-free R surviving past L=4!
  Q2. Skew-Symmetric Relation Law (dim(R cap Lambda^2) >= 1): hunt max finite L_open when |12>-|21> in R!
  Q3. g3 >= 7 Universality & g3 = 3 Upper Bound: can g3 >= 7 EVER die (even at L=4)? Can g3 = 3 hit g4 >= 3 or L >= 7?
  Q4. Cycle-Free Infinite r=4 (Genuinely Entangled MPS without Segre cycles?): hunt & test!
  Q5. Exact Q-lifting & full anatomy of NEW L=8 families (8A2 and non-palindromic 8B [1,3,5,6,4,3,2,1,0]) + C perturbation!
  Q6. Targeted Periodic L_per >= 8 hunt for d=3, r=4 over p=29,43,71,211.
"""
import ctypes
import json
import os
import random
import time
import numpy as np
import sympy as sp

WORKDIR = "/tmp/r4_specimen_miner"

# Load already-compiled C engine from w5_r4_miner.py!
so_path = os.path.join(WORKDIR, "libw5_r4_miner.so")
lib = ctypes.CDLL(so_path)
lib.init_mod.argtypes = [ctypes.c_int]
lib.seed_rng.argtypes = [ctypes.c_uint64]
lib.eval_R_full.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_int),
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
]
lib.eval_R_full.restype = ctypes.c_int
lib.rank_mat.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
lib.rank_mat.restype = ctypes.c_int

def eval_c(R, p, maxL=12, maxPerL=0):
    lib.init_mod(p)
    R_m = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    dims = np.zeros(maxL + 1, dtype=np.int32)
    per = np.zeros(maxPerL + 1, dtype=np.int32) if maxPerL > 0 else None
    od = lib.eval_R_full(
        R_m.shape[0], R_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, maxPerL, 64,
        dims.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        per.ctypes.data_as(ctypes.POINTER(ctypes.c_int)) if per is not None else None
    )
    return int(od), dims.tolist(), (per.tolist() if per is not None else None)

def det_sing_fp(R, p):
    """Exact singular locus of determinantal cubic S_R = {det(sum t_k R_k) = 0} in P^3 over F_p-bar.
    Returns 'ZERO' if det==0, 'SMOOTH' if Sing==empty, 'ISO(deg)' if isolated singularities, 'CURVE/RED' if dim Sing >= 1."""
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    ts = [t0, t1, t2, t3]
    Mt = sp.Matrix(3, 3, lambda a, b: sum(int(R[k][a * 3 + b]) * ts[k] for k in range(4)))
    det_expr = sp.expand(Mt.det())
    det_poly = sp.Poly(det_expr, t0, t1, t2, t3, modulus=p)
    if det_poly.is_zero:
        return "ZERO"
    eqs = [det_expr] + [sp.expand(sp.diff(det_expr, v)) for v in ts]
    dom = sp.GF(p)
    max_dim, total_deg = -1, 0
    from itertools import product as iprod
    for i in range(4):
        subs = {ts[i]: sp.Integer(1)}
        for j in range(i): subs[ts[j]] = sp.Integer(0)
        rem = ts[i + 1:]
        cp = [sp.expand(f.subs(subs)) for f in eqs]
        if not rem:
            if all(int(c % p) == 0 for c in cp):
                max_dim = max(max_dim, 0); total_deg += 1
            continue
        G = sp.groebner(cp, *rem, domain=dom, order='grevlex')
        if list(G) == [1]: continue
        if G.is_zero_dimensional:
            max_dim = max(max_dim, 0)
            lms = [sp.Poly(g, *rem, domain=dom).LM() for g in G]
            bounds = []
            for vi in range(len(rem)):
                exps = [lm[vi] for lm in lms if all(lm[k] == 0 for k in range(len(rem)) if k != vi)]
                bounds.append(min(exps) if exps else 1)
            for mon in iprod(*(range(b) for b in bounds)):
                if not any(all(mon[k] >= lm[k] for k in range(len(rem))) for lm in lms):
                    total_deg += 1
        else:
            max_dim = max(max_dim, 1)
    if max_dim == -1:
        return "SMOOTH"
    if max_dim == 0:
        return f"ISO({total_deg})"
    return "CURVE/RED"

def det_factor_fp(R, p):
    return det_sing_fp(R, p)

def count_R_rk1_fp(R, p):
    """Exact projective dim & degree of rank-1 matrices in P(R) over F_p-bar."""
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    ts = [t0, t1, t2, t3]
    Mt = sp.Matrix(3, 3, lambda a, b: sum(int(R[k][a * 3 + b]) * ts[k] for k in range(4)))
    minors = []
    for r1 in range(3):
        for r2 in range(r1 + 1, 3):
            for c1 in range(3):
                for c2 in range(c1 + 1, 3):
                    minors.append(sp.expand(Mt[r1, c1] * Mt[r2, c2] - Mt[r1, c2] * Mt[r2, c1]))
    dom = sp.GF(p)
    max_dim, total_deg = -1, 0
    from itertools import product as iprod
    for i in range(4):
        subs = {ts[i]: sp.Integer(1)}
        for j in range(i): subs[ts[j]] = sp.Integer(0)
        rem = ts[i + 1:]
        cp = [sp.expand(f.subs(subs)) for f in minors]
        if not rem:
            if all(int(c % p) == 0 for c in cp):
                max_dim = max(max_dim, 0); total_deg += 1
            continue
        G = sp.groebner(cp, *rem, domain=dom, order='grevlex')
        if list(G) == [1]: continue
        if G.is_zero_dimensional:
            max_dim = max(max_dim, 0)
            lms = [sp.Poly(g, *rem, domain=dom).LM() for g in G]
            bounds = []
            for vi in range(len(rem)):
                exps = [lm[vi] for lm in lms if all(lm[k] == 0 for k in range(len(rem)) if k != vi)]
                bounds.append(min(exps) if exps else 1)
            for mon in iprod(*(range(b) for b in bounds)):
                if not any(all(mon[k] >= lm[k] for k in range(len(rem))) for lm in lms):
                    total_deg += 1
        else:
            max_dim = max(max_dim, 1)
    return max_dim, (total_deg if max_dim == 0 else -1)

def main():
    t0 = time.time()
    rng = random.Random(2026)

    # -----------------------------------------------------------------------
    # Q1A: Fix det_type on all 61 specimens in r4_invariants.json!
    # -----------------------------------------------------------------------
    print("=== Q1A: DETERMINANTAL CUBIC det(R)=0 FACTORIZATION ON 61 SPECIMENS ===", flush=True)
    with open(os.path.join(WORKDIR, "r4_invariants.json")) as f:
        inv_recs = json.load(f)
    for grp_name, pred in [
        ("FINITE L>=8", lambda r: r["open_death"] >= 8),
        ("FINITE L==7", lambda r: r["open_death"] == 7),
        ("FINITE L==6", lambda r: r["open_death"] == 6),
        ("FINITE L<=5", lambda r: 0 < r["open_death"] <= 5),
        ("INFINITE", lambda r: r["open_death"] < 0),
    ]:
        dist = {}
        for r in inv_recs:
            if pred(r):
                dt = det_factor_fp(r["R"], r["p"])
                r["det_type"] = dt
                dist[dt] = dist.get(dt, 0) + 1
        print(f"  {grp_name:14s}: {sorted(dist.items(), key=lambda x: -x[1])}", flush=True)

    # -----------------------------------------------------------------------
    # Q1B: DENSE RANDOM L=4 vs L=5 vs L=6 — IS R_rk1 >= 2 REAL OR SPARSITY BIAS?!
    # -----------------------------------------------------------------------
    print("\n=== Q1B: DENSE UNBIASED RANDOM TEST OF R_rk1 LAW (F_3 & F_5) ===", flush=True)
    for p in [3, 5]:
        lib.init_mod(p)
        by_L = {4: [], 5: [], 6: [], 7: []}
        for _ in range(12000):
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4:
                continue
            od, dims, _ = eval_c(R, p, maxL=10)
            if od in by_L and len(by_L[od]) < (15 if od == 4 else 25):
                by_L[od].append((R.tolist(), dims[:od + 1]))
        for L in [4, 5, 6, 7]:
            if not by_L[L]: continue
            rk1_dist = {}
            det_dist = {}
            for Rl, dms in by_L[L]:
                d_r1 = count_R_rk1_fp(Rl, p)
                dt = det_factor_fp(Rl, p)
                rk1_dist[d_r1] = rk1_dist.get(d_r1, 0) + 1
                det_dist[dt] = det_dist.get(dt, 0) + 1
            print(f"  Dense F_{p} L={L} (n={len(by_L[L]):2d}): R_rk1(dim,deg)={sorted(rk1_dist.items())} | det={sorted(det_dist.items())}", flush=True)

    # Targeted hunt: Can a RANK-1-FREE R (R_rk1_dim == -1) EVER survive past L=4 (i.e. L=5,6,7,8 or inf)?
    print("\n=== Q1C: TARGETED HUNT FOR RANK-1-FREE R (R_rk1 == EMPTY) WITH L >= 5 OR INF ===", flush=True)
    for p in [3, 5, 7]:
        lib.init_mod(p)
        # Fast exact check over F_p for rank-1 matrix in P(R): just scan P^3(F_p) (only 40 pts for p=3, 156 for p=5)!
        pts3 = []
        for i in range(4):
            for rest in np.ndindex(*(p,) * (3 - i)):
                v = [0] * i + [1] + list(rest)
                pts3.append(v)
        pts3_arr = np.array(pts3, dtype=np.int64) # (N, 4)

        def has_fp_rk1_in_R(R_arr):
            # M_all: (N, 3, 3) = (pts3_arr @ R_arr) % p
            M = (pts3_arr @ R_arr.astype(np.int64)) % p
            M = M.reshape(-1, 3, 3)
            # rank <= 1 iff all 2x2 minors vanish mod p
            m0 = (M[:,0,0]*M[:,1,1] - M[:,0,1]*M[:,1,0]) % p
            m1 = (M[:,0,0]*M[:,1,2] - M[:,0,2]*M[:,1,0]) % p
            m2 = (M[:,0,1]*M[:,1,2] - M[:,0,2]*M[:,1,1]) % p
            m3 = (M[:,0,0]*M[:,2,1] - M[:,0,1]*M[:,2,0]) % p
            m4 = (M[:,0,0]*M[:,2,2] - M[:,0,2]*M[:,2,0]) % p
            m5 = (M[:,1,0]*M[:,2,1] - M[:,1,1]*M[:,2,0]) % p
            m6 = (M[:,1,0]*M[:,2,2] - M[:,1,2]*M[:,2,0]) % p
            m7 = (M[:,1,1]*M[:,2,2] - M[:,1,2]*M[:,2,1]) % p
            m8 = (M[:,0,1]*M[:,2,2] - M[:,0,2]*M[:,2,1]) % p
            is_r1 = (m0==0)&(m1==0)&(m2==0)&(m3==0)&(m4==0)&(m5==0)&(m6==0)&(m7==0)&(m8==0)
            return int(np.sum(is_r1))

        # Sample + SA keeping has_fp_rk1_in_R == 0 (then verify F_p-bar with GB!)
        best_od, best_R, best_H = 0, None, None
        n_r1free, n_inf_r1free, n_ge5_fp = 0, 0, 0
        ge5_cands = []
        for _ in range(3000 if p <= 5 else 1000):
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4:
                continue
            if has_fp_rk1_in_R(R) == 0:
                n_r1free += 1
                od, dims, _ = eval_c(R, p, maxL=12)
                if od < 0:
                    n_inf_r1free += 1
                    if len(ge5_cands) < 3: ge5_cands.append(("INF", R.tolist(), dims[:10]))
                elif od >= 5:
                    n_ge5_fp += 1
                    ge5_cands.append((f"L={od}", R.tolist(), dims[:od + 1]))
                if od > best_od:
                    best_od, best_R, best_H = od, R.tolist(), dims[:od + 1]
        # Verify candidates over F_p-bar!
        verified = []
        for tag, Rl, dms in ge5_cands[:6]:
            r1_bar = count_R_rk1_fp(Rl, p)
            dt = det_factor_fp(Rl, p)
            verified.append((tag, r1_bar, dt, dms))
        print(f"  F_{p}: fp-r1-free={n_r1free}, max_finite_L={best_od}, n_ge5={n_ge5_fp}, n_inf={n_inf_r1free} | F_p-bar verify={verified[:4]}", flush=True)

    # -----------------------------------------------------------------------
    # Q2: SKEW-SYMMETRIC RELATION LAW: Fix r0 = |12> - |21> in R (dim(R cap Lambda^2) >= 1)!
    # -----------------------------------------------------------------------
    print("\n=== Q2: SKEW-SYMMETRIC RELATION LAW (r0 = |12>-|21> FIXED IN R) ===", flush=True)
    for p in [3, 5, 7, 11]:
        lib.init_mod(p)
        r0 = np.array([0, 0, 0, 0, 0, 1, 0, p - 1, 0], dtype=np.int32)
        best_od, best_H, best_R = 0, None, None
        hist = {}
        for rs in range(600):
            R = np.zeros((4, 9), dtype=np.int32)
            R[0] = r0
            while True:
                for i in range(1, 4):
                    if rs % 2 == 0:
                        R[i] = [rng.randrange(p) for _ in range(9)]
                    else:
                        R[i] = 0
                        for _ in range(rng.randint(1, 4)):
                            R[i, rng.randrange(9)] = rng.randrange(1, p)
                if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4:
                    break
            od, dims, _ = eval_c(R, p, maxL=12)
            cur_sc = od * 100 + (dims[od - 1] if od > 0 else -50)
            for _ in range(120):
                R2 = R.copy()
                i = rng.randint(1, 3)
                j = rng.randrange(9)
                R2[i, j] = 0 if rng.randrange(3) == 0 else rng.randrange(1, p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4:
                    continue
                nd, ndims, _ = eval_c(R2, p, maxL=12)
                if nd > 0: hist[nd] = hist.get(nd, 0) + 1
                if nd > best_od:
                    best_od, best_H, best_R = nd, ndims[:nd + 1], R2.tolist()
                nsc = nd * 100 + (ndims[nd - 1] if nd > 0 else (50 if ndims[10] <= 3 else -200))
                if nsc >= cur_sc or rng.random() < 0.08:
                    R, cur_sc = R2, nsc
        print(f"  F_{p:2d} (r0=12-21 fixed): max_finite_L={best_od} best_H={best_H} hist={sorted(hist.items())}", flush=True)

    # -----------------------------------------------------------------------
    # Q3: g3 >= 7 UNIVERSALITY & g3 = 3 UPPER BOUND!
    # -----------------------------------------------------------------------
    print("\n=== Q3: g3 >= 7 FINITE-DEATH HUNT & g3 = 3 MAX g4/L HUNT ===", flush=True)
    for p in [2, 3, 5, 7]:
        lib.init_mod(p)
        g3_ge7_seen, g3_ge7_fin = 0, []
        g3_eq3_max_g4, g3_eq3_max_L, g3_eq3_bestH = 0, 0, None
        # Seeded SA specifically pushing g3 UP while penalizing survival!
        for rs in range(600):
            R = np.zeros((4, 9), dtype=np.int32)
            while True:
                for i in range(4):
                    R[i] = 0
                    for _ in range(rng.randint(1, 3)):
                        R[i, rng.randrange(9)] = rng.randrange(1, p)
                if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4:
                    break
            cur_sc = -9999
            for _ in range(100):
                R2 = R.copy()
                i, j = rng.randrange(4), rng.randrange(9)
                R2[i, j] = 0 if rng.randrange(3) == 0 else rng.randrange(1, p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4:
                    continue
                od, dims, _ = eval_c(R2, p, maxL=12)
                g3 = dims[3]
                if g3 >= 7:
                    g3_ge7_seen += 1
                    if od > 0:
                        g3_ge7_fin.append((od, dims[:od + 1], R2.tolist()))
                if g3 == 3:
                    if dims[4] > g3_eq3_max_g4:
                        g3_eq3_max_g4 = dims[4]
                    if od > g3_eq3_max_L:
                        g3_eq3_max_L = od; g3_eq3_bestH = dims[:od + 1]
                # Score: first half push g3 >= 7 + finite, second half push g3 == 3 + large g4/L
                if rs < 300:
                    sc = (1000 if g3 >= 7 else g3 * 120) + (5000 + od * 100 if (g3 >= 7 and od > 0) else 0) - (dims[6] if dims[6] > 0 else 0)
                else:
                    sc = (1000 if g3 == 3 else -abs(g3 - 3) * 300) + dims[4] * 200 + (od * 100 if od > 0 else 0)
                if sc >= cur_sc or rng.random() < 0.08:
                    R, cur_sc = R2, sc
        print(f"  F_{p}: g3>=7 seen={g3_ge7_seen}, FINITE={len(g3_ge7_fin)} {g3_ge7_fin[:2]} | g3==3 max_g4={g3_eq3_max_g4}, max_L={g3_eq3_max_L} {g3_eq3_bestH}", flush=True)

    # -----------------------------------------------------------------------
    # Q5: EXACT ANATOMY & Q-LIFTING OF ALL L=8 FAMILIES (8A1, 8A2, 8B)!
    # -----------------------------------------------------------------------
    print("\n=== Q5: EXACT ANATOMY & Q-LIFTING OF ALL L=8 SPECIMENS ===", flush=True)
    l8_specs = [r for r in inv_recs if r["open_death"] >= 8]
    for idx, r in enumerate(l8_specs):
        p = r["p"]
        R_fp = np.array(r["R"], dtype=np.int64)
        # Centered integer lift into [-(p-1)/2, (p-1)/2]
        R_lift = np.where(R_fp > p // 2, R_fp - p, R_fp)
        # Test over large prime p_big = 1000003 using numpy/sympy? Wait: lib supports p < 4096 -> test mod 1009 and mod 2003!
        od1, dims1, per1 = eval_c(R_lift, 1009, maxL=11, maxPerL=8)
        od2, dims2, per2 = eval_c(R_lift, 2003, maxL=11, maxPerL=8)
        print(f"  L8[{idx}] p={p:2d} H_fp={r['open_dims'][:9]} H!={r['H_dual'][:7]} det={r['det_type']} Rrk1=({r['R_rk1_dim']},{r['R_rk1_deg']}) G2p={r['max_path_fp']}", flush=True)
        print(f"     R_lift = {R_lift.tolist()}", flush=True)
        print(f"     Verify mod 1009: od={od1} H={dims1[:10]} per={per1[2:8]} | mod 2003: od={od2} H={dims2[:10]}", flush=True)

    # -----------------------------------------------------------------------
    # Q4: CHECK IF ANY OF THE 600 SPECIMENS IS CYCLE-FREE INFINITE (EVEN OVER F_p-bar!)
    #     AND TEST NON-REF-SYM BOND-DIM-2 TI-MPS AT d=3, r=4!
    # -----------------------------------------------------------------------
    print("\n=== Q4: TESTING ENTANGLED TI-MPS AT d=3, r=4 FOR CYCLE-FREE Gamma_2 ===", flush=True)
    # Construct a generic bond-dim-2 TI-MPS (3 matrices A0, A1, A2 in M_2(F_p)):
    # Wait: a 2x2 matrix algebra has dim 4, so span{Tr(M A_a A_b)} in 9-dim space has dim <= 4!
    # Wait: dim K_MPS(D=2) <= 4 (rank >= 5)! Adding 1 extra vector w to K_MPS(D=2) gives dim K = 5 (r = 4)
    # that is GUARANTEED infinite-FF (via the D=2 TI-MPS)!
    # Let's test 100 random D=2 TI-MPS + 1 extra vector w over F_5 and F_7!
    # Inline fast check for fixed pts, per2, and F_p cycles:
    def analyze_mps_plus_1(p, n_trials=40):
        # Pick 3 random 2x2 matrices A0,A1,A2 with span(A_a A_b) = M_2 (so dim K_MPS = 4),
        # then add 1 random vector w -> dim K = 5 (r = 4)!
        n_no_fp, n_no_p2, n_no_fp_cyc = 0, 0, 0
        examples = []
        # Precompute P^2(F_p)
        pts = [(0,0,1)] + [(0,1,c) for c in range(p)] + [(1,b,c) for b in range(p) for c in range(p)]
        pt_idx = {pt: idx for idx, pt in enumerate(pts)}
        for _ in range(n_trials):
            A = np.array([[[rng.randrange(p) for _ in range(2)] for _ in range(2)] for _ in range(3)], dtype=np.int64)
            # K_mps basis: for each (r,c) in 2x2, v_{rc}(a,b) = (A_a A_b)_{rc}
            M_mps = np.zeros((4, 9), dtype=np.int64)
            for a in range(3):
                for b in range(3):
                    P2 = (A[a] @ A[b]) % p
                    for r in range(2):
                        for c in range(2):
                            M_mps[r*2 + c, a*3 + b] = P2[r, c]
            # Check rank == 4
            if lib.rank_mat(4, 9, M_mps.astype(np.int32).ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4:
                continue
            w = np.array([rng.randrange(p) for _ in range(9)], dtype=np.int64)
            K = np.vstack([M_mps, w[None, :]])
            if lib.rank_mat(5, 9, K.astype(np.int32).ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 5:
                continue
            # Compute R = nullspace(K)
            # Quick numpy mod-p nullspace
            Ak = K.copy(); pivs = []; r_i = 0
            for c in range(9):
                nz = np.nonzero(Ak[r_i:, c])[0]
                if nz.size == 0: continue
                piv = r_i + int(nz[0])
                if piv != r_i: Ak[[r_i, piv]] = Ak[[piv, r_i]]
                inv = pow(int(Ak[r_i, c]), p - 2, p)
                Ak[r_i] = (Ak[r_i] * inv) % p
                col = Ak[:, c].copy(); col[r_i] = 0
                nz_r = np.nonzero(col)[0]
                if nz_r.size: Ak[nz_r] = (Ak[nz_r] - np.outer(col[nz_r], Ak[r_i])) % p
                pivs.append(c); r_i += 1
            free = [c for c in range(9) if c not in set(pivs)]
            R = np.zeros((4, 9), dtype=np.int64)
            R[np.arange(4), free] = 1
            R[:, pivs] = (-Ak[:5, free].T) % p
            # Check Gamma_2 over F_p!
            R3 = R.reshape(4, 3, 3)
            adj = [[] for _ in range(len(pts))]
            has_fp_loc, has_p2_loc = 0, 0
            for idx_u, u in enumerate(pts):
                M_u = np.einsum('kab,a->kb', R3, np.array(u)) % p
                # nullspace of 4x3 M_u
                Au = M_u.copy(); pv = []; ri = 0
                for c in range(3):
                    nz = np.nonzero(Au[ri:, c])[0]
                    if nz.size == 0: continue
                    piv = ri + int(nz[0])
                    if piv != ri: Au[[ri, piv]] = Au[[piv, ri]]
                    inv = pow(int(Au[ri, c]), p - 2, p)
                    Au[ri] = (Au[ri] * inv) % p
                    col = Au[:, c].copy(); col[ri] = 0
                    nz_r = np.nonzero(col)[0]
                    if nz_r.size: Au[nz_r] = (Au[nz_r] - np.outer(col[nz_r], Au[ri])) % p
                    pv.append(c); ri += 1
                fr = [c for c in range(3) if c not in set(pv)]
                if len(fr) == 1:
                    v = np.zeros(3, dtype=np.int64); v[fr[0]] = 1
                    if pv: v[pv] = (-Au[:len(pv), fr[0]]) % p
                    for x in v:
                        if x != 0:
                            inv = pow(int(x), p - 2, p)
                            vn = tuple(int((y * inv) % p) for y in v)
                            j = pt_idx[vn]
                            adj[idx_u].append(j)
                            if j == idx_u: has_fp_loc = 1
                            break
                elif len(fr) >= 2:
                    # 2D fiber -> mark self-cycle conservatively as possible
                    has_fp_loc = 1
            # Check any cycle in adj
            color = [0] * len(pts); cyc = 0
            for i in range(len(pts)):
                for j in adj[i]:
                    if i in adj[j]: has_p2_loc = 1
            def dfs(u):
                nonlocal cyc
                color[u] = 1
                for v in adj[u]:
                    if color[v] == 1: cyc = 1
                    elif color[v] == 0: dfs(v)
                color[u] = 2
            for i in range(len(pts)):
                if adj[i] and color[i] == 0: dfs(i)
            if not has_fp_loc: n_no_fp += 1
            if not has_fp_loc and not has_p2_loc: n_no_p2 += 1
            if not has_fp_loc and not cyc:
                n_no_fp_cyc += 1
                if len(examples) < 2:
                    od, dims, per = eval_c(R, p, maxL=10, maxPerL=8)
                    examples.append((dims[:10], per[2:8], count_R_rk1_fp(R.tolist(), p), det_factor_fp(R.tolist(), p)))
        print(f"  MPS(D=2)+w over F_{p} ({n_trials} trials): no_fp={n_no_fp}, no_fp_or_p2={n_no_p2}, CYCLE_FREE_Fp={n_no_fp_cyc} | ex={examples}", flush=True)

    for p in [5, 7]:
        lib.init_mod(p)
        analyze_mps_plus_1(p, 50)

    print(f"\n[done] Deep audit finished in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
