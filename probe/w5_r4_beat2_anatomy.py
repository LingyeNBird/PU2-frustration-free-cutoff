#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Beat-2 Proof-Blueprint Anatomy Probe (runs ~35-45s on VM B):
  1. Full S_{p,q} matrix (p+q <= 4) across ALL 405 finite L>=6 + E4 dissection + INF specimens!
     Tests: Does min(S_{2,0}, S_{1,1}, S_{0,2}) <= 4 or S_{p,q} drop ALWAYS hold by L=7,8?
  2. g_3 >= 7 (equivalently g_3(A^!) >= 4) Witness Anatomy: across 80 diverse g_3 >= 7 specimens,
     WHICH exact mechanism makes them infinite (fp, per2, det==0, qubit sub-kernel, S_{p,q}<=4, or MPS)?
  3. g_3 == 3 Anatomy: inspect g_3=3, g_4=3 (all infinite!) AND g_3=3, g_4=2 (L=6 vs INF) —
     check exact S_{p,q}, fp, per2, left/right slice ranks of G_3 & G_4!
  4. H3 (r_0 = |12>-|21> in R) Anatomy: max g_3, S_{p,q} profile, and Hilbert shapes of L=6 witnesses!
  5. H4 (SMOOTH determinantal cubic S_R) Deep SA: can SMOOTH ever hit g_3 >= 4 or L >= 6?
"""
import ctypes, json, os, random, time
import numpy as np
import sympy as sp

WORKDIR = "/tmp/r4_specimen_miner"
so_path = os.path.join(WORKDIR, "libw5_r4_miner.so")
lib = ctypes.CDLL(so_path)
lib.init_mod.argtypes = [ctypes.c_int]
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

def nullspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0: return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c); r += 1
        if r == m: break
    free = [c for c in range(n) if c not in set(pivs)]
    if not free: return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rowspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    if A.size == 0: return np.zeros((0, A.shape[1]), dtype=np.int64)
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m: break
    return A[:r]

def full_Spq(R, p, max_m=5):
    """Returns dict {(p_left, q_right): dim S_{p_left, q_right}} for p_left + q_right + 2 <= max_m."""
    R = (np.asarray(R, dtype=np.int64) % p)
    K = nullspace_mod(R, p)
    G = {2: K}
    R3 = R.reshape(4, 3, 3)
    for m in range(3, max_m + 1):
        Gp = G[m - 1]
        if Gp.shape[0] == 0:
            G[m] = np.zeros((0, 3**m), dtype=np.int64); continue
        g = Gp.shape[0]
        Gp3 = Gp.reshape(g, 3**(m - 2), 3)
        M = np.einsum('tab,kga->gtkb', R3, Gp3).reshape(3**(m - 2) * 4, g * 3) % p
        ns = nullspace_mod(M, p)
        G[m] = np.zeros((0, 3**m), dtype=np.int64) if ns.shape[0] == 0 else np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), Gp).reshape(ns.shape[0], 3**m) % p
    out = {}
    for m in range(3, max_m + 1):
        for pos in range(m - 1):
            Gm = G[m]
            if Gm.shape[0] == 0:
                out[(pos, m - 2 - pos)] = 0
            else:
                T = Gm.reshape(Gm.shape[0], 3**pos, 9, 3**(m - pos - 2))
                out[(pos, m - 2 - pos)] = int(rowspace_mod(np.transpose(T, (0, 1, 3, 2)).reshape(-1, 9), p).shape[0])
    return out

def proj_var_fp(polys, vars_list, p):
    dom = sp.GF(p)
    n = len(vars_list)
    for i in range(n):
        subs = {vars_list[i]: sp.Integer(1)}
        for j in range(i): subs[vars_list[j]] = sp.Integer(0)
        rem = vars_list[i + 1:]
        cp = [sp.expand(f.subs(subs)) for f in polys]
        if not rem:
            if all(int(c % p) == 0 for c in cp): return 0
            continue
        G = sp.groebner(cp, *rem, domain=dom, order='grevlex')
        if list(G) != [1]:
            return 0 if G.is_zero_dimensional else 1
    return -1

def quick_witness_diag(R, p):
    """Fast exact F_p-bar check: fixed pt, per2 Segre, det==0, det==SMOOTH, R_rk1, qubit subkernel."""
    R = (np.asarray(R, dtype=np.int64) % p)
    u0, u1, u2 = sp.symbols('u0 u1 u2')
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    us, ts = [u0, u1, u2], [t0, t1, t2, t3]
    # Fixed point u (x) u in K
    quads = [sp.expand(sum(int(R[k, a*3+b]) * us[a] * us[b] for a in range(3) for b in range(3))) for k in range(4)]
    has_fp = proj_var_fp(quads, us, p) >= 0
    # Per2 Segre u (x) v in K cap S(K)
    R_T = R.reshape(4, 3, 3).transpose(0, 2, 1).reshape(4, 9)
    Rp2 = rowspace_mod(np.vstack([R, R_T]), p)
    if Rp2.shape[0] <= 2:
        has_p2 = True
    else:
        from itertools import combinations
        Mp2 = sp.Matrix(Rp2.shape[0], 3, lambda k, b: sum(int(Rp2[k, a*3+b]) * us[a] for a in range(3)))
        m3 = [sp.expand(Mp2[list(rows), :].det()) for rows in combinations(range(Rp2.shape[0]), 3)]
        has_p2 = proj_var_fp(m3, us, p) >= 0
    # det(R)
    Mt = sp.Matrix(3, 3, lambda a, b: sum(int(R[k, a*3+b]) * ts[k] for k in range(4)))
    det_e = sp.expand(Mt.det())
    det_p = sp.Poly(det_e, t0, t1, t2, t3, modulus=p)
    if det_p.is_zero:
        det_st = "ZERO"
    else:
        sing_d = proj_var_fp([det_e] + [sp.expand(sp.diff(det_e, v)) for v in ts], ts, p)
        det_st = "SMOOTH" if sing_d == -1 else ("ISO" if sing_d == 0 else "CURVE/RED")
    # Compression: left/right common kernel or 2x3 / 3x2 / 2x2 zero block in R
    # Check if exists u != 0 with dim(u^T R) <= 1 (fibL) or dim(R v) <= 1 (fibR)
    ML = sp.Matrix(4, 3, lambda k, b: sum(int(R[k, a*3+b]) * us[a] for a in range(3)))
    MR = sp.Matrix(4, 3, lambda k, a: sum(int(R[k, a*3+b]) * us[b] for b in range(3)))
    m2L = [sp.expand(ML[r1,c1]*ML[r2,c2]-ML[r1,c2]*ML[r2,c1]) for r1 in range(4) for r2 in range(r1+1,4) for c1 in range(3) for c2 in range(c1+1,3)]
    m2R = [sp.expand(MR[r1,c1]*MR[r2,c2]-MR[r1,c2]*MR[r2,c1]) for r1 in range(4) for r2 in range(r1+1,4) for c1 in range(3) for c2 in range(c1+1,3)]
    fibL = proj_var_fp(m2L, us, p) >= 0
    fibR = proj_var_fp(m2R, us, p) >= 0
    return {"fp": has_fp, "p2": has_p2, "det": det_st, "fibL": fibL, "fibR": fibR}

def main():
    t0 = time.time()
    rng = random.Random(20265)

    # -----------------------------------------------------------------------
    # 1. FULL S_{p,q} MATRIX ACROSS ALL 405 FINITE L>=6 + E4 DISSECTION!
    # -----------------------------------------------------------------------
    print("=== 1. FULL S_{p,q} MATRIX (m=3,4,5) ACROSS ALL 405 FINITE L>=6 SPECIMENS ===", flush=True)
    with open(os.path.join(WORKDIR, "r4_specimens.json")) as f:
        all_r4 = json.load(f)["r4"]
    for L_t in [6, 7, 8]:
        grp = [s for s in all_r4 if s["open_death"] == L_t]
        min_m4 = {}  # min(S_{2,0}, S_{1,1}, S_{0,2})!
        min_m5 = {}  # min(S_{3,0}, S_{2,1}, S_{1,2}, S_{0,3})!
        spq_tuples = {}
        e4_list = []
        for s in grp:
            spq = full_Spq(s["R"], s["p"], max_m=5)
            m4 = min(spq[(2,0)], spq[(1,1)], spq[(0,2)])
            m5 = min(spq[(3,0)], spq[(2,1)], spq[(1,2)], spq[(0,3)])
            min_m4[m4] = min_m4.get(m4, 0) + 1
            min_m5[m5] = min_m5.get(m5, 0) + 1
            sig = (spq[(2,0)], spq[(1,1)], spq[(0,2)], spq[(3,0)], spq[(2,1)], spq[(1,2)], spq[(0,3)])
            spq_tuples[sig] = spq_tuples.get(sig, 0) + 1
            if m4 == 5 and L_t >= 7:
                e4_list.append((s["p"], s["open_dims"][:9], sig))
            if m5 == 5:
                e4_list.append(("M5==5", s["p"], s["open_dims"][:9], sig, s["R"]))
        print(f"  L={L_t} (n={len(grp):3d}): min(m=4 S_pq)={sorted(min_m4.items())} | min(m=5 S_pq)={sorted(min_m5.items())}", flush=True)
        print(f"    Top (S20,S11,S02 | S30,S21,S12,S03): {sorted(spq_tuples.items(), key=lambda x:-x[1])[:6]}", flush=True)
        if e4_list:
            print(f"    Specials ({len(e4_list)}): {e4_list[:3]}", flush=True)

    # Specifically inspect E4 (p=61, H=[1,3,5,6,5,2,0])!
    e4s = [s for s in all_r4 if s["open_death"] == 6 and s["p"] == 61 and s["open_dims"][:7] == [1,3,5,6,5,2,0]]
    if e4s:
        s = e4s[0]
        print(f"\n  [E4 DISSECTION] p=61 H={s['open_dims'][:8]} per={s['per_dims'][2:8]}", flush=True)
        print(f"    Full S_pq(m<=5) = {full_Spq(s['R'], s['p'], max_m=5)}", flush=True)
        print(f"    Diag = {quick_witness_diag(s['R'], s['p'])}", flush=True)
        print(f"    R = {s['R']}", flush=True)

    # -----------------------------------------------------------------------
    # 2. g_3 >= 7 WITNESS ANATOMY (WHY ARE 100% OF g_3 >= 7 INFINITE?!)
    # -----------------------------------------------------------------------
    print("\n=== 2. g_3 >= 7 (g_3(A^!) >= 4) EXACT WITNESS ANATOMY ===", flush=True)
    g3_ge7_recs = []
    for p in [3, 5, 7]:
        lib.init_mod(p)
        found = 0
        seen_r = set()
        for rs in range(500):
            if found >= 15: break
            R = np.zeros((4, 9), dtype=np.int32)
            while True:
                for i in range(4):
                    R[i] = 0
                    for _ in range(rng.randint(1, 3)): R[i, rng.randrange(9)] = rng.randrange(1, p)
                if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4: break
            cur_g3 = 0
            for _ in range(80):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = 0 if rng.randrange(3)==0 else rng.randrange(1, p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
                od, dims, per = eval_c(R2, p, maxL=10, maxPerL=7)
                if dims[3] >= 7:
                    key = (p, tuple(rowspace_mod(R2, p).flatten().tolist()))
                    if key not in seen_r:
                        seen_r.add(key)
                        diag = quick_witness_diag(R2, p)
                        g3_ge7_recs.append((p, dims[3], dims[:8], per[2:7], diag))
                        found += 1
                        break
                if dims[3] >= cur_g3 or rng.random() < 0.08:
                    R, cur_g3 = R2, dims[3]
    # Summarize witness mechanisms for g_3 >= 7!
    n7 = len(g3_ge7_recs)
    n_fp = sum(1 for r in g3_ge7_recs if r[4]["fp"])
    n_p2 = sum(1 for r in g3_ge7_recs if r[4]["p2"])
    n_det0 = sum(1 for r in g3_ge7_recs if r[4]["det"] == "ZERO")
    n_fib = sum(1 for r in g3_ge7_recs if r[4]["fibL"] or r[4]["fibR"])
    no_fp_p2 = [r for r in g3_ge7_recs if not r[4]["fp"] and not r[4]["p2"]]
    print(f"  g_3 >= 7 panel (n={n7}): fp={n_fp}/{n7}, per2={n_p2}/{n7}, det==ZERO={n_det0}/{n7}, fibL_or_R={n_fib}/{n7}, NEITHER_fp_nor_p2={len(no_fp_p2)}", flush=True)
    for r in no_fp_p2[:6]:
        print(f"    NO-FP-NO-P2 g3>=7: p={r[0]} g3={r[1]} H={r[2]} per={r[3]} diag={r[4]}", flush=True)
    if not no_fp_p2:
        # Also print those with fp=False, p2=True!
        only_p2 = [r for r in g3_ge7_recs if not r[4]["fp"] and r[4]["p2"]]
        print(f"    fp=False & p2=True count = {len(only_p2)}/{n7}; sample={only_p2[:4]}", flush=True)

    # -----------------------------------------------------------------------
    # 3. g_3 == 3 ANATOMY: g_4 == 3 (ALL INF!) vs g_4 == 2 (L=6 vs INF)
    # -----------------------------------------------------------------------
    print("\n=== 3. g_3 == 3 ANATOMY (g_4 == 3 vs g_4 == 2) ===", flush=True)
    g33_g43, g33_g42_fin, g33_g42_inf = [], [], []
    for p in [3, 5]:
        lib.init_mod(p)
        seen_r = set()
        for rs in range(400):
            if len(g33_g43) >= 16 and len(g33_g42_fin) >= 10 and len(g33_g42_inf) >= 10: break
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            cur_sc = -999
            for _ in range(80):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
                od, dims, per = eval_c(R2, p, maxL=10, maxPerL=7)
                if dims[3] == 3:
                    key = (p, tuple(rowspace_mod(R2, p).flatten().tolist()))
                    if key not in seen_r:
                        if dims[4] >= 3 and len(g33_g43) < 16:
                            seen_r.add(key)
                            g33_g43.append((p, od, dims[:9], per[2:7], full_Spq(R2, p, 4), quick_witness_diag(R2, p)))
                        elif dims[4] == 2 and od == 6 and len(g33_g42_fin) < 10:
                            seen_r.add(key)
                            g33_g42_fin.append((p, od, dims[:8], per[2:7], full_Spq(R2, p, 4), quick_witness_diag(R2, p)))
                        elif dims[4] == 2 and od < 0 and len(g33_g42_inf) < 10:
                            seen_r.add(key)
                            g33_g42_inf.append((p, od, dims[:9], per[2:7], full_Spq(R2, p, 4), quick_witness_diag(R2, p)))
                sc = (500 if dims[3] == 3 else -abs(dims[3]-3)*200) + dims[4]*150
                if sc >= cur_sc or rng.random() < 0.1:
                    R, cur_sc = R2, sc
    print(f"  g3=3, g4>=3 (n={len(g33_g43)}): fp={sum(1 for x in g33_g43 if x[5]['fp'])}, p2={sum(1 for x in g33_g43 if x[5]['p2'])}, S01/S10/S11={[(x[4][(0,1)],x[4][(1,0)],x[4][(1,1)]) for x in g33_g43[:6]]}", flush=True)
    for x in g33_g43[:5]:
        print(f"    ex: p={x[0]} H={x[2]} per={x[3]} diag={x[5]}", flush=True)
    print(f"  g3=3, g4=2, L=6 (n={len(g33_g42_fin)}): S01/S10/S11={[(x[4][(0,1)],x[4][(1,0)],x[4][(1,1)]) for x in g33_g42_fin[:6]]} | det={[x[5]['det'] for x in g33_g42_fin[:6]]}", flush=True)
    print(f"  g3=3, g4=2, INF (n={len(g33_g42_inf)}): fp={sum(1 for x in g33_g42_inf if x[5]['fp'])}, p2={sum(1 for x in g33_g42_inf if x[5]['p2'])}, S01/S10/S11={[(x[4][(0,1)],x[4][(1,0)],x[4][(1,1)]) for x in g33_g42_inf[:6]]}", flush=True)

    # -----------------------------------------------------------------------
    # 4. H3 (r0 = |12>-|21> in R) ANATOMY: max g3 & S_{p,q} at L=6!
    # -----------------------------------------------------------------------
    print("\n=== 4. H3 (r0 = |12>-|21> IN R) ANATOMY ===", flush=True)
    p = 5; lib.init_mod(p)
    r0 = np.array([0,0,0, 0,0,1, 0,p-1,0], dtype=np.int32)
    h3_g3_max_fin = 0
    h3_l6 = []
    seen_h3 = set()
    for rs in range(300):
        R = np.zeros((4, 9), dtype=np.int32); R[0] = r0
        while True:
            for i in range(1, 4):
                R[i] = 0
                for _ in range(rng.randint(1, 3)): R[i, rng.randrange(9)] = rng.randrange(1, p)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4: break
        cur_sc = -999
        for _ in range(80):
            R2 = R.copy()
            R2[rng.randint(1, 3), rng.randrange(9)] = 0 if rng.randrange(3)==0 else rng.randrange(1, p)
            if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            od, dims, _ = eval_c(R2, p, maxL=10)
            if od > 0 and dims[3] > h3_g3_max_fin: h3_g3_max_fin = dims[3]
            if od == 6 and len(h3_l6) < 10:
                key = tuple(rowspace_mod(R2, p).flatten().tolist())
                if key not in seen_h3:
                    seen_h3.add(key)
                    h3_l6.append((dims[:8], full_Spq(R2, p, 4), quick_witness_diag(R2, p)))
            sc = (od * 200 + dims[3] * 30) if od > 0 else -100
            if sc >= cur_sc or rng.random() < 0.08: R, cur_sc = R2, sc
    print(f"  H3 (F_5): max finite g3={h3_g3_max_fin}, L=6 sample (n={len(h3_l6)}):", flush=True)
    for x in h3_l6[:5]:
        print(f"    H={x[0]} S_pq(m<=4)={(x[1][(0,1)],x[1][(1,0)],x[1][(2,0)],x[1][(1,1)],x[1][(0,2)])} diag={x[2]}", flush=True)

    # -----------------------------------------------------------------------
    # 5. H4 (SMOOTH DETERMINANTAL CUBIC S_R) DEEP CHECK!
    # -----------------------------------------------------------------------
    print("\n=== 5. H4 (SMOOTH DETERMINANTAL CUBIC S_R) DEEP CHECK (F_3 & F_5) ===", flush=True)
    for p in [3, 5]:
        lib.init_mod(p)
        sm_tot, sm_g3, sm_od = 0, {}, {}
        sm_ge5 = []
        for _ in range(500):
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            # Quick pre-filter: check det is smooth!
            od, dims, _ = eval_c(R, p, maxL=10)
            if od == 4 and sm_tot > 80: continue # speed up by focusing on od != 4 + first 80 of od=4
            diag = quick_witness_diag(R, p)
            if diag["det"] == "SMOOTH":
                sm_tot += 1
                sm_g3[dims[3]] = sm_g3.get(dims[3], 0) + 1
                sm_od[od] = sm_od.get(od, 0) + 1
                if od >= 5 or dims[3] >= 4:
                    sm_ge5.append((od, dims[:8], full_Spq(R, p, 4), diag))
        print(f"  F_{p} SMOOTH sampled={sm_tot}: g3={sorted(sm_g3.items())} od={sorted(sm_od.items())} specials={len(sm_ge5)}", flush=True)
        for x in sm_ge5[:4]:
            print(f"    SMOOTH special: od={x[0]} H={x[1]} S_pq={(x[2][(0,1)],x[2][(1,0)],x[2][(1,1)])} diag={x[3]}", flush=True)

    print(f"\n[done] Beat-2 anatomy finished in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
