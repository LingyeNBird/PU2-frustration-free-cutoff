#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Final Surgical Verification (fast ~30s on VM B) before Beat-1 Report:
  1. Interior Sub-Kernel Trap audit across ALL 405 finite L>=6 specimens (L=6:339, L=7:21, L=8:45) + MPS(D=2)+w!
  2. Smooth cubic det(R)=0 audit: does SMOOTH force g3==3? Can SMOOTH ever hit L>=6?
  3. g3=3 & g4>=3 audit: can g3=3, g4>=3 ever die? Can g3=3 hit L=7?
  4. Exact Q verification + complex C perturbation check around L8[0] (8A) & L8[6] (8B) for L >= 9!
  5. Targeted periodic L_per >= 8 hunt over p=29, 43, 71 (with 7th roots of unity).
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

def intersect_mod(U, V, p):
    if U.shape[0] == 0 or V.shape[0] == 0: return np.zeros((0, U.shape[1]), dtype=np.int64)
    Un, Vn = nullspace_mod(U, p), nullspace_mod(V, p)
    both = np.vstack([Un, Vn]) if (Un.shape[0] and Vn.shape[0]) else (Un if Un.shape[0] else Vn)
    return nullspace_mod(both, p)

def subkernel_dims(R, p):
    R = (np.asarray(R, dtype=np.int64) % p)
    K = nullspace_mod(R, p)
    G = {2: K}
    R3 = R.reshape(4, 3, 3)
    for m in range(3, 6):
        Gp = G[m - 1]
        if Gp.shape[0] == 0:
            G[m] = np.zeros((0, 3**m), dtype=np.int64); continue
        g = Gp.shape[0]
        Gp3 = Gp.reshape(g, 3**(m - 2), 3)
        M = np.einsum('tab,kga->gtkb', R3, Gp3).reshape(3**(m - 2) * 4, g * 3) % p
        ns = nullspace_mod(M, p)
        G[m] = np.zeros((0, 3**m), dtype=np.int64) if ns.shape[0] == 0 else np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), Gp).reshape(ns.shape[0], 3**m) % p
    def bspan(Gm, m, pos):
        if Gm.shape[0] == 0: return np.zeros((0, 9), dtype=np.int64)
        T = Gm.reshape(Gm.shape[0], 3**pos, 9, 3**(m - pos - 2))
        return rowspace_mod(np.transpose(T, (0, 1, 3, 2)).reshape(-1, 9), p)
    Keff3 = intersect_mod(bspan(G[3], 3, 0), bspan(G[3], 3, 1), p)
    Kmid4 = bspan(G[4], 4, 1)
    Keff5 = intersect_mod(bspan(G[5], 5, 1), bspan(G[5], 5, 2), p)
    return int(Keff3.shape[0]), int(Kmid4.shape[0]), int(Keff5.shape[0])

def main():
    t0 = time.time()
    rng = random.Random(777)

    # 1. Sub-kernel trap audit across ALL 405 finite L>=6 specimens!
    print("=== 1. INTERIOR SUB-KERNEL TOWER ACROSS ALL 405 FINITE L>=6 SPECIMENS ===", flush=True)
    with open(os.path.join(WORKDIR, "r4_specimens.json")) as f:
        all_r4 = json.load(f)["r4"]
    for L_t in [6, 7, 8]:
        grp = [s for s in all_r4 if s["open_death"] == L_t]
        d3, d4, d5 = {}, {}, {}
        k5_ge5 = []
        for s in grp:
            k3, k4, k5 = subkernel_dims(s["R"], s["p"])
            d3[k3] = d3.get(k3, 0) + 1
            d4[k4] = d4.get(k4, 0) + 1
            d5[k5] = d5.get(k5, 0) + 1
            if k5 == 5:
                k5_ge5.append((s["p"], s["open_dims"][:9]))
        print(f"  L={L_t} (n={len(grp):3d}): Keff3={sorted(d3.items())} | Kmid4={sorted(d4.items())} | Keff5={sorted(d5.items())} | Keff5==5: {k5_ge5[:3]}", flush=True)

    # Also check ALL 103 infinite specimens in r4_specimens.json:
    grp_inf = [s for s in all_r4 if s["open_death"] < 0]
    d3, d4, d5 = {}, {}, {}
    for s in grp_inf:
        k3, k4, k5 = subkernel_dims(s["R"], s["p"])
        d3[k3] = d3.get(k3, 0) + 1; d4[k4] = d4.get(k4, 0) + 1; d5[k5] = d5.get(k5, 0) + 1
    print(f"  INF (n={len(grp_inf):3d}): Keff3={sorted(d3.items())} | Kmid4={sorted(d4.items())} | Keff5={sorted(d5.items())}", flush=True)

    # Also check 15 random MPS(D=2)+w over F_7!
    p = 7; lib.init_mod(p)
    mps_k = []
    for _ in range(15):
        A = np.array([[[rng.randrange(p) for _ in range(2)] for _ in range(2)] for _ in range(3)], dtype=np.int64)
        M_mps = np.zeros((4, 9), dtype=np.int64)
        for a in range(3):
            for b in range(3):
                P2 = (A[a] @ A[b]) % p
                for r in range(2):
                    for c in range(2): M_mps[r*2+c, a*3+b] = P2[r, c]
        if lib.rank_mat(4, 9, M_mps.astype(np.int32).ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
        w = np.array([rng.randrange(p) for _ in range(9)], dtype=np.int64)
        K = np.vstack([M_mps, w[None, :]])
        if lib.rank_mat(5, 9, K.astype(np.int32).ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 5: continue
        R = nullspace_mod(K, p)
        mps_k.append(subkernel_dims(R, p))
    print(f"  MPS(D=2)+w (n={len(mps_k)}): (Keff3, Kmid4, Keff5) = {mps_k[:8]}", flush=True)

    # 2. Check g3 = 3 & g4 >= 3: can g3 = 3, g4 >= 3 EVER die?!
    print("\n=== 2. g3 == 3 & g4 >= 3 AUDIT (F_3 & F_5) ===", flush=True)
    for p in [3, 5]:
        lib.init_mod(p)
        g33_g4ge3_tot, g33_g4ge3_fin = 0, []
        g33_g42_g52_fin = []
        for rs in range(800):
            R = np.zeros((4, 9), dtype=np.int32)
            while True:
                for i in range(4):
                    R[i] = [rng.randrange(p) for _ in range(9)] if rs % 2 == 0 else [0]*9
                    if rs % 2 == 1:
                        for _ in range(rng.randint(1, 3)): R[i, rng.randrange(9)] = rng.randrange(1, p)
                if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4: break
            cur_sc = -9999
            for _ in range(100):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
                od, dims, _ = eval_c(R2, p, maxL=11)
                if dims[3] == 3:
                    if dims[4] >= 3:
                        g33_g4ge3_tot += 1
                        if od > 0: g33_g4ge3_fin.append((od, dims[:od+1]))
                    if dims[4] == 2 and dims[5] == 2 and od > 0:
                        g33_g42_g52_fin.append((od, dims[:od+1]))
                sc = (1000 if dims[3] == 3 else -abs(dims[3]-3)*400) + dims[4]*300 + (dims[5]*150 if dims[5]>0 else 0) + (500 if od > 0 else 0)
                if sc >= cur_sc or rng.random() < 0.08:
                    R, cur_sc = R2, sc
        print(f"  F_{p}: g3=3 & g4>=3 seen={g33_g4ge3_tot}, FINITE={len(g33_g4ge3_fin)} {g33_g4ge3_fin[:3]} | g3=3,g4=2,g5=2 FINITE={len(g33_g42_g52_fin)} {g33_g42_g52_fin[:3]}", flush=True)

    # 3. Exact Q analysis of L8[6] (NEW Family 8B) + Complex C perturbation around 8A & 8B!
    print("\n=== 3. EXACT Q ANATOMY OF FAMILY 8B (L8[6]) & COMPLEX C PERTURBATION CHECK ===", flush=True)
    R_8B = sp.Matrix([
        [1, 2, 0, -2, 0, 0, 0, 2, 0],
        [0, 0, 1,  2, 0, 0, 0, 0, 0],
        [0, 0, 0,  0, 1, 0, 0, 0, 0],
        [0, 0, 0,  0, 0, 0, 0, 0, 1],
    ])
    t0s, t1s, t2s, t3s = sp.symbols('t0 t1 t2 t3')
    ts = [t0s, t1s, t2s, t3s]
    Mt = sp.Matrix(3, 3, lambda a, b: sum(R_8B[k, a*3+b] * ts[k] for k in range(4)))
    print(f"  Family 8B det(R) over Q = {sp.factor(Mt.det())}", flush=True)
    R_8A = sp.Matrix([
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 1, 0, 0, -1, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0, 1],
    ])
    MtA = sp.Matrix(3, 3, lambda a, b: sum(R_8A[k, a*3+b] * ts[k] for k in range(4)))
    print(f"  Family 8A det(R) over Q = {sp.factor(MtA.det())}", flush=True)

    # Complex SVD check on random tiny complex perturbations of 8A and 8B!
    def hilbert_C_svd(R_mat, maxL=10, tol=1e-7):
        # R_mat: (4, 9) complex128
        U, S, Vh = np.linalg.svd(R_mat, full_matrices=True)
        rk = int(np.sum(S > tol))
        K = Vh[rk:] # (9-rk, 9) orthonormal rows
        R3 = R_mat.reshape(4, 3, 3)
        P = K.copy()
        gp, gc = 3, K.shape[0]
        dims = [1, 3, gc]
        for L in range(3, maxL + 1):
            if gc == 0: dims.append(0); continue
            if gc > 25: dims.append(-1); break
            P3 = P.reshape(gc, gp, 3)
            M = np.einsum('txy,abx->btay', R3, P3).reshape(gp * 4, gc * 3)
            _, s2, vh2 = np.linalg.svd(M, full_matrices=True)
            rk2 = int(np.sum(s2 > tol))
            Pn = vh2[rk2:]
            gp, gc = gc, Pn.shape[0]
            P = Pn
            dims.append(gc)
        return dims

    R8A_c = np.array(R_8A.tolist(), dtype=np.complex128)
    R8B_c = np.array(R_8B.tolist(), dtype=np.complex128)
    print(f"  Exact C SVD 8A: {hilbert_C_svd(R8A_c)}", flush=True)
    print(f"  Exact C SVD 8B: {hilbert_C_svd(R8B_c)}", flush=True)
    # Test 1-entry complex/cyclotomic deformations of 8A and 8B!
    nprng = np.random.default_rng(42)
    z5 = np.exp(2j * np.pi / 5)
    z3 = np.exp(2j * np.pi / 3)
    best_c_L = 8
    for name, base in [("8A", R8A_c), ("8B", R8B_c)]:
        seen_c = set()
        for trial in range(120):
            M = base.copy()
            # either scale an existing nonzero by complex phase/coeff, or add 1 sparse complex entry
            if trial < 60:
                nzs = list(zip(*np.nonzero(base)))
                i, j = nzs[trial % len(nzs)]
                M[i, j] = [1j, -1j, z3, z5, 2 + 1j, 0.5 - 0.5j][trial % 6]
            else:
                i, j = int(nprng.integers(4)), int(nprng.integers(9))
                M[i, j] += [1j, z3, z5, 1+1j][trial % 4]
            dims = hilbert_C_svd(M, maxL=10)
            od = next((k for k, v in enumerate(dims) if v == 0), -1)
            if od > best_c_L:
                best_c_L = od
                print(f"  *** COMPLEX RECORD L={od} near {name}: {dims}", flush=True)
            if od >= 7:
                seen_c.add((od, tuple(dims[:od+1])))
        print(f"  Complex deformations near {name}: finite L>=7 shapes = {sorted(seen_c)}", flush=True)

    # 4. Targeted Periodic L_per >= 8 Hunt for d=3, r=4 over p=29, 43, 71!
    print("\n=== 4. TARGETED PERIODIC L_per >= 8 HUNT (d=3, r=4, p=29, 43, 71) ===", flush=True)
    for p, w7 in [(29, 7), (43, 4), (71, 20)]: # check order 7 mod p!
        # Find exact element of order 7 mod p
        q7 = next(x for x in range(2, p) if pow(x, 7, p) == 1)
        lib.init_mod(p)
        R_cyc = np.array([
            [2, 0, q7, 0, 0, 0, 1, 0, 0],
            [1, 0, 0,  0, 1, 0, 1, 0, 0],
            [0, 0, 0,  0, 0, 1, 0, p-1, 0],
            [0, 0, 0,  0, 0, 0, 0, 0, 1],
        ], dtype=np.int32)
        od0, d0, p0 = eval_c(R_cyc, p, maxL=11, maxPerL=11)
        # Run 400 seeded SA restarts from R_cyc (and random) specifically rewarding per_5>0 AND per_7>0 AND finite per_death!
        best_fp, best_info = 0, None
        for rs in range(400):
            R = R_cyc.copy() if rs < 250 else np.array([[rng.randrange(p) if rng.randrange(3)==0 else 0 for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4:
                R = R_cyc.copy()
            cur_sc = -9999
            for _ in range(100):
                R2 = R.copy()
                i, j = rng.randrange(4), rng.randrange(9)
                rchoice = rng.randrange(4)
                if rchoice == 0: R2[i, j] = 0
                elif rchoice == 1: R2[i, j] = q7
                elif rchoice == 2: R2[i, j] = (R2[i, j] + rng.choice([1, p-1])) % p
                else: R2[i, j] = rng.randrange(1, p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
                od, dm, pm = eval_c(R2, p, maxL=10, maxPerL=10)
                fp = next((L for L in range(2, 11) if pm[L] == 0), 0)
                if fp > best_fp:
                    best_fp, best_info = fp, (od, dm[:10], pm[2:11], R2.tolist())
                # Reward having per_2..per_7 nonzero AND dying at 8,9,10!
                surv_pref = next((L - 2 for L in range(2, 11) if pm[L] <= 0), 9)
                sc = (fp * 2000 if fp > 0 else 1500) + surv_pref * 400 + (300 if pm[5] > 0 else 0) + (300 if pm[7] > 0 else 0)
                if fp == 0 and pm[10] > 4: sc -= 1000
                if sc >= cur_sc or rng.random() < 0.08:
                    R, cur_sc = R2, sc
        print(f"  F_{p} (q7={q7}): cyc(q7) per={p0[2:10]} | SA best_per_death={best_fp} info={best_info[:3] if best_info else None}", flush=True)

    print(f"\n[done] Verification finished in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
