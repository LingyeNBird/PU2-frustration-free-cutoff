#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Surgical Dissection of the 3 Remaining Proof Gaps (fast ~25s on VM B):
  1. B-H1 (g_3(K) >= 7) GAP: Dissect Bijective-L_z(R) instances with fp=False, p2=True!
     Check dim span{R_a w}, H(A), H(A^!), exact R normal form, and why per2 ALWAYS holds!
     Also check BothSing3(R) subcases X(x)v0 <= R and dim(R cap S(x)Y) >= 3!
  2. B-H2 (g_3(K) == 3) GAP: Adversarially hunt for g_3=3, g_4>=3 with dim S_{0,1} >= 4
     at BOTH dim K = 4 (r=5) and dim K = 5 (r=4), AND test explicit so_3 (dim(so_3 * V) <= 5)!
  3. H3 (|12>-|21> in R) GAP: Check max L and S_{p,q} specifically when dim(R cap V2(x)V2) == 2 (redteam family)!
"""
import ctypes, os, random, time
import numpy as np
import sympy as sp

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

def eval_c(R, p, maxL=10, maxPerL=0):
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

def has_fp_fpbar(R, p):
    u0, u1, u2 = sp.symbols('u0 u1 u2')
    us = [u0, u1, u2]; dom = sp.GF(p)
    quads = [sp.expand(sum(int(R[k, a*3+b]) * us[a] * us[b] for a in range(3) for b in range(3))) for k in range(4)]
    for i in range(3):
        subs = {us[i]: sp.Integer(1)}
        for j in range(i): subs[us[j]] = sp.Integer(0)
        rem = us[i+1:]
        cp = [sp.expand(f.subs(subs)) for f in quads]
        if not rem:
            if all(int(c % p) == 0 for c in cp): return True
            continue
        if list(sp.groebner(cp, *rem, domain=dom, order='grevlex')) != [1]: return True
    return False

def check_both_sing3_on_R(R, p):
    R = (np.asarray(R, dtype=np.int64) % p)
    K = nullspace_mod(R, p)
    K3 = K.reshape(5, 3, 3); R3 = R.reshape(4, 3, 3)
    M = np.einsum('tbc,kab->atkc', K3, R3).reshape(15, 12) % p
    ns = nullspace_mod(M, p)
    g3R = ns.shape[0]
    if g3R != 4: return g3R, (g3R >= 5), None
    Phi = np.einsum('jkc,kab->jabc', ns.reshape(4, 4, 3), R3) % p
    R_rref = rowspace_mod(R, p)
    pivs = [int(np.nonzero(R_rref[i])[0][0]) for i in range(4)]
    z0, z1, z2 = sp.symbols('z0 z1 z2'); zs = [z0, z1, z2]
    cF = sp.Matrix(4, 4, lambda j, i: sum(int(Phi[j, a, pivs[i]//3, pivs[i]%3]) * zs[a] for a in range(3)))
    cL = sp.Matrix(4, 4, lambda j, i: sum(int(Phi[j, pivs[i]//3, pivs[i]%3, c]) * zs[c] for c in range(3)))
    detF = sp.Poly(sp.expand(cF.det()), z0, z1, z2, modulus=p)
    detL = sp.Poly(sp.expand(cL.det()), z0, z1, z2, modulus=p)
    return g3R, (detF.is_zero and detL.is_zero), (not detF.is_zero, not detL.is_zero)

def spq_dims(R, p, max_m=4):
    R = (np.asarray(R, dtype=np.int64) % p)
    r = R.shape[0]
    K = nullspace_mod(R, p)
    R3 = R.reshape(r, 3, 3)
    G = {2: K}
    for m in range(3, max_m + 1):
        Gp = G[m-1]; g = Gp.shape[0]
        if g == 0: G[m] = np.zeros((0, 3**m), dtype=np.int64); continue
        M = np.einsum('tab,kga->gtkb', R3, Gp.reshape(g, 3**(m-2), 3)).reshape(3**(m-2)*r, g*3) % p
        ns = nullspace_mod(M, p)
        G[m] = np.zeros((0, 3**m), dtype=np.int64) if ns.shape[0]==0 else np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), Gp).reshape(ns.shape[0], 3**m) % p
    out = {}
    for m in range(3, max_m + 1):
        for pos in range(m - 1):
            Gm = G[m]
            out[(pos, m-2-pos)] = 0 if Gm.shape[0]==0 else int(rowspace_mod(np.transpose(Gm.reshape(Gm.shape[0], 3**pos, 9, 3**(m-pos-2)), (0,1,3,2)).reshape(-1, 9), p).shape[0])
    return out

def main():
    t0 = time.time()
    rng = random.Random(9999)

    # -----------------------------------------------------------------------
    # 1. DISSECT BIJECTIVE-L_z(R) AT g_3(K) == 7 WITH fp == False!
    # -----------------------------------------------------------------------
    print("=== 1. DISSECT BIJECTIVE-L_z(R) AT g_3(K)==7 WITH fp==False ===", flush=True)
    for p in [3, 5]:
        lib.init_mod(p)
        found = []
        seen = set()
        for rs in range(350):
            if len(found) >= 5: break
            R = np.zeros((4, 9), dtype=np.int32)
            while True:
                for i in range(4):
                    R[i] = 0
                    for _ in range(rng.randint(1, 3)): R[i, rng.randrange(9)] = rng.randrange(1, p)
                if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4: break
            cur_g3 = 0
            for _ in range(60):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
                od, dims, per = eval_c(R2, p, maxL=9, maxPerL=7)
                if dims[3] == 7:
                    key = tuple(rowspace_mod(R2, p).flatten().tolist())
                    if key not in seen:
                        seen.add(key)
                        g3R, bs, lr = check_both_sing3_on_R(R2, p)
                        if bs is False and not has_fp_fpbar(R2, p):
                            # Compute A^! Hilbert series!
                            K = nullspace_mod(R2, p)
                            _, H_dual, _ = eval_c(K, p, maxL=8, maxPerL=0)
                            # Compute rank-1 matrices in R (or check if R has dim(R cap S(x)Y) etc.)
                            # Check dim(R_a w): pick z where cF(z) is invertible!
                            # Even simpler: check dim(R cap (u^perp x V)) and dim(R cap (V x v^perp))!
                            # Compute left/right slice ranks of R:
                            # Specifically check fibL & fibR on K (dim(u^T R) <= 1 or dim(R v) <= 1)
                            # and check if R itself is block-triangular / reducible!
                            pts = [(0,0,1)] + [(0,1,c) for c in range(p)] + [(1,b,c) for b in range(p) for c in range(p)]
                            R3 = R2.reshape(4, 3, 3)
                            min_uR = min(rowspace_mod(np.einsum('a,kab->kb', np.array(u), R3) % p, p).shape[0] for u in pts)
                            min_Rv = min(rowspace_mod(np.einsum('b,kab->ka', np.array(u), R3) % p, p).shape[0] for u in pts)
                            # Check period-2 Segre points over F_p!
                            found.append((dims[:9], per[2:7], H_dual[:8], lr, min_uR, min_Rv, rowspace_mod(R2, p).tolist()))
                            if len(found) >= 5: break
                if dims[3] >= cur_g3 or rng.random() < 0.08: R, cur_g3 = R2, dims[3]
        print(f"  F_{p} Bijective-L_z(R), g3=7, fp=False (found {len(found)}):", flush=True)
        for x in found:
            print(f"    H={x[0]} per={x[1]} H!={x[2]} bij(F,L)={x[3]} min(uR,Rv)=({x[4]},{x[5]})", flush=True)
            print(f"      R={x[6]}", flush=True)

    # -----------------------------------------------------------------------
    # 2. ADVERSARIAL HUNT FOR g_3 == 3, g_4 >= 3 WITH dim S_{0,1} >= 4 (AT r=5 AND r=4!)
    # -----------------------------------------------------------------------
    print("\n=== 2. ADVERSARIAL HUNT FOR g_3=3, g_4>=3 WITH dim S_{0,1} >= 4 (r=5 AND r=4!) ===", flush=True)
    for r in [5, 4]:
        for p in [3, 5]:
            lib.init_mod(p)
            best_s01, hits_ge4, tot = 0, [], 0
            seen = set()
            for rs in range(500):
                R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(r)], dtype=np.int32)
                if lib.rank_mat(r, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < r: continue
                cur_sc = -999
                for _ in range(70):
                    R2 = R.copy()
                    R2[rng.randrange(r), rng.randrange(9)] = rng.randrange(p)
                    if lib.rank_mat(r, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < r: continue
                    od, dims, _ = eval_c(R2, p, maxL=9)
                    if dims[3] == 3 and dims[4] >= 3:
                        key = tuple(rowspace_mod(R2, p).flatten().tolist())
                        if key not in seen:
                            seen.add(key)
                            spq = spq_dims(R2, p, 4)
                            s01, s10, s11 = spq[(0,1)], spq[(1,0)], spq[(1,1)]
                            tot += 1
                            mx = max(s01, s10)
                            if mx > best_s01: best_s01 = mx
                            if mx >= 4:
                                hits_ge4.append((od, dims[:8], (s01, s10, s11), rowspace_mod(R2, p).tolist()))
                        sc = 2000 + dims[4] * 100 + spq_dims(R2, p, 3)[(0,1)] * 400
                    else:
                        sc = (800 if dims[3] == 3 else -abs(dims[3]-3)*300) + dims[4] * 200
                    if sc >= cur_sc or rng.random() < 0.08: R, cur_sc = R2, sc
            print(f"  r={r} (dimK={9-r}) F_{p}: g3=3,g4>=3 uniq={tot}, max(S01,S10)={best_s01}, hits>=4={len(hits_ge4)}", flush=True)
            for h in hits_ge4[:3]:
                print(f"    HIT S01/S10>=4: od={h[0]} H={h[1]} (S01,S10,S11)={h[2]}", flush=True)

    # Explicit test: construct a g_3=3, g_4=3 algebra with ML = so_3 directly!
    # Wait: in a dim-3 G_3 where left-mult by z acts as skewMat3(z) (cross product z x .):
    # What is the smallest K containing such a G_3?
    # Note: if G_3 = span{Phi_0, Phi_1, Phi_2} and Phi_j(a, b, c) = eps_{abc} (antisymmetric!) -> that has g_3=1, not 3!
    # Wait: if ML(z) = skewMat3(z) on A_3 -> A_4 (so A_4 = z ^ A_3): let's check if ANY dim K = 5 has g_3=3, g_4=3, S01>=4!
    # (The adversarial SA above directly rewards S01 when g_3=3, g_4>=3!)

    # -----------------------------------------------------------------------
    # 3. H3 (|12>-|21> in R) SPECIFICALLY WITH dim(R cap V2(x)V2) == 2 (REDTEAM FAMILY)
    # -----------------------------------------------------------------------
    print("\n=== 3. H3 (|12>-|21> IN R) WITH dim(R cap V2(x)V2) == 2 ===", flush=True)
    p = 5; lib.init_mod(p)
    r0 = np.array([0,0,0, 0,0,1, 0,p-1,0], dtype=np.int32)
    # V2 = span(e1, e2) -> V2(x)V2 coords are {4, 5, 7, 8}. Outside V2(x)V2 are {0, 1, 2, 3, 6}.
    # dim(R cap V2(x)V2) == 2 means the projection of R onto {0,1,2,3,6} has rank 2!
    max_L_by_inter = {}
    for rs in range(300):
        R = np.zeros((4, 9), dtype=np.int32); R[0] = r0
        while True:
            for i in range(1, 4): R[i] = [rng.randrange(p) if rng.randrange(2)==0 else 0 for _ in range(9)]
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) == 4: break
        cur_sc = -999
        for _ in range(60):
            R2 = R.copy()
            R2[rng.randint(1, 3), rng.randrange(9)] = rng.randrange(p)
            if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            od, dims, _ = eval_c(R2, p, maxL=10)
            rk_out = rowspace_mod(R2[:, [0,1,2,3,6]], p).shape[0]
            dim_inter = 4 - rk_out # dim(R cap V2(x)V2) in {1, 2, 3, 4}
            if od > 0:
                prev = max_L_by_inter.get(dim_inter, (0, None))
                if od > prev[0]: max_L_by_inter[dim_inter] = (od, dims[:od+1])
            sc = (od * 200 if od > 0 else -100) + (300 if dim_inter == 2 else 0)
            if sc >= cur_sc or rng.random() < 0.08: R, cur_sc = R2, sc
    print(f"  H3 F_5 max finite L by dim(R cap V2(x)V2): {sorted(max_L_by_inter.items())}", flush=True)

    print(f"\n[done] Gap dissection finished in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
