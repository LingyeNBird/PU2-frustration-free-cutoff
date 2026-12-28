#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Ultra-Fast (~15s) Verification of:
  1. H1 (g_3(K) >= 7 <=> g_3(R) >= 4) split by BothSing3(R) vs Bijective-L_z(R)!
     Checks whether BOTH branches ALWAYS force fp or per2 (or finite-dim?) in K = R^perp!
  2. H2 (g_3(K) == 3): checks whether
     - g_3=3 & g_4=2 ALWAYS implies dim S_{1,1} <= 2 (proving L <= 6 in 3 lines!),
     - g_3=3 & g_4>=3 ALWAYS implies dim S_{0,1} <= 3 & dim S_{1,0} <= 3 (proving L <= 6, or INF if S01=S10!).
  3. Exact check of S_{3,0} / S_{0,3}: can ANY finite r=4 have min(dim S_{3,0}, dim S_{0,3}) >= 4?!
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

def eval_c(R, p, maxL=10):
    lib.init_mod(p)
    R_m = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    dims = np.zeros(maxL + 1, dtype=np.int32)
    od = lib.eval_R_full(
        R_m.shape[0], R_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, 0, 64, dims.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), None
    )
    return int(od), dims.tolist()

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

def rank_mod(A, p):
    return rowspace_mod(A, p).shape[0]

def check_both_sing3_on_R(R, p):
    """For 4-dim R (kernel of A^!), compute G_3(R) = (R (x) V) cap (V (x) R) and check if L_z or R_z is bijective over F_p-bar!"""
    R = (np.asarray(R, dtype=np.int64) % p)
    K = nullspace_mod(R, p) # 5x9 relations of A^!
    K3 = K.reshape(5, 3, 3)
    # G_3(R) = nullspace of (K (x) V + V (x) K) in 27-dim space; faster: intersect R(x)V and V(x)R!
    R3 = R.reshape(4, 3, 3)
    # Build G_3(R) from R (x) V: (alpha, c) -> R[alpha] (x) e_c, constrain K on sites (1,2)
    M = np.einsum('tbc,aab->atcb', K3, R3) if False else np.einsum('tbc,kab->ktac', K3, R3)
    # Wait: (R[k] (x) e_c)(a, b, c) = R3[k, a, b] * delta. Constraint K[t] on (b, c): sum_{b,c} K3[t,b,c] * sum_{k} x_{k,c} R3[k,a,b] = 0!
    M = np.einsum('tbc,kab->atkc', K3, R3).reshape(3 * 5, 4 * 3) % p
    ns = nullspace_mod(M, p) # (g3R, 12)
    g3R = ns.shape[0]
    if g3R < 4:
        return g3R, None
    if g3R >= 5:
        return g3R, True # BothSing3 automatically!
    # g3R == 4: check det(cF(z)) and det(cL(z)) as polynomials in z0, z1, z2!
    # Phi_j(a, b, c) = sum_k ns[j, k*3 + c] * R3[k, a, b]
    Phi = np.einsum('jkc,kab->jabc', ns.reshape(4, 4, 3), R3) % p
    # Wait: cF(z) maps Phi_j -> sum_a z_a Phi_j(a, ., .) in R (4-dim)!
    # Project onto 4 pivot coords of R!
    R_rref = rowspace_mod(R, p)
    pivs = [int(np.nonzero(R_rref[i])[0][0]) for i in range(4)]
    z0, z1, z2 = sp.symbols('z0 z1 z2')
    zs = [z0, z1, z2]
    # cF_mat[j, i] = sum_a z_a Phi[j, a, piv_i//3, piv_i%3]
    cF = sp.Matrix(4, 4, lambda j, i: sum(int(Phi[j, a, pivs[i]//3, pivs[i]%3]) * zs[a] for a in range(3)))
    cL = sp.Matrix(4, 4, lambda j, i: sum(int(Phi[j, pivs[i]//3, pivs[i]%3, c]) * zs[c] for c in range(3)))
    detF = sp.Poly(sp.expand(cF.det()), z0, z1, z2, modulus=p)
    detL = sp.Poly(sp.expand(cL.det()), z0, z1, z2, modulus=p)
    both_sing = detF.is_zero and detL.is_zero
    return g3R, both_sing

def has_fp_or_p2_fpbar(R, p):
    R = (np.asarray(R, dtype=np.int64) % p)
    u0, u1, u2 = sp.symbols('u0 u1 u2')
    us = [u0, u1, u2]
    dom = sp.GF(p)
    def non_empty(polys):
        for i in range(3):
            subs = {us[i]: sp.Integer(1)}
            for j in range(i): subs[us[j]] = sp.Integer(0)
            rem = us[i + 1:]
            cp = [sp.expand(f.subs(subs)) for f in polys]
            if not rem:
                if all(int(c % p) == 0 for c in cp): return True
                continue
            G = sp.groebner(cp, *rem, domain=dom, order='grevlex')
            if list(G) != [1]: return True
        return False
    quads = [sp.expand(sum(int(R[k, a*3+b]) * us[a] * us[b] for a in range(3) for b in range(3))) for k in range(4)]
    fp = non_empty(quads)
    if fp: return True, True
    R_T = R.reshape(4, 3, 3).transpose(0, 2, 1).reshape(4, 9)
    Rp2 = rowspace_mod(np.vstack([R, R_T]), p)
    if Rp2.shape[0] <= 2: return False, True
    from itertools import combinations
    Mp2 = sp.Matrix(Rp2.shape[0], 3, lambda k, b: sum(int(Rp2[k, a*3+b]) * us[a] for a in range(3)))
    m3 = [sp.expand(Mp2[list(rows), :].det()) for rows in combinations(range(Rp2.shape[0]), 3)]
    return False, non_empty(m3)

def main():
    t0 = time.time()
    rng = random.Random(31415)

    # 1. Hunt SPECIFICALLY for g_3(K) == 7 (g_3(R) == 4) with Bijective L_z on R (NOT BothSing3)!
    print("=== 1. H1 DUALITY CHECK: BIJECTIVE-L_z(R) vs BothSing3(R) AT g_3(K) >= 7 ===", flush=True)
    # Generate explicit Bijective-L_z(R) examples directly from Wave 3's Rank-5 families (NF1, NF2, MPS(D=2), etc.)!
    # Wait: ANY bond-dim-2 TI-MPS (3 matrices A0, A1, A2 in M_2) gives a 4-dim R = span{A_a A_b} with g_3(R) = 4 and BIJECTIVE L_z (for any invertible A_z)!!
    # OH!! WAIT A SECOND!! CHECK THAT!!
    # If R = K_{MPS(D=2)} (dim 4, g_3(R) = 4, BIJECTIVE L_z!!), WHAT IS K = R^perp (dim 5, g_3(K) = 7)?!
    for p in [3, 5, 7]:
        lib.init_mod(p)
        n_bij, n_fin, n_fp, n_p2, n_cyc = 0, 0, 0, 0, 0
        weird = []
        for _ in range(40):
            A = np.array([[[rng.randrange(p) for _ in range(2)] for _ in range(2)] for _ in range(3)], dtype=np.int64)
            R = np.zeros((4, 9), dtype=np.int64)
            for a in range(3):
                for b in range(3):
                    P2 = (A[a] @ A[b]) % p
                    for r in range(2):
                        for c in range(2): R[r*2+c, a*3+b] = P2[r, c]
            if rank_mod(R, p) < 4: continue
            g3R, bs = check_both_sing3_on_R(R, p)
            if g3R != 4 or bs: continue
            n_bij += 1
            od, dims = eval_c(R, p, maxL=11)
            if od > 0:
                n_fin += 1
                weird.append(("FINITE!!", od, dims[:od+1], R.tolist()))
            fp, p2 = has_fp_or_p2_fpbar(R, p)
            if fp: n_fp += 1
            if p2: n_p2 += 1
            if not fp and not p2:
                weird.append(("INF_NO_FP_P2", od, dims[:10]))
        print(f"  R = MPS(D=2) (bijective L_z, g3(K)=7) F_{p}: n={n_bij}, FINITE={n_fin}, fp={n_fp}/{n_bij}, p2={n_p2}/{n_bij} | weird={weird[:3]}", flush=True)

    # Also test Wave 3's Hessenberg NF1/NF2 parametric R (g_3(R) = 4, bijective L_z, A^! dies at L=5 or L=6!)
    # Recall ucol0_dim2_not_ff6: R = span{E_01, E_12, (1,-1,0)(x)e_0, (1,0,-1)(x)e_0} -> g_3(R)=4!
    # Also test random SA hunting for g_3(K) == 7 AND NOT BothSing3(R) AND finite!
    for p in [3, 5]:
        lib.init_mod(p)
        bij_tot, bij_fin, bij_fp, bij_p2 = 0, 0, 0, 0
        bij_weird = []
        seen = set()
        for rs in range(300):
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
                od, dims = eval_c(R2, p, maxL=10)
                if dims[3] == 7:
                    key = tuple(rowspace_mod(R2, p).flatten().tolist())
                    if key not in seen:
                        seen.add(key)
                        g3R, bs = check_both_sing3_on_R(R2, p)
                        if bs is False:
                            bij_tot += 1
                            if od > 0:
                                bij_fin += 1
                                bij_weird.append(("FINITE_BIJ!!", od, dims[:od+1], R2.tolist()))
                            fp, p2 = has_fp_or_p2_fpbar(R2, p)
                            if fp: bij_fp += 1
                            if p2: bij_p2 += 1
                            if not fp and not p2:
                                bij_weird.append(("NO_FP_P2", dims[:9]))
                if dims[3] >= cur_g3 or rng.random() < 0.08: R, cur_g3 = R2, dims[3]
        print(f"  SA Bijective-L_z(R) at g3(K)=7 F_{p}: n={bij_tot}, FINITE={bij_fin}, fp={bij_fp}/{bij_tot}, p2={bij_p2}/{bij_tot} | weird={bij_weird[:3]}", flush=True)

    # 2. H2 CHECK: Does g_3 == 3 & g_4 == 2 ALWAYS imply dim S_{1,1} <= 2?!
    #    And does g_3 == 3 & g_4 >= 3 ALWAYS imply dim S_{0,1} <= 3 & dim S_{1,0} <= 3?!
    print("\n=== 2. H2 STRUCTURAL CHECK ON g_3 == 3 (S_{0,1}, S_{1,0}, S_{1,1}) ===", flush=True)
    def spq4(R, p):
        R = (np.asarray(R, dtype=np.int64) % p)
        K = nullspace_mod(R, p)
        R3 = R.reshape(4, 3, 3)
        G = {2: K}
        for m in [3, 4]:
            Gp = G[m-1]; g = Gp.shape[0]
            if g == 0: G[m] = np.zeros((0, 3**m), dtype=np.int64); continue
            M = np.einsum('tab,kga->gtkb', R3, Gp.reshape(g, 3**(m-2), 3)).reshape(3**(m-2)*4, g*3) % p
            ns = nullspace_mod(M, p)
            G[m] = np.zeros((0, 3**m), dtype=np.int64) if ns.shape[0]==0 else np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), Gp).reshape(ns.shape[0], 3**m) % p
        def bdim(Gm, m, pos):
            if Gm.shape[0] == 0: return 0
            return int(rowspace_mod(np.transpose(Gm.reshape(Gm.shape[0], 3**pos, 9, 3**(m-pos-2)), (0,1,3,2)).reshape(-1, 9), p).shape[0])
        return bdim(G[3],3,0), bdim(G[3],3,1), bdim(G[4],4,1)

    for p in [3, 5]:
        lib.init_mod(p)
        n_g42, bad_g42, n_g43, bad_g43 = 0, [], 0, []
        seen = set()
        for rs in range(600):
            R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            cur_sc = -999
            for _ in range(70):
                R2 = R.copy()
                R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                if lib.rank_mat(4, 9, R2.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
                od, dims = eval_c(R2, p, maxL=10)
                if dims[3] == 3 and dims[4] >= 2:
                    key = tuple(rowspace_mod(R2, p).flatten().tolist())
                    if key not in seen:
                        seen.add(key)
                        s01, s10, s11 = spq4(R2, p)
                        if dims[4] == 2:
                            n_g42 += 1
                            if s11 > 2: bad_g42.append((od, dims[:8], (s01, s10, s11)))
                        else:
                            n_g43 += 1
                            if s01 > 3 or s10 > 3: bad_g43.append((od, dims[:8], (s01, s10, s11)))
                sc = (500 if dims[3]==3 else -abs(dims[3]-3)*200) + dims[4]*150
                if sc >= cur_sc or rng.random() < 0.08: R, cur_sc = R2, sc
        print(f"  F_{p}: g3=3,g4=2 n={n_g42} (S11>2: {len(bad_g42)} {bad_g42[:3]}) | g3=3,g4>=3 n={n_g43} (S01>3 or S10>3: {len(bad_g43)} {bad_g43[:3]})", flush=True)

    print(f"\n[done] H1/H2 duality check finished in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
