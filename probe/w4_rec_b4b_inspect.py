#!/usr/bin/env python3
"""
Fast 10s diagnostic on VM #2:
1. Inspect ALL (4, 4, 3, g5, 0) Branch 4B qutrit rank-5 matrices:
   compute dim K2, dim(K2 + sum rho(K2)), dim K3, dim(K3 + sum rho(K3)),
   AND check if ANY dim K=4, g3=4, g4=3, g5=1 has L_z bijective AND dim(K2 + sum rho(K2)) = 3 (or rho(W) not in K3)!
2. Inspect our brand-new d=3 (cutoff 5) and d=5 (cutoff 7) classical diagonal 2D periodic torus witnesses:
   - count valid length-5 H-cycles for d=3, length-7 H-cycles for d=5
   - verify exact tilings for all 2 <= L < cutoff
   - verify whether they are OPEN FF on ALL L (infinite 2D open-vs-periodic separation!)
"""
import time, random
import numpy as np

T0 = time.time()

def rref_null(M, p):
    M = (M % p).astype(np.int64, copy=True)
    m, n = M.shape
    pivs = []; r = 0
    for c in range(n):
        if r >= m: break
        nz = np.nonzero(M[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        col = M[:, c].copy(); col[r] = 0
        rows_nz = np.nonzero(col)[0]
        if rows_nz.size > 0:
            M[rows_nz] = (M[rows_nz] - col[rows_nz, None] * M[r]) % p
        pivs.append(c); r += 1
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = np.zeros((len(free), n), dtype=np.int64)
    for j, fc in enumerate(free):
        basis[j, fc] = 1
        for i, pc in enumerate(pivs): basis[j, pc] = (-M[i, fc]) % p
    return basis

def rank_fp(M, p):
    if M.size == 0: return 0
    return M.shape[1] - rref_null(M, p).shape[0]

def analyze_b4b_exact(R_mat, p=7):
    G = rref_null(R_mat, p)
    if G.shape[0] != 4: return None
    dims = [3, 4]; G_curr = G; Gs = {2: G}
    R_t = R_mat.reshape(5, 3, 3)
    for L in range(2, 6):
        gL = G_curr.shape[0]
        if gL == 0: dims.append(0); continue
        G_res = G_curr.reshape(gL, 3**(L-1), 3)
        M = np.einsum('jua,rab->urjb', G_res, R_t) % p
        M = M.reshape(3**(L-1)*5, gL*3)
        M = M[np.any(M != 0, axis=1)]
        null_X = rref_null(M, p)
        g_next = null_X.shape[0]; dims.append(g_next)
        if g_next == 0: G_curr = np.zeros((0, 3**(L+1)), dtype=np.int64)
        else:
            X = null_X.reshape(g_next, gL, 3)
            G_curr = np.einsum('kjb,jua->kuab', X, G_res) % p
            G_curr = G_curr.reshape(g_next, 3**(L+1))
        Gs[L+1] = G_curr
    if dims[2] != 4 or dims[3] != 3 or dims[4] == 0 or dims[5] != 0:
        return None
    # Check cFirst(z) bijectivity on G3:
    G3 = Gs[3]
    G3_l = G3.reshape(4, 3, 9)
    z_good = None
    for z in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(1,2,3),(1,3,2)]:
        zv = np.array(z, dtype=np.int64) % p
        C = np.einsum('a,kab->kb', zv, G3_l) % p
        if rank_fp(C.T, p) == 4:
            z_good = zv; break
    if z_good is None:
        return ("BothSing_L", dims)
    # Build rho_a (4x4 matrices on A_2 in basis dual to C_full = cFirst(z)(G3))!
    C_full = np.einsum('a,kab->kb', z_good, G3_l) % p  # (4, 9), basis of K
    piv_cols = []
    sub = np.zeros((4, 0), dtype=np.int64)
    for col in range(9):
        cand = np.hstack([sub, C_full[:, col:col+1]])
        if rank_fp(cand, p) > len(piv_cols):
            piv_cols.append(col); sub = cand
            if len(piv_cols) == 4: break
    aug = np.hstack([sub, np.eye(4, dtype=np.int64)]) % p
    for i in range(4):
        piv = i + int(np.nonzero(aug[i:, i])[0][0])
        if piv != i: aug[[i, piv]] = aug[[piv, i]]
        inv = pow(int(aug[i, i]), p - 2, p)
        aug[i] = (aug[i] * inv) % p
        for j in range(4):
            if j != i and aug[j, i] != 0:
                aug[j] = (aug[j] - aug[j, i] * aug[i]) % p
    sub_inv = aug[:, 4:]
    # Also compute K2 = perp(cFirst(z)^2 (G4)) and K3 = perp(cFirst(z)^3 (G5)) in this basis!
    G4 = Gs[4].reshape(dims[3], 3, 3, 9)
    C4 = np.einsum('a,b,kabm->km', z_good, z_good, G4) % p  # (g4, 9)
    # Express C4 in basis C_full: C4_coords = C4[:, piv_cols] @ sub_inv  (g4, 4)
    C4_coords = (C4[:, piv_cols] @ sub_inv) % p
    K2 = rref_null(C4_coords, p)  # (1, 4)
    G5 = Gs[5].reshape(dims[4], 3, 3, 3, 9)
    C5 = np.einsum('a,b,c,kabcm->km', z_good, z_good, z_good, G5) % p
    C5_coords = (C5[:, piv_cols] @ sub_inv) % p
    K3 = rref_null(C5_coords, p)  # (4 - g5, 4)
    # Build rho_a: (rho_a^*)(C_full[k]) = G3_r[k, :, a] -> M_a = (G3_r[:, piv_cols, a] @ sub_inv)^T
    G3_r = G3.reshape(4, 9, 3)
    Ms = [((G3_r[:, piv_cols, a] @ sub_inv) % p).T % p for a in range(3)]
    # Compute W = K2 + sum rho_a(K2):
    W_vecs = list(K2) + [(Ms[a] @ v) % p for a in range(3) for v in K2]
    W_mat = np.array(W_vecs, dtype=np.int64) % p
    dimW = rank_fp(W_mat.T, p)
    # Check if rho_a(W) <= K3:
    rhoW_vecs = list(K3) + [(Ms[a] @ v) % p for a in range(3) for v in W_vecs]
    dim_K3_rhoW = rank_fp(np.array(rhoW_vecs, dtype=np.int64).T % p, p)
    # Compute rho_z = sum z_a M_a and check its action on A_2/K3 (eigenvalues / nilpotency)!
    Mz = sum((int(z_good[a]) * Ms[a]) for a in range(3)) % p
    # Check if Mz^4 == 0:
    Mz2 = (Mz @ Mz) % p; Mz4 = (Mz2 @ Mz2) % p
    mz_nilp = int(np.all(Mz4 == 0))
    return ("BIJ", dims, K2.shape[0], dimW, K3.shape[0], dim_K3_rhoW, mz_nilp)

print("=== 1. BRANCH 4B FLAG GEOMETRY DIAGNOSTIC ===", flush=True)
R_k0 = np.array([[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,1,-1,0],[1,0,0,-1,0,0,-1,0,0]], dtype=np.int64) % 7
R_ucol = np.array([[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,1,0],[1,0,0,1,0,0,1,0,0]], dtype=np.int64) % 7
print("  K_0:", analyze_b4b_exact(R_k0, 7), flush=True)
print("  ucol0:", analyze_b4b_exact(R_ucol, 7), flush=True)

rng = random.Random(999)
stats = {}
t0 = time.time()
while time.time() - t0 < 5.0:
    M = np.zeros((5, 9), dtype=np.int64)
    forb_idx = rng.sample(range(9), 3)
    for r, idx in enumerate(forb_idx): M[r, idx] = 1
    rem = [i for i in range(9) if i not in forb_idx]
    for r in [3, 4]:
        for c in rng.sample(rem, rng.choice([1, 2, 3])):
            M[r, c] = rng.randint(1, 6)
    out = analyze_b4b_exact(M, 7)
    if out is not None:
        key = (out[0], tuple(out[1])) + (out[2:] if out[0] == "BIJ" else ())
        stats[key] = stats.get(key, 0) + 1
print("  Observed (4,4,3,g5>=1,0) flag stats (tag, dims, dimK2, dimW, dimK3, dim(K3+rhoW), Mz^4=0):", flush=True)
for k, v in sorted(stats.items(), key=lambda x: -x[1]):
    print(f"    {k}: {v}", flush=True)

print("\n=== 2. INSPECT d=3 (CUTOFF 5) & d=5 (CUTOFF 7) 2D PERIODIC TORUS WITNESSES ===", flush=True)
def inspect_2d_per(name, d, H, V, target_L):
    # Enumerate valid length-target_L H-cycles
    cycles = []
    def dfs(path):
        if len(path) == target_L:
            if (H[path[-1]] >> path[0]) & 1:
                cycles.append(tuple(path))
            return
        m = H[path[-1]]
        for b in range(d):
            if (m >> b) & 1:
                path.append(b); dfs(path); path.pop()
    for a in range(d): dfs([a])
    # Also check vertical cycles of length target_L!
    vcycles = []
    def dfsv(path):
        if len(path) == target_L:
            if (V[path[-1]] >> path[0]) & 1:
                vcycles.append(tuple(path))
            return
        m = V[path[-1]]
        for b in range(d):
            if (m >> b) & 1:
                path.append(b); dfsv(path); path.pop()
    for a in range(d): dfsv([a])
    # Check 2x2..6x6 tilings and open infinite (is there a 1xP or Px1 or 2x2 periodic tiling? YES, 2x2 periodic tiles ALL even open!)
    print(f"  {name} (d={d}, L={target_L}): H-cycles={len(cycles)}, V-cycles={len(vcycles)}", flush=True)
    # Build transfer adjacency on min(H, V) cycles!
    if len(cycles) <= 200:
        n = len(cycles)
        M = np.zeros((n, n), dtype=np.int64)
        for i, r1 in enumerate(cycles):
            for j, r2 in enumerate(cycles):
                if all((V[r1[c]] >> r2[c]) & 1 for c in range(target_L)):
                    M[i, j] = 1
        Mp = np.linalg.matrix_power(M, target_L)
        tr = int(np.trace(Mp))
        print(f"    H-row transfer graph: n={n}, edges={int(M.sum())}, trace(M^{target_L})={tr}", flush=True)
        # Check if M is even NILPOTENT or what max path/cycle length is!
        for k in range(1, target_L + 1):
            tk = int(np.trace(np.linalg.matrix_power(M, k)))
            if tk > 0:
                print(f"      trace(M^{k}) = {tk}", flush=True)
    # Print explicit periodic tilings for L = 2 .. target_L - 1!
    for L in range(2, target_L):
        # Quick backtrack for L x L
        grid = [[0]*L for _ in range(L)]
        def solve(r, c):
            if r == L: return True
            nr, nc = (r+1, 0) if c+1 == L else (r, c+1)
            for a in range(d):
                if c > 0 and not ((H[grid[r][c-1]] >> a) & 1): continue
                if c == L-1 and not ((H[a] >> grid[r][0]) & 1): continue
                if r > 0 and not ((V[grid[r-1][c]] >> a) & 1): continue
                if r == L-1 and not ((V[a] >> grid[0][c]) & 1): continue
                grid[r][c] = a
                if solve(nr, nc): return True
            return False
        ok = solve(0, 0)
        print(f"    {L}x{L} periodic: {ok} -> {grid if ok and L <= 6 else ''}", flush=True)

inspect_2d_per("d3_per5", 3, [7, 5, 2], [6, 6, 1], 5)
inspect_2d_per("d5_per7", 5, [20, 26, 1, 17, 7], [30, 21, 3, 2, 8], 7)
print(f"\nDONE in {time.time()-T0:.1f}s", flush=True)
