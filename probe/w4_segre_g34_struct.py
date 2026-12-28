"""
3-second check: WHY can no reflection-symmetric qutrit r=5 (dim K = 4) have g_3 = 4, g_4 <= 3?
Check what ALL 4D subspaces K = K^T (split (3,1) and (2,2)) with g_3 = 4 look like,
and check whether g_3 = 4 forces a specific structure on K (e.g. a 2D invariant subspace or dim(sliceSpanL3) <= 3 or rank-1 or algebra structure)!
"""
import random, numpy as np

def nullspace_mod(A, p):
    A = (A % p).astype(np.int64, copy=True)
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
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            A[nz_rows] = (A[nz_rows] - np.outer(col[nz_rows], A[r])) % p
        pivs.append(c); r += 1
        if r == m: break
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    if not free: return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rank_mod(A, p):
    A = (A % p).astype(np.int64, copy=True)
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[r+1:, c]
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            A[r+1+nz_rows] = (A[r+1+nz_rows] - np.outer(col[nz_rows], A[r])) % p
        r += 1
        if r == m: break
    return r

# Given K (4x9), check if there exists z in F_p^3 with L_z : A_2 -> A_3 bijective, AND compute dims,
# AND check if K has a 2D subspace S <= F_p^3 with dim(K \cap (S x S)) >= 2,
# AND check the eigenvalues/Jordan form of rho(a)!
def analyze_K(K, p):
    R = nullspace_mod(K, p)
    R3 = R.reshape(5, 3, 3)
    # Compute G_3 in basis of K x F_p^3 -> 12 vars, 15 eqs:
    K3 = K.reshape(4, 3, 3)
    M = np.einsum('txy,abx->btay', R3, K3).reshape(15, 12) % p
    G3_coeff = nullspace_mod(M, p) # g3 x 12 (coords in K x e_c)
    g3 = G3_coeff.shape[0]
    # Reconstruct G3 tensors: g3 x 3 x 3 x 3
    G3 = np.einsum('ga c, aij -> gijc', G3_coeff.reshape(g3, 4, 3), K3) % p
    # Check if there exists z with cFirst(z) injective on G3:
    bij_z = None
    for z0 in range(p):
        for z1 in range(p):
            for z2 in range(p):
                if (z0,z1,z2) == (0,0,0): continue
                z = np.array([z0, z1, z2], dtype=np.int64)
                # cFirst(z)(G3): g3 x 9
                C = np.einsum('i,gijk->gjk', z, G3).reshape(g3, 9) % p
                if rank_mod(C, p) == g3:
                    bij_z = z
                    break
            if bij_z is not None: break
        if bij_z is not None: break
    # Check dim of left-slice span of G3 inside K:
    slL = G3.transpose(0, 3, 1, 2).reshape(g3 * 3, 9) % p
    dim_slL = rank_mod(slL, p)
    return g3, bij_z is not None, dim_slL

# Wait: check ALL 3D subspaces of Sym^2(C^3) with K_- = span{e0^e1}, using SymPy-free fast check over F_3
# Specifically, for (2,2) and (3,1) with g3=4 AND NO rank-1 over F_3: check whether bij_z exists and what dim_slL is!
p = 3
S_bas = np.array([
    [1,0,0, 0,0,0, 0,0,0],
    [0,1,0, 1,0,0, 0,0,0],
    [0,0,1, 0,0,0, 1,0,0],
    [0,0,0, 0,1,0, 0,0,0],
    [0,0,0, 0,0,1, 0,1,0],
    [0,0,0, 0,0,0, 0,0,1],
], dtype=np.int64)
A_bas = np.array([
    [0,0,1, 0,0,0, p-1,0,0],
    [0,0,0, 0,0,1, 0,p-1,0],
    [0,1,0, p-1,0,0, 0,0,0],
], dtype=np.int64)

rng = random.Random(99)
for (kp, km) in [(2,2), (3,1)]:
    Km = A_bas[:2] if km == 2 else A_bas[2:3]
    stats = {}
    samples_bij = []
    for _ in range(3000):
        C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
        if rank_mod(C, p) < kp: continue
        K = np.vstack([(C @ S_bas) % p, Km])
        g3, has_bij, dim_slL = analyze_K(K, p)
        if g3 == 4:
            key = (has_bij, dim_slL)
            stats[key] = stats.get(key, 0) + 1
            if has_bij and len(samples_bij) < 3:
                samples_bij.append(K)
    print(f"({kp},{km}) g3=4 stats (has_bij_z, dim_slL): {stats}")
    for idx, K in enumerate(samples_bij):
        # Print the 4 basis matrices of K (3x3)
        Kc = np.where(K == 2, -1, K).reshape(4, 3, 3)
        # Check rank of each basis matrix and check if K is closed under commutator or Jordan product or has a common eigen/nilpotent!
        # Also check rank-1 over F_9 (complex!) by checking if det(x0 K0 + x1 K1 + x2 K2 + x3 K3) has a singular point or check minors!
        print(f"  Sample {idx} ({kp},{km}) K basis:")
        for m in Kc:
            print("   ", m.tolist())
