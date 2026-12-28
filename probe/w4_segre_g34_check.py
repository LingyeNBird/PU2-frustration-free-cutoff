"""
3-second check on reflection-symmetric qutrit r=5 (dim K = 4) with g_3 = 4:
1. Check ALL (k+=3,k-=1) and (k+=2,k-=2) over F_3 that have g_3 = 4:
   what are their (g_4, g_5), do they have rank-1 matrices in K, and are they BothSing3 or bijective L_z?
2. Also check in the bijective-L_z Hessenberg (4,4,3,1) parameterization whether ANY reflection-symmetric K exists!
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

def has_rank1_over_Fp(K, p):
    # Check if any nonzero linear comb of rows of K (4 x 9) is a rank-1 3x3 matrix
    R = nullspace_mod(K, p) # 5 x 9
    # Enumerate projective u, v in P^2(F_p)
    pts = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                v = (a, b, c)
                if v == (0,0,0): continue
                for x in v:
                    if x != 0:
                        if x == 1: pts.append(np.array(v, dtype=np.int64))
                        break
    for u in pts:
        for v in pts:
            uv = np.outer(u, v).reshape(9)
            if np.all((R @ uv) % p == 0):
                return True
    return False

def hilbert_open(K, p, max_L=6):
    R = nullspace_mod(K, p)
    r = R.shape[0]
    P = (K % p).astype(np.int64, copy=True)
    R3 = R.reshape(r, 3, 3)
    g_prev, g_curr = 3, K.shape[0]
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        P3 = P.reshape(g_curr, g_prev, 3)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * 3) % p
        P = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P.shape[0]
        dims.append(g_curr)
    return tuple(dims), P

# Exhaustively check ALL (k+=2, k-=2) over F_3 with fixed K_- = span{e0^e2, e1^e2} (only [6,2]_3 = 1210 subspaces!)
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
    [0,0,1, 0,0,0, 2,0,0],
    [0,0,0, 0,0,1, 0,2,0],
    [0,1,0, 2,0,0, 0,0,0],
], dtype=np.int64)

# Enumerate ALL 2D subspaces of F_3^6 (RREF)
def all_2d_subspaces(n, p):
    res = []
    for p1 in range(n):
        for p2 in range(p1 + 1, n):
            # Free cols in row 0: > p1 and != p2; in row 1: > p2
            f0 = [c for c in range(p1 + 1, n) if c != p2]
            f1 = [c for c in range(p2 + 1, n)]
            import itertools
            for v0 in itertools.product(range(p), repeat=len(f0)):
                for v1 in itertools.product(range(p), repeat=len(f1)):
                    M = np.zeros((2, n), dtype=np.int64)
                    M[0, p1] = 1; M[1, p2] = 1
                    for idx, c in enumerate(f0): M[0, c] = v0[idx]
                    for idx, c in enumerate(f1): M[1, c] = v1[idx]
                    res.append(M)
    return res

subs2 = all_2d_subspaces(6, 3)
print(f"Total [6,2]_3 subspaces: {len(subs2)}", flush=True)
Km2 = A_bas[:2] # span{e0^e2, e1^e2}
stats_22 = {}
no_rk1_22 = {}
for C in subs2:
    K = np.vstack([(C @ S_bas) % p, Km2])
    dims, _ = hilbert_open(K, p, max_L=6)
    stats_22[dims] = stats_22.get(dims, 0) + 1
    if dims[1] >= 4 or (dims[1] == 3 and dims[2] >= 2):
        rk1 = has_rank1_over_Fp(K, p)
        if not rk1:
            no_rk1_22[dims] = no_rk1_22.get(dims, 0) + 1
print("EXHAUSTIVE (2,2) over F_3:", sorted(stats_22.items(), key=lambda x: -x[1]))
print("EXHAUSTIVE (2,2) NO-rk1-over-F_3 with g3>=4 or (g3=3,g4>=2):", no_rk1_22)

# Also check ALL 3D subspaces of F_3^6 for (3,1) with fixed K_- = span{e0^e1}!
# [6,3]_3 = 33880 — check a random sample of 5000 AND check rank-1!
rng = random.Random(42)
Km1 = A_bas[2:3]
stats_31 = {}
no_rk1_31 = {}
for _ in range(4000):
    while True:
        C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(3)], dtype=np.int64)
        if rank_mod(C, p) == 3: break
    K = np.vstack([(C @ S_bas) % p, Km1])
    dims, _ = hilbert_open(K, p, max_L=6)
    stats_31[dims] = stats_31.get(dims, 0) + 1
    if dims[1] >= 4:
        rk1 = has_rank1_over_Fp(K, p)
        if not rk1:
            no_rk1_31[dims] = no_rk1_31.get(dims, 0) + 1
print("4000 random (3,1) over F_3:", sorted(stats_31.items(), key=lambda x: -x[1])[:12])
print("4000 random (3,1) NO-rk1-over-F_3 with g3>=4:", no_rk1_31)
