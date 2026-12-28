"""
8-second diagnostic:
1. Targeted search over F_3, F_5, F_7 for ANY reflection-symmetric qutrit r=5 (dim K = 4)
   with g_3 = 4 and g_4 <= 3 (in (3,1) or (2,2)).
2. Inspect the 405 (2,2) and 35 (3,1) NO-rank-1 subspaces with g_3 = 4 over F_3:
   check if they have rank-1 over C (quadratic extension) or if they are ALL dim-4 TI-MPS!
"""
import random, time, numpy as np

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

def hilbert_open(K, p, max_L=6):
    R = nullspace_mod(K, p)
    r = R.shape[0]
    P = (K % p).astype(np.int64, copy=True)
    R3 = R.reshape(r, 3, 3)
    g_prev, g_curr = 3, K.shape[0]
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        if g_curr > 15: dims.append(-1); break
        P3 = P.reshape(g_curr, g_prev, 3)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * 3) % p
        P = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P.shape[0]
        dims.append(g_curr)
    return tuple(dims)

def sym_anti(p):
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
    return S_bas, A_bas

rng = random.Random(12345)
t0 = time.time()
for p in [3, 5, 7]:
    S_bas, A_bas = sym_anti(p)
    for (kp, km) in [(3, 1), (2, 2)]:
        Km = A_bas[2:3] if km == 1 else A_bas[:2]
        # SA searching for g_3 == 4 and g_4 <= 3!
        found = []
        g34_profs = {}
        for restart in range(25):
            while True:
                C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
                if rank_mod(C, p) == kp: break
            K = np.vstack([(C @ S_bas) % p, Km])
            dims = hilbert_open(K, p, max_L=6)
            def score(d):
                # Want d[1]==4 and d[2] in {1,2,3}
                if d[1] == 4:
                    if d[2] in (1, 2, 3): return 100 - d[2]
                    return 50 - d[2]
                return 20 - abs(d[1] - 4) * 5
            sc = score(dims)
            for step in range(250):
                C2 = C.copy()
                i = rng.randrange(kp); j = rng.randrange(6)
                C2[i, j] = rng.randrange(p)
                if rank_mod(C2, p) < kp: continue
                K2 = np.vstack([(C2 @ S_bas) % p, Km])
                d2 = hilbert_open(K2, p, max_L=6)
                if d2[1] == 4:
                    g34_profs[d2] = g34_profs.get(d2, 0) + 1
                    if d2[2] <= 3:
                        found.append((d2, C2.tolist()))
                sc2 = score(d2)
                if sc2 >= sc or rng.random() < 0.08:
                    C, dims, sc = C2, d2, sc2
        print(f"p={p} ({kp},{km}): g3=4 profs={g34_profs} | found(g4<=3)={len(found)}", flush=True)
        if found:
            print("  SAMPLE:", found[0], flush=True)

# Also inspect 10 examples of (2,2) and (3,1) over F_3 with NO-rk1-over-F_3 and (4,4,4,4,4)!
# Check over C (numeric SVD / algebraic check) if they have a rank-1 matrix over C!
S_bas, A_bas = sym_anti(3)
print("\n=== Checking (2,2) and (3,1) (4,4,4,4,4) examples ===", flush=True)
for (kp, km) in [(2,2), (3,1)]:
    Km = A_bas[:2] if km == 2 else A_bas[2:3]
    ex = 0
    for _ in range(3000):
        C = np.array([[rng.randrange(3) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
        if rank_mod(C, 3) < kp: continue
        K = np.vstack([(C @ S_bas) % 3, Km])
        d = hilbert_open(K, 3, max_L=6)
        if d == (4, 4, 4, 4, 4):
            # Check if any linear comb of K has rank 1 over F_3
            # Also print C (centered in {-1,0,1})!
            Cc = np.where(C == 2, -1, C)
            if ex < 3:
                print(f"  ({kp},{km}) C={Cc.tolist()}", flush=True)
                ex += 1
print(f"Done in {time.time()-t0:.1f}s")
