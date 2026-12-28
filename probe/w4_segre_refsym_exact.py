"""
Wave 4 Exact Diagnostic for Reflection-Symmetric Qutrits (r=6, r=5, r=4) & General-d Sharpness.
Tests:
  1. Exhaustive / targeted check of r=6 (dim K = 3) with g_3 = 2: what are ALL possible (g_3, g_4, g_5)?
  2. Targeted check of r=5 (dim K = 4) with (g_3 = 3, g_4 = 2) or (g_3 = 4, bijective L_z):
     can ANY reflection-symmetric r=5 ever have g_5 >= 1 and g_6 = 0?!
  3. Find ultra-clean {-1, 0, 1} PSD reflection-symmetric witnesses over Q:
     - r=5 open L=5 ([4, 3, 1, 0])
     - r=4 periodic L=5 ([5, 1, 6, 0, 6, 0])
  4. Test a general-d reflection-symmetric rank-(2d-1) FRUSTRATED family!
"""
import time, random
import numpy as np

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
            idx = r + 1 + nz_rows
            A[idx] = (A[idx] - np.outer(col[nz_rows], A[r])) % p
        r += 1
        if r == m: break
    return r

def hilbert_1d_open_mod(K_basis, d, p, max_L=8, cap=25):
    k = K_basis.shape[0]
    if k == 0: return [0] * (max_L - 1)
    R = nullspace_mod(K_basis, p)
    r = R.shape[0]
    P = (K_basis % p).astype(np.int64, copy=True)
    R3 = R.reshape(r, d, d)
    g_prev, g_curr = d, k
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        if g_curr > cap: dims.append(-1); break
        P3 = P.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P = P_next
        dims.append(g_curr)
    return dims

def sym_antisym_bases(d, p):
    sym_vecs, anti_vecs = [], []
    for i in range(d):
        v = np.zeros(d * d, dtype=np.int64); v[i * d + i] = 1
        sym_vecs.append(v)
        for j in range(i + 1, d):
            vs = np.zeros(d * d, dtype=np.int64); vs[i * d + j] = 1; vs[j * d + i] = 1
            sym_vecs.append(vs)
            va = np.zeros(d * d, dtype=np.int64); va[i * d + j] = 1; va[j * d + i] = p - 1
            anti_vecs.append(va)
    return np.array(sym_vecs, dtype=np.int64), np.array(anti_vecs, dtype=np.int64)

rng = random.Random(777)
t0 = time.time()

# 1. Check ALL Hilbert profiles (g_2, g_3, g_4, g_5, g_6) for reflection-symmetric d=3 over F_3!
print("=== 1. ALL OBSERVED HILBERT PROFILES OVER F_3 (3000 samples each) ===", flush=True)
p = 3
S_bas, A_bas = sym_antisym_bases(3, p)
for (kp, km) in [(2,1), (1,2), (3,1), (2,2)]:
    Km = A_bas[:km]
    profs = {}
    for _ in range(600):
        while True:
            C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
            if rank_mod(C, p) == kp: break
        K = np.vstack([(C @ S_bas) % p, Km])
        od = tuple(hilbert_1d_open_mod(K, 3, p, max_L=7, cap=20))
        profs[od] = profs.get(od, 0) + 1
    print(f"  (k+={kp}, k-={km}, r={9-kp-km}):", flush=True)
    for prof, cnt in sorted(profs.items(), key=lambda x: -x[1])[:12]:
        print(f"    {prof}: {cnt}", flush=True)
    # Check if ANY profile has (3,2,1,0) or (4,3,2,1,0) or (4,4,3,2,1,0):
    suspect = [pr for pr in profs if (kp+km==3 and len(pr)>=4 and pr[2]>0 and pr[3]==0) or (kp+km==4 and len(pr)>=5 and pr[3]>0 and pr[4]==0)]
    print(f"    Suspect high-cutoff profiles: {suspect}", flush=True)

# 2. Search specifically for reflection-symmetric (2,1) with g_3 = 2 and (3,1)/(2,2) with g_3=3, g_4=2 or g_3=4!
print("\n=== 2. TARGETING g_3=2 (r=6) AND (g_3=3,g_4=2) / g_3=4 (r=5) ===", flush=True)
for (kp, km) in [(2,1), (3,1), (2,2)]:
    Km = A_bas[:km]
    hits = {}
    for _ in range(800):
        while True:
            C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
            if rank_mod(C, p) == kp: break
        K = np.vstack([(C @ S_bas) % p, Km])
        od = tuple(hilbert_1d_open_mod(K, 3, p, max_L=7, cap=20))
        if (kp+km==3 and od[1] == 2) or (kp+km==4 and ((od[1]==3 and od[2]==2) or od[1]==4)):
            hits[od] = hits.get(od, 0) + 1
    print(f"  Targeted (k+={kp}, k-={km}): {sorted(hits.items(), key=lambda x: -x[1])}", flush=True)

# 3. Search for super-clean {-1, 0, 1} reflection-symmetric r=5 L=5 witness over Q (p=1000003)!
print("\n=== 3. CLEAN {-1,0,1} WITNESSES OVER Q ===", flush=True)
pq = 1000003
Sq, Aq = sym_antisym_bases(3, pq)
# Test sparse symmetric bases with entries in {-1, 0, 1}!
# Try (k+=2, k-=2): K_- = span{e0^e1, e0^e2}, pick 2 sparse symmetric matrices!
# Even simpler: try K_+ = span{S1, S2} with 1 or 2 nonzeros in sym basis [00, 01+10, 02+20, 11, 12+21, 22]!
found_r5 = []
for _ in range(500):
    C = np.array([[rng.choice([-1, 0, 0, 0, 1]) for _ in range(6)] for _ in range(2)], dtype=np.int64)
    if rank_mod(C % pq, pq) < 2: continue
    K = np.vstack([(C @ Sq) % pq, Aq[:2]])
    od = hilbert_1d_open_mod(K, 3, pq, max_L=6, cap=15)
    if od[:4] == [4, 3, 1, 0]:
        nnz = int(np.count_nonzero(C))
        found_r5.append((nnz, C.tolist(), od))
found_r5.sort()
print(f"  Clean (2,2) r=5 open L=5 witnesses (top 5 by nnz): {found_r5[:5]}", flush=True)

# Also find clean (3,1) r=5 open L=5!
found_31 = []
for _ in range(500):
    C = np.array([[rng.choice([-1, 0, 0, 0, 0, 1]) for _ in range(6)] for _ in range(3)], dtype=np.int64)
    if rank_mod(C % pq, pq) < 3: continue
    K = np.vstack([(C @ Sq) % pq, Aq[:1]])
    od = hilbert_1d_open_mod(K, 3, pq, max_L=6, cap=15)
    if od[:4] == [4, 3, 1, 0]:
        nnz = int(np.count_nonzero(C))
        found_31.append((nnz, C.tolist(), od))
found_31.sort()
print(f"  Clean (3,1) r=5 open L=5 witnesses (top 5 by nnz): {found_31[:5]}", flush=True)

# 4. Test general-d reflection-symmetric rank (2d-1) FRUSTRATED family!
# Idea: What if R consists of (2d-1) symmetric/antisymmetric relations?
# Try antiDiagOp EXCEPT we flip one relation or check what d=2,3,4,5 rank-(2d-1) frustrated ref-sym looks like!
# Wait: for d=3, our clean (2,2) witness has r=5 = 2*3 - 1 and is FRUSTRATED at L=5!
# What about diagonal reflection-symmetric? No, diagonal reflection-symmetric has symmetric graph (undirected graph):
# an undirected graph with ANY edge (u, v) has u-v-u-v cycle => ALWAYS FF!!
# Only an EMPTY graph (0 edges, r = d^2) is frustrated for diagonal reflection-symmetric!
# So a frustrated reflection-symmetric witness at r = 2d - 1 MUST be genuinely quantum (non-diagonal)!
# Wait: check K_+ = { symmetric matrices with zero diagonal and ... }?
# Wait: in antiDiagOp(d), R = { sum_{i+j=s} e_i (x) e_j = 0 for s=0..2d-2 } (rank 2d-1, ALL symmetric!).
# What is hilbert_1d_open of antiDiagOp(d) for d = 2, 3, 4, 5?!
print("\n=== 4. HILBERT SERIES OF antiDiagOp(d) FOR d = 2, 3, 4, 5 ===", flush=True)
for d in [2, 3, 4, 5]:
    R = np.zeros((2*d - 1, d*d), dtype=np.int64)
    for i in range(d):
        for j in range(d):
            R[i + j, i*d + j] = 1
    K = nullspace_mod(R, pq)
    od = hilbert_1d_open_mod(K, d, pq, max_L=7, cap=30)
    print(f"  antiDiagOp(d={d}): r={2*d-1}, dimK={K.shape[0]}, G_2..G_7={od}", flush=True)

# Check if adding a sign (-1)^i to anti-diagonals (making some relations antisymmetric!) makes it frustrated!
# Wait: for d=3, R has 5 relations: s=0 (|00>), s=4 (|22>), s=1 (|01>+|10> or |01>-|10>), s=2, s=3...
# Test alternating signs: for s odd take antisym, for s even take sym? No, check rank-(2d-1) with NO rank-1 AND frustrated!
# Wait: what about symmetric + antisymmetric split of anti-diagonals?!
for d in [2, 3, 4, 5]:
    # Try: R_s = sum_{i+j=s} (-1)^i |i,j> ? Wait: is that ref-sym?
    # For s even: (-1)^i = (-1)^j (symmetric!). For s odd: (-1)^i = -(-1)^j (antisymmetric!)!!
    # OMG!! CHECK THAT!!
    # If r_s(i, j) = (-1)^i * delta_{i+j, s}:
    #   swap (i,j) -> (j,i): (-1)^j = (-1)^{s - i} = (-1)^s * (-1)^i!
    #   SO EVERY SINGLE r_s IS AN EIGENVECTOR OF SWAP S (sym if s even, antisym if s odd)!!
    #   SO h = sum |r_s><r_s| IS 100% SPATIAL-REFLECTION-SYMMETRIC!!
    #   AND sum_{i+j=s} (-1)^i u_i v_j = 0 is STILL U(-X) * V(X) = 0 => NO RANK-1 STATE!!
    R = np.zeros((2*d - 1, d*d), dtype=np.int64)
    for i in range(d):
        for j in range(d):
            R[i + j, i*d + j] = (1 if i % 2 == 0 else pq - 1)
    K = nullspace_mod(R, pq)
    od = hilbert_1d_open_mod(K, d, pq, max_L=8, cap=30)
    print(f"  altAntiDiagOp(d={d}): r={2*d-1}, dimK={K.shape[0]}, G_2..G_8={od}", flush=True)

print(f"\nElapsed: {time.time()-t0:.1f}s", flush=True)
