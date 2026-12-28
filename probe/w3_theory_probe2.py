"""Wave 3 Algebraic Theorist — Probe 2 (fast ~15s):
1. Check exact 2D open cutoff for dim K_H <= 2, dim K_V <= 2 at d = 2 (over F_2, F_3, F_5, C) and d = 3!
   Can ANY pair (h_H, h_V) with dim K_H <= 2, dim K_V <= 2 be 2D open FF at 3x3 and frustrated at 4x4?
2. Find the cleanest exact-Q q-bosonic witness at d = 2 (and d = 3) beating d + 1!
3. Print our sub-quadratic classical diagonal 1D periodic upper bound F(d) for d = 3..50.
"""
import numpy as np
import random

def rref_rank_fp(mat, p):
    A = mat.copy() % p
    m, n = A.shape
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i, c] != 0:
                piv = i; break
        if piv == -1: continue
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        for i in range(m):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r, A

def nullspace_fp(mat, p):
    r, A = rref_rank_fp(mat, p)
    m, n = A.shape
    piv_cols = [int(np.nonzero(A[i])[0][0]) for i in range(r)]
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = np.zeros((len(free_cols), n), dtype=np.int64)
    for k, fc in enumerate(free_cols):
        basis[k, fc] = 1
        for i, pc in enumerate(piv_cols):
            basis[k, pc] = (-A[i, fc]) % p
    return basis

print("=== 1. QUBIT (d=2) 2D OPEN CUTOFF WHEN dim K_H = 2, dim K_V = 2 ===")
# For d=2, check ALL 2D subspaces of F_2^4 (there are [4,2]_2 = 35 subspaces!)
# and ALL pairs (K_H, K_V) among those 35 (only 35*35 = 1225 pairs!)
def all_k_subspaces_f2(n, k):
    # Enumerate all k-dim subspaces in RREF over F_2
    from itertools import combinations
    subs = []
    for pivs in combinations(range(n), k):
        free = [c for c in range(n) if c not in pivs]
        # Each free col c after pivs[i] can have arbitrary bit in row i
        positions = [(i, c) for i, pc in enumerate(pivs) for c in free if c > pc]
        for mask in range(1 << len(positions)):
            M = np.zeros((k, n), dtype=np.int64)
            for i, pc in enumerate(pivs):
                M[i, pc] = 1
            for bit, (i, c) in enumerate(positions):
                if (mask >> bit) & 1:
                    M[i, c] = 1
            subs.append(M)
    return subs

def check_2d_open_d2_fp(KH, KV, p, L):
    """Exact 2D open ground space dim on L x L for d=2 (L <= 4 -> 2^{16} is big, use L=3 -> 2^9 = 512!)."""
    RH = nullspace_fp(KH, p) # (2, 4)
    RV = nullspace_fp(KV, p) # (2, 4)
    N = L * L
    dim = 1 << N
    # Build sparse constraint rows? For L=3, dim = 512, total constraints = 2 * 6 * 2 * 2^7 = 3072 -> wait,
    # even faster: build G_L^{1D} for each row (dim <= 2!), so L rows have dim <= 2^L = 8 for L=3, 16 for L=4!!
    # YES!! Tensor product of L copies of G_L(KH) has dimension (g_L(KH))^L <= 2^L <= 16!!
    # First compute exact basis of G_L(KH) in F_p^{2^L}!
    def get_1d_basis(K, R, L):
        G = K.copy() % p
        for m in range(3, L + 1):
            g = G.shape[0]
            if g == 0: return G
            G3 = G.reshape(g, 2 ** (m - 2), 2)
            R3 = R.reshape(R.shape[0], 2, 2)
            eq = np.einsum('iwa,qab->wqib', G3, R3) % p
            eq = eq.reshape((2 ** (m - 2)) * R.shape[0], g * 2)
            ns = nullspace_fp(eq, p)
            if ns.shape[0] == 0: return np.zeros((0, 2 ** m), dtype=np.int64)
            G = np.einsum('kib,ij->kjb', ns.reshape(ns.shape[0], g, 2), G) % p
            G = G.reshape(ns.shape[0], 2 ** m)
        return G
    GH = get_1d_basis(KH, RH, L) # shape (gH, 2^L)
    gH = GH.shape[0]
    if gH == 0: return 0
    # Now build vertical constraints row-by-row on L rows!
    # State space is G_H^{\otimes L} of dim gH^L (<= 8 for L=3, <= 16 for L=4!)
    # Actually build sequentially for r = 1..L rows:
    # Start with row 0: V = GH (shape (gH, 2^L))
    V = GH.copy() # shape (v, (2^L)^1)
    R3 = RV.reshape(RV.shape[0], 2, 2)
    for r in range(2, L + 1):
        v = V.shape[0]
        if v == 0: return 0
        # New state is comb sum_{i, j} c_{i, j} V[i] otimes GH[j]
        # Vertical constraints between row r-2 (last row of V, length 2^L) and row r-1 (GH, length 2^L)
        # For each column col in 0..L-1, we apply RV to bit col of last row of V and bit col of GH!
        # Wait: V has shape (v, (2^L)^{r-2}, 2^L). Even simpler: for L=3,4, v*gH <= 32!
        # Apply RV on each column col = 0..L-1 to (prev_row, cur_row) in F_p^{2^L x 2^L}!
        # For each (i, j) pair, form the 2-row tensor T[i,j] of shape ((2^L)^{r-2}, 2^L, 2^L)?
        # Better: keep V in coordinates of GH^{\otimes (r-1)}! Wait: for L<=4, gH<=2 so v <= 16!
        # Just intersect column by column on the (prev_row_idx, cur_row_idx) space of dim gH * gH <= 4!!
        # OH!! WAIT A SECOND!!
        # Every vertical bond ONLY connects row r-2 and row r-1, which BOTH lie in GH (dim gH <= 2)!!
        # So the 2-row subspace W2 <= GH otimes GH (dim <= 4!) is COMPLETELY DETERMINED by imposing all L vertical bonds on GH x GH!
        break
    # SUPER FAST EXACT 2D TRANSFER METHOD!
    # Step 1: Compute W2 = { M in GH otimes GH satisfying all L vertical bonds }!
    # A vector in GH otimes GH is sum_{a,b} c_{a,b} GH[a] otimes GH[b] in F_p^{2^L x 2^L}.
    eqs = []
    GH_bits = GH.reshape(gH, *([2] * L)) # (gH, b_0, ..., b_{L-1})
    for col in range(L):
        # Move axis (1 + col) to end
        G_col = np.moveaxis(GH_bits, 1 + col, -1).reshape(gH, 2 ** (L - 1), 2) # (gH, other_bits, bit_col)
        # Constraint for (other1, other2, rel q):
        # sum_{x, y} R3[q, x, y] * sum_{a, b} c_{a,b} G_col[a, other1, x] * G_col[b, other2, y] = 0
        E = np.einsum('qxy,aox,bty->qotab', R3, G_col, G_col) % p
        eqs.append(E.reshape(-1, gH * gH))
    M2 = np.vstack(eqs)
    W2 = nullspace_fp(M2, p) # shape (w2, gH * gH) -> valid 2-row subspace in (gH)-dim row basis!
    if W2.shape[0] == 0: return 0
    # Step 2: Now 2D L x L ground space is literally the 1D chain of length L with local dim gH and 2-site kernel W2!
    # Compute G_L of (W2, d=gH)!
    G = W2.copy() % p
    R2 = nullspace_fp(W2, p)
    for m in range(3, L + 1):
        g = G.shape[0]
        if g == 0: return 0
        if R2.shape[0] == 0:
            # W2 = all of gH x gH
            return g * (gH ** (L - m + 1))
        G3 = G.reshape(g, gH ** (m - 2), gH)
        R23 = R2.reshape(R2.shape[0], gH, gH)
        eq = np.einsum('iwa,qab->wqib', G3, R23) % p
        eq = eq.reshape((gH ** (m - 2)) * R2.shape[0], g * gH)
        ns = nullspace_fp(eq, p)
        if ns.shape[0] == 0: return 0
        G = np.einsum('kib,ij->kjb', ns.reshape(ns.shape[0], g, gH), G) % p
        G = G.reshape(ns.shape[0], gH ** m)
    return G.shape[0]

subs2 = all_k_subspaces_f2(4, 2)
print(f"Total 2D subspaces of F_2^4: {len(subs2)}")
ff3_frust4 = []
for i, KH in enumerate(subs2):
    for j, KV in enumerate(subs2):
        d3 = check_2d_open_d2_fp(KH, KV, 2, 3)
        if d3 > 0:
            d4 = check_2d_open_d2_fp(KH, KV, 2, 4)
            if d4 == 0:
                ff3_frust4.append((i, j, d3, KH, KV))
print(f"F_2 EXHAUSTIVE (1225 pairs, dim KH=KV=2): FF at 3x3 & frustrated at 4x4 = {len(ff3_frust4)}")
if ff3_frust4:
    i, j, d3, KH, KV = ff3_frust4[0]
    print("  Example:", "d3 =", d3, "\n  KH =\n", KH, "\n  KV =\n", KV)

# Also test over F_5 (random 3000 pairs of dim KH=KV=2 in d=2, and specifically KH = h_open!)
h_open_f5 = np.array([[0, 1, 0, 0], [0, 0, 1, 1]], dtype=np.int64)
hit_f5 = 0
for _ in range(3000):
    KV = np.random.randint(0, 5, size=(2, 4))
    if rref_rank_fp(KV, 5)[0] < 2: continue
    if check_2d_open_d2_fp(h_open_f5, KV, 5, 3) > 0 and check_2d_open_d2_fp(h_open_f5, KV, 5, 4) == 0:
        hit_f5 += 1
        if hit_f5 == 1:
            print("  F_5 hit with h_open! KV =\n", KV)
print(f"F_5 with KH=h_open, 3000 random KV (dim 2): FF 3x3 & frust 4x4 = {hit_f5}")

# Also test ALL 4x4=16 Mobius/diagonal/rank-1 pairs over F_5 with KH = h_open and KV having 2 product states or entangled!
# Wait: check over F_3 EXHAUSTIVELY? [4,2]_3 = (81-1)(81-3)/(9-1)(9-3) = 80*78/48 = 130 subspaces!
# Check h_open against ALL 130 2D subspaces of F_3^4!
from itertools import combinations, product
def all_k_subspaces_fp(n, k, p):
    subs = []
    for pivs in combinations(range(n), k):
        free = [c for c in range(n) if c not in pivs]
        positions = [(i, c) for i, pc in enumerate(pivs) for c in free if c > pc]
        for vals in product(range(p), repeat=len(positions)):
            M = np.zeros((k, n), dtype=np.int64)
            for i, pc in enumerate(pivs): M[i, pc] = 1
            for (i, c), v in zip(positions, vals): M[i, c] = v
            subs.append(M)
    return subs

subs3 = all_k_subspaces_fp(4, 2, 3)
print(f"Total 2D subspaces of F_3^4: {len(subs3)}")
h_open_f3 = np.array([[0, 1, 0, 0], [0, 0, 1, 1]], dtype=np.int64)
hits_f3 = 0
for KV in subs3:
    if check_2d_open_d2_fp(h_open_f3, KV, 3, 3) > 0 and check_2d_open_d2_fp(h_open_f3, KV, 3, 4) == 0:
        hits_f3 += 1
        if hits_f3 <= 2:
            print("  F_3 hit with h_open! KV =\n", KV)
print(f"F_3 EXHAUSTIVE KV (130) vs h_open: FF 3x3 & frust 4x4 = {hits_f3}")

# Also check if ANY pair (KH, KV) among ALL 130x130? Only check KH with g3(KH)=1, g4(KH)=0!
bad_KH_f3 = []
for KH in subs3:
    # Check 1D open dims at L=3, L=4
    RH = nullspace_fp(KH, 3)
    # quick check via check_2d_open_d2_fp with KV=trivial? No, write tiny 1D helper
    G = KH.copy() % 3
    dims = [2]
    for m in range(3, 5):
        g = G.shape[0]
        if g == 0: dims.append(0); continue
        G3 = G.reshape(g, 2**(m-2), 2)
        R3 = RH.reshape(2, 2, 2)
        eq = np.einsum('iwa,qab->wqib', G3, R3).reshape(-1, g*2) % 3
        ns = nullspace_fp(eq, 3)
        dims.append(ns.shape[0])
        if ns.shape[0] > 0:
            G = np.einsum('kib,ij->kjb', ns.reshape(ns.shape[0], g, 2), G).reshape(ns.shape[0], 2**m) % 3
        else:
            G = np.zeros((0, 2**m), dtype=np.int64)
    if dims[1] > 0 and dims[2] == 0:
        bad_KH_f3.append(KH)
print(f"F_3 dim-2 KH dying at L=4: {len(bad_KH_f3)}")
# Check ALL (bad_KH, KV) pairs in F_3!
hits_all_f3 = 0
for KH in bad_KH_f3:
    for KV in subs3:
        if check_2d_open_d2_fp(KH, KV, 3, 3) > 0 and check_2d_open_d2_fp(KH, KV, 3, 4) == 0:
            hits_all_f3 += 1
            if hits_all_f3 == 1:
                print("  F_3 ALL-PAIRS HIT! KH=\n", KH, "\n  KV=\n", KV)
print(f"F_3 ALL (bad_KH x all_KV) FF 3x3 & frust 4x4: {hits_all_f3}")

print("\n=== 2. EXPLICIT q-BOSONIC d=2 WITNESS BEATING d+1=3 ===")
# Search Sym_q^2 at d=2 for q = 2 over Q (mod p = 101 to verify Q-lift!)
# Basis of Sym_2^2(C^2): e00 = [1,0,0,0], e11 = [0,0,0,1], eq = [0,1,2,0]
# Any 2D subspace of Sym_2^2 is orthogonal to ONE relation in Sym_2^2 plus [0, -2, 1, 0]!
# Wait: R = span { [0, 2, -1, 0], [a, b, 2b, c] } -> check!
# Actually check K = span { u, v } <= Sym_q^2 for integer entries in {-2..2}!
q = 2
Bq = np.array([[1, 0, 0, 0], [0, 0, 0, 1], [0, 1, q, 0]], dtype=np.int64)
p = 101
found_q = None
for a1 in range(-2, 3):
    for b1 in range(-2, 3):
        for c1 in range(-2, 3):
            if (a1, b1, c1) == (0, 0, 0): continue
            for a2 in range(-2, 3):
                for b2 in range(-2, 3):
                    for c2 in range(-2, 3):
                        if (a2, b2, c2) == (0, 0, 0): continue
                        C = np.array([[a1, b1, c1], [a2, b2, c2]], dtype=np.int64)
                        K = (C @ Bq) % p
                        if rref_rank_fp(K, p)[0] < 2: continue
                        R = nullspace_fp(K, p)
                        G = K.copy()
                        dims = [2]
                        for m in range(3, 5):
                            g = G.shape[0]
                            if g == 0: dims.append(0); continue
                            G3 = G.reshape(g, 2**(m-2), 2)
                            R3 = R.reshape(2, 2, 2)
                            eq = np.einsum('iwa,qab->wqib', G3, R3).reshape(-1, g*2) % p
                            ns = nullspace_fp(eq, p)
                            dims.append(ns.shape[0])
                            if ns.shape[0] > 0:
                                G = np.einsum('kib,ij->kjb', ns.reshape(ns.shape[0], g, 2), G).reshape(ns.shape[0], 2**m) % p
                            else:
                                G = np.zeros((0, 2**m), dtype=np.int64)
                        if dims == [2, 1, 0]:
                            found_q = (C, C @ Bq)
                            break
                    if found_q: break
                if found_q: break
            if found_q: break
        if found_q: break
    if found_q: break
print("Found clean integer q=2 bosonic d=2 L=4 witness:", found_q)

print("\n=== 3. SUB-QUADRATIC CLASSICAL DIAGONAL PERIODIC BOUND F(d) ===")
def is_prime(n):
    return n >= 2 and all(n % k != 0 for k in range(2, int(n**0.5) + 1))
def prime_sum_lt(s):
    return sum(q for q in range(2, s) if is_prime(q))
for d in [3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 20, 30, 50, 100]:
    vals = [d]
    for s in range(2, d):
        ps = prime_sum_lt(s)
        if ps + s + 1 <= d:
            vals.append(s * (d - ps) - 1)
    F = max(vals)
    print(f"d={d:3d}: F(d)={F:4d}  vs  d^2-d-1={d*d-d-1:5d}  (ratio={(d*d-d-1)/F:.2f}x sharper)")
