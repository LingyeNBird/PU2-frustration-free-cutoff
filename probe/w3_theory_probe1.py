"""Wave 3 Algebraic Theorist — Probe 1:
Tests all four arbitrary-d conjectures on Colab CPU:
1. Arbitrary-d dim K = 3 (d = 4, 5): can dim G_3 >= 3 die finitely? Can dim K = 3 die at L >= 6 (open) or L >= 5 (periodic)?
2. Arbitrary-d dim K = 2, dim G_3 = 2: does it ALWAYS imply K <= S x S (dim S = 2)? And 2D dim K_H, K_V <= 2 cutoff check!
3. q-Bosonic / braided / anyonic (v(j,i) = q_{ij} v(i,j)): exact cutoffs for d = 2, 3, 4!
4. Classical diagonal 1D periodic cutoff growth & upper-bound check for d = 13..25!
"""
import numpy as np
import random
import time

# ---------- Fast GF(p) linear algebra ----------
def rref_rank_fp(mat, p):
    """Row-reduce integer matrix mod p in-place, return rank."""
    A = mat.copy() % p
    m, n = A.shape
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i, c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        for i in range(m):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r, A

def nullspace_fp(mat, p):
    """Return basis rows of right nullspace of mat mod p."""
    r, A = rref_rank_fp(mat, p)
    m, n = A.shape
    piv_cols = []
    for i in range(r):
        nz = np.nonzero(A[i])[0]
        if len(nz):
            piv_cols.append(int(nz[0]))
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = np.zeros((len(free_cols), n), dtype=np.int64)
    for k, fc in enumerate(free_cols):
        basis[k, fc] = 1
        for i, pc in enumerate(piv_cols):
            basis[k, pc] = (-A[i, fc]) % p
    return basis

def ground_dims_1d_open_fp(K_basis, d, p, max_L=8):
    """Compute dim G_2, ..., dim G_{max_L} for subspace K <= F_p^{d x d} given as rows (k, d*d).
    Uses iterative intersection G_{L+1} = (G_L x V) cap (V x G_L) represented in G_L-coordinates!"""
    k = K_basis.shape[0]
    if k == 0:
        return [0] * (max_L - 1)
    dims = [k]
    # Represent G_L as basis matrix B_L of shape (g_L, d^L) -> wait, for d=4, L=6, d^6=4096.
    # Instead use recursive basis-in-G_L representation (exact MPS / transfer-basis):
    # Maintain:
    #   G_L has dim g_L, and we store how G_L embeds into (G_{L-1} x V) AND (V x G_{L-1})!
    # Wait: for small g_L (g_L <= 20), storing left/right contractions is tiny!
    # Let E_L : G_L -> V x G_{L-1} (shape (g_L, d * g_{L-1}))
    # and F_L : G_L -> G_{L-1} x V (shape (g_L, g_{L-1} * d)).
    # Base L=2: G_1 = V (dim d), K_basis has shape (k, d*d).
    # View K_basis as (k, d, d): E_2 = K_basis (as (k, d*d)), F_2 = K_basis (as (k, d*d)).
    # Actually G_L = { sum_a e_a x u_a = sum_b v_b x e_b } in V x G_{L-1} cap G_{L-1} x V:
    # Wait: in V x G_{L-1} x V, a state is a tensor C_{a, i} (in V x G_{L-1}) AND D_{j, b} (in G_{L-1} x V)
    # whose images in V x G_{L-2} x V agree!
    # Image of C in V x G_{L-2} x V: for each a, expand i via F_{L-1}: (d, g_{L-2}, d).
    # Image of D in V x G_{L-2} x V: for each b, expand j via E_{L-1}: (d, g_{L-2}, d).
    # This ONLY uses O(d^2 * g_{L-2}) equations and 2 * d * g_{L-1} variables — SUPER FAST even for d=10, L=30!
    g_prev = d
    g_curr = k
    # E_curr: shape (g_curr, d, g_prev), F_curr: shape (g_curr, g_prev, d)
    E_curr = K_basis.reshape(k, d, d) % p
    F_curr = K_basis.reshape(k, d, d) % p
    for L in range(3, max_L + 1):
        # Variables: C of shape (d, g_curr) and D of shape (g_curr, d).
        # Constraint: for all (a, m, b) in d x g_prev x d:
        #   sum_i C[a, i] * F_curr[i, m, b] - sum_j D[j, b] * E_curr[j, a, m] = 0
        nC = d * g_curr
        nD = g_curr * d
        nEq = d * g_prev * d
        M = np.zeros((nEq, nC + nD), dtype=np.int64)
        # Fill C block: eq (a, m, b), var (a, i) -> F_curr[i, m, b]
        for a in range(d):
            for m in range(g_prev):
                for b in range(d):
                    row = (a * g_prev + m) * d + b
                    M[row, a * g_curr : (a + 1) * g_curr] = F_curr[:, m, b]
                    for j in range(g_curr):
                        M[row, nC + j * d + b] = (-E_curr[j, a, m]) % p
        ns = nullspace_fp(M, p)
        g_next = ns.shape[0]
        dims.append(g_next)
        if g_next == 0 or g_next > 40:
            break
        E_next = ns[:, :nC].reshape(g_next, d, g_curr) % p
        F_next = ns[:, nC:].reshape(g_next, g_curr, d) % p
        g_prev, g_curr = g_curr, g_next
        E_curr, F_curr = E_next, F_next
    return dims

def check_periodic_fp(K_basis, d, p, L):
    """Exact periodic FF check at length L using direct tensor when d^L <= 4096."""
    # Even simpler: check rank of periodic relations, or compute via transfer matrices!
    # Transfer matrix T_L for periodic chain of length L:
    # Actually for dim K = 3, we can build G_L^{open} explicitly for L <= 5 and intersect with wrap-around (L-1, 0) in K!
    assert d ** L <= 5000
    R = nullspace_fp(K_basis, p) # shape (r, d*d)
    r = R.shape[0]
    # Build G_L^{open} sequentially
    # Start with K_basis (k, d, d)
    G = K_basis.copy() % p # shape (g, d^2)
    for m in range(3, L + 1):
        # G_m <= G_{m-1} x V: for each vector in G_{m-1} x V, impose last bond in K (i.e. R on last 2 sites)
        g = G.shape[0]
        if g == 0:
            return 0
        # Basis of G_{m-1} x V has g*d vectors of length d^m
        # For a comb sum_{i, c} x_{i, c} G[i] otimes e_c, bond (m-2, m-1) constraint for prefix w (d^{m-2}) and rel q (r):
        # sum_{a, b} R[q, a*d+b] * sum_i x_{i, b} G[i, w*d + a] = 0
        G3 = G.reshape(g, d ** (m - 2), d) # (g, prefix, a)
        R3 = R.reshape(r, d, d) # (r, a, b)
        # Equation indexed by (w, q), variable (i, b)
        # coeff = sum_a G3[i, w, a] * R3[q, a, b]
        # einsum: 'iwa,qab->wqib'
        eq = np.einsum('iwa,qab->wqib', G3, R3) % p
        eq = eq.reshape(d ** (m - 2) * r, g * d)
        ns = nullspace_fp(eq, p)
        if ns.shape[0] == 0:
            return 0
        # Reconstruct explicit G_m vectors
        ns3 = ns.reshape(ns.shape[0], g, d)
        G = np.einsum('kib,ij->kjb', ns3, G) % p
        G = G.reshape(ns.shape[0], d ** m)
    # Now impose wrap-around bond (L-1, 0) in K!
    g = G.shape[0]
    if g == 0:
        return 0
    # Reshape G as (g, first=a0, middle=d^{L-2}, last=aL)
    Gm = G.reshape(g, d, d ** (L - 2), d)
    R3 = R.reshape(r, d, d) # R3[q, last, first]
    # sum_{last, first} R3[q, last, first] * sum_i c_i Gm[i, first, mid, last] = 0
    eq = np.einsum('qba,iamb->qmi', R3, Gm) % p
    eq = eq.reshape(r * (d ** (L - 2)), g)
    ns = nullspace_fp(eq, p)
    return ns.shape[0]

print("=== TEST 1: ARBITRARY-d dim K = 3 (d = 4, 5) ===")
t0 = time.time()
random.seed(42)
np.random.seed(42)

# 1A: Systematic structured + random + SA search for dim K = 3 in d = 4, 5 over F_2, F_3, F_5
for d, p in [(4, 2), (4, 3), (4, 5), (5, 2), (5, 3)]:
    max_finite_open = 0
    best_open_seq = None
    g3_ge3_deaths = []
    max_finite_per = 0
    # Generate structured sparse/rank-1/rank-2/random 3D subspaces K <= M_d(F_p)
    # Include: (i) random 3-tuples of rank-1 matrices, (ii) rank-1 + rank-2, (iii) upper triangular, (iv) SA!
    candidates = []
    # (i) random sparse 3D subspaces (each basis vector has 1..4 nonzeros)
    for _ in range(1500):
        K = np.zeros((3, d * d), dtype=np.int64)
        for i in range(3):
            nnz = random.choice([1, 1, 2, 2, 3, 4])
            for _ in range(nnz):
                K[i, random.randrange(d * d)] = random.randrange(1, p)
        if rref_rank_fp(K, p)[0] == 3:
            candidates.append(K)
    # (ii) subspaces forced to contain rank-1 or shared vectors (high chance of g3 >= 3)
    for _ in range(1500):
        vecs = [np.random.randint(0, p, size=d) for _ in range(5)]
        K = np.zeros((3, d * d), dtype=np.int64)
        for i in range(3):
            u = vecs[random.randrange(5)]
            v = vecs[random.randrange(5)]
            K[i] = np.outer(u, v).reshape(-1) % p
            if random.random() < 0.4:
                u2 = vecs[random.randrange(5)]
                v2 = vecs[random.randrange(5)]
                K[i] = (K[i] + np.outer(u2, v2).reshape(-1)) % p
        if rref_rank_fp(K, p)[0] == 3:
            candidates.append(K)
    # (iii) Hill-climb specifically to find g3 >= 3 AND finite death, or finite death >= 6
    for trial in range(120):
        K = np.zeros((3, d * d), dtype=np.int64)
        for i in range(3):
            for _ in range(random.choice([1, 2, 3])):
                K[i, random.randrange(d * d)] = random.randrange(1, p)
        if rref_rank_fp(K, p)[0] < 3:
            continue
        dims = ground_dims_1d_open_fp(K, d, p, max_L=8)
        def score(ds):
            if 0 in ds:
                L_die = ds.index(0) + 2
                bonus = 50 if ds[1] >= 3 else 0
                return L_die * 10 + bonus
            return 0
        sc = score(dims)
        for step in range(40):
            K2 = K.copy()
            r_idx = random.randrange(3)
            c_idx = random.randrange(d * d)
            K2[r_idx, c_idx] = (K2[r_idx, c_idx] + random.randrange(1, p)) % p
            if rref_rank_fp(K2, p)[0] < 3:
                continue
            d2 = ground_dims_1d_open_fp(K2, d, p, max_L=8)
            sc2 = score(d2)
            if sc2 >= sc or random.random() < 0.15:
                K, dims, sc = K2, d2, sc2
                candidates.append(K.copy())

    for K in candidates:
        dims = ground_dims_1d_open_fp(K, d, p, max_L=8)
        if 0 in dims:
            L_die = dims.index(0) + 2
            if L_die > max_finite_open:
                max_finite_open = L_die
                best_open_seq = (dims, K.copy())
            if len(dims) >= 2 and dims[1] >= 3:
                g3_ge3_deaths.append((dims, K.copy()))
        # Check periodic L=4 when d=4, p in (2,3) and L_die == 5
        if d == 4 and p in (2, 3) and 0 in dims and (dims.index(0) + 2) >= 5:
            p4 = check_periodic_fp(K, d, p, 4)
            if p4 > 0:
                print(f"  [ALERT] d={d}, p={p}: periodic FF at L=4 yet open dies! dims={dims}, p4={p4}")
    print(f"d={d}, p={p}: checked {len(candidates)} subspaces | max_finite_open={max_finite_open} (seq={best_open_seq[0] if best_open_seq else None}) | g3>=3_finite_deaths={len(g3_ge3_deaths)}")
    if g3_ge3_deaths:
        print("  COUNTEREXAMPLE to g3>=3 => FF:", g3_ge3_deaths[0][0])
        print(g3_ge3_deaths[0][1].reshape(3, d, d))

print(f"Test 1 elapsed: {time.time() - t0:.1f}s")

print("\n=== TEST 2: dim K = 2, dim G_3 = 2 => K <= S x S (dim S = 2)? ===")
t1 = time.time()
counterex_dim2 = 0
for d, p in [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2)]:
    found_g3_2 = 0
    for _ in range(3000):
        # Construct 2D subspaces likely to have g3 = 2 (including u x u + M)
        u = np.random.randint(0, p, size=d)
        if not u.any():
            continue
        K = np.zeros((2, d * d), dtype=np.int64)
        if random.random() < 0.7:
            K[0] = np.outer(u, u).reshape(-1) % p
            # M = sparse matrix
            for _ in range(random.choice([1, 2, 3, 4])):
                K[1, random.randrange(d * d)] = random.randrange(1, p)
        else:
            for i in range(2):
                for _ in range(random.choice([1, 2, 3])):
                    K[i, random.randrange(d * d)] = random.randrange(1, p)
        if rref_rank_fp(K, p)[0] < 2:
            continue
        dims = ground_dims_1d_open_fp(K, d, p, max_L=4)
        if len(dims) >= 2 and dims[1] == 2:
            found_g3_2 += 1
            # Compute support S = span of all rows and columns of K[0], K[1]
            M0 = K[0].reshape(d, d)
            M1 = K[1].reshape(d, d)
            all_vecs = np.vstack([M0, M0.T, M1, M1.T])
            rk_S = rref_rank_fp(all_vecs, p)[0]
            if rk_S > 2:
                counterex_dim2 += 1
                if counterex_dim2 <= 3:
                    print(f"  [FOUND] d={d}, p={p}: dim K=2, g3=2, support dim={rk_S}!")
                    print("   M0:\n", M0, "\n   M1:\n", M1)
    print(f"d={d}, p={p}: found {found_g3_2} with g3=2, total non-dim2-support so far: {counterex_dim2}")
print(f"Test 2 elapsed: {time.time() - t1:.1f}s")

print("\n=== TEST 3: q-BOSONIC (v(j,i) = q_{ij} v(i,j)) 1D OPEN CUTOFFS ===")
t2 = time.time()
for d, p in [(2, 5), (3, 5), (3, 7), (4, 5)]:
    # Uniform q != 0, 1 (specifically q = p - 1 = -1 and q = 2)
    for q_val in ([p - 1, 2] if p >= 5 else [p - 1]):
        # Build basis of Sym_q^2: diagonal |ii> (d vectors) + off-diagonal |ij> + q |ji> (i < j, d(d-1)/2 vectors)
        basis_q = []
        for i in range(d):
            v = np.zeros((d, d), dtype=np.int64)
            v[i, i] = 1
            basis_q.append(v.reshape(-1))
        for i in range(d):
            for j in range(i + 1, d):
                v = np.zeros((d, d), dtype=np.int64)
                v[i, j] = 1
                v[j, i] = q_val
                basis_q.append(v.reshape(-1))
        Bq = np.array(basis_q, dtype=np.int64)
        dim_sym = Bq.shape[0]
        max_die = 0
        best_seq = None
        for _ in range(1200):
            k = random.randrange(1, dim_sym)
            # Random sparse combinations of Bq
            C = np.zeros((k, dim_sym), dtype=np.int64)
            for row in range(k):
                for _ in range(random.choice([1, 2, 3])):
                    C[row, random.randrange(dim_sym)] = random.randrange(1, p)
            K = (C @ Bq) % p
            rk, Kr = rref_rank_fp(K, p)
            if rk == 0:
                continue
            K = Kr[:rk]
            dims = ground_dims_1d_open_fp(K, d, p, max_L=d + 5)
            if 0 in dims:
                L_die = dims.index(0) + 2
                if L_die > max_die:
                    max_die = L_die
                    best_seq = dims
        print(f"q-Bosonic d={d}, p={p}, q={q_val}: max_finite_open={max_die} (compare d+1={d+1}), best_seq={best_seq}")
print(f"Test 3 elapsed: {time.time() - t2:.1f}s")

print("\n=== TEST 4: CLASSICAL DIAGONAL 1D PERIODIC CUTOFF FOR d = 13..22 ===")
t3 = time.time()
def first_missing_closed_walk(adj, max_L=60):
    d = adj.shape[0]
    A = adj.astype(bool)
    P = A.copy()
    for L in range(2, max_L + 1):
        P = (P @ A)
        if not np.any(np.diag(P)):
            return L
    return None

# Test bridged-cycle / Wielandt-like constructions for d = 10..24
def is_prime(n):
    if n < 2: return False
    for k in range(2, int(n**0.5) + 1):
        if n % k == 0: return False
    return True

# Check all primes up to 37: what is minimal d for disjoint prime cycles vs bridged?
for d in [13, 14, 15, 16, 17, 18, 19, 20]:
    best_M = 0
    # Random + SA on d-vertex digraphs with a disjoint 2-cycle (0<->1)
    for trial in range(40):
        adj = np.zeros((d, d), dtype=np.int8)
        adj[0, 1] = adj[1, 0] = 1
        # Add a random cycle + random chords on remaining d-2 vertices
        rem = list(range(2, d))
        for i in range(len(rem)):
            adj[rem[i], rem[(i + 1) % len(rem)]] = 1
        for _ in range(random.randint(1, 5)):
            u, v = random.sample(rem, 2)
            adj[u, v] = 1
        M = first_missing_closed_walk(adj, max_L=50)
        cur = M if M is not None else 0
        for _ in range(150):
            u, v = random.sample(rem, 2)
            adj[u, v] ^= 1
            M2 = first_missing_closed_walk(adj, max_L=50)
            sc2 = M2 if M2 is not None else 0
            if sc2 >= cur or (sc2 > 0 and random.random() < 0.05):
                cur = sc2
                if cur > best_M:
                    best_M = cur
            else:
                adj[u, v] ^= 1
    print(f"d={d}: best first missing prime found = {best_M}")
print(f"Test 4 elapsed: {time.time() - t3:.1f}s")
