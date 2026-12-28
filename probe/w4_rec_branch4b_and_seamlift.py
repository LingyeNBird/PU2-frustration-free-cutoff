#!/usr/bin/env python3
"""
Wave 4 probe on Colab VM #2:
1. Sanity-check seamLift(h_open) on d0=2 (cutoff 4 -> d=8 periodic cutoff 5) and d0=2 diagonal path (d0=2 -> d=8).
2. Probe Qutrit Rank-5 (dim K = 4) Branch 4B: can ANY dim K = 4 qutrit h have
   IsFF1DPeriodicQ h 5 AND ¬ IsFF1DOpenQ h 6?
   Test both:
   - Known rank-5 L_open=6 witnesses (K_0, ucol0_dim2, Hessenberg nilpotent families)
   - Finite-field and complex SA search specifically maximizing periodic-5 survival while forcing g_6 = 0.
"""
import numpy as np
import random

def build_seamlift_relations(d0, R_open):
    """
    States:
      0 .. d0-1       : C0(x)
      d0 .. 2*d0-1    : C1(x)
      2*d0 .. 3*d0-1  : C2(x)
      3*d0            : S
      3*d0 + 1        : S'
    Total d = 3*d0 + 2.
    """
    d = 3 * d0 + 2
    C0 = lambda x: x
    C1 = lambda x: d0 + x
    C2 = lambda x: 2 * d0 + x
    S = 3 * d0
    Sp = 3 * d0 + 1

    rels = []
    def add_forb(a, b):
        v = np.zeros(d * d, dtype=np.complex128)
        v[a * d + b] = 1.0
        rels.append(v)

    def add_diff(a1, b1, a2, b2):
        v = np.zeros(d * d, dtype=np.complex128)
        v[a1 * d + b1] = 1.0
        v[a2 * d + b2] = -1.0
        rels.append(v)

    # Allowed tag transitions on {0, 1, 2, S, S'}:
    # S -> 0
    # S' -> 1, 2
    # 0 -> 0, S, S'
    # 1 -> 1, 2
    # 2 -> 0, S'
    allowed_tags = {
        ('S', '0'),
        ('Sp', '1'), ('Sp', '2'),
        ('0', '0'), ('0', 'S'), ('0', 'Sp'),
        ('1', '1'), ('1', '2'),
        ('2', '0'), ('2', 'Sp'),
    }
    def tag_of(s):
        if s < d0: return '0'
        if s < 2*d0: return '1'
        if s < 3*d0: return '2'
        if s == S: return 'S'
        return 'Sp'

    for a in range(d):
        for b in range(d):
            if (tag_of(a), tag_of(b)) not in allowed_tags:
                add_forb(a, b)

    # R1: |S, C0 x> - |S', C2 x>
    for x in range(d0):
        add_diff(S, C0(x), Sp, C2(x))
    # R2: |C2 x, C0 y> - |C1 x, C2 y>
    for x in range(d0):
        for y in range(d0):
            add_diff(C2(x), C0(y), C1(x), C2(y))

    # Underlying h_open relations on (0,0), (1,1), (1,2), (2,0)
    tag_pairs = [(C0, C0), (C1, C1), (C1, C2), (C2, C0)]
    for r in R_open:
        for fA, fB in tag_pairs:
            v = np.zeros(d * d, dtype=np.complex128)
            for x in range(d0):
                for y in range(d0):
                    if abs(r[x * d0 + y]) > 1e-12:
                        v[fA(x) * d + fB(y)] = r[x * d0 + y]
            rels.append(v)
    return d, np.array(rels)

def check_1d_open_per(d, rels, L, periodic=False):
    """Exact ground-space dimension via sparse/dense nullspace for small d^L."""
    # Build constraint matrix on d^L space
    # For small d^L (<= 4096) use dense SVD
    N = d ** L
    if N > 50000:
        return None
    # Sparse CSR via scipy
    from scipy.sparse import lil_matrix
    from scipy.sparse.linalg import svds
    # Better: use orthogonal basis of rels!
    U, s, Vt = np.linalg.svd(rels, full_matrices=False)
    R = Vt[s > 1e-9]
    n_rels = R.shape[0]
    # Check using iterative / dense for N <= 4096
    bonds = [(i, i + 1) for i in range(L - 1)]
    if periodic:
        bonds.append((L - 1, 0))
    # Build H = sum_bond P_bond as sparse or dense
    if N <= 2500:
        H = np.zeros((N, N), dtype=np.complex128)
        P2 = R.conj().T @ R  # d^2 x d^2 PSD
        for (u, v) in bonds:
            # Apply P2 to sites u, v
            # Reshape H or accumulate
            shape = [d] * L
            # Direct index loops using numpy broadcasting
            idx = np.arange(N)
            # extract digits at u and v
            pow_u = d ** (L - 1 - u)
            pow_v = d ** (L - 1 - v)
            du = (idx // pow_u) % d
            dv = (idx // pow_v) % d
            base = idx - du * pow_u - dv * pow_v
            # group by base
            for a1 in range(d):
                for b1 in range(d):
                    p1 = a1 * d + b1
                    rows = base + a1 * pow_u + b1 * pow_v
                    # only unique bases
                    # actually easier: iterate over unique base!
                    pass
        # Fast Kronecker / tensor contraction for each bond:
        H = np.zeros((N, N), dtype=np.complex128)
        P2_t = P2.reshape(d, d, d, d)
        for (u, v) in bonds:
            # build operator via einsum on identity? Wait, N <= 2500 -> do directly on basis states of bg
            bg_N = d ** (L - 2)
            other_sites = [k for k in range(L) if k != u and k != v]
            pow_u = d ** (L - 1 - u)
            pow_v = d ** (L - 1 - v)
            pows_other = [d ** (L - 1 - k) for k in other_sites]
            bg = np.zeros(bg_N, dtype=np.int64)
            tmp = np.arange(bg_N)
            for p_o in reversed(pows_other):
                bg += (tmp % d) * p_o
                tmp //= d
            # Now for each pair (a1, b1), (a2, b2) with P2 != 0:
            nz = np.argwhere(np.abs(P2) > 1e-12)
            for p1, p2 in nz:
                a1, b1 = divmod(p1, d)
                a2, b2 = divmod(p2, d)
                H[bg + a1 * pow_u + b1 * pow_v, bg + a2 * pow_u + b2 * pow_v] += P2[p1, p2]
        evals = np.linalg.eigvalsh(H)
        return int(np.sum(evals < 1e-7))
    return None

print("=== TEST 1: seamLift on d0=2 qubit h_open (cutoff 4: FF at 3, frust at 4) ===")
# h_open = |00><00| + (|10>-|11>)(<10|-<11|)
R_q = np.array([
    [1, 0, 0, 0],
    [0, 0, 1, -1],
], dtype=np.complex128)
for L in range(1, 6):
    print(f"  qubit h_open L={L}: open_dim={check_1d_open_per(2, R_q, L, False)}")

d_sl, R_sl = build_seamlift_relations(2, R_q)
print(f"seamLift(h_open): d = {d_sl}, rank = {np.linalg.matrix_rank(R_sl)}")
# For d=8, check L=2 dense and L=2..6 exact mod-p!
for L in [2]:
    dim_p = check_1d_open_per(d_sl, R_sl, L, True)
    dim_o = check_1d_open_per(d_sl, R_sl, L, False)
    print(f"  seamLift(h_open) L={L}: per_dim={dim_p}, open_dim={dim_o}")

# Fast exact check via quotient algebra / sparse nullspace for L=4, 5 on d=8!
# Even simpler: check on d0=1 diagonal path? Wait, d0=1 has cutoff 2 (0->0 forbidden: R_open=[|00>], FF at L=1, frust at L=2)!
print("\n=== TEST 1b: seamLift on d0=1 (|00> forbidden: open FF at L=1, frust at L=2) -> d=5 ===")
R_1 = np.array([[1.0]], dtype=np.complex128)
d5, R5 = build_seamlift_relations(1, R_1)
print(f"seamLift(d0=1): d = {d5}")
for L in [2, 3]:
    print(f"  L={L}: per_dim={check_1d_open_per(d5, R5, L, True)}, open_dim={check_1d_open_per(d5, R5, L, False)}")

# Also check d0=2 diagonal path 0->1 (open FF at L=2, frust at L=3): R = [|00>, |10>, |11>] -> d=8
# Wait, check L=2,3,4 for d=8 using sparse lanczos / exact sparse QR or F_p!
print("\n=== TEST 1c: seamLift on d0=2 (h_open, cutoff 4) for L=2,3,4,5 via exact mod-p rank ===")
def mod_p_nullity_periodic(d, R_int, L, p=1000003):
    """Exact nullity of periodic 1D constraints over F_p via sparse Gaussian elimination."""
    # Too large for L=5 (8^5=32768) if naive, wait: restrict to allowed transitions first!
    # First find allowed pairs (a, b) that are not strictly forbidden by single-entry rows in R_int!
    forb = set()
    other_rels = []
    for row in R_int:
        nz = [(idx, int(val) % p) for idx, val in enumerate(row) if int(val) % p != 0]
        if len(nz) == 1:
            idx, _ = nz[0]
            forb.add((idx // d, idx % d))
        elif len(nz) > 1:
            other_rels.append(nz)
    # Enumerate all valid periodic length-L words avoiding forb!
    adj = [[b for b in range(d) if (a, b) not in forb] for a in range(d)]
    words = []
    def dfs(path):
        if len(path) == L:
            if (path[-1], path[0]) not in forb:
                words.append(tuple(path))
            return
        last = path[-1]
        for nxt in adj[last]:
            path.append(nxt)
            dfs(path)
            path.pop()
    for a in range(d):
        dfs([a])
    w2i = {w: i for i, w in enumerate(words)}
    nw = len(words)
    if nw == 0:
        return 0, 0
    # Build sparse equations over F_p
    eqs = {}  # pivot_col -> dict{col: val}
    def insert_eq(vec):
        while vec:
            col = min(vec.keys())
            val = vec[col] % p
            if val == 0:
                del vec[col]
                continue
            if col in eqs:
                piv = eqs[col]
                factor = val  # piv[col] == 1
                for k, pv in piv.items():
                    nv = (vec.get(k, 0) - factor * pv) % p
                    if nv == 0:
                        vec.pop(k, None)
                    else:
                        vec[k] = nv
            else:
                inv = pow(int(val), p - 2, p)
                eqs[col] = {k: (int(v) * inv) % p for k, v in vec.items()}
                return
    for bond in range(L):
        u, v = bond, (bond + 1) % L
        # Group words by background outside {u, v}
        bgs = set()
        for w in words:
            bgs.add(tuple(w[k] for k in range(L) if k != u and k != v))
        other_pos = [k for k in range(L) if k != u and k != v]
        for bg in bgs:
            base = [0] * L
            for pos, val in zip(other_pos, bg):
                base[pos] = val
            for rel in other_rels:
                vec = {}
                for idx, coeff in rel:
                    a, b = divmod(idx, d)
                    base[u] = a
                    base[v] = b
                    t = tuple(base)
                    wi = w2i.get(t)
                    if wi is not None:
                        vec[wi] = (vec.get(wi, 0) + coeff) % p
                vec = {k: v for k, v in vec.items() if v != 0}
                if vec:
                    insert_eq(vec)
    return nw, nw - len(eqs)

R_sl_int = np.round(R_sl.real).astype(int)
for L in [2, 3, 4, 5, 6]:
    nw, nullity = mod_p_nullity_periodic(d_sl, R_sl_int, L)
    print(f"  seamLift(h_open) L={L}: valid_words={nw}, per_dim={nullity}")

print("\n=== TEST 2: Qutrit Rank-5 (dim K = 4) Branch 4B Periodic-5 Probe ===")
# Check known rank-5 open-6 witnesses (K_0 and ucol0_dim2) on periodic L=5!
# 1. K_0 from QutritRank5Branch4: M(0,2)=0, M(2,2)=0, M(1,1)=0, M(2,0)=M(2,1), M(0,0)=M(1,0)+M(2,0)
R_k0 = np.array([
    [0,0,1, 0,0,0, 0,0,0], # (0,2)
    [0,0,0, 0,0,0, 0,0,1], # (2,2)
    [0,0,0, 0,1,0, 0,0,0], # (1,1)
    [0,0,0, 0,0,0, 1,-1,0], # (2,0)-(2,1)
    [1,0,0, -1,0,0, -1,0,0], # (0,0)-(1,0)-(2,0)
], dtype=np.complex128)
print("  K_0:")
for L in [2, 3, 4, 5, 6]:
    print(f"    L={L}: open={check_1d_open_per(3, R_k0, L, False)}, per={check_1d_open_per(3, R_k0, L, True)}")

# 2. ucol0_dim2 with c=(1,1,1): M(0,2)=M(2,2)=M(1,1)=M(2,1)=0, M(0,0)+M(1,0)+M(2,0)=0
R_ucol = np.array([
    [0,0,1, 0,0,0, 0,0,0],
    [0,0,0, 0,0,0, 0,0,1],
    [0,0,0, 0,1,0, 0,0,0],
    [0,0,0, 0,0,0, 0,1,0],
    [1,0,0, 1,0,0, 1,0,0],
], dtype=np.complex128)
print("  ucol0_dim2 (c=1,1,1):")
for L in [2, 3, 4, 5, 6]:
    print(f"    L={L}: open={check_1d_open_per(3, R_ucol, L, False)}, per={check_1d_open_per(3, R_ucol, L, True)}")

# 3. Large F_p random + SA search over dim K = 4 (rank 5) looking for g_6 = 0 AND per_5 > 0!
def fast_fp_qutrit_check(R_mat, p=101):
    """
    R_mat: 5 x 9 over F_p (rank 5).
    Compute g_2, g_3, g_4, g_5, g_6 (open) and per_5 (periodic) using matrix ranks over F_p!
    Wait: for fast search, build A_L via quotient algebra (tiny!) and check periodic-5 directly on G_5!
    """
    # Build G_2 = ker(R_mat), dim 4
    def rref_null(M):
        M = M.copy() % p
        m, n = M.shape
        pivs = []
        r = 0
        for c in range(n):
            piv = None
            for i in range(r, m):
                if M[i, c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[[r, piv]] = M[[piv, r]]
            inv = pow(int(M[r, c]), p - 2, p)
            M[r] = (M[r] * inv) % p
            for i in range(m):
                if i != r and M[i, c] != 0:
                    M[i] = (M[i] - M[i, c] * M[r]) % p
            pivs.append(c)
            r += 1
        piv_set = set(pivs)
        free = [c for c in range(n) if c not in piv_set]
        basis = np.zeros((len(free), n), dtype=np.int64)
        for j, fc in enumerate(free):
            basis[j, fc] = 1
            for i, pc in enumerate(pivs):
                basis[j, pc] = (-M[i, fc]) % p
        return basis

    G = rref_null(R_mat)  # (g2, 9)
    if G.shape[0] != 4:
        return None
    dims = [3, 4]
    # Propagate G_L (shape (g_L, 3^L)) to G_{L+1} = (G_L x C^3) cap (C^{3^{L-1}} x G_2)
    # Using exact constraints R_mat on last two sites of (G_L x C^3)!
    G_curr = G
    G5 = None
    for L in range(2, 6):
        # Candidate space: G_curr tensor I_3 -> basis size 3*g_L, vectors in C^{3^{L+1}}
        gL = G_curr.shape[0]
        if gL == 0:
            dims.append(0)
            continue
        # Impose R_mat on last two sites (L-1, L) of G_curr tensor I_3!
        # Reshape G_curr as (gL, 3^{L-1}, 3) -> for each prefix u in 3^{L-1}, the 5 relations act on (last_site, new_site)
        G_res = G_curr.reshape(gL, 3 ** (L - 1), 3)
        # Equations: for each prefix u (3^{L-1}) and each rel r (5):
        # sum_{a, b} R_mat[r, 3*a + b] * coeff(j, b) * G_res[j, u, a] = 0
        # Variable is X[j, b] (size gL * 3).
        R_t = R_mat.reshape(5, 3, 3)  # (5, a, b)
        # Contract over a: M[u, r, j, b] = sum_a G_res[j, u, a] * R_t[r, a, b]
        M = np.einsum('jua,rab->urjb', G_res, R_t) % p
        M = M.reshape(3 ** (L - 1) * 5, gL * 3)
        # Drop zero rows
        nz_rows = np.any(M != 0, axis=1)
        M = M[nz_rows]
        null_X = rref_null(M)  # (g_{L+1}, gL * 3)
        g_next = null_X.shape[0]
        dims.append(g_next)
        if g_next == 0:
            G_curr = np.zeros((0, 3 ** (L + 1)), dtype=np.int64)
        else:
            X = null_X.reshape(g_next, gL, 3)
            G_curr = np.einsum('kjb,jua->kuab', X, G_res) % p
            G_curr = G_curr.reshape(g_next, 3 ** (L + 1))
        if L + 1 == 5:
            G5 = G_curr
    # Check periodic-5 on G5: impose R_mat on wrap bond (4, 0) of G5!
    per5 = 0
    if G5 is not None and G5.shape[0] > 0:
        g5 = G5.shape[0]
        # Reshape G5 as (g5, s0=3, mid=27, s4=3)
        G5_res = G5.reshape(g5, 3, 27, 3)
        R_t = R_mat.reshape(5, 3, 3)  # (r, s4, s0)
        M_per = np.einsum('kaub,rba->urk', G5_res, R_t) % p
        M_per = M_per.reshape(27 * 5, g5)
        nz_rows = np.any(M_per != 0, axis=1)
        M_per = M_per[nz_rows]
        per5 = rref_null(M_per).shape[0]
    return dims, per5

# Test our fast checker on K_0 and ucol0_dim2!
print("  Fast F_101 check K_0:", fast_fp_qutrit_check(np.round(R_k0.real).astype(int) % 101))
print("  Fast F_101 check ucol:", fast_fp_qutrit_check(np.round(R_ucol.real).astype(int) % 101))

# Also test QutritNewBounds rank-5 periodic-5 witness (wait: that fails at per 5) and rank-5 open-6 witness!
# Run SA over sparse rank-5 matrices over F_13 and F_101 trying to hit (g5 > 0, g6 = 0, per5 > 0)!
p_s = 13
rng = random.Random(42)
hits_g5_g6_0 = 0
hits_per5_g6_0 = 0
hits_443 = 0
best_examples = []

for trial in range(400):
    # Start from structured sparse rank-5 (3-4 zero entries + 1-2 linear combinations)
    M = np.zeros((5, 9), dtype=np.int64)
    cols = list(range(9))
    rng.shuffle(cols)
    for r in range(5):
        M[r, cols[r]] = 1
        # add 0..2 random nonzero entries
        k = rng.choice([0, 1, 1, 2])
        for c in rng.sample(cols[5:], min(k, 4)):
            M[r, c] = rng.randint(1, p_s - 1)
    def score(mat):
        res = fast_fp_qutrit_check(mat, p=p_s)
        if res is None: return -100, None
        dims, per5 = res
        # dims = [g1, g2, g3, g4, g5, g6]
        g3, g4, g5, g6 = dims[2], dims[3], dims[4], dims[5]
        if g5 > 0 and g6 == 0 and per5 > 0:
            return 1000, res
        sc = 0
        if g3 == 4: sc += 10
        if g4 == 3: sc += 10
        if g5 >= 1 and g6 == 0: sc += 40 + 5 * g5
        if per5 > 0 and g6 == 0: sc += 500
        if g6 == 0: sc += 5
        return sc, res
    sc, res = score(M)
    for step in range(40):
        if sc >= 1000:
            break
        M2 = M.copy()
        r = rng.randrange(5)
        c = rng.randrange(9)
        M2[r, c] = rng.choice([0, 0, rng.randint(1, p_s - 1)])
        sc2, res2 = score(M2)
        if sc2 >= sc or rng.random() < 0.15:
            M, sc, res = M2, sc2, res2
    if res is not None:
        dims, per5 = res
        if dims[4] > 0 and dims[5] == 0:
            hits_g5_g6_0 += 1
            if dims[2] == 4 and dims[3] == 3:
                hits_443 += 1
            if per5 > 0:
                hits_per5_g6_0 += 1
                best_examples.append((dims, per5, M.tolist()))

print(f"\nSA over F_{p_s} (400 trials): hits(g5>0,g6=0)={hits_g5_g6_0}, hits(4,4,3,*,0)={hits_443}, HITS(per5>0, g6=0)={hits_per5_g6_0}")
for ex in best_examples[:5]:
    print("  COUNTEREXAMPLE CANDIDATE:", ex)
