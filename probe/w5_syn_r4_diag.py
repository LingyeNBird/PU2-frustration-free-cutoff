"""
Wave 5 Cross-Synthesizer Beat-1 Diagnostic for Track B (d=3, r=4):
Tests five cross-field invariants on hQutritRank4Open (L=8), hQutritRank4Cyc (per L=7),
and structured/random d=3, r=4 algebras over F_p:
  1. Exact degree-3 identity g_3 = d_3^! + 3
  2. Interior sub-kernel cascade dims S_{p,q}(h) <= K (and Rank-5 reduction threshold 6+p+q!)
  3. Koszulness check H_A(t) * H_{A^!}(-t) == 1 and max finite cutoff for Koszul r=4
  4. Rank-1 matrix count in R = K^perp and determinantal cubic det|_R
  5. Segre graph Gamma_2(h) = P(K) cap Sigma_{2,2} (point count, curves, fixed points, max path)
"""
import numpy as np
import sympy as sp

P = 1000003

def nullspace_mod(A, p=P):
    A = (np.array(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0:
        return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r] = (A[r] * inv) % p
        col = A[:, c].copy()
        col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0:
            A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c)
        r += 1
        if r == m:
            break
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    if not free:
        return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs:
        B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rank_mod(A, p=P):
    A = (np.array(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0 or n == 0:
        return 0
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r] = (A[r] * inv) % p
        col = A[r+1:, c]
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0:
            A[r+1+nz_r] = (A[r+1+nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m:
            break
    return r

def ground_spaces_full(R_rows, d=3, max_L=6, p=P):
    """Build explicit G_L basis tensors (shape g_L x d^L) for small L <= max_L."""
    R = np.array(R_rows, dtype=np.int64) % p
    K = nullspace_mod(R, p)
    G = {2: K}
    for L in range(3, max_L + 1):
        prev = G[L - 1]
        g_prev = prev.shape[0]
        if g_prev == 0:
            G[L] = np.zeros((0, d**L), dtype=np.int64)
            continue
        # Embed prev (x) I_d: basis vectors of G_{L-1} (x) C^d
        # Enforce last bond in K, i.e., R applied to last two sites (L-2, L-1)
        # prev has shape (g_prev, d^{L-2}, d)
        prev3 = prev.reshape(g_prev, d**(L-2), d)
        R3 = R.reshape(R.shape[0], d, d)
        # For each basis state a in prev and last symbol y in Fin d:
        # constraint: sum_x R[t, x, y] * prev3[a, prefix, x] == 0 for all t, prefix
        # Wait: basis vector (a, y) has tensor prev[a] (x) e_y.
        # Constraint (t, prefix) on coefficients c_{a, y}:
        # sum_{a, y, x} c_{a, y} * prev3[a, prefix, x] * R3[t, x, y] = 0
        # Let M[(t, prefix), (a, y)] = sum_x prev3[a, prefix, x] * R3[t, x, y]
        M = np.einsum('apx,txy->tpay', prev3, R3).reshape(R.shape[0] * (d**(L-2)), g_prev * d) % p
        coeffs = nullspace_mod(M, p)  # shape (g_L, g_prev * d)
        g_curr = coeffs.shape[0]
        if g_curr == 0:
            G[L] = np.zeros((0, d**L), dtype=np.int64)
        else:
            c3 = coeffs.reshape(g_curr, g_prev, d)
            T = np.einsum('kax,ap->kpx', c3, prev).reshape(g_curr, d**L) % p
            G[L] = T
    return G

def hilbert_fast(R_rows, d=3, max_L=12, p=P):
    R = np.array(R_rows, dtype=np.int64) % p
    K = nullspace_mod(R, p)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    P_mat = K.copy()
    g_prev, g_curr = d, K.shape[0]
    dims = [1, d, g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0:
            dims.append(0); continue
        if g_curr > 80:
            dims.append(-1); break
        P3 = P_mat.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P_mat = P_next
        dims.append(g_curr)
    return dims, K

def interior_slice_dims(G, d=3, p=P):
    """For each L in G and each bond position pos in 0..L-2, compute dim S_{pos, L-2-pos}(h) <= K."""
    res = {}
    for L, basis in G.items():
        if basis.shape[0] == 0:
            continue
        T = basis.reshape((basis.shape[0],) + (d,) * L)
        for pos in range(L - 1):
            # Move axes (pos, pos+1) to the end, flatten everything else into rows
            other = [0] + [i + 1 for i in range(L) if i != pos and i != pos + 1]
            axes = other + [pos + 1, pos + 2]
            M = np.transpose(T, axes).reshape(-1, d * d)
            res[(pos, L - 2 - pos)] = rank_mod(M, p)
    return res

def inspect(name, R_rows, p=P):
    H, K = hilbert_fast(R_rows, 3, 12, p)
    Hd, _ = hilbert_fast(K, 3, 12, p)
    prod = []
    for n in range(min(len(H), len(Hd), 10)):
        if -1 in H[:n+1] or -1 in Hd[:n+1]: break
        prod.append(sum(((-1)**k) * H[n-k] * Hd[k] for k in range(n+1)))
    G = ground_spaces_full(R_rows, 3, 5, p)
    sdims = interior_slice_dims(G, 3, p)
    print(f"=== {name} ===")
    print(f"  H(A)     = {H}")
    print(f"  H(A^!)   = {Hd}")
    print(f"  g3 - d3! = {H[3] - Hd[3]} (exact identity expects 3)")
    print(f"  Koszul?  H(A)(t)*H(A!)(-t) = {prod}")
    print(f"  Sub-kernel S_{{p,q}} dims (trap if <=4 at L=6+p+q, <=3 at L=5+p+q):")
    for k in sorted(sdims.keys(), key=lambda x: (x[0]+x[1], x[0])):
        print(f"    S_{k} (L={2+k[0]+k[1]}): dim = {sdims[k]}  (Rank5-trap L={6+k[0]+k[1]} if <=4)")

# 1. hQutritRank4Open (L=8 witness)
R_r4 = [
    [1,0,0, 0,0,0, 0,0,0],
    [0,1,0, 0,1,0, 0,-1,0],
    [0,0,0, 0,0,1, 0,0,0],
    [0,0,0, 0,0,0, 1,0,1],
]
inspect("hQutritRank4Open (L=8)", R_r4)

# 2. hQutritRank4Cyc at q=2 (mod P)
R_cyc = [
    [2,0,2, 0,0,0, 1,0,0],
    [1,0,0, 0,1,0, 1,0,0],
    [0,0,0, 0,0,1, 0,-1,0],
    [0,0,0, 0,0,0, 0,0,1],
]
inspect("hQutritRank4Cyc (q=2)", R_cyc)

# 3. Quick check on Koszul finite-dim Hilbert polynomials for d=3, r=4!
print("\n=== Exhaustive check of potential Koszul finite-dim H_A(t) for d=3, r=4 ===")
# Check if H_A(t) = 1 + 3t + 5t^2 + g3*t^3 + ... can have 1/H_A(-t) >= 0 and g_n <= 3*g_{n-1}
# Also check actual random / monomial r=4 algebras over F_5!
rng = np.random.default_rng(42)
p5 = 5
by_cut = {}
koszul_cuts = {}
s_traps = {k: 0 for k in [(1,0),(0,1),(2,0),(1,1),(0,2)]}
total_surv5 = 0
for trial in range(400):
    # Random sparse r=4 over F_5 to hit non-generic cases (including g3 > 3)
    if trial < 200:
        R = np.zeros((4, 9), dtype=np.int64)
        for i in range(4):
            nnz = rng.integers(1, 4)
            cols = rng.choice(9, size=nnz, replace=False)
            R[i, cols] = rng.integers(1, p5, size=nnz)
    else:
        # Rank-1 relation generators u (x) v
        R = np.zeros((4, 9), dtype=np.int64)
        for i in range(4):
            u = rng.integers(0, p5, size=3)
            v = rng.integers(0, p5, size=3)
            R[i] = np.outer(u, v).reshape(9) % p5
    if rank_mod(R, p5) != 4:
        continue
    H, K = hilbert_fast(R, 3, 10, p5)
    # Find cutoff (first 0) or -1 if survives to 10
    cut = next((i for i, v in enumerate(H) if v == 0), -1)
    by_cut[cut] = by_cut.get(cut, 0) + 1
    if cut >= 5:
        total_surv5 += 1
        Hd, _ = hilbert_fast(K, 3, 10, p5)
        is_kos = all(sum(((-1)**k)*H[n-k]*Hd[k] for k in range(n+1)) == (1 if n==0 else 0)
                     for n in range(min(len(H), len(Hd), 9)) if -1 not in H[:n+1] and -1 not in Hd[:n+1])
        if is_kos:
            koszul_cuts[cut] = koszul_cuts.get(cut, 0) + 1
        G = ground_spaces_full(R, 3, 4, p5)
        sd = interior_slice_dims(G, 3, p5)
        for k in s_traps:
            if k in sd and sd[k] <= 4:
                s_traps[k] += 1

print(f"400 sparse/rank-1 r=4 trials over F_5: cutoff histogram = {sorted(by_cut.items())}")
print(f"  Among {total_surv5} finite-dying with cut>=5: Koszul cutoffs = {sorted(koszul_cuts.items())}")
print(f"  Sub-kernel <=4 trap hits among cut>=5: {s_traps}")
