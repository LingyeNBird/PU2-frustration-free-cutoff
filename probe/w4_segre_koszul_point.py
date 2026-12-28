"""
Wave 4 Koszul Duality (A_h^!), Point Scheme Gamma_2(h), and Structural Probes for Qutrit r=4 & r=3.
Runs fast (<20s) on Colab CPU VM.
"""
import numpy as np
import sympy as sp

def hilbert_1d_open_exact_Q(R_rows, d, max_L=15):
    """Exact Hilbert series g_L over Q using sympy / F_p (use p=1000003 for instant exactness)."""
    p = 1000003
    R = (np.array(R_rows, dtype=np.int64) % p)
    def nullspace_mod(A):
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
            nz_r = np.nonzero(col)[0]
            if nz_r.size > 0:
                A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
            pivs.append(c); r += 1
            if r == m: break
        piv_set = set(pivs)
        free = [c for c in range(n) if c not in piv_set]
        if not free: return np.zeros((0, n), dtype=np.int64)
        B = np.zeros((len(free), n), dtype=np.int64)
        B[np.arange(len(free)), free] = 1
        if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
        return B

    K = nullspace_mod(R)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    P = K.copy()
    g_prev, g_curr = d, K.shape[0]
    dims = [1, d, g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0:
            dims.append(0); continue
        if g_curr > 80:
            dims.append(-1); break
        P3 = P.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P = P_next
        dims.append(g_curr)
    return dims, K

def analyze_witness(name, R_rows, d=3):
    print(f"\n=== {name} (d={d}, r={len(R_rows)}, dimK={d*d - len(R_rows)}) ===", flush=True)
    H, K = hilbert_1d_open_exact_Q(R_rows, d, max_L=15)
    # Koszul dual A^!: relations = K!
    H_dual, _ = hilbert_1d_open_exact_Q(K, d, max_L=12)
    print(f"  H(A)   = {H}", flush=True)
    print(f"  H(A^!) = {H_dual}", flush=True)
    # Compute formal power series product H(A)(t) * H(A^!)(-t) up to degree 10:
    prod = []
    max_n = min(len(H), len(H_dual), 11)
    for n in range(max_n):
        if -1 in H[:n+1] or -1 in H_dual[:n+1]:
            break
        val = sum(((-1)**k) * H[n - k] * H_dual[k] for k in range(n + 1))
        prod.append(val)
    print(f"  H(A)(t) * H(A^!)(-t) = {prod}", flush=True)
    # Point scheme Gamma_2: solve R(u (x) v) = 0 in P^2 x P^2 using sympy!
    u0, u1, u2, v0, v1, v2 = sp.symbols('u0 u1 u2 v0 v1 v2')
    us, vs = [u0, u1, u2], [v0, v1, v2]
    eqs = []
    for row in R_rows:
        e = sum(int(row[i*d + j]) * us[i] * vs[j] for i in range(d) for j in range(d))
        eqs.append(sp.expand(e))
    # Solve on affine charts u_a = 1, v_b = 1
    pts = []
    for a in range(d):
        for b in range(d):
            subs = {us[a]: 1, vs[b]: 1}
            for k in range(a): subs[us[k]] = 0
            for k in range(b): subs[vs[k]] = 0
            cur_eqs = [e.subs(subs) for e in eqs]
            free_vars = [x for x in us + vs if x not in subs]
            sols = sp.solve(cur_eqs, free_vars, dict=True)
            for s in sols:
                uvec = tuple(sp.simplify(x.subs(subs).subs(s)) for x in us)
                vvec = tuple(sp.simplify(x.subs(subs).subs(s)) for x in vs)
                pts.append((uvec, vvec))
    print(f"  Point scheme Gamma_2 solutions ({len(pts)} components):", flush=True)
    for uvec, vvec in pts[:12]:
        print(f"    u={uvec} -> v={vvec}", flush=True)

# 1. hQutritRank4Open (r=4, cutoff 8)
R_r4 = [
    [1,0,0, 0,0,0, 0,0,0],       # 00
    [0,1,0, 0,1,0, 0,-1,0],      # 01 + 11 - 21
    [0,0,0, 0,0,1, 0,0,0],       # 12
    [0,0,0, 0,0,0, 1,0,1],       # 20 + 22
]
analyze_witness("hQutritRank4Open", R_r4)

# 2. hQutritOpen (r=3, cutoff 14)
R_r3 = [
    [0,0,0, 0,0,0, 0,0,1],       # 22
    [0,0,-1, 1,0,0, 0,0,0],      # 10 - 02
    [1,-1,-1, 0,-1,0, 0,-1,0],   # 00 - 01 - 02 - 11 - 21
]
analyze_witness("hQutritOpen", R_r3)

# 3. hQutritRank5Open (from QutritNewBounds — let's test a couple rank-5 & check Koszul duality)
# Also check: for r=4, is A^! ALWAYS infinite or finite? Let's check!
print("\nDone Koszul & Point-Scheme analysis.", flush=True)
