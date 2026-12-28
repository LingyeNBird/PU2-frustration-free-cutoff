import sympy as sp
import numpy as np
import time

t0 = time.time()

# WAIT A SECOND!! STOP AND DO ONE SUPER CLEAN 10-SECOND EXPERIMENT ON VM #2!
# In Case 1 (dim W = 2), we had TWO super compact 3x3 matrix equations for (U, D, alpha):
#   (E0) b2 * alpha = b0 * U * alpha
#   (E1) (b2 I - b0 U) * D = g0 U^2 + (h0/w - g2) U - (h2/w) I
#   (E2) -b0 D^2 + (b1 - h0/w) D - g0 D U + g1 U + (h1/w) I = alpha * v^T   (rank <= 1)
# WHERE U = [[h0/w^2, b0/w, g0/w], [h1/w^2, b1/w, g1/w], [h2/w^2, b2/w, g2/w]]!
#
# Let's check OVER F_11 (EXHAUSTIVE or massive fast search!) ALL (U, D, alpha) solving (E0), (E1), (E2)
# with b0 != 0 (Case 1c) — AND check their dims (g2, g3, g4, g5, g6) and whether ANY has g3=4, g4=3, g6=0!
# Wait: OVER F_11, fix w = 1 (and w = 3)!
# How many params in U when b0 != 0?
# Notice by scaling b_1 (or gauge!), wait: we can't rescale b0 without rescaling e_1,
# ACTUALLY we CAN rescale b_1 -> t b_1 AND e_1 -> t^{-1} e_1? Yes, that scales row 1 & col 1 of U? Wait:
# Check: (E0)-(E2) are homogeneous under scaling!
# Even simpler: over F_5 (w = 1), U has ONLY 6 free entries after h2 = g0*lam^2 + (h0-g2)*lam and det(U - lam I) = 0!!
# Wait: 5^5 = 3125 TOTAL combinations of (b0=1, b2, g0, g2, h0, h1, g1) -> Wait: 5^6 = 15,625!
# We can EXHAUSTIVELY enumerate ALL Case 1c (b0 != 0) over F_5 (or sample 50,000 over F_7/F_11) in 3 SECONDS!!

p = 5
def inv_mod(a, p=p): return pow(int(a) % p, p - 2, p)

def rref_mod(M, p=p):
    M = np.array(M, dtype=int) % p
    m, n = M.shape
    pivs = []; r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i, c] % p != 0: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * inv_mod(M[r, c], p)) % p
        for i in range(m):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c); r += 1
    return M, pivs

def nullspace_mod(M, p=p):
    R, pivs = rref_mod(M, p)
    m, n = R.shape
    ps = set(pivs)
    free = [c for c in range(n) if c not in ps]
    out = []
    for f in free:
        v = np.zeros(n, dtype=int); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-R[i, f]) % p
        out.append(v)
    return np.array(out, dtype=int) if out else np.zeros((0, n), dtype=int)

def rank_mod(M, p=p): return len(rref_mod(M, p)[1])

def compute_chain_dims(R_rows, maxL=6, p=p):
    G = nullspace_mod(R_rows, p)
    dims = [3, len(G)]
    Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L - 1]
        g = len(prev)
        if g == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=int); dims.append(0); continue
        prev_r = prev.reshape(g, 3**(L - 2), 3)
        eqs = []
        for r_vec in R_rows:
            r_mat = r_vec.reshape(3, 3)
            M = np.einsum('isa,ab->sib', prev_r, r_mat) % p
            eqs.append(M.reshape(3**(L - 2), g * 3))
        E = np.vstack(eqs) % p
        ns = nullspace_mod(E, p)
        if len(ns) == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=int); dims.append(0)
        else:
            ns_r = ns.reshape(len(ns), g, 3)
            new_G = np.einsum('nib,ij->njb', ns_r, prev) % p
            Gs[L] = new_G.reshape(len(ns), 3**L); dims.append(len(ns))
    return dims, Gs

def periodic_dim(R_rows, G_L, L, p=p):
    if len(G_L) == 0: return 0
    g = len(G_L)
    Gr = G_L.reshape(g, 3, 3**(L - 2), 3)
    eqs = []
    for r_vec in R_rows:
        r_mat = r_vec.reshape(3, 3)
        M = np.einsum('nbma,ab->mn', Gr, r_mat) % p
        eqs.append(M)
    E = np.vstack(eqs) % p
    return len(nullspace_mod(E, p))

# Fast random sampling of ALL Case 1c solutions over F_5 (w=1) and F_11 (w=3)!
rng = np.random.default_rng(7)
for p_cur, w in [(5, 1), (11, 3)]:
    wi = inv_mod(w, p_cur)
    wi2 = (wi * wi) % p_cur
    sols_found = 0
    dim_hist = {}
    g4_3_hits = []
    for trial in range(4000):
        b0 = int(rng.integers(1, p_cur))
        b2 = int(rng.integers(0, p_cur))
        lam = (b2 * inv_mod(b0, p_cur)) % p_cur
        g0 = int(rng.integers(0, p_cur))
        g2 = int(rng.integers(0, p_cur))
        h0 = int(rng.integers(0, p_cur))
        # h2/w = g0*lam^2 + (h0/w - g2)*lam
        h2 = (w * (g0 * lam * lam + (h0 * wi - g2) * lam)) % p_cur
        h1 = int(rng.integers(0, p_cur))
        g1 = int(rng.integers(0, p_cur))
        # Solve det(U(b1) - lam I) = 0 mod p_cur
        def det3(M):
            return (M[0,0]*(M[1,1]*M[2,2]-M[1,2]*M[2,1])
                   -M[0,1]*(M[1,0]*M[2,2]-M[1,2]*M[2,0])
                   +M[0,2]*(M[1,0]*M[2,1]-M[1,1]*M[2,0])) % p_cur
        def mkU(b1v):
            return np.array([
                [(h0*wi2)%p_cur, (b0*wi)%p_cur, (g0*wi)%p_cur],
                [(h1*wi2)%p_cur, (b1v*wi)%p_cur, (g1*wi)%p_cur],
                [(h2*wi2)%p_cur, (b2*wi)%p_cur, (g2*wi)%p_cur],
            ], dtype=int)
        d0v = det3((mkU(0) - lam * np.eye(3, dtype=int)) % p_cur)
        d1v = det3((mkU(1) - lam * np.eye(3, dtype=int)) % p_cur)
        diff = (d1v - d0v) % p_cur
        if diff == 0:
            if d0v != 0: continue
            b1 = int(rng.integers(0, p_cur))
        else:
            b1 = (-d0v * inv_mod(diff, p_cur)) % p_cur
        U = mkU(b1)
        A_m = (b2 * np.eye(3, dtype=int) - b0 * U) % p_cur
        RHS = (g0 * (U @ U) + (h0 * wi - g2) * U - (h2 * wi) * np.eye(3, dtype=int)) % p_cur
        # Check if A_m @ D = RHS is consistent!
        aug = np.hstack([A_m, RHS]) % p_cur
        R_aug, pivs = rref_mod(aug, p_cur)
        if any(c >= 3 for c in pivs):
            continue
        ns_A = nullspace_mod(A_m, p_cur)
        if len(ns_A) != 1:
            continue
        alpha = ns_A[0]
        # Particular solution D0:
        D0 = np.zeros((3, 3), dtype=int)
        for row_i, col_c in enumerate(pivs):
            D0[col_c, :] = R_aug[row_i, 3:]
        # Check rank(perp @ C1(D0 + alpha z^T)) == 0!
        C1_0 = (-b0 * (D0 @ D0) + (b1 - h0 * wi) * D0 - g0 * (D0 @ U) + g1 * U + (h1 * wi) * np.eye(3, dtype=int)) % p_cur
        perp = nullspace_mod(alpha.reshape(1, 3), p_cur)  # 2 x 3
        M_test = (perp @ C1_0) % p_cur  # 2 x 3
        v_col = (perp @ (D0 @ alpha)) % p_cur  # len 2
        # Need every col of M_test to be a multiple of v_col!
        if not np.any(v_col):
            if np.any(M_test): continue
            z_vec = np.zeros(3, dtype=int)
        else:
            # Find pivot in v_col
            pi = 0 if v_col[0] != 0 else 1
            qi = 1 - pi
            inv_vp = inv_mod(v_col[pi], p_cur)
            z_vec = np.zeros(3, dtype=int)
            ok = True
            for j in range(3):
                # M_test[:, j] = b0 * z[j] * v_col  mod p_cur
                t_val = (M_test[pi, j] * inv_vp) % p_cur
                if (t_val * v_col[qi] - M_test[qi, j]) % p_cur != 0:
                    ok = False; break
                z_vec[j] = (t_val * inv_mod(b0, p_cur)) % p_cur
            if not ok:
                continue
        D = (D0 + np.outer(alpha, z_vec)) % p_cur
        # Verify C1(D) has rank <= 1!
        C1 = (-b0 * (D @ D) + (b1 - h0 * wi) * D - g0 * (D @ U) + g1 * U + (h1 * wi) * np.eye(3, dtype=int)) % p_cur
        assert rank_mod(C1, p_cur) <= 1
        sols_found += 1
        # Build K and check dims!
        M33 = np.column_stack([[(w*w)%p_cur, 0, 0], (w*w*D[:,0])%p_cur, (w*w*U[:,0])%p_cur]) % p_cur
        M31 = np.column_stack([[0, w%p_cur, 0], (w*D[:,1])%p_cur, (w*U[:,1])%p_cur]) % p_cur
        M32 = np.column_stack([[0, 0, w%p_cur], (w*D[:,2])%p_cur, (w*U[:,2])%p_cur]) % p_cur
        M30 = np.column_stack([[0, 0, 0], alpha, [0, 0, 0]]) % p_cur
        K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()]) % p_cur
        R = nullspace_mod(K, p_cur)
        dims, Gs = compute_chain_dims(R, maxL=6, p=p_cur)
        p5 = periodic_dim(R, Gs[5], 5, p_cur)
        key = (tuple(dims), p5)
        dim_hist[key] = dim_hist.get(key, 0) + 1
        if dims[2] == 4 and dims[3] == 3 and p5 > 0:
            g4_3_hits.append((dims, p5, U.tolist(), D.tolist(), alpha.tolist()))
    print(f"=== Case 1c (p={p_cur}, w={w}): {sols_found} exact (E0)-(E2) solutions ===")
    for k, v in sorted(dim_hist.items()):
        print(f"  dims={list(k[0])}, per5={k[1]}: count={v}")
    if g4_3_hits:
        print(f"  !!! (4,4,3) + per5>0 HITS ({len(g4_3_hits)}): {g4_3_hits[0]}")

print(f"Done in {time.time()-t0:.2f}s")
