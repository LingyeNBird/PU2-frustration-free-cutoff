import sympy as sp
import numpy as np
import time

t0 = time.time()

# PART 1: Check EXACTLY why ALL 124 Case 1c solutions had dims = [3, 4, 5, 6, 7, 8], per5 = 2!
# Check the eigenvectors of U and whether x \otimes x in K (product states!) for those solutions!
p = 5
def inv_mod(a, p=p): return pow(int(a) % p, p - 2, p)
def rref_mod(M, p=p):
    M = np.array(M, dtype=int) % p
    m, n = M.shape; pivs = []; r = 0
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
    R, pivs = rref_mod(M, p); m, n = R.shape; ps = set(pivs)
    free = [c for c in range(n) if c not in ps]; out = []
    for f in free:
        v = np.zeros(n, dtype=int); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-R[i, f]) % p
        out.append(v)
    return np.array(out, dtype=int) if out else np.zeros((0, n), dtype=int)
def rank_mod(M, p=p): return len(rref_mod(M, p)[1])

# Inspect one concrete Case 1c solution over F_5 (w = 1)!
rng = np.random.default_rng(7)
inspected = 0
for trial in range(4000):
    b0 = int(rng.integers(1, p)); b2 = int(rng.integers(0, p))
    lam = (b2 * inv_mod(b0, p)) % p
    g0 = int(rng.integers(0, p)); g2 = int(rng.integers(0, p)); h0 = int(rng.integers(0, p))
    h2 = (g0 * lam * lam + (h0 - g2) * lam) % p
    h1 = int(rng.integers(0, p)); g1 = int(rng.integers(0, p))
    def det3(M):
        return (M[0,0]*(M[1,1]*M[2,2]-M[1,2]*M[2,1])
               -M[0,1]*(M[1,0]*M[2,2]-M[1,2]*M[2,0])
               +M[0,2]*(M[1,0]*M[2,1]-M[1,1]*M[2,0])) % p
    def mkU(b1v): return np.array([[h0, b0, g0], [h1, b1v, g1], [h2, b2, g2]], dtype=int) % p
    d0v = det3((mkU(0) - lam*np.eye(3, dtype=int))%p)
    d1v = det3((mkU(1) - lam*np.eye(3, dtype=int))%p)
    diff = (d1v - d0v) % p
    if diff == 0: continue
    b1 = (-d0v * inv_mod(diff, p)) % p
    U = mkU(b1)
    A_m = (b2 * np.eye(3, dtype=int) - b0 * U) % p
    RHS = (g0 * (U @ U) + (h0 - g2) * U - h2 * np.eye(3, dtype=int)) % p
    aug = np.hstack([A_m, RHS]) % p
    R_aug, pivs = rref_mod(aug, p)
    if any(c >= 3 for c in pivs): continue
    ns_A = nullspace_mod(A_m, p)
    if len(ns_A) != 1: continue
    alpha = ns_A[0]
    D0 = np.zeros((3, 3), dtype=int)
    for row_i, col_c in enumerate(pivs): D0[col_c, :] = R_aug[row_i, 3:]
    C1_0 = (-b0 * (D0 @ D0) + (b1 - h0) * D0 - g0 * (D0 @ U) + g1 * U + h1 * np.eye(3, dtype=int)) % p
    perp = nullspace_mod(alpha.reshape(1, 3), p)
    M_test = (perp @ C1_0) % p
    v_col = (perp @ (D0 @ alpha)) % p
    if not np.any(v_col):
        if np.any(M_test): continue
        z_vec = np.zeros(3, dtype=int)
    else:
        pi = 0 if v_col[0] != 0 else 1; qi = 1 - pi
        inv_vp = inv_mod(v_col[pi], p); z_vec = np.zeros(3, dtype=int); ok = True
        for j in range(3):
            t_val = (M_test[pi, j] * inv_vp) % p
            if (t_val * v_col[qi] - M_test[qi, j]) % p != 0: ok = False; break
            z_vec[j] = (t_val * inv_mod(b0, p)) % p
        if not ok: continue
    D = (D0 + np.outer(alpha, z_vec)) % p
    # Build K and check ALL v \otimes v in K, and check rank-1 elements of K, and check (U, D) eigenvalues!
    M33 = np.column_stack([[1, 0, 0], D[:,0], U[:,0]]) % p
    M31 = np.column_stack([[0, 1, 0], D[:,1], U[:,1]]) % p
    M32 = np.column_stack([[0, 0, 1], D[:,2], U[:,2]]) % p
    M30 = np.column_stack([[0, 0, 0], alpha, [0, 0, 0]]) % p
    K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()]) % p
    R = nullspace_mod(K, p)
    # Count product states v \otimes v in K (up to scaling)!
    prods = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                v = np.array([a, b, c])
                if not np.any(v): continue
                # canonical first nonzero = 1
                fnz = next(x for x in v if x != 0)
                if fnz != 1: continue
                vv = np.outer(v, v).ravel() % p
                if not np.any((R @ vv) % p):
                    prods.append(v.tolist())
    # Also check rank-1 elements of R (relations u \otimes v in R)!
    r1_rels = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                v = np.array([a, b, c])
                if not np.any(v) or next(x for x in v if x != 0) != 1: continue
                # check if there is w != 0 with v \otimes w in R (i.e. K @ (v \otimes w) = 0 -> (4x3) matrix has rank < 3!)
                M_v = np.einsum('kab,a->kb', K.reshape(4, 3, 3), v) % p
                if rank_mod(M_v, p) < 3:
                    r1_rels.append(v.tolist())
    # Check dim of row-support / col-support of K, and check charpoly of U!
    # Check if there is a 2D subspace S with dim(K \cap (S \otimes S)) >= 3!
    max_sub2 = 0
    for a in range(p):
        for b in range(p):
            for c in range(p):
                n = np.array([a, b, c])
                if not np.any(n) or next(x for x in n if x != 0) != 1: continue
                # S = n^\perp; K \cap (S \otimes S) = {X in K : n^T X = 0 and X n = 0}
                # Build 6 x 4 constraint matrix on K!
                Kr = K.reshape(4, 3, 3)
                C_sub = np.vstack([
                    np.einsum('a,kab->bk', n, Kr),
                    np.einsum('b,kab->ak', n, Kr)
                ]) % p
                d_sub = 4 - rank_mod(C_sub, p)
                if d_sub > max_sub2: max_sub2 = d_sub
    print(f"Case 1c ex #{inspected}: #prods={len(prods)} {prods}, #left_r1_rels={len(r1_rels)}, max dim(K cap SxS)={max_sub2}")
    # Also check: is col2(X) = U col0(X) + ... giving a 2-dim subspace? Check eigenvalues of U!
    eigs_U = [m for m in range(p) if det3((U - m*np.eye(3, dtype=int))%p) == 0]
    print(f"   lam={lam}, eigs(U)={eigs_U}, rank(U-lam I)={rank_mod((U-lam*np.eye(3,dtype=int))%p, p)}, det(U)={det3(U)}")
    inspected += 1
    if inspected >= 6: break

# PART 2: NOW CHECK THE EXACT GENERAL MATRIX IDENTITY FOR **CASE 2 (dim W = 3, rank M30 = 2)**!!
# Wait: WHY DID ALL 6 CASE 1c EXAMPLES ABOVE HAVE `g_3 = 5` AND `dims = [3, 4, 5, 6, 7, 8]`?!
# Look at `max dim(K cap SxS)` and `#prods` above — THAT WILL TELL US INSTANTLY!
print(f"Done in {time.time()-t0:.2f}s")
