import sympy as sp
import numpy as np
import time

t0 = time.time()

def nullspace_c(A, tol=1e-7):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    rk = int(np.sum(s > tol))
    return Vh[rk:].conj()

def chain_dims_c(R_rows, maxL=6, tol=1e-6):
    G = nullspace_c(R_rows, tol)
    dims = [3, len(G)]
    Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L - 1]
        g = len(prev)
        if g == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=complex)
            dims.append(0)
            continue
        prev_r = prev.reshape(g, 3**(L - 2), 3)
        eqs = []
        for r_vec in R_rows:
            r_mat = r_vec.reshape(3, 3)
            M = np.einsum('isa,ab->sib', prev_r, r_mat)
            eqs.append(M.reshape(3**(L - 2), g * 3))
        E = np.vstack(eqs)
        ns = nullspace_c(E, tol)
        if len(ns) == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=complex)
            dims.append(0)
        else:
            ns_r = ns.reshape(len(ns), g, 3)
            new_G = np.einsum('nib,ij->njb', ns_r, prev)
            Q, _ = np.linalg.qr(new_G.reshape(len(ns), 3**L).T)
            Gs[L] = Q.T
            dims.append(len(ns))
    return dims, Gs

def has_product_state(K_rows):
    # Check if K (4x9) contains any v \otimes v (using 5 relations r(v, v) = 0? No, quick check via random/roots)
    # Actually: K has dim 4, check if (v \otimes v) in K has a solution via G_6 > 0 or explicit check!
    R = nullspace_c(K_rows)
    dims, _ = chain_dims_c(R, maxL=6)
    return dims

# TEST 1: Branch 4 (g0=-1, g2=0, h1=g1*(b1-h0), h2=b1*(-b1+h0))!
# Remember (D + g1 I) * A_fac = alpha * v^T (rank <= 1)!
# Since A_fac has colspace = span{e_1, w_4} where w_4 = (1, -g1, h0 - b1):
# Either (D + g1 I) kills some c1*e_1 + c2*w_4 (and maps the other to alpha), OR both map into span{alpha}!
# Let's sample random D satisfying (D + g1 I) * A_fac = alpha * v^T and check dims!
rng = np.random.default_rng(42)
seen_b4 = {}
for _ in range(25):
    b1 = rng.standard_normal() + 1j * rng.standard_normal()
    h0 = rng.standard_normal() + 1j * rng.standard_normal()
    g1 = rng.standard_normal() + 1j * rng.standard_normal()
    U_n = np.array([
        [h0, 0, -1],
        [g1*(b1-h0), b1, g1],
        [b1*(h0-b1), 0, 0]
    ], dtype=complex)
    A_n = (b1 - h0) * np.eye(3) + U_n
    # Nullspace of A_n is span{u4} where u4 = (1, -g1, b1); colspace is span{e1, w4} where w4=(1,-g1,h0-b1)
    # Build D such that (D + g1 I) @ A_n = alpha * v^T:
    # Choose arbitrary image on u4, and rank-1 image on colspace(A_n) = span{e1, w4}!
    u4 = np.array([1, -g1, b1], dtype=complex)
    e1 = np.array([0, 1, 0], dtype=complex)
    w4 = np.array([1, -g1, h0 - b1], dtype=complex)
    alpha = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    # M_basis = [e1, w4, u4] (invertible if h0 != 2*b1)
    P_b = np.column_stack([e1, w4, u4])
    c_e1 = rng.standard_normal() + 1j * rng.standard_normal()
    c_w4 = rng.standard_normal() + 1j * rng.standard_normal()
    img_u4 = rng.standard_normal(3) + 1j * rng.standard_normal(3)
    # D + g1 I maps e1 -> c_e1*alpha, w4 -> c_w4*alpha, u4 -> img_u4
    Y_b = np.column_stack([c_e1 * alpha, c_w4 * alpha, img_u4])
    D_n = Y_b @ np.linalg.inv(P_b) - g1 * np.eye(3)
    # Verify (D_n + g1 I) @ A_n has rank <= 1:
    rk = int(np.sum(np.linalg.svd((D_n + g1 * np.eye(3)) @ A_n, compute_uv=False) > 1e-7))
    assert rk <= 1
    M33 = np.column_stack([[1,0,0], D_n[:,0], U_n[:,0]])
    M31 = np.column_stack([[0,1,0], D_n[:,1], U_n[:,1]])
    M32 = np.column_stack([[0,0,1], D_n[:,2], U_n[:,2]])
    M30 = np.column_stack([[0,0,0], alpha, [0,0,0]])
    K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
    dims = tuple(has_product_state(K))
    seen_b4[dims] = seen_b4.get(dims, 0) + 1
print("Branch 4 random D dims:", seen_b4)

# TEST 2: WAIT A SECOND!! CHECK IF BRANCH 4 HAS A PRODUCT STATE `v \otimes v \in K` AUTOMATICALLY!!
# Remember v \otimes v in K iff v_2 v = v_0 U v AND (v_1 I - v_0 D) v in span{alpha}!
# In Branch 4, take v = c1 * e1 + c2 * w4 (ANY vector in colspace(A_n))!
# Wait: U e1 = b1 e1 AND U w4 = b1 w4!!
# **WAIT A SECOND!! BOTH e1 AND w4 ARE b1-EIGENVECTORS OF U?!**
# CHECK U @ w4!!
#   U @ (1, -g1, h0-b1) = (h0 - (h0-b1), g1(b1-h0) - b1*g1 + g1(h0-b1), b1(h0-b1)) = (b1, -b1*g1, b1(h0-b1)) = b1 * w4!!
#   U @ (0, 1, 0) = (0, b1, 0) = b1 * e1!!
# So for EVERY v = e1 + t * w4: U v = b1 v!
# Wait: v_2 = b1 v_0 requires (h0 - b1) t = b1 t => h0 = 2*b1 (not generic!).
# WHAT ABOUT `c_w4 = 0` or `c_e1 = 0`? Notice in Branch 4 above, `dims = (3, 4, 2, 0, ...)` or `(3, 4, 4, ...)` — let's see what printed!

# TEST 3: Check Case 1c (beta0 != 0) — sample random solutions of:
#   U @ alpha = (b2/b0) * alpha
#   (b2 I - b0 U) @ D = g0 U^2 + (h0 - g2) U - h2 I  (with w = 1)
#   and C1_mat rank <= 1!
# Wait: how does (b2 I - b0 U) D = poly(U) work?
# Notice if U has 3 distinct eigenvalues, then in the eigenbasis of U,
# alpha = eigvec for lambda = b2/b0, and the other 2 eigenvalues determine D's remaining 2 rows UNIQUELY!
# Let's check what dims Case 1c gives!
print("\n=== TEST 3: Check Case 1c (beta0 != 0, w=1) ===")
seen_1c = {}
for trial in range(50):
    # Pick random b0 != 0, b2, g0, g2, h0, h2? Wait: lambda = b2/b0 MUST satisfy:
    #   g0 * lam^2 + (h0 - g2) * lam - h2 = 0  ==>  h2 = g0*lam^2 + (h0 - g2)*lam!
    # Also U = [[h0, b0, g0], [h1, b1, g1], [h2, b2, g2]] MUST have eigenvalue lam = b2/b0!
    # Compute det(U - lam I) = 0 -> linear in (h1, b1, g1)!!
    b0 = rng.standard_normal() + 1j * rng.standard_normal()
    b2 = rng.standard_normal() + 1j * rng.standard_normal()
    lam = b2 / b0
    g0 = rng.standard_normal() + 1j * rng.standard_normal()
    g2 = rng.standard_normal() + 1j * rng.standard_normal()
    h0 = rng.standard_normal() + 1j * rng.standard_normal()
    h2 = g0 * lam**2 + (h0 - g2) * lam
    # Wait: check det(U - lam I) for fixed b0, b2, g0, g2, h0, h2!
    # Notice row 2 of (U - lam I) is [h2, b2, g2 - lam], row 0 is [h0 - lam, b0, g0]!
    # Compute (g0 * lam + (h0 - g2)) * ... Wait: check row 2 - lam * row 0?
    # row2 - lam*row0 = [h2 - lam*(h0-lam), b2 - lam*b0, g2 - lam - lam*g0]
    #                 = [g0*lam^2 + (h0-g2)*lam - h0*lam + lam^2, 0, g2 - lam - lam*g0]
    #                 = [lam*(g0*lam - g2 + lam), 0, -(g0*lam - g2 + lam)]!!
    # **WHOA!! ROW 2 - lam * ROW 0 IS ALWAYS (g0*lam - g2 + lam) * [lam, 0, -1]!!**
    # THAT MEANS THE LEFT-NULLVECTOR OF (U - lam I) EXISTS AUTOMATICALLY IF b1 IS CHOSEN SO ROW 1 MATCHES,
    # NO — CHECK det(U - lam I) DIRECTLY!!
    h1 = rng.standard_normal() + 1j * rng.standard_normal()
    g1 = rng.standard_normal() + 1j * rng.standard_normal()
    # Solve det(U(b1) - lam I) = 0 for b1 (linear in b1!):
    def det_at(b1v):
        U = np.array([[h0, b0, g0], [h1, b1v, g1], [h2, b2, g2]], dtype=complex)
        return np.linalg.det(U - lam * np.eye(3))
    d0v = det_at(0.0); d1v = det_at(1.0)
    if abs(d1v - d0v) < 1e-8: continue
    b1 = -d0v / (d1v - d0v)
    U = np.array([[h0, b0, g0], [h1, b1, g1], [h2, b2, g2]], dtype=complex)
    # Right eigenvector alpha of U for lam:
    ns_a = nullspace_c(U - lam * np.eye(3))
    if len(ns_a) != 1: continue
    alpha = ns_a[0]
    # Solve (b2 I - b0 U) @ D = g0 U^2 + (h0 - g2) U - h2 I!
    A_m = b2 * np.eye(3) - b0 * U
    RHS = g0 * (U @ U) + (h0 - g2) * U - h2 * np.eye(3)
    # Check consistency!
    D0, resid, _, _ = np.linalg.lstsq(A_m, RHS, rcond=None)
    if np.linalg.norm(A_m @ D0 - RHS) > 1e-6:
        continue
    # General solution D = D0 + alpha * z^T (for arbitrary z in C^3)!
    # Check C1_mat(D) = -b0 D^2 + (b1 - h0) D - g0 D U + g1 U + h1 I!
    # Notice changing D -> D0 + alpha * z^T changes C1_mat by:
    #   -b0 (D0 alpha z^T + alpha z^T D0 + (z^T alpha) alpha z^T) + ...
    #Wait: mod span{alpha} (i.e. multiply on the left by any v^T with v^T alpha = 0!):
    # Since v^T alpha = 0 AND v^T (D0 alpha) != 0 generically, wait:
    # Compute C1_mat(D0) mod alpha!
    C1_0 = -b0 * (D0 @ D0) + (b1 - h0) * D0 - g0 * (D0 @ U) + g1 * U + h1 * np.eye(3)
    # Project C1_0 onto orthogonal complement of alpha:
    perp = nullspace_c(alpha.reshape(1, 3))  # 2 x 3
    # Wait: (perp @ C1(D)) = perp @ C1_0 - b0 * (perp @ D0 @ alpha) * z^T!!
    # **WHOA!! STOP EVERYTHING!!**
    # (perp @ C1(D)) = 0  IS LINEAR IN z^T (ONLY RANK 1 IN z^T), SO `perp @ C1_0` MUST ALREADY HAVE RANK <= 1 (WITH COLSPACE = span{perp @ D0 @ alpha})!!
    M_test = perp @ C1_0  # 2 x 3 matrix!
    svs = np.linalg.svd(M_test, compute_uv=False)
    if trial < 5:
        print(f"  trial {trial}: singular values of (perp @ C1_0) = {svs.round(4)}")
print(f"Done in {time.time()-t0:.2f}s")
