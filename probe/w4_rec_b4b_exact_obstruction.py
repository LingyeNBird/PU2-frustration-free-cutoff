import numpy as np
from scipy.optimize import least_squares

# SUPER SHARP TEST ON VM #2:
# Remember our EXACT canonical basis when:
#   dim K = 4, dim G_3 = 4, dim G_4 = 3 (dim K2 = 1), L_z bijective (z = e_0),
#   Psi in G_5^per \ {0}, T Psi = w Psi (w^5 = 1), dim S_2(Psi) = 4, K2 not rho-invariant!
#
#WAIT A SECOND!!
# Look at the EXACT equations in the basis {b_0, b_1, b_2, b_3} of A_2:
#   row_0(R0) = (w, 0, 0, 0)
#   row_0(R1) = (0, 1, 0, 0)
#   row_0(R2) = (0, 0, 1, 0)
#   M_{0, j}(a, b) = (R_b @ R_a)[0, j]   (for j = 0, 1, 2, 3)  IS A BASIS OF K!
#   Notice:
#     M_{0, 0}(a, :) = [w^2 if a==0 else 0,  R_a[1, 0],  R_a[2, 0]]
#     M_{0, 1}(a, :) = [w   if a==1 else 0,  R_a[1, 1],  R_a[2, 1]]
#     M_{0, 2}(a, :) = [w   if a==2 else 0,  R_a[1, 2],  R_a[2, 2]]
#     M_{0, 3}(a, :) = [0,                   R_a[1, 3],  R_a[2, 3]]
#
#   WAIT A SECOND!! STOP EVERYTHING AND LOOK AT THOSE FOUR MATRICES!!
#   THE ENTRIES R_a[1, j] AND R_a[2, j] (a=0..2, j=0..3) COMPLETELY DETERMINE ALL FOUR BASIS MATRICES OF K!!
#   AND WHAT ABOUT M_{1, j} AND M_{2, j}?!
#   Remember: FOR EVERY i in {0, 1, 2} and EVERY j in {0, 1, 2, 3}:
#     M_{i, j}(a, b) = (R_b @ R_a)[i, j] MUST LIE IN K = span{M_{0,0}, M_{0,1}, M_{0,2}, M_{0,3}}!!
#   THAT MEANS THE 12x9 MATRIX [M_{i, j}]_{i=0..2, j=0..3} HAS RANK = 4!!
#
#   AND WHAT ABOUT THE EXISTENCE OF u_0 = [e_0 \otimes e_0]?!
#     (1) R0 @ u_0 = u_0  (u_0 != 0)
#     (2) Psi(a, b, c, d, e) = (R_e R_d R_c R_b R_a u_0)[0] is nonzero and T Psi = w Psi!
#
# Let's optimize over ALL complex 4x4 matrices (R0, R1, R2) with fixed row_0 and R0 u0 = u0
# minimizing:
#   loss = (rank-4 excess of M_{i,j}) + ||T Psi - w Psi||^2 + (1 - ||Psi||^2)^2 + ||M_{0,3}||^{-1}?
# Better: enforce ||M_{0,3}|| = 1 (so K2 is NOT rho-invariant!) and ||Psi|| = 1!
# If loss goes to 0, we SEE an exact solution and its (g_2, g_3, g_4, g_5, g_6)!
# If loss NEVER goes to 0 (stays bounded away from 0 across 30 restarts!), we know
# THE CANONICAL BASIS + K2 NOT INVARIANT + T Psi = w Psi IS ALREADY CONTRADICTORY EVEN WITHOUT g_6 = 0!!

def unpack(x, w):
    # Parameters: rows 1, 2, 3 of R0, R1, R2 (3 * 3 * 4 = 36 complex = 72 real) + u0 (4 complex = 8 real)
    c = x[:40] + 1j * x[40:]
    R = np.zeros((3, 4, 4), dtype=complex)
    R[0, 0, :] = [w, 0, 0, 0]
    R[1, 0, :] = [0, 1, 0, 0]
    R[2, 0, :] = [0, 0, 1, 0]
    R[:, 1:, :] = c[:36].reshape(3, 3, 4)
    u0 = c[36:40]
    return R, u0

def residuals(x, w, require_g6_zero=False):
    R, u0 = unpack(x, w)
    # Build M_{i, j}(a, b) = (R_b @ R_a)[i, j] for i=0..2, j=0..3 -> shape (12, 9)
    P2 = np.einsum('bik,akj->abij', R, R)  # (a, b, i, j)
    M_all = P2[:, :, :3, :].reshape(9, 12).T  # (12, 9): first 4 rows are M_{0,0..3}
    B = M_all[:4]  # (4, 9), basis of K
    # Project rows 4..11 onto rowspace(B) using QR or lstsq!
    # Also enforce B[3] (= M_{0,3}) has norm 1!
    res = []
    res.append(np.linalg.norm(B[3]) - 1.0)
    # Projection error of M_all[4:] onto B:
    # Since B[0..2] have linearly independent cols (0,3,6) and B[3] has 0 there, B is full rank if ||B[3]||=1!
    # Solve B.T @ C = M_all[4:].T
    C, _, _, _ = np.linalg.lstsq(B.T, M_all[4:].T, rcond=None)
    err_M = (M_all[4:].T - B.T @ C).ravel()
    res.extend(err_M.real)
    res.extend(err_M.imag)
    # R0 @ u0 = u0
    e_u0 = R[0] @ u0 - u0
    res.extend(e_u0.real)
    res.extend(e_u0.imag)
    # Also remember M_{3, j} does NOT have to be in K, BUT K_w = ((R_b R_a) u0)_i for i=0..3 MUST be in K!
    Kw = np.einsum('abij,j->iab', P2, u0).reshape(4, 9)
    Cw, _, _, _ = np.linalg.lstsq(B.T, Kw.T, rcond=None)
    err_Kw = (Kw.T - B.T @ Cw).ravel()
    res.extend(err_Kw.real)
    res.extend(err_Kw.imag)
    # Compute Psi(a,b,c,d,e) = (R_e R_d R_c R_b R_a u0)[0]
    # Fast contraction: v1[a] = R_a u0, v2[a,b] = R_b v1[a], ...
    v1 = np.einsum('aij,j->ai', R, u0)
    v2 = np.einsum('bij,aj->abi', R, v1)
    v3 = np.einsum('cij,abj->abci', R, v2)
    v4 = np.einsum('dij,abcj->abcdi', R, v3)
    Psi = np.einsum('ej,abcdj->abcde', R[:, 0, :], v4)  # row 0 of R_e!
    nrm = np.linalg.norm(Psi)
    res.append(nrm - 1.0)
    T_Psi = np.transpose(Psi, (1, 2, 3, 4, 0))
    err_cyc = (T_Psi - w * Psi).ravel()
    res.extend(err_cyc.real)
    res.extend(err_cyc.imag)
    if require_g6_zero:
        # Also force Psi6(a,b,c,d,e,f) = (R_f R_e R_d R_c R_b R_a u0)[0] ? Wait: g_6 = 0 means
        # L_z^4(A_2) = 0, i.e., for ALL u in A_2, f_4(u) = 0!
        # Wait: even simpler, first check WITHOUT require_g6_zero!
        pass
    return np.array(res, dtype=float)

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

rng = np.random.default_rng(42)
for label, w in [("w=1", 1.0 + 0j), ("w=e^{2pi i/5}", np.exp(2j * np.pi / 5))]:
    print(f"\n=== Least-squares canonical Branch 4B Periodic-5 ({label}) ===")
    best_costs = []
    for t in range(15):
        x0 = rng.standard_normal(80) * 0.5
        sol = least_squares(residuals, x0, args=(w,), method='trf', max_nfev=120, ftol=1e-12, xtol=1e-12, gtol=1e-12)
        best_costs.append(sol.cost)
        if sol.cost < 1e-8:
            R, u0 = unpack(sol.x, w)
            P2 = np.einsum('bik,akj->abij', R, R)
            B = P2[:, :, 0, :].reshape(9, 4).T  # 4 x 9
            R_rows = nullspace_c(B, tol=1e-6)
            dims, Gs = chain_dims_c(R_rows, maxL=6)
            # Check also if Kw has rank 4!
            Kw = np.einsum('abij,j->iab', P2, u0).reshape(4, 9)
            kw_rk = int(np.sum(np.linalg.svd(Kw, compute_uv=False) > 1e-5))
            # Check im_rk (sum of ranges of R_0, R_1, R_2)
            im_rk = int(np.sum(np.linalg.svd(np.hstack([R[0], R[1], R[2]]), compute_uv=False) > 1e-5))
            print(f"  SOLVED trial {t}: cost={sol.cost:.2e}, dims={dims}, kw_rk={kw_rk}, im_rk={im_rk}")
    print(f"  min cost across 15 trials: {min(best_costs):.3e}, median: {np.median(best_costs):.3e}")
