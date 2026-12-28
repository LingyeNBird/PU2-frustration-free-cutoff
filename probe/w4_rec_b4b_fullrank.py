import numpy as np
from scipy.optimize import least_squares
import time

# Fast (<25s) exact test on VM #2 for canonical Branch 4B Periodic-5 WITH:
#   - row_0(R0)=(w,0,0,0), row_0(R1)=(0,1,0,0), row_0(R2)=(0,0,1,0)
#   - ||M_{0,3}|| = 1 (so K2 = span{b3} is NOT rho-invariant)
#   - M_{i,j} in K = span{M_{0,0..3}} for all i in {0,1,2}, j in {0..3}
#   - R0 u0 = u0
#   - Kw(i, (a,b)) = (R_b R_a u0)_i in K for all i in {0..3}
#   - FULL RANK Kw (kw_rk = 4, enforced by auxiliary 4x4 matrix Z with Kw @ Kw^H @ Z = I_4? Even simpler:
#     enforcing sigma_min(Kw) >= 0.3 via max(0, 0.3 - svd(Kw)[-1])!)
#   - T Psi = w Psi where Psi(a,b,c,d,e) = (R_e R_d R_c R_b R_a u0)[0], ||Psi|| = 1
#   - Also check subcase K3 = H (dim K3 = 3 -> g5 = 1, g6 = 0) and subcase dim K3 = 2 (R_a[2,3] = 0)!

def unpack(x, w, dim_k3=None):
    c = x[:40] + 1j * x[40:]
    R = np.zeros((3, 4, 4), dtype=complex)
    R[0, 0, :] = [w, 0, 0, 0]
    R[1, 0, :] = [0, 1, 0, 0]
    R[2, 0, :] = [0, 0, 1, 0]
    R[:, 1:, :] = c[:36].reshape(3, 3, 4)
    if dim_k3 == 2:
        # K3 = span{b3, b1}: rho_a(b3) in K3 -> R_a[2, 3] = 0 for all a!
        R[:, 2, 3] = 0.0
    u0 = c[36:40]
    return R, u0

def residuals(x, w, dim_k3=None, require_g4_3=True):
    R, u0 = unpack(x, w, dim_k3)
    P2 = np.einsum('bik,akj->abij', R, R)
    M_all = P2[:, :, :3, :].reshape(9, 12).T  # (12, 9)
    B = M_all[:4]  # (4, 9)
    res = [np.linalg.norm(B[3]) - 1.0]
    # Project M_all[4:] onto B
    C, _, _, _ = np.linalg.lstsq(B.T, M_all[4:].T, rcond=None)
    err_M = (M_all[4:].T - B.T @ C).ravel()
    res.extend(err_M.real); res.extend(err_M.imag)
    # R0 u0 = u0
    e_u0 = R[0] @ u0 - u0
    res.extend(e_u0.real); res.extend(e_u0.imag)
    # Kw in K AND full rank 4!
    Kw = np.einsum('abij,j->iab', P2, u0).reshape(4, 9)
    Cw, _, _, _ = np.linalg.lstsq(B.T, Kw.T, rcond=None)
    err_Kw = (Kw.T - B.T @ Cw).ravel()
    res.extend(err_Kw.real); res.extend(err_Kw.imag)
    s_kw = np.linalg.svd(Kw, compute_uv=False)
    res.append(3.0 * max(0.0, 0.25 - s_kw[-1]))
    # Also enforce B (4x9) full rank (s_min(B) >= 0.25)
    s_B = np.linalg.svd(B, compute_uv=False)
    res.append(3.0 * max(0.0, 0.25 - s_B[-1]))
    # Note: since Kw = (R_b R_a u0)_i = [e_a \otimes e_b]_i, wait:
    # We MUST ALSO HAVE M_{3, j} NOT in K? No, M_{3, j} does not have to be in K!
    # Wait: what forces dim G_4 = 3 (i.e. K2 = span{b3})?
    # K2 = ker(L_0^2), which means for EVERY X in K, sum_{a,b} r(a,b) (R_b R_a b3) in K2 -> ALREADY in M_{0,1,2}!
    # AND Psi(a,b,c,d,e) = (R_e R_d R_c R_b R_a u0)[0] has T Psi = w Psi!
    v1 = np.einsum('aij,j->ai', R, u0)
    v2 = np.einsum('bij,aj->abi', R, v1)
    v3 = np.einsum('cij,abj->abci', R, v2)
    v4 = np.einsum('dij,abcj->abcdi', R, v3)
    Psi = np.einsum('ej,abcdj->abcde', R[:, 0, :], v4)
    res.append(np.linalg.norm(Psi) - 1.0)
    T_Psi = np.transpose(Psi, (1, 2, 3, 4, 0))
    err_cyc = (T_Psi - w * Psi).ravel()
    res.extend(err_cyc.real); res.extend(err_cyc.imag)
    # Also check: in the true algebra A_2, Kw[i, (a,b)] = <b_i^*, [e_a \otimes e_b]> = e_i(a, b)!
    # Wait: by definition of rho_a on A_2:
    #   [e_0 \otimes e_a \otimes e_b] = L_0([e_a \otimes e_b]) = L_0(R_b R_a u0),
    #   AND [e_a \otimes e_b \otimes e_c] = R_c([e_a \otimes e_b]) = L_0(R_c R_b R_a u0)!
    # That holds automatically iff (R_b R_a u0) satisfies ALL relations of K!
    # WAIT A SECOND!! CHECK THAT!!
    # If r in R = K^\perp, then sum_{a,b} r(a,b) R_b R_a u0 MUST BE ZERO (not just its rows 0,1,2)!
    # Because R_b R_a u0 = [e_a \otimes e_b] in A_2, and sum r(a,b) [e_a \otimes e_b] = 0 in A_2!!
    # That's ALREADY `Kw in K` (all 4 rows of Kw lie in K = R^\perp)!
    # AND what about sum_{a,b} r(a,b) R_b R_a R_c u0?! That must vanish in rows 0,1,2 (already M_{0..2, j} in K)!
    # WAIT: What makes b_3 IN K2 = ker(f_2)??
    # Remember: f_2(u) = 0 iff for EVERY a, b, c, d: <f_2(u), G_4> = 0,
    # Wait: f_2(b_3) = 0 ALREADY holds whenever M_{0,1,2, j} in K AND M_{3, j} is NOT constrained!
    # Wait: NO! f_2(b_3) = 0 means [e_0 \otimes e_0 \otimes b_3] = 0 in A_4!
    # Let's check the ACTUAL chain_dims of any solution we find!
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

t0 = time.time()
rng = np.random.default_rng(1234)
for label, w, dim_k3 in [
    ("w=1, gen", 1.0+0j, None),
    ("w=e^{2pi i/5}, gen", np.exp(2j*np.pi/5), None),
    ("w=1, dimK3=2", 1.0+0j, 2),
    ("w=e^{2pi i/5}, dimK3=2", np.exp(2j*np.pi/5), 2),
]:
    costs = []
    sols = []
    for t in range(6):
        x0 = rng.standard_normal(80) * 0.6
        sol = least_squares(residuals, x0, args=(w, dim_k3), method='trf', max_nfev=60)
        costs.append(sol.cost)
        if sol.cost < 1e-6:
            R, u0 = unpack(sol.x, w, dim_k3)
            P2 = np.einsum('bik,akj->abij', R, R)
            B = P2[:, :, 0, :].reshape(9, 4).T
            R_rows = nullspace_c(B, tol=1e-6)
            dims, _ = chain_dims_c(R_rows, maxL=6)
            Kw = np.einsum('abij,j->iab', P2, u0).reshape(4, 9)
            kw_s = np.linalg.svd(Kw, compute_uv=False)
            sols.append((sol.cost, dims, round(float(kw_s[-1]), 3)))
    print(f"[{label}] ({time.time()-t0:.1f}s) min_cost={min(costs):.3e}, solved={len(sols)}/6: {sols}")
