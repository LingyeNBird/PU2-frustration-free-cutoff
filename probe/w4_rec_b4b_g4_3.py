import numpy as np
from scipy.optimize import least_squares
import time

# Ultra-focused 20s test on VM #2:
# Test whether ANY canonical Branch 4B Periodic-5 system (R0, R1, R2, u0) can satisfy ALL of:
#   1. row_0(R0)=(w,0,0,0), row_0(R1)=(0,1,0,0), row_0(R2)=(0,0,1,0)
#   2. ||M_{0,3}|| = 1 (K2 not rho-invariant), s_min(B) >= 0.2 (dim K = 4)
#   3. M_{i,j} in K for i=0,1,2, j=0..3
#   4. R0 u0 = u0, Kw in K, s_min(Kw) >= 0.2 (Kw spans K -> faithful A_2!)
#   5. M_{3, :} NOT all in K: ||proj_{K^\perp}(M_{3, :})|| >= 0.5  (FORCES g_4 <= 3, NOT g_4 = 4!)
#   6. T Psi = w Psi, ||Psi|| = 1, AND Psi satisfies ALL 5 bonds of K (already automatic from 3 & 4!)
#      Wait: check explicitly! Is bond (1, 2) of Psi automatic? Let's INCLUDE bond (1, 2) residual explicitly too!
#      Wait: bond (4, 0) is wrap-around = T Psi = w Psi + bond (0, 1)!
#      So checking ALL 4 open bonds of Psi + T Psi = w Psi guarantees Psi in G_5^per(h)!!
#   7. Also check explicitly: does Psi have s2 = 4, and what are dims = [3, g2, g3, g4, g5, g6]?!

def unpack(x, w):
    c = x[:40] + 1j * x[40:]
    R = np.zeros((3, 4, 4), dtype=complex)
    R[0, 0, :] = [w, 0, 0, 0]
    R[1, 0, :] = [0, 1, 0, 0]
    R[2, 0, :] = [0, 0, 1, 0]
    R[:, 1:, :] = c[:36].reshape(3, 3, 4)
    u0 = c[36:40]
    return R, u0

def nullspace_c(A, tol=1e-7):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    rk = int(np.sum(s > tol))
    return Vh[rk:].conj()

def residuals(x, w):
    R, u0 = unpack(x, w)
    P2 = np.einsum('bik,akj->abij', R, R)  # (a, b, i, j)
    M_all = P2[:, :, :3, :].reshape(9, 12).T  # (12, 9)
    B = M_all[:4]  # (4, 9)
    res = [np.linalg.norm(B[3]) - 1.0]
    # Orthonormal basis Q of colspace(B.T) (shape 9 x 4)
    Q, _ = np.linalg.qr(B.T)
    # Projection error of M_all[4:] onto colspace(Q):
    proj_M = M_all[4:].T - Q @ (Q.conj().T @ M_all[4:].T)
    res.extend(proj_M.ravel().real); res.extend(proj_M.ravel().imag)
    # R0 u0 = u0
    e_u0 = R[0] @ u0 - u0
    res.extend(e_u0.real); res.extend(e_u0.imag)
    # Kw in K and full rank
    Kw = np.einsum('abij,j->iab', P2, u0).reshape(4, 9)
    proj_Kw = Kw.T - Q @ (Q.conj().T @ Kw.T)
    res.extend(proj_Kw.ravel().real); res.extend(proj_Kw.ravel().imag)
    s_kw = np.linalg.svd(Kw, compute_uv=False)
    res.append(4.0 * max(0.0, 0.25 - s_kw[-1]))
    s_B = np.linalg.svd(B, compute_uv=False)
    res.append(4.0 * max(0.0, 0.25 - s_B[-1]))
    # FORCE M_{3, :} NOT IN K (so K_2 != 0, i.e., g_4 <= 3!)
    M3 = P2[:, :, 3, :].reshape(9, 4)  # (9, 4)
    proj_M3 = M3 - Q @ (Q.conj().T @ M3)
    m3_out = np.linalg.norm(proj_M3)
    res.append(4.0 * max(0.0, 0.5 - m3_out))
    # Psi(a,b,c,d,e) = (R_e R_d R_c R_b R_a u0)[0]
    v1 = np.einsum('aij,j->ai', R, u0)
    v2 = np.einsum('bij,aj->abi', R, v1)
    v3 = np.einsum('cij,abj->abci', R, v2)
    v4 = np.einsum('dij,abcj->abcdi', R, v3)
    Psi = np.einsum('ej,abcdj->abcde', R[:, 0, :], v4)
    res.append(np.linalg.norm(Psi) - 1.0)
    T_Psi = np.transpose(Psi, (1, 2, 3, 4, 0))
    err_cyc = (T_Psi - w * Psi).ravel()
    res.extend(err_cyc.real); res.extend(err_cyc.imag)
    # Also enforce bond (0, 1) of Psi lies in K (Psi.reshape(9, 27) lies in colspace(Q))!
    # Combined with T Psi = w Psi, this enforces ALL 5 bonds of Psi!
    Psi_mat = Psi.reshape(9, 27)
    proj_Psi = Psi_mat - Q @ (Q.conj().T @ Psi_mat)
    res.extend(proj_Psi.ravel().real); res.extend(proj_Psi.ravel().imag)
    return np.array(res, dtype=float)

def chain_dims_c(R_rows, maxL=6, tol=1e-5):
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
rng = np.random.default_rng(77)
for label, w in [("w=1", 1.0+0j), ("w=e^{2pi i/5}", np.exp(2j*np.pi/5))]:
    costs = []
    for t in range(5):
        x0 = rng.standard_normal(80) * 0.5
        sol = least_squares(residuals, x0, args=(w,), method='trf', max_nfev=40)
        costs.append(sol.cost)
        if sol.cost < 1e-6:
            R, u0 = unpack(sol.x, w)
            P2 = np.einsum('bik,akj->abij', R, R)
            B = P2[:, :, 0, :].reshape(9, 4).T
            R_rows = nullspace_c(B, tol=1e-5)
            dims, _ = chain_dims_c(R_rows, maxL=6)
            v1 = np.einsum('aij,j->ai', R, u0)
            v2 = np.einsum('bij,aj->abi', R, v1)
            v3 = np.einsum('cij,abj->abci', R, v2)
            v4 = np.einsum('dij,abcj->abcdi', R, v3)
            Psi = np.einsum('ej,abcdj->abcde', R[:, 0, :], v4)
            s2 = int(np.sum(np.linalg.svd(Psi.reshape(9, 27), compute_uv=False) > 1e-4))
            print(f"  [{label}] SOLVED t={t}: cost={sol.cost:.2e}, dims={dims}, s2={s2}")
    print(f"[{label}] ({time.time()-t0:.1f}s) costs={[round(c,4) for c in costs]}")
