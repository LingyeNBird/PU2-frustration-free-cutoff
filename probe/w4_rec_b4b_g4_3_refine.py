import numpy as np
from scipy.optimize import least_squares
import time

# Run max_nfev=250 on w=1 (seeds 0..4, starting with seed 77's trial 3!) and w=e^{2pi i/5}
# AND print EVERY individual residual component at the best point so we see WHAT prevents cost=0
# OR see an exact solution if one exists!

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

def residuals(x, w, detail=False):
    R, u0 = unpack(x, w)
    P2 = np.einsum('bik,akj->abij', R, R)
    M_all = P2[:, :, :3, :].reshape(9, 12).T
    B = M_all[:4]
    e_b3 = np.linalg.norm(B[3]) - 1.0
    Q, _ = np.linalg.qr(B.T)
    proj_M = M_all[4:].T - Q @ (Q.conj().T @ M_all[4:].T)
    e_u0 = R[0] @ u0 - u0
    Kw = np.einsum('abij,j->iab', P2, u0).reshape(4, 9)
    proj_Kw = Kw.T - Q @ (Q.conj().T @ Kw.T)
    s_kw = np.linalg.svd(Kw, compute_uv=False)
    e_skw = 4.0 * max(0.0, 0.25 - s_kw[-1])
    s_B = np.linalg.svd(B, compute_uv=False)
    e_sB = 4.0 * max(0.0, 0.25 - s_B[-1])
    M3 = P2[:, :, 3, :].reshape(9, 4)
    proj_M3 = M3 - Q @ (Q.conj().T @ M3)
    m3_out = np.linalg.norm(proj_M3)
    e_m3 = 4.0 * max(0.0, 0.5 - m3_out)
    v1 = np.einsum('aij,j->ai', R, u0)
    v2 = np.einsum('bij,aj->abi', R, v1)
    v3 = np.einsum('cij,abj->abci', R, v2)
    v4 = np.einsum('dij,abcj->abcdi', R, v3)
    Psi = np.einsum('ej,abcdj->abcde', R[:, 0, :], v4)
    e_psi_n = np.linalg.norm(Psi) - 1.0
    T_Psi = np.transpose(Psi, (1, 2, 3, 4, 0))
    err_cyc = (T_Psi - w * Psi).ravel()
    Psi_mat = Psi.reshape(9, 27)
    proj_Psi = Psi_mat - Q @ (Q.conj().T @ Psi_mat)
    if detail:
        return {
            'b3': abs(e_b3), 'M': np.linalg.norm(proj_M), 'u0': np.linalg.norm(e_u0),
            'Kw': np.linalg.norm(proj_Kw), 's_kw': float(s_kw[-1]), 's_B': float(s_B[-1]),
            'm3_out': float(m3_out), 'cyc': np.linalg.norm(err_cyc), 'Psi_K': np.linalg.norm(proj_Psi),
            's2': np.linalg.svd(Psi_mat, compute_uv=False)[:5].round(4).tolist()
        }
    res = [e_b3, e_skw, e_sB, e_m3, e_psi_n]
    for arr in [proj_M.ravel(), e_u0, proj_Kw.ravel(), err_cyc, proj_Psi.ravel()]:
        res.extend(arr.real); res.extend(arr.imag)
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
inits_w1 = [rng.standard_normal(80) * 0.5 for _ in range(5)]
inits_w5 = [rng.standard_normal(80) * 0.5 for _ in range(5)]
# Test w=1 trial 3 (the 0.0118 one!) and trial 0, and w=w5 trial 2 & 4
for label, w, x0 in [("w=1 t3", 1.0+0j, inits_w1[3]), ("w=1 t0", 1.0+0j, inits_w1[0]),
                      ("w=w5 t2", np.exp(2j*np.pi/5), inits_w5[2]), ("w=w5 t4", np.exp(2j*np.pi/5), inits_w5[4])]:
    sol = least_squares(residuals, x0, args=(w,), method='trf', max_nfev=200, ftol=1e-13, xtol=1e-13)
    det = residuals(sol.x, w, detail=True)
    print(f"[{label}] ({time.time()-t0:.1f}s) cost={sol.cost:.3e} detail={det}")
    if sol.cost < 1e-8:
        R, u0 = unpack(sol.x, w)
        P2 = np.einsum('bik,akj->abij', R, R)
        B = P2[:, :, 0, :].reshape(9, 4).T
        R_rows = nullspace_c(B, tol=1e-5)
        dims, _ = chain_dims_c(R_rows, maxL=6)
        print(f"   EXACT SOL! dims={dims}")
