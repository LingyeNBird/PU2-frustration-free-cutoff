import numpy as np
from scipy.optimize import least_squares
import time

t0 = time.time()

def nullspace_c(A, tol=1e-7):
    _, s, Vh = np.linalg.svd(A, full_matrices=True)
    return Vh[int(np.sum(s > tol)):].conj()

def chain_dims_c(R_rows, maxL=6, tol=1e-5):
    G = nullspace_c(R_rows, tol)
    dims = [3, len(G)]; Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L-1]; g = len(prev)
        if g == 0: Gs[L] = np.zeros((0, 3**L), dtype=complex); dims.append(0); continue
        prev_r = prev.reshape(g, 3**(L-2), 3)
        E = np.vstack([np.einsum('isa,ab->sib', prev_r, r.reshape(3,3)).reshape(3**(L-2), g*3) for r in R_rows])
        ns = nullspace_c(E, tol)
        if len(ns) == 0: Gs[L] = np.zeros((0, 3**L), dtype=complex); dims.append(0)
        else:
            Q, _ = np.linalg.qr(np.einsum('nib,ij->njb', ns.reshape(len(ns), g, 3), prev).reshape(len(ns), 3**L).T)
            Gs[L] = Q.T; dims.append(len(ns))
    return dims

# Test 2B1 and 2B2 with FULL M10, M20, M1j, M2j in K (21 complex vars = 18 + c0,c1,c2)
# AND check: for EVERY converged solution, what is (dims, M0_in_K, det_R0, has_rank1_in_K)?
rng = np.random.default_rng(123)
for w_name, wv in [("w=1", 1.0+0j), ("w=zeta5", np.exp(2j*np.pi/5))]:
    for mode in ["2B1", "2B2"]:
        def res_full(x, wv=wv, m=mode):
            c = x[:21] + 1j * x[21:]
            b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, c0, c1, c2 = c
            U = np.array([[h0/wv**2, b0/wv, g0/wv], [h1/wv**2, b1/wv, g1/wv], [h2/wv**2, b2/wv, g2/wv]], dtype=complex)
            D = np.array([[f0/wv**2, d0/wv, e0/wv], [f1/wv**2, d1/wv, e1/wv], [f2/wv**2, d2/wv, e2/wv]], dtype=complex)
            I3 = np.eye(3, dtype=complex)
            cv = np.array([c0, c1, c2], dtype=complex)
            gm = np.array([1.0, 0.0, 0.0], dtype=complex)
            al = np.array([0.0, 1.0, 0.0], dtype=complex) if m == "2B1" else np.array([0.0, 0.0, 1.0], dtype=complex)
            # j=0 equations
            m20_c2 = -U @ cv + (b2*I3 - b0*U) @ al + (g2*I3 - g0*U) @ gm
            m20_c1 = -D @ cv + (b1*I3 - b0*D) @ al + (g1*I3 - g0*D) @ gm
            t20 = m20_c2[0]
            if m == "2B1":
                m10_c2 = (d2*I3 - d0*U) @ al + (e2*I3 - e0*U) @ gm
                m10_c1 = cv + (d1*I3 - d0*D) @ al + (e1*I3 - e0*D) @ gm
                t10 = m10_c2[0]
                Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/wv)*I3 - (f0/wv)*U
                t1 = Eq3[0, :]
                Q = -(d1*I3 - d0*D) @ D - (e1*I3 - e0*D) @ U - (f1/wv)*I3 + (f0/wv)*D + np.outer(al, t1)
                Eq1 = -U @ Q + (b2*I3 - b0*U) @ D + (g2*I3 - g0*U) @ U + (h2/wv)*I3 - (h0/wv)*U
                Eq2 = -D @ Q + (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/wv)*I3 - (h0/wv)*D
                t2 = Eq1[0, :]
                eqs = [
                    *Eq3[1,:], *Eq3[2,:], *Eq1[1,:], *Eq1[2,:], *Eq2[0,:], *(Eq2[1,:]-t2), *Eq2[2,:],
                    m10_c2[1], m10_c2[2], m10_c1[0], m10_c1[1]-t10, m10_c1[2],
                    m20_c2[1], m20_c2[2], m20_c1[0], m20_c1[1]-t20, m20_c1[2],
                ]
            else:
                m10_c2 = cv + (d2*I3 - d0*U) @ al + (e2*I3 - e0*U) @ gm
                m10_c1 = (d1*I3 - d0*D) @ al + (e1*I3 - e0*D) @ gm
                t10 = m10_c1[2]
                Eq4 = (d1*I3 - d0*D) @ D + (e1*I3 - e0*D) @ U + (f1/wv)*I3 - (f0/wv)*D
                t1 = Eq4[2, :]
                Q = -(d2*I3 - d0*U) @ D - (e2*I3 - e0*U) @ U - (f2/wv)*I3 + (f0/wv)*U + np.outer(gm, t1)
                Eq1 = -U @ Q + (b2*I3 - b0*U) @ D + (g2*I3 - g0*U) @ U + (h2/wv)*I3 - (h0/wv)*U
                Eq2 = -D @ Q + (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/wv)*I3 - (h0/wv)*D
                t2 = Eq1[0, :]
                eqs = [
                    *Eq4[0,:], *Eq4[1,:], *Eq1[1,:], *Eq1[2,:], *Eq2[0,:], *Eq2[1,:], *(Eq2[2,:]-t2),
                    m10_c1[0], m10_c1[1], m10_c2[0]-t10, m10_c2[1], m10_c2[2],
                    m20_c2[1], m20_c2[2], m20_c1[0], m20_c1[1], m20_c1[2]-t20,
                ]
            res = []
            for e in eqs: res.append(e.real); res.append(e.imag)
            return np.array(res, dtype=float)
        stats = {}
        for t in range(15):
            x0 = rng.standard_normal(42) * 0.7
            sol = least_squares(res_full, x0, method='trf', max_nfev=150)
            if sol.cost < 1e-10:
                c = sol.x[:21] + 1j * sol.x[21:]
                b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, c0, c1, c2 = c
                M33 = np.array([[wv**2, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
                M31 = np.array([[0, d0, b0], [wv, d1, b1], [0, d2, b2]], dtype=complex)
                M32 = np.array([[0, e0, g0], [0, e1, g1], [wv, e2, g2]], dtype=complex)
                M30 = np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=complex) if mode == "2B1" else np.array([[0, 0, 1], [0, 0, 0], [0, 1, 0]], dtype=complex)
                K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
                R_rows = nullspace_c(K)
                dims = tuple(chain_dims_c(R_rows, maxL=6))
                # Also check det(R0)
                U = np.array([[h0/wv**2, b0/wv, g0/wv], [h1/wv**2, b1/wv, g1/wv], [h2/wv**2, b2/wv, g2/wv]], dtype=complex)
                D = np.array([[f0/wv**2, d0/wv, e0/wv], [f1/wv**2, d1/wv, e1/wv], [f2/wv**2, d2/wv, e2/wv]], dtype=complex)
                I3 = np.eye(3, dtype=complex)
                if mode == "2B1":
                    Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/wv)*I3 - (f0/wv)*U
                    Q = -(d1*I3 - d0*D) @ D - (e1*I3 - e0*D) @ U - (f1/wv)*I3 + (f0/wv)*D + np.outer([0,1,0], Eq3[0,:])
                else:
                    Eq4 = (d1*I3 - d0*D) @ D + (e1*I3 - e0*D) @ U + (f1/wv)*I3 - (f0/wv)*D
                    Q = -(d2*I3 - d0*U) @ D - (e2*I3 - e0*U) @ U - (f2/wv)*I3 + (f0/wv)*U + np.outer([1,0,0], Eq4[2,:])
                R0 = np.array([[c0, wv*Q[0,1], wv*Q[0,2], wv**2*Q[0,0]],
                               [0, d0, e0, f0],
                               [1, b0, g0, h0],
                               [0, 0, 0, wv]], dtype=complex)
                det_nz = abs(np.linalg.det(R0)) > 1e-4
                key = (dims, det_nz)
                stats[key] = stats.get(key, 0) + 1
        print(f"  {w_name} {mode}: {stats}")

print(f"Done in {time.time()-t0:.2f}s")
