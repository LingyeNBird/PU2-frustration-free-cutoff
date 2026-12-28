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
    return dims, Gs

def per_dim(R_rows, L, tol=1e-6):
    n = 3**L
    h = R_rows.conj().T @ R_rows
    H0 = np.kron(h, np.eye(3**(L-2), dtype=complex))
    perm = np.array([(s % (3**(L-1))) * 3 + (s // (3**(L-1))) for s in range(n)], dtype=int)
    H = H0.copy()
    cur = H0
    for _ in range(1, L):
        cur = cur[np.ix_(perm, perm)]
        H += cur
    evals = np.linalg.eigvalsh(H)
    return int(np.sum(evals < tol)), float(evals[0])

wv = np.exp(2j*np.pi/5)
def res_full(x):
    c = x[:21] + 1j * x[21:]
    b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, c0, c1, c2 = c
    U = np.array([[h0/wv**2, b0/wv, g0/wv], [h1/wv**2, b1/wv, g1/wv], [h2/wv**2, b2/wv, g2/wv]], dtype=complex)
    D = np.array([[f0/wv**2, d0/wv, e0/wv], [f1/wv**2, d1/wv, e1/wv], [f2/wv**2, d2/wv, e2/wv]], dtype=complex)
    I3 = np.eye(3, dtype=complex)
    cv = np.array([c0, c1, c2], dtype=complex)
    gm = np.array([1.0, 0.0, 0.0], dtype=complex)
    al = np.array([0.0, 1.0, 0.0], dtype=complex)
    m20_c2 = -U @ cv + (b2*I3 - b0*U) @ al + (g2*I3 - g0*U) @ gm
    m20_c1 = -D @ cv + (b1*I3 - b0*D) @ al + (g1*I3 - g0*D) @ gm
    t20 = m20_c2[0]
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
    res = []
    for e in eqs: res.append(e.real); res.append(e.imag)
    return np.array(res, dtype=float)

# Re-run with the exact same seed & trial loop!
rng = np.random.default_rng(123)
# Advance rng through w=1 2B1 (15 trials) and w=1 2B2 (15 trials)!
for _ in range(30):
    _ = rng.standard_normal(42)

for t in range(15):
    x0 = rng.standard_normal(42) * 0.7
    sol = least_squares(res_full, x0, method='trf', max_nfev=150)
    if sol.cost < 1e-10:
        c = sol.x[:21] + 1j * sol.x[21:]
        b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, c0, c1, c2 = c
        M33 = np.array([[wv**2, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
        M31 = np.array([[0, d0, b0], [wv, d1, b1], [0, d2, b2]], dtype=complex)
        M32 = np.array([[0, e0, g0], [0, e1, g1], [wv, e2, g2]], dtype=complex)
        M30 = np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=complex)
        K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
        R_rows = nullspace_c(K)
        dims, Gs = chain_dims_c(R_rows, maxL=6)
        if dims[3] == 3 and dims[5] == 0:
            print(f"\n=== HIT trial {t}! cost={sol.cost:.2e}, dims={dims} ===")
            for L in [2, 3, 4, 5]:
                pd, min_ev = per_dim(R_rows, L)
                print(f"  L={L}: per_dim={pd}, min_eval={min_ev:.3e}")
            # Check G_5 open ground state: is it cyclic?!
            psi5 = Gs[5][0]
            psi5_t = psi5.reshape(3,3,3,3,3)
            psi5_shift = np.transpose(psi5_t, (1,2,3,4,0)).ravel()
            ov = np.vdot(psi5, psi5_shift)
            print(f"  G_5 open state: |<psi, T psi>| = {abs(ov):.6f}, <psi, T psi> = {ov:.6f}, wv = {wv:.6f}")
            # Check bond (4, 0) norm of psi5!
            psi5_40 = np.transpose(psi5_t, (4, 0, 1, 2, 3)).reshape(9, 27)
            err40 = np.linalg.norm(R_rows @ psi5_40)
            print(f"  ||R_rows @ psi5_(4,0)|| = {err40:.3e}")
            # Check eigenvalues of R0!
            U = np.array([[h0/wv**2, b0/wv, g0/wv], [h1/wv**2, b1/wv, g1/wv], [h2/wv**2, b2/wv, g2/wv]], dtype=complex)
            D = np.array([[f0/wv**2, d0/wv, e0/wv], [f1/wv**2, d1/wv, e1/wv], [f2/wv**2, d2/wv, e2/wv]], dtype=complex)
            I3 = np.eye(3, dtype=complex)
            Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/wv)*I3 - (f0/wv)*U
            Q = -(d1*I3 - d0*D) @ D - (e1*I3 - e0*D) @ U - (f1/wv)*I3 + (f0/wv)*D + np.outer([0,1,0], Eq3[0,:])
            R0 = np.array([[c0, wv*Q[0,1], wv*Q[0,2], wv**2*Q[0,0]],
                           [0, d0, e0, f0],
                           [1, b0, g0, h0],
                           [0, 0, 0, wv]], dtype=complex)
            evs = np.linalg.eigvals(R0)
            print(f"  det(R0) = {np.linalg.det(R0):.4f}")
            print(f"  eigvals(R0) = {np.round(evs, 4)}")
            print(f"  w / eigvals(R0) = {np.round(wv / evs, 4)}")
            print(f"  b=({b0:.3f},{b1:.3f},{b2:.3f}), d=({d0:.3f},{d1:.3f},{d2:.3f}), e=({e0:.3f},{e1:.3f},{e2:.3f})")
            print(f"  f=({f0:.3f},{f1:.3f},{f2:.3f}), g=({g0:.3f},{g1:.3f},{g2:.3f}), h=({h0:.3f},{h1:.3f},{h2:.3f})")
            print(f"  c=({c0:.3f},{c1:.3f},{c2:.3f})")

print(f"\nDone in {time.time()-t0:.2f}s")
