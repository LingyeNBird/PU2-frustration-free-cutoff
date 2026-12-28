import numpy as np
import time

t0 = time.time()
# Check exact H_open and H_per eigenvalues at L=2..6 for Trial 5!
wv = np.exp(2j*np.pi/5)
from scipy.optimize import least_squares

def nullspace_c(A, tol=1e-10):
    _, s, Vh = np.linalg.svd(A, full_matrices=True)
    return Vh[int(np.sum(s > tol)):].conj()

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

rng = np.random.default_rng(123)
for _ in range(35): _ = rng.standard_normal(42)
x0 = rng.standard_normal(42) * 0.7
sol = least_squares(res_full, x0, method='trf', max_nfev=300, ftol=1e-15, xtol=1e-15, gtol=1e-15)
print("Refined cost:", sol.cost)
c = sol.x[:21] + 1j * sol.x[21:]
b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, c0, c1, c2 = c
print(f"Refined f0={f0:.3e}, e2={e2:.3e}, b0-d1={b0-d1:.3e}, f1-h0={f1-h0:.3e}")
M33 = np.array([[wv**2, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
M31 = np.array([[0, d0, b0], [wv, d1, b1], [0, d2, b2]], dtype=complex)
M32 = np.array([[0, e0, g0], [0, e1, g1], [wv, e2, g2]], dtype=complex)
M30 = np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=complex)
K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
# Exact orthogonal complement: R_rows @ K.T = 0 -> use K.conj()!
# Wait: SVD of K = U S Vh => K @ Vh[rk:].conj().T = 0 => (Vh[rk:]) @ K.T = 0?
# Wait: if v = Vh[k].conj(), then K @ v = 0 => v.T @ K.T = 0! So R_rows = Vh[4:].conj() satisfies R_rows @ K.T = 0!
_, sK, VhK = np.linalg.svd(K, full_matrices=True)
R_rows = VhK[4:].conj()
print("Check ||R_rows @ K.T||:", np.linalg.norm(R_rows @ K.T))
h = R_rows.conj().T @ R_rows  # kernel = {v : R_rows @ v = 0} = K!
print("Check ||h @ K.T||:", np.linalg.norm(h @ K.T))

for L in [2, 3, 4, 5, 6]:
    n = 3**L
    H0 = np.kron(h, np.eye(3**(L-2), dtype=complex))
    perm = np.array([(s % (3**(L-1))) * 3 + (s // (3**(L-1))) for s in range(n)], dtype=int)
    H_open = H0.copy()
    cur = H0
    for _ in range(1, L - 1):
        cur = cur[np.ix_(perm, perm)]
        H_open += cur
    H_per = H_open + cur[np.ix_(perm, perm)]
    ev_o = np.linalg.eigvalsh(H_open)[:5]
    ev_p = np.linalg.eigvalsh(H_per)[:5]
    print(f"L={L}: open evals[:4]={np.round(ev_o[:4], 8)}, per evals[:4]={np.round(ev_p[:4], 8)}")
print(f"Done in {time.time()-t0:.2f}s")
