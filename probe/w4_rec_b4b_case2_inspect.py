import numpy as np
from scipy.optimize import least_squares
import time

t0 = time.time()

def nullspace_c(A, tol=1e-7):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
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

# Inspect ONE Case 2A (3, 4, 4, 4, 4, 4) solution AND ONE (3, 4, 1, 0, 0, 0) solution!
def c2a_res18(x, w=1.0+0j):
    c = x[:18] + 1j * x[18:]
    b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = c
    U = np.array([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]], dtype=complex)
    D = np.array([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]], dtype=complex)
    I3 = np.eye(3, dtype=complex)
    Eq2 = (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/w)*I3 - (h0/w)*D
    Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/w)*I3 - (f0/w)*U
    Eq1_minus_4 = (-(b2*I3 - b0*U) @ D - (g2*I3 - g0*U) @ U - (h2/w)*I3 + (h0/w)*U
                   + (d1*I3 - d0*D) @ D + (e1*I3 - e0*D) @ U + (f1/w)*I3 - (f0/w)*D)
    eqs = [
        b0*d0 + e0*g0,
        -b0*d2 - e2*g0 + g1*w,
        -b1*d0 + d2*w - e0*g1,
        *Eq2[0, :], *Eq2[2, :],
        *Eq3[0, :], *Eq3[1, :],
        *Eq1_minus_4[0, :],
    ]
    det2 = d0*g0 - e0*b0
    res = [max(0.0, 0.3 - abs(det2))]
    for e in eqs: res.append(e.real); res.append(e.imag)
    return np.array(res, dtype=float)

rng = np.random.default_rng(7)
shown = set()
for t in range(15):
    x0 = rng.standard_normal(36) * 0.7
    sol = least_squares(c2a_res18, x0, args=(1.0+0j,), method='trf', max_nfev=200)
    if sol.cost < 1e-10:
        c = sol.x[:18] + 1j * sol.x[18:]
        b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = c
        M33 = np.array([[1, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
        M31 = np.array([[0, d0, b0], [1, d1, b1], [0, d2, b2]], dtype=complex)
        M32 = np.array([[0, e0, g0], [0, e1, g1], [1, e2, g2]], dtype=complex)
        M30 = np.array([[0, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=complex)
        K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
        R_rows = nullspace_c(K)
        dims, _ = chain_dims_c(R_rows, maxL=6)
        if tuple(dims) not in shown:
            shown.add(tuple(dims))
            print(f"\n=== Case 2A example dims={dims} ===")
            print(f"  b0={b0:.3f}, g0={g0:.3f}, d0={d0:.3f}, e0={e0:.3f}")
            print(f"  f0={f0:.3f}, f1={f1:.3f}, f2={f2:.3f}, h0={h0:.3f}, h1={h1:.3f}, h2={h2:.3f}")
            print(f"  d1={d1:.3f}, d2={d2:.3f}, e1={e1:.3f}, e2={e2:.3f}, b1={b1:.3f}, b2={b2:.3f}, g1={g1:.3f}, g2={g2:.3f}")
            # Check M_{0, j} in K? Reconstruct full R0, R1, R2 using Eq1 and Eq4!
            U = np.array([[h0, b0, g0], [h1, b1, g1], [h2, b2, g2]], dtype=complex)
            D = np.array([[f0, d0, e0], [f1, d1, e1], [f2, d2, e2]], dtype=complex)
            I3 = np.eye(3, dtype=complex)
            Eq2 = (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + h1*I3 - h0*D
            Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + f2*I3 - f0*U
            t2 = Eq2[1, :]
            t1 = Eq3[2, :]
            Q1 = -(b2*I3 - b0*U) @ D - (g2*I3 - g0*U) @ U - h2*I3 + h0*U + np.outer([0,0,1], t2)
            Q4 = -(d1*I3 - d0*D) @ D - (e1*I3 - e0*D) @ U - f1*I3 + f0*D + np.outer([0,1,0], t1)
            print(f"  ||Q1 - Q4|| = {np.linalg.norm(Q1 - Q4):.3e}")
            # Also check if there is a 2x2 block / commutator [U, D] or rank-1 matrix in K!
            print(f"  det([[d0,e0],[b0,g0]]) = {d0*g0 - e0*b0:.3f}, trace = {d0+g0:.3f}")
            print(f"  b0*d0={b0*d0:.3f}, e0*g0={e0*g0:.3f}, d0/e0={d0/e0 if abs(e0)>1e-4 else 'inf'}")

# ALSO CHECK: Case 2B1 (alpha = e1, gamma = (1, gm1, gm2)) AND Case 2B2 (alpha = e2, gamma = (1, gm1, gm2))!
# In Case 2B1: a0 = a2 = 0, a1 = 1; gm0 = 1!
# Eq (3) has ZERO Q: (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = gamma * t1^T!
# Eq (4) solves Q: Q = -(d1 I - d0 D) D - (e1 I - e0 D) U - (f1/w) I + (f0/w) D + e1 * t1^T!
# Then plug Q into Eq (1) and Eq (2) -> BOTH must equal gamma * t2^T and e1 * t2^T for the SAME t2^T!
def c2b1_res(x, w=1.0+0j):
    c = x[:20] + 1j * x[20:]
    b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, gm1, gm2 = c
    U = np.array([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]], dtype=complex)
    D = np.array([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]], dtype=complex)
    I3 = np.eye(3, dtype=complex)
    gam = np.array([1.0, gm1, gm2], dtype=complex)
    # Eq3 = gamma * t1^T => t1^T = Eq3[0, :], and Eq3[1,:] - gm1*t1 = 0, Eq3[2,:] - gm2*t1 = 0!
    Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/w)*I3 - (f0/w)*U
    t1 = Eq3[0, :]
    Q = -(d1*I3 - d0*D) @ D - (e1*I3 - e0*D) @ U - (f1/w)*I3 + (f0/w)*D + np.outer([0, 1, 0], t1)
    Eq1 = (gm2*I3 - U) @ Q + (b2*I3 - b0*U) @ D + (g2*I3 - g0*U) @ U + (h2/w)*I3 - (h0/w)*U
    Eq2 = (gm1*I3 - D) @ Q + (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/w)*I3 - (h0/w)*D
    t2 = Eq1[0, :]
    eqs = [
        *(Eq3[1, :] - gm1 * t1),
        *(Eq3[2, :] - gm2 * t1),
        *(Eq1[1, :] - gm1 * t2),
        *(Eq1[2, :] - gm2 * t2),
        *Eq2[0, :],
        *(Eq2[1, :] - t2),
        *Eq2[2, :],
    ]
    res = []
    for e in eqs: res.append(e.real); res.append(e.imag)
    return np.array(res, dtype=float)

print("\n=== Case 2B1 (alpha=e1, gamma=(1, gm1, gm2)) ===")
dims_2b1 = {}
for t in range(15):
    x0 = rng.standard_normal(40) * 0.6
    sol = least_squares(c2b1_res, x0, args=(1.0+0j,), method='trf', max_nfev=150)
    if sol.cost < 1e-10:
        c = sol.x[:20] + 1j * sol.x[20:]
        b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2, gm1, gm2 = c
        M33 = np.array([[1, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
        M31 = np.array([[0, d0, b0], [1, d1, b1], [0, d2, b2]], dtype=complex)
        M32 = np.array([[0, e0, g0], [0, e1, g1], [1, e2, g2]], dtype=complex)
        M30 = np.array([[0, 0, 1], [0, 1, gm1], [0, 0, gm2]], dtype=complex)
        K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
        R_rows = nullspace_c(K)
        dims, _ = chain_dims_c(R_rows, maxL=6)
        dims_2b1[tuple(dims)] = dims_2b1.get(tuple(dims), 0) + 1
print(f"  Case 2B1 solved dims (w=1): {dims_2b1}")
print(f"Done in {time.time()-t0:.2f}s")
