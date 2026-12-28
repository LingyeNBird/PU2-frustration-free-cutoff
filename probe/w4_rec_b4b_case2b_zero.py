import sympy as sp
import numpy as np
from scipy.optimize import least_squares
import time

t0 = time.time()

# Verify that Case 2B1 (alpha = e1, gamma = e0) and Case 2B2 (alpha = e2, gamma = e0)
# collapse algebraically JUST LIKE Case 2A!!
w = sp.Symbol('w')
b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = sp.symbols(
    'b0 b1 b2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2'
)
c0, c1, c2 = sp.symbols('c0 c1 c2')
U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
I3 = sp.eye(3)
cvec = sp.Matrix([c0, c1, c2])

for name, a_vec, gm_vec in [
    ("2B1 (alpha=e1, gamma=e0)", sp.Matrix([0, 1, 0]), sp.Matrix([1, 0, 0])),
    ("2B2 (alpha=e2, gamma=e0)", sp.Matrix([0, 0, 1]), sp.Matrix([1, 0, 0])),
]:
    a0, a1, a2 = a_vec[0], a_vec[1], a_vec[2]
    gm0, gm1, gm2 = gm_vec[0], gm_vec[1], gm_vec[2]
    print(f"\n================ {name} ================")
    # Check j = 0 equations (M20 and M10)!
    # M20 col2: (gm2 I - gm0 U) c + (b2 I - b0 U) alpha + (g2 I - g0 U) gamma = t20 * gamma
    # M20 col1: (gm1 I - gm0 D) c + (b1 I - b0 D) alpha + (g1 I - g0 D) gamma = t20 * alpha
    # M10 col2: (a2 I - a0 U) c   + (d2 I - d0 U) alpha + (e2 I - e0 U) gamma = t10 * gamma
    # M10 col1: (a1 I - a0 D) c   + (d1 I - d0 D) alpha + (e1 I - e0 D) gamma = t10 * alpha
    m20_c2 = sp.simplify((gm2*I3 - gm0*U)*cvec + (b2*I3 - b0*U)*a_vec + (g2*I3 - g0*U)*gm_vec)
    m20_c1 = sp.simplify((gm1*I3 - gm0*D)*cvec + (b1*I3 - b0*D)*a_vec + (g1*I3 - g0*D)*gm_vec)
    m10_c2 = sp.simplify((a2*I3 - a0*U)*cvec + (d2*I3 - d0*U)*a_vec + (e2*I3 - e0*U)*gm_vec)
    m10_c1 = sp.simplify((a1*I3 - a0*D)*cvec + (d1*I3 - d0*D)*a_vec + (e1*I3 - e0*D)*gm_vec)
    # In 2B1: gamma = e0, alpha = e1!
    #   m10_c2 has ZERO cvec!! Rows 1 and 2 of m10_c2 MUST BE 0, and row 0 = t10!
    # In 2B2: gamma = e0, alpha = e2!
    #   m10_c1 has ZERO cvec!! Rows 0 and 1 of m10_c1 MUST BE 0, and row 2 = t10!
    print("  m10_c2 * w^2 =", [sp.factor(x * w**2) for x in m10_c2])
    print("  m10_c1 * w^2 =", [sp.factor(x * w**2) for x in m10_c1])
    print("  m20_c2 * w^2 =", [sp.factor(x * w**2) for x in m20_c2])
    print("  m20_c1 * w^2 =", [sp.factor(x * w**2) for x in m20_c1])

    # Also check the Q-free matrix equation!
    # In 2B1 (a=(0,1,0), gm=(1,0,0)):
    #   Eq3 = (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = e0 * t1^T  (rows 1, 2 = 0!)
    #   Eq4 = Q + (d1 I - d0 D) D + (e1 I - e0 D) U + (f1/w) I - (f0/w) D = e1 * t1^T  (solves Q!)
    # In 2B2 (a=(0,0,1), gm=(1,0,0)):
    #   Eq4 = (d1 I - d0 D) D + (e1 I - e0 D) U + (f1/w) I - (f0/w) D = e2 * t1^T  (rows 0, 1 = 0!)
    #   Eq3 = Q + (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = e0 * t1^T  (solves Q!)
    # WAIT: Look at det(R_0) in BOTH 2B1 and 2B2!
    # R_0 = [[c0, w Q[0,1], w Q[0,2], w^2 Q[0,0]], [0, d0, e0, f0], [1, b0, g0, h0], [0, 0, 0, w]]!
    # Let's also check numerically (w=1 and w=e^{2pi i/5}) what solutions exist for 2B1 and 2B2!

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

rng = np.random.default_rng(42)
for mode in ["2B1", "2B2"]:
    def res_fn(x, wv=1.0+0j, m=mode):
        c = x[:18] + 1j * x[18:]
        b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = c
        U = np.array([[h0/wv**2, b0/wv, g0/wv], [h1/wv**2, b1/wv, g1/wv], [h2/wv**2, b2/wv, g2/wv]], dtype=complex)
        D = np.array([[f0/wv**2, d0/wv, e0/wv], [f1/wv**2, d1/wv, e1/wv], [f2/wv**2, d2/wv, e2/wv]], dtype=complex)
        I3 = np.eye(3, dtype=complex)
        if m == "2B1":
            Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/wv)*I3 - (f0/wv)*U
            t1 = Eq3[0, :]
            Q = -(d1*I3 - d0*D) @ D - (e1*I3 - e0*D) @ U - (f1/wv)*I3 + (f0/wv)*D + np.outer([0, 1, 0], t1)
            Eq1 = -U @ Q + (b2*I3 - b0*U) @ D + (g2*I3 - g0*U) @ U + (h2/wv)*I3 - (h0/wv)*U
            Eq2 = -D @ Q + (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/wv)*I3 - (h0/wv)*D
            t2 = Eq1[0, :]
            eqs = [*Eq3[1,:], *Eq3[2,:], *Eq1[1,:], *Eq1[2,:], *Eq2[0,:], *(Eq2[1,:]-t2), *Eq2[2,:]]
        else:
            Eq4 = (d1*I3 - d0*D) @ D + (e1*I3 - e0*D) @ U + (f1/wv)*I3 - (f0/wv)*D
            t1 = Eq4[2, :]
            Q = -(d2*I3 - d0*U) @ D - (e2*I3 - e0*U) @ U - (f2/wv)*I3 + (f0/wv)*U + np.outer([1, 0, 0], t1)
            Eq1 = -U @ Q + (b2*I3 - b0*U) @ D + (g2*I3 - g0*U) @ U + (h2/wv)*I3 - (h0/wv)*U
            Eq2 = -D @ Q + (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/wv)*I3 - (h0/wv)*D
            t2 = Eq1[0, :]
            eqs = [*Eq4[0,:], *Eq4[1,:], *Eq1[1,:], *Eq1[2,:], *Eq2[0,:], *Eq2[1,:], *(Eq2[2,:]-t2)]
        res = []
        for e in eqs: res.append(e.real); res.append(e.imag)
        return np.array(res, dtype=float)
    dims_cnt = {}
    m0_stats = {}
    for t in range(15):
        x0 = rng.standard_normal(36) * 0.7
        sol = least_squares(res_fn, x0, args=(1.0+0j, mode), method='trf', max_nfev=180)
        if sol.cost < 1e-10:
            c = sol.x[:18] + 1j * sol.x[18:]
            b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = c
            M33 = np.array([[1, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
            M31 = np.array([[0, d0, b0], [1, d1, b1], [0, d2, b2]], dtype=complex)
            M32 = np.array([[0, e0, g0], [0, e1, g1], [1, e2, g2]], dtype=complex)
            if mode == "2B1":
                M30 = np.array([[0, 0, 1], [0, 1, 0], [0, 0, 0]], dtype=complex)
            else:
                M30 = np.array([[0, 0, 1], [0, 0, 0], [0, 1, 0]], dtype=complex)
            K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
            R_rows = nullspace_c(K)
            dims = tuple(chain_dims_c(R_rows, maxL=6))
            dims_cnt[dims] = dims_cnt.get(dims, 0) + 1
    print(f"\n=== Numeric {mode} (w=1, 15 trials): dims = {dims_cnt} ===")

print(f"\nDone in {time.time()-t0:.2f}s")
