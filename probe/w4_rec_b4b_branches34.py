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

# TEST 1: Check Branch 3 and Branch 4 of Case 1b (beta0=beta2=0, b1!=0, w=1)!
# Remember in Branch 3 & 4, we ALREADY solved U, and equation (3) says:
#   C1_mat = -g0 * D * U + (b1 - h0) * D + g1 * U + h1 * I_3  has RANK <= 1 (cols proportional to alpha)!
# Notice in Branch 3 & 4:
#   C1_mat = D * ((b1 - h0) I - g0 U) + (g1 U + h1 I)!
# Let's check what ((b1 - h0) I - g0 U) and (g1 U + h1 I) are in Branch 3 and Branch 4!
g0, g1, h0, b1 = sp.symbols('g0 g1 h0 b1')
for name, subs_dict in [
    ("Branch 3", {
        'b1': -h0/(g0 - 1),
        'g2': -h0*(g0 + 1)/(g0 - 1),
        'h1': g1*h0/(g0 - 1),
        'h2': -g0*h0**2/(g0 - 1)**2,
        'g0': g0, 'g1': g1, 'h0': h0
    }),
    ("Branch 4", {
        'b1': b1,
        'g2': sp.Integer(0),
        'h1': g1*(b1 - h0),
        'h2': b1*(-b1 + h0),
        'g0': sp.Integer(-1), 'g1': g1, 'h0': h0
    }),
]:
    U = sp.Matrix([
        [subs_dict['h0'], 0, subs_dict['g0']],
        [subs_dict['h1'], subs_dict['b1'], subs_dict['g1']],
        [subs_dict['h2'], 0, subs_dict['g2']]
    ])
    A_fac = sp.simplify((subs_dict['b1'] - subs_dict['h0']) * sp.eye(3) - subs_dict['g0'] * U)
    B_fac = sp.simplify(subs_dict['g1'] * U + subs_dict['h1'] * sp.eye(3))
    print(f"=== {name} ===")
    print("  det(U) =", sp.factor(U.det()))
    print("  charpoly(U) =", sp.factor(U.charpoly().as_expr()))
    print("  det(A_fac) =", sp.factor(A_fac.det()))
    # Check numerical sample of D solving D * A_fac + B_fac = alpha * v^T (rank 1)!
    rng = np.random.default_rng(7)
    seen = {}
    for _ in range(15):
        vals = {g0: rng.standard_normal()+1j*rng.standard_normal(),
                g1: rng.standard_normal()+1j*rng.standard_normal(),
                h0: rng.standard_normal()+1j*rng.standard_normal(),
                b1: rng.standard_normal()+1j*rng.standard_normal()}
        U_n = np.array(U.subs(vals).evalf(), dtype=complex)
        A_n = np.array(A_fac.subs(vals).evalf(), dtype=complex)
        B_n = np.array(B_fac.subs(vals).evalf(), dtype=complex)
        alpha = rng.standard_normal(3) + 1j * rng.standard_normal(3)
        v_vec = rng.standard_normal(3) + 1j * rng.standard_normal(3)
        if abs(np.linalg.det(A_n)) < 1e-6:
            # A_fac is singular! Look at its nullspace!
            continue
        D_n = (np.outer(alpha, v_vec) - B_n) @ np.linalg.inv(A_n)
        # Reconstruct K from U_n, D_n, alpha!
        # M33[:,0]=[1,0,0], M31[:,0]=[0,1,0], M32[:,0]=[0,0,1], M30[:,0]=[0,0,0]
        # col1 = D_n[:, col], col2 = U_n[:, col]!
        M33 = np.column_stack([[1,0,0], D_n[:,0], U_n[:,0]])
        M31 = np.column_stack([[0,1,0], D_n[:,1], U_n[:,1]])
        M32 = np.column_stack([[0,0,1], D_n[:,2], U_n[:,2]])
        M30 = np.column_stack([[0,0,0], alpha, [0,0,0]])
        K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
        R = nullspace_c(K)
        dims, _ = chain_dims_c(R, maxL=6)
        seen[tuple(dims)] = seen.get(tuple(dims), 0) + 1
    print(f"  numerical dims (when A_fac invertible): {seen}")
    if sp.simplify(A_fac.det()) == 0:
        print("  A_fac IS IDENTICALLY SINGULAR! A_fac =")
        print("   ", A_fac)
        print("  B_fac =")
        print("   ", B_fac)

print(f"Done in {time.time()-t0:.2f}s")
