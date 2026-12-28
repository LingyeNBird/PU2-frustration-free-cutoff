import numpy as np
from scipy.optimize import least_squares
import time

# ULTRA-CLEAN TEST ON VM #2:
# Remember EVERY Branch 4B Periodic-5 state Psi with T Psi = w Psi, dim S_2(Psi) = 4,
# dim K = 4, dim G_3 = 4, L_{e_0} bijective MUST have the EXACT form:
#   Psi(a, b, c, d, e) = v(b, c)^T P_a v(d, e)
# where V = [v(b,c)] is 4 x 9 (rank 4, rowspace = K), P_0, P_1, P_2 are 4 x 4 with P_0 = I_4?
# WAIT A SECOND!!
# Can we gauge P_0?! Under V -> G V (G in GL_4), P_a -> (G^{-1})^T P_a G^{-1}!
# That's CONGRUENCE (not similarity!), so P_0 doesn't become I_4 unless P_0 is symmetric —
# Wait: P_0 is INVERTIBLE, so we can just fix P_0's scale (||P_0|| = 1, s_min(P_0) >= 0.3)
# AND fix V to be orthonormal rows? Even simpler: keep V (4x9, 4 rows of K) and P_0, P_1, P_2 (3 x 4 x 4)!
#
# EVEN BETTER: Test TWO things in 20 seconds:
# Part 1: Find solutions of v(b,c)^T P_a v(d,e) = w^{-1} v(c,d)^T P_b v(e,a) WITH:
#         - rank(V) = 4, rank(P_0) = 4
#         - dim G_3(K) = 4  (enforced by singular value #5 of the 15x27 constraint matrix on G_3!
#           Wait: G_3 = nullspace of the 30x27 relation matrix on 3 sites; dim G_3 = 4 iff rank(E_3) = 23!
#           Actually, since S_3(Psi) <= G_3 has dim 4, dim G_3 >= 4 ALWAYS!
#           So dim G_3 = 4 IFF s_{23}(E_3) >= 0.1!! (the 23rd singular value of E_3 is nonzero!))
#         - dim G_4(K) = 3  (since S_4(Psi) <= G_4 has dim 3, dim G_4 = 3 IFF s_{78}(E_4) >= 0.05!!
#           Wait: E_4 is on 3^4=81 vars, even simpler: on G_3 (dim 4), G_4 is nullspace of the
#           15 x 12 matrix E_{3->4}! Since dim G_4 >= 3 (from S_4(Psi)), dim G_4 <= 3 IFF
#           s_9(E_{3->4}) >= 0.1 (rank >= 9 out of 12 cols)!!)
#
# OMG!! THAT PENALTY IS TINY (15 x 12 MATRIX SVD!!) AND 100% EXACT!!
# Check:
#   - E_3 is (30 x 27): dim G_3 = 4 iff svd(E_3)[22] > 0! (indices 0..22 are top 23 SVs!)
#   - Better: express G_3 inside K \otimes C^3 (12-dim!) -> E_{2->3} is (15 x 12)!!
#     Wait: K \otimes C^3 has dim 4*3 = 12! Bond (1, 2) imposes 3 * 5 = 15 linear equations on K \otimes C^3!
#     So G_3 = nullspace(E_{2->3}) where E_{2->3} is ONLY 15 x 12!!
#     dim G_3 = 4 IFF rank(E_{2->3}) = 8, i.e., svd(E_{2->3})[7] > 0!!
#   - And G_4 inside G_3 \otimes C^3 (12-dim!) has E_{3->4} of size 45 x 12 (or 15 x 12 via K on bond (2,3) -> 9*5=45? No, bond (2,3) on G_3 \otimes C^3 has prefix length 2, wait: prefix lies in K (dim 4)? No, prefix in C^9 -> 9*5 = 45 x 12, TINY!).
#     dim G_4 = 3 IFF rank(E_{3->4}) = 9, i.e., svd(E_{3->4})[8] > 0!!

def nullspace_c(A, tol=1e-7):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    rk = int(np.sum(s > tol))
    return Vh[rk:].conj()

def get_K_R_from_V(V):
    # V: 4 x 9, rows span K -> orthonormalize rows via QR on V.T
    Q, _ = np.linalg.qr(V.T)  # 9 x 4, cols are orthonormal basis of K
    K_basis = Q.T  # 4 x 9
    # R_rows: 5 x 9 annihilator of K (R_rows @ K_basis.T = 0)
    U, _, _ = np.linalg.svd(K_basis.T, full_matrices=True)
    R_rows = U[:, 4:].conj().T  # 5 x 9
    return K_basis, R_rows

def E23_matrix(K_basis, R_rows):
    # K_basis: (4, 3, 3), R_rows: (5, 3, 3)
    Kr = K_basis.reshape(4, 3, 3)
    Rr = R_rows.reshape(5, 3, 3)
    # eq for (r_idx, s0): sum_{i, b, c} coeff[i, c] * Kr[i, s0, b] * Rr[r_idx, b, c] = 0
    M = np.einsum('iab,rbc->raic', Kr, Rr)  # (5, 3, 4, 3)
    return M.reshape(15, 12)

def E34_matrix(G3, R_rows):
    # G3: (g3, 9, 3), R_rows: (5, 3, 3)
    g3 = len(G3)
    G3r = G3.reshape(g3, 9, 3)
    Rr = R_rows.reshape(5, 3, 3)
    M = np.einsum('ipb,rbc->rpic', G3r, Rr)  # (5, 9, g3, 3)
    return M.reshape(45, g3 * 3)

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

# Parameters: V (4 x 9 = 36 complex) + P (3 x 4 x 4 = 48 complex) = 84 complex = 168 real!
# Wait: reduce gauge redundancy! Fix P_0? No, keep 84 complex? Wait: 168 real vars makes FD Jacobian 168 evals.
# Even smarter: fix V's first 4 cols to I_4? No, V might have zero cols.
# Just use analytical-speed numpy (each eval is ~0.3ms, 168 evals = 50ms per iter, 30 iters = 1.5s per trial!!).

def unpack_vp(x):
    c = x[:84] + 1j * x[84:]
    V = c[:36].reshape(4, 9)
    P = c[36:].reshape(3, 4, 4)
    return V, P

def residuals_vp(x, w, force_g4_3=True):
    V, P = unpack_vp(x)
    Vr = V.reshape(4, 3, 3)  # (i, b, c)
    # Psi(a, b, c, d, e) = sum_{i, j} Vr[i, b, c] * P[a, i, j] * Vr[j, d, e]
    # Fast: tmp[a, b, c, j] = sum_i Vr[i, b, c] * P[a, i, j]
    tmp = np.einsum('ibc,aij->abcj', Vr, P)
    Psi = np.einsum('abcj,jde->abcde', tmp, Vr)
    nrm = np.linalg.norm(Psi)
    T_Psi = np.transpose(Psi, (1, 2, 3, 4, 0))
    err_cyc = (T_Psi - w * Psi).ravel()
    # Rank constraints on V and P[0]
    sV = np.linalg.svd(V, compute_uv=False)
    sP0 = np.linalg.svd(P[0], compute_uv=False)
    # Also compute exact G_3 and G_4 penalties!
    K_basis, R_rows = get_K_R_from_V(V)
    E23 = E23_matrix(K_basis, R_rows)
    s23 = np.linalg.svd(E23, compute_uv=False)  # len 12; rank=8 iff s23[7] > 0!
    res = [
        nrm - 1.0,
        3.0 * max(0.0, 0.3 - sV[-1]),
        3.0 * max(0.0, 0.3 - sP0[-1]),
        3.0 * max(0.0, 0.15 - s23[7]),  # force dim G_3 <= 4!
    ]
    if force_g4_3:
        # Take the 4 smallest right singular vectors of E23 (approx G_3!)
        _, _, Vh23 = np.linalg.svd(E23, full_matrices=True)
        ns23 = Vh23[8:].conj()  # 4 x 12
        G3 = np.einsum('nic,ip->npc', ns23.reshape(4, 4, 3), K_basis).reshape(4, 27)
        Q3, _ = np.linalg.qr(G3.T)
        E34 = E34_matrix(Q3.T, R_rows)
        s34 = np.linalg.svd(E34, compute_uv=False)  # len 12; rank >= 9 iff s34[8] > 0!
        res.append(3.0 * max(0.0, 0.15 - s34[8]))  # force dim G_4 <= 3!
    res.extend(err_cyc.real)
    res.extend(err_cyc.imag)
    return np.array(res, dtype=float)

t0 = time.time()
rng = np.random.default_rng(2026)
for label, w, fg4 in [
    ("w=1, g4<=4 (sanity)", 1.0+0j, False),
    ("w=1, g3=4 & g4=3", 1.0+0j, True),
    ("w=w5, g3=4 & g4=3", np.exp(2j*np.pi/5), True),
]:
    costs = []
    for t in range(4):
        x0 = rng.standard_normal(168) * 0.5
        sol = least_squares(residuals_vp, x0, args=(w, fg4), method='trf', max_nfev=80)
        costs.append(sol.cost)
        if sol.cost < 1e-6:
            V, P = unpack_vp(sol.x)
            _, R_rows = get_K_R_from_V(V)
            dims, _ = chain_dims_c(R_rows, maxL=6)
            print(f"  [{label}] SOLVED t={t}: cost={sol.cost:.2e}, dims={dims}")
    print(f"[{label}] ({time.time()-t0:.1f}s) costs={[round(float(c), 5) for c in costs]}")
