import numpy as np

# Alternating-projection explorer for the ENTIRE complex algebraic variety:
#   V_w = { Psi in (C^3)^{\otimes 5} : T Psi = w Psi, rank(Psi_{(0,1)|(2,3,4)}) <= 4 }
# For every converged Psi (err < 1e-10) with dim S_2(Psi) = 4,
# compute K = S_2(Psi) and the exact open chain dimensions (g_2, g_3, g_4, g_5, g_6)
# and periodic-5 dimension!

def shift_tensor(Psi):
    # (T Psi)(s0,s1,s2,s3,s4) = Psi(s1,s2,s3,s4,s0)
    return np.transpose(Psi, (1, 2, 3, 4, 0))

def proj_cyclic(Psi, w):
    acc = np.zeros_like(Psi, dtype=complex)
    cur = Psi.copy()
    w_pow = 1.0 + 0j
    for k in range(5):
        acc += w_pow * cur
        cur = shift_tensor(cur)
        w_pow *= np.conj(w)  # T^k Psi = w^k Psi -> sum w^{-k} T^k Psi
    return acc / 5.0

def proj_rank4(Psi):
    M = Psi.reshape(9, 27)
    U, s, Vh = np.linalg.svd(M, full_matrices=False)
    s[4:] = 0.0
    return (U * s) @ Vh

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
            # Orthonormalize rows of new_G for numerical stability
            Q, _ = np.linalg.qr(new_G.reshape(len(ns), 3**L).T)
            Gs[L] = Q.T
            dims.append(len(ns))
    return dims, Gs

rng = np.random.default_rng(7)
for label, w in [("w=1", 1.0 + 0j), ("w=e^{2pi i/5}", np.exp(2j * np.pi / 5))]:
    conv = 0
    dim_counts = {}
    specials = []
    for trial in range(150):
        Psi = rng.standard_normal((3,3,3,3,3)) + 1j * rng.standard_normal((3,3,3,3,3))
        Psi = proj_cyclic(Psi, w)
        Psi /= np.linalg.norm(Psi)
        for it in range(1500):
            p1 = proj_rank4(Psi).reshape(3,3,3,3,3)
            p2 = proj_cyclic(2 * p1 - Psi, w)
            Psi = Psi + p2 - p1
            if it % 100 == 99:
                nrm = np.linalg.norm(Psi)
                if nrm < 1e-12:
                    break
                Psi /= nrm
                p1c = proj_rank4(Psi).reshape(3,3,3,3,3)
                p2c = proj_cyclic(p1c, w)
                err = np.linalg.norm(p1c - p2c)
                if err < 1e-10:
                    Psi = p2c / np.linalg.norm(p2c)
                    break
        M = Psi.reshape(9, 27)
        s = np.linalg.svd(M, compute_uv=False)
        cyc_err = np.linalg.norm(shift_tensor(Psi) - w * Psi)
        if s[4] < 1e-8 and cyc_err < 1e-8:
            rk = int(np.sum(s > 1e-5))
            if rk == 4:
                conv += 1
                U, sv, Vh = np.linalg.svd(M, full_matrices=True)
                R_rows = U[:, 4:].conj().T  # 5 x 9 annihilator of col space K
                dims, Gs = chain_dims_c(R_rows, maxL=6)
                s4 = int(np.sum(np.linalg.svd(Psi.reshape(3, 81), compute_uv=False) > 1e-5))
                # Sanity check: Psi MUST be annihilated by R_rows on all 5 bonds!
                err_b = np.max(np.abs(R_rows @ M))
                assert err_b < 1e-6, f"R_rows @ M err={err_b}"
                key = (tuple(dims), s4)
                dim_counts[key] = dim_counts.get(key, 0) + 1
                if dims[3] == 3 or dims[5] == 0:
                    specials.append((dims, s4, sv[:5]))
    print(f"=== {label}: converged rank-4 = {conv}/60 ===")
    for k, v in sorted(dim_counts.items()):
        print(f"  dims={list(k[0])}, dim_S4={k[1]}: count={v}")
    if specials:
        print("  SPECIALS:", specials[:5])

# ALSO TEST: Constrained to dim G_4 <= 3 (by ALSO projecting or penalizing? Wait:
# notice s4 = dim S_4(Psi) <= 3 is AUTOMATIC for a qutrit! So every Psi already has dim S_4 <= 3!)
# WAIT A SECOND!! Let's check why ALL converged rank-4 Psi had whatever dims they got!
