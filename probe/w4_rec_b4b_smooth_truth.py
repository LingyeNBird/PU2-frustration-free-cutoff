import numpy as np
from scipy.optimize import minimize
import time

# 100% SMOOTH (NO QR, NO SINGULAR VECTORS!) truth test on VM #2 for:
#   Does ANY (R_rows in C^{5x9}, Psi in C^{3^5}) exist with:
#     1. T Psi = w Psi (exact linear subspace, parameterized by orbit reps!)
#     2. R_rows @ Psi.reshape(9, 27) = 0  (so Psi in G_5^per(R_rows)!)
#     3. rank(R_rows) = 5  (dim K = 4)
#     4. dim S_2(Psi) = 4  (s_3(Psi.reshape(9,27)) >= 0.15)
#     5. dim G_3(R_rows) = 4  (rank(E_3) = 23, i.e. s_22(E_3) >= 0.08)
#     6. dim G_4(R_rows) = 3  (rank(E_4) = 78, i.e. s_77(E_4) >= 0.05)
#
# Use L-BFGS-B with finite-diff OR fast Powell/BFGS? Wait: how many variables?
# R_rows: 5 x 9 = 45 complex = 90 real!
# Wait: given R_rows, we don't even have to parameterize Psi separately if we want, OR
# keep Psi parameterized by its 51 (w=1) / 48 (w!=1) cyclic orbits!
# EVEN BETTER: Given R_rows (90 real vars), the linear map L_per5(R_rows) on the 51-dim (or 48-dim)
# cyclic eigenspace has size (5*27) x 51 = 135 x 51!!
# ITS SMALLEST SINGULAR VALUE s_min(L_per5(R_rows)) IS ZERO IFF THERE EXISTS Psi != 0 WITH T Psi = w Psi IN G_5^per!!
# **OMG!! STOP EVERYTHING!! READ THAT!!**
# FOR A FIXED R_rows (ONLY 45 COMPLEX = 90 REAL VARIABLES, ZERO Psi VARIABLES!!):
#   - E_per5(R_rows) is a 135 x 51 (or 135 x 48) matrix!
#     s_min(E_per5) == 0  <=>  exists Psi != 0 with T Psi = w Psi in G_5^per(R_rows)!
#   - E_3(R_rows) is a 30 x 27 matrix!
#     dim G_3 == 4  <=>  s_23(E_3) == 0 AND s_22(E_3) > 0!
#   - E_4(R_rows) is a 135 x 81 matrix!
#     dim G_4 == 3  <=>  s_78(E_4) == 0 AND s_77(E_4) > 0!
#   - And to avoid s_2(Psi) <= 3: check s_2(Psi) after convergence (or check ALL solutions found)!
# EVERY SINGLE QUANTITY IS A PURE SINGULAR VALUE OF A SMALL MATRIX BUILT DIRECTLY FROM R_rows!!
# 100% SMOOTH (NO QR, NO PHASE JUMPS!), ONLY 90 REAL VARIABLES!!

def build_cyclic_basis(w):
    # Orthonormal basis B_w of {Psi in C^{243} : T Psi = w Psi}, shape (243, d_w)
    seen = set()
    cols = []
    for idx in range(243):
        if idx in seen:
            continue
        # Decode base 3
        s = []
        x = idx
        for _ in range(5):
            s.append(x % 3); x //= 3
        s = tuple(reversed(s))
        # Generate orbit under left shift T: (s1,s2,s3,s4,s0)
        orb = []
        cur = s
        for k in range(5):
            orb.append(cur)
            cur = cur[1:] + (cur[0],)
        orb_idxs = [sum(c[j] * (3**(4-j)) for j in range(5)) for c in orb]
        for oi in orb_idxs:
            seen.add(oi)
        # Check if T^k = id on orbit is compatible with w^k = 1
        # Orbit size is 1 (constant word) or 5 (non-constant)!
        if len(set(orb_idxs)) == 1:
            if abs(w - 1.0) < 1e-9:
                v = np.zeros(243, dtype=complex)
                v[orb_idxs[0]] = 1.0
                cols.append(v)
        else:
            # T(v)[s] = v[T s] = w v[s] -> v[T^k s0] = w^k v[s0]
            v = np.zeros(243, dtype=complex)
            for k, oi in enumerate(orb_idxs):
                v[oi] = (np.conj(w) ** k) / np.sqrt(5.0)
            cols.append(v)
    B = np.column_stack(cols)  # 243 x d_w
    # Verify T B = w B
    for j in range(B.shape[1]):
        t = B[:, j].reshape(3,3,3,3,3)
        err = np.linalg.norm(np.transpose(t, (1,2,3,4,0)) - w * t)
        assert err < 1e-12
    return B

B_w1 = build_cyclic_basis(1.0 + 0j)
B_w5 = build_cyclic_basis(np.exp(2j * np.pi / 5))
print(f"Cyclic bases built: d(w=1)={B_w1.shape[1]}, d(w=w5)={B_w5.shape[1]}")

# Precompute tensor contractions for E_3 (30 x 27), E_4 (135 x 81), and E_per5 (135 x d_w)!
# E_3 on (a, b, c): bond (0, 1) is R \otimes I_3 (15 x 27), bond (1, 2) is I_3 \otimes R (15 x 27).
# E_4 on (a, b, c, d): R \otimes I_9 (45 x 81), I_3 \otimes R \otimes I_3 (45 x 81), I_9 \otimes R (45 x 81).
I3 = np.eye(3, dtype=complex)
I9 = np.eye(9, dtype=complex)

def build_E3(R):
    # R: 5 x 9
    return np.vstack([np.kron(R, I3), np.kron(I3, R)])  # 30 x 27

def build_E4(R):
    return np.vstack([
        np.kron(R, I9),
        np.kron(np.kron(I3, R), I3),
        np.kron(I9, R)
    ])  # 135 x 81

def build_Eper5(R, B_w):
    # On T Psi = w Psi, bond (0, 1) vanishes iff ALL 5 bonds vanish!
    # Bond (0, 1): (R \otimes I_27) @ B_w -> reshape B_w as (9, 27, d_w), contract R (5, 9) -> (5, 27, d_w) -> (135, d_w)!
    Br = B_w.reshape(9, 27, B_w.shape[1])
    M = np.einsum('ri,ikd->rkd', R, Br)
    return M.reshape(135, B_w.shape[1])

def nullspace_c(A, tol=1e-6):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    rk = int(np.sum(s > tol))
    return Vh[rk:].conj()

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

# Fast loss function on R (90 real vars):
# Target: dim K = 4, dim G_3 = 4, dim G_4 = 3, per5(w) >= 1!
# Wait: normalize rows of R to unit norm so R cannot shrink to 0!
def loss_fn(x, B_w, target_g4=3):
    R = (x[:45] + 1j * x[45:]).reshape(5, 9)
    # Normalize each row of R
    norms = np.linalg.norm(R, axis=1, keepdims=True) + 1e-12
    R = R / norms
    sR = np.linalg.svd(R, compute_uv=False)
    s3 = np.linalg.svd(build_E3(R), compute_uv=False)  # len 27; dim G_3 = 4 => s3[23:] = 0, s3[22] > 0
    s4 = np.linalg.svd(build_E4(R), compute_uv=False)  # len 81; dim G_4 = 3 => s4[78:] = 0, s4[77] > 0
    sp5 = np.linalg.svd(build_Eper5(R, B_w), compute_uv=False)  # len d_w; per5 >= 1 => sp5[-1] = 0
    loss = (
        np.sum(s3[23:]**2)            # dim G_3 >= 4
        + np.sum(s4[81 - target_g4:]**2)  # dim G_4 >= target_g4
        + 5.0 * (sp5[-1]**2)          # per5(w) >= 1
        + 5.0 * max(0.0, 0.3 - sR[-1])**2     # rank R = 5
        + 5.0 * max(0.0, 0.12 - s3[22])**2    # dim G_3 <= 4
        + 5.0 * max(0.0, 0.08 - s4[81 - target_g4 - 1])**2  # dim G_4 <= target_g4!
    )
    return float(loss)

# Test SANITY (target_g4 = 4) and TARGET (target_g4 = 3) for w=1 and w=w5!
# Use Nelder-Mead? No, 90 vars -> L-BFGS-B is blazingly fast with analytic or 2-point grad!
# Wait: 90 vars * 1ms per eval = 90ms per grad! 80 iters = 7 seconds per trial!
t0 = time.time()
rng = np.random.default_rng(314)
for label, B_w, tg4, ntrials in [
    ("SANITY w=1 g4=4", B_w1, 4, 2),
    ("TARGET w=1 g4=3", B_w1, 3, 4),
    ("TARGET w=w5 g4=3", B_w5, 3, 4),
]:
    print(f"\n=== {label} ===")
    for t in range(ntrials):
        x0 = rng.standard_normal(90)
        res = minimize(loss_fn, x0, args=(B_w, tg4), method='L-BFGS-B', options={'maxiter': 80, 'ftol': 1e-15})
        R = (res.x[:45] + 1j * res.x[45:]).reshape(5, 9)
        R = R / (np.linalg.norm(R, axis=1, keepdims=True) + 1e-12)
        if res.fun < 1e-6:
            dims, Gs = chain_dims_c(R, maxL=6, tol=1e-4)
            # Extract Psi in Eper5 nullspace and compute s2(Psi) and bijective_z!
            E5 = build_Eper5(R, B_w)
            _, sp5, Vh5 = np.linalg.svd(E5, full_matrices=True)
            coeff = Vh5[-1].conj()
            Psi = B_w @ coeff
            s2_sv = np.linalg.svd(Psi.reshape(9, 27), compute_uv=False)
            s2 = int(np.sum(s2_sv > 1e-3))
            # Check bijective z on G3
            bij = False
            if dims[2] == 4:
                G3r = Gs[3].reshape(4, 3, 9)
                for z in [[1,0,0],[0,1,0],[0,0,1],[1,2,3]]:
                    M = np.einsum('a,iax->ix', np.array(z), G3r)
                    if np.linalg.svd(M, compute_uv=False)[-1] > 1e-4:
                        bij = True; break
            print(f"  t={t} ({time.time()-t0:.1f}s) SOLVED! loss={res.fun:.2e}, dims={dims}, s2={s2} ({s2_sv[:5].round(3).tolist()}), bij={bij}")
        else:
            s3 = np.linalg.svd(build_E3(R), compute_uv=False)
            s4 = np.linalg.svd(build_E4(R), compute_uv=False)
            sp5 = np.linalg.svd(build_Eper5(R, B_w), compute_uv=False)
            print(f"  t={t} ({time.time()-t0:.1f}s) loss={res.fun:.3e}, s3[22:25]={s3[22:25].round(3)}, s4[77:80]={s4[77:80].round(3)}, sp5[-1]={sp5[-1]:.3e}")
