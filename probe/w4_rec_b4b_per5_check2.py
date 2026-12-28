import numpy as np

# Targeted probe on VM #2:
# Question A: When dim K = 4, g_3 = 4, g_4 = 3, L_z bijective, AND IsFF1DPeriodicQ h 5:
#   Can g_5 EVER be 1 or 2? Or can g_6 EVER be 0?
#   How to generate LOTS of examples with per5 >= 1 and dim K = 4?
#   TRICK: Start from a 5-periodic eigenstate Psi with T Psi = w Psi (w^5 = 1)
#   that has Schmidt rank <= 4 across (0,1)|(2,3,4)!!
#   Wait: HOW do we construct ALL 5-periodic states Psi with Schmidt rank 4 across (0,1)|(2,3,4)
#   and Schmidt rank 3 across (0)|(1,2,3,4)?
#   EASY!! A cyclic MPS with bond dim D (D=2, 3, 4)!!
#     Psi(a,b,c,d,e) = Tr(A_a A_b A_c A_d A_e)   (or with twist diag(1,w,...): T Psi = w Psi!)
#   Wait: ALSO check direct optimization / algebraic families:
#   Remember in a cyclic MPS of bond dim D:
#     S_2(Psi) <= span{ (A_a A_b)_{ij} } has dim <= D^2.
#     For D = 2: dim S_2(Psi) <= 4!
#     WAIT A SECOND!!
#     FOR BOND DIM D = 2, EVERY 5-SITE PERIODIC MPS Psi = Tr(A_a A_b A_c A_d A_e) HAS dim S_2(Psi) <= 4!!
#     AND IF dim S_2(Psi) = 4, IT IS AUTOMATICALLY FF FOR ALL L (via the SAME bond-dim-2 MPS!)!
#     Wait: what about D = 3 or D = 4 where dim S_2(Psi) = 4?
#
#   EVEN BETTER — TEST OUR EXACT STRUCTURAL CONJECTURE ON K_2, K_3, H!
#   Wait: in Branch 4B, we ALREADY know:
#     dim K = 4, dim G_3 = 4, dim G_4 = 3 (dim K2 = 1), L_z : A_2 -> A_3 bijective.
#     Let's sample 4x4 matrices (R_0, R_1, R_2) directly in the basis where:
#       - z = e_0 (so R_z = R_0)
#       - K2 = span{e_0} (dim 1)
#       - H = ker(l_Psi) = span{e_0, e_1, e_2} (dim 3), so l_Psi = e_3^*!
#       - R_0(H) <= H and (R_0)_{3,3} = w^{-1} (w^5 = 1)
#       - (R_a)_{3,0} = 0 for all a = 0, 1, 2 (since rho_a(K2) <= K3 <= H)
#       - R_0 u_0 = u_0 (so u_0 is a 1-eigenvector of R_0!)
#     AND inspect the exact algebra of K = span{ (R_b R_a)_{i,j} : i=1..3 }!
#
#   WAIT A SECOND!! STOP AND CHECK THIS RIGHT NOW IN PYTHON!
#   Let's also check ALL 25 hits from task-337 AND also search:
#     1) Sparse 5-relation systems over F_11 with g3=4, g4=3, g5 in {1, 2} -> check per5!
#     2) Random 3-dim G_4 -> wait: if dim K=4, g3=4, g4=3, and Psi in G_5^per has T Psi = w Psi
#        and dim S_2(Psi) = 4, then Phi_a(b,c,d,e) = Psi(a,b,c,d,e) spans G_4 (dim 3),
#        AND G_5^per has Psi!
#        WAIT A SECOND!
#        In the 25 hits of task-337, why was dim G_5 = 3?!
#        CHECK IF THEY HAD A PRODUCT STATE OR SMALLER SUBKERNEL S_2(Psi)!!

p = 11

def inv_mod(a, p=p):
    return pow(int(a) % p, p - 2, p)

def rref_mod(M, p=p):
    M = np.array(M, dtype=int) % p
    m, n = M.shape
    pivs = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        inv = inv_mod(M[r, c], p)
        M[r] = (M[r] * inv) % p
        for i in range(m):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c)
        r += 1
    return M, pivs

def nullspace_mod(M, p=p):
    R, pivs = rref_mod(M, p)
    m, n = R.shape
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = []
    for f in free:
        v = np.zeros(n, dtype=int)
        v[f] = 1
        for i, c in enumerate(pivs):
            v[c] = (-R[i, f]) % p
        basis.append(v)
    return np.array(basis, dtype=int) if basis else np.zeros((0, n), dtype=int)

def rank_mod(M, p=p):
    _, pivs = rref_mod(M, p)
    return len(pivs)

def compute_chain_dims(R_rows, maxL=6, p=p):
    G = nullspace_mod(R_rows, p)
    dims = [3, len(G)]
    Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L - 1]
        g_prev = len(prev)
        if g_prev == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=int)
            dims.append(0)
            continue
        prev_r = prev.reshape(g_prev, 3**(L - 2), 3)
        eqs = []
        for r_vec in R_rows:
            r_mat = r_vec.reshape(3, 3)
            M = np.einsum('isa,ab->sib', prev_r, r_mat) % p
            eqs.append(M.reshape(3**(L - 2), g_prev * 3))
        E = np.vstack(eqs) % p
        ns = nullspace_mod(E, p)
        if len(ns) == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=int)
            dims.append(0)
        else:
            ns_r = ns.reshape(len(ns), g_prev, 3)
            new_G = np.einsum('nib,ij->njb', ns_r, prev) % p
            Gs[L] = new_G.reshape(len(ns), 3**L)
            dims.append(len(ns))
    return dims, Gs

def periodic_space(R_rows, G_L, L, p=p):
    if len(G_L) == 0:
        return np.zeros((0, 3**L), dtype=int)
    g = len(G_L)
    Gr = G_L.reshape(g, 3, 3**(L - 2), 3)
    eqs = []
    for r_vec in R_rows:
        r_mat = r_vec.reshape(3, 3)
        M = np.einsum('nbma,ab->mn', Gr, r_mat) % p
        eqs.append(M)
    E = np.vstack(eqs) % p
    ns = nullspace_mod(E, p)
    if len(ns) == 0:
        return np.zeros((0, 3**L), dtype=int)
    return (ns @ G_L) % p

def has_bijective_z(G3, p=p):
    G3r = G3.reshape(len(G3), 3, 9)
    for z in [[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1],[1,2,3],[2,5,7]]:
        M = np.einsum('a,iax->ix', np.array(z), G3r) % p
        if rank_mod(M, p) == len(G3):
            return True, z
    return False, None

# TEST A: Generate 5-periodic states from random bond-dim-2,3,4 cyclic MPS and check dim S_2(Psi) == 4!
rng = np.random.default_rng(123)
found_stats = {}
for D in [2, 3]:
    for trial in range(1500):
        # Sparse or dense DxD matrices
        if trial % 2 == 0:
            A = rng.integers(0, p, size=(3, D, D))
        else:
            A = np.zeros((3, D, D), dtype=int)
            for a in range(3):
                for _ in range(D + 1):
                    A[a, rng.integers(0, D), rng.integers(0, D)] = rng.integers(1, p)
        # Compute 5-site tensor Psi(a,b,c,d,e) = Tr(A_a A_b A_c A_d A_e)
        # Wait: fast via products!
        # P2[a,b] = A_a @ A_b  (shape 9, D, D)
        P2 = np.einsum('aij,bjk->abik', A, A).reshape(9, D, D) % p
        P3 = np.einsum('aij,bjk,ckl->abcil', A, A, A).reshape(27, D, D) % p
        # Psi_mat[ab, cde] = Tr(P2[ab] @ P3[cde])
        Psi_mat = np.einsum('mij,nji->mn', P2, P3) % p
        r2 = rank_mod(Psi_mat, p)
        if r2 != 4:
            continue
        # K = col space of Psi_mat (dim 4 in F_p^9), so R = nullspace(Psi_mat^T) (dim 5)
        R = nullspace_mod(Psi_mat.T, p)
        dims, Gs = compute_chain_dims(R, maxL=6, p=p)
        key = (D, tuple(dims))
        found_stats[key] = found_stats.get(key, 0) + 1
print("Cyclic MPS (D=2,3) with dim S_2(Psi) = 4 -> chain dims:")
for k, v in sorted(found_stats.items()):
    print(f"  D={k[0]}, dims={list(k[1])}: count={v}")

# TEST B: Direct search over ALL sparse 5-relations with (g2,g3,g4) = (4,4,3) AND g5 in {1, 2}!
print("\n=== TEST B: Targeted search for (4,4,3, g5 in {1,2}, g6) ===")
# Use Hessenberg / near-Hessenberg or K with known g3=4, g4=3!
# Specifically: sample 4x4 matrices R0, R1, R2 with R_a[2,0]=0, R_a[3,0]=0 (which forces dim K2 >= 1 and g4 <= 3!)
# Wait: EVEN BETTER! We can generate K DIRECTLY from 4x4 matrices R0, R1, R2 having:
#   - R_a[3, 0] = 0 for all a (since K2 = span{e0}, K3 <= {x3=0}!)
#   - R_0[3, 1] = R_0[3, 2] = 0, R_0[3, 3] = w_inv (since R_0(H) <= H!)
#   - Wait: K = span{ (R_b R_a)_{i, j} : i in {1,2,3}, j in {0..3} } MUST have dim <= 4!
# Let's check how often random R_0, R_1, R_2 with that EXACT block shape give dim K = 4!
# Even simpler: check the Hessenberg family AND the general g3=4, g4=3 family over F_11:
# Notice that if dim K = 4, g3 = 4, g4 = 3, g5 = 1 or 2, AND g6 = 0:
# In ANY such example (like K_0, ucol0, and the 13 hits from w4_rec_branch4b_deep.py),
# let's check WHY per5 = 0!
# Let's generate 20 examples of (4, 4, 3, 1, 0) and (4, 4, 3, 2, 0) and check:
#   (1) Is there ANY example of (4, 4, 3, 2, 0) at all?
#   (2) For EVERY example of (4, 4, 3, 1, 0), compute the unique Psi in G_5(h) and check:
#       - dim S_2(Psi), dim S_3(Psi), dim S_4(Psi)
#       - Whether Psi is cyclic (T Psi = w Psi), and if not, WHY!

cnt_443 = 0
cnt_443_1 = 0
cnt_443_2 = 0
cnt_443_per5_g5le2 = 0
for trial in range(15000):
    # Random 5-row sparse relations (weight 1-2) over F_7 (smaller field -> way more hits!)
    R = np.zeros((5, 9), dtype=int)
    for i in range(5):
        k = 1 if rng.random() < 0.55 else 2
        cols = rng.choice(9, size=k, replace=False)
        vals = rng.integers(1, 7, size=k)
        R[i, cols] = vals
    if rank_mod(R, 7) != 5:
        continue
    dims, Gs = compute_chain_dims(R, maxL=6, p=7)
    if dims[2] == 4 and dims[3] == 3:
        cnt_443 += 1
        if dims[4] == 1:
            cnt_443_1 += 1
        elif dims[4] == 2:
            cnt_443_2 += 1
        if dims[4] in (1, 2):
            P5 = periodic_space(R, Gs[5], 5, 7)
            if len(P5) > 0:
                cnt_443_per5_g5le2 += 1
                bij, z = has_bijective_z(Gs[3], 7)
                # Also compute S_2(Psi) for first Psi in P5
                Psi = P5[0]
                s2_dim = rank_mod(Psi.reshape(9, 27), 7)
                s4_dim = rank_mod(Psi.reshape(3, 81), 7)
                print(f"  HIT! dims={dims}, per5={len(P5)}, bij={bij}, s2={s2_dim}, s4={s4_dim}")
                if dims[5] == 0:
                    print("  !!! COUNTEREXAMPLE TO g6=0 & per5>0 !!!")
                    print("  R =", R.tolist())
print(f"F_7 sparse 15k: (4,4,3,*)={cnt_443}, g5=1:{cnt_443_1}, g5=2:{cnt_443_2}, per5>0 & g5<=2:{cnt_443_per5_g5le2}")
