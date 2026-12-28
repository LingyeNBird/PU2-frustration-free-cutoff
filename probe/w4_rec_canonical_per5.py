import numpy as np

# Probe our EXACT canonical basis for Branch 4B Periodic-5!
# Suppose dim K = 4, dim G_3 = 4, dim G_4 = 3 (dim K2 = 1), L_z bijective,
# Psi in G_5^per \ {0}, T Psi = w Psi (w^5 = 1), dim S_2(Psi) = 4, K2 not rho-invariant.
# Then in basis {b_0, b_1, b_2, b_3} of A_2 dual to {e_0=psi_0, e_1=T_1 psi_0, e_2=T_2 psi_0, e_3} of G_2,
# with physical basis changed so z = e_0 (so rho_z = rho_0):
#   row_0(rho_0) = (w, 0, 0, 0)
#   row_0(rho_1) = (0, 1, 0, 0)
#   row_0(rho_2) = (0, 0, 1, 0)
#   M_{i, j}(a, b) = (rho_b @ rho_a)[i, j] in K for all i in {0, 1, 2}, j in {0, 1, 2, 3}.
#   M_{0, 0}, M_{0, 1}, M_{0, 2}, M_{0, 3} are LINEARLY INDEPENDENT and form a BASIS of K!
#   Notice:
#     M_{0, j}(a, 0) = w * (rho_a)[0, j]
#     M_{0, j}(a, 1) = (rho_a)[1, j]
#     M_{0, j}(a, 2) = (rho_a)[2, j]
#   WAIT A SECOND!!
#   STOP EVERYTHING AND LOOK AT M_{0, 3}(a, b)!!
#   M_{0, 3}(a, 0) = 0 for ALL a = 0, 1, 2!
#   M_{0, 3}(a, 1) = (rho_a)[1, 3]
#   M_{0, 3}(a, 2) = (rho_a)[2, 3]
#   NOW CHECK: WHAT IS THE MATRIX OF ALL 12 VECTORS M_{i, j} (i=0,1,2; j=0..3) IN K?!
#   Wait: EVERY M_{i, j} (i=1,2; j=0..3) MUST BE A LINEAR COMBINATION OF M_{0,0}, M_{0,1}, M_{0,2}, M_{0,3}!!
#   Look at column b = 0 of M_{i, j}:
#     M_{i, j}(a, 0) = (rho_0 @ rho_a)[i, j]!!
#   Therefore the coefficients of M_{0,0}, M_{0,1}, M_{0,2} in M_{i, j} are UNIQUELY FIXED by column b = 0:
#     c_0 = w^{-2} (rho_0 @ rho_a|_{a=0})[i, j] = w^{-2} (rho_0^2)[i, j]
#     c_1 = w^{-1} (rho_0 @ rho_1)[i, j]
#     c_2 = w^{-1} (rho_0 @ rho_2)[i, j]
#   AND THEN FOR EVERY i in {1, 2}, j in {0, 1, 2, 3}, THERE EXISTS A SCALAR c_{i, j} SUCH THAT:
#     M_{i, j} - c_0 M_{0, 0} - c_1 M_{0, 1} - c_2 M_{0, 2} = c_{i, j} * M_{0, 3}!!
#   HOLD EVERYTHING!!
#   LOOK AT WHAT THAT SAYS FOR THE 3x3 BLOCK OF M_{i, j}!!
#   WAIT A SECOND!!
#   EVEN BETTER: WHAT DOES **K_3** LOOK LIKE IN THIS BASIS?!
#   Remember:
#     - K2 = span{b_3}
#     - H = ker(l_Psi) = span{b_1, b_2, b_3}
#     - K2 <= K3 <= H < A_2!
#     - If dim K3 = 3 (g_5 = 1), then K3 = H = span{b_1, b_2, b_3}!
#     - Wait: ALSO, we STILL have the CYCLIC SHIFT CONDITION ON Psi itself!!
#       Psi(a, b, c, d, e) = (rho_e rho_d rho_c rho_b rho_a u_0)_0!!
#       Wait: remember rho_0(u_0) = u_0!
#       Let's check ALL 4-dim K's arising from ANY Psi with T Psi = w Psi!
#
# Wait: FIRST, let's check if ANY 5-periodic eigenstate Psi (T Psi = w Psi, w^5 = 1) over F_11
# can have dim S_2(Psi) = 4 AND dim G_4(h) = 3!
# HOW to search directly over Psi in (F_11^3)^5?!
# WAIT A SECOND!!
# Let's parametrize a general K with M_{0,0}, M_{0,1}, M_{0,2}, M_{0,3}!!
# No, wait: look at the 4x4 matrices T_a = rho_a^T acting on G_2 = span{e_0, e_1, e_2, e_3}!
# We ALREADY know column 0 of T_a:
#   T_0 e_0 = w e_0,  T_1 e_0 = e_1,  T_2 e_0 = e_2!
# What about T_a e_1 and T_a e_2?!
# Remember (T_b T_a e_0)(c, d) = chi_z(c, d, b, a)!
# WAIT A SECOND!!
# LOOK AT THE 9 VECTORS v_{a, b} := T_b T_a e_0 in G_2 (a, b in {0, 1, 2})!!
# Since e_0 = psi_0, we ALREADY KNOW:
#   v_{0, 0} = w^2 e_0
#   v_{0, 1} = w e_1
#   v_{0, 2} = w e_2
#   v_{1, b} = T_b e_1
#   v_{2, b} = T_b e_2
# NOW REMEMBER:
#   For EVERY fixed (c, d), the 3x3 matrix B(b, a) = chi_z(c, d, b, a) = v_{a, b}(c, d) LIES IN K = G_2!!
#   **WAIT A SECOND!! STOP EVERYTHING!!**
#   **THAT MEANS FOR EVERY LINEAR FUNCTIONAL r IN R = K^\perp (5 INDEPENDENT RELATIONS!):**
#     sum_{b, a} r(b, a) * v_{a, b} = 0  in G_2!!
#   AND SIMULTANEOUSLY, SINCE v_{a, b} = T_b T_a e_0 = sum_k c_k e_k:
#     The 4 vectors (b, a) -> (v_{a, b} in coord k) (for k = 0, 1, 2, 3) ALL LIE IN K!!
#   WAIT A SECOND!!
#   LOOK AT THE 4 COORDINATES (k = 0, 1, 2, 3) OF THE 9 VECTORS v_{a, b} = T_b T_a e_0!!
#   Call C_k(b, a) := (T_b T_a e_0)_k  (a 3x3 matrix in (b, a) for each k = 0, 1, 2, 3)!
#   CHECK WHAT C_k(b, 0) IS (column a = 0 of C_k):
#     T_b T_0 e_0 = w T_b e_0 = (w^2 e_0 if b=0, w e_1 if b=1, w e_2 if b=2)!
#     SO:
#       C_0(b, 0) = (w^2, 0, 0)
#       C_1(b, 0) = (0, w, 0)
#       C_2(b, 0) = (0, 0, w)
#       C_3(b, 0) = (0, 0, 0)!!
#   **WAIT A SECOND!! STOP EVERYTHING!!**
#   LOOK AT C_k(b, a) vs M_{0, k}(a, b)!!
#   C_k(b, a) = (T_b T_a e_0)_k = <b_k, T_b T_a e_0> = <rho_a rho_b b_k, e_0> = M_{0, k}(b, a)!!
#   YES! C_k IS LITERALLY M_{0, k}!!
#   WAIT: M_{0, 3}(b, a) = (T_b T_a e_0)_3!!
#   NOW CHECK: DOES EVERY (c, d) -> (T_b T_a e_0)(c, d) LIE IN K IN **BOTH** (c, d) AND (b, a)?!
#   YES!! Because chi_z(c, d, b, a) lies in G_4(h), so:
#     - bond (0, 1) says (c, d) -> chi_z(c, d, b, a) in K
#     - bond (1, 2) says (d, b) -> chi_z(c, d, b, a) in K
#     - bond (2, 3) says (b, a) -> chi_z(c, d, b, a) in K!!
#   **WAIT A SECOND!! STOP!! READ THAT MIDDLE BULLET AGAIN!!**
#   - bond (0, 1): (c, d) -> (T_b T_a e_0)(c, d) in K
#   - bond (2, 3): (b, a) -> (T_b T_a e_0)(c, d) in K  (so C_0, C_1, C_2, C_3 in K!)
#   - **BOND (1, 2): (d, b) -> (T_b T_a e_0)(c, d) IN K!!**
#
#   WAIT A SECOND!! WHAT ABOUT **ALL FIVE** BONDS OF Psi(a, b, c, d, e)?!
#   Let's write a 15-line numerical test on VM #2 using numpy/scipy (or exact F_11 / C)
#   to inspect the EXACT structure of chi_z and T_a on ANY (4, 4, 3, g_5, g_6) with per5 > 0!
#   Wait: first, let's SEARCH directly for ANY dim-4 K with g3=4, g4=3, per5 > 0, AND dim S_2(Psi) = 4!
#   HOW? Start from K = span{M_0, M_1, M_2, M_3} where M_k = C_k (3x3 matrices) with:
#     M_0[:, 0] = [w^2, 0, 0]
#     M_1[:, 0] = [0, w, 0]
#     M_2[:, 0] = [0, 0, w]
#     M_3[:, 0] = [0, 0, 0]!!
#   LOOK HOW FEW PARAMETERS THAT HAS!!
#   Just 4 matrices whose first column is FIXED!! Let's sample THOSE over F_11 (and F_5, wait 5|10 so F_11 has 5th roots, F_3/F_7 have w=1)!

def inv_mod(a, p):
    return pow(int(a) % p, p - 2, p)

def rref_mod(M, p):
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

def nullspace_mod(M, p):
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

def rank_mod(M, p):
    _, pivs = rref_mod(M, p)
    return len(pivs)

def compute_chain_dims(R_rows, maxL=6, p=11):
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

def periodic_space(R_rows, G_L, L, p=11):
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

# WAIT A SECOND!
# In our canonical basis, look at K = span{M0, M1, M2, M3} where:
#   M0(b, 0) = (w^2, 0, 0),  M1(b, 0) = (0, w, 0),  M2(b, 0) = (0, 0, w),  M3(b, 0) = (0, 0, 0)!
# Notice M_k(b, a) = (T_b T_a e_0)_k, so for ANY basis of K in this form:
#   Let's test OVER F_11 (w=1 and w=3, where 3^5 = 243 = 1 mod 11) with SPARSE remaining entries!
#   Wait: EVEN MORE DIRECTLY, we know for ANY K = span{M0, M1, M2, M3} with M0[:,0]=[w^2,0,0], M1[:,0]=[0,w,0], M2[:,0]=[0,0,w], M3[:,0]=[0,0,0]:
#   What does cFirst(e_0) : G_3 -> G_2 do?!
#   A 3-site tensor Phi(a, b, c) has slices (b, c) in K and (a, b) in K!
#   Its cFirst(e_0)(Phi) is Phi(0, b, c) in K!
#   WAIT A SECOND!!
#   Look at the columns of M0, M1, M2, M3 at a = 0 (i.e. entries (b, 0) of M_k):
#   Wait: in M_k(b, a), the FIRST index is b (site 0) and the SECOND index is a (site 1)!
#   Wait: check that!!
#     M_{0, k}(a, b) = (rho_b rho_a)_{0, k}!
#     And in hM_mem: (fun p : Fin 3 x Fin 3 => (R p.2 * R p.1) i j) in K!
#     So p = (p.1, p.2) = (a, b), where p.1 = site 0 = a, p.2 = site 1 = b!!
#   CHECK COLUMN p.2 = 0 (i.e. b = 0, site 1 = 0!):
#     M_{0, k}(a, 0) = (rho_0 rho_a)_{0, k} = w * (rho_a)_{0, k} = (w^2 if a=k=0, w if a=k in {1,2}, 0 else)!
#   YES! For EVERY (a, 0):
#     M_0(a, 0) = [w^2, 0, 0]
#     M_1(a, 0) = [0, w, 0]
#     M_2(a, 0) = [0, 0, w]
#     M_3(a, 0) = [0, 0, 0]!!
#   That means the projection onto column `site_1 = 0` has rank 3 (on M_0, M_1, M_2) and kernel span{M_3}!
#
#   WAIT A SECOND!! STOP EVERYTHING!!
#   LOOK AT THE RIGHT-SLICE `site_1 = 0` OF `K`!
#   Since M_0, M_1, M_2 span ALL of `C^3 x {0}` in column `site_1 = 0`, EVERY 3x3 matrix M in K is determined
#   up to `M_3` by its `site_1 = 0` column!
#   NOW TEST OVER F_11 (w=1 and w=3) sampling sparse M_0, M_1, M_2, M_3 of this EXACT form!

rng = np.random.default_rng(999)
for p, w_list in [(5, [1]), (11, [1, 3])]:
    for w in w_list:
        hits_all = 0
        hits_g3_4 = 0
        hits_443 = 0
        hits_443_per5 = 0
        hits_443_per5_s2_4 = 0
        for trial in range(5000):
            # Build 4x9 matrix K in canonical form: col 0, 3, 6 are (a, 0) for a=0,1,2!
            K = np.zeros((4, 9), dtype=int)
            K[0, 0] = (w * w) % p  # (0, 0)
            K[1, 3] = w % p        # (1, 0)
            K[2, 6] = w % p        # (2, 0)
            # Fill remaining 6 cols (1,2,4,5,7,8) sparsely!
            rem_cols = [1, 2, 4, 5, 7, 8]
            for i in range(4):
                nnz = int(rng.choice([1, 2, 2, 3]))
                cs = rng.choice(rem_cols, size=nnz, replace=False)
                K[i, cs] = rng.integers(1, p, size=nnz)
            if not np.any(K[3]):
                continue
            R = nullspace_mod(K, p)
            if len(R) != 5:
                continue
            hits_all += 1
            dims, Gs = compute_chain_dims(R, maxL=6, p=p)
            if dims[2] == 4:
                hits_g3_4 += 1
                if dims[3] == 3:
                    hits_443 += 1
                    P5 = periodic_space(R, Gs[5], 5, p)
                    if len(P5) > 0:
                        hits_443_per5 += 1
                        # Check if any Psi in P5 has dim S_2(Psi) == 4
                        max_s2 = max(rank_mod(Psi.reshape(9, 27), p) for Psi in P5)
                        if max_s2 == 4:
                            hits_443_per5_s2_4 += 1
                            print(f"  [p={p},w={w}] FOUND s2=4! dims={dims}, per5={len(P5)}")
                        elif dims[4] <= 2:
                            print(f"  [p={p},w={w}] g5<=2, per5={len(P5)}, max_s2={max_s2}, dims={dims}")
        print(f"p={p}, w={w}: valid={hits_all}, g3=4:{hits_g3_4}, (4,4,3):{hits_443}, per5>0:{hits_443_per5}, s2=4:{hits_443_per5_s2_4}")
