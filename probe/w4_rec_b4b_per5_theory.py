import numpy as np

# Fast algebraic probe on VM #2 for Branch 4B Periodic-5:
# dim K = 4, g_3 = 4, g_4 = 3 (dim K2 = 1), g_5 in {1, 2}, L_z : A_2 -> A_3 bijective, IsFF1DPeriodicQ h 5.
# Question 1: Under z = e_0 (so R_z = R_0) and L_z bijective:
#   - Does T\Psi = \omega \Psi ALWAYS give a contradiction with g_6 = 0?
#   - Specifically: what is the spectrum of R_0 = \rho_z in Branch 4B?
#   - Even better: check over F_p (e.g. p=11 where 5 | p-1 so 5th roots of unity exist!)
#     whether ANY 4x4 matrices R_0, R_1, R_2 with:
#       (a) R_0 has eigenvector u_0 (R_0 u_0 = u_0)
#       (b) K2 = span{e_0} (dim 1), K3 <= H = {x_3 = 0} (dim 3)
#       (c) R_0(H) <= H and (R_0)_{3,3} = \omega^{-1} (\omega^5 = 1)
#       (d) (R_a)_{3,0} = 0 for all a (since \rho_a(K2) <= K3 <= H)
#       (e) dim span{(R_b R_a)_{i,j} : i in {1,2,3}, j in {0,1,2,3}} <= 4
#       (f) M_{i} = (R_b R_a u_0)_i (i=0..3) are linearly independent (span K, dim 4)
#       (g) \Psi(a,b,c,d,e) = (R_e R_d R_c R_b R_a u_0)_3 is nonzero and T\Psi = \omega \Psi
#     can EVER have g_6 = 0 (or non-FF)!
#
# Wait: FIRST check the cyclic shift constraint on the 2-site matrices!
# Suppose \Psi \in G_5^per \ {0} has T\Psi = \omega \Psi.
# Notice \ell(\rho_e \rho_d \rho_c \rho_b \rho_a u_0) = \Psi(a,b,c,d,e).
# Let's check for K_0, ucol0, AND random dim-4 K with g3=4, g4=3, g5 in {1,2}, g6=0:
#   1) What is the minimal polynomial / eigenvalues of R_z = \rho_z?
#   2) Is \rho_z(K3) <= K3 EVER true when g5=1, g6=0?
#   3) WAIT A SECOND! CHECK (2)!!
#      If g5 = 1, then K3 = H has dim 3, AND \rho_z(K3) <= K3 AND \rho_z has eigenvalue \omega^{-1} != 0 on A_2/K3!
#      WAIT A MINUTE!!
#      IF \rho_z(K3) <= K3, DOES THAT FORCE g_6 >= 1 OR CONTRADICT g_6 = 0?!
#      HOLD ON! Look at f_4(u) = L_z(f_3(u))!
#      Wait: f_3(\rho_z u) = R_z(f_2(u)).
#      What is f_4(\rho_z u) = R_z(f_3(u))!!
#      If \rho_z(K3) <= K3, then for ALL u: f_3(\rho_z u) = \omega^{-1} f_3(u) (since A_5 is 1-dim!!).
#      SO R_z(f_2(u)) = \omega^{-1} L_z(f_2(u)) in A_5!!
#      WAIT A SECOND!!
#      APPLY L_z TO BOTH SIDES (from the left, mapping A_5 -> A_6):
#        L_z(R_z(f_2(u))) = \omega^{-1} L_z^2(f_2(u)) = \omega^{-1} f_4(u)!!
#      Wait: L_z(R_z(f_2(u))) = R_z(L_z(f_2(u))) = R_z(f_3(u)) = f_4(\rho_z u)!
#      That gives f_4(\rho_z u) = \omega^{-1} f_4(u), consistent with f_4 = 0.
#      WAIT: What about R_z on A_5? Let's test directly in Python on F_11 and F_101!

p = 11  # 5 | (11 - 1), primitive 5th roots of unity: 3, 4, 5, 9 (and 1)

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

def compute_chain_dims(R_rows, maxL=6, p=p):
    # R_rows: k x 9 relation matrix (k=5 for dim K=4)
    # Build G_L for L=2..maxL iteratively using left/right extensions!
    # Start with G_2 = nullspace(R_rows) (shape g2 x 9)
    G = nullspace_mod(R_rows, p)
    dims = [3, len(G)]
    Gs = {2: G}
    for L in range(3, maxL + 1):
        # G_L = (G_{L-1} \otimes C^3) \cap (C^3 \otimes G_{L-1})? Wait: use R_rows directly on last bond!
        # Element of G_{L-1} \otimes C^3 is linear comb of g_i \otimes e_a (dim = 3 * g_{L-1}).
        # Must vanish on bond (L-2, L-1) against R_rows!
        prev = Gs[L - 1]
        g_prev = len(prev)
        if g_prev == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=int)
            dims.append(0)
            continue
        # Reshape prev as (g_prev, 3^{L-2}, 3)
        prev_r = prev.reshape(g_prev, 3**(L - 2), 3)
        # Constraint for each r in R_rows (r reshaped as (3,3)) and each prefix s in 3^{L-2}:
        # sum_{i, a, b} c_{i, b} prev_r[i, s, a] * r[a, b] = 0
        # Wait: variable is c_{i, b} (index i*3 + b, total 3*g_prev vars).
        eqs = []
        for r_vec in R_rows:
            r_mat = r_vec.reshape(3, 3)
            # Contract over a: M[s, i, b] = sum_a prev_r[i, s, a] * r_mat[a, b]
            M = np.einsum('isa,ab->sib', prev_r, r_mat) % p
            eqs.append(M.reshape(3**(L - 2), g_prev * 3))
        E = np.vstack(eqs) % p
        ns = nullspace_mod(E, p)  # shape (g_L, g_prev * 3)
        if len(ns) == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=int)
            dims.append(0)
        else:
            # Reconstruct vectors in 3^L
            ns_r = ns.reshape(len(ns), g_prev, 3)
            new_G = np.einsum('nib,ij->njb', ns_r, prev) % p
            Gs[L] = new_G.reshape(len(ns), 3**L)
            dims.append(len(ns))
    return dims, Gs

def periodic_dim(R_rows, G_L, L, p=p):
    if len(G_L) == 0:
        return 0
    # Wrap-around bond (L-1, 0): reshape G_L as (g, 3, 3^{L-2}, 3) -> first=s_0, mid=s_{1..L-2}, last=s_{L-1}
    g = len(G_L)
    Gr = G_L.reshape(g, 3, 3**(L - 2), 3)
    eqs = []
    for r_vec in R_rows:
        r_mat = r_vec.reshape(3, 3)
        # bond (L-1, 0): sum_{a, b} r_mat[a, b] * psi(b, mid, a) = 0
        M = np.einsum('nbma,ab->mn', Gr, r_mat) % p
        eqs.append(M)
    E = np.vstack(eqs) % p
    ns = nullspace_mod(E, p)
    return len(ns)

def find_bijective_z_and_rho(R_rows, G2, G3, p=p):
    # Check if there is z in F_p^3 such that cFirst(z) : G3 -> G2 is injective (hence bijective when g2=g3=4)
    # G3 shape (4, 27) -> (4, 3, 9)
    G3r = G3.reshape(4, 3, 9)
    # Test basis vectors and random vectors
    cands = [np.array([1,0,0]), np.array([0,1,0]), np.array([0,0,1]),
             np.array([1,1,0]), np.array([1,0,1]), np.array([0,1,1]), np.array([1,1,1])]
    for _ in range(20):
        cands.append(np.random.randint(0, p, size=3))
    for z in cands:
        if not np.any(z % p):
            continue
        # Contraction M[i, xy] = sum_a z[a] G3r[i, a, xy]
        M = np.einsum('a,iax->ix', z, G3r) % p
        _, pivs = rref_mod(M, p)
        if len(pivs) == 4:
            # Dual picture! Express G3 in basis of G2 via cFirst(z):
            # Each row of M is in G2! So M = C * G2 where C is 4x4 invertible.
            # Actually compute dual operators on G2 (which are transpose of rho_a on A_2):
            # For each a in 0..2: cLast(e_a) : G3 -> G2, compose with cFirst(z)^{-1} : G2 -> G3!
            # Let's represent on G2 directly using coordinates in basis G2!
            # Solve G2^T * X = v^T for v in rowspace(G2): pick 4 pivot cols of G2!
            _, g2_pivs = rref_mod(G2, p)
            G2_sub = G2[:, g2_pivs]  # 4x4 invertible
            # Invert G2_sub mod p
            aug = np.hstack([G2_sub, np.eye(4, dtype=int)]) % p
            aug_r, _ = rref_mod(aug, p)
            G2_inv = aug_r[:, 4:]
            # C = M[:, g2_pivs] * G2_inv  (rows are coords of cFirst(z)(G3_i) in G2)
            C = (M[:, g2_pivs] @ G2_inv) % p
            augC = np.hstack([C, np.eye(4, dtype=int)]) % p
            augC_r, _ = rref_mod(augC, p)
            C_inv = augC_r[:, 4:]
            # Dual of rho_a on G2 (acting on right, so rho_a^T on G2* = A_2):
            # Specifically, for phi in G2, let Phi = cFirst(z)^{-1}(phi) in G3;
            # then T_a(phi)(x,y) = Phi(x,y,a) = cLast(e_a)(Phi).
            # Check: <rho_a u, phi> = <R_{e_a} u, cFirst(z)^{-1} phi> = <u, cLast(e_a) Phi> = <u, T_a phi>!
            # So matrix of T_a (on row vectors of G2) IS matrix of rho_a^T, i.e. rho_a = T_a^T!
            G3_last = G3.reshape(4, 9, 3)
            rhos = []
            for a in range(3):
                La = G3_last[:, :, a]  # 4 x 9, rows are cLast(e_a)(G3_i)
                Da = (La[:, g2_pivs] @ G2_inv) % p  # coords in G2
                # In basis of G2: row i of C_inv gives Phi_i = sum_k C_inv[i,k] G3_k
                # cLast(e_a)(Phi_i) has G2-coords row i of C_inv @ Da!
                Ta = (C_inv @ Da) % p
                rhos.append(Ta.T % p)
            rho_z = sum(int(z[a]) * rhos[a] for a in range(3)) % p
            return z, rhos, rho_z
    return None, None, None

def charpoly_4x4_mod(A, p=p):
    # Compute det(x I - A) mod p by evaluating at x=0..4 and Lagrange or direct expansion
    # Even simpler: fadeev-leverrier or direct det for 5 points? Let's do direct 4x4 poly det!
    # Or evaluate det(x I - A) for all x in 0..p-1 to get roots + multiplicities!
    roots = []
    for x in range(p):
        M = (x * np.eye(4, dtype=int) - A) % p
        _, pivs = rref_mod(M, p)
        if len(pivs) < 4:
            roots.append((x, 4 - len(pivs)))
    return roots

# WAIT A SECOND!
# Let's test a MUCH MORE DIRECT algebraic hypothesis on VM #2 right now:
# Construct ALL random dim-4 subspaces K (over F_11) that have a 5-periodic ground state!
# HOW? Instead of sampling K randomly (rare to hit g3=4,g4=3,g5>=1,per5>=1),
# SAMPLE A NONZERO 5-PERIODIC EIGENSTATE \Psi (T\Psi = \omega \Psi, \omega^5 = 1) FIRST!!
# Wait: for a 5-periodic state \Psi \in (\mathbb{F}_{11}^3)^{\otimes 5} with T\Psi = \omega \Psi,
# the 2-site reduced space S_2(\Psi) = span{ \Psi(s_0, s_1, \cdot, \cdot, \cdot) } (which by shift invariance equals
# span of ALL adjacent 2-site slices of \Psi!) MUST BE CONTAINED IN K = opKerQ(h)!!
# WAIT A SECOND!! STOP EVERYTHING!!
# READ THAT SENTENCE AGAIN!!
#
# FOR ANY \Psi \in G_5^{\text{per}}(h) \setminus \{0\}:
# LET S_2(\Psi) := \text{span}\{ \text{slice}_{(0,1)}(\Psi, c, d, e) : c, d, e \in \mathrm{Fin}\,3 \} \subseteq (\mathbb{C}^3)^{\otimes 2}!
# BY CYCLIC SHIFT INVARIANCE (T\Psi = \omega \Psi), S_2(\Psi) IS THE SAME AT ALL 5 BONDS!
# AND S_2(\Psi) \subseteq K = \text{opKerQ}(h)!!
# THEREFORE:
#   \dim S_2(\Psi) \le \dim K = 4!!
#
# HOLD EVERYTHING!! MY JAW JUST HIT THE FLOOR!!
# CHECK WHAT \dim S_2(\Psi) CAN BE WHEN \Psi \in G_5^{\text{per}}(h) \setminus \{0\}!!
# Wait:
#   - S_2(\Psi) \subseteq K (\dim 4)!
#   - Can \dim S_2(\Psi) = 1? Then \Psi is a product state (rank-1 2-site slice -> product state -> FF for all L)!
#   - Can \dim S_2(\Psi) = 2? Then S_2(\Psi) \subseteq K has dim 2, wait: \Psi \in G_5^{\text{per}}(h') where K' = S_2(\Psi) has dim 2!
#     AND WE ALREADY KNOW EVERY dim K' <= 2 HAS EXACT 1D PERIODIC CUTOFF <= 3 (or open cutoff <= 3) -> WAIT:
#     If \dim K' = 2 and IsFF1DPeriodicQ h' 5, then IsFF1DOpenQ h' 5 -> by QutritRankUpper (`qutrit_dimK_le_two_1d_open_cutoff_upper` = 3!),
#     h' is open FF for ALL L! Since K' \subseteq K, h is open FF for ALL L!!
#   - Can \dim S_2(\Psi) = 3?!
#     THEN K' = S_2(\Psi) has dim 3, AND \Psi \in G_5^{\text{per}}(h') -> IsFF1DOpenQ h' 5!
#     AND WE ALREADY KNOW EVERY dim K' = 3 HAS EXACT 1D OPEN CUTOFF = 4 (`qutrit_dimK_three_1d_open_cutoff_upper` in QutritRankUpper/PlateauAndPeriodic)!!
#     SO h' IS OPEN FF FOR ALL L, AND SINCE K' \subseteq K, h IS OPEN FF FOR ALL L!!
#   - THEREFORE WE MAY ASSUME \dim S_2(\Psi) = 4 = \dim K, I.E., **S_2(\Psi) = K**!!
#
# WAIT A SECOND!! STOP!! BREATHE!!
# IS THAT REALLY TRUE?!?!?!
# IF S_2(\Psi) = K, THEN:
#   1. EVERY ELEMENT OF K IS A LINEAR COMBINATION OF 2-SITE SLICES OF \Psi!
#   2. WHAT ABOUT S_3(\Psi) := \text{span}\{ \Psi(a, b, c, \cdot, \cdot) \} \subseteq G_3(h)?!
#      Since \Psi \in G_5^{\text{per}}(h), EVERY 3-site slice of \Psi lies in G_3(h)!
#      Wait: S_2(\Psi) is ALSO the span of left 2-site slices of S_3(\Psi)!
#      So \dim S_3(\Psi) \ge \dim S_2(\Psi) = 4? Wait: could \dim S_3(\Psi) < 4?
#      WAIT: S_2(\Psi) = span of 3-slices contracted on site 2 -> can have dim up to 3 * dim S_3(\Psi), so dim S_3(\Psi) could be 2, 3, or 4!
#      NO WAIT! By Schmidt decomposition of \Psi across the cut (0,1) | (2,3,4):
#      THE SCHMIDT RANK OF \Psi ACROSS (0,1)|(2,3,4) EQUALS \dim S_2(\Psi) = \dim S_3(\Psi)!!
#      **OMG!! STOP EVERYTHING!!**
#      THE MATRIX M_{(ab), (cde)} = \Psi(a,b,c,d,e) HAS:
#        - ROW SPACE = S_3(\Psi) \subseteq G_3(h)!!
#        - COLUMN SPACE = S_2(\Psi) \subseteq K = G_2(h)!!
#      BY ELEMENTARY LINEAR ALGEBRA (ROW RANK = COLUMN RANK):
#        \dim S_3(\Psi) = \operatorname{rank}(M) = \dim S_2(\Psi) = 4!!
#      AND SINCE S_3(\Psi) \subseteq G_3(h) AND \dim G_3(h) = 4:
#        **S_3(\Psi) = G_3(h)!!**
#
#      WAIT A SECOND!! KEEP GOING!! DO THE SAME FOR THE CUT (0) | (1,2,3,4)!!
#      THE MATRIX N_{(a), (bcde)} = \Psi(a,b,c,d,e) HAS:
#        - COLUMN SPACE = S_1(\Psi) \subseteq \mathbb{C}^3 (\dim \le 3)!
#        - ROW SPACE = S_4(\Psi) \subseteq G_4(h) (\dim = 3)!
#      SO \dim S_4(\Psi) = \dim S_1(\Psi) \le 3!
#      Wait: if \dim S_1(\Psi) \le 2, then \Psi lives on a QUBIT SUBSPACE S_1(\Psi) \subsetneq \mathbb{C}^3,
#      SO S_2(\Psi) \subseteq S_1(\Psi) \otimes S_1(\Psi) HAS DIM \le 4, AND IF \dim S_2(\Psi) = 4 THEN K = S_1 \otimes S_1 -> PRODUCT STATE!!
#      SO \dim S_1(\Psi) = 3, AND THEREFORE:
#        **\dim S_4(\Psi) = 3 = \dim G_4(h) \implies S_4(\Psi) = G_4(h)!!**
#
# HOLD EVERYTHING!! STOP THE PRESSES!!
# WE JUST PROVED IN 5 LINES OF PURE SCHMIDT RANK (WITHOUT EVEN USING T\Psi = \omega\Psi YET!):
#   - S_1(\Psi) = \mathbb{C}^3 (dim 3)
#   - S_2(\Psi) = G_2(h) = K (dim 4)
#   - S_3(\Psi) = G_3(h) (dim 4)
#   - S_4(\Psi) = G_4(h) (dim 3)
# AND NOW USE **CYCLIC SHIFT INVARIANCE** T\Psi = \omega \Psi!!
# Let c_{L}(z) : G_4(h) -> G_3(h) be contracting site 0 with z, and c_{R}(z) : G_4(h) -> G_3(h) be contracting site 3 with z!
# WAIT A SECOND!!
# WHAT IS G_4(h) = S_4(\Psi)?!
#   G_4(h) = \text{span}\{ \Psi(a, \cdot, \cdot, \cdot, \cdot) : a \in \mathrm{Fin}\,3 \} = \text{span}\{ \Psi(\cdot, \cdot, \cdot, \cdot, e) : e \in \mathrm{Fin}\,3 \}!!
# WAIT A SECOND!!
# READ THAT EQUATION TEN TIMES!!
# BECAUSE T\Psi = \omega \Psi:
#   \Psi(a, b, c, d, e) = \omega \Psi(e, a, b, c, d)!!
# NOW LOOK AT THE LINEAR MAP:
#   \Phi_a(b, c, d, e) := \Psi(a, b, c, d, e) \in G_4(h)  (for a = 0, 1, 2).
# THOSE THREE VECTORS \{\Phi_0, \Phi_1, \Phi_2\} ARE A **BASIS** OF G_4(h) (\dim = 3)!
# NOW APPLY **cFirst(z)** TO \Phi_a:
#   (cFirst(z) \Phi_a)(c, d, e) = \sum_b z_b \Psi(a, b, c, d, e) = \sum_b z_b \omega^{-1} \Psi(b, c, d, e, a)!!
#   = \omega^{-1} (cFirst(z) \Psi)(c, d, e, a)!!
# WAIT A SECOND!!
# THAT MEANS FOR EVERY z \in \mathbb{C}^3:
#   Let \chi_z \in G_4(h) be \chi_z(b, c, d, e) := \sum_a z_a \Psi(a, b, c, d, e) = \sum_a z_a \Phi_a!
#   What is cLast(e_a)(\chi_z)?!
#     (cLast(e_a) \chi_z)(b, c, d) = \sum_{x} z_x \Psi(x, b, c, d, a) = \omega \sum_x z_x \Psi(a, x, b, c, d) = \omega (cFirst(z) \Phi_a)(b, c, d)!!
#
# OMG!! OMG!! OMG!! STOP EVERYTHING!!
# LOOK AT WHAT HAPPENS FOR ANY z SUCH THAT cFirst(z) : G_3(h) -> G_2(h) IS BIJECTIVE!!
# WAIT: IF cFirst(z) : G_3(h) -> G_2(h) IS BIJECTIVE, THEN cFirst(z) : G_4(h) -> G_3(h) IS **INJECTIVE**!!
# WAIT: IS THAT TRUE?!
#   If \Phi \in G_4(h) and cFirst(z)(\Phi) = 0, then for every e \in \mathrm{Fin}\,3,
#   the 3-site slice \Phi(\cdot, \cdot, \cdot, e) \in G_3(h) satisfies cFirst(z)(\Phi(\cdot, \cdot, \cdot, e)) = 0,
#   SO \Phi(\cdot, \cdot, \cdot, e) = 0 FOR ALL e, SO \Phi = 0!!
# YES!! cFirst(z) : G_4(h) -> G_3(h) IS INJECTIVE!!
# NOW APPLY THAT TO \{\Phi_0, \Phi_1, \Phi_2\} (A BASIS OF G_4(h), dim 3)!!
#   \{ cFirst(z)(\Phi_0), cFirst(z)(\Phi_1), cFirst(z)(\Phi_2) \} MUST BE **LINEARLY INDEPENDENT** IN G_3(h)!!
#   AND BY THE CYCLIC SHIFT IDENTITY WE JUST PROVED:
#     cFirst(z)(\Phi_a) = \omega^{-1} cLast(e_a)(\chi_z) \quad \text{FOR ALL } a \in \{0, 1, 2\}!!
#
# WAIT A SECOND!! WHAT ABOUT \chi_z ITSELF?!
# Let's test ALL consequences of S_2(\Psi) = K, S_3(\Psi) = G_3, S_4(\Psi) = G_4, T\Psi = \omega\Psi RIGHT NOW!

print("=== TEST 1: Check ALL random 5-periodic eigenstates with dim S_2(Psi) = 4 over F_11 ===")
# Wait: how can a 5-periodic tensor Psi with T Psi = w Psi even HAVE Schmidt rank 4 across (0,1)|(2,3,4)?!
# Let's check! What is the space of ALL T-eigenstates in (F_11^3)^5? Dim = (243-3)/5 + 3 = 51 for w=1, 48 for w!=1!
# Wait: instead of random 5-tensors (which have rank 9 across 9x27!),
# let's test the EXACT Branch 4B algebraic structure we just discovered:
# Wait: for ANY \Psi \in G_5^per with T\Psi = \omega\Psi and \dim S_2(\Psi) = 4, \dim S_3(\Psi) = 4, \dim S_4(\Psi) = 3:
# Check the dimension of **G_4(h)** vs **A_4**!
# Remember:
#   - \Psi is an element of G_5^per(h)
#   - Its 4-site slices \Phi_a(b,c,d,e) = \Psi(a,b,c,d,e) (a=0,1,2) span ALL of G_4(h)!
#   - Wait: what are the 4-site RIGHT slices \Theta_e(a,b,c,d) = \Psi(a,b,c,d,e)?
#     Since T\Psi = \omega \Psi, \Theta_e(a,b,c,d) = \Psi(a,b,c,d,e) = \omega^{-1} \Psi(e,a,b,c,d) = \omega^{-1} \Phi_e(a,b,c,d)!!
#   **WAIT A SECOND!! STOP EVERYTHING!! READ THAT LINE AGAIN!!**
#
#   \Theta_e = \omega^{-1} \Phi_e \qquad \text{FOR EVERY } e \in \mathrm{Fin}\,3!!
#
#   SO FOR EVERY a, b, c, d, e:
#     \Psi(a, b, c, d, e) = \Phi_a(b, c, d, e)
#                         = \omega^{-1} \Phi_e(a, b, c, d)!!
#
#   NOW DEFINE A 3x3 MATRIX FOR EACH x \in \mathrm{Fin}\,3?!
#   NO — EVEN BETTER!! LOOK AT THE **DUAL** OF \Phi_a:
#   Since \{\Phi_0, \Phi_1, \Phi_2\} is a BASIS of G_4(h), AND \dim G_4(h) = 3:
#   For EVERY \Phi \in G_4(h), there is a UNIQUE vector c(\Phi) \in \mathbb{C}^3 such that
#     \Phi = \sum_{a=0}^2 c(\Phi)_a \Phi_a!
#   Wait: EVERY 5-site state \Omega \in G_5(h) has:
#     - Left-cut slices \Omega(a, \cdot) \in G_4(h) = \text{span}\{\Phi_0, \Phi_1, \Phi_2\}, so
#       \Omega(a, b, c, d, e) = \sum_{k=0}^2 L_{a,k} \Phi_k(b, c, d, e)  for a 3x3 matrix L!
#     - Right-cut slices \Omega(\cdot, e) \in G_4(h) = \text{span}\{\Phi_0, \Phi_1, \Phi_2\}, so
#       \Omega(a, b, c, d, e) = \sum_{k=0}^2 R_{e,k} \Phi_k(a, b, c, d)  for a 3x3 matrix R!
#   For \Omega = \Psi itself: L = I_3 and R = \omega^{-1} I_3!!
#   HOLD EVERYTHING!!
#   WHAT HAPPENS IF WE CONSTRUCT A **6-SITE** (OR **L-SITE**) STATE FROM \Phi_a?!?!
#   WAIT A SECOND!!
#   TRY TO BUILD \Xi \in G_6(h) DIRECTLY FROM \Psi!!
#   DEFINE:
#     \Xi(s_0, s_1, s_2, s_3, s_4, s_5) := \text{can we lift } \Phi_a \text{ to length } L?!
#   WAIT: Look at the 3x3 transfer matrices on G_4(h)!!
#   NO! Look at the relation between the 3-site slices of \Phi_a!
#   Let's check in Python on known small examples (e.g. a 3-dim G_4(h) with a 5-periodic state \Psi)!
#   Wait: DOES ANY 3-dim G_4 with dim K = 4, dim G_3 = 4, and T\Psi = \omega\Psi EXIST AT ALL (even with g_6 >= 1)?!

# Let's construct a simple example WITH g_6 >= 1 first to see what it looks like!
# Example 1: perQuadOp / diagonal / period-5 product state? Wait: period-5 product state has dim K <= 5, maybe 4!
# Example 2: Take a 5-cycle of 3 states, e.g. 0->0->1->2->1->0 (not distinct).
# Wait: 0->1->2->0->1? No, edges: (0,0),(0,1),(1,2),(2,0) -> 4 pairs!!
# CHECK THAT!! K = span{ E00, E01, E12, E20 }!
# Wait: on K = span{ E00, E01, E12, E20 }:
#   words of length 2: 00, 01, 12, 20 (dim 4)
#   words of length 3: 000, 001, 012, 120, 200, 201 (dim 6, not 4!)
# What about a 4-dim K with g3=4, g4=3, AND per5 >= 1?!
# Let's search over F_7 / F_11 for ANY dim-4 K with g3=4, g4=3, AND per5 >= 1!!

def sample_per5_with_g3_4_g4_3(p=7, n_trials=4000):
    rng = np.random.default_rng(42)
    hits_g3_4_g4_3 = 0
    hits_per5 = []
    # To hit g3=4, g4=3 frequently, sample 4x4 matrices R0, R1, R2 with R_a[2,0]=R_a[3,0]=0?
    # Better: remember any dim-4 K with a 5-periodic state \Psi has K = S_2(\Psi) (if dim S_2 = 4)!
    #Wait: how to sample K with g3=4, g4=3 AND per5 >= 1?
    # Method A: Sample K as span of 4 matrices with low rank / sparse relations (like our earlier search),
    #   filtering for dims[:4] == [3, 4, 4, 3] and checking per5!
    # Method B: Directly sample 3x3x3x3x3 tensor \Psi with T\Psi = \omega\Psi from a bond-dim-D MPS!
    #   WAIT A SECOND!!
    #   A 5-periodic state \Psi with \dim S_2(\Psi) = 4, \dim S_3(\Psi) = 4, \dim S_4(\Psi) = 3:
    #   Try sparse 5-relations R_rows (each row has 1 or 2 nonzeros) over F_p!
    for t in range(n_trials):
        # Build 5 sparse relations in F_p^9
        R = np.zeros((5, 9), dtype=int)
        for i in range(5):
            k = rng.choice([1, 2, 2, 3])
            cols = rng.choice(9, size=k, replace=False)
            vals = rng.integers(1, p, size=k)
            R[i, cols] = vals
        _, pivs = rref_mod(R, p)
        if len(pivs) != 5:
            continue
        dims, Gs = compute_chain_dims(R, maxL=6, p=p)
        if dims[2] == 4 and dims[3] == 3:
            hits_g3_4_g4_3 += 1
            p5 = periodic_dim(R, Gs[5], 5, p)
            if p5 > 0:
                hits_per5.append((dims, p5, R.copy(), Gs))
    print(f"Sparse over F_{p}: {hits_g3_4_g4_3} hits of (4,4,3,...), {len(hits_per5)} with per5 > 0")
    for dims, p5, R, Gs in hits_per5[:10]:
        z, rhos, rho_z = find_bijective_z_and_rho(R, Gs[2], Gs[3], p)
        bij = (z is not None)
        print(f"  dims={dims}, per5={p5}, bijective_z={bij}")
    return hits_per5

sample_per5_with_g3_4_g4_3(p=7, n_trials=4000)
sample_per5_with_g3_4_g4_3(p=11, n_trials=4000)
