import numpy as np
import sympy as sp

print("=== TEST 1: Inspect the 2 (4,4,3,3) examples from p=3 and check (4,4,3,2) algebraically ===")
# Wait: given L_{e0}: A2 -> A3 bijective, rho_a = L_{e0}^{-1} R_{e_a} in End(A2).
# What is the EXACT relation between K (dim 4), L_{e0}, and rho_0, rho_1, rho_2?
# Wait: A2 = V x V / R (dim 4). Let's compute rho_0, rho_1, rho_2 for INV_DROP_1 (over F_2, lifted to Q)
# AND for the two p=3 (4,4,3,3) examples!

def compute_rho(K_mat, p=None):
    """K_mat: 4x9 matrix over Q or GF(p). Find z with L_z: A2->A3 bijective, compute rho_0, rho_1, rho_2 and W_k."""
    if p is None:
        K = sp.Matrix(K_mat)
        R = sp.Matrix([v.T for v in K.nullspace()]) # 5x9
    else:
        K = sp.Matrix(K_mat).applyfunc(lambda x: x % p)
        # Do nullspace over GF(p) using DomainMatrix
        from sympy.polys.matrices import DomainMatrix
        from sympy import GF
        dm = DomainMatrix.from_Matrix(K).convert_to(GF(p))
        ns = dm.nullspace().to_Matrix()
        R = ns # 5x9
    # Compute G3 = (K x V) cap (V x K) in 27D
    # Basis of K x V: 12 vectors of length 27
    # Constraint: V x R (15 equations of length 27)
    # Better: directly build 27 -> A_2 (size 9x4?), wait: let's work in dual G_2 = K, G_3!
    # Basis of K: rows of K (4x9).
    # G_3: elements Phi = sum_{j=0..3, c=0..2} x_{j,c} K_j otimes e_c s.t. for all a in 0..2, r in 0..4:
    #   sum_{j,c,b} x_{j,c} K[j, a*3+b] R[r, b*3+c] = 0
    rows = []
    for a in range(3):
        for r in range(5):
            row = [0]*12
            for j in range(4):
                for c in range(3):
                    s = 0
                    for b in range(3):
                        s += K[j, a*3+b] * R[r, b*3+c]
                    row[j*3 + c] = s % p if p else s
            rows.append(row)
    M = sp.Matrix(rows)
    if p:
        from sympy.polys.matrices import DomainMatrix
        from sympy import GF
        G3_T = DomainMatrix.from_Matrix(M).convert_to(GF(p)).nullspace().to_Matrix()
    else:
        G3_T = sp.Matrix([v.T for v in M.nullspace()])
    g3 = G3_T.rows
    print(f"  g3 = {g3}")
    if g3 != 4:
        return
    # Dual to L_z: A2 -> A3 is cFirst(z): G3 -> G2 (= K).
    # For each a in 0..2, compute 4x4 matrix C_a representing cFirst(e_a): G3 -> K (in basis of G3 and K).
    # Phi_s(a, b, c) = sum_j G3_T[s, j*3+c] K[j, a*3+b].
    # Express (b,c) -> Phi_s(a,b,c) as linear comb of rows of K!
    # K has 4 rows, find 4 pivot columns of K.
    # Actually solve K^T * coeff = vec.
    # Wait: cLast(e_c): G3 -> K is ALREADY in G3_T! Specifically D_c[s, j] = G3_T[s, j*3 + c]!
    D = []
    for c in range(3):
        Dc = sp.Matrix(4, 4, lambda s, j: G3_T[s, j*3 + c])
        D.append(Dc)
    # Find C_a such that (C_a * K)[s, b*3+c] = Phi_s(a, b, c)
    # Solve K.T * C_a.T = P_a.T where P_a[s, b*3+c] = sum_j G3_T[s, j*3+c] * K[j, a*3+b]
    C = []
    for a in range(3):
        Pa = sp.Matrix(4, 9, lambda s, bc: sum(G3_T[s, j*3 + (bc%3)] * K[j, a*3 + (bc//3)] for j in range(4)))
        if p:
            Pa = Pa.applyfunc(lambda x: x % p)
            dmK = DomainMatrix.from_Matrix(K.T).convert_to(GF(p))
            dmP = DomainMatrix.from_Matrix(Pa.T).convert_to(GF(p))
            # solve column by column
            cols = []
            # pick 4 independent rows of K.T
            piv_rows = []
            tmp = DomainMatrix.from_Matrix(K).convert_to(GF(p)).rref()[1]
            Ksub = K[:, list(tmp)]
            Psub = Pa[:, list(tmp)]
            dmKs = DomainMatrix.from_Matrix(Ksub.T).convert_to(GF(p))
            dmPs = DomainMatrix.from_Matrix(Psub.T).convert_to(GF(p))
            CaT = dmKs.inv() * dmPs
            C.append(CaT.to_Matrix().T)
        else:
            piv = K.rref()[1]
            CaT = K[:, list(piv)].T.inv() * Pa[:, list(piv)].T
            C.append(CaT.T)
    # Note: in dual (G_3 -> G_2), C_a = cFirst(e_a) is transpose of L_{e_a}, D_c = cLast(e_c) is transpose of R_{e_c}!
    # Wait: check invertibility of z0 C0 + z1 C1 + z2 C2
    z_good = None
    rng = range(p) if p else range(-2, 3)
    for z0 in rng:
        for z1 in rng:
            for z2 in rng:
                if (z0, z1, z2) == (0, 0, 0): continue
                Cz = z0*C[0] + z1*C[1] + z2*C[2]
                det = Cz.det()
                if p: det %= p
                if det != 0:
                    z_good = (z0, z1, z2)
                    break
            if z_good: break
        if z_good: break
    print(f"  cFirst invertible z = {z_good}")
    if not z_good:
        return
    Cz = z_good[0]*C[0] + z_good[1]*C[1] + z_good[2]*C[2]
    if p:
        Cz_inv = DomainMatrix.from_Matrix(Cz).convert_to(GF(p)).inv().to_Matrix()
        # L_z = Cz.T, R_a = D[a].T, so rho_a = L_z^{-1} R_a = (Cz_inv).T * D[a].T = (D[a] * Cz_inv).T
        rhos = [(D[a] * Cz_inv).T.applyfunc(lambda x: x % p) for a in range(3)]
        lams = [(C[a] * Cz_inv).T.applyfunc(lambda x: x % p) for a in range(3)]
    else:
        Cz_inv = Cz.inv()
        rhos = [(D[a] * Cz_inv).T for a in range(3)]
        lams = [(C[a] * Cz_inv).T for a in range(3)]
    # Check W1 = { v in A2 : sum_{a,b} r_{a,b} rho_b rho_a v ... } wait:
    # Actually W1 = ker(L_z^2: A2 -> A4). In dual, im(cFirst(z): G4 -> G3) = W1^perp inside G3 (identified with G2 via Cz)!
    # Let's compute W1 directly from sum_{a,b} r_{ab} rho_b rho_a(v) (wait: that's the IMAGE of quadratic relations, which lies IN W1!)
    rels = []
    for r in range(5):
        M_r = sp.zeros(4, 4)
        for a in range(3):
            for b in range(3):
                if R[r, a*3+b] != 0:
                    M_r += R[r, a*3+b] * (rhos[b] * rhos[a])
        if p: M_r = M_r.applyfunc(lambda x: x % p)
        for col in range(4):
            rels.append(list(M_r[:, col]))
    if p:
        U_rel = DomainMatrix.from_Matrix(sp.Matrix(rels)).convert_to(GF(p))
        rk = len(U_rel.rref()[1])
    else:
        rk = sp.Matrix(rels).rank()
    print(f"  dim(span {{ (sum r_ab rho_b rho_a)(v) }}) = {rk}  (compare 4 - g4!)")
    # Also check commutators / spans of rhos!
    # Check if rhos[a] and lams[b] satisfy anything!
    comm_norm = 0
    for a in range(3):
        for b in range(3):
            cm = rhos[a] * lams[b] - lams[b] * rhos[a]
            if p: cm = cm.applyfunc(lambda x: x % p)
            if cm != sp.zeros(4, 4):
                comm_norm += 1
    print(f"  number of non-commuting pairs (rho_a, lam_b) = {comm_norm}/9")
    # Check dim of im(sum r_ab lam_a lam_b) too!
    rels_l = []
    for r in range(5):
        M_r = sp.zeros(4, 4)
        for a in range(3):
            for b in range(3):
                if R[r, a*3+b] != 0:
                    M_r += R[r, a*3+b] * (lams[a] * lams[b])
        if p: M_r = M_r.applyfunc(lambda x: x % p)
        for col in range(4):
            rels_l.append(list(M_r[:, col]))
    if p:
        rk_l = len(DomainMatrix.from_Matrix(sp.Matrix(rels_l)).convert_to(GF(p)).rref()[1])
    else:
        rk_l = sp.Matrix(rels_l).rank()
    print(f"  dim(span {{ (sum r_ab lam_a lam_b)(v) }}) = {rk_l}")

print("INV_DROP_1 over F_2:")
compute_rho([
    [1,0,0, 0,0,0, 0,0,1],
    [0,1,0, 0,0,0, 0,1,0],
    [1,0,0, 0,0,0, 1,0,0],
    [1,0,0, 0,0,1, 0,0,0],
], p=2)

print("EX1 (4,4,3,3) over F_3 (invL=1, invR=0):")
compute_rho([
    [0,1,1, 2,0,1, 1,2,1],
    [1,1,2, 1,0,0, 2,1,0],
    [1,0,1, 2,0,2, 0,0,2],
    [1,2,0, 2,1,0, 0,0,0],
], p=3)

print("EX2 (4,4,3,3) over F_3 (invL=1, invR=1):")
compute_rho([
    [1,1,1, 0,2,1, 2,1,1],
    [0,0,0, 2,0,1, 1,0,1],
    [0,0,0, 0,2,1, 0,0,1],
    [0,0,0, 2,1,0, 1,0,2],
], p=3)
