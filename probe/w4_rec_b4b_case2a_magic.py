import sympy as sp
import time

t0 = time.time()
w, d0, e0, d1, g2, d2, e2, f1 = sp.symbols('w d0 e0 d1 g2 d2 e2 f1')
# Check if EVERY Case 2A (s=+1 and s=-1) solution has M_{0,j} in K (i.e. K2 = 0 => g4 = 4) OR x \otimes x in K!
for s_val in [1, -1]:
    b0 = s_val * e0
    g0 = -s_val * d0
    g1 = (b0*d2 + g0*e2) / w
    b1 = (d2*w - e0*g1) / d0
    if s_val == 1:
        X = d2 * e0*(d0 + 2*w)/(d0*w) - e2 * (d0 + w)/w
        Y = -d2 * (-d0*w + e0**2 + w**2)/(d0*w) + e2 * e0/w
        f0 = (-d0**2*e2 + d0*d2*e0 + d0*e2*w - 2*d2*e0*w)/d0
        h0 = (d0*d2*w - d0*e0*e2 + d2*e0**2 + d2*w**2)/d0
        f2 = -d2*(d0**2*e2 - d0*d2*e0 + d2*e0*w)/d0**2
        h1 = (d0*e2 - d2*e0)*(d0*d2*w - d0*e0*e2 + d2*e0**2)/(d0**2*w)
        h2 = f1 + (d0**2*e2**2 - 2*d0*d2*e0*e2 + d2**2*e0**2 + d2**2*w**2)/(d0*w)
    else:
        X = d2 * e0/w - e2 * (d0 + w)/w
        Y = -d2 * (d0*w + e0**2 + w**2)/(d0*w) + e2 * e0/w
        f0 = (-d0**2*e2 + d0*d2*e0 + d0*e2*w - 2*d2*e0*w)/d0
        h0 = (-d0*d2*w + d0*e0*e2 - d2*e0**2 + d2*w**2)/d0
        f2 = -d2*(d0**2*e2 - d0*d2*e0 + d2*e0*w)/d0**2
        h1 = -(d0*e2 - d2*e0)*(d0*d2*w - d0*e0*e2 + d2*e0**2)/(d0**2*w)
        h2 = f1 + (d0**3*e2**2 - 2*d0**2*d2*e0*e2 + d0*d2**2*e0**2 - d0*d2**2*w**2 + 2*d0*d2*e0*e2*w - 2*d2**2*e0**2*w)/(d0**2*w)
    b2 = d1 + X
    e1 = g2 + Y
    U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
    D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
    I3 = sp.eye(3)
    Eq2 = sp.simplify((b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + (h1/w)*I3 - (h0/w)*D)
    Eq3 = sp.simplify((d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U)
    t2 = Eq2[1, :]
    t1 = Eq3[2, :]
    Q1 = sp.simplify(-(b2*I3 - b0*U)*D - (g2*I3 - g0*U)*U - (h2/w)*I3 + (h0/w)*U + sp.Matrix([0,0,1])*t2)
    Q4 = sp.simplify(-(d1*I3 - d0*D)*D - (e1*I3 - e0*D)*U - (f1/w)*I3 + (f0/w)*D + sp.Matrix([0,1,0])*t1)
    # Check Q1 - Q4!
    diffQ = sp.simplify(Q1 - Q4)
    print(f"=== Case 2A s={s_val} ===")
    print("  Q1 - Q4 == 0?", diffQ == sp.zeros(3, 3))
    if diffQ != sp.zeros(3, 3):
        for r in range(3):
            for c in range(3):
                if diffQ[r, c] != 0:
                    print(f"    (Q1-Q4)[{r},{c}] = {sp.factor(diffQ[r,c])}")
    # Also check row 0 of M_{0, j}: check if M_{0, j} is ALREADY in K (using a numeric sample)!
    subs_num = {w: 1, d0: 2, e0: 3, d1: 5, g2: 7, d2: 11, e2: 13, f1: 17}
    # Build R_0, R_1, R_2!
    # Need c = (c0, c1, c2) from M20 col2 = t20*e2 and M10 col1 = t10*e1!
    c0v = (d0**2 + e0**2) / w
    # M20 col2 row 1 (=0): c1 + b2 - b0*(b1/w) - g0*(g1/w) = 0
    c1v = sp.simplify(-b2 + b0*b1/w + g0*g1/w)
    # M10 col1 row 2 (=0): c2 - d0*(d2/w) - e0*(e2/w) + e1? Wait: M10 col1 = c + (d1 I - d0 D)e1 + (e1 I - e0 D)e2
    #   row 2 = c2 - d0*(d2/w) + e1*0 - e0*(e2/w) = 0? No! (e1 I) e2 has row 2 = e1!
    c2v = sp.simplify(-e1 + d0*d2/w + e0*e2/w)
    Q_num = Q1.subs(subs_num)
    D_num = D.subs(subs_num)
    U_num = U.subs(subs_num)
    c_num = [c0v.subs(subs_num), c1v.subs(subs_num), c2v.subs(subs_num)]
    R = []
    for a in range(3):
        r0 = [c_num[a], Q_num[a, 1], Q_num[a, 2], Q_num[a, 0]]
        r1 = [1 if a == 1 else 0, D_num[a, 1], D_num[a, 2], D_num[a, 0]]
        r2 = [1 if a == 2 else 0, U_num[a, 1], U_num[a, 2], U_num[a, 0]]
        r3 = [0, 1 if a == 1 else 0, 1 if a == 2 else 0, 1 if a == 0 else 0]
        R.append(sp.Matrix([r0, r1, r2, r3]))
    # Check if EVERY M_{0, j} lies in K = span{M_{3,0}, M_{3,1}, M_{3,2}, M_{3,3}}!
    def mat_M(i, j):
        return sp.Matrix(3, 3, lambda a, b: (R[b] * R[a])[i, j])
    K_basis = [mat_M(3, j) for j in range(4)]
    K_mat = sp.Matrix([[m[a, b] for a in range(3) for b in range(3)] for m in K_basis])
    m0_in_K = []
    for j in range(4):
        m0 = mat_M(0, j)
        row = sp.Matrix([[m0[a, b] for a in range(3) for b in range(3)]])
        rk = sp.Matrix.vstack(K_mat, row).rank()
        m0_in_K.append(rk == 4)
    print(f"  Numeric test: M_{{0,j}} in K? {m0_in_K}")
    # Also check rank of R_0, R_1, R_2 and invariant subspaces!
    # Check if [R_a, R_b] or anything special holds, or if Q_num = ...
    print("  Q1[0,:] =", [sp.factor(Q1[0, c]) for c in range(3)])
    # Check if there's an eigenvector of D and U!
    # Look at u_vec = (w, ..., ...): check charpoly of D and U on numeric sample!
    print("  D_num charpoly:", sp.factor(D_num.charpoly().as_expr()))
    print("  U_num charpoly:", sp.factor(U_num.charpoly().as_expr()))

print(f"\nDone in {time.time()-t0:.2f}s")
