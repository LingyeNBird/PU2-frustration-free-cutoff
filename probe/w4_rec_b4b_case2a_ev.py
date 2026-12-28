import sympy as sp
import time

t0 = time.time()
w, d0, e0, d1, g2, d2, e2, f1 = sp.symbols('w d0 e0 d1 g2 d2 e2 f1')

# Check SYMBOLICALLY if M_{0, j} in K for Case 2A s=+1 and s=-1!
# Remember: X in K iff
#   col1(X) - D col0(X) = t * e1  AND  col2(X) - U col0(X) = t * e2
# i.e.:
#   row 0 of (col1(X) - D col0(X)) = 0
#   row 2 of (col1(X) - D col0(X)) = 0
#   row 0 of (col2(X) - U col0(X)) = 0
#   row 1 of (col2(X) - U col0(X)) = 0
#   row 1 of (col1(X) - D col0(X)) = row 2 of (col2(X) - U col0(X))!
# And for M_{0, j} (j = 3/w^2, 1/w, 2/w), we have the EXACT 3x3 matrix formulas:
#   LHS_c2 = (c2 I - c0 U) Q + (q2 I - q0 U) ... wait:
#   row_0(R_a) = (c_a, p_a, q_a, r_a) = (c_a, w*Q[a,1], w*Q[a,2], w^2*Q[a,0])!
#   So M0[j](a, b) = c_b R_a[0, j] + w*Q[b,1] R_a[1, j] + w*Q[b,2] R_a[2, j] + w^2*Q[b,0] R_a[3, j]!
#   Wait: in matrix form for [M03/w^2, M01/w, M02/w]:
#     col2(M0) - U col0(M0) = (c2 I - c0 U) Q + w*(Q[2,1] I - Q[0,1] U) D + w*(Q[2,2] I - Q[0,2] U) U + w*(Q[2,0] I - Q[0,0] U) I!
#     col1(M0) - D col0(M0) = (c1 I - c0 D) Q + w*(Q[1,1] I - Q[0,1] D) D + w*(Q[1,2] I - Q[0,2] D) U + w*(Q[1,0] I - Q[0,0] D) I!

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
    # Check on a RANDOM rational point with w != 1 too (e.g. w=2,3)!
    ok_all = True
    for pt in [
        {w: 2, d0: 3, e0: 5, d1: 7, g2: 11, d2: 13, e2: 17, f1: 19},
        {w: 3, d0: -2, e0: 7, d1: 1, g2: -4, d2: 5, e2: -3, f1: 2},
    ]:
        U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]]).subs(pt)
        D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]]).subs(pt)
        I3 = sp.eye(3)
        wv = pt[w]
        Eq2 = (b1.subs(pt)*I3 - b0.subs(pt)*D)*D + (g1.subs(pt)*I3 - g0.subs(pt)*D)*U + (h1.subs(pt)/wv)*I3 - (h0.subs(pt)/wv)*D
        t2 = Eq2[1, :]
        Q = -(b2.subs(pt)*I3 - b0.subs(pt)*U)*D - (g2.subs(pt)*I3 - g0.subs(pt)*U)*U - (h2.subs(pt)/wv)*I3 + (h0.subs(pt)/wv)*U + sp.Matrix([0,0,1])*t2
        c0v = ((d0**2 + e0**2)/w).subs(pt)
        c1v = (-b2 + b0*b1/w + g0*g1/w).subs(pt)
        c2v = (-e1 + d0*d2/w + e0*e2/w).subs(pt)
        R = []
        c_arr = [c0v, c1v, c2v]
        for a in range(3):
            r0 = [c_arr[a], wv*Q[a, 1], wv*Q[a, 2], wv**2*Q[a, 0]]
            r1 = [1 if a == 1 else 0, wv*D[a, 1], wv*D[a, 2], wv**2*D[a, 0]]
            r2 = [1 if a == 2 else 0, wv*U[a, 1], wv*U[a, 2], wv**2*U[a, 0]]
            r3 = [0, 1 if a == 1 else 0, 1 if a == 2 else 0, wv if a == 0 else 0]
            R.append(sp.Matrix([r0, r1, r2, r3]))
        def mat_M(i, j):
            return sp.Matrix(3, 3, lambda a, b: (R[b] * R[a])[i, j])
        K_mat = sp.Matrix([[mat_M(3, j)[a, b] for a in range(3) for b in range(3)] for j in range(4)])
        m0_ok = [sp.Matrix.vstack(K_mat, sp.Matrix([[mat_M(0, j)[a, b] for a in range(3) for b in range(3)]])).rank() == 4 for j in range(4)]
        if not all(m0_ok): ok_all = False
        # Also check eigenvalues of D and U!
        print(f"  s={s_val}, w={wv}: M0 in K = {m0_ok}, det(R0) != 0? {R[0].det() != 0}")
        # WAIT: Check if R_0, R_1, R_2 HAVE A COMMON EIGENVECTOR (or 1D invariant subspace)!!
        # Check common left/right eigenvectors or trace!
        # Wait: check rank of [R_a, R_b] or if there's a rank-1 matrix in K!
        # Check what 3-vec x satisfies D x = lam1 x AND U x = lam2 x?
        evD = D.eigenvects()
        evU = U.eigenvects()
        print("    rational evD:", [(ev, [list(v) for v in vs]) for ev, _, vs in evD if ev.is_rational])
        print("    rational evU:", [(ev, [list(v) for v in vs]) for ev, _, vs in evU if ev.is_rational])
print(f"Done in {time.time()-t0:.2f}s")
