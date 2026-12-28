import sympy as sp
import time

t0 = time.time()
w = sp.Symbol('w')
b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = sp.symbols(
    'b0 b1 b2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2'
)
c0, c1, c2 = sp.symbols('c0 c1 c2')
U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
I3 = sp.eye(3)

# =========================================================================
# PART 1: Case 2B2 (alpha = e2, gamma = e0)
# Recall we found:
#   Subcase e0 = 0 => e1 = 0 => Eq4[0,1] = d0*(-d0*d1*w - d0*f0 + d1*w^2 - f0*w)/w^3
#   Subcase e0 != 0 => (d0*e1 - d1*e0 + e1*w) * (row 1 of U solved) = 0!
# Let's check BOTH branches of 2B2 (e0 != 0, factor != 0) AND (factor == 0) AND (e0 == 0)!
# =========================================================================
print("=== PART 1: Case 2B2 (e0 != 0, factor != 0) ===")
sub_2b2_main = {
    f0: (e1*w**2 - d0*e0*w)/e0,
    f1: -d0*e1*w/e0,
    g1: -d0*e1/e0,
    b1: (-d0*d1*e0 + d0*e0*w - d0*e1*w + d1*e0*w)/e0**2,
    h1: (d0**2*e0*e1*w - e1**2*w**3)/e0**3,
    b2: (b0*d0*e0**2 + d0**3*e0 - d0*d2*e0**2 - d0*e1*w**2)/e0**3,
    g2: (d0**2*e0 - d0*e0*e2 + d0*e0*g0 + d0*e0*w - d0*e1*w + d1*e0*w - e1*w**2)/e0**2,
    h2: (-d0**3*e0**2*w - d0**2*e0**2*w**2 + 2*d0**2*e0*e1*w**2 - d0*d1*e0**2*w**2
         - d0*e0**3*f2 + d0*e0**3*h0 + d0*e0*e1*w**3 + d1*e0*e1*w**3 - e1**2*w**4)/e0**4,
}
# Check Eq1 and Eq2 on a random rational sample first (with remaining free vars)!
# Wait: what is Q in 2B2? Q = -(d2 I - d0 U) D - (e2 I - e0 U) U - (f2/w) I + (f0/w) U + e0 * Eq4[2,:]!
# Check on symbolic or numeric point!
pt = {w: 2, d0: 3, d1: 5, d2: 7, e0: 11, e1: 13, e2: 17, f2: 19, b0: 23, g0: 29, h0: 31}
U_p = U.subs(sub_2b2_main).subs(pt)
D_p = D.subs(sub_2b2_main).subs(pt)
Eq4_p = ((d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D).subs(sub_2b2_main).subs(pt)
print("  Check Eq4[0..1] == 0:", Eq4_p[0, :] == sp.zeros(1, 3), Eq4_p[1, :] == sp.zeros(1, 3))
t1_p = Eq4_p[2, :]
Q_p = (-(d2*I3 - d0*U)*D - (e2*I3 - e0*U)*U - (f2/w)*I3 + (f0/w)*U).subs(sub_2b2_main).subs(pt) + sp.Matrix([1,0,0])*t1_p
Eq1_p = (-U*Q_p + (b2*I3 - b0*U)*D + (g2*I3 - g0*U)*U + (h2/w)*I3 - (h0/w)*U).subs(sub_2b2_main).subs(pt)
Eq2_p = (-D*Q_p + (b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + (h1/w)*I3 - (h0/w)*D).subs(sub_2b2_main).subs(pt)
print("  Numeric Eq1[1..2] == 0?", Eq1_p[1, :] == sp.zeros(1, 3), Eq1_p[2, :] == sp.zeros(1, 3))
print("  Numeric Eq2[0..1] == 0?", Eq2_p[0, :] == sp.zeros(1, 3), Eq2_p[1, :] == sp.zeros(1, 3))
print("  Numeric Eq2[2] == Eq1[0]?", Eq2_p[2, :] == Eq1_p[0, :])
# WHOA!! CHECK IF Eq1, Eq2 ARE ALREADY IDENTICALLY ZERO (OR WHAT REMAINS)!
if Eq1_p[1, :] == sp.zeros(1, 3) and Eq1_p[2, :] == sp.zeros(1, 3) and Eq2_p[0, :] == sp.zeros(1, 3) and Eq2_p[1, :] == sp.zeros(1, 3) and Eq2_p[2, :] == Eq1_p[0, :]:
    print("  *** HOLY COW!! ALL OF Eq1 AND Eq2 ARE ALREADY IDENTICALLY SATISFIED!! ***")
    # Now check M_{0, j} in K!!
    # Need c0, c1, c2 from m10_c2 = [t10, 0, 0] (with t10 = m10_c1[2])!
    t10_p = (-d0*e2*w + d1*w**2 - e0*f2).subs(sub_2b2_main).subs(pt) / pt[w]**2
    c0_p = (t10_p*pt[w]**2 + (d0*g0*w + e0*h0 - e2*w**2).subs(sub_2b2_main).subs(pt)) / pt[w]**2
    c1_p = ((d0*g1*w + e0*h1).subs(sub_2b2_main).subs(pt)) / pt[w]**2
    c2_p = ((d0*g2*w - d2*w**2 + e0*h2).subs(sub_2b2_main).subs(pt)) / pt[w]**2
    wv = pt[w]
    c_arr = [c0_p, c1_p, c2_p]
    R = []
    for a in range(3):
        r0 = [c_arr[a], wv*Q_p[a, 1], wv*Q_p[a, 2], wv**2*Q_p[a, 0]]
        r1 = [1 if a == 2 else 0, wv*D_p[a, 1], wv*D_p[a, 2], wv**2*D_p[a, 0]]
        r2 = [1 if a == 0 else 0, wv*U_p[a, 1], wv*U_p[a, 2], wv**2*U_p[a, 0]]
        r3 = [0, 1 if a == 1 else 0, 1 if a == 2 else 0, wv if a == 0 else 0]
        R.append(sp.Matrix([r0, r1, r2, r3]))
    def mat_M(i, j): return sp.Matrix(3, 3, lambda a, b: (R[b] * R[a])[i, j])
    K_mat = sp.Matrix([[mat_M(3, j)[a, b] for a in range(3) for b in range(3)] for j in range(4)])
    m0_ok = [sp.Matrix.vstack(K_mat, sp.Matrix([[mat_M(0, j)[a, b] for a in range(3) for b in range(3)]])).rank() == 4 for j in range(4)]
    m20_ok = sp.Matrix.vstack(K_mat, sp.Matrix([[mat_M(2, 0)[a, b] for a in range(3) for b in range(3)]])).rank() == 4
    print(f"  2B2 main branch: M20 in K? {m20_ok}, M0j in K? {m0_ok}, det(R0) != 0? {R[0].det() != 0}")
else:
    print("  Eq1_p[1,:]:", Eq1_p[1, :])
    print("  Eq2_p[0,:]:", Eq2_p[0, :])
    print("  Eq2_p[2,:] - Eq1_p[0,:]:", Eq2_p[2, :] - Eq1_p[0, :])

# =========================================================================
# PART 2: Case 2B2 boundary (d0*e1 - d1*e0 + e1*w == 0, i.e., d1 = e1*(d0 + w)/e0)
# =========================================================================
print("\n=== PART 2: Case 2B2 boundary (d1 = e1*(d0+w)/e0) ===")
sub_2b2_bd = {f0: (e1*w**2 - d0*e0*w)/e0, f1: -d0*e1*w/e0, d1: e1*(d0 + w)/e0}
Eq4_bd = sp.simplify(((d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D).subs(sub_2b2_bd))
for r in [0, 1]:
    print(f"  Eq4_bd[{r}, :] =", [sp.factor(Eq4_bd[r, j]) for j in range(3)])

print(f"\nDone in {time.time()-t0:.2f}s")
