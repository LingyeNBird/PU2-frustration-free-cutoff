import sympy as sp
import numpy as np
import time

t0 = time.time()

# PART 1: Verify the EXACT Case 1c (b0 != 0) cancellation in SymPy!
w = sp.Symbol('w')
b0, b1, b2, g0, g1, g2, h0, h1, h2 = sp.symbols('b0 b1 b2 g0 g1 g2 h0 h1 h2')
lam = b2 / b0
c0 = g0 * lam + h0 / w - g2
h2_sub = sp.simplify(w * (g0 * lam**2 + (h0/w - g2) * lam))
U = sp.Matrix([
    [h0/w**2, b0/w, g0/w],
    [h1/w**2, b1/w, g1/w],
    [h2_sub/w**2, b2/w, g2/w],
])
# D0 = -(g0/b0)*U - (c0/b0)*I
D0 = -(g0/b0)*U - (c0/b0)*sp.eye(3)
C1_mod = sp.simplify(-b0 * D0**2 + (b1 - h0/w) * D0 - g0 * D0 * U + g1 * U + (h1/w) * sp.eye(3))
# Check if C1_mod is LINEAR in U: C1_mod = r1 * U + r0 * I!!
# Let's compute r1 and r0 directly!
r1 = sp.simplify(g0 * c0 / b0 - (b1 - h0/w) * g0 / b0 + g1)
r0 = sp.simplify(-c0**2 / b0 - (b1 - h0/w) * c0 / b0 + h1/w)
diff_lin = sp.simplify(C1_mod - (r1 * U + r0 * sp.eye(3)))
print("=== PART 1: Case 1c exact linear collapse ===")
print("  C1_mod - (r1*U + r0*I) =", diff_lin)
print("  r1 =", sp.factor(r1))
print("  r0 =", sp.factor(r0))

# CHECK: When r1 != 0, mu = -r0 / r1, and U - mu I has rank <= 1 (cols proportional to alpha)!
# Wait: check if mu = -r0/r1 ALSO works with x = (1, nu, mu) where nu = -(g0*mu + c0)/b0!
# Check U * [1, nu, mu]^T - mu * [1, nu, mu]^T!
mu = sp.Symbol('mu')
nu = -(g0 * mu + c0) / b0
x_vec = sp.Matrix([1, nu, mu])
Ux_diff = sp.simplify(U * x_vec - mu * x_vec)
print("\n  Check U*[1, nu, mu] - mu*[1, nu, mu]:")
for i in range(3):
    print(f"    row {i}: {sp.factor(Ux_diff[i])}")
# WAIT A SECOND!! Look at row 0 of Ux_diff!
# Substitute w = 1 to see it super cleanly!
print("  At w = 1:")
for i in range(3):
    print(f"    row {i}: {sp.factor(Ux_diff[i].subs(w, 1))}")

# =========================================================================
# PART 2: CASE 2 (dim W = 3, gamma != 0, alpha & gamma linearly independent)!
# Remember in Case 2:
#   row_3(R0) = (0, 0, 0, w)
#   row_3(R1) = (0, 1, 0, 0)
#   row_3(R2) = (0, 0, 1, 0)
#   col_0(Ra) = (c_a, alpha_a, gamma_a, 0)^T
#   M30 = [0, alpha, gamma],  M33 = [w^2 e0, f, h],  M31 = [w e1, d, b],  M32 = [w e2, e, g]
#   D = [f/w^2, d/w, e/w],  U = [h/w^2, b/w, g/w]
# Now compute BOTH (col1(M2j) - D col0(M2j)) AND (col2(M2j) - U col0(M2j)) for j = 0, 1, 2, 3!
# AND BOTH (col1(M1j) - D col0(M1j)) AND (col2(M1j) - U col0(M1j)) for j = 0, 1, 2, 3!
# Remember for EVERY X in K:
#   there exists scalar t(X) such that:
#     col1(X) - D col0(X) = t(X) * alpha
#     col2(X) - U col0(X) = t(X) * gamma!!
# =========================================================================
print("\n=== PART 2: Case 2 (dim W = 3, gamma != 0) exact matrix identities ===")
a0, a1, a2, gm0, gm1, gm2 = sp.symbols('a0 a1 a2 gm0 gm1 gm2')
c0s, c1s, c2s = sp.symbols('c0 c1 c2')
d0, d1, d2, e0, e1, e2, f0, f1, f2 = sp.symbols('d0 d1 d2 e0 e1 e2 f0 f1 f2')
p0, p1, p2, q0, q1, q2, r0s, r1s, r2s = sp.symbols('p0 p1 p2 q0 q1 q2 r0 r1 r2')
R = [
    sp.Matrix([[c0s, p0, q0, r0s], [a0, d0, e0, f0], [gm0, b0, g0, h0], [0, 0, 0, w]]),
    sp.Matrix([[c1s, p1, q1, r1s], [a1, d1, e1, f1], [gm1, b1, g1, h1], [0, 1, 0, 0]]),
    sp.Matrix([[c2s, p2, q2, r2s], [a2, d2, e2, f2], [gm2, b2, g2, h2], [0, 0, 1, 0]]),
]
U_c2 = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D_c2 = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
P_vec = sp.Matrix([r0s/w**2, p0/w, q0/w]) # row 0 of R_0!
P1_vec = sp.Matrix([r1s/w**2, p1/w, q1/w])
P2_vec = sp.Matrix([r2s/w**2, p2/w, q2/w])
# Wait: col1(M2j) - D col0(M2j) for [M23/w^2, M21/w, M22/w]!
M2 = [sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[2, j])) for j in range(4)]
M1 = [sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[1, j])) for j in range(4)]

# Notice M2[j](a, b) = gm_b * R_a[0, j] + b_b * R_a[1, j] + g_b * R_a[2, j] + h_b * R_a[3, j]!
# So [M23/w^2, M21/w, M22/w] at col b has EXACT formula:
#   gm_b * Q_mat + b_b * D_c2 + g_b * U_c2 + (h_b/w) * I_3
# where Q_mat = [[r0/w^2, p0/w, q0/w], [r1/w^2, p1/w, q1/w], [r2/w^2, p2/w, q2/w]]!
Q_mat = sp.Matrix([[r0s/w**2, p0/w, q0/w], [r1s/w**2, p1/w, q1/w], [r2s/w**2, p2/w, q2/w]])

# Check:
#   col2(M2) - U @ col0(M2) = (gm2 I - gm0 U) Q + (b2 I - b0 U) D + (g2 I - g0 U) U + (h2/w) I - (h0/w) U  = gamma * t2^T!
#   col1(M2) - D @ col0(M2) = (gm1 I - gm0 D) Q + (b1 I - b0 D) D + (g1 I - g0 D) U + (h1/w) I - (h0/w) D  = alpha * t2^T!
#   col2(M1) - U @ col0(M1) = (a2 I - a0 U) Q   + (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U  = gamma * t1^T!
#   col1(M1) - D @ col0(M1) = (a1 I - a0 D) Q   + (d1 I - d0 D) D + (e1 I - e0 D) U + (f1/w) I - (f0/w) D  = alpha * t1^T!
# AND FOR j = 0 (M20 and M10):
#   col2(M20) - U @ col0(M20) = (gm2 I - gm0 U) c + (b2 I - b0 U) alpha + (g2 I - g0 U) gamma = t20 * gamma!
#   col1(M20) - D @ col0(M20) = (gm1 I - gm0 D) c + (b1 I - b0 D) alpha + (g1 I - g0 D) gamma = t20 * alpha!
#   col2(M10) - U @ col0(M10) = (a2 I - a0 U) c   + (d2 I - d0 U) alpha + (e2 I - e0 U) gamma = t10 * gamma!
#   col1(M10) - D @ col0(M10) = (a1 I - a0 D) c   + (d1 I - d0 D) alpha + (e1 I - e0 D) gamma = t10 * alpha!
#
# **WAIT A SECOND!! STOP EVERYTHING!! VERIFY ALL 4 MATRIX IDENTITIES IN 1 SECOND!!**
for label, M_arr, x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2 in [
    ("M2", M2, gm0, gm1, gm2, b0, b1, b2, g0, g1, g2, h0, h1, h2),
    ("M1", M1, a0,  a1,  a2,  d0, d1, d2, e0, e1, e2, f0, f1, f2),
]:
    lhs_c2 = sp.zeros(3, 3)
    lhs_c1 = sp.zeros(3, 3)
    for col_idx, (j, sc) in enumerate([(3, w**2), (1, w), (2, w)]):
        v2 = (M_arr[j][:, 2] - U_c2 * M_arr[j][:, 0]) / sc
        v1 = (M_arr[j][:, 1] - D_c2 * M_arr[j][:, 0]) / sc
        for r in range(3):
            lhs_c2[r, col_idx] = v2[r]
            lhs_c1[r, col_idx] = v1[r]
    exp_c2 = (x2*sp.eye(3) - x0*U_c2)*Q_mat + (y2*sp.eye(3) - y0*U_c2)*D_c2 + (z2*sp.eye(3) - z0*U_c2)*U_c2 + (u2/w)*sp.eye(3) - (u0/w)*U_c2
    exp_c1 = (x1*sp.eye(3) - x0*D_c2)*Q_mat + (y1*sp.eye(3) - y0*D_c2)*D_c2 + (z1*sp.eye(3) - z0*D_c2)*U_c2 + (u1/w)*sp.eye(3) - (u0/w)*D_c2
    print(f"  {label} col2 identity diff zero?", sp.simplify(lhs_c2 - exp_c2) == sp.zeros(3, 3))
    print(f"  {label} col1 identity diff zero?", sp.simplify(lhs_c1 - exp_c1) == sp.zeros(3, 3))

print(f"Done in {time.time()-t0:.2f}s")
