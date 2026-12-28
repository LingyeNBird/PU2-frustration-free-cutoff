import sympy as sp
import numpy as np
import time

t0 = time.time()

# PART 1: Verify Case 1c with general w (w^5 = 1)!
w = sp.Symbol('w')
b0, b1, b2, g0, g1, g2, h0, h1 = sp.symbols('b0 b1 b2 g0 g1 g2 h0 h1')
lam = b2 / b0
h2 = sp.simplify(w * (g0 * lam**2 + (h0/w - g2) * lam))
U = sp.Matrix([
    [h0/w**2, b0/w, g0/w],
    [h1/w**2, b1/w, g1/w],
    [h2/w**2, b2/w, g2/w],
])
# Check row_2(U - lam*I) - (lam/w)*row_0(U - lam*I)!!
# Wait: U[0, 1] = b0/w, U[2, 1] = b2/w = lam * b0/w! So row_2 - lam * row_0 cancels col 1!
rdiff = sp.simplify(U.row(2) - lam * U.row(0) - sp.Matrix([[ -lam**2, 0, lam ]]))
# Wait: (U - lam*I).row(2) - lam * (U - lam*I).row(0):
Ulam = U - lam * sp.eye(3)
rd = sp.simplify(Ulam.row(2) - lam * Ulam.row(0))
print("=== PART 1: (U - lam I) row2 - lam*row0 with general w ===")
print("  rd =", [sp.factor(x) for x in rd])
# CHECK THAT FACTOR!!
# If rd[0] = 0 AND rd[2] = 0, what is the relation between g0, g2, lam, w?
# Notice rd = [lam*(b0*g2*w - b0*lam*w^2 - b2*g0*w) / ..., 0, ...] -> check exact output!

# Check Case 1c boundary when g2 = g0*lam + lam*w (or whatever makes rd = 0)!
g2_bd = sp.solve(rd[2], g2)[0]
print("  boundary g2 =", sp.factor(g2_bd))
U_bd = sp.simplify(U.subs(g2, g2_bd))
print("  det(U_bd - lam I) =", sp.factor((U_bd - lam * sp.eye(3)).det()))
# Compute C1_mod on this boundary!
c0_bd = sp.simplify((g0 * lam + h0 / w - g2).subs(g2, g2_bd))
D0_bd = -(g0/b0)*U_bd - (c0_bd/b0)*sp.eye(3)
C1_bd = sp.simplify(-b0 * D0_bd**2 + (b1 - h0/w) * D0_bd - g0 * D0_bd * U_bd + g1 * U_bd + (h1/w) * sp.eye(3))
# Express C1_bd as lin comb of U_bd and I!
r1_bd = sp.simplify(((b0**2*g1*w - b0*b1*g0*w + b0*g0*g2*w - b2*g0**2*w)/(b0**2*w)).subs(g2, g2_bd))
r0_bd = sp.simplify(((b0**3*h1 + b0**2*b1*g2*w - b0**2*b1*h0 - b0**2*g2**2*w + b0**2*g2*h0 - b0*b1*b2*g0*w + 2*b0*b2*g0*g2*w - b0*b2*g0*h0 - b2**2*g0**2*w)/(b0**3*w)).subs(g2, g2_bd))
print("  C1_bd - (r1_bd*U_bd + r0_bd*I) =", sp.simplify(C1_bd - (r1_bd * U_bd + r0_bd * sp.eye(3))))
print("  r1_bd =", sp.factor(r1_bd))
print("  r0_bd =", sp.factor(r0_bd))
# Check if r1_bd * lam + r0_bd == 0 on boundary!
print("  r1_bd * lam + r0_bd =", sp.factor(r1_bd * lam + r0_bd))

# =========================================================================
# PART 2: CASE 2 (dim W = 3, g_5 = 1, K_3 = H = span{b3, b1, b2})!
# WAIT A SECOND!! STOP AND THINK ABOUT CASE 2!!
# Remember in Case 2:
#   - dim K = 4, dim G_3 = 4, dim G_4 = 3, dim G_5 = 1, dim G_6 = 0
#   - G_5(h) = span{Psi} with T Psi = w Psi, dim S_2(Psi) = 4
#   - K_3 = H = span{b3, b1, b2}, K_2 = span{b3}
#   - M30 = [0, alpha, gamma] has RANK 2 (alpha, gamma linearly independent in C^3!)
#   - Remember ALSO from earlier:
#       L_{e_a}(y_j) = w^{-1} R_{e_a}(y_j) in A_5 = span{eta} (EXACT, NOT JUST PAIRED WITH Psi!)
#       AND R_a = w^{-2} (P_0^T)^{-1} P_a!
#       AND det(R_0) != 0!
#   HOLD EVERYTHING!!
#   Let's check in SymPy: IN CASE 2 (dim W = 3), LOOK AT `R_0`!!
#   Wait: in `K_3 = H`, `R_0` maps `H` to `H`, AND `R_0` IS INVERTIBLE!
#   What are the 4 matrices `M10, M20, M11, M12, M13, M21, M22, M23` saying about `Q, D, U`?!
#   WAIT A SECOND!!
#   LOOK AT OUR 4 VERIFIED MATRIX IDENTITIES FROM `task-522` FOR CASE 2:
#     (1) (gm2 I - gm0 U) Q + (b2 I - b0 U) D + (g2 I - g0 U) U + (h2/w) I - (h0/w) U = gamma * t2^T
#     (2) (gm1 I - gm0 D) Q + (b1 I - b0 D) D + (g1 I - g0 D) U + (h1/w) I - (h0/w) D = alpha * t2^T
#     (3) (a2  I - a0  U) Q + (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = gamma * t1^T
#     (4) (a1  I - a0  D) Q + (d1 I - d0 D) D + (e1 I - e0 D) U + (f1/w) I - (f0/w) D = alpha * t1^T
#   STOP EVERYTHING!!
#   MULTIPLY ALL FOUR EQUATIONS ON THE LEFT BY `n^T`, WHERE `n` IS THE UNIQUE NONZERO VECTOR
#   ORTHOGONAL TO BOTH `alpha` AND `gamma` (`n^T alpha = 0` AND `n^T gamma = 0`!!)!!
#   **THE RIGHT-HAND SIDES OF ALL FOUR EQUATIONS BECOME IDENTICALLY ZERO!!**
#   WAIT A SECOND!!
#   NOT ONLY THAT!! WE STILL HAVE `M_{1, 0}` AND `M_{2, 0}`:
#     (5) n^T [ (gm2 I - gm0 U) c + (b2 I - b0 U) alpha + (g2 I - g0 U) gamma ] = 0
#     (6) n^T [ (gm1 I - gm0 D) c + (b1 I - b0 D) alpha + (g1 I - g0 D) gamma ] = 0
#     (7) n^T [ (a2  I - a0  U) c + (d2 I - d0 U) alpha + (e2 I - e0 U) gamma ] = 0
#     (8) n^T [ (a1  I - a0  D) c + (d1 I - d0 D) alpha + (e1 I - e0 D) gamma ] = 0
#   WAIT EVEN BETTER: WHAT IS `n^T M_{3, 0}`?! `n^T M_{3, 0} = (0, n^T alpha, n^T gamma) = (0, 0, 0)`!!
#   SO `n^T X = 0` ON `M_{3, 0}`, WHICH MEANS:
#     For EVERY `X in K`, `n^T col_1(X) = n^T D col_0(X)` AND `n^T col_2(X) = n^T U col_0(X)`!!
#   That's TWO linear relations on `K` (out of 5):
#     r_1 := (n^T D) \otimes e_0 - n \otimes e_1  in R
#     r_2 := (n^T U) \otimes e_0 - n \otimes e_2  in R!!
#
#   WAIT A SECOND!! CHECK `K_0` FIRST!!
#   Earlier we saw `K_0` IS A REAL EXAMPLE OF `(dim K = 4, g_3 = 4, g_4 = 3, g_5 = 1, g_6 = 0)` WITH `dim W = 3` (`BIJ`),
#   AND `K_0` HAS `per5 = 0`!
#   Let's inspect `K_0`'s exact `R_0, R_1, R_2` in Python right now to see what `K_0` fails compared to `IsFF1DPeriodicQ h 5`!
# =========================================================================

print("\n=== PART 2: Inspect K_0 (dims=[3,4,4,3,1,0], dim W = 3, BIJ) ===")
# K_0 = span{E01, E12, (e0+e1) x e0, (e0+e2) x (e0+e1)}
K0 = np.array([
    [0,1,0, 0,0,0, 0,0,0],
    [0,0,0, 0,0,1, 0,0,0],
    [1,0,0, 1,0,0, 0,0,0],
    [1,1,0, 0,0,0, 1,1,0],
], dtype=float)
# Relations R0 = nullspace(K0)
U_s, s_s, Vh_s = np.linalg.svd(K0, full_matrices=True)
R0_rels = Vh_s[4:]  # 5 x 9
# Compute G_3, G_4, G_5 of K_0!
def ns_real(A, tol=1e-8):
    _, s, Vh = np.linalg.svd(A, full_matrices=True)
    return Vh[np.sum(s > tol):]

G = {2: K0}
for L in range(3, 7):
    prev = G[L-1]; g = len(prev)
    if g == 0: G[L] = np.zeros((0, 3**L)); continue
    prev_r = prev.reshape(g, 3**(L-2), 3)
    E = np.vstack([np.einsum('isa,ab->sib', prev_r, r.reshape(3,3)).reshape(3**(L-2), g*3) for r in R0_rels])
    ns = ns_real(E)
    G[L] = np.einsum('nib,ij->njb', ns.reshape(len(ns), g, 3), prev).reshape(len(ns), 3**L) if len(ns) else np.zeros((0, 3**L))
print("K_0 dims:", [len(G[L]) for L in range(2, 7)])
# Check det(cFirst(z)) and det(cLast(z)) on G_3(K_0) as polynomials in z = (z0, z1, z2)!
z0, z1, z2 = sp.symbols('z0 z1 z2')
# Rational exact G_3 for K_0:
G3_r = G[3].reshape(4, 3, 9)
# Pick basis of G_2 = K0 (4x9), project via lstsq!
K0_pinv = np.linalg.pinv(K0.T)  # 4 x 9, K0_pinv @ v gives coords in K0
L_mats = [K0_pinv @ G3_r[:, a, :].T for a in range(3)]  # 4 x 4
R_mats = [K0_pinv @ G[3].reshape(4, 9, 3)[:, :, a].T for a in range(3)]  # 4 x 4
# Print det(z0 L0 + z1 L1 + z2 L2) and det(z0 R0 + z1 R1 + z2 R2) rounded!
L_poly = z0 * sp.Matrix(np.round(L_mats[0], 6)) + z1 * sp.Matrix(np.round(L_mats[1], 6)) + z2 * sp.Matrix(np.round(L_mats[2], 6))
R_poly = z0 * sp.Matrix(np.round(R_mats[0], 6)) + z1 * sp.Matrix(np.round(R_mats[1], 6)) + z2 * sp.Matrix(np.round(R_mats[2], 6))
detL = sp.expand(L_poly.det())
detR = sp.expand(R_poly.det())
# Clean tiny coeffs
def clean_poly(expr):
    p = sp.Poly(expr, z0, z1, z2)
    return sp.Poly({m: round(float(c), 3) for m, c in p.terms() if abs(float(c)) > 1e-4}, z0, z1, z2).as_expr()
print("  K_0 det(L_z) =", sp.factor(clean_poly(detL)))
print("  K_0 det(R_z) =", sp.factor(clean_poly(detR)))
print(f"Done in {time.time()-t0:.2f}s")
