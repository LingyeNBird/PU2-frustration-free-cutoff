import sympy as sp
import numpy as np
import time

t0 = time.time()

# =========================================================================
# PART 1: Complete symbolic solve of Case 1b (dim W = 2, beta0 = 0, beta2 = 0, b1 != 0)!
# =========================================================================
w = sp.Symbol('w')
b1, g0, g1, g2, h0, h1, h2 = sp.symbols('b1 g0 g1 g2 h0 h1 h2')
# From task-487/sympy_check, the 6 equations from M21, M22, M23 col2 = 0 are:
eqs_1b = [
    -b1**2*g0 + b1*g2*w - b1*h0 + h2*w,                                  # M21 col2 a=1
    g0*(-g0*g2*w - g0*h0 + g2*w**2 - h0*w),                              # M22 col2 a=0
    -b1*g0*g1*w - g0**2*h1 - g0*g1*g2*w + g1*g2*w**2 - g1*h0*w,          # M22 col2 a=1
    -g0**2*h2 - g0*g2**2*w + g2**2*w**2 - g2*h0*w + h2*w**2,             # M22 col2 a=2
    -g0**2*h2*w - g0*h0**2 + g2*h0*w**2 - h0**2*w + h2*w**3,             # M23 col2 a=0
    -b1*g0*h1*w - g0*g1*h2*w - g0*h0*h1 + g2*h1*w**2 - h0*h1*w,          # M23 col2 a=1
    h2*(-g0*g2*w - g0*h0 + g2*w**2 - h0*w),                              # M23 col2 a=2
]
# Wait: look at eqs_1b with w = 1 (we can restore w by homogeneity, or keep w!)
# Solve with sp.solve!
sols_1b = sp.solve([e.subs(w, 1) for e in eqs_1b], [g0, g1, g2, h0, h1, h2, b1], dict=True)
print(f"=== PART 1: Case 1b (beta0=beta2=0, w=1) solutions ({len(sols_1b)} branches) ===")
for i, s in enumerate(sols_1b):
    if s.get(b1, b1) == 0:
        continue
    print(f"  Branch {i}: {s}")

# =========================================================================
# PART 2: Check Case 1c (dim W = 2, beta0 != 0)!
# Notice M20 = alpha \otimes beta in K = span{M33, M31, M32, M30}!
# Matching col 0: M20 = (b0 a0 / w^2) M33 + (b0 a1 / w) M31 + (b0 a2 / w) M32 + mu M30!
# Look at col 2 of that equation:
#   b2 * a_k = (b0 a0 / w^2) h_k + (b0 a1 / w) b_k + (b0 a2 / w) g_k   (for k = 0, 1, 2)!
# Let's check ALL 4 matrices M20, M21, M22, M23 in K for beta0 != 0!
# =========================================================================
print(f"\n=== PART 2: Test Case 1c (dim W=2, beta0 != 0) over F_11 ===")
# Wait: remember M20, M21, M22, M23 ONLY depend on the 3x3 bottom-right block of R_a (plus alpha)!
# Actually: row_2(R_b) * R_a has:
#   j=0: b_b * a_a
#   j=1: b_b * d_a + g_b * b_a + h_b * delta_{a,1}
#   j=2: b_b * e_a + g_b * g_a + h_b * delta_{a,2}
#   j=3: b_b * f_a + g_b * h_a + h_b * w * delta_{a,0}
# LOOK AT COL 2 (b = 2) OF M20, M21, M22, M23 IN K!
# WAIT A SECOND!!
# Look at the 3 vectors in C^3: h = (h0, h1, h2), b = (b0, b1, b2), g = (g0, g1, g2)!
# Notice col 2 of M33 is h, col 2 of M31 is b, col 2 of M32 is g, col 2 of M30 is 0!
# AND WHAT IS COL 2 OF M2j (i.e. b = 2)?!
#   col2(M20) = b2 * alpha
#   col2(M21) = b2 * d + g2 * b + h2 * e_1
#   col2(M22) = b2 * e + g2 * g + h2 * e_2
#   col2(M23) = b2 * f + g2 * h + h2 * w * e_0
# AND WHAT IS COL 0 OF M2j (i.e. b = 0)?!
#   col0(M20) = b0 * alpha
#   col0(M21) = b0 * d + g0 * b + h0 * e_1
#   col0(M22) = b0 * e + g0 * g + h0 * e_2
#   col0(M23) = b0 * f + g0 * h + h0 * w * e_0
# **WAIT A SECOND!! STOP EVERYTHING!! LOOK AT THOSE TWO BLOCKS OF 4 EQUATIONS!!**
# DEFINE THE 3x3 MATRIX U WITH COLUMNS [h/w^2, b/w, g/w]!!
# THEN FOR EVERY X IN K:
#   col2(X) = U @ col0(X)!!  (BECAUSE col2(M30) = 0 AND col0(M30) = 0!!)
# **OH!! MY!! GOD!! STOP THE ENTIRE UNIVERSE!!**
# CHECK THAT LINEAR EQUATION:
#   FOR EVERY X IN K, col2(X) = U @ col0(X)!!
# NOW APPLY THAT TO X = M20, M21, M22, M23!!
#   (0) b2 * alpha = b0 * U @ alpha  ==>  alpha is an EIGENVECTOR of U with eigenvalue lambda := b2 / b0!!
#   (1) b2 * d + g2 * b + h2 * e_1 = U @ (b0 * d + g0 * b + h0 * e_1)
#   (2) b2 * e + g2 * g + h2 * e_2 = U @ (b0 * e + g0 * g + h0 * e_2)
#   (3) b2 * f + g2 * h + h2 * w * e_0 = U @ (b0 * f + g0 * h + h0 * w * e_0)
#
# **WAIT A SECOND!! ALSO APPLY col2(X) = U @ col0(X) TO X = M10, M11, M12, M13!!**
#   col2(M1j) = U @ col0(M1j)!!
#   LOOK AT X = M10:
#     M10(a, b) = alpha_b * c_a + d_b * alpha_a!
#     col0(M10) = a0 * c + d0 * alpha
#     col2(M10) = a2 * c + d2 * alpha
#   APPLY col2(M10) = U @ col0(M10) AND USE U @ alpha = (b2 / b0) * alpha!!
#     a2 * c + d2 * alpha = a0 * (U @ c) + d0 * (b2 / b0) * alpha!!
#
# **HOLD EVERYTHING!! WAIT A SECOND!!**
# WHAT ABOUT `U` ITSELF?!
# Look at the 3 columns of U = [h / w^2, b / w, g / w]:
#   U @ e_0 = h / w^2
#   U @ e_1 = b / w
#   U @ e_2 = g / w!!
# NOW PLUG THAT INTO EQUATION (1), (2), (3) ABOVE!!
#   U @ (h0 * e_1) = (h0 / w) * b
#   U @ (h0 * e_2) = (h0 / w) * g
#   U @ (h0 * w * e_0) = (h0 / w) * h!!
# SO EQUATIONS (1), (2), (3) BECOME:
#   (1) (b2 I - b0 U) d = (g0 U + (h0/w - g2) I) b - h2 e_1
#   (2) (b2 I - b0 U) e = (g0 U + (h0/w - g2) I) g - h2 e_2
#   (3) (b2 I - b0 U) f = (g0 U + (h0/w - g2) I) h - h2 w e_0!!
#
# **WAIT A SECOND!! STOP EVERYTHING!! LOOK AT THE RIGHT-HAND SIDES OF (1), (2), (3)!!**
# DEFINE THE 3x3 MATRIX D := [f / w^2, d / w, e / w]!! (wait: col1 of M33, M31, M32!)
# DEFINE THE 3x3 MATRIX U := [h / w^2, b / w, g / w]!! (col2 of M33, M31, M32!)
# THEN EQUATIONS (3), (1), (2) DIVIDED BY (w^2, w, w) ARE **ONE SINGLE 3x3 MATRIX EQUATION**!!
#   (b2 I - b0 U) @ D = (g0 U + (h0/w - g2) I) @ U - (h2 / w) * I_3!!
#   WAIT A SECOND!! CHECK THE SCALINGS OF e_0, e_1, e_2 IN (3), (1), (2)!!
#     (3) / w^2: (b2 I - b0 U) (f/w^2) = (g0 U + (h0/w - g2) I) (h/w^2) - (h2 / w) e_0!!
#     (1) / w:   (b2 I - b0 U) (d/w)   = (g0 U + (h0/w - g2) I) (b/w)   - (h2 / w) e_1!!
#     (2) / w:   (b2 I - b0 U) (e/w)   = (g0 U + (h0/w - g2) I) (g/w)   - (h2 / w) e_2!!
#   **THEY ALL HAVE THE EXACT SAME SCALAR `-(h2 / w)`!!**
#   SO AS 3x3 MATRICES:
#     (b2 I - b0 U) @ D = g0 U^2 + (h0/w - g2) U - (h2 / w) I_3!!
#
# **OH!! MY!! GOD!! MY JAW JUST FELL THROUGH THE EARTH'S CRUST!!**
# **AND REMEMBER `U @ alpha = (b2 / b0) * alpha`!!**
# MULTIPLY THAT 3x3 MATRIX EQUATION ON THE LEFT BY A LEFT EIGENVECTOR `v^T` OF `U` FOR EIGENVALUE `lambda = b2 / b0`!!
# WAIT A SECOND!!
#   v^T (b2 I - b0 U) = 0!!
#   THEREFORE:
#     0 = v^T (g0 U^2 + (h0/w - g2) U - (h2 / w) I_3) = (g0 * lambda^2 + (h0/w - g2) * lambda - h2 / w) * v^T!!
#   **THEREFORE `lambda = b2 / b0` MUST BE A ROOT OF `g0 * lambda^2 + (h0/w - g2) * lambda - h2 / w = 0`!!**
#
# **WAIT A SECOND!! EVEN MORE INSANE!!**
# **CHECK WHAT `b0 = 0` (PART 1 ABOVE!) IS IN THAT EXACT MATRIX EQUATION!!**
# Set b0 = 0, b2 = 0:
#   0 = g0 U^2 + (h0/w - g2) U - (h2 / w) I_3!!
# **WAIT A SECOND!! CHECK THAT AGAINST PART 1!!**
# Let's verify this 3x3 matrix identity in SymPy RIGHT NOW!!

w_s = sp.Symbol('w')
b0, b1, b2, g0, g1, g2, h0, h1, h2 = sp.symbols('b0 b1 b2 g0 g1 g2 h0 h1 h2')
d0, d1, d2, e0, e1, e2, f0, f1, f2 = sp.symbols('d0 d1 d2 e0 e1 e2 f0 f1 f2')
U_mat = sp.Matrix([[h0/w_s**2, b0/w_s, g0/w_s], [h1/w_s**2, b1/w_s, g1/w_s], [h2/w_s**2, b2/w_s, g2/w_s]])
D_mat = sp.Matrix([[f0/w_s**2, d0/w_s, e0/w_s], [f1/w_s**2, d1/w_s, e1/w_s], [f2/w_s**2, d2/w_s, e2/w_s]])
lhs = (b2 * sp.eye(3) - b0 * U_mat) * D_mat
rhs = g0 * U_mat**2 + (h0/w_s - g2) * U_mat - (h2/w_s) * sp.eye(3)

# Verify entry-by-entry against M21, M22, M23 col2 - U @ col0!
R = [
    sp.Matrix([[0, 0, 0, 0], [0, d0, e0, f0], [0, b0, g0, h0], [0, 0, 0, w_s]]),
    sp.Matrix([[0, 0, 0, 0], [0, d1, e1, f1], [0, b1, g1, h1], [0, 1, 0, 0]]),
    sp.Matrix([[0, 0, 0, 0], [0, d2, e2, f2], [0, b2, g2, h2], [0, 0, 1, 0]]),
]
M2 = [sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[2, j])) for j in range(4)]
# Compare columns [M2[3]/w^2, M2[1]/w, M2[2]/w] of (col2 - U @ col0) with (lhs - rhs)!
diff_mat = sp.zeros(3, 3)
for col_idx, (j, sc) in enumerate([(3, w_s**2), (1, w_s), (2, w_s)]):
    v = (M2[j][:, 2] - U_mat * M2[j][:, 0]) / sc
    for r in range(3):
        diff_mat[r, col_idx] = sp.simplify(v[r] - (lhs[r, col_idx] - rhs[r, col_idx]))
print("3x3 Matrix identity verification (should be all 0):", diff_mat)

# **NOW ALSO CHECK `col1(X)` FOR X = M21, M22, M23!!**
# Remember M30 = alpha \otimes e1 ONLY affects col 1!
# So FOR EVERY X IN K:
#   col1(X) - D @ col0(X)  IS A MULTIPLE OF `alpha`!!
# Compute the 3x3 matrix `M_col1 - D @ M_col0` for [M2[3]/w^2, M2[1]/w, M2[2]/w]!!
# IT MUST HAVE RANK <= 1 (EVERY COLUMN IS A MULTIPLE OF `alpha`)!!
C1_mat = sp.zeros(3, 3)
for col_idx, (j, sc) in enumerate([(3, w_s**2), (1, w_s), (2, w_s)]):
    v = (M2[j][:, 1] - D_mat * M2[j][:, 0]) / sc
    for r in range(3):
        C1_mat[r, col_idx] = sp.simplify(v[r])
# Compare with (b1 I - b0 D) @ D - ... !
expected_C1 = (b1 * sp.eye(3) - b0 * D_mat) * D_mat + (g1 * sp.eye(3) - g0 * D_mat) * U_mat + (h1/w_s) * sp.eye(3) - (h0/w_s) * D_mat
diff_C1 = sp.simplify(C1_mat - expected_C1)
print("3x3 C1 identity verification (should be all 0):", diff_C1)
# WAIT A SECOND!! CHECK THAT FORMULA FOR C1_mat!!
# C1_mat = -b0 D^2 + (b1 - h0/w) D - g0 D U + g1 U + (h1/w) I_3!!
# EVERY COLUMN OF C1_mat IS A MULTIPLE OF `alpha` (RANK <= 1)!!
print(f"Done in {time.time()-t0:.2f}s")
