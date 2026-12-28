import sympy as sp
import numpy as np
import time

t0 = time.time()

# EXACT SYMPY CHECK OF CANONICAL BRANCH 4B PERIODIC-5:
# Basis order: 0 = b_3 (K2), 1 = b_1, 2 = b_2, 3 = b_0 (outside H)
# row_3(R0) = (0, 0, 0, w)
# row_3(R1) = (0, 1, 0, 0)
# row_3(R2) = (0, 0, 1, 0)
# col_0(Ra) = (c_a, alpha_a, gamma_a, 0)^T
# M_{3,0}, M_{3,1}, M_{3,2}, M_{3,3} is a BASIS of K (dim 4).
# EVERY M_{i, j}(a, b) = (R_b @ R_a)[i, j] for i in {1, 2}, j in {0, 1, 2, 3} MUST lie in K!

# ==========================================================
# PART 1: CASE 1a (dim W = 2 => gamma = 0, AND beta = 0, g_2 = 0, g_0 = -w)!
# ==========================================================
w, h0, h1 = sp.symbols('w h0 h1')
a0, a1, a2 = sp.symbols('a0 a1 a2')
d0, d1, d2 = sp.symbols('d0 d1 d2')
e0, e1, e2 = sp.symbols('e0 e1 e2')
f0, f1, f2 = sp.symbols('f0 f1 f2')
c0, c1, c2 = sp.symbols('c0 c1 c2')
p0, p1, p2, q0, q1, q2, r0, r1, r2 = sp.symbols('p0 p1 p2 q0 q1 q2 r0 r1 r2')

g0 = -w
g1 = -w * h1 / h0
g2 = sp.Integer(0)

R = [
    sp.Matrix([[c0, p0, q0, r0], [a0, d0, e0, f0], [0, 0, g0, h0], [0, 0, 0, w]]),
    sp.Matrix([[c1, p1, q1, r1], [a1, d1, e1, f1], [0, 0, g1, h1], [0, 1, 0, 0]]),
    sp.Matrix([[c2, p2, q2, r2], [a2, d2, e2, f2], [0, 0, g2, 0],  [0, 0, 1, 0]]),
]

def M_ij(i, j):
    return sp.Matrix(3, 3, lambda a, b: sp.simplify((R[b] * R[a])[i, j]))

M30, M31, M32, M33 = M_ij(3, 0), M_ij(3, 1), M_ij(3, 2), M_ij(3, 3)

# Express ANY X in K: match col 0 (which uniquely determines coeffs of M33, M31, M32),
# then remainder X_rem has col 0 = 0, col 2 MUST be 0, and col 1 MUST be parallel to alpha!
def residual_in_K(X):
    c33 = X[0, 0] / w**2
    c31 = X[1, 0] / w
    c32 = X[2, 0] / w
    rem = sp.simplify(X - c33 * M33 - c31 * M31 - c32 * M32)
    # rem[:, 2] must be 0, and det([[rem[a,1], alpha[a]], [rem[b,1], alpha[b]]]) = 0!
    eqs_col2 = [sp.simplify(rem[a, 2]) for a in range(3)]
    col1 = [sp.simplify(rem[a, 1]) for a in range(3)]
    return eqs_col2, col1

print("=== CASE 1a (beta=0, g2=0, g0=-w): Check M_{2, j} and M_{1, j} in K ===")
for name, X in [("M21", M_ij(2, 1)), ("M22", M_ij(2, 2)), ("M23", M_ij(2, 3))]:
    c2, c1_v = residual_in_K(X)
    print(f"  {name}: col2={c2}")
    print(f"       col1={c1_v}")

# WHOA! Check M22 col1!!
# Substitute d from M21 col1 (since M21 col1 = [(0 - h0/w d0), (h1 - h0/w d1), (0 - h0/w d2)] is parallel to alpha!):
# i.e. d0 = k1*a0, d1 = w*h1/h0 + k1*a1, d2 = k1*a2!
k1, k2, k3 = sp.symbols('k1 k2 k3')
subs_d = {d0: k1*a0, d1: w*h1/h0 + k1*a1, d2: k1*a2}
_, m22_c1 = residual_in_K(M_ij(2, 2))
print("\n  M22 col1 after substituting d from M21:")
for a in range(3):
    print(f"    a={a}: {sp.factor(sp.simplify(m22_c1[a].subs(subs_d)))}")

_, m23_c1 = residual_in_K(M_ij(2, 3))
print("\n  M23 col1 after substituting d from M21:")
for a in range(3):
    print(f"    a={a}: {sp.factor(sp.simplify(m23_c1[a].subs(subs_d)))}")

# ALSO CHECK M10, M11, M12, M13 col2!!
print("\n  M_{1, j} col2 equations (MUST ALL BE ZERO!!):")
for j in range(4):
    c2, _ = residual_in_K(M_ij(1, j))
    print(f"    M1{j} col2:")
    for a in range(3):
        val = sp.factor(sp.simplify(c2[a].subs(subs_d)))
        if val != 0:
            print(f"      a={a}: {val}")

print(f"\nSymPy Case 1a done in {time.time()-t0:.2f}s")
