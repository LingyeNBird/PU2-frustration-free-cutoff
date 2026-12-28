import numpy as np
import sympy as sp
import time

t0 = time.time()

# Quick 10s check of Case 2 (dim W = 3, g_5 = 1, K_3 = H) over F_5 (w=1) and in SymPy!
# Remember in Case 2, we have the 4 exact 3x3 matrix equations (verified in task-522):
#   (1) (gm2 I - gm0 U) Q + (b2 I - b0 U) D + (g2 I - g0 U) U + (h2/w) I - (h0/w) U = gamma * t2^T
#   (2) (gm1 I - gm0 D) Q + (b1 I - b0 D) D + (g1 I - g0 D) U + (h1/w) I - (h0/w) D = alpha * t2^T
#   (3) (a2  I - a0  U) Q + (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = gamma * t1^T
#   (4) (a1  I - a0  D) Q + (d1 I - d0 D) D + (e1 I - e0 D) U + (f1/w) I - (f0/w) D = alpha * t1^T
#
# LOOK AT SUBCASE 2A (alpha = e1, gamma = e2, so a0=a2=gm0=gm1=0, a1=1, gm2=1)!!
#   Eq (2): (b1 I - b0 D) D + (g1 I - g0 D) U + (h1/w) I - (h0/w) D = e1 * t2^T   (rows 0 and 2 are ZERO!!)
#   Eq (3): (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = e2 * t1^T   (rows 0 and 1 are ZERO!!)
#   Eq (1) - Eq (4):
#     -(b2 I - b0 U) D - (g2 I - g0 U) U - (h2/w) I + (h0/w) U + e2 * t2^T
#     = -(d1 I - d0 D) D - (e1 I - e0 D) U - (f1/w) I + (f0/w) D + e1 * t1^T
#     ==> ROW 0 OF THIS DIFFERENCE IS ZERO TOO (gives 3 more equations with ZERO Q, ZERO t1, ZERO t2!!)
#
#   WAIT A SECOND!! ALSO CHECK `M10` AND `M20` IN SUBCASE 2A (`alpha = e1, gamma = e2`)!!
#   Remember:
#     col2(M20) - U col0(M20) = c + (b2 I - b0 U) e1 + (g2 I - g0 U) e2 = t20 * e2  (since gm2=1, gm0=0!)
#     col1(M20) - D col0(M20) =     (b1 I - b0 D) e1 + (g1 I - g0 D) e2 = t20 * e1  (ZERO c!!)
#     col2(M10) - U col0(M10) =     (d2 I - d0 U) e1 + (e2 I - e0 U) e2 = t10 * e2  (ZERO c!!)
#     col1(M10) - D col0(M10) = c + (d1 I - d0 D) e1 + (e1 I - e0 D) e2 = t10 * e1
#   **OH!! MY!! GOD!! STOP EVERYTHING!!**
#   LOOK AT `col1(M20) - D col0(M20) = t20 * e1` AND `col2(M10) - U col0(M10) = t10 * e2`!!
#   AND REMEMBER `U e1 = b / w`, `U e2 = g / w`, `D e1 = d / w`, `D e2 = e / w`!!
#   CHECK WHAT THOSE TWO VECTOR EQUATIONS SAY IN SYMPY RIGHT NOW!!

w = sp.Symbol('w')
b0, b1, b2, g0, g1, g2, h0, h1, h2 = sp.symbols('b0 b1 b2 g0 g1 g2 h0 h1 h2')
d0, d1, d2, e0, e1, e2, f0, f1, f2 = sp.symbols('d0 d1 d2 e0 e1 e2 f0 f1 f2')
U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])

v_20 = sp.simplify((b1 * sp.eye(3) - b0 * D) * sp.Matrix([0, 1, 0]) + (g1 * sp.eye(3) - g0 * D) * sp.Matrix([0, 0, 1]))
v_10 = sp.simplify((d2 * sp.eye(3) - d0 * U) * sp.Matrix([0, 1, 0]) + (e2 * sp.eye(3) - e0 * U) * sp.Matrix([0, 0, 1]))
print("=== SUBCASE 2A (alpha=e1, gamma=e2): M20 col1 (rows 0, 2 MUST BE 0!) ===")
for i in [0, 2]:
    print(f"  row {i}: {sp.factor(v_20[i])}")
print("=== SUBCASE 2A (alpha=e1, gamma=e2): M10 col2 (rows 0, 1 MUST BE 0!) ===")
for i in [0, 1]:
    print(f"  row {i}: {sp.factor(v_10[i])}")

# Also check rows 0, 2 of Eq (2) and rows 0, 1 of Eq (3)!!
Eq2 = (b1*sp.eye(3) - b0*D)*D + (g1*sp.eye(3) - g0*D)*U + (h1/w)*sp.eye(3) - (h0/w)*D
Eq3 = (d2*sp.eye(3) - d0*U)*D + (e2*sp.eye(3) - e0*U)*U + (f2/w)*sp.eye(3) - (f0/w)*U
print("\n=== SUBCASE 2A: Eq2 row 0 (3 eqs) & row 2 (3 eqs) at w=1 ===")
for r in [0, 2]:
    for c in range(3):
        print(f"  Eq2[{r},{c}] = {sp.factor(sp.simplify(Eq2[r, c].subs(w, 1)))}")
print("\n=== SUBCASE 2A: Eq3 row 0 (3 eqs) & row 1 (3 eqs) at w=1 ===")
for r in [0, 1]:
    for c in range(3):
        print(f"  Eq3[{r},{c}] = {sp.factor(sp.simplify(Eq3[r, c].subs(w, 1)))}")

print(f"Done in {time.time()-t0:.2f}s")
