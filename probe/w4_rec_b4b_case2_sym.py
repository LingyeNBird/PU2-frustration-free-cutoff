import sympy as sp
import numpy as np
import time

t0 = time.time()

# PART 1: Analyze Case 2A (alpha = e1, gamma = e2) algebraically!
# In Case 2A, M30 = E11 + E22 (a = (0,1,0), gm = (0,0,1))!
# Recall the 4 equations from w4_rec_b4b_case1c_and_2.py:
#   (1) Q + (b2 I - b0 U) D + (g2 I - g0 U) U + (h2/w) I - (h0/w) U = e2 * t2^T
#   (2) (b1 I - b0 D) D + (g1 I - g0 D) U + (h1/w) I - (h0/w) D = e1 * t2^T
#   (3) (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U = e2 * t1^T
#   (4) Q + (d1 I - d0 D) D + (e1 I - e0 D) U + (f1/w) I - (f0/w) D = e1 * t1^T
# WAIT A SECOND!!
# LOOK AT ROW 0 OF (2) AND ROW 0 OF (3)!!
#   Row 0 of (2) = 0!!
#   Row 2 of (2) = 0!!
#   Row 0 of (3) = 0!!
#   Row 1 of (3) = 0!!
#   AND Row 0 of (1) - (4) = 0!!
# EVEN BETTER: Look at `M20` and `M10` (the j = 0 equations from lines 94-97 of case1c_and_2.py)!
#   col2(M20) - U col0(M20) = (gm2 I - gm0 U) c + (b2 I - b0 U) e1 + (g2 I - g0 U) e2 = t20 * e2
#     => c + b2 e1 - b0 U e1 + g2 e2 - g0 U e2 = t20 * e2!
#   col1(M20) - D col0(M20) = (b1 I - b0 D) e1 + (g1 I - g0 D) e2 = t20 * e1!
#   col2(M10) - U col0(M10) = (d2 I - d0 U) e1 + (e2 I - e0 U) e2 = t10 * e2!
#   col1(M10) - D col0(M10) = c + (d1 I - d0 D) e1 + (e1 I - e0 D) e2 = t10 * e1!
#
# STOP EVERYTHING!! LOOK AT THOSE 4 VECTOR EQUATIONS FOR `j = 0`:
#   Eq2_0:  b1 e1 - b0 (col1 D) + g1 e2 - g0 (col2 D) = t20 e1
#           Row 0: -b0 (d0/w) - g0 (e0/w) = 0  =>  b0 d0 + g0 e0 = 0!!
#           Row 2: -b0 (d2/w) + g1 - g0 (e2/w) = 0  =>  g1 w = b0 d2 + g0 e2!!
#   Eq3_0:  d2 e1 - d0 (col1 U) + e2 e2 - e0 (col2 U) = t10 e2
#           Row 0: -d0 (b0/w) - e0 (g0/w) = 0  (same: b0 d0 + g0 e0 = 0!)
#           Row 1: d2 - d0 (b1/w) - e0 (g1/w) = 0  =>  d2 w = d0 b1 + e0 g1!!
#   NOW LOOK AT ROW 0 OF `Eq2` (the 3x3 matrix equation!) AND ROW 0 OF `Eq3`!
#   Let's expand ALL of them in SymPy with w = 1 (without loss of generality: rescale D, U, Q by w,
#   Wait: w != 0, replace (f, d, e, h, b, g) by (w^2 f, w d, w e, w^2 h, w b, w g) — WAIT DOES w SCALE OUT?!
#   Check! Replace R_0 -> w R_0? No, row_3(R_0) = (0,0,0,w), row_3(R_1) = (0,1,0,0), row_3(R_2) = (0,0,1,0).
#   Wait: rescale b_0 -> w^{-1} b_0! Doesn't change row_3(R_0) diagonal entry w.
#   Instead keep w symbolic!

w = sp.Symbol('w')
b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = sp.symbols(
    'b0 b1 b2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2'
)
U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
I3 = sp.eye(3)
Eq2 = sp.expand((b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + (h1/w)*I3 - (h0/w)*D)
Eq3 = sp.expand((d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U)
Eq1m4 = sp.expand(-(b2*I3 - b0*U)*D - (g2*I3 - g0*U)*U - (h2/w)*I3 + (h0/w)*U
                  + (d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D)

# Look at the 2x2 block M = [[d0, e0], [b0, g0]]!
# Remember from M20/M10: b0*d0 + e0*g0 = 0!
# What is det(R_0) in Case 2A?
# R_0 = [[c0, p0, q0, r0], [0, d0, e0, f0], [0, b0, g0, h0], [0, 0, 0, w]]!!
# WHOA!! STOP EVERYTHING!! LOOK AT COL 0 OF R_0 IN CASE 2A!!
# In Case 2A: a0 = 0, gm0 = 0!!
# SO COL 0 OF R_0 IS (c0, 0, 0, 0)^T!!
# AND ROW 3 OF R_0 IS (0, 0, 0, w)!!
# THEREFORE R_0 IS BLOCK UPPER/LOWER TRIANGULAR WITH DIAGONAL BLOCKS:
#   [c0],  [[d0, e0], [b0, g0]],  [w]!!
# SO det(R_0) = w * c0 * (d0 * g0 - e0 * b0)!!
# THEREFORE IN CASE 2A, SINCE det(R_0) != 0:
#   1) c0 != 0!!
#   2) det2 = d0 * g0 - e0 * b0 != 0!!
#   3) b0 * d0 + e0 * g0 = 0!!
# WAIT A SECOND!!
# LOOK AT ROW 0 OF Eq2 AND Eq3 IN CASE 2A!
print("=== Case 2A: Row 0 of Eq2 (cols 1, 2) and Row 0 of Eq3 (cols 1, 2) ===")
for name, M in [("Eq2", Eq2), ("Eq3", Eq3)]:
    for r in range(3):
        if (name == "Eq2" and r == 1) or (name == "Eq3" and r == 2):
            continue
        print(f"  {name}[{r}, 1] = {sp.factor(M[r, 1] * w**2)}")
        print(f"  {name}[{r}, 2] = {sp.factor(M[r, 2] * w**2)}")

# NOW SUBSTITUTE b0*d0 + e0*g0 = 0 AND LOOK AT THE 2x2 LINEAR SYSTEM FOR (f0, h0) OR (b1, d1, e1, g1)!!
# Wait: since det2 = d0*g0 - e0*b0 != 0 and b0*d0 + e0*g0 = 0:
#   Can d0 = 0? If d0 = 0, then e0*g0 = 0; since det2 = -e0*b0 != 0, e0 != 0, b0 != 0, g0 = 0!
#   If d0 != 0: b0 = -e0*g0 / d0, then det2 = d0*g0 + e0^2*g0/d0 = g0*(d0^2 + e0^2)/d0 != 0 => g0 != 0 and d0^2 + e0^2 != 0!
print("\n=== Check subcase d0 != 0 (substitute b0 = -e0*g0/d0, g1 = (b0*d2+g0*e2)/w, d2 = ...) ===")
sub_d0 = {b0: -e0*g0/d0}
# From Eq2[0,1]=0, Eq2[0,2]=0, Eq3[0,1]=0, Eq3[0,2]=0:
e_sys = [sp.simplify(Eq2[0, 1].subs(sub_d0) * w**2 * d0),
         sp.simplify(Eq2[0, 2].subs(sub_d0) * w**2 * d0),
         sp.simplify(Eq3[0, 1].subs(sub_d0) * w**2 * d0),
         sp.simplify(Eq3[0, 2].subs(sub_d0) * w**2 * d0)]
for i, eq in enumerate(e_sys):
    print(f"  sys[{i}] = {sp.factor(eq)}")

# ALSO CHECK: What are the eigenvalues of [[d0, e0], [b0, g0]] + c0 vs the pairing law lam -> w/lam?!
# Wait: we ALSO have c0 from Eq2_0 / Eq3_0 / Eq1_0 / Eq4_0!!
# From M20 col2: c0 + b2*0 - b0*(h0? No! col1(U) = (b0/w, b1/w, b2/w)^T, col2(U) = (g0/w, g1/w, g2/w)^T)
# So row 0 of M20 col2 gives:
#   c0 - b0*(b0/w) - g0*(g0/w) = 0  =>  c0 = (b0^2 + g0^2) / w!!
# AND row 0 of M10 col1 gives:
#   c0 - d0*(d0/w) - e0*(e0/w) = 0  =>  c0 = (d0^2 + e0^2) / w!!
# HOLY COW!! STOP EVERYTHING!!
# READ THOSE TWO EQUATIONS AGAIN!!
#   1) b0*d0 + g0*e0 = 0
#   2) b0^2 + g0^2 = w * c0 = d0^2 + e0^2!!
# THAT MEANS [[d0, e0], [b0, g0]] IS A SCALED COMPLEX ORTHOGONAL MATRIX!!
#   (d0, e0) . (b0, g0) = 0  AND  d0^2 + e0^2 = b0^2 + g0^2 = w * c0 != 0!!
# SO (b0, g0) = ± (-e0, d0)!!
# Wait: if (b0, g0) = +(-e0, d0), then g0 = d0, b0 = -e0!
# If (b0, g0) = -(-e0, d0) = (e0, -d0), then g0 = -d0, b0 = e0!! (EXACTLY what w4_rec_b4b_case2_inspect.py SAW: e0 = b0, d0 = -g0!!)
print("\n=== OH!! VERIFY M20/M10 ROW 0 IDENTITIES IN SYMPY ===")
c0s, c1s, c2s = sp.symbols('c0 c1 c2')
cvec = sp.Matrix([c0s, c1s, c2s])
e1v = sp.Matrix([0, 1, 0])
e2v = sp.Matrix([0, 0, 1])
m20_c2 = sp.simplify(cvec + (b2*I3 - b0*U)*e1v + (g2*I3 - g0*U)*e2v)
m10_c1 = sp.simplify(cvec + (d1*I3 - d0*D)*e1v + (e1*I3 - e0*D)*e2v)
print("  M20 col2 row 0 (=0):", sp.factor(m20_c2[0] * w))
print("  M10 col1 row 0 (=0):", sp.factor(m10_c1[0] * w))

# NOW PLUG b0 = s*e0, g0 = -s*d0 (s in {+1, -1}) INTO Eq2[0,1..2] and Eq3[0,1..2]!!
for s_val in [1, -1]:
    sub_s = {b0: s_val*e0, g0: -s_val*d0}
    print(f"\n=== Case 2A with s = {s_val} (b0 = {s_val}*e0, g0 = {-s_val}*d0) ===")
    # Check eigenvalues of R0!
    # Diagonal blocks of R0: c0 = (d0^2 + e0^2)/w, M = [[d0, e0], [s*e0, -s*d0]], and w!
    # If s = -1: M = [[d0, e0], [-e0, d0]] -> evals d0 ± i e0, prod = d0^2 + e0^2 = w * c0!
    # If s = +1: M = [[d0, e0], [e0, -d0]] -> trace 0, det = -(d0^2 + e0^2) = -w*c0 -> evals ± sqrt(w*c0)!
    # REMEMBER THE EIGENVALUE PAIRING LAW: {c0, lam1, lam2, w} MUST BE CLOSED UNDER lam -> w / lam!
    # Since w -> w/w = 1, ONE OF {c0, lam1, lam2} MUST EQUAL 1!!
    for name, M in [("Eq2", Eq2), ("Eq3", Eq3)]:
        for col in [0, 1, 2]:
            val = sp.factor(sp.simplify(M[0, col].subs(sub_s) * w**3))
            print(f"  {name}[0, {col}] = {val}")

print(f"\nDone in {time.time()-t0:.2f}s")
