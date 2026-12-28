import sympy as sp
import time

t0 = time.time()
w = sp.Symbol('w')
b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = sp.symbols(
    'b0 b1 b2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2'
)
U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
I3 = sp.eye(3)

print("=== 2B2 (e0 != 0): v^T = (e1, -e0, 0) times Eq4 ===")
sub_2b2 = {f0: (e1*w**2 - d0*e0*w)/e0, f1: -d0*e1*w/e0}
Eq4 = sp.simplify(((d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D).subs(sub_2b2))
comb_2b2 = [sp.factor(sp.simplify(e1 * Eq4[0, j] - e0 * Eq4[1, j])) for j in range(3)]
for j in range(3):
    print(f"  (e1*Eq4[0] - e0*Eq4[1])[{j}] = {comb_2b2[j]}")

print("\n=== 2B1 (e0 != 0): check linear combination of Eq3[1,:] and Eq3[2,:] ===")
# In 2B1: m10_c2 eliminated h1, h2! Look at Eq3 = (d2 I - d0 U) D + (e2 I - e0 U) U + (f2/w) I - (f0/w) U!
# Row 1 of U is (h1/w^2, b1/w, g1/w), Row 2 of U is (h2/w^2, b2/w, g2/w).
# Check b2 * Eq3[1, j] + b1 * Eq3[2, j] or (d2*w - b1*d0) ... wait: h1 = (d2*w^2 - b1*d0*w)/e0, h2 = -b2*d0*w/e0!
# Try b2 * row1(U) + (d2*w/d0 - b1) * row2(U) -> col 0 is 0! Wait: just try b2 * Eq3[1] + (-b1 + d2*w/d0?):
# Actually check b2 * Eq3[1] + b1 * Eq3[2] vs what kills row_0(D), row_0(U)!
sub_2b1 = {h1: (d2*w**2 - b1*d0*w)/e0, h2: -b2*d0*w/e0}
Eq3 = sp.simplify(((d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U).subs(sub_2b1))
# Coefficient of f0 in Eq3[1, 1] is b1, in Eq3[2, 1] is b2! So b2*Eq3[1] - b1*Eq3[2] cancels f0, b0, d1, h0!
comb_2b1 = [sp.factor(sp.simplify(b2 * Eq3[1, j] + b1 * Eq3[2, j])) for j in range(3)]
for j in range(3):
    print(f"  (b2*Eq3[1] + b1*Eq3[2])[{j}] = {comb_2b1[j]}")
# Also try b2*Eq3[1] - b1*Eq3[2] just in case!
comb_2b1m = [sp.factor(sp.simplify(b2 * Eq3[1, j] - b1 * Eq3[2, j])) for j in range(3)]
for j in range(3):
    print(f"  (b2*Eq3[1] - b1*Eq3[2])[{j}] = {comb_2b1m[j]}")

print(f"\nDone in {time.time()-t0:.2f}s")
