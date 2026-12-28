import sympy as sp
import time

t0 = time.time()
# Inspect Case 2B2 (alpha = e2, gamma = e0) and Case 2B1 (alpha = e1, gamma = e0) symbolically!
w = sp.Symbol('w')
b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = sp.symbols(
    'b0 b1 b2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2'
)
c0, c1, c2 = sp.symbols('c0 c1 c2')
U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
I3 = sp.eye(3)

print("=== CASE 2B2 (alpha=e2, gamma=e0): look at Eq4 rows 0, 1 and m10_c1 rows 0, 1 ===")
# m10_c1 = [e1*w^2 - d0*e0*w - e0*f0, -d0*e1*w - e0*f1, ...] = [0, 0, t10]
# Subcase e0 = 0: then e1 = 0! Look at Eq4 when e0 = e1 = 0!
Eq4 = (d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D
print("  2B2 with e0=0, e1=0:")
Eq4_e0 = sp.simplify(Eq4.subs({e0: 0, e1: 0}))
for r in [0, 1]:
    print(f"    Eq4[{r}, :] =", [sp.factor(Eq4_e0[r, j]) for j in range(3)])
# Subcase e0 != 0: f0 = (e1*w^2 - d0*e0*w)/e0, f1 = -d0*e1*w/e0!
sub_2b2 = {f0: (e1*w**2 - d0*e0*w)/e0, f1: -d0*e1*w/e0}
print("  2B2 with e0 != 0 (f0, f1 eliminated from m10_c1):")
Eq4_nz = sp.simplify(Eq4.subs(sub_2b2))
for r in [0, 1]:
    print(f"    Eq4[{r}, :] =", [sp.factor(Eq4_nz[r, j]) for j in range(3)])

print("\n=== CASE 2B1 (alpha=e1, gamma=e0): look at Eq3 rows 1, 2 and m10_c2 rows 1, 2 ===")
# m10_c2 = [..., d2*w^2 - b1*d0*w - e0*h1, -b2*d0*w - e0*h2] = [t10, 0, 0]
Eq3 = (d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U
print("  2B1 with e0=0:")
# If e0=0, then d2*w = b1*d0 and b2*d0 = 0!
for name_s, sub_s in [("e0=0, d0=0, d2=0", {e0: 0, d0: 0, d2: 0}),
                      ("e0=0, b2=0, d2=b1*d0/w", {e0: 0, b2: 0, d2: b1*d0/w})]:
    Eq3_s = sp.simplify(Eq3.subs(sub_s))
    print(f"    {name_s}:")
    for r in [1, 2]:
        print(f"      Eq3[{r}, :] =", [sp.factor(Eq3_s[r, j]) for j in range(3)])

sub_2b1 = {h1: (d2*w**2 - b1*d0*w)/e0, h2: -b2*d0*w/e0}
print("  2B1 with e0 != 0 (h1, h2 eliminated from m10_c2):")
Eq3_nz = sp.simplify(Eq3.subs(sub_2b1))
for r in [1, 2]:
    print(f"    Eq3[{r}, :] =", [sp.factor(Eq3_nz[r, j]) for j in range(3)])

print(f"\nDone in {time.time()-t0:.2f}s")
