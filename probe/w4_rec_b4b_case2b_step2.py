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

print("=== 2B1 (e0 != 0): v^T = (0, b2*d0, d2*w - b1*d0) times Eq3 ===")
sub_2b1 = {h1: (d2*w**2 - b1*d0*w)/e0, h2: -b2*d0*w/e0}
Eq3 = sp.simplify(((d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U).subs(sub_2b1))
for j in range(3):
    expr = sp.factor(sp.simplify(b2*d0 * Eq3[1, j] + (d2*w - b1*d0) * Eq3[2, j]))
    print(f"  v^T Eq3[{j}] = {expr}")

print("\n=== 2B2 (e0 != 0, factor != 0): plug (h1, b1, g1) back into Eq4[0,:] ===")
sub_2b2 = {
    f0: (e1*w**2 - d0*e0*w)/e0,
    f1: -d0*e1*w/e0,
    g1: -d0*e1/e0,
    b1: (-d0*d1*e0 + d0*e0*w - d0*e1*w + d1*e0*w)/e0**2,
    h1: (d0**2*e0*e1*w - e1**2*w**3)/e0**3,
}
Eq4 = sp.simplify(((d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D).subs(sub_2b2))
for j in range(3):
    print(f"  Eq4[0, {j}] = {sp.factor(Eq4[0, j])}")
    print(f"  Eq4[1, {j}] = {sp.factor(Eq4[1, j])}")

print(f"\nDone in {time.time()-t0:.2f}s")
