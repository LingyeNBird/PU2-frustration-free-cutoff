import sympy as sp
import time

t0 = time.time()
w, d0, e0, X, Y, d2, e2 = sp.symbols('w d0 e0 X Y d2 e2')
# X = b2 - d1, Y = e1 - g2 (set d1 = 0, g2 = 0, b2 = X, e1 = Y — check if d1, g2 really drop out!)
d1, g2, f0, h0, f1, f2, h1, h2 = sp.symbols('d1 g2 f0 h0 f1 f2 h1 h2')
for s_val in [1, -1]:
    b0 = s_val * e0
    g0 = -s_val * d0
    g1 = (b0*d2 + g0*e2) / w
    b1 = (d2*w - e0*g1) / d0
    b2 = d1 + X
    e1 = g2 + Y
    U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
    D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
    I3 = sp.eye(3)
    Eq2 = (b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + (h1/w)*I3 - (h0/w)*D
    Eq3 = (d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U
    Eq1m4 = -(b2*I3 - b0*U)*D - (g2*I3 - g0*U)*U - (h2/w)*I3 + (h0/w)*U + (d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D
    sol_fh = sp.solve([Eq2[0, 1], Eq3[0, 2]], [h0, f0])
    eqs = [sp.simplify(e.subs(sol_fh)) for e in [Eq2[0, 2], Eq3[0, 1], Eq1m4[0, 1], Eq1m4[0, 2]]]
    # Check independence from d1, g2!
    has_dg = any(e.has(d1) or e.has(g2) for e in eqs)
    M4 = sp.Matrix([[sp.simplify(sp.diff(e, v)) for v in [X, Y, d2, e2]] for e in eqs])
    # Check rank / det of M4!
    det4 = sp.factor(M4.det())
    print(f"=== s={s_val}: depends on d1,g2? {has_dg} ===")
    print(f"  det(M4) = {det4}")
    if det4 == 0:
        ns = M4.nullspace()
        print(f"  nullspace dim = {len(ns)}")
        for v in ns:
            print("   ", [sp.factor(x) for x in v])
print(f"Done in {time.time()-t0:.2f}s")
