import sympy as sp
import time

t0 = time.time()
w, d0, e0, d1, g2, d2, e2, f1, f2, h1, h2 = sp.symbols(
    'w d0 e0 d1 g2 d2 e2 f1 f2 h1 h2'
)
# Substitute the 2D nullspace of M4 into ALL remaining Case 2A equations (Eq2[2,:], Eq3[1,:], Eq1m4[0,0], Eq2[0,0], Eq3[0,0])!
for s_val in [1, -1]:
    b0 = s_val * e0
    g0 = -s_val * d0
    g1 = (b0*d2 + g0*e2) / w
    b1 = (d2*w - e0*g1) / d0
    if s_val == 1:
        X = d2 * e0*(d0 + 2*w)/(d0*w) - e2 * (d0 + w)/w
        Y = -d2 * (-d0*w + e0**2 + w**2)/(d0*w) + e2 * e0/w
    else:
        X = d2 * e0/w - e2 * (d0 + w)/w
        Y = -d2 * (d0*w + e0**2 + w**2)/(d0*w) + e2 * e0/w
    b2 = d1 + X
    e1 = g2 + Y
    f0, h0 = sp.symbols('f0 h0')
    U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
    D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
    I3 = sp.eye(3)
    Eq2 = (b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + (h1/w)*I3 - (h0/w)*D
    Eq3 = (d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U
    Eq1m4 = -(b2*I3 - b0*U)*D - (g2*I3 - g0*U)*U - (h2/w)*I3 + (h0/w)*U + (d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D
    sol_fh = sp.solve([Eq2[0, 1], Eq3[0, 2]], [h0, f0])
    print(f"\n=== Case 2A s={s_val} after M4 nullspace ===")
    print("  f0 =", sp.factor(sol_fh[f0]))
    print("  h0 =", sp.factor(sol_fh[h0]))
    # Now check Eq2[2,1], Eq2[2,2], Eq3[1,1], Eq3[1,2] — they are LINEAR in (f1, f2, h1, h2)!!
    e221 = sp.simplify(Eq2[2, 1].subs(sol_fh))
    e222 = sp.simplify(Eq2[2, 2].subs(sol_fh))
    e311 = sp.simplify(Eq3[1, 1].subs(sol_fh))
    e312 = sp.simplify(Eq3[1, 2].subs(sol_fh))
    print("  Eq2[2,1] =", sp.factor(e221))
    print("  Eq2[2,2] =", sp.factor(e222))
    print("  Eq3[1,1] =", sp.factor(e311))
    print("  Eq3[1,2] =", sp.factor(e312))
    # Solve (e221, e222, e311, e312) for (f2, h1, f1, h2) — wait: which of f1, f2, h1, h2 appear?!
    vars_app = [v for v in [f1, f2, h1, h2] if any(e.has(v) for e in [e221, e222, e311, e312])]
    print("  vars appearing in Eq2[2,1..2], Eq3[1,1..2]:", vars_app)
    sol_fh2 = sp.solve([e221, e222, e311, e312], vars_app)
    print("  solve for", vars_app, ":", {k: sp.factor(v) for k, v in sol_fh2.items()} if isinstance(sol_fh2, dict) else sol_fh2)
    if isinstance(sol_fh2, dict) and sol_fh2:
        for name, e in [("Eq2[0,0]", Eq2[0, 0]), ("Eq3[0,0]", Eq3[0, 0]), ("Eq1m4[0,0]", Eq1m4[0, 0])]:
            val = sp.factor(sp.simplify(e.subs(sol_fh).subs(sol_fh2)))
            print(f"  {name} = {val}")

print(f"\nDone in {time.time()-t0:.2f}s")
