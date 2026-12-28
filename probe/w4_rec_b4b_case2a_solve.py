import sympy as sp
import time

t0 = time.time()
# Check Case 2A (s = +1 and s = -1) with the M20/M10 substitutions!
w = sp.Symbol('w')
b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g1, g2, h0, h1, h2 = sp.symbols(
    'b1 b2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g1 g2 h0 h1 h2'
)
for s_val in [1, -1]:
    b0 = s_val * e0
    g0 = -s_val * d0
    U = sp.Matrix([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]])
    D = sp.Matrix([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]])
    I3 = sp.eye(3)
    Eq2 = (b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + (h1/w)*I3 - (h0/w)*D
    Eq3 = (d2*I3 - d0*U)*D + (e2*I3 - e0*U)*U + (f2/w)*I3 - (f0/w)*U
    # Also from M20/M10:
    #   g1*w = b0*d2 + g0*e2  => g1 = (s*e0*d2 - s*d0*e2)/w
    #   d2*w = d0*b1 + e0*g1  => d2*w = d0*b1 + e0*(s*e0*d2 - s*d0*e2)/w
    #      => d2*(w^2 - s*e0^2) = d0*(b1*w - s*e0*e2)
    # Substitute g1 = (b0*d2 + g0*e2)/w and b1 = (d2*w - e0*g1)/d0 (assuming d0 != 0)!
    g1_e = (b0*d2 + g0*e2) / w
    b1_e = (d2*w - e0*g1_e) / d0
    sub = {g1: g1_e, b1: b1_e}
    print(f"=== Case 2A s={s_val} (d0 != 0) ===")
    for name, M in [("Eq2", Eq2), ("Eq3", Eq3)]:
        for col in [1, 2]:
            val = sp.factor(sp.simplify(M[0, col].subs(sub)))
            print(f"  {name}[0, {col}] = {val}")
    # Solve Eq2[0,1]=0, Eq3[0,2]=0, Eq2[0,2]=0, Eq3[0,1]=0 for h0, f0!
    e21 = sp.simplify(Eq2[0, 1].subs(sub))
    e32 = sp.simplify(Eq3[0, 2].subs(sub))
    e22 = sp.simplify(Eq2[0, 2].subs(sub))
    e31 = sp.simplify(Eq3[0, 1].subs(sub))
    sol_fh = sp.solve([e21, e32], [h0, f0])
    print("  Solve (Eq2[0,1], Eq3[0,2]) for (h0, f0):", sol_fh)
    if sol_fh:
        r22 = sp.factor(sp.simplify(e22.subs(sol_fh)))
        r31 = sp.factor(sp.simplify(e31.subs(sol_fh)))
        print("  Remaining Eq2[0,2] =", r22)
        print("  Remaining Eq3[0,1] =", r31)
        # Also check row 0 of Eq1 - Eq4!!
        Eq1m4 = -(b2*I3 - b0*U)*D - (g2*I3 - g0*U)*U - (h2/w)*I3 + (h0/w)*U + (d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + (f1/w)*I3 - (f0/w)*D
        for col in [1, 2]:
            r14 = sp.factor(sp.simplify(Eq1m4[0, col].subs(sub).subs(sol_fh)))
            print(f"  Remaining Eq1m4[0, {col}] = {r14}")

print(f"\nDone in {time.time()-t0:.2f}s")
