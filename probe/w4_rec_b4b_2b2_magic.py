import sympy as sp
import time

t0 = time.time()
# Check if Eq2[0,2], Eq2[1,2], Eq1[1,2], Eq1[2,2] in Case 2B2 solve (b0, g0, h0, f2) LINEARLY!
d0, d1, d2, e0, e1, e2, f2, b0, g0, h0 = sp.symbols('d0 d1 d2 e0 e1 e2 f2 b0 g0 h0')
f0 = (e1 - d0*e0)/e0
f1 = -d0*e1/e0
g1 = -d0*e1/e0
b1 = (-d0*d1*e0 + d0*e0 - d0*e1 + d1*e0)/e0**2
h1 = (d0**2*e0*e1 - e1**2)/e0**3
b2 = (b0*d0*e0**2 + d0**3*e0 - d0*d2*e0**2 - d0*e1)/e0**3
g2 = (d0**2*e0 - d0*e0*e2 + d0*e0*g0 + d0*e0 - d0*e1 + d1*e0 - e1)/e0**2
h2 = (-d0**3*e0**2 - d0**2*e0**2 + 2*d0**2*e0*e1 - d0*d1*e0**2 - d0*e0**3*f2 + d0*e0**3*h0 + d0*e0*e1 + d1*e0*e1 - e1**2)/e0**4

U = sp.Matrix([[h0, b0, g0], [h1, b1, g1], [h2, b2, g2]])
D = sp.Matrix([[f0, d0, e0], [f1, d1, e1], [f2, d2, e2]])
I3 = sp.eye(3)
Eq4 = (d1*I3 - d0*D)*D + (e1*I3 - e0*D)*U + f1*I3 - f0*D
t1 = Eq4[2, :]
Q = -(d2*I3 - d0*U)*D - (e2*I3 - e0*U)*U - f2*I3 + f0*U + sp.Matrix([1,0,0])*t1
Eq2 = -D*Q + (b1*I3 - b0*D)*D + (g1*I3 - g0*D)*U + h1*I3 - h0*D
Eq1 = -U*Q + (b2*I3 - b0*U)*D + (g2*I3 - g0*U)*U + h2*I3 - h0*U

# Look at Eq2[0, 2] and Eq2[1, 2]! Notice they ONLY depend on (b0, g0) — NOT h0 or f2!!
print("Does Eq2[0,2] have h0, f2, d2?", Eq2[0,2].has(h0), Eq2[0,2].has(f2), Eq2[0,2].has(d2))
print("Does Eq2[1,2] have h0, f2, d2?", Eq2[1,2].has(h0), Eq2[1,2].has(f2), Eq2[1,2].has(d2))
# Solve Eq2[0,2] = 0, Eq2[1,2] = 0 LINEARLY for (b0, g0)!!
sol_bg = sp.solve([Eq2[0, 2], Eq2[1, 2]], [b0, g0])
print("Solve (Eq2[0,2], Eq2[1,2]) for (b0, g0):")
for k, v in sol_bg.items():
    print(f"  {k} = {sp.factor(v)}")

if sol_bg:
    # Now substitute (b0, g0) into Eq2[0,1], Eq2[1,1], Eq2[0,0], Eq2[1,0]!
    for r in [0, 1]:
        for c in [0, 1]:
            e = sp.factor(sp.simplify(Eq2[r, c].subs(sol_bg)))
            print(f"  Eq2[{r},{c}] after (b0,g0) = {str(e)[:260]}")
    # Solve Eq2[0,1], Eq2[1,1] for (f2, h0) or check!
    e01 = sp.simplify(Eq2[0, 1].subs(sol_bg))
    e11 = sp.simplify(Eq2[1, 1].subs(sol_bg))
    print("  e11 depends on f2, h0?", e11.has(f2), e11.has(h0))
    print("  e01 depends on f2, h0?", e01.has(f2), e01.has(h0))

print(f"Done in {time.time()-t0:.2f}s")
