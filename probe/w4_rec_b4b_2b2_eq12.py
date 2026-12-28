import sympy as sp
import time

t0 = time.time()
# Quick test on Case 2B2 main branch: plug into Eq2[0, :] (3 equations) and see if they factor!
w, d0, d1, d2, e0, e1, e2, f2, b0, g0, h0 = sp.symbols('w d0 d1 d2 e0 e1 e2 f2 b0 g0 h0')
# Fix w = 1 first for speed to see structure!
wv = sp.Integer(1)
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
# Look at Eq2[0, 1], Eq2[0, 2], Eq2[1, 1], Eq2[1, 2] — check how linear they are in (b0, g0, h0, f2)!
for r in [0, 1]:
    for c in [1, 2]:
        e = sp.together(Eq2[r, c])
        num, den = sp.fraction(e)
        fac = sp.factor(num)
        print(f"Eq2[{r},{c}] num deg={sp.Poly(num, b0, g0, h0, f2, d2, e2).total_degree()}, len={len(str(fac))}, factors={str(fac)[:220]}")
print(f"Done in {time.time()-t0:.2f}s")
