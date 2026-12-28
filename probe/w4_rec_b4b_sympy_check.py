import sympy as sp
import numpy as np
import time

t0 = time.time()

# CHECK 1: Exact dims of Case 1a (beta=0, g2=0, g0=-w)!
# Basis of K (after physical basis change h -> e0, e1 -> e1, w^2 e0 + h0 e2 -> e2):
#Wait: keep original basis first to avoid ANY mistake!
# Original basis:
#   B0 = alpha \otimes e1
#   B1 = e1 \otimes (h0, h1, 0)
#   B2 = (w^2, 0, h0) \otimes (h0, h1, 0)
#   B3 = [[w^2, f0, h0], [0, f1, h1], [0, f2, 0]]
# Test random complex values of (w, h0, h1, a0, a1, a2, f0, f1, f2) (both generic AND a2=0, f2=0)!

def nullspace_c(A, tol=1e-7):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    rk = int(np.sum(s > tol))
    return Vh[rk:].conj()

def chain_dims_c(R_rows, maxL=6, tol=1e-6):
    G = nullspace_c(R_rows, tol)
    dims = [3, len(G)]
    Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L - 1]
        g = len(prev)
        if g == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=complex)
            dims.append(0)
            continue
        prev_r = prev.reshape(g, 3**(L - 2), 3)
        eqs = []
        for r_vec in R_rows:
            r_mat = r_vec.reshape(3, 3)
            M = np.einsum('isa,ab->sib', prev_r, r_mat)
            eqs.append(M.reshape(3**(L - 2), g * 3))
        E = np.vstack(eqs)
        ns = nullspace_c(E, tol)
        if len(ns) == 0:
            Gs[L] = np.zeros((0, 3**L), dtype=complex)
            dims.append(0)
        else:
            ns_r = ns.reshape(len(ns), g, 3)
            new_G = np.einsum('nib,ij->njb', ns_r, prev)
            Q, _ = np.linalg.qr(new_G.reshape(len(ns), 3**L).T)
            Gs[L] = Q.T
            dims.append(len(ns))
    return dims, Gs

def periodic_dim_c(R_rows, G_L, L, tol=1e-6):
    if len(G_L) == 0: return 0
    g = len(G_L)
    Gr = G_L.reshape(g, 3, 3**(L - 2), 3)
    eqs = []
    for r_vec in R_rows:
        r_mat = r_vec.reshape(3, 3)
        M = np.einsum('nbma,ab->mn', Gr, r_mat)
        eqs.append(M)
    E = np.vstack(eqs)
    return len(nullspace_c(E, tol))

rng = np.random.default_rng(1)
print("=== CHECK 1: Case 1a K = span{alpha x e1, e1 x h, (w^2,0,h0) x h, M33} ===")
for name, a2_zero in [("generic a2!=0", False), ("a2=0, f2=0", True)]:
    seen = {}
    for _ in range(30):
        w = np.exp(2j * np.pi * rng.integers(0, 5) / 5)
        h0 = rng.standard_normal() + 1j * rng.standard_normal()
        h1 = rng.standard_normal() + 1j * rng.standard_normal()
        a0 = rng.standard_normal() + 1j * rng.standard_normal()
        a1 = rng.standard_normal() + 1j * rng.standard_normal()
        a2 = 0.0 if a2_zero else (rng.standard_normal() + 1j * rng.standard_normal())
        f0 = rng.standard_normal() + 1j * rng.standard_normal()
        f1 = rng.standard_normal() + 1j * rng.standard_normal()
        f2 = 0.0 if a2_zero else (rng.standard_normal() + 1j * rng.standard_normal())
        B0 = np.array([[0, a0, 0], [0, a1, 0], [0, a2, 0]], dtype=complex)
        B1 = np.array([[0, 0, 0], [h0, h1, 0], [0, 0, 0]], dtype=complex)
        B2 = np.array([[w**2*h0, w**2*h1, 0], [0, 0, 0], [h0**2, h0*h1, 0]], dtype=complex)
        B3 = np.array([[w**2, f0, h0], [0, f1, h1], [0, f2, 0]], dtype=complex)
        K = np.vstack([B0.ravel(), B1.ravel(), B2.ravel(), B3.ravel()])
        R = nullspace_c(K)
        dims, Gs = chain_dims_c(R, maxL=6)
        p5 = periodic_dim_c(R, Gs[5], 5)
        key = (tuple(dims), p5)
        seen[key] = seen.get(key, 0) + 1
    print(f"  {name}: {seen}")

# CHECK 2: WAIT A SECOND!! CHECK WHETHER ANY (4, 4, 3, 2, 0) EXISTS AT ALL BY INSPECTING
# THE EXACT RANK-1 / PERIODIC STRUCTURE OF K IN CASE 1b (beta != 0) IN SYMPY!
# Remember in Case 1b: M_{3,0} = alpha \otimes e1, M_{2,0} = alpha \otimes beta!
# Let's print the exact M_{2, j} col 2 equations in SymPy for beta != 0 (beta0 != 0 vs beta0 = 0)!
print("\n=== CHECK 2: Case 1b (dim W=2, beta != 0) ===")
w = sp.Symbol('w')
a0, a1, a2 = sp.symbols('a0 a1 a2')
b0, b1, b2 = sp.symbols('b0 b1 b2')
d0, d1, d2 = sp.symbols('d0 d1 d2')
e0, e1, e2 = sp.symbols('e0 e1 e2')
f0, f1, f2 = sp.symbols('f0 f1 f2')
g0, g1, g2 = sp.symbols('g0 g1 g2')
h0, h1, h2 = sp.symbols('h0 h1 h2')
c0, c1, c2 = sp.symbols('c0 c1 c2')

R = [
    sp.Matrix([[c0, 0, 0, 0], [a0, d0, e0, f0], [0, b0, g0, h0], [0, 0, 0, w]]),
    sp.Matrix([[c1, 0, 0, 0], [a1, d1, e1, f1], [0, b1, g1, h1], [0, 1, 0, 0]]),
    sp.Matrix([[c2, 0, 0, 0], [a2, d2, e2, f2], [0, b2, g2, h2], [0, 0, 1, 0]]),
]
# Wait: M_{2, 0}, M_{2, 1}, M_{2, 2}, M_{2, 3} DO NOT DEPEND ON ROW 0 OF R_a AT ALL (because col 0 of R_a has row 2, 3 = 0, and row 2 of R_b has col 0 = 0)!!
# **OMG!! STOP EVERYTHING!! READ THAT COMMENT AGAIN!!**
# Because row_2(R_b) = (0, b_b, g_b, h_b) has ENTRY 0 EQUAL TO ZERO,
# (R_b * R_a)[2, j] NEVER TOUCHES ROW 0 OF R_a!!
# It ONLY involves the 3x3 bottom-right block of R_a!!
def M2j(j):
    return sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[2, j]))

M30 = sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[3, 0]))
M31 = sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[3, 1]))
M32 = sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[3, 2]))
M33 = sp.Matrix(3, 3, lambda a, b: sp.expand((R[b] * R[a])[3, 3]))

# Test subcase beta0 = 0 (so b2 = 0 too! Only b1 != 0!):
print("Subcase beta0 = 0, beta2 = 0 (so M_{2,0} = b1 * alpha x e1):")
sub_b = {b0: 0, b2: 0}
for j in [1, 2, 3]:
    X = M2j(j).subs(sub_b)
    c33 = X[0, 0] / w**2
    c31 = X[1, 0] / w
    c32 = X[2, 0] / w
    rem = sp.simplify(X - c33 * M33.subs(sub_b) - c31 * M31.subs(sub_b) - c32 * M32.subs(sub_b))
    print(f"  M2{j} col2 (MUST BE 0): {[sp.factor(rem[a, 2]) for a in range(3)]}")

print(f"\nDone in {time.time()-t0:.2f}s")
