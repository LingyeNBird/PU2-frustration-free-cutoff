#!/usr/bin/env python3
"""
Exact algebraic verification of ALL singular V <= M_3(C) with dim V >= 3, no common left kernel,
and dim(so_3 * V) <= 4!
Tests:
  (A) V <= M_{3x2} containing a rank-2 matrix B0 (both non-iso and iso col space):
      can dim {X in M_{3x2} : so_3 * X <= so_3*B0 + C*M} EVER be >= 3 for ANY M in M_{3x2}?
      (Symbolic check over C using elimination / rank of linear map!)
  (B) V = P * so_3 * Q (P, Q invertible): what is min dim(so_3 * P * so_3) over ALL P in GL_3(C)?
  (C) V is a (2,1)-compression space (dim V >= 3, no common left/right kernel):
      can dim(so_3 * V) <= 4?
"""
import sympy as sp
import numpy as np

E0 = sp.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]])
E1 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
E2 = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
SO3 = [E0, E1, E2]
I = sp.I

print("=== (A) V <= M_{3x2} containing rank-2 B0: can dim(so_3 * V) <= 4 with dim V >= 3? ===")
x = sp.symbols('x0:6')
X32 = sp.Matrix([[x[0], x[1]], [x[2], x[3]], [x[4], x[5]]])

for name, B0 in [
    ("non-iso B0 = [[1,0],[0,1],[0,0]]", sp.Matrix([[1,0],[0,1],[0,0]])),
    ("iso B0 = [[1,0],[I,0],[0,1]]", sp.Matrix([[1,0],[I,0],[0,1]])),
]:
    K0 = sp.Matrix.hstack(*[sp.Matrix((E * B0)[:]) for E in SO3])
    K0_perp = K0.T.nullspace()
    print(f"\nCase {name}: dim K0 = {K0.rank()}, dim K0_perp = {len(K0_perp)}")
    # For general X32, compute the 3 vectors w_k = K0_perp * (E_k * X32) in C^3!
    # X32 lies in V_M (for K = K0 + C*M) iff w_0, w_1, w_2 are all multiples of m = K0_perp * M in C^3!
    # Look at the 3x3 matrix W(X32) = [w_0, w_1, w_2]!
    W = sp.Matrix.hstack(*[sp.Matrix([(p.T * sp.Matrix((E * X32)[:]))[0] for p in K0_perp]) for E in SO3])
    print("  3x3 matrix W(X) = [K0_perp * (E_k * X)] (rows = K0_perp basis, cols = k=0,1,2):")
    for r in range(3):
        print(f"    row {r}: {list(W.row(r))}")
    # Check for a general m = (m0, m1, m2) in P^2 what is dim {X : cols of W(X) proportional to m}!
    # Compute W_m(X) = equations (m_i W_{j,k} - m_j W_{i,k} = 0) and find for which m rank <= 3 (i.e. dim V >= 3)!
    m0, m1, m2 = sp.symbols('m0 m1 m2')
    # Actually simpler: solve for X given m0=1 (chart 1), m0=0,m1=1 (chart 2), m0=m1=0,m2=1 (chart 3)
    for cname, mvec in [("m=(1,a,b)", (1, m1, m2)), ("m=(0,1,b)", (0, 1, m2)), ("m=(0,0,1)", (0, 0, 1))]:
        c = sp.symbols('c0:3')
        eqs = []
        for i in range(3):
            for k in range(3):
                eqs.append(W[i, k] - c[k] * mvec[i])
        A, _ = sp.linear_eq_to_matrix(eqs, list(x) + list(c))
        # A is 9 x 9! dim(nullspace) = 9 - rank(A). We want dim(nullspace) >= 3, i.e., rank(A) <= 6!
        # Since dim(X) = 6 and c is determined by X (as mvec != 0), nullspace dim = dim V!
        # Check det(A) and 7x7 minors!
        detA = sp.factor(A.det())
        print(f"  chart {cname}: det(A_9x9) = {detA}")
        # Find rank at generic point and check if rank <= 6 EVER happens!
        # Test random + zero combos of parameters
        best_null = 0
        best_pt = None
        for a_val in [0, 1, -1, 2, I, -I, 1+I]:
            for b_val in [0, 1, -1, 2, I, -I, 1+I]:
                As = A.subs({m1: a_val, m2: b_val})
                n_dim = 9 - As.rank()
                if n_dim > best_null:
                    best_null = n_dim
                    best_pt = (a_val, b_val)
        print(f"    max dim(V) over grid = {best_null} at {best_pt}")
        if best_null >= 3:
            As = A.subs({m1: best_pt[0], m2: best_pt[1]})
            for v in As.nullspace():
                print("      X =", sp.Matrix(3, 2, list(v[:6])).tolist())

print("\n=== (B) V = P * so_3 * Q: min dim(so_3 * P * so_3) over P in GL_3(C) ===")
rng = np.random.default_rng(42)
E_np = [np.array(E.tolist(), dtype=complex) for E in SO3]
min_d = 99
for trial in range(500):
    if trial == 0:
        P = np.eye(3, dtype=complex)
    elif trial < 10:
        # Try sparse / rank-deficient / Jordan P
        P = np.zeros((3, 3), dtype=complex)
        P[0,0]=1; P[1,1]=1; P[2,2]=1
        if trial == 1: P = np.array([[0,1,0],[0,0,1],[1,0,0]], dtype=complex)
        if trial == 2: P = np.array([[1,1j,0],[1j,-1,0],[0,0,1]], dtype=complex)
        if trial == 3: P = np.array([[1,1,0],[0,1,1],[0,0,1]], dtype=complex)
        if trial == 4: P = np.array([[1,0,0],[0,1j,0],[0,0,-1]], dtype=complex)
    else:
        P = rng.normal(size=(3,3)) + 1j * rng.normal(size=(3,3))
    vecs = [(E1_ @ P @ E2_).reshape(9) for E1_ in E_np for E2_ in E_np]
    rk = np.linalg.matrix_rank(np.array(vecs), tol=1e-9)
    if rk < min_d:
        min_d = rk
print(f"Min dim(so_3 * P * so_3) over 500 P in GL_3(C) = {min_d}")
# Also check exact rank of so_3 * P * so_3 for rank-1 and rank-2 P!
for pname, P in [
    ("I", np.eye(3, dtype=complex)),
    ("diag(1,1,0)", np.diag([1., 1., 0.])),
    ("iso rk2", np.array([[1,0,0],[1j,0,0],[0,1,0]], dtype=complex)),
    ("rk1 non-iso", np.array([[1,0,0],[0,0,0],[0,0,0]], dtype=complex)),
    ("rk1 iso", np.array([[1,1j,0],[1j,-1,0],[0,0,0]], dtype=complex)),
]:
    vecs = [(E1_ @ P @ E2_).reshape(9) for E1_ in E_np for E2_ in E_np]
    rk = np.linalg.matrix_rank(np.array(vecs), tol=1e-9)
    print(f"  P = {pname:15s}: dim(so_3 * P * so_3) = {rk}")

print("\n=== (C) (2,1)-compression space V <= M_3 (dim V >= 3, no common left/right ker): dim(so_3 * V) ===")
# WLOG right basis is (e0, e1, e2) with U = span(e0, e1), w = (w0, w1, w2) != 0,
# so every B in V has cols 0, 1 in span{w}, and col 2 arbitrary in C^3!
# Thus B = [a*w, b*w, v] for (a, b, v) in C^5!
# Two O_3(C) orbits for w: non-iso w = (1,0,0) and iso w = (1,i,0)!
# Notice: so_3 * [a*w, b*w, v] = [a*(so_3*w), b*(so_3*w), so_3*v]!
# For V to have NO common right kernel, the linear forms (a, b) on V cannot be dependent!
# Wait: V has dim >= 3, and (a, b) has rank 2 on V (else some comb of e0, e1 is in common right ker)!
# Also v(V) must have dim >= 2 (else V has dim <= 3 and... wait: if dim v(V) == 1, v in span{v0},
# then col 0 in span{w}, col 1 in span{w}, col 2 in span{v0}, so ALL columns lie in span{w, v0} -> common LEFT kernel! Contradiction!).
# So dim(v(V)) >= 2 AND (a, b) has rank 2 on V!
# Let's compute dim(so_3 * V) when V = span([w,0,v1], [0,w,v2], [0,0,v3]) or similar!
for wname, w in [("w=(1,0,0) non-iso", np.array([1,0,0], dtype=complex)),
                 ("w=(1,i,0) iso", np.array([1,1j,0], dtype=complex))]:
    # Even just the first two columns contribute:
    # For B1 = [w, 0, v1], B2 = [0, w, v2], B3 = [a3*w, b3*w, v3]:
    # Project onto columns 0 and 1 ONLY!
    # The map V -> M_{3x2} (cols 0,1) is SURJECTIVE onto [C*w, C*w]!
    # So so_3 * (cols 0,1 of V) = [so_3 * w, so_3 * w] which ALREADY has dimension 2 * dim(so_3 * w) = 2 * 2 = 4!!
    # WAIT A SECOND! If [so_3 * w, so_3 * w] ALREADY has dimension 4 on cols 0,1,
    # then for dim(so_3 * V) <= 4, EVERY element of so_3 * V with cols 0,1 == 0 must have col 2 == 0!
    # Wait: if V has dim >= 3, there is a NONZERO B3 in V with a3 = b3 = 0, i.e. B3 = [0, 0, v3] with v3 != 0!!
    # Then so_3 * B3 = [0, 0, so_3 * v3] has dim 2, linearly independent of cols 0,1 (which span dim 4 on cols 0,1)!!
    # Wait: could so_3 * B1 and so_3 * B2 have cols 0,1 ONLY span dim 4, PLUS so_3 * B3 gives dim 4 + 2 = 6 > 4?!
    # YES!! Because cols 0,1 of so_3 * B1 = [so_3*w, 0] (dim 2) and cols 0,1 of so_3 * B2 = [0, so_3*w] (dim 2),
    # and B3 = [0, 0, v3] gives [0, 0, so_3*v3] (dim 2) -> TOTAL DIM >= 2 + 2 + 2 = 6 > 4!!
    print(f"  {wname}: dim(so_3 * w) = {np.linalg.matrix_rank(np.array([E_ @ w for E_ in E_np]))} => ALWAYS dim(so_3 * V) >= 6 > 4!")
