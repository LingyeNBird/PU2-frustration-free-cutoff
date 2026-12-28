#!/usr/bin/env python3
"""
Exact algebraic probe for PU2 Qutrit Rank-5 (dim K = 4):
Part 1: Classify ALL subspaces V <= M_3 with dim(so_3 * V) <= 4 (over Q / C / F_p).
  - Specifically: for any fixed M_sym != 0, compute dim {X in M_3 : so_3 * X <= so_3 + C*M_sym}!
  - Also test singular V (max rank 2 or max rank 1) with dim(so_3 * V) <= 4!
Part 2: Exact F_2 and F_3 analysis of Branch 4 (dim K = 4, g_3 >= 4):
  - Check what structural properties ALWAYS hold for dim K = 4, g_3 >= 4!
"""
import sympy as sp
import numpy as np

print("=== PART 1A: For invertible B_0 in V (WLOG B_0 = I), classify X with so_3*X <= so_3 + C*M ===")
# Basis of so_3:
E0 = sp.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]])
E1 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
E2 = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
SO3 = [E0, E1, E2]

# For a general X = (x_ij), compute the symmetric part sym(E_k * X) = E_k * X - X^T * E_k
# Note: sym(M) has 6 independent entries: (0,0), (1,1), (2,2), (0,1), (0,2), (1,2).
x = sp.symbols('x0:9')
X = sp.Matrix(3, 3, x)
sym_vecs = []
for E in SO3:
    S = E * X - X.T * E
    sym_vecs.append([S[0,0], S[1,1], S[2,2], S[0,1], S[0,2], S[1,2]])

# Print the 3 x 6 matrix of symmetric parts as functions of x!
print("Symmetric parts sym(E_k * X) = (00, 11, 22, 01, 02, 12):")
for k, v in enumerate(sym_vecs):
    print(f"  k={k}: {v}")

# Under SO_3(C) conjugation (which preserves so_3!), any symmetric 3x3 matrix M is equivalent
# to one of the canonical forms of complex symmetric 3x3 matrices under O_3(C):
# Wait: orthogonal similarity classifies symmetric matrices by Jordan form (Segré symbol):
# 1. diag(a, b, c)
# 2. [a, 1; 0, a] + [b] (isotropic eigenvector, e.g. [[1, i, 0], [i, -1, 0], [0, 0, c]] or [[a+1, i, 0], [i, a-1, 0], [0, 0, c]])
# 3. single 3x3 Jordan block (symmetric complex matrix with 1 eigenvector, e.g. nilpotent rank 2 symmetric!)
# Let's test ALL possible symmetric matrices M (canonical + random complex/rank-1/rank-2/rank-3/isotropic)!

def dim_X_for_M(M_sym, name=""):
    # We want all X such that for each k=0,1,2, sym(E_k * X) = c_k * M_sym for some scalars c_0, c_1, c_2
    c = sp.symbols('c0:3')
    eqs = []
    mv = [M_sym[0,0], M_sym[1,1], M_sym[2,2], M_sym[0,1], M_sym[0,2], M_sym[1,2]]
    for k in range(3):
        for j in range(6):
            eqs.append(sym_vecs[k][j] - c[k] * mv[j])
    A, _ = sp.linear_eq_to_matrix(eqs, list(x) + list(c))
    null = A.nullspace()
    # Project onto X coordinates (first 9)
    X_vecs = [v[:9, :] for v in null]
    # Remove any pure-c null vectors (none if M_sym != 0)
    print(f"  M = {name:28s} (rk={M_sym.rank()}, tr={sp.trace(M_sym)}): dim(V) = {len(X_vecs)}")
    if len(X_vecs) >= 3:
        for i, v in enumerate(X_vecs):
            print(f"     basis {i}: {sp.Matrix(3, 3, list(v)).tolist()}")
    return len(X_vecs)

I_unit = sp.I
cases = [
    ("diag(1,0,0) [rk1 non-iso]", sp.Matrix([[1,0,0],[0,0,0],[0,0,0]])),
    ("u u^T iso u=(1,i,0)", sp.Matrix([[1,I_unit,0],[I_unit,-1,0],[0,0,0]])),
    ("diag(1,1,0) [rk2]", sp.Matrix([[1,0,0],[0,1,0],[0,0,0]])),
    ("diag(1,-1,0) [rk2 tr0]", sp.Matrix([[1,0,0],[0,-1,0],[0,0,0]])),
    ("diag(1,2,0) [rk2 gen]", sp.Matrix([[1,0,0],[0,2,0],[0,0,0]])),
    ("[[1,i,0],[i,-1,0],[0,0,1]]", sp.Matrix([[1,I_unit,0],[I_unit,-1,0],[0,0,1]])),
    ("[[0,1,0],[1,0,i],[0,i,0]] nilp rk2", sp.Matrix([[0,1,0],[1,0,I_unit],[0,I_unit,0]])),
    ("diag(1,1,1) = I", sp.Matrix([[1,0,0],[0,1,0],[0,0,1]])),
    ("diag(1,1,2)", sp.Matrix([[1,0,0],[0,1,0],[0,0,2]])),
    ("diag(1,2,3)", sp.Matrix([[1,0,0],[0,2,0],[0,0,3]])),
    ("diag(1,2,-3) [tr0]", sp.Matrix([[1,0,0],[0,2,0],[0,0,-3]])),
    ("[[2,i,0],[i,0,0],[0,0,1]] [J2(1)+1]", sp.Matrix([[2,I_unit,0],[I_unit,0,0],[0,0,1]])),
    ("[[2,i,0],[i,0,0],[0,0,2]] [J2(1)+2]", sp.Matrix([[2,I_unit,0],[I_unit,0,0],[0,0,2]])),
    ("J3(1) sym [[1,1,0],[1,1,i],[0,i,1]]", sp.Matrix([[1,1,0],[1,1,I_unit],[0,I_unit,1]])),
    ("E01+E10", sp.Matrix([[0,1,0],[1,0,0],[0,0,0]])),
]
for name, M in cases:
    dim_X_for_M(M, name)

print("\n=== PART 1B: Check ALL rank-1 symmetric M = u u^T (non-iso and iso) and ALL 2D/3D V in M_3! ===")
# Also check: can a 3D subspace V of M_3 with max rank <= 2 have dim(so_3 * V) <= 4?
# Parameterize B_0 of rank 2! Under SO_3(C) on the left and GL_3(C) on the right,
# a rank-2 matrix B_0 has column space W = im(B_0) of dim 2, so W = {n}^perp for some n != 0.
# Two O_3(C)-orbits for n:
#   (i) non-isotropic n = (0,0,1)^T => B_0 = [[1,0,0],[0,1,0],[0,0,0]]
#  (ii) isotropic n = (1,i,0)^T => B_0 = [[1,0,0],[i,0,0],[0,1,0]] (col 0 = (1,i,0), col 1 = (0,0,1))
for bname, B0 in [
    ("rk2 non-iso colsp", sp.Matrix([[1,0,0],[0,1,0],[0,0,0]])),
    ("rk2 iso colsp", sp.Matrix([[1,0,0],[I_unit,0,0],[0,1,0]])),
]:
    # Compute 3D space K0 = so_3 * B0 (flattened to 9-vectors)
    K0_vecs = [sp.Matrix((E * B0)[:]) for E in SO3]
    K0_mat = sp.Matrix.hstack(*K0_vecs)
    print(f"\nCase B0 = {bname}: dim(so_3 * B0) = {K0_mat.rank()}")
    # Find ALL X such that so_3 * X <= so_3 * B0!
    # That means for each E in SO3, E*X is in colspace(K0_mat), i.e., K0_perp * (E*X) = 0
    K0_perp = K0_mat.T.nullspace()
    eqs0 = []
    for E in SO3:
        vec = sp.Matrix((E * X)[:])
        for p in K0_perp:
            eqs0.append((p.T * vec)[0])
    A0, _ = sp.linear_eq_to_matrix(eqs0, list(x))
    ns0 = A0.nullspace()
    print(f"  dim {{X : so_3 * X <= so_3 * B0}} = {len(ns0)}")
    for i, v in enumerate(ns0):
        print(f"    X_{i} = {sp.Matrix(3, 3, list(v)).tolist()}")

    # Also check: for ANY K of dim 4 containing K0 (so K = K0 + C*M for some M in M_3),
    # what is the MAX dim of V_M = {X : so_3 * X <= K0 + C*M}?
    # Sample 30 sparse/structured M and compute dim(V_M)!
    # Better yet: write the exact condition! X in V_M iff the 3 vectors [K0_perp * (E_k * X)] (each in C^6)
    # are all proportional to v_M = K0_perp * M!
    # Notice: for fixed B0 = diag(1,1,0), what is K0?
    # E0*B0 = [[0,0,0],[0,0,0],[0,1,0]], E1*B0 = [[0,0,0],[0,0,0],[-1,0,0]], E2*B0 = [[0,-1,0],[1,0,0],[0,0,0]]!
    # OH! Look at K0 for B0 = diag(1,1,0): every matrix in K0 has column 2 = 0!!
    # So K0_perp is huge: cols 2 (3 entries), plus (0,0), (1,1), (0,1)+(1,0)!
    print("  K0 basis matrices:")
    for E in SO3:
        print("   ", (E * B0).tolist())
    # Test special M's (col 2 nonzero, or col 2 = 0):
    test_Ms = [
        ("E_02", sp.Matrix([[0,0,1],[0,0,0],[0,0,0]])),
        ("E_22", sp.Matrix([[0,0,0],[0,0,0],[0,0,1]])),
        ("E_00", sp.Matrix([[1,0,0],[0,0,0],[0,0,0]])),
        ("E_00+E_11", sp.Matrix([[1,0,0],[0,1,0],[0,0,0]])),
        ("E_01+E_10", sp.Matrix([[0,1,0],[1,0,0],[0,0,0]])),
        ("E_02+E_12*i", sp.Matrix([[0,0,1],[0,0,I_unit],[0,0,0]])),
        ("E_00+E_22", sp.Matrix([[1,0,0],[0,0,0],[0,0,1]])),
    ]
    for mname, M in test_Ms:
        K1_mat = sp.Matrix.hstack(*(K0_vecs + [sp.Matrix(M[:])]))
        if K1_mat.rank() < 4:
            continue
        K1_perp = K1_mat.T.nullspace()
        eqs1 = []
        for E in SO3:
            vec = sp.Matrix((E * X)[:])
            for p in K1_perp:
                eqs1.append((p.T * vec)[0])
        A1, _ = sp.linear_eq_to_matrix(eqs1, list(x))
        ns1 = A1.nullspace()
        if len(ns1) >= 2:
            print(f"  + M={mname:12s}: dim(V) = {len(ns1)}")
            for i, v in enumerate(ns1):
                print(f"      X_{i} = {sp.Matrix(3, 3, list(v)).tolist()}")
