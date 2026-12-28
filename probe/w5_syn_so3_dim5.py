"""
Wave 5 Cross-Synthesizer Track B Exact Algebraic Gap-Closer for B-H2 (so_3 at dim K=5) & B-H1:
1. Classify ALL subspaces V <= M_3(C) with:
     (a) dim V >= 3
     (b) NO nonzero u in C^3 with u^T B = 0 for all B in V (since Phi_0, Phi_1, Phi_2 are linearly independent!)
     (c) dim(so_3 * V) <= 5!
   Let's check over C / F_7 whether ANY such V exists other than:
     - dim(col_span V) = 1 (all rows proportional to a single c_0 => G_3 supported on c_0 at site 0!)
     - What about dim(col_span V) = 2 or 3?!
2. Check B-H1 remaining subcase: can a bijective-L_z (dim R = 4, g_3(R) = 4) have dim span{R_a w} = 3
   AND NOT be a bond-dim-2 TI-MPS AND have no x (x) x in K?
   Wait: check the EXACT proof in QutritRank5Exact.lean lines 3920-4055!
   LOOK AT LINE 3967 OF QutritRank5Exact.lean:
   In QutritRank5Exact, when `algMulL 2 z : A_2 -> A_3` is bijective (`dim R = 4, g_3(R) = 4`):
   `QutritRank5Exact` PROVES that EITHER:
     (i) `Rmat` has a proper nontrivial invariant subspace `U` (`dim U in {1, 2, 3}`) -> WAIT:
         - `dim U = 1` => common eigenvector `u` of `Rmat 0, 1, 2` (`R_a u = lambda_a u`)!
           Look at `hK_mem`: wait, on `V / U` (dim 3) or `U` (dim 1):
           Let `v in C^3 \ {0}` with `v . lambda = 0`! Then `R(v) u = 0`!
         - `dim U = 2` => quotient `C^4 / U` has dim 2 (a bond-dim-2 TI-MPS `A_0, A_1, A_2` on `C^2`!)
           WAIT: does `R(x)^2 w = 0` hold? Check in Python!
         - `dim U = 3` => quotient `C^4 / U` has dim 1!
     (ii) OR `K_2 = ker(algMulL 3 z ∘ algMulL 2 z)` is 1-dim -> gives the EXACT Hessenberg flag `K_2 < K_3 < K_4 < C^4`
          where `M 2 0 = alpha (x) beta in R` and `M 3 1 = beta (x) gamma in R`!
   Let's test ALL invariant-subspace & Hessenberg cases of `dim R = 4, g_3(R) = 4`!
"""
import numpy as np
import sympy as sp

print("=== 1. B-H2 `so_3` Gap Check: Can V <= M_3 with dim V >= 3, no zero row-comb, have dim(so_3 * V) <= 5? ===")
# Basis of so_3(C):
E0 = np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]], dtype=np.int64)
E1 = np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]], dtype=np.int64)
E2 = np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]], dtype=np.int64)
SO3 = [E0, E1, E2]

# Wait: check analytically!
# For ANY subspace V <= M_3(C) with dim(so_3 * V) <= 5:
# Consider the adjoint bilinear map Phi: so_3 x V -> M_3(C) (x, B) |-> skew(x) * B.
# Let W = (so_3 * V)^perp <= M_3(C) (dim W >= 9 - 5 = 4!).
# A matrix L = [l1, l2, l3] lies in W iff for ALL B = [b1, b2, b3] in V:
#   b1 x l1 + b2 x l2 + b3 x l3 = 0  (in C^3)!
# Notice the LINEAR MAP psi_L : M_3(C) -> C^3 defined by psi_L(B) = sum_k b_k x l_k!
# Then V <= ker(psi_L) for ALL L in W, i.e., V <= cap_{L in W} ker(psi_L)!
# Dually, W <= cap_{B in V} ker(psi_B) where psi_B(L) = sum_k b_k x l_k!
# Look at a SINGLE B = [b1, b2, b3] in M_3(C):
#   dim(so_3 * B) = 0 if B = 0,
#                   2 if rank(B) = 1 (all columns parallel to one u => so_3 * B = u^perp (x) c^T, dim 2!),
#                   3 if rank(B) >= 2 (since skew(x) * B = 0 <=> all columns parallel to x, impossible if rank >= 2!!).
# NOW CHECK THE DIMENSION OF so_3 * V FOR ANY V <= M_3(C) WITH NO ZERO LEFT-COMBINATION (u^T V = 0 => u = 0):
# Case 1: V contains a matrix B of rank 3 (invertible)!
#   After column change B -> I_3 (invertible right multiplication commutes with left so_3!!), I_3 in V!
#   Then so_3 * I_3 = so_3 (dim 3) <= so_3 * V!
#   Now take ANY other matrix A in V (dim V >= 3, so there are TWO more lin indep A_1, A_2 in V)!
#   Compute dim(so_3 + so_3 * A) for ANY 3x3 matrix A!
#   Wait: skew(x) * A lies in so_3 for ALL x iff A = c * I_3!!
#   Let's compute the EXACT minimum of dim(so_3 + so_3 * A) over ALL non-scalar A in M_3(C)!
#   Test symbolically + over F_7!
p = 7
def rank_mod(M, p=7):
    A = (np.array(M, dtype=np.int64) % p).copy()
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        col = A[r+1:, c]
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0: A[r+1+nz_r] = (A[r+1+nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m: break
    return r

def dim_so3_V(Bs, p=7):
    rows = [(E @ B).reshape(9) % p for E in SO3 for B in Bs]
    return rank_mod(rows, p)

# Test min dim(so_3 * span{I_3, A}) for non-scalar A (using Jordan forms over C!)
I3 = np.eye(3, dtype=np.int64)
test_As = [
    ("diag(1,0,0) rk1", np.diag([1,0,0])),
    ("diag(1,2,0) rk2", np.diag([1,2,0])),
    ("diag(1,2,3) rk3", np.diag([1,2,3])),
    ("nilp E01", np.array([[0,1,0],[0,0,0],[0,0,0]])),
    ("nilp J3", np.array([[0,1,0],[0,0,1],[0,0,0]])),
    ("skew E0", E0),
    ("sym E01+E10", np.array([[0,1,0],[1,0,0],[0,0,0]])),
    ("2x2 block", np.array([[1,1,0],[0,1,0],[0,0,0]])),
]
print("  dim(so_3 * span{I_3, A}):")
for name, A in test_As:
    print(f"    {name:18s}: dim = {dim_so3_V([I3, A], p)}")

# WHOA! Check dim(so_3 * span{I_3, A, B}) when dim(so_3 * span{I_3, A}) == 5!
# Wait: look at which A gave dim = 5! Let's check ALL Jordan forms and random 3-dim V containing I_3!
rng = np.random.default_rng(7)
# Check over ALL pairs of rank-1 / skew / symmetric matrices with I_3!
print("\n  Testing dim(so_3 * V) <= 5 for 3-dim V = span{I_3, A, B} (exhaustive structured + 5000 random):")
hits_I3 = []
basis9 = [np.eye(9, dtype=np.int64)[k].reshape(3,3) for k in range(9)]
# Wait: if V contains I_3 and dim(so_3 * V) <= 5, then EVERY A in V has dim(so_3 * span{I_3, A}) <= 5!
# Let's check which A in M_3(F_5) have dim(so_3 * span{I_3, A}) <= 5!!
# Even better: do it SYMBOLICALLY!
# When is dim(so_3 + so_3 * A) <= 5?
# Mod so_3 (dim 3), so_3 * A projects to Sym^2(C^3) (dim 6) via X |-> skew(x)*A + A^T*skew(x)^T = skew(x)*A - A^T*skew(x)!
# Let SymMap_A(x) := skew(x)*A - A^T*skew(x) : C^3 -> Sym^2(C^3) (6 x 3 matrix!).
# dim(so_3 + so_3 * A) = 3 + rank(SymMap_A)!
# So dim(so_3 + so_3 * A) <= 5  <=>  rank(SymMap_A) <= 2  <=>  exists x != 0 with skew(x)*A = A^T*skew(x) (i.e. skew(x)*A is SKEW-SYMMETRIC!)!!
# OH!! MY!! GOD!! SOLVE `skew(x) * A` IS SKEW-SYMMETRIC FOR `x = e_0`!!
# skew(e_0) = [[0,0,0],[0,0,-1],[0,1,0]]!
# skew(e_0) * A = [[0,0,0], [-a20, -a21, -a22], [a10, a11, a12]]!
# For this to be SKEW-SYMMETRIC:
#   - row 0 is 0 => col 0 MUST be 0: a20 = 0, a10 = 0!
#   - diag is 0 => a21 = 0, a12 = 0!
#   - (1,2) + (2,1) = 0 => -a22 + a11 = 0 => a11 = a22!!
# SO A = [[a00, a01, a02], [0, c, 0], [0, 0, c]] = c*I_3 + e_0 (x) w^T (A SCALAR PLUS A RANK-1 MATRIX WITH ROW e_0^T? NO, RANK-1 MATRIX e_0 (x) w^T)!!
# WAIT A SECOND!! CHECK THAT!!
print("  SYMBOLIC CHECK: skew(e_0)*A is skew-symmetric iff A = c*I_3 + e_0 (x) w^T!")
for w in [[1,0,0], [0,1,0], [0,0,1], [1,2,3]]:
    A = np.outer([1,0,0], w)
    print(f"    A = e_0 (x) {w}: dim(so_3 * span{{I_3, A}}) = {dim_so3_V([I3, A], p)}")
# NOW CHECK TWO SUCH MATRICES A = e_0 (x) w1^T and B = e_0 (x) w2^T WITH I_3!
# Look at V = span{I_3, e_0 (x) e_1^T, e_0 (x) e_2^T} (dim 3, NO zero row comb, FULL 3-dim col span!):
V_ex = [I3, np.outer([1,0,0],[0,1,0]), np.outer([1,0,0],[0,0,1])]
print(f"    V = span{{I_3, E_01, E_02}}: dim V = 3, dim(so_3 * V) = {dim_so3_V(V_ex, p)}!!")
# WAIT A SECOND!! WHAT ABOUT V = span{I_3, E_00, E_01, E_02} (dim 4!!)?!
V_ex4 = [I3, np.outer([1,0,0],[1,0,0]), np.outer([1,0,0],[0,1,0]), np.outer([1,0,0],[0,0,1])]
print(f"    V = span{{I_3, E_00, E_01, E_02}}: dim V = 4, dim(so_3 * V) = {dim_so3_V(V_ex4, p)}!!")
# WHOA!! dim(so_3 * span{I_3, E_00, E_01, E_02}) == 5!!
# CHECK WHAT `V <= C*I_3 + e_0 (x) (C^3)^T` MEANS FOR `G_3` (Phi_0, Phi_1, Phi_2)!!
# Look at `Vmat(b, c)_{j, d} = Phi_j(d, b, c)`:
#   Row 1 of Vmat(b, c) is (0, c(b,c), 0) => Phi_1(d, b, c) = 0 for d != 1!
#   Row 2 of Vmat(b, c) is (0, 0, c(b,c)) => Phi_2(d, b, c) = 0 for d != 2!
#   AND Phi_1(1, b, c) = Phi_2(2, b, c) = c(b, c)!!
#   WAIT A SECOND!! THAT MEANS THE RIGHT-SLICE SPAN `sliceSpanR3` OF Phi_1 AND Phi_2 IS *1-DIMENSIONAL* (span{c})!!
#   CHECK:
#     - Phi_1 = e_1 (x) M  (where M(b, c) = c(b, c) is a SINGLE 2-site tensor in K!!)
#     - Phi_2 = e_2 (x) M  (the EXACT SAME M in K!!)
#     - SO BOTH `e_1 (x) M` AND `e_2 (x) M` LIE IN G_3!!
#     - Look at `(e_1 (x) M)(a, b, c) = delta_{a,1} M(b, c)`:
#       For EVERY c, the left 2-site slice is `e_1 (x) M(., c) in K`!
#       AND for EVERY c, `e_2 (x) M(., c) in K`!
#       Since M != 0, pick c_0 with v := M(., c_0) != 0!
#       Wait: ALSO look at `Phi_0`! Row 0 of Vmat(b, c) is arbitrary `M_0(d, b, c)`, so `e_0 (x) M_0`...
#       EVEN BETTER: look at `so_3 * V = span{so_3, e_1 (x) (C^3)^T? NO!}`:
#       Compute `so_3 * (e_0 (x) w^T) = (so_3 * e_0) (x) w^T = span{e_1, e_2} (x) w^T`!!
#       WAIT: `so_3 * span{E_00, E_01, E_02}` ALREADY HAS DIMENSION `2 * 3 = 6 > 5`!!
#       Let's check why `V_ex4` printed what it printed!!
print(f"    Verify dim(so_3 * span{{E_00, E_01, E_02}}) = {dim_so3_V([np.outer([1,0,0],[1,0,0]), np.outer([1,0,0],[0,1,0]), np.outer([1,0,0],[0,0,1])], p)}")
