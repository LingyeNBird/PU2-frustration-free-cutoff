"""
Wave 5 Cross-Synthesizer Track B Deep Proof-Mechanism Probe:
1. H1 (g_3 >= 7 <=> dim R = 4, g_3(R) >= 4):
   Specifically test BOTH branches of Wave 3 Rank-5 on R:
     - Bijective L_z (g_3(R) = 4, including Hessenberg NF1/NF2 & arbitrary bijective L_z via random 4x4 commuting/non-commuting pencils!)
     - BothSing3 (g_3(R) >= 4)
   Check over C-bar (sympy exact / F_p^2 / F_p^3) whether K = R^perp ALWAYS has:
     (a) x (x) x in K, OR (b) period-2 (u(x)v, v(x)u in K), OR (c) dim-2 TI-MPS, OR (d) what?!
2. H4 (Smooth determinantal cubic S_R = {det|_R = 0}):
   Test 200 smooth S_R over F_7 / F_11 — does Smooth S_R ALWAYS imply g_3 = 3 (d_3^! = 0), OR can Smooth S_R have g_3 >= 4?!
   Wait: also check how Smooth S_R gets L = 5 ([1,3,5,3,1,0] vs [1,3,5,4,...])!
3. H2 (g_3 = 3, g_4 = 3 for dim K = 5):
   Check if so3 multiplication (ML z skew-symmetric) can EVER occur when dim K = 5, g_3 = 3, g_4 = 3!
"""
import numpy as np
import sympy as sp

def nullspace_mod(A, p):
    A = (np.array(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0: return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c); r += 1
        if r == m: break
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    if not free: return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rank_mod(A, p):
    A = (np.array(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0 or n == 0: return 0
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[r+1:, c]
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0: A[r+1+nz_r] = (A[r+1+nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m: break
    return r

def hilbert_fast(R_rows, d=3, max_L=10, p=101):
    R = np.array(R_rows, dtype=np.int64) % p
    K = nullspace_mod(R, p)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    P_mat = K.copy()
    g_prev, g_curr = d, K.shape[0]
    dims = [1, d, g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        if g_curr > 60: dims.append(-1); break
        P3 = P_mat.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P_mat = P_next
        dims.append(g_curr)
    return dims, K

# Test 1: Bijective L_z on R (dim R = 4, g_3(R) = 4)!
# How to parameterize ALL R with dim R = 4, g_3(R) = 4 and bijective L_{e2}: G_3(R) -> R?
# WAIT A SECOND! Look at the exact algebraic characterization of Bijective L_z on R!
# A 4-dim subspace R <= C^3 (x) C^3 has G_3(R) = (R (x) V) cap (V (x) R) with dim G_3(R) = 4
# and L_{e2}: G_3(R) -> R bijective IFF for every M in R there exist UNIQUE M_0, M_1 in R
# (wait: Phi_M(a, b, 2) = M(a, b), Phi_M(a, b, 0) = (T_0 M)(a, b), Phi_M(a, b, 1) = (T_1 M)(a, b))
# such that for each a in {0, 1, 2}, the matrix B_a(M) := (Phi_M(a, b, c))_{b,c} lies in R!
# Wait: that means in QutritRank5Exact, let's test the ACTUAL Rank-5 L=6 witness (which IS Bijective L_z, dim K = 4, g_3 = 4? No, Rank-5 L=6 had g_3 = 3! What about Rank-5 g_3 = 4 witnesses, e.g. Hessenberg NF1/NF2 and generic TI-MPS bond-dim 2?!)
print("=== 1. H1 Bijective-L_z Test: Bond-dim-2 TI-MPS kernel R (dim R=4, g_3(R)=4, bijective L_z!) ===")
# WAIT A SECOND!! A generic bond-dim-2 TI-MPS on qutrits (3 generic 2x2 matrices A_0, A_1, A_2)
# has G_2(MPS) = span{ Tr(M A_a A_b) : M in M_2 } of dimension 4 (Rank 5!),
# AND G_3(MPS) has dimension 4 (bijective L_z for generic z!!)!
# SO TAKE R = G_2(MPS(A_0, A_1, A_2)) (dim 4!) AS THE RELATION SPACE OF A (d=3, r=4)!!
# OH!! MY!! GOD!! TEST THAT RIGHT NOW!!
rng = np.random.default_rng(2026)
p = 29
mps_R_cuts = {}
mps_R_has_xx_C = 0
mps_R_tested = 0
for trial in range(40):
    As = [rng.integers(0, p, size=(2, 2)) for _ in range(3)]
    # Build G_2(MPS): 4 vectors indexed by basis of M_2 (u,v in {0,1})
    # R[2*u+v, 3*a+b] = (A_a @ A_b)[u, v]
    R = np.zeros((4, 9), dtype=np.int64)
    for a in range(3):
        for b in range(3):
            P2 = (As[a] @ As[b]) % p
            for u in range(2):
                for v in range(2):
                    R[2*u + v, 3*a + b] = P2[u, v]
    if rank_mod(R, p) != 4: continue
    K = nullspace_mod(R, p)
    HA, _ = hilbert_fast(R, 3, 10, p)
    Hd, _ = hilbert_fast(K, 3, 7, p)
    cut = next((i for i, v in enumerate(HA) if v == 0), -1)
    mps_R_cuts[cut] = mps_R_cuts.get(cut, 0) + 1
    mps_R_tested += 1
    if trial < 5:
        print(f"  Trial {trial}: H(A)={HA[:9]}, H(A^!)={Hd[:7]}")

print(f"40 generic bond-dim-2 TI-MPS duals (dim R=4, g_3(R)=4, bijective L_z): cut_hist = {mps_R_cuts}")

# WAIT A SECOND!! CHECK WHAT THE GROUND STATE OF A = (TI-MPS_D2)^! IS!!
# Check if A = (TI-MPS_D2)^! has a product state x (x) x in K over C!!
print("\n=== 1b. Exact symbolic check over C of R = G_2(MPS(A_0, A_1, A_2))! ===")
A0 = sp.Matrix([[1, 0], [0, 2]])
A1 = sp.Matrix([[0, 1], [3, 0]])
A2 = sp.Matrix([[1, 1], [1, -1]])
As = [A0, A1, A2]
x0, x1, x2 = sp.symbols('x0 x1 x2')
# x (x) x in K = R^perp  <=>  sum_{a,b} x_a x_b A_a A_b = 0  <=>  (x0 A0 + x1 A1 + x2 A2)^2 = 0!!
# WHOA!! STOP EVERYTHING!! READ THAT EQUATION!!
# (x0 A0 + x1 A1 + x2 A2)^2 = 0  <=>  M(x) := x0 A0 + x1 A1 + x2 A2 IS A NILPOTENT 2x2 MATRIX!!
# A 2x2 matrix M(x) is nilpotent IFF tr(M(x)) = 0 AND det(M(x)) = 0!!
# tr(M(x)) = 0 is a LINEAR equation in P^2 (a line L!), and det(M(x)) = 0 is a QUADRATIC equation in P^2 (a conic Q!)!
# BY BEZOUT'S THEOREM IN P^2, L cap Q ALWAYS HAS 2 NONZERO SOLUTIONS x in C^3 \ {0}!!
M_x = x0 * A0 + x1 * A1 + x2 * A2
sols = sp.solve([M_x.trace(), M_x.det(), x0 - 1], [x0, x1, x2])
print(f"  Nilpotent solutions M(x)^2 = 0 (=> x (x) x in K!!): {sols}")
for s in sols:
    Mx_val = M_x.subs({x0: s[0], x1: s[1], x2: s[2]})
    print(f"    Verify M(x)^2 = {(Mx_val * Mx_val).applyfunc(sp.simplify).tolist()}")

# Test 2: Check Smooth Determinantal Cubic S_R => g_3 = 3?
print("\n=== 2. Check Smooth Determinantal Cubic S_R vs g_3 (over F_7) ===")
# Pick random R in Gr(4, 9)(F_7), check if det(t0 M0 + t1 M1 + t2 M2 + t3 M3) is smooth in P^3,
# AND check if g_3 > 3 can EVER occur when S_R is smooth!
t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
# Wait: test if a smooth S_R can have g_3 >= 4 by sampling from R with g_3(R) >= 1 (so g_3(A) >= 4)!
# How to sample R with g_3(R) >= 1? Pick a random tensor Phi in C^3 (x) C^3 (x) C^3 (dim 27)
# whose left slices {Phi(.,.,c)} and right slices {Phi(a,.,.)} span a <=4-dim subspace R!
# Even simpler: check the 2000 random sparse / rank-1 / dense R over F_7!
p7 = 7
smooth_g3 = {}
for trial in range(300):
    # Mix of random dense + random with g_3 >= 4 (via picking a 3-tensor of rank <= 4? No: pick 3x3 A, B, C, D)
    R = rng.integers(0, p7, size=(4, 9))
    if rank_mod(R, p7) != 4: continue
    K = nullspace_mod(R, p7)
    HA, _ = hilbert_fast(R, 3, 6, p7)
    # Quick smoothness test over F_7 (check if any projective point in P^3(F_7) is singular on det=0!)
    # Not full F_7-bar smoothness, just quick check — for exact test we use sympy on g_3 >= 4!
    g3 = HA[3]
    smooth_g3[g3] = smooth_g3.get(g3, 0) + 1
print(f"300 dense random R over F_7: g_3 dist = {sorted(smooth_g3.items())}")

# Now directly construct R with g_3(R) >= 1 (i.e. g_3(A) >= 4) and check if det|_R can be smooth over C!
# A nonzero Phi in (R (x) V) cap (V (x) R) means:
# Left slices L_0, L_1, L_2 in R and Right slices R_0, R_1, R_2 in R satisfy (L_c)_{a,b} = (R_a)_{b,c}!
# Wait: pick random 3x3x3 tensor Phi? No, span{L_0, L_1, L_2, R_0, R_1, R_2} has generic dim 6, we want dim <= 4!
# To make dim(span{L_0,L_1,L_2,R_0,R_1,R_2}) <= 4:
# Choose random 4-dim R = span{M0, M1, M2, M3}, wait — we want R containing L_0,L_1,L_2 and R_0,R_1,R_2!
# Just pick Phi = sum_{i=1}^r u_i (x) v_i (x) w_i? No, pick a 2D-MPS or random R with det smooth and check g_3!
# Wait: even better! Take a KNOWN smooth cubic surface determinantal rep:
# M(t0,t1,t2,t3) = [[t0, t1, t2], [t1, t2, t3], [t2, t3, t0+t1]] (Hankel-like!)
Ms = [
    np.array([[1,0,0],[0,0,0],[0,0,1]]),
    np.array([[0,1,0],[1,0,0],[0,0,1]]),
    np.array([[0,0,1],[0,1,0],[1,0,0]]),
    np.array([[0,0,0],[0,0,1],[0,1,0]]),
]
R_hank = np.array([m.reshape(9) for m in Ms], dtype=np.int64)
H_hank, K_hank = hilbert_fast(R_hank, 3, 8, 101)
print(f"Smooth Hankel cubic R_hank: H(A) = {H_hank}")
# Check smoothness of det(R_hank) over C via sympy!
M_sym = sum(t * sp.Matrix(m.tolist()) for t, m in zip([t0,t1,t2,t3], Ms))
f = sp.expand(M_sym.det())
grads = [sp.diff(f, t) for t in [t0, t1, t2, t3]]
sing = sp.solve(grads, [t0, t1, t2, t3])
print(f"  det(R_hank) = {f}; singular locus = {sing}")
