import numpy as np
from scipy.optimize import least_squares
import time

t0 = time.time()
rng = np.random.default_rng(2026)

# Check 1: Does Case 2A (alpha=e1, gamma=e2) with w=1 or w=e^{2pi i/5} EVER admit
# an invertible 4x4 matrix B with B @ R0 = w^{-2} * B.T AND B @ Ra = w^{-2} * Pa
# wait: remember P_a(v, u) = <[e_a x v x u], Psi> satisfies:
#   P_0(v, u) = B^T(v, u) => B = P_0^T, and R_a = w^{-2} * B^{-1} * P_a!
# Wait: what is the FULL cyclic-shift condition on (R_0, R_1, R_2) and B?!
# Let's check:
#   1) R_a is 4x4 matrix of right-mult by e_a on A_2 in basis (b3, b1, b2, b0)
#   2) B is 4x4 invertible matrix B_{ij} = P_0(b_j, b_i) = <[e_0 x b_j x b_i], Psi>
#      Wait: B @ R_0 = w^{-2} * B^T  (from cFirst(e0) vs cLast(e0)!)
#   3) Even stronger! Check the cyclic-shift condition on ALL 3^5 = 243 entries of Psi!
#      Given R_0, R_1, R_2, remember for any (a,b,c,d,e):
#        f_3(u) = [e_0^3 x u] is surjective onto A_5, and in fact we know Psi(0,0,0,d,e) = e_3^T M(d,e)!
#      Wait: Psi(a,b,c,d,e) = <[e_a x e_b x e_c x e_d x e_e], Psi>
#                           = P_a([e_b x e_c], [e_d x e_e])
#                           = w^2 * ([e_b x e_c])^T * B * R_a * ([e_d x e_e])!
#      Look at the 4x4 matrix P_0 = w^2 * B * R_0 = B^T, and:
#        - Spectrum of w^2 * R_0 must be closed under lam -> lam^{-1}!
#        - Wait: row_3(R_0) = (0, 0, 0, w)!
#          So w is an eigenvalue of R_0 => w^2 * w = w^3 is an eigenvalue of w^2 * R_0
#          => w^{-3} = w^2 is ALSO an eigenvalue of w^2 * R_0
#          => 1 is ALSO an eigenvalue of R_0!!
#          WHOA!! CHECK THAT!!
#          If B @ R_0 = w^{-2} * B^T, then R_0^T = w^{-2} * B^{-1} * B^T? Wait:
#            B R_0 = w^{-2} B^T  =>  R_0^T B^T = w^{-2} B  =>  R_0^T (w^2 B R_0) = w^{-2} B
#            => R_0^T B R_0 = w^{-4} B = w B  (since w^5 = 1)!!
#            => B^{-1} R_0^T B = w * R_0^{-1}!!
#          SO THE EIGENVALUES OF R_0 ARE CLOSED UNDER lam -> w / lam!!
#          Since row_3(R_0) = (0, 0, 0, w), lam = w IS an eigenvalue of R_0!
#          Therefore w / w = 1 MUST ALSO BE AN EIGENVALUE OF R_0!!
#          AND since R_0 is block upper-triangular with bottom-right entry w,
#          THE TOP-LEFT 3x3 BLOCK OF R_0 MUST HAVE EIGENVALUE 1!!
#          Wait: check if 1 is an eigenvalue of R_0[:3,:3] in our Case 2A / 2B1 solutions!

print("=== Check 1: Algebraic eigenvalue law B^{-1} R_0^T B = w R_0^{-1} ===")
# Verify numerically with a random 4x4 invertible B and R_0 = w^{-2} B^{-1} B^T!
for k in range(5):
    w = np.exp(2j * np.pi * k / 5)
    B = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
    R0 = (w**(-2)) * np.linalg.inv(B) @ B.T
    lhs = np.linalg.inv(B) @ R0.T @ B
    rhs = w * np.linalg.inv(R0)
    err = np.linalg.norm(lhs - rhs)
    evals = np.linalg.eigvals(R0)
    paired = sorted([min(abs(ev - w / ev2) for ev2 in evals) for ev in evals])
    print(f"  k={k}: ||B^-1 R0^T B - w R0^-1|| = {err:.2e}, max pair err = {max(paired):.2e}")

# Check 2: Test if ANY rank-5 (dim K = 4) qutrit interaction can be periodic FF at L=2,3,4,5
# and periodic FRUSTRATED at L=6 or L=7!
def nullspace(A, tol=1e-8):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    return Vh[int(np.sum(s > tol)):].conj()

def per_dim(R_rows, L, tol=1e-7):
    # Build constraint matrix for periodic ring of length L on d=3 (3^L vars)
    # Use sparse / compact row stacking for L <= 6 (3^6 = 729)
    n = 3**L
    # Faster: project iteratively! Start with all vectors in C^{3^L}, intersect with bond constraints!
    # For L <= 6, 3^L <= 729, exact SVD on (5*3^(L-2)) x 3^L is too big if stacked all at once,
    # so intersect bond by bond!
    r = len(R_rows) # 5
    # Start with bond (0,1): K has dim 4, so space has dim 4 * 3^(L-2)
    K = nullspace(R_rows, tol) # (4, 9)
    if len(K) == 0:
        return 0
    # Wait: just compute Gram matrix H = sum_i h_{i, i+1} (size 3^L x 3^L, Herm PSD) and count evals < tol!
    h = R_rows.conj().T @ R_rows # 9 x 9 PSD
    H = np.zeros((n, n), dtype=complex)
    idx = np.arange(n)
    digits = [(idx // (3**(L - 1 - p))) % 3 for p in range(L)]
    for p in range(L):
        q = (p + 1) % L
        # Apply h on sites (p, q)
        # Reshape H view or loop over 9x9 entries of h!
        # Vectorized: for each (a,b) in 0..8 and (c,d) in 0..8 where h[ab,cd] != 0:
        # Actually reshape as tensor!
        pass
    # Tensor approach: build H_mat by applying h on each bond to identity? Even faster:
    # For L=5 (243) and L=6 (729), build dense H in 5ms using einsum/reshape!
    H_t = np.zeros((3,)*L + (3,)*L, dtype=complex)
    h4 = h.reshape(3, 3, 3, 3)
    # Wait: for L=6, 729x729 is 531k complex floats = 8 MB!
    # Let's just loop p=0..L-1 using transpose + kron with eye(3^(L-2))!
    eye_rest = np.eye(3**(L-2), dtype=complex)
    H0 = np.kron(h, eye_rest) # bond (0, 1)
    # Cyclic shift permutation matrix P on C^{3^L}:
    # s -> (s1, s2, ..., s_{L-1}, s0)
    perm = np.zeros(n, dtype=int)
    for s in range(n):
        s0 = s // (3**(L-1))
        perm[s] = (s % (3**(L-1))) * 3 + s0
    H = H0.copy()
    cur = H0
    for _ in range(1, L):
        cur = cur[np.ix_(perm, perm)]
        H += cur
    evals = np.linalg.eigvalsh(H)
    return int(np.sum(evals < tol))

print("\n=== Check 2: Quick test of rank-5 periodic spectrum (L=2,3,4,5,6) ===")
# Test hQutritRank4Cyc(q) + 1 random extra relation (rank 5), for q = exp(2pi i / 5) and exp(2pi i / 7)!
for k in [5, 7]:
    q = np.exp(2j * np.pi / k)
    r0 = np.zeros(9, dtype=complex); r0[0]=2; r0[2]=np.conj(q); r0[6]=1
    r1 = np.zeros(9, dtype=complex); r1[0]=1; r1[4]=1; r1[6]=1
    r2 = np.zeros(9, dtype=complex); r2[5]=1; r2[7]=-1
    r3 = np.zeros(9, dtype=complex); r3[8]=1
    base = np.vstack([r0, r1, r2, r3])
    # Check base first!
    pdims = [per_dim(base, L) for L in [2, 3, 4, 5, 6]]
    print(f"  Rank-4 base q=zeta_{k}: per_dims(2..6) = {pdims}")
    # Check if ANY 1-dim extra relation preserves L=2,3,4,5!
    # Wait: compute S_2(G_L^per) for L=2,3,4,5!
    # Actually just test 30 random sparse extra relations
    hits = []
    for _ in range(30):
        extra = rng.choice([-1, 0, 0, 0, 1], size=9).astype(complex)
        if np.linalg.norm(extra) == 0: continue
        R5 = np.vstack([base, extra])
        if np.linalg.matrix_rank(R5) < 5: continue
        d5 = per_dim(R5, 5)
        if d5 > 0:
            ds = [per_dim(R5, L) for L in [2, 3, 4, 5, 6]]
            hits.append(ds)
    print(f"  Rank-5 sparse extensions (hits with per5>0): {hits[:10]}")

print(f"Done in {time.time()-t0:.2f}s")
