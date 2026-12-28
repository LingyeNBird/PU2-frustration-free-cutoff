import numpy as np
import sympy as sp
import time

t0 = time.time()

# PART 1: EXACT ALGEBRAIC CHECK OF OUR CANONICAL BRANCH 4B PERIODIC-5 SYSTEM!
# Wait: Earlier we derived:
#   1) Psi(a, b, c, d, e) = v(b, c)^T P_a v(d, e)  where V = [v(b,c)] is 4 x 9 (rank 4, rowspace = K),
#      P_0, P_1, P_2 are 4 x 4 with P_0 invertible, and T Psi = w Psi (w^5 = 1).
#   2) rho_a = w^{-2} (P_0^T)^{-1} P_a  (4 x 4 matrices!)
#   3) WAIT A SECOND!! CHECK THIS EXACT IDENTITY ON (P_0, P_1, P_2) FOR A KNOWN BOND-DIM-2 CYCLIC MPS FIRST!
#      Take random 2x2 matrices A_0, A_1, A_2 over F_11, form Psi(a,b,c,d,e) = Tr(A_a A_b A_c A_d A_e).
#      Verify our formulas:
#        - V (4x9), P_0, P_1, P_2 (4x4),
#        - rho_a = w^{-2} (P_0^T)^{-1} P_a,
#        - row_0(rho_0) = (w,0,0,0), row_0(rho_1) = (0,1,0,0), row_0(rho_2) = (0,0,1,0)
#      AND check what happens to P_0, P_1, P_2 when we DEFORM a bond-dim-2 MPS to try to get g_4 = 3!

p = 11
def inv_mod(a): return pow(int(a) % p, p - 2, p)

def rref_mod(M):
    M = np.array(M, dtype=int) % p
    m, n = M.shape
    pivs = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i, c] % p != 0:
                piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * inv_mod(M[r, c])) % p
        for i in range(m):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c); r += 1
    return M, pivs

def nullspace_mod(M):
    R, pivs = rref_mod(M)
    m, n = R.shape
    ps = set(pivs)
    free = [c for c in range(n) if c not in ps]
    out = []
    for f in free:
        v = np.zeros(n, dtype=int); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-R[i, f]) % p
        out.append(v)
    return np.array(out, dtype=int) if out else np.zeros((0, n), dtype=int)

def rank_mod(M): return len(rref_mod(M)[1])

# PART 1A: Exact test of our `dim W = 2` algebraic equations in SymPy!
# Remember in our canonical basis with dim W = 2:
#   row_0(R0) = (w, 0, 0, 0)
#   row_0(R1) = (0, 1, 0, 0)
#   row_0(R2) = (0, 0, 1, 0)
#   col_3(Ra) = (0, alpha_a, 0, c_a)^T
#   M_{0, 3} = alpha \otimes e_1 in K
#   M_{2, 3} = alpha \otimes beta in K  where beta_b = R_b[2, 1]
# Let's check BOTH beta = 0 AND beta != 0 over F_11 / F_7?
# WAIT A SECOND!!
# Look at M_{0, 3} = alpha \otimes e_1!
# Remember M_{0, 0}, M_{0, 1}, M_{0, 2}, M_{0, 3} is a BASIS of K (dim 4), with:
#   M_{0, 0}(:, 0) = [w^2, 0, 0]
#   M_{0, 1}(:, 0) = [0, w, 0]
#   M_{0, 2}(:, 0) = [0, 0, w]
#   M_{0, 3}(:, 0) = [0, 0, 0]
# Wait: what about M_{2, 3} = alpha \otimes beta?!
# If beta_0 = 0, then M_{2, 3}(:, 0) = 0 -> M_{2, 3} is a multiple of M_{0, 3} = alpha \otimes e_1 -> beta_2 = 0!
# What if beta_0 != 0?! Then M_{2, 3} = alpha \otimes beta has column 0 = beta_0 * alpha!
# So: M_{2, 3} = (beta_0 * alpha_0 / w^2) M_{0, 0} + (beta_0 * alpha_1 / w) M_{0, 1} + (beta_0 * alpha_2 / w) M_{0, 2} + mu * M_{0, 3}!!
# LOOK AT COLUMN b = 2 OF THAT EQUATION (for EVERY a = 0, 1, 2):
#   beta_2 * alpha_a = (beta_0/w^2)*alpha_0*R_a[2,0] + (beta_0/w)*alpha_1*R_a[2,1] + (beta_0/w)*alpha_2*R_a[2,2]  (since M_{0,3}(a,2) = 0!!)
# That's a LINEAR relation among the 3 rows of the 3x3 matrix [R_a[2, j]]_{a=0..2, j=0..2}!
# WAIT A SECOND!!
# REMEMBER `R_a[2, 3] = 0` for all a!
# Let's check for ALL small F_3 / F_5 examples of `K = span{M_{0,0}, M_{0,1}, M_{0,2}, alpha \otimes e_1}`
# whether ANY has g_3 = 4, g_4 = 3, per5 > 0, AND s_2 = 4!
# Even better: check ALL (4, 4, 3, g_5, 0) in F_7 by inspecting the 13 examples we ALREADY FOUND in w4_rec_branch4b_deep.py!!
# Wait: let's inspect WHAT `dim K = 4, g_3 = 4, g_4 = 3` LOOKS LIKE IN GENERAL (without even assuming per5!)
# Specifically: does EVERY (4, 4, 3, 1, 0) or (4, 4, 3, 2, 0) have a RANK-1 relation, or nilpotent something, or what?

# Let's also check PART 2: d = 5 classical diagonal 2D periodic = 7 witness!
# H = [20, 26, 1, 17, 7], V = [30, 21, 3, 2, 8]
H_bits = [20, 26, 1, 17, 7]
V_bits = [30, 21, 3, 2, 8]
adjH = [[bool((H_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]
adjV = [[bool((V_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]
print("=== d=5 periodic-7 witness structure ===")
for a in range(5):
    print(f"  H: {a} -> {[b for b in range(5) if adjH[a][b]]}   |   V: {a} -> {[b for b in range(5) if adjV[a][b]]}")

# Check row transitions and LP / discharging weights on 7x7 torus!
# Wait: remember how clean our d=3 5x5 proof was:
#   cnt_2(r) = cnt_0(r+1), cnt_2 <= cnt_1 <= 2, no adjacent heavy rows -> 0 <= 2(+1) + 3(-1) = -1!
# Let's see ALL allowed length-7 horizontal cycles (260 of them!) and classify their symbol counts (c0, c1, c2, c3, c4)
# AND check vertical transitions between symbol counts!
def gen_cycles(adj, L):
    res = []
    def dfs(path):
        if len(path) == L:
            if adj[path[-1]][path[0]]:
                res.append(tuple(path))
            return
        u = path[-1]
        for v in range(5):
            if adj[u][v]:
                path.append(v)
                dfs(path)
                path.pop()
    for s in range(5):
        dfs([s])
    return res

H7 = gen_cycles(adjH, 7)
V7 = gen_cycles(adjV, 7)
print(f"H-cycles(7)={len(H7)}, V-cycles(7)={len(V7)}")
# Unique count profiles (c0, c1, c2, c3, c4) of H7 and V7!
from collections import Counter
h_profs = Counter(tuple(c.count(i) for i in range(5)) for c in H7)
v_profs = Counter(tuple(c.count(i) for i in range(5)) for c in V7)
print("H7 count profiles:", sorted(h_profs.keys()))
print("V7 count profiles:", sorted(v_profs.keys()))

# Check if there is a PURE LINEAR INEQUALITY w . count(row) <= 0 vs w . count(col) > 0?!
# i.e. convex hull of H7 count profiles disjoint from convex hull of V7 count profiles?
from scipy.optimize import linprog
Hp = np.array(sorted(h_profs.keys()), dtype=float)
Vp = np.array(sorted(v_profs.keys()), dtype=float)
# Find w in R^5, t in R such that Hp @ w <= t - 1 and Vp @ w >= t + 1 (or sum over rows vs cols!)
# Actually sum_{r} count(row r) = sum_{c} count(col c), so total count vector is in 7*conv(Hp) AND 7*conv(Vp)!
# Test if conv(Hp) and conv(Vp) are disjoint (separating hyperplane w . p <= -1 for p in Hp, w . q >= 1 for q in Vp)!
A_ub = np.vstack([
    np.hstack([Hp, -np.ones((len(Hp), 1))]),
    np.hstack([-Vp, np.ones((len(Vp), 1))])
])
b_ub = -np.ones(len(Hp) + len(Vp))
res_lp = linprog(np.zeros(6), A_ub=A_ub, b_ub=b_ub, bounds=(-10, 10))
print("Pure count-profile separating hyperplane exists?", res_lp.success)
if res_lp.success:
    w_sep = res_lp.x[:5]
    t_sep = res_lp.x[5]
    print("  w =", np.round(w_sep, 4), "t =", round(t_sep, 4))
    print("  max H7 w.p =", np.max(Hp @ w_sep), "min V7 w.q =", np.min(Vp @ w_sep))

# Also check 2-row compatibility graph on H7 (Wait: even better, check vertical count transitions!)
# In adjV:
#   0 -> {1, 2, 3, 4}
#   1 -> {0, 2, 4}
#   2 -> {0, 1}
#   3 -> {1}
#   4 -> {3}
# WHOA!! LOOK AT V:
#   4 -> ONLY 3!!
#   3 -> ONLY 1!!
#   AND WHO CAN GO TO 3? ONLY 0 and 4!
#   AND WHO CAN GO TO 4? ONLY 0 and 1!
#   AND LOOK AT H:
#   2 -> ONLY 0!!
#   4 -> {0, 1, 2}
#   3 -> {0, 4}
#   0 -> {2, 4}  (WHOA!! 0 ONLY goes to 2 or 4 in H!!)
#   1 -> {1, 3, 4}
# STOP EVERYTHING!! LOOK AT THAT H & V STRUCTURE!!
# Check row-level transition graph of H7 profiles under V!
print(f"Done in {time.time()-t0:.2f}s")
