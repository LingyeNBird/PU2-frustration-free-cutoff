import numpy as np
import time

t0 = time.time()

# ==========================================================
# PART 1: d = 5 classical diagonal 2D periodic = 7 (`H7` graph structure!)
# ==========================================================
H_bits = [20, 26, 1, 17, 7]
V_bits = [30, 21, 3, 2, 8]
adjH = [[bool((H_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]
adjV = [[bool((V_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]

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
                path.append(v); dfs(path); path.pop()
    for s in range(5): dfs([s])
    return res

H7 = gen_cycles(adjH, 7)
# Build exact 260 x 260 boolean transition matrix M[i, j] = all(adjV[H7[i][c]][H7[j][c]] for c in range(7))
n = len(H7)
M = np.zeros((n, n), dtype=bool)
for i in range(n):
    ri = H7[i]
    for j in range(n):
        rj = H7[j]
        if all(adjV[ri[c]][rj[c]] for c in range(7)):
            M[i, j] = True

# Compute strongly connected components / iterative pruning of vertices with in-deg 0 or out-deg 0!
alive = np.ones(n, dtype=bool)
step = 0
while True:
    sub = M[np.ix_(alive, alive)]
    has_out = sub.any(axis=1)
    has_in = sub.any(axis=0)
    keep = has_out & has_in
    if keep.all():
        break
    idx = np.where(alive)[0]
    alive[idx[~keep]] = False
    step += 1
core_idx = np.where(alive)[0]
print(f"=== PART 1: d=5 periodic-7 H7 graph (n={n}) ===")
print(f"  After {step} pruning steps, surviving core size = {len(core_idx)} (edges = {M[np.ix_(alive, alive)].sum()})")
if len(core_idx) > 0:
    # Check M_core^k trace for k=1..10!
    Mc = M[np.ix_(alive, alive)].astype(int)
    P = Mc.copy()
    traces = []
    for k in range(1, 11):
        traces.append((k, int(np.trace(P))))
        P = (P @ Mc > 0).astype(int)
    print(f"  Core cycle traces k=1..10: {traces}")
    # Check orbits under cyclic shift of core vertices!
    core_rows = [H7[i] for i in core_idx]
    orbits = set()
    for r in core_rows:
        orbits.add(min(r[k:] + r[:k] for k in range(7)))
    print(f"  Core orbits (up to cyclic shift): {len(orbits)}")
    for orb in sorted(orbits):
        print("   ", orb)
    # Check shortest cycles / periods in core!
    # Also check if core is bipartite or 3-partite (mod 2 or mod 3)!
    # Compute BFS distances from each core vertex to check gcd of cycle lengths!
    from collections import deque
    c_n = len(core_idx)
    # Check 2-coloring and 3-coloring of core!
    for mod in [2, 3, 4, 5, 6]:
        col = [-1] * c_n
        ok = True
        for s in range(c_n):
            if col[s] != -1: continue
            col[s] = 0
            q = deque([s])
            while q and ok:
                u = q.popleft()
                for v in range(c_n):
                    if Mc[u, v]:
                        nc = (col[u] + 1) % mod
                        if col[v] == -1:
                            col[v] = nc; q.append(v)
                        elif col[v] != nc:
                            ok = False; break
        if ok:
            print(f"  WHOA!! CORE IS STRICTLY {mod}-CYCLIC (EVERY CYCLE HAS LENGTH DIVISIBLE BY {mod})!!")
    # Also check open FF of d=5 witness (is it open FF for ALL L? Check small periodic 2x2 or 3x3!)
    print("  Check 2x2 [[0,2],[1,1]]: H=", adjH[0][2], adjH[2][0], adjH[1][1], "V=", adjV[0][1], adjV[1][0], adjV[2][1], adjV[1][2])

# ==========================================================
# PART 2: Check Case 2A (alpha=e1, gamma=e2) over F_5 (w=1) — check if ANY (U, D) solves Eq2_rows02 & Eq3_rows01 & M20 & M10!
# ==========================================================
print("\n=== PART 2: Quick check of Case 2A (alpha=e1, gamma=e2) over F_5 ===")
# Remember from task-532:
#   b0*d0 + e0*g0 = 0
#   g1 = b0*d2 + e2*g0
#   d2 = b1*d0 + e0*g1
# Substitute g1 into d2: d2 = b1*d0 + e0*(b0*d2 + e2*g0) => (1 - b0*e0)*d2 = b1*d0 + e0*e2*g0!
# Let's sample random (b0,b1,b2,d0,d1,e0,e1,e2,f0,f1,f2,g0,g2,h0,h1,h2) satisfying those 3 eqs,
# Wait: better, inspect Case 2 directly via our EXACT 4x4 P_0, P_1, P_2 + K_0!
# Wait: earlier we proved for ANY dim S_2(Psi) = 4, T Psi = w Psi, dim G_3 = 4, dim G_4 = 3:
#   cFirst(z) bij <=> cLast(z) bij, AND det(L_z) proportional to det(R_z)!
# Let's check: among ALL sparse/structured (4, 4, 3, 1, 0) examples we can generate over F_7 (by sampling K = span{E01, E12, ...} or Hessenberg),
# how many have det(L_z) proportional to det(R_z)?!
p = 7
def inv_mod(a, p=p): return pow(int(a) % p, p - 2, p)
def rref_mod(M, p=p):
    M = np.array(M, dtype=int) % p
    m, n = M.shape; pivs = []; r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i, c] % p != 0: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * inv_mod(M[r, c], p)) % p
        for i in range(m):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c); r += 1
    return M, pivs
def nullspace_mod(M, p=p):
    R, pivs = rref_mod(M, p); m, n = R.shape; ps = set(pivs)
    free = [c for c in range(n) if c not in ps]; out = []
    for f in free:
        v = np.zeros(n, dtype=int); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-R[i, f]) % p
        out.append(v)
    return np.array(out, dtype=int) if out else np.zeros((0, n), dtype=int)

# Check if ANY 2x2-block symmetric-ish Case 2A exists over F_5 using random walk / Z3?
# Wait: let's check if z3 is installed on VM #2!
try:
    import z3
    print("z3 is installed on VM #2:", z3.get_version_string())
except ImportError:
    print("z3 not installed")
print(f"Done in {time.time()-t0:.2f}s")
