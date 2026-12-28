import numpy as np
import sympy as sp
import time

t0 = time.time()

# ==========================================================
# PART 1: Dissect the 28-vertex core of d=5 periodic-7 (`H=[20,26,1,17,7], V=[30,21,3,2,8]`)
# ==========================================================
H_bits = [20, 26, 1, 17, 7]
V_bits = [30, 21, 3, 2, 8]
adjH = [[bool((H_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]
adjV = [[bool((V_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]

def gen_cycles(adj, L):
    res = []
    def dfs(path):
        if len(path) == L:
            if adj[path[-1]][path[0]]: res.append(tuple(path))
            return
        u = path[-1]
        for v in range(5):
            if adj[u][v]: path.append(v); dfs(path); path.pop()
    for s in range(5): dfs([s])
    return res

H7 = gen_cycles(adjH, 7)
n = len(H7)
M = np.zeros((n, n), dtype=bool)
for i in range(n):
    for j in range(n):
        if all(adjV[H7[i][c]][H7[j][c]] for c in range(7)):
            M[i, j] = True

# Inspect the 2 pruning steps!
alive = np.ones(n, dtype=bool)
for step in range(4):
    sub = M[np.ix_(alive, alive)]
    ho = sub.any(axis=1); hi = sub.any(axis=0)
    print(f"Step {step}: alive={alive.sum()}, no_out={(~ho).sum()}, no_in={(~hi).sum()}")
    idx = np.where(alive)[0]
    alive[idx[~(ho & hi)]] = False
core = np.where(alive)[0]
# Follow edges inside core!
print("Core transitions (first 4 orbits):")
idx_map = {v: i for i, v in enumerate(core)}
Mc = M[np.ix_(core, core)]
visited = set()
cycles = []
for s in range(len(core)):
    if s in visited: continue
    # Every vertex in core has outdeg = 1 (28 vertices, 28 edges!)
    cyc = []
    u = s
    while u not in visited:
        visited.add(u)
        cyc.append(H7[core[u]])
        nxt = np.where(Mc[u])[0]
        assert len(nxt) == 1
        u = nxt[0]
    cycles.append(cyc)
print(f"Core decomposes into {len(cycles)} directed cycles of lengths {[len(c) for c in cycles]}!")
for k, r in enumerate(cycles[0]):
    print(f"  step {k:2d}: {r}")

# WAIT A SECOND!! CHECK IF IT'S EVEN SIMPLER ON **COLUMNS** (`V7`) OR **LOCAL 1-ROW INVARIANTS**!!
# Look at step 0..3 of the 28-cycle above — notice the shift!!
# And check `V7` (columns) too!
V7 = gen_cycles(adjV, 7)
nv = len(V7)
Mv = np.zeros((nv, nv), dtype=bool)
for i in range(nv):
    for j in range(nv):
        if all(adjH[V7[i][r]][V7[j][r]] for r in range(7)):
            Mv[i, j] = True
av = np.ones(nv, dtype=bool)
for step in range(4):
    sub = Mv[np.ix_(av, av)]
    ho = sub.any(axis=1); hi = sub.any(axis=0)
    print(f"V-Step {step}: alive={av.sum()}, no_out={(~ho).sum()}, no_in={(~hi).sum()}")
    idx = np.where(av)[0]
    av[idx[~(ho & hi)]] = False
print(f"V7 surviving core size = {av.sum()}, edges = {Mv[np.ix_(av, av)].sum()}")

# ALSO CHECK: Is d=5 witness periodic FF on ALL L = 2, 3, 4, 5, 6 (we know 2, 3, 5 -> hence 4, 6 too!)?
# Check L=2,3,4,5,6 explicit periodic tilings!
for L, pat in [
    (2, [[0,2],[1,1]]),
    (3, [[1,3,4],[4,1,3],[3,4,1]]),
    (5, [[0,4,1,1,3],[1,3,0,4,1],[4,1,1,3,0],[3,0,4,1,1],[1,1,3,0,4]]),
]:
    okH = all(adjH[pat[r][c]][pat[r][(c+1)%L]] for r in range(L) for c in range(L))
    okV = all(adjV[pat[r][c]][pat[(r+1)%L][c]] for r in range(L) for c in range(L))
    print(f"  Verify {L}x{L} torus tiling: H={okH}, V={okV}")

# ==========================================================
# PART 2: Check WHY our d=5 7x7 core has NO 7-cycle — check the SIMPLE column/row invariant!
# Look at V: 4 -> ONLY 3, 3 -> ONLY 1!
# Look at H: 2 -> ONLY 0, 0 -> {2, 4}!
# Check `cnt_4(r) <= cnt_3(r+1) <= cnt_1(r+2)` etc.!
# ==========================================================
print("\n=== PART 2: Check simple 1-row/2-row invariants for d=5 7x7 ===")
# For every row in H7, check which rows have NO predecessor or NO successor in H7!
# Wait: EVEN BETTER! Since |H7| = 260, in Lean, can we prove `7x7` UNSAT via an **EXACT 1-STEP / 2-STEP**
# witness OR check the **2-coloring** of the 28-cycle?!
# Wait: why did 260 drop to 28 in JUST 2 steps?! Print how many died in step 0 (no out / no in) and step 1!

# ==========================================================
# PART 3: Quick check of Case 2A (Branch 4B) — check if ANY (U, D) solves Eq2 + Eq3 + M10 + M20!
# ==========================================================
# Look at Eq2[0, *] and Eq3[0, *] when b0*d0 + e0*g0 = 0!
# Wait: test numerically via scipy least_squares on the 14 complex variables of Case 2A (takes 1 second!)
from scipy.optimize import least_squares
def c2a_res(x):
    c = x[:14] + 1j * x[14:]
    b0, b1, b2, d0, d1, e0, e1, e2, f0, f1, f2, g0, g2, h0 = c
    # Solve exact linear constraints for h1, h2? Wait: keep h1, h2 as vars too (16 vars = 32 real!)
    return x

def c2a_res16(x):
    c = x[:16] + 1j * x[16:]
    b0, b1, b2, d0, d1, e0, e1, e2, f0, f1, f2, g0, g2, h0, h1, h2 = c
    # g1 = b0*d2 + e2*g0, d2 = b1*d0 + e0*g1 => keep d2, g1 explicit (18 complex = 36 real)
    return x

def c2a_res18(x, w=1.0+0j):
    c = x[:18] + 1j * x[18:]
    b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = c
    U = np.array([[h0/w**2, b0/w, g0/w], [h1/w**2, b1/w, g1/w], [h2/w**2, b2/w, g2/w]], dtype=complex)
    D = np.array([[f0/w**2, d0/w, e0/w], [f1/w**2, d1/w, e1/w], [f2/w**2, d2/w, e2/w]], dtype=complex)
    I3 = np.eye(3, dtype=complex)
    Eq2 = (b1*I3 - b0*D) @ D + (g1*I3 - g0*D) @ U + (h1/w)*I3 - (h0/w)*D
    Eq3 = (d2*I3 - d0*U) @ D + (e2*I3 - e0*U) @ U + (f2/w)*I3 - (f0/w)*U
    Eq1_minus_4 = (-(b2*I3 - b0*U) @ D - (g2*I3 - g0*U) @ U - (h2/w)*I3 + (h0/w)*U
                   + (d1*I3 - d0*D) @ D + (e1*I3 - e0*D) @ U + (f1/w)*I3 - (f0/w)*D)
    # Equations that must be 0:
    # M20/M10: b0*d0 + e0*g0, -b0*d2 - e2*g0 + g1*w, -b1*d0 + d2*w - e0*g1
    # Eq2 rows 0 and 2 (6 eqs), Eq3 rows 0 and 1 (6 eqs), Eq1_minus_4 row 0 (3 eqs) => 18 complex eqs in 18 complex vars!
    eqs = [
        b0*d0 + e0*g0,
        -b0*d2 - e2*g0 + g1*w,
        -b1*d0 + d2*w - e0*g1,
        *Eq2[0, :], *Eq2[2, :],
        *Eq3[0, :], *Eq3[1, :],
        *Eq1_minus_4[0, :],
    ]
    # Also enforce det([[d0,e0],[b0,g0]]) != 0 (since det(rho_0) = c0 * w * det([[d0,e0],[b0,g0]]) != 0!!)
    det2 = d0*g0 - e0*b0
    res = [max(0.0, 0.3 - abs(det2))]
    for e in eqs:
        res.append(e.real); res.append(e.imag)
    return np.array(res, dtype=float)

def nullspace_c(A, tol=1e-7):
    U, s, Vh = np.linalg.svd(A, full_matrices=True)
    return Vh[int(np.sum(s > tol)):].conj()

def chain_dims_c(R_rows, maxL=6, tol=1e-5):
    G = nullspace_c(R_rows, tol)
    dims = [3, len(G)]; Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L-1]; g = len(prev)
        if g == 0: Gs[L] = np.zeros((0, 3**L), dtype=complex); dims.append(0); continue
        prev_r = prev.reshape(g, 3**(L-2), 3)
        E = np.vstack([np.einsum('isa,ab->sib', prev_r, r.reshape(3,3)).reshape(3**(L-2), g*3) for r in R_rows])
        ns = nullspace_c(E, tol)
        if len(ns) == 0: Gs[L] = np.zeros((0, 3**L), dtype=complex); dims.append(0)
        else:
            Q, _ = np.linalg.qr(np.einsum('nib,ij->njb', ns.reshape(len(ns), g, 3), prev).reshape(len(ns), 3**L).T)
            Gs[L] = Q.T; dims.append(len(ns))
    return dims, Gs

print("\n=== PART 3: Solve Case 2A 18x18 system (det(rho_0) != 0) ===")
rng = np.random.default_rng(7)
for label, w in [("w=1", 1.0+0j), ("w=w5", np.exp(2j*np.pi/5))]:
    dims_seen = {}
    for t in range(15):
        x0 = rng.standard_normal(36) * 0.7
        sol = least_squares(c2a_res18, x0, args=(w,), method='trf', max_nfev=200)
        if sol.cost < 1e-10:
            c = sol.x[:18] + 1j * sol.x[18:]
            b0, b1, b2, d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2 = c
            M33 = np.array([[w**2, f0, h0], [0, f1, h1], [0, f2, h2]], dtype=complex)
            M31 = np.array([[0, d0, b0], [w, d1, b1], [0, d2, b2]], dtype=complex)
            M32 = np.array([[0, e0, g0], [0, e1, g1], [w, e2, g2]], dtype=complex)
            M30 = np.array([[0, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=complex)
            K = np.vstack([M33.ravel(), M31.ravel(), M32.ravel(), M30.ravel()])
            R_rows = nullspace_c(K)
            dims, _ = chain_dims_c(R_rows, maxL=6)
            dims_seen[tuple(dims)] = dims_seen.get(tuple(dims), 0) + 1
    print(f"  Case 2A ({label}): solved dims = {dims_seen}")

print(f"Done in {time.time()-t0:.2f}s")
