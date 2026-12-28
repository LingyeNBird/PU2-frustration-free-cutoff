import numpy as np
import time

t0 = time.time()
rng = np.random.default_rng(404)

# Super-fast d=4 2D periodic search: target FF at L=2,3,4,5,6 and FRUSTRATED at L=7 (or L=5 -> wait: d=3 already hits 5!)
# Why did our previous script check only 16 structured candidates? Because we rejected H.sum()>9 BEFORE sharing edges!
# Instead, construct H from a sparse 4-vertex digraph with 2-cycle, 3-cycle, 5-cycle (or build H first, then V from p2,p3,p5)!
# Even better: pick p2 (2x2), p3 (circulant len 3), p5 (circulant len 5) that REUSE H-edges!
# Specifically: pick H FIRST (6..8 edges on 4 vertices, having 2-, 3-, 5-cycles, e.g., 0->1->0, 0->2->1, 2->3->0 etc.),
# then enumerate ALL cyclic walks of length 2, 3, 5 in H, pick one of each + shift s3, s5 -> defines MINIMAL V!
# Check if V has no mutual self-loop with H, and check L=7!

def cyc_walks(H, L):
    d = len(H)
    adj = [np.where(H[a])[0].tolist() for a in range(d)]
    res = []
    def dfs(path):
        if len(path) == L:
            if H[path[-1], path[0]]:
                res.append(tuple(path))
            return
        for b in adj[path[-1]]:
            dfs(path + [b])
    for a in range(d):
        dfs([a])
    # Deduplicate up to cyclic shift
    seen = set()
    orbs = []
    for w in res:
        if w in seen: continue
        orbs.append(w)
        for sh in range(L):
            seen.add(w[sh:] + w[:sh])
    return orbs

def check_L_frust(orbs_arr, V, L):
    # orbs_arr: (m, L) int8. Return True iff NO L x L torus exists!
    m = len(orbs_arr)
    if m == 0: return True
    adj_any = np.zeros((m, m), dtype=bool)
    shifts = []
    for sh in range(L):
        R_sh = np.roll(orbs_arr, -sh, axis=1)
        compat = np.ones((m, m), dtype=bool)
        for c in range(L):
            compat &= V[np.ix_(orbs_arr[:, c], R_sh[:, c])]
        adj_any |= compat
        shifts.append(compat)
    # Fast check 1: shift-agnostic L-cycle! (Stronger & easier to prove in Lean!)
    M = adj_any.astype(np.int64)
    P = np.linalg.matrix_power(M, L)
    if np.trace(P) == 0:
        return "SHIFT_AGNOSTIC_FRUST"
    # Fast check 2: exact shift-tracked L-cycle!
    N = m * L
    if N > 900: return False
    T = np.zeros((N, N), dtype=np.int64)
    for sh in range(L):
        ii, jj = np.where(shifts[sh])
        for i, j in zip(ii, jj):
            for s in range(L):
                T[i * L + s, j * L + (s + sh) % L] = 1
    cur = np.eye(N, dtype=np.int64)
    base = T
    e = L
    while e > 0:
        if e & 1: cur = (cur @ base > 0).astype(np.int64)
        base = (base @ base > 0).astype(np.int64)
        e >>= 1
    if not np.any(np.diag(cur) > 0):
        return "EXACT_TORUS_FRUST"
    return False

hits = []
h_tried = 0
v_tried = 0
while time.time() - t0 < 22 and len(hits) < 3:
    # Random H on 4 vertices with 5..8 edges
    m_edges = int(rng.integers(5, 9))
    flat = np.zeros(16, dtype=bool)
    flat[rng.choice(16, size=m_edges, replace=False)] = True
    H = flat.reshape(4, 4)
    o2 = cyc_walks(H, 2)
    if not o2: continue
    o3 = cyc_walks(H, 3)
    if not o3: continue
    o5 = cyc_walks(H, 5)
    if not o5: continue
    o7 = cyc_walks(H, 7)
    if len(o7) > 90: continue
    h_tried += 1
    o7_arr = np.array(o7, dtype=np.int8)
    # Try 25 random triples (w2, w3, w5) + vertical shifts -> minimal V!
    for _ in range(25):
        w2a = o2[int(rng.integers(len(o2)))]
        w2b = o2[int(rng.integers(len(o2)))]
        s2 = int(rng.integers(2))
        w3 = o3[int(rng.integers(len(o3)))]
        s3 = int(rng.integers(3))
        w5 = o5[int(rng.integers(len(o5)))]
        s5 = int(rng.integers(5))
        V = np.zeros((4, 4), dtype=bool)
        # 2x2 torus from alternating rows w2a and rot(w2b, s2)
        for c in range(2):
            V[w2a[c], w2b[(c + s2) % 2]] = True
            V[w2b[(c + s2) % 2], w2a[c]] = True
        # 3x3 circulant from w3 with shift s3
        for c in range(3):
            V[w3[c], w3[(c + s3) % 3]] = True
        # 5x5 circulant from w5 with shift s5
        for c in range(5):
            V[w5[c], w5[(c + s5) % 5]] = True
        if np.any(np.diag(H) & np.diag(V)): continue
        v_tried += 1
        res = check_L_frust(o7_arr, V, 7)
        if res:
            hits.append((res, H.copy(), V.copy(), (w2a, w2b, s2), (w3, s3), (w5, s5), len(o7)))
            print(f"*** HIT d=4 2D PERIODIC CUTOFF = 7!! ({res}, |o7|={len(o7)}, H_edges={H.sum()}, V_edges={V.sum()}) ***")
            print("  H:", H.astype(int).tolist())
            print("  V:", V.astype(int).tolist())
            print("  L=2:", (w2a, w2b, s2), "L=3:", (w3, s3), "L=5:", (w5, s5))
            break

print(f"Done in {time.time()-t0:.2f}s: h_tried={h_tried}, v_tried={v_tried}, hits={len(hits)}")
