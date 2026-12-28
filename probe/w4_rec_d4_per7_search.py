import numpy as np
import time

t0 = time.time()
rng = np.random.default_rng(777)

# Fast check for 2D periodic tiling on L x L torus using circulant / periodic witnesses for small L,
# and exact row-orbit transfer graph for frustration at L = 7 (for d = 4)!
def has_periodic_2d_exact(H, V, L, max_rows=3000):
    d = len(H)
    # Generate cyclic rows of length L
    rows = [[a] for a in range(d)]
    for _ in range(L - 1):
        rows = [r + [b] for r in rows for b in range(d) if H[r[-1], b]]
        if not rows or len(rows) > max_rows:
            return None if len(rows) > max_rows else False
    rows = [r for r in rows if H[r[-1], r[0]]]
    if not rows:
        return False
    # Deduplicate up to cyclic shift!
    seen = set()
    orbs = []
    for r in rows:
        t = tuple(r)
        if t in seen: continue
        orbs.append(r)
        for sh in range(L):
            seen.add(t[sh:] + t[:sh])
    m = len(orbs)
    if m > 400:
        return None
    R = np.array(orbs, dtype=np.int8)
    # Build m x m orbit adjacency with shift tracking (actually just track (orb, shift) or check trace of transfer matrix!)
    # Careful! On a torus, row 0 -> row 1 -> ... -> row L-1 -> row 0 MUST close with NET SHIFT 0 mod L!
    # Wait: if ANY shift closes in L steps, DOES a net shift s != 0 also give a valid torus?
    # NO!! A valid L x L torus needs total horizontal shift = 0 (mod L)!
    # Wait: if orb i -> orb j with shift sh, we need a walk of length L in the (m * L)-state graph!
    # Even better: check if ANY shift works on the orbit graph first (sufficient for frustration: if no L-cycle even IGNORING shift, definitely NO L x L torus!!).
    # For small m <= 120, build the (m * L) x (m * L) exact shift-tracked matrix OR check shift-agnostic first!
    adj_any = np.zeros((m, m), dtype=bool)
    shifts = [[[] for _ in range(m)] for _ in range(m)]
    for sh in range(L):
        R_sh = np.roll(R, -sh, axis=1)
        compat = np.ones((m, m), dtype=bool)
        for c in range(L):
            compat &= V[np.ix_(R[:, c], R_sh[:, c])]
        adj_any |= compat
        ii, jj = np.where(compat)
        for i, j in zip(ii, jj):
            shifts[i][j].append(sh)
    # Quick necessary condition: trace of adj_any^L > 0
    M = adj_any.astype(np.int64)
    P = np.linalg.matrix_power(M, L)
    if np.trace(P) == 0:
        return False
    # Exact shift-tracked check on (orb, total_shift):
    N = m * L
    T = np.zeros((N, N), dtype=np.uint8)
    for i in range(m):
        for j in range(m):
            for sh in shifts[i][j]:
                for s in range(L):
                    T[i * L + s, j * L + (s + sh) % L] = 1
    # Boolean matrix power T^L (use int64 with capping > 0)
    cur = np.eye(N, dtype=np.int64)
    base = T.astype(np.int64)
    e = L
    while e > 0:
        if e & 1:
            cur = (cur @ base > 0).astype(np.int64)
        base = (base @ base > 0).astype(np.int64)
        e >>= 1
    return bool(np.any(np.diag(cur) > 0))

# Search d = 4 for:
#   - 2D periodic FF at L = 2, 3, 5 (which automatically gives L = 2, 3, 4, 5, 6 and ALL open L!)
#   - 2D periodic FRUSTRATED at L = 7!
# Wait: embed a 2x2 torus (or circulant mod 2), a 3x3 torus (circulant mod 3), AND a 5x5 torus (circulant mod 5) on d = 4!
# Check how easy it is: pick 3 small periodic patterns on Fin 4!
#   - L=2: [[0, 1], [1, 0]] (edges H: 0->1, 1->0; V: 0->1, 1->0) -> wait: that's also a 2x2 open tiling for ALL L!
#   - L=3: circulant [a, b, c] with step 1: H edges a->b->c->a, V edges a->b->c->a (or step 2: V edges a->c->b->a)!
#   - L=5: circulant [p0, p1, p2, p3, p4] with step s in {1,2,3,4}: H edges p_i -> p_{i+1}, V edges p_i -> p_{i+s}!
#   If we just take the UNION of H-edges and V-edges from a random L=2, L=3, L=5 pattern on d=4 (plus maybe 0-2 extra edges),
#   L=2, 3, 4, 5, 6 and ALL 2D open L are AUTOMATICALLY FF!! Then just check if L=7 is FRUSTRATED!!
hits = []
checked = 0
for trial in range(5000):
    if time.time() - t0 > 22:
        break
    H = np.zeros((4, 4), dtype=bool)
    V = np.zeros((4, 4), dtype=bool)
    # 1) L=2 pattern: random 2x2 block of colors in 0..3 (not constant)
    p2 = rng.integers(0, 4, size=(2, 2))
    if np.all(p2 == p2[0, 0]): continue
    for r in range(2):
        for c in range(2):
            H[p2[r, c], p2[r, (c + 1) % 2]] = True
            V[p2[r, c], V_dst := p2[(r + 1) % 2, c]] = True
    # 2) L=3 circulant pattern
    p3 = rng.integers(0, 4, size=3)
    if len(set(p3)) == 1: continue
    s3 = int(rng.integers(0, 3))
    for i in range(3):
        H[p3[i], p3[(i + 1) % 3]] = True
        V[p3[i], p3[(i + s3) % 3]] = True
    # 3) L=5 circulant pattern
    p5 = rng.integers(0, 4, size=5)
    if len(set(p5)) == 1: continue
    s5 = int(rng.integers(0, 5))
    for i in range(5):
        H[p5[i], p5[(i + 1) % 5]] = True
        V[p5[i], p5[(i + s5) % 5]] = True
    # Reject if any self-loop in BOTH H and V
    if np.any(np.diag(H) & np.diag(V)):
        continue
    # Reject if too dense (too many length-7 rows)
    if H.sum() > 8 or V.sum() > 8:
        continue
    checked += 1
    res7 = has_periodic_2d_exact(H, V, 7, max_rows=2000)
    if res7 is False:
        hits.append((H.copy(), V.copy(), p2.copy(), (p3.copy(), s3), (p5.copy(), s5)))
        print(f"*** HIT d=4 2D PERIODIC CUTOFF = 7!! (trial {trial}, H_edges={H.sum()}, V_edges={V.sum()}) ***")
        print("  H:", H.astype(int).tolist())
        print("  V:", V.astype(int).tolist())
        print("  p2:", p2.tolist(), "p3:", (p3.tolist(), s3), "p5:", (p5.tolist(), s5))
        if len(hits) >= 3:
            break

print(f"Checked {checked} candidates in {time.time()-t0:.2f}s, hits={len(hits)}")
