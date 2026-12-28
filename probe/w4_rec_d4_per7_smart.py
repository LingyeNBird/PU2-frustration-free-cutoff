import numpy as np
import time

t0 = time.time()
rng = np.random.default_rng(2027)

def has_per2d(H, V, L, max_rows=2000):
    d = len(H)
    rows = [[a] for a in range(d)]
    for _ in range(L - 1):
        rows = [r + [b] for r in rows for b in range(d) if H[r[-1], b]]
        if not rows or len(rows) > max_rows:
            return None if len(rows) > max_rows else False
    rows = [r for r in rows if H[r[-1], r[0]]]
    if not rows:
        return False
    seen = set()
    orbs = []
    for r in rows:
        t = tuple(r)
        if t in seen: continue
        orbs.append(r)
        for sh in range(L):
            seen.add(t[sh:] + t[:sh])
    m = len(orbs)
    if m > 250:
        return None
    R = np.array(orbs, dtype=np.int8)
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
    # Check trace of adj_any^L first
    M = adj_any.astype(np.int64)
    P = np.linalg.matrix_power(M, L)
    if np.trace(P) == 0:
        return False
    # Exact shift-tracked check
    N = m * L
    T = np.zeros((N, N), dtype=np.int64)
    for i in range(m):
        for j in range(m):
            for sh in shifts[i][j]:
                for s in range(L):
                    T[i * L + s, j * L + (s + sh) % L] = 1
    cur = np.eye(N, dtype=np.int64)
    base = T
    e = L
    while e > 0:
        if e & 1: cur = (cur @ base > 0).astype(np.int64)
        base = (base @ base > 0).astype(np.int64)
        e >>= 1
    return bool(np.any(np.diag(cur) > 0))

# Strategy: Start from a random sparse d=4 (H, V) (density 0.35..0.55) with NO mutual self-loops,
# filter super quickly on L=2, L=3, L=5 (all fast!), then test L=7!
hits_d4 = []
n2 = n3 = n5 = n7_try = 0
for trial in range(15000):
    if time.time() - t0 > 20: break
    pH = rng.uniform(0.32, 0.56)
    pV = rng.uniform(0.32, 0.56)
    H = rng.random((4, 4)) < pH
    V = rng.random((4, 4)) < pV
    for a in range(4):
        if H[a, a] and V[a, a]:
            if rng.random() < 0.5: H[a, a] = False
            else: V[a, a] = False
    if H.sum() < 4 or H.sum() > 9 or V.sum() < 4 or V.sum() > 10: continue
    if has_per2d(H, V, 2, 200) is not True: continue
    n2 += 1
    if has_per2d(H, V, 3, 200) is not True: continue
    n3 += 1
    if has_per2d(H, V, 5, 500) is not True: continue
    n5 += 1
    r7 = has_per2d(H, V, 7, 2500)
    if r7 is not None: n7_try += 1
    if r7 is False:
        # Also verify L=4 and L=6 (auto from L=2!) and check L=8,9,10,11!
        hits_d4.append((H.copy(), V.copy()))
        print(f"*** HIT d=4 2D PERIODIC CUTOFF = 7!! trial={trial}, H_sum={H.sum()}, V_sum={V.sum()} ***")
        print("  H:", H.astype(int).tolist())
        print("  V:", V.astype(int).tolist())
        if len(hits_d4) >= 3:
            break

print(f"d=4 stats: n2={n2}, n3={n3}, n5={n5}, n7_try={n7_try}, hits={len(hits_d4)} in {time.time()-t0:.2f}s")

# ALSO: Try d=4 with H having a 2-cycle + 3-cycle + 5-cycle? Wait: if H has 2-cycle + 3-cycle in SAME component,
# then H has 7-cycles, so we want V to forbid 7-cycles!
# What about d=6 -> L=11?! Quick 10s check for d=6: L=2,3,5,7 FF and L=11 frustrated?
#Wait: for L=11, max_rows is huge unless H is very sparse! Check d=6 with H_sum <= 11 first!
if not hits_d4:
    print("\nTrying d=4 with structured union of shared-edge p2, p3, p5 (H_sum <= 10, V_sum <= 10)...")
    t1 = time.time()
    checked = 0
    for trial in range(10000):
        if time.time() - t1 > 12: break
        # Fix p2 = [[0, 1], [1, 0]] or [[0, 1], [2, 3]]
        H = np.zeros((4, 4), dtype=bool)
        V = np.zeros((4, 4), dtype=bool)
        if rng.random() < 0.5:
            p2 = np.array([[0, 1], [1, 0]])
        else:
            p2 = np.array([[0, 1], [2, 2]])
        for r in range(2):
            for c in range(2):
                H[p2[r, c], p2[r, (c + 1) % 2]] = True
                V[p2[r, c], p2[(r + 1) % 2, c]] = True
        p3 = rng.integers(0, 4, size=3); s3 = int(rng.integers(1, 3))
        for i in range(3):
            H[p3[i], p3[(i + 1) % 3]] = True
            V[p3[i], p3[(i + s3) % 3]] = True
        p5 = rng.integers(0, 4, size=5); s5 = int(rng.integers(1, 5))
        for i in range(5):
            H[p5[i], p5[(i + 1) % 5]] = True
            V[p5[i], p5[(i + s5) % 5]] = True
        if np.any(np.diag(H) & np.diag(V)): continue
        if H.sum() > 9 or V.sum() > 10: continue
        checked += 1
        r7 = has_per2d(H, V, 7, 2500)
        if r7 is False:
            hits_d4.append((H.copy(), V.copy()))
            print(f"*** STRUCTURED HIT d=4 2D PERIODIC CUTOFF = 7!! H_sum={H.sum()}, V_sum={V.sum()} ***")
            print("  H:", H.astype(int).tolist())
            print("  V:", V.astype(int).tolist())
            print("  p2:", p2.tolist(), "p3:", (p3.tolist(), s3), "p5:", (p5.tolist(), s5))
            if len(hits_d4) >= 3: break
    print(f"Structured checked={checked}, hits={len(hits_d4)} in {time.time()-t1:.2f}s")
