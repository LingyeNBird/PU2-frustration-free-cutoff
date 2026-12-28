import numpy as np
import time

t0 = time.time()
# Quick check of available SAT/SMT packages + fast 2D small-d probes!
for mod in ["pysat", "z3", "ortools", "scipy"]:
    try:
        __import__(mod)
        print(f"available: {mod}")
    except ImportError:
        pass

# Fast 2D open tiling checker (backtracking with row-transfer bitsets) for small d, L!
def has_open_tiling(H, V, L):
    # H, V are d x d boolean arrays (H[a,b] = right neighbor allowed, V[a,b] = down neighbor allowed)
    d = len(H)
    # Generate all valid rows of length L
    rows = [[a] for a in range(d)]
    for _ in range(L - 1):
        rows = [r + [b] for r in rows for b in range(d) if H[r[-1], b]]
        if not rows or len(rows) > 4000:
            break
    if not rows:
        return False
    if len(rows) > 4000:
        return None  # too many rows to enumerate
    R = np.array(rows, dtype=np.int8)
    n = len(R)
    # Compatibility matrix C[i, j] = all_c V[R[i,c], R[j,c]]
    # Vectorized via chunking if needed
    # Use DP: reachable rows after k steps!
    reach = np.ones(n, dtype=bool)
    # Precompute bitmask? For small n, compute step-by-step using V lookup!
    # Even faster: for each column c, V_c[i, j] = V[R[i,c], R[j,c]]
    compat = np.ones((n, n), dtype=bool)
    for c in range(L):
        compat &= V[np.ix_(R[:, c], R[:, c])]
    for _ in range(L - 1):
        reach = (reach @ compat) > 0
        if not np.any(reach):
            return False
    return True

# Probe 1: Can d=3 classical diagonal 2D open beat 1D open (= 4), i.e., FF at L=4 and frustrated at L=5?!
# Notice in 2D open: if H or V has a 1-cycle (self-loop on same color for both H and V), infinite FF!
# Even a 2-cycle in H and V that aligns -> infinite FF.
# Try structured / random sparse d=3 pairs (H, V) with NO simultaneous self-loop!
rng = np.random.default_rng(2026)
best_d3 = 0
hits_d3 = []
for trial in range(4000):
    # Random density between 0.3 and 0.65
    pH = rng.uniform(0.3, 0.7)
    pV = rng.uniform(0.3, 0.7)
    H = rng.random((3, 3)) < pH
    V = rng.random((3, 3)) < pV
    # Require no self-loop in H & V simultaneously
    for a in range(3):
        if H[a, a] and V[a, a]:
            if rng.random() < 0.5: H[a, a] = False
            else: V[a, a] = False
    if not np.any(H) or not np.any(V): continue
    # Quick check: L=4 must be True, L=5 False (or higher)!
    r4 = has_open_tiling(H, V, 4)
    if r4 is not True: continue
    r5 = has_open_tiling(H, V, 5)
    if r5 is False:
        hits_d3.append((5, H.copy(), V.copy()))
        best_d3 = max(best_d3, 5)
        if len(hits_d3) >= 3:
            break
    elif r5 is True:
        r6 = has_open_tiling(H, V, 6)
        if r6 is False:
            hits_d3.append((6, H.copy(), V.copy()))
            best_d3 = max(best_d3, 6)
            break

print(f"\nProbe 1 (d=3 2D open >= 5): best={best_d3}, hits={len(hits_d3)} in {time.time()-t0:.2f}s")
for Lf, H, V in hits_d3[:2]:
    print(f"  d=3 2D open cutoff = {Lf}!")
    print("  H:", H.astype(int).tolist())
    print("  V:", V.astype(int).tolist())

# Probe 2: Can d=4 classical diagonal 2D open beat 2*4 - 3 = 5 (i.e. >= 6, FF at 5, frust at 6 or higher)?!
t1 = time.time()
best_d4 = 0
hits_d4 = []
for trial in range(4000):
    pH = rng.uniform(0.25, 0.5)
    pV = rng.uniform(0.25, 0.5)
    H = rng.random((4, 4)) < pH
    V = rng.random((4, 4)) < pV
    for a in range(4):
        if H[a, a] and V[a, a]:
            H[a, a] = False
    r5 = has_open_tiling(H, V, 5)
    if r5 is not True: continue
    r6 = has_open_tiling(H, V, 6)
    if r6 is False:
        hits_d4.append((6, H.copy(), V.copy()))
        best_d4 = max(best_d4, 6)
        if len(hits_d4) >= 2: break
    elif r6 is True:
        r7 = has_open_tiling(H, V, 7)
        if r7 is False:
            hits_d4.append((7, H.copy(), V.copy()))
            best_d4 = max(best_d4, 7)
            break
print(f"\nProbe 2 (d=4 2D open >= 6): best={best_d4}, hits={len(hits_d4)} in {time.time()-t1:.2f}s")
for Lf, H, V in hits_d4[:2]:
    print(f"  d=4 2D open cutoff = {Lf}!")
    print("  H:", H.astype(int).tolist())
    print("  V:", V.astype(int).tolist())

print(f"Total time: {time.time()-t0:.2f}s")
