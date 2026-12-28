import numpy as np
import time

t0 = time.time()

# 1. Verify our d=4 -> L=7 hit (6 orbits) and print its exact 6x6 orbit graph!
H4 = np.array([[0, 0, 1, 1], [1, 0, 0, 1], [1, 1, 0, 0], [0, 1, 0, 0]], dtype=bool)
V4 = np.array([[0, 1, 1, 0], [1, 1, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]], dtype=bool)

def analyze_hit(name, H, V, L_frust, pats):
    d = len(H)
    adj = [np.where(H[a])[0].tolist() for a in range(d)]
    res = []
    def dfs(path):
        if len(path) == L_frust:
            if H[path[-1], path[0]]: res.append(tuple(path))
            return
        for b in adj[path[-1]]: dfs(path + [b])
    for a in range(d): dfs([a])
    seen = set(); orbs = []
    for w in res:
        if w in seen: continue
        orbs.append(w)
        for sh in range(L_frust): seen.add(w[sh:] + w[:sh])
    R = np.array(orbs, dtype=np.int8)
    m = len(orbs)
    orb_adj = np.zeros((m, m), dtype=bool)
    for sh in range(L_frust):
        R_sh = np.roll(R, -sh, axis=1)
        compat = np.ones((m, m), dtype=bool)
        for c in range(L_frust): compat &= V[np.ix_(R[:, c], R_sh[:, c])]
        orb_adj |= compat
    tr = int(np.trace(np.linalg.matrix_power(orb_adj.astype(np.int64), L_frust)))
    # Also verify all patterns in pats!
    pat_ok = {}
    for L, pat in pats.items():
        if L == 2:
            w2a, w2b, s2 = pat
            ok = all(H[w2a[c], w2a[(c+1)%2]] and H[w2b[c], w2b[(c+1)%2]] and
                     V[w2a[c], w2b[(c+s2)%2]] and V[w2b[(c+s2)%2], w2a[c]] for c in range(2))
        else:
            wp, sp = pat
            ok = all(H[wp[c], wp[(c+1)%L]] and V[wp[c], wp[(c+sp)%L]] for c in range(L))
        pat_ok[L] = ok
    print(f"\n=== {name} (d={d}, L_frust={L_frust}) ===")
    print(f"  total cyclic walks = {len(res)}, orbits = {m}, trace(orb_adj^{L_frust}) = {tr}, pats_ok = {pat_ok}")
    for i, o in enumerate(orbs):
        outs = [j for j in range(m) if orb_adj[i, j]]
        print(f"    orb {i}: {list(o)} -> {outs}")
    # Also check how many OPEN walks of length L_frust exist (just to know Lean `dWalks` list size!)
    cnt = np.ones(d, dtype=np.int64)
    for _ in range(L_frust - 1): cnt = cnt @ H.astype(np.int64)
    print(f"  total OPEN walks of len {L_frust} = {int(cnt.sum())}")

analyze_hit("d=4 -> L=7", H4, V4, 7,
            {2: ((1, 3), (0, 2), 0), 3: ((0, 2, 1), 1), 5: ((0, 2, 1, 3, 1), 2)})

H6 = np.array([[1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0],
               [0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0]], dtype=bool)
V6 = np.array([[0, 1, 0, 0, 1, 0], [1, 0, 1, 1, 1, 0], [0, 1, 0, 0, 0, 1],
               [0, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 0]], dtype=bool)
analyze_hit("d=6 -> L=11", H6, V6, 11,
            {2: ((0, 0), (1, 4), 1), 3: ((1, 4, 5), 1), 5: ((1, 4, 2, 3, 5), 2), 7: ((1, 4, 1, 4, 2, 3, 5), 3)})

# 2. Quick test: Can d=5 hit L=11 using the 5-state {1,2,3,4,5} block-sum H ({2,3,5})?!
# H5 on {0,1,2,3,4}: 0->1, 1->{0,2,4}, 2->3, 3->4, 4->0! (Only 4 orbits of length 11!)
H5 = np.zeros((5, 5), dtype=bool)
for a, b in [(0,1), (1,0), (1,2), (1,4), (2,3), (3,4), (4,0)]: H5[a, b] = True
# Enumerate ALL V built from (2x2 on {01, 10} or {01, 01}), (3-circ on 014), (5-circ on 01234), (7-circ on 0101234)!
o11_5 = [(0,1,0,1,0,1,0,1,0,1,4), (0,1,0,1,4,0,1,4,0,1,4), (0,1,0,1,0,1,0,1,2,3,4), (0,1,4,0,1,4,0,1,2,3,4)]
R5 = np.array(o11_5, dtype=np.int8)
found5 = False
for s2 in [0, 1]:
    for s3 in [1, 2]:
        for s5 in [1, 2, 3, 4]:
            for s7 in [1, 2, 3, 4, 5, 6]:
                V = np.zeros((5, 5), dtype=bool)
                # L=2: (0,1) alternating with rot((0,1), s2)
                w2 = (0, 1)
                for c in range(2): V[w2[c], w2[(c+s2)%2]] = True
                w3 = (0, 1, 4)
                for c in range(3): V[w3[c], w3[(c+s3)%3]] = True
                w5 = (0, 1, 2, 3, 4)
                for c in range(5): V[w5[c], w5[(c+s5)%5]] = True
                w7 = (0, 1, 0, 1, 2, 3, 4)
                for c in range(7): V[w7[c], w7[(c+s7)%7]] = True
                if np.any(np.diag(H5) & np.diag(V)): continue
                orb_adj = np.zeros((4, 4), dtype=bool)
                for sh in range(11):
                    R_sh = np.roll(R5, -sh, axis=1)
                    compat = np.ones((4, 4), dtype=bool)
                    for c in range(11): compat &= V[np.ix_(R5[:, c], R_sh[:, c])]
                    orb_adj |= compat
                if int(np.trace(np.linalg.matrix_power(orb_adj.astype(np.int64), 11))) == 0:
                    print(f"\n*** MIRACLE!! d=5 -> L=11 FOUND!! s2={s2}, s3={s3}, s5={s5}, s7={s7} ***")
                    print("  H5:", H5.astype(int).tolist())
                    print("  V5:", V.astype(int).tolist())
                    found5 = True; break
            if found5: break
        if found5: break
    if found5: break
if not found5:
    print("\nd=5 block-sum {2,3,5}: no shift-agnostic L=11 hit")

# 3. Also test d=7 -> L=13 and d=8 -> L=13 using {0}-loop + {2,3,5,7} block-sum H!
# Wait: block lengths {2, 3, 5}: 2+2+2+7? We already get 2,3,5,7,11 from {2,3,5}!!
# Check: 11 = 2+2+2+5! And 13 = 2+2+2+2+2+3, 2+2+3+3+3, 2+2+2+2+5, 2+3+3+5, 3+5+5!
# WAIT A SECOND!! CHECK d=6 (H6!) FOR L=13!!
# Can we choose V on d=6 (H6) to support L = 2, 3, 5, 7, 11 AND frustrate L = 13?!
o13_6 = [
    (0,)*13,
    (1,4,1,4,1,4,1,4,1,4,1,4,5),
    (1,4,1,4,1,4,5,1,4,5,1,4,5),
    (1,4,1,4,5,1,4,1,4,5,1,4,5),
    (1,4,1,4,1,4,1,4,1,4,2,3,5),
    (1,4,1,4,5,1,4,5,1,4,2,3,5),
    (1,4,5,1,4,1,4,5,1,4,2,3,5),
    (1,4,5,1,4,2,3,5,1,4,2,3,5),
]
R13 = np.array(o13_6, dtype=np.int8)
found6_13 = False
rng = np.random.default_rng(13)
w11_cands = [(1,4,1,4,1,4,1,4,1,4,5), (1,4,1,4,5,1,4,5,1,4,5), (1,4,1,4,1,4,1,4,2,3,5), (1,4,5,1,4,5,1,4,2,3,5)]
for s3 in [1, 2]:
    for s5 in range(1, 5):
        for s7 in range(1, 7):
            for w11 in w11_cands:
                for s11 in range(1, 11):
                    V = np.zeros((6, 6), dtype=bool)
                    for c in range(2): V[0, (1,4)[c]] = True; V[(1,4)[c], 0] = True
                    w3 = (1,4,5)
                    for c in range(3): V[w3[c], w3[(c+s3)%3]] = True
                    w5 = (1,4,2,3,5)
                    for c in range(5): V[w5[c], w5[(c+s5)%5]] = True
                    w7 = (1,4,1,4,2,3,5)
                    for c in range(7): V[w7[c], w7[(c+s7)%7]] = True
                    for c in range(11): V[w11[c], w11[(c+s11)%11]] = True
                    if np.any(np.diag(H6) & np.diag(V)): continue
                    orb_adj = np.zeros((len(R13), len(R13)), dtype=bool)
                    for sh in range(13):
                        R_sh = np.roll(R13, -sh, axis=1)
                        compat = np.ones((len(R13), len(R13)), dtype=bool)
                        for c in range(13): compat &= V[np.ix_(R13[:, c], R_sh[:, c])]
                        orb_adj |= compat
                    if int(np.trace(np.linalg.matrix_power(orb_adj.astype(np.int64), 13))) == 0:
                        print(f"\n*** INSANE MIRACLE!! d=6 -> L=13 FOUND!! s3={s3}, s5={s5}, s7={s7}, s11={s11}, w11={w11} ***")
                        print("  V:", V.astype(int).tolist())
                        found6_13 = True; break
                if found6_13: break
            if found6_13: break
        if found6_13: break
    if found6_13: break
if not found6_13:
    print("d=6 H6 -> L=13: no shift-agnostic hit")

print(f"\nDone in {time.time()-t0:.2f}s")
