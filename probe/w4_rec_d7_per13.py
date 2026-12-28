import numpy as np
import time

t0 = time.time()
rng = np.random.default_rng(1337)

def cyc_walks(H, L, max_orbs=80):
    d = len(H)
    adj = [np.where(H[a])[0].tolist() for a in range(d)]
    tr = int(np.trace(np.linalg.matrix_power(H.astype(np.int64), L)))
    if tr == 0 or tr > max_orbs * L:
        return None if tr > max_orbs * L else []
    res = []
    def dfs(path):
        if len(path) == L:
            if H[path[-1], path[0]]: res.append(tuple(path))
            return
        for b in adj[path[-1]]: dfs(path + [b])
    for a in range(d): dfs([a])
    seen = set(); orbs = []
    for w in res:
        if w in seen: continue
        orbs.append(w)
        for sh in range(L): seen.add(w[sh:] + w[:sh])
    return orbs

def check_shift_agnostic_frust(orbs_arr, V, L):
    m = len(orbs_arr)
    if m == 0: return True
    adj = np.zeros((m, m), dtype=bool)
    for sh in range(L):
        R_sh = np.roll(orbs_arr, -sh, axis=1)
        compat = np.ones((m, m), dtype=bool)
        for c in range(L): compat &= V[np.ix_(orbs_arr[:, c], R_sh[:, c])]
        adj |= compat
    return int(np.trace(np.linalg.matrix_power(adj.astype(np.int64), L))) == 0, adj

# Test d=7 -> L=13 using block-sum H with 0-loop + {2,3,5,7} or {2,3,7} or random sparse H (8..11 edges)!
# Wait: on 7 states, take 0-loop (state 0) + 6-state block automaton {2, 3, 5}:
#   e.g. 1->2, 2->{1, 3, 6}, 3->4->5->1 (blocks 12 (len 2), 126? no 6->1 gives 126 (len 3), 12345 (len 5)!)
#   Wait: that's same 5 states + 1 extra state for 7-block or separate 3-block!
#   Try TWO styles of d=7 H:
#   Style A: 0-loop + blocks 2 (12), 3 (123), 5 (12453), 7? Wait: 1->2, 2->{1, 3, 4}, 3->1, 4->5->6->1? That's blocks 2, 3, 5 (6 states: 1..6), PLUS 0-loop = 7 states!
#   Style B: Random sparse H on 7 states with 8..11 edges and <= 20 orbits of length 13!
found = False
for trial in range(2500):
    if time.time() - t0 > 12: break
    m_edges = int(rng.integers(8, 12))
    flat = np.zeros(49, dtype=bool)
    flat[rng.choice(49, size=m_edges, replace=False)] = True
    H = flat.reshape(7, 7)
    H64 = H.astype(np.int64)
    tr13 = int(np.trace(np.linalg.matrix_power(H64, 13)))
    if tr13 == 0 or tr13 > 25 * 13: continue
    ok = True
    for p in [2, 3, 5, 7, 11]:
        if int(np.trace(np.linalg.matrix_power(H64, p))) == 0:
            ok = False; break
    if not ok: continue
    orbs_p = {}
    for p in [2, 3, 5, 7, 11]:
        op = cyc_walks(H, p, 120)
        if not op: ok = False; break
        orbs_p[p] = op
    if not ok: continue
    o13 = cyc_walks(H, 13, 25)
    if not o13: continue
    o13_arr = np.array(o13, dtype=np.int8)
    for _ in range(30):
        V = np.zeros((7, 7), dtype=bool)
        pats = {}
        w2a = orbs_p[2][int(rng.integers(len(orbs_p[2])))]
        w2b = orbs_p[2][int(rng.integers(len(orbs_p[2])))]
        s2 = int(rng.integers(2))
        for c in range(2):
            V[w2a[c], w2b[(c + s2) % 2]] = True
            V[w2b[(c + s2) % 2], w2a[c]] = True
        pats[2] = (w2a, w2b, s2)
        for p in [3, 5, 7, 11]:
            wp = orbs_p[p][int(rng.integers(len(orbs_p[p])))]
            sp = int(rng.integers(p))
            for c in range(p): V[wp[c], wp[(c + sp) % p]] = True
            pats[p] = (wp, sp)
        if np.any(np.diag(H) & np.diag(V)): continue
        is_f, adj = check_shift_agnostic_frust(o13_arr, V, 13)
        if is_f:
            cnt = np.ones(7, dtype=np.int64)
            for _ in range(12): cnt = cnt @ H64
            print(f"*** HIT d=7 -> L=13!! |o13|={len(o13)}, open_walks13={int(cnt.sum())}, H_e={H.sum()}, V_e={V.sum()} in {time.time()-t0:.2f}s ***")
            print("  H:", H.astype(int).tolist())
            print("  V:", V.astype(int).tolist())
            print("  pats:", pats)
            for i, o in enumerate(o13):
                print(f"    orb {i}: {list(o)} -> {[j for j in range(len(o13)) if adj[i,j]]}")
            found = True; break
    if found: break
if not found:
    print(f"d=7 -> L=13: no hit in {time.time()-t0:.2f}s")
