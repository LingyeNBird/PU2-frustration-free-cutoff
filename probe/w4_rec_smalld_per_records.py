import numpy as np
import time

t0 = time.time()
rng = np.random.default_rng(2028)

def cyc_walks(H, L, max_orbs=120):
    d = len(H)
    adj = [np.where(H[a])[0].tolist() for a in range(d)]
    # Check count quickly via trace of H^L!
    tr = int(np.trace(np.linalg.matrix_power(H.astype(np.int64), L)))
    if tr == 0 or tr > max_orbs * L:
        return None if tr > max_orbs * L else []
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
    seen = set()
    orbs = []
    for w in res:
        if w in seen: continue
        orbs.append(w)
        for sh in range(L):
            seen.add(w[sh:] + w[:sh])
    return orbs

def check_shift_agnostic_frust(orbs_arr, V, L):
    m = len(orbs_arr)
    if m == 0: return True
    adj = np.zeros((m, m), dtype=bool)
    for sh in range(L):
        R_sh = np.roll(orbs_arr, -sh, axis=1)
        compat = np.ones((m, m), dtype=bool)
        for c in range(L):
            compat &= V[np.ix_(orbs_arr[:, c], R_sh[:, c])]
        adj |= compat
    M = adj.astype(np.int64)
    P = np.linalg.matrix_power(M, L)
    return int(np.trace(P)) == 0

def search_target(d, primes_ff, L_frust, min_e, max_e, max_orbs, budget_s):
    ts = time.time()
    h_ok = 0; v_ok = 0
    while time.time() - ts < budget_s:
        m_edges = int(rng.integers(min_e, max_e + 1))
        flat = np.zeros(d * d, dtype=bool)
        flat[rng.choice(d * d, size=m_edges, replace=False)] = True
        H = flat.reshape(d, d)
        # Quick trace check for all primes_ff and L_frust!
        H64 = H.astype(np.int64)
        tr_f = int(np.trace(np.linalg.matrix_power(H64, L_frust)))
        if tr_f == 0 or tr_f > max_orbs * L_frust: continue
        ok_p = True
        for p in primes_ff:
            if int(np.trace(np.linalg.matrix_power(H64, p))) == 0:
                ok_p = False; break
        if not ok_p: continue
        # Enumerate orbs for primes_ff and L_frust
        orbs_p = {}
        for p in primes_ff:
            op = cyc_walks(H, p, max_orbs=200)
            if not op: ok_p = False; break
            orbs_p[p] = op
        if not ok_p: continue
        oF = cyc_walks(H, L_frust, max_orbs=max_orbs)
        if not oF: continue
        h_ok += 1
        oF_arr = np.array(oF, dtype=np.int8)
        for _ in range(30):
            V = np.zeros((d, d), dtype=bool)
            pats = {}
            for p in primes_ff:
                if p == 2:
                    w2a = orbs_p[2][int(rng.integers(len(orbs_p[2])))]
                    w2b = orbs_p[2][int(rng.integers(len(orbs_p[2])))]
                    s2 = int(rng.integers(2))
                    for c in range(2):
                        V[w2a[c], w2b[(c + s2) % 2]] = True
                        V[w2b[(c + s2) % 2], w2a[c]] = True
                    pats[2] = (w2a, w2b, s2)
                else:
                    wp = orbs_p[p][int(rng.integers(len(orbs_p[p])))]
                    sp = int(rng.integers(p))
                    for c in range(p):
                        V[wp[c], wp[(c + sp) % p]] = True
                    pats[p] = (wp, sp)
            if np.any(np.diag(H) & np.diag(V)): continue
            v_ok += 1
            if check_shift_agnostic_frust(oF_arr, V, L_frust):
                print(f"*** HIT d={d} -> L={L_frust}!! (|oF|={len(oF)}, H_e={H.sum()}, V_e={V.sum()}, in {time.time()-ts:.2f}s) ***")
                print("  H:", H.astype(int).tolist())
                print("  V:", V.astype(int).tolist())
                print("  pats:", pats)
                return True
    print(f"  d={d} -> L={L_frust}: no hit (h_ok={h_ok}, v_ok={v_ok}, {time.time()-ts:.2f}s)")
    return False

# 1) d=3 -> L=7
search_target(3, [2, 3, 5], 7, 4, 6, 40, 5.0)
# 2) d=4 -> L=11
search_target(4, [2, 3, 5, 7], 11, 5, 7, 40, 6.0)
# 3) d=5 -> L=11
search_target(5, [2, 3, 5, 7], 11, 6, 9, 45, 7.0)
# 4) d=6 -> L=11
search_target(6, [2, 3, 5, 7], 11, 7, 11, 45, 7.0)
# 5) d=6 -> L=13
search_target(6, [2, 3, 5, 7, 11], 13, 7, 10, 45, 7.0)

print(f"Total time: {time.time()-t0:.2f}s")
