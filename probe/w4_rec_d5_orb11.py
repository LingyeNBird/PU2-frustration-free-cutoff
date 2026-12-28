import numpy as np

# Verify the exact 11-orbit -> 4-orbit -> parity proof for d = 5 periodic-7!
H_bits = [20, 26, 1, 17, 7]
V_bits = [30, 21, 3, 2, 8]
adjH = [[bool((H_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]
adjV = [[bool((V_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]

def gen_good_H7():
    # Generate ALL length-7 H-cycles avoiding (1,4) and (4,0,4)!
    res = []
    def dfs(p):
        if len(p) == 7:
            if not adjH[p[-1]][p[0]]: return
            # check cyclic avoidance of (1,4) and (4,0,4)
            for i in range(7):
                if p[i] == 1 and p[(i+1)%7] == 4: return
                if p[i] == 4 and p[(i+1)%7] == 0 and p[(i+2)%7] == 4: return
            res.append(tuple(p))
            return
        for v in range(5):
            if adjH[p[-1]][v]:
                if p[-1] == 1 and v == 4: continue
                if len(p) >= 2 and p[-2] == 4 and p[-1] == 0 and v == 4: continue
                dfs(p + [v])
    for s in range(5): dfs([s])
    return res

G71 = gen_good_H7()
print("Total H7 avoiding (1,4) & (4,0,4):", len(G71))

# Group by cyclic orbit representative!
def canon(r): return min(r[k:] + r[:k] for k in range(7))
orbs = sorted(set(canon(r) for r in G71))
print(f"Unique orbits ({len(orbs)}):")
for i, o in enumerate(orbs):
    print(f"  {i:2d}: {o}  (cnt0={o.count(0)})")

# Check directed graph on the 11 orbits: o1 -> o2 iff exists shift of o2 compatible below o1!
adj_orb = [[False]*len(orbs) for _ in range(len(orbs))]
for i, o1 in enumerate(orbs):
    for j, o2 in enumerate(orbs):
        for sh in range(7):
            r2 = o2[sh:] + o2[:sh]
            if all(adjV[o1[c]][r2[c]] for c in range(7)):
                adj_orb[i][j] = True
                break
print("\nOrbit adjacency (11 x 11):")
for i in range(len(orbs)):
    outs = [j for j in range(len(orbs)) if adj_orb[i][j]]
    ins  = [j for j in range(len(orbs)) if adj_orb[j][i]]
    print(f"  orb {i:2d} (cnt0={orbs[i].count(0)}): in={ins}  out={outs}")

# WHOA!! CHECK THE 11x11 ORBIT GRAPH ITSELF!!
# Does the 11x11 orbit graph ALREADY have NO 7-cycle?!
A = np.array(adj_orb, dtype=int)
P = A.copy()
for k in range(1, 9):
    print(f"  Orbit graph Tr(A^{k}) = {int(np.trace(P))}")
    P = (P @ A > 0).astype(int)
