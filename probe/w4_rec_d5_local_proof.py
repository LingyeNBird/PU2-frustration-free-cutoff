import numpy as np

# Find the SIMPLEST possible human-scale proof of 7x7 UNSAT for d=5 periodic-7
# H = [20, 26, 1, 17, 7], V = [30, 21, 3, 2, 8]
H_bits = [20, 26, 1, 17, 7]
V_bits = [30, 21, 3, 2, 8]
adjH = [[bool((H_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]
adjV = [[bool((V_bits[a] >> b) & 1) for b in range(5)] for a in range(5)]

# Look closely at adjH and adjV:
# H: 0 -> {2, 4},  1 -> {1, 3, 4},  2 -> {0},     3 -> {0, 4},  4 -> {0, 1, 2}
# V: 0 -> {1,2,3,4}, 1 -> {0, 2, 4}, 2 -> {0, 1}, 3 -> {1},     4 -> {3}
#
# CHECK ALL 2x2 / 2x3 / 3x2 / 3x3 ALLOWED PATTERNS!!
# Wait: look at V:
#   4 -> ONLY 3!
#   3 -> ONLY 1!
# So in EVERY column: 4 is followed by 3, which is followed by 1!
# Now check what H forces NEXT to 4 -> 3 -> 1!
# Wait: check ALL 2-row adjacent pairs (row r, row r+1) in H7:
# Which 2-site horizontal pairs (a, b) in row r CANNOT have ANY valid (c, d) below them?
# Let's check for length-2, length-3, length-4 horizontal substrings!
def valid_H_words(k):
    res = []
    def dfs(w):
        if len(w) == k: res.append(tuple(w)); return
        for v in range(5):
            if not w or adjH[w[-1]][v]: dfs(w + [v])
    dfs([])
    return res

for k in [2, 3, 4]:
    words = valid_H_words(k)
    no_down = []
    no_up = []
    for w in words:
        # Can w have a valid word w2 below it (adjV[w[i]][w2[i]])?
        has_d = any(all(adjV[w[i]][w2[i]] for i in range(k)) for w2 in words)
        has_u = any(all(adjV[w2[i]][w[i]] for i in range(k)) for w2 in words)
        if not has_d: no_down.append(w)
        if not has_u: no_up.append(w)
    print(f"Length-{k} H-words ({len(words)}): no_down={len(no_down)}, no_up={len(no_up)}")
    if k <= 3:
        print("  no_down:", no_down)
        print("  no_up:  ", no_up)

# NOW CHECK: If we ONLY forbid length-2 / length-3 words with no_down or no_up (and iterate 1-2 times!),
# how many of the 260 H7 cycles survive?!
w3 = valid_H_words(3)
alive3 = set(w3)
for it in range(5):
    nxt = set()
    for w in alive3:
        has_d = any(all(adjV[w[i]][w2[i]] for i in range(3)) for w2 in alive3)
        has_u = any(all(adjV[w2[i]][w[i]] for i in range(3)) for w2 in alive3)
        if has_d and has_u:
            nxt.add(w)
    if len(nxt) == len(alive3): break
    alive3 = nxt
    print(f"  3-window pruning iter {it}: {len(alive3)} valid 3-windows left")
print("  Surviving 3-windows:", sorted(alive3))

# Check which of the 260 H7 cycles ONLY use surviving 3-windows!
def gen_cycles(adj, L):
    res = []
    def dfs(path):
        if len(path) == L:
            if adj[path[-1]][path[0]]: res.append(tuple(path))
            return
        for v in range(5):
            if adj[path[-1]][v]: path.append(v); dfs(path); path.pop()
    for s in range(5): dfs([s])
    return res

H7 = gen_cycles(adjH, 7)
surv = [r for r in H7 if all((r[i], r[(i+1)%7], r[(i+2)%7]) in alive3 for i in range(7))]
print(f"H7 cycles using ONLY surviving 3-windows: {len(surv)} / {len(H7)}")
# Check if EVERY edge between surviving cycles flips `cnt_0(r) % 2`!
flips_all = True
bad_edges = 0
good_edges = 0
for r1 in surv:
    for r2 in surv:
        if all(adjV[r1[c]][r2[c]] for c in range(7)):
            if (r1.count(0) % 2) == (r2.count(0) % 2):
                flips_all = False; bad_edges += 1
            else:
                good_edges += 1
print(f"  Among {len(surv)} cycles: good_edges (flip cnt0%2)={good_edges}, bad_edges={bad_edges}")

# ALSO CHECK length-2 windows!
w2 = valid_H_words(2)
alive2 = set(w2)
for it in range(5):
    nxt = set()
    for w in alive2:
        if any(all(adjV[w[i]][w2_[i]] for i in range(2)) for w2_ in alive2) and \
           any(all(adjV[w2_[i]][w[i]] for i in range(2)) for w2_ in alive2):
            nxt.add(w)
    if len(nxt) == len(alive2): break
    alive2 = nxt
print(f"  2-window surviving ({len(alive2)}/{len(w2)}): {sorted(alive2)}")
surv2 = [r for r in H7 if all((r[i], r[(i+1)%7]) in alive2 for i in range(7))]
print(f"  H7 cycles using ONLY surviving 2-windows: {len(surv2)} / {len(H7)}")

# ALSO CHECK: What are the forbidden 2-windows / 3-windows, and what simple parity/counting holds on 2-windows or 3-windows?
# Check if EVERY (a, b, c) in alive3 has a simple counting inequality!
# Wait: look at `surv` (from alive3) — how big is `surv`?!
for r in sorted(set(min(r[k:]+r[:k] for k in range(7)) for r in surv)):
    print("  surv orbit:", r, "cnts:", [r.count(i) for i in range(5)])
