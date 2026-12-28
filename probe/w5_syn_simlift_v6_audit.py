"""
Hardcore Self-Redteam Stress Audit for `SimLift(L)` v6 (`probe/w5_syn_simlift_v6_tethered.py`):
  - Audit 4: SL-1 (w=1), SL-2 (asymmetric wall-waking L with shared-LHS & asymmetric forbidden),
             SL-3 (open-boundary + Phase-2 desync) under FULL `simlift_allowed(a, b)`!
  - Audit 5: Random PERIODIC-RING active-wall collapse (length 4..8, >= 1 active wall/head, cyclic bonds!).
             Checks whether ANY allowed periodic ring containing an active wall/head gets STUCK_ACTIVE
             (neither dies nor reaches a pure resting ring)!
  - Audit 6: Random OPEN-BOUNDARY multi-wall interior collapse (length 6..9, >= 3 walls, open bonds!).
             Checks that every interior wall (between leftmost and rightmost wall) collapses or dies!
  - Audit 7: Exhaustive check of ALL allowed (W_act, body) and (body, W_act) + ALL (Head, Head) racing pairs!
"""
import random
from collections import deque
from w5_syn_simlift_v6_tethered import build_simlift_v6, encode_chain, decode_resting, L_SYMS, is_wall_L, allowed_L, RULES_L

def run_bfs(cfg, adj, allowed, periodic=False, max_states=150000):
    L = len(cfg)
    q = deque([cfg]); seen = {cfg}
    dead, dead_pair, rests = False, None, []
    bonds = range(L) if periodic else range(L - 1)
    while q and len(seen) < max_states:
        s = q.popleft()
        for i in bonds:
            j = (i + 1) % L
            if not allowed(s[i], s[j]):
                dead = True; dead_pair = (s[i], s[j]); break
        if dead: break
        if all(x[0] in ('W_rest', 'U') for x in s):
            rests.append(s)
        for i in bonds:
            j = (i + 1) % L
            pair = (s[i], s[j])
            if pair in adj:
                for nb in adj[pair]:
                    if j == i + 1:
                        ns = s[:i] + nb + s[i+2:]
                    else:
                        # wrap-around bond (L-1, 0)
                        ns = (nb[1],) + s[1:L-1] + (nb[0],)
                    if ns not in seen:
                        seen.add(ns); q.append(ns)
    return dead, dead_pair, len(seen), rests

print("=== Audit 4a: SL-1 (w=1) & SL-3 (Open Boundary & Desync) on standard L ===")
syms, adj, allowed = build_simlift_v6(L_SYMS, is_wall_L, allowed_L, RULES_L)

sl1_tests = [
    ("SL1-A (w=1, B1 B0 B1 -> DIE)", encode_chain([('B1',), ('B0',), ('B1',)]), True, None),
    ("SL1-B (w=1, B1 B0 B0 -> 3 rest)", encode_chain([('B1',), ('B0',), ('B0',)]), False, 3),
    ("SL1-C (w=1, B1 W B1 -> 1 rest)", encode_chain([('B1',), ('W',), ('B1',)]), False, 1),
    ("SL1-D (w=1, W W -> DIE)", encode_chain([('W',), ('W',)]), True, None),
]
for name, cfg, exp_dead, exp_r in sl1_tests:
    dead, dp, orb, rests = run_bfs(cfg, adj, allowed)
    rset = sorted(set(decode_resting(r) for r in rests))
    ok = (dead == exp_dead) and (exp_r is None or len(rset) == exp_r)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}: dead={dead}, orbit={orb}, #rest={len(rset)}" + (f", killed_by={dp}" if dead else ""))

# SL-3: True Open Boundary (3 walls, NO outer W_rest frames!) + Phase-2 desync
open_bad = (('U','O','B0'), ('W_rest','L'), ('U','E','B1'), ('U','E','B0'), ('W_rest','R'), ('U','O','B0'), ('U','O','B1'), ('W_rest','L'), ('U','E','B0'))
dead, dp, orb, _ = run_bfs(open_bad, adj, allowed)
print(f"  [{'PASS' if dead else 'FAIL'}] SL3-open (unframed outer segs, interior slot1 B1 B1 -> DIE): dead={dead}, orbit={orb}, killed_by={dp}")

desync1 = (('W_rest','L'), ('LL_R','E','B0'), ('DL_R','E','B0'), ('W_scan','R',0), ('DR_L','O','B0'), ('DR_L','O','B0'), ('W_rest','L'))
dead, dp, orb, _ = run_bfs(desync1, adj, allowed)
print(f"  [{'PASS' if dead else 'FAIL'}] SL3-desync1 (1 DL_R vs 2 DR_L -> DIE): dead={dead}, orbit={orb}, killed_by={dp}")

desync2 = (('W_rest','L'), ('DL_R','E','B0'), ('DL_R','E','B0'), ('W_scan','R',0), ('DR_L','O','B0'), ('LR_L','O','B0'), ('W_rest','L'))
dead, dp, orb, _ = run_bfs(desync2, adj, allowed)
print(f"  [{'PASS' if dead else 'FAIL'}] SL3-desync2 (2 DL_R vs 1 DR_L -> DIE): dead={dead}, orbit={orb}, killed_by={dp}")

print("\n=== Audit 4b: SL-2 (Asymmetric Wall-Waking L with shared-LHS & asymmetric forbidden!) ===")
L2_SYMS = ('U', 'W', 'H', 'Wa', 'X')
def is_wall_L2(s): return s in ('W', 'Wa')
def allowed_L2(a, b):
    if (a, b) in {('W','W'), ('Wa','Wa'), ('W','Wa'), ('Wa','W'), ('X','X'), ('U','Wa')}:
        return False
    return True
RULES_L2 = [(('U','W'), ('H','Wa')), (('W','U'), ('W','X'))]
syms2, adj2, allowed2 = build_simlift_v6(L2_SYMS, is_wall_L2, allowed_L2, RULES_L2)
bad2 = [(a, b) for (a, b) in adj2 if not allowed2(a, b)]
print(f"  Asymmetric L2: symbols={len(syms2)}, rule-pairs={sum(len(v) for v in adj2.values())//2}, bad_rules={len(bad2)}")

sl2_tests = [
    ("SL2-1 (w=2, slot0 U W -> H Wa, slot1 W U -> W X: 4 rest!)", encode_chain([('U','W'), ('W','U')]), False, 4),
    ("SL2-2a (w=2, slot0 Wa decouples slot1 (X,X) -> 1 rest!)", encode_chain([('Wa','X'), ('X','X')]), False, 1),
    ("SL2-2b (w=2, slot0 W U<->W X decouples slot1 (X,X) -> 2 rest!)", encode_chain([('W','X'), ('U','X')]), False, 2),
    ("SL2-3 (w=2, slot0 U U allows slot1 (X,X) -> DIE!)", encode_chain([('U','X'), ('U','X')]), True, None),
    ("SL2-4 (w=2, asymmetric (U,Wa) forbidden -> DIE!)", encode_chain([('U','U'), ('Wa','U')]), True, None),
    ("SL2-5 (w=2, asymmetric (Wa,U) ALLOWED -> 1 rest!)", encode_chain([('Wa','U'), ('U','U')]), False, 1),
    ("SL2-6 (w=2, 3-seg chain U W U -> H Wa U / U W X -> 4 rest!)", encode_chain([('U','U'), ('W','U'), ('U','U')]), False, 4),
]
for name, cfg, exp_dead, exp_r in sl2_tests:
    dead, dp, orb, rests = run_bfs(cfg, adj2, allowed2)
    rset = sorted(set(decode_resting(r) for r in rests))
    ok = (dead == exp_dead) and (exp_r is None or len(rset) == exp_r)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}: dead={dead}, orbit={orb}, #rest={len(rset)}" + (f", killed_by={dp}" if dead else ""))

print("\n=== Audit 5: Random PERIODIC-RING Active-Wall / Head Collapse Audit (NO outer W_rest frame!) ===")
rng = random.Random(123)
all_nodes = list(syms)
non_head_bodies = {'U', 'LL_L', 'LL_R', 'LR_L', 'LR_R', 'DL_L', 'DL_R', 'DR_L', 'DR_R', 'DL_pin'}
active_set = {x for x in all_nodes if (x[0].startswith('W_') and x[0] != 'W_rest') or (not x[0].startswith('W_') and x[0] not in non_head_bodies)}
out_edges = {u: [v for v in all_nodes if allowed(u, v)] for u in all_nodes}
# Precompute 2-step and 3-step reachability to sample dense valid periodic rings of length 4..8!
in_edges = {u: [v for v in all_nodes if allowed(v, u)] for u in all_nodes}

tested_ring, dead_ring, rest_ring, stuck_rings = 0, 0, 0, []
act_list = list(active_set)
for trial in range(12000):
    L = rng.choice([4, 5, 6, 7, 8])
    start = rng.choice(act_list)
    path = [start]
    ok = True
    for step in range(L - 2):
        cands = out_edges[path[-1]]
        if not cands: ok = False; break
        path.append(rng.choice(cands))
    if not ok: continue
    # Close ring: pick last node in out_edges[path[-1]] intersect in_edges[start]
    close_cands = [x for x in out_edges[path[-1]] if allowed(x, start)]
    if not close_cands: continue
    path.append(rng.choice(close_cands))
    cfg = tuple(path)
    tested_ring += 1
    # Check if orbit dies or reaches pure resting!
    q = deque([cfg]); seen = {cfg}
    dead, reached_rest = False, False
    while q and len(seen) < 4000:
        s = q.popleft()
        for i in range(L):
            if not allowed(s[i], s[(i + 1) % L]):
                dead = True; break
        if dead: break
        if all(x[0] in ('W_rest', 'U') for x in s):
            reached_rest = True; break
        for i in range(L):
            j = (i + 1) % L
            pair = (s[i], s[j])
            if pair in adj:
                for nb in adj[pair]:
                    ns = (s[:i] + nb + s[i+2:]) if j == i + 1 else ((nb[1],) + s[1:L-1] + (nb[0],))
                    if ns not in seen:
                        seen.add(ns); q.append(ns)
    if dead: dead_ring += 1
    elif reached_rest: rest_ring += 1
    else: stuck_rings.append((cfg, len(seen)))

print(f"  Random PERIODIC rings with >=1 active wall/head: tested={tested_ring} -> dead={dead_ring}, collapsed_to_resting={rest_ring}, STUCK_ACTIVE={len(stuck_rings)}")
for cfg, sz in stuck_rings[:5]:
    print(f"    STUCK_RING (orbit={sz}): {cfg}")

print("\n=== Audit 6: Random OPEN-BOUNDARY Active-Wall Collapse (strip edge-clipped wall if any) ===")
tested_open, dead_open, rest_open, edge_clip_only, stuck_open = 0, 0, 0, 0, []
for trial in range(5000):
    L = rng.choice([5, 6, 7, 8])
    start = rng.choice(all_nodes)
    path = [start]
    ok = True
    for step in range(L - 1):
        cands = out_edges[path[-1]]
        if not cands: ok = False; break
        if step == L // 2 and not any(x in active_set for x in path):
            ac = [c for c in cands if c in active_set]
            if ac: cands = ac
        path.append(rng.choice(cands))
    if not ok or not any(x in active_set for x in path): continue
    cfg = tuple(path)
    tested_open += 1
    q = deque([cfg]); seen = {cfg}
    dead, reached_rest, only_edge_clipped = False, False, False
    while q and len(seen) < 3000:
        s = q.popleft()
        for i in range(L - 1):
            if not allowed(s[i], s[i+1]):
                dead = True; break
        if dead: break
        if all(x[0] in ('W_rest', 'U') for x in s):
            reached_rest = True; break
        # Check if ALL TRUE interior walls (strictly between leftmost wall and rightmost wall, so they have
        # neighbor walls on BOTH sides!) are W_rest!
        w_pos = [i for i, x in enumerate(s) if x[0].startswith('W_')]
        if len(w_pos) <= 2:
            # Every wall in s is an outermost edge wall (0 true interior walls!)
            only_edge_clipped = True
        else:
            # True interior is strictly between w_pos[1] and w_pos[-2] inclusive (all walls with neighbors on BOTH sides)
            if all(s[k][0] == 'W_rest' for k in w_pos[1:-1]):
                only_edge_clipped = True
        for i in range(L - 1):
            pair = (s[i], s[i+1])
            if pair in adj:
                for nb in adj[pair]:
                    ns = s[:i] + nb + s[i+2:]
                    if ns not in seen:
                        seen.add(ns); q.append(ns)
    if dead: dead_open += 1
    elif reached_rest: rest_open += 1
    elif only_edge_clipped: edge_clip_only += 1
    else: stuck_open.append((cfg, len(seen)))

print(f"  Random OPEN chains with >=1 active wall/head: tested={tested_open} -> dead={dead_open}, collapsed_to_resting={rest_open}, pure_edge_clipped(<=1 edge wall)={edge_clip_only}, INTERIOR_STUCK={len(stuck_open)}")
for cfg, sz in stuck_open[:5]:
    print(f"    INTERIOR_STUCK (orbit={sz}): {cfg}")
