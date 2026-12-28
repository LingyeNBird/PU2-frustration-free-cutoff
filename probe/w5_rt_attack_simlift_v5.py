#!/usr/bin/env python3
"""
PU2 Wave 5 — Ruthless Red-Team Attack on `SimLift(L)` v5 (`probe/w5_syn_simlift_toy.py`):
  Attack 1 (w=1 edge case): Does SimLift(L) v5 work for single-slot super-sites w=1?
  Attack 2 (Asymmetric L with Wall-Waking Rewrite — real mini-zipOp!):
    L_SYMS = ('U0', 'U1', 'H0', 'H1', 'W_rest', 'W_act')
    is_wall(s) = s.startswith('W_')
    Asymmetric allowed_L (e.g. (U0, U1) allowed, (U1, U0) FORBIDDEN; (H0, W_act) allowed, (W_act, H0) FORBIDDEN!)
    Wall-involving rewrite: ('U0', 'W_rest') <-> ('H0', 'W_act') AND ('U1', 'H0') <-> ('H1', 'U0')!
    Test BOTH tau='R' and tau='L' walls, w=1, 2, 3, valid AND invalid chains, and wall-decoupling!
  Attack 3 (Desynchronized Phase-2 & Open-Boundary STUCK_ACTIVE Attacks):
    - Open chain WITHOUT outer W_rest frames (real PU2 open-boundary!)
    - Desynchronized (DL_count != DR_count) states in m=0, 1, 2
    - Multiple racing walls (4 super-sites, 3 walls simultaneously!)
    - Multi-rule shared-left-symbol `(B0, B1) <-> (B0, B2)` (like OneDTower's R_end_start!)
"""

import sys, time
from collections import deque
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
import w5_syn_simlift_toy as SL


def run_bfs(adj, is_forb, cfg, max_states=120000):
    q = deque([cfg])
    seen = {cfg}
    dead, dead_pair, rests = False, None, []
    while q and len(seen) < max_states:
        s = q.popleft()
        for i in range(len(s) - 1):
            if is_forb(s[i], s[i + 1]):
                dead = True; dead_pair = (s[i], s[i + 1]); break
        if dead:
            break
        if all(x[0] in ('W_rest', 'U') for x in s):
            rests.append(SL.decode_resting(s))
        for i in range(len(s) - 1):
            pair = (s[i], s[i + 1])
            for nb in adj.get(pair, ()):
                ns = s[:i] + nb + s[i + 2:]
                if ns not in seen:
                    seen.add(ns); q.append(ns)
    return dead, len(seen), sorted(set(rests)), dead_pair


def attack_1_w1():
    print("=== [ATTACK SL-1] w=1 Single-Slot Edge Cases ===", flush=True)
    syms, adj, is_forb = SL.build_simlift(SL.L_SYMS, SL.is_wall_L, SL.allowed_L, SL.RULES_L)
    cases = [
        ("w=1 valid [B0, B1, B0] (exp ALIVE, 3 rests)", [('B0',), ('B1',), ('B0',)], False, 3),
        ("w=1 valid [B1, W, B1] (exp ALIVE, 1 rest)", [('B1',), ('W',), ('B1',)], False, 1),
        ("w=1 invalid [B1, B0, B1] (exp DEAD)", [('B1',), ('B0',), ('B1',)], True, None),
        ("w=1 invalid [W, W, B0] (exp DEAD)", [('W',), ('W',), ('B0',)], True, None),
    ]
    for name, ss, exp_d, exp_r in cases:
        dead, orb, rests, dp = run_bfs(adj, is_forb, SL.encode_chain(ss))
        ok = (dead == exp_d) and (exp_r is None or len(rests) == exp_r)
        print(f"  [{'PASS' if ok else 'KILL!'}] {name}: dead={dead}, orbit={orb}, #rest={len(rests)}, rests={rests[:4]}, dp={dp}", flush=True)


def attack_2_asymmetric_wall_wake():
    print("\n=== [ATTACK SL-2] Asymmetric L + Wall-Waking Rewrite + Shared-LHS-Symbol Rule ===", flush=True)
    # Miniature OneDTower-like asymmetric L:
    #   Symbols: W (wall rest), Wa (wall active), U (body rest), H (head), X (bad/mark)
    #   is_wall(s) = s in ('W', 'Wa')
    #   Rules:
    #     1. (U, W)  <-> (H, Wa)     [wall-waking! asymmetric! left != right]
    #     2. (W, U)  <-> (W, X)      [same left symbol la == ra == W, like OneDTower R_end_start!]
    #     3. (U, H)  <-> (H, U)      [head moving left]
    #   Asymmetric allowed_L:
    #     - (W, W), (W, Wa), (Wa, W), (Wa, Wa) FORBIDDEN
    #     - (Wa, U) ALLOWED, (U, Wa) FORBIDDEN! (asymmetric!)
    #     - (X, X) FORBIDDEN
    L_syms = ('W', 'Wa', 'U', 'H', 'X')
    def is_w(s): return s in ('W', 'Wa')
    def allow_a(a, b):
        if is_w(a) and is_w(b): return False
        if a == 'U' and b == 'Wa': return False  # asymmetric! (Wa, U) allowed, (U, Wa) forbidden!
        if a == 'X' and b == 'X': return False
        return True
    rules_a = [
        (('U', 'W'), ('H', 'Wa')),
        (('W', 'U'), ('W', 'X')),
        (('U', 'H'), ('H', 'U')),
    ]
    syms, adj, is_forb = SL.build_simlift(L_syms, is_w, allow_a, rules_a)
    print(f"  Built asymmetric SimLift(L): {len(syms)} symbols, {sum(len(v) for v in adj.values())//2} rule-pairs", flush=True)

    # Test 2a: Valid asymmetric (Wa, U) at tau='R' AND tau='L' (MUST BE ALIVE, must NOT be reversed into forbidden (U, Wa)!)
    # Wait: (U, W) <-> (H, Wa) on 3 sites [U, W, U] -> [H, Wa, U], [U, W, X], [H, Wa, X] (4 valid resting states!)
    cases = [
        ("Asym w=1 [U, W, U] (tau=R wakes (U,W)->(H,Wa); tau=L flips (W,U)->(W,X) -> ALIVE, 4 rests)",
         [('U',), ('W',), ('U',)], False, 4),
        ("Asym w=1 [U, Wa, U] (tau=R sees forbidden (U,Wa) -> MUST DIE!)",
         [('U',), ('Wa',), ('U',)], True, None),
        ("Asym w=1 [H, U, Wa] (tau=L sees forbidden (U,Wa) -> MUST DIE!)",
         [('H',), ('U',), ('Wa',)], True, None),
        ("Asym w=2 [(U,X), (W,X), (U,X)] (slot0 wall W decouples forbidden (X,X) in slot1 -> ALIVE, 4 rests!)",
         [('U', 'X'), ('W', 'X'), ('U', 'X')], False, 4),
        ("Asym w=2 [(U,X), (U,X), (W,U)] (slot0 no wall -> slot1 (X,X) MUST DIE!)",
         [('U', 'X'), ('U', 'X'), ('W', 'U')], True, None),
        ("Asym w=2 [(U,U), (U,W), (U,U)] (slot0 all body, slot1 wakes (U,W)->(H,Wa) & (W,U)->(W,X) -> ALIVE, 4 rests!)",
         [('U', 'U'), ('U', 'W'), ('U', 'U')], False, 4),
    ]
    for name, ss, exp_d, exp_r in cases:
        dead, orb, rests, dp = run_bfs(adj, is_forb, SL.encode_chain(ss), max_states=150000)
        ok = (dead == exp_d) and (exp_r is None or len(rests) == exp_r)
        print(f"  [{'PASS' if ok else 'KILL!'}] {name}:\n      dead={dead} (exp {exp_d}), orbit={orb}, #rest={len(rests)} (exp {exp_r}), rests={rests[:6]}, dp={dp}", flush=True)


def attack_3_open_boundary_and_4seg_racing():
    print("\n=== [ATTACK SL-3] 4-Seg Racing Walls + Open Boundaries + Desync Phase-2 ===", flush=True)
    syms, adj, is_forb = SL.build_simlift(SL.L_SYMS, SL.is_wall_L, SL.allowed_L, SL.RULES_L)

    # 3a. 4 super-sites (3 racing walls!) with w=2, slot 1 has [B1, B0, B0, B0] -> MUST have EXACT 4 resting states!
    dead, orb, rests, dp = run_bfs(adj, is_forb, SL.encode_chain([('B0','B1'), ('B0','B0'), ('B0','B0'), ('B0','B0')]), max_states=200000)
    print(f"  [3a: 4-seg 3-wall racing w=2, slot1 B1 B0 B0 B0 (exp ALIVE, 4 rests)] dead={dead}, orbit={orb}, #rest={len(rests)}, rests={rests[:6]}", flush=True)

    # 3b. Open-boundary chain (NO outer W_rest frames!) with invalid middle pair [B1, B1]
    # [seg0=(B0,B1)] W_R [seg1=(B0,B1)] W_L [seg2=(B0,B1)] W_R [seg3=(B0,B0)] -> wall W_L IS interior (flanked by W_R on both sides!),
    # so W_L MUST kill (seg1, seg2) = ((B0,B1),(B0,B1)) EVEN WITHOUT outer W_rest at ends 0 and L-1!
    full = SL.encode_chain([('B0','B1'), ('B0','B1'), ('B0','B1'), ('B0','B0')])
    open_no_frame = full[1:-1]  # strip outer W_rest('L') and W_rest('R')!
    dead, orb, rests, dp = run_bfs(adj, is_forb, open_no_frame, max_states=150000)
    print(f"  [3b: Open-boundary (NO outer W_rest!) invalid interior (B0,B1)-(B0,B1) -> exp DEAD] dead={dead}, orbit={orb}, dp={dp}", flush=True)

    # 3c. Desynchronized Phase-2 wall (w_L=2, w_R=3, mismatched DL/DR counts at W_scan('R', 0)!)
    desync1 = (
        ('W_rest', 'L'),
        ('LL_wait', 'E', 'B1'), ('DL', 'E', 'B1'),
        ('W_scan', 'R', 0),
        ('DR', 'O', 'B1'), ('DR', 'O', 'B1'), ('LR_wait', 'O', 'B1'),
        ('W_rest', 'L')
    )
    dead, orb, rests, dp = run_bfs(adj, is_forb, desync1, max_states=50000)
    print(f"  [3c: Desync Phase-2 w_L=2(1DL), w_R=3(2DR), W_scan(R,0) -> exp DEAD] dead={dead}, orbit={orb}, dp={dp}", flush=True)

    # 3d. Desynchronized Phase-2 wall with MORE DL than DR and w_L == w_R == 2, B1 B1 forbidden!
    # Wait: if w_L=2 (2 DL, 0 LL_wait) and w_R=2 (1 DR, 1 LR_wait) at W_scan('R', 0) -> forward hits Hchk_R + LR_wait -> DEAD!
    # What if w_L=2 (1 DL, 1 LL_wait) and w_R=2 (2 DR, 0 LR_wait) at W_scan('R', 0)?!
    desync2 = (
        ('W_rest', 'L'),
        ('LL_wait', 'E', 'B1'), ('DL', 'E', 'B1'),
        ('W_scan', 'R', 0),
        ('DR', 'O', 'B1'), ('DR', 'O', 'B1'),
        ('W_rest', 'L')
    )
    dead, orb, rests, dp = run_bfs(adj, is_forb, desync2, max_states=50000)
    print(f"  [3d: Desync Phase-2 w_L=2(1DL), w_R=2(2DR), W_scan(R,0) -> exp DEAD] dead={dead}, orbit={orb}, dp={dp}", flush=True)

    # 3e. CHECK RULE-OVERLAP & DEGREE OF ADJ GRAPH IN SimLift(L) v5!
    # Check if ANY pair has >1 outgoing rule in the SAME direction (branching!) and whether any cycle has holonomy or deadlocks!
    multi = [(k, len(v)) for k, v in adj.items() if len(v) > 2]
    print(f"  [3e: Adj branching audit] pairs with degree >= 3: {len(multi)}, sample: {multi[:5]}", flush=True)


if __name__ == "__main__":
    attack_1_w1()
    attack_2_asymmetric_wall_wake()
    attack_3_open_boundary_and_4seg_racing()
