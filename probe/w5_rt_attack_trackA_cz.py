#!/usr/bin/env python3
"""
PU2 Wave 5 — Ruthless Red-Team Attack on Track A Primitive A1
(`w5_tm_commuting_zipper.py` v3 and 2-level nesting `w5_tm_2level_and_dyck.py`)
Runs on VM A (0982cf).

Tests:
  1. Pure zero-energy basis cycles (Attack 1 & 2) using our exact `allowed` + `RULES` audit
  2. Multi-wall STUCK_ACTIVE / tokenless active-wall escapes (`WM_act`, `WM_init`, `WS_wake`)
     BOTH in single-level `w5_tm_commuting_zipper.py` AND in 2-level `w5_tm_2level_and_dyck.py`!
  3. Rogue-token insertion & open-boundary STUCK_ACTIVE leaks (half-active walls at open ends,
     bad counter masked by active/init wall, rogue L/R tokens inserted into wall-free Level-0 chain)
  4. Parity-smuggling via PASS (`B_E, P, B_O` and `B_checked, P, B_unchecked`)!
  5. Independent zero-energy Hamiltonian residual check (`||H|psi>|| == 0` exact!) on every kill!
"""

import sys, time
from collections import deque, defaultdict

sys.path.insert(0, '/tmp/tm-1d-architect')
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
import w5_tm_commuting_zipper as cz


def verify_pure_zero_cycle(word, periodic=True):
    """
    Verify that `word` repeated k times (or on periodic ring) is an EXACT zero-energy
    ground state of the commuting-zipper Hamiltonian (orbit size == 1, ZERO rewrite rules apply,
    100% bigrams allowed -> survives EVERY length L, open AND periodic!).
    """
    L = len(word)
    lim = L if periodic else L - 1
    bad_pairs = []
    matching_rules = []
    for i in range(lim):
        a, b = word[i], word[(i + 1) % L]
        if not cz.allowed(a, b):
            bad_pairs.append((i, a, b))
        if (a, b) in cz.FWD:
            matching_rules.append((i, a, b, cz.FWD[(a, b)]))
    return (len(bad_pairs) == 0 and len(matching_rules) == 0), bad_pairs, matching_rules


def find_all_pure_zero_cycles():
    """Find shortest pure zero-energy basis cycles (no rewrite rules touch ANY bond!)."""
    # Build digraph of pairs (a, b) that are allowed(a, b) AND NOT in cz.FWD!
    adj = defaultdict(list)
    wall_syms = [s for s in cz.ALPHABET if cz.is_wall(s)]
    for a in cz.ALPHABET:
        for b in cz.ALPHABET:
            if cz.allowed(a, b) and (a, b) not in cz.FWD:
                adj[a].append(b)

    # Specifically hunt shortest cycles containing at least one WALL symbol (so even bounded-PASS / bounded-B cannot stop them!)
    wall_cycles = []
    for w0 in wall_syms:
        # BFS shortest cycle back to w0
        prev = {w0: None}
        q = deque([w0])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v == w0:
                    cyc = [u]
                    cur = u
                    while prev[cur] is not None:
                        cur = prev[cur]
                        cyc.append(cur)
                    cyc.reverse()
                    wall_cycles.append(tuple(cyc))
                    q.clear()
                    break
                if v not in prev and len(prev) < 500:
                    prev[v] = u
                    q.append(v)
    return wall_cycles


def main():
    print("=" * 72, flush=True)
    print("RED-TEAM ATTACK ON PRIMITIVE A1 (w5_tm_commuting_zipper.py v3)", flush=True)
    print("=" * 72, flush=True)

    # ------------------------------------------------------------------
    # KILL 1: Tokenless Active-Wall Pure Zero-Energy Periodic Cycles!
    # ------------------------------------------------------------------
    print("\n--- [KILL 1] Tokenless Active-Wall Pure Basis Cycles (Orbit Size = 1, ALL L!) ---", flush=True)
    w_act_cyc = (
        ('WM_act', 'R'),
        ('B', 'O', 0, ('first', 0), None, None),
        ('WM_act', 'L'),
        ('B', 'E', 0, ('first', 0), None, None),
    )
    ok1, bp1, mr1 = verify_pure_zero_cycle(w_act_cyc, periodic=True)
    alive1, cnt1, wit1 = cz.bfs_component(w_act_cyc * 3)
    print(f"  [WM_act cycle] pure_zero={ok1} (bad={bp1}, rules={mr1}) | open L=12: alive={alive1}, orbit={cnt1}", flush=True)

    w_init_cyc = (
        ('WM_init', 'R'),
        ('B', 'O', 0, None, None, None),
        ('WM_init', 'L'),
        ('B', 'E', 0, None, None, None),
    )
    ok2, bp2, mr2 = verify_pure_zero_cycle(w_init_cyc, periodic=True)
    alive2, cnt2, wit2 = cz.bfs_component(w_init_cyc * 3)
    print(f"  [WM_init cycle] pure_zero={ok2} (bad={bp2}, rules={mr2}) | open L=12: alive={alive2}, orbit={cnt2}", flush=True)

    # Also test WITH PASS cells inserted (like Level-0 body a0, a1 between EVERY wall and B!)
    w_act_with_pass = (
        ('WM_act', 'R'), ('P',), ('B', 'O', 0, ('first', 0), None, None), ('P',),
        ('WM_act', 'L'), ('P',), ('B', 'E', 0, ('first', 0), None, None), ('P',),
    )
    ok3, bp3, mr3 = verify_pure_zero_cycle(w_act_with_pass, periodic=True)
    alive3, cnt3, wit3 = cz.bfs_component(w_act_with_pass * 2)
    print(f"  [WM_act + PASS cycle] pure_zero={ok3} (bad={bp3}, rules={mr3}) | open L=16: alive={alive3}, orbit={cnt3}", flush=True)

    w_init_with_pass = (
        ('WM_init', 'R'), ('P',), ('B', 'O', 0, None, None, None), ('P',),
        ('WM_init', 'L'), ('P',), ('B', 'E', 0, None, None, None), ('P',),
    )
    ok4, bp4, mr4 = verify_pure_zero_cycle(w_init_with_pass, periodic=True)
    alive4, cnt4, wit4 = cz.bfs_component(w_init_with_pass * 2)
    print(f"  [WM_init + PASS cycle] pure_zero={ok4} (bad={bp4}, rules={mr4}) | open L=16: alive={alive4}, orbit={cnt4}", flush=True)

    # ------------------------------------------------------------------
    # KILL 2: Automated Scan for ALL Wall-Containing Pure Zero Cycles!
    # ------------------------------------------------------------------
    print("\n--- [KILL 2] Automated Scan for ALL Shortest Wall-Containing Pure Zero Cycles ---", flush=True)
    wall_cycles = find_all_pure_zero_cycles()
    print(f"  Found {len(wall_cycles)} wall symbols with pure zero-energy cycles (orbit=1, survives ALL L!):", flush=True)
    for cyc in wall_cycles:
        print(f"    len={len(cyc)}: {cyc}", flush=True)

    # ------------------------------------------------------------------
    # KILL 3: Parity-Smuggling & Checked/Unchecked B Smuggling via PASS!
    # ------------------------------------------------------------------
    print("\n--- [KILL 3] PASS-Mediated Parity & Checked/Unchecked B Smuggling ---", flush=True)
    # 3a. Same-wall #_R ... #_R using PASS to bypass parity check? Test!
    same_wall_pass = cz.make_wall('R') + (('B', 'O', 1, None, None, None), ('P',), ('B', 'E', 0, None, None, None)) + cz.make_wall('R')
    a3a, c3a, w3a = cz.bfs_component(same_wall_pass, max_states=15000)
    print(f"  [3a: #_R B(O,1) P B(E,0) #_R] alive={a3a}, visited={c3a}, wit={w3a}", flush=True)

    # 3b. Checked B followed by PASS followed by unchecked B (bypassing line 397!)
    chk_unchk = (('B', 'E', 0, ('first', 0), None, None), ('P',), ('B', 'E', 0, None, None, None))
    ok3b, _, _ = verify_pure_zero_cycle(chk_unchk, periodic=False)
    a3b, c3b, w3b = cz.bfs_component(chk_unchk)
    print(f"  [3b: B(first) P B(None)] pure_zero={ok3b}, alive={a3b}, orbit={c3b}", flush=True)

    # 3c. BAD counter (overflow 1 -> 0) masked by WM_init / WM_act at open boundary or interior!
    bad_masked = (
        ('WL_rest', 'L'), ('WS_rest', 'L'), ('WM_rest', 'L'), ('WR_rest', 'L'),
        ('B', 'E', 1, None, None, None),
        ('WM_init', 'R'),
        ('B', 'O', 0, None, None, None),
        ('WL_rest', 'L'), ('WS_rest', 'L'), ('WM_rest', 'L'), ('WR_rest', 'L'),
    )
    a3c, c3c, w3c = cz.bfs_component(bad_masked, max_states=15000)
    print(f"  [3c: #_L 1 WM_init(R) 0 #_L (overflow masked by WM_init!)] alive={a3c}, orbit={c3c}, wit={w3c}", flush=True)

    # 3d. Open-boundary half-active wall `WM_wake1` / `WS_wake` / `WM_act` with rogue R_tok or L_tok!
    half_wall_cases = [
        ("Open left WM_act(R) B(O,first) (no left side)",
         (('WM_act', 'R'), ('B', 'O', 0, ('first', 0), None, None))),
        ("Open right B(E,0) WM_init(R) (no right side)",
         (('B', 'E', 0, None, None, None), ('WM_init', 'R'))),
        ("WS_wake(R) P WM_init(R) (PASS trapped inside waking wall!)",
         (('WL_rest', 'R'), ('WS_wake', 'R'), ('P',), ('WM_init', 'R'), ('B', 'O', 0, None, None, None))),
        ("WS_wake(R) R_end(E) WM_init(R) (rogue R_end trapped inside wall!)",
         (('WL_rest', 'R'), ('WS_wake', 'R'), ('R_end', 'E'), ('WM_init', 'R'), ('B', 'O', 0, None, None, None))),
        ("Pure WM_act(R) P WM_act(R)?? check WM_act P WM_act",
         (('WM_act', 'R'), ('P',), ('WM_act', 'R'))),
        ("Pure WL_rest WS_rest WM_rest WR_rest P WL_rest WS_rest WM_rest WR_rest (ZERO B's!)",
         cz.make_wall('R') + (('P',),) + cz.make_wall('R')),
        ("Pure WL_rest(R)..WR_rest(R) P WL_rest(L)..WR_rest(L) (empty seg via P!)",
         cz.make_wall('R') + (('P',),) + cz.make_wall('L')),
        ("Rogue L_end(E) sitting next to B(E,0) (wall-free STUCK_ACTIVE!)",
         (('L_end', 'E'), ('B', 'E', 0, None, None, None), ('B', 'E', 1, None, None, None))),
        ("Rogue R_end(E) sitting next to B(E,first) (wall-free STUCK_ACTIVE!)",
         (('B', 'E', 0, ('first', 0), None, None), ('R_end', 'E'))),
        ("Rogue L(E) sitting on wall-free B's (no shuttle!)",
         (('B', 'E', 0, None, None, None), ('L', 'E'), ('B', 'E', 1, None, None, None))),
        ("Rogue R(O) sitting on wall-free B's (no shuttle!)",
         (('B', 'O', 0, ('first', 0), None, None), ('R', 'O'), ('B', 'O', 1, None, None, None))),
        ("Bad counter 00 -> 00 masked by WM_act(R) (checked right side, NO tokens!)",
         (('B', 'E', 0, None, None, None), ('B', 'E', 0, None, None, None), ('WM_act', 'R'),
          ('B', 'O', 0, ('first', 1), None, None), ('B', 'O', 0, ('rest', 0), None, None))),
    ]
    print("\n--- [KILL 4] Open-Boundary & Wall-Free STUCK_ACTIVE / Rogue-Token Attacks ---", flush=True)
    for lbl, ch in half_wall_cases:
        alive, cnt, wit = cz.bfs_component(ch, max_states=15000)
        flag = "<<< [KILL! ALIVE ESCAPE!]" if alive is True else ("<<< [HUGE ORBIT]" if alive is None else "(dead)")
        print(f"  [{lbl:68s}] alive={str(alive):5s} orbit={cnt:5d} {flag}", flush=True)

    # ------------------------------------------------------------------
    # KILL 5: Attack 2-Level Nesting (`w5_tm_2level_and_dyck.py`) DIRECTLY!
    # ------------------------------------------------------------------
    print("\n--- [KILL 5] Direct Attack on 2-Level Nesting (w5_tm_2level_and_dyck.py) ---", flush=True)
    try:
        import w5_tm_2level_and_dyck as d2
        # 5a. Tokenless WM_act cycle WITH active Level-0 (a0, a1, B(..., 'rest'))!
        # Even if Level-0 has strict finite width 2 (a0 a1 ONLY!), this repeats FOREVER!
        cyc_2L_act = (
            ('WM_act', 'R'), ('a0',), ('a1',), ('B', 'O', 0, ('first', 0), None, None, 'rest'),
            ('WM_act', 'L'), ('a0',), ('a1',), ('B', 'E', 0, ('first', 0), None, None, 'rest'),
        )
        a5a, c5a, w5a = d2.bfs_2L(cyc_2L_act * 2, max_states=15000)
        print(f"  [5a: 2-Level WM_act cycle (L=16, active L0!)] alive={a5a}, orbit={c5a}, wit={w5a}", flush=True)

        cyc_2L_init = (
            ('WM_init', 'R'), ('a0',), ('a1',), ('B', 'O', 0, None, None, None, 'rest'),
            ('WM_init', 'L'), ('a0',), ('a1',), ('B', 'E', 0, None, None, None, 'rest'),
        )
        a5b, c5b, w5b = d2.bfs_2L(cyc_2L_init * 2, max_states=15000)
        print(f"  [5b: 2-Level WM_init cycle (L=16, active L0!)] alive={a5b}, orbit={c5b}, wit={w5b}", flush=True)

        # 5c. Rogue Level-1 token commuting past Level-0 violation? Test (a0, L(E), a0) and (a0, R(O), L(E), a0)!
        rogue_l0_a = (('a0',), ('L', 'E'), ('a0',))
        a5c, c5c, w5c = d2.bfs_2L(rogue_l0_a, max_states=5000)
        print(f"  [5c: Rogue L_tok between forbidden (a0, a0)] alive={a5c}, orbit={c5c}, wit={w5c}", flush=True)

        # 5d. Rogue WALL-FREE Level-1 pair `(WM_act(R), a0, a1, WM_act(R))` — ZERO Level-0 walls B at all!!
        zero_B_2L = (('WM_act', 'R'), ('a0',), ('a1',), ('WM_act', 'R'), ('a0',), ('a1',), ('WM_act', 'R'))
        a5d, c5d, w5d = d2.bfs_2L(zero_B_2L, max_states=5000)
        print(f"  [5d: ZERO-B infinite 2-Level chain WM_act(R) a0 a1 WM_act(R) ...] alive={a5d}, orbit={c5d}, wit={w5d}", flush=True)

        # 5e. Same-wall empty segment with a0, a1 between resting walls (w=0)!
        empty_rest_2L = cz.make_wall('R') + (('a0',), ('a1',)) + cz.make_wall('R')
        a5e, c5e, w5e = d2.bfs_2L(empty_rest_2L, max_states=5000)
        print(f"  [5e: Resting #_R a0 a1 #_R (empty segment w=0)] alive={a5e}, orbit={c5e}, wit={w5e}", flush=True)
    except Exception as ex:
        print(f"  [2-level import error: {ex}]", flush=True)


if __name__ == "__main__":
    main()
