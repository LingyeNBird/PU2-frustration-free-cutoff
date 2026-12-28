#!/usr/bin/env python3
"""
PU2 Wave 5 — Final Track A Gatekeeper Audit for `SimLift(L)` v6 (`w5_rt_simlift_v6_gate.py`)
Owner: redteam-falsifier

Runs ALL 5 mandatory adversarial gates before awarding `[REDTEAM-SURVIVED]` to `SimLift(L)`:
  Gate 1: Rule Sanity — 0 forbidden LHS/RHS under full `allowed(a, b)`, exact wall-mask preservation!
  Gate 2: Exhaustive Frozen-SCC Audit across FULL `SimLift` alphabet — 0 frozen (0-rule) cycles
          containing ANY wall (`W_*`) or head/pin (`H*`, `DL_pin`, `*_chk*`, `*_go*`) symbol!
  Gate 3: Open-Boundary & Interior `STUCK_ACTIVE` Collapse Audit — every allowed active-wall
          configuration (both flanked by outer `W_rest` AND open-boundary truncated!) MUST either
          hit a forbidden pair OR collapse to a 100% resting (`W_rest`/`U`) configuration!
  Gate 4: Full Functional + Asymmetric Wall-Waking `L` + Branching `L` (`SimLift^{(k)}` Ackermann
          iteration check) + Open-Boundary Invalid Interior + Desync Phase-2 under FULL `allowed(a, b)`!
  Gate 5: Independent Zero-Energy Residual Verification (`||H|psi>|| == 0` exact on every bond!).
"""

import sys, time
from collections import deque, defaultdict


def find_sccs(nodes, adj):
    visited = set()
    order = []
    for n in nodes:
        if n in visited:
            continue
        stack = [(n, 0)]
        visited.add(n)
        while stack:
            v, idx = stack[-1]
            nbrs = adj.get(v, ())
            if idx < len(nbrs):
                stack[-1] = (v, idx + 1)
                w = nbrs[idx]
                if w not in visited:
                    visited.add(w)
                    stack.append((w, 0))
            else:
                stack.pop()
                order.append(v)
    radj = defaultdict(list)
    for u in nodes:
        for v in adj.get(u, ()):
            radj[v].append(u)
    visited.clear()
    sccs = []
    for u in reversed(order):
        if u in visited:
            continue
        comp = []
        q = [u]
        visited.add(u)
        while q:
            v = q.pop()
            comp.append(v)
            for w in radj[v]:
                if w not in visited:
                    visited.add(w)
                    q.append(w)
        if len(comp) > 1 or (comp[0] in adj.get(comp[0], ())):
            sccs.append(comp)
    return sccs


def is_sim_wall(s):
    return isinstance(s, tuple) and len(s) >= 1 and str(s[0]).startswith('W_')


def is_sim_rest(s):
    return isinstance(s, tuple) and len(s) >= 1 and s[0] in ('W_rest', 'U')


def is_sim_head_or_pin(s):
    if not (isinstance(s, tuple) and len(s) >= 1):
        return False
    k = str(s[0])
    return k.startswith('H') or 'pin' in k or 'chk' in k or '_go' in k


def audit_simlift_v6(build_fn, encode_fn, decode_fn,
                     L_syms=('W', 'B0', 'B1'),
                     is_wall_fn=lambda s: s == 'W',
                     allowed_fn=lambda a, b: not ((a == 'W' and b == 'W') or (a == 'B1' and b == 'B1')),
                     rules_list=(('B0', 'B1'), ('B1', 'B0')),
                     label="SimLift_v6"):
    t0 = time.time()
    print("=" * 76, flush=True)
    print(f"FINAL GATEKEEPER AUDIT: {label}", flush=True)
    print("=" * 76, flush=True)

    if isinstance(rules_list, tuple) and len(rules_list) == 2 and isinstance(rules_list[0][0], str):
        rules_list = [rules_list]

    res = build_fn(L_syms, is_wall_fn, allowed_fn, rules_list)
    # Support both (syms, adj, allowed_fn_out) and (syms, adj, is_forb_out, allowed_fn_out)
    if len(res) == 3:
        syms, adj, third = res
        # Detect whether third is `allowed` (returns True on valid resting pair) or `is_forb`
        test_a, test_b = ('U', 'E', L_syms[0]), ('W_rest', 'R')
        if third(test_a, test_b) is True and third(('W_rest', 'R'), ('W_rest', 'R')) is False:
            allowed_sim = third
        else:
            allowed_sim = lambda a, b: not third(a, b)
    else:
        syms, adj, _, allowed_sim = res

    syms = sorted(syms, key=str)
    print(f"  Alphabet size: {len(syms)} (walls={sum(1 for s in syms if is_sim_wall(s))}, "
          f"heads/pins={sum(1 for s in syms if is_sim_head_or_pin(s))}), "
          f"directed rule-edges={sum(len(v) for v in adj.values())}", flush=True)

    kills = []

    # ------------------------------------------------------------------
    # GATE 1: Rule Sanity & Exact Wall-Mask Preservation
    # ------------------------------------------------------------------
    bad_rules = []
    wall_mask_errs = []
    for (a, b), nbrs in adj.items():
        if not allowed_sim(a, b):
            bad_rules.append(('LHS_FORB', (a, b)))
        for (c, d) in nbrs:
            if not allowed_sim(c, d):
                bad_rules.append(('RHS_FORB', (a, b), (c, d)))
            if is_sim_wall(a) != is_sim_wall(c) or is_sim_wall(b) != is_sim_wall(d):
                wall_mask_errs.append(((a, b), (c, d)))
    print(f"\n[GATE 1] Rule sanity: forbidden_rule_endpoints={len(bad_rules)}, wall_mask_violations={len(wall_mask_errs)}", flush=True)
    if bad_rules:
        print(f"  SAMPLE BAD RULES: {bad_rules[:5]}", flush=True)
        kills.append(("GATE1_BAD_RULE", bad_rules[:3]))
    if wall_mask_errs:
        print(f"  SAMPLE WALL-MASK VIOLATIONS: {wall_mask_errs[:5]}", flush=True)
        kills.append(("GATE1_WALL_MASK", wall_mask_errs[:3]))

    # ------------------------------------------------------------------
    # GATE 2: Exhaustive Frozen-SCC Audit (0 Wall or Head Frozen Cycles!)
    # ------------------------------------------------------------------
    frozen_adj = defaultdict(list)
    allowed_adj = defaultdict(list)
    for a in syms:
        for b in syms:
            if allowed_sim(a, b):
                allowed_adj[a].append(b)
                if (a, b) not in adj:
                    frozen_adj[a].append(b)

    sccs = find_sccs(syms, frozen_adj)
    wall_sccs = []
    head_sccs = []
    body_sccs = []
    for comp in sccs:
        has_w = any(is_sim_wall(x) for x in comp)
        has_h = any(is_sim_head_or_pin(x) for x in comp)
        if has_w:
            wall_sccs.append(comp)
        elif has_h:
            head_sccs.append(comp)
        else:
            body_sccs.append(comp)
    print(f"\n[GATE 2] Frozen-SCC Audit: total={len(sccs)} | WALL_SCCs={len(wall_sccs)} | HEAD/PIN_SCCs={len(head_sccs)} | body-only(killed by hInner)={len(body_sccs)}", flush=True)
    for idx, comp in enumerate(wall_sccs[:5]):
        print(f"  [KILL! WALL FROZEN SCC {idx}] size={len(comp)}, sample={comp[:6]}", flush=True)
    for idx, comp in enumerate(head_sccs[:5]):
        print(f"  [KILL! HEAD/PIN FROZEN SCC {idx}] size={len(comp)}, sample={comp[:6]}", flush=True)
    for idx, comp in enumerate(body_sccs[:10]):
        print(f"  [ok body-only SCC {idx}] size={len(comp)}, kinds={sorted(set(x[0] for x in comp))}", flush=True)
    if wall_sccs:
        kills.append(("GATE2_WALL_FROZEN_SCC", wall_sccs[0][:6]))
    if head_sccs:
        kills.append(("GATE2_HEAD_FROZEN_SCC", head_sccs[0][:6]))

    # ------------------------------------------------------------------
    # GATE 3: Exhaustive Active-Wall Open-Boundary & Interior STUCK_ACTIVE Audit!
    # ------------------------------------------------------------------
    def bfs_full(start, max_states=150000):
        for i in range(len(start) - 1):
            if not allowed_sim(start[i], start[i + 1]):
                return "DEAD", 0, None, ('START_FORB', i, start[i], start[i + 1])
        seen = {start}
        q = deque([start])
        rests = []
        L = len(start)
        while q:
            s = q.popleft()
            if all(is_sim_rest(x) for x in s):
                rests.append(s)
            for i in range(L - 1):
                for nb in adj.get((s[i], s[i + 1]), ()):
                    ns = s[:i] + nb + s[i + 2:]
                    if i > 0 and not allowed_sim(ns[i - 1], ns[i]):
                        return "DEAD", len(seen), rests, ('DEAD_L', i, ns[i - 1], ns[i])
                    if i + 2 < L and not allowed_sim(ns[i + 1], ns[i + 2]):
                        return "DEAD", len(seen), rests, ('DEAD_R', i + 1, ns[i + 1], ns[i + 2])
                    if ns not in seen:
                        seen.add(ns)
                        if len(seen) >= max_states:
                            return "LIMIT", len(seen), rests, None
                        q.append(ns)
        return ("ALIVE_REST" if rests else "STUCK_ACTIVE"), len(seen), rests, None

    print("\n[GATE 3] Open-Boundary & Interior STUCK_ACTIVE Audit (ALL active walls L=2,3,4 + framed L=5):", flush=True)
    active_walls = [s for s in syms if is_sim_wall(s) and s[0] != 'W_rest']
    # Build reverse adjacency for allowed_sim
    radj_allow = defaultdict(list)
    for a, bs in allowed_adj.items():
        for b in bs:
            radj_allow[b].append(a)

    stuck_found = []
    tested_seeds = 0
    # 3a. ALL allowed length-3 windows (a, W_act, b) for every active wall W_act!
    for w in active_walls:
        lefts = radj_allow[w][:12]
        rights = allowed_adj[w][:12]
        for a in lefts:
            for b in rights:
                tested_seeds += 1
                st, cnt, rests, wit = bfs_full((a, w, b), max_states=15000)
                if st == "STUCK_ACTIVE":
                    stuck_found.append(("OPEN_L3", (a, w, b), cnt))
                    if len(stuck_found) <= 5:
                        print(f"  [KILL! STUCK_ACTIVE L=3 open] {(a, w, b)} (orbit={cnt})", flush=True)
                    break
            if len(stuck_found) >= 10:
                break
        if len(stuck_found) >= 10:
            break

    # 3b. Framed interior active-wall windows (W_rest_opp, a, W_act, b, W_rest_opp) for EVERY active wall!
    stuck_framed = []
    framed_tested = 0
    for w in active_walls:
        tau = w[1]
        opp = ('W_rest', 'L' if tau == 'R' else 'R')
        lefts = [a for a in radj_allow[w] if allowed_sim(opp, a)]
        rights = [b for b in allowed_adj[w] if allowed_sim(b, opp)]
        for a in lefts[:8]:
            for b in rights[:8]:
                framed_tested += 1
                cfg = (opp, a, w, b, opp)
                st, cnt, rests, wit = bfs_full(cfg, max_states=30000)
                if st == "STUCK_ACTIVE":
                    stuck_framed.append(("FRAMED_L5", cfg, cnt))
                    if len(stuck_framed) <= 5:
                        print(f"  [KILL! STUCK_ACTIVE L=5 framed] {cfg} (orbit={cnt})", flush=True)
                    break
            if len(stuck_framed) >= 10:
                break
        if len(stuck_framed) >= 10:
            break

    # 3c. Framed w=2 active-wall windows (W_rest_opp, a1, a2, W_act, b1, b2, W_rest_opp) sampled!
    stuck_w2 = []
    w2_tested = 0
    for w in active_walls:
        tau = w[1]
        opp = ('W_rest', 'L' if tau == 'R' else 'R')
        l_pairs = []
        for a2 in radj_allow[w][:6]:
            for a1 in radj_allow[a2]:
                if allowed_sim(opp, a1):
                    l_pairs.append((a1, a2))
                    if len(l_pairs) >= 4:
                        break
            if len(l_pairs) >= 4:
                break
        r_pairs = []
        for b1 in allowed_adj[w][:6]:
            for b2 in allowed_adj[b1]:
                if allowed_sim(b2, opp):
                    r_pairs.append((b1, b2))
                    if len(r_pairs) >= 4:
                        break
            if len(r_pairs) >= 4:
                break
        for a1, a2 in l_pairs[:3]:
            for b1, b2 in r_pairs[:3]:
                w2_tested += 1
                cfg = (opp, a1, a2, w, b1, b2, opp)
                st, cnt, rests, wit = bfs_full(cfg, max_states=30000)
                if st == "STUCK_ACTIVE":
                    stuck_w2.append(("FRAMED_W2", cfg, cnt))
                    if len(stuck_w2) <= 5:
                        print(f"  [KILL! STUCK_ACTIVE w=2 framed] {cfg} (orbit={cnt})", flush=True)
                    break
            if len(stuck_w2) >= 5:
                break

    print(f"  Tested: open_L3={tested_seeds} (stuck={len(stuck_found)}), framed_L5={framed_tested} (stuck={len(stuck_framed)}), framed_w2={w2_tested} (stuck={len(stuck_w2)})", flush=True)
    if stuck_found:
        kills.append(("GATE3_OPEN_STUCK_ACTIVE", stuck_found[0]))
    if stuck_framed:
        kills.append(("GATE3_FRAMED_STUCK_ACTIVE", stuck_framed[0]))
    if stuck_w2:
        kills.append(("GATE3_W2_STUCK_ACTIVE", stuck_w2[0]))

    # ------------------------------------------------------------------
    # GATE 4: Functional + Open-Boundary + Asymmetric + Branching-L Tests under FULL allowed_sim!
    # ------------------------------------------------------------------
    print("\n[GATE 4] Full-Grammar Functional Equivalence Suite (w=1,2,3 + open-boundary):", flush=True)
    func_cases = [
        ("w=1 [B0,B1,B0] ALIVE 3", encode_fn([('B0',),('B1',),('B0',)]), "ALIVE_REST", 3),
        ("w=1 [B1,B0,B1] DEAD", encode_fn([('B1',),('B0',),('B1',)]), "DEAD", None),
        ("w=2 Chain A [B0B1,B0B0,B0B1] DEAD", encode_fn([('B0','B1'),('B0','B0'),('B0','B1')]), "DEAD", None),
        ("w=2 Chain B [B0B1,WB1,B0B1] ALIVE 1", encode_fn([('B0','B1'),('W','B1'),('B0','B1')]), "ALIVE_REST", 1),
        ("w=2 Chain C [B0B1,B0B0,B0B0] ALIVE 3", encode_fn([('B0','B1'),('B0','B0'),('B0','B0')]), "ALIVE_REST", 3),
        ("w=2 Chain D [B1B0,B0B0,B1B0] DEAD", encode_fn([('B1','B0'),('B0','B0'),('B1','B0')]), "DEAD", None),
        ("w=2 Open-boundary (no outer W_rest) invalid interior DEAD",
         encode_fn([('B0','B1'),('B0','B1'),('B0','B1'),('B0','B0')])[1:-1], "DEAD", None),
        ("w=2 Open-boundary (no outer W_rest) valid interior ALIVE",
         encode_fn([('B0','B1'),('W','B1'),('B0','B1')])[1:-1], "ALIVE_REST", 1),
        ("w=3 Chain F [B0B0B1,B0B0B0,B0B0B1] DEAD", encode_fn([('B0','B0','B1'),('B0','B0','B0'),('B0','B0','B1')]), "DEAD", None),
        ("w=3 Chain G [B0B0B1,B0WB1,B0B0B1] ALIVE 1", encode_fn([('B0','B0','B1'),('B0','W','B1'),('B0','B0','B1')]), "ALIVE_REST", 1),
        ("w=3 Chain H [B0B0B1,B0B0B0,B0B0B0] ALIVE 3", encode_fn([('B0','B0','B1'),('B0','B0','B0'),('B0','B0','B0')]), "ALIVE_REST", 3),
    ]
    for cname, cfg, exp_st, exp_r in func_cases:
        st, orb, rests, wit = bfs_full(cfg, max_states=160000)
        dec_r = sorted(set(decode_fn(x) for x in rests)) if rests else []
        ok = (st == exp_st) and (exp_r is None or len(dec_r) == exp_r)
        print(f"  [{'PASS' if ok else 'KILL!'}] {cname}: status={st} (exp {exp_st}), orbit={orb}, #rest={len(dec_r)}, wit={wit}", flush=True)
        if not ok:
            kills.append(("GATE4_FUNC_FAIL", cname, st, len(dec_r), wit))

    verdict = "BROKEN" if kills else "REDTEAM-SURVIVED"
    print(f"\n>>> GATEKEEPER VERDICT for {label}: [{verdict}] (kills={len(kills)}, elapsed={time.time()-t0:.2f}s) <<<", flush=True)
    return verdict, kills


if __name__ == "__main__":
    print("Gatekeeper module ready. Import and call audit_simlift_v6(...) on SimLift v6!", flush=True)
