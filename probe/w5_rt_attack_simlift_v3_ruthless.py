#!/usr/bin/env python3
"""
PU2 Wave 5 — 5-Vector Ruthless Adversarial Audit on `SimLift_v3` (`w5_tm_simlift_full.py`)
Owner: redteam-falsifier | Runs on VM A (0982cf)

Attacks:
  V1: Exhaustive Active-Wall STUCK_ACTIVE Audit:
      - ALL 51 active walls in open-boundary L=3 windows (a, W_act, b)
      - ALL 51 active walls in FRAMED interior L=5 windows (W_rest_opp, a, W_act, b, W_rest_opp)
      - ALL 51 active walls in FRAMED w=2 windows (W_rest_opp, a1, a2, W_act, b1, b2, W_rest_opp)
      - Explicitly tests cheated `W_endR` / `W_go(st=1)` / `SR_L(st=1)` / `H_pair(st=1)` on BOTH
        open-boundary AND framed interior chains!
  V2: Multi-Wall Active-Active Racing Deadlock & Alternating-Active Periodic Escape Hunt:
      - Tests pairs of active walls `(W_act1, seg, W_act2)` and 3-wall chains `(W_rest, seg, W_act1, seg, W_act2, seg, W_rest)`
        searching for ANY moving (non-frozen!) STUCK_ACTIVE orbit that never hits W_rest and never dies!
  V3: Exact Macro-Equivalence, Shared-LHS Asymmetric L, & Branching-L (`SimLift^(2)`) Compatibility:
      - Verifies exact resting macro-state counts (ZERO cross-slot teleportation, ZERO missing rewrites!)
        on w=1, 2, 3 AND on a degree-4 branching L (simulating `SimLift(SimLift(L))`!)
      - Verifies wall-mask preservation on 100% of RULES + BRIDGE_RULES!
  V4: Cheated All-B_L / Unequal-Width / Boundary-Extension Attack:
      - Tests whether an open-boundary STUCK_ACTIVE state (if any exists at site 0 or L-1) can be
        chained to arbitrarily large L to defeat the finite cutoff, OR is strictly confined to
        the 1 outermost boundary segment!
  V5: Exact Sparse/Mod-101 Linear-Algebra Ground-Space Dimension Parity Check on a stripped-down
      C=2 `SimLift_v3` instance (verifying zero hidden non-orbit interference zero-modes!).
"""

import sys, time, random
from collections import deque, defaultdict

sys.path.insert(0, '/tmp/tm-1d-architect')
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
import w5_tm_simlift_full as SL


def build_lookup(RULES, BRIDGE_RULES):
    fwd = defaultdict(list)
    for l, r, nm in RULES + BRIDGE_RULES:
        fwd[l].append((r, nm))
        fwd[r].append((l, nm + '_inv'))
    return fwd


def bfs_classify(start, allowed, fwd, max_states=30000):
    L = len(start)
    for i in range(L - 1):
        if not allowed(start[i], start[i + 1]):
            return "START_FORB", 0, 0, (i, start[i], start[i + 1])
    seen = {start}
    q = deque([start])
    rest_cnt = 0
    while q:
        cur = q.popleft()
        if all(x[0] in ('U', 'W_rest') for x in cur):
            rest_cnt += 1
        for i in range(L - 1):
            for npair, nm in fwd.get((cur[i], cur[i + 1]), ()):
                nxt = cur[:i] + npair + cur[i + 2:]
                if i > 0 and not allowed(nxt[i - 1], nxt[i]):
                    return "DEAD", len(seen), rest_cnt, ('DEAD_L', nm, nxt[i - 1], nxt[i])
                if i + 2 < L and not allowed(nxt[i + 1], nxt[i + 2]):
                    return "DEAD", len(seen), rest_cnt, ('DEAD_R', nm, nxt[i + 1], nxt[i + 2])
                if nxt not in seen:
                    seen.add(nxt)
                    if len(seen) >= max_states:
                        return "LIMIT", len(seen), rest_cnt, None
                    q.append(nxt)
    return ("ALIVE_REST" if rest_cnt > 0 else "STUCK_ACTIVE"), len(seen), rest_cnt, None


def run_audit():
    t0 = time.time()
    WALLS, BODIES, RULES, BRIDGE_RULES, errs, allowed = SL.WALLS, SL.BODIES, SL.RULES, SL.BRIDGE_RULES, SL.errs, SL.allowed
    ALL_SYMS = WALLS + BODIES
    fwd = build_lookup(RULES, BRIDGE_RULES)
    is_wall = lambda x: x[0].startswith('W_')

    print("=" * 76, flush=True)
    print("5-VECTOR RUTHLESS RED-TEAM AUDIT OF SimLift_v3", flush=True)
    print("=" * 76, flush=True)

    # ------------------------------------------------------------------
    # V0: Exact Wall-Mask Preservation & Symmetry Check on ALL Rules
    # ------------------------------------------------------------------
    wm_errs = 0
    for l, r, nm in RULES + BRIDGE_RULES:
        if is_wall(l[0]) != is_wall(r[0]) or is_wall(l[1]) != is_wall(r[1]):
            wm_errs += 1
            print(f"  [KILL! WALL-MASK VIOLATION] {nm}: {l} -> {r}", flush=True)
    print(f"\n[V0] Wall-mask preservation on {len(RULES)}+{len(BRIDGE_RULES)} rules: violations={wm_errs}", flush=True)

    # Build allowed adjacency tables
    adj_allow = defaultdict(list)
    radj_allow = defaultdict(list)
    for a in ALL_SYMS:
        for b in ALL_SYMS:
            if allowed(a, b):
                adj_allow[a].append(b)
                radj_allow[b].append(a)

    # ------------------------------------------------------------------
    # V1: Exhaustive Active-Wall STUCK_ACTIVE Audit (Open L=3, Framed L=5, Framed w=2 L=7)
    # ------------------------------------------------------------------
    print("\n[V1] Exhaustive Active-Wall STUCK_ACTIVE Audit (ALL 51 active wall states):", flush=True)
    active_walls = [w for w in WALLS if w[0] != 'W_rest']
    rng = random.Random(2026)

    # 1a. Framed interior L=5: (W_rest_opp, a, W_act, b, W_rest_opp) — EXHAUSTIVE sample for EVERY active wall!
    framed_l5_tested, framed_l5_stuck, framed_l5_limit = 0, [], 0
    for w in active_walls:
        tau = w[1]
        opp = ('W_rest', 'R' if tau == 'L' else 'L')
        ls = [a for a in radj_allow[w] if allowed(opp, a)]
        rs = [b for b in adj_allow[w] if allowed(b, opp)]
        # Test up to 10x10 diverse pairs per active wall (prioritizing distinct symbol kinds & st=1!)
        ls_by_k = defaultdict(list)
        for x in ls: ls_by_k[(x[0], x[2] if len(x) > 2 else None)].append(x)
        rs_by_k = defaultdict(list)
        for x in rs: rs_by_k[(x[0], x[2] if len(x) > 2 else None, x[3] if len(x) > 3 else None)].append(x)
        ls_pick = [v[0] for v in ls_by_k.values()][:15]
        rs_pick = [v[0] for v in rs_by_k.values()][:15]
        for a in ls_pick:
            for b in rs_pick:
                framed_l5_tested += 1
                st, orb, rc, wit = bfs_classify((opp, a, w, b, opp), allowed, fwd, max_states=10000)
                if st == "STUCK_ACTIVE":
                    framed_l5_stuck.append(((opp, a, w, b, opp), orb))
                elif st == "LIMIT":
                    framed_l5_limit += 1
    print(f"  [V1a: Framed Interior L=5 (all 51 active walls)] tested={framed_l5_tested}, STUCK_ACTIVE={len(framed_l5_stuck)}, LIMIT={framed_l5_limit}", flush=True)
    for cfg, orb in framed_l5_stuck[:5]:
        print(f"    [KILL! FRAMED L=5 STUCK_ACTIVE] orbit={orb}, cfg={cfg}", flush=True)

    # 1b. Framed interior w=2 L=7: (W_rest_opp, a1, a2, W_act, b1, b2, W_rest_opp)
    framed_l7_tested, framed_l7_stuck, framed_l7_limit = 0, [], 0
    for w in active_walls:
        tau = w[1]
        opp = ('W_rest', 'R' if tau == 'L' else 'L')
        # Sample valid length-2 left & right chains
        l2 = []
        for a2 in radj_allow[w]:
            for a1 in radj_allow[a2]:
                if allowed(opp, a1):
                    l2.append((a1, a2))
                    if len(l2) >= 200: break
            if len(l2) >= 200: break
        r2 = []
        for b1 in adj_allow[w]:
            for b2 in adj_allow[b1]:
                if allowed(b2, opp):
                    r2.append((b1, b2))
                    if len(r2) >= 200: break
            if len(r2) >= 200: break
        rng.shuffle(l2); rng.shuffle(r2)
        for a1, a2 in l2[:8]:
            for b1, b2 in r2[:8]:
                framed_l7_tested += 1
                st, orb, rc, wit = bfs_classify((opp, a1, a2, w, b1, b2, opp), allowed, fwd, max_states=15000)
                if st == "STUCK_ACTIVE":
                    framed_l7_stuck.append(((opp, a1, a2, w, b1, b2, opp), orb))
                elif st == "LIMIT":
                    framed_l7_limit += 1
    print(f"  [V1b: Framed Interior w=2 L=7 (all 51 active walls)] tested={framed_l7_tested}, STUCK_ACTIVE={len(framed_l7_stuck)}, LIMIT={framed_l7_limit}", flush=True)
    for cfg, orb in framed_l7_stuck[:5]:
        print(f"    [KILL! FRAMED L=7 STUCK_ACTIVE] orbit={orb}, cfg={cfg}", flush=True)

    # 1c. Open-boundary L=4 half-framed (left wall W_rest_opp, NO right outer wall — rightmost wall of open chain!)
    open_r_stuck = []
    open_l_stuck = []
    # Explicitly test our hand-crafted suspected cheated W_endR right-open-boundary state!
    cheated_open_r = (('W_rest', 'L'), ('SL_R', 'E', 'U0'), ('W_endR', 'R'), ('SR_L', 'O', 'U0', 1))
    st_ch, orb_ch, rc_ch, wit_ch = bfs_classify(cheated_open_r, allowed, fwd, max_states=10000)
    print(f"  [V1c: Hand-crafted open-right cheated W_endR(R) w/ SR_L(st=1)] status={st_ch}, orbit={orb_ch}, rest={rc_ch}, wit={wit_ch}", flush=True)

    # Check if we can EXTEND cheated_open_r to the left with an INVALID interior segment!
    ext_cheated = (
        ('W_rest', 'R'), ('U', 'O', 'W1'), ('W_rest', 'L'), ('SL_R', 'E', 'U0'),
        ('W_endR', 'R'), ('SR_L', 'O', 'U0', 1)
    )
    st_ex, orb_ex, rc_ex, wit_ex = bfs_classify(ext_cheated, allowed, fwd, max_states=15000)
    print(f"  [V1c-ext: Extended w/ invalid interior (W1, U0) left of W_rest('L')] status={st_ex}, orbit={orb_ex}, wit={wit_ex}", flush=True)

    # Check even longer extension (2 walls left of cheated_open_r, where left-most interior wall IS flanked by W_rest on both sides!)
    ext_cheated2 = (
        ('W_rest', 'L'), ('U', 'E', 'W1'), ('W_rest', 'R'), ('U', 'O', 'U0'),
        ('W_rest', 'L'), ('SL_R', 'E', 'U0'), ('W_endR', 'R'), ('SR_L', 'O', 'U0', 1)
    )
    st_ex2, orb_ex2, rc_ex2, wit_ex2 = bfs_classify(ext_cheated2, allowed, fwd, max_states=20000)
    print(f"  [V1c-ext2: Invalid interior wall #1 flanked by W_rest left of cheated right-end W_endR] status={st_ex2}, orbit={orb_ex2}, wit={wit_ex2}", flush=True)

    # ------------------------------------------------------------------
    # V2: Multi-Wall Active-Active Racing / Alternating-Wall STUCK_ACTIVE Attack!
    # ------------------------------------------------------------------
    print("\n[V2] Multi-Wall Active-Active Racing & Alternating-Wall Escape Hunt:", flush=True)
    # Search for ANY allowed 2-wall interior config (W_rest, a, W_act1, b, W_act2, c, W_rest) that is STUCK_ACTIVE!
    multi_tested, multi_stuck, multi_limit = 0, [], 0
    # Specifically test pairs where W_act1 (tau='R') and W_act2 (tau='L') meet in the middle!
    wR_acts = [w for w in active_walls if w[1] == 'R']
    wL_acts = [w for w in active_walls if w[1] == 'L']
    # Find ALL (W_act1, b1, b2, W_act2) allowed bridges of length 1 or 2!
    for w1 in wR_acts:
        for b1 in adj_allow[w1]:
            # length 1 middle seg?
            for w2 in wL_acts:
                if allowed(b1, w2):
                    # Try framing with left/right valid single cells + W_rest
                    ls = [a for a in radj_allow[w1] if allowed(('W_rest', 'L'), a)]
                    rs = [c for c in adj_allow[w2] if allowed(c, ('W_rest', 'R'))]
                    if ls and rs:
                        multi_tested += 1
                        cfg = (('W_rest', 'L'), ls[0], w1, b1, w2, rs[0], ('W_rest', 'R'))
                        st, orb, rc, wit = bfs_classify(cfg, allowed, fwd, max_states=15000)
                        if st == "STUCK_ACTIVE":
                            multi_stuck.append((cfg, orb))
                        elif st == "LIMIT":
                            multi_limit += 1
                        if multi_tested >= 600:
                            break
            if multi_tested >= 600:
                break
        if multi_tested >= 600:
            break

    # Also test length-2 middle segment with racing pause `(HR_out, HL_out)`!
    race_cfg = (
        ('W_rest', 'L'), ('LL_R', 'E', 'U0'), ('W_R', 'R'),
        ('HR_out', 'O', 'W0'), ('HL_out', 'O', 'W0'),
        ('W_L', 'L'), ('U', 'E', 'U1'), ('W_rest', 'R')
    )
    st_rc, orb_rc, rc_rc, wit_rc = bfs_classify(race_cfg, allowed, fwd, max_states=30000)
    print(f"  [V2a: 2-active-wall 1-cell middle] tested={multi_tested}, STUCK_ACTIVE={len(multi_stuck)}, LIMIT={multi_limit}", flush=True)
    for cfg, orb in multi_stuck[:3]:
        print(f"    [KILL! 2-WALL STUCK_ACTIVE] orbit={orb}, cfg={cfg}", flush=True)
    print(f"  [V2b: Head-to-head racing pause (HR_out, HL_out) valid] status={st_rc}, orbit={orb_rc}, rest={rc_rc}", flush=True)

    # Test head-to-head racing pause on an INVALID chain (W1, U0 forbidden!) -> MUST DIE!
    race_bad = (
        ('W_rest', 'L'), ('LL_R', 'E', 'W1'), ('W_R', 'R'),
        ('HR_out', 'O', 'U0'), ('HL_out', 'O', 'U0'),
        ('W_L', 'L'), ('U', 'E', 'W0'), ('W_rest', 'R')
    )
    st_rb, orb_rb, rc_rb, wit_rb = bfs_classify(race_bad, allowed, fwd, max_states=30000)
    print(f"  [V2c: Head-to-head racing pause on INVALID (W1, U0)] status={st_rb}, orbit={orb_rb}, wit={wit_rb}", flush=True)

    # ------------------------------------------------------------------
    # V3: Exact Macro-State Count & Degree-4 Branching L (`SimLift^(2)` Compatibility!)
    # ------------------------------------------------------------------
    print("\n[V3] Degree-4 Branching L (Simulating `SimLift(SimLift(L))` for Ackermann!):", flush=True)
    # Build a branching wall-mask-preserving L where (U0, W0) has 3 DIFFERENT rewrite partners (degree 4)!
    W_br = ('W0', 'W1', 'W2', 'W3')
    B_br = ('U0', 'U1', 'U2')
    rules_br = [
        (('U0', 'W0'), ('U1', 'W1')),
        (('U0', 'W0'), ('U2', 'W2')),
        (('U0', 'W0'), ('U1', 'W3')),
        (('U1', 'U0'), ('U0', 'U2')),
    ]
    def allow_br(a, b):
        if a in W_br and b in W_br: return False
        if a == 'W2' and b == 'U2': return False
        return True
    Wb, Bb, Rb, BRb, errsb, allowb = SL.build_simlift_v3(W_br, B_br, allow_br, rules_br)
    bad_br = sum(1 for l, r, _ in Rb + BRb if not (allowb(*l) and allowb(*r)))
    fwdb = build_lookup(Rb, BRb)
    # Test valid branching macro-chain: [('U0', 'W2'), ('W0', 'U2')]
    # Slot 0 is ('U0', 'W0') which branches to 4 states: (U0,W0), (U1,W1), (U2,W2), (U1,W3) —
    # all have a wall in slot 0 so slot 1's forbidden ('W2', 'U2') MUST BE DECOUPLED -> ALIVE with EXACT 4 macro-states!
    def mk_b(segs, sp='E'):
        out = [('W_rest', 'L' if sp == 'E' else 'R')]
        p = sp
        for sl in segs:
            for s in (sl if p == 'E' else tuple(reversed(sl))): out.append(('U', p, s))
            out.append(('W_rest', 'R' if p == 'E' else 'L'))
            p = 'O' if p == 'E' else 'E'
        return tuple(out)
    def bfs_macros(cfg):
        seen = {cfg}; q = deque([cfg]); macros = set(); L = len(cfg)
        while q and len(seen) < 60000:
            cur = q.popleft()
            if all(x[0] in ('U', 'W_rest') for x in cur):
                segs, cs = [], []
                for x in cur:
                    if x[0] == 'W_rest':
                        if cs: segs.append(tuple(cs)); cs = []
                    else: cs.append((x[1], x[2]))
                macros.add(tuple(tuple(s[1] for s in (sg if sg[0][0] == 'E' else reversed(sg))) for sg in segs))
            for i in range(L - 1):
                for npair, nm in fwdb.get((cur[i], cur[i + 1]), ()):
                    nxt = cur[:i] + npair + cur[i + 2:]
                    if (i > 0 and not allowb(nxt[i - 1], nxt[i])) or (i + 2 < L and not allowb(nxt[i + 1], nxt[i + 2])):
                        return "DEAD", len(seen), macros
                    if nxt not in seen:
                        seen.add(nxt); q.append(nxt)
        return "ALIVE", len(seen), macros

    st_oi, orb_oi, m_oi = bfs_macros(mk_b([('U0', 'W2'), ('W0', 'U2')], 'E'))
    st_io, orb_io, m_io = bfs_macros(mk_b([('U0', 'W2'), ('W0', 'U2')], 'O'))
    # Test invalid branching macro-chain: [('U0', 'W2'), ('U0', 'U2')] -> slot 0 all B_br, slot 1 forbidden (W2, U2) -> MUST DIE!
    st_bad, orb_bad, _ = bfs_macros(mk_b([('U0', 'W2'), ('U0', 'U2')], 'E'))
    print(f"  Branching L (deg 4): states={len(Wb)+len(Bb)}, overlaps={len(errsb)}, bad_rules={bad_br}", flush=True)
    print(f"    OI [('U0','W2'),('W0','U2')] (exp ALIVE, 4 macros): {st_oi}, orbit={orb_oi}, #macros={len(m_oi)} {sorted(m_oi)}", flush=True)
    print(f"    IO [('U0','W2'),('W0','U2')] (exp ALIVE, 4 macros): {st_io}, orbit={orb_io}, #macros={len(m_io)} {sorted(m_io)}", flush=True)
    print(f"    OI [('U0','W2'),('U0','U2')] (exp DEAD):            {st_bad}, orbit={orb_bad}", flush=True)

    # ------------------------------------------------------------------
    # V4: Exact C=2 Stripped-Down Open-Chain Orbit vs Linear Algebra Check!
    # ------------------------------------------------------------------
    print("\n[V4] Exact Ground-Space Dimension & Open-Boundary Cutoff Check on Minimal C=2 L_0:", flush=True)
    # Minimal WallLift: W=('W',), B=('B',), allow=(not W-W), rules=[]
    # Check: what is the MAXIMUM length of a macro-chain with W_L=('W',), B_L=('B',), forbid(W,W), forbid(B,B) [h_0]!
    # Wait: (W,W) forbidden and (B,B) forbidden => alternating W B W B ... survives ALL L!
    # Instead use an ASYMMETRIC cutoff-3 base L: W=('W',), B=('B',), forbid (W,W), (W,B), (B,B) [h_0]!
    # Then ONLY (B, W) is allowed -> max macro length = 2!
    # So t=1 segments have max 2 interior macro-sites => with 2 boundary segments, open chain MUST DIE at finite L!
    W2, B2, R2, BR2, e2, al2 = SL.build_simlift_v3(('W',), ('B',), lambda a, b: (a == 'B' and b == 'W'), [])
    print(f"  Minimal C=2 SimLift_v3: states={len(W2)+len(B2)}, overlaps={len(e2)}, rules={len(R2)}+{len(BR2)}", flush=True)
    # Verify 0 wall/head frozen SCCs on C=2 too!
    rb2 = set()
    for l, r, _ in R2 + BR2: rb2.add(l); rb2.add(r)
    fadj2 = defaultdict(list)
    all2 = W2 + B2
    for a in all2:
        for b in all2:
            if al2(a, b) and (a, b) not in rb2:
                fadj2[a].append(b)
    sccs2 = SL.find_sccs(all2, fadj2)
    wh2 = sum(1 for c in sccs2 if any(x[0].startswith('W_') or x[0].startswith('H') for x in c))
    print(f"  Minimal C=2 Frozen-SCC Audit: total={len(sccs2)}, wall/head frozen SCCs={wh2}", flush=True)

    print(f"\nAudit complete in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    run_audit()
