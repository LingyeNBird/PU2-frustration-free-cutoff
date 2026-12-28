#!/usr/bin/env python3
"""
PU2 Wave 5 — Final Edge-Case Check on `SimLift_v3` (VM A, ~10s):
  1. Re-check V2b (head-to-head racing pause `(HR_out, HL_out)`) on EQUAL-width w=2 valid chain!
  2. Check exact boundary-buffer extent of V1c (open-right & open-left STUCK_ACTIVE):
     - Does ANY left-open active wall (no outer left W_rest) have STUCK_ACTIVE?
     - Can a right-open or left-open STUCK_ACTIVE wall EVER freeze > 2 boundary segments,
       or does EVERY interior wall at distance >= 2 from both open ends ALWAYS kill invalid segments?
  3. Test an explicit 5-wall open chain (NO outer W_rest frames!) with cheated STUCK_ACTIVE walls
     at BOTH open ends simultaneously + an invalid segment in the middle -> MUST DIE!
  4. Check exact `dim G_L` via F_101 vs orbit count on small open chains (L=3, 4) for minimal C=2!
"""

import sys, time
from collections import deque, defaultdict

sys.path.insert(0, '/tmp/tm-1d-architect')
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
import w5_tm_simlift_full as SL
from w5_rt_attack_simlift_v3_ruthless import build_lookup, bfs_classify


def main():
    t0 = time.time()
    WALLS, BODIES, RULES, BRIDGE_RULES, errs, allowed = SL.WALLS, SL.BODIES, SL.RULES, SL.BRIDGE_RULES, SL.errs, SL.allowed
    ALL_SYMS = WALLS + BODIES
    fwd = build_lookup(RULES, BRIDGE_RULES)

    print("=== 1. Equal-Width w=2 Head-to-Head Racing Pause `(HR_out, HL_out)` ===", flush=True)
    # Valid w=2, 3-seg chain: [('U0','W1'), ('W0','U0'), ('U1','W1')]
    # In E, O, E order:
    #   seg0 (E): U0, W1
    #   seg1 (O, reversed): U0, W0
    #   seg2 (E): U1, W1
    # Place W_R('R') locking seg1 from left (HR_out at pos 0 = U0) and W_L('L') locking seg1 from right (HL_out at pos 1 = W0)!
    race_w2_valid = (
        ('W_rest', 'L'), ('LL_R', 'E', 'U0'), ('LL_R', 'E', 'W1'), ('W_R', 'R'),
        ('HR_out', 'O', 'U0'), ('HL_out', 'O', 'W0'),
        ('W_L', 'L'), ('U', 'E', 'U1'), ('U', 'E', 'W1'), ('W_rest', 'R')
    )
    st, orb, rc, wit = bfs_classify(race_w2_valid, allowed, fwd, max_states=60000)
    print(f"  [Equal-width w=2 valid racing pause (HR_out, HL_out)] status={st}, orbit={orb}, rest_states={rc}, wit={wit}", flush=True)

    print("\n=== 2. Left-Open & Right-Open Boundary STUCK_ACTIVE Extent Check ===", flush=True)
    adj_allow = defaultdict(list)
    radj_allow = defaultdict(list)
    for a in ALL_SYMS:
        for b in ALL_SYMS:
            if allowed(a, b):
                adj_allow[a].append(b)
                radj_allow[b].append(a)
    active_walls = [w for w in WALLS if w[0] != 'W_rest']

    # Check left-open (a, W_act, b, W_rest_opp) — NO left outer wall!
    left_open_stuck = []
    for w in active_walls:
        tau = w[1]
        opp = ('W_rest', 'R' if tau == 'L' else 'L')
        ls = radj_allow[w][:6]
        rs = [b for b in adj_allow[w] if allowed(b, opp)][:6]
        for a in ls:
            for b in rs:
                st, orb, rc, wit = bfs_classify((a, w, b, opp), allowed, fwd, max_states=10000)
                if st == "STUCK_ACTIVE":
                    left_open_stuck.append(((a, w, b, opp), orb))
                    break
            if len(left_open_stuck) >= 5: break
    print(f"  Left-open L=4 (no left W_rest) STUCK_ACTIVE samples: {len(left_open_stuck)}", flush=True)
    for cfg, orb in left_open_stuck[:3]:
        print(f"    left-open stuck (orbit={orb}): {cfg}", flush=True)

    # Check DOUBLE-ENDED cheated open chain (NO outer W_rest on EITHER end!):
    # Left end: STUCK_ACTIVE left wall (if found) + W_rest + invalid interior (W1, U0) + W_rest + right-end STUCK_ACTIVE W_endR!
    # Specifically test:
    #   [cheated left wall]  [seg1]  W_rest('L')  [U('E','W1')]  W_rest('R')  [U('O','U0')]  W_rest('L')  [SL_R('E','U0')]  W_endR('R')  [SR_L('O','U0',1)]
    if left_open_stuck:
        lcfg = left_open_stuck[0][0]  # (a, w_left, b, opp)
        # Ensure parity matches by checking opp[1]
        if lcfg[3] == ('W_rest', 'L'):
            double_bad = lcfg + (('U', 'E', 'W1'), ('W_rest', 'R'), ('U', 'O', 'U0'), ('W_rest', 'L'), ('SL_R', 'E', 'U0'), ('W_endR', 'R'), ('SR_L', 'O', 'U0', 1))
        else:
            double_bad = lcfg + (('U', 'O', 'W1'), ('W_rest', 'L'), ('U', 'E', 'U0'), ('W_rest', 'R'), ('U', 'O', 'W1'), ('W_rest', 'L'), ('SL_R', 'E', 'U0'), ('W_endR', 'R'), ('SR_L', 'O', 'U0', 1))
        st_db, orb_db, rc_db, wit_db = bfs_classify(double_bad, allowed, fwd, max_states=40000)
        print(f"  [DOUBLE-ENDED cheated open chain w/ invalid interior (W1, U0)] status={st_db}, orbit={orb_db}, wit={wit_db}", flush=True)

    # Test specifically: can a right-open STUCK_ACTIVE wall freeze a wall TWO hops to its left
    # when that wall is in W_R_go (left_wall_states)?
    chain_wrgo = (
        ('W_rest', 'L'), ('U', 'E', 'W1'), ('W_rest', 'R'), ('LL_R', 'O', 'U0'),
        ('W_R_go', 'L'), ('SL_R', 'E', 'U0'), ('W_endR', 'R'), ('SR_L', 'O', 'U0', 1)
    )
    st_wg, orb_wg, rc_wg, wit_wg = bfs_classify(chain_wrgo, allowed, fwd, max_states=30000)
    print(f"  [W_R_go cascade attack left of cheated W_endR (invalid W1, U0)] status={st_wg}, orbit={orb_wg}, wit={wit_wg}", flush=True)

    # Test ALL-B_L (h_0 cutoff=2) interior kill on open chain WITHOUT outer W_rest frames!
    open_all_B = (
        ('U', 'O', 'W0'), ('W_rest', 'L'),
        ('U', 'E', 'U0'), ('U', 'E', 'U0'), ('W_rest', 'R'),
        ('U', 'O', 'U0'), ('U', 'O', 'U0'), ('W_rest', 'L'),
        ('U', 'E', 'W0')
    )
    st_ab, orb_ab, rc_ab, wit_ab = bfs_classify(open_all_B, allowed, fwd, max_states=40000)
    print(f"  [Open-boundary (NO outer W_rest!) ALL-B_L t=2 interior kill] status={st_ab}, orbit={orb_ab}, wit={wit_ab}", flush=True)

    # Test 3-segment valid chain WITHOUT outer W_rest frames!
    open_valid = (
        ('U', 'O', 'W0'), ('W_rest', 'L'),
        ('U', 'E', 'U0'), ('U', 'E', 'W1'), ('W_rest', 'R'),
        ('U', 'O', 'U0'), ('U', 'O', 'W0'), ('W_rest', 'L'),
        ('U', 'E', 'U1'), ('U', 'E', 'W1'), ('W_rest', 'R'),
        ('U', 'O', 'W0')
    )
    st_ov, orb_ov, rc_ov, wit_ov = bfs_classify(open_valid, allowed, fwd, max_states=60000)
    print(f"  [Open-boundary (NO outer W_rest!) VALID 3-seg w=2 chain] status={st_ov}, orbit={orb_ov}, rest={rc_ov}, wit={wit_ov}", flush=True)

    print(f"\nDone in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
