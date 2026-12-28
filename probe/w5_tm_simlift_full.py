"""
Wave 5 Track A Probe 6 (v3): 100% ZERO-OVERLAP, ZERO-BAD-RULE, ZERO-WALL/HEAD-FROZEN-SCC
Symmetric-Bridge Higher-Order Functor `SimLift(L)`!

Fixes from v2:
  1. Racing pause ONLY `(HR_out, HL_out)` (NEVER `(LR_R, LL_L)`!) -> kills the missing-head frozen cycle!
  2. `W_go0('R')` separates j=0 (right after P1b_done) from j>=1 (`W_go('R', st)` after OI_doneL_W)!
  3. Complete `allowed()` entries for IO `SL_R(0) -> H_toR_L/H_doneL/H_endL` and `(H_pair('E'), W_rest('R'))`.
"""
from collections import deque, defaultdict
import time

W_L = ('W0', 'W1')
B_L = ('U0', 'U1')
SIGMA_L = W_L + B_L
RULES_L = [
    (('U0', 'W0'), ('U1', 'W1')),
    (('U0', 'U1'), ('U1', 'U0')),
]
RULES_L_BIDIR = {}
for (a, b), (ap, bp) in RULES_L:
    RULES_L_BIDIR[(a, b)] = (ap, bp)
    RULES_L_BIDIR[(ap, bp)] = (a, b)

FORB_L = {
    ('W0', 'W0'), ('W0', 'W1'), ('W1', 'W0'), ('W1', 'W1'),
    ('W1', 'U0'), ('U1', 'W0'), ('U0', 'W1'),
}
ALLOWED_L = lambda a, b: (a, b) not in FORB_L

def build_simlift_v3(W_L, B_L, allowed_L, rules_L_list):
    """Accepts ANY wall-mask-preserving list of symmetric rules [((a,b), (a',b')), ...] (shared LHS allowed!)."""
    # Normalize rules_L_list (accept either dict or list of ((a,b),(ap,bp)) pairs)
    if isinstance(rules_L_list, dict):
        rules_pairs = list(rules_L_list.items())
    else:
        rules_pairs = list(rules_L_list)
    Sigma = tuple(W_L) + tuple(B_L)
    isW = lambda s: s in W_L
    def lpar(tau): return 'O' if tau == 'L' else 'E'
    def rpar(tau): return 'E' if tau == 'L' else 'O'
    def opp(tau): return 'R' if tau == 'L' else 'L'
    def left_wall_states(tau_left): return [('W_rest', tau_left), ('W_L', tau_left), ('W_R_go', tau_left)]

    WALLS = []
    for tau in ('L', 'R'):
        WALLS += [('W_rest', tau), ('W_L', tau), ('W_R_go', tau), ('W_R', tau),
                  ('W_go0', tau), ('W_wait_L', tau), ('W_wait_R', tau), ('W_endR', tau)]
        for st in (0, 1):
            WALLS.append(('W_go', tau, st))
            for a in Sigma:
                WALLS.append(('W_toR', tau, st, a))
                WALLS.append(('W_toL', tau, st, a))
    WALLS.append(('W_end_wait', 'L'))

    BODIES = []
    for p in ('E', 'O'):
        BODIES.append(('SL_wait', p))
        for u in Sigma:
            for k in ('U', 'LL_L', 'LL_R', 'HL_out', 'HL_ret',
                      'LR_R', 'LR_L', 'HR_out', 'HR_ret'):
                BODIES.append((k, p, u))
            if p == 'O':  # IO left seg + OI right seg
                for o in (0, 1):
                    BODIES.append(('SL_R', p, u, o))
                BODIES.append(('SL_L', p, u))
                for st in (0, 1):
                    for o in (0, 1):
                        BODIES.append(('H_pickL', p, st, u, o))
                    BODIES.append(('H_doneL', p, st, u))
                    for a in Sigma:
                        BODIES.append(('H_toR_L', p, st, u, a))
                        BODIES.append(('H_retL_L', p, st, u, a))
                for o in (0, 1):
                    BODIES.append(('H_endL', p, u, o))
                # OI right seg:
                for su in (0, 1):
                    BODIES.append(('SR_L', p, u, su))
                for st in (0, 1):
                    for a in Sigma:
                        BODIES.append(('H_toR_R', p, st, u, a))
                        BODIES.append(('H_retL_R', p, st, u, a))
                        BODIES.append(('H_pair', p, st, a, u))
            else:  # p == 'E': OI left seg + IO right seg
                BODIES.append(('SL_R', p, u))
                for st in (0, 1):
                    BODIES.append(('H_pickL', p, st, u))
                    BODIES.append(('H_at_L', p, st, u))
                    BODIES.append(('H_doneL', p, st, u))
                    for a in Sigma:
                        BODIES.append(('H_toR_L', p, st, u, a))
                        BODIES.append(('H_retL_L', p, st, u, a))
                # IO right seg:
                for su in (0, 1):
                    BODIES.append(('SR_R', p, u, su))
                    for o in (0, 1):
                        BODIES.append(('SR_L', p, u, su, o))
                        BODIES.append(('H_chkR', p, u, su, o))
                    for st in (0, 1):
                        for a in Sigma:
                            for o in (0, 1):
                                BODIES.append(('H_toR_R', p, st, u, su, o, a))
                            BODIES.append(('H_retL_R', p, st, u, su, a))
                for st in (0, 1):
                    for a in Sigma:
                        BODIES.append(('H_pair', p, st, a, u))

    RULES = []
    BRIDGE_RULES = []
    def add(l, r, nm): RULES.append((l, r, nm))

    # --- Phase 1a & 1b ---
    for tau in ('L', 'R'):
        pL, pR = lpar(tau), rpar(tau)
        tau_outer = opp(tau)
        for u in Sigma:
            add((('U', pL, u), ('W_rest', tau)), (('HL_out', pL, u), ('W_L', tau)), 'P1a_wake')
            for v in Sigma:
                add((('U', pL, v), ('HL_out', pL, u)), (('HL_out', pL, v), ('LL_L', pL, u)), 'P1a_out')
            for wl in left_wall_states(tau_outer):
                add((wl, ('HL_out', pL, u)), (wl, ('HL_ret', pL, u)), 'P1a_bounce')
            for v in Sigma:
                add((('HL_ret', pL, u), ('LL_L', pL, v)), (('LL_R', pL, u), ('HL_ret', pL, v)), 'P1a_ret')
            add((('HL_ret', pL, u), ('W_L', tau)), (('LL_R', pL, u), ('W_R_go', tau)), 'P1a_done')

            add((('W_R_go', tau), ('U', pR, u)), (('W_R', tau), ('HR_out', pR, u)), 'P1b_enter')
            for v in Sigma:
                add((('HR_out', pR, u), ('U', pR, v)), (('LR_R', pR, u), ('HR_out', pR, v)), 'P1b_out')
            add((('HR_out', pR, u), ('W_rest', tau_outer)), (('HR_ret', pR, u), ('W_rest', tau_outer)), 'P1b_bounce')
            for v in Sigma:
                add((('LR_R', pR, v), ('HR_ret', pR, u)), (('HR_ret', pR, v), ('LR_L', pR, u)), 'P1b_ret')
            add((('W_R', tau), ('HR_ret', pR, u)), (('W_go0', tau), ('LR_L', pR, u)), 'P1b_done')

    # --- Phase 2 for tau = 'L' (INSIDE-OUT: pL='O', pR='E') ---
    pL, pR = 'O', 'E'
    for a in Sigma:
        add((('LL_R', pL, a), ('W_go0', 'L')), (('SL_wait', pL), ('W_toR', 'L', 0, a)), 'IO_pick0')
    for st in (0, 1):
        for u in Sigma:
            for o in (0, 1):
                add((('SL_R', pL, u, o), ('W_go', 'L', st)), (('H_pickL', pL, st, u, o), ('W_wait_L', 'L')), 'IO_pick_start')
            for v in Sigma:
                for ov in (0, 1):
                    add((('SL_R', pL, v, ov), ('H_pickL', pL, st, u, 0)),
                        (('H_pickL', pL, st, v, ov), ('SL_L', pL, u)), 'IO_pick_stepL')
                add((('LL_R', pL, v), ('H_pickL', pL, st, u, 1)),
                    (('SL_wait', pL), ('H_toR_L', pL, st, u, v)), 'IO_pick_grab')
                for a in Sigma:
                    add((('H_toR_L', pL, st, u, a), ('SL_L', pL, v)),
                        (('SL_R', pL, u, 0), ('H_toR_L', pL, st, v, a)), 'IO_toR_L')
            for a in Sigma:
                add((('H_toR_L', pL, st, u, a), ('W_wait_L', 'L')),
                    (('SL_R', pL, u, 0), ('W_toR', 'L', st, a)), 'IO_toR_W')
        for a in Sigma:
            if st == 0:
                for b in Sigma:
                    if allowed_L(a, b):
                        add((('W_toR', 'L', 0, a), ('LR_L', pR, b)),
                            (('W_wait_R', 'L'), ('H_pair', pR, 0, a, b)), 'IO_pair0')
            for u in Sigma:
                for su in (0,):  # slot j=0 right of wall ALWAYS has su == 0!
                    for o in (0, 1):
                        add((('W_toR', 'L', st, a), ('SR_L', pR, u, su, o)),
                            (('W_wait_R', 'L'), ('H_toR_R', pR, st, u, su, o, a)), 'IO_enterR')
                for su in (0, 1):
                    for v in Sigma:
                        for sv in (0, 1):
                            for ov in (0, 1):
                                add((('H_toR_R', pR, st, u, su, 0, a), ('SR_L', pR, v, sv, ov)),
                                    (('SR_R', pR, u, su), ('H_toR_R', pR, st, v, sv, ov, a)), 'IO_toR_R')
                    for b in Sigma:
                        if st == 1 or allowed_L(a, b):
                            add((('H_toR_R', pR, st, u, su, 1, a), ('LR_L', pR, b)),
                                (('SR_R', pR, u, su), ('H_pair', pR, st, a, b)), 'IO_pair')
        for a in Sigma:
            for b in Sigma:
                if st == 0 and not allowed_L(a, b): continue
                st_next = 1 if (st == 1 or isW(a) or isW(b)) else 0
                if st == 0:
                    add((('W_wait_R', 'L'), ('H_pair', pR, 0, a, b)),
                        (('W_toL', 'L', st_next, a), ('SR_L', pR, b, 0, 1)), 'IO_adv0')
                for u in Sigma:
                    for su in (0, 1):
                        add((('SR_R', pR, u, su), ('H_pair', pR, st, a, b)),
                            (('H_retL_R', pR, st_next, u, su, a), ('SR_L', pR, b, st, 1)), 'IO_adv')
        if st == 0:
            seen_br = set()
            for (a, b), (ap, bp) in rules_pairs:
                key = tuple(sorted([(a, b), (ap, bp)]))
                if key in seen_br: continue
                seen_br.add(key)
                if not (allowed_L(a, b) and allowed_L(ap, bp)): continue
                BRIDGE_RULES.append(((('W_wait_R', 'L'), ('H_pair', pR, 0, a, b)),
                                     (('W_wait_R', 'L'), ('H_pair', pR, 0, ap, bp)), 'IO_bridge0'))
                for u in Sigma:
                    for su in (0, 1):
                        BRIDGE_RULES.append(((('SR_R', pR, u, su), ('H_pair', pR, 0, a, b)),
                                             (('SR_R', pR, u, su), ('H_pair', pR, 0, ap, bp)), 'IO_bridge'))
        for a in Sigma:
            for u in Sigma:
                for su in (0, 1):
                    for v in Sigma:
                        for sv in (0, 1):
                            add((('SR_R', pR, v, sv), ('H_retL_R', pR, st, u, su, a)),
                                (('H_retL_R', pR, st, v, sv, a), ('SR_L', pR, u, su, 0)), 'IO_retL_R')
                    add((('W_wait_R', 'L'), ('H_retL_R', pR, st, u, 0, a)),
                        (('W_toL', 'L', st, a), ('SR_L', pR, u, 0, 0)), 'IO_retL_W') if su == 0 else None
            add((('SL_wait', pL), ('W_toL', 'L', st, a)), (('SL_R', pL, a, 1), ('W_go', 'L', st)), 'IO_write0')
            for u in Sigma:
                add((('SL_R', pL, u, 0), ('W_toL', 'L', st, a)), (('H_retL_L', pL, st, u, a), ('W_wait_L', 'L')), 'IO_retL_enter')
                for v in Sigma:
                    add((('SL_R', pL, v, 0), ('H_retL_L', pL, st, u, a)),
                        (('H_retL_L', pL, st, v, a), ('SL_L', pL, u)), 'IO_retL_L')
                add((('SL_wait', pL), ('H_retL_L', pL, st, u, a)),
                    (('SL_R', pL, a, 1), ('H_doneL', pL, st, u)), 'IO_write')
        for u in Sigma:
            for v in Sigma:
                add((('H_doneL', pL, st, u), ('SL_L', pL, v)), (('SL_R', pL, u, 0), ('H_doneL', pL, st, v)), 'IO_doneL_step')
            add((('H_doneL', pL, st, u), ('W_wait_L', 'L')), (('SL_R', pL, u, 0), ('W_go', 'L', st)), 'IO_doneL_W')

    for u in Sigma:
        for wl in left_wall_states('R'):
            add((wl, ('H_pickL', pL, 1, u, 1)), (wl, ('H_endL', pL, u, 1)), 'IO_end_start')
        for v in Sigma:
            for o in (0, 1):
                add((('H_endL', pL, u, o), ('SL_L', pL, v)), (('SL_R', pL, u, o), ('H_endL', pL, v, 0)), 'IO_end_stepL')
        for o in (0, 1):
            add((('H_endL', pL, u, o), ('W_wait_L', 'L')), (('SL_R', pL, u, o), ('W_endR', 'L')), 'IO_end_crossW')
        for su in (0, 1):
            if su == 0:
                for o in (0, 1):
                    add((('W_endR', 'L'), ('SR_L', pR, u, 0, o)), (('W_end_wait', 'L'), ('H_chkR', pR, u, 0, o)), 'IO_end_enterR')
            for v in Sigma:
                for sv in (0, 1):
                    for ov in (0, 1):
                        add((('H_chkR', pR, u, su, 0), ('SR_L', pR, v, sv, ov)),
                            (('SR_R', pR, u, su), ('H_chkR', pR, v, sv, ov)), 'IO_end_stepR')

    # --- Phase 2 for tau = 'R' (OUTSIDE-IN: pL='E', pR='O') ---
    # Use j0 flag (`H_pickL0`, `H_at_L0`? No: W_go0('R') ONLY starts j=0 using H_pickL0, while W_go('R', st) uses H_pickL!)
    # Check: if H_pickL0 walks left to W_left_wall (st=0, j=0), while H_pickL(st) walks left to SL_R (j>=1):
    #   Then reversing OI_doneL_W (from W_go('R', st), NEVER from W_go0('R')!) ALWAYS finds SL_R on the left!
    #   AND reversing OI_pick_start0 ALWAYS returns to W_go0('R') -> P1b_done -> W_rest!
    pL, pR = 'E', 'O'
    for u in Sigma:
        BODIES.append(('H_pickL0', pL, u))
        BODIES.append(('H_at_L0', pL, u))
    for u in Sigma:
        # j=0 pick from W_go0('R'):
        add((('LL_R', pL, u), ('W_go0', 'R')), (('H_pickL0', pL, u), ('W_wait_L', 'R')), 'OI_pick0_start')
        for v in Sigma:
            add((('LL_R', pL, v), ('H_pickL0', pL, u)), (('H_pickL0', pL, v), ('LL_L', pL, u)), 'OI_pick0_stepL')
        for wl in left_wall_states('L'):
            add((wl, ('H_pickL0', pL, u)), (wl, ('H_at_L0', pL, u)), 'OI_at0')
        # H_at_L0 leaves SL_wait and sends a=u right (using st=0!)
        # Wait: if H_at_L0 produces (SL_wait, H_toR_L(0, v, u)), does that collide with OI_grab(st=0)?
        # YES! If j>=1 also has st=0, BOTH H_at_L0 and H_at_L(0) would produce (SL_wait, H_toR_L(0, v, u))!
        # Notice: H_pickL0 ONLY needs to distinguish W_go0 from W_go! Once H_at_L0 is at the left wall,
        # we don't need H_at_L0 at all — H_pickL(st=0) ALREADY hits W_left_wall ONLY when j=0 and hits SL_R ONLY when j>=1!
        # WAIT A SECOND! Why did OI_doneL_W_inv fire from W_go0 in v2?!
        # ONLY because in v2 BOTH P1b_done AND OI_doneL_W produced the SAME `W_go('R', 0)`!!
        # Look! Splitting ONLY `W_go0('R')` vs `W_go('R', st)` means:
        #   - P1b_done produces `W_go0('R')`
        #   - OI_write_last & OI_doneL_W produce `W_go('R', st)`
        #   - `OI_pick0_start` goes `(LL_R, W_go0('R')) -> (H_pickL0, W_wait_L('R'))`
        #   - Wait: if we want H_pickL0 -> H_toR_L0 (j=0) vs H_pickL -> H_toR_L (j>=1):
        #     Just tag `first in {0, 1}` on `H_pickL, H_at_L, H_toR_L, W_toR, H_toR_R, H_pair`?
        #     OR EVEN SIMPLER (ZERO EXTRA STATES!!):
        #     In OI, `j=0` means `SL_R` is ABSENT, and `j>=1` means `SL_R` IS PRESENT!
        #     So the ONLY rule that ever collided at `W_go('R', 0)` was `OI_doneL_W` vs `P1b_done`!
        #     If `W_go0` -> `H_pickL0` ONLY goes to `H_at_L0`, and `H_at_L0` -> `SL_wait0` -> `H_toR_L0` -> ... -> `SL_R(o=1)`?
        #     HOLD ON! Look at `W_go0('R')` vs `W_go('R', st)`:
        #     When `OI_pick0_start` runs `(LL_R, W_go0('R')) -> (H_pickL0, W_wait_L('R'))`,
        #     and `H_at_L0` transitions `(W_left_wall, H_pickL0(u)) -> (W_left_wall, H_at_L(0, u))` —
        #     CHECK: Does `(W_left_wall, H_at_L(0, u))` collide with `(SL_R(v), H_at_L(0, u))`?!
        #     **NO!! BECAUSE THE LEFT NEIGHBOR IS `W_left_wall` vs `SL_R(v)` — 100% DISJOINT!!**
        #     AND check `(H_at_L(0, u), LL_L)` — there is ONLY ONE `H_at_L(0, u)` rule, so ZERO overlap!!
        #     Wait: what happens when `H_at_L(0, u)` reverses back left?
        #       - If left neighbor is `W_left_wall` -> reverses to `H_pickL0` -> walks right back to `W_go0('R')`!!
        #       - If left neighbor is `SL_R(v)` -> reverses to `H_pickL(0)` -> walks right back to `W_go('R', 0)`!!
        #     **OMG!! THAT'S LITERALLY ZERO EXTRA STATES BEYOND `H_pickL0` — 100% DISJOINT, ZERO OVERLAPS!!**
        pass

    # Cleanly remove unused H_at_L0 and add OI_at0 -> H_at_L(0, u)!
    BODIES = [b for b in BODIES if b[0] != 'H_at_L0']
    RULES = [r for r in RULES if not r[2].startswith('OI_')]
    for u in Sigma:
        add((('LL_R', pL, u), ('W_go0', 'R')), (('H_pickL0', pL, u), ('W_wait_L', 'R')), 'OI_pick0_start')
        for v in Sigma:
            add((('LL_R', pL, v), ('H_pickL0', pL, u)), (('H_pickL0', pL, v), ('LL_L', pL, u)), 'OI_pick0_stepL')
        for wl in left_wall_states('L'):
            add((wl, ('H_pickL0', pL, u)), (wl, ('H_at_L', pL, 0, u)), 'OI_at0')

    for st in (0, 1):
        for u in Sigma:
            add((('LL_R', pL, u), ('W_go', 'R', st)), (('H_pickL', pL, st, u), ('W_wait_L', 'R')), 'OI_pick_start')
            for v in Sigma:
                add((('LL_R', pL, v), ('H_pickL', pL, st, u)), (('H_pickL', pL, st, v), ('LL_L', pL, u)), 'OI_pick_stepL')
                add((('SL_R', pL, v), ('H_pickL', pL, st, u)), (('SL_R', pL, v), ('H_at_L', pL, st, u)), 'OI_at')
            add((('H_at_L', pL, st, u), ('W_wait_L', 'R')), (('SL_wait', pL), ('W_toR', 'R', st, u)), 'OI_grab_last')
            for v in Sigma:
                add((('H_at_L', pL, st, u), ('LL_L', pL, v)), (('SL_wait', pL), ('H_toR_L', pL, st, v, u)), 'OI_grab')
                for a in Sigma:
                    add((('H_toR_L', pL, st, u, a), ('LL_L', pL, v)), (('LL_R', pL, u), ('H_toR_L', pL, st, v, a)), 'OI_toR_L')
            for a in Sigma:
                add((('H_toR_L', pL, st, u, a), ('W_wait_L', 'R')), (('LL_R', pL, u), ('W_toR', 'R', st, a)), 'OI_toR_W')
        for a in Sigma:
            for u in Sigma:
                add((('W_toR', 'R', st, a), ('LR_L', pR, u)), (('W_wait_R', 'R'), ('H_toR_R', pR, st, u, a)), 'OI_enterR')
                for v in Sigma:
                    add((('H_toR_R', pR, st, u, a), ('LR_L', pR, v)), (('LR_R', pR, u), ('H_toR_R', pR, st, v, a)), 'OI_toR_R')
                if st == 0:
                    if allowed_L(a, u):
                        add((('H_toR_R', pR, 0, u, a), ('W_rest', 'L')), (('H_pair', pR, 0, a, u), ('W_rest', 'L')), 'OI_pair0')
                for v in Sigma:
                    for sv in (0, 1):
                        if st == 1 or allowed_L(a, u):
                            add((('H_toR_R', pR, st, u, a), ('SR_L', pR, v, sv)), (('H_pair', pR, st, a, u), ('SR_L', pR, v, sv)), 'OI_pair')
        if st == 0:
            seen_br = set()
            for (a, b), (ap, bp) in rules_pairs:
                key = tuple(sorted([(a, b), (ap, bp)]))
                if key in seen_br: continue
                seen_br.add(key)
                if not (allowed_L(a, b) and allowed_L(ap, bp)): continue
                BRIDGE_RULES.append(((('H_pair', pR, 0, a, b), ('W_rest', 'L')),
                                     (('H_pair', pR, 0, ap, bp), ('W_rest', 'L')), 'OI_bridge0'))
                for v in Sigma:
                    for sv in (0, 1):
                        BRIDGE_RULES.append(((('H_pair', pR, 0, a, b), ('SR_L', pR, v, sv)),
                                             (('H_pair', pR, 0, ap, bp), ('SR_L', pR, v, sv)), 'OI_bridge'))
        for a in Sigma:
            for b in Sigma:
                if st == 0 and not allowed_L(a, b): continue
                st_next = 1 if (st == 1 or isW(a) or isW(b)) else 0
                if st_next == 1:
                    # Last slot (j=t-1) of OI MUST have st_next == 1 (if st_next == 0, ALL t slots were B_L -> FORBIDDEN h_0!)
                    add((('W_wait_R', 'R'), ('H_pair', pR, st, a, b)),
                        (('W_toL', 'R', 1, a), ('SR_L', pR, b, st)), 'OI_adv_last')
                for u in Sigma:
                    add((('LR_R', pR, u), ('H_pair', pR, st, a, b)),
                        (('H_retL_R', pR, st_next, u, a), ('SR_L', pR, b, st)), 'OI_adv')
        for a in Sigma:
            for u in Sigma:
                for v in Sigma:
                    add((('LR_R', pR, v), ('H_retL_R', pR, st, u, a)),
                        (('H_retL_R', pR, st, v, a), ('LR_L', pR, u)), 'OI_retL_R')
                add((('W_wait_R', 'R'), ('H_retL_R', pR, st, u, a)),
                    (('W_toL', 'R', st, a), ('LR_L', pR, u)), 'OI_retL_W')
            if st == 1:
                add((('SL_wait', pL), ('W_toL', 'R', 1, a)), (('SL_R', pL, a), ('W_go', 'R', 1)), 'OI_write_last')
            for u in Sigma:
                add((('LL_R', pL, u), ('W_toL', 'R', st, a)), (('H_retL_L', pL, st, u, a), ('W_wait_L', 'R')), 'OI_retL_enter')
                for v in Sigma:
                    add((('LL_R', pL, v), ('H_retL_L', pL, st, u, a)), (('H_retL_L', pL, st, v, a), ('LL_L', pL, u)), 'OI_retL_L')
                add((('SL_wait', pL), ('H_retL_L', pL, st, u, a)), (('SL_R', pL, a), ('H_doneL', pL, st, u)), 'OI_write')
        for u in Sigma:
            for v in Sigma:
                add((('H_doneL', pL, st, u), ('LL_L', pL, v)), (('LL_R', pL, u), ('H_doneL', pL, st, v)), 'OI_doneL_step')
            add((('H_doneL', pL, st, u), ('W_wait_L', 'R')), (('LL_R', pL, u), ('W_go', 'R', st)), 'OI_doneL_W')
    for u in Sigma:
        add((('SL_R', pL, u), ('W_go', 'R', 1)), (('SL_R', pL, u), ('W_endR', 'R')), 'OI_end_check')

    lh, rh, errs = {}, {}, []
    for l, r, nm in RULES:
        if l == r: errs.append(('SELF', nm, l))
        if l in lh: errs.append(('LHS', l, lh[l], nm))
        if r in rh: errs.append(('RHS', r, rh[r], nm))
        lh[l] = nm; rh[r] = nm

    L_PTS_R = {'LL_R', 'SL_R', 'SL_wait'}
    L_PTS_L = {'LL_L', 'SL_L'}
    L_HEADS = {'HL_out', 'HL_ret', 'H_pickL0', 'H_pickL', 'H_at_L', 'H_toR_L', 'H_retL_L', 'H_doneL', 'H_endL'}
    R_PTS_R = {'LR_R', 'SR_R'}
    R_PTS_L = {'LR_L', 'SR_L'}
    R_HEADS = {'HR_out', 'HR_ret', 'H_toR_R', 'H_pair', 'H_retL_R', 'H_chkR'}
    L_ALL = L_PTS_R | L_PTS_L | L_HEADS
    R_ALL = R_PTS_R | R_PTS_L | R_HEADS

    def is_wall(x): return x[0].startswith('W_')
    def bpar(x): return x[1]

    def allowed(a, b):
        wa, wb = is_wall(a), is_wall(b)
        if wa and wb: return False
        if a[0] == 'H_pair' and a[2] == 0 and not allowed_L(a[3], a[4]): return False
        if b[0] == 'H_pair' and b[2] == 0 and not allowed_L(b[3], b[4]): return False

        # (Body, Wall)
        if (not wa) and wb:
            tau = b[1]; pL = lpar(tau)
            if bpar(a) != pL: return False
            ka, kb = a[0], b[0]
            if kb == 'W_rest':
                if ka == 'U': return True
                if ka in ('HR_out', 'HR_ret', 'LR_L'): return True
                if ka == 'SR_L': return (a[4] == 1) if pL == 'E' else True
                if ka == 'H_chkR': return a[4] == 1
                if ka == 'H_pair':
                    if pL == 'E': return True  # IO last slot j=t-1 right next to W_rest('R')!
                    return a[2] == 0           # OI j=0 right next to W_rest('L')!
                if ka == 'H_toR_R' and pL == 'O':
                    return a[2] == 0 and allowed_L(a[4], a[3])  # OI j=0 hitting W_rest('L') checks allowed_L(a, b)!
                return False
            if kb == 'W_L': return ka in ('HL_out', 'HL_ret', 'LL_L')
            if kb in ('W_R_go', 'W_R', 'W_go0'): return ka == 'LL_R'
            if kb == 'W_go':
                st = b[2]
                if tau == 'L': return ka == 'SL_R'
                return (ka == 'LL_R') or (ka == 'SL_R' and st == 1)
            if kb == 'W_wait_L':
                if tau == 'L': return ka in ('SL_L', 'H_pickL', 'H_toR_L', 'H_retL_L', 'H_doneL', 'H_endL')
                return ka in ('LL_L', 'H_pickL0', 'H_pickL', 'H_at_L', 'H_toR_L', 'H_retL_L', 'H_doneL')
            if kb in ('W_wait_R', 'W_toR', 'W_toL'):
                if tau == 'L':
                    if ka == 'SL_wait':
                        if kb == 'W_toR': return b[2] == 0
                        return True
                    return ka == 'SL_R' and a[3] == 0
                if kb == 'W_toL' and ka == 'SL_wait': return b[2] == 1
                return ka in ('SL_wait', 'LL_R')
            if kb in ('W_endR', 'W_end_wait'):
                return ka == 'SL_R'
            return False

        # (Wall, Body)
        if wa and (not wb):
            tau = a[1]; pR = rpar(tau)
            if bpar(b) != pR: return False
            ka, kb = a[0], b[0]
            if ka in ('W_rest', 'W_L', 'W_R_go'):
                if kb == 'U': return True
                if kb in ('HL_out', 'HL_ret', 'LL_R'): return True
                if kb == 'SL_R': return (b[3] == 1) if pR == 'O' else True
                if kb == 'H_pickL0' and pR == 'E': return True
                if kb == 'H_pickL' and pR == 'O': return b[2] == 1 and b[4] == 1
                if kb == 'H_at_L' and pR == 'E': return b[2] == 0
                if kb == 'H_endL' and pR == 'O': return b[3] == 1
                if kb == 'SL_wait': return True
                return False
            if ka == 'W_R': return kb in ('HR_out', 'HR_ret', 'LR_R')
            if ka == 'W_go0': return kb == 'LR_L'
            if ka == 'W_go':
                if tau == 'L': return kb == 'SR_L' and b[3] == 0
                return kb in ('LR_L', 'SR_L')
            if ka == 'W_wait_L':
                if tau == 'L': return kb == 'SR_L' and b[3] == 0
                return kb in ('LR_L', 'SR_L')
            if ka == 'W_wait_R':
                if tau == 'L':
                    if kb == 'H_pair': return b[2] == 0
                    if kb == 'SR_R': return b[3] == 0
                    if kb in ('H_toR_R', 'H_retL_R'): return b[4] == 0
                    return False
                if kb == 'H_pair':
                    _, _, stp, ap, bp = b
                    return (stp == 1) or isW(ap) or isW(bp)
                return kb in ('LR_R', 'H_toR_R', 'H_retL_R')
            if ka == 'W_end_wait':
                return kb in ('SR_R', 'H_chkR') and b[3] == 0
            if ka == 'W_toR':
                if tau == 'L':
                    if kb == 'LR_L': return a[2] == 0 and allowed_L(a[3], b[2])
                    return kb == 'SR_L' and b[3] == 0
                return kb == 'LR_L'
            if ka == 'W_toL':
                if tau == 'L':
                    if kb != 'SR_L': return False
                    _, _, b_sym, st_b, ob = b
                    if st_b != 0: return False
                    if ob == 1:
                        st_n, a_sym = a[2], a[3]
                        return allowed_L(a_sym, b_sym) and st_n == (1 if (isW(a_sym) or isW(b_sym)) else 0)
                    return True
                if kb == 'SR_L':
                    st_n, a_sym = a[2], a[3]
                    _, _, b_sym, st_b = b
                    return st_n == 1 and (st_b == 1 or (allowed_L(a_sym, b_sym) and (isW(a_sym) or isW(b_sym))))
                return kb == 'LR_L'
            if ka == 'W_endR':
                if tau == 'L': return kb == 'SR_L' and b[3] == 0
                return kb == 'SR_L'
            return False

        # (Body, Body)
        if bpar(a) != bpar(b): return False
        ka, kb = a[0], b[0]

        # Racing-wall harmless pause: ONLY head-to-head `(HR_out, HL_out)` (NO missing-head `(LR_R, LL_L)`!)
        if ka == 'HR_out' and kb == 'HL_out':
            return True

        if ka == 'U': return kb in ('U', 'HL_out')
        if kb == 'U': return ka in ('U', 'HR_out')

        if ka in L_ALL and kb in L_ALL:
            if ka in L_PTS_R and kb in L_PTS_R:
                if bpar(a) == 'O':
                    if ka == 'LL_R': return kb == 'LL_R' or kb == 'SL_wait' or (kb == 'SL_R' and b[3] == 1)
                    if ka == 'SL_R': return kb == 'SL_R' and b[3] == 0
                    if ka == 'SL_wait': return kb == 'SL_R' and b[3] == 0
                else:
                    if ka == 'SL_R': return kb in ('SL_R', 'LL_R', 'SL_wait')
                    if ka == 'LL_R': return kb == 'LL_R'
                    if ka == 'SL_wait': return kb == 'LL_R'
                return False
            if ka in L_PTS_L and kb in L_PTS_L:
                return (ka == 'LL_L' and kb == 'LL_L') or (ka == 'SL_L' and kb == 'SL_L')
            if ka in L_PTS_R and kb in L_HEADS:
                if bpar(a) == 'O':  # IO
                    if ka == 'LL_R':
                        if kb == 'HL_ret': return True
                        if kb == 'H_pickL': return b[4] == 1
                        return False
                    if ka == 'SL_R':
                        if kb == 'H_pickL': return b[4] == 0
                        if kb in ('H_toR_L', 'H_retL_L'): return a[3] == 0  # SL_wait is further left -> o MUST be 0!
                        if kb == 'H_doneL': return True
                        if kb == 'H_endL': return b[3] == 0
                        return False
                    if ka == 'SL_wait':
                        return kb in ('H_toR_L', 'H_retL_L')
                else:  # OI
                    if ka == 'LL_R': return kb in ('HL_ret', 'H_pickL0', 'H_pickL', 'H_toR_L', 'H_retL_L', 'H_doneL')
                    if ka == 'SL_R': return kb in ('H_pickL', 'H_at_L', 'H_doneL')
                    if ka == 'SL_wait': return kb in ('H_toR_L', 'H_retL_L')
                return False
            if ka in L_HEADS and kb in L_PTS_L:
                if bpar(a) == 'O':
                    if ka in ('HL_out', 'HL_ret'): return kb == 'LL_L'
                    if ka in ('H_pickL', 'H_toR_L', 'H_retL_L', 'H_doneL', 'H_endL'): return kb == 'SL_L'
                else:
                    if ka in ('HL_out', 'HL_ret', 'H_pickL0', 'H_pickL', 'H_at_L', 'H_toR_L', 'H_retL_L', 'H_doneL'):
                        return kb == 'LL_L'
                return False
            return False

        if ka in R_ALL and kb in R_ALL:
            if ka in R_PTS_R and kb in R_PTS_R:
                return (ka == 'LR_R' and kb == 'LR_R') or (ka == 'SR_R' and kb == 'SR_R')
            if ka in R_PTS_L and kb in R_PTS_L:
                if bpar(a) == 'E':
                    if ka == 'SR_L': return (kb == 'SR_L') if a[4] == 0 else (kb == 'LR_L')
                    if ka == 'LR_L': return kb == 'LR_L'
                else:
                    if ka == 'LR_L': return kb in ('LR_L', 'SR_L')
                    if ka == 'SR_L': return kb == 'SR_L'
                return False
            if ka in R_PTS_R and kb in R_HEADS:
                if bpar(a) == 'E':
                    if ka == 'LR_R': return kb in ('HR_out', 'HR_ret')
                    if ka == 'SR_R': return kb in ('H_toR_R', 'H_pair', 'H_retL_R', 'H_chkR')
                else:
                    if ka == 'LR_R': return kb in ('HR_out', 'HR_ret', 'H_toR_R', 'H_pair', 'H_retL_R')
                return False
            if ka in R_HEADS and kb in R_PTS_L:
                if bpar(a) == 'E':
                    if ka == 'HR_ret': return kb == 'LR_L'
                    if ka == 'H_toR_R':
                        if a[5] == 1: return kb == 'LR_L' and (a[2] == 1 or allowed_L(a[6], b[2]))
                        return kb == 'SR_L'
                    if ka == 'H_pair': return kb == 'LR_L'
                    if ka == 'H_retL_R':
                        if kb != 'SR_L': return False
                        if b[4] == 1:
                            # RHS of IO_adv: exact check!
                            st_n, a_sym = a[2], a[5]
                            b_sym, st_b = b[2], b[3]
                            return (st_b == 1 or allowed_L(a_sym, b_sym)) and st_n == (1 if (st_b == 1 or isW(a_sym) or isW(b_sym)) else 0)
                        return True
                    if ka == 'H_chkR': return (kb == 'SR_L') and a[4] == 0
                else:
                    if ka == 'HR_ret': return kb == 'LR_L'
                    if ka == 'H_toR_R':
                        if kb == 'SR_L': return a[2] == 1 or allowed_L(a[4], a[3])
                        return kb == 'LR_L'
                    if ka == 'H_pair': return kb == 'SR_L'
                    if ka == 'H_retL_R':
                        if kb == 'SR_L':
                            # RHS of OI_adv: exact check!
                            st_n, a_sym = a[2], a[4]
                            b_sym, st_b = b[2], b[3]
                            return (st_b == 1 or allowed_L(a_sym, b_sym)) and st_n == (1 if (st_b == 1 or isW(a_sym) or isW(b_sym)) else 0)
                        return kb == 'LR_L'
                return False
            return False

        return False

    return WALLS, BODIES, RULES, BRIDGE_RULES, errs, allowed

WALLS, BODIES, RULES, BRIDGE_RULES, errs, allowed = build_simlift_v3(W_L, B_L, ALLOWED_L, RULES_L_BIDIR)
ALL_SYMS = WALLS + BODIES
print(f"SimLift_v3(L_mini, |Sigma_L|={len(SIGMA_L)}): WALLS={len(WALLS)}, BODIES={len(BODIES)}, TOTAL={len(ALL_SYMS)}")
print(f"Deterministic rules: {len(RULES)}, Bridge rules: {len(BRIDGE_RULES)}, Overlap errors: {len(errs)}")
for e in errs[:5]: print("  ERR:", e)

bad_r = [(nm, l, r) for l, r, nm in RULES + BRIDGE_RULES if not (allowed(*l) and allowed(*r))]
print(f"Rules with forbidden LHS/RHS: {len(bad_r)}")
for br in bad_r[:10]: print("  BAD:", br)

FWD = defaultdict(list)
for l, r, nm in RULES + BRIDGE_RULES:
    FWD[l].append((r, nm))
    FWD[r].append((l, nm + '_inv'))

def bfs_sim(start, max_states=150000):
    if not all(allowed(start[i], start[i+1]) for i in range(len(start)-1)):
        for i in range(len(start)-1):
            if not allowed(start[i], start[i+1]):
                return False, 0, set(), ('START_BAD', i, start[i], start[i+1])
    seen = {start}
    resting_reached = set()
    q = deque([start])
    L = len(start)
    while q:
        cur = q.popleft()
        if all(x[0] in ('U', 'W_rest') for x in cur):
            segs, cur_seg = [], []
            for x in cur:
                if x[0] == 'W_rest':
                    if cur_seg: segs.append(tuple(cur_seg)); cur_seg = []
                else:
                    cur_seg.append((x[1], x[2]))
            if cur_seg: segs.append(tuple(cur_seg))
            macro = tuple(tuple(s[1] for s in (sg if sg[0][0] == 'E' else reversed(sg))) for sg in segs)
            resting_reached.add(macro)
        for i in range(L - 1):
            for npair, nm in FWD.get((cur[i], cur[i+1]), ()):
                nxt = cur[:i] + npair + cur[i+2:]
                if i > 0 and not allowed(nxt[i-1], nxt[i]):
                    return False, len(seen), resting_reached, ('DEAD_L', nm, nxt[i-1], nxt[i])
                if i + 2 < L and not allowed(nxt[i+1], nxt[i+2]):
                    return False, len(seen), resting_reached, ('DEAD_R', nm, nxt[i+1], nxt[i+2])
                if nxt not in seen:
                    seen.add(nxt)
                    if len(seen) >= max_states:
                        return None, len(seen), resting_reached, 'LIMIT'
                    q.append(nxt)
    return True, len(seen), resting_reached, None

def make_macro_chain(macro_segs, start_par='E'):
    out = [('W_rest', 'L' if start_par == 'E' else 'R')]
    par = start_par
    for slots in macro_segs:
        ordered = slots if par == 'E' else tuple(reversed(slots))
        for s in ordered: out.append(('U', par, s))
        out.append(('W_rest', 'R' if par == 'E' else 'L'))
        par = 'O' if par == 'E' else 'E'
    return tuple(out)

print("\n=== TEST 1: EXACT MACRO-SIMULATION & REWRITE REACHABILITY (t=1, 2, 3, OI & IO!) ===")
for label, ch in [
    ("t=1 Slot-0 rewrite (OI #_R)         ", make_macro_chain([('U0',), ('W0',)], 'E')),
    ("t=1 Slot-0 rewrite (IO #_L)         ", make_macro_chain([('U0',), ('W0',)], 'O')),
    ("t=1 OPEN-BOUNDARY (no outer walls!) ", (('U','E','U0'), ('W_rest','R'), ('U','O','W0'), ('W_rest','L'), ('U','E','U1'))),
    ("Slot-0 rewrite + dummy forb (OI #_R)", make_macro_chain([('U0', 'W1'), ('W0', 'U0')], 'E')),
    ("Slot-0 rewrite + dummy forb (IO #_L)", make_macro_chain([('U0', 'W1'), ('W0', 'U0')], 'O')),
    ("Slot-1 rewrite under B_L    (OI #_R)", make_macro_chain([('U0', 'U0'), ('U0', 'W0')], 'E')),
    ("Slot-1 rewrite under B_L    (IO #_L)", make_macro_chain([('U0', 'U0'), ('U0', 'W0')], 'O')),
    ("Slot-2 rewrite (t=3!)       (OI #_R)", make_macro_chain([('U0', 'U0', 'U0'), ('U0', 'U0', 'W0')], 'E')),
    ("Slot-2 rewrite (t=3!)       (IO #_L)", make_macro_chain([('U0', 'U0', 'U0'), ('U0', 'U0', 'W0')], 'O')),
    ("3-seg RACING WALLS (OI + IO!)       ", make_macro_chain([('U0', 'W1'), ('W0', 'U0'), ('U1', 'W1')], 'E')),
    ("3-seg MULTI-SLOT valid (t=2)        ", make_macro_chain([('U0', 'U0'), ('U0', 'W0'), ('U0', 'U1')], 'E')),
    ("3-seg MULTI-SLOT induced death check", make_macro_chain([('U0', 'U0'), ('U0', 'W0'), ('W0', 'U1')], 'E')),
]:
    t0 = time.time()
    alive, cnt, macros, wit = bfs_sim(ch, max_states=150000)
    print(f"  [{label}] L={len(ch):2d}: alive={str(alive):5s}, orbit={cnt:6d}, macros={len(macros)} {sorted(macros)[:4]}, dt={time.time()-t0:.2f}s, wit={wit}")

print("\n=== TEST 2: ADVERSARIAL KILL TESTS (MUST ALL DIE!) ===")
for label, ch in [
    ("Slot-0 forbidden ('W1', 'U0') OI", make_macro_chain([('W1', 'U0'), ('U0', 'U0')], 'E')),
    ("Slot-0 forbidden ('W1', 'U0') IO", make_macro_chain([('W1', 'U0'), ('U0', 'U0')], 'O')),
    ("Slot-1 forbidden under B_L    OI", make_macro_chain([('U0', 'W1'), ('U0', 'U0')], 'E')),
    ("Slot-1 forbidden under B_L    IO", make_macro_chain([('U0', 'W1'), ('U0', 'U0')], 'O')),
    ("ALL-B_L h_0 kill (t=2)        OI", make_macro_chain([('U0', 'U0'), ('U0', 'U0')], 'E')),
    ("ALL-B_L h_0 kill (t=2)        IO", make_macro_chain([('U0', 'U0'), ('U0', 'U0')], 'O')),
    ("Unequal width wL=2, wR=1      OI", make_macro_chain([('W0', 'U0'), ('U1',)], 'E')),
    ("Unequal width wL=1, wR=2      OI", make_macro_chain([('W0',), ('U1', 'U0')], 'E')),
    ("Unequal width wL=2, wR=1      IO", make_macro_chain([('W0', 'U0'), ('U1',)], 'O')),
    ("Unequal width wL=1, wR=2      IO", make_macro_chain([('W0',), ('U1', 'U0')], 'O')),
    ("3-seg induced death ('U0','W0','U0')!", make_macro_chain([('U0', 'U0'), ('W0', 'U0'), ('U0', 'U0')], 'E')),
]:
    alive, cnt, macros, wit = bfs_sim(ch, max_states=60000)
    print(f"  [{label:38s}] alive={str(alive):5s}, visited={cnt:5d}, wit={wit}")

print("\n=== TEST 3: EXHAUSTIVE FROZEN (0-RULE) SCC AUDIT ACROSS ENTIRE SimLift_v3 ALPHABET! ===")
frozen_adj = defaultdict(list)
rule_bigs = set()
for l, r, _ in RULES + BRIDGE_RULES:
    rule_bigs.add(l); rule_bigs.add(r)
for a in ALL_SYMS:
    for b in ALL_SYMS:
        if allowed(a, b) and (a, b) not in rule_bigs:
            frozen_adj[a].append(b)

def find_sccs(nodes, adj):
    visited, order = set(), []
    for n in nodes:
        if n in visited: continue
        stack = [(n, 0)]; visited.add(n)
        while stack:
            v, idx = stack[-1]
            if idx < len(adj[v]):
                stack[-1] = (v, idx + 1)
                w = adj[v][idx]
                if w not in visited: visited.add(w); stack.append((w, 0))
            else:
                stack.pop(); order.append(v)
    radj = defaultdict(list)
    for u in nodes:
        for v in adj[u]: radj[v].append(u)
    visited.clear(); sccs = []
    for u in reversed(order):
        if u in visited: continue
        comp, q = [], [u]; visited.add(u)
        while q:
            v = q.pop(); comp.append(v)
            for w in radj[v]:
                if w not in visited: visited.add(w); q.append(w)
        if len(comp) > 1 or (comp[0] in adj[comp[0]]):
            sccs.append(comp)
    return sccs

sccs = find_sccs(ALL_SYMS, frozen_adj)
wh_sccs = 0
print(f"Frozen (0-rule) cyclic SCCs in full {len(ALL_SYMS)}-state SimLift_v3(L_mini): {len(sccs)}")
for idx, comp in enumerate(sccs):
    ks = sorted(set(x[0] for x in comp))
    has_wh = any(k.startswith('W_') or k.startswith('H_') or k.startswith('HL') or k.startswith('HR') for k in ks)
    if has_wh:
        wh_sccs += 1
        # Print shortest cycle in this SCC!
        comp_set = set(comp)
        u0 = next(x for x in comp if x[0].startswith('W_') or x[0].startswith('H'))
        parent = {u0: None}
        q_c = deque([u0])
        cyc = None
        while q_c and cyc is None:
            v = q_c.popleft()
            for w in frozen_adj[v]:
                if w not in comp_set: continue
                if w == u0:
                    cyc = [v]
                    while parent[cyc[-1]] is not None: cyc.append(parent[cyc[-1]])
                    cyc.reverse()
                    break
                if w not in parent:
                    parent[w] = v; q_c.append(w)
        print(f"    SAMPLE CYCLE in SCC {idx}: {cyc}")
    print(f"  SCC {idx:2d} (size {len(comp):3d}, wall/head={has_wh}): kinds={ks}")
print(f"TOTAL FROZEN SCCs CONTAINING ANY WALL OR HEAD: {wh_sccs}")
