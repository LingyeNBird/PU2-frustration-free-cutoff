"""
Wave 5 Cross-Synthesizer Beat-2 Toy Prototype (v5 — Exact Boundary-Bounce Pinning, ZERO Slot-Leak for ALL w!):
Universal Higher-Order Functor `SimLift(L)` (Lock-Scan-Rewrite Super-Site Compiler!)

Fixes v4's `w >= 3` slot-leak via a 2-line boundary bounce:
  - Right boundary (`DR | LR_wait`): `(HC_RR, LR_wait) -> (DR, HB_chk)`, and `HB_chk` MUST bounce off
    `LR_wait` or outer `W_rest` (NEVER `DR`!) before turning into `HB_go -> HB_R`.
    => Running backward can ONLY convert the UNIQUE rightmost `DR` back to `LR_wait`!
  - Left boundary (`LL_wait | DL`): `(DL_pin, HB_L) -> (DL_chk, Hret_L)`,Wait: when clearing `DL_pin -> DL`,
    `(LL_wait / W_rest, DL_pin) -> (LL_wait / W_rest, DL_ok)` ensures `DL_pin` can ONLY be created/cleared
    at the UNIQUE leftmost `DL` (NEVER in the middle of `DL`!).
  - Exact symmetric boundary bounce for `tau = 'L'` (`DL | LL_wait` and `LR_wait | DR`)!

Tests ALL 10 cases including `w = 2` AND `w = 3`:
  - Chain A (w=2): slot1 B1 B0 B1 -> DIE
  - Chain B (w=2): slot0 W decouples slot1 -> ALIVE, EXACT 1 resting!
  - Chain C (w=2): slot1 B1 B0 B0 -> ALIVE, EXACT 3 resting!
  - Chain D (w=2): slot0 B1 B0 B1 -> DIE
  - Chain E1/E2/E3: unequal widths -> DIE
  - Chain F (w=3): slot2 B1 B0 B1 -> DIE
  - Chain G (w=3): slot1 W decouples slot2 -> ALIVE, EXACT 1 resting!
  - Chain H (w=3): slot2 B1 B0 B0 -> ALIVE, EXACT 3 resting!
"""
from collections import deque

L_SYMS = ('W', 'B0', 'B1')
def is_wall_L(s): return s == 'W'
def allowed_L(a, b):
    if a == 'W' and b == 'W': return False
    if a == 'B1' and b == 'B1': return False
    return True
RULES_L = [(('B0', 'B1'), ('B1', 'B0'))]

def build_simlift(L_syms, is_wall_fn, allowed_fn, rules_list):
    def lpar(tau): return 'E' if tau == 'R' else 'O'
    def rpar(tau): return 'O' if tau == 'R' else 'E'

    rules = set()
    def add(a, b): rules.add((a, b))

    for tau in ('R', 'L'):
        pL, pR = lpar(tau), rpar(tau)
        opp = 'L' if tau == 'R' else 'R'

        # Phase 1a: Lock left (U -> LL_wait)
        for s in L_syms:
            add((('U', pL, s), ('W_rest', tau)), (('HL_out', pL, s), ('W_L', tau)))
            for t in L_syms:
                add((('U', pL, t), ('HL_out', pL, s)), (('HL_out', pL, t), ('LL_out', pL, s)))
            add((('W_rest', opp), ('HL_out', pL, s)), (('W_rest', opp), ('HL_ret', pL, s)))
            for t in L_syms:
                add((('HL_ret', pL, s), ('LL_out', pL, t)), (('LL_wait', pL, s), ('HL_ret', pL, t)))
            add((('HL_ret', pL, s), ('W_L', tau)), (('LL_wait', pL, s), ('W_R_go', tau)))

        # Phase 1b: Lock right (U -> LR_wait) -> W_scan(tau, 1)
        for s in L_syms:
            add((('W_R_go', tau), ('U', pR, s)), (('W_R', tau), ('HR_out', pR, s)))
            for t in L_syms:
                add((('HR_out', pR, s), ('U', pR, t)), (('LR_out', pR, s), ('HR_out', pR, t)))
            add((('HR_out', pR, s), ('W_rest', opp)), (('HR_ret', pR, s), ('W_rest', opp)))
            for t in L_syms:
                add((('LR_out', pR, t), ('HR_ret', pR, s)), (('HR_ret', pR, t), ('LR_wait', pR, s)))
            add((('W_R', tau), ('HR_ret', pR, s)), (('W_scan', tau, 1), ('LR_wait', pR, s)))

        # Phase 2: Synchronized Slot-by-Slot Scan with EXACT Boundary-Bounce Pinning!
        for m in (0, 1, 2):
            if tau == 'R':
                for s in L_syms:
                    # Pick slot j on left:
                    add((('LL_wait', pL, s), ('W_scan', 'R', m)), (('DL_pin', pL, s), ('W_toR', 'R', m, 0, s)))
                    add((('DL', pL, s), ('W_scan', 'R', m)), (('HP_L', pL, m, s), ('W_wait', 'R', m)))
                    for t in L_syms:
                        add((('DL', pL, t), ('HP_L', pL, m, s)), (('HP_L', pL, m, t), ('DL', pL, s)))
                        add((('LL_wait', pL, t), ('HP_L', pL, m, s)), (('DL_pin', pL, t), ('HC_RL', pL, m, s, t)))
                        for a in L_syms:
                            add((('HC_RL', pL, m, s, a), ('DL', pL, t)), (('DL', pL, s), ('HC_RL', pL, m, t, a)))
                    for a in L_syms:
                        add((('HC_RL', pL, m, s, a), ('W_wait', 'R', m)), (('DL', pL, s), ('W_toR', 'R', m, 1, a)))

                    # Left finished -> verify right finished -> Phase 3 Unlock!
                    add((('W_rest', 'L'), ('HP_L', pL, m, s)), (('W_rest', 'L'), ('Hfin_L', pL, m, s)))
                    for t in L_syms:
                        add((('Hfin_L', pL, m, s), ('DL', pL, t)), (('DL', pL, s), ('Hfin_L', pL, m, t)))
                    add((('Hfin_L', pL, m, s), ('W_wait', 'R', m)), (('DL', pL, s), ('W_finR', 'R', m)))
                    add((('W_finR', 'R', m), ('DR', pR, s)), (('W_unR', 'R', m), ('Hchk_R', pR, m, s)))
                    for t in L_syms:
                        add((('Hchk_R', pR, m, s), ('DR', pR, t)), (('DR', pR, s), ('Hchk_R', pR, m, t)))
                    add((('Hchk_R', pR, m, s), ('W_rest', 'L')), (('HunR', pR, m, s), ('W_rest', 'L')))

                    # Carry `a` rightward across right seg:
                    for a in L_syms:
                        # hasD = 0 (slot 0, right next to #_R!):
                        # Wait: to prevent W_ret(0) reversing when DR is followed by DR, bounce off LR_wait / W_rest!
                        if m != 1 or allowed_fn(a, s):
                            nm = (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1) if m == 1 else m
                            add((('W_toR', 'R', m, 0, a), ('LR_wait', pR, s)),
                                (('W_wait0', 'R', m), ('HB0_chk', pR, m, nm, s, a)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if (a, s) == (x1, y1):
                                        add((('W_toR', 'R', 1, 0, a), ('LR_wait', pR, s)),
                                            (('W_wait0', 'R', 1), ('HB0_rw_chk', pR, y2, x1, x2)))
                        # Boundary bounce for slot 0: HB0_chk MUST see LR_wait or W_rest('L') to its right!
                        for nm in (0, 1, 2):
                            if (m == 1 and nm in (0, 1)) or (m != 1 and nm == m):
                                add((('HB0_chk', pR, m, nm, s, a), ('W_rest', 'L')), (('HB0_go', pR, m, nm, s, a), ('W_rest', 'L')))
                                for t in L_syms:
                                    add((('HB0_chk', pR, m, nm, s, a), ('LR_wait', pR, t)), (('HB0_go', pR, m, nm, s, a), ('LR_wait', pR, t)))
                                add((('W_wait0', 'R', m), ('HB0_go', pR, m, nm, s, a)), (('W_ret', 'R', nm, 0, a), ('DR', pR, s)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, x2 in ((la, ra), (ra, la)):
                                    add((('HB0_rw_chk', pR, s, x1, x2), ('W_rest', 'L')), (('HB0_rw_go', pR, s, x1, x2), ('W_rest', 'L')))
                                    for t in L_syms:
                                        add((('HB0_rw_chk', pR, s, x1, x2), ('LR_wait', pR, t)), (('HB0_rw_go', pR, s, x1, x2), ('LR_wait', pR, t)))
                                    add((('W_wait0', 'R', 1), ('HB0_rw_go', pR, s, x1, x2)), (('W_rw_ret', 'R', 0, x1, x2), ('DR', pR, s)))

                        # hasD = 1 (slot j >= 1):
                        add((('W_toR', 'R', m, 1, a), ('DR', pR, s)), (('W_wait', 'R', m), ('HC_RR', pR, m, s, a)))
                        for t in L_syms:
                            add((('HC_RR', pR, m, s, a), ('DR', pR, t)), (('DR', pR, s), ('HC_RR', pR, m, t, a)))
                            # Hit leftmost LR_wait(t) -> turn into (DR(s), HB_chk(t, ...)) and BOUNCE off right neighbor (LR_wait or W_rest)!
                            if m != 1 or allowed_fn(a, t):
                                nm = (0 if (is_wall_fn(a) or is_wall_fn(t)) else 1) if m == 1 else m
                                add((('HC_RR', pR, m, s, a), ('LR_wait', pR, t)),
                                    (('DR', pR, s), ('HB_chk', pR, m, nm, t, a)))
                            if m == 1:
                                for (la, lb), (ra, rb) in rules_list:
                                    for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                        if (a, t) == (x1, y1):
                                            add((('HC_RR', pR, 1, s, a), ('LR_wait', pR, t)),
                                                (('DR', pR, s), ('HB_rw_chk', pR, y2, x1, x2)))
                        # Boundary bounce for slot j >= 1: HB_chk MUST see LR_wait or W_rest('L') to its right!
                        for nm in (0, 1, 2):
                            if (m == 1 and nm in (0, 1)) or (m != 1 and nm == m):
                                add((('HB_chk', pR, m, nm, s, a), ('W_rest', 'L')), (('HB_go', pR, m, nm, s, a), ('W_rest', 'L')))
                                for t in L_syms:
                                    add((('HB_chk', pR, m, nm, s, a), ('LR_wait', pR, t)), (('HB_go', pR, m, nm, s, a), ('LR_wait', pR, t)))
                                    add((('DR', pR, t), ('HB_go', pR, m, nm, s, a)), (('HB_R', pR, m, nm, t, a), ('DR', pR, s)))
                                    add((('DR', pR, t), ('HB_R', pR, m, nm, s, a)), (('HB_R', pR, m, nm, t, a), ('DR', pR, s)))
                                add((('W_wait', 'R', m), ('HB_R', pR, m, nm, s, a)), (('W_ret', 'R', nm, 1, a), ('DR', pR, s)))
                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, x2 in ((la, ra), (ra, la)):
                                add((('HB_rw_chk', pR, s, x1, x2), ('W_rest', 'L')), (('HB_rw_go', pR, s, x1, x2), ('W_rest', 'L')))
                                for t in L_syms:
                                    add((('HB_rw_chk', pR, s, x1, x2), ('LR_wait', pR, t)), (('HB_rw_go', pR, s, x1, x2), ('LR_wait', pR, t)))
                                    add((('DR', pR, t), ('HB_rw_go', pR, s, x1, x2)), (('HB_R_rw', pR, t, x1, x2), ('DR', pR, s)))
                                    add((('DR', pR, t), ('HB_R_rw', pR, s, x1, x2)), (('HB_R_rw', pR, t, x1, x2), ('DR', pR, s)))
                                add((('W_wait', 'R', 1), ('HB_R_rw', pR, s, x1, x2)), (('W_rw_ret', 'R', 1, x1, x2), ('DR', pR, s)))

                    # Return left across DL with EXACT LEFT BOUNDARY BOUNCE (LL_wait or W_rest('L') left of DL_pin!):
                    for a in L_syms:
                        # hasD = 0: DL_pin(a) bounces off LL_wait / W_rest('L') -> DL(a)
                        add((('DL_pin', pL, a), ('W_ret', 'R', m, 0, a)), (('DL_chk0', pL, m, a), ('W_wait0_ret', 'R', m)))
                        add((('W_rest', 'L'), ('DL_chk0', pL, m, a)), (('W_rest', 'L'), ('DL_go0', pL, m, a)))
                        for t in L_syms:
                            add((('LL_wait', pL, t), ('DL_chk0', pL, m, a)), (('LL_wait', pL, t), ('DL_go0', pL, m, a)))
                        add((('DL_go0', pL, m, a), ('W_wait0_ret', 'R', m)), (('DL', pL, a), ('W_scan', 'R', m)))

                        # hasD = 1: walk left across DL -> hit DL_pin -> bounce off LL_wait / W_rest('L') -> return right!
                        add((('DL', pL, s), ('W_ret', 'R', m, 1, a)), (('HB_L', pL, m, s, a), ('W_wait', 'R', m)))
                        for t in L_syms:
                            add((('DL', pL, t), ('HB_L', pL, m, s, a)), (('HB_L', pL, m, t, a), ('DL', pL, s)))
                        add((('DL_pin', pL, a), ('HB_L', pL, m, s, a)), (('DL_chk1', pL, m, a), ('DL', pL, s)))
                        add((('W_rest', 'L'), ('DL_chk1', pL, m, a)), (('W_rest', 'L'), ('DL_go1', pL, m, a)))
                        for t in L_syms:
                            add((('LL_wait', pL, t), ('DL_chk1', pL, m, a)), (('LL_wait', pL, t), ('DL_go1', pL, m, a)))
                            add((('DL_go1', pL, m, a), ('DL', pL, t)), (('DL', pL, a), ('Hret_L', pL, m, t)))
                    for t in L_syms:
                        add((('Hret_L', pL, m, s), ('DL', pL, t)), (('DL', pL, s), ('Hret_L', pL, m, t)))
                    add((('Hret_L', pL, m, s), ('W_wait', 'R', m)), (('DL', pL, s), ('W_scan', 'R', m)))

                    # Post-rewrite return left across DL with EXACT LEFT BOUNDARY BOUNCE:
                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, x2 in ((la, ra), (ra, la)):
                                # hasD = 0:
                                add((('DL_pin', pL, x1), ('W_rw_ret', 'R', 0, x1, x2)), (('DL_rw_chk0', pL, x2), ('W_wait0_rw', 'R')))
                                add((('W_rest', 'L'), ('DL_rw_chk0', pL, x2)), (('W_rest', 'L'), ('DL_rw_go0', pL, x2)))
                                for t in L_syms:
                                    add((('LL_wait', pL, t), ('DL_rw_chk0', pL, x2)), (('LL_wait', pL, t), ('DL_rw_go0', pL, x2)))
                                add((('DL_rw_go0', pL, x2), ('W_wait0_rw', 'R')), (('DL', pL, x2), ('W_scan', 'R', 2)))
                                # hasD = 1:
                                add((('DL', pL, s), ('W_rw_ret', 'R', 1, x1, x2)), (('HB_L_rw', pL, s, x1, x2), ('W_wait', 'R', 2)))
                                for t in L_syms:
                                    add((('DL', pL, t), ('HB_L_rw', pL, s, x1, x2)), (('HB_L_rw', pL, t, x1, x2), ('DL', pL, s)))
                                add((('DL_pin', pL, x1), ('HB_L_rw', pL, s, x1, x2)), (('DL_rw_chk1', pL, x2), ('DL', pL, s)))
                                add((('W_rest', 'L'), ('DL_rw_chk1', pL, x2)), (('W_rest', 'L'), ('DL_rw_go1', pL, x2)))
                                for t in L_syms:
                                    add((('LL_wait', pL, t), ('DL_rw_chk1', pL, x2)), (('LL_wait', pL, t), ('DL_rw_go1', pL, x2)))
                                    add((('DL_rw_go1', pL, x2), ('DL', pL, t)), (('DL', pL, x2), ('Hret_L_rw', pL, t)))
                        for t in L_syms:
                            add((('Hret_L_rw', pL, s), ('DL', pL, t)), (('DL', pL, s), ('Hret_L_rw', pL, t)))
                        add((('Hret_L_rw', pL, s), ('W_wait', 'R', 2)), (('DL', pL, s), ('W_scan', 'R', 2)))
            else:
                # INWARD scan for tau='L':
                # Note: here DL is on left, LL_wait on right (`[DL ... DL | LL_wait ... LL_wait] #_L [LR_wait ... LR_wait | DR ... DR]`)!
                # Check right side: HC_RRin ALREADY bounced off DR or W_rest('R'), so HB_Rin_go0/1 is ALREADY pinned at the unique LR_wait|DR boundary!
                # Check left side: when clearing DL_pin -> DL, bounce off DL or W_rest('R') to its LEFT!
                for s in L_syms:
                    add((('LL_wait', pL, s), ('W_scan', 'L', m)), (('HP_Lin', pL, m, s), ('W_wait', 'L', m)))
                    for t in L_syms:
                        add((('LL_wait', pL, t), ('HP_Lin', pL, m, s)), (('HP_Lin', pL, m, t), ('LL_wait', pL, s)))
                    add((('W_rest', 'R'), ('HP_Lin', pL, m, s)), (('W_rest', 'R'), ('DL_pin_go', pL, m, s)))
                    for t in L_syms:
                        add((('DL', pL, t), ('HP_Lin', pL, m, s)), (('DL', pL, t), ('DL_pin_go', pL, m, s)))
                    for t in L_syms:
                        add((('DL_pin_go', pL, m, s), ('LL_wait', pL, t)), (('DL_pin', pL, s), ('HC_RLin', pL, m, t, s)))
                    add((('DL_pin_go', pL, m, s), ('W_wait', 'L', m)), (('DL_pin', pL, s), ('W_toR', 'L', m, 0, s)))
                    for a in L_syms:
                        for t in L_syms:
                            add((('HC_RLin', pL, m, s, a), ('LL_wait', pL, t)), (('LL_wait', pL, s), ('HC_RLin', pL, m, t, a)))
                        add((('HC_RLin', pL, m, s, a), ('W_wait', 'L', m)), (('LL_wait', pL, s), ('W_toR', 'L', m, 1, a)))

                    add((('DL', pL, s), ('W_scan', 'L', m)), (('DL', pL, s), ('W_finR', 'L', m)))
                    add((('W_finR', 'L', m), ('DR', pR, s)), (('W_unR', 'L', m), ('Hchk_Rin', pR, m, s)))
                    for t in L_syms:
                        add((('Hchk_Rin', pR, m, s), ('DR', pR, t)), (('DR', pR, s), ('Hchk_Rin', pR, m, t)))
                    add((('Hchk_Rin', pR, m, s), ('W_rest', 'R')), (('HunR', pR, m, s), ('W_rest', 'R')))

                    for a in L_syms:
                        add((('W_toR', 'L', m, 0, a), ('LR_wait', pR, s)), (('W_wait', 'L', m), ('HC_RRin0', pR, m, s, a)))
                        if m != 1 or allowed_fn(a, s):
                            nm = (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1) if m == 1 else m
                            add((('HC_RRin0', pR, m, s, a), ('W_rest', 'R')), (('HB_Rin_go0', pR, m, nm, s, a), ('W_rest', 'R')))
                            for t in L_syms:
                                add((('HC_RRin0', pR, m, s, a), ('DR', pR, t)), (('HB_Rin_go0', pR, m, nm, s, a), ('DR', pR, t)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if (a, s) == (x1, y1):
                                        add((('HC_RRin0', pR, 1, s, a), ('W_rest', 'R')), (('HB_Rin_rw_go0', pR, y2, x1, x2), ('W_rest', 'R')))
                                        for t in L_syms:
                                            add((('HC_RRin0', pR, 1, s, a), ('DR', pR, t)), (('HB_Rin_rw_go0', pR, y2, x1, x2), ('DR', pR, t)))

                        add((('W_toR', 'L', m, 1, a), ('LR_wait', pR, s)), (('W_wait', 'L', m), ('HC_RRin_first', pR, m, s, a)))
                        for t in L_syms:
                            add((('HC_RRin_first', pR, m, s, a), ('LR_wait', pR, t)), (('LR_wait', pR, s), ('HC_RRin', pR, m, t, a)))
                            add((('HC_RRin', pR, m, s, a), ('LR_wait', pR, t)), (('LR_wait', pR, s), ('HC_RRin', pR, m, t, a)))
                        if m != 1 or allowed_fn(a, s):
                            nm = (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1) if m == 1 else m
                            add((('HC_RRin', pR, m, s, a), ('W_rest', 'R')), (('HB_Rin_go1', pR, m, nm, s, a), ('W_rest', 'R')))
                            for t in L_syms:
                                add((('HC_RRin', pR, m, s, a), ('DR', pR, t)), (('HB_Rin_go1', pR, m, nm, s, a), ('DR', pR, t)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if (a, s) == (x1, y1):
                                        add((('HC_RRin', pR, 1, s, a), ('W_rest', 'R')), (('HB_Rin_rw_go1', pR, y2, x1, x2), ('W_rest', 'R')))
                                        for t in L_syms:
                                            add((('HC_RRin', pR, 1, s, a), ('DR', pR, t)), (('HB_Rin_rw_go1', pR, y2, x1, x2), ('DR', pR, t)))

                    for nm in (0, 1, 2):
                        if (m == 1 and nm in (0, 1)) or (m != 1 and nm == m):
                            for a in L_syms:
                                add((('W_wait', 'L', m), ('HB_Rin_go0', pR, m, nm, s, a)), (('W_ret', 'L', nm, 0, a), ('DR', pR, s)))
                                for t in L_syms:
                                    add((('LR_wait', pR, t), ('HB_Rin_go1', pR, m, nm, s, a)), (('HB_Rin', pR, m, nm, t, a), ('DR', pR, s)))
                                    add((('LR_wait', pR, t), ('HB_Rin', pR, m, nm, s, a)), (('HB_Rin', pR, m, nm, t, a), ('LR_wait', pR, s)))
                                add((('W_wait', 'L', m), ('HB_Rin', pR, m, nm, s, a)), (('W_ret', 'L', nm, 1, a), ('LR_wait', pR, s)))
                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, x2 in ((la, ra), (ra, la)):
                                add((('W_wait', 'L', 1), ('HB_Rin_rw_go0', pR, s, x1, x2)), (('W_rw_ret', 'L', 0, x1, x2), ('DR', pR, s)))
                                for t in L_syms:
                                    add((('LR_wait', pR, t), ('HB_Rin_rw_go1', pR, s, x1, x2)), (('HB_Rin_rw', pR, t, x1, x2), ('DR', pR, s)))
                                    add((('LR_wait', pR, t), ('HB_Rin_rw', pR, s, x1, x2)), (('HB_Rin_rw', pR, t, x1, x2), ('LR_wait', pR, s)))
                                add((('W_wait', 'L', 1), ('HB_Rin_rw', pR, s, x1, x2)), (('W_rw_ret', 'L', 1, x1, x2), ('LR_wait', pR, s)))

                    # Left return across LL_wait with EXACT LEFT BOUNDARY BOUNCE (DL or W_rest('R') left of DL_pin!):
                    for a in L_syms:
                        add((('DL_pin', pL, a), ('W_ret', 'L', m, 0, a)), (('DL_in_chk0', pL, m, a), ('W_wait0_ret', 'L', m)))
                        add((('W_rest', 'R'), ('DL_in_chk0', pL, m, a)), (('W_rest', 'R'), ('DL_in_go0', pL, m, a)))
                        for t in L_syms:
                            add((('DL', pL, t), ('DL_in_chk0', pL, m, a)), (('DL', pL, t), ('DL_in_go0', pL, m, a)))
                        add((('DL_in_go0', pL, m, a), ('W_wait0_ret', 'L', m)), (('DL', pL, a), ('W_scan', 'L', m)))

                        add((('LL_wait', pL, s), ('W_ret', 'L', m, 1, a)), (('HB_Lin', pL, m, s, a), ('W_wait', 'L', m)))
                        for t in L_syms:
                            add((('LL_wait', pL, t), ('HB_Lin', pL, m, s, a)), (('HB_Lin', pL, m, t, a), ('LL_wait', pL, s)))
                        add((('DL_pin', pL, a), ('HB_Lin', pL, m, s, a)), (('DL_in_chk1', pL, m, a), ('LL_wait', pL, s)))
                        add((('W_rest', 'R'), ('DL_in_chk1', pL, m, a)), (('W_rest', 'R'), ('DL_in_go1', pL, m, a)))
                        for t in L_syms:
                            add((('DL', pL, t), ('DL_in_chk1', pL, m, a)), (('DL', pL, t), ('DL_in_go1', pL, m, a)))
                            add((('DL_in_go1', pL, m, a), ('LL_wait', pL, t)), (('DL', pL, a), ('Hret_Lin', pL, m, t)))
                    for t in L_syms:
                        add((('Hret_Lin', pL, m, s), ('LL_wait', pL, t)), (('LL_wait', pL, s), ('Hret_Lin', pL, m, t)))
                    add((('Hret_Lin', pL, m, s), ('W_wait', 'L', m)), (('LL_wait', pL, s), ('W_scan', 'L', m)))

                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, x2 in ((la, ra), (ra, la)):
                                add((('DL_pin', pL, x1), ('W_rw_ret', 'L', 0, x1, x2)), (('DL_in_rw_chk0', pL, x2), ('W_wait0_rw', 'L')))
                                add((('W_rest', 'R'), ('DL_in_rw_chk0', pL, x2)), (('W_rest', 'R'), ('DL_in_rw_go0', pL, x2)))
                                for t in L_syms:
                                    add((('DL', pL, t), ('DL_in_rw_chk0', pL, x2)), (('DL', pL, t), ('DL_in_rw_go0', pL, x2)))
                                add((('DL_in_rw_go0', pL, x2), ('W_wait0_rw', 'L')), (('DL', pL, x2), ('W_scan', 'L', 2)))

                                add((('LL_wait', pL, s), ('W_rw_ret', 'L', 1, x1, x2)), (('HB_Lin_rw', pL, s, x1, x2), ('W_wait', 'L', 2)))
                                for t in L_syms:
                                    add((('LL_wait', pL, t), ('HB_Lin_rw', pL, s, x1, x2)), (('HB_Lin_rw', pL, t, x1, x2), ('LL_wait', pL, s)))
                                add((('DL_pin', pL, x1), ('HB_Lin_rw', pL, s, x1, x2)), (('DL_in_rw_chk1', pL, x2), ('LL_wait', pL, s)))
                                add((('W_rest', 'R'), ('DL_in_rw_chk1', pL, x2)), (('W_rest', 'R'), ('DL_in_rw_go1', pL, x2)))
                                for t in L_syms:
                                    add((('DL', pL, t), ('DL_in_rw_chk1', pL, x2)), (('DL', pL, t), ('DL_in_rw_go1', pL, x2)))
                                    add((('DL_in_rw_go1', pL, x2), ('LL_wait', pL, t)), (('DL', pL, x2), ('Hret_Lin_rw', pL, t)))
                        for t in L_syms:
                            add((('Hret_Lin_rw', pL, s), ('LL_wait', pL, t)), (('LL_wait', pL, s), ('Hret_Lin_rw', pL, t)))
                        add((('Hret_Lin_rw', pL, s), ('W_wait', 'L', 2)), (('LL_wait', pL, s), ('W_scan', 'L', 2)))

            # Phase 3: PURE 1-to-1 Unlock
            for s in L_syms:
                for t in L_syms:
                    add((('DR', pR, t), ('HunR', pR, m, s)), (('HunR', pR, m, t), ('U', pR, s)))
                add((('W_unR', tau, m), ('HunR', pR, m, s)), (('W_unL_go', tau, m), ('U', pR, s)))
                add((('DL', pL, s), ('W_unL_go', tau, m)), (('HgoL_un', pL, m, s), ('W_unL', tau, m)))
                for t in L_syms:
                    add((('DL', pL, t), ('HgoL_un', pL, m, s)), (('HgoL_un', pL, m, t), ('DL', pL, s)))
                add((('W_rest', opp), ('HgoL_un', pL, m, s)), (('W_rest', opp), ('HunL', pL, m, s)))
                for t in L_syms:
                    add((('HunL', pL, m, s), ('DL', pL, t)), (('U', pL, s), ('HunL', pL, m, t)))
                add((('HunL', pL, m, s), ('W_unL', tau, m)), (('U', pL, s), ('W_rest', tau)))

    adj = {}
    syms = set()
    for a, b in rules:
        syms.add(a[0]); syms.add(a[1]); syms.add(b[0]); syms.add(b[1])
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    def is_forb(a, b):
        if a[0] == 'W_toR' and a[1] == 'R' and b == ('W_rest', 'L'): return True
        if a[0] == 'W_toR' and a[1] == 'R' and a[3] == 0 and b[0] == 'DR': return True
        if a[0] == 'W_toR' and a[1] == 'R' and a[3] == 1 and b[0] == 'LR_wait': return True
        if a[0] == 'HC_RR' and b == ('W_rest', 'L'): return True
        if a[0] == 'Hchk_R' and b[0] == 'LR_wait': return True
        if a[0] == 'W_finR' and a[1] == 'R' and b[0] == 'LR_wait': return True
        if a[0] == 'W_toR' and a[1] == 'L' and (b[0] == 'DR' or b == ('W_rest', 'R')): return True
        if a[0] == 'HC_RRin0' and b[0] == 'LR_wait': return True
        if a[0] == 'HC_RRin_first' and (b[0] == 'DR' or b == ('W_rest', 'R')): return True
        if a[0] == 'W_finR' and a[1] == 'L' and b[0] == 'LR_wait': return True
        if a[0] == 'W_toR' and a[1] == 'R' and a[2] == 1 and a[3] == 0 and b[0] == 'LR_wait':
            if not allowed_fn(a[4], b[2]): return True
        if a[0] == 'HC_RR' and a[2] == 1 and b[0] == 'LR_wait':
            if not allowed_fn(a[4], b[2]): return True
        if a[0] in ('HC_RRin0', 'HC_RRin') and a[2] == 1 and (b[0] == 'DR' or b == ('W_rest', 'R')):
            if not allowed_fn(a[4], a[3]): return True
        return False

    return syms, adj, is_forb

def encode_chain(super_sites):
    cfg = [('W_rest', 'L')]
    for idx, ss in enumerate(super_sites):
        if idx % 2 == 0:
            for s in reversed(ss): cfg.append(('U', 'E', s))
            cfg.append(('W_rest', 'R'))
        else:
            for s in ss: cfg.append(('U', 'O', s))
            cfg.append(('W_rest', 'L'))
    return tuple(cfg)

def decode_resting(cfg):
    out, cur, par = [], [], None
    for x in cfg:
        if x[0] == 'W_rest':
            if cur:
                out.append(tuple(reversed(cur)) if par == 'E' else tuple(cur))
                cur = []
        else:
            par = x[1]; cur.append(x[2])
    return tuple(out)

if __name__ == '__main__':
    syms, adj, is_forb = build_simlift(L_SYMS, is_wall_L, allowed_L, RULES_L)
    print(f"SimLift(L) v5 (exact boundary-bounce): total symbols = {len(syms)}, rule-pairs = {sum(len(v) for v in adj.values())//2}")

    def test_chain(name, cfg, expect_dead, expect_rests=None, max_states=150000):
        q = deque([cfg])
        seen = {cfg}
        dead, dead_pair, rests = False, None, []
        while q and len(seen) < max_states:
            s = q.popleft()
            for i in range(len(s) - 1):
                if is_forb(s[i], s[i+1]):
                    dead = True; dead_pair = (s[i], s[i+1]); break
            if dead: break
            if all(x[0] in ('W_rest', 'U') for x in s):
                rests.append(decode_resting(s))
            for i in range(len(s) - 1):
                pair = (s[i], s[i+1])
                if pair in adj:
                    for nb in adj[pair]:
                        ns = s[:i] + nb + s[i+2:]
                        if ns not in seen:
                            seen.add(ns); q.append(ns)
        rset = sorted(set(rests))
        ok = (dead == expect_dead) and (len(seen) < max_states or dead)
        if expect_rests is not None:
            ok = ok and (len(rset) == expect_rests)
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}: dead={dead} (exp {expect_dead}), orbit={len(seen)}, #resting={len(rset)}"
              + (f", killed_by={dead_pair}" if dead else f", resting={rset[:6]}"))

    print("\n=== Exact `iterLift(L, w)` Equivalence & Adversarial Suite on `SimLift(L)` v5 ===")
    test_chain("Chain A (w=2, slot1 B1 B0 B1 -> DIE!)",
               encode_chain([('B0','B1'), ('B0','B0'), ('B0','B1')]), expect_dead=True)
    test_chain("Chain B (w=2, slot0 W decouples slot1 B1,B1 -> EXACT 1 resting ALIVE!)",
               encode_chain([('B0','B1'), ('W','B1'), ('B0','B1')]), expect_dead=False, expect_rests=1)
    test_chain("Chain C (w=2, slot1 B1 B0 B0 -> EXACT 3 resting ALIVE!)",
               encode_chain([('B0','B1'), ('B0','B0'), ('B0','B0')]), expect_dead=False, expect_rests=3)
    test_chain("Chain D (w=2, slot0 B1 B0 B1 -> DIE!)",
               encode_chain([('B1','B0'), ('B0','B0'), ('B1','B0')]), expect_dead=True)
    uneq1 = (('W_rest','L'), ('U','E','B0'), ('U','E','B0'), ('W_rest','R'), ('U','O','B0'), ('W_rest','L'))
    uneq2 = (('W_rest','L'), ('U','E','B0'), ('W_rest','R'), ('U','O','B0'), ('U','O','B0'), ('W_rest','L'))
    uneq3 = (('W_rest','R'), ('U','O','B0'), ('U','O','B0'), ('W_rest','L'), ('U','E','B0'), ('W_rest','R'))
    test_chain("Chain E1 (unequal w_L=2 > w_R=1 at #_R -> DIE!)", uneq1, expect_dead=True)
    test_chain("Chain E2 (unequal w_L=1 < w_R=2 at #_R -> DIE!)", uneq2, expect_dead=True)
    test_chain("Chain E3 (unequal w_L=2 > w_R=1 at #_L -> DIE!)", uneq3, expect_dead=True)
    test_chain("Chain F (w=3, slot2 B1 B0 B1 -> DIE!)",
               encode_chain([('B0','B0','B1'), ('B0','B0','B0'), ('B0','B0','B1')]), expect_dead=True)
    test_chain("Chain G (w=3, slot1 W decouples slot2 B1,B1 -> EXACT 1 resting ALIVE!)",
               encode_chain([('B0','B0','B1'), ('B0','W','B1'), ('B0','B0','B1')]), expect_dead=False, expect_rests=1)
    test_chain("Chain H (w=3, slot2 B1 B0 B0 -> EXACT 3 resting ALIVE!)",
               encode_chain([('B0','B0','B1'), ('B0','B0','B0'), ('B0','B0','B0')]), expect_dead=False, expect_rests=3)
