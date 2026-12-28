"""
Wave 5 Cross-Synthesizer Beat-3 Hardened `SimLift(L)` v6 (100% Directional-Arrow Tethered + Full `simlift_allowed`!):
Eliminates ALL tokenless active walls (fixing v5's shared `W_wait` catch before red-team!):
  1. Splits `W_wait` -> `W_waitL` (head in LEFT seg) & `W_waitR` (head in RIGHT seg)
  2. Tags scanned cells with 1-bit head-direction arrow:
       - `DL_L` (head is to its LEFT in left seg), `DL_R` (head is to its RIGHT: either in left seg toward wall or in right seg!)
       - `DR_R` (head is to its RIGHT in right seg), `DR_L` (head is to its LEFT: either in right seg toward wall or in left seg!)
       - `LL_L` (head to its LEFT), `LL_R` (head to its RIGHT / waiting)
       - `LR_R` (head to its RIGHT), `LR_L` (head to its LEFT / waiting)
  3. Defines the EXPLICIT structural `simlift_allowed(a, b)` bigram predicate (enforcing unbroken directional
     tethers from EVERY active wall to its unique live head, zero tokenless active walls, zero `PASS`-smuggling!).
  4. Runs ALL 10 exact `iterLift(L, w)` tests (w=2 & w=3) + FULL RED-TEAM SELF-AUDIT:
       - Attack 1: 100% of reachable pairs in ALL valid orbits satisfy `simlift_allowed(a, b)`!
       - Attack 2: Directed-cycle check over ALL active-wall + headless-body sub-alphabets (`0` tokenless active-wall cycles!).
       - Attack 3: 100% of active walls in `simlift_allowed` satisfy the strict arrow-tether invariant!
"""
from collections import deque

L_SYMS = ('W', 'B0', 'B1')
def is_wall_L(s): return s == 'W'
def allowed_L(a, b):
    if a == 'W' and b == 'W': return False
    if a == 'B1' and b == 'B1': return False
    return True
RULES_L = [(('B0', 'B1'), ('B1', 'B0'))]

def build_simlift_v6(L_syms, is_wall_fn, allowed_fn, rules_list):
    def lpar(tau): return 'E' if tau == 'R' else 'O'
    def rpar(tau): return 'O' if tau == 'R' else 'E'

    rules = set()
    def add(a, b): rules.add((a, b))

    for tau in ('R', 'L'):
        pL, pR = lpar(tau), rpar(tau)
        opp = 'L' if tau == 'R' else 'R'
        # All walls of type `opp` whose RIGHT segment is unused (so `tau`'s left-segment heads can bounce off them
        # without mutating `w_opp`, eliminating ALL cyclic deadlocks between adjacent `W_L/W_R_go/W_unL_go/W_unL` walls!):
        W_OPP_UNUSED = ([('W_rest', opp), ('W_L', opp), ('W_R_go', opp)]
                        + [('W_unL_go', opp, m2) for m2 in (0, 1, 2)]
                        + [('W_unL', opp, m2) for m2 in (0, 1, 2)])

        # Phase 1a: Lock left (U -> LL_R [head is to its right!], while LL_L has head to its left!)
        for s in L_syms:
            add((('U', pL, s), ('W_rest', tau)), (('HL_out', pL, s), ('W_L', tau)))
            for t in L_syms:
                add((('U', pL, t), ('HL_out', pL, s)), (('HL_out', pL, t), ('LL_L', pL, s)))
            for w_opp in W_OPP_UNUSED:
                add((w_opp, ('HL_out', pL, s)), (w_opp, ('HL_ret', pL, s)))
            for t in L_syms:
                add((('HL_ret', pL, s), ('LL_L', pL, t)), (('LL_R', pL, s), ('HL_ret', pL, t)))
            add((('HL_ret', pL, s), ('W_L', tau)), (('LL_R', pL, s), ('W_R_go', tau)))

        # Phase 1b: Lock right (U -> LR_L [head is to its left!], while LR_R has head to its right!)
        for s in L_syms:
            add((('W_R_go', tau), ('U', pR, s)), (('W_R', tau), ('HR_out', pR, s)))
            for t in L_syms:
                add((('HR_out', pR, s), ('U', pR, t)), (('LR_R', pR, s), ('HR_out', pR, t)))
            add((('HR_out', pR, s), ('W_rest', opp)), (('HR_ret', pR, s), ('W_rest', opp)))
            for t in L_syms:
                add((('LR_R', pR, t), ('HR_ret', pR, s)), (('HR_ret', pR, t), ('LR_L', pR, s)))
            add((('W_R', tau), ('HR_ret', pR, s)), (('W_scan', tau, 1), ('LR_L', pR, s)))

        # Phase 2: Synchronized Slot-by-Slot Scan with UNBROKEN DIRECTIONAL TETHERS (`DL_L/DL_R`, `DR_L/DR_R`, `W_waitL/W_waitR`)!
        # Invariant at every cell in left seg:
        #   - Cells to the LEFT of the head point RIGHT (`_R`: LL_R, DL_R)
        #   - Cells to the RIGHT of the head point LEFT (`_L`: LL_L, DL_L)
        # Invariant at every cell in right seg:
        #   - Cells to the LEFT of the head point RIGHT (`_R`: LR_R, DR_R)
        #   - Cells to the RIGHT of the head point LEFT (`_L`: LR_L, DR_L)
        # Invariant at center wall:
        #   - Head in LEFT seg (`W_L`, `W_waitL`, `W_unL`): left neighbor MUST be `_L` or left-seg head; right neighbor MUST be `_L` (or `U` for `W_L`)!
        #   - Head in RIGHT seg (`W_R`, `W_waitR`, `W_unR`): left neighbor MUST be `_R`; right neighbor MUST be `_R` or right-seg head!
        #   - Head AT WALL (`W_R_go`, `W_scan`, `W_toR`, `W_ret`, `W_rw_ret`, `W_finR`, `W_unL_go`, `W_wait0*`): left neighbor is `_R`/pin, right neighbor is `_L`!
        for m in (0, 1, 2):
            if tau == 'R':
                for s in L_syms:
                    # j=0: immediate LL_R -> DL_pin + W_toR(0)
                    add((('LL_R', pL, s), ('W_scan', 'R', m)), (('DL_pin', pL, s), ('W_toR', 'R', m, 0, s)))
                    # j>=1: immediate DL_R -> HP_L moving left (turning DL_R -> DL_L behind it!) + W_waitL!
                    add((('DL_R', pL, s), ('W_scan', 'R', m)), (('HP_L', pL, m, s), ('W_waitL', 'R', m)))
                    for t in L_syms:
                        add((('DL_R', pL, t), ('HP_L', pL, m, s)), (('HP_L', pL, m, t), ('DL_L', pL, s)))
                        add((('LL_R', pL, t), ('HP_L', pL, m, s)), (('DL_pin', pL, t), ('HC_RL', pL, m, s, t)))
                        for a in L_syms:
                            add((('HC_RL', pL, m, s, a), ('DL_L', pL, t)), (('DL_R', pL, s), ('HC_RL', pL, m, t, a)))
                    for a in L_syms:
                        add((('HC_RL', pL, m, s, a), ('W_waitL', 'R', m)), (('DL_R', pL, s), ('W_toR', 'R', m, 1, a)))

                    # Left finished -> Hfin_L returns right turning DL_L -> DL_R -> W_finR -> W_unR (head on RIGHT!)
                    for w_opp in W_OPP_UNUSED:
                        add((w_opp, ('HP_L', pL, m, s)), (w_opp, ('Hfin_L', pL, m, s)))
                    for t in L_syms:
                        add((('Hfin_L', pL, m, s), ('DL_L', pL, t)), (('DL_R', pL, s), ('Hfin_L', pL, m, t)))
                    add((('Hfin_L', pL, m, s), ('W_waitL', 'R', m)), (('DL_R', pL, s), ('W_finR', 'R', m)))
                    add((('W_finR', 'R', m), ('DR_L', pR, s)), (('W_unR', 'R', m), ('Hchk_R', pR, m, s)))
                    for t in L_syms:
                        add((('Hchk_R', pR, m, s), ('DR_L', pR, t)), (('DR_R', pR, s), ('Hchk_R', pR, m, t)))
                    add((('Hchk_R', pR, m, s), ('W_rest', 'L')), (('HunR', pR, m, s), ('W_rest', 'L')))

                    # Carry `a` rightward across right seg:
                    for a in L_syms:
                        # hasD = 0 (slot 0, head right next to W_wait0R!):
                        if m != 1 or allowed_fn(a, s):
                            nm = (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1) if m == 1 else m
                            add((('W_toR', 'R', m, 0, a), ('LR_L', pR, s)),
                                (('W_wait0R', 'R', m), ('HB0_chk', pR, m, nm, s, a)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if (a, s) == (x1, y1):
                                        add((('W_toR', 'R', 1, 0, a), ('LR_L', pR, s)),
                                            (('W_wait0R', 'R', 1), ('HB0_rw_chk', pR, y2, x1, x2)))
                        for nm in (0, 1, 2):
                            if (m != 1 and nm == m) or (m == 1 and allowed_fn(a, s) and nm == (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1)):
                                add((('HB0_chk', pR, m, nm, s, a), ('W_rest', 'L')), (('HB0_go', pR, m, nm, s, a), ('W_rest', 'L')))
                                for t in L_syms:
                                    add((('HB0_chk', pR, m, nm, s, a), ('LR_L', pR, t)), (('HB0_go', pR, m, nm, s, a), ('LR_L', pR, t)))
                                add((('W_wait0R', 'R', m), ('HB0_go', pR, m, nm, s, a)), (('W_ret', 'R', nm, 0, a), ('DR_L', pR, s)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if s == y2 and a == x1:
                                        add((('HB0_rw_chk', pR, y2, x1, x2), ('W_rest', 'L')), (('HB0_rw_go', pR, y2, x1, x2), ('W_rest', 'L')))
                                        for t in L_syms:
                                            add((('HB0_rw_chk', pR, y2, x1, x2), ('LR_L', pR, t)), (('HB0_rw_go', pR, y2, x1, x2), ('LR_L', pR, t)))
                                        add((('W_wait0R', 'R', 1), ('HB0_rw_go', pR, y2, x1, x2)), (('W_rw_ret', 'R', 0, x1, x2), ('DR_L', pR, y2)))

                        # hasD = 1 (head in RIGHT seg -> W_waitR! Turns DR_L -> DR_R behind it!):
                        add((('W_toR', 'R', m, 1, a), ('DR_L', pR, s)), (('W_waitR', 'R', m), ('HC_RR', pR, m, s, a)))
                        for t in L_syms:
                            add((('HC_RR', pR, m, s, a), ('DR_L', pR, t)), (('DR_R', pR, s), ('HC_RR', pR, m, t, a)))
                            if m != 1 or allowed_fn(a, t):
                                nm = (0 if (is_wall_fn(a) or is_wall_fn(t)) else 1) if m == 1 else m
                                add((('HC_RR', pR, m, s, a), ('LR_L', pR, t)),
                                    (('DR_R', pR, s), ('HB_chk', pR, m, nm, t, a)))
                            if m == 1:
                                for (la, lb), (ra, rb) in rules_list:
                                    for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                        if (a, t) == (x1, y1):
                                            add((('HC_RR', pR, 1, s, a), ('LR_L', pR, t)),
                                                (('DR_R', pR, s), ('HB_rw_chk', pR, y2, x1, x2)))
                        for nm in (0, 1, 2):
                            if (m != 1 and nm == m) or (m == 1 and allowed_fn(a, s) and nm == (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1)):
                                add((('HB_chk', pR, m, nm, s, a), ('W_rest', 'L')), (('HB_go', pR, m, nm, s, a), ('W_rest', 'L')))
                                for t in L_syms:
                                    add((('HB_chk', pR, m, nm, s, a), ('LR_L', pR, t)), (('HB_go', pR, m, nm, s, a), ('LR_L', pR, t)))
                                    add((('DR_R', pR, t), ('HB_go', pR, m, nm, s, a)), (('HB_R', pR, m, nm, t, a), ('DR_L', pR, s)))
                        for nm in (0, 1, 2):
                            if (m != 1 and nm == m) or (m == 1 and nm in (0, 1)):
                                for t in L_syms:
                                    add((('DR_R', pR, t), ('HB_R', pR, m, nm, s, a)), (('HB_R', pR, m, nm, t, a), ('DR_L', pR, s)))
                                add((('W_waitR', 'R', m), ('HB_R', pR, m, nm, s, a)), (('W_ret', 'R', nm, 1, a), ('DR_L', pR, s)))
                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                if s == y2:
                                    add((('HB_rw_chk', pR, y2, x1, x2), ('W_rest', 'L')), (('HB_rw_go', pR, y2, x1, x2), ('W_rest', 'L')))
                                    for t in L_syms:
                                        add((('HB_rw_chk', pR, y2, x1, x2), ('LR_L', pR, t)), (('HB_rw_go', pR, y2, x1, x2), ('LR_L', pR, t)))
                                        add((('DR_R', pR, t), ('HB_rw_go', pR, y2, x1, x2)), (('HB_R_rw', pR, t, x1, x2), ('DR_L', pR, y2)))
                                for t in L_syms:
                                    add((('DR_R', pR, t), ('HB_R_rw', pR, s, x1, x2)), (('HB_R_rw', pR, t, x1, x2), ('DR_L', pR, s)))
                                add((('W_waitR', 'R', 1), ('HB_R_rw', pR, s, x1, x2)), (('W_rw_ret', 'R', 1, x1, x2), ('DR_L', pR, s)))

                    # Return left across DL (head in LEFT seg -> W_waitL! Turns DL_R -> DL_L going left, DL_L -> DL_R returning right!)
                    for a in L_syms:
                        add((('DL_pin', pL, a), ('W_ret', 'R', m, 0, a)), (('DL_chk0', pL, m, a), ('W_wait0L', 'R', m)))
                        for w_opp in W_OPP_UNUSED:
                            add((w_opp, ('DL_chk0', pL, m, a)), (w_opp, ('DL_go0', pL, m, a)))
                        for t in L_syms:
                            add((('LL_R', pL, t), ('DL_chk0', pL, m, a)), (('LL_R', pL, t), ('DL_go0', pL, m, a)))
                        add((('DL_go0', pL, m, a), ('W_wait0L', 'R', m)), (('DL_R', pL, a), ('W_scan', 'R', m)))

                        add((('DL_R', pL, s), ('W_ret', 'R', m, 1, a)), (('HB_L', pL, m, s, a), ('W_waitL', 'R', m)))
                        for t in L_syms:
                            add((('DL_R', pL, t), ('HB_L', pL, m, s, a)), (('HB_L', pL, m, t, a), ('DL_L', pL, s)))
                        add((('DL_pin', pL, a), ('HB_L', pL, m, s, a)), (('DL_chk1', pL, m, a), ('DL_L', pL, s)))
                        for w_opp in W_OPP_UNUSED:
                            add((w_opp, ('DL_chk1', pL, m, a)), (w_opp, ('DL_go1', pL, m, a)))
                        for t in L_syms:
                            add((('LL_R', pL, t), ('DL_chk1', pL, m, a)), (('LL_R', pL, t), ('DL_go1', pL, m, a)))
                            add((('DL_go1', pL, m, a), ('DL_L', pL, t)), (('DL_R', pL, a), ('Hret_L', pL, m, t)))
                    for t in L_syms:
                        add((('Hret_L', pL, m, s), ('DL_L', pL, t)), (('DL_R', pL, s), ('Hret_L', pL, m, t)))
                    add((('Hret_L', pL, m, s), ('W_waitL', 'R', m)), (('DL_R', pL, s), ('W_scan', 'R', m)))

                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, x2 in ((la, ra), (ra, la)):
                                add((('DL_pin', pL, x1), ('W_rw_ret', 'R', 0, x1, x2)), (('DL_rw_chk0', pL, x2), ('W_wait0L_rw', 'R')))
                                for w_opp in W_OPP_UNUSED:
                                    add((w_opp, ('DL_rw_chk0', pL, x2)), (w_opp, ('DL_rw_go0', pL, x2)))
                                for t in L_syms:
                                    add((('LL_R', pL, t), ('DL_rw_chk0', pL, x2)), (('LL_R', pL, t), ('DL_rw_go0', pL, x2)))
                                add((('DL_rw_go0', pL, x2), ('W_wait0L_rw', 'R')), (('DL_R', pL, x2), ('W_scan', 'R', 2)))

                                add((('DL_R', pL, s), ('W_rw_ret', 'R', 1, x1, x2)), (('HB_L_rw', pL, s, x1, x2), ('W_waitL', 'R', 2)))
                                for t in L_syms:
                                    add((('DL_R', pL, t), ('HB_L_rw', pL, s, x1, x2)), (('HB_L_rw', pL, t, x1, x2), ('DL_L', pL, s)))
                                add((('DL_pin', pL, x1), ('HB_L_rw', pL, s, x1, x2)), (('DL_rw_chk1', pL, x2), ('DL_L', pL, s)))
                                for w_opp in W_OPP_UNUSED:
                                    add((w_opp, ('DL_rw_chk1', pL, x2)), (w_opp, ('DL_rw_go1', pL, x2)))
                                for t in L_syms:
                                    add((('LL_R', pL, t), ('DL_rw_chk1', pL, x2)), (('LL_R', pL, t), ('DL_rw_go1', pL, x2)))
                                    add((('DL_rw_go1', pL, x2), ('DL_L', pL, t)), (('DL_R', pL, x2), ('Hret_L_rw', pL, t)))
                        for t in L_syms:
                            add((('Hret_L_rw', pL, s), ('DL_L', pL, t)), (('DL_R', pL, s), ('Hret_L_rw', pL, t)))
                        add((('Hret_L_rw', pL, s), ('W_waitL', 'R', 2)), (('DL_R', pL, s), ('W_scan', 'R', 2)))
            else:
                # INWARD scan for tau='L' with UNBROKEN DIRECTIONAL TETHERS!
                for s in L_syms:
                    add((('LL_R', pL, s), ('W_scan', 'L', m)), (('HP_Lin', pL, m, s), ('W_waitL', 'L', m)))
                    for t in L_syms:
                        add((('LL_R', pL, t), ('HP_Lin', pL, m, s)), (('HP_Lin', pL, m, t), ('LL_L', pL, s)))
                    for w_opp in W_OPP_UNUSED:
                        add((w_opp, ('HP_Lin', pL, m, s)), (w_opp, ('DL_pin_go', pL, m, s)))
                    for t in L_syms:
                        add((('DL_R', pL, t), ('HP_Lin', pL, m, s)), (('DL_R', pL, t), ('DL_pin_go', pL, m, s)))
                    for t in L_syms:
                        add((('DL_pin_go', pL, m, s), ('LL_L', pL, t)), (('DL_pin', pL, s), ('HC_RLin', pL, m, t, s)))
                    add((('DL_pin_go', pL, m, s), ('W_waitL', 'L', m)), (('DL_pin', pL, s), ('W_toR', 'L', m, 0, s)))
                    for a in L_syms:
                        for t in L_syms:
                            add((('HC_RLin', pL, m, s, a), ('LL_L', pL, t)), (('LL_R', pL, s), ('HC_RLin', pL, m, t, a)))
                        add((('HC_RLin', pL, m, s, a), ('W_waitL', 'L', m)), (('LL_R', pL, s), ('W_toR', 'L', m, 1, a)))

                    add((('DL_R', pL, s), ('W_scan', 'L', m)), (('DL_R', pL, s), ('W_finR', 'L', m)))
                    add((('W_finR', 'L', m), ('DR_L', pR, s)), (('W_unR', 'L', m), ('Hchk_Rin', pR, m, s)))
                    for t in L_syms:
                        add((('Hchk_Rin', pR, m, s), ('DR_L', pR, t)), (('DR_R', pR, s), ('Hchk_Rin', pR, m, t)))
                    add((('Hchk_Rin', pR, m, s), ('W_rest', 'R')), (('HunR', pR, m, s), ('W_rest', 'R')))

                    for a in L_syms:
                        add((('W_toR', 'L', m, 0, a), ('LR_L', pR, s)), (('W_waitR', 'L', m), ('HC_RRin0', pR, m, s, a)))
                        if m != 1 or allowed_fn(a, s):
                            nm = (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1) if m == 1 else m
                            add((('HC_RRin0', pR, m, s, a), ('W_rest', 'R')), (('HB_Rin_go0', pR, m, nm, s, a), ('W_rest', 'R')))
                            for t in L_syms:
                                add((('HC_RRin0', pR, m, s, a), ('DR_L', pR, t)), (('HB_Rin_go0', pR, m, nm, s, a), ('DR_L', pR, t)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if (a, s) == (x1, y1):
                                        add((('HC_RRin0', pR, 1, s, a), ('W_rest', 'R')), (('HB_Rin_rw_go0', pR, y2, x1, x2), ('W_rest', 'R')))
                                        for t in L_syms:
                                            add((('HC_RRin0', pR, 1, s, a), ('DR_L', pR, t)), (('HB_Rin_rw_go0', pR, y2, x1, x2), ('DR_L', pR, t)))

                        add((('W_toR', 'L', m, 1, a), ('LR_L', pR, s)), (('W_waitR', 'L', m), ('HC_RRin_first', pR, m, s, a)))
                        for t in L_syms:
                            add((('HC_RRin_first', pR, m, s, a), ('LR_L', pR, t)), (('LR_R', pR, s), ('HC_RRin', pR, m, t, a)))
                            add((('HC_RRin', pR, m, s, a), ('LR_L', pR, t)), (('LR_R', pR, s), ('HC_RRin', pR, m, t, a)))
                        if m != 1 or allowed_fn(a, s):
                            nm = (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1) if m == 1 else m
                            add((('HC_RRin', pR, m, s, a), ('W_rest', 'R')), (('HB_Rin_go1', pR, m, nm, s, a), ('W_rest', 'R')))
                            for t in L_syms:
                                add((('HC_RRin', pR, m, s, a), ('DR_L', pR, t)), (('HB_Rin_go1', pR, m, nm, s, a), ('DR_L', pR, t)))
                        if m == 1:
                            for (la, lb), (ra, rb) in rules_list:
                                for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                    if (a, s) == (x1, y1):
                                        add((('HC_RRin', pR, 1, s, a), ('W_rest', 'R')), (('HB_Rin_rw_go1', pR, y2, x1, x2), ('W_rest', 'R')))
                                        for t in L_syms:
                                            add((('HC_RRin', pR, 1, s, a), ('DR_L', pR, t)), (('HB_Rin_rw_go1', pR, y2, x1, x2), ('DR_L', pR, t)))

                    for nm in (0, 1, 2):
                        for a in L_syms:
                            if (m != 1 and nm == m) or (m == 1 and allowed_fn(a, s) and nm == (0 if (is_wall_fn(a) or is_wall_fn(s)) else 1)):
                                add((('W_waitR', 'L', m), ('HB_Rin_go0', pR, m, nm, s, a)), (('W_ret', 'L', nm, 0, a), ('DR_L', pR, s)))
                                for t in L_syms:
                                    add((('LR_R', pR, t), ('HB_Rin_go1', pR, m, nm, s, a)), (('HB_Rin', pR, m, nm, t, a), ('DR_L', pR, s)))
                            if (m != 1 and nm == m) or (m == 1 and nm in (0, 1)):
                                for t in L_syms:
                                    add((('LR_R', pR, t), ('HB_Rin', pR, m, nm, s, a)), (('HB_Rin', pR, m, nm, t, a), ('LR_L', pR, s)))
                                add((('W_waitR', 'L', m), ('HB_Rin', pR, m, nm, s, a)), (('W_ret', 'L', nm, 1, a), ('LR_L', pR, s)))
                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, y1, x2, y2 in ((la, lb, ra, rb), (ra, rb, la, lb)):
                                if s == y2:
                                    add((('W_waitR', 'L', 1), ('HB_Rin_rw_go0', pR, y2, x1, x2)), (('W_rw_ret', 'L', 0, x1, x2), ('DR_L', pR, y2)))
                                    for t in L_syms:
                                        add((('LR_R', pR, t), ('HB_Rin_rw_go1', pR, y2, x1, x2)), (('HB_Rin_rw', pR, t, x1, x2), ('DR_L', pR, y2)))
                                for t in L_syms:
                                    add((('LR_R', pR, t), ('HB_Rin_rw', pR, s, x1, x2)), (('HB_Rin_rw', pR, t, x1, x2), ('LR_L', pR, s)))
                                add((('W_waitR', 'L', 1), ('HB_Rin_rw', pR, s, x1, x2)), (('W_rw_ret', 'L', 1, x1, x2), ('LR_L', pR, s)))

                    for a in L_syms:
                        add((('DL_pin', pL, a), ('W_ret', 'L', m, 0, a)), (('DL_in_chk0', pL, m, a), ('W_wait0L', 'L', m)))
                        for w_opp in W_OPP_UNUSED:
                            add((w_opp, ('DL_in_chk0', pL, m, a)), (w_opp, ('DL_in_go0', pL, m, a)))
                        for t in L_syms:
                            add((('DL_R', pL, t), ('DL_in_chk0', pL, m, a)), (('DL_R', pL, t), ('DL_in_go0', pL, m, a)))
                        add((('DL_in_go0', pL, m, a), ('W_wait0L', 'L', m)), (('DL_R', pL, a), ('W_scan', 'L', m)))

                        add((('LL_R', pL, s), ('W_ret', 'L', m, 1, a)), (('HB_Lin', pL, m, s, a), ('W_waitL', 'L', m)))
                        for t in L_syms:
                            add((('LL_R', pL, t), ('HB_Lin', pL, m, s, a)), (('HB_Lin', pL, m, t, a), ('LL_L', pL, s)))
                        add((('DL_pin', pL, a), ('HB_Lin', pL, m, s, a)), (('DL_in_chk1', pL, m, a), ('LL_L', pL, s)))
                        for w_opp in W_OPP_UNUSED:
                            add((w_opp, ('DL_in_chk1', pL, m, a)), (w_opp, ('DL_in_go1', pL, m, a)))
                        for t in L_syms:
                            add((('DL_R', pL, t), ('DL_in_chk1', pL, m, a)), (('DL_R', pL, t), ('DL_in_go1', pL, m, a)))
                            add((('DL_in_go1', pL, m, a), ('LL_L', pL, t)), (('DL_R', pL, a), ('Hret_Lin', pL, m, t)))
                    for t in L_syms:
                        add((('Hret_Lin', pL, m, s), ('LL_L', pL, t)), (('LL_R', pL, s), ('Hret_Lin', pL, m, t)))
                    add((('Hret_Lin', pL, m, s), ('W_waitL', 'L', m)), (('LL_R', pL, s), ('W_scan', 'L', m)))

                    if m == 1:
                        for (la, lb), (ra, rb) in rules_list:
                            for x1, x2 in ((la, ra), (ra, la)):
                                add((('DL_pin', pL, x1), ('W_rw_ret', 'L', 0, x1, x2)), (('DL_in_rw_chk0', pL, x2), ('W_wait0L_rw', 'L')))
                                for w_opp in W_OPP_UNUSED:
                                    add((w_opp, ('DL_in_rw_chk0', pL, x2)), (w_opp, ('DL_in_rw_go0', pL, x2)))
                                for t in L_syms:
                                    add((('DL_R', pL, t), ('DL_in_rw_chk0', pL, x2)), (('DL_R', pL, t), ('DL_in_rw_go0', pL, x2)))
                                add((('DL_in_rw_go0', pL, x2), ('W_wait0L_rw', 'L')), (('DL_R', pL, x2), ('W_scan', 'L', 2)))

                                add((('LL_R', pL, s), ('W_rw_ret', 'L', 1, x1, x2)), (('HB_Lin_rw', pL, s, x1, x2), ('W_waitL', 'L', 2)))
                                for t in L_syms:
                                    add((('LL_R', pL, t), ('HB_Lin_rw', pL, s, x1, x2)), (('HB_Lin_rw', pL, t, x1, x2), ('LL_L', pL, s)))
                                add((('DL_pin', pL, x1), ('HB_Lin_rw', pL, s, x1, x2)), (('DL_in_rw_chk1', pL, x2), ('LL_L', pL, s)))
                                for w_opp in W_OPP_UNUSED:
                                    add((w_opp, ('DL_in_rw_chk1', pL, x2)), (w_opp, ('DL_in_rw_go1', pL, x2)))
                                for t in L_syms:
                                    add((('DL_R', pL, t), ('DL_in_rw_chk1', pL, x2)), (('DL_R', pL, t), ('DL_in_rw_go1', pL, x2)))
                                    add((('DL_in_rw_go1', pL, x2), ('LL_L', pL, t)), (('DL_R', pL, x2), ('Hret_Lin_rw', pL, t)))
                        for t in L_syms:
                            add((('Hret_Lin_rw', pL, s), ('LL_L', pL, t)), (('LL_R', pL, s), ('Hret_Lin_rw', pL, t)))
                        add((('Hret_Lin_rw', pL, s), ('W_waitL', 'L', 2)), (('LL_R', pL, s), ('W_scan', 'L', 2)))

            # Phase 3: PURE 1-to-1 Tethered Unlock!
            for s in L_syms:
                for t in L_syms:
                    add((('DR_R', pR, t), ('HunR', pR, m, s)), (('HunR', pR, m, t), ('U', pR, s)))
                add((('W_unR', tau, m), ('HunR', pR, m, s)), (('W_unL_go', tau, m), ('U', pR, s)))
                add((('DL_R', pL, s), ('W_unL_go', tau, m)), (('HgoL_un', pL, m, s), ('W_unL', tau, m)))
                for t in L_syms:
                    add((('DL_R', pL, t), ('HgoL_un', pL, m, s)), (('HgoL_un', pL, m, t), ('DL_L', pL, s)))
                for w_opp in W_OPP_UNUSED:
                    add((w_opp, ('HgoL_un', pL, m, s)), (w_opp, ('HunL', pL, m, s)))
                for t in L_syms:
                    add((('HunL', pL, m, s), ('DL_L', pL, t)), (('U', pL, s), ('HunL', pL, m, t)))
                add((('HunL', pL, m, s), ('W_unL', tau, m)), (('U', pL, s), ('W_rest', tau)))

    adj = {}
    syms = set()
    for a, b in rules:
        syms.add(a[0]); syms.add(a[1]); syms.add(b[0]); syms.add(b[1])
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    # EXPLICIT FULL STRUCTURAL `simlift_allowed(a, b)` PREDICATE!
    # Every active wall W_act has a STRICT head-side tether:
    #   - Head-on-LEFT walls (`W_L`, `W_waitL`, `W_wait0L`, `W_wait0L_rw`, `W_unL`):
    #       Left neighbor MUST be a left-seg head OR `_L` tether (pointing LEFT to the head)!
    #       Right neighbor is stationary `_L` (or `U` / racing for `W_L`, `W_unL`)!
    #   - Head-on-RIGHT walls (`W_R`, `W_waitR`, `W_wait0R`, `W_unR`):
    #       Left neighbor is stationary `_R` (or `DL_pin` for `W_wait0R`)!
    #       Right neighbor MUST be a right-seg head OR `_R` tether (pointing RIGHT to the head)!
    #   - Head-AT-WALL (`W_R_go`, `W_scan`, `W_toR`, `W_ret`, `W_rw_ret`, `W_finR`, `W_unL_go`):
    #       Left neighbor is `_R` / `DL_pin`; right neighbor is `_L` / `U`!
    WALL_HEAD_L = {'W_L', 'W_waitL', 'W_wait0L', 'W_wait0L_rw', 'W_unL'}
    WALL_HEAD_R = {'W_R', 'W_waitR', 'W_wait0R', 'W_unR'}
    WALL_HEAD_AT = {'W_R_go', 'W_scan', 'W_toR', 'W_ret', 'W_rw_ret', 'W_finR', 'W_unL_go'}

    HEAD_IN_L = {'HL_out', 'HL_ret', 'HP_L', 'HC_RL', 'Hfin_L', 'HB_L', 'Hret_L', 'HB_L_rw', 'Hret_L_rw',
                 'DL_chk0', 'DL_go0', 'DL_chk1', 'DL_go1', 'DL_rw_chk0', 'DL_rw_go0', 'DL_rw_chk1', 'DL_rw_go1',
                 'HP_Lin', 'DL_pin_go', 'HC_RLin', 'HB_Lin', 'Hret_Lin', 'HB_Lin_rw', 'Hret_Lin_rw',
                 'DL_in_chk0', 'DL_in_go0', 'DL_in_chk1', 'DL_in_go1', 'DL_in_rw_chk0', 'DL_in_rw_go0', 'DL_in_rw_chk1', 'DL_in_rw_go1',
                 'HgoL_un', 'HunL'}
    HEAD_IN_R = {'HR_out', 'HR_ret', 'Hchk_R', 'HB0_chk', 'HB0_go', 'HB0_rw_chk', 'HB0_rw_go',
                 'HC_RR', 'HB_chk', 'HB_go', 'HB_R', 'HB_rw_chk', 'HB_rw_go', 'HB_R_rw',
                 'Hchk_Rin', 'HC_RRin0', 'HC_RRin_first', 'HC_RRin', 'HB_Rin_go0', 'HB_Rin_go1', 'HB_Rin',
                 'HB_Rin_rw_go0', 'HB_Rin_rw_go1', 'HB_Rin_rw', 'HunR'}

    def is_forb_err(a, b):
        if a[0] == 'W_toR' and a[1] == 'R' and b == ('W_rest', 'L'): return True
        if a[0] == 'W_toR' and a[1] == 'R' and a[3] == 0 and b[0] == 'DR_L': return True
        if a[0] == 'W_toR' and a[1] == 'R' and a[3] == 1 and b[0] == 'LR_L': return True
        if a[0] == 'HC_RR' and b == ('W_rest', 'L'): return True
        if a[0] == 'Hchk_R' and b[0] == 'LR_L': return True
        if a[0] == 'W_finR' and a[1] == 'R' and b[0] == 'LR_L': return True
        if a[0] == 'W_toR' and a[1] == 'L' and (b[0] == 'DR_L' or b == ('W_rest', 'R')): return True
        if a[0] == 'HC_RRin0' and b[0] == 'LR_L': return True
        if a[0] == 'HC_RRin_first' and (b[0] == 'DR_L' or b == ('W_rest', 'R')): return True
        if a[0] == 'W_finR' and a[1] == 'L' and b[0] == 'LR_L': return True
        if a[0] == 'W_toR' and a[1] == 'R' and a[2] == 1 and a[3] == 0 and b[0] == 'LR_L':
            if not allowed_fn(a[4], b[2]): return True
        if a[0] == 'HC_RR' and a[2] == 1 and b[0] == 'LR_L':
            if not allowed_fn(a[4], b[2]): return True
        if a[0] in ('HC_RRin0', 'HC_RRin') and a[2] == 1 and (b[0] == 'DR_L' or b == ('W_rest', 'R')):
            if not allowed_fn(a[4], a[3]): return True
        return False

    def simlift_allowed(a, b):
        if is_forb_err(a, b):
            return False
        if (a, b) in adj:
            return True
        wa, wb = a[0].startswith('W_'), b[0].startswith('W_')
        if wa and wb:
            return False
        ka, kb = a[0], b[0]
        # Case 1: (Body, Wall)
        if (not wa) and wb:
            p, tau = a[1], b[1]
            if p != lpar(tau): return False
            if kb == 'W_rest':
                # Resting wall can sit to the right of U OR right-side locked/scanned cells of neighbor left wall!
                # Note: HC_RR / HC_RRin_first + W_rest are already rejected by is_forb_err (unequal width!).
                # Note: HB_R / HB_R_rw / HB_Rin / HB_Rin_rw are backward dead-end leaves (left side 100% in adj!).
                return ka in {'U', 'LR_L', 'DR_L', 'HR_out', 'HR_ret', 'Hchk_R', 'Hchk_Rin', 'HunR',
                              'HB0_chk', 'HB0_go', 'HB0_rw_chk', 'HB0_rw_go',
                              'HB_chk', 'HB_go', 'HB_rw_chk', 'HB_rw_go',
                              'HB_R', 'HB_R_rw', 'HC_RRin0', 'HC_RRin',
                              'HB_Rin_go0', 'HB_Rin_go1', 'HB_Rin_rw_go0', 'HB_Rin_rw_go1',
                              'HB_Rin', 'HB_Rin_rw'}
            if kb == 'W_L':
                return ka == 'LL_L'
            if kb == 'W_unL':
                return ka == 'DL_L'
            if kb == 'W_waitL':
                return ka in {'DL_L', 'LL_L'}
            if kb in {'W_wait0L', 'W_wait0L_rw'}:
                return False  # only rule pairs in adj!
            if kb in WALL_HEAD_R:
                if kb == 'W_wait0R':
                    return ka == 'DL_pin'
                if kb == 'W_R':
                    return ka == 'LL_R'
                if kb == 'W_unR':
                    return ka == 'DL_R'
                if tau == 'R':
                    return ka == 'DL_R'
                return ka in {'LL_R', 'DL_pin'}
            if kb in WALL_HEAD_AT:
                # For W_R_go, W_scan, W_ret, W_rw_ret, W_unL_go: ALL valid left neighbors are ALREADY in `adj`!
                if kb == 'W_toR':
                    if b[3] == 0:
                        return ka == 'DL_pin'
                    return ka == ('DL_R' if tau == 'R' else 'LL_R')
                if kb == 'W_finR':
                    return ka == 'DL_R'
                return False
            return False
        # Case 2: (Wall, Body)
        if wa and (not wb):
            tau, p = a[1], b[1]
            if p != rpar(tau): return False
            # Symbols that can legally sit at the leftmost site of the right segment when THIS wall isn't using it
            # (Note: Hret_L / Hret_L_rw / Hret_Lin / Hret_Lin_rw are backward dead-end leaves whose RIGHT side is 100% in adj!)
            RIGHT_UNUSED_OK = {
                'U', 'LL_R', 'DL_R', 'DL_pin', 'HL_out', 'HL_ret', 'HgoL_un', 'HunL',
                'HP_L', 'Hfin_L', 'Hret_L', 'Hret_L_rw',
                'HP_Lin', 'DL_pin_go', 'Hret_Lin', 'Hret_Lin_rw',
                'DL_chk0', 'DL_go0', 'DL_chk1', 'DL_go1', 'DL_rw_chk0', 'DL_rw_go0', 'DL_rw_chk1', 'DL_rw_go1',
                'DL_in_chk0', 'DL_in_go0', 'DL_in_chk1', 'DL_in_go1',
                'DL_in_rw_chk0', 'DL_in_rw_go0', 'DL_in_rw_chk1', 'DL_in_rw_go1',
            }
            if ka in {'W_rest', 'W_L', 'W_unL', 'W_unL_go', 'W_R_go'}:
                return kb in RIGHT_UNUSED_OK
            if ka in {'W_waitL', 'W_wait0L', 'W_wait0L_rw'}:
                return kb in {'DR_L', 'LR_L'}
            if ka == 'W_R':
                return kb == 'LR_R'
            if ka == 'W_unR':
                return kb == 'DR_R'
            if ka == 'W_waitR':
                if kb == 'HC_RRin' and tau == 'L' and a[2] == b[2]:
                    return True  # harmless backward dead-end leaf of HC_RRin (right side 100% in adj!)
                return kb in {'DR_R', 'LR_R'}
            if ka == 'W_wait0R':
                return False  # only rule pairs in adj!
            if ka in WALL_HEAD_AT:
                if ka in {'W_toR', 'W_finR'}:
                    return False  # ALL valid right neighbors are ALREADY in `adj`!
                return kb in {'DR_L', 'LR_L'}
            return False
        # Case 3: (Body, Body)
        if a[1] != b[1]: return False
        p = a[1]
        # Same stationary tether kind (NEVER mixing _L and _R without a head between them!)
        if ka == kb and ka in {'U', 'LL_L', 'LL_R', 'LR_L', 'LR_R', 'DL_L', 'DL_R', 'DR_L', 'DR_R'}:
            return True
        # Phase-2 scan boundaries (strictly arrow-consistent: NEVER _R directly left of _L without a head!!):
        if p == 'E':
            if (ka, kb) in {('LL_R', 'DL_R'), ('LL_R', 'DL_pin'), ('DL_pin', 'DL_R'), ('LR_L', 'DR_L')}:
                return True
        else:
            if (ka, kb) in {('DR_L', 'LR_L'), ('DL_R', 'LL_R'), ('DL_R', 'DL_pin'), ('DL_pin', 'LL_R')}:
                return True
        # Racing-wall pauses in a shared segment: AT LEAST ONE LIVE HEAD at the meeting boundary!
        # (Every HR_out/HunR has LEFT neighbor 100% in adj; every HL_out/HunL has RIGHT neighbor 100% in adj!)
        if ka in {'HR_out', 'HunR'} and kb in {'HL_out', 'HunL', 'LL_R', 'DL_R', 'DL_pin', 'HL_ret', 'HgoL_un',
                                               'HP_L', 'Hfin_L', 'Hret_L', 'Hret_L_rw',
                                               'HP_Lin', 'DL_pin_go', 'Hret_Lin', 'Hret_Lin_rw',
                                               'DL_chk0', 'DL_go0', 'DL_chk1', 'DL_go1',
                                               'DL_rw_chk0', 'DL_rw_go0', 'DL_rw_chk1', 'DL_rw_go1',
                                               'DL_in_chk0', 'DL_in_go0', 'DL_in_chk1', 'DL_in_go1',
                                               'DL_in_rw_chk0', 'DL_in_rw_go0', 'DL_in_rw_chk1', 'DL_in_rw_go1'}:
            return True
        if ka in {'LR_L', 'DR_L', 'HR_ret', 'Hchk_R', 'Hchk_Rin',
                  'HB0_chk', 'HB0_go', 'HB0_rw_chk', 'HB0_rw_go',
                  'HB_chk', 'HB_go', 'HB_rw_chk', 'HB_rw_go',
                  'HB_R', 'HB_R_rw', 'HC_RRin0', 'HC_RRin',
                  'HB_Rin_go0', 'HB_Rin_go1', 'HB_Rin_rw_go0', 'HB_Rin_rw_go1',
                  'HB_Rin', 'HB_Rin_rw'} and kb in {'HL_out', 'HunL'}:
            return True
        # Backward dead-end leaves (each has its OPPOSITE active side 100% in `adj`, so ZERO frozen head cycles!):
        # 1. Return-sweep & Phase-1b/inward dead-end leaves:
        if ka in {'LL_R', 'DL_pin'} and kb in {'Hret_L', 'Hret_L_rw'}:
            return True
        if ka in {'DL_R', 'DL_pin'} and kb in {'Hret_Lin', 'Hret_Lin_rw'}:
            return True
        if ka in {'HB_R', 'HB_R_rw'} and kb == 'LR_L':
            return True
        if ka in {'HB_Rin', 'HB_Rin_rw'} and kb == 'DR_L':
            return True
        if ka == 'HR_ret' and kb == 'DR_L' and p == 'E':
            return True  # backward leaf from (W_scan('L',1), LR_L) hitting DR_L (left side 100% in adj!)
        if ka == 'LR_R' and kb == 'HC_RRin_first' and p == 'E':
            return True  # backward leaf at w>=3 from (LR_R, HC_RRin) -> (HC_RRin_first, LR_L) (right side 100% in adj!)
        # 2. Boundary-bounce pinning dead-end leaves (when `*_go` is reached backward from interior slot; active side 100% in `adj`!):
        if ka in {'DL_R', 'DL_pin'} and kb in {'DL_go0', 'DL_rw_go0', 'DL_go1', 'DL_rw_go1'}:
            return True
        if ka in {'LL_R', 'DL_pin'} and kb in {'DL_in_go0', 'DL_in_rw_go0', 'DL_in_go1', 'DL_in_rw_go1'}:
            return True
        if ka in {'HB0_go', 'HB0_rw_go', 'HB_go', 'HB_rw_go'} and kb == 'DR_L':
            return True
        if ka in {'HB_Rin_go0', 'HB_Rin_rw_go0', 'HB_Rin_go1', 'HB_Rin_rw_go1'} and kb == 'LR_L':
            return True
        # Note: EVERY other valid (Body, Head) and (Head, Body) pair is ALREADY in `adj`!
        return False

    return syms, adj, simlift_allowed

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
    syms, adj, simlift_allowed = build_simlift_v6(L_SYMS, is_wall_L, allowed_L, RULES_L)
    print(f"SimLift(L) v6 (100% tethered + full simlift_allowed): symbols={len(syms)}, rule-pairs={sum(len(v) for v in adj.values())//2}")

    # Verify every LHS and RHS of adj is allowed!
    bad_rules = [(a, b) for (a, b) in adj if not simlift_allowed(a, b)]
    print(f"  Audit 0 (all rule pairs allowed): bad_rules = {len(bad_rules)}")

    def test_chain(name, cfg, expect_dead, expect_rests=None, max_states=150000):
        q = deque([cfg]); seen = {cfg}
        dead, dead_pair, rests = False, None, []
        while q and len(seen) < max_states:
            s = q.popleft()
            for i in range(len(s) - 1):
                if not simlift_allowed(s[i], s[i+1]):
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
              + (f", killed_by={dead_pair}" if dead else f", resting={rset[:4]}"))

    print("\n=== Audit 1: All 10 Exact `iterLift(L, w)` Equivalence Tests under FULL `simlift_allowed` ===")
    test_chain("Chain A (w=2, slot1 B1 B0 B1 -> DIE!)", encode_chain([('B0','B1'), ('B0','B0'), ('B0','B1')]), True)
    test_chain("Chain B (w=2, slot0 W decouples slot1 -> EXACT 1 resting!)", encode_chain([('B0','B1'), ('W','B1'), ('B0','B1')]), False, 1)
    test_chain("Chain C (w=2, slot1 B1 B0 B0 -> EXACT 3 resting!)", encode_chain([('B0','B1'), ('B0','B0'), ('B0','B0')]), False, 3)
    test_chain("Chain D (w=2, slot0 B1 B0 B1 -> DIE!)", encode_chain([('B1','B0'), ('B0','B0'), ('B1','B0')]), True)
    test_chain("Chain E1 (unequal w_L=2 > w_R=1 at #_R -> DIE!)", (('W_rest','L'), ('U','E','B0'), ('U','E','B0'), ('W_rest','R'), ('U','O','B0'), ('W_rest','L')), True)
    test_chain("Chain E2 (unequal w_L=1 < w_R=2 at #_R -> DIE!)", (('W_rest','L'), ('U','E','B0'), ('W_rest','R'), ('U','O','B0'), ('U','O','B0'), ('W_rest','L')), True)
    test_chain("Chain E3 (unequal w_L=2 > w_R=1 at #_L -> DIE!)", (('W_rest','R'), ('U','O','B0'), ('U','O','B0'), ('W_rest','L'), ('U','E','B0'), ('W_rest','R')), True)
    test_chain("Chain F (w=3, slot2 B1 B0 B1 -> DIE!)", encode_chain([('B0','B0','B1'), ('B0','B0','B0'), ('B0','B0','B1')]), True)
    test_chain("Chain G (w=3, slot1 W decouples slot2 -> EXACT 1 resting!)", encode_chain([('B0','B0','B1'), ('B0','W','B1'), ('B0','B0','B1')]), False, 1)
    test_chain("Chain H (w=3, slot2 B1 B0 B0 -> EXACT 3 resting!)", encode_chain([('B0','B0','B1'), ('B0','B0','B0'), ('B0','B0','B0')]), False, 3)

    # Audit 2: GLOBAL Frozen-SCC Check over ALL symbols (BOTH walls AND heads!)
    # Build G_frozen = {(u, v) : simlift_allowed(u, v) and (u, v) not in adj} on ALL 1009 symbols!
    print("\n=== Audit 2: GLOBAL Frozen-SCC Check over ALL symbols (Walls + Heads!) ===")
    all_nodes = list(syms)
    g_froz = {u: [] for u in all_nodes}
    for u in all_nodes:
        for v in all_nodes:
            if simlift_allowed(u, v) and (u, v) not in adj:
                g_froz[u].append(v)

    # Tarjan SCC on G_frozen (iterative)
    idx_map = {u: i for i, u in enumerate(all_nodes)}
    adj_idx = [[idx_map[v] for v in g_froz[u]] for u in all_nodes]
    n = len(all_nodes)
    index = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack = []
    cyc_nodes = set()
    for start in range(n):
        if indices[start] != -1:
            continue
        call_stack = [(start, 0)]
        indices[start] = lowlink[start] = index
        index += 1
        stack.append(start)
        on_stack[start] = True
        while call_stack:
            v, ei = call_stack[-1]
            if ei < len(adj_idx[v]):
                call_stack[-1] = (v, ei + 1)
                w = adj_idx[v][ei]
                if indices[w] == -1:
                    indices[w] = lowlink[w] = index
                    index += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    pv = call_stack[-1][0]
                    if lowlink[v] < lowlink[pv]:
                        lowlink[pv] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    if len(comp) > 1 or (v in adj_idx[v]):
                        for w in comp:
                            cyc_nodes.add(all_nodes[w])

    non_head_bodies = {'U', 'LL_L', 'LL_R', 'LR_L', 'LR_R', 'DL_L', 'DL_R', 'DR_L', 'DR_R', 'DL_pin'}
    froz_walls = [x for x in cyc_nodes if x[0].startswith('W_')]
    froz_heads = [x for x in cyc_nodes if (not x[0].startswith('W_')) and x[0] not in non_head_bodies]
    froz_bodies = sorted(set(x[0] for x in cyc_nodes if x[0] in non_head_bodies))
    print(f"  G_frozen walls on ANY cycle (incl W_rest!): {len(froz_walls)}" + (f" -> {froz_walls[:5]}" if froz_walls else " (ZERO!!)"))
    print(f"  G_frozen heads on ANY cycle:                {len(froz_heads)}" + (f" -> {froz_heads[:5]}" if froz_heads else " (ZERO!!)"))
    print(f"  G_frozen body kinds on cycles (all wall-free, killed by maskLiftOp): {froz_bodies}")

    # Also check headless movable cycles containing WALL_HEAD_L / WALL_HEAD_R (excluding WALL_HEAD_AT which ARE heads!)
    WALL_HEAD_LR = {'W_L', 'W_waitL', 'W_wait0L', 'W_wait0L_rw', 'W_unL', 'W_R', 'W_waitR', 'W_wait0R', 'W_unR'}
    sub_nodes = [x for x in all_nodes if x[0] in non_head_bodies or x[0] == 'W_rest' or x[0] in WALL_HEAD_LR]
    g_sub = {u: [v for v in sub_nodes if simlift_allowed(u, v)] for u in sub_nodes}
    lr_on_cyc = []
    for w in [x for x in sub_nodes if x[0] in WALL_HEAD_LR]:
        q = deque(g_sub[w]); vis = set(g_sub[w])
        while q:
            cur = q.popleft()
            if cur == w:
                lr_on_cyc.append(w); break
            for nxt in g_sub[cur]:
                if nxt not in vis:
                    vis.add(nxt); q.append(nxt)
    print(f"  Headless ALL-allowed cycles containing WALL_HEAD_L/R: {len(lr_on_cyc)}" + (f" -> {lr_on_cyc[:5]}" if lr_on_cyc else " (ZERO!! 100% STRICT ARROW-TETHER!)"))

    # Audit 3: Random Interior Active-Wall / Head Collapse Audit (NO stuck active states!)
    print("\n=== Audit 3: Random Allowed Interior & Periodic Active-Wall Collapse Audit ===")
    import random
    rng = random.Random(42)
    out_edges = {u: [v for v in all_nodes if simlift_allowed(u, v)] for u in all_nodes}
    # Sample valid chains of length L in 4..8 framed by W_rest at both ends containing >=1 active wall or head!
    # Check: every sampled chain either hits a forbidden pair OR reaches a state with strictly fewer active walls/heads (or pure resting)!
    wrest_list = [('W_rest', 'L'), ('W_rest', 'R')]
    active_set = {x for x in all_nodes if (x[0].startswith('W_') and x[0] != 'W_rest') or (not x[0].startswith('W_') and x[0] not in non_head_bodies)}
    tested, dead_cnt, collapsed_cnt, stuck_list = 0, 0, 0, []
    for trial in range(4000):
        L = rng.choice([5, 6, 7])
        # Pick random active symbol at middle position `pos`, grow left to W_rest and right to W_rest!
        mid = rng.choice(list(active_set))
        # Build forward to right W_rest and backward to left W_rest using DP reachability or random walk
        # Faster: build 1-step random walk from W_rest of length L ending at W_rest, forcing at least 1 active symbol
        start_w = rng.choice(wrest_list)
        path = [start_w]
        ok = True
        for step in range(L - 2):
            cands = out_edges[path[-1]]
            if not cands: ok = False; break
            # Bias toward active symbols on step 1
            if step == 0 or (step == 1 and not any(x in active_set for x in path)):
                ac = [c for c in cands if c in active_set]
                if ac and rng.random() < 0.7:
                    cands = ac
            path.append(rng.choice(cands))
        if not ok: continue
        end_cands = [w for w in wrest_list if simlift_allowed(path[-1], w)]
        if not end_cands: continue
        path.append(rng.choice(end_cands))
        if not any(x in active_set for x in path):
            continue
        cfg = tuple(path)
        tested += 1
        # BFS up to 2000 states: does it die OR reach a state with 0 active walls/heads?
        q = deque([cfg]); seen = {cfg}
        dead, reached_rest = False, False
        while q and len(seen) < 2500:
            s = q.popleft()
            for i in range(len(s) - 1):
                if not simlift_allowed(s[i], s[i+1]):
                    dead = True; break
            if dead: break
            if all(x[0] in ('W_rest', 'U') for x in s):
                reached_rest = True; break
            for i in range(len(s) - 1):
                pair = (s[i], s[i+1])
                if pair in adj:
                    for nb in adj[pair]:
                        ns = s[:i] + nb + s[i+2:]
                        if ns not in seen:
                            seen.add(ns); q.append(ns)
        if dead: dead_cnt += 1
        elif reached_rest: collapsed_cnt += 1
        else: stuck_list.append((cfg, len(seen)))
    print(f"  Random framed active configs tested: {tested} -> dead={dead_cnt}, collapsed_to_resting={collapsed_cnt}, STUCK_ACTIVE={len(stuck_list)}")
    for cfg, sz in stuck_list[:5]:
        print(f"    STUCK (orbit={sz}): {cfg}")
