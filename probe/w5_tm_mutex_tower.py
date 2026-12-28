"""
Wave 5 Track A Probe 4 (v2): Zero-Overlap 1-to-1 Arrowed Pass-Through Zipper
+ FULL 2-Level Mutual-Exclusion (Allow-Pause) Nesting + Adversarial Cycle/STUCK_ACTIVE Audit!

Why this fixes BOTH:
  - Wave 4's `306^t` exponential state blowup -> O(t^2) states => `tower(Omega(sqrt(d)))`
    (and feeds directly into Super-Site Binary-Level `w -> tower(2^w)` => PENTATION `F_4`!)
  - Red-Team's #126 "No-Arrow Tokenless-Wall Escape" -> 100% unbroken `< / >` arrow tether
    across ALL cells including PASS cells!

Exact 1-to-1 pass-cell invariant:
  - Pass cells (`P`) NEVER bounce (`HL_toR_P` has `o=0` only; `HR_toL_P`, `KR_gt_P` have `o=0` only).
  - Expanding `HL_toL_P(o=1)` ONLY comes from `R_wake_P` / `R_L_pass_P` (NEVER from `R_W_enterL` / `R_L_stepL`).
  - Expanding `HR_toR_P(o=1)` ONLY comes from `R_W_enterR_new_P` / `R_R_pass_P` (NEVER from `R_W_enterR_old` / `R_R_stepR`).
  - Expanding `HR_end_P(o=1)` ONLY comes from `R_end_pass_P` (NEVER from `R_end_exitW` / `R_end_stepR`).
  - `KL_lt_P(o=1)` ONLY exists after `HL_end_P(o=1)` at left wall (so `KL_lt_P(o=1)` is `end`-only,
    never triggers `R_W_enterL` / `R_L_stepL`, and we tag it `KL_end_P` so it is 100% disjoint!).
"""
from collections import deque, defaultdict
import time

def left_par(tau): return 'E' if tau == 'R' else 'O'
def right_par(tau): return 'O' if tau == 'R' else 'E'
def c0_wall(tau): return 1 if tau == 'R' else 0

def build_arrow_pass_zipper(has_pass=True):
    WALLS = []
    for tau in ('R', 'L'):
        WALLS.append(('W_rest', tau))
        for hasR in (0, 1):
            WALLS.append(('W_gt', tau, hasR))
            for bL in (0, 1):
                for c in (0, 1):
                    WALLS.append(('W_toR', tau, hasR, bL, c))
        WALLS.append(('W_lt', tau))
        for c in (0, 1):
            WALLS.append(('W_toL', tau, c))
        WALLS.append(('W_end', tau))

    BIT_STATES = []
    for p in ('E', 'O'):
        for u in (0, 1):
            BIT_STATES.append(('U_B', p, u))
            for f in (0, 1):
                for o in (0, 1):
                    BIT_STATES.append(('KL_lt_B', p, f, o, u))
                    if o == 0:
                        BIT_STATES.append(('KL_gt_B', p, f, 0, u))
                    for c in (0, 1):
                        BIT_STATES.append(('HL_toL_B', p, f, o, u, c))
                    for bL in (0, 1):
                        for c in (0, 1):
                            BIT_STATES.append(('HL_toR_B', p, f, o, u, bL, c))
                    BIT_STATES.append(('HL_end_B', p, f, o, u))
            for o in (0, 1):
                for cin in (0, 1):
                    if o == 0:
                        BIT_STATES.append(('KR_lt_B', p, 0, u, cin))
                    BIT_STATES.append(('KR_gt_B', p, o, u, cin))
                    for bL in (0, 1):
                        for c in (0, 1):
                            BIT_STATES.append(('HR_toR_B', p, o, u, cin, bL, c))
                    for cc in (0, 1):
                        BIT_STATES.append(('HR_toL_B', p, o, u, cin, cc))
                    BIT_STATES.append(('HR_end_B', p, o, u, cin))

    PASS_STATES = [('U_P',)]
    if has_pass:
        for p in ('E', 'O'):
            for f in (0, 1):
                # o=0 states for KL_P:
                PASS_STATES.append(('KL_lt_P', p, f, 0))
                PASS_STATES.append(('KL_gt_P', p, f, 0))
                for c in (0, 1):
                    PASS_STATES.append(('HL_toL_P', p, f, 0, c))
                    PASS_STATES.append(('HL_toL_P', p, f, 1, c))  # o=1: scanning left onto U_P!
                for bL in (0, 1):
                    for c in (0, 1):
                        PASS_STATES.append(('HL_toR_P', p, f, 0, bL, c))  # ALWAYS o=0!
                PASS_STATES.append(('HL_end_P', p, f, 0))
                PASS_STATES.append(('HL_end_P', p, f, 1))  # o=1: at left wall!
                PASS_STATES.append(('KL_end_P', p, f, 1))  # o=1: ONLY after HL_end_P(o=1) steps right!
            # KR_P states:
            PASS_STATES.append(('KR_lt_P', p, 0))
            PASS_STATES.append(('KR_gt_P', p, 0))  # ALWAYS o=0!
            for bL in (0, 1):
                for c in (0, 1):
                    PASS_STATES.append(('HR_toR_P', p, 0, bL, c))
                    PASS_STATES.append(('HR_toR_P', p, 1, bL, c))  # o=1: scanning right onto U_P!
            for cc in (0, 1):
                PASS_STATES.append(('HR_toL_P', p, 0, cc))  # ALWAYS o=0!
            PASS_STATES.append(('HR_end_P', p, 0))
            PASS_STATES.append(('HR_end_P', p, 1))  # o=1: trailing U_P before right wall!

    def is_wall(s): return s[0].startswith('W_')
    def is_rest(s): return s[0] in ('U_B', 'U_P')
    def is_KL(s): return s[0].startswith('KL_') or s[0].startswith('HL_')
    def is_KR(s): return s[0].startswith('KR_') or s[0].startswith('HR_')
    def is_B(s): return s[0].endswith('_B')
    def is_P(s): return s[0].endswith('_P')
    def par_of(s): return None if s[0] == 'U_P' else s[1]
    def kl_f(s): return s[2]
    def kl_o(s): return s[3]
    def kr_o(s): return s[2]

    KL_DATA = {True: [(u,) for u in (0, 1)], False: [()]}
    KR_DATA = {True: [(v, cin) for v in (0, 1) for cin in (0, 1)], False: [()]}
    def mk_KL(pref, isB, p, f, o, data, extra=()):
        return (pref + ('_B' if isB else '_P'), p, f, o) + data + extra
    def mk_KR(pref, isB, p, o, data, extra=()):
        return (pref + ('_B' if isB else '_P'), p, o) + data + extra

    RULES = []
    def add(l, r, nm): RULES.append((l, r, nm))
    kinds = [True, False] if has_pass else [True]

    for tau in ('R', 'L'):
        pL, pR, c0 = left_par(tau), right_par(tau), c0_wall(tau)

        # 1. R_wake
        for u in (0, 1):
            add((('U_B', pL, u), ('W_rest', tau)),
                (('HL_toR_B', pL, 1, 1, u, u, c0), ('W_gt', tau, 0)), 'R_wake_B')
        if has_pass:
            add((('U_P',), ('W_rest', tau)),
                (('HL_toL_P', pL, 1, 1, c0), ('W_gt', tau, 0)), 'R_wake_P')

        # 3. R_L_enterW
        for u in (0, 1):
            for bL in (0, 1):
                for c in (0, 1):
                    add((('HL_toR_B', pL, 1, 1, u, bL, c), ('W_gt', tau, 0)),
                        (('KL_lt_B',  pL, 1, 1, u), ('W_toR', tau, 0, bL, c)), 'R_L_enterW_B0')
                    add((('HL_toR_B', pL, 1, 0, u, bL, c), ('W_gt', tau, 1)),
                        (('KL_lt_B',  pL, 1, 0, u), ('W_toR', tau, 1, bL, c)), 'R_L_enterW_B1')
        if has_pass:
            for hasR in (0, 1):
                for bL in (0, 1):
                    for c in (0, 1):
                        add((('HL_toR_P', pL, 1, 0, bL, c), ('W_gt', tau, hasR)),
                            (('KL_lt_P',  pL, 1, 0), ('W_toR', tau, hasR, bL, c)), f'R_L_enterW_P{hasR}')

        # 4. R_W_enterR_new (hasR=0 -> o_R=1!)
        for bL in (0, 1):
            for c in (0, 1):
                v = bL ^ c; cc = bL & c
                add((('W_toR', tau, 0, bL, c), ('U_B', pR, v)),
                    (('W_lt', tau), ('HR_toL_B', pR, 1, v, c, cc)), 'R_W_enterR_new_B')
                if has_pass:
                    add((('W_toR', tau, 0, bL, c), ('U_P',)),
                        (('W_lt', tau), ('HR_toR_P', pR, 1, bL, c)), 'R_W_enterR_new_P')

        # 5. R_W_enterR_old (hasR=1; KR_gt_P has o=0 ONLY!)
        for isB in kinds:
            for oR in ((0, 1) if isB else (0,)):
                for data in KR_DATA[isB]:
                    for bL in (0, 1):
                        for c in (0, 1):
                            add((('W_toR', tau, 1, bL, c), mk_KR('KR_gt', isB, pR, oR, data)),
                                (('W_lt', tau), mk_KR('HR_toR', isB, pR, oR, data, (bL, c))), 'R_W_enterR_old')

        # 9. R_R_enterW (HR_toL_P has o=0 ONLY!)
        for isB in kinds:
            for oR in ((0, 1) if isB else (0,)):
                for data in KR_DATA[isB]:
                    for cc in (0, 1):
                        add((('W_lt', tau), mk_KR('HR_toL', isB, pR, oR, data, (cc,))),
                            (('W_toL', tau, cc), mk_KR('KR_gt', isB, pR, oR, data)), 'R_R_enterW')

        # 10. R_W_enterL (KL_lt_P has o=0 ONLY! Never KL_end_P!)
        for isB in kinds:
            for oL in ((0, 1) if isB else (0,)):
                for data in KL_DATA[isB]:
                    for cc in (0, 1):
                        add((mk_KL('KL_lt', isB, pL, 1, oL, data), ('W_toL', tau, cc)),
                            (mk_KL('HL_toL', isB, pL, 1, oL, data, (cc,)), ('W_gt', tau, 1)), 'R_W_enterL')

        # 13. R_end_start (wall tau on left of pR segment! Only o=1 and carry c=0!)
        w_anys = [('W_rest', tau), ('W_gt', tau, 0)] + [('W_toR', tau, 0, bL, c) for bL in (0, 1) for c in (0, 1)]
        for wany in w_anys:
            for isB in kinds:
                for f in (0, 1):
                    for data in KL_DATA[isB]:
                        add((wany, mk_KL('HL_toL', isB, pR, f, 1, data, (0,))),
                            (wany, mk_KL('HL_end', isB, pR, f, 1, data)), 'R_end_start')

        # 14b. R_end_enterW (ONLY hasR=1 -> enforces w_L >= 1 B cell! For P at f=1, hasR=1 implies oL=0!)
        for isB in kinds:
            for oL in ((0, 1) if isB else (0,)):
                for data in KL_DATA[isB]:
                    add((mk_KL('HL_end', isB, pL, 1, oL, data), ('W_gt', tau, 1)),
                        (mk_KL('KL_lt',  isB, pL, 1, oL, data), ('W_end', tau)), 'R_end_enterW')

        # 14c. R_end_exitW (KR_gt_P has o=0 ONLY!)
        for isB in kinds:
            for oR in ((0, 1) if isB else (0,)):
                for data in KR_DATA[isB]:
                    add((('W_end', tau), mk_KR('KR_gt', isB, pR, oR, data)),
                        (('W_lt', tau), mk_KR('HR_end', isB, pR, oR, data)), 'R_end_exitW')

    for p in ('E', 'O'):
        # 2. R_L_stepR (HL_toR_P has o=0 ONLY!)
        for isB1 in kinds:
            for isB2 in kinds:
                for f2 in (0, 1):
                    for o1 in ((0, 1) if isB1 else (0,)):
                        for d1 in KL_DATA[isB1]:
                            for d2 in KL_DATA[isB2]:
                                for bL in (0, 1):
                                    for c in (0, 1):
                                        add((mk_KL('HL_toR', isB1, p, 0, o1, d1, (bL, c)), mk_KL('KL_gt', isB2, p, f2, 0, d2)),
                                            (mk_KL('KL_lt',  isB1, p, 0, o1, d1), mk_KL('HL_toR', isB2, p, f2, 0, d2, (bL, c))), 'R_L_stepR')
        # 6. R_R_stepR (KR_gt_P has o=0 ONLY!)
        for isB1 in kinds:
            for isB2 in kinds:
                for o2 in ((0, 1) if isB2 else (0,)):
                    for d1 in KR_DATA[isB1]:
                        for d2 in KR_DATA[isB2]:
                            for bL in (0, 1):
                                for c in (0, 1):
                                    add((mk_KR('HR_toR', isB1, p, 0, d1, (bL, c)), mk_KR('KR_gt', isB2, p, o2, d2)),
                                        (mk_KR('KR_lt',  isB1, p, 0, d1), mk_KR('HR_toR', isB2, p, o2, d2, (bL, c))), 'R_R_stepR')
        # 7. R_R_bounce (o=1 -> drops to o=0, new U becomes o=1!)
        for isB1 in kinds:
            for d1 in KR_DATA[isB1]:
                for bL in (0, 1):
                    for c in (0, 1):
                        v2 = bL ^ c; cc = bL & c
                        add((mk_KR('HR_toR', isB1, p, 1, d1, (bL, c)), ('U_B', p, v2)),
                            (mk_KR('KR_lt',  isB1, p, 0, d1), ('HR_toL_B', p, 1, v2, c, cc)), 'R_R_bounce_B')
                        if has_pass:
                            add((mk_KR('HR_toR', isB1, p, 1, d1, (bL, c)), ('U_P',)),
                                (mk_KR('KR_lt',  isB1, p, 0, d1), ('HR_toR_P', p, 1, bL, c)), 'R_R_pass_P')
        # 8. R_R_stepL (HR_toL_P has o=0 ONLY!)
        for isB1 in kinds:
            for isB2 in kinds:
                for o2 in ((0, 1) if isB2 else (0,)):
                    for d1 in KR_DATA[isB1]:
                        for d2 in KR_DATA[isB2]:
                            for cc in (0, 1):
                                add((mk_KR('KR_lt',  isB1, p, 0, d1), mk_KR('HR_toL', isB2, p, o2, d2, (cc,))),
                                    (mk_KR('HR_toL', isB1, p, 0, d1, (cc,)), mk_KR('KR_gt', isB2, p, o2, d2)), 'R_R_stepL')
        # 11. R_L_stepL (KL_lt_P has o=0 ONLY!)
        for isB1 in kinds:
            for isB2 in kinds:
                for f2 in (0, 1):
                    for o1 in ((0, 1) if isB1 else (0,)):
                        for d1 in KL_DATA[isB1]:
                            for d2 in KL_DATA[isB2]:
                                for cc in (0, 1):
                                    add((mk_KL('KL_lt',  isB1, p, 0, o1, d1), mk_KL('HL_toL', isB2, p, f2, 0, d2, (cc,))),
                                        (mk_KL('HL_toL', isB1, p, 0, o1, d1, (cc,)), mk_KL('KL_gt', isB2, p, f2, 0, d2)), 'R_L_stepL')
        # 12. R_L_bounce (o=1 -> drops to o=0, new U becomes o=1!)
        for isB2 in kinds:
            for f2 in (0, 1):
                for d2 in KL_DATA[isB2]:
                    for cc in (0, 1):
                        for u in (0, 1):
                            add((('U_B', p, u), mk_KL('HL_toL', isB2, p, f2, 1, d2, (cc,))),
                                (('HL_toR_B', p, 0, 1, u, u, cc), mk_KL('KL_gt', isB2, p, f2, 0, d2)), 'R_L_bounce_B')
                        if has_pass:
                            add((('U_P',), mk_KL('HL_toL', isB2, p, f2, 1, d2, (cc,))),
                                (('HL_toL_P', p, 0, 1, cc), mk_KL('KL_gt', isB2, p, f2, 0, d2)), 'R_L_pass_P')
        # 14a. R_end_stepL
        for isB1 in kinds:
            for isB2 in kinds:
                for f2 in (0, 1):
                    for o1 in (0, 1):
                        dst_pref = 'KL_lt' if (isB1 or o1 == 0) else 'KL_end'
                        for d1 in KL_DATA[isB1]:
                            for d2 in KL_DATA[isB2]:
                                add((mk_KL('HL_end', isB1, p, 0, o1, d1), mk_KL('KL_gt', isB2, p, f2, 0, d2)),
                                    (mk_KL(dst_pref, isB1, p, 0, o1, d1), mk_KL('HL_end', isB2, p, f2, 0, d2)), 'R_end_stepL')
        # 14d. R_end_stepR (KR_gt_P has o=0 ONLY!)
        for isB1 in kinds:
            for isB2 in kinds:
                for o2 in ((0, 1) if isB2 else (0,)):
                    for d1 in KR_DATA[isB1]:
                        for d2 in KR_DATA[isB2]:
                            add((mk_KR('HR_end', isB1, p, 0, d1), mk_KR('KR_gt', isB2, p, o2, d2)),
                                (mk_KR('KR_lt',  isB1, p, 0, d1), mk_KR('HR_end', isB2, p, o2, d2)), 'R_end_stepR')
        # 14e. R_end_pass_P (HR_end(o=1) U_P <-> KR_lt(o=0) HR_end_P(o=1))
        if has_pass:
            for isB1 in kinds:
                for d1 in KR_DATA[isB1]:
                    add((mk_KR('HR_end', isB1, p, 1, d1), ('U_P',)),
                        (mk_KR('KR_lt',  isB1, p, 0, d1), ('HR_end_P', p, 1)), 'R_end_pass_P')

    lh, rh, errs = {}, {}, []
    for l, r, nm in RULES:
        if l == r: errs.append(('SELF', nm, l))
        if l in lh: errs.append(('LHS', l, lh[l], nm))
        if r in rh: errs.append(('RHS', r, rh[r], nm))
        lh[l] = nm; rh[r] = nm

    def is_L_outer_ok(s, after_wall=False):
        if not is_KL(s) or kl_o(s) != 1: return False
        k = s[0]
        if k == 'KL_lt_B': return True
        if k == 'KL_end_P': return after_wall  # KL_end_P ONLY allowed right after left wall!
        if k in ('HL_toL_B', 'HL_toL_P'):
            cc = s[-1]
            if after_wall and cc != 0: return False
            return True
        if k == 'HL_toR_B':
            _, p, f, o, u, bL, c = s
            if bL != u: return False
            if f == 1 and c != c0_wall('R' if p == 'E' else 'L'): return False
            return True
        if k in ('HL_end_B', 'HL_end_P'):
            return after_wall
        return False

    def is_R_outer_ok(s, before_wall=False):
        if not is_KR(s) or kr_o(s) != 1: return False
        k = s[0]
        if k == 'KR_gt_B': return True
        if k in ('HR_toR_B', 'HR_toR_P'): return not before_wall
        if k == 'HR_toL_B':
            _, p, o, v, cin, cc = s
            return cc == ((1 - v) & cin)
        if k in ('HR_end_B', 'HR_end_P'):
            return before_wall
        return False

    def allowed(a, b):
        wa, wb = is_wall(a), is_wall(b)
        if wa and wb: return False

        if (not wa) and wb:
            tau = b[1]; pL = left_par(tau)
            if a[0] != 'U_P' and par_of(a) != pL: return False
            ka, kb = a[0], b[0]
            if kb == 'W_rest':
                if is_rest(a): return True
                if is_KR(a): return is_R_outer_ok(a, before_wall=True)
                return False
            if kb == 'W_gt':
                hasR = b[2]
                if not (is_KL(a) and kl_f(a) == 1): return False
                o = kl_o(a)
                if hasR == 0:
                    if is_B(a): return ka == 'HL_toR_B' and o == 1
                    if ka == 'HL_toL_P' and o == 1: return a[-1] == c0_wall(tau)
                    return ka in ('KL_gt_P', 'HL_toL_P', 'HL_toR_P') and o == 0
                else:
                    if ka in ('KL_gt_B', 'KL_gt_P'): return True
                    if ka in ('HL_toR_B', 'HL_toR_P'): return o == 0
                    if ka in ('HL_toL_B', 'HL_end_B'): return True
                    # For P at f=1 with hasR=1: a B cell was ALREADY checked to the left, so o MUST be 0!
                    if ka in ('HL_toL_P', 'HL_end_P'): return o == 0
                    return False
            if kb == 'W_toR':
                hasR = b[2]
                if ka not in ('KL_lt_B', 'KL_lt_P') or kl_f(a) != 1: return False
                if is_B(a): return (kl_o(a) == 1) if hasR == 0 else (kl_o(a) == 0)
                return kl_o(a) == 0
            if kb in ('W_lt', 'W_toL'):
                return ka in ('KL_lt_B', 'KL_lt_P') and kl_f(a) == 1
            if kb == 'W_end':
                return ka in ('KL_lt_B', 'KL_lt_P', 'KL_end_P') and kl_f(a) == 1
            return False

        if wa and (not wb):
            tau = a[1]; pR = right_par(tau)
            if b[0] != 'U_P' and par_of(b) != pR: return False
            ka, kb = a[0], b[0]
            if ka == 'W_rest':
                if is_rest(b): return True
                if is_KL(b): return is_L_outer_ok(b, after_wall=True)
                return False
            if ka == 'W_gt':
                hasR = a[2]
                if hasR == 1: return kb in ('KR_gt_B', 'KR_gt_P')
                if is_rest(b): return True
                if is_KL(b): return is_L_outer_ok(b, after_wall=True)
                return False
            if ka == 'W_toR':
                _, _, hasR, bL, c = a
                if hasR == 1: return kb in ('KR_gt_B', 'KR_gt_P')
                if kb == 'U_B': return b[2] == (bL ^ c)
                if kb == 'U_P': return True
                if is_KL(b): return is_L_outer_ok(b, after_wall=True)
                return False
            if ka == 'W_lt':
                # HR_end_P(o=1) ONLY appears after a checked B (KR_lt), NEVER immediately right of W_lt!
                if kb == 'HR_end_P' and kr_o(b) == 1: return False
                return kb in ('KR_lt_B', 'KR_lt_P', 'HR_toR_B', 'HR_toR_P', 'HR_toL_B', 'HR_toL_P', 'HR_end_B', 'HR_end_P')
            if ka in ('W_toL', 'W_end'):
                return kb in ('KR_gt_B', 'KR_gt_P')
            return False

        if a[0] != 'U_P' and b[0] != 'U_P' and par_of(a) != par_of(b): return False
        if is_KL(a) and kl_f(a) == 1: return False
        ka, kb = a[0], b[0]
        if is_rest(a):
            if is_rest(b): return True
            if is_KL(b): return is_L_outer_ok(b, after_wall=False)
            return False
        if is_KR(a):
            oa = kr_o(a)
            if is_rest(b):
                if oa != 1: return False
                if ka in ('HR_toR_B', 'HR_toR_P'):
                    bL, c = a[-2], a[-1]
                    if kb == 'U_B': return b[2] == (bL ^ c)
                    return True
                if ka in ('HR_end_B', 'HR_end_P'):
                    return kb == 'U_P'
                return is_R_outer_ok(a, before_wall=False)
            if is_KL(b):
                if ka in ('HR_end_B', 'HR_end_P'): return False
                return is_R_outer_ok(a, before_wall=False) and is_L_outer_ok(b, after_wall=False)
            if is_KR(b):
                if oa != 0: return False
                if ka in ('KR_lt_B', 'KR_lt_P'):
                    return kb in ('KR_lt_B', 'KR_lt_P', 'HR_toR_B', 'HR_toR_P', 'HR_toL_B', 'HR_toL_P', 'HR_end_B', 'HR_end_P')
                if ka in ('HR_toR_B', 'HR_toR_P', 'HR_toL_B', 'HR_toL_P', 'HR_end_B', 'HR_end_P', 'KR_gt_B', 'KR_gt_P'):
                    return kb in ('KR_gt_B', 'KR_gt_P')
                return False
            return False
        if is_KL(a):
            if is_KL(b):
                if kl_o(b) != 0: return False
                if ka in ('KL_lt_B', 'KL_lt_P', 'KL_end_P'):
                    if ka == 'KL_end_P':
                        return kb in ('KL_lt_B', 'KL_lt_P', 'HL_end_B', 'HL_end_P')
                    return kb in ('KL_lt_B', 'KL_lt_P', 'HL_toL_B', 'HL_toL_P', 'HL_toR_B', 'HL_toR_P', 'HL_end_B', 'HL_end_P')
                if ka in ('HL_toL_B', 'HL_toL_P', 'HL_toR_B', 'HL_toR_P', 'HL_end_B', 'HL_end_P', 'KL_gt_B', 'KL_gt_P'):
                    return kb in ('KL_gt_B', 'KL_gt_P')
                return False
            return False
        return False

    return WALLS, BIT_STATES, PASS_STATES, RULES, errs, allowed

WALLS, BIT_STATES, PASS_STATES, RULES, errs, allowed = build_arrow_pass_zipper(has_pass=True)
ALL_SYMS = WALLS + BIT_STATES + PASS_STATES
print(f"ZERO-OVERLAP Arrowed Pass-Through Zipper: WALLS={len(WALLS)}, BITS={len(BIT_STATES)}, "
      f"PASS={len(PASS_STATES)}, TOTAL={len(ALL_SYMS)}")
print(f"Rules: {len(RULES)}, overlap errors: {len(errs)}")
if errs:
    for e in errs[:10]: print("  OVERLAP:", e)
bad_r = [(nm, l, r) for l, r, nm in RULES if not (allowed(*l) and allowed(*r))]
print(f"Rules with forbidden LHS/RHS: {len(bad_r)}")
for br in bad_r[:10]: print("  BAD RULE:", br)

FWD = defaultdict(list)
for l, r, nm in RULES:
    FWD[l].append((r, nm))
    FWD[r].append((l, nm + '_inv'))

def bfs(start, max_states=30000):
    if not all(allowed(start[i], start[i+1]) for i in range(len(start)-1)):
        return False, 0, 'START_BAD'
    seen = {start}
    q = deque([start])
    L = len(start)
    while q:
        cur = q.popleft()
        for i in range(L - 1):
            for npair, nm in FWD.get((cur[i], cur[i+1]), ()):
                nxt = cur[:i] + npair + cur[i+2:]
                if i > 0 and not allowed(nxt[i-1], nxt[i]):
                    return False, len(seen), ('DEAD_L', nm, nxt[i-1], nxt[i])
                if i + 2 < L and not allowed(nxt[i+1], nxt[i+2]):
                    return False, len(seen), ('DEAD_R', nm, nxt[i+1], nxt[i+2])
                if nxt not in seen:
                    seen.add(nxt)
                    if len(seen) >= max_states:
                        return None, len(seen), 'LIMIT'
                    q.append(nxt)
    return True, len(seen), None

def seg(par, bits, p_pos=()):
    out = []
    for idx, u in enumerate(bits):
        if idx in p_pos: out.append(('U_P',))
        out.append(('U_B', par, u))
    if len(bits) in p_pos: out.append(('U_P',))
    return tuple(out)

print("\n=== TEST 1: VALID COUNTER CHAINS WITH ARBITRARY U_P PASS CELLS ===")
tests = [
    ("w=1, 2 segs, no P", seg('E',[0]) + (('W_rest','R'),) + seg('O',[1])),
    ("w=1, 2 segs, P everywhere!", seg('E',[0],(0,1)) + (('W_rest','R'),) + seg('O',[1],(0,1))),
    ("w=1, 3 segs, P everywhere!", seg('E',[0],(0,1)) + (('W_rest','R'),) + seg('O',[1],(0,1)) + (('W_rest','L'),) + seg('E',[1],(0,1))),
    ("w=2, 2 segs, P everywhere!", seg('E',[0,0],(0,1,2)) + (('W_rest','R'),) + seg('O',[1,0],(0,1,2))),
    ("w=2, 3 segs, P everywhere!", seg('E',[0,0],(0,1,2)) + (('W_rest','R'),) + seg('O',[1,0],(0,1,2)) + (('W_rest','L'),) + seg('E',[0,1],(0,1,2))),
    ("w=2, 4 segs, P between B", seg('E',[0,0],(1,)) + (('W_rest','R'),) + seg('O',[1,0],(1,)) + (('W_rest','L'),) + seg('E',[0,1],(1,)) + (('W_rest','R'),) + seg('O',[0,1],(1,))),
]
for label, ch in tests:
    alive, cnt, wit = bfs(ch, max_states=50000)
    print(f"  [{label:36s}] L={len(ch):2d}: alive={str(alive):5s}, orbit={cnt:5d}, wit={wit}")

print("\n=== TEST 2: ADVERSARIAL INVALID CHAINS (MUST ALL DIE!) ===")
adv = [
    ("Bad inc 0->0 with P", seg('E',[0],(0,1)) + (('W_rest','R'),) + seg('O',[0],(0,1))),
    ("Bad inc 00->10 with P", seg('E',[0,0],(0,1,2)) + (('W_rest','R'),) + seg('O',[0,1],(0,1,2))),
    ("Overflow #_L P 1 P #_R P 0 P #_L", (('W_rest','L'),) + seg('E',[1],(0,1)) + (('W_rest','R'),) + seg('O',[0],(0,1)) + (('W_rest','L'),)),
    ("Overflow w=2 #_L P 11 P #_R P 00 P #_L", (('W_rest','L'),) + seg('E',[1,1],(0,2)) + (('W_rest','R'),) + seg('O',[0,0],(0,2)) + (('W_rest','L'),)),
    ("Unequal wL=1,wR=2 with P", (('W_rest','L'),) + seg('E',[0],(1,)) + (('W_rest','R'),) + seg('O',[1,0],(0,1,2)) + (('W_rest','L'),)),
    ("Unequal wL=2,wR=1 with P", (('W_rest','L'),) + seg('E',[0,0],(0,2)) + (('W_rest','R'),) + seg('O',[1],(0,1)) + (('W_rest','L'),)),
    ("Empty w=0 seg #_L P P #_R P 0 #_L", (('W_rest','L'), ('U_P',), ('U_P',), ('W_rest','R'), ('U_P',), ('U_B','O',0), ('W_rest','L'))),
    ("Empty w=0 seg #_R P P #_L P 0 #_R", (('W_rest','R'), ('U_P',), ('U_P',), ('W_rest','L'), ('U_P',), ('U_B','E',0), ('W_rest','R'))),
    ("Missing-shuttle (KL_lt W_lt KR_gt)", (('KL_lt_B','E',1,1,0), ('W_lt','R'), ('KR_gt_B','O',1,1,1))),
    ("Missing-shuttle via P (KL_lt P KR_gt)", (('KL_lt_B','E',0,1,0), ('U_P',), ('KR_gt_B','O',1,1,1))),
]
for label, ch in adv:
    alive, cnt, wit = bfs(ch, max_states=50000)
    print(f"  [{label:42s}] L={len(ch):2d}: alive={str(alive):5s}, visited={cnt:5d}, wit={wit}")

print("\n=== TEST 3: EXHAUSTIVE RED-TEAM ATTACK — PERIODIC CYCLES OF ACTIVE/NON-RESTING SYMBOLS! ===")
# Check digraph of ALLOWED bigrams restricted to NON-RESTING symbols (excluding U_B, U_P) —
# ANY cycle containing an active wall/head/KL/KR without hitting a rewrite rule?
# Even stronger: check ALL pure zero-energy cycles (no rewrite rule fires on ANY bigram in the cycle!)
# excluding pure resting runs (U_B, U_P)!
non_rest = [s for s in ALL_SYMS if s[0] not in ('U_B', 'U_P')]
rule_bigrams = set()
for l, r, _ in RULES:
    rule_bigrams.add(l)
    rule_bigrams.add(r)

# Build directed graph on non_rest where edge a -> b exists iff allowed(a, b) AND (a, b) NOT in rule_bigrams!
# (Wait: also allow U_B, U_P in the cycle as long as the cycle contains AT LEAST ONE active symbol!)
# Check strongly connected components of the FROZEN digraph (allowed bigrams with NO rewrite rule!)
frozen_adj = defaultdict(list)
for a in ALL_SYMS:
    for b in ALL_SYMS:
        if allowed(a, b) and (a, b) not in rule_bigrams:
            frozen_adj[a].append(b)

# Find all SCCs of frozen_adj (Tarjan / simple Kosaraju)
def find_sccs(nodes, adj):
    visited = set()
    order = []
    def dfs1(u):
        stack = [(u, 0)]
        visited.add(u)
        while stack:
            v, idx = stack[-1]
            if idx < len(adj[v]):
                stack[-1] = (v, idx + 1)
                w = adj[v][idx]
                if w not in visited:
                    visited.add(w)
                    stack.append((w, 0))
            else:
                stack.pop()
                order.append(v)
    for n in nodes:
        if n not in visited: dfs1(n)
    radj = defaultdict(list)
    for u in nodes:
        for v in adj[u]:
            radj[v].append(u)
    visited.clear()
    sccs = []
    for u in reversed(order):
        if u not in visited:
            comp = []
            q = [u]; visited.add(u)
            while q:
                v = q.pop(); comp.append(v)
                for w in radj[v]:
                    if w not in visited:
                        visited.add(w); q.append(w)
            if len(comp) > 1 or (comp[0] in adj[comp[0]]):
                sccs.append(comp)
    return sccs

sccs = find_sccs(ALL_SYMS, frozen_adj)
print(f"Frozen (0-rule) cyclic SCCs in full {len(ALL_SYMS)}-state alphabet: {len(sccs)}")
for idx, comp in enumerate(sccs):
    kinds_in = sorted(set(s[0] for s in comp))
    print(f"  SCC {idx} (size {len(comp)}): kinds={kinds_in[:10]}")
