"""
Wave 5 Track A Probe 1 (v3): Exact 1-to-1 Single-Cursor Commuting-Token Zipper.

Key breakthrough over Wave 4's OneDTower (306^t -> O(t) additive states per level!):
  - PASS = [('P',)] carries ZERO Level-k bits/tags (models all lower levels 0..k-2 + Level-(k-1) non-anchors).
  - BITS = B(par, u, rm, eR, eL) lives ONLY on Level-(k-1) wall anchors (O(1) states per level!).
    * rm in {None, ('first', c), ('rest', c)}: marks right-checked B cells (1-to-1 carry & first-cell boundary!).
    * eR in {None, ('first', bL, c), ('rest', bL, c)}: 1-step echo for R crossing.
    * eL in {None, ('L', c)}: 1-step echo for L crossing.
  - All moving tokens (L_TOKENS, R_TOKENS) commute transparently past PASS (`T P = P T`),
    and left-branch tokens commute transparently past right-branch tokens (`R_tok L_tok = L_tok R_tok`).
"""
from collections import deque, defaultdict
import time

def left_par(tau): return 'E' if tau == 'R' else 'O'
def right_par(tau): return 'O' if tau == 'R' else 'E'
def c0_wall(tau): return 1 if tau == 'R' else 0

PASS = [('P',)]

RM_VALS = [None] + [(tag, c) for tag in ('first', 'rest') for c in (0, 1)]
ER_VALS = [None] + [(tag, bL, c) for tag in ('first', 'rest') for bL in (0, 1) for c in (0, 1)]
EL_VALS = [None] + [('L', c) for c in (0, 1)]

BITS = []
for p in ('E', 'O'):
    for u in (0, 1):
        for rm in RM_VALS:
            for eR in ER_VALS:
                if eR is not None and rm is not None:
                    continue
                for eL in EL_VALS:
                    BITS.append(('B', p, u, rm, eR, eL))

WALLS = []
for tau in ('R', 'L'):
    for wk in ('WL_rest', 'WS_rest', 'WM_rest', 'WR_rest', 'WM_wake1', 'WS_wake', 'WM_init', 'WM_act'):
        WALLS.append((wk, tau))

L_TOKENS = []
for p in ('E', 'O'):
    for lk in ('L_init', 'L', 'L_swap_init', 'L_swap', 'S_holdL_init', 'S_holdL', 'L_end_go', 'L_end', 'S_end_L'):
        L_TOKENS.append((lk, p))
    for c in (0, 1):
        for lk in ('S_init', 'L_ask_init', 'L_ask', 'S_toL'):
            L_TOKENS.append((lk, p, c))
    for bL in (0, 1):
        for c in (0, 1):
            for lk in ('S_backL_init', 'S_backL', 'S_toR_L_first', 'S_toR_L'):
                L_TOKENS.append((lk, p, bL, c))

R_TOKENS = []
for p in ('E', 'O'):
    for rk in ('R_init', 'R', 'R_swap_first', 'R_swap', 'S_holdR_first', 'S_holdR',
               'S_end_R', 'R_check_end', 'S_end_done', 'R_end'):
        R_TOKENS.append((rk, p))
    for bL in (0, 1):
        for c in (0, 1):
            for rk in ('S_toR_R_first', 'S_toR_R', 'R_ask_first', 'R_ask'):
                R_TOKENS.append((rk, p, bL, c))
    for cc in (0, 1):
        for rk in ('S_backR', 'S_toL_R'):
            R_TOKENS.append((rk, p, cc))

ALPHABET = PASS + BITS + WALLS + L_TOKENS + R_TOKENS
L_TOK_SET = set(L_TOKENS)
R_TOK_SET = set(R_TOKENS)
print(f"Alphabet: PASS={len(PASS)}, BITS={len(BITS)}, WALLS={len(WALLS)}, "
      f"L_TOK={len(L_TOKENS)}, R_TOK={len(R_TOKENS)}, TOTAL={len(ALPHABET)}")

def kind(s): return s[0]
def is_pass(s): return s[0] == 'P'
def is_bit(s): return s[0] == 'B'
def is_wall(s): return s[0].startswith('W')
def is_L_tok(s): return s in L_TOK_SET
def is_R_tok(s): return s in R_TOK_SET

# ============================================================
# 2. Reversible 2-Local Rewrite Rules (100% 1-to-1!)
# ============================================================
RULES = []
def add_rule(lhs, rhs, name):
    RULES.append((lhs, rhs, name))

# --- A. Wall Wakeup W1 -> W2 -> W3 & Shuttle Crossing ---
for tau in ('R', 'L'):
    pL = left_par(tau)
    pR = right_par(tau)
    c0 = c0_wall(tau)
    add_rule((('WM_rest', tau), ('WR_rest', tau)),
             (('WM_wake1', tau), ('R_init', pR)), 'W1_relR')
    add_rule((('WS_rest', tau), ('WM_wake1', tau)),
             (('WS_wake', tau), ('WM_init', tau)), 'W2_act')
    add_rule((('WL_rest', tau), ('WS_wake', tau)),
             (('L_init', pL), ('S_init', pL, c0)), 'W3_relLS')

    for bL in (0, 1):
        add_rule((('S_toR_L_first', pL, bL, c0), ('WM_init', tau)),
                 (('WM_act', tau), ('S_toR_R_first', pR, bL, c0)), 'W_crossR_first')
    for bL in (0, 1):
        for c in (0, 1):
            add_rule((('S_toR_L', pL, bL, c), ('WM_act', tau)),
                     (('WM_act', tau), ('S_toR_R', pR, bL, c)), 'W_crossR')
    for cc in (0, 1):
        add_rule((('WM_act', tau), ('S_toL_R', pR, cc)),
                 (('S_toL', pL, cc), ('WM_act', tau)), 'W_crossL')
    add_rule((('S_end_L', pL), ('WM_act', tau)),
             (('WM_act', tau), ('S_end_R', pR)), 'W_crossEnd')

# --- B. Left-branch cursor & shuttle ---
for p in ('E', 'O'):
    # First step (from L_init S_init -> L S_toR_L_first):
    for c in (0, 1):
        add_rule((('L_init', p), ('S_init', p, c)),
                 (('L_ask_init', p, c), ('S_holdL_init', p)), 'L1_init')
    for u in (0, 1):
        for rm in RM_VALS:
            for eR in ER_VALS:
                if eR is not None and rm is not None: continue
                for c in (0, 1):
                    add_rule((('B', p, u, rm, eR, None), ('L_ask_init', p, c)),
                             (('L_swap_init', p), ('B', p, u, rm, eR, ('L', c))), 'L2_init')
                    add_rule((('B', p, u, rm, eR, ('L', c)), ('S_holdL_init', p)),
                             (('S_backL_init', p, u, c), ('B', p, u, rm, eR, None)), 'L3_init')
    for u in (0, 1):
        for c in (0, 1):
            add_rule((('L_swap_init', p), ('S_backL_init', p, u, c)),
                     (('L', p), ('S_toR_L_first', p, u, c)), 'L4_init')

    # Subsequent steps (from L S_toL -> L S_toR_L):
    for c in (0, 1):
        add_rule((('L', p), ('S_toL', p, c)),
                 (('L_ask', p, c), ('S_holdL', p)), 'L1_ask')
    for u in (0, 1):
        for rm in RM_VALS:
            for eR in ER_VALS:
                if eR is not None and rm is not None: continue
                for c in (0, 1):
                    add_rule((('B', p, u, rm, eR, None), ('L_ask', p, c)),
                             (('L_swap', p), ('B', p, u, rm, eR, ('L', c))), 'L2_step')
                    add_rule((('B', p, u, rm, eR, ('L', c)), ('S_holdL', p)),
                             (('S_backL', p, u, c), ('B', p, u, rm, eR, None)), 'L3_back')
    for u in (0, 1):
        for c in (0, 1):
            add_rule((('L_swap', p), ('S_backL', p, u, c)),
                     (('L', p), ('S_toR_L', p, u, c)), 'L4_emit')

    # L_end at left wall (ONLY L_ask(0), NEVER L_ask_init -> enforces w_L >= 1 & no overflow!)
    tau_left = 'L' if p == 'E' else 'R'
    for w_edge in (('WR_rest', tau_left), ('WM_wake1', tau_left), ('WM_init', tau_left), ('WM_act', tau_left)):
        add_rule((w_edge, ('L_ask', p, 0)),
                 (w_edge, ('L_end_go', p)), 'L5_endWall')
    add_rule((('L_end_go', p), ('S_holdL', p)),
             (('L_end', p), ('S_end_L', p)), 'L6_emitEnd')

    # Flying shuttles across B (with eL == None):
    for u in (0, 1):
        for rm in RM_VALS:
            for eR in ER_VALS:
                if eR is not None and rm is not None: continue
                b = ('B', p, u, rm, eR, None)
                for c in (0, 1):
                    add_rule((b, ('S_toL', p, c)), (('S_toL', p, c), b), 'SL_flyL')
                for bL in (0, 1):
                    for c in (0, 1):
                        add_rule((('S_toR_L_first', p, bL, c), b), (b, ('S_toR_L_first', p, bL, c)), 'SL_flyR_first')
                        add_rule((('S_toR_L', p, bL, c), b), (b, ('S_toR_L', p, bL, c)), 'SL_flyR')
                add_rule((('S_end_L', p), b), (b, ('S_end_L', p)), 'SL_flyEnd')

# --- C. Right-branch cursor & shuttle (first vs rest 100% 1-to-1!) ---
for p in ('E', 'O'):
    # First right bit (from S_toR_R_first R_init -> sets rm=('first', c), emits S_toL_R(cc) R):
    for bL in (0, 1):
        for c in (0, 1):
            add_rule((('S_toR_R_first', p, bL, c), ('R_init', p)),
                     (('S_holdR_first', p), ('R_ask_first', p, bL, c)), 'R1_first')
    for bL in (0, 1):
        for c in (0, 1):
            v = bL ^ c
            cc = bL & c
            for eL in EL_VALS:
                add_rule((('R_ask_first', p, bL, c), ('B', p, v, None, None, eL)),
                         (('B', p, v, None, ('first', bL, c), eL), ('R_swap_first', p)), 'R2_first')
                add_rule((('S_holdR_first', p), ('B', p, v, None, ('first', bL, c), eL)),
                         (('B', p, v, ('first', c), None, eL), ('S_backR', p, cc)), 'R3_first')
                # Note: R3_first sets rm=('first', c), while R3_back sets rm=('rest', c) -> DISJOINT RHS!
    # Wait: R4_emit uses S_backR with BOTH R_swap_first and R_swap?
    # Check: (S_backR(cc), R_swap_first) -> (S_toL_R(cc), R) and (S_backR(cc), R_swap) -> (S_toL_R(cc), R) would collide!
    # Wait: WHY do we even need R_swap_first?!
    # R2_first produces (B(..., ('first', bL, c)), R_swap), and R2_step produces (B(..., ('rest', bL, c)), R_swap) —
    # THEIR RHSs ARE ALREADY DISJOINT because B's eR is ('first', ...) vs ('rest', ...)!!
    # So we ONLY need ONE R_swap!! Let's check:
    #   R2_first: (R_ask_first, B(None, None)) <-> (B(None, ('first', bL, c)), R_swap)
    #   R2_step:  (R_ask,       B(None, None)) <-> (B(None, ('rest',  bL, c)), R_swap)
    #   R3_first: (S_holdR_first, B(None, ('first', bL, c))) <-> (B(('first', c), None), S_backR(cc))
    #   R3_step:  (S_holdR,       B(None, ('rest',  bL, c))) <-> (B(('rest',  c), None), S_backR(cc))
    #   R4_emit:  (S_backR(cc), R_swap) <-> (S_toL_R(cc), R)
    # CHECK ALL 5 RHSs:
    #   R2_first RHS has eR=('first',..) vs R2_step RHS has eR=('rest',..) -> DISJOINT!
    #   R3_first RHS has rm=('first',c) vs R3_step RHS has rm=('rest',c) -> DISJOINT!
    #   R3_first LHS has eR=('first',bL,c) uniquely determined by (v, c) since bL = v^c -> 1-to-1!
    #   R4_emit is ONE rule -> 1-to-1!
    pass

# Cleanly replace R2_first to use R_swap (not R_swap_first):
RULES = [r for r in RULES if r[2] not in ('R2_first', 'R3_first')]
R_TOKENS = [t for t in R_TOKENS if t[0] != 'R_swap_first']
ALPHABET = PASS + BITS + WALLS + L_TOKENS + R_TOKENS
R_TOK_SET = set(R_TOKENS)

for p in ('E', 'O'):
    for bL in (0, 1):
        for c in (0, 1):
            v = bL ^ c
            cc = bL & c
            for eL in EL_VALS:
                add_rule((('R_ask_first', p, bL, c), ('B', p, v, None, None, eL)),
                         (('B', p, v, None, ('first', bL, c), eL), ('R_swap', p)), 'R2_first')
                add_rule((('S_holdR_first', p), ('B', p, v, None, ('first', bL, c), eL)),
                         (('B', p, v, ('first', c), None, eL), ('S_backR', p, cc)), 'R3_first')

    # Subsequent right bits:
    for bL in (0, 1):
        for c in (0, 1):
            add_rule((('S_toR_R', p, bL, c), ('R', p)),
                     (('S_holdR', p), ('R_ask', p, bL, c)), 'R1_ask')
    for bL in (0, 1):
        for c in (0, 1):
            v = bL ^ c
            cc = bL & c
            for eL in EL_VALS:
                add_rule((('R_ask', p, bL, c), ('B', p, v, None, None, eL)),
                         (('B', p, v, None, ('rest', bL, c), eL), ('R_swap', p)), 'R2_step')
                add_rule((('S_holdR', p), ('B', p, v, None, ('rest', bL, c), eL)),
                         (('B', p, v, ('rest', c), None, eL), ('S_backR', p, cc)), 'R3_step')
    for cc in (0, 1):
        add_rule((('S_backR', p, cc), ('R_swap', p)),
                 (('S_toL_R', p, cc), ('R', p)), 'R4_emit')

    # R_end:
    add_rule((('S_end_R', p), ('R', p)),
             (('S_end_done', p), ('R_check_end', p)), 'R5_end')
    tau_right = 'R' if p == 'E' else 'L'
    for w_edge in (('WL_rest', tau_right), ('WM_init', tau_right), ('WM_act', tau_right)):
        add_rule((('R_check_end', p), w_edge),
                 (('R_end', p), w_edge), 'R6_endWall')

    # Right shuttles fly ONLY across ALREADY-CHECKED B cells (rm != None, eR == None)!
    for v in (0, 1):
        for rm in RM_VALS:
            if rm is None:
                continue  # NEVER fly across unchecked B!
            for eL in EL_VALS:
                b = ('B', p, v, rm, None, eL)
                for bL in (0, 1):
                    for c in (0, 1):
                        add_rule((('S_toR_R', p, bL, c), b), (b, ('S_toR_R', p, bL, c)), 'SR_flyR')
                for cc in (0, 1):
                    add_rule((b, ('S_toL_R', p, cc)), (('S_toL_R', p, cc), b), 'SR_flyL')
                add_rule((('S_end_R', p), b), (b, ('S_end_R', p)), 'SR_flyEnd')

# --- D. Commutation Rules ---
for p_sym in PASS:
    for t in L_TOKENS + R_TOKENS:
        add_rule((t, p_sym), (p_sym, t), 'comm_TP')

for p in ('E', 'O'):
    r_p = [t for t in R_TOKENS if t[1] == p]
    l_p = [t for t in L_TOKENS if t[1] == p]
    for rt in r_p:
        for lt in l_p:
            add_rule((rt, lt), (lt, rt), 'comm_RL')

# Sanity check overlaps!
lhs_seen, rhs_seen, overlap_errors = {}, {}, []
for lhs, rhs, name in RULES:
    if lhs == rhs:
        overlap_errors.append(f"Self-loop {name}: {lhs}")
    if lhs in lhs_seen:
        overlap_errors.append(f"Dup LHS {lhs}: {lhs_seen[lhs]} vs {name}")
    lhs_seen[lhs] = name
    if rhs in rhs_seen:
        overlap_errors.append(f"Dup RHS {rhs}: {rhs_seen[rhs]} vs {name}")
    rhs_seen[rhs] = name
both = set(lhs_seen.keys()) & set(rhs_seen.keys())
print(f"FINAL Alphabet={len(ALPHABET)}, Rules={len(RULES)}, overlap errors={len(overlap_errors)}, LHS∩RHS={len(both)}")
for e in overlap_errors[:10]: print("  ERR:", e)

# ============================================================
# 3. Allowed Bigram Predicate
# ============================================================
def tok_par(s):
    if is_bit(s) or is_L_tok(s) or is_R_tok(s):
        return s[1]
    return None

def allowed(a, b):
    ka, kb = kind(a), kind(b)

    # 1. Wall-internal rigid bonds
    if ka == 'WL_rest':
        return kb in ('WS_rest', 'WS_wake') and b[1] == a[1]
    if kb in ('WS_rest', 'WS_wake'):
        return ka == 'WL_rest' and a[1] == b[1]
    if ka == 'WS_rest':
        return kb in ('WM_rest', 'WM_wake1') and b[1] == a[1]
    if kb in ('WM_rest', 'WM_wake1'):
        return ka == 'WS_rest' and a[1] == b[1]
    if ka == 'WM_rest':
        return kb == 'WR_rest' and b[1] == a[1]
    if kb == 'WR_rest':
        return ka == 'WM_rest' and a[1] == b[1]
    if ka == 'WS_wake':
        tau = a[1]
        pL = left_par(tau)
        if kb == 'WM_init' and b[1] == tau: return True
        if is_pass(b): return True
        # R_tok from previous wall (same parity pL), EXCEPT R_ask/R_ask_first, can sit between WS_wake and WM_init!
        if is_R_tok(b) and tok_par(b) == pL:
            return kb not in ('R_ask', 'R_ask_first')
        return False

    # 2. Wall right edge: WR_rest, WM_wake1, WM_init, WM_act
    if ka in ('WR_rest', 'WM_wake1', 'WM_init', 'WM_act'):
        tau = a[1]
        pR = right_par(tau)
        if is_wall(b): return False
        if is_pass(b): return True
        if tok_par(b) != pR: return False
        if is_bit(b):
            rm, eR = b[3], b[4]
            if ka in ('WR_rest', 'WM_wake1', 'WM_init'):
                # Before WM_act, NO checked B (rm != None) or echoing B (eR != None) can sit right of wall!
                if ka == 'WM_wake1': return False  # WM_wake1 MUST have R_init right of it (up to P/L_tok)!
                return rm is None and eR is None
            # ka == 'WM_act': right of WM_act, if a B sits immediately right of WM_act (i.e. R has moved past it),
            # its rm MUST be ('first', c) (and eR == None)!
            return (rm is not None and rm[0] == 'first') and (eR is None)
        if is_L_tok(b):
            # From NEXT wall on the right!
            # L_ask(1) and L_ask_init(1) FORBIDDEN (overflow!); L_ask_init(0) FORBIDDEN at wall (enforces w_L >= 1)!
            if kb in ('L_ask',): return b[2] == 0
            if kb == 'L_ask_init': return False  # enforces w_L >= 1!
            return True
        if is_R_tok(b):
            if ka == 'WR_rest': return False
            if ka in ('WM_wake1', 'WM_init'):
                return kb == 'R_init'
            # ka == 'WM_act':
            return kb in ('S_toR_R_first', 'S_holdR_first', 'S_toR_R', 'S_toL_R', 'S_end_R', 'S_end_done')
        return False

    # 3. Wall left edge: WL_rest, WM_init, WM_act
    if kb in ('WL_rest', 'WM_init', 'WM_act'):
        tau = b[1]
        pL = left_par(tau)
        if is_wall(a): return False
        if is_pass(a): return True
        if tok_par(a) != pL: return False
        if is_bit(a):
            # Immediately left of wall: eL must be None!
            return a[5] is None
        if is_R_tok(a):
            # From PREVIOUS wall on the left! R_ask/R_ask_first FORBIDDEN before any wall (enforces w_R >= w_L)!
            return ka not in ('R_ask', 'R_ask_first')
        if is_L_tok(a):
            if kb == 'WL_rest': return False
            if kb == 'WM_init':
                return ka in ('S_init', 'S_holdL_init', 'S_toR_L_first')
            # kb == 'WM_act':
            return ka in ('S_toL', 'S_toR_L', 'S_holdL', 'S_end_L')
        return False

    # 4. Non-wall pairs
    if is_pass(a) or is_pass(b):
        return True

    if tok_par(a) != tok_par(b):
        return False

    if (is_R_tok(a) and is_L_tok(b)) or (is_L_tok(a) and is_R_tok(b)):
        return True

    if is_bit(a) and is_bit(b):
        # a's eL must be None, b's eR must be None
        if a[5] is not None or b[4] is not None:
            return False
        # rm monotonicity: checked (rm != None) can NEVER sit to the right of unchecked (rm == None),
        # and ('first', c) can NEVER follow another checked B!
        rma, rmb = a[3], b[3]
        if rma is None and rmb is not None:
            return False
        if rma is not None and rmb is not None and rmb[0] == 'first':
            return False
        # Can checked B be directly followed by unchecked B? NO! R (or R_swap/R_ask/R_check_end) MUST sit between them!
        if rma is not None and rmb is None:
            return False
        return True

    if is_L_tok(a) and is_L_tok(b):
        if ka == 'L_init' and kb == 'S_init': return True
        if ka == 'L_ask_init' and kb == 'S_holdL_init': return True
        if ka == 'L_swap_init' and kb == 'S_backL_init': return True
        if ka == 'L' and kb in ('S_toL', 'S_toR_L_first', 'S_toR_L'): return True
        if ka == 'L_ask' and kb == 'S_holdL': return True
        if ka == 'L_swap' and kb == 'S_backL': return True
        if ka == 'L_end_go' and kb == 'S_holdL': return True
        if ka == 'L_end' and kb == 'S_end_L': return True
        return False

    if is_R_tok(a) and is_R_tok(b):
        if ka == 'S_toR_R_first' and kb == 'R_init': return True
        if ka == 'S_holdR_first' and kb == 'R_ask_first': return True
        if ka in ('S_toR_R', 'S_toL_R', 'S_end_R') and kb == 'R': return True
        if ka == 'S_holdR' and kb == 'R_ask': return True
        if ka == 'S_backR' and kb == 'R_swap': return True
        if ka == 'S_end_done' and kb in ('R_check_end', 'R_end'): return True
        return False

    if is_bit(a) and is_L_tok(b):
        eL = a[5]
        if eL is not None:
            return kb in ('S_holdL_init', 'S_holdL')
        return kb in ('L_init', 'L', 'L_swap_init', 'L_swap', 'L_ask_init', 'L_ask', 'S_toL', 'S_toR_L_first', 'S_toR_L', 'S_end_L')

    if is_L_tok(a) and is_bit(b):
        eL = b[5]
        if eL is not None:
            return ka in ('L_swap_init', 'L_swap')
        return ka in ('L', 'S_holdL', 'S_backL_init', 'S_backL', 'S_toL', 'S_toR_L_first', 'S_toR_L', 'L_end', 'S_end_L')

    if is_R_tok(a) and is_bit(b):
        rm, eR = b[3], b[4]
        if eR is not None:
            if eR[0] == 'first': return ka == 'S_holdR_first'
            return ka == 'S_holdR'
        if rm is not None:
            # Right shuttle flying right/left across checked B:
            # Note: S_toR_R_first / S_holdR_first / R_init NEVER sit left of a checked B!
            return ka in ('S_toR_R', 'S_toL_R', 'S_end_R')
        # rm is None, eR is None (unchecked B to the right of R_tok!):
        if ka in ('R_ask_first', 'R_ask'):
            _, _, bL, c = a
            return b[2] == (bL ^ c)
        # R_check_end and R_end FORBIDDEN before unchecked B (enforces w_R <= w_L)!
        return ka in ('R_init', 'R', 'R_swap')

    if is_bit(a) and is_R_tok(b):
        rm, eR = a[3], a[4]
        if eR is not None:
            return kb == 'R_swap'
        if rm is not None:
            # Checked B to the left of R_tok:
            return kb in ('S_backR', 'S_toR_R', 'S_toL_R', 'S_end_R', 'S_holdR', 'S_end_done', 'R', 'R_check_end', 'R_end')
        # Unchecked B to the left of R_tok: IMPOSSIBLE! (All B left of R are checked!)
        return False

    return False

rule_bad = []
for lhs, rhs, name in RULES:
    if not allowed(lhs[0], lhs[1]): rule_bad.append((name, 'LHS', lhs))
    if not allowed(rhs[0], rhs[1]): rule_bad.append((name, 'RHS', rhs))
print(f"Rules with forbidden LHS/RHS: {len(rule_bad)}")
for rb in rule_bad[:10]: print("  BAD RULE:", rb)

FWD = defaultdict(list)
for lhs, rhs, name in RULES:
    FWD[lhs].append((rhs, name))
    FWD[rhs].append((lhs, name + '_inv'))

def is_word_allowed(w):
    return all(allowed(w[i], w[i+1]) for i in range(len(w) - 1))

def bfs_component(start, max_states=30000):
    if not is_word_allowed(start):
        return False, 0, ('START_FORBIDDEN',)
    seen = {start}
    q = deque([start])
    L = len(start)
    while q:
        cur = q.popleft()
        for i in range(L - 1):
            pair = (cur[i], cur[i+1])
            for nxt_pair, rname in FWD.get(pair, ()):
                nxt = cur[:i] + nxt_pair + cur[i+2:]
                if i > 0 and not allowed(nxt[i-1], nxt[i]):
                    return False, len(seen), ('DEAD_LEFT', rname, i, nxt[i-1], nxt[i])
                if i + 2 < L and not allowed(nxt[i+1], nxt[i+2]):
                    return False, len(seen), ('DEAD_RIGHT', rname, i+1, nxt[i+1], nxt[i+2])
                if nxt not in seen:
                    seen.add(nxt)
                    if len(seen) >= max_states:
                        return None, len(seen), 'LIMIT'
                    q.append(nxt)
    return True, len(seen), None

def make_wall(tau):
    return (('WL_rest', tau), ('WS_rest', tau), ('WM_rest', tau), ('WR_rest', tau))

def make_seg(par, bits, pass_positions=()):
    res = []
    for idx, u in enumerate(bits):
        if idx in pass_positions:
            res.append(('P',))
        res.append(('B', par, u, None, None, None))
    if len(bits) in pass_positions:
        res.append(('P',))
    return tuple(res)

def make_counter_chain(w, n_segs=None, add_pass=False):
    max_segs = 2 * (1 << w) - 1
    if n_segs is None:
        n_segs = max_segs
    chain = ()
    for s_idx in range(n_segs):
        val = (s_idx + 1) // 2
        bits_msb = [(val >> (w - 1 - j)) & 1 for j in range(w)]
        par = 'E' if s_idx % 2 == 0 else 'O'
        bits = bits_msb if s_idx % 2 == 0 else list(reversed(bits_msb))
        pp = (1,) if (add_pass and s_idx % 2 == 0) else ()
        chain += make_seg(par, bits, pp)
        if s_idx + 1 < n_segs:
            chain += make_wall('R' if s_idx % 2 == 0 else 'L')
    return chain

print("\n=== TEST 1: VALID COUNTER CHAINS (MUST ALL BE ALIVE = True!) ===")
for w, seg_list in [(1, [2, 3]), (2, [2, 3]), (3, [2])]:
    for add_p in (False, True):
        for n_segs in seg_list:
            ch = make_counter_chain(w, n_segs=n_segs, add_pass=add_p)
            t0 = time.time()
            alive, cnt, wit = bfs_component(ch, max_states=30000)
            dt = time.time() - t0
            print(f"  w={w}, n_segs={n_segs}, pass={str(add_p):5s}, L={len(ch):2d}: alive={str(alive):5s}, orbit={cnt:6d}, dt={dt:.2f}s"
                  + (f", wit={wit}" if wit else ""))

print("\n=== TEST 2: ADVERSARIAL INVALID CHAINS (MUST ALL DIE = False!) ===")
adv_cases = [
    ("Bad increment 0->0 (w=1)", make_seg('E', [0]) + make_wall('R') + make_seg('O', [0])),
    ("Bad increment 00->10 (w=2)", make_seg('E', [0,0]) + make_wall('R') + make_seg('O', [0,1])),
    ("Bad copy at #_L 01!=10 (w=2)", make_seg('O', [1,0]) + make_wall('L') + make_seg('E', [1,0])),
    ("Interior overflow #_L 1 #_R 0 #_L (w=1)",
        make_wall('L') + make_seg('E', [1]) + make_wall('R') + make_seg('O', [0]) + make_wall('L')),
    ("Interior overflow #_L 11 #_R 00 #_L (w=2)",
        make_wall('L') + make_seg('E', [1,1]) + make_wall('R') + make_seg('O', [0,0]) + make_wall('L')),
    ("Unequal width wL=1, wR=2 (interior)",
        make_wall('L') + make_seg('E', [0]) + make_wall('R') + make_seg('O', [1,0]) + make_wall('L')),
    ("Unequal width wL=2, wR=1 (interior)",
        make_wall('L') + make_seg('E', [0,0]) + make_wall('R') + make_seg('O', [1]) + make_wall('L')),
    ("Same wall #_R ... #_R",
        make_wall('R') + make_seg('O', [0]) + make_wall('R')),
    ("Unbalanced active wall dL=1, dR=0",
        (('L', 'E'), ('B', 'E', 0, None, None, None), ('S_toL', 'E', 1), ('WM_act', 'R'), ('R_init', 'O'), ('B', 'O', 1, None, None, None))),
    ("Unbalanced active wall dL=0, dR=1",
        (('B', 'E', 0, None, None, None), ('L_init', 'E'), ('S_init', 'E', 1), ('WM_act', 'R'), ('B', 'O', 1, ('first', 1), None, None), ('R', 'O'))),
    ("Rogue double L tokens separated by P",
        (('L', 'E'), ('P',), ('L', 'E'))),
    ("Valid w=2 with P + bad increment",
        make_seg('E', [0,0], (1,)) + make_wall('R') + make_seg('O', [0,0], (1,))),
    ("Valid w=1 with P + interior overflow",
        make_wall('L') + make_seg('E', [1], (0,1)) + make_wall('R') + make_seg('O', [0], (0,1)) + make_wall('L')),
    ("Empty segment #_L P #_R (w=0 with P!)",
        make_wall('L') + (('P',),) + make_wall('R')),
]
for label, ch in adv_cases:
    alive, cnt, wit = bfs_component(ch, max_states=30000)
    print(f"  [{label:42s}] L={len(ch):2d}: alive={str(alive):5s}, visited={cnt:5d}, reason={wit[:4] if isinstance(wit, tuple) else wit}")
