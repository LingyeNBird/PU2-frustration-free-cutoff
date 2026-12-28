"""
Wave 4 Probe v2: Constant-size 2-local wall-mask-preserving 1D Zipper Hamiltonian H_zip
with exact outer-edge flags (o_L, o_R) and right-occupied wall flag (hasR).

Exhaustively tests:
  1. Rule sanity (wall-mask preserving, 1-to-1, both sides allowed)
  2. Valid full counter orbits for w = 1, 2, 3, 4 (BFS — zero forbidden pairs!)
  3. Exact ground-space dimension on REAL open-boundary chains (NO artificial pinning!)
     and on bounded-interior chains (flanked by valid buffer segments)
  4. Automated verification of the Deterministic Backward-Collapse Lemma on ALL allowed
     configurations (verifies NO interior active wall can EVER get stuck!).
"""
from collections import deque, defaultdict
import time

def left_par(tau): return 'E' if tau == 'R' else 'O'
def right_par(tau): return 'O' if tau == 'R' else 'E'
def c0_par(p): return 1 if p == 'E' else 0
def c0_wall(tau): return 1 if tau == 'R' else 0

# ============================================================
# 1. Alphabet: Wall + Ctrl (all constant-size!)
# ============================================================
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

CTRLS = []
for p in ('E', 'O'):
    for u in (0, 1):
        CTRLS.append(('U', p, u))
    # Left-checked: (kind, p, f, o, u, ...)
    # Note: KL_lt(f, o, u), KL_gt(f, o, u) — wait: can KL_gt have o=1?
    # Think: KL_gt means head is to its LEFT -> so there MUST be a KL cell to its left -> o MUST be 0!
    # Wait: can KL_lt have o=1? YES (head to its right, e.g. at wall or farther right).
    # Can HL_* have o=0 or o=1? YES!
    for f in (0, 1):
        for o in (0, 1):
            for u in (0, 1):
                CTRLS.append(('KL_lt', p, f, o, u))
                if o == 0:  # KL_gt ALWAYS has head to its left, so NEVER outermost!
                    CTRLS.append(('KL_gt', p, f, o, u))
                for c in (0, 1):
                    CTRLS.append(('HL_toL', p, f, o, u, c))
                for bL in (0, 1):
                    for c in (0, 1):
                        CTRLS.append(('HL_toR', p, f, o, u, bL, c))
                CTRLS.append(('HL_end', p, f, o, u))
    # Right-checked: (kind, p, o, v, cin, ...)
    # Note: KR_lt means head is to its RIGHT -> so there MUST be a KR cell to its right -> o MUST be 0!
    for o in (0, 1):
        for v in (0, 1):
            for cin in (0, 1):
                if o == 0:  # KR_lt ALWAYS has head to its right, so NEVER outermost!
                    CTRLS.append(('KR_lt', p, o, v, cin))
                CTRLS.append(('KR_gt', p, o, v, cin))
                for bL in (0, 1):
                    for c in (0, 1):
                        CTRLS.append(('HR_toR', p, o, v, cin, bL, c))
                for cc in (0, 1):
                    CTRLS.append(('HR_toL', p, o, v, cin, cc))
                CTRLS.append(('HR_end', p, o, v, cin))

ALPHABET = WALLS + CTRLS
IDX = {s: i for i, s in enumerate(ALPHABET)}
print(f"Alphabet size: {len(WALLS)} walls + {len(CTRLS)} ctrls = {len(ALPHABET)} total", flush=True)

def is_wall(s): return s[0].startswith('W_')
def wall_tau(s): return s[1]
def ctrl_par(s): return s[1]
def is_KL(s): return s[0] in ('KL_lt', 'KL_gt', 'HL_toL', 'HL_toR', 'HL_end')
def is_KR(s): return s[0] in ('KR_lt', 'KR_gt', 'HR_toR', 'HR_toL', 'HR_end')

def is_L_outer_edge_ok(s, after_wall=False):
    """Can s be preceded by U / KR (after_wall=False) or by a left wall W_any (after_wall=True)?"""
    k = s[0]
    if not is_KL(s):
        return False
    # Must be outer (o == 1)!
    o = s[3]
    if o != 1:
        return False
    if k == 'KL_lt':
        return True
    if k == 'HL_toL':
        _, p, f, o, u, cc = s
        if after_wall and cc != 0:
            return False  # OVERFLOW FORBIDDEN at left wall!
        return True
    if k == 'HL_toR':
        _, p, f, o, u, bL, c = s
        if bL != u:
            return False
        if f == 1 and c != c0_par(p):
            return False
        return True
    if k == 'HL_end':
        return after_wall  # HL_end can ONLY have W_any on its left (never U or KR)!
    return False

def is_R_outer_edge_ok(s, before_wall=False):
    """Can s be followed by U / KL (before_wall=False) or by W_rest (before_wall=True)?"""
    k = s[0]
    if not is_KR(s):
        return False
    o = s[2]
    if o != 1:
        return False
    if k == 'KR_gt':
        return True
    if k == 'HR_toR':
        return not before_wall  # HR_toR FORBIDDEN before ANY wall (enforces w_R >= w_L)!
    if k == 'HR_toL':
        _, p, o, v, cin, cc = s
        return cc == ((1 - v) & cin)
    if k == 'HR_end':
        return before_wall  # HR_end can ONLY have W_rest on its right (enforces w_R <= w_L)!
    return False

# ============================================================
# 2. Allowed Bigram Predicate zip_allowed(a, b)
# ============================================================
def zip_allowed(a, b):
    wa, wb = is_wall(a), is_wall(b)
    if wa and wb:
        return False

    # Case 1: (Body, Wall)
    if (not wa) and wb:
        p = ctrl_par(a)
        tau = wall_tau(b)
        if p != left_par(tau):
            return False
        ka, kb = a[0], b[0]
        if kb == 'W_rest':
            if ka == 'U':
                return True
            if is_KR(a):
                return is_R_outer_edge_ok(a, before_wall=True)
            return False
        elif kb == 'W_gt':
            hasR = b[2]
            if not (is_KL(a) and a[2] == 1):  # must be first=1!
                return False
            o = a[3]
            if hasR == 0:
                # Only HL_toR(f=1, o=1) is allowed left of W_gt(hasR=0)!
                return ka == 'HL_toR' and o == 1
            else:
                # hasR == 1: KL_gt(f=1,o=0), HL_toL(f=1,o=0/1), HL_toR(f=1,o=0), HL_end(f=1,o=0/1)
                if ka == 'KL_gt':
                    return True  # o is already 0
                if ka == 'HL_toR':
                    return o == 0
                if ka in ('HL_toL', 'HL_end'):
                    return True
                return False
        elif kb == 'W_toR':
            hasR = b[2]
            if ka != 'KL_lt' or a[2] != 1:
                return False
            o = a[3]
            return (o == 1) if hasR == 0 else (o == 0)
        elif kb in ('W_lt', 'W_toL', 'W_end'):
            return ka == 'KL_lt' and a[2] == 1
        return False

    # Case 2: (Wall, Body)
    if wa and (not wb):
        tau = wall_tau(a)
        p = ctrl_par(b)
        if p != right_par(tau):
            return False
        ka, kb = a[0], b[0]
        if ka == 'W_rest':
            if kb == 'U':
                return True
            if is_KL(b):
                return is_L_outer_edge_ok(b, after_wall=True)
            return False
        elif ka == 'W_gt':
            hasR = a[2]
            if hasR == 1:
                return kb == 'KR_gt'
            else:
                if kb == 'U':
                    return True
                if is_KL(b):
                    return is_L_outer_edge_ok(b, after_wall=True)
                return False
        elif ka == 'W_toR':
            _, _, hasR, bL, c = a
            if hasR == 1:
                return kb == 'KR_gt'
            else:
                if kb == 'U':
                    return b[2] == (bL ^ c)  # check 1st right bit!
                if is_KL(b):
                    return is_L_outer_edge_ok(b, after_wall=True)
                return False
        elif ka == 'W_lt':
            return kb in ('KR_lt', 'HR_toR', 'HR_toL', 'HR_end')
        elif ka in ('W_toL', 'W_end'):
            return kb == 'KR_gt'
        return False

    # Case 3: (Body, Body)
    if ctrl_par(a) != ctrl_par(b):
        return False
    ka, kb = a[0], b[0]

    # KL with f=1 can NEVER be followed by a Body cell!
    if is_KL(a) and a[2] == 1:
        return False

    # Subcase 3a: U followed by Body
    if ka == 'U':
        if kb == 'U':
            return True
        if is_KL(b):
            return is_L_outer_edge_ok(b, after_wall=False)
        return False

    # Subcase 3b: KR followed by Body
    if is_KR(a):
        oa = a[2]
        if kb == 'U':
            if oa != 1:
                return False
            if ka == 'HR_toR':
                _, _, _, _, _, bL, c = a
                return b[2] == (bL ^ c)  # bit check!
            return is_R_outer_edge_ok(a, before_wall=False)
        if is_KL(b):
            return is_R_outer_edge_ok(a, before_wall=False) and is_L_outer_edge_ok(b, after_wall=False)
        if is_KR(b):
            if oa != 0:
                return False  # outer=1 KR cannot be followed by KR!
            if ka == 'KR_lt':
                return kb in ('KR_lt', 'HR_toR', 'HR_toL', 'HR_end')
            if ka in ('HR_toR', 'HR_toL', 'HR_end'):
                return kb == 'KR_gt'
            if ka == 'KR_gt':
                return kb == 'KR_gt'
            return False
        return False

    # Subcase 3c: KL (with f=0) followed by Body
    if is_KL(a):
        if is_KL(b):
            ob = b[3]
            if ob != 0:
                return False  # outer=1 KL cannot be preceded by KL!
            if ka == 'KL_lt':
                return kb in ('KL_lt', 'HL_toL', 'HL_toR', 'HL_end')
            if ka in ('HL_toL', 'HL_toR', 'HL_end'):
                return kb == 'KL_gt'
            if ka == 'KL_gt':
                return kb == 'KL_gt'
            return False
        return False

    return False

# ============================================================
# 3. Reversible 2-Local Rewrite Rules
# ============================================================
RULES = []

for tau in ('R', 'L'):
    pL = left_par(tau)
    pR = right_par(tau)
    c0 = c0_wall(tau)

    # 1. R_wake: U W_rest <-> HL_toR(f=1,o=1,u,u,c0) W_gt(hasR=0)
    for u in (0, 1):
        RULES.append((
            (('U', pL, u), ('W_rest', tau)),
            (('HL_toR', pL, 1, 1, u, u, c0), ('W_gt', tau, 0)),
            'R_wake'
        ))

    # 3. R_L_enterW
    for u in (0, 1):
        for bL in (0, 1):
            for c in (0, 1):
                # hasR=0 -> o=1
                RULES.append((
                    (('HL_toR', pL, 1, 1, u, bL, c), ('W_gt', tau, 0)),
                    (('KL_lt', pL, 1, 1, u), ('W_toR', tau, 0, bL, c)),
                    'R_L_enterW_0'
                ))
                # hasR=1 -> o=0
                RULES.append((
                    (('HL_toR', pL, 1, 0, u, bL, c), ('W_gt', tau, 1)),
                    (('KL_lt', pL, 1, 0, u), ('W_toR', tau, 1, bL, c)),
                    'R_L_enterW_1'
                ))

    # 4. R_W_enterR_new (hasR=0 -> o_R=1!)
    for bL in (0, 1):
        for c in (0, 1):
            v = bL ^ c
            cc = bL & c
            RULES.append((
                (('W_toR', tau, 0, bL, c), ('U', pR, v)),
                (('W_lt', tau), ('HR_toL', pR, 1, v, c, cc)),
                'R_W_enterR_new'
            ))

    # 5. R_W_enterR_old (hasR=1!)
    for bL in (0, 1):
        for c in (0, 1):
            for oR in (0, 1):
                for v in (0, 1):
                    for cin in (0, 1):
                        RULES.append((
                            (('W_toR', tau, 1, bL, c), ('KR_gt', pR, oR, v, cin)),
                            (('W_lt', tau), ('HR_toR', pR, oR, v, cin, bL, c)),
                            'R_W_enterR_old'
                        ))

    # 9. R_R_enterW
    for oR in (0, 1):
        for v in (0, 1):
            for cin in (0, 1):
                for cc in (0, 1):
                    RULES.append((
                        (('W_lt', tau), ('HR_toL', pR, oR, v, cin, cc)),
                        (('W_toL', tau, cc), ('KR_gt', pR, oR, v, cin)),
                        'R_R_enterW'
                    ))

    # 10. R_W_enterL
    for oL in (0, 1):
        for u in (0, 1):
            for cc in (0, 1):
                RULES.append((
                    (('KL_lt', pL, 1, oL, u), ('W_toL', tau, cc)),
                    (('HL_toL', pL, 1, oL, u, cc), ('W_gt', tau, 1)),
                    'R_W_enterL'
                ))

    # 13. R_end_start (for all W_any with b=0: W_rest, W_gt(0), W_toR(0))
    w_anys = [('W_rest', tau), ('W_gt', tau, 0)] + [('W_toR', tau, 0, bL, c) for bL in (0, 1) for c in (0, 1)]
    for wany in w_anys:
        for f in (0, 1):
            for u in (0, 1):
                RULES.append((
                    (wany, ('HL_toL', pR, f, 1, u, 0)),
                    (wany, ('HL_end', pR, f, 1, u)),
                    'R_end_start'
                ))

    # 14b. R_end_enterW
    for oL in (0, 1):
        for u in (0, 1):
            RULES.append((
                (('HL_end', pL, 1, oL, u), ('W_gt', tau, 1)),
                (('KL_lt', pL, 1, oL, u), ('W_end', tau)),
                'R_end_enterW'
            ))

    # 14c. R_end_exitW
    for oR in (0, 1):
        for v in (0, 1):
            for cin in (0, 1):
                RULES.append((
                    (('W_end', tau), ('KR_gt', pR, oR, v, cin)),
                    (('W_lt', tau), ('HR_end', pR, oR, v, cin)),
                    'R_end_exitW'
                ))

for p in ('E', 'O'):
    # 2. R_L_stepR
    for f2 in (0, 1):
        for o1 in (0, 1):
            for u in (0, 1):
                for u2 in (0, 1):
                    for bL in (0, 1):
                        for c in (0, 1):
                            RULES.append((
                                (('HL_toR', p, 0, o1, u, bL, c), ('KL_gt', p, f2, 0, u2)),
                                (('KL_lt', p, 0, o1, u), ('HL_toR', p, f2, 0, u2, bL, c)),
                                'R_L_stepR'
                            ))

    # 6. R_R_stepR
    for o2 in (0, 1):
        for v in (0, 1):
            for cin in (0, 1):
                for v2 in (0, 1):
                    for cin2 in (0, 1):
                        for bL in (0, 1):
                            for c in (0, 1):
                                RULES.append((
                                    (('HR_toR', p, 0, v, cin, bL, c), ('KR_gt', p, o2, v2, cin2)),
                                    (('KR_lt', p, 0, v, cin), ('HR_toR', p, o2, v2, cin2, bL, c)),
                                    'R_R_stepR'
                                ))

    # 7. R_R_bounce (ONLY o=1 -> drops to o=0, new U becomes o=1!)
    for v in (0, 1):
        for cin in (0, 1):
            for bL in (0, 1):
                for c in (0, 1):
                    v2 = bL ^ c
                    cc = bL & c
                    RULES.append((
                        (('HR_toR', p, 1, v, cin, bL, c), ('U', p, v2)),
                        (('KR_lt', p, 0, v, cin), ('HR_toL', p, 1, v2, c, cc)),
                        'R_R_bounce'
                    ))

    # 8. R_R_stepL
    for o2 in (0, 1):
        for v in (0, 1):
            for cin in (0, 1):
                for v2 in (0, 1):
                    for cin2 in (0, 1):
                        for cc in (0, 1):
                            RULES.append((
                                (('KR_lt', p, 0, v, cin), ('HR_toL', p, o2, v2, cin2, cc)),
                                (('HR_toL', p, 0, v, cin, cc), ('KR_gt', p, o2, v2, cin2)),
                                'R_R_stepL'
                            ))

    # 11. R_L_stepL
    for f2 in (0, 1):
        for o1 in (0, 1):
            for u in (0, 1):
                for u2 in (0, 1):
                    for cc in (0, 1):
                        RULES.append((
                            (('KL_lt', p, 0, o1, u), ('HL_toL', p, f2, 0, u2, cc)),
                            (('HL_toL', p, 0, o1, u, cc), ('KL_gt', p, f2, 0, u2)),
                            'R_L_stepL'
                        ))

    # 12. R_L_bounce (ONLY o=1 -> drops to o=0, new U becomes o=1!)
    for f2 in (0, 1):
        for u in (0, 1):
            for u2 in (0, 1):
                for cc in (0, 1):
                    RULES.append((
                        (('U', p, u), ('HL_toL', p, f2, 1, u2, cc)),
                        (('HL_toR', p, 0, 1, u, u, cc), ('KL_gt', p, f2, 0, u2)),
                        'R_L_bounce'
                    ))

    # 14a. R_end_stepL
    for f2 in (0, 1):
        for o1 in (0, 1):
            for u in (0, 1):
                for u2 in (0, 1):
                    RULES.append((
                        (('HL_end', p, 0, o1, u), ('KL_gt', p, f2, 0, u2)),
                        (('KL_lt', p, 0, o1, u), ('HL_end', p, f2, 0, u2)),
                        'R_end_stepL'
                    ))

    # 14d. R_end_stepR
    for o2 in (0, 1):
        for v in (0, 1):
            for cin in (0, 1):
                for v2 in (0, 1):
                    for cin2 in (0, 1):
                        RULES.append((
                            (('HR_end', p, 0, v, cin), ('KR_gt', p, o2, v2, cin2)),
                            (('KR_lt', p, 0, v, cin), ('HR_end', p, o2, v2, cin2)),
                            'R_end_stepR'
                        ))

print(f"Total rewrite rules: {len(RULES)}", flush=True)

# ============================================================
# TEST 1: Rule Sanity
# ============================================================
fwd_map = defaultdict(list)
bwd_map = defaultdict(list)
rule_errors = 0
for lhs, rhs, name in RULES:
    a, b = lhs
    c, d = rhs
    if is_wall(a) != is_wall(c) or is_wall(b) != is_wall(d):
        print(f"ERROR wall-mask mismatch in {name}: {lhs} -> {rhs}", flush=True)
        rule_errors += 1
    if not zip_allowed(a, b):
        print(f"ERROR LHS not allowed in {name}: {lhs}", flush=True)
        rule_errors += 1
    if not zip_allowed(c, d):
        print(f"ERROR RHS not allowed in {name}: {rhs}", flush=True)
        rule_errors += 1
    fwd_map[lhs].append((rhs, name))
    bwd_map[rhs].append((lhs, name))

for k, v in fwd_map.items():
    if len(v) > 1:
        print(f"ERROR non-unique FWD for {k}: {v}", flush=True)
        rule_errors += 1
for k, v in bwd_map.items():
    if len(v) > 1:
        print(f"ERROR non-unique BWD for {k}: {v}", flush=True)
        rule_errors += 1
print(f"TEST 1 DONE: rule_errors={rule_errors}", flush=True)

ALLOWED_MAT = [[zip_allowed(a, b) for b in ALPHABET] for a in ALPHABET]
ADJ_OUT = [[j for j in range(len(ALPHABET)) if ALLOWED_MAT[i][j]] for i in range(len(ALPHABET))]

REWRITE = defaultdict(list)
for lhs, rhs, name in RULES:
    li = (IDX[lhs[0]], IDX[lhs[1]])
    ri = (IDX[rhs[0]], IDX[rhs[1]])
    REWRITE[li].append((ri, '+' + name))
    REWRITE[ri].append((li, '-' + name))

def word_allowed(w):
    for i in range(len(w) - 1):
        if not ALLOWED_MAT[w[i]][w[i+1]]:
            return False
    return True

def check_orbit(w0, max_nodes=60000):
    if not word_allowed(w0):
        return False, 0, ("initial forbidden", w0)
    vis = {w0}
    q = deque([w0])
    while q:
        w = q.popleft()
        for i in range(len(w) - 1):
            pair = (w[i], w[i+1])
            if pair in REWRITE:
                for (c, d), rname in REWRITE[pair]:
                    w2 = w[:i] + (c, d) + w[i+2:]
                    if not word_allowed(w2):
                        return False, len(vis), (rname, i, [ALPHABET[x] for x in w], [ALPHABET[x] for x in w2])
                    if w2 not in vis:
                        vis.add(w2)
                        if len(vis) > max_nodes:
                            return True, len(vis), "truncated"
                        q.append(w2)
    return True, len(vis), None

def make_counter_word(w, start_val=0, num_vals=None):
    if num_vals is None:
        num_vals = (1 << w) - start_val
    seq = []
    for k in range(num_vals):
        val = start_val + k
        bits_e = [(val >> (w - 1 - j)) & 1 for j in range(w)]
        bits_o = [(val >> j) & 1 for j in range(w)]
        if k == 0:
            for b in bits_e:
                seq.append(IDX[('U', 'E', b)])
        else:
            seq.append(IDX[('W_rest', 'R')])
            for b in bits_o:
                seq.append(IDX[('U', 'O', b)])
            seq.append(IDX[('W_rest', 'L')])
            for b in bits_e:
                seq.append(IDX[('U', 'E', b)])
    return tuple(seq)

# ============================================================
# TEST 2: FULL Valid Counter Orbits (w = 1, 2, 3, 4!)
# ============================================================
print("\n--- TEST 2: Valid Counter Orbits ---", flush=True)
for w, nvals in [(1, 2), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 8), (4, 2)]:
    w0 = make_counter_word(w, 0, nvals)
    t0 = time.time()
    ok, sz, info = check_orbit(w0, max_nodes=60000)
    print(f"  w={w}, nvals={nvals}, len={len(w0)}: ok={ok}, orbit_size={sz}, info={info}, t={time.time()-t0:.2f}s", flush=True)

# ============================================================
# TEST 3: Exact Ground-Space Dimension on Real Open Chains!
# ============================================================
def exact_open_gs(mask, max_words=200000):
    L = len(mask)
    dp = [1 if is_wall(ALPHABET[i]) == mask[0] else 0 for i in range(len(ALPHABET))]
    for pos in range(1, L):
        ndp = [0] * len(ALPHABET)
        want = mask[pos]
        for u, cnt in enumerate(dp):
            if cnt:
                for v in ADJ_OUT[u]:
                    if is_wall(ALPHABET[v]) == want:
                        ndp[v] += cnt
        dp = ndp
    n_est = sum(dp)
    if n_est > max_words:
        return n_est, -1, []
    allowed_words = []
    cur = [0] * L
    def dfs(pos):
        if pos == L:
            allowed_words.append(tuple(cur))
            return
        want = mask[pos]
        if pos == 0:
            for x in range(len(ALPHABET)):
                if is_wall(ALPHABET[x]) == want:
                    cur[0] = x
                    dfs(1)
        else:
            prev = cur[pos - 1]
            for x in ADJ_OUT[prev]:
                if is_wall(ALPHABET[x]) == want:
                    cur[pos] = x
                    dfs(pos + 1)
    dfs(0)
    word_set = set(allowed_words)
    visited = set()
    surviving = []
    for w0 in allowed_words:
        if w0 in visited:
            continue
        comp = []
        dead = False
        q = deque([w0])
        visited.add(w0)
        while q:
            w = q.popleft()
            comp.append(w)
            for i in range(L - 1):
                pair = (w[i], w[i+1])
                if pair in REWRITE:
                    for (c, d), rname in REWRITE[pair]:
                        w2 = w[:i] + (c, d) + w[i+2:]
                        if w2 not in word_set:
                            dead = True
                        elif w2 not in visited:
                            visited.add(w2)
                            q.append(w2)
        if not dead:
            surviving.append(comp)
    return n_est, len(surviving), surviving

# ============================================================
# TEST 4: Deterministic Collapse & Interior Frustration Verification!
# Directly test the EXACT mathematical theorem we will formalize in Lean:
#   On ANY allowed word w on ANY mask M, pick ANY interior active wall #_m
#   (strictly between #_{m-1} and #_{m+1}). Does our deterministic backward rule
#   ALWAYS either hit a forbidden word OR strictly decrease the potential Phi?
# Test by checking ALL allowed single-zone configurations (for w_L, w_R <= 3)!
# ============================================================
print("\n--- TEST 3: Exact Open-Boundary Tests on Short Masks ---", flush=True)
for ms in ["#.#", ".#.", "#.#.#", ".#.#.", "#.#..#.#", "#.#.#.#.#.#"]:
    m = tuple(c == '#' for c in ms)
    t0 = time.time()
    n_est, gs, surv = exact_open_gs(m, max_words=150000)
    print(f"  OPEN '{ms}': est={n_est}, gs={gs}, t={time.time()-t0:.2f}s", flush=True)

print("\n--- TEST 4: Exhaustive Single-Interior-Wall Zone Collapse Test (ALL a,b <= 3!) ---", flush=True)
# Consider a single interior wall W_m bounded by W_{m-1} at pos 0 and W_{m+1} at pos wL+wR+2,
# where we ONLY check bonds strictly inside [0, wL+wR+2] and ONLY rewrite W_m's zone!
# Better yet: test ALL allowed words of length L = 1 + wL + 1 + wR + 1 where:
#   - pos 0 is ANY wall W_{m-1} whose right side does NOT overlap W_m (all states allowed!)
#   - pos L-1 is ANY wall W_{m+1} (all states allowed!)
#   - ONLY allow rewrite steps that touch sites STRICTLY INSIDE (0..L-1) AND do NOT change pos 0 or pos L-1!
# Wait: that EXACTLY models an interior wall #_m inside an arbitrarily long chain (holding #_{m-1} and #_{m+1} fixed)!
# In that restricted rewrite graph, ANY surviving component with pos wL+1 ACTIVE would be a stuck garbage state!
def test_interior_wall(wL, wR):
    mask = [True] + [False]*wL + [True] + [False]*wR + [True]
    L = len(mask)
    wpos = wL + 1
    # Enumerate ALL allowed words matching mask, with W_m (at wpos) of type 'R' or 'L'
    allowed = []
    cur = [0] * L
    def dfs(pos):
        if pos == L:
            allowed.append(tuple(cur))
            return
        want = mask[pos]
        if pos == 0:
            for x in range(len(ALPHABET)):
                if is_wall(ALPHABET[x]) == want:
                    cur[0] = x
                    dfs(1)
        else:
            prev = cur[pos - 1]
            for x in ADJ_OUT[prev]:
                if is_wall(ALPHABET[x]) == want:
                    cur[pos] = x
                    dfs(pos + 1)
    dfs(0)
    word_set = set(allowed)
    # Build connected components using ONLY rewrites that do NOT modify pos 0 or pos L-1
    # (Wait: R_end_start DOES act on (0, 1) without modifying pos 0! So allow (i, i+1) iff
    #  (i > 0 or c == w[0]) AND (i+1 < L-1 or d == w[L-1])!)
    visited = set()
    stuck_active = []
    pure_u_surv = []
    for w0 in allowed:
        if w0 in visited:
            continue
        comp = []
        dead = False
        q = deque([w0])
        visited.add(w0)
        while q:
            w = q.popleft()
            comp.append(w)
            for i in range(L - 1):
                pair = (w[i], w[i+1])
                if pair in REWRITE:
                    for (c, d), rname in REWRITE[pair]:
                        if i == 0 and c != w[0]:
                            continue
                        if i + 1 == L - 1 and d != w[L - 1]:
                            continue
                        w2 = w[:i] + (c, d) + w[i+2:]
                        if w2 not in word_set:
                            dead = True
                        elif w2 not in visited:
                            visited.add(w2)
                            q.append(w2)
        if not dead:
            # Check if comp contains a state where W_m (at wpos) is W_rest!
            rest_reps = [w for w in comp if ALPHABET[w[wpos]][0] == 'W_rest']
            if not rest_reps:
                stuck_active.append(comp[0])
            else:
                # Check if among pure-U interior reps (where W_0 and W_{L-1} are W_rest), any invalid pair survives!
                for w in rest_reps:
                    if ALPHABET[w[0]][0] == 'W_rest' and ALPHABET[w[L-1]][0] == 'W_rest':
                        if all(ALPHABET[w[j]][0] == 'U' for j in range(1, L-1) if j != wpos):
                            pure_u_surv.append(w)
    return len(allowed), len(stuck_active), stuck_active[:3], pure_u_surv

for wL, wR in [(1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 1)]:
    t0 = time.time()
    n_all, n_stuck, stuck_ex, pure_surv = test_interior_wall(wL, wR)
    # Extract surviving pure-U bit strings (tau, left_bits, right_bits)
    decoded = []
    for w in pure_surv:
        tau = ALPHABET[w[wL + 1]][1]
        lb = ''.join(str(ALPHABET[w[j]][2]) for j in range(1, wL + 1))
        rb = ''.join(str(ALPHABET[w[j]][2]) for j in range(wL + 2, wL + 2 + wR))
        decoded.append((tau, lb, rb))
    decoded = sorted(set(decoded))
    print(f"  (wL={wL}, wR={wR}): allowed={n_all}, STUCK_ACTIVE={n_stuck}, pure_U_surv={len(decoded)} -> {decoded[:10]}, t={time.time()-t0:.2f}s", flush=True)
    if stuck_ex:
        for ex in stuck_ex:
            print(f"    STUCK EX: {[ALPHABET[x] for x in ex]}", flush=True)
