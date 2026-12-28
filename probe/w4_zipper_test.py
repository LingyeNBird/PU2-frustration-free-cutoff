"""
Wave 4 Probe: Exhaustive verification of the constant-size 2-local
wall-mask-preserving 1D Zipper Hamiltonian H_zip for non-elementary
tetration tower(Omega(log d)) in 1D quantum open chains.

Runs on Colab VM b025d1.
"""
from collections import deque, defaultdict
import time

# ============================================================
# 1. Alphabet Definition: Wall (20 states) + Ctrl (148 states)
# ============================================================
# Wall types: 'R' (increment: carry_0 = 1, left='E', right='O')
#             'L' (equality:  carry_0 = 0, left='O', right='E')
# Parities:   'E' (between #_L and #_R; c0Par('E') = 1)
#             'O' (between #_R and #_L; c0Par('O') = 0)

def left_par(tau):
    return 'E' if tau == 'R' else 'O'

def right_par(tau):
    return 'O' if tau == 'R' else 'E'

def c0_par(p):
    return 1 if p == 'E' else 0

def c0_wall(tau):
    return 1 if tau == 'R' else 0

WALLS = []
for tau in ('R', 'L'):
    WALLS.append(('W_rest', tau))
    WALLS.append(('W_gt', tau))
    for bL in (0, 1):
        for c in (0, 1):
            WALLS.append(('W_toR', tau, bL, c))
    WALLS.append(('W_lt', tau))
    for c in (0, 1):
        WALLS.append(('W_toL', tau, c))
    WALLS.append(('W_end', tau))

CTRLS = []
for p in ('E', 'O'):
    for u in (0, 1):
        CTRLS.append(('U', p, u))
    for f in (0, 1):
        for u in (0, 1):
            CTRLS.append(('KL_lt', p, f, u))
            CTRLS.append(('KL_gt', p, f, u))
            for c in (0, 1):
                CTRLS.append(('HL_toL', p, f, u, c))
            for bL in (0, 1):
                for c in (0, 1):
                    CTRLS.append(('HL_toR', p, f, u, bL, c))
            CTRLS.append(('HL_end', p, f, u))
    for v in (0, 1):
        for cin in (0, 1):
            CTRLS.append(('KR_lt', p, v, cin))
            CTRLS.append(('KR_gt', p, v, cin))
            for bL in (0, 1):
                for c in (0, 1):
                    CTRLS.append(('HR_toR', p, v, cin, bL, c))
            for cc in (0, 1):
                CTRLS.append(('HR_toL', p, v, cin, cc))
            CTRLS.append(('HR_end', p, v, cin))

ALPHABET = WALLS + CTRLS
IDX = {s: i for i, s in enumerate(ALPHABET)}
print(f"Alphabet size: {len(WALLS)} walls + {len(CTRLS)} ctrls = {len(ALPHABET)} total")

def is_wall(s):
    return s[0].startswith('W_')

def wall_tau(s):
    return s[1]

def ctrl_par(s):
    return s[1]

# Helper classifiers for allowed bigrams
def is_KL(s):
    return s[0] in ('KL_lt', 'KL_gt', 'HL_toL', 'HL_toR', 'HL_end')

def is_KR(s):
    return s[0] in ('KR_lt', 'KR_gt', 'HR_toR', 'HR_toL', 'HR_end')

def is_L_left_edge_ok(s):
    """Can s be the leftmost cell of an active wall's left checked zone?"""
    k = s[0]
    if k == 'KL_lt':
        return True
    if k == 'HL_toL':
        return True
    if k == 'HL_toR':
        _, p, f, u, bL, c = s
        if bL != u:
            return False
        if f == 1 and c != c0_par(p):
            return False
        return True
    return False  # KL_gt and HL_end CANNOT be preceded by U / KR!

def is_R_right_edge_ok(s):
    """Can s be the rightmost cell of an active wall's right checked zone?"""
    k = s[0]
    if k == 'KR_gt':
        return True
    if k == 'HR_toR':
        return True
    if k == 'HR_toL':
        _, p, v, cin, cc = s
        expected = (1 - v) & cin
        return cc == expected
    return False  # KR_lt and HR_end CANNOT be followed by U / KL!

# ============================================================
# 2. Allowed Bigram Predicate zip_allowed(a, b)
# ============================================================
def zip_allowed(a, b):
    wa, wb = is_wall(a), is_wall(b)
    # No adjacent walls!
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
            # Left of resting wall: U, KR_gt, HR_toL (valid edge), HR_end!
            # NOTE: HR_toR is FORBIDDEN before ANY wall (enforces w_R >= w_L)!
            if ka == 'U':
                return True
            if ka == 'KR_gt':
                return True
            if ka == 'HR_toL':
                return is_R_right_edge_ok(a)
            if ka == 'HR_end':
                return True
            return False
        elif kb == 'W_gt':
            # Left of W_gt must be first=1 cell with '>' or 'H' (KL_gt, HL_toL, HL_toR, HL_end)
            if ka in ('KL_gt', 'HL_toL', 'HL_toR', 'HL_end') and a[2] == 1:
                return True
            return False
        elif kb in ('W_toR', 'W_lt', 'W_toL', 'W_end'):
            # Left of wall when head is on wall or right of wall: MUST be KL_lt(first=1)
            if ka == 'KL_lt' and a[2] == 1:
                return True
            return False
        return False

    # Case 2: (Wall, Body)
    if wa and (not wb):
        tau = wall_tau(a)
        p = ctrl_par(b)
        if p != right_par(tau):
            return False
        ka, kb = a[0], b[0]
        if ka in ('W_rest', 'W_gt', 'W_toR'):
            # Wall has b=0 (or W_toR about to check first U or paused next to KL/HL)
            if ka == 'W_toR':
                _, _, bL, c = a
                if kb == 'U':
                    _, _, v = b
                    return v == (bL ^ c)  # check first bit!
                if kb == 'KR_gt':
                    return True  # existing KR_gt (for R_W_enterR_old)!
                # Politely paused next to next wall's left checked zone:
                if kb == 'KL_lt':
                    return True
                if kb == 'HL_toL':
                    _, _, _, _, cc = b
                    return cc == 0  # OVERFLOW FORBIDDEN when hitting left wall!
                if kb == 'HL_toR':
                    return is_L_left_edge_ok(b)
                if kb == 'HL_end':
                    return True
                return False
            else:
                # W_rest or W_gt: right side has b=0, EXCEPT wait:
                # CAN W_gt have KR_gt on its right?!
                # YES!! During a real zipper, when the head is on the left side, W is W_gt and right side is KR_gt!
                if kb == 'KR_gt':
                    return (ka == 'W_gt')  # W_rest CANNOT have KR_gt on its right!
                if kb == 'U':
                    return True
                if kb == 'KL_lt':
                    return True
                if kb == 'HL_toL':
                    _, _, _, _, cc = b
                    return cc == 0  # OVERFLOW FORBIDDEN when hitting left wall!
                if kb == 'HL_toR':
                    return is_L_left_edge_ok(b)
                if kb == 'HL_end':
                    return True
                return False
        elif ka == 'W_lt':
            # Head is on the right side of wall -> right neighbor MUST be KR_lt or HR_*
            if kb in ('KR_lt', 'HR_toR', 'HR_toL', 'HR_end'):
                return True
            return False
        elif ka in ('W_toL', 'W_end'):
            # Head is on wall moving toL or end -> right neighbor MUST be KR_gt!
            if kb == 'KR_gt':
                return True
            return False
        return False

    # Case 3: (Body, Body)
    if ctrl_par(a) != ctrl_par(b):
        return False
    ka, kb = a[0], b[0]

    # Left side has first=1 -> CANNOT be followed by any Body cell!
    if is_KL(a) and a[2] == 1:
        return False

    # Subcase 3a: U followed by Body
    if ka == 'U':
        if kb == 'U':
            return True
        if is_KL(b):
            return is_L_left_edge_ok(b)
        return False  # U cannot be followed by KR!

    # Subcase 3b: KR followed by Body
    if is_KR(a):
        if kb == 'U':
            if ka == 'HR_toR':
                _, _, _, _, bL, c = a
                _, _, v = b
                return v == (bL ^ c)  # bit check!
            return is_R_right_edge_ok(a)
        if is_KL(b):
            # Two zippers meeting! Left must be valid right edge of KR, right must be valid left edge of KL!
            return is_R_right_edge_ok(a) and is_L_left_edge_ok(b)
        if is_KR(b):
            # Inside same KR zone! Enforce < H > orientation!
            if ka == 'KR_lt':
                return kb in ('KR_lt', 'HR_toR', 'HR_toL', 'HR_end')
            if ka in ('HR_toR', 'HR_toL', 'HR_end'):
                return kb == 'KR_gt'
            if ka == 'KR_gt':
                return kb == 'KR_gt'
            return False
        return False

    # Subcase 3c: KL (with first=0) followed by Body
    if is_KL(a):
        if is_KL(b):
            # Inside same KL zone! Enforce < H > orientation!
            if ka == 'KL_lt':
                return kb in ('KL_lt', 'HL_toL', 'HL_toR', 'HL_end')
            if ka in ('HL_toL', 'HL_toR', 'HL_end'):
                return kb == 'KL_gt'
            if ka == 'KL_gt':
                return kb == 'KL_gt'
            return False
        return False  # KL cannot be followed by U or KR!

    return False

# ============================================================
# 3. Reversible 2-Local Rewrite Rules (Forward pairs (a,b) -> (c,d))
# ============================================================
RULES = []  # list of ((a, b), (c, d), name)

for tau in ('R', 'L'):
    pL = left_par(tau)
    pR = right_par(tau)
    c0 = c0_wall(tau)

    # 1. R_wake
    for u in (0, 1):
        RULES.append((
            (('U', pL, u), ('W_rest', tau)),
            (('HL_toR', pL, 1, u, u, c0), ('W_gt', tau)),
            'R_wake'
        ))

    # 3. R_L_enterW
    for u in (0, 1):
        for bL in (0, 1):
            for c in (0, 1):
                RULES.append((
                    (('HL_toR', pL, 1, u, bL, c), ('W_gt', tau)),
                    (('KL_lt', pL, 1, u), ('W_toR', tau, bL, c)),
                    'R_L_enterW'
                ))

    # 4. R_W_enterR_new
    for bL in (0, 1):
        for c in (0, 1):
            v = bL ^ c
            cc = bL & c
            RULES.append((
                (('W_toR', tau, bL, c), ('U', pR, v)),
                (('W_lt', tau), ('HR_toL', pR, v, c, cc)),
                'R_W_enterR_new'
            ))

    # 5. R_W_enterR_old
    for bL in (0, 1):
        for c in (0, 1):
            for v in (0, 1):
                for cin in (0, 1):
                    RULES.append((
                        (('W_toR', tau, bL, c), ('KR_gt', pR, v, cin)),
                        (('W_lt', tau), ('HR_toR', pR, v, cin, bL, c)),
                        'R_W_enterR_old'
                    ))

    # 9. R_R_enterW
    for v in (0, 1):
        for cin in (0, 1):
            for cc in (0, 1):
                RULES.append((
                    (('W_lt', tau), ('HR_toL', pR, v, cin, cc)),
                    (('W_toL', tau, cc), ('KR_gt', pR, v, cin)),
                    'R_R_enterW'
                ))

    # 10. R_W_enterL
    for u in (0, 1):
        for cc in (0, 1):
            RULES.append((
                (('KL_lt', pL, 1, u), ('W_toL', tau, cc)),
                (('HL_toL', pL, 1, u, cc), ('W_gt', tau)),
                'R_W_enterL'
            ))

    # 13. R_end_start (for all W_any: W_rest, W_gt, W_toR)
    w_anys = [('W_rest', tau), ('W_gt', tau)] + [('W_toR', tau, bL, c) for bL in (0, 1) for c in (0, 1)]
    for wany in w_anys:
        for f in (0, 1):
            for u in (0, 1):
                RULES.append((
                    (wany, ('HL_toL', pR, f, u, 0)),
                    (wany, ('HL_end', pR, f, u)),
                    'R_end_start'
                ))

    # 14b. R_end_enterW
    for u in (0, 1):
        RULES.append((
            (('HL_end', pL, 1, u), ('W_gt', tau)),
            (('KL_lt', pL, 1, u), ('W_end', tau)),
            'R_end_enterW'
        ))

    # 14c. R_end_exitW
    for v in (0, 1):
        for cin in (0, 1):
            RULES.append((
                (('W_end', tau), ('KR_gt', pR, v, cin)),
                (('W_lt', tau), ('HR_end', pR, v, cin)),
                'R_end_exitW'
            ))

for p in ('E', 'O'):
    # 2. R_L_stepR
    for f in (0, 1):
        for u in (0, 1):
            for u2 in (0, 1):
                for bL in (0, 1):
                    for c in (0, 1):
                        RULES.append((
                            (('HL_toR', p, 0, u, bL, c), ('KL_gt', p, f, u2)),
                            (('KL_lt', p, 0, u), ('HL_toR', p, f, u2, bL, c)),
                            'R_L_stepR'
                        ))

    # 6. R_R_stepR
    for v in (0, 1):
        for cin in (0, 1):
            for v2 in (0, 1):
                for cin2 in (0, 1):
                    for bL in (0, 1):
                        for c in (0, 1):
                            RULES.append((
                                (('HR_toR', p, v, cin, bL, c), ('KR_gt', p, v2, cin2)),
                                (('KR_lt', p, v, cin), ('HR_toR', p, v2, cin2, bL, c)),
                                'R_R_stepR'
                            ))

    # 7. R_R_bounce
    for v in (0, 1):
        for cin in (0, 1):
            for bL in (0, 1):
                for c in (0, 1):
                    v2 = bL ^ c
                    cc = bL & c
                    RULES.append((
                        (('HR_toR', p, v, cin, bL, c), ('U', p, v2)),
                        (('KR_lt', p, v, cin), ('HR_toL', p, v2, c, cc)),
                        'R_R_bounce'
                    ))

    # 8. R_R_stepL
    for v in (0, 1):
        for cin in (0, 1):
            for v2 in (0, 1):
                for cin2 in (0, 1):
                    for cc in (0, 1):
                        RULES.append((
                            (('KR_lt', p, v, cin), ('HR_toL', p, v2, cin2, cc)),
                            (('HR_toL', p, v, cin, cc), ('KR_gt', p, v2, cin2)),
                            'R_R_stepL'
                        ))

    # 11. R_L_stepL
    for f in (0, 1):
        for u in (0, 1):
            for u2 in (0, 1):
                for cc in (0, 1):
                    RULES.append((
                        (('KL_lt', p, 0, u), ('HL_toL', p, f, u2, cc)),
                        (('HL_toL', p, 0, u, cc), ('KL_gt', p, f, u2)),
                        'R_L_stepL'
                    ))

    # 12. R_L_bounce
    for f in (0, 1):
        for u in (0, 1):
            for u2 in (0, 1):
                for cc in (0, 1):
                    RULES.append((
                        (('U', p, u), ('HL_toL', p, f, u2, cc)),
                        (('HL_toR', p, 0, u, u, cc), ('KL_gt', p, f, u2)),
                        'R_L_bounce'
                    ))

    # 14a. R_end_stepL
    for f in (0, 1):
        for u in (0, 1):
            for u2 in (0, 1):
                RULES.append((
                    (('HL_end', p, 0, u), ('KL_gt', p, f, u2)),
                    (('KL_lt', p, 0, u), ('HL_end', p, f, u2)),
                    'R_end_stepL'
                ))

    # 14d. R_end_stepR
    for v in (0, 1):
        for cin in (0, 1):
            for v2 in (0, 1):
                for cin2 in (0, 1):
                    RULES.append((
                        (('HR_end', p, v, cin), ('KR_gt', p, v2, cin2)),
                        (('KR_lt', p, v, cin), ('HR_end', p, v2, cin2)),
                        'R_end_stepR'
                    ))

print(f"Total rewrite rules: {len(RULES)}")

# ============================================================
# TEST 1: Sanity check on rules (bijectivity, allowed, wall-mask)
# ============================================================
fwd_map = defaultdict(list)
bwd_map = defaultdict(list)
rule_errors = 0
for lhs, rhs, name in RULES:
    a, b = lhs
    c, d = rhs
    if is_wall(a) != is_wall(c) or is_wall(b) != is_wall(d):
        print(f"ERROR wall-mask mismatch in {name}: {lhs} -> {rhs}")
        rule_errors += 1
    if not zip_allowed(a, b):
        print(f"ERROR LHS not allowed in {name}: {lhs}")
        rule_errors += 1
    if not zip_allowed(c, d):
        print(f"ERROR RHS not allowed in {name}: {rhs}")
        rule_errors += 1
    fwd_map[lhs].append((rhs, name))
    bwd_map[rhs].append((lhs, name))

# Check overlaps between lhs and rhs sets!
for k, v in fwd_map.items():
    if len(v) > 1:
        print(f"WARNING non-unique FWD for {k}: {v}")
        rule_errors += 1
for k, v in bwd_map.items():
    if len(v) > 1:
        print(f"WARNING non-unique BWD for {k}: {v}")
        rule_errors += 1
overlap = set(fwd_map.keys()) & set(bwd_map.keys())
if overlap:
    print(f"WARNING LHS/RHS overlap ({len(overlap)}): {list(overlap)[:5]}")

print(f"TEST 1 DONE: rule_errors={rule_errors}, overlap={len(overlap)}")

# Build adjacency map for undirected rewrites (on pairs of indices)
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

def check_orbit(w0, max_nodes=200000):
    """BFS from w0 under REWRITE; returns (ok, size, bad_witness)."""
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

# ============================================================
# TEST 2: Build valid counter words and check full orbit!
# ============================================================
def make_counter_word(w, start_val=0, num_vals=None, start_even=True):
    """Build C_start #_R rev(C_{start+1}) #_L C_{start+1} #_R ..."""
    if num_vals is None:
        num_vals = (1 << w) - start_val
    seq = []
    for k in range(num_vals):
        val = start_val + k
        # MSB..LSB bits for even segment ('E')
        bits_e = [(val >> (w - 1 - j)) & 1 for j in range(w)]
        # LSB..MSB bits for odd segment ('O')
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

print("\n--- TEST 2: Valid Counter Orbits ---", flush=True)
# Test w=1, w=2, w=3 valid counters (FULL counter up to 2^w values!)
for w, nvals in [(1, 2), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 8)]:
    w0 = make_counter_word(w, 0, nvals)
    t0 = time.time()
    ok, sz, info = check_orbit(w0, max_nodes=40000)
    dt = time.time() - t0
    print(f"  w={w}, nvals={nvals}, len={len(w0)}: ok={ok}, orbit_size={sz}, info={info}, t={dt:.2f}s", flush=True)

# ============================================================
# TEST 3: Exact Ground-Space Dimension on Fixed Masks (with open & closed boundary checks!)
# ============================================================
def count_allowed_mask(mask, pin_ends=False):
    L = len(mask)
    def ok_pos(pos, idx):
        s = ALPHABET[idx]
        if is_wall(s) != mask[pos]:
            return False
        if pin_ends and (pos == 0 or pos == L - 1) and mask[pos]:
            return s[0] == 'W_rest'
        return True
    dp = [1 if ok_pos(0, i) else 0 for i in range(len(ALPHABET))]
    for pos in range(1, L):
        ndp = [0] * len(ALPHABET)
        for u, cnt in enumerate(dp):
            if cnt:
                for v in ADJ_OUT[u]:
                    if ok_pos(pos, v):
                        ndp[v] += cnt
        dp = ndp
    return sum(dp)

def exact_mask_gs_dim(mask, verbose=False, max_words=150000, pin_ends=False):
    """
    If pin_ends=True, restrict boundary walls (pos 0 and L-1 if walls) to W_rest
    so we inspect PURE INTERIOR behavior without boundary half-zippers;
    if pin_ends=False, FULL OPEN-BOUNDARY test (all states allowed at pos 0 and L-1)!
    """
    n_est = count_allowed_mask(mask, pin_ends=pin_ends)
    if n_est > max_words:
        return n_est, -1
    L = len(mask)
    def ok_pos(pos, idx):
        s = ALPHABET[idx]
        if is_wall(s) != mask[pos]:
            return False
        if pin_ends and (pos == 0 or pos == L - 1) and mask[pos]:
            return s[0] == 'W_rest'
        return True
    allowed_words = []
    cur = [0] * L
    def dfs(pos):
        if pos == L:
            allowed_words.append(tuple(cur))
            return
        if pos == 0:
            for x in range(len(ALPHABET)):
                if ok_pos(0, x):
                    cur[0] = x
                    dfs(1)
        else:
            prev = cur[pos - 1]
            for x in ADJ_OUT[prev]:
                if ok_pos(pos, x):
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
    if verbose and surviving:
        for idx, comp in enumerate(surviving[:8]):
            rep = min(comp, key=lambda w: sum(1 for x in w if ALPHABET[x][0] not in ('U', 'W_rest')))
            print(f"    surv[{idx}] (sz={len(comp)}): {[ALPHABET[x] for x in rep]}", flush=True)
    return len(allowed_words), len(surviving)

print("\n--- TEST 3: Exact Pinned-End Interior Verification (NO boundary half-zippers) ---", flush=True)
# With pinned W_rest at both ends, EVERY wall in the interior is genuinely interior!
# For w=1: max counter sequence is:
#   #_R O(0) #_L E(0) #_R O(1) #_L E(1) #_R  -> 4 segments (O0, E0, O1, E1)? Wait:
#   Wait: at #_L: O(0) = E(0); at #_R: E(0) + 1 = O(1); at #_L: O(1) = E(1);
#   next #_R would need E(1) + 1 = 2 OVERFLOW!
#   So max pinned-end sequence for w=1 has 4 segments (#.#.#.#.#, len 9) -> gs > 0,
#   and 5 segments (#.#.#.#.#.#, len 11) -> gs MUST BE 0!!
pinned_tests = [
    ("#.#.#", 3),          # 2 segs len 1: (0 #_R 1), (0 #_L 0), (1 #_L 1) -> gs=3!
    ("#.#.#.#", 2),        # 3 segs len 1: (0 #_R 1 #_L 1), (0 #_L 0 #_R 1) -> gs=2!
    ("#.#.#.#.#", 1),      # 4 segs len 1: (0 #_L 0 #_R 1 #_L 1) -> gs=1!
    ("#.#.#.#.#.#", 0),    # 5 segs len 1: OVERFLOW -> MUST BE 0!
    ("#.#..#", 0),         # unequal (1, 2) -> MUST BE 0!
    ("#..#.#", 0),         # unequal (2, 1) -> MUST BE 0!
    ("#..#..#", 7),        # 2 segs len 2: 3 pairs at #_R (0->1,1->2,2->3) + 4 pairs at #_L -> gs=7!
    ("#.#...#", 0),        # unequal (1, 3) -> MUST BE 0!
    ("#...#.#", 0),        # unequal (3, 1) -> MUST BE 0!
    ("#..#...#", 0),       # unequal (2, 3) -> MUST BE 0!
    ("#...#..#", 0),       # unequal (3, 2) -> MUST BE 0!
]
for ms, expected in pinned_tests:
    m = tuple(c == '#' for c in ms)
    t0 = time.time()
    n_est = count_allowed_mask(m, pin_ends=True)
    n_all, gs = exact_mask_gs_dim(m, verbose=(gs_verb := True), max_words=150000, pin_ends=True)
    status = "PASS" if gs == expected else ("SKIP" if gs == -1 else f"FAIL (expected {expected})")
    print(f"  pinned '{ms}': est={n_est}, gs={gs} [{status}], t={time.time()-t0:.2f}s", flush=True)

print("\n--- TEST 4: FULL OPEN-BOUNDARY Exhaustive Check (w_max = 1, ALL masks!) ---", flush=True)
# Note: in full open-boundary, left boundary can absorb 1 extra partial segment + 1 wall,
# and right boundary can absorb 1 extra wall + 1 partial segment!
# So for w_max=1, max FF open length should be: . # . # . # . # . # . (or similar)!
# Wait: check exact open-boundary gs for masks up to L=11 where est <= 150000!
open_tests = [
    "#.#.#.#.#.#",    # 5 segs of len 1, open ends!
    ".#.#.#.#.#.#.",  # 5 interior segs + 2 partial segs!
    "#.#.#.#.#.#.#",  # 6 segs of len 1 -> MUST BE 0 even with open ends!
    "#.#.#.#.#.#.#.#",# 7 segs of len 1 -> MUST BE 0 even with open ends!
    "#.#.#..#.#",     # flanking segments around unequal (1, 2) -> MUST BE 0!
    "#.#..#.#.#",     # flanking segments around unequal (2, 1) -> MUST BE 0!
]
for ms in open_tests:
    m = tuple(c == '#' for c in ms)
    t0 = time.time()
    n_est = count_allowed_mask(m, pin_ends=False)
    n_all, gs = exact_mask_gs_dim(m, verbose=True, max_words=150000, pin_ends=False)
    print(f"  OPEN '{ms}': est={n_est}, gs={gs}, t={time.time()-t0:.2f}s", flush=True)
