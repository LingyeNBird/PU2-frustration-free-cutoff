"""
Wave 5 Track A Probe 5: FULL 2-Level Mutual-Exclusion (Allow-Pause) Hierarchical Tower
+ Exhaustive Frozen-SCC & Deterministic Backward-Collapse Audit on VM A!

Architecture (scales to ANY height t in O(t^2) states -> tower(Omega(sqrt(d)))!):
  - Level 0 (base): 2-state strict ruler `a0 -> a1` (max run = 2), each carrying Level-1 (par1, u1).
  - Level 1: Arrowed Zipper (bits on Level-0 cells; NO pass cells needed at Level 1!).
             Each Level-1 wall W(1, tau) ALSO carries a permanent Level-2 (par2, u2) bit!
  - Level 2: Arrowed Pass-Through Zipper (bits on Level-1 walls W_rest(1); PASS on Level-0 cells!).
  - MUTUAL EXCLUSION (ALLOW-PAUSE):
    Every site has a permanent base identity AND at most ONE active owner in {None, 1, 2}:
      * Level-0 cell (idx in {0,1}, p1, u1):
          - owner=None: resting Level-0 cell
          - owner=1:    active Level-1 ZipCtrl (non-U_B state of Level 1)
          - owner=2:    active Level-2 ZipPass (non-U_P pass state of Level 2)
      * Level-1 wall cell (tau1, p2, u2):
          - owner=None: resting Level-1 wall W_rest(1, tau1)
          - owner=1:    active Level-1 wall (non-W_rest state of Level 1)
          - owner=2:    active Level-2 ZipCtrl_B (non-U_B bit state of Level 2)
      * Level-2 wall cell (tau2):
          - owner=None: resting Level-2 wall W_rest(2, tau2)
          - owner=2:    active Level-2 wall (non-W_rest state of Level 2)
    Notice:
      - ZERO simultaneous (owner=1 AND owner=2) states!
      - Total states for t levels: O(t^2) (quadratic, NOT 306^t!).
      - When an active Level-2 interval meets an active Level-1 interval at their outer edges (o=1),
        the boundary is ALLOWED (PAUSE — no rewrite rule applies!).
      - Every active interval at EVERY level has an unbroken `< / >` arrow tether pointing to its
        unique shuttle, so EVERY active interval collapses deterministically inward to owner=None!
"""
from collections import deque, defaultdict
import sys, time
sys.path.insert(0, '/tmp/tm-1d-architect')
import w5_tm_mutex_tower as mt

# Build Level-1 spec (no pass cells!) and Level-2 spec (with pass cells!)
W1, B1, P1, R1, e1, allow1 = mt.build_arrow_pass_zipper(has_pass=False)
W2, B2, P2, R2, e2, allow2 = mt.build_arrow_pass_zipper(has_pass=True)
assert len(e1) == 0 and len(e2) == 0, f"Overlaps: {len(e1)}, {len(e2)}"

# Helper: extract Level-1 / Level-2 projection of any 2-level site!
# Site tuple formats:
#   Level-0 base site: ('S0', idx0, p1, u1, owner, act_state)
#     - owner=0 (resting): act_state = None
#     - owner=1 (L1 active): act_state in B1 with act_state[0] != 'U_B' and act_state[1]==p1, act_state[4 if KL else 3]==u1
#     - owner=2 (L2 pass active): act_state in P2 with act_state[0] != 'U_P'
#   Level-1 wall site: ('S1', tau1, p2, u2, owner, act_state)
#     - owner=0 (resting): act_state = None
#     - owner=1 (L1 active wall): act_state in W1 with act_state[0] != 'W_rest' and act_state[1]==tau1
#     - owner=2 (L2 bit active): act_state in B2 with act_state[0] != 'U_B' and act_state[1]==p2, bit==u2
#   Level-2 wall site: ('S2', tau2, owner, act_state)
#     - owner=0 (resting): act_state = None
#     - owner=2 (L2 active wall): act_state in W2 with act_state[0] != 'W_rest' and act_state[1]==tau2

def bit_of_B(s):
    if s[0] == 'U_B': return s[2]
    if s[0].startswith('KL_') or s[0].startswith('HL_'): return s[4]
    return s[3]

def kind_of(x): return x[0]
def owner_of(x): return x[-2]
def act_of(x): return x[-1]

# Build compact Level-0 base with idx0 in (0,) or (0, 1) to keep SCC graph super fast!
# Using idx0 in (0, 1) with strict order 0 -> 1 gives REAL Level-0 width bound <= 2!
IDX0_VALS = (0, 1)

# Precompute active state subsets
B1_ACT = defaultdict(list)  # (p1, u1) -> list of active B1 states
for s in B1:
    if s[0] != 'U_B':
        B1_ACT[(s[1], bit_of_B(s))].append(s)

W1_ACT = defaultdict(list)  # tau1 -> list of active W1 states
for s in W1:
    if s[0] != 'W_rest':
        W1_ACT[s[1]].append(s)

P2_ACT = [s for s in P2 if s[0] != 'U_P']

B2_ACT = defaultdict(list)  # (p2, u2) -> list of active B2 states
for s in B2:
    if s[0] != 'U_B':
        B2_ACT[(s[1], bit_of_B(s))].append(s)

W2_ACT = defaultdict(list)
for s in W2:
    if s[0] != 'W_rest':
        W2_ACT[s[1]].append(s)

# Build FULL 2-level alphabet!
SITES = []
for idx0 in IDX0_VALS:
    for p1 in ('E', 'O'):
        for u1 in (0, 1):
            SITES.append(('S0', idx0, p1, u1, 0, None))
            for st1 in B1_ACT[(p1, u1)]:
                SITES.append(('S0', idx0, p1, u1, 1, st1))
            for st2 in P2_ACT:
                SITES.append(('S0', idx0, p1, u1, 2, st2))
for tau1 in ('R', 'L'):
    for p2 in ('E', 'O'):
        for u2 in (0, 1):
            SITES.append(('S1', tau1, p2, u2, 0, None))
            for st1 in W1_ACT[tau1]:
                SITES.append(('S1', tau1, p2, u2, 1, st1))
            for st2 in B2_ACT[(p2, u2)]:
                SITES.append(('S1', tau1, p2, u2, 2, st2))
for tau2 in ('R', 'L'):
    SITES.append(('S2', tau2, 0, None))
    for st2 in W2_ACT[tau2]:
        SITES.append(('S2', tau2, 2, st2))

print(f"Full 2-Level Mutual-Exclusion Alphabet size: {len(SITES)} states "
      f"(S0={sum(1 for x in SITES if x[0]=='S0')}, S1={sum(1 for x in SITES if x[0]=='S1')}, S2={sum(1 for x in SITES if x[0]=='S2')})")

# Projections to Level 1 and Level 2!
def proj_L1(x):
    """Map x (when owner in {0, 1} and kind in {'S0', 'S1'}) to its Level-1 zip symbol!"""
    k = x[0]
    if k == 'S0':
        _, idx0, p1, u1, ow, st = x
        if ow == 0: return ('U_B', p1, u1)
        if ow == 1: return st
        return None  # owner == 2 (paused!)
    if k == 'S1':
        _, tau1, p2, u2, ow, st = x
        if ow == 0: return ('W_rest', tau1)
        if ow == 1: return st
        return None  # owner == 2 (paused!)
    return None  # S2 is a Level-2 wall (segment boundary for Level 1!)

def proj_L2(x):
    """Map x (when owner in {0, 2}) to its Level-2 zip symbol!"""
    k = x[0]
    if k == 'S0':
        _, idx0, p1, u1, ow, st = x
        if ow == 0: return ('U_P',)
        if ow == 2: return st
        return None  # owner == 1 (paused!)
    if k == 'S1':
        _, tau1, p2, u2, ow, st = x
        if ow == 0: return ('U_B', p2, u2)
        if ow == 2: return st
        return None  # owner == 1 (paused!)
    if k == 'S2':
        _, tau2, ow, st = x
        if ow == 0: return ('W_rest', tau2)
        return st

# Helper: replace active state on a site preserving permanent base identity!
def with_L1(x, st1):
    if x[0] == 'S0':
        _, idx0, p1, u1, _, _ = x
        if st1[0] == 'U_B': return ('S0', idx0, p1, u1, 0, None)
        return ('S0', idx0, p1, u1, 1, st1)
    if x[0] == 'S1':
        _, tau1, p2, u2, _, _ = x
        if st1[0] == 'W_rest': return ('S1', tau1, p2, u2, 0, None)
        return ('S1', tau1, p2, u2, 1, st1)
    raise ValueError(x)

def with_L2(x, st2):
    if x[0] == 'S0':
        _, idx0, p1, u1, _, _ = x
        if st2[0] == 'U_P': return ('S0', idx0, p1, u1, 0, None)
        return ('S0', idx0, p1, u1, 2, st2)
    if x[0] == 'S1':
        _, tau1, p2, u2, _, _ = x
        if st2[0] == 'U_B': return ('S1', tau1, p2, u2, 0, None)
        return ('S1', tau1, p2, u2, 2, st2)
    if x[0] == 'S2':
        _, tau2, _, _ = x
        if st2[0] == 'W_rest': return ('S2', tau2, 0, None)
        return ('S2', tau2, 2, st2)
    raise ValueError(x)

# Build fast rule lookup on 2-level pairs!
# Rule fires at Level 1 iff BOTH sites have owner in {0, 1} and kind in {S0, S1} AND (proj_L1(a), proj_L1(b)) in R1!
# Rule fires at Level 2 iff BOTH sites have owner in {0, 2} AND (proj_L2(a), proj_L2(b)) in R2!
# Notice: Can a pair (a, b) fire BOTH a Level-1 rule AND a Level-2 rule?!
# CHECK!! When owner(a)=owner(b)=0 (both resting!):
#   - Level-1 wake rule ONLY fires on (S0, S1) = (U_B_1, W_rest_1)!
#   - Level-2 wake rule ONLY fires on (S0/S1, S2) = (U_P_2/U_B_2, W_rest_2)!
#   THEY ARE 100% PAIRWISE DISJOINT!!
#   ZERO OVERLAP BETWEEN LEVEL-1 RULES AND LEVEL-2 RULES ON ANY PAIR!!
R1_MAP = defaultdict(list)
for l, r, nm in R1:
    R1_MAP[l].append((r, 'L1_' + nm))
    R1_MAP[r].append((l, 'L1_' + nm + '_inv'))

R2_MAP = defaultdict(list)
for l, r, nm in R2:
    R2_MAP[l].append((r, 'L2_' + nm))
    R2_MAP[r].append((l, 'L2_' + nm + '_inv'))

def neighbors_2L(a, b):
    """Return all 2-local rewrite outcomes for pair (a, b)."""
    out = []
    oa, ob = owner_of(a), owner_of(b)
    ka, kb = a[0], b[0]
    # Level 1 rules:
    if oa in (0, 1) and ob in (0, 1) and ka in ('S0', 'S1') and kb in ('S0', 'S1'):
        pa, pb = proj_L1(a), proj_L1(b)
        for (na, nb), nm in R1_MAP.get((pa, pb), ()):
            out.append(((with_L1(a, na), with_L1(b, nb)), nm))
    # Level 2 rules:
    if oa in (0, 2) and ob in (0, 2):
        pa, pb = proj_L2(a), proj_L2(b)
        for (na, nb), nm in R2_MAP.get((pa, pb), ()):
            out.append(((with_L2(a, na), with_L2(b, nb)), nm))
    return out

# Check 1-to-1 / zero overlap between Level-1 and Level-2 rules on ALL pairs!
def is_L1_outer_L(st, after_wall=False):
    # Check if st is a valid left outer edge of Level 1
    return allow1(('W_rest', 'L') if st[1] == 'E' else ('W_rest', 'R'), st) if after_wall else allow1(('U_B', st[1], 0), st)

def is_L1_outer_R(st, before_wall=False):
    return allow1(st, ('W_rest', 'R') if st[1] == 'E' else ('W_rest', 'L')) if before_wall else allow1(st, ('U_B', st[1], 0))

# Exact 2-Level Allowed Bigram Predicate (Mutual-Exclusion Allow-Pause!)
def allowed_2L(a, b):
    ka, kb = a[0], b[0]
    oa, ob = owner_of(a), owner_of(b)

    # --- 1. Permanent Base-Layer (Level 0) constraints (ALWAYS hold regardless of owner!) ---
    if ka == 'S0' and kb == 'S0':
        # Strict Level-0 ruler: idx0 must strictly increase (0 -> 1 ONLY!) AND same Level-1 parity p1!
        if not (a[1] < b[1]): return False
        if a[2] != b[2]: return False
    if ka == 'S0' and kb == 'S1':
        # Level-1 parity match: p1(a) == left_par(tau1(b))
        if a[2] != mt.left_par(b[1]): return False
    if ka == 'S1' and kb == 'S0':
        # Level-1 parity match: right_par(tau1(a)) == p1(b)
        if mt.right_par(a[1]) != b[2]: return False
    if ka == 'S1' and kb == 'S1':
        return False  # Two Level-1 walls can never be adjacent!
    if ka == 'S2' and kb == 'S2':
        return False  # Two Level-2 walls can never be adjacent!
    if ka == 'S1' and kb == 'S2':
        if a[2] != mt.left_par(b[1]): return False
    if ka == 'S2' and kb == 'S1':
        if mt.right_par(a[1]) != b[2]: return False

    # --- 2. Level-1 Zipper Constraint ---
    # Applies directly whenever BOTH are in {S0, S1} and BOTH have owner in {0, 1}!
    if ka in ('S0', 'S1') and kb in ('S0', 'S1'):
        if oa in (0, 1) and ob in (0, 1):
            if not allow1(proj_L1(a), proj_L1(b)):
                return False
        elif oa == 1 and ob == 2:
            # Level-1 active interval ENDS at a (paused by Level-2 active b)!
            # a must be a valid Level-1 right outer edge (before a body cell if kb=='S0', before a wall if kb=='S1')!
            st1 = proj_L1(a)
            if ka == 'S0':
                # a is active Level-1 body cell (must be KR with o=1, or wait: can a be KL(f=1) before S1?!
                # YES!! If kb == 'S1' and b is owned by Level 2, then b is a RESTING Level-1 wall (for Level 1)!
                # So `allow1(st1, ('W_rest', b[1]))` checks EXACTLY whether a can sit left of W_rest(1)!
                # Wait: what if kb == 'S0' (b is a Level-0 cell owned by Level 2)? Then for Level 1, b is resting U_B(p1, u1)!
                # SO IN *BOTH* CASES, FOR LEVEL 1, ANY `owner==2` SITE ACTS EXACTLY LIKE ITS RESTING LEVEL-1 STATE (`owner=0`)!!
                #
                # OH!! MY!! GOD!! STOP AND CHECK THAT 1-LINE PRINCIPLE!!
                #   A site owned by Level 2 (`owner == 2`) has its Level-1 state = RESTING (`U_B` for S0, `W_rest` for S1)!
                #   A site owned by Level 1 (`owner == 1`) has its Level-2 state = RESTING (`U_P` for S0, `U_B` for S1)!
                #
                # CHECK IF THAT 1-LINE PROJECTION PRINCIPLE IS 100% EXACT!!
                #   - If a is HR_toR_1(o=1, bL, c) and b is S0(u1) owned by Level 2:
                #     Level-1 projection of b is U_B(p1, u1), so allow1 checks u1 == bL ^ c!
                #     AND when Level 2 retracts b to owner=0, u1 is UNCHANGED, so it stays 100% allowed!
                #   - If a is HL_end_1(o=1) and b is S0 owned by Level 2: allow1 forbids it!
                #   - If a is KL_lt_1(f=1) and b is S1 owned by Level 2: allow1(KL_lt_1(f=1), W_rest_1) is FALSE
                #     (because W_1 CANNOT be W_rest when KL_lt_1(f=1) is left of it!) -> AUTOMATICALLY FORBIDS
                #     Level 2 from overwriting an active Level-1 wall!
                #   - What about Level-1 active cell next to a Level-2 wall S2?
                #     At a Level-2 wall S2 (boundary of a Level-1 segment!), Level 1 sees open-boundary / wall boundary:
                #     specifically, for (S2, active_1): active_1 must be a valid open-left-boundary Level-1 state
                #     (i.e. allowed after U_B? Wait: in a Level-1 segment `[S2  seg1  S2]`, S2 acts as an OPEN BOUNDARY
                #     for Level 1 — no Level-1 wall at S2! Wait: or S2 acts like a Level-1 boundary!
                #     If S2 acts like an open boundary for Level 1, then `(S2, x)` allows `x` iff `x` is a valid Level-1
                #     left-edge (`U_B`, `W_rest`, or `KL` with `o=1` and `after_wall=False`, or `HL_toR(f=1,o=1)`?):
                #     Check: inside `[S2  U_B  W_rest(1)  U_B  S2]`, when `W_rest(1)` wakes up:
                #       `U_B W_rest(1)` -> `HL_toR(f=1, o=1) W_gt(0)` -> `KL_lt(f=1, o=1) W_toR(0)` -> `KL_lt(f=1, o=1) W_lt HR_toL(o=1)`
                #       -> `KL_lt(f=1, o=1) W_toL KR_gt(o=1)` -> `HL_toL(f=1, o=1, cc) W_gt(1) KR_gt(o=1)`!
                #     Notice at `S2  HL_toL(f=1, o=1, cc)`: S2 is NOT a Level-1 wall, so `R_end_start` does NOT fire at S2,
                #     AND `HL_toL(o=1, cc)` stops cleanly right next to S2 (just like an open boundary at site 0!!)!
                pass
    # Let's implement the EXACT 1-line Resting-Projection Principle for Level 1 AND Level 2!!
    #   L1_view(x): if owner(x)==1 -> active L1 state; if owner(x) in {0, 2} -> resting L1 state (for S0/S1)!
    #   L2_view(x): if owner(x)==2 -> active L2 state; if owner(x) in {0, 1} -> resting L2 state!
    # CHECK:
    #   1. If ka in {S0, S1} and kb in {S0, S1}:
    #      require allow1(L1_view(a), L1_view(b))!
    #   2. If ka == 'S2' and kb in {S0, S1}:
    #      (S2 is open-boundary for Level 1!): require L1_view(b) is valid at left open boundary of Level 1:
    #        - resting U_B or W_rest, OR
    #        - KL with o == 1 and valid `after_wall=False` (Wait: NOT HL_end_B!)!
    #   3. If ka in {S0, S1} and kb == 'S2':
    #      (S2 is open-boundary for Level 1!): require L1_view(a) is valid at right open boundary of Level 1:
    #        - resting U_B or W_rest, OR
    #        - KR with o == 1 and valid `before_wall=False` (Wait: NOT HR_end_B!)!
    #   4. ALWAYS require allow2(L2_view(a), L2_view(b))!

    def L1_view(x):
        if x[0] == 'S0':
            return x[5] if x[4] == 1 else ('U_B', x[2], x[3])
        if x[0] == 'S1':
            return x[5] if x[4] == 1 else ('W_rest', x[1])
        return None

    def L2_view(x):
        if x[0] == 'S0':
            return x[5] if x[4] == 2 else ('U_P',)
        if x[0] == 'S1':
            return x[5] if x[4] == 2 else ('U_B', x[2], x[3])
        return x[3] if x[2] == 2 else ('W_rest', x[1])

    # Check Level 2 view ALWAYS!
    if not allow2(L2_view(a), L2_view(b)):
        return False

    # Check Level 1 view!
    if ka in ('S0', 'S1') and kb in ('S0', 'S1'):
        if not allow1(L1_view(a), L1_view(b)):
            return False
    elif ka == 'S2' and kb in ('S0', 'S1'):
        vb = L1_view(b)
        if vb[0] not in ('U_B', 'W_rest'):
            # Must be valid left outer edge of L1 (after_wall=False, i.e. allowed right of U_B!)
            if not allow1(('U_B', vb[1], 0), vb):
                return False
    elif ka in ('S0', 'S1') and kb == 'S2':
        va = L1_view(a)
        if va[0] not in ('U_B', 'W_rest'):
            # Must be valid right outer edge of L1 (before_wall=False, i.e. allowed left of U_B!
            # Wait: HR_toR_B(o=1, bL, c) checks u == bL ^ c against U_B! At open boundary S2, ANY HR_toR_B(o=1) is valid!)
            if va[0] == 'HR_toR_B':
                if va[2] != 1: return False
            elif not allow1(va, ('U_B', va[1], 0)):
                return False

    return True

# 1. Verify ZERO overlap & ZERO forbidden LHS/RHS across ALL 2-level rules!
print("\n=== AUDIT 1: RULE SANITY ACROSS ALL 2-LEVEL INTERACTIONS ===")
# Sample-check rule sanity systematically by testing all rule templates
bad_2L = 0
tot_2L = 0
for a in SITES:
    for b in SITES:
        nxts = neighbors_2L(a, b)
        if not nxts: continue
        if len(nxts) > 1:
            # Check if a single pair has >1 outgoing rule (could only happen if L1 and L2 both fire, or within L1/L2)
            # Wait: within L1/L2, LHS∩RHS=0? No, a pair can have 1 fwd and 1 bwd rule!
            fwd_cnt = sum(1 for _, nm in nxts if not nm.endswith('_inv'))
            bwd_cnt = sum(1 for _, nm in nxts if nm.endswith('_inv'))
            if fwd_cnt > 1 or bwd_cnt > 1:
                bad_2L += 1
                if bad_2L <= 5:
                    print("  MULTI-BRANCH:", a, b, [nm for _, nm in nxts])
        if allowed_2L(a, b):
            for (na, nb), nm in nxts:
                tot_2L += 1
                if not allowed_2L(na, nb):
                    bad_2L += 1
                    if bad_2L <= 5:
                        print("  FORBIDDEN RHS:", nm, (a, b), "->", (na, nb))
print(f"Total allowed 2-level rule applications: {tot_2L}, errors (overlaps or forbidden RHS): {bad_2L}")

# 2. BFS Test on REAL 2-Level Counter Chains (BOTH Level-1 AND Level-2 active & colliding/pausing!)
def bfs_2L(start, max_states=60000):
    if not all(allowed_2L(start[i], start[i+1]) for i in range(len(start)-1)):
        for i in range(len(start)-1):
            if not allowed_2L(start[i], start[i+1]):
                return False, 0, ('START_BAD', i, start[i], start[i+1])
    seen = {start}
    q = deque([start])
    L = len(start)
    max_both_active = False
    while q:
        cur = q.popleft()
        has1 = any(owner_of(x) == 1 for x in cur)
        has2 = any(owner_of(x) == 2 for x in cur)
        if has1 and has2:
            max_both_active = True
        for i in range(L - 1):
            for (na, nb), nm in neighbors_2L(cur[i], cur[i+1]):
                nxt = cur[:i] + (na, nb) + cur[i+2:]
                if i > 0 and not allowed_2L(nxt[i-1], nxt[i]):
                    return False, len(seen), ('DEAD_L', nm, nxt[i-1], nxt[i])
                if i + 2 < L and not allowed_2L(nxt[i+1], nxt[i+2]):
                    return False, len(seen), ('DEAD_R', nm, nxt[i+1], nxt[i+2])
                if nxt not in seen:
                    seen.add(nxt)
                    if len(seen) >= max_states:
                        return None, len(seen), f'LIMIT(both_active={max_both_active})'
                    q.append(nxt)
    return True, len(seen), f'both_active={max_both_active}'

# Helper builders for 2-level resting chains:
def s0(idx0, p1, u1): return ('S0', idx0, p1, u1, 0, None)
def s1(tau1, p2, u2): return ('S1', tau1, p2, u2, 0, None)
def s2(tau2):         return ('S2', tau2, 0, None)

# Build a VALID Level-1 counter chain of width 1 (e.g. `0 #1_R 1` = 1 wall `#1_R`, carrying Level-2 bit `u2`!)
def L1_block_1wall(p2, u2):
    return (s0(0, 'E', 0), s1('R', p2, u2), s0(0, 'O', 1))

# Build a VALID Level-1 counter chain with 2 walls (`0 #1_R 1 #1_L 1`, carrying 2 Level-2 bits `(u2a, u2b)`!)
def L1_block_2walls(p2, u2a, u2b):
    return (s0(0, 'E', 0), s1('R', p2, u2a), s0(0, 'O', 1), s1('L', p2, u2b), s0(0, 'E', 1))

print("\n=== AUDIT 2: VALID 2-LEVEL CONCURRENT ACTIVE-ACTIVE (PAUSE-ON-COLLISION) ORBITS ===")
valid_2L_tests = [
    ("2L Valid: w2=1, 2 segs [0] #2_R [1]",
     L1_block_1wall('E', 0) + (s2('R'),) + L1_block_1wall('O', 1)),
    ("2L Valid: w2=1, 3 segs [0] #2_R [1] #2_L [1]",
     L1_block_1wall('E', 0) + (s2('R'),) + L1_block_1wall('O', 1) + (s2('L'),) + L1_block_1wall('E', 1)),
    ("2L Valid: w2=2 (L1 has 2 walls!), 2 segs [00] #2_R [10]",
     L1_block_2walls('E', 0, 0) + (s2('R'),) + L1_block_2walls('O', 1, 0)),
    ("2L Valid: w1=2 body (a0,a1) + w2=1, 2 segs",
     (s0(0,'E',0), s0(1,'E',0), s1('R','E',0), s0(0,'O',1), s0(1,'O',0), s2('R'),
      s0(0,'E',0), s0(1,'E',0), s1('R','O',1), s0(0,'O',1), s0(1,'O',0))),
]
for label, ch in valid_2L_tests:
    t0 = time.time()
    alive, cnt, info = bfs_2L(ch, max_states=60000)
    print(f"  [{label:54s}] L={len(ch):2d}: alive={str(alive):5s}, orbit={cnt:5d}, dt={time.time()-t0:.2f}s, {info}")

print("\n=== AUDIT 3: ADVERSARIAL INVALID 2-LEVEL CHAINS (MUST ALL DIE!) ===")
adv_2L_tests = [
    ("2L Bad L2 increment: [0] #2_R [0]",
     L1_block_1wall('E', 0) + (s2('R'),) + L1_block_1wall('O', 0)),
    ("2L Bad L1 increment inside valid L2!",
     (s0(0,'E',0), s1('R','E',0), s0(0,'O',0), s2('R'), s0(0,'E',0), s1('R','O',1), s0(0,'O',1))),
    ("2L Bad L0 run (a0, a0) inside valid L1 & L2!",
     (s0(0,'E',0), s0(0,'E',0), s1('R','E',0), s0(0,'O',1), s2('R'), s0(0,'E',0), s1('R','O',1), s0(0,'O',1))),
    ("2L Interior L2 overflow: #2_L [1] #2_R [0] #2_L",
     (s2('L'),) + L1_block_1wall('E', 1) + (s2('R'),) + L1_block_1wall('O', 0) + (s2('L'),)),
    ("2L Unequal L2 widths (w2L=1, w2R=2): #2_L [0] #2_R [10] #2_L",
     (s2('L'),) + L1_block_1wall('E', 0) + (s2('R'),) + L1_block_2walls('O', 1, 0) + (s2('L'),)),
    ("2L Unequal L2 widths (w2L=2, w2R=1): #2_L [00] #2_R [1] #2_L",
     (s2('L'),) + L1_block_2walls('E', 0, 0) + (s2('R'),) + L1_block_1wall('O', 1) + (s2('L'),)),
    ("2L Interior L1 overflow inside valid L2!",
     (s1('L','E',0), s0(0,'E',1), s1('R','E',0), s0(0,'O',0), s1('L','E',0), s2('R'),
      s0(0,'E',0), s1('R','O',1), s0(0,'O',1))),
]
for label, ch in adv_2L_tests:
    alive, cnt, info = bfs_2L(ch, max_states=60000)
    print(f"  [{label:58s}] L={len(ch):2d}: alive={str(alive):5s}, visited={cnt:5d}, info={info}")

print("\n=== AUDIT 4: EXHAUSTIVE FROZEN (0-RULE) SCC AUDIT ACROSS FULL 2-LEVEL ALPHABET! ===")
# Check ALL frozen (0-rule) cyclic SCCs in the ENTIRE 2-level alphabet!
# If ZERO frozen cycles contain ANY Level-1 wall OR ANY Level-2 wall OR ANY head ->
# NO periodic frozen escape can exist at ANY level!
frozen_adj = defaultdict(list)
for a in SITES:
    for b in SITES:
        if allowed_2L(a, b) and len(neighbors_2L(a, b)) == 0:
            frozen_adj[a].append(b)

sccs = mt.find_sccs(SITES, frozen_adj)
print(f"Frozen (0-rule) cyclic SCCs in full {len(SITES)}-state 2-level alphabet: {len(sccs)}")
wall_head_sccs = 0
for idx, comp in enumerate(sccs):
    tags = sorted(set((x[0], x[-2], x[-1][0] if x[-1] else 'REST') for x in comp))
    has_wall_or_head = any(x[0] in ('S1', 'S2') or (x[-1] and (x[-1][0].startswith('H') or x[-1][0].startswith('W'))) for x in comp)
    if has_wall_or_head:
        wall_head_sccs += 1
    if idx < 15 or has_wall_or_head:
        print(f"  SCC {idx} (size {len(comp)}, wall/head={has_wall_or_head}): {tags[:6]}")
print(f"TOTAL FROZEN SCCs CONTAINING ANY WALL OR HEAD: {wall_head_sccs}")
