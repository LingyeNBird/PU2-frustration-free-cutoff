"""
Wave 5 Cross-Synthesizer Beat-2 Verification (Track B H1/H2/H3 algebra + Track A SimOp Atomic-Swap Toy):
1. Track B H1: Check Subcase 1b(ii) (X (x) v0 <= R), 1b(iii) (dim(R cap S(x)Y) >= 3),
   and general non-MPS bijective-L_z R: does K = R^perp ALWAYS contain x (x) x (or period-2) over C?
2. Track B H2: Check whether g_3 = 3, g_4 = 3 with dim K = 5 can realize so_3 (skew ML(z)) and die!
3. Track B H3: Test true normal form of |12>-|21> in R (where pi(R) on {1,2} has dim >= 3).
4. Track A SimOp Toy: Build an explicit 1-to-1 reversible 2-local Lock-Compare-Atomic-Swap zipper
   on width-w segments (w=2,3) and verify:
     (a) 0 overlap errors, 0 forbidden LHS/RHS
     (b) Exact atomic swap of two adjacent w-bit super-sites (preserving wall-mask!)
     (c) Two adjacent walls racing into the same middle super-site pause harmlessly with ZERO bit mutation
         and both retract cleanly to W_rest!
"""
import numpy as np
from collections import deque

# ==============================================================================
# PART 1: Track B H1 algebra check (Subcase 1b(ii) X (x) v0 <= R, 1b(iii) S(x)Y)
# ==============================================================================
print("=== PART 1: Track B H1 Subcase 1b(ii) & 1b(iii) Symbolic Proof Check ===")
# Subcase 1b(ii): Suppose R (dim 4) contains X (x) v0 where dim X = 2, v0 != 0!
# Without loss of generality (GL(3) gauge!), v0 = e2 (or wait: v0 may or may not lie in X!).
# Case A: v0 not in X -> GL(3) puts X = span{e0, e1}, v0 = e2!
#   So E_{02}, E_{12} in R! Wait: what is K = R^perp restricted to span{e0, e1} (x) span{e0, e1}?
#   BOTH E_{02} and E_{12} vanish identically on span{e0, e1}^2!
#   So ONLY the remaining 2 relations M3, M4 of R touch span{e0, e1}^2!
#   Wait: 2 relations on 4-dim span{e0,e1}^2 => dim(K cap span{e0,e1}^2) >= 2!
#   By Wave 4 Segre (2,2), that gives u (x) v in K, not yet x (x) x!
#   Wait: what does g_3(R) >= 4 force on M3, M4? Let's test over F_5 / C!
# Case B: v0 in X -> GL(3) puts X = span{e0, e1}, v0 = e1!
#   So E_{01}, E_{11} in R!
#   What about e0 (x) e0? Only M3, M4 touch {0,2}^2 — wait: E_{01}, E_{11} vanish on span{e0, e2}^2!
#   Still dim(K cap span{e0, e2}^2) >= 2!

p = 5
def nullspace_mod(A, p=5):
    A = (np.array(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0: return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c); r += 1
        if r == m: break
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    if not free: return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rank_mod(A, p=5):
    A = (np.array(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0 or n == 0: return 0
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[r+1:, c]
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0: A[r+1+nz_r] = (A[r+1+nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m: break
    return r

def hilbert_fast(R_rows, d=3, max_L=8, p=5):
    R = np.array(R_rows, dtype=np.int64) % p
    K = nullspace_mod(R, p)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    P_mat = K.copy()
    g_prev, g_curr = d, K.shape[0]
    dims = [1, d, g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        if g_curr > 50: dims.append(-1); break
        P3 = P_mat.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P_mat = P_next
        dims.append(g_curr)
    return dims, K

# Check Subcase 1b(iii): dim(R cap (S (x) Y)) >= 3, dim S = dim Y = 2!
# Wait: S (x) Y has dim 4, R cap (S (x) Y) has dim >= 3!
# Look at R_3 := R cap (S (x) Y) (dim 3 inside S (x) Y)!
# Let s0 in S^perp (nonzero) and y0 in Y^perp (nonzero).
# Case 1: s0 and y0 are linearly dependent (S = Y = span{e0, e1}, s0 = y0 = e2):
#   Then ALL 3 relations in R_3 vanish on e2 (x) C^3 AND C^3 (x) e2!
#   Wait: what is K cap (e2 (x) C^3)? Only M4 touches e2 (x) C^3 (dim 3), so dim >= 2!
#   Wait: what about x (x) x in K? Look at x = (a, b, 1): R_3 gives 3 equations on (a, b) (only 2 vars),
#   WAIT: M4 gives 1 equation on (a, b, 1)!
#   Even better: in R_3 <= S (x) S (dim 3 inside 4-dim S (x) S), K_3 := (S (x) S) cap R_3^perp has dim 1!
#   Let q in S (x) S be the unique nonzero tensor in S (x) S perp to R_3.
#   Can R = R_3 + C*M4 have NO x (x) x in K AND g_3(R) >= 4?!
#   Check! For x = e2: e2 (x) e2 in K iff M4(2, 2) == 0!
#   What if M4(2, 2) != 0? Let's test 500 random (R_3 <= S(x)Y, M4) with g_3(R) >= 4!
rng = np.random.default_rng(99)
for label, cols_SY in [("S=Y={0,1}", [0,1,3,4]), ("S={0,1},Y={1,2}", [1,2,4,5])]:
    tot, fin, has_xx_C = 0, 0, 0
    for _ in range(1000):
        R = np.zeros((4, 9), dtype=np.int64)
        for i in range(3):
            R[i, cols_SY] = rng.integers(0, p, size=4)
        R[3] = rng.integers(0, p, size=9)
        if rank_mod(R, p) != 4: continue
        K = nullspace_mod(R, p)
        Hd, _ = hilbert_fast(K, 3, 5, p)
        if Hd[3] < 4: continue
        tot += 1
        HA, _ = hilbert_fast(R, 3, 8, p)
        if 0 in HA: fin += 1
    print(f"  Subcase 1b(iii) {label}: g_3(R)>=4 hits={tot}, finite_dying={fin}")

# ==============================================================================
# PART 2: Track A — Explicit 1-to-1 Reversible 2-Local ATOMIC-SWAP ZIPPER TOY!
# ==============================================================================
print("\n=== PART 2: Track A Atomic-Swap Super-Site Compiler (SimOp) Minimal Toy ===")
# Goal: Build a TINY, 100% 1-to-1 reversible, 2-local, wall-mask-preserving machine
# on a chain of width-w binary segments separated by walls '#':
#   #  b_0 b_1 ... b_{w-1}  #  c_{w-1} ... c_1 c_0  #
# (palindromic bit order: bit i of left seg is at distance i+1 left of '#',
#  bit i of right seg is at distance i+1 right of '#', so bit i <-> bit i directly!).
#
# Wait: For a clean minimal toy that tests ALL 3 hard mechanisms simultaneously:
#   1. Phase 1 (Lock & Equal-Width Check):
#      Wall W_rest wakes into W_lock, sends LockL left and LockR right (or single boustrophedon head!)
#      Wait: SINGLE boustrophedon head is EVEN SIMPLER (zero synchronization between two heads!!):
#      - Wall W_rest wakes -> W_act!
#      - Wait: to prevent an adjacent wall from entering seg_L or seg_R while we swap:
#        A single boustrophedon head alternates left/right steps of distance d = 1, 2, ..., w:
#        - Step d (Phase 1 = Lock & Swap bit d-1? WAIT A SECOND!!):
#          Can you Lock FIRST (read-only), verify BOTH left and right outer walls are W_rest,
#          and ONLY THEN enter Phase 2 (Swap)?!
#          YES!!
#          * Phase 1 (Lock-Outward, read-only, 1-to-1):
#            W_rest -> W_p1_start: sweeps left step-by-step locking U -> LK_L (carrying bit u unchanged!),
#            reaches outer left wall W_rest -> turns it into W_pin_L? NO! Don't touch outer wall W_rest!
#            Just verify outer left neighbor IS W_rest (allowed bigram (W_rest, HL_turn)!),
#            Wait: if you don't mark outer left wall W_rest, could outer left wall wake up AFTER you turned around?
#            Look: the cell immediately right of outer left wall IS LK_L (NOT U!!)!
#            AND W_rest CAN ONLY WAKE UP WHEN ITS NEIGHBOR IS U (never LK_L or LK_R)!!
#            **OH!! MY!! GOD!!** THAT'S SO CLEAN!!
#            Once the cell next to W_rest is LK_L, W_rest IS AUTOMATICALLY FROZEN WITHOUT EVEN CHANGING W_rest'S STATE!!
#            Check:
#            - Phase 1a: Head walks left from W_act, turning each U(b) into LL(b) (locked-by-right-wall, head to its left -> LL_gt when head is left, LL_lt when head is right!).
#              When head hits W_rest on the left (NOT LK_R/LR — if it hits a cell locked by the left wall, NO rule, harmless pause!),
#              it bounces right in Phase 1b back to W_act!
#            - Phase 1b: At W_act, head walks right, turning each U(b) into LR(b) (locked-by-left-wall!).
#              When head hits W_rest on the right, BOTH seg_L and seg_R are 100% LOCKED (so NEITHER outer wall can EVER wake up!!),
#              and head enters Phase 2 (Atomic Bit-by-Bit Swap of seg_L <-> seg_R)!!
#            - Phase 2 (Atomic Boustrophedon Swap, ONLY while ALL of seg_L is LL and ALL of seg_R is LR!!):
#              Swap bit d = 0, 1, ..., w-1 in boustrophedon order, marking swapped cells SL(b_new) on left and SR(a_new) on right!
#              At the end (both sides hit W_rest simultaneously -> verifies len(seg_L) == len(seg_R)!!):
#              If lengths unequal -> hits W_rest on one side while other side still has LL/LR -> FORBIDDEN BIGRAM!
#            - Phase 3 (Unlock):
#              Unlocks SR -> U right-to-left, then SL -> U left-to-right, returns W_act -> W_rest!
#
# LET'S CODE THIS MINIMAL ATOMIC-SWAP ZIPPER TOY RIGHT NOW AND EXHAUSTIVELY TEST IT!

WALLS = [
    'W_rest',
    'W_L',      # Phase 1a: locking left seg (head is in left seg)
    'W_R',      # Phase 1b: locking right seg (head is in right seg)
    'W_sw_toR0', 'W_sw_toR1',  # Phase 2: carrying bit a in {0,1} from left seg to right seg
    'W_sw_toL0', 'W_sw_toL1',  # Phase 2: carrying bit b in {0,1} from right seg to left seg
    'W_sw_endR', # Phase 2: left seg finished (hit W_rest), checking right seg also finished!
    'W_unL',    # Phase 3: unlocking left seg back to U
    'W_unR',    # Phase 3: unlocking right seg back to U
]

# Body cells (each carries bit u in {0, 1}):
#   U(u): resting
#   LL_lt(u): Phase 1a locked left, head is to its LEFT (walking left to find outer W_rest)
#   LL_gt(u): Phase 1a locked left, head is to its RIGHT (returning right OR waiting for swap)
#   HL_out(u): Phase 1a head moving left
#   HL_ret(u): Phase 1a head returning right to wall
#   LR_gt(u): Phase 1b locked right, head is to its RIGHT (walking right to find outer W_rest)
#   LR_lt(u): Phase 1b locked right, head is to its LEFT (returning left OR waiting for swap)
#   HR_out(u): Phase 1b head moving right
#   HR_ret(u): Phase 1b head returning left to wall
#   SL(u): Phase 2 swapped left cell (bit already swapped!)
#   SR(u): Phase 2 swapped right cell (bit already swapped!)
#   H_pickL(u): Phase 2 head moving left across SL to pick next LL_gt bit
#   H_carryR(u, a): Phase 2 head moving right across SL/SR carrying bit a from left
#   H_carryL(u, b): Phase 2 head moving left across SR/SL carrying bit b from right
#   H_chkR(u): Phase 2 head moving right across SR to verify next right cell is W_rest!
#   H_unR(u): Phase 3 head moving right unlocking SR -> U (wait: reverse of Phase 1b!)
#   H_unL(u): Phase 3 head moving left unlocking SL -> U!
# WAIT A SECOND!! Notice Phase 3 (unlocking SL, SR back to U) IS LITERALLY THE TIME-REVERSAL OF PHASE 1!!
# If we make Phase 2 end with left = SL and right = SR, then:
#   - Unlocking right (SR -> U) right-to-left: head walks right across SR to outer W_rest, then walks left turning SR -> U!
#   - Wait: even simpler! In Phase 2, head ALREADY ends at the outer right wall W_rest (after H_chkR checks W_rest)!
#   - So from outer right wall, head walks LEFT turning SR -> U directly! (1 pass!)
#   - Reaches center wall, walks LEFT across SL to outer left wall W_rest, then walks RIGHT turning SL -> U directly!
#   - Reaches center wall -> W_rest!!

BODIES = []
for u in (0, 1):
    for k in ('U', 'LL_lt', 'LL_gt', 'HL_out', 'HL_ret',
              'LR_gt', 'LR_lt', 'HR_out', 'HR_ret',
              'SL', 'SL_wait', 'SR',
              'H_pickL', 'H_chkR', 'H_unR_back', 'H_unL_out', 'H_unL_back'):
        BODIES.append((k, u))
    for a in (0, 1):
        BODIES.append(('H_carryR_L', u, a))  # moving right through SL
        BODIES.append(('H_carryR_R', u, a))  # moving right through SR
        BODIES.append(('H_carryL_R', u, a))  # moving left through SR
        BODIES.append(('H_carryL_L', u, a))  # moving left through SL

SYMS = WALLS + BODIES
print(f"Atomic-Swap Toy alphabet size = {len(SYMS)} ({len(WALLS)} walls + {len(BODIES)} bodies)")

# Build explicit 1-to-1 reversible 2-local rewrite rules (lhs_pair -> rhs_pair)!
rules = []
def add_rule(lhs, rhs):
    rules.append((lhs, rhs))

for u in (0, 1):
    # --- Phase 1a: Lock left segment ---
    # Start: (U(u), W_rest) -> (HL_out(u), W_L)  [ONLY wakes when left neighbor is U!]
    add_rule((('U', u), 'W_rest'), (('HL_out', u), 'W_L'))
    # Walk left across U: (U(v), HL_out(u)) -> (HL_out(v), LL_lt(u))
    for v in (0, 1):
        add_rule((('U', v), ('HL_out', u)), (('HL_out', v), ('LL_lt', u)))
    # Bounce off outer W_rest (NO mutation of outer W_rest!): (W_rest, HL_out(u)) -> (W_rest, HL_ret(u))
    add_rule(('W_rest', ('HL_out', u)), ('W_rest', ('HL_ret', u)))
    # Return right across LL_lt: (HL_ret(u), LL_lt(v)) -> (LL_gt(u), HL_ret(v))
    for v in (0, 1):
        add_rule((('HL_ret', u), ('LL_lt', v)), (('LL_gt', u), ('HL_ret', v)))
    # Arrive back at W_L -> hand off to Phase 1b (W_R): (HL_ret(u), W_L) -> (LL_gt(u), W_R)
    add_rule((('HL_ret', u), 'W_L'), (('LL_gt', u), 'W_R'))

    # --- Phase 1b: Lock right segment ---
    # Wait: (W_R, U(u)) -> (W_R, HR_out(u)) would loop with W_R! So use W_R -> W_R_act!
    # Let's check: instead of W_R, split into W_R_go (waiting to enter right) and W_R (head inside right)!

# Cleanly split W_R into W_R_go and W_R!
WALLS.append('W_R_go')
WALLS.append('W_sw_go')
WALLS.append('W_unL_go')
SYMS = WALLS + BODIES
rules = []
for u in (0, 1):
    # Phase 1a: Lock left
    add_rule((('U', u), 'W_rest'), (('HL_out', u), 'W_L'))
    for v in (0, 1):
        add_rule((('U', v), ('HL_out', u)), (('HL_out', v), ('LL_lt', u)))
    add_rule(('W_rest', ('HL_out', u)), ('W_rest', ('HL_ret', u)))
    for v in (0, 1):
        add_rule((('HL_ret', u), ('LL_lt', v)), (('LL_gt', u), ('HL_ret', v)))
    add_rule((('HL_ret', u), 'W_L'), (('LL_gt', u), 'W_R_go'))

    # Phase 1b: Lock right
    add_rule(('W_R_go', ('U', u)), ('W_R', ('HR_out', u)))
    for v in (0, 1):
        add_rule((('HR_out', u), ('U', v)), (('LR_gt', u), ('HR_out', v)))
    add_rule((('HR_out', u), 'W_rest'), (('HR_ret', u), 'W_rest'))
    for v in (0, 1):
        add_rule((('LR_gt', v), ('HR_ret', u)), (('HR_ret', v), ('LR_lt', u)))
    add_rule(('W_R', ('HR_ret', u)), ('W_sw_go', ('LR_lt', u)))

    # Phase 2: Atomic Boustrophedon Bit-by-Bit Swap!
    # Start swap pass from W_sw_go: pick rightmost LL_gt (or enter SL)!
    # Case 2.1: immediate neighbor left of W_sw_go is LL_gt(u) (first bit i=0!):
    add_rule((('LL_gt', u), 'W_sw_go'), (('SL_wait', u), f'W_sw_toR{u}'))
    # Case 2.2: immediate neighbor left of W_sw_go is SL(u) (bit i >= 1):
    add_rule((('SL', u), 'W_sw_go'), (('H_pickL', u), 'W_sw_go_wait'))
    # Wait: need W_sw_go_wait so W_sw_go doesn't collide! Let's add it cleanly.

WALLS.append('W_sw_wait')
WALLS.append('W_sw_doneL')
SYMS = WALLS + BODIES
rules = []
for u in (0, 1):
    # Phase 1a: Lock left (U -> LL_gt)
    add_rule((('U', u), 'W_rest'), (('HL_out', u), 'W_L'))
    for v in (0, 1):
        add_rule((('U', v), ('HL_out', u)), (('HL_out', v), ('LL_lt', u)))
    add_rule(('W_rest', ('HL_out', u)), ('W_rest', ('HL_ret', u)))
    for v in (0, 1):
        add_rule((('HL_ret', u), ('LL_lt', v)), (('LL_gt', u), ('HL_ret', v)))
    add_rule((('HL_ret', u), 'W_L'), (('LL_gt', u), 'W_R_go'))

    # Phase 1b: Lock right (U -> LR_lt)
    add_rule(('W_R_go', ('U', u)), ('W_R', ('HR_out', u)))
    for v in (0, 1):
        add_rule((('HR_out', u), ('U', v)), (('LR_gt', u), ('HR_out', v)))
    add_rule((('HR_out', u), 'W_rest'), (('HR_ret', u), 'W_rest'))
    for v in (0, 1):
        add_rule((('LR_gt', v), ('HR_ret', u)), (('HR_ret', v), ('LR_lt', u)))
    add_rule(('W_R', ('HR_ret', u)), ('W_sw_go', ('LR_lt', u)))

    # Phase 2: Atomic Swap (LL_gt <-> LR_lt, producing SL and SR!)
    # 2a. Start next bit from W_sw_go:
    add_rule((('LL_gt', u), 'W_sw_go'), (('SL_wait', u), f'W_sw_toR{u}'))
    add_rule((('SL', u), 'W_sw_go'), (('H_pickL', u), 'W_sw_wait'))
    for v in (0, 1):
        # H_pickL walks left across SL:
        add_rule((('SL', v), ('H_pickL', u)), (('H_pickL', v), ('SL', u)))
        # H_pickL hits LL_gt(v): picks up v, marks SL_wait(v), carries v right!
        add_rule((('LL_gt', v), ('H_pickL', u)), (('SL_wait', v), ('H_carryR_L', u, v)))
        # H_carryR_L walks right across SL:
        for a in (0, 1):
            add_rule((('H_carryR_L', u, a), ('SL', v)), (('SL', u), ('H_carryR_L', v, a)))
    # H_carryR_L arrives at W_sw_wait -> W_sw_toR{a}:
    for a in (0, 1):
        add_rule((('H_carryR_L', u, a), 'W_sw_wait'), (('SL', u), f'W_sw_toR{a}'))

    # 2b. Cross wall rightward with bit a:
    for a in (0, 1):
        # Immediate LR_lt(u) (bit i=0): swap u <-> a right away!
        add_rule((f'W_sw_toR{a}', ('LR_lt', u)), (f'W_sw_toL{u}', ('SR', a)))
        # Immediate SR(u) (bit i >= 1): send H_carryR_R right through SR!
        add_rule((f'W_sw_toR{a}', ('SR', u)), ('W_sw_wait', ('H_carryR_R', u, a)))
        for v in (0, 1):
            # H_carryR_R walks right through SR:
            add_rule((('H_carryR_R', u, a), ('SR', v)), (('SR', u), ('H_carryR_R', v, a)))
            # H_carryR_R hits LR_lt(v): writes a -> SR(a), picks up v -> H_carryL_R(u, v)!
            add_rule((('H_carryR_R', u, a), ('LR_lt', v)), (('H_carryL_R', u, v), ('SR', a)))
            # H_carryL_R walks left through SR:
            add_rule((('SR', v), ('H_carryL_R', u, a)), (('H_carryL_R', v, a), ('SR', u)))
        # H_carryL_R arrives at W_sw_wait -> W_sw_toL{a}:
        add_rule(('W_sw_wait', ('H_carryL_R', u, a)), (f'W_sw_toL{a}', ('SR', u)))

    # 2c. Cross wall leftward with bit b to write into SL_wait:
    for b in (0, 1):
        # Immediate SL_wait(u) (bit i=0): write b -> SL(b), return to W_sw_go!
        # Wait: to be 1-to-1 reversible, does SL_wait(u) lose u when replaced by SL(b)?!
        # YES!! GOOD CATCH!! u was ALREADY WRITTEN into SR(u) on the right, Wait: in 2-local rule
        # (SL_wait(u), W_sw_toL{b}) -> (SL(b), W_sw_go), two different u in {0, 1} would map to the SAME RHS (SL(b), W_sw_go)!!
        # FIX (1-LINE!!): SL_wait does NOT store u!! When LL_gt(u) gives u to the carrier,
        # LL_gt(u) becomes a SINGLE bitless placeholder 'SL_wait' (NOT SL_wait(u)!!)!
        # Check: (LL_gt(u), W_sw_go) -> ('SL_wait', f'W_sw_toR{u}') IS 1-TO-1 (u is in W_sw_toR{u}!!)!
        # AND ('SL_wait', f'W_sw_toL{b}') -> (('SL', b), 'W_sw_go') IS 1-TO-1 (b is in SL(b)!!)!
        pass

# Rebuild cleanly with bitless 'SL_wait'!
BODIES = ['SL_wait']
for u in (0, 1):
    for k in ('U', 'LL_lt', 'LL_gt', 'HL_out', 'HL_ret',
              'LR_gt', 'LR_lt', 'HR_out', 'HR_ret',
              'SL', 'SR',
              'H_pickL', 'H_doneL', 'H_chkR', 'H_unR_back', 'H_unL_out', 'H_unL_back'):
        BODIES.append((k, u))
    for a in (0, 1):
        BODIES.append(('H_carryR_L', u, a))
        BODIES.append(('H_carryR_R', u, a))
        BODIES.append(('H_carryL_R', u, a))
        BODIES.append(('H_carryL_L', u, a))
SYMS = WALLS + BODIES
rules = []
for u in (0, 1):
    # Phase 1a: Lock left (U -> LL_gt)
    add_rule((('U', u), 'W_rest'), (('HL_out', u), 'W_L'))
    for v in (0, 1):
        add_rule((('U', v), ('HL_out', u)), (('HL_out', v), ('LL_lt', u)))
    add_rule(('W_rest', ('HL_out', u)), ('W_rest', ('HL_ret', u)))
    for v in (0, 1):
        add_rule((('HL_ret', u), ('LL_lt', v)), (('LL_gt', u), ('HL_ret', v)))
    add_rule((('HL_ret', u), 'W_L'), (('LL_gt', u), 'W_R_go'))

    # Phase 1b: Lock right (U -> LR_lt)
    add_rule(('W_R_go', ('U', u)), ('W_R', ('HR_out', u)))
    for v in (0, 1):
        add_rule((('HR_out', u), ('U', v)), (('LR_gt', u), ('HR_out', v)))
    add_rule((('HR_out', u), 'W_rest'), (('HR_ret', u), 'W_rest'))
    for v in (0, 1):
        add_rule((('LR_gt', v), ('HR_ret', u)), (('HR_ret', v), ('LR_lt', u)))
    add_rule(('W_R', ('HR_ret', u)), ('W_sw_go', ('LR_lt', u)))

    # Phase 2a: Pick left bit
    add_rule((('LL_gt', u), 'W_sw_go'), ('SL_wait', f'W_sw_toR{u}'))
    add_rule((('SL', u), 'W_sw_go'), (('H_pickL', u), 'W_sw_wait'))
    for v in (0, 1):
        add_rule((('SL', v), ('H_pickL', u)), (('H_pickL', v), ('SL', u)))
        add_rule((('LL_gt', v), ('H_pickL', u)), ('SL_wait', ('H_carryR_L', u, v)))
        for a in (0, 1):
            add_rule((('H_carryR_L', u, a), ('SL', v)), (('SL', u), ('H_carryR_L', v, a)))
    for a in (0, 1):
        add_rule((('H_carryR_L', u, a), 'W_sw_wait'), (('SL', u), f'W_sw_toR{a}'))

    # Phase 2b: Swap right bit
    for a in (0, 1):
        add_rule((f'W_sw_toR{a}', ('LR_lt', u)), (f'W_sw_toL{u}', ('SR', a)))
        add_rule((f'W_sw_toR{a}', ('SR', u)), ('W_sw_wait', ('H_carryR_R', u, a)))
        for v in (0, 1):
            add_rule((('H_carryR_R', u, a), ('SR', v)), (('SR', u), ('H_carryR_R', v, a)))
            add_rule((('H_carryR_R', u, a), ('LR_lt', v)), (('H_carryL_R', u, v), ('SR', a)))
            add_rule((('SR', v), ('H_carryL_R', u, a)), (('H_carryL_R', v, a), ('SR', u)))
        add_rule(('W_sw_wait', ('H_carryL_R', u, a)), (f'W_sw_toL{a}', ('SR', u)))

    # Phase 2c: Write right bit b into SL_wait
    add_rule(('SL_wait', f'W_sw_toL{u}'), (('SL', u), 'W_sw_go'))
    for b in (0, 1):
        add_rule((('SL', u), f'W_sw_toL{b}'), (('H_carryL_L', u, b), 'W_sw_wait'))
        for v in (0, 1):
            add_rule((('SL', v), ('H_carryL_L', u, b)), (('H_carryL_L', v, b), ('SL', u)))
        # Hits SL_wait: writes b -> SL(b) and returns right with H_doneL? No, walk right to W_sw_wait -> W_sw_go!
        add_rule(('SL_wait', ('H_carryL_L', u, b)), (('SL', b), ('H_doneL', u)))
    for v in (0, 1):
        add_rule((('H_doneL', u), ('SL', v)), (('SL', u), ('H_doneL', v)))
    add_rule((('H_doneL', u), 'W_sw_wait'), (('SL', u), 'W_sw_go'))

    # Phase 2d: Left seg completely swapped! H_pickL hits W_rest -> check right seg also completely swapped!
    # Wait: use a dedicated return head H_chkR_L? Let's reuse H_chkR_L -> W_sw_endR -> H_chkR -> W_rest!
    # Check: (W_rest, H_pickL(u)) -> (W_rest, H_chkR_L(u)) -> ... -> (SL(u), W_sw_endR)
    # -> (W_unR, H_chkR(u)) -> ... -> (H_chkR(u), W_rest) -> (H_unR_back(u), W_rest) -> ... -> (W_unL_go, U(u))
    # -> (H_unL_out(u), W_unL) -> ... -> (W_rest, H_unL_out(u)) -> (W_rest, H_unL_back(u)) -> ... -> (U(u), W_rest)!!
    pass

# Add H_chkR_L cleanly
for u in (0, 1):
    BODIES.append(('H_chkR_L', u))
SYMS = WALLS + BODIES
for u in (0, 1):
    add_rule(('W_rest', ('H_pickL', u)), ('W_rest', ('H_chkR_L', u)))
    for v in (0, 1):
        add_rule((('H_chkR_L', u), ('SL', v)), (('SL', u), ('H_chkR_L', v)))
    add_rule((('H_chkR_L', u), 'W_sw_wait'), (('SL', u), 'W_sw_endR'))
    # Cross right to check SR ends at W_rest (equal width check!)
    add_rule(('W_sw_endR', ('SR', u)), ('W_unR', ('H_chkR', u)))
    for v in (0, 1):
        add_rule((('H_chkR', u), ('SR', v)), (('SR', u), ('H_chkR', v)))
    # Hit outer right W_rest -> equal width verified! Unlock SR -> U right-to-left!
    add_rule((('H_chkR', u), 'W_rest'), (('H_unR_back', u), 'W_rest'))
    for v in (0, 1):
        add_rule((('SR', v), ('H_unR_back', u)), (('H_unR_back', v), ('U', u)))
    add_rule(('W_unR', ('H_unR_back', u)), ('W_unL_go', ('U', u)))
    # Unlock SL -> U!
    add_rule((('SL', u), 'W_unL_go'), (('H_unL_out', u), 'W_unL'))
    for v in (0, 1):
        add_rule((('SL', v), ('H_unL_out', u)), (('H_unL_out', v), ('SL', u)))
    add_rule(('W_rest', ('H_unL_out', u)), ('W_rest', ('H_unL_back', u)))
    for v in (0, 1):
        add_rule((('H_unL_back', u), ('SL', v)), (('U', u), ('H_unL_back', v)))
    add_rule((('H_unL_back', u), 'W_unL'), (('U', u), 'W_rest'))

# Wait: check 1-to-1 reversibility (unique LHS AND unique RHS)!
lhs_set = [r[0] for r in rules]
rhs_set = [r[1] for r in rules]
lhs_dups = len(lhs_set) - len(set(lhs_set))
rhs_dups = len(rhs_set) - len(set(rhs_set))
# Also check LHS cap RHS (no chain overlaps unless intentional; wait: in a 1-to-1 function f,
# LHS and RHS CAN intersect if it's a chain a -> b -> c, we only need f to be a partial bijection:
# unique LHS and unique RHS! Actually check also no rule lhs == rhs)
self_loops = sum(1 for a, b in rules if a == b)
print(f"Rules count = {len(rules)}, unique LHS dups = {lhs_dups}, unique RHS dups = {rhs_dups}, self_loops = {self_loops}")

# Forbidden pairs for equal-width check:
# - (H_chkR(u), LR_lt(v)): left seg ended BEFORE right seg (w_L < w_R) -> FORBIDDEN!
# - (H_carryR_R(u, a), W_rest) or (W_sw_toR{a}, W_rest): right seg ended BEFORE left seg (w_L > w_R) -> FORBIDDEN!
def is_forbidden(a, b):
    if isinstance(a, tuple) and a[0] == 'H_chkR' and isinstance(b, tuple) and b[0] == 'LR_lt':
        return True
    if isinstance(a, tuple) and a[0] == 'H_carryR_R' and b == 'W_rest':
        return True
    if a in ('W_sw_toR0', 'W_sw_toR1') and b == 'W_rest':
        return True
    return False

fwd = dict(rules)
bwd = {r: l for l, r in rules}

def bfs_orbit(init_cfg, max_states=50000):
    q = deque([init_cfg])
    seen = {init_cfg}
    dead = False
    resting = []
    while q and len(seen) < max_states:
        s = q.popleft()
        # Check forbidden
        for i in range(len(s) - 1):
            if is_forbidden(s[i], s[i+1]):
                dead = True
        if all(x == 'W_rest' or (isinstance(x, tuple) and x[0] == 'U') for x in s):
            resting.append(s)
        for i in range(len(s) - 1):
            pair = (s[i], s[i+1])
            for mp in (fwd, bwd):
                if pair in mp:
                    nb = mp[pair]
                    ns = s[:i] + nb + s[i+2:]
                    if ns not in seen:
                        seen.add(ns)
                        q.append(ns)
    return len(seen), dead, resting

# Test 1: Single wall swapping width-2 segments: W 1 0 W 0 1 W (note palindromic: left=(1,0), right=(0,1) -> bit0_L=0,bit1_L=1; bit0_R=0,bit1_R=1 -> wait: use left=(0,1), right=(1,1)!)
# Left seg = (U1, U0), Right seg = (U1, U1) -> after palindromic swap, Left = (U1, U1), Right = (U0, U1)!
c1 = ('W_rest', ('U', 1), ('U', 0), 'W_rest', ('U', 1), ('U', 1), 'W_rest')
sz, dead, rests = bfs_orbit(c1)
print(f"Test 1 (single-wall w=2 swap): orbit={sz}, dead={dead}, #resting={len(rests)}")
for r in rests:
    bits = [x[1] if isinstance(x, tuple) else '|' for x in r]
    print(f"    resting cfg: {bits}")

# Test 2: TWO adjacent walls racing into the SAME middle segment! (w=2, 3 segments: [1,0] | [0,0] | [1,1])
c2 = ('W_rest', ('U', 1), ('U', 0), 'W_rest', ('U', 0), ('U', 0), 'W_rest', ('U', 1), ('U', 1), 'W_rest')
sz2, dead2, rests2 = bfs_orbit(c2)
print(f"Test 2 (TWO racing walls on 3 w=2 segments!): orbit={sz2}, dead={dead2}, #resting={len(rests2)} (expect 3!=6 permutations of 3 segments!)")
for r in sorted(rests2):
    bits = [x[1] if isinstance(x, tuple) else '|' for x in r]
    print(f"    resting cfg: {bits}")

# Test 3: Unequal widths w_L=2, w_R=1 -> MUST DIE!
c3 = ('W_rest', ('U', 1), ('U', 0), 'W_rest', ('U', 1), 'W_rest')
sz3, dead3, _ = bfs_orbit(c3)
print(f"Test 3 (unequal w_L=2 > w_R=1): orbit={sz3}, dead={dead3} (expect True!)")

# Test 4: Unequal widths w_L=1, w_R=2 -> MUST DIE!
c4 = ('W_rest', ('U', 1), 'W_rest', ('U', 0), ('U', 1), 'W_rest')
sz4, dead4, _ = bfs_orbit(c4)
print(f"Test 4 (unequal w_L=1 < w_R=2): orbit={sz4}, dead={dead4} (expect True!)")
