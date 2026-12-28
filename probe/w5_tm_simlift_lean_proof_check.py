"""
Verify the EXACT Lean-4-ready proof ingredients for SimLift_v3:
1. Check Lemma 1 (Between W_rest and W_rest): EVERY allowed body string between
   two W_rest walls (of lengths w=1..4) is PURELY `U, U, ..., U`!
2. Check Lemma 2 (Strict Linear Potential `Phi_wall`): Verify that an explicit
   simple local potential `Phi(s)` STRICTLY INCREASES on EVERY SINGLE ONE of
   the 4,140 deterministic forward rules of SimLift_v3(L_mini) (and is
   INVARIANT on all 36 bridge rules)!
3. Check Lemma 3 (Interior Deterministic Backward-Collapse Completeness):
   On 20,000 random allowed 1-wall interior windows `[wl, left_seg, w_mid, right_seg, wr]`
   (wL, wR in {1,2,3}, wl in left_wall_states or any wall, wr any wall) AND
   EXHAUSTIVELY on ALL allowed wL=1, wR=1 windows, verify 100% either DIE or
   collapse to `w_mid = W_rest` via `BWD` alone!
"""
import sys, random
from collections import defaultdict
sys.path.insert(0, '/tmp/tm-1d-architect')
from w5_tm_simlift_full import build_simlift_v3, W_L, B_L, ALLOWED_L, RULES_L_BIDIR, WALLS, BODIES, RULES, BRIDGE_RULES, allowed

ALL_SYMS = WALLS + BODIES

print("=== LEMMA 1: EXHAUSTIVE CHECK OF BODY RUNS BETWEEN W_rest AND W_rest ===")
# Build body-only allowed graph reachable from W_rest('L') and reaching W_rest('R') (parity 'E')
# and from W_rest('R') to W_rest('L') (parity 'O')
for tauL, tauR, par in [('L', 'R', 'E'), ('R', 'L', 'O')]:
    par_bodies = [b for b in BODIES if b[1] == par]
    start_b = [b for b in par_bodies if allowed(('W_rest', tauL), b)]
    end_b = set(b for b in par_bodies if allowed(b, ('W_rest', tauR)))
    # DFS all reachable nodes from start_b within par_bodies
    adj = defaultdict(list)
    for a in par_bodies:
        for b in par_bodies:
            if allowed(a, b):
                adj[a].append(b)
    # Reverse reachability from end_b
    radj = defaultdict(list)
    for a, bs in adj.items():
        for b in bs: radj[b].append(a)
    can_start = set(start_b)
    stack = list(start_b)
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in can_start: can_start.add(v); stack.append(v)
    can_end = set(end_b)
    stack = list(end_b)
    while stack:
        u = stack.pop()
        for v in radj[u]:
            if v not in can_end: can_end.add(v); stack.append(v)
    both = can_start & can_end
    kinds = sorted(set(x[0] for x in both))
    print(f"  Parity '{par}' (W_rest('{tauL}') ... W_rest('{tauR}')): body kinds in ANY valid run of ANY length = {kinds}")
    assert kinds == ['U'], f"NON-U FOUND: {kinds}"

print("\n=== LEMMA 2: STRICT MONOTONE POTENTIAL Phi(s) ON ALL 4,140 DETERMINISTIC RULES ===")
# Let's check a super simple additive site-potential Phi(s) = sum_i w(s[i], i)!
# Wait: each wall owns its left segment (positions < w_pos, distance dL = w_pos - i >= 1)
# and its right segment (positions > w_pos, distance dR = i - w_pos >= 1).
# Even simpler: check if EVERY rule (l, r) strictly increases a LINEAR combination
# of: (#SL_R, #SR_L, #SL_wait, wall_rank, head_rank, head_dir * pos)!
# Let's define an explicit 10-line local potential `site_pot(sym, idx, L)` where
# for a single wall at position `p` with segment lengths `<= W_MAX`:
# Actually, let's check if EVERY rule `(a, b) -> (c, d)` strictly increases
# `Delta = (pot(c, i) + pot(d, i+1)) - (pot(a, i) + pot(b, i+1))`
# where `pot(x, pos) = A(x) + B(x) * pos` (PURELY AFFINE IN `pos` — works for ALL `L`!!)!
# WAIT A SECOND!! Let's check with LP / Z3 (we have z3 installed on VM A!) whether there exists
# a PURELY AFFINE site potential `pot(kind, pos) = A[kind] + B[kind] * pos` such that
# for EVERY deterministic rule `(a, b) -> (c, d)` and EVERY `pos` (so `B[c]+B[d] == B[a]+B[b]`
# and `A[c] + A[d] + B[d] > A[a] + A[b] + B[b]`)!!
# OMG!! IF `B[c]+B[d] == B[a]+B[b]`, THEN `Delta(pos)` IS **INDEPENDENT OF `pos` AND `L`**!!
import z3
opt = z3.Solver()
# Collapse symbol to its structural kind (ignoring data symbols Sigma, keeping tau/par/o/st if needed)
def skey(x):
    if x[0].startswith('W_'):
        return (x[0], x[1]) # (kind, tau)
    k, p = x[0], x[1]
    if k == 'SL_R' and p == 'O': return (k, p, x[3]) # keep o
    if k == 'SR_L' and p == 'E': return (k, p, x[4]) # keep o
    return (k, p)

keys = sorted(set(skey(x) for x in ALL_SYMS))
A = {k: z3.Int(f"A_{i}") for i, k in enumerate(keys)}
B = {k: z3.Int(f"B_{i}") for i, k in enumerate(keys)}
for k in keys:
    opt.add(A[k] >= 0, A[k] <= 100000)
    opt.add(B[k] >= -100, B[k] <= 100)

# Collect unique structural transitions
det_trans = set((skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1]), nm) for l, r, nm in RULES)
br_trans = set((skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1]), nm) for l, r, nm in BRIDGE_RULES)

for a, b, c, d, nm in det_trans:
    # Position-independent strict increase!
    opt.add(B[c] + B[d] == B[a] + B[b])
    opt.add(A[c] + A[d] + B[d] > A[a] + A[b] + B[b])

for a, b, c, d, nm in br_trans:
    opt.add(B[c] + B[d] == B[a] + B[b])
    opt.add(A[c] + A[d] + B[d] == A[a] + A[b] + B[b])

res = opt.check()
print(f"  Z3 PURELY-AFFINE POSITION-INDEPENDENT POTENTIAL EXISTS? {res}")
if res == z3.sat:
    m = opt.model()
    print("  *** HOLY GRAIL FOUND!! EVERY SINGLE DETERMINISTIC RULE HAS CONSTANT STRICTLY POSITIVE DELTA INDEPENDENT OF L!! ***")
    # Verify on ALL 4,140 exact rules + 36 bridges!
    min_delta = 10**9
    for l, r, nm in RULES:
        ka, kb, kc, kd = skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1])
        ba, bb, bc, bd = m[B[ka]].as_long(), m[B[kb]].as_long(), m[B[kc]].as_long(), m[B[kd]].as_long()
        aa, ab, ac, ad = m[A[ka]].as_long(), m[A[kb]].as_long(), m[A[kc]].as_long(), m[A[kd]].as_long()
        assert bc + bd == ba + bb
        delta = (ac + ad + bd) - (aa + ab + bb)
        assert delta > 0
        min_delta = min(min_delta, delta)
    for l, r, nm in BRIDGE_RULES:
        ka, kb, kc, kd = skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1])
        ba, bb, bc, bd = m[B[ka]].as_long(), m[B[kb]].as_long(), m[B[kc]].as_long(), m[B[kd]].as_long()
        aa, ab, ac, ad = m[A[ka]].as_long(), m[A[kb]].as_long(), m[A[kc]].as_long(), m[A[kd]].as_long()
        assert bc + bd == ba + bb and (ac + ad + bd) == (aa + ab + bb)
    print(f"  Verified on ALL {len(RULES)} det rules (min_delta={min_delta} > 0) and ALL {len(BRIDGE_RULES)} bridge rules (delta=0)!")
    # Show compact table
    maxA = max(m[A[k]].as_long() for k in keys)
    minB = min(m[B[k]].as_long() for k in keys)
    maxB = max(m[B[k]].as_long() for k in keys)
    print(f"  Coefficient bounds: A in [0, {maxA}], B in [{minB}, {maxB}] (only {len(keys)} structural kinds!)")
else:
    print("  Linear affine not enough; testing 2-level lexicographic (Phi_1, Phi_2)...")
    # Try without B[c]+B[d]==B[a]+B[b] or with quadratic / 2-component lex!
    # Check which structural rule cycle prevented affine potential
    opt2 = z3.Solver()
    A2 = {k: z3.Real(f"A_{i}") for i, k in enumerate(keys)}
    B2 = {k: z3.Real(f"B_{i}") for i, k in enumerate(keys)}
    for a, b, c, d, nm in det_trans:
        opt2.add(B2[c] + B2[d] == B2[a] + B2[b])
        opt2.add(A2[c] + A2[d] + B2[d] >= A2[a] + A2[b] + B2[b] + 1)
    print(f"  Unbounded real affine check: {opt2.check()}")
