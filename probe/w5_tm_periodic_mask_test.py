"""
Verify:
1. Exact `periodicMask w (K + 2)` lower-bound ground state of `SimLift_v3` (NO outer framing walls!
   Just K+2 width-w segments separated by K+1 walls m=0..K, where outer walls m=0 and m=K
   never enter Phase 2 and interior walls m=1..K-1 check/rewrite segments 1..K!).
2. Fast Z3 2-level lex potential check (using fixed natural C1 weights + Solver, <5s!).
"""
import sys, time
from collections import deque, defaultdict
sys.path.insert(0, '/tmp/tm-1d-architect')
from w5_tm_simlift_full import build_simlift_v3, W_L, B_L, ALLOWED_L, RULES_L_BIDIR, bfs_sim, allowed, WALLS, BODIES, RULES, BRIDGE_RULES

def make_periodic_mask_chain(macro_segs, start_par='E'):
    """NO outer framing walls! Exactly periodicMask w K: seg_0 # seg_1 # ... # seg_{K-1}."""
    out = []
    par = start_par
    for idx, slots in enumerate(macro_segs):
        ordered = slots if par == 'E' else tuple(reversed(slots))
        for s in ordered: out.append(('U', par, s))
        if idx + 1 < len(macro_segs):
            out.append(('W_rest', 'R' if par == 'E' else 'L'))
            par = 'O' if par == 'E' else 'E'
    return tuple(out)

print("=== TEST 1: EXACT periodicMask w (K+2) LOWER-BOUND GROUND STATES (NO OUTER WALLS!) ===")
# K=2 macro segs [('U0',), ('W0',)] padded with 1 dummy seg on left & right -> K+2=4 segs, 3 walls!
# Even better: test BOTH K=2 with w=1 AND K=2 with w=2, AND K=3 with w=2, with ARBITRARY dummy segs!
cases = [
    ("K=2, w=1 padded (dummy='U0' both ends)", [('U0',), ('U0',), ('W0',), ('U0',)]),
    ("K=2, w=1 padded (dummy='W1' both ends!)", [('W1',), ('U0',), ('W0',), ('W1',)]),
    ("K=2, w=2 padded (slot-0 rewrite + forb dummy)", [('U0','U0'), ('U0','W1'), ('W0','U0'), ('U0','U0')]),
    ("K=2, w=2 padded (slot-1 rewrite under B_L)", [('W1','W1'), ('U0','U0'), ('U0','W0'), ('W1','W1')]),
    ("K=3, w=2 padded (3-seg multi-slot valid!)", [('U0','U0'), ('U0','U0'), ('U0','W0'), ('U0','U1'), ('U0','U0')]),
    # What if NO padding (just K=2 segs, 1 wall, periodicMask w 2)?
    ("UNPADDED K=2, w=1 (only 1 wall!)", [('U0',), ('W0',)]),
]
for label, segs in cases:
    ch = make_periodic_mask_chain(segs, 'E')
    t0 = time.time()
    alive, cnt, macros, wit = bfs_sim(ch, max_states=150000)
    print(f"  [{label:45s}] L={len(ch):2d}: alive={str(alive):5s}, orbit={cnt:6d}, macros={len(macros)}, dt={time.time()-t0:.2f}s, wit={wit}")
    if macros and len(macros) <= 4:
        print(f"      macros={sorted(macros)}")
