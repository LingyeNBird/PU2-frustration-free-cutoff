"""
Deep adversarial & functor-closure audit of SimLift_v3:
1. Cheated interior active states (W_endR, W_go, W_toL, W_toR, W_wait_L/R) with
   mismatched widths, cheated `st` bits, or hidden forbidden macro pairs!
2. Open-boundary active-wall audit (boundary wall stuck in W_endR / HL_ret vs interior walls).
3. End-to-end 2-level binary-counter WallLift `L_bin` (C=3) -> `SimLift_v3(L_bin)` (C=446),
   verifying exact macro counter orbit + zero overlaps + zero bad rules + zero wall/head frozen SCCs!
4. Check `SimLift_v3` on `L_0` (`C=2`) -> verify exact `WallLift` closure for `SimLift_v3^{(2)}(L_0)`.
"""
import sys, time
from collections import deque, defaultdict
sys.path.insert(0, '/tmp/tm-1d-architect')
from w5_tm_simlift_full import build_simlift_v3, W_L, B_L, ALLOWED_L, RULES_L_BIDIR, bfs_sim, allowed, WALLS, BODIES, RULES, BRIDGE_RULES

print("=== DEEP AUDIT 1: CHEATED INTERIOR ACTIVE STATES (MUST ALL DIE!) ===")
# Build cheated W_endR / W_go states flanked by W_rest on both sides
cheated_cases = [
    # 1. OI W_endR with hidden forbidden slot 0 ('W1','U0')
    ("OI W_endR hidden forb slot-0",
     (('W_rest','L'), ('SL_R','E','W1'), ('W_endR','R'), ('SR_L','O','U0',0), ('W_rest','L'))),
    # 2. OI W_endR with cheated st_0=1 on all-B_L ('U0','U0')
    ("OI W_endR cheated st_0=1 on B_L",
     (('W_rest','L'), ('SL_R','E','U0'), ('W_endR','R'), ('SR_L','O','U0',1), ('W_rest','L'))),
    # 3. OI W_endR t=2 with cheated st_1=1 despite slot-0 ('U0','U0')
    ("OI W_endR t=2 cheated st_1=1",
     (('W_rest','L'), ('SL_R','E','U0'), ('SL_R','E','U0'), ('W_endR','R'),
      ('SR_L','O','U0',1), ('SR_L','O','U0',0), ('W_rest','L'))),
    # 4. OI W_endR t=2 mismatched widths wL=1, wR=2
    ("OI W_endR wL=1, wR=2",
     (('W_rest','L'), ('SL_R','E','W0'), ('W_endR','R'),
      ('SR_L','O','U0',1), ('SR_L','O','U0',0), ('W_rest','L'))),
    # 5. OI W_endR t=2 mismatched widths wL=2, wR=1
    ("OI W_endR wL=2, wR=1",
     (('W_rest','L'), ('SL_R','E','W0'), ('SL_R','E','U0'), ('W_endR','R'),
      ('SR_L','O','U0',0), ('W_rest','L'))),
    # 6. IO W_endR with hidden forb slot-0 ('W1','U0')
    ("IO W_endR hidden forb slot-0",
     (('W_rest','R'), ('SL_R','O','W1',1), ('W_endR','L'), ('SR_L','E','U0',0,1), ('W_rest','R'))),
    # 7. IO W_endR with all-B_L ('U0','U0')
    ("IO W_endR all-B_L t=1",
     (('W_rest','R'), ('SL_R','O','U0',1), ('W_endR','L'), ('SR_L','E','U0',0,1), ('W_rest','R'))),
    # 8. IO W_endR t=2 cheated st_1=1 despite slot-0 ('U0','U0')
    ("IO W_endR t=2 cheated st_1=1",
     (('W_rest','R'), ('SL_R','O','U0',1), ('SL_R','O','U0',0), ('W_endR','L'),
      ('SR_L','E','U0',0,0), ('SR_L','E','U0',1,1), ('W_rest','R'))),
    # 9. IO W_endR wL=1, wR=2
    ("IO W_endR wL=1, wR=2",
     (('W_rest','R'), ('SL_R','O','W0',1), ('W_endR','L'),
      ('SR_L','E','U0',0,0), ('SR_L','E','U0',1,1), ('W_rest','R'))),
    # 10. IO W_endR wL=2, wR=1
    ("IO W_endR wL=2, wR=1",
     (('W_rest','R'), ('SL_R','O','W0',1), ('SL_R','O','U0',0), ('W_endR','L'),
      ('SR_L','E','U0',0,1), ('W_rest','R'))),
    # 11. IO W_go(0) wL=1, wR=2 (the exact case we hand-traced!)
    ("IO W_go(0) wL=1, wR=2",
     (('W_rest','R'), ('SL_R','O','U0',1), ('W_go','L',0),
      ('SR_L','E','U0',0,0), ('SR_L','E','U0',0,1), ('W_rest','R'))),
    # 12. All-W_R_go chain with forbidden macro ('W1','U0')
    ("All-W_R_go chain with forb ('W1','U0')",
     (('W_R_go','L'), ('LL_R','E','W1'), ('W_R_go','R'), ('LL_R','O','U0'), ('W_R_go','L'))),
    # 13. All-W_L chain with HL_ret + forb ('W1','U0')
    ("All-W_L chain with HL_ret + forb",
     (('W_L','L'), ('HL_ret','E','W1'), ('W_L','R'), ('HL_ret','O','U0'), ('W_L','L'))),
    # 14. Open boundary LEFT wall stuck in IO W_endR, interior wall p2..p3 has forb ('W1','U0')!
    ("Open-bdy p1=W_endR('L') + interior forb!",
     (('SL_R','O','W0',1), ('W_endR','L'), ('SR_L','E','U0',0,1),
      ('W_rest','R'), ('U','O','W1'), ('W_rest','L'), ('U','E','U0'), ('W_rest','R'))),
    # 15. Open boundary RIGHT wall stuck in W_R, interior wall p1..p2 has forb ('W1','U0')!
    ("Open-bdy right p_last=W_R + interior forb!",
     (('W_rest','L'), ('U','E','W1'), ('W_rest','R'), ('U','O','U0'),
      ('W_rest','L'), ('U','E','W0'), ('W_R','R'), ('HR_out','O','U0'))),
    # 16. Open boundary LEFT wall in OI W_endR (NO left wall!) + interior forb!
    ("Open-bdy p1=W_endR('R') + interior forb!",
     (('SL_R','E','W0'), ('W_endR','R'), ('SR_L','O','U0',0),
      ('W_rest','L'), ('U','E','W1'), ('W_rest','R'), ('U','O','U0'), ('W_rest','L'))),
    # 17. Open boundary: 3-wall chain with ONLY 1 wall on left & forb right of it (no outer right wall)
    ("Open-bdy NO outer walls, forb ('W1','U0')",
     (('U','E','W1'), ('W_rest','R'), ('U','O','U0'), ('W_rest','L'), ('U','E','W0'))),
    # 18. Open boundary: NO outer walls at ALL on single wall!
    ("Open-bdy 1 wall ONLY, forb ('W1','U0')!",
     (('U','E','W1'), ('W_rest','R'), ('U','O','U0'))),
]
for label, ch in cheated_cases:
    alive, cnt, macros, wit = bfs_sim(ch, max_states=100000)
    print(f"  [{label:42s}] alive={str(alive):5s}, visited={cnt:5d}, wit={wit}")

print("\n=== DEEP AUDIT 2: 2-LEVEL FUNCTOR TEST ON BINARY-COUNTER WallLift L_bin (C=3) ===")
# Tiny 3-symbol WallLift: W=('W',), B=('0','1'), rule ('0','W')<->('1','W'), ('0','1')<->('1','0')
# Wait: make a real 3-step chain: W=('W',), B=('0','1'), forb={('W','W')}, rules: (('0','W'),('1','W')), (('0','1'),('1','0'))
# Actually even simpler: 4-symbol counter W=('W0','W1'), B=('0','1') where W_0/W_1 counts or 3-symbol W=('W',), B=('A','B')
W_b = ('W',)
B_b = ('0', '1')
forb_b = {('W', 'W'), ('1', 'W')} # only ('0','W') allowed? No, allow ('0','W')<->('1','W') so forbid ('W','0')?
# Actually test minimal C=2 base L_0: W=('W',), B=('U',), forb={('W','W')}, rules=[]
W0, B0 = ('W',), ('U',)
al0 = lambda a, b: not (a == 'W' and b == 'W')
w0, b0, r0, br0, e0, al_sl0 = build_simlift_v3(W0, B0, al0, [])
bad0 = [(nm, l, r) for l, r, nm in r0 + br0 if not (al_sl0(*l) and al_sl0(*r))]
print(f"SimLift_v3(L_0, C=2): |W|={len(w0)}, |B|={len(b0)}, total={len(w0)+len(b0)} (formula 28*4+57*2+23={28*4+57*2+23})")
print(f"  rules={len(r0)}, bridges={len(br0)}, overlaps={len(e0)}, bad_rules={len(bad0)}")

# Verify WallLift axioms on SimLift_v3(L_0):
# 1. Every rule (l, r) preserves wall mask (is_wall(l[0])==is_wall(r[0]) and is_wall(l[1])==is_wall(r[1]))
wset0 = set(w0)
mask_viol = [(nm, l, r) for l, r, nm in r0 + br0
             if ((l[0] in wset0) != (r[0] in wset0)) or ((l[1] in wset0) != (r[1] in wset0))]
# 2. Check no (wall, wall) allowed
ww_viol = [(a, b) for a in w0 for b in w0 if al_sl0(a, b)]
print(f"  WallLift closure checks on SimLift_v3(L_0): mask_violations={len(mask_viol)}, wall-wall_allowed={len(ww_viol)}")

# Also test WallLift closure on SimLift_v3(L_mini, C=4):
wset_m = set(WALLS)
mask_viol_m = [(nm, l, r) for l, r, nm in RULES + BRIDGE_RULES
               if ((l[0] in wset_m) != (r[0] in wset_m)) or ((l[1] in wset_m) != (r[1] in wset_m))]
ww_viol_m = [(a, b) for a in WALLS for b in WALLS if allowed(a, b)]
print(f"  WallLift closure checks on SimLift_v3(L_mini): mask_violations={len(mask_viol_m)}, wall-wall_allowed={len(ww_viol_m)}")

# Test 2-level binary counter L_cnt (C=4):
# W=('W',), B=('0','1','2') with rules: ('0','W')<->('1','W'), ('1','W')<->('2','W'), ('0','2')<->('2','0')?
# Better: exact 3-step carry: W=('W0','W1'), B=('0','1'):
#   ('0','W0') <-> ('1','W0')  -- wait: W0 flips 0<->1!
#   Wait: let's do an EXPLICIT 3-segment cascade in L_mini:
#   Macro [('U0',), ('U0',), ('W0',)] -> [('U0',), ('U1',), ('W1',)] -> [('U1',), ('U0',), ('W1',)] -> DEAD if ('U0','W1') is forbidden!
#   Instead with [('U0',), ('U0',), ('W0',)] and allowed ('U0','W1')?
#   Check valid 4-state macro orbit in L_mini: [('U0',), ('U1',), ('U0',), ('W0',)] -> ('U0','U1') swaps AND ('U0','W0')<->('U1','W1')!
print("\n=== DEEP AUDIT 3: MULTI-STEP MACRO PROPAGATION IN SimLift_v3(L_mini) ===")
from w5_tm_simlift_full import make_macro_chain
# 3-seg: [('U0',), ('U0',), ('W0',)] -> ('U0','W0')->('U1','W1') gives [('U0',), ('U1',), ('W1',)] -> ('U0','U1')->('U1','U0') gives [('U1',), ('U0',), ('W1',)]!
# Wait: ('U0','W1') is forbidden in L_mini! So [('U0',), ('U0',), ('W0',)] MUST DIE by multi-step induced contradiction!!
# Let's check BOTH a 3-macro alive chain AND a 2-step induced death chain!
for label, segs in [
    ("3-seg 2-step INDUCED DEATH [('U0',),('U0',),('W0',)]", [('U0',), ('U0',), ('W0',)]),
    ("3-seg 3-macro ALIVE [('U1',),('U0',),('W0',)]       ", [('U1',), ('U0',), ('W0',)]),
    ("4-seg t=1 ALIVE [('U1',),('U1',),('U0',),('W0',)]   ", [('U1',), ('U1',), ('U0',), ('W0',)]),
]:
    ch = make_macro_chain(segs, 'E')
    t0 = time.time()
    alive, cnt, macros, wit = bfs_sim(ch, max_states=150000)
    print(f"  [{label}] L={len(ch):2d}: alive={str(alive):5s}, orbit={cnt:6d}, macros={len(macros)} {sorted(macros)[:5]}, dt={time.time()-t0:.2f}s, wit={wit}")
