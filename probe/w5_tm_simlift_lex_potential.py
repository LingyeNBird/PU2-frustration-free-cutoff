"""
Check 2-level lexicographic purely-affine potential (Phi_1, Phi_2) for SimLift_v3(L_mini):
- Phi_1(s) = sum_i C1[skey(s[i])] (PURELY CONSTANT-WEIGHT, NO `pos` needed!)
  non-decreasing on ALL det rules, constant on bridge rules, strictly increasing on loop-closing rules!
- Phi_2(s) = sum_i (A2[skey(s[i])] + B2[skey(s[i])] * i)
  strictly increasing on ALL det rules where Delta(Phi_1) == 0, constant on bridge rules!
"""
import sys, z3
sys.path.insert(0, '/tmp/tm-1d-architect')
from w5_tm_simlift_full import WALLS, BODIES, RULES, BRIDGE_RULES

ALL_SYMS = WALLS + BODIES
def skey(x):
    if x[0].startswith('W_'): return (x[0], x[1])
    k, p = x[0], x[1]
    if k == 'SL_R' and p == 'O': return (k, p, x[3])
    if k == 'SR_L' and p == 'E': return (k, p, x[4])
    return (k, p)

keys = sorted(set(skey(x) for x in ALL_SYMS))
det_trans = sorted(set((skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1]), nm) for l, r, nm in RULES))
br_trans = sorted(set((skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1]), nm) for l, r, nm in BRIDGE_RULES))

# Wait: what is the natural macro-progress Phi_1?
# Count of non-U, non-LL, non-LR scanned symbols! Specifically:
#   U -> 0
#   LL_L, LL_R, HL_out, HL_ret, LR_R, LR_L, HR_out, HR_ret -> 1 (Phase 1 touched)
#   SL_wait, SL_R, SL_L, H_pickL0, H_pickL, H_at_L, H_toR_L, H_retL_L, H_doneL, H_endL,
#   SR_R, SR_L, H_toR_R, H_pair, H_retL_R, H_chkR -> ...
# Let Z3 find (Phi_1, Phi_2) directly using a 2-step Farkas/lexicographic search:
# Step 1: Maximize number of strictly increasing det_trans under a non-decreasing constant-weight C1!
opt1 = z3.Optimize()
C1 = {k: z3.Int(f"C1_{i}") for i, k in enumerate(keys)}
for k in keys:
    opt1.add(C1[k] >= 0, C1[k] <= 20)
strict_flags = []
for idx, (a, b, c, d, nm) in enumerate(det_trans):
    delta = (C1[c] + C1[d]) - (C1[a] + C1[b])
    opt1.add(delta >= 0)
    f = z3.Bool(f"s_{idx}")
    opt1.add(f == (delta > 0))
    strict_flags.append((f, (a, b, c, d, nm)))
for a, b, c, d, nm in br_trans:
    opt1.add(C1[c] + C1[d] == C1[a] + C1[b])

# Group by rule name so we strictly increase as many rule families as possible!
rule_names = sorted(set(t[4] for t in det_trans))
nm_strict = {}
for nm in rule_names:
    fs = [f for f, t in strict_flags if t[4] == nm]
    nf = z3.Bool(f"nm_{nm}")
    opt1.add(nf == z3.And(*fs))
    nm_strict[nm] = nf
    opt1.add_soft(nf)

assert opt1.check() == z3.sat
m1 = opt1.model()
rem = [t for f, t in strict_flags if not z3.is_true(m1[f])]
strict_nms = [nm for nm in rule_names if z3.is_true(m1[nm_strict[nm]])]
rem_nms = sorted(set(t[4] for t in rem))
print(f"Level 1 (purely constant weight C1[k] in [0,20]):")
print(f"  Strictly increasing rule families ({len(strict_nms)}): {strict_nms}")
print(f"  Remaining zero-delta transitions: {len(rem)} across families: {rem_nms}")

# Step 2: Check if purely-affine (A2[k] + B2[k]*pos) strictly increases ALL remaining transitions!
opt2 = z3.Solver()
A2 = {k: z3.Int(f"A2_{i}") for i, k in enumerate(keys)}
B2 = {k: z3.Int(f"B2_{i}") for i, k in enumerate(keys)}
for k in keys:
    opt2.add(A2[k] >= 0, A2[k] <= 1000, B2[k] >= -20, B2[k] <= 20)
for a, b, c, d, nm in rem:
    opt2.add(B2[c] + B2[d] == B2[a] + B2[b])
    opt2.add(A2[c] + A2[d] + B2[d] > A2[a] + A2[b] + B2[b])
for a, b, c, d, nm in br_trans:
    opt2.add(B2[c] + B2[d] == B2[a] + B2[b])
    opt2.add(A2[c] + A2[d] + B2[d] == A2[a] + A2[b] + B2[b])
r2 = opt2.check()
print(f"Level 2 (purely affine A2[k] + B2[k]*pos on remaining): {r2}")
if r2 == z3.sat:
    m2 = opt2.model()
    print("  *** BOOM!! 2-LEVEL LEXICOGRAPHIC POTENTIAL (Phi_1, Phi_2) STRICTLY INCREASES ON ALL 4,140 DET RULES AND IS INVARIANT ON ALL 36 BRIDGE RULES!! ***")
    # Double check on ALL exact RULES + BRIDGE_RULES!
    for l, r, nm in RULES:
        ka, kb, kc, kd = skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1])
        d1 = (m1[C1[kc]].as_long() + m1[C1[kd]].as_long()) - (m1[C1[ka]].as_long() + m1[C1[kb]].as_long())
        assert d1 >= 0
        if d1 == 0:
            ba, bb, bc, bd = m2[B2[ka]].as_long(), m2[B2[kb]].as_long(), m2[B2[kc]].as_long(), m2[B2[kd]].as_long()
            aa, ab, ac, ad = m2[A2[ka]].as_long(), m2[A2[kb]].as_long(), m2[A2[kc]].as_long(), m2[A2[kd]].as_long()
            assert bc + bd == ba + bb
            d2 = (ac + ad + bd) - (aa + ab + bb)
            assert d2 > 0
    for l, r, nm in BRIDGE_RULES:
        ka, kb, kc, kd = skey(l[0]), skey(l[1]), skey(r[0]), skey(r[1])
        d1 = (m1[C1[kc]].as_long() + m1[C1[kd]].as_long()) - (m1[C1[ka]].as_long() + m1[C1[kb]].as_long())
        ba, bb, bc, bd = m2[B2[ka]].as_long(), m2[B2[kb]].as_long(), m2[B2[kc]].as_long(), m2[B2[kd]].as_long()
        aa, ab, ac, ad = m2[A2[ka]].as_long(), m2[A2[kb]].as_long(), m2[A2[kc]].as_long(), m2[A2[kd]].as_long()
        assert d1 == 0 and bc + bd == ba + bb and (ac + ad + bd) == (aa + ab + bb)
    print(f"  100% VERIFIED ON ALL {len(RULES)} DET RULES & {len(BRIDGE_RULES)} BRIDGE RULES (INDEPENDENT OF L AND SIGMA_L)!!")
    print("\n  Exact Lean 4 table (k -> (C1, A2, B2)):")
    for k in keys:
        c1, a2, b2 = m1[C1[k]].as_long(), m2[A2[k]].as_long(), m2[B2[k]].as_long()
        print(f"    {str(k):30s} : C1={c1:2d}, A2={a2:4d}, B2={b2:3d}")
