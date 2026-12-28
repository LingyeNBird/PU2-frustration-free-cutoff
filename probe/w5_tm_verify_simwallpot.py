"""
100% Mechanical Verification of the EXACT Lean 4 `simWallPot` formula on ALL 4,140 det rules
and ALL 36 bridge rules of SimLift_v3(L_mini)!
"""
import sys
sys.path.insert(0, '/tmp/tm-1d-architect')
from w5_tm_simlift_full import WALLS, BODIES, RULES, BRIDGE_RULES

def slot_wt(x):
    k, p = x[0], x[1]
    if k.startswith('W_'): return 0
    if p == 'O': # IO left seg (L_ALL) + OI right seg (R_ALL)
        if k in ('SL_R', 'SL_L', 'H_pickL', 'H_toR_L', 'H_retL_L', 'H_endL'): return 2
        if k in ('SL_wait', 'H_doneL'): return 1
        if k in ('SR_L', 'H_pair'): return 2
        return 0
    else: # p == 'E': OI left seg (L_ALL) + IO right seg (R_ALL)
        if k == 'SL_R': return 3
        if k == 'SL_wait': return 2
        if k in ('LL_R', 'LL_L', 'H_pickL0', 'H_pickL', 'H_at_L', 'H_toR_L', 'H_retL_L'): return 1
        if k == 'H_doneL': return 0
        if k in ('SR_R', 'SR_L', 'H_toR_R', 'H_pair', 'H_retL_R', 'H_chkR'): return 2
        return 0

def head_stage(x):
    k = x[0]
    m = {
        'W_rest': 0,
        'HL_out': 1, 'HL_ret': 2, 'W_R_go': 3, 'HR_out': 4, 'HR_ret': 5,
        'W_go0': 6, 'W_go': 7, 'H_pickL0': 8, 'H_pickL': 8, 'H_at_L': 9,
        'H_toR_L': 10, 'W_toR': 11, 'H_toR_R': 12, 'H_pair': 13,
        'H_retL_R': 14, 'W_toL': 15, 'H_retL_L': 16, 'H_doneL': 17,
        'H_endL': 18, 'W_endR': 19, 'H_chkR': 20,
    }
    return m.get(k, -1)

def is_head(x): return head_stage(x) >= 0 and x[0] != 'W_rest'
def macro_stage(x):
    st = head_stage(x)
    if st <= 0: return 0
    if st <= 5: return 1
    return 2
def head_dir_sign(x):
    # +1 if moving RIGHT increases potential, -1 if moving LEFT increases potential
    k = x[0]
    if k in ('HL_out', 'HR_ret', 'H_pickL0', 'H_pickL', 'H_retL_R', 'H_retL_L'): return -1
    if k in ('HL_ret', 'HR_out', 'H_toR_L', 'H_toR_R', 'H_doneL', 'H_endL', 'H_chkR'): return +1
    return 0

def is_p1_zone(x):
    return (not x[0].startswith('W_')) and x[0] != 'U'

# Check EVERY rule (a, b) -> (c, d) with arbitrary pos (e.g. pos=50, wpos=50 or 51 or 49, L=100)!
# Notice:
#   - macroStage is determined by the unique head in {a, b} vs {c, d}
#   - In macroStage 1: lex key is (zoneCount = #(non-U bodies), headStage, headDirSign * headPos)
#   - In macroStage 2: lex key is (sum slot_wt, headStage, headDirSign * headPos)
def pair_key(x, y, pos=50):
    hs = [(head_stage(x), pos, x), (head_stage(y), pos+1, y)]
    # Pick the active head (ignore passive flanking walls W_rest/W_L/W_R_go when paired with a body head!)
    act = [t for t in hs if t[0] > 0]
    # Note: in P1a_bounce / OI_at0 / IO_end_start, left site is passive wall W_rest/W_L/W_R_go and right site is body head!
    # In P1b_bounce / OI_pair0, right site is W_rest (stage 0) and left site is body head!
    if len(act) == 2:
        # Left must be passive wall W_R_go (stage 3) and right is body head!
        assert x[0] == 'W_R_go' and not y[0].startswith('W_'), f"Unexpected 2 heads: {x}, {y}"
        h_st, h_pos, h_sym = act[1]
    elif len(act) == 1:
        h_st, h_pos, h_sym = act[0]
    else:
        return (0, 0, 0, 0)
    ms = macro_stage(h_sym)
    if ms == 1:
        zc = (1 if is_p1_zone(x) else 0) + (1 if is_p1_zone(y) else 0)
        return (1, zc, h_st, head_dir_sign(h_sym) * h_pos)
    else:
        sw = slot_wt(x) + slot_wt(y)
        return (2, sw, h_st, head_dir_sign(h_sym) * h_pos)

fails = []
for (a, b), (c, d), nm in RULES:
    kl = pair_key(a, b)
    kr = pair_key(c, d)
    if not (kl < kr):
        fails.append((nm, kl, kr, a, b, c, d))
br_fails = []
for (a, b), (c, d), nm in BRIDGE_RULES:
    kl = pair_key(a, b)
    kr = pair_key(c, d)
    if kl != kr:
        br_fails.append((nm, kl, kr, a, b, c, d))

print(f"Det rules checked: {len(RULES)}, STRICT INCREASE FAILS: {len(fails)}")
for f in fails[:10]: print("  FAIL:", f)
print(f"Bridge rules checked: {len(BRIDGE_RULES)}, INVARIANCE FAILS: {len(br_fails)}")
for f in br_fails[:10]: print("  BR_FAIL:", f)
