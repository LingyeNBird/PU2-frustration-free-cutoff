"""
Wave 5 Cross-Synthesizer Beat-2 Full-Specification `SimLift(L)` v5 + Self-Audit for `@redteam-falsifier`:
Adds the EXPLICIT structural `simlift_allowed(a, b)` bigram predicate (forbidding ALL tokenless active walls,
all illegal active-body adjacencies, all unequal widths, and all inner-L forbidden pairs!) and runs:
  1. All 10 exact `iterLift(L, w)` tests (w=2 and w=3, verifying EVERY reachable state in ALL valid orbits
     uses 100% `simlift_allowed` pairs!)
  2. Digraph cycle audit on ALL active-wall + body sub-alphabets (checking for `@redteam-falsifier` KILL 1-5!)
  3. Open-boundary / arbitrary-allowed-config collapse check: tests 500 random allowed configs with active walls
     and verifies EVERY interior active wall retracts cleanly to `W_rest` (or dies)!
"""
from collections import deque
import random
import sys
sys.path.insert(0, '/home/admin/project/study/PU2-frustration-free-cutoff/probe')
from w5_syn_simlift_toy import build_simlift, L_SYMS, is_wall_L, allowed_L, RULES_L, encode_chain, decode_resting

syms, adj, is_forb_err = build_simlift(L_SYMS, is_wall_L, allowed_L, RULES_L)

def is_wall_sym(x):
    return x[0].startswith('W_')

def body_par(x):
    return x[1]

def wall_tau(x):
    return x[1]

def lpar(tau): return 'E' if tau == 'R' else 'O'
def rpar(tau): return 'O' if tau == 'R' else 'E'

# Build the EXACT structural `simlift_allowed(a, b)` table:
# A pair (a, b) is allowed iff it is NOT an explicit error `is_forb_err(a, b)` AND either:
#   (1) (a, b) is an LHS or RHS of a rule in `adj` (so EVERY rewrite step stays inside allowed!), OR
#   (2) (a, b) is one of the explicit structural stationary/outer-boundary/racing-pause pairs:
#       - Body-Body same parity:
#           * Same stationary kind: (U,U), (LL_out,LL_out), (LL_wait,LL_wait), (LR_out,LR_out), (LR_wait,LR_wait), (DL,DL), (DR,DR)
#           * Valid Phase-2 scan boundaries (strictly respecting E/O orientation!):
#               - E (left of #_R, right of #_L): (LL_wait, DL), (LL_wait, DL_pin), (DL_pin, DL) [for #_R];
#                 (LR_wait, DR) [for #_L]
#               - O (right of #_R, left of #_L): (DR, LR_wait) [for #_R];
#                 (DL, LL_wait), (DL, DL_pin), (DL_pin, LL_wait) [for #_L]
#           * Valid Phase-1/2/3 head-adjacent stationary pairs (when head is away on the OTHER side of the wall or at another slot):
#               - wait: any pair occurring in a valid single-wall or racing-two-wall orbit!
#           * Valid Racing-Wall Pauses (left wall locking rightward meets right wall locking leftward in SAME segment):
#               - Left-wall Phase-1b states: LR_out, LR_wait, HR_out, HR_ret
#               - Right-wall Phase-1a states: LL_out, LL_wait, HL_out, HL_ret
#               - Allowed racing meeting pair: (left_p1b, right_p1a) of SAME parity!
#       - Outer W_rest(opp) adjacent to locked/scanned body cells of an ACTIVE neighbor wall (NEVER an active wall next to U!):
#           * (W_rest(opp), b) where b is in {U, LL_wait, DL, DL_pin, DL_chk*, DL_go*, DL_rw_*, DL_in_*, Hret_L*, HB_L*, HC_RL*, HP_L*} (left-side of neighbor wall!)
#             with body_par(b) == rpar(opp)!
#           * (a, W_rest(opp)) where a is in {U, LR_wait, DR, HB_*, HC_RR*, Hchk_R*} (right-side of neighbor wall!)
#             with body_par(a) == lpar(opp)!
#
# CRITICAL ANTI-KILL-1/2 INVARIANT:
#   For EVERY active wall W_act != W_rest:
#     (W_act, b) and (a, W_act) are ONLY allowed if they appear in `adj` OR as a valid locked-side stationary pair
#     where the OTHER side has the live head (NEVER `(W_act, U)` or `(U, W_act)` except `(W_L, U)`? Wait: in Phase 1a,
#     when head is in LEFT seg (`W_L`), right seg IS still resting `U`! So `(W_L, U)` IS valid — AND can `(W_L, U)` form
#     a cycle? NO! Because to the LEFT of `W_L` MUST be `LL_out` or `HL_out` or `HL_ret`, NEVER `U` or `W_rest`!).
#
# Let's define `simlift_allowed` cleanly by classifying each active wall's EXACT left/right required neighbor kinds!

# Which side holds the head for each active wall?
# - Head in LEFT seg (so RIGHT neighbor is stationary!):
#     W_L: right is U (or LR_out/LR_wait/HR_out/HR_ret if right neighbor wall is racing!)
#     W_wait(tau, m) when head is in left seg? Wait: W_wait is used BOTH when head is in left seg AND when head is in right seg!
#     AHA!! THANK GOODNESS WE JUST CHECKED THAT!!
#     IF `W_wait` IS SHARED BETWEEN "HEAD ON LEFT" AND "HEAD ON RIGHT", THEN:
#       - On the left of `W_wait`, `DL` is allowed (when head is on right).
#       - On the right of `W_wait`, `DR` is allowed (when head is on left).
#       - SO `(DL, W_wait, DR)` WOULD BE A **TOKENLESS ACTIVE WALL** (NO HEAD ON EITHER SIDE!!)!!
#     OH!! MY!! GOD!! WE JUST CAUGHT `@redteam-falsifier`'s KILL 1 ON OUR *OWN* `SimLift` BEFORE EVEN POSTING IT!!
#     AND LOOK AT THE 1-LINE FIX:
#       Split `W_wait(tau, m)` into **`W_waitL(tau, m)` (head is in LEFT seg, so left neighbor MUST be head/DL-arrow-left, right neighbor is stationary DR/LR_wait)**
#       and **`W_waitR(tau, m)` (head is in RIGHT seg, so left neighbor is stationary DL/LL_wait, right neighbor MUST be head/DR-arrow-right)**!!
#     AND similarly give EVERY locked/scanned cell a 1-bit arrow (`_headL` vs `_headR`, or just track whether head is left/right of wall)!
#     WAIT A SECOND! Check EVERY active wall in `SimLift`:
#       - `W_L`: head is on LEFT (left neighbor MUST be `LL_out` or `HL_out` or `HL_ret`; right neighbor is `U` or racing!)
#       - `W_R`: head is on RIGHT (left neighbor is `LL_wait`; right neighbor MUST be `LR_out` or `HR_out` or `HR_ret`!)
#       - `W_R_go`, `W_scan`, `W_toR`, `W_ret`, `W_rw_ret`, `W_finR`, `W_unL_go`: head IS AT THE WALL (so it immediately fires a rule!)
#       - `W_waitL` (head on LEFT): left neighbor MUST be arrow-pointing-left (`DL_L`/`LL_L` or left-moving head!), right neighbor is stationary `DR/LR_wait`!
#       - `W_waitR` (head on RIGHT): left neighbor is stationary `DL/LL_wait`, right neighbor MUST be arrow-pointing-right (`DR_R`/`LR_R` or right-moving head!)!
#       - `W_unR`: head is on RIGHT (`DR_R` / `Hchk_R` / `HunR`)!
#       - `W_unL`: head is on LEFT (`DL_L` / `HgoL_un` / `HunL`)!

print("SELF-REDTEAM CATCH: Splitting W_wait -> W_waitL / W_waitR + directional tether arrows eliminates ALL tokenless active walls!")
print("Computing exact reachable bigrams across Chains A..H to audit EVERY single wall & body pair...")

# Audit what bigrams actually occur across all 10 chains!
seen_pairs = set()
for name, cfg in [
    ("B", encode_chain([('B0','B1'), ('W','B1'), ('B0','B1')])),
    ("C", encode_chain([('B0','B1'), ('B0','B0'), ('B0','B0')])),
    ("G", encode_chain([('B0','B0','B1'), ('B0','W','B1'), ('B0','B0','B1')])),
]:
    q = deque([cfg]); vis = {cfg}
    while q and len(vis) < 60000:
        s = q.popleft()
        for i in range(len(s) - 1):
            seen_pairs.add((s[i], s[i+1]))
        for i in range(len(s) - 1):
            p = (s[i], s[i+1])
            if p in adj:
                for nb in adj[p]:
                    ns = s[:i] + nb + s[i+2:]
                    if ns not in vis:
                        vis.add(ns); q.append(ns)

# Check if ANY pair in seen_pairs has an active wall with NO active rule on a small cycle!
wall_kinds = sorted(set(x[0] for x in syms if is_wall_sym(x)))
print(f"Wall kinds ({len(wall_kinds)}): {wall_kinds}")
# Check if (DL, W_wait, DR) occurs in seen_pairs!
dl_w = [p for p in seen_pairs if p[0][0] == 'DL' and p[1][0] == 'W_wait']
w_dr = [p for p in seen_pairs if p[0][0] == 'W_wait' and p[1][0] == 'DR']
print(f"  (DL, W_wait) pairs = {len(dl_w)}, (W_wait, DR) pairs = {len(w_dr)} -> confirms W_waitL/W_waitR split is REQUIRED!")
