#!/usr/bin/env python3
"""
Wave-3 Probe 10 (FAST, <= 20s):
  1. Test our SHARED-VACUUM k-defect cyclotomic periodic construction on d = k + 2 states
     (specifically d = 4 with q1 = z5, q2 = z7 -> check L = 2..11;
      and d = 5 with q1 = z3, q2 = z5, q3 = z7 -> check L = 2..12)!
     If zero cross-defect mixing occurs, this gives L_min^{1D,2D,per}(d) >= p_d = Omega(d log d)
     for ALL d >= 3 (and d=4 >= 9, d=5 >= 11, d=6 >= 13, d=7 >= 17, ...)!
  2. Check exact NC Gröbner basis size & sparse MPS compactness of RELS_D4_R5_L20 (d=4, L=20),
     and also check if a smaller-max_dim d=4 witness at L=18, 19, 20 exists!
"""
import time
import numpy as np
from fractions import Fraction

t0 = time.time()

# ==================== 1. Shared-Vacuum d = 4 (2-defect) & d = 5 (3-defect) Cyclotomic Periodic ====================
print("=== 1. Testing Shared-Vacuum Multi-Defect Cyclotomic Periodic (d=4, d=5) ===", flush=True)

def eval_per_general_d(d, rels, p, max_L=12, max_dim=40):
    """Exact 1D open & periodic dims for arbitrary d over F_p."""
    inv = [0] * p; inv[1] = 1
    for i in range(2, p): inv[i] = (p - (p // i) * inv[p % i] % p) % p

    def rref(rows, ncols):
        if not rows: return np.zeros((0, ncols), dtype=np.int64), []
        M = (np.array(rows, dtype=np.int64) % p).copy()
        nrow = M.shape[0]; rk = 0; pivs = []
        for c in range(ncols):
            if rk >= nrow: break
            nz = np.nonzero(M[rk:, c])[0]
            if len(nz) == 0: continue
            f = rk + int(nz[0])
            if f != rk: M[[rk, f]] = M[[f, rk]]
            M[rk] = (M[rk] * inv[int(M[rk, c])]) % p
            cv = M[:, c].copy(); cv[rk] = 0
            rs = np.nonzero(cv)[0]
            if len(rs): M[rs] = (M[rs] - cv[rs, None] * M[rk][None, :]) % p
            pivs.append(c); rk += 1
        return M[:rk], pivs

    dims = [1, d]
    M_r = [[np.array([[1 if j == c else 0 for j in range(d)]], dtype=np.int64) for c in range(d)]]
    L_l = [[np.array([[1 if j == c else 0 for j in range(d)]], dtype=np.int64) for c in range(d)]]
    words = [[()], [(c,) for c in range(d)]]
    per_dims = []

    for k in range(1, max_L):
        dk1, dk = dims[k-1], dims[k]
        cols = dk * d
        rows = []
        for r in rels:
            for u in range(dk1):
                vec = np.zeros(cols, dtype=np.int64)
                for a, b, coeff in r:
                    cm = coeff % p
                    if cm == 0: continue
                    ma = M_r[k-1][a][u]
                    if np.any(ma):
                        vec[b::d] = (vec[b::d] + cm * ma) % p
                if np.any(vec): rows.append(vec)
        Rr, pivs = rref(rows, cols)
        pset = set(pivs)
        fcols = [c for c in range(cols) if c not in pset]
        dkn = len(fcols)
        dims.append(dkn)
        if dkn > max_dim:
            return dims, per_dims + [-1]
        P = np.zeros((cols, dkn), dtype=np.int64)
        for j, fc in enumerate(fcols): P[fc, j] = 1
        for ri, pc in enumerate(pivs):
            for j, fc in enumerate(fcols): P[pc, j] = (p - Rr[ri, fc]) % p
        M_r.append([P[c::d, :].copy() for c in range(d)])
        words.append([words[k][fc // d] + (fc % d,) for fc in fcols])

        Lk = []
        for b in range(d):
            mat_b = np.zeros((dk, dkn), dtype=np.int64)
            for j, w in enumerate(words[k]):
                vec = np.array([1], dtype=np.int64)
                for step, ch in enumerate((b,) + w):
                    vec = (vec @ M_r[step][ch]) % p
                mat_b[j] = vec
            Lk.append(mat_b)
        L_l.append(Lk)

        wrows = []
        for r in rels:
            for u in range(dk1):
                vec = np.zeros(dkn, dtype=np.int64)
                for a, b, coeff in r:
                    cm = coeff % p
                    if cm == 0: continue
                    lv = L_l[k-1][b][u]
                    if np.any(lv):
                        vec = (vec + cm * (lv @ M_r[k][a])) % p
                if np.any(vec): wrows.append(vec)
        _, wpivs = rref(wrows, dkn)
        per_dims.append(dkn - len(wpivs))
    return dims, per_dims

# Use p = 211 (has z3, z5, z7!)
p = 211
def prim_root(p):
    for g in range(2, p):
        if all(pow(g, (p - 1) // f, p) != 1 for f in [2, 3, 5, 7]):
            return g
g = prim_root(p)
z3 = pow(g, (p - 1) // 3, p)
z5 = pow(g, (p - 1) // 5, p)
z7 = pow(g, (p - 1) // 7, p)
print(f"F_{p}: z3={z3}, z5={z5}, z7={z7}", flush=True)

# d = 4 (2 defects: 2 with q1 = z5, 3 with q2 = z7!)
# Variant 1: shared 00, 11 with sum over defects!
#   r0: 2*00 + q1*02 + 20 + q2*03 + 30 = 0
#   r1: 00 + 11 + 20 + 30 = 0
#   12 - 21 = 0, 13 - 31 = 0, 22 = 23 = 32 = 33 = 0
# WAIT: also test Variant 2 (decouple 2 and 3 in 02/20 by adding 20 - q1*02? No, 2*00 + q1*02 + 20 = 0 vs 2*00 + q2*03 + 30 = 0!)
# Look at Variant 2 (each defect j gets its OWN 2*00 + q_j*0j + j0? No, subtracting gives q1*02 + 20 = q2*03 + 30!):
rels_d4_v1 = [
    [(0, 0, 2), (0, 2, z5), (2, 0, 1), (0, 3, z7), (3, 0, 1)],
    [(0, 0, 1), (1, 1, 1), (2, 0, 1), (3, 0, 1)],
    [(1, 2, 1), (2, 1, -1)],
    [(1, 3, 1), (3, 1, -1)],
    [(2, 2, 1)], [(2, 3, 1)], [(3, 2, 1)], [(3, 3, 1)],
]
od4, pd4 = eval_per_general_d(4, rels_d4_v1, p, max_L=11, max_dim=40)
print(f"d=4 shared-vac v1 (z5, z7): open={od4}", flush=True)
print(f"d=4 shared-vac v1 (z5, z7): per (L=2..11)={pd4}", flush=True)

# Wait: what if we ALSO forbid 02 - 03 mixing via (0,2) and (0,3) having separate equations?
# In v1, at L >= 4, check if (2,0,1,0) and (3,0,1,0) mix! What about Variant 2 where we add 00 + 11 + 20 + 30
# AND add q1*02 + 20 = q2*03 + 30? Wait: check v1 first!

# Also test d = 5 with (z3, z5, z7) -> should cover L = 2..10 and die at L = 11!
rels_d5_v1 = [
    [(0, 0, 2), (0, 2, z3), (2, 0, 1), (0, 3, z5), (3, 0, 1), (0, 4, z7), (4, 0, 1)],
    [(0, 0, 1), (1, 1, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1)],
    [(1, 2, 1), (2, 1, -1)],
    [(1, 3, 1), (3, 1, -1)],
    [(1, 4, 1), (4, 1, -1)],
    [(2, 2, 1)], [(2, 3, 1)], [(2, 4, 1)],
    [(3, 2, 1)], [(3, 3, 1)], [(3, 4, 1)],
    [(4, 2, 1)], [(4, 3, 1)], [(4, 4, 1)],
]
od5, pd5 = eval_per_general_d(5, rels_d5_v1, p, max_L=12, max_dim=45)
print(f"d=5 shared-vac v1 (z3, z5, z7): open={od5}", flush=True)
print(f"d=5 shared-vac v1 (z3, z5, z7): per (L=2..12)={pd5}", flush=True)

# ==================== 2. Check GB size & compactness of RELS_D4_R5_L20 (d=4, L=20) ====================
print("\n=== 2. Checking RELS_D4_R5_L20 (d=4, r=5, L=20) GB size mod 101 ===", flush=True)
RELS_D4_R5_L20 = [
    [(2, 2, 1), (2, 3, 2)],
    [(0, 2, -1), (1, 0, 1), (2, 3, -1), (3, 3, -3)],
    [(0, 0, 1), (0, 1, -1), (0, 2, -1), (1, 1, -1), (2, 1, -1), (2, 3, 1), (3, 0, 1)],
    [(3, 3, 1), (2, 3, -1)],
    [(0, 3, 3), (1, 3, 1), (3, 3, 1)],
]
# Quick GB size check mod 101 across several letter orderings!
from itertools import permutations
P2 = 101
INV2 = [0] * P2; INV2[1] = 1
for _i in range(2, P2): INV2[_i] = (P2 - (P2 // _i) * INV2[P2 % _i] % P2) % P2

def gb_size_mod_d4(rels, max_deg, ord_w):
    def wrk(w):
        r = 0
        for ch in w: r = r * 4 + ord_w[ch]
        return r
    def lm(poly): return max(poly.keys(), key=lambda w: (len(w), wrk(w)))
    def norm(poly):
        poly = {w: c % P2 for w, c in poly.items() if c % P2 != 0}
        if not poly: return None, None
        l = lm(poly); inv = INV2[poly[l]]
        return {w: (c * inv) % P2 for w, c in poly.items()}, l
    d2 = sorted([(a, b) for a in range(4) for b in range(4)], key=wrk, reverse=True)
    # RREF deg 2
    M = np.zeros((len(rels), 16), dtype=np.int64)
    for ri, r in enumerate(rels):
        for a, b, c in r: M[ri, d2.index((a, b))] = c % P2
    rk = 0
    for c in range(16):
        if rk >= len(rels): break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0: continue
        f = rk + int(nz[0])
        if f != rk: M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV2[int(M[rk, c])]) % P2
        for i in range(len(rels)):
            if i != rk and M[i, c]: M[i] = (M[i] - M[i, c] * M[rk]) % P2
        rk += 1
    gb = []
    for i in range(rk):
        poly = {d2[j]: int(M[i, j]) for j in range(16) if M[i, j]}
        pn, l = norm(poly)
        gb.append((2, pn, l))
    def red(poly):
        p = dict(poly)
        while p:
            best = None
            for w in sorted(p.keys(), key=lambda u: (len(u), wrk(u)), reverse=True):
                hit = None
                for idx, (d, gp, glm) in enumerate(gb):
                    if d <= len(w):
                        for pos in range(len(w) - d + 1):
                            if w[pos:pos+d] == glm:
                                hit = (idx, w[:pos], w[pos+d:]); break
                    if hit: break
                if hit: best = (w, p[w], hit); break
            if not best: break
            w, coeff, (idx, lft, rgt) = best
            _, gp, _ = gb[idx]
            for gw, gc in gp.items():
                nw = lft + gw + rgt
                nv = (p.get(nw, 0) - coeff * gc) % P2
                if nv == 0: p.pop(nw, None)
                else: p[nw] = nv
        return p
    for deg in range(3, max_deg + 1):
        changed = True
        while changed:
            changed = False; ng = len(gb)
            for i in range(ng):
                di, pi, lmi = gb[i]
                for j in range(ng):
                    dj, pj, lmj = gb[j]
                    ov = di + dj - deg
                    if not (1 <= ov < min(di, dj)): continue
                    if lmi[di - ov:] != lmj[:ov]: continue
                    rp = lmj[ov:]; lp = lmi[:di - ov]
                    sp_ = {}
                    for w, c in pi.items(): sp_[w + rp] = (sp_.get(w + rp, 0) + c) % P2
                    for w, c in pj.items(): sp_[lp + w] = (sp_.get(lp + w, 0) - c) % P2
                    sp_ = {w: c for w, c in sp_.items() if c}
                    rem = red(sp_)
                    if rem:
                        pn, ln = norm(rem)
                        gb.append((deg, pn, ln))
                        changed = True; break
                if changed: break
        if len(gb) > 120:
            return len(gb), -1
    lms = [g[2] for g in gb]
    B = [()]
    for k in range(max_deg):
        nxt = []
        for w in B:
            for c in range(4):
                nw = w + (c,)
                if not any(nw[-len(lm_):] == lm_ for lm_ in lms if len(lm_) <= len(nw)):
                    nxt.append(nw)
        B = nxt
    return len(gb), len(B)

for perm in [(0,1,2,3), (3,2,1,0), (0,2,1,3), (1,0,2,3), (2,0,1,3), (3,0,1,2)]:
    if time.time() - t0 > 22: break
    sz, b20 = gb_size_mod_d4(RELS_D4_R5_L20, 20, perm)
    print(f"  ord={perm}: |GB|={sz}, |B_20|={b20} ({time.time()-t0:.1f}s)", flush=True)

print(f"Total elapsed: {time.time()-t0:.2f}s", flush=True)
