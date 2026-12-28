#!/usr/bin/env python3
"""
Wave-3 Probe 9 (ULTRA-FAST, <= 25s):
  A. Sweep ALL a in F_2311 on the 1D curve (a = b) of the 7-nnz Rank-3 L=11 family
     (xx + a*xz + a*zy = 0, yy = 0, xz + yx + zz = 0) up to max_L = 18!
     Also inspect the exact symbolic det(W_8), det(W_11), det(W_13) if needed!
  B. Compute the EXACT symbolic NC Gröbner basis (deg <= 4) of our Rank-4 Cyclotomic L=7
     family Variant A (2xx + q*xz + zx = 0, xx + yy + zx = 0, yz - zy = 0, zz = 0)
     valid for ALL q != 0, +-1 — giving a tiny universal Lean 4 proof for ALL odd L >= 5!
  C. Test 2D Same-Row Column Amplification specifically for D in {5, 6, 7, 8} (skipped by Probe 7!).
"""
import os
import time
import ctypes
import sympy as sp
import numpy as np

t0 = time.time()
WORKDIR = "/tmp/qutrit-2d-and-ranks"

# ==================== A. Rank-3 L=11 1D curve (a = b) over F_2311 ====================
print("=== A. Sweeping 7-nnz Rank-3 Curve (a = b) over F_2311 (maxL=18) ===", flush=True)
lib_cyc = ctypes.CDLL(os.path.join(WORKDIR, "cyc_per.so"))
open_out = (ctypes.c_int * 24)()
per_out = (ctypes.c_int * 24)()
p = 2311
distA = {}
hits_gt11 = []
for a in range(1, p):
    arr = [
        1, 0, a, 0, 0, 0, 0, a, 0,
        0, 0, 0, 0, 1, 0, 0, 0, 0,
        0, 0, 1, 1, 0, 0, 0, 0, 1,
    ]
    carr = (ctypes.c_int * 36)(*(arr + [0]*9))
    ret = lib_cyc.eval_per(carr, 3, p, 17, open_out, per_out)
    if ret < 0: continue
    death = 18
    for idx in range(16):
        if per_out[idx] == 0: death = idx + 2; break
    distA[death] = distA.get(death, 0) + 1
    if death >= 12:
        hits_gt11.append((death, a, [open_out[k] for k in range(18)], [per_out[k] for k in range(16)]))
print(f"  a=b curve dist={distA} (elapsed {time.time()-t0:.2f}s)", flush=True)
for d, a, od, pd in hits_gt11[:10]:
    print(f"  *** CURVE HIT death={d} at a={a} mod {p}: open={od[:14]} per={pd[:16]}", flush=True)

# Also check if a = b is the ONLY curve where L=8 survives! Check all (a, b) with a in 1..40, b in 1..40 mod 2311?
# Better: check a = 1..50, b = 1..50 mod 61!
print("\n  Checking ALL (a, b) in F_61^2 (60x60 = 3600 pairs) for 7-nnz Rank-3:", flush=True)
dist61 = {}
special61 = []
for a in range(1, 61):
    for b in range(1, 61):
        arr = [
            1, 0, a, 0, 0, 0, 0, b, 0,
            0, 0, 0, 0, 1, 0, 0, 0, 0,
            0, 0, 1, 1, 0, 0, 0, 0, 1,
        ]
        carr = (ctypes.c_int * 36)(*(arr + [0]*9))
        ret = lib_cyc.eval_per(carr, 3, 61, 16, open_out, per_out)
        if ret < 0: continue
        death = 17
        for idx in range(15):
            if per_out[idx] == 0: death = idx + 2; break
        dist61[death] = dist61.get(death, 0) + 1
        if death >= 11 and len(special61) < 12:
            special61.append((death, a, b, [per_out[k] for k in range(15)]))
print(f"  All (a, b) mod 61 dist={dist61}", flush=True)
for x in special61[:8]:
    print(f"    death={x[0]} (a={x[1]}, b={x[2]}) per={x[3]}", flush=True)


# ==================== B. Exact Symbolic GB of Rank-4 Variant A ====================
print("\n=== B. Exact Symbolic NC Gröbner Basis (deg <= 5) of Rank-4 Variant A ===", flush=True)
q = sp.Symbol('q')
# Relations:
#   r0: 2*00 + q*02 + 20 = 0
#   r1: 00 + 11 + 20 = 0
#   r2: 12 - 21 = 0
#   r3: 22 = 0
# Try letter orderings to get the SIMPLEST symbolic GB!
from itertools import permutations

def compute_sym_gb(rels_dict, max_deg, ord_w):
    def wrk(w):
        r = 0
        for ch in w: r = r * 3 + ord_w[ch]
        return r
    def lm(poly):
        return max(poly.keys(), key=lambda w: (len(w), wrk(w)))
    def norm(poly):
        poly = {w: sp.simplify(c) for w, c in poly.items() if sp.simplify(c) != 0}
        if not poly: return None, None
        l = lm(poly); lc = poly[l]
        return {w: sp.simplify(c / lc) for w, c in poly.items()}, l
    # RREF degree 2
    d2 = sorted([(a, b) for a in range(3) for b in range(3)], key=wrk, reverse=True)
    M = sp.Matrix([[r.get(w, 0) for w in d2] for r in rels_dict])
    Rr, _ = M.rref()
    gb = []
    for i in range(Rr.rows):
        poly = {d2[j]: sp.simplify(Rr[i, j]) for j in range(9) if Rr[i, j] != 0}
        if poly:
            p_n, l = norm(poly)
            gb.append((2, p_n, l))

    def reduce_poly(poly):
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
                nv = sp.simplify(p.get(nw, 0) - coeff * gc)
                if nv == 0: p.pop(nw, None)
                else: p[nw] = nv
        return p

    for deg in range(3, max_deg + 1):
        changed = True
        while changed:
            changed = False
            ng = len(gb)
            for i in range(ng):
                di, pi, lmi = gb[i]
                for j in range(ng):
                    dj, pj, lmj = gb[j]
                    ov = di + dj - deg
                    if not (1 <= ov < min(di, dj)): continue
                    if lmi[di - ov:] != lmj[:ov]: continue
                    r_pad = lmj[ov:]; l_pad = lmi[:di - ov]
                    spoly = {}
                    for w, c in pi.items(): spoly[w + r_pad] = sp.simplify(spoly.get(w + r_pad, 0) + c)
                    for w, c in pj.items(): spoly[l_pad + w] = sp.simplify(spoly.get(l_pad + w, 0) - c)
                    spoly = {w: c for w, c in spoly.items() if c != 0}
                    rem = reduce_poly(spoly)
                    if rem:
                        pn, ln = norm(rem)
                        gb.append((deg, pn, ln))
                        changed = True; break
                if changed: break
    lms = [g[2] for g in gb]
    B = [[()]]
    for k in range(max_deg):
        nxt = []
        for w in B[k]:
            for c in range(3):
                nw = w + (c,)
                if not any(nw[-len(lm_):] == lm_ for lm_ in lms if len(lm_) <= len(nw)):
                    nxt.append(nw)
        B.append(nxt)
    return gb, B

relsA = [
    {(0,0): 2, (0,2): q, (2,0): 1},
    {(0,0): 1, (1,1): 1, (2,0): 1},
    {(1,2): 1, (2,1): -1},
    {(2,2): 1},
]
best_gb = None
for perm in permutations([0, 1, 2]):
    gb, B = compute_sym_gb(relsA, 5, perm)
    lens = [len(b) for b in B]
    if lens == [1, 3, 5, 5, 4, 4]:
        if best_gb is None or len(gb) < len(best_gb[1]):
            best_gb = (perm, gb, B)
perm, gb, B = best_gb
print(f"  Best ordering {perm}: |GB| = {len(gb)}, |B_0..5| = {[len(b) for b in B]}", flush=True)
for idx, (d, pn, ln) in enumerate(gb):
    print(f"    GB[{idx}] (deg {d}, LM={ln}): {pn}", flush=True)
print(f"  B_4 = {B[4]}", flush=True)
print(f"  B_5 = {B[5]}", flush=True)


# ==================== C. 2D Same-Row Column Amplification for D in {5, 6, 7, 8} ONLY ====================
print("\n=== C. 2D Same-Row Column Amplification specifically for D in {5, 6, 7, 8} ===", flush=True)
lib2d = ctypes.CDLL(os.path.join(WORKDIR, "sa_2d_v2.so"))
P = 101
INV = [0] * P; INV[1] = 1
for _i in range(2, P): INV[_i] = (P - (P // _i) * INV[P % _i] % P) % P

def rref_mod(mat):
    if len(mat) == 0: return np.zeros((0, 0), dtype=np.int64), 0
    M = (np.array(mat, dtype=np.int64) % P).copy()
    nrow, ncol = M.shape; rk = 0
    for c in range(ncol):
        if rk >= nrow: break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0: continue
        f = rk + int(nz[0])
        if f != rk: M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV[int(M[rk, c])]) % P
        col_vals = M[:, c].copy(); col_vals[rk] = 0
        rows_to_elim = np.nonzero(col_vals)[0]
        if len(rows_to_elim) > 0:
            M[rows_to_elim] = (M[rows_to_elim] - col_vals[rows_to_elim, None] * M[rk][None, :]) % P
        rk += 1
    return M[:rk], rk

def nullspace_mod(mat):
    M = (np.array(mat, dtype=np.int64) % P).copy()
    nrow, ncol = M.shape; pivs = []; is_piv = [False] * ncol; rk = 0
    for c in range(ncol):
        if rk >= nrow: break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0: continue
        f = rk + int(nz[0])
        if f != rk: M[[rk, f]] = M[[f, rk]]
        M[rk] = (M[rk] * INV[int(M[rk, c])]) % P
        col_vals = M[:, c].copy(); col_vals[rk] = 0
        rows_to_elim = np.nonzero(col_vals)[0]
        if len(rows_to_elim) > 0:
            M[rows_to_elim] = (M[rows_to_elim] - col_vals[rows_to_elim, None] * M[rk][None, :]) % P
        pivs.append(c); is_piv[c] = True; rk += 1
    basis = []
    for c in range(ncol):
        if not is_piv[c]:
            v = np.zeros(ncol, dtype=np.int64); v[c] = 1
            for r_idx, pc in enumerate(pivs):
                if M[r_idx, c]: v[pc] = (P - M[r_idx, c]) % P
            basis.append(v)
    return np.array(basis, dtype=np.int64) if basis else np.zeros((0, ncol), dtype=np.int64)

def hilbert_open_fast(D, R_mat, maxL=12, max_dim=20):
    flat = (R_mat % P).astype(np.int32).ravel()
    dims = (ctypes.c_int * (maxL + 2))()
    res = lib2d.hilbert_open_D(D, len(R_mat), flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), maxL, max_dim, dims)
    return res, [dims[k] for k in range(maxL + 1)]

def ground_basis_1d(R_V, L):
    n = 3 ** L; rows = []
    for pos in range(L - 1):
        stride_hi = 3 ** (L - 2 - pos)
        for vec in R_V:
            for prefix in range(3 ** pos):
                for suffix in range(stride_hi):
                    row = np.zeros(n, dtype=np.int64)
                    base = prefix * (9 * stride_hi) + suffix
                    for a in range(3):
                        for b in range(3):
                            c = int(vec[a * 3 + b]) % P
                            if c: row[base + (a * 3 + b) * stride_hi] = c
                    rows.append(row)
    return nullspace_mod(np.array(rows, dtype=np.int64))

def same_row_slice_spaces(basis, L):
    D = basis.shape[0]; distinct = {}; per_row_rks = []
    for r in range(L):
        stride = 3 ** (L - 1 - r); maps = []
        for pre in range(3 ** r):
            for suf in range(stride):
                base = pre * (3 * stride) + suf
                M = np.zeros((3, D), dtype=np.int64)
                for a in range(3): M[a] = basis[:, base + a * stride]
                if np.any(M): maps.append(M.ravel())
        if not maps: per_row_rks.append(0); continue
        Mr, rk = rref_mod(np.array(maps, dtype=np.int64))
        per_row_rks.append(rk)
        key = tuple(Mr.ravel().tolist())
        if key not in distinct: distinct[key] = [Mr[k].reshape(3, D) for k in range(rk)]
    return list(distinct.values()), per_row_rks

def build_lifting_tensors(row_spaces, D):
    D2 = D * D; mats = []
    for S_list in row_spaces:
        for Si in S_list:
            for Sj in S_list:
                T = np.zeros((9, D2), dtype=np.int64)
                for a in range(3):
                    for b in range(3): T[3 * a + b] = np.outer(Si[a], Sj[b]).ravel() % P
                if np.any(T): mats.append(T.ravel())
    if not mats: return np.zeros((0, 9, D2), dtype=np.int32)
    M_red, rk = rref_mod(np.array(mats, dtype=np.int64))
    return M_red.reshape(rk, 9, D2).astype(np.int32)

rng = np.random.default_rng(202612272000)
good_hi = []
seen = set()
for trial in range(12000):
    if len(good_hi) >= 12 or time.time() - t0 > 18: break
    rkV = int(rng.choice([3, 4, 4]))
    R_V = np.zeros((rkV, 9), dtype=np.int64)
    for ri in range(rkV):
        nt = int(rng.integers(1, 4))
        for _ in range(nt): R_V[ri, int(rng.integers(0, 9))] = int(rng.choice([1, P - 1, 2, P - 2]))
    R_V, rk_act = rref_mod(R_V)
    if rk_act < 3 or rk_act > 5: continue
    key = tuple(R_V.ravel().tolist())
    if key in seen: continue
    seen.add(key)
    Lo, dims = hilbert_open_fast(3, R_V, maxL=10, max_dim=16)
    if Lo == -1 and 5 <= dims[10] <= 8 and dims[4] == dims[10]:
        D = dims[10]
        B4 = ground_basis_1d(R_V, 4); rs4, rks4 = same_row_slice_spaces(B4, 4)
        if len(rs4) <= 5 and max(rks4) <= D + 2:
            B5 = ground_basis_1d(R_V, 5); rs5, rks5 = same_row_slice_spaces(B5, 5)
            if len(rs4) == len(rs5) and max(rks4) == max(rks5):
                T_mats = build_lifting_tensors(rs5, D)
                if 1 <= len(T_mats) <= 120:
                    good_hi.append((D, len(T_mats), rks5, R_V, T_mats))
                    print(f"  [V D>=5] D={D} N_T={len(T_mats)} rks={rks5}", flush=True)

best_hi = 0
for D, N_T, rks5, R_V, T_mats in good_hi:
    if time.time() - t0 > 32: break
    seeds = np.eye(9, dtype=np.int32)
    for r_H in [1, 2, 3]:
        bL = ctypes.c_int(0); bRH = (ctypes.c_int * 36)(); bdims = (ctypes.c_int * 40)()
        brkeff = ctypes.c_int(0); bminrk = ctypes.c_int(0)
        lib2d.sa_search_2d_v2(
            D, N_T, T_mats.ctypes.data_as(ctypes.POINTER(ctypes.c_int)), r_H,
            9, seeds.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            80, 200, 28,
            ctypes.byref(bL), bRH, bdims, ctypes.byref(brkeff), ctypes.byref(bminrk)
        )
        if bL.value > best_hi: best_hi = bL.value
        if bL.value >= 5:
            print(f"  [D={D} N_T={N_T} rH={r_H}] best_L={bL.value} rk_eff={brkeff.value} min_rk={bminrk.value} dims={[bdims[k] for k in range(bL.value+1)]}", flush=True)
print(f"D=5..8 best_L={best_hi} (total elapsed {time.time()-t0:.1f}s)", flush=True)
