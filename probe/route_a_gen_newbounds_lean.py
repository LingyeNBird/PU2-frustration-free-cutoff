#!/usr/bin/env python3
"""
Route A: Generate exact, self-checked Lean 4 certificate blocks for PU2/QutritNewBounds.lean:
  1. hQutritRank5Open (rank 5, dim K=4): FF at L=5 (graded int MPS), frustrated at L=6 (7-el GB).
  2. hQutritRank4Open (rank 4, dim K=5): FF at L=7 (graded int MPS), frustrated at L=8 (8-el GB).
  3. hQutritRank5Per  (rank 5, dim K=4): Open FF all L, Periodic FF L=2,3,4, frustrated at L=5
     (GB + 3 wrap-around dual certificates on B_5!).

Every single matrix identity, GB derivation identity, prefix step, and wrap-around dual
certificate is verified in Python using exact integers before emitting Lean code!
"""
from fractions import Fraction
from math import gcd
from functools import reduce
import json

def lcm(a, b): return a * b // gcd(a, b)
def lcm_list(xs): return reduce(lcm, xs, 1)

def q_rref(mat):
    M = [list(row) for row in mat]
    if not M:
        return [], []
    m, n = len(M), len(M[0])
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return M[:r], pivots

def compute_graded_mps(rels_int, L):
    """Build exact integer graded right-mult matrices M_0..M_{L-1} and surviving word of length L."""
    dims = [1, 3]
    M_right = [[[[Fraction(1 if j == c else 0) for j in range(3)]] for c in range(3)]]
    words = [[()], [(0,), (1,), (2,)]]
    for k in range(1, L):
        dk_1, dk = dims[k - 1], dims[k]
        rel_rows = []
        for r in rels_int:
            for u in range(dk_1):
                vec = [Fraction(0)] * (dk * 3)
                for a in range(3):
                    for b in range(3):
                        coeff = r[3 * a + b]
                        if coeff != 0:
                            for i in range(dk):
                                val = M_right[k - 1][a][u][i]
                                if val != 0:
                                    vec[i * 3 + b] += coeff * val
                if any(x != 0 for x in vec):
                    rel_rows.append(vec)
        R_rref, pivs = q_rref(rel_rows)
        piv_set = set(pivs)
        free_cols = [c for c in range(dk * 3) if c not in piv_set]
        dk1 = len(free_cols)
        dims.append(dk1)
        P = [[Fraction(0)] * dk1 for _ in range(dk * 3)]
        for j, fc in enumerate(free_cols):
            P[fc][j] = Fraction(1)
        for row_idx, pc in enumerate(pivs):
            for j, fc in enumerate(free_cols):
                P[pc][j] = -R_rref[row_idx][fc]
        Mk = [[P[i * 3 + c][:] for i in range(dk)] for c in range(3)]
        M_right.append(Mk)
        words.append([words[k][fc // 3] + (fc % 3,) for fc in free_cols])

    # Clear denominators per step k
    M_int = []
    for k in range(L):
        d = 1
        for c in range(3):
            for row in M_right[k][c]:
                for x in row:
                    d = lcm(d, x.denominator)
        M_int.append([[[int(x * d) for x in row] for row in M_right[k][c]] for c in range(3)])

    # Verify bond relations on M_int!
    for k in range(L - 1):
        dk = dims[k]
        dk1 = dims[k + 1]
        dk2 = dims[k + 2]
        for r in rels_int:
            for row_i in range(dk):
                for col_j in range(dk2):
                    s = 0
                    for a in range(3):
                        for b in range(3):
                            coeff = r[3 * a + b]
                            if coeff != 0:
                                for m in range(dk1):
                                    s += coeff * M_int[k][a][row_i][m] * M_int[k + 1][b][m][col_j]
                    assert s == 0, f"Bond relation failed at k={k}"

    # Verify nonzero evaluation on words[L][0] with e0 = [1], tau = [1, 0, ...]
    w0 = words[L][0]
    vec = [1]
    for k, ch in enumerate(w0):
        nxt = [0] * dims[k + 1]
        for i, v in enumerate(vec):
            for j in range(dims[k + 1]):
                nxt[j] += v * M_int[k][ch][i][j]
        vec = nxt
    assert vec[0] != 0, f"Witness word evaluated to 0!"
    return dims, M_int, w0, vec[0]

def compute_gb_certs(rels_int, max_deg, ord_weights):
    """
    Compute reduced NC GB with integer polynomials and exact integer derivation certificates
    matching `PU2.QutritCert` (`satisfiesPoly_of_cert` + `satisfiesPoly_of_scale`).
    Note: GB[0..r-1] are the EXACT input relations (converted to Poly3 with leading term first!),
    assuming the input relations already have distinct LMs under ord_weights!
    """
    def word_rank(w):
        r = 0
        for ch in w:
            r = r * 3 + ord_weights[ch]
        return r

    def lm_of(poly):
        return max(poly.keys(), key=lambda w: (len(w), word_rank(w)))

    def to_int_poly(poly_frac):
        """Scale rational poly to primitive integer poly with positive leading coeff."""
        poly_frac = {w: c for w, c in poly_frac.items() if c != 0}
        lm = lm_of(poly_frac)
        d = lcm_list([c.denominator for c in poly_frac.values()])
        p_int = {w: int(c * d) for w, c in poly_frac.items()}
        g = reduce(gcd, [abs(v) for v in p_int.values()])
        p_int = {w: v // g for w, v in p_int.items()}
        if p_int[lm] < 0:
            p_int = {w: -v for w, v in p_int.items()}
        # Return ordered list with LM first!
        ordered = [(p_int[lm], lm)] + [
            (p_int[w], w) for w in sorted(p_int.keys(), key=word_rank, reverse=True) if w != lm
        ]
        return p_int, ordered, lm

    # Start with input relations directly!
    gb = []  # (deg, p_frac_monic, p_int_dict, p_int_list, lm, cert_int_or_None)
    for r in rels_int:
        pf = {(a, b): Fraction(r[3 * a + b]) for a in range(3) for b in range(3) if r[3 * a + b] != 0}
        lm = lm_of(pf)
        lc = pf[lm]
        pf_monic = {w: c / lc for w, c in pf.items()}
        p_int, p_list, lm2 = to_int_poly(pf_monic)
        assert lm2 == lm
        gb.append((2, pf_monic, p_int, p_list, lm, None))

    # Check initial LMs are distinct!
    assert len(set(g[4] for g in gb)) == len(gb), f"Initial LMs not distinct: {[g[4] for g in gb]}"

    def reduce_with_trace(poly_frac, gb_list):
        p = dict(poly_frac)
        trace = []  # (coeff_frac, idx, left, right) in terms of gb[idx]'s p_int_dict!
        while p:
            best = None
            for w in sorted(p.keys(), key=lambda u: (len(u), word_rank(u)), reverse=True):
                hit = None
                for idx, (d, _, p_int, _, glm, _) in enumerate(gb_list):
                    if d <= len(w):
                        for pos in range(len(w) - d + 1):
                            if w[pos:pos + d] == glm:
                                hit = (idx, w[:pos], w[pos + d:])
                                break
                    if hit is not None:
                        break
                if hit is not None:
                    best = (w, p[w], hit)
                    break
            if best is None:
                break
            w, coeff, (idx, left, right) = best
            _, _, p_int, _, glm, _ = gb_list[idx]
            mult = coeff / Fraction(p_int[glm])
            trace.append((-mult, idx, left, right))
            for gw, gc in p_int.items():
                nw = left + gw + right
                nv = p.get(nw, Fraction(0)) - mult * Fraction(gc)
                if nv == 0:
                    p.pop(nw, None)
                else:
                    p[nw] = nv
        return p, trace

    for deg in range(3, max_deg + 1):
        changed = True
        while changed:
            changed = False
            n_gb = len(gb)
            for i in range(n_gb):
                di, _, pi_int, _, lmi, _ = gb[i]
                for j in range(n_gb):
                    dj, _, pj_int, _, lmj, _ = gb[j]
                    ov = di + dj - deg
                    if not (1 <= ov < min(di, dj)):
                        continue
                    if lmi[di - ov:] != lmj[:ov]:
                        continue
                    r_pad = lmj[ov:]
                    l_pad = lmi[:di - ov]
                    # S-poly using integer polys: lc_j * pi * r_pad - lc_i * l_pad * pj
                    lci = pi_int[lmi]
                    lcj = pj_int[lmj]
                    spoly = {}
                    for w, c in pi_int.items():
                        nw = w + r_pad
                        spoly[nw] = spoly.get(nw, Fraction(0)) + Fraction(lcj * c)
                    for w, c in pj_int.items():
                        nw = l_pad + w
                        spoly[nw] = spoly.get(nw, Fraction(0)) - Fraction(lci * c)
                    spoly = {w: c for w, c in spoly.items() if c != 0}
                    if not spoly:
                        continue
                    rem, trace = reduce_with_trace(spoly, gb)
                    if rem:
                        lm_new = lm_of(rem)
                        lc_new = rem[lm_new]
                        pf_monic = {w: c / lc_new for w, c in rem.items()}
                        p_int_new, p_list_new, _ = to_int_poly(pf_monic)
                        # Raw comb in terms of gb[k]'s p_int_dict gives `rem`:
                        raw_comb = [(Fraction(lcj), i, (), r_pad), (Fraction(-lci), j, l_pad, ())] + trace
                        # Scale raw_comb to integers!
                        # Note rem = (lc_new / p_int_new[lm_new]) * p_int_new
                        ratio = lc_new / Fraction(p_int_new[lm_new])
                        # Clear denominators of raw_comb and ratio!
                        den = lcm_list([c.denominator for (c, _, _, _) in raw_comb] + [ratio.denominator])
                        comb_int = [(int(c * den), idx, l, r) for (c, idx, l, r) in raw_comb if c != 0]
                        scale_int = int(ratio * den)
                        if scale_int < 0:
                            scale_int = -scale_int
                            comb_int = [(-c, idx, l, r) for (c, idx, l, r) in comb_int]
                        g_all = reduce(gcd, [abs(c) for (c, _, _, _) in comb_int] + [scale_int])
                        comb_int = [(c // g_all, idx, l, r) for (c, idx, l, r) in comb_int]
                        scale_int //= g_all

                        # Verify exact integer identity!
                        acc = {}
                        for c, idx, l, r in comb_int:
                            for gw, gc in gb[idx][2].items():
                                nw = l + gw + r
                                acc[nw] = acc.get(nw, 0) + c * gc
                        acc = {w: v for w, v in acc.items() if v != 0}
                        target = {w: scale_int * v for w, v in p_int_new.items()}
                        assert acc == target, f"GB cert mismatch at deg {deg}: {acc} != {target}"

                        gb.append((deg, pf_monic, p_int_new, p_list_new, lm_new, (scale_int, comb_int)))
                        changed = True
                        break
                if changed:
                    break

    lms = [g[4] for g in gb]
    B = [[()]]
    for k in range(max_deg):
        nxt = []
        for w in B[k]:
            for c in range(3):
                nw = w + (c,)
                if not any(nw[-len(lm):] == lm for lm in lms if len(lm) <= len(nw)):
                    nxt.append(nw)
        B.append(nxt)
    return gb, B

def compute_wrap_dual_certs(rels_int, gb, B, L, ord_weights):
    """
    For periodic frustration at length L:
    Express every normal word w in B[L] as an exact integer combination of:
      - open GB reductions (gb[idx] shifted to length L)
      - wrap-around relations rels_int[ridx] on (L-1, 0) with middle word u of length L-2!
    Uses exact Q linear solve on the reduced space B[L]!
    """
    def word_rank(w):
        r = 0
        for ch in w:
            r = r * 3 + ord_weights[ch]
        return r

    def reduce_word_trace(w):
        """Reduce single word w modulo gb, returning (rem_dict over B[L], open_comb_frac)."""
        p = {w: Fraction(1)}
        trace = []
        while True:
            best = None
            for u in sorted(p.keys(), key=word_rank, reverse=True):
                hit = None
                for idx, (d, _, p_int, _, glm, _) in enumerate(gb):
                    if d <= len(u):
                        for pos in range(len(u) - d + 1):
                            if u[pos:pos + d] == glm:
                                hit = (idx, u[:pos], u[pos + d:])
                                break
                    if hit is not None:
                        break
                if hit is not None:
                    best = (u, p[u], hit)
                    break
            if best is None:
                break
            u, coeff, (idx, left, right) = best
            _, _, p_int, _, glm, _ = gb[idx]
            mult = coeff / Fraction(p_int[glm])
            # Note: u - mult * left * p_int * right eliminates u!
            # So w = rem + sum (-trace) * gb  =>  rem - w = sum trace * gb
            trace.append((-mult, idx, left, right))
            for gw, gc in p_int.items():
                nw = left + gw + right
                nv = p.get(nw, Fraction(0)) - mult * Fraction(gc)
                if nv == 0:
                    p.pop(nw, None)
                else:
                    p[nw] = nv
        return p, trace

    basis = B[L]
    b_idx = {w: i for i, w in enumerate(basis)}
    nb = len(basis)

    # Enumerate wrap equations: for each ridx, each middle word u of length L-2 (from B[L-2] or all 3^{L-2})
    # Wrap poly for (ridx, u): sum_{a, b} rel[3a+b] * (b,) + u + (a,)
    # Reduce each wrap poly modulo gb to get a vector in Q^{nb} PLUS its open trace!
    wrap_vecs = []
    wrap_meta = []  # (ridx, u, open_trace_frac)
    # Use all words of length L-2 in B[L-2] first (actually all 3^{L-2} for L=5 is only 27!)
    from itertools import product
    for u in product(range(3), repeat=L - 2):
        for ridx, r in enumerate(rels_int):
            rem_tot = {}
            trace_tot = []
            for a in range(3):
                for b in range(3):
                    coeff = r[3 * a + b]
                    if coeff == 0:
                        continue
                    w = (b,) + u + (a,)
                    rem, tr = reduce_word_trace(w)
                    for rw, rv in rem.items():
                        rem_tot[rw] = rem_tot.get(rw, Fraction(0)) + Fraction(coeff) * rv
                    for c, idx, l, rg in tr:
                        trace_tot.append((Fraction(coeff) * c, idx, l, rg))
            vec = [rem_tot.get(bw, Fraction(0)) for bw in basis]
            if any(v != 0 for v in vec):
                wrap_vecs.append(vec)
                wrap_meta.append((ridx, u, trace_tot))

    # Select linearly independent subset of wrap_vecs spanning Q^{nb}!
    chosen = []
    M = []
    for k, v in enumerate(wrap_vecs):
        R, pivs = q_rref(M + [v])
        if len(pivs) > len(M):
            M.append(v)
            chosen.append(k)
            if len(M) == nb:
                break
    assert len(M) == nb, f"Wrap equations only spanned {len(M)}/{nb}!"

    # Solve M^T * alpha = e_i for each basis word i = 0..nb-1!
    # Put [M^T | I] into RREF!
    aug = [[M[j][i] for j in range(nb)] + [Fraction(1 if i == k else 0) for k in range(nb)] for i in range(nb)]
    R_aug, pivs = q_rref(aug)
    assert len(pivs) == nb

    certs = []
    for i, bw in enumerate(basis):
        # alpha[j] = R_aug[j][nb + i] satisfies sum_j alpha[j] * wrap_red[j] = bw!
        # Wait: wrap_raw[j] + open_trace[j] = wrap_red[j]
        # So sum_j alpha[j] * wrap_raw[j] + sum_j alpha[j] * open_trace[j] = bw!
        alphas = [R_aug[j][nb + i] for j in range(nb)]
        wcomb_f = []
        ocomb_f = []
        for j, a in enumerate(alphas):
            if a == 0:
                continue
            ridx, u, tr = wrap_meta[chosen[j]]
            wcomb_f.append((a, ridx, u))
            for c, idx, l, rg in tr:
                if c != 0:
                    ocomb_f.append((a * c, idx, l, rg))
        # Combine duplicate terms in ocomb_f
        oc_map = {}
        for c, idx, l, rg in ocomb_f:
            key = (idx, l, rg)
            oc_map[key] = oc_map.get(key, Fraction(0)) + c
        ocomb_f = [(v, idx, l, rg) for (idx, l, rg), v in oc_map.items() if v != 0]

        den = lcm_list([c.denominator for (c, _, _) in wcomb_f] + [c.denominator for (c, _, _, _) in ocomb_f])
        scale = int(den)
        wcomb_i = [(int(c * den), ridx, u) for (c, ridx, u) in wcomb_f]
        ocomb_i = [(int(c * den), idx, l, rg) for (c, idx, l, rg) in ocomb_f]
        g_all = reduce(gcd, [scale] + [abs(c) for (c, _, _) in wcomb_i] + [abs(c) for (c, _, _, _) in ocomb_i])
        scale //= g_all
        wcomb_i = [(c // g_all, ridx, u) for (c, ridx, u) in wcomb_i]
        ocomb_i = [(c // g_all, idx, l, rg) for (c, idx, l, rg) in ocomb_i]

        # Exact integer verification matching WordTrie.addWrapComb (WordTrie.addComb .empty)!
        acc = {}
        for c, idx, l, rg in ocomb_i:
            for gw, gc in gb[idx][2].items():
                nw = l + gw + rg
                acc[nw] = acc.get(nw, 0) + c * gc
        for c, ridx, u in wcomb_i:
            r = rels_int[ridx]
            for a in range(3):
                for b in range(3):
                    rc = r[3 * a + b]
                    if rc != 0:
                        nw = (b,) + u + (a,)
                        acc[nw] = acc.get(nw, 0) + c * rc
        acc = {w: v for w, v in acc.items() if v != 0}
        assert acc == {bw: scale}, f"Wrap dual cert mismatch for {bw}: {acc} != {scale}"
        certs.append((bw, scale, ocomb_i, wcomb_i))
    return certs

# ---------- Generate & Print All Three Certified Data Packages ----------

def fmt_list(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def fmt_poly(p_list):
    return "[" + ", ".join(f"({c}, {fmt_list(list(w))})" for c, w in p_list) + "]"
def fmt_comb(comb):
    return "[" + ", ".join(f"({c}, {idx}, {fmt_list(list(l))}, {fmt_list(list(r))})" for c, idx, l, r in comb) + "]"
def fmt_wcomb(wcomb):
    return "[" + ", ".join(f"({c}, {ridx}, {fmt_list(list(u))})" for c, ridx, u in wcomb) + "]"

# 1. Rank 5 Open L=6
r5_open_rels = [
    [1,0,0, 0,0,0, 0,0,0],   # xx
    [0,1,0, 0,0,0, 0,0,0],   # xy
    [0,0,1, 0,0,1, 0,0,0],   # xz + yz
    [0,0,0, 0,1,0,-1,0,0],   # yy - zx
    [0,0,0, 0,0,0, 0,0,1],   # zz
]
dims5, M5, w5, val5 = compute_graded_mps(r5_open_rels, 5)
gb5, B5 = compute_gb_certs(r5_open_rels, 6, (0, 2, 1))
assert len(B5[6]) == 0

# 2. Rank 4 Open L=8
r4_open_rels = [
    [1,0,0, 0,0,0, 0,0,0],   # xx
    [0,1,0, 0,1,0, 0,-1,0],  # xy + yy - zy
    [0,0,0, 0,0,1, 0,0,0],   # yz
    [0,0,0, 0,0,0, 1,0,1],   # zx + zz
]
dims4, M4, w4, val4 = compute_graded_mps(r4_open_rels, 7)
gb4, B4 = compute_gb_certs(r4_open_rels, 8, (0, 2, 1))
assert len(B4[8]) == 0

# 3. Rank 5 Periodic L=5
r5_per_rels = [
    [1,0,0, 0,0,0, 0,0,-1],  # xx - zz
    [0,0,0, 1,0,0, 0,0,0],   # yx
    [0,0,0, 0,1,0, 0,0,0],   # yy
    [0,0,0, 0,0,1, 0,0,1],   # yz + zz
    [0,0,0, 0,0,0, 0,1,0],   # zy
]
# Pick an ordering where input LMs are distinct:
# r0: (0,0) vs (2,2) -> with (0,1,2), LM=(2,2); r3: (1,2) vs (2,2) -> SAME LM (2,2)!
# With (2, 1, 0) (x > y > z): r0 LM=(0,0), r1 LM=(1,0), r2 LM=(1,1), r3 LM=(1,2), r4 LM=(2,1) -> ALL DISTINCT!!
gb5p, B5p = compute_gb_certs(r5_per_rels, 5, (2, 1, 0))
dual5p = compute_wrap_dual_certs(r5_per_rels, gb5p, B5p, 5, (2, 1, 0))

print("=== VERIFICATION PASSED FOR ALL THREE WITNESSES! ===")
print(f"Rank 5 Open: dims={dims5}, w5={w5} (val={val5}), |GB|={len(gb5)}, |B|={[len(b) for b in B5]}")
print(f"Rank 4 Open: dims={dims4}, w4={w4} (val={val4}), |GB|={len(gb4)}, |B|={[len(b) for b in B4]}")
print(f"Rank 5 Per : |GB|={len(gb5p)}, |B|={[len(b) for b in B5p]}, |dual5p|={len(dual5p)}")

# Dump clean Lean-ready snippets to stdout!
def dump_open_data(tag, dims, M_int, w, gb, B, ord_w):
    print(f"\n--- LEAN DATA: {tag} (ord={ord_w}) ---")
    print(f"dims = !{dims}")
    print(f"witness_word = {list(w)}")
    print("MData:")
    for k in range(len(M_int)):
        for c in range(3):
            print(f"  | ⟨{k}, _⟩, ⟨{c}, _⟩ => {M_int[k][c]}")
    print("GB:")
    for idx, (d, _, _, p_list, lm, cert) in enumerate(gb):
        print(f"  GB_{idx} (deg {d}): {fmt_poly(p_list)}")
        if cert is not None:
            sc, comb = cert
            print(f"    cert_{idx} (scale {sc}): {fmt_comb(comb)}")
    print("B:")
    for k, bk in enumerate(B):
        print(f"  | {k} => {[list(x) for x in bk]}")

dump_open_data("r5Open", dims5, M5, w5, gb5, B5, (0, 2, 1))
dump_open_data("r4Open", dims4, M4, w4, gb4, B4, (0, 2, 1))

print("\n--- LEAN DATA: r5Per (ord=(2, 1, 0)) ---")
print("GB:")
for idx, (d, _, _, p_list, lm, cert) in enumerate(gb5p):
    print(f"  GB_{idx} (deg {d}): {fmt_poly(p_list)}")
    if cert is not None:
        sc, comb = cert
        print(f"    cert_{idx} (scale {sc}): {fmt_comb(comb)}")
print("B:")
for k, bk in enumerate(B5p):
    print(f"  | {k} => {[list(x) for x in bk]}")
print("DualWrap:")
for i, (bw, sc, ocomb, wcomb) in enumerate(dual5p):
    print(f"  dual_{i} word={list(bw)} scale={sc}:")
    print(f"    open = {fmt_comb(ocomb)}")
    print(f"    wrap = {fmt_wcomb(wcomb)}")
