#!/usr/bin/env python3
"""
Verification probe for TWO blockbuster universal PU2 constructions:
1. 1D Quantum Open EXPONENTIAL 2^{Omega(d)} purely binomial quadratic algebra:
   d(k) = 16k - 10 (or compressed), L_FF >= k * 2^k, L_frust <= k * 2^k + 4k!
2. 2D Classical Diagonal Open TOWER OF EXPONENTIALS (tetration) Ruler2D Lift + Halt:
   L_min^{diag, 2D, open}(d) >= tower(Omega(log d))!
"""

import time
from collections import deque


# ============================================================================
# PART 1: 1D EXPONENTIAL 2^{Omega(d)} PURELY BINOMIAL QUADRATIC ALGEBRA
# ============================================================================

def build_1d_exp_algebra(k):
    """
    Build the exact 1D purely binomial quadratic algebra for k-bit counter (k >= 2).
    States:
      ('C', r, b, c)  : normal cell, r in 0..k-1, b in 0..1, c in 0..1 (c=1 if r=0)
      ('G', r, b, c)  : gap-marked cell (same range)
      ('W', j, b, c)  : walking cell from index j (same range)
      ('P', t, b, c)  : prime/marked cell C'(t, b, c), t in 1..k-1, b in 0..1, c in 0..1
    """
    assert k >= 2
    states = []
    for tag in ('C', 'G', 'W'):
        for r in range(k):
            for b in (0, 1):
                for c in ((1,) if r == 0 else (0, 1)):
                    states.append((tag, r, b, c))
    for t in range(1, k):
        for b in (0, 1):
            for c in (0, 1):
                states.append(('P', t, b, c))
    idx = {s: i for i, s in enumerate(states)}
    d = len(states)

    def adj_normal(r1, b1, c1, r2, b2, c2):
        if r2 != (r1 + 1) % k:
            return False
        if r1 < k - 1:
            return c2 == (b1 & c1)
        else:
            # r1 == k - 1: forbid overflow (b1 == 1 and c1 == 1)
            return not (b1 == 1 and c1 == 1)

    rels = []
    forbidden_pairs = set()
    rewrite_edges = {}  # (u, v) -> (u', v')

    # Check all pairs (s1, s2) for forbidden bigrams
    for s1 in states:
        for s2 in states:
            t1, t2 = s1[0], s2[0]
            forb = False
            if t1 == 'C' and t2 == 'C':
                if not adj_normal(s1[1], s1[2], s1[3], s2[1], s2[2], s2[3]):
                    forb = True
            elif t1 == 'C' and t2 == 'G':
                if not adj_normal(s1[1], s1[2], s1[3], s2[1], s2[2], s2[3]):
                    forb = True
            elif t1 == 'C' and t2 in ('W', 'P'):
                forb = True
            elif t1 == 'G' and t2 in ('C', 'G'):
                forb = True
            elif t1 == 'G' and t2 == 'P':
                if s2[1] != 1:
                    forb = True
            elif t1 == 'G' and t2 == 'W':
                if not adj_normal(s1[1], s1[2], s1[3], s2[1], s2[2], s2[3]):
                    forb = True
            elif t1 == 'P' and t2 in ('C', 'G'):
                forb = True
            elif t1 == 'P' and t2 == 'P':
                if s2[1] != s1[1] + 1:
                    forb = True
            elif t1 == 'P' and t2 == 'W':
                # P(t, b, c) W(j, bj, cj) recovers r = (j + t) % k.
                # If r == 0, c must be 1!
                r_rec = (s2[1] + s1[1]) % k
                if r_rec == 0 and s1[3] != 1:
                    forb = True
            elif t1 == 'W' and t2 in ('W', 'P'):
                forb = True
            elif t1 == 'W' and t2 in ('C', 'G'):
                # If arriving at destination r2 == j: check b2 == b1 ^ c1!
                j, b1, c1 = s1[1], s1[2], s1[3]
                r2, b2, c2 = s2[1], s2[2], s2[3]
                if r2 == j and b2 != (b1 ^ c1):
                    forb = True

            if forb:
                u, v = idx[s1], idx[s2]
                forbidden_pairs.add((u, v))
                rels.append([(u, v, 1)])

    # Binomial rewrite rules:
    # (R1) C(r, br, cr) C(j, bj, cj) = G(r, br, cr) W(j, bj, cj) when adj_normal holds
    for s1 in states:
        if s1[0] != 'C':
            continue
        for s2 in states:
            if s2[0] != 'C':
                continue
            if adj_normal(s1[1], s1[2], s1[3], s2[1], s2[2], s2[3]):
                lhs = (idx[s1], idx[s2])
                g1 = ('G', s1[1], s1[2], s1[3])
                w2 = ('W', s2[1], s2[2], s2[3])
                rhs = (idx[g1], idx[w2])
                assert lhs not in forbidden_pairs and rhs not in forbidden_pairs
                rels.append([(lhs[0], lhs[1], 1), (rhs[0], rhs[1], -1)])
                rewrite_edges[lhs] = rhs
                rewrite_edges[rhs] = lhs

    # (R2) W(j, bj, cj) C(r, br, cr) = P((r - j) % k, br, cr) W(j, bj, cj) when r != j
    for s1 in states:
        if s1[0] != 'W':
            continue
        j, bj, cj = s1[1], s1[2], s1[3]
        for s2 in states:
            if s2[0] != 'C':
                continue
            r, br, cr = s2[1], s2[2], s2[3]
            if r == j:
                continue
            t = (r - j) % k
            lhs = (idx[s1], idx[s2])
            p1 = ('P', t, br, cr)
            rhs = (idx[p1], idx[s1])
            assert lhs not in forbidden_pairs and rhs not in forbidden_pairs
            rels.append([(lhs[0], lhs[1], 1), (rhs[0], rhs[1], -1)])
            rewrite_edges[lhs] = rhs
            rewrite_edges[rhs] = lhs

    return d, states, idx, rels, forbidden_pairs, rewrite_edges


def test_1d_k2_hilbert_and_rewriting():
    print("=== TEST 1: 1D Exponential Binomial Algebra (k=2, d=22) ===", flush=True)
    k = 2
    d, states, idx, rels, forb, redges = build_1d_exp_algebra(k)
    print(f"  k={k}: d={d}, #rels={len(rels)}, #forb={len(forb)}, #binom={len(rels)-len(forb)}", flush=True)

    # First check exact word-rewriting component of the valid counting word of length k * 2^k = 8!
    # Blocks for k=2: 00 (bits 0,0), 10 (bits 1,0), 01 (bits 0,1), 11 (bits 1,1)
    # Wait: LSB first!
    # m=0: (r=0,b=0,c=1), (r=1,b=0,c=0)
    # m=1: (r=0,b=1,c=1), (r=1,b=0,c=1)
    # m=2: (r=0,b=0,c=1), (r=1,b=1,c=0)
    # m=3: (r=0,b=1,c=1), (r=1,b=1,c=1)
    valid_word = []
    for m in range(2**k):
        carry = 1
        for r in range(k):
            b = (m >> r) & 1
            valid_word.append(idx[('C', r, b, carry)])
            carry = b & carry
    valid_word = tuple(valid_word)
    print(f"  Valid counting word length = {len(valid_word)} (expected {k * 2**k})", flush=True)

    # BFS over ALL equivalent words of valid_word! Check NONE hit a forbidden bigram!
    seen = {valid_word}
    q = deque([valid_word])
    hit_forb = False
    while q:
        w = q.popleft()
        for i in range(len(w) - 1):
            pair = (w[i], w[i + 1])
            if pair in forb:
                hit_forb = True
                print("  ERROR! Valid word reached forbidden bigram:", [states[x] for x in w], "at", i)
                break
            if pair in redges:
                a, b = redges[pair]
                w2 = w[:i] + (a, b) + w[i + 2:]
                if w2 not in seen:
                    seen.add(w2)
                    q.append(w2)
        if hit_forb:
            break
    print(f"  BFS of valid word (L={len(valid_word)}): |component|={len(seen)}, hit_forbidden={hit_forb}", flush=True)
    assert not hit_forb, "BUG: valid word hit forbidden bigram!"

    # Also test k=3 valid word of length 3 * 2^3 = 24 (sampled/full if small, or check invariant)!
    k3 = 3
    d3, states3, idx3, rels3, forb3, redges3 = build_1d_exp_algebra(k3)
    print(f"  k=3: d={d3}, #rels={len(rels3)}", flush=True)

    # Now compute EXACT Hilbert series of k=2 (d=22) up to L=16 via sparse RREF mod p!
    # Wait: since it's PURELY BINOMIAL, dim A_L is literally the number of connected components
    # of length-L words that avoid all forbidden bigrams!!
    # Let's compute dim A_L using sparse graded RREF over F_p (exact for binomial too!).
    p = 1000000007
    dims = [1, d]
    # Because d=22 and relations are purely monomial/binomial, let's do exact union-find on valid bigrams
    # or sparse graded RREF! Wait: let's check how many valid length-L words exist for k=2!
    # Even better: graded RREF works on quotient spaces of dimension dim_L!
    M_prev = [[[(a, 1)]] for a in range(d)]
    t0 = time.time()
    for L in range(2, 20):
        dim_l2, dim_l1 = dims[L - 2], dims[L - 1]
        n = dim_l1 * d
        if n == 0:
            dims.append(0)
            break
        if dim_l1 > 5000:
            print(f"  Stopping RREF at L={L}, dim_l1={dim_l1}")
            break
        piv = {}
        for u in range(dim_l2):
            for rel in rels:
                row = {}
                for a, b, c in rel:
                    cm = c % p
                    for i, val in M_prev[a][u]:
                        col = i * d + b
                        row[col] = (row.get(col, 0) + cm * val) % p
                row = {kk: vv for kk, vv in row.items() if vv != 0}
                while row:
                    pcol = min(row)
                    if pcol in piv:
                        f = row[pcol]
                        for c2, v2 in piv[pcol].items():
                            nv = (row.get(c2, 0) - f * v2) % p
                            if nv == 0:
                                row.pop(c2, None)
                            else:
                                row[c2] = nv
                    else:
                        inv = pow(row[pcol], p - 2, p)
                        piv[pcol] = {c2: (vv * inv) % p for c2, vv in row.items()}
                        break
        dim_l = n - len(piv)
        dims.append(dim_l)
        print(f"  k=2 (d=22) L={L:2d}: dim={dim_l:5d}  ({time.time()-t0:.2f}s)", flush=True)
        if dim_l == 0:
            print(f"  >>> EXACT CUTOFF FOR k=2 (d=22): L_cutoff = {L} (FF up to {L-1}, frustrated at {L})!! <<<", flush=True)
            break
        free_cols = [c for c in range(n) if c not in piv]
        free_idx = {c: ii for ii, c in enumerate(free_cols)}
        red = [None] * n
        for c in range(n - 1, -1, -1):
            if c not in piv:
                red[c] = [(free_idx[c], 1)]
            else:
                acc = {}
                for c2, v2 in piv[c].items():
                    if c2 == c:
                        continue
                    for j, vj in red[c2]:
                        acc[j] = (acc.get(j, 0) - v2 * vj) % p
                red[c] = [(j, v) for j, v in sorted(acc.items()) if v != 0]
        M_prev = [[red[i * d + b] for i in range(dim_l1)] for b in range(d)]


# ============================================================================
# PART 2: 2D TOWER-OF-EXPONENTIALS (RULER LIFT + HALT) VERIFICATION
# ============================================================================

class Ruler2D:
    def __init__(self, d, P, V, adjH, adjV, isActiveRow, isEndCol, tile):
        self.d = d
        self.P = P
        self.V = V
        self.adjH = adjH
        self.adjV = adjV
        self.isActiveRow = isActiveRow
        self.isEndCol = isEndCol
        self.tile = tile


def base_ruler(k):
    def adjH(a, b): return (a + 1) % k == b
    def adjV(a, b): return a == b
    def isActiveRow(a): return True
    def isEndCol(a): return a == k - 1
    def tile(r, c): return c % k
    return Ruler2D(k, k, 1, adjH, adjV, isActiveRow, isEndCol, tile)


def lift_ruler(R):
    """Wrap-around vertical counter + horizontal mark + transpose."""
    # State before transpose: (s, b, delta, mark) encoded as s*8 + b*4 + delta*2 + mark
    d_new = R.d * 8

    def dec(x):
        return x // 8, (x >> 2) & 1, (x >> 1) & 1, x & 1

    def enc(s, b, delta, mark):
        return s * 8 + b * 4 + delta * 2 + mark

    def valid(x):
        s, b, delta, mark = dec(x)
        return not (R.isActiveRow(s) and mark == 1 and b == 0)

    def raw_adjH(x1, x2):
        if not (valid(x1) and valid(x2)):
            return False
        s1, b1, d1, m1 = dec(x1)
        s2, b2, d2, m2 = dec(x2)
        if not R.adjH(s1, s2):
            return False
        if R.isActiveRow(s1) and R.isActiveRow(s2):
            if R.isEndCol(s1):
                if d2 != 1:
                    return False
                if m2 != (b1 & d1):
                    return False
            else:
                if d2 != (b1 & d1):
                    return False
                if m2 != m1:
                    return False
        return True

    def raw_adjV(x1, x2):
        if not (valid(x1) and valid(x2)):
            return False
        s1, b1, d1, m1 = dec(x1)
        s2, b2, d2, m2 = dec(x2)
        if not R.adjV(s1, s2):
            return False
        if R.isActiveRow(s1):
            if b2 != (b1 ^ d1):
                return False
        else:
            if b2 != b1:
                return False
        return True

    # Transpose: new (r, c) corresponds to old (c, r)!
    # New adjH = raw_adjV, new adjV = raw_adjH
    # New isActiveRow = old isEndCol (period V' = P)
    # New isEndCol = old (isActiveRow and mark == 1) (period P' = V * 2^P)
    P_new = R.V * (2 ** R.P)
    V_new = R.P

    def new_isActiveRow(x):
        s, b, delta, mark = dec(x)
        return R.isEndCol(s)

    def new_isEndCol(x):
        s, b, delta, mark = dec(x)
        return R.isActiveRow(s) and mark == 1

    def new_tile(r, c):
        # Old coordinates: r_old = c, c_old = r
        r_old, c_old = c, r
        s = R.tile(r_old, c_old)
        m = (r_old // R.V) % (2 ** R.P)
        bit_pos = c_old % R.P
        b = (m >> bit_pos) & 1
        # delta = 1 iff all bits < bit_pos of m are 1
        delta = 1 if (m & ((1 << bit_pos) - 1)) == ((1 << bit_pos) - 1) else 0
        mark = 1 if m == (2 ** R.P) - 1 else 0
        return enc(s, b, delta, mark)

    return Ruler2D(d_new, P_new, V_new, raw_adjV, raw_adjH, new_isActiveRow, new_isEndCol, new_tile)


def halt_counter(R):
    """Halting vertical counter on top of R: d' = 4 * R.d, FF at V * 2^P."""
    d_new = R.d * 4

    def dec(x):
        return x // 4, (x >> 1) & 1, x & 1

    def enc(s, b, delta):
        return s * 4 + b * 2 + delta

    def adjH(x1, x2):
        s1, b1, d1 = dec(x1)
        s2, b2, d2 = dec(x2)
        if not R.adjH(s1, s2):
            return False
        if R.isActiveRow(s1) and R.isActiveRow(s2):
            if R.isEndCol(s1):
                if d2 != 1:
                    return False
            else:
                if d2 != (b1 & d1):
                    return False
        return True

    def adjV(x1, x2):
        s1, b1, d1 = dec(x1)
        s2, b2, d2 = dec(x2)
        if not R.adjV(s1, s2):
            return False
        if R.isActiveRow(s1):
            if R.isEndCol(s1) and b1 == 1 and d1 == 1:
                return False  # FORBID OVERFLOW!
            if b2 != (b1 ^ d1):
                return False
        else:
            if b2 != b1:
                return False
        return True

    def tile(r, c):
        s = R.tile(r, c)
        m = r // R.V
        bit_pos = c % R.P
        b = (m >> bit_pos) & 1
        delta = 1 if (m & ((1 << bit_pos) - 1)) == ((1 << bit_pos) - 1) else 0
        return enc(s, b, delta)

    return d_new, adjH, adjV, tile


def check_2d_tiling(L, adjH, adjV, tile):
    for r in range(L):
        for c in range(L - 1):
            if not adjH(tile(r, c), tile(r, c + 1)):
                return False, ("H", r, c)
    for r in range(L - 1):
        for c in range(L):
            if not adjV(tile(r, c), tile(r + 1, c)):
                return False, ("V", r, c)
    return True, None


def test_2d_tower():
    print("\n=== TEST 2: 2D Tower-of-Exponentials (Ruler2D Lift + Halt) ===", flush=True)
    R0 = base_ruler(2)
    print(f"  R0: d={R0.d}, P={R0.P}, V={R0.V}", flush=True)
    ok, err = check_2d_tiling(10, R0.adjH, R0.adjV, R0.tile)
    assert ok, f"R0 tile failed: {err}"

    # Halt on R0 -> d=8, L_FF = 4
    d0h, H0h, V0h, T0h = halt_counter(R0)
    ok, err = check_2d_tiling(4, H0h, V0h, T0h)
    assert ok, f"Halt(R0) failed at L=4: {err}"
    print(f"  Halt(R0): d={d0h}, verified valid tiling at L=4!", flush=True)

    # Lift R0 -> R1: d=16, P=4, V=2
    R1 = lift_ruler(R0)
    print(f"  R1: d={R1.d}, P={R1.P}, V={R1.V}", flush=True)
    ok, err = check_2d_tiling(16, R1.adjH, R1.adjV, R1.tile)
    assert ok, f"R1 tile failed: {err}"
    # Check isActiveRow and isEndCol on R1.tile!
    for r in range(16):
        for c in range(16):
            x = R1.tile(r, c)
            assert R1.isActiveRow(x) == (r % R1.V == R1.V - 1), f"R1 active mismatch at {r},{c}"
            assert R1.isEndCol(x) == (c % R1.P == R1.P - 1), f"R1 end mismatch at {r},{c}"
    print(f"  R1: canonical tiling + isActiveRow + isEndCol verified on 16x16!", flush=True)

    # Halt on R1 -> d=64, L_FF = 2 * 2^4 = 32!
    d1h, H1h, V1h, T1h = halt_counter(R1)
    ok, err = check_2d_tiling(32, H1h, V1h, T1h)
    assert ok, f"Halt(R1) failed at L=32: {err}"
    print(f"  Halt(R1): d={d1h}, verified valid tiling at L=32 = 2 * 2^4!", flush=True)

    # Lift R1 -> R2: d=128, P=32, V=4!
    R2 = lift_ruler(R1)
    print(f"  R2: d={R2.d}, P={R2.P}, V={R2.V} -> Halt(R2) has d={4*R2.d}, L_FF={R2.V * 2**R2.P:,}!", flush=True)
    ok, err = check_2d_tiling(64, R2.adjH, R2.adjV, R2.tile)
    assert ok, f"R2 tile failed: {err}"
    for r in range(64):
        for c in range(64):
            x = R2.tile(r, c)
            assert R2.isActiveRow(x) == (r % R2.V == R2.V - 1), f"R2 active mismatch at {r},{c}"
            assert R2.isEndCol(x) == (c % R2.P == R2.P - 1), f"R2 end mismatch at {r},{c}"
    print(f"  R2: canonical tiling + isActiveRow + isEndCol verified on 64x64!", flush=True)

    # Check Halt(R0) frustration at L=5 exhaustively (d=8, 5x5 grid)!
    # Use backtracking by rows (there are very few valid rows of length 5!)
    valid_rows = []
    def gen_row(row):
        if len(row) == 5:
            valid_rows.append(tuple(row))
            return
        for x in range(d0h):
            if not row or H0h(row[-1], x):
                row.append(x)
                gen_row(row)
                row.pop()
    gen_row([])
    print(f"  Halt(R0) valid rows of length 5: {len(valid_rows)}", flush=True)
    # Build row-to-row adjacency
    row_adj = [[] for _ in range(len(valid_rows))]
    for i, r1 in enumerate(valid_rows):
        for j, r2 in enumerate(valid_rows):
            if all(V0h(r1[c], r2[c]) for c in range(5)):
                row_adj[i].append(j)
    # Longest path in row_adj (DP / BFS)
    # Check if there is a path of length 4 edges (5 rows)!
    reach = set(range(len(valid_rows)))
    for step in range(1, 7):
        nxt = set()
        for u in reach:
            for v in row_adj[u]:
                nxt.add(v)
        print(f"    Halt(R0) width=5, height={step+1}: reachable end-rows = {len(nxt)}", flush=True)
        reach = nxt
        if not reach:
            break


if __name__ == "__main__":
    test_2d_tower()
    test_1d_k2_hilbert_and_rewriting()
