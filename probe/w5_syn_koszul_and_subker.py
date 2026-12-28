"""
Wave 5 Cross-Synthesizer Beat-1 Exact Koszul Hilbert-Polynomial Feasibility Audit (FIXED n>=2!)
Checks ALL candidate finite-dim Koszul polynomials H_A(t) for d=3, r=4 (and r=3, r=5, r=6)
against ALL formally verified PU2 constraints on BOTH A (finite-dim) and A^! (infinite-dim):
  On A (degree N, finite-dim):
    - g_k >= 1 for k <= N, g_k = 0 for k > N
    - g_{k+1} <= 3 * g_k for all k >= 0
    - k >= 1 and g_k == 1 => g_{k+1} == 0  (Wave 1 dim-1 plateau: 1,1 => infinite!)
    - k >= 1 and g_k == 2 => g_{k+1} <= 2, and if g_{k+1} == 2 then g_{k+2} == 0 (Wave 2 dim-2 2-step plateau!)
    - GS recurrence: 3 * g_{k+1} <= g_{k+2} + r * g_k for all k >= 0
  On A^! = 1 / H_A(-t) (infinite-dim, rank r^! = 9 - r):
    - d_n >= 1 for all n >= 0 (checked up to n=60)
    - d_{n+1} <= 3 * d_n for all n >= 0
    - n >= 1 and d_n == 1 => d_{n+1} == 1  (Wave 1 dim-1 monotonicity + infinite!)
    - n >= 1 and d_n == 2 => d_{n+1} <= 2  (Wave 2 NC Macaulay at dim 2!)
    - GS recurrence: 3 * d_{n+1} <= d_{n+2} + (9-r) * d_n for all n >= 0
"""

def check_koszul_poly(H, d=3, r=4, check_deg=60):
    r_dual = d*d - r
    N = len(H) - 1
    # Check A constraints (finite-dim of exact degree N)
    for k in range(N):
        g0 = H[k]
        g1 = H[k+1]
        g2 = H[k+2] if k+2 <= N else 0
        if g1 <= 0 or g1 > d * g0:
            return False, None
        if k >= 1 and g0 == 1:
            return False, None  # since g1 >= 1 and (1,1) => infinite!
        if k >= 1 and g0 == 2:
            if g1 > 2:
                return False, None
            if g1 == 2 and g2 > 0:
                return False, None  # (2,2,>=1) => infinite!
        if d * g1 > g2 + r * g0:
            return False, None
    # Also GS at k = N: 3 * 0 <= 0 + r * g_N (trivial)
    # Check k = N-1 handled above. Check A^! = 1 / H(-t):
    D = [1]
    for n in range(1, check_deg + 1):
        val = 0
        for k in range(1, min(n, N) + 1):
            val += (1 if (k % 2 == 1) else -1) * H[k] * D[n - k]
        if val <= 0:
            return False, None
        prev = D[-1]
        if val > d * prev:
            return False, None
        if n >= 2 and prev == 1 and val != 1:
            return False, None
        if n >= 2 and prev == 2 and val > 2:
            return False, None
        if n >= 2 and d * D[n-1] > val + r_dual * D[n-2]:
            return False, None
        D.append(val)
    return True, D[:12]

def search_koszul(r, max_deg=7):
    d = 3
    Kdim = 9 - r
    found = []
    def dfs(H, D):
        deg = len(H) - 1
        if deg >= 2:
            ok, D12 = check_koszul_poly(H, d, r, 60)
            if ok:
                found.append((tuple(H), tuple(D12)))
        if deg == max_deg:
            return
        g_prev = H[-1]
        g_prev2 = H[-2]
        if deg >= 1 and g_prev == 1:
            return  # cannot extend finite-dim after 1!
        lo = max(1, d * g_prev - r * g_prev2)
        if deg >= 1 and g_prev == 2:
            hi = 2
        else:
            hi = d * g_prev
        if deg >= 2 and g_prev2 == 2 and g_prev == 2:
            return  # (2,2,pos) => infinite!
        base = sum((1 if k % 2 == 1 else -1) * H[k] * D[deg + 1 - k] for k in range(1, deg + 1))
        sign = 1 if ((deg + 1) % 2 == 1) else -1
        d_prev = D[-1]
        d_prev2 = D[-2]
        d_lo = max(1, d * d_prev - Kdim * d_prev2) if deg >= 1 else 1
        if deg >= 1 and d_prev == 1:
            d_hi = 1
        elif deg >= 1 and d_prev == 2:
            d_hi = 2
        else:
            d_hi = d * d_prev
        if sign == 1:
            lo = max(lo, d_lo - base)
            hi = min(hi, d_hi - base)
        else:
            lo = max(lo, base - d_hi)
            hi = min(hi, base - d_lo)
        for g_next in range(lo, hi + 1):
            d_next = base + sign * g_next
            dfs(H + [g_next], D + [d_next])

    dfs([1, 3, Kdim], [1, 3, r])
    by_deg = {}
    for H, D in found:
        by_deg.setdefault(len(H) - 1, []).append((H, D))
    print(f"\n=== d=3, r={r} (dim K={Kdim}), max_deg={max_deg}: {len(found)} feasible Koszul polys ===")
    for deg in sorted(by_deg):
        ex = by_deg[deg][:5]
        print(f"  deg={deg} (cutoff={deg+1}): {len(by_deg[deg])} polys; e.g. {[(list(h), list(d[:8])) for h, d in ex]}")

if __name__ == '__main__':
    for r, md in [(6, 6), (5, 6), (4, 8), (3, 7)]:
        search_koszul(r, md)
