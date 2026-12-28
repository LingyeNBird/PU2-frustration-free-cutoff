#!/usr/bin/env python3
r"""
PU2 Wave 5 — Track B Reusable Counterexample Hunter (`w5_rt_r4_hunter.py`)
Owner: redteam-falsifier

Adversarial falsifier & counterexample hunter for conjectured universal lemmas and
upper bounds on d = 3, r = 4 (dim K = 5, dim R = 4) and d = 3, r = 3 (dim K = 6, dim R = 3).

Three systematic attack engines:
  Attack 1 (Targeted Finite-Field SA & Structured Hunt):
    Over F_3, F_5, F_7, F_11, F_29, maximize survival length L (open or periodic)
    or directly falsify ANY conjectured implication P(R) => Q(R) via sparse+dense SA.
  Attack 2 (Degenerate / Non-Koszul / Nilpotent / Singular Stress Battery):
    Tests EVERY conjectured universal lemma against a curated adversarial suite of
    boundary families:
      - Known extreme witnesses (hQutritRank4Open L=8, hQutritRank4Cyc(zeta_5) L=7 per,
        hQutritRank3Open L=14, hQutritRank3Per L=11)
      - Compression spaces (1x2 and 2x1 zero blocks -> P^1 curve in P(K) ∩ Sigma_{2,2})
      - Bounded-rank / Atkinson-Lloyd / Eisenbud-Harris singular determinantal cubics
      - Nilpotent / Jordan-block / fat-point Segre degenerations
      - Non-Koszul quadratic algebras (H_A(t) H_{A^!}(-t) != 1)
      - Cyclotomic complex-only families (C \ R phases: zeta_3, i, zeta_5, zeta_7, zeta_8)
      - Barely-infinite slow-decay & periodic-only-dying boundary families
  Attack 3 (Complex Homotopy / Singular-Value Continuation Attack):
    Lifts near-miss finite-field witnesses to Q/C and runs complex Grassmannian
    continuation (minimizing sigma_min of degree-L constraint matrices) to hunt for
    non-rational complex varieties (L=9+ open or L=8+ periodic or hypothesis-violators).
"""

import math
import random
import time
import numpy as np
from scipy.optimize import minimize


# ============================================================================
# 1. Exact F_p & Orthonormal-SVD C Graded Algebra Engines (Open, Periodic, Dual)
# ============================================================================

def nullspace_mod_with_free(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0:
        return np.eye(n, dtype=np.int64), list(range(n))
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r] = (A[r] * inv) % p
        col = A[:, c].copy()
        col[r] = 0
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            A[nz_rows] = (A[nz_rows] - np.outer(col[nz_rows], A[r])) % p
        pivs.append(c)
        r += 1
        if r == m:
            break
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    if not free:
        return np.zeros((0, n), dtype=np.int64), []
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs:
        B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B, free


def rank_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1:
            A[r] = (A[r] * inv) % p
        col = A[r + 1:, c]
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            A[r + 1 + nz_rows] = (A[r + 1 + nz_rows] - np.outer(col[nz_rows], A[r])) % p
        r += 1
        if r == m:
            break
    return r


def hilbert_open_mod(R, p, d=3, max_L=16, dim_cap=80):
    """Fast exact F_p open Hilbert sequence [g_2, g_3, ..., g_{max_L}] (with -1 if cap exceeded)."""
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    B, _ = nullspace_mod_with_free(R, p)
    R3 = R.reshape(r, d, d)
    g_prev, g_curr = d, B.shape[0]
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0:
            dims.append(0)
            continue
        if g_curr > dim_cap:
            dims.append(-1)
            break
        B3 = B.reshape(g_curr, g_prev, d)
        M = (np.einsum('txy,abx->btay', R3, B3) % p).reshape(g_prev * r, g_curr * d)
        B, _ = nullspace_mod_with_free(M, p)
        g_prev, g_curr = g_curr, B.shape[0]
        dims.append(g_curr)
    return tuple(dims)


def hilbert_open_and_per_mod(R, p, d=3, max_L=14, max_L_per=10, dim_cap=80):
    """Exact F_p open AND periodic Hilbert dims using O(1) free-column projection."""
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    B, free = nullspace_mod_with_free(R, p)
    g2 = B.shape[0]
    open_dims = [g2]
    if g2 == 0:
        per_dims = [0]
    else:
        W2 = np.einsum('tyx,gxy->tg', R3, B.reshape(g2, d, d)) % p
        per_dims = [g2 - rank_mod(W2, p)]

    g_prev, g_curr = d, g2
    C = B.reshape(g2, d, d)
    for L in range(3, max_L + 1):
        if g_curr == 0:
            open_dims.append(0)
            if L <= max_L_per:
                per_dims.append(0)
            continue
        if g_curr > dim_cap:
            open_dims.append(-1)
            break
        B3 = B.reshape(g_curr, g_prev, d)
        M = (np.einsum('txy,abx->btay', R3, B3) % p).reshape(g_prev * r, g_curr * d)
        B_next, free_next = nullspace_mod_with_free(M, p)
        g_next = B_next.shape[0]
        open_dims.append(g_next)
        if L <= max_L_per:
            if g_next == 0:
                per_dims.append(0)
            else:
                B_next3 = B_next.reshape(g_next, g_curr, d)
                T = np.einsum('gay,asb->gsby', B_next3, C) % p
                W = (np.einsum('tys,gsby->tbg', R3, T) % p).reshape(r * g_prev, g_next)
                per_dims.append(g_next - rank_mod(W, p))
                C = T.reshape(g_next, d, g_prev * d)[:, :, free].copy()
        g_prev, g_curr = g_curr, g_next
        B, free = B_next, free_next
    return tuple(open_dims), tuple(per_dims)


def svd_nullspace(M, tol=1e-9):
    M = np.asarray(M, dtype=np.complex128)
    m, n = M.shape
    if m == 0:
        return np.eye(n, dtype=np.complex128)
    _, s, Vh = np.linalg.svd(M, full_matrices=True)
    if s.size == 0:
        return np.eye(n, dtype=np.complex128)
    thr = max(tol, tol * float(s[0]) * max(m, n))
    rk = int(np.sum(s > thr))
    return Vh[rk:, :].conj().copy()


def svd_rank(M, tol=1e-9):
    M = np.asarray(M, dtype=np.complex128)
    if M.size == 0:
        return 0
    s = np.linalg.svd(M, compute_uv=False)
    if s.size == 0 or s[0] <= tol:
        return 0
    thr = max(tol, tol * float(s[0]) * max(M.shape))
    return int(np.sum(s > thr))


def hilbert_open_and_per_complex(R, d=3, max_L=14, max_L_per=10, dim_cap=80, tol=1e-9):
    R = np.asarray(R, dtype=np.complex128)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    B = svd_nullspace(R, tol=tol)
    g2 = B.shape[0]
    open_dims = [g2]
    if g2 == 0:
        per_dims = [0]
    else:
        W2 = np.einsum('tyx,gxy->tg', R3, B.reshape(g2, d, d))
        per_dims = [g2 - svd_rank(W2, tol=tol)]
    g_prev, g_curr = d, g2
    C = B.reshape(g2, d, d)
    for L in range(3, max_L + 1):
        if g_curr == 0:
            open_dims.append(0)
            if L <= max_L_per:
                per_dims.append(0)
            continue
        if g_curr > dim_cap:
            open_dims.append(-1)
            break
        B3 = B.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, B3).reshape(g_prev * r, g_curr * d)
        B_next = svd_nullspace(M, tol=tol)
        g_next = B_next.shape[0]
        open_dims.append(g_next)
        if L <= max_L_per:
            if g_next == 0:
                per_dims.append(0)
            else:
                B_next3 = B_next.reshape(g_next, g_curr, d)
                T = np.einsum('gay,asb->gsby', B_next3, C)
                W = np.einsum('tys,gsby->tbg', R3, T).reshape(r * g_prev, g_next)
                per_dims.append(g_next - svd_rank(W, tol=tol))
                C = np.einsum('gsby,dby->gsd', T, B3.conj())
        g_prev, g_curr = g_curr, g_next
        B = B_next
    return tuple(open_dims), tuple(per_dims)


def survival_length(dims, start_L=2):
    """Returns first L where dim == 0 (or None if survives entire computed range)."""
    for idx, val in enumerate(dims):
        if val == 0:
            return start_L + idx
    return None


# ============================================================================
# 2. Cross-Field Invariant Battery for d = 3, r = 4 (and r = 3)
# ============================================================================

def proj_points_mod(n, p):
    """All projective points in P^{n-1}(F_p) with leading 1."""
    pts = []
    def rec(prefix, lead_done):
        k = len(prefix)
        if k == n:
            if lead_done:
                pts.append(tuple(prefix))
            return
        if not lead_done:
            rec(prefix + [0], False)
            rec(prefix + [1], True)
        else:
            for v in range(p):
                rec(prefix + [v], True)
    rec([], False)
    return pts


def koszul_product_check(h_A, h_A_bang):
    """
    Checks H_A(t) * H_{A^!}(-t) == 1 up to min length.
    h_A, h_A_bang include degrees 0, 1, 2, ... (starting with [1, 3, ...]).
    Returns (is_koszul_up_to_N, first_fail_deg, discrepancy).
    """
    n = min(len(h_A), len(h_A_bang))
    for k in range(1, n):
        if h_A[k] < 0 or h_A_bang[k] < 0:
            return (True, None, 0)
        s = 0
        for i in range(k + 1):
            s += h_A[i] * ((-1) ** (k - i)) * h_A_bang[k - i]
        if s != 0:
            return (False, k, s)
    return (True, None, 0)


def analyze_specimen_mod(R, p, max_L=14, max_L_per=10, full_proj_scan=True):
    """
    Full cross-field invariant analyzer for d=3 over F_p:
      - Open & periodic Hilbert series + survival lengths L_die_open, L_die_per
      - Koszul dual A^! Hilbert series (R^! = K) + Koszulness test H_A(t)H_{A^!}(-t)=1
      - Segre rank-1 locus P(K) ∩ Sigma_{2,2}(F_p): exact point count, P^1 curves (dim ker >= 2),
        correspondence graph Gamma_2(h) fixed points, 2-cycles, any cycles, max path length
      - Matrix-space R ⊆ M_3(F_p): rank-1 / rank-2 / rank-3 matrix counts in P(R)
      - Left/right slice dimensions L_z, R_z & reflection symmetry check
    """
    R = np.asarray(R, dtype=np.int64) % p
    r = rank_mod(R, p)
    K, _ = nullspace_mod_with_free(R, p)
    dim_K = K.shape[0]
    open_dims, per_dims = hilbert_open_and_per_mod(R, p, d=3, max_L=max_L, max_L_per=max_L_per)
    L_die_open = survival_length(open_dims)
    L_die_per = survival_length(per_dims)

    # Koszul dual A^! has relations K (dim K), so (A^!)_2 has dim r!
    # Wait: dual relation R^! is orthogonal complement of R, i.e., K (row vectors of K)!
    # Be careful: for quadratic algebra A = T(V)/<R>, A^! = T(V*)/<R^perp> = T(V*)/<K>.
    # So dim (A^!)_L is computed by hilbert_open_mod(K, p)!
    dual_dims = hilbert_open_mod(K, p, d=3, max_L=min(10, max_L), dim_cap=80)
    h_A = (1, 3) + tuple(open_dims)
    h_bang = (1, 3) + tuple(dual_dims)
    kosz_ok, kosz_fail_deg, kosz_disc = koszul_product_check(h_A, h_bang)

    # Reflection symmetry check: S R S == R?
    perm = [0, 3, 6, 1, 4, 7, 2, 5, 8]
    R_swap = R[:, perm]
    is_ref_sym = (rank_mod(np.vstack([R, R_swap]), p) == r)

    # Slice dimensions dim L_z, dim R_z for z in F_3^3 (projective scan if p <= 13)
    R3 = R.reshape(R.shape[0], 3, 3)
    segre_info = {}
    R_rank_profile = {}
    if full_proj_scan and p <= 13:
        P2 = proj_points_mod(3, p)
        edges = {}
        segre_pts = 0
        left_curves = 0  # u with dim ker(R_u) >= 2 (gives {u} x P^1 in Segre)
        right_curves = 0
        fixed_pts = []
        min_Lu_rk, max_Lu_rk = 3, 0
        min_Rv_rk, max_Rv_rk = 3, 0
        for u in P2:
            uv = np.array(u, dtype=np.int64)
            # u ⊗ v in K <=> sum_a u_a R[t, a, b] v_b = 0  (matrix R_u of shape r x 3)
            R_u = np.einsum('a,tab->tb', uv, R3) % p
            ker_u, _ = nullspace_mod_with_free(R_u, p)
            rk_u = 3 - ker_u.shape[0]
            min_Lu_rk = min(min_Lu_rk, rk_u)
            max_Lu_rk = max(max_Lu_rk, rk_u)
            if ker_u.shape[0] == 1:
                v = ker_u[0]
                # normalize v projectively
                nz = np.nonzero(v)[0][0]
                v = tuple(((v * pow(int(v[nz]), p - 2, p)) % p).tolist())
                edges[u] = [v]
                segre_pts += 1
                if v == u:
                    fixed_pts.append(u)
            elif ker_u.shape[0] >= 2:
                left_curves += 1
                # Count all projective points in ker_u
                vlist = []
                for c in P2:
                    cv = np.array(c, dtype=np.int64)
                    if np.all((R_u @ cv) % p == 0):
                        vlist.append(c)
                        if c == u:
                            fixed_pts.append(u)
                edges[u] = vlist
                segre_pts += len(vlist)
            # Also right slice R_v: sum_b R[t, a, b] v_b
            R_v = np.einsum('b,tab->ta', uv, R3) % p
            ker_v, _ = nullspace_mod_with_free(R_v, p)
            rk_v = 3 - ker_v.shape[0]
            min_Rv_rk = min(min_Rv_rk, rk_v)
            max_Rv_rk = max(max_Rv_rk, rk_v)
            if ker_v.shape[0] >= 2:
                right_curves += 1

        # Cycle & longest path analysis on directed correspondence graph Gamma_2(h)
        has_2cycle = any(any(u in edges.get(v, ()) for v in vs) for u, vs in edges.items())
        # Detect any cycle via 3-color DFS & longest acyclic path
        color = {}
        has_cycle = False
        longest_path = 0
        memo_len = {}
        def dfs_cyc(u):
            nonlocal has_cycle
            color[u] = 1
            for v in edges.get(u, ()):
                c = color.get(v, 0)
                if c == 1:
                    has_cycle = True
                elif c == 0:
                    dfs_cyc(v)
            color[u] = 2
        for u in edges:
            if color.get(u, 0) == 0:
                dfs_cyc(u)
        if not has_cycle:
            def lp(u):
                if u in memo_len:
                    return memo_len[u]
                best = 0
                for v in edges.get(u, ()):
                    best = max(best, 1 + lp(v))
                memo_len[u] = best
                return best
            for u in edges:
                longest_path = max(longest_path, lp(u))
        else:
            longest_path = -1  # infinite (cycle!)

        segre_info = {
            "segre_F_p_pts": segre_pts,
            "left_P1_curves": left_curves,
            "right_P1_curves": right_curves,
            "fixed_pts_count": len(fixed_pts),
            "has_2cycle": has_2cycle,
            "has_cycle": has_cycle,
            "longest_path": longest_path,
            "min_max_Lu_rk": (min_Lu_rk, max_Lu_rk),
            "min_max_Rv_rk": (min_Rv_rk, max_Rv_rk),
        }

        # Rank profile of matrices in P(R) (only fast when p <= 7 for r=4)
        if r <= 4 and p <= 7:
            Pr = proj_points_mod(r, p)
            # Basis of R (first r independent rows)
            R_bas, _ = nullspace_mod_with_free(K, p)  # r x 9 exact basis of R
            rk_counts = {1: 0, 2: 0, 3: 0}
            for coeff in Pr:
                M = (np.array(coeff, dtype=np.int64) @ R_bas % p).reshape(3, 3)
                rk_m = rank_mod(M, p)
                if rk_m in rk_counts:
                    rk_counts[rk_m] += 1
            R_rank_profile = rk_counts

    return {
        "p": p, "r": r, "dim_K": dim_K,
        "open_dims": open_dims, "per_dims": per_dims,
        "L_die_open": L_die_open, "L_die_per": L_die_per,
        "dual_dims": dual_dims, "L_die_dual": survival_length(dual_dims),
        "koszul_ok": kosz_ok, "koszul_fail_deg": kosz_fail_deg, "koszul_disc": kosz_disc,
        "is_ref_sym": is_ref_sym,
        "segre": segre_info,
        "R_rank_profile": R_rank_profile,
    }


def analyze_specimen_complex(R, max_L=14, max_L_per=10, tol=1e-9):
    """Complex SVD invariant analyzer (open, periodic, Koszul dual, Koszul check, reflection sym)."""
    R = np.asarray(R, dtype=np.complex128)
    r = svd_rank(R, tol=tol)
    K = svd_nullspace(R, tol=tol)
    open_dims, per_dims = hilbert_open_and_per_complex(R, d=3, max_L=max_L, max_L_per=max_L_per, tol=tol)
    dual_dims, _ = hilbert_open_and_per_complex(K, d=3, max_L=min(10, max_L), max_L_per=2, tol=tol)
    kosz_ok, kosz_fail_deg, kosz_disc = koszul_product_check((1, 3) + open_dims, (1, 3) + dual_dims)
    perm = [0, 3, 6, 1, 4, 7, 2, 5, 8]
    is_ref_sym = (svd_rank(np.vstack([R, R[:, perm]]), tol=tol) == r)
    return {
        "r": r, "dim_K": K.shape[0],
        "open_dims": open_dims, "per_dims": per_dims,
        "L_die_open": survival_length(open_dims), "L_die_per": survival_length(per_dims),
        "dual_dims": dual_dims, "L_die_dual": survival_length(dual_dims),
        "koszul_ok": kosz_ok, "koszul_fail_deg": kosz_fail_deg, "koszul_disc": kosz_disc,
        "is_ref_sym": is_ref_sym,
    }


# ============================================================================
# 3. Attack 1: Targeted Finite-Field SA Counterexample Hunter
# ============================================================================

def hunt_counterexample_mod(predicate_fn, falsified_fn, score_fn,
                            r=4, primes=(3, 5, 7, 11), restarts=30, steps=400,
                            max_L=12, max_L_per=8, sparse_init=False,
                            seed=12345, time_budget_s=45.0, verbose=True):
    """
    Generic targeted SA hunter over Gr(r, 9)(F_p):
      - predicate_fn(R, p, info) -> bool: does R satisfy the conjecture's hypothesis P(R)?
      - falsified_fn(R, p, info) -> bool: does R VIOLATE the conjecture's conclusion Q(R)?
      - score_fn(R, p, info) -> float: higher = closer to breaking conjecture!
    Stops early if `max_hits` counterexamples are found or `time_budget_s` reached.
    """
    rng = random.Random(seed)
    t0 = time.time()
    hits = []
    best_overall = None

    for p in primes:
        if time.time() - t0 > time_budget_s:
            break
        for restart in range(restarts):
            if time.time() - t0 > time_budget_s:
                break
            # Initialize full-rank r x 9 matrix
            for _ in range(100):
                if sparse_init or (restart % 2 == 0):
                    R = np.zeros((r, 9), dtype=np.int64)
                    for i in range(r):
                        nnz = rng.choice([1, 2, 3])
                        for j in rng.sample(range(9), nnz):
                            R[i, j] = rng.choice([1, p - 1]) if p > 2 else 1
                else:
                    R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(r)], dtype=np.int64)
                if rank_mod(R, p) == r:
                    break
            else:
                continue

            info = analyze_specimen_mod(R, p, max_L=max_L, max_L_per=max_L_per, full_proj_scan=(p <= 7))
            sc = score_fn(R, p, info)
            if predicate_fn(R, p, info) and falsified_fn(R, p, info):
                hits.append({"p": p, "R": R.tolist(), "info": info})
                if verbose:
                    print(f"  [HIT!] p={p} open={info['open_dims']} per={info['per_dims']} L_open={info['L_die_open']} L_per={info['L_die_per']}", flush=True)
                if len(hits) >= 5:
                    return {"hits": hits, "best": best_overall, "elapsed_s": time.time() - t0}

            for step in range(steps):
                if step % 50 == 0 and time.time() - t0 > time_budget_s:
                    break
                R2 = R.copy()
                # Mix single-entry mutation, row-swap/combine, and sparse toggle
                mv = rng.random()
                if mv < 0.65:
                    i = rng.randrange(r)
                    j = rng.randrange(9)
                    R2[i, j] = rng.randrange(p)
                elif mv < 0.85:
                    i = rng.randrange(r)
                    j1, j2 = rng.sample(range(9), 2)
                    R2[i, j1] = rng.randrange(p)
                    R2[i, j2] = rng.randrange(p)
                else:
                    i1, i2 = rng.sample(range(r), 2)
                    c = rng.randrange(1, p)
                    R2[i1] = (R2[i1] + c * R2[i2]) % p
                if rank_mod(R2, p) < r:
                    continue
                info2 = analyze_specimen_mod(R2, p, max_L=max_L, max_L_per=max_L_per, full_proj_scan=(p <= 7))
                sc2 = score_fn(R2, p, info2)
                if predicate_fn(R2, p, info2) and falsified_fn(R2, p, info2):
                    hits.append({"p": p, "R": R2.tolist(), "info": info2})
                    if verbose:
                        print(f"  [HIT!] p={p} step={step} open={info2['open_dims']} per={info2['per_dims']} L_open={info2['L_die_open']} L_per={info2['L_die_per']}", flush=True)
                    if len(hits) >= 5:
                        return {"hits": hits, "best": best_overall, "elapsed_s": time.time() - t0}
                temp = max(0.05, 1.5 * (1.0 - step / steps))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, info, sc = R2, info2, sc2
                    if best_overall is None or sc > best_overall["score"]:
                        best_overall = {"score": sc, "p": p, "R": R.tolist(), "info": info}

    return {"hits": hits, "best": best_overall, "elapsed_s": time.time() - t0}


# ============================================================================
# 4. Attack 2: Curated Degenerate / Non-Koszul / Singular / Complex Stress Library
# ============================================================================

def build_stress_library():
    """
    Curated adversarial stress-test library for d=3, r=4 (plus key r=3 & r=5 controls).
    Every universal conjecture on d=3, r=4 MUST survive ALL specimens here!
    """
    lib = {}

    # 1. Verified hQutritRank4Open (L=8 open, dims=[5,6,6,5,3,1,0])
    # rel0: (0,0), rel1: (1,1)+(0,1)-(2,1), rel2: (1,2), rel3: (2,2)+(2,0)
    lib["r4_open_L8_lean"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1, 0,  0, 1, 0,  0,-1, 0],
        [0, 0, 0,  0, 0, 1,  0, 0, 0],
        [0, 0, 0,  0, 0, 0,  1, 0, 1],
    ], dtype=np.complex128)

    # 2. Exact Lean-verified hQutritRank4Cyc(zeta_5) (C \ R cyclotomic, L=7 periodic, infinite open!)
    # From PU2/Qutrit2DAndPeriodic.lean:
    #   2*v(0,0) + q*v(0,2) + v(2,0) = 0, v(0,0)+v(1,1)+v(2,0)=0, v(1,2)-v(2,1)=0, v(2,2)=0
    z5 = np.exp(2j * np.pi / 5)
    lib["r4_cyc_zeta5_lean"] = np.array([
        [2,  0, z5, 0, 0, 0,  1, 0, 0],
        [1,  0, 0,  0, 1, 0,  1, 0, 0],
        [0,  0, 0,  0, 0, 1,  0,-1, 0],
        [0,  0, 0,  0, 0, 0,  0, 0, 1],
    ], dtype=np.complex128)

    # 3. Compression-space 1x2 zero block (forces {e_0} x span{e_1,e_2} = P^1 curve in Segre!)
    # All 4 matrices in R have row 0 col 1 = 0 and row 0 col 2 = 0 (indices 1, 2 zero)
    lib["r4_compression_1x2_curve"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 0, 0,  1, 0, 0,  0, 0, 1],
        [0, 0, 0,  0, 1, 0,  1, 0, 0],
        [0, 0, 0,  0, 0, 1,  0, 1, 0],
    ], dtype=np.complex128)

    # 4. Bounded-rank-2 matrix space R (so_3(C) + rank-1 matrix -> singular det(R)=0 cubic!)
    # so_3: (01-10), (02-20), (12-21) + E_{00}
    lib["r4_so3_plus_rank1"] = np.array([
        [0, 1, 0, -1, 0, 0,  0, 0, 0],
        [0, 0, 1,  0, 0, 0, -1, 0, 0],
        [0, 0, 0,  0, 0, 1,  0,-1, 0],
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
    ], dtype=np.complex128)

    # 5. Strictly-bounded-rank-2 Atkinson-Lloyd 3x2 block (every matrix in R has col 2 == 0, det == 0 identically!)
    lib["r4_det_identically_zero_col2"] = np.array([
        [1, 0, 0,  0, 1, 0,  0, 0, 0],
        [0, 1, 0,  0, 0, 0,  1, 0, 0],
        [0, 0, 0,  1, 0, 0,  0, 1, 0],
        [1, 1, 0, -1, 0, 0,  0, 1, 0],
    ], dtype=np.complex128)

    # 6. Non-Koszul quadratic algebra (d=3, r=4): classic Roos / Piontkovski non-Koszul!
    # Relations: x^2, y^2, xy + yx, xz - zy (Wait: check Koszulness explicitly!)
    # Classic non-Koszul (d=3, r=4): x^2, xy, yx - xz, y^2 - zx (or x^2, y^2, xy + yz, xz + zy)
    lib["r4_non_koszul_A"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],  # xx
        [0, 1, 0,  0, 0, 0,  0, 0, 0],  # xy
        [0, 0, 1, -1, 0, 0,  0, 0, 0],  # xz - yx
        [0, 0, 0,  0, 1, 0, -1, 0, 0],  # yy - zx
    ], dtype=np.complex128)

    lib["r4_non_koszul_B"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],  # xx
        [0, 0, 0,  0, 1, 0,  0, 0, 0],  # yy
        [0, 1, 0,  0, 0, 1,  0, 0, 0],  # xy + yz
        [0, 0, 1,  0, 0, 0,  0, 1, 0],  # xz + zy
    ], dtype=np.complex128)

    # 7. Nilpotent / Jordan-block / Fat-point Segre degeneration (all relations upper-triangular/nilpotent)
    lib["r4_nilpotent_jordan"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],  # xx
        [0, 1, 0,  1, 0, 0,  0, 0, 0],  # xy + yx
        [0, 0, 1,  0, 1, 0,  1, 0, 0],  # xz + yy + zx
        [0, 0, 0,  0, 0, 1,  0, 1, 0],  # yz + zy
    ], dtype=np.complex128)

    # 8. Reflection-symmetric r=4 (ALWAYS FF open & even per by Wave 4 Segre checkerboard, periodic odd can die!)
    # Symmetric+antisymmetric split that kills L=3 or L=5 periodic:
    lib["r4_refsym_per5_trap"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],  # xx
        [0, 0, 0,  0, 1, 0,  0, 0, 0],  # yy
        [0, 0, 0,  0, 0, 0,  0, 0, 1],  # zz
        [0, 1, 0, -1, 0, 0,  0, 0, 0],  # xy - yx (antisym -> forces checkerboard with reflection!)
    ], dtype=np.complex128)

    # 9. Cyclotomic phase i (C \ R) non-symmetric deformation of r4_open_L8
    lib["r4_complex_phase_i"] = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1j, 0, 0, 1, 0,  0,-1, 0],
        [0, 0, 0,  0, 0, 1,  0, 0, 0],
        [0, 0, 0,  0, 0, 0,  1j, 0, 1],
    ], dtype=np.complex128)

    # 10. Cyclotomic cube-root omega = exp(2pi i/3) Heisenberg-like relations
    w3 = np.exp(2j * np.pi / 3)
    lib["r4_cyclotomic_omega3"] = np.array([
        [1, 0, 0,  0, w3, 0,  0, 0, w3**2],
        [0, 1, 0,  w3, 0, 0,  0, 0, 0],
        [0, 0, 1,  0, 0, 0,  w3**2, 0, 0],
        [0, 0, 0,  0, 0, 1,  0, w3, 0],
    ], dtype=np.complex128)

    return lib


def stress_test_conjecture_complex(predicate_fn, falsified_fn, extra_specimens=None, verbose=True):
    """
    Runs Attack 2 against EVERY specimen in the curated stress library (plus any extras).
    Returns list of counterexamples!
    """
    lib = build_stress_library()
    if extra_specimens:
        lib.update(extra_specimens)
    hits = []
    for name, R in lib.items():
        info = analyze_specimen_complex(R)
        pred = predicate_fn(R, info)
        fals = falsified_fn(R, info)
        if verbose:
            flag = "<<< BROKEN!" if (pred and fals) else ""
            print(f"  [{name:28s}] r={info['r']} open={info['open_dims'][:9]} per={info['per_dims'][:7]} "
                  f"dual={info['dual_dims'][:6]} kosz={info['koszul_ok']} P={pred} F={fals} {flag}", flush=True)
        if pred and fals:
            hits.append({"name": name, "R": R, "info": info})
    return hits


# ============================================================================
# 5. Attack 3: Complex Homotopy / Singular-Value Perturbation Hunt
# ============================================================================

def complex_rank_drop_attack(R_seed, target_L=9, n_restarts=10, step_scale=0.15,
                             maxiter=150, tol=1e-7, seed=777, verbose=True):
    """
    Given a seed R_seed (shape r x 9, e.g., a finite-field lift or near-miss L=8 witness),
    perturbs R over C while keeping rank(R) = r, minimizing the smallest singular value
    of the degree-`target_L` open constraint matrix M_{target_L}(R) to check if an
    L >= target_L (or complex-variety) witness hides nearby!
    """
    R0 = np.asarray(R_seed, dtype=np.complex128)
    r, n = R0.shape
    assert n == 9
    rng = np.random.default_rng(seed)
    hits = []

    def unpack(x):
        re = x[:r * 9].reshape(r, 9)
        im = x[r * 9:].reshape(r, 9)
        return re + 1j * im

    def pack(R):
        return np.concatenate([R.real.ravel(), R.imag.ravel()])

    def objective(x):
        R = unpack(x)
        # Penalize rank drop of R itself (must remain rank r!)
        sR = np.linalg.svd(R, compute_uv=False)
        if sR[-1] < 0.05 * sR[0]:
            return 10.0 + 100.0 * (0.05 - sR[-1] / max(sR[0], 1e-12)) ** 2
        R = R / sR[0]
        R3 = R.reshape(r, 3, 3)
        B = svd_nullspace(R, tol=1e-8)
        g_prev, g_curr = 3, B.shape[0]
        if g_curr != 9 - r:
            return 10.0
        for L in range(3, target_L + 1):
            if g_curr == 0:
                return float(target_L - L + 2)
            if g_curr > 40:
                return 5.0
            B3 = B.reshape(g_curr, g_prev, 3)
            M = np.einsum('txy,abx->btay', R3, B3).reshape(g_prev * r, g_curr * 3)
            _, s, Vh = np.linalg.svd(M, full_matrices=True)
            if L == target_L:
                # We WANT M to have a nontrivial nullspace -> minimize smallest singular value!
                s_min = float(s[-1]) if M.shape[0] >= M.shape[1] else 0.0
                return s_min / max(float(s[0]), 1e-12)
            thr = max(1e-8, 1e-8 * float(s[0]) * max(M.shape))
            rk = int(np.sum(s > thr))
            B = Vh[rk:, :].copy()
            g_prev, g_curr = g_curr, B.shape[0]
        return 0.0

    best_val = 1e9
    best_R = None
    for k in range(n_restarts):
        noise = step_scale * (rng.standard_normal((r, 9)) + 1j * rng.standard_normal((r, 9)))
        x0 = pack(R0 + (noise if k > 0 else 0))
        res = minimize(objective, x0, method='Nelder-Mead',
                       options={'maxiter': maxiter, 'xatol': 1e-6, 'fatol': 1e-7})
        val = float(res.fun)
        if val < best_val:
            best_val = val
            best_R = unpack(res.x)
        if val < tol:
            R_cand = unpack(res.x)
            info = analyze_specimen_complex(R_cand, max_L=target_L + 3)
            if info["r"] == r and (info["L_die_open"] is None or info["L_die_open"] > target_L):
                hits.append({"R": R_cand, "info": info, "s_min": val})
                if verbose:
                    print(f"  [COMPLEX HIT!] restart={k} s_min={val:.2e} open={info['open_dims']}", flush=True)
    if verbose:
        print(f"  [Complex Homotopy] target_L={target_L}, best s_min={best_val:.4e}, hits={len(hits)}", flush=True)
    return {"best_s_min": best_val, "best_R": best_R, "hits": hits}


# ============================================================================
# 6. Self-Test Suite
# ============================================================================

def self_test():
    print("--- Running Track B Hunter Self-Tests ---", flush=True)
    lib = build_stress_library()

    # Test 1: Exact verification of Lean's hQutritRank4Open (L=8 open!) over BOTH C and F_11
    R_l8 = lib["r4_open_L8_lean"]
    info_c = analyze_specimen_complex(R_l8, max_L=10)
    assert info_c["r"] == 4 and info_c["dim_K"] == 5
    assert info_c["open_dims"][:7] == (5, 6, 6, 5, 3, 1, 0), f"Unexpected open dims: {info_c['open_dims']}"
    assert info_c["L_die_open"] == 8
    info_m = analyze_specimen_mod(np.round(R_l8.real).astype(np.int64), p=11, max_L=10)
    assert info_m["open_dims"][:7] == (5, 6, 6, 5, 3, 1, 0)
    assert info_m["per_dims"][:6] == info_c["per_dims"][:6]
    print(f"  [OK] hQutritRank4Open verified: open={info_m['open_dims'][:8]}, per={info_m['per_dims'][:7]}, "
          f"dual={info_m['dual_dims'][:7]}, kosz={info_m['koszul_ok']}, segre={info_m['segre']}", flush=True)

    # Test 2: Verify stress library includes genuinely NON-KOSZUL specimens!
    print("  Scanning Stress Library:", flush=True)
    stress_test_conjecture_complex(lambda R, info: True, lambda R, info: False, verbose=True)
    non_kosz = [name for name, R in lib.items() if not analyze_specimen_complex(R)["koszul_ok"]]
    print(f"  [OK] Non-Koszul stress specimens verified: {non_kosz}", flush=True)
    assert len(non_kosz) >= 1, "Expected at least one genuinely non-Koszul r=4 specimen in library!"

    # Test 3: Verify Attack 1 SA hunter kills a deliberately false toy conjecture
    # False conjecture: "Every d=3, r=4 with L_die_open finite has L_die_open <= 6"
    res_sa = hunt_counterexample_mod(
        predicate_fn=lambda R, p, info: info["L_die_open"] is not None,
        falsified_fn=lambda R, p, info: info["L_die_open"] is not None and info["L_die_open"] >= 7,
        score_fn=lambda R, p, info: (info["L_die_open"] * 10 if info["L_die_open"] is not None else -sum(x for x in info["open_dims"] if x > 0)),
        r=4, primes=(3, 5), restarts=15, steps=120, max_L=10, max_L_per=5,
        time_budget_s=15.0, verbose=True
    )
    assert len(res_sa["hits"]) >= 1, "SA hunter should easily kill the false 'L_min <= 6' conjecture!"
    print(f"  [OK] SA hunter broke false conjecture 'L_min <= 6' with {len(res_sa['hits'])} hit(s) in {res_sa['elapsed_s']:.2f}s!", flush=True)
    print("--- ALL Track B Hunter Self-Tests PASSED! ---", flush=True)


if __name__ == "__main__":
    self_test()
