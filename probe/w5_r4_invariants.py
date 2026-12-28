#!/usr/bin/env python3
"""
PU2 Wave 5 Track B — Multi-Field Invariant Battery on Harvested d=3, r=4 Specimens.
Reads /tmp/r4_specimen_miner/r4_specimens.json (plus canonical Q witnesses) and computes
ALL FIVE cross-field invariant suites across finite-dying (L=4,5,6,7,8+) vs barely-infinite specimens:
  Suite 1: Open & Periodic Hilbert series (H_A, P_A)
  Suite 2: Algebraic Geometry (Segre rank-1 locus P(K) cap Sigma_{2,2}, fixed points u(x)u over F_p-bar,
           period-2 points u(x)v & v(x)u, curve detection via Hilbert-Burch 4x3 minors GCD,
           left/right P^1 fibers dim L_u=2 / dim R_v=2, correspondence graph Gamma_2 max path & cycles)
  Suite 3: Homological / Koszul Dual A_h^! (r^!=5, dim K^!=4: H(A^!), P(A^!), death(A^!) <= 6 vs inf,
           Koszul defect H_A(t)*H_{A^!}(-t) - 1)
  Suite 4: Matrix-Space / Rep Theory of R = K^perp subset M_3 (dim R cap Sym^2, dim R cap Lambda^2,
           rank-1 matrices in P(R) over F_p-bar, determinantal cubic det(R)=0 vanishing/factorization,
           qubit sub-kernels dim(K cap W(x)W) >= 2)
  Suite 5: Transfer / Operator-System & Interior Sub-Kernel Contraction Tower
           (K_L^(3), K_R^(3), K_eff^(3) = K_L^(3) cap K_R^(3), K_eff^(4), K_eff^(5),
            plus Wielandt-style slice ranks of G_3!)
"""
import json
import os
import time
import numpy as np
import sympy as sp

WORKDIR = "/tmp/r4_specimen_miner"

# ---------------------------------------------------------------------------
# Fast exact F_p linear algebra
# ---------------------------------------------------------------------------
def nullspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    m, n = A.shape
    if m == 0:
        return np.eye(n, dtype=np.int64)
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
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0:
            A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        pivs.append(c)
        r += 1
        if r == m:
            break
    pset = set(pivs)
    free = [c for c in range(n) if c not in pset]
    if not free:
        return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs:
        B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rank_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    if A.size == 0:
        return 0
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
        col = A[r+1:, c]
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0:
            idx = r + 1 + nz_r
            A[idx] = (A[idx] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m:
            break
    return r

def rowspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    if A.size == 0:
        return np.zeros((0, A.shape[1]), dtype=np.int64)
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
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size > 0:
            A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m:
            break
    return A[:r]

def intersect_rowspaces_mod(U, V, p):
    """Basis of rowspace(U) cap rowspace(V) mod p."""
    if U.shape[0] == 0 or V.shape[0] == 0:
        return np.zeros((0, U.shape[1]), dtype=np.int64)
    Un = nullspace_mod(U, p)
    Vn = nullspace_mod(V, p)
    both = np.vstack([Un, Vn]) if (Un.shape[0] and Vn.shape[0]) else (Un if Un.shape[0] else Vn)
    return nullspace_mod(both, p)

def hilbert_from_R_mod(R, d, p, max_L=12, cap=40):
    R = (np.asarray(R, dtype=np.int64) % p)
    K = nullspace_mod(R, p)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    P = K.copy()
    g_prev, g_curr = d, K.shape[0]
    dims = [1, d, g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0:
            dims.append(0); continue
        if g_curr > cap:
            dims.append(-1); break
        P3 = P.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P = P_next
        dims.append(g_curr)
    return dims, K

# ---------------------------------------------------------------------------
# Suite 5: Exact Interior Sub-Kernel Contraction Tower K_L^(m), K_R^(m), K_eff^(m)
# ---------------------------------------------------------------------------
def subkernel_tower_mod(R, p, max_m=5):
    """
    Computes exact ground spaces G_2, G_3, G_4, G_5 in V^{\otimes m} (small dims: 9, 27, 81, 243!)
    and projects onto every adjacent bond (i, i+1) inside G_m!
    Returns dict with dim K_L^(3), dim K_R^(3), dim K_eff^(3) = dim(K_L^(3) cap K_R^(3)),
    plus dim K_mid^(4) = dim pi_{12}(G_4), dim K_mid^(5) = dim pi_{23}(G_5),
    and the Hilbert death of K_eff^(3) itself!
    """
    R = (np.asarray(R, dtype=np.int64) % p)
    K = nullspace_mod(R, p) # (5, 9)
    # Build G_m explicitly in V^{\otimes m} for m=2..max_m (only 243 coords at m=5!)
    # Even faster: build G_3 (dim <= 10 in 27), G_4 (in 81), G_5 (in 243) iteratively!
    G = {2: K}
    for m in range(3, max_m + 1):
        G_prev = G[m - 1]
        if G_prev.shape[0] == 0:
            G[m] = np.zeros((0, 3**m), dtype=np.int64)
            continue
        # Lift G_{m-1} (x) V (shape (g_{m-1}*3, 3^m)) and impose R on last 2 sites (m-2, m-1)
        g = G_prev.shape[0]
        # Basis of G_{m-1} (x) V is indexed by (alpha, c) -> psi_alpha (x) e_c
        # Constraint: for each bg in 3^{m-2} and rel r_t, sum_{a,b} R[t,a,b] * sum_alpha coeff_{alpha,b} G_prev[alpha, bg*3 + a] = 0
        # Wait: exact vector representation: G_prev has shape (g, 3^{m-2}, 3)
        Gp3 = G_prev.reshape(g, 3**(m - 2), 3)
        R3 = R.reshape(R.shape[0], 3, 3)
        # M[bg, t, alpha, b] = sum_a R3[t, a, b] * Gp3[alpha, bg, a]
        M = np.einsum('tab,kga->gtkb', R3, Gp3).reshape(3**(m - 2) * R.shape[0], g * 3) % p
        ns = nullspace_mod(M, p) # (g_m, g*3)
        if ns.shape[0] == 0:
            G[m] = np.zeros((0, 3**m), dtype=np.int64)
        else:
            # Reconstruct explicit vectors in 3^m: ns reshaped (g_m, g, 3) @ G_prev (g, 3^{m-1})
            Gm = np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), G_prev).reshape(ns.shape[0], 3**m) % p
            G[m] = Gm

    def bond_span(Gm, m, pos):
        """Span of 2-site slices on (pos, pos+1) across all psi in Gm and all backgrounds."""
        if Gm.shape[0] == 0:
            return np.zeros((0, 9), dtype=np.int64)
        left = 3 ** pos
        right = 3 ** (m - pos - 2)
        T = Gm.reshape(Gm.shape[0], left, 9, right)
        rows = np.transpose(T, (0, 1, 3, 2)).reshape(-1, 9)
        return rowspace_mod(rows, p)

    out = {}
    KL3 = bond_span(G[3], 3, 0)
    KR3 = bond_span(G[3], 3, 1)
    Keff3 = intersect_rowspaces_mod(KL3, KR3, p)
    out["dim_KL3"] = int(KL3.shape[0])
    out["dim_KR3"] = int(KR3.shape[0])
    out["dim_Keff3"] = int(Keff3.shape[0])
    # Also check how fast Keff3 itself dies (if dim <= 4, Wave 3 guarantees death <= 6 or inf!)
    if Keff3.shape[0] > 0:
        Reff3 = nullspace_mod(Keff3, p)
        h_eff3, _ = hilbert_from_R_mod(Reff3, 3, p, max_L=10, cap=30)
        d_eff3 = next((i for i, v in enumerate(h_eff3) if v == 0), -1)
    else:
        h_eff3, d_eff3 = [1, 3, 0], 2
    out["Keff3_death"] = int(d_eff3)

    # m=4 interior bond (pos 1, i.e. sites 1,2 with 1 site left and 1 site right!)
    Kmid4 = bond_span(G[4], 4, 1)
    out["dim_Kmid4"] = int(Kmid4.shape[0])
    # Also intersect pos 0,1,2 of G4? Note pos 1 of G4 is ALWAYS subset of Keff3!
    # m=5 center bond (pos 2 -> wait: in m=5, sites are 0,1,2,3,4; bonds are (0,1), (1,2), (2,3), (3,4).
    # Symmetric interior is bond (1,2) cap bond (2,3)!)
    K5_1 = bond_span(G[5], 5, 1)
    K5_2 = bond_span(G[5], 5, 2)
    Keff5 = intersect_rowspaces_mod(K5_1, K5_2, p)
    out["dim_K5_1"] = int(K5_1.shape[0])
    out["dim_K5_2"] = int(K5_2.shape[0])
    out["dim_Keff5"] = int(Keff5.shape[0])

    # Single-site projections of G3 (check if a site becomes restricted to dim <= 2!)
    def site_span(Gm, m, pos):
        if Gm.shape[0] == 0: return 0
        T = Gm.reshape(Gm.shape[0], 3**pos, 3, 3**(m - pos - 1))
        rows = np.transpose(T, (0, 1, 3, 2)).reshape(-1, 3)
        return rank_mod(rows, p)
    out["site_ranks_G3"] = [int(site_span(G[3], 3, i)) for i in range(3)]
    if G[4].shape[0] > 0:
        out["site_ranks_G4"] = [int(site_span(G[4], 4, i)) for i in range(4)]
    else:
        out["site_ranks_G4"] = [0, 0, 0, 0]
    return out

# ---------------------------------------------------------------------------
# Suite 2 & Suite 4: Exact Algebraic Geometry over F_p-bar (SymPy GF(p) GB + minors!)
# ---------------------------------------------------------------------------
def projective_variety_dim_deg_fp(polys, vars_list, p):
    """
    Given homogeneous polynomials in vars_list over GF(p), compute over algebraic closure F_p-bar:
      - dim_proj: projective dimension (-1 if empty, 0 if finite points, >= 1 if positive-dim)
      - deg_0: if dim_proj == 0, total number of points WITH multiplicity over F_p-bar!
    Uses affine charts x_i = 1, x_j = 0 (j < i) with Groebner basis over GF(p) (exact & instant!).
    """
    dom = sp.GF(p)
    n = len(vars_list)
    max_dim = -1
    total_mult = 0
    for i in range(n):
        subs = {vars_list[i]: sp.Integer(1)}
        for j in range(i):
            subs[vars_list[j]] = sp.Integer(0)
        rem_vars = vars_list[i + 1:]
        c_polys = [sp.expand(f.subs(subs)) for f in polys]
        if not rem_vars:
            # 0 variables left: check if all vanish mod p
            if all(int(c % p) == 0 for c in c_polys):
                max_dim = max(max_dim, 0)
                total_mult += 1
            continue
        try:
            G = sp.groebner(c_polys, *rem_vars, domain=dom, order='grevlex')
        except Exception:
            return -9, -9
        if list(G) == [1]:
            continue
        if G.is_zero_dimensional:
            max_dim = max(max_dim, 0)
            # Count quotient dim = degree of 0-dim ideal via leading monomials!
            # For 1 or 2 or 3 vars, compute staircase size directly:
            lms = [sp.Poly(g, *rem_vars, domain=dom).LM() for g in G]
            # Find max exponent for each var from pure powers in lms
            bounds = []
            for vi in range(len(rem_vars)):
                exps = [lm[vi] for lm in lms if all(lm[k] == 0 for k in range(len(rem_vars)) if k != vi)]
                bounds.append(min(exps) if exps else 1)
            # Enumerate staircase
            from itertools import product as iprod
            cnt = 0
            for mon in iprod(*(range(b) for b in bounds)):
                if not any(all(mon[k] >= lm[k] for k in range(len(rem_vars))) for lm in lms):
                    cnt += 1
            total_mult += cnt
        else:
            max_dim = max(max_dim, 1)
    return max_dim, (total_mult if max_dim == 0 else -1)

def analyze_ag_and_matspace(R, p):
    """Exact algebraic geometry of P(K) cap Sigma_{2,2} and matrix space R subset M_3 over F_p-bar."""
    R = (np.asarray(R, dtype=np.int64) % p)
    dom = sp.GF(p)
    u0, u1, u2 = sp.symbols('u0 u1 u2')
    t0, t1, t2, t3 = sp.symbols('t0 t1 t2 t3')
    us = [u0, u1, u2]
    ts = [t0, t1, t2, t3]

    # 1. Fixed points u (x) u in K: 4 conics q_k(u) = 0 in P^2
    quads = []
    for k in range(4):
        e = sum(int(R[k, a * 3 + b]) * us[a] * us[b] for a in range(3) for b in range(3))
        quads.append(sp.expand(e))
    fp_dim, fp_deg = projective_variety_dim_deg_fp(quads, us, p)

    # 2. Symmetric & antisymmetric projections of R:
    # R cap Lambda^2 and R cap Sym^2
    # Sym basis (6): 00, 11, 22, 01+10, 02+20, 12+21
    # Anti basis (3): 01-10, 02-20, 12-21
    S_mat = np.zeros((6, 9), dtype=np.int64)
    S_mat[0, 0] = 1; S_mat[1, 4] = 1; S_mat[2, 8] = 1
    S_mat[3, 1] = 1; S_mat[3, 3] = 1
    S_mat[4, 2] = 1; S_mat[4, 6] = 1
    S_mat[5, 5] = 1; S_mat[5, 7] = 1
    A_mat = np.zeros((3, 9), dtype=np.int64)
    A_mat[0, 1] = 1; A_mat[0, 3] = p - 1
    A_mat[1, 2] = 1; A_mat[1, 6] = p - 1
    A_mat[2, 5] = 1; A_mat[2, 7] = p - 1
    dim_R_sym = int(intersect_rowspaces_mod(R, S_mat, p).shape[0])
    dim_R_anti = int(intersect_rowspaces_mod(R, A_mat, p).shape[0])

    # 3. Hilbert-Burch 4x3 matrices M_L(u) and M_R(v):
    # M_L(u)[k, b] = sum_a R[k, 3a+b] u_a
    ML = sp.Matrix(4, 3, lambda k, b: sum(int(R[k, a * 3 + b]) * us[a] for a in range(3)))
    MR = sp.Matrix(4, 3, lambda k, a: sum(int(R[k, a * 3 + b]) * us[b] for b in range(3)))

    def hb_analysis(M):
        minors3 = []
        for omit in range(4):
            rows = [i for i in range(4) if i != omit]
            minors3.append(sp.expand(M[rows, :].det()))
        dim_proj, deg_proj = projective_variety_dim_deg_fp(minors3, us, p)
        # Also check rank <= 1 locus (2x2 minors -> P^1 fiber in Gamma_2!)
        minors2 = []
        for r1 in range(4):
            for r2 in range(r1 + 1, 4):
                for c1 in range(3):
                    for c2 in range(c1 + 1, 3):
                        minors2.append(sp.expand(M[r1, c1] * M[r2, c2] - M[r1, c2] * M[r2, c1]))
        dim_r1, deg_r1 = projective_variety_dim_deg_fp(minors2, us, p)
        # Check GCD degree of 3x3 minors (detects curve component in P^2!)
        polys_p = [sp.Poly(m, u0, u1, u2, domain=dom) for m in minors3]
        g = polys_p[0]
        for q in polys_p[1:]:
            g = sp.gcd(g, q)
        gcd_deg = int(g.total_degree()) if not g.is_zero else 3
        return dim_proj, deg_proj, dim_r1, deg_r1, gcd_deg

    pi1_dim, pi1_deg, fibL_dim, fibL_deg, gcdL = hb_analysis(ML)
    pi2_dim, pi2_deg, fibR_dim, fibR_deg, gcdR = hb_analysis(MR)

    # 4. Matrix space R in P^3: det(M(t)) and rank-1 matrices in P(R)!
    Mt = sp.Matrix(3, 3, lambda a, b: sum(int(R[k, a * 3 + b]) * ts[k] for k in range(4)))
    det_expr = sp.expand(Mt.det())
    det_poly = sp.Poly(det_expr, t0, t1, t2, t3, domain=dom)
    if det_poly.is_zero:
        det_type = "ZERO"
    else:
        # Factor over GF(p)
        try:
            _, factors = sp.factor_list(det_poly)
            degs = sorted([(int(f.total_degree()), int(mult)) for f, mult in factors], reverse=True)
            det_type = "+".join(f"d{d}^{m}" if m > 1 else f"d{d}" for d, m in degs)
        except Exception:
            det_type = "ERR"

    # Rank-1 matrices in P(R): all nine 2x2 minors of Mt vanish!
    r1_minors = []
    for r1 in range(3):
        for r2 in range(r1 + 1, 3):
            for c1 in range(3):
                for c2 in range(c1 + 1, 3):
                    r1_minors.append(sp.expand(Mt[r1, c1] * Mt[r2, c2] - Mt[r1, c2] * Mt[r2, c1]))
    R_rk1_dim, R_rk1_deg = projective_variety_dim_deg_fp(r1_minors, ts, p)

    # 5. Period-2 Segre points: u (x) v in K cap S(K) (i.e. both u (x) v and v (x) u in K!)
    # K cap S(K) has relations R_sym_per = vstack(R, R_transpose)
    R_T = R.reshape(4, 3, 3).transpose(0, 2, 1).reshape(4, 9)
    R_p2 = rowspace_mod(np.vstack([R, R_T]), p)
    p2_dimK = 9 - int(R_p2.shape[0])
    # Check rank-1 tensors in K cap S(K) via Hilbert-Burch of R_p2 (size (9-p2_dimK) x 3)!
    # A nonzero u has v != 0 with R_p2(u, v) = 0 iff all 3x3 minors of M_{p2}(u) vanish!
    m_p2 = R_p2.shape[0]
    if m_p2 <= 2:
        has_per2_segre = 1
    else:
        Mp2 = sp.Matrix(m_p2, 3, lambda k, b: sum(int(R_p2[k, a * 3 + b]) * us[a] for a in range(3)))
        from itertools import combinations
        m3 = [sp.expand(Mp2[list(rows), :].det()) for rows in combinations(range(m_p2), 3)]
        d_p2, _ = projective_variety_dim_deg_fp(m3, us, p)
        has_per2_segre = 1 if d_p2 >= 0 else 0

    # 6. F_p correspondence graph Gamma_2(h) (exact on P^2(F_p) when p <= 11!)
    gamma_info = {"n_edges_fp": -1, "has_cyc_fp": -1, "max_path_fp": -1}
    if p <= 11:
        # List all projective points in P^2(F_p)
        pts = []
        pts.append((0, 0, 1))
        for c in range(p):
            pts.append((0, 1, c))
        for b in range(p):
            for c in range(p):
                pts.append((1, b, c))
        pt_idx = {pt: idx for idx, pt in enumerate(pts)}
        n_pts = len(pts)
        adj = [[] for _ in range(n_pts)]
        n_edges = 0
        R3 = R.reshape(4, 3, 3)
        for idx, u in enumerate(pts):
            u_arr = np.array(u, dtype=np.int64)
            M = np.einsum('kab,a->kb', R3, u_arr) % p # 4x3
            ns = nullspace_mod(M, p)
            if ns.shape[0] == 0:
                continue
            # All projective points in rowspace(ns)
            if ns.shape[0] == 1:
                v = ns[0]
                for x in v:
                    if x != 0:
                        inv = pow(int(x), p - 2, p)
                        vn = tuple(int((y * inv) % p) for y in v)
                        adj[idx].append(pt_idx[vn]); n_edges += 1
                        break
            else:
                # 2D or 3D fiber! Generate projective vectors in span
                # Just check all combinations (tiny for p <= 11)
                if ns.shape[0] == 2:
                    vecs = [ns[0]] + [(ns[0] * c + ns[1]) % p for c in range(p)]
                    for v in vecs:
                        for x in v:
                            if x != 0:
                                inv = pow(int(x), p - 2, p)
                                vn = tuple(int((y * inv) % p) for y in v)
                                adj[idx].append(pt_idx[vn]); n_edges += 1
                                break
                else:
                    # 3D fiber => every point! Has fixed point u->u!
                    adj[idx].append(idx); n_edges += n_pts
        # Detect cycle + longest path in DAG via DFS/memo!
        color = [0] * n_pts # 0=unvis, 1=in_stack, 2=done
        longest = [0] * n_pts
        has_cyc = 0
        def dfs(u):
            nonlocal has_cyc
            color[u] = 1
            best = 0
            for v in adj[u]:
                if color[v] == 1:
                    has_cyc = 1
                elif color[v] == 0:
                    dfs(v)
                    if not has_cyc:
                        best = max(best, 1 + longest[v])
                else:
                    best = max(best, 1 + longest[v])
            color[u] = 2
            longest[u] = best
        for i in range(n_pts):
            if adj[i] and color[i] == 0:
                dfs(i)
        gamma_info = {
            "n_edges_fp": n_edges,
            "has_cyc_fp": has_cyc,
            "max_path_fp": -1 if has_cyc else (max(longest) if n_edges > 0 else 0)
        }

    return {
        "fp_dim": fp_dim, "fp_deg": fp_deg,
        "per2_segre": has_per2_segre, "p2_dimK": p2_dimK,
        "dim_R_sym": dim_R_sym, "dim_R_anti": dim_R_anti,
        "pi1_dim": pi1_dim, "pi1_deg": pi1_deg, "fibL_dim": fibL_dim, "fibL_deg": fibL_deg, "gcdL": gcdL,
        "pi2_dim": pi2_dim, "pi2_deg": pi2_deg, "fibR_dim": fibR_dim, "fibR_deg": fibR_deg, "gcdR": gcdR,
        "det_type": det_type,
        "R_rk1_dim": R_rk1_dim, "R_rk1_deg": R_rk1_deg,
        **gamma_info,
    }

# ---------------------------------------------------------------------------
# Suite 3: Koszul Dual A_h^! (relations = K, r^! = 5, dim K^! = 4)
# ---------------------------------------------------------------------------
def analyze_koszul_dual(R, open_dims, p):
    K = nullspace_mod(R, p)
    H_dual, _ = hilbert_from_R_mod(K, 3, p, max_L=10, cap=50)
    dual_death = next((i for i, v in enumerate(H_dual) if v == 0), -1)
    # Koszul product H_A(t) * H_{A^!}(-t)
    prod = []
    max_n = min(len(open_dims), len(H_dual), 10)
    for n in range(max_n):
        if open_dims[n] < 0 or H_dual[n] < 0:
            break
        val = sum(((-1)**k) * open_dims[n - k] * H_dual[k] for k in range(n + 1))
        prod.append(int(val))
    first_def = next(((i, prod[i]) for i in range(1, len(prod)) if prod[i] != 0), None)
    return {
        "H_dual": H_dual[:9],
        "dual_death": int(dual_death),
        "koszul_prod": prod[:9],
        "koszul_exact_up_to": len(prod) - 1 if first_def is None else first_def[0] - 1,
        "koszul_first_defect": first_def,
    }

def main():
    t0 = time.time()
    in_path = os.path.join(WORKDIR, "r4_specimens.json")
    with open(in_path) as f:
        data = json.load(f)
    all_r4 = data["r4"]

    # Add canonical Q witnesses (mod 11 for clean analysis, plus mod 31 for cyc!)
    canonical = [
        {
            "tag": "CANON_hQutritRank4Open",
            "p": 11, "r": 4, "open_death": 8, "per_death": 5, "g3": 6,
            "open_dims": [1,3,5,6,6,5,3,1,0,0,0,0],
            "per_dims": [1,3,2,2,1,0,0,0,0,0,0],
            "R": [
                [1,0,0, 0,0,0, 0,0,0],
                [0,1,0, 0,1,0, 0,10,0],
                [0,0,0, 0,0,1, 0,0,0],
                [0,0,0, 0,0,0, 1,0,1],
            ],
        },
        {
            "tag": "CANON_hQutritRank4Cyc_q2mod31",
            "p": 31, "r": 4, "open_death": -1, "per_death": 7, "g3": 7,
            "open_dims": [1,3,5,7,9,11,13,15,17,19,21,23],
            "per_dims": [1,3,3,1,3,1,3,0,3,0,3],
            "R": [
                [2,0,2, 0,0,0, 1,0,0],
                [1,0,0, 0,1,0, 1,0,0],
                [0,0,0, 0,0,1, 0,30,0],
                [0,0,0, 0,0,0, 0,0,1],
            ],
        },
    ]

    # Select a rich stratified panel (~90-120 specimens) covering EVERY open_death, EVERY Hilbert shape,
    # EVERY periodic extreme, and diverse barely-infinite specimens!
    selected = list(canonical)
    buckets = {}
    for s in all_r4:
        od = s["open_death"]
        pd = s["per_death"]
        h_sig = tuple(s["open_dims"][:10])
        if od >= 8:
            bkey = ("od>=8", h_sig)
            cap = 4
        elif od == 7:
            bkey = ("od=7", h_sig)
            cap = 2
        elif od == 6:
            bkey = ("od=6", h_sig)
            cap = 2
        elif od == 5:
            bkey = ("od=5", s["g3"])
            cap = 3
        elif od < 0 and pd >= 7:
            bkey = ("inf_per>=7", pd, h_sig[:6])
            cap = 3
        elif od < 0:
            tail = s["open_dims"][-1] if s["open_dims"][-1] > 0 else 99
            bkey = ("inf", min(tail, 10), s["g3"])
            cap = 2
        else:
            bkey = ("other", od)
            cap = 2
        lst = buckets.setdefault(bkey, [])
        if len(lst) < cap:
            lst.append(s)

    for lst in buckets.values():
        selected.extend(lst)

    # Cap total at 120 prioritizing highest od, highest pd, and diverse inf
    def prio(s):
        if s["tag"].startswith("CANON"): return (0, 0)
        if s["open_death"] >= 8: return (1, -s["open_death"])
        if s["open_death"] == 7: return (2, -s["g3"])
        if s["open_death"] == 6: return (3, -s["g3"])
        if s["open_death"] < 0 and s["per_death"] >= 7: return (4, -s["per_death"])
        if s["open_death"] < 0: return (5, s["open_dims"][min(10, len(s["open_dims"])-1)])
        return (6, -s["open_death"])

    selected.sort(key=prio)
    selected = selected[:110]
    print(f"Analyzing {len(selected)} stratified d=3, r=4 specimens across 5 cross-field suites...", flush=True)

    results = []
    for idx, s in enumerate(selected):
        p = s["p"]
        R = np.array(s["R"], dtype=np.int64) % p
        open_dims, _ = hilbert_from_R_mod(R, 3, p, max_L=12, cap=50)
        subk = subkernel_tower_mod(R, p, max_m=5)
        kosz = analyze_koszul_dual(R, open_dims, p)
        ag = analyze_ag_and_matspace(R, p)
        rec = {
            "idx": idx,
            "tag": s["tag"],
            "p": p,
            "open_death": s["open_death"],
            "per_death": s["per_death"],
            "g3": int(open_dims[3]),
            "open_dims": open_dims[:11],
            "per_dims": s["per_dims"][2:11],
            "R": s["R"],
            **subk,
            **kosz,
            **ag,
        }
        results.append(rec)

    # Save full invariant table to JSON
    out_path = os.path.join(WORKDIR, "r4_invariants.json")
    with open(out_path, "w") as f:
        json.dump(results, f)

    # Print crisp statistical contrast tables!
    def summarize_group(name, grp):
        if not grp:
            print(f"\n[{name}] (n=0)")
            return
        n = len(grp)
        def dist(key):
            d = {}
            for r in grp:
                v = r[key]
                if isinstance(v, list): v = tuple(v)
                d[v] = d.get(v, 0) + 1
            return sorted(d.items(), key=lambda x: -x[1])[:8]

        print(f"\n=== GROUP: {name} (n={n}) ===", flush=True)
        print(f"  g3            : {dist('g3')}", flush=True)
        print(f"  Keff3_dim     : {dist('dim_Keff3')}  (KL3={dist('dim_KL3')}, KR3={dist('dim_KR3')})", flush=True)
        print(f"  Keff3_death   : {dist('Keff3_death')}  | Kmid4={dist('dim_Kmid4')} | Keff5={dist('dim_Keff5')}", flush=True)
        print(f"  A^! death     : {dist('dual_death')}  | Koszul_ok_to={dist('koszul_exact_up_to')}", flush=True)
        print(f"  H(A^!) top    : {dist('H_dual')[:4]}", flush=True)
        print(f"  FixedPt (bar) : dim={dist('fp_dim')} deg={dist('fp_deg')} | Per2Segre={dist('per2_segre')}", flush=True)
        print(f"  Segre pi1     : dim={dist('pi1_dim')} deg={dist('pi1_deg')} fibL_dim={dist('fibL_dim')} gcdL={dist('gcdL')}", flush=True)
        print(f"  Segre pi2     : dim={dist('pi2_dim')} deg={dist('pi2_deg')} fibR_dim={dist('fibR_dim')} gcdR={dist('gcdR')}", flush=True)
        print(f"  R cap Sym/Anti: sym={dist('dim_R_sym')} anti={dist('dim_R_anti')}", flush=True)
        print(f"  R rank-1 pts  : dim={dist('R_rk1_dim')} deg={dist('R_rk1_deg')} | det_type={dist('det_type')}", flush=True)
        print(f"  Gamma2 (F_p)  : cyc={dist('has_cyc_fp')} max_path={dist('max_path_fp')}", flush=True)

    summarize_group("FINITE L_open >= 8", [r for r in results if r["open_death"] >= 8])
    summarize_group("FINITE L_open == 7", [r for r in results if r["open_death"] == 7])
    summarize_group("FINITE L_open == 6", [r for r in results if r["open_death"] == 6])
    summarize_group("FINITE L_open <= 5", [r for r in results if 0 < r["open_death"] <= 5])
    summarize_group("INFINITE (all)", [r for r in results if r["open_death"] < 0])
    summarize_group("INFINITE NO-FIXED-PT (fp_dim == -1)", [r for r in results if r["open_death"] < 0 and r["fp_dim"] == -1])
    summarize_group("INFINITE PERIODIC-DYING >= 7", [r for r in results if r["open_death"] < 0 and r["per_death"] >= 7])

    # Print individual rows for ALL L >= 8 and ALL WEIRDEST EDGE CASES!
    print("\n=== DETAILED TABLE: ALL L_open >= 8 SPECIMENS ===", flush=True)
    for r in results:
        if r["open_death"] >= 8:
            print(f"  p={r['p']:2d} od={r['open_death']} pd={r['per_death']} H={r['open_dims'][:9]} | H!={r['H_dual'][:7]}(d!={r['dual_death']}) Kprod={r['koszul_prod'][:7]} | Keff3={r['dim_Keff3']}(d={r['Keff3_death']},KL={r['dim_KL3']},KR={r['dim_KR3']},Kmid4={r['dim_Kmid4']},Keff5={r['dim_Keff5']}) | pi1=({r['pi1_dim']},{r['pi1_deg']},fL={r['fibL_dim']},gL={r['gcdL']}) pi2=({r['pi2_dim']},{r['pi2_deg']},fR={r['fibR_dim']},gR={r['gcdR']}) | fp={r['fp_dim']} p2S={r['per2_segre']} Rrk1=({r['R_rk1_dim']},{r['R_rk1_deg']}) det={r['det_type']} sym/anti={r['dim_R_sym']}/{r['dim_R_anti']}", flush=True)

    print("\n=== DETAILED TABLE: FINITE L >= 6 WITH Keff3 == 5 (IF ANY!!) ===", flush=True)
    weird_k5 = [r for r in results if r["open_death"] >= 6 and r["dim_Keff3"] == 5]
    print(f"  Count of finite L>=6 with dim_Keff3 == 5: {len(weird_k5)}", flush=True)
    for r in weird_k5[:20]:
        print(f"  p={r['p']:2d} od={r['open_death']} pd={r['per_death']} H={r['open_dims'][:9]} | H!={r['H_dual'][:7]}(d!={r['dual_death']}) | Kmid4={r['dim_Kmid4']} Keff5={r['dim_Keff5']} | pi1=({r['pi1_dim']},{r['pi1_deg']},fL={r['fibL_dim']}) pi2=({r['pi2_dim']},{r['pi2_deg']},fR={r['fibR_dim']}) Rrk1=({r['R_rk1_dim']},{r['R_rk1_deg']}) det={r['det_type']} G2p={r['max_path_fp']}", flush=True)

    print("\n=== DETAILED TABLE: INFINITE WITH NO FIXED POINT (fp_dim == -1) ===", flush=True)
    for r in [x for x in results if x["open_death"] < 0 and x["fp_dim"] == -1][:15]:
        print(f"  p={r['p']:2d} pd={r['per_death']} H={r['open_dims'][:10]} | H!={r['H_dual'][:7]}(d!={r['dual_death']}) | Keff3={r['dim_Keff3']}(d={r['Keff3_death']}) Kmid4={r['dim_Kmid4']} | pi1=({r['pi1_dim']},{r['pi1_deg']},fL={r['fibL_dim']}) p2S={r['per2_segre']} Rrk1=({r['R_rk1_dim']},{r['R_rk1_deg']}) det={r['det_type']} cyc={r['has_cyc_fp']}", flush=True)

    print(f"\n[done] Total invariant battery time: {time.time()-t0:.1f}s -> {out_path}", flush=True)

if __name__ == "__main__":
    main()
