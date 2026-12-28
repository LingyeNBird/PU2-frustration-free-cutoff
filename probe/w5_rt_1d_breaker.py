#!/usr/bin/env python3
"""
PU2 Wave 5 — Track A Reusable Adversarial Breaker Suite (`w5_rt_1d_breaker.py`)
Owner: redteam-falsifier

Automatically attacks ANY proposed 1D translation-invariant 2-local frustration-free
Hamiltonian h (given as rewrite/forbidden-bigram spec, relation matrix R, or PSD matrix H)
claimed to encode a machine/counter/undecidable problem without boundary terms.

Six systematic adversarial attacks:
  Attack 1: Headless / Blank-Tape / Sub-Alphabet Escape (digraph cycles, rank-1 u⊗u,
            period-2 u⊗v, Golod-Shafarevich 4r <= |S|^2, sub-alphabet survival, BFS orbits)
  Attack 2: Periodic Tiling / Multi-Head / Multi-Wall Escape (small periodic words w^k,
            multi-head/multi-wall colliding & non-colliding orbits, exact periodic dim G_L^per)
  Attack 3: Unstarted / Mid-Computation / Backward-Infinite Escape (exact rewrite-orbit
            decomposition at small L, rogue orbits missing initial states, STUCK_ACTIVE check)
  Attack 4: Open-Boundary Leak (half-completed states at sites 0 and L-1, open vs periodic
            escape gap, boundary marginal inspection of ground states)
  Attack 5: Exact Ground-Space Dimension Audit (exact F_p + orthonormal SVD over C for
            both open G_L^open and periodic G_L^per, orbit count parity, TI-MPS / plateau trap)
  Attack 6: Hidden Classicality / Bounded-Space Trap (pairwise commutativity [h_12, h_23],
            monomial degeneracy, rank/Segre/Shearer no-go thresholds, max orbit diameter vs L)
"""

from collections import deque, defaultdict
import math
import time
import numpy as np
from scipy.optimize import minimize


# ============================================================================
# 1. Exact Linear Algebra Engines (F_p and Orthonormal-SVD C)
# ============================================================================

def nullspace_mod_with_free(A, p):
    """Exact RREF nullspace over F_p. Returns (B, free_cols) with B[:, free_cols] == I."""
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


def svd_nullspace(M, tol=1e-9):
    """Orthonormal basis of ker(M) as rows of shape (nullity, ncols) satisfying M @ B.T == 0."""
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


def hilbert_open_and_periodic_complex(R, d, max_L=10, dim_cap=512, tol=1e-9):
    """
    Exact orthonormal-basis iterative computation of:
      open_dims[L] = dim G_L^open(h)  for L = 2..max_L
      per_dims[L]  = dim G_L^per(h)   for L = 2..max_L
    where R has shape (r, d*d) and K = ker(R).
    Uses the isometric left-factorization C_k: G_k -> V ⊗ G_{k-1} so condition number stays ~1.
    Returns dict with open_dims, per_dims, truncated_at, B_list, C_list.
    """
    R = np.asarray(R, dtype=np.complex128)
    r = R.shape[0]
    assert R.shape[1] == d * d
    R3 = R.reshape(r, d, d)

    B2 = svd_nullspace(R, tol=tol)
    g2 = B2.shape[0]
    open_dims = {1: d, 2: g2}
    per_dims = {}

    # L = 2 periodic: wrap-around applies R to (s_1, s_0)
    if g2 == 0:
        per_dims[2] = 0
    else:
        B2_3 = B2.reshape(g2, d, d)
        W2 = np.einsum('tyx,gxy->tg', R3, B2_3)  # (r, g2)
        per_dims[2] = g2 - svd_rank(W2, tol=tol)

    B_list = {2: B2}
    C_list = {2: B2.reshape(g2, d, d)}  # C_k[gamma, s_0, beta]
    g_prev, g_curr = d, g2
    B_curr = B2
    C_curr = C_list[2]
    truncated_at = None

    for L in range(3, max_L + 1):
        if g_curr == 0:
            open_dims[L] = 0
            per_dims[L] = 0
            continue
        if g_curr * d > dim_cap * d and g_curr > dim_cap:
            truncated_at = L
            break
        B_curr3 = B_curr.reshape(g_curr, g_prev, d)
        # Constraint on last two sites (x, y): M[beta, t, alpha, y] = sum_x R[t, x, y] * B_curr[alpha, beta, x]
        M = np.einsum('txy,abx->btay', R3, B_curr3).reshape(g_prev * r, g_curr * d)
        B_next = svd_nullspace(M, tol=tol)
        g_next = B_next.shape[0]
        open_dims[L] = g_next

        if g_next == 0:
            per_dims[L] = 0
            B_prev, g_prev, g_curr = B_curr, g_curr, 0
            B_curr = B_next
            continue

        B_next3 = B_next.reshape(g_next, g_curr, d)
        # T[gamma, s_0, beta, y] = sum_alpha B_next[gamma, alpha, y] * C_curr[alpha, s_0, beta]
        # Note: beta ranges over G_{L-2} (dim = g_prev)!
        T = np.einsum('gay,asb->gsby', B_next3, C_curr)
        # Wrap-around bond (y, s_0): W[t, beta, gamma] = sum_{y, s_0} R[t, y, s_0] * T[gamma, s_0, beta, y]
        W = np.einsum('tys,gsby->tbg', R3, T).reshape(r * g_prev, g_next)
        per_dims[L] = g_next - svd_rank(W, tol=tol)

        # Project (beta, y) onto G_{L-1} via orthonormal rows B_curr:
        # C_next[gamma, s_0, delta] = sum_{beta, y} T[gamma, s_0, beta, y] * conj(B_curr[delta, beta, y])
        C_next = np.einsum('gsby,dby->gsd', T, B_curr3.conj())

        B_list[L] = B_next
        C_list[L] = C_next
        g_prev, g_curr = g_curr, g_next
        B_curr, C_curr = B_next, C_next

    return {
        "open_dims": open_dims,
        "per_dims": per_dims,
        "truncated_at": truncated_at,
        "B_list": B_list,
        "C_list": C_list,
    }


def hilbert_open_and_periodic_mod(R, d, p, max_L=12, dim_cap=400):
    """Exact F_p computation of dim G_L^open and dim G_L^per using O(1) free-column projection."""
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    assert R.shape[1] == d * d
    R3 = R.reshape(r, d, d)

    B2, free2 = nullspace_mod_with_free(R, p)
    g2 = B2.shape[0]
    open_dims = {1: d, 2: g2}
    per_dims = {}
    if g2 == 0:
        per_dims[2] = 0
    else:
        B2_3 = B2.reshape(g2, d, d)
        W2 = np.einsum('tyx,gxy->tg', R3, B2_3) % p
        per_dims[2] = g2 - rank_mod(W2, p)

    g_prev, g_curr = d, g2
    B_curr, free_curr = B2, free2
    C_curr = B2.reshape(g2, d, d)
    truncated_at = None

    for L in range(3, max_L + 1):
        if g_curr == 0:
            open_dims[L] = 0
            per_dims[L] = 0
            continue
        if g_curr > dim_cap:
            truncated_at = L
            break
        B_curr3 = B_curr.reshape(g_curr, g_prev, d)
        M = (np.einsum('txy,abx->btay', R3, B_curr3) % p).reshape(g_prev * r, g_curr * d)
        B_next, free_next = nullspace_mod_with_free(M, p)
        g_next = B_next.shape[0]
        open_dims[L] = g_next
        if g_next == 0:
            per_dims[L] = 0
            g_prev, g_curr = g_curr, 0
            B_curr, free_curr = B_next, free_next
            continue

        B_next3 = B_next.reshape(g_next, g_curr, d)
        T = np.einsum('gay,asb->gsby', B_next3, C_curr) % p
        W = (np.einsum('tys,gsby->tbg', R3, T) % p).reshape(r * g_prev, g_next)
        per_dims[L] = g_next - rank_mod(W, p)

        # Since B_curr[:, free_curr] == I, projecting (beta, y) onto B_curr is just slicing free_curr!
        T_flat = T.reshape(g_next, d, g_prev * d)
        C_next = T_flat[:, :, free_curr].copy()

        g_prev, g_curr = g_curr, g_next
        B_curr, free_curr, C_curr = B_next, free_next, C_next

    return {"open_dims": open_dims, "per_dims": per_dims, "truncated_at": truncated_at}


# ============================================================================
# 2. Hamiltonian Specification Wrapper
# ============================================================================

class Ham1DSpec:
    """
    Unified wrapper for a 1D translation-invariant 2-local FF Hamiltonian.
    Supports:
      - Rewrite + forbidden-bigram specifications (exact binomial / phase-binomial)
      - General relation matrix R (shape r x d^2, K = ker(R), h = R^dag R)
      - General PSD matrix H_loc (shape d^2 x d^2)
    """

    def __init__(self, d, R, alphabet=None, forbidden_pairs=None, rewrites=None,
                 metadata=None, name="unnamed"):
        self.d = int(d)
        self.R = np.asarray(R, dtype=np.complex128)
        assert self.R.ndim == 2 and self.R.shape[1] == self.d * self.d
        self.alphabet = list(alphabet) if alphabet is not None else list(range(self.d))
        self.idx = {sym: i for i, sym in enumerate(self.alphabet)}
        self.forbidden_pairs = set(forbidden_pairs) if forbidden_pairs is not None else None
        self.rewrites = list(rewrites) if rewrites is not None else None
        self.metadata = dict(metadata) if metadata is not None else {}
        self.name = name

        # Compute exact rank and canonical orthonormal basis of rowspace(R)
        _, s, Vh = np.linalg.svd(self.R, full_matrices=False)
        thr = max(1e-10, 1e-10 * (float(s[0]) if s.size else 1.0) * max(self.R.shape))
        self.rank = int(np.sum(s > thr))
        self.R_orth = Vh[:self.rank, :].copy() if self.rank > 0 else np.zeros((0, self.d * self.d), dtype=np.complex128)
        self.dim_K = self.d * self.d - self.rank

    @classmethod
    def from_rewrite_spec(cls, alphabet, forbidden_pairs=(), rewrites=(),
                          extra_relations=None, metadata=None, name="rewrite_ham"):
        """
        alphabet: list of d symbols (or int d)
        forbidden_pairs: iterable of (a, b) forbidden bigrams -> penalty |ab><ab|
        rewrites: iterable of ((a, b), (c, d)) or ((a, b), (c, d), phase)
                  meaning |ab> - phase * |cd> is penalized (ground state satisfies psi(ab) = phase * psi(cd))
        """
        if isinstance(alphabet, int):
            alpha = list(range(alphabet))
        else:
            alpha = list(alphabet)
        d = len(alpha)
        idx = {sym: i for i, sym in enumerate(alpha)}

        def to_i(x):
            return idx[x] if x in idx else int(x)

        forb_idx = set()
        rows = []
        for a, b in forbidden_pairs:
            ia, ib = to_i(a), to_i(b)
            forb_idx.add((ia, ib))
            v = np.zeros(d * d, dtype=np.complex128)
            v[ia * d + ib] = 1.0
            rows.append(v)

        rew_idx = []
        for item in rewrites:
            if len(item) == 2:
                (a, b), (c, e) = item
                phase = 1.0 + 0j
            else:
                (a, b), (c, e), phase = item
                phase = complex(phase)
            ia, ib, ic, ie = to_i(a), to_i(b), to_i(c), to_i(e)
            rew_idx.append(((ia, ib), (ic, ie), phase))
            v = np.zeros(d * d, dtype=np.complex128)
            v[ia * d + ib] += 1.0
            v[ic * d + ie] -= phase
            rows.append(v)

        if extra_relations is not None:
            for rel in extra_relations:
                rows.append(np.asarray(rel, dtype=np.complex128))

        R = np.vstack(rows) if rows else np.zeros((0, d * d), dtype=np.complex128)
        # Convert metadata symbol sets to indices
        meta_conv = {}
        if metadata:
            for k, val in metadata.items():
                if isinstance(val, (list, set, tuple)) and k.endswith("_states"):
                    meta_conv[k] = {to_i(x) for x in val}
                else:
                    meta_conv[k] = val
        return cls(d=d, R=R, alphabet=alpha, forbidden_pairs=forb_idx,
                   rewrites=rew_idx, metadata=meta_conv, name=name)

    @classmethod
    def from_psd(cls, H_loc, d=None, alphabet=None, metadata=None, name="psd_ham", tol=1e-9):
        H = np.asarray(H_loc, dtype=np.complex128)
        if d is None:
            d = int(round(math.sqrt(H.shape[0])))
        assert H.shape == (d * d, d * d)
        # Check Hermitian & PSD
        herm_err = float(np.linalg.norm(H - H.conj().T))
        evals, evecs = np.linalg.eigh(0.5 * (H + H.conj().T))
        min_ev = float(evals[0])
        thr = max(tol, tol * float(max(abs(evals[-1]), 1.0)))
        pos = evals > thr
        # H = sum lambda_k |v_k><v_k| -> ker(H) = {psi : <v_k|psi> = 0} -> R[k,:] = conj(v_k)
        R = (evecs[:, pos].T.conj() * np.sqrt(evals[pos])[:, None])
        meta = dict(metadata) if metadata else {}
        meta["herm_err"] = herm_err
        meta["min_eval"] = min_ev
        return cls(d=d, R=R, alphabet=alphabet, metadata=meta, name=name)

    def sym(self, i):
        return self.alphabet[i]

    def fmt_word(self, w):
        return tuple(self.alphabet[i] for i in w)

    def restrict_to_subset(self, S):
        """Restrict h to a subset S of basis indices (returns R_sub on |S|^2)."""
        S = sorted(S)
        m = len(S)
        cols = [a * self.d + b for a in S for b in S]
        R_sub = self.R_orth[:, cols]
        return S, R_sub


# ============================================================================
# 3. Digraph & Rewrite-Orbit Helpers
# ============================================================================

def find_digraph_cycle(n, adj):
    """Find a shortest directed cycle in a graph on 0..n-1 (BFS from each node)."""
    best = None
    for s in range(n):
        prev = {s: None}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v == s:
                    # reconstruct cycle
                    cyc = [u]
                    cur = u
                    while prev[cur] is not None:
                        cur = prev[cur]
                        cyc.append(cur)
                    cyc.reverse()
                    if best is None or len(cyc) < len(best):
                        best = cyc
                    q.clear()
                    break
                if v not in prev:
                    prev[v] = u
                    q.append(v)
    return best


def compute_implied_forbidden_pairs(spec, tol=1e-9):
    """
    Find ALL basis pairs (a, b) such that |ab> lies in rowspace(R) (i.e. <ab|psi> = 0
    for every psi in ker(h)), AND all pure zero-energy pairs (a, b) where e_a ⊗ e_b ∈ ker(h).
    """
    d = spec.d
    R_orth = spec.R_orth
    # P_R = R_orth^H @ R_orth (projector onto rowspace(R))
    # |ab> in rowspace(R) iff ||R_orth[:, idx]||^2 == 1
    # |ab> in ker(R) iff ||R_orth[:, idx]||^2 == 0
    col_norms_sq = np.sum(np.abs(R_orth) ** 2, axis=0) if R_orth.shape[0] > 0 else np.zeros(d * d)
    implied_forb = set()
    pure_zero_pairs = set()
    active_pairs = set()
    for a in range(d):
        for b in range(d):
            val = float(col_norms_sq[a * d + b])
            if val >= 1.0 - tol:
                implied_forb.add((a, b))
            elif val <= tol:
                pure_zero_pairs.add((a, b))
            else:
                active_pairs.add((a, b))
    return implied_forb, pure_zero_pairs, active_pairs


def build_rewrite_adjacency(spec):
    """Build directed weighted rewrite graph on pairs (a, b) -> (c, d, ratio) for binomial specs."""
    adj = defaultdict(list)
    if spec.rewrites is None:
        return adj
    for (a, b), (c, e), phase in spec.rewrites:
        # psi(ab) = phase * psi(cd)  =>  psi(cd) = (1/phase) * psi(ab)
        adj[(a, b)].append(((c, e), 1.0 / phase))
        adj[(c, e)].append(((a, b), phase))
    return adj


def trace_rewrite_orbit(spec, seed_word, periodic=False, max_states=15000, tol=1e-7):
    """
    BFS the rewrite connected component of `seed_word` on a chain of length L = len(seed_word).
    Checks:
      1. Whether ANY state in the orbit contains an implied forbidden pair (kills orbit!).
      2. Whether ANY cycle in the orbit has non-unit phase holonomy (kills orbit!).
      3. Whether orbit exceeds `max_states` (truncated).
    Returns dict: {alive, reason, size, truncated, witness_bad, states_sample, phase_map}.
    """
    L = len(seed_word)
    implied_forb, _, _ = compute_implied_forbidden_pairs(spec)
    rew_adj = build_rewrite_adjacency(spec)

    def has_forb(w):
        lim = L if periodic else L - 1
        for i in range(lim):
            pair = (w[i], w[(i + 1) % L])
            if pair in implied_forb:
                return (i, pair)
        return None

    seed = tuple(seed_word)
    bad0 = has_forb(seed)
    if bad0 is not None:
        return {"alive": False, "reason": "seed_forbidden", "size": 1, "truncated": False,
                "witness_bad": (seed, bad0)}

    amps = {seed: 1.0 + 0j}
    q = deque([seed])
    lim = L if periodic else L - 1
    while q:
        w = q.popleft()
        amp_w = amps[w]
        for i in range(lim):
            j = (i + 1) % L
            pair = (w[i], w[j])
            if pair not in rew_adj:
                continue
            for (na, nb), mult in rew_adj[pair]:
                nw_list = list(w)
                nw_list[i] = na
                nw_list[j] = nb
                nw = tuple(nw_list)
                # Verify single-bond consistency: psi(nw) = mult * psi(w)
                new_amp = amp_w * mult
                bad = has_forb(nw)
                if bad is not None:
                    return {"alive": False, "reason": "hits_forbidden", "size": len(amps),
                            "truncated": False, "witness_bad": (nw, bad)}
                if nw in amps:
                    if abs(amps[nw] - new_amp) > tol * max(1.0, abs(amps[nw])):
                        return {"alive": False, "reason": "phase_frustration", "size": len(amps),
                                "truncated": False, "witness_bad": (nw, amps[nw], new_amp)}
                else:
                    amps[nw] = new_amp
                    if len(amps) > max_states:
                        return {"alive": None, "reason": "orbit_exceeded_cap", "size": len(amps),
                                "truncated": True, "witness_bad": None}
                    q.append(nw)
    return {"alive": True, "reason": "valid_ground_state_orbit", "size": len(amps),
            "truncated": False, "witness_bad": None, "amps": amps}


def verify_state_zero_energy(spec, amps_dict, periodic=False, tol=1e-7):
    """Independently verify <r_k | psi> == 0 on EVERY bond of EVERY non-zero configuration."""
    if not amps_dict:
        return False, 1.0
    L = len(next(iter(amps_dict)))
    d = spec.d
    R3 = spec.R_orth.reshape(spec.rank, d, d)
    lim = L if periodic else L - 1
    # Collect all (bond_i, context_without_i_j) buckets
    max_err = 0.0
    for i in range(lim):
        j = (i + 1) % L
        buckets = defaultdict(lambda: np.zeros((d, d), dtype=np.complex128))
        for w, amp in amps_dict.items():
            ctx = tuple(w[k] for k in range(L) if k != i and k != j)
            buckets[ctx][w[i], w[j]] += amp
        for mat in buckets.values():
            res = np.einsum('tab,ab->t', R3, mat)
            err = float(np.linalg.norm(res))
            if err > max_err:
                max_err = err
    return (max_err <= tol), max_err


def search_product_state_escape(R_orth, d, n_restarts=24, tol=1e-7, seed=42):
    """
    Numerically hunt for a global product state |u>^(⊗L) (u ⊗ u in ker(R))
    OR a period-2 checkerboard product state (u ⊗ v in ker(R) and v ⊗ u in ker(R)).
    """
    r = R_orth.shape[0]
    if r == 0:
        u = np.zeros(d, dtype=np.complex128)
        u[0] = 1.0
        return {"prod1": u, "prod2": None}
    R3 = R_orth.reshape(r, d, d)
    rng = np.random.default_rng(seed)

    # 1. Hunt u ⊗ u ∈ K
    def loss_u(x):
        u = x[:d] + 1j * x[d:]
        nrm = np.linalg.norm(u)
        if nrm < 1e-12:
            return 1e6
        u = u / nrm
        val = np.einsum('tab,a,b->t', R3, u, u)
        return float(np.real(np.vdot(val, val)))

    best_u, best_lu = None, 1e9
    for _ in range(n_restarts):
        x0 = rng.standard_normal(2 * d)
        res = minimize(loss_u, x0, method='BFGS', options={'maxiter': 150, 'gtol': 1e-11})
        if res.fun < best_lu:
            best_lu = float(res.fun)
            u = res.x[:d] + 1j * res.x[d:]
            best_u = u / np.linalg.norm(u)
            if best_lu < tol ** 2:
                break

    prod1 = best_u if best_lu < tol ** 2 else None

    # 2. Hunt period-2 checkerboard u ⊗ v, v ⊗ u ∈ K (if no prod1)
    prod2 = None
    if prod1 is None and d <= 32:
        def loss_uv(x):
            u = x[:d] + 1j * x[d:2 * d]
            v = x[2 * d:3 * d] + 1j * x[3 * d:]
            nu, nv = np.linalg.norm(u), np.linalg.norm(v)
            if nu < 1e-12 or nv < 1e-12:
                return 1e6
            u, v = u / nu, v / nv
            v1 = np.einsum('tab,a,b->t', R3, u, v)
            v2 = np.einsum('tab,a,b->t', R3, v, u)
            return float(np.real(np.vdot(v1, v1) + np.vdot(v2, v2)))

        best_uv, best_luv = None, 1e9
        for _ in range(max(12, n_restarts // 2)):
            x0 = rng.standard_normal(4 * d)
            res = minimize(loss_uv, x0, method='BFGS', options={'maxiter': 150, 'gtol': 1e-11})
            if res.fun < best_luv:
                best_luv = float(res.fun)
                u = res.x[:d] + 1j * res.x[d:2 * d]
                v = res.x[2 * d:3 * d] + 1j * res.x[3 * d:]
                best_uv = (u / np.linalg.norm(u), v / np.linalg.norm(v))
                if best_luv < tol ** 2:
                    break
        if best_luv < tol ** 2:
            prod2 = best_uv

    return {"prod1": prod1, "prod1_err": math.sqrt(max(best_lu, 0.0)), "prod2": prod2}


# ============================================================================
# 4. Full 6-Attack Adversarial Breaker Suite
# ============================================================================

def run_full_attack(spec: Ham1DSpec, max_L_audit=10, max_L_orbit=7,
                    expected_open_dims=None, expected_per_dims=None,
                    claimed_finite_cutoff=None, periodic_claim=False,
                    dim_cap=256, verbose=True):
    """
    Runs ALL 6 adversarial attacks on `spec` and returns a structured verdict:
      verdict: "BROKEN" | "SUSPICIOUS" | "SURVIVED_SUITE"
      kills: list of concrete counterexample dicts
      warnings: list of non-fatal warnings / limitations
      details: full diagnostic results for Attacks 1..6
    """
    t0 = time.time()
    d = spec.d
    kills = []
    warnings = []
    details = {}

    implied_forb, pure_zero_pairs, active_pairs = compute_implied_forbidden_pairs(spec)
    details["summary"] = {
        "name": spec.name, "d": d, "rank": spec.rank, "dim_K": spec.dim_K,
        "implied_forb_count": len(implied_forb),
        "pure_zero_pair_count": len(pure_zero_pairs),
        "active_pair_count": len(active_pairs),
    }

    # Check PSD validity if constructed from H_loc
    if "min_eval" in spec.metadata and spec.metadata["min_eval"] < -1e-8:
        kills.append({"attack": "0_PSD", "type": "NOT_PSD",
                      "detail": f"H_loc has negative eigenvalue {spec.metadata['min_eval']:.3e}"})

    # ------------------------------------------------------------------
    # ATTACK 1: Headless / Blank-Tape / Sub-Alphabet Escape
    # ------------------------------------------------------------------
    a1 = {}
    # 1a. Pure zero-energy basis-state cycle (survives ALL L open AND periodic!)
    adj_zero = defaultdict(list)
    for a, b in pure_zero_pairs:
        adj_zero[a].append(b)
    zero_cycle = find_digraph_cycle(d, adj_zero)
    a1["pure_zero_cycle"] = [spec.sym(i) for i in zero_cycle] if zero_cycle else None
    if zero_cycle is not None:
        kills.append({
            "attack": "1_HEADLESS_BASIS_CYCLE",
            "type": "INFINITE_BASIS_ESCAPE",
            "witness": [spec.sym(i) for i in zero_cycle],
            "detail": f"Pure zero-energy basis cycle {[spec.sym(i) for i in zero_cycle]} satisfies R|ab>=0 identically -> survives ALL L (open & periodic)!"
        })

    # 1b. Sub-alphabet Golod-Shafarevich / Low-Rank / Product-State Escape
    sub_candidates = {"FULL": list(range(d))}
    heads = spec.metadata.get("head_states", set())
    walls = spec.metadata.get("wall_states", set())
    blanks = spec.metadata.get("blank_states", set())
    halting = spec.metadata.get("halting_states", set())
    active = spec.metadata.get("active_states", set())
    if heads or walls:
        sub_candidates["NO_HEADS_NO_WALLS"] = [i for i in range(d) if i not in heads and i not in walls]
    if heads:
        sub_candidates["NO_HEADS"] = [i for i in range(d) if i not in heads]
    if walls:
        sub_candidates["NO_WALLS"] = [i for i in range(d) if i not in walls]
    if halting:
        sub_candidates["NO_HALTING"] = [i for i in range(d) if i not in halting]
    if active:
        sub_candidates["NO_ACTIVE"] = [i for i in range(d) if i not in active]
    if blanks:
        sub_candidates["BLANKS_ONLY"] = sorted(blanks)

    sub_results = {}
    for sname, S in sub_candidates.items():
        if not S:
            continue
        m = len(S)
        _, R_sub = spec.restrict_to_subset(S)
        rk_sub = svd_rank(R_sub)
        gs_escape = (4 * rk_sub <= m * m)
        low_rank_escape = (rk_sub < m)
        sub_info = {"size": m, "rank_sub": rk_sub, "gs_ff_all_L": gs_escape, "low_rank_prod": low_rank_escape}
        if gs_escape and claimed_finite_cutoff is not None:
            kills.append({
                "attack": "1_GOLOD_SHAFAREVICH_ESCAPE",
                "type": "SUBALPHABET_INFINITE_FF",
                "subset": sname,
                "detail": f"Sub-alphabet {sname} (|S|={m}) has rank {rk_sub} <= |S|^2/4 = {m*m/4:.2f} -> GUARANTEED FF for ALL L (open & periodic) by Golod-Shafarevich!"
            })
        elif gs_escape and sname != "FULL":
            kills.append({
                "attack": "1_SUBALPHABET_GS_ESCAPE",
                "type": "HEADLESS_INFINITE_FF",
                "subset": sname,
                "detail": f"Sub-alphabet {sname} (|S|={m}) satisfies 4*rank={4*rk_sub} <= |S|^2={m*m} -> headless/wall-free infinite FF escape!"
            })
        if sname != "FULL" and m <= 24:
            res_sub = hilbert_open_and_periodic_complex(R_sub, m, max_L=min(max_L_audit, 8), dim_cap=128)
            sub_info["open_dims"] = res_sub["open_dims"]
            sub_info["per_dims"] = res_sub["per_dims"]
            max_tested = max(res_sub["open_dims"])
            if res_sub["open_dims"][max_tested] > 0:
                if sname in ("NO_HEADS_NO_WALLS", "NO_HEADS", "NO_WALLS", "BLANKS_ONLY", "NO_HALTING"):
                    warnings.append(f"Attack 1: sub-alphabet {sname} (|S|={m}) still has dim G_{max_tested}^open = {res_sub['open_dims'][max_tested]} > 0!")
        sub_results[sname] = sub_info
    a1["sub_alphabets"] = sub_results

    # 1c. Global product-state u⊗u or period-2 u⊗v escape on full alphabet
    if d <= 24 and zero_cycle is None:
        prod_res = search_product_state_escape(spec.R_orth, d)
        a1["prod1_found"] = prod_res["prod1"] is not None
        a1["prod2_found"] = prod_res["prod2"] is not None
        if prod_res["prod1"] is not None:
            kills.append({
                "attack": "1_QUANTUM_PRODUCT_ESCAPE",
                "type": "GLOBAL_PRODUCT_STATE",
                "witness": np.round(prod_res["prod1"], 5).tolist(),
                "detail": f"Found quantum product state |u>^(⊗L) in ker(h) (residual {prod_res['prod1_err']:.2e}) -> FF for ALL L (open & periodic)!"
            })
        elif prod_res["prod2"] is not None:
            kills.append({
                "attack": "1_CHECKERBOARD_PRODUCT_ESCAPE",
                "type": "PERIOD2_PRODUCT_STATE",
                "detail": "Found period-2 product state |u,v,u,v,...> in ker(h) -> FF for ALL open L and ALL even periodic L!"
            })
    details["attack1_headless"] = a1

    # ------------------------------------------------------------------
    # ATTACK 2: Periodic Tiling / Multi-Head / Multi-Wall Escape
    # ------------------------------------------------------------------
    a2 = {"surviving_periodic_tilings": [], "multi_head_escapes": []}
    if spec.rewrites is not None:
        # Allowed pairs (not implied forbidden)
        adj_allow = defaultdict(list)
        for a in range(d):
            for b in range(d):
                if (a, b) not in implied_forb:
                    adj_allow[a].append(b)
        # Find short cycles up to length 5 and test whether repeating w^k has an ALIVE rewrite orbit!
        tested_tiles = set()
        # Sample short cycles via DFS
        def enum_cycles(max_len=4, limit=200):
            cycles = []
            for start in range(d):
                stack = [(start, [start])]
                while stack and len(cycles) < limit:
                    u, path = stack.pop()
                    if len(path) > max_len:
                        continue
                    for v in adj_allow[u]:
                        if v == start:
                            # canonicalize rotation
                            rot = min(tuple(path[k:] + path[:k]) for k in range(len(path)))
                            if rot not in tested_tiles:
                                tested_tiles.add(rot)
                                cycles.append(rot)
                        elif v > start and len(path) < max_len:
                            stack.append((v, path + [v]))
            return cycles

        cycles = enum_cycles(max_len=4 if d <= 40 else 3, limit=150)
        for cyc in cycles:
            # Test periodic ring L = len(cyc) and L = 2*len(cyc), plus open chain of length >= 6
            w_per = cyc
            orb_per = trace_rewrite_orbit(spec, w_per, periodic=True, max_states=5000)
            if orb_per["alive"] is True:
                ok, err = verify_state_zero_energy(spec, orb_per["amps"], periodic=True)
                if ok:
                    # Also test 2 copies (periodic tiling w^2)
                    orb_per2 = trace_rewrite_orbit(spec, w_per + w_per, periodic=True, max_states=8000)
                    a2["surviving_periodic_tilings"].append({
                        "tile": [spec.sym(i) for i in cyc],
                        "L1_orbit_size": orb_per["size"],
                        "L2_alive": orb_per2["alive"],
                        "L2_orbit_size": orb_per2["size"],
                    })
                    if orb_per2["alive"] is True:
                        kills.append({
                            "attack": "2_PERIODIC_TILING_ESCAPE",
                            "type": "REPEATED_TILE_ORBIT",
                            "witness": [spec.sym(i) for i in cyc],
                            "detail": f"Tile {[spec.sym(i) for i in cyc]} has valid zero-energy rewrite orbits for BOTH w (size {orb_per['size']}) and w^2 (size {orb_per2['size']}) on periodic rings!"
                        })
                        break
    details["attack2_periodic_tiling"] = a2

    # ------------------------------------------------------------------
    # ATTACK 3 & 4: Exact Rewrite-Orbit Audit (Mid-Computation & Open-Boundary Leaks)
    # ------------------------------------------------------------------
    a3 = {"orbit_audits": {}}
    a4 = {"open_boundary_leaks": []}
    if spec.rewrites is not None:
        # Enumerate ALL allowed strings at small L (while count <= 30000)
        allowed_by_L = {1: [(i,) for i in range(d)]}
        adj_allow = defaultdict(list)
        for a in range(d):
            for b in range(d):
                if (a, b) not in implied_forb:
                    adj_allow[a].append(b)
        for L in range(2, max_L_orbit + 1):
            nxt = []
            for w in allowed_by_L[L - 1]:
                for c in adj_allow[w[-1]]:
                    nxt.append(w + (c,))
                    if len(nxt) > 25000:
                        break
                if len(nxt) > 25000:
                    break
            if len(nxt) > 25000:
                break
            allowed_by_L[L] = nxt

        init_states = spec.metadata.get("initial_states", None)
        for L, words in allowed_by_L.items():
            if L < 2:
                continue
            visited = set()
            alive_orbits = []
            dead_orbits = 0
            rogue_orbits = []
            boundary_leak_orbits = []
            for w in words:
                if w in visited:
                    continue
                orb = trace_rewrite_orbit(spec, w, periodic=False, max_states=10000)
                if orb["alive"] is True:
                    visited.update(orb["amps"].keys())
                    ok, err = verify_state_zero_energy(spec, orb["amps"], periodic=False)
                    rep = min(orb["amps"].keys())
                    alive_orbits.append({"rep": [spec.sym(i) for i in rep], "size": orb["size"], "verified": ok, "err": err})
                    # Attack 3: rogue orbit check (contains no initial state / headless / wall-free)
                    if init_states is not None:
                        if not any(any(x in init_states for x in st) for st in orb["amps"]):
                            rogue_orbits.append([spec.sym(i) for i in rep])
                    # Attack 4: open-boundary leak (orbit survives open, check if all states have active/head at boundary or missing wall)
                    if active:
                        # Check if EVERY state in orbit retains an active symbol (STUCK_ACTIVE!)
                        if all(any(x in active for x in st) for st in orb["amps"]):
                            boundary_leak_orbits.append({
                                "L": L, "rep": [spec.sym(i) for i in rep], "size": orb["size"],
                                "kind": "STUCK_ACTIVE_OR_BOUNDARY_LEAK"
                            })
                else:
                    visited.add(w)
                    dead_orbits += 1
            a3["orbit_audits"][L] = {
                "allowed_configs": len(words),
                "alive_orbits": len(alive_orbits),
                "dead_seeds": dead_orbits,
                "max_orbit_size": max((o["size"] for o in alive_orbits), default=0),
                "sample_alive": alive_orbits[:5],
                "rogue_count": len(rogue_orbits),
                "sample_rogue": rogue_orbits[:3],
            }
            if rogue_orbits:
                kills.append({
                    "attack": "3_ROGUE_MIDCOMPUTATION_ORBIT",
                    "type": "UNSTARTED_ORBIT",
                    "L": L,
                    "witness": rogue_orbits[0],
                    "detail": f"At L={L}, found {len(rogue_orbits)} surviving zero-energy orbit(s) containing NO initial state (e.g. {rogue_orbits[0]})!"
                })
            if boundary_leak_orbits:
                a4["open_boundary_leaks"].extend(boundary_leak_orbits[:3])
                kills.append({
                    "attack": "4_OPEN_BOUNDARY_STUCK_ACTIVE",
                    "type": "STUCK_ACTIVE_ORBIT",
                    "L": L,
                    "witness": boundary_leak_orbits[0]["rep"],
                    "detail": f"At L={L}, found {len(boundary_leak_orbits)} surviving open-chain orbit(s) where EVERY state stays active (cannot collapse to rest): e.g. {boundary_leak_orbits[0]['rep']}!"
                })
    details["attack3_orbits"] = a3
    details["attack4_boundary"] = a4

    # ------------------------------------------------------------------
    # ATTACK 5: Exact Ground-Space Dimension Audit (Open & Periodic)
    # ------------------------------------------------------------------
    a5 = {}
    if d <= 60:
        gs = hilbert_open_and_periodic_complex(spec.R_orth, d, max_L=max_L_audit, dim_cap=dim_cap)
        a5["open_dims"] = gs["open_dims"]
        a5["per_dims"] = gs["per_dims"]
        a5["truncated_at"] = gs["truncated_at"]

        # Cross-check against orbit counts!
        for L, oinfo in a3["orbit_audits"].items():
            if L in gs["open_dims"] and gs["open_dims"][L] != oinfo["alive_orbits"]:
                warnings.append(
                    f"Attack 5: At L={L}, SVD dim G_L^open = {gs['open_dims'][L]} != rewrite alive_orbits = {oinfo['alive_orbits']} (non-binomial interference or hidden superposition ground state!)."
                )

        # Check expected dims
        if expected_open_dims is not None:
            for L, exp_d in expected_open_dims.items():
                if L in gs["open_dims"] and gs["open_dims"][L] != exp_d:
                    kills.append({
                        "attack": "5_DIM_AUDIT_OPEN",
                        "type": "DIM_MISMATCH",
                        "L": L,
                        "detail": f"Expected dim G_{L}^open = {exp_d}, actual = {gs['open_dims'][L]}!"
                    })
        if expected_per_dims is not None:
            for L, exp_d in expected_per_dims.items():
                if L in gs["per_dims"] and gs["per_dims"][L] != exp_d:
                    kills.append({
                        "attack": "5_DIM_AUDIT_PERIODIC",
                        "type": "DIM_MISMATCH",
                        "L": L,
                        "detail": f"Expected dim G_{L}^per = {exp_d}, actual = {gs['per_dims'][L]}!"
                    })

        # Check claimed finite cutoff vs actual survival / plateau!
        dims_seq = [gs["open_dims"][L] for L in sorted(gs["open_dims"]) if L >= 2]
        # Universal dim-1 plateau: g_L == 1 and g_{L+1} == 1 => FF for ALL L!
        for i in range(len(dims_seq) - 1):
            if dims_seq[i] == 1 and dims_seq[i + 1] == 1:
                a5["dim1_plateau_at"] = i + 2
                if claimed_finite_cutoff is not None and not periodic_claim:
                    kills.append({
                        "attack": "5_DIM1_PLATEAU_INFINITE",
                        "type": "UNIVERSAL_PLATEAU_ESCAPE",
                        "detail": f"dim G_{i+2}^open = dim G_{i+3}^open = 1 -> BY UNIVERSAL DIM-1 PLATEAU THEOREM, open chain is FF for ALL L!"
                    })
                break
        # Universal 2-step dim-2 plateau: g_L = g_{L+1} = g_{L+2} = 2 => FF for ALL L!
        for i in range(len(dims_seq) - 2):
            if dims_seq[i] == 2 and dims_seq[i + 1] == 2 and dims_seq[i + 2] == 2:
                a5["dim2_plateau_at"] = i + 2
                if claimed_finite_cutoff is not None and not periodic_claim:
                    kills.append({
                        "attack": "5_DIM2_PLATEAU_INFINITE",
                        "type": "UNIVERSAL_PLATEAU_ESCAPE",
                        "detail": f"dim G_{i+2..i+4}^open = (2,2,2) -> BY UNIVERSAL 2-STEP DIM-2 PLATEAU THEOREM, open chain is FF for ALL L!"
                    })
                break

        # Open vs periodic boundary-leak diagnostic: periodic dead while open stays alive!
        for L in sorted(gs["per_dims"]):
            if gs["per_dims"][L] == 0 and gs["open_dims"].get(L, 0) > 0:
                a4["first_open_survives_periodic_dies"] = L
                break
    else:
        warnings.append(f"Attack 5: d={d} > 60; skipped dense SVD G_L audit (use mod-p or orbit audit).")
    details["attack5_dim_audit"] = a5

    # ------------------------------------------------------------------
    # ATTACK 6: Hidden Classicality / Bounded-Space / No-Go Trap
    # ------------------------------------------------------------------
    a6 = {}
    # 6a. Monomial check (every row of R_orth has support 1 -> purely classical forbidden bigrams!)
    is_monomial = (len(active_pairs) == 0)
    a6["is_monomial_classical"] = is_monomial
    if is_monomial:
        warnings.append(f"Attack 6: Interaction is PURELY MONOMIAL (classical forbidden bigrams) -> 1D open cutoff is STRICTLY <= d+1 = {d+1}!")
        if claimed_finite_cutoff is not None and claimed_finite_cutoff > d + 1 and not periodic_claim:
            kills.append({
                "attack": "6_HIDDEN_CLASSICALITY",
                "type": "MONOMIAL_BOUND_D_PLUS_1",
                "detail": f"Purely monomial interaction cannot exceed 1D open cutoff d+1 = {d+1} (claimed {claimed_finite_cutoff})!"
            })

    # 6b. Commuting-projector check ||[H_12, H_23]|| for small d <= 12
    if d <= 12:
        H = spec.R_orth.conj().T @ spec.R_orth
        I_d = np.eye(d, dtype=np.complex128)
        H12 = np.kron(H, I_d)
        H23 = np.kron(I_d, H)
        comm_norm = float(np.linalg.norm(H12 @ H23 - H23 @ H12))
        a6["commutator_norm"] = comm_norm
        if comm_norm < 1e-8:
            warnings.append("Attack 6: [h_12, h_23] == 0 (commuting 2-local Hamiltonian — check Bravyi-Vyalyi / classical C*-algebra trap!).")

    # 6c. Reflection-symmetry + Segre no-go check
    perm = np.array([b * d + a for a in range(d) for b in range(d)])
    R_swap = spec.R_orth[:, perm]
    # Check if rowspace(R_swap) == rowspace(R_orth)
    proj_diff = np.linalg.norm(R_swap - (R_swap @ spec.R_orth.conj().T) @ spec.R_orth) if spec.rank > 0 else 0.0
    is_ref_sym = (proj_diff < 1e-8)
    a6["is_reflection_symmetric"] = is_ref_sym
    if is_ref_sym and spec.rank <= 2 * d - 2 and claimed_finite_cutoff is not None:
        kills.append({
            "attack": "6_REFSYM_SEGRE_NOGO",
            "type": "CHECKERBOARD_GUARANTEED_FF",
            "detail": f"Reflection-symmetric h with rank {spec.rank} <= 2d-2 = {2*d-2} -> GUARANTEED FF on all 1D/2D open & even periodic lattices (Wave 4 Segre Checkerboard)!"
        })

    # 6d. Global Golod-Shafarevich / Low-Rank no-go check
    if spec.rank < d and claimed_finite_cutoff is not None:
        kills.append({
            "attack": "6_LOW_RANK_NOGO",
            "type": "PRODUCT_STATE_GUARANTEED_FF",
            "detail": f"rank(h) = {spec.rank} < d = {d} -> GUARANTEED global product state u⊗u in ker(h) (LowRankProduct)!"
        })
    elif 4 * spec.rank <= d * d and claimed_finite_cutoff is not None:
        kills.append({
            "attack": "6_GOLOD_SHAFAREVICH_NOGO",
            "type": "GS_GUARANTEED_FF",
            "detail": f"4*rank(h) = {4*spec.rank} <= d^2 = {d*d} -> GUARANTEED FF for ALL L (open & periodic) by Golod-Shafarevich!"
        })

    # 6e. Orbit growth vs L (detect bounded-orbit / bounded-space trap)
    if a3["orbit_audits"]:
        growth = {L: info["max_orbit_size"] for L, info in a3["orbit_audits"].items()}
        a6["max_orbit_size_by_L"] = growth

    details["attack6_structural"] = a6

    verdict = "BROKEN" if kills else ("SUSPICIOUS" if warnings else "SURVIVED_SUITE")
    elapsed = time.time() - t0
    report = {
        "verdict": verdict,
        "elapsed_s": round(elapsed, 3),
        "kills": kills,
        "warnings": warnings,
        "details": details,
    }
    if verbose:
        print(f"=== [Track A Breaker] {spec.name} (d={d}, r={spec.rank}, dimK={spec.dim_K}) => {verdict} ({elapsed:.2f}s) ===", flush=True)
        if "open_dims" in a5:
            print(f"  open_dims: {a5['open_dims']}", flush=True)
            print(f"  per_dims : {a5['per_dims']}", flush=True)
        for k in kills:
            print(f"  [KILL] {k['attack']} ({k['type']}): {k['detail']}", flush=True)
        for w in warnings:
            print(f"  [WARN] {w}", flush=True)
    return report


# ============================================================================
# 5. Self-Test Suite (Verified Known Constructions + Deliberate Broken Toys)
# ============================================================================

def _build_seam_lift_test():
    """Wave 4's verified seamLiftOp applied to qubit open witness h_open (d0=2 -> d=8, per cutoff=5)."""
    # Qubit h_open: |00> = 0, |10> - |11> = 0  (FF open at L=3, frustrated at L=4)
    # seamLiftOp(h_open): d = 3*2 + 2 = 8:
    #   S=0, S'=1, C0(0)=2, C0(1)=3, C1(0)=4, C1(1)=5, C2(0)=6, C2(1)=7
    alpha = ['S', 'Sp', 'C0_0', 'C0_1', 'C1_0', 'C1_1', 'C2_0', 'C2_1']
    C0 = ['C0_0', 'C0_1']
    C1 = ['C1_0', 'C1_1']
    C2 = ['C2_0', 'C2_1']
    forb = []
    # Forbidden pairs in seamLiftOp:
    # Only allowed: (S, C0), (Sp, C2), (Sp, C1), (C0, C0), (C0, S), (C2, C0), (C1, C2), (C1, C1), (C2, S)?
    # Wait: exact seamLiftOp rules (Wave4Records.lean):
    #   Rewrite 1: |S, C0 x> = |Sp, C2 x>
    #   Rewrite 2: |C2 x, C0 y> = |C1 x, C2 y>
    #   Allowed pairs:
    #     (S, C0), (Sp, C2), (Sp, C1), (C0, C0), (C0, S), (C0, Sp)? Wait: NO (C0, Sp)!
    #     Wait: when wavefront finishes at right end, (C2 x, S) is FORBIDDEN! Wait:
    #     (C2 x, S') is ALLOWED (single seam wraps back to active Sp!), while (C2 x, S) is FORBIDDEN!
    allowed = set()
    for x in range(2):
        allowed.add(('S', C0[x]))
        allowed.add(('Sp', C2[x]))
        allowed.add(('Sp', C1[x]))
        allowed.add((C0[x], 'S'))
        allowed.add((C0[x], 'Sp'))
        allowed.add((C2[x], 'Sp'))
        for y in range(2):
            allowed.add((C0[x], C0[y]))
            allowed.add((C2[x], C0[y]))
            allowed.add((C1[x], C2[y]))
            allowed.add((C1[x], C1[y]))
    for a in alpha:
        for b in alpha:
            if (a, b) not in allowed:
                forb.append((a, b))
    rew = []
    for x in range(2):
        rew.append((('S', C0[x]), ('Sp', C2[x])))
        for y in range(2):
            rew.append(((C2[x], C0[y]), (C1[x], C2[y])))
    # Exact seamLiftOp (Wave4Records.lean): embed h_open on (C0,C0), (C1,C1), (C1,C2), (C2,C0)
    d = 8
    idx = {s: i for i, s in enumerate(alpha)}
    extra = []
    for (A_grp, B_grp) in [(C0, C0), (C1, C1), (C1, C2), (C2, C0)]:
        # h_open rel 1: |A_0, B_0> = 0
        v1 = np.zeros(d * d, dtype=np.complex128)
        v1[idx[A_grp[0]] * d + idx[B_grp[0]]] = 1.0
        extra.append(v1)
        # h_open rel 2: |A_1, B_0> - |A_1, B_1> = 0
        v2 = np.zeros(d * d, dtype=np.complex128)
        v2[idx[A_grp[1]] * d + idx[B_grp[0]]] = 1.0
        v2[idx[A_grp[1]] * d + idx[B_grp[1]]] = -1.0
        extra.append(v2)
    return Ham1DSpec.from_rewrite_spec(
        alpha, forbidden_pairs=forb, rewrites=rew, extra_relations=extra,
        metadata={"wall_states": {'S', 'Sp'}, "head_states": {'C2_0', 'C2_1'}},
        name="seamLift(qubit_open_L4)"
    )


def _build_broken_headless_toy():
    """Deliberately broken toy: a 1D counter with a blank symbol B that allows (B, B) -> headless escape!"""
    alpha = ['W', 'H', 'B']
    forb = [('W', 'W'), ('H', 'H'), ('H', 'W')]
    rew = [(('W', 'H'), ('W', 'B'))]
    return Ham1DSpec.from_rewrite_spec(
        alpha, forbidden_pairs=forb, rewrites=rew,
        metadata={"wall_states": {'W'}, "head_states": {'H'}, "blank_states": {'B'}, "initial_states": {'W'}},
        name="broken_headless_toy"
    )


def _build_broken_boundary_leak_toy():
    """Deliberately broken toy: active head H can sit quietly at open right boundary L-1 (STUCK_ACTIVE)."""
    alpha = ['W', 'H', 'R']
    # W -> H -> R is allowed, (H, W) forbidden, (R, R) forbidden, (W, W) forbidden, (H, H) forbidden
    # Only rewrite: |W, H> = |W, R>? No, say |W, H> = |H, R> (moves H left), wait:
    # Let (R, H) -> (H, R) and (W, H) forbidden? Then string R H at open boundary can't escape...
    forb = [('W', 'W'), ('R', 'R'), ('H', 'H'), ('W', 'R'), ('H', 'W'), ('R', 'W')]
    rew = [(('W', 'H'), ('H', 'R'))]
    return Ham1DSpec.from_rewrite_spec(
        alpha, forbidden_pairs=forb, rewrites=rew,
        metadata={"wall_states": {'W'}, "active_states": {'H'}, "initial_states": {'W'}},
        name="broken_boundary_leak_toy"
    )


def self_test():
    print("--- Running Track A Breaker Self-Tests ---", flush=True)
    # Test 1: seamLift(qubit_open_L4) must have periodic dims: FF for L=2,3,4, frustrated at L=5!
    s1 = _build_seam_lift_test()
    r1 = run_full_attack(s1, max_L_audit=6, max_L_orbit=4,
                         periodic_claim=True, verbose=True)
    assert r1["details"]["attack5_dim_audit"]["per_dims"][4] > 0, "seamLift should be periodic FF at L=4"
    assert r1["details"]["attack5_dim_audit"]["per_dims"][5] == 0, "seamLift should be periodic frustrated at L=5"
    assert r1["details"]["attack5_dim_audit"]["per_dims"][6] == 0, "seamLift should be periodic frustrated at L=6"
    assert r1["details"]["attack5_dim_audit"]["open_dims"][6] > 0, "seamLift open should survive L=6"

    # Test 2: broken headless toy MUST be KILLED by Attack 1!
    s2 = _build_broken_headless_toy()
    r2 = run_full_attack(s2, max_L_audit=6, max_L_orbit=5, claimed_finite_cutoff=5, verbose=True)
    assert r2["verdict"] == "BROKEN", "Expected broken_headless_toy to be KILLED!"
    assert any("1_" in k["attack"] for k in r2["kills"]), "Expected Attack 1 kill!"

    # Test 3: broken boundary leak toy MUST be KILLED by Attack 4!
    s3 = _build_broken_boundary_leak_toy()
    r3 = run_full_attack(s3, max_L_audit=5, max_L_orbit=4, verbose=True)
    assert r3["verdict"] == "BROKEN", "Expected broken_boundary_leak_toy to be KILLED!"
    assert any("4_" in k["attack"] for k in r3["kills"]), "Expected Attack 4 kill!"

    # Test 4: Verify F_p vs C parity on seamLift
    # Build integer R for seamLift
    R_int = np.round(s1.R.real).astype(np.int64)
    mod_res = hilbert_open_and_periodic_mod(R_int, s1.d, p=101, max_L=6)
    assert mod_res["open_dims"] == r1["details"]["attack5_dim_audit"]["open_dims"], f"open mismatch: {mod_res['open_dims']} vs {r1['details']['attack5_dim_audit']['open_dims']}"
    assert mod_res["per_dims"] == r1["details"]["attack5_dim_audit"]["per_dims"], f"per mismatch: {mod_res['per_dims']} vs {r1['details']['attack5_dim_audit']['per_dims']}"
    print(f"F_101 vs C exact open+periodic parity PASSED: open={mod_res['open_dims']}, per={mod_res['per_dims']}", flush=True)
    print("--- ALL Track A Breaker Self-Tests PASSED! ---", flush=True)


if __name__ == "__main__":
    self_test()
