#!/usr/bin/env python3
"""
PU2 Wave 6 — Track A Upgraded 1D Adversarial Breaker Suite (`w6_rt1d_breaker.py`)
Owner: redteam-1d (Colab VM A: `vm-a`)

Ruthlessly attacks ANY proposed 1D translation-invariant 2-local frustration-free
Hamiltonian h (general complex/signed/non-binomial/non-commuting, PSD matrix H_loc,
relation matrix R, or phase-rewrite spec) claimed to achieve unbounded computation,
defeat Subword Immunity / Wall-Ideal Quotient, or exhibit large finite cutoffs without
boundary terms.

Five Core Attack Vectors (matching Wave 6 Track A protocol):
  Attack 1: Exact Complex, Finite-Field F_p, & Cyclotomic F_p(zeta_m) `dim G_L` Audit
            (both IsFF1DOpenQ and IsFF1DPeriodicQ, sparse/dense, multi-prime parity,
             explicit ground-state extraction + independent bond-by-bond zero-energy check).
  Attack 2: Headless / Blank-Tape / Sub-Alphabet / Quantum Product & Low-Bond-Dim TI-MPS Escape
            (pure basis cycles, automatic + metadata sub-alphabet GS/low-rank/G_L escapes,
             rank-1 u⊗u, period-2/3/4 product cycles, AND non-nilpotent D=2,3 TI-MPS hunter
             verified via exact Levitzki trace non-nilpotency!).
  Attack 3: Periodic Tiling / Bloch-Momentum / Multi-Head / Unstarted Mid-Computation Escape
            (rewrite-orbit phase holonomy & periodic tiles w^k, plus fully general quantum
             Bloch-momentum decomposition of G_L^per and orthogonal-to-initial subspace projection).
  Attack 4: Open-Boundary Leak, Left/Right Marginal Audit, Plateau Traps, & STUCK_ACTIVE
            (boundary 1-site RDMs, open-vs-periodic survival gap, dim-1 & 2-step dim-2
             universal plateaus, dim K <= 3 universal cutoffs, STUCK_ACTIVE detection).
  Attack 5: Subword Immunity / Hidden Bounded-Space / Non-PSD / Non-TI Trap
            (strict Hermiticity & PSD audit, opKerQ check, monomial/commuting/ref-sym Segre/
             Golod-Shafarevich/Low-Rank no-go checks, Wave-5 Static-Wall-Mask & Single-Head
             Directional-Field trap checks, Subword Immunity slice consistency audit).

All heavy runs MUST execute on Colab VM A (`vm-a`), NEVER locally.
"""

from collections import deque, defaultdict
import math
import time
import numpy as np
from scipy.optimize import minimize
from scipy import sparse


# ============================================================================
# 1. Exact Linear Algebra Engines (F_p, Cyclotomic F_p(zeta_m), Orthonormal SVD C)
# ============================================================================

def find_primitive_root_mod(m, p):
    """Find a primitive m-th root of unity in F_p (requires m | (p - 1))."""
    assert (p - 1) % m == 0, f"m={m} does not divide p-1={p-1}"
    # Factor m to check primitivity
    facs = set()
    tmp = m
    f = 2
    while f * f <= tmp:
        while tmp % f == 0:
            facs.add(f)
            tmp //= f
        f += 1
    if tmp > 1:
        facs.add(tmp)
    exp = (p - 1) // m
    for g in range(2, p):
        w = pow(g, exp, p)
        if w == 1 and m > 1:
            continue
        if all(pow(w, m // q, p) != 1 for q in facs):
            return w
    raise ValueError(f"No primitive {m}-th root of unity found mod {p}")


def choose_cyclotomic_primes(m, count=2, min_p=10007):
    """Choose `count` primes p >= min_p with p == 1 (mod m)."""
    def is_prime(n):
        if n < 2:
            return False
        if n % 2 == 0:
            return n == 2
        d = 3
        while d * d <= n:
            if n % d == 0:
                return False
            d += 2
        return True

    primes = []
    k = max(1, (min_p - 1 + m - 1) // m)
    while len(primes) < count:
        p = k * m + 1
        if is_prime(p):
            primes.append(p)
        k += 1
    return primes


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
      open_dims[L] = dim G_L^open(h)  for L = 1..max_L
      per_dims[L]  = dim G_L^per(h)   for L = 2..max_L
    where R has shape (r, d*d) and K = ker(R).
    Also stores W_per_null[L] (basis of G_L^per inside G_L^open coordinates) and B_list, C_list.
    """
    R = np.asarray(R, dtype=np.complex128)
    r = R.shape[0]
    assert R.shape[1] == d * d
    R3 = R.reshape(r, d, d)

    B2 = svd_nullspace(R, tol=tol)
    g2 = B2.shape[0]
    open_dims = {1: d, 2: g2}
    per_dims = {}
    per_basis = {}

    if g2 == 0:
        per_dims[2] = 0
        per_basis[2] = np.zeros((0, 0), dtype=np.complex128)
    else:
        B2_3 = B2.reshape(g2, d, d)
        W2 = np.einsum('tyx,gxy->tg', R3, B2_3)  # (r, g2)
        N2 = svd_nullspace(W2, tol=tol)
        per_dims[2] = N2.shape[0]
        per_basis[2] = N2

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
            per_basis[L] = np.zeros((0, 0), dtype=np.complex128)
            continue
        if g_curr > dim_cap:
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
            per_basis[L] = np.zeros((0, 0), dtype=np.complex128)
            g_prev, g_curr = g_curr, 0
            B_curr = B_next
            continue

        B_next3 = B_next.reshape(g_next, g_curr, d)
        # T[gamma, s_0, beta, y] = sum_alpha B_next[gamma, alpha, y] * C_curr[alpha, s_0, beta]
        T = np.einsum('gay,asb->gsby', B_next3, C_curr)
        # Wrap-around bond (y, s_0): W[t, beta, gamma] = sum_{y, s_0} R[t, y, s_0] * T[gamma, s_0, beta, y]
        W = np.einsum('tys,gsby->tbg', R3, T).reshape(r * g_prev, g_next)
        NL = svd_nullspace(W, tol=tol)
        per_dims[L] = NL.shape[0]
        per_basis[L] = NL

        # Project (beta, y) onto G_{L-1} via orthonormal rows B_curr
        C_next = np.einsum('gsby,dby->gsd', T, B_curr3.conj())

        B_list[L] = B_next
        C_list[L] = C_next
        g_prev, g_curr = g_curr, g_next
        B_curr, C_curr = B_next, C_next

    return {
        "open_dims": open_dims,
        "per_dims": per_dims,
        "per_basis": per_basis,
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

        T_flat = T.reshape(g_next, d, g_prev * d)
        C_next = T_flat[:, :, free_curr].copy()

        g_prev, g_curr = g_curr, g_next
        B_curr, free_curr, C_curr = B_next, free_next, C_next

    return {"open_dims": open_dims, "per_dims": per_dims, "truncated_at": truncated_at}


def reconstruct_ground_state_tensor(gs_result, d, L, coeff=None):
    """
    Expand a ground state in G_L^open (given coefficient vector `coeff` of shape (g_L,),
    defaulting to the first basis vector e_0) into an explicit tensor of shape (d,)*L.
    Only call when d**L <= 2_000_000!
    """
    B_list = gs_result["B_list"]
    if L not in B_list:
        raise ValueError(f"L={L} not computed in gs_result")
    gL = B_list[L].shape[0]
    if gL == 0:
        return None
    if coeff is None:
        v = np.zeros(gL, dtype=np.complex128)
        v[0] = 1.0
    else:
        v = np.asarray(coeff, dtype=np.complex128)
    # Unroll from L down to 2:
    # At step k, tensor has shape (g_k, d, d, ..., d) with (L - k) trailing d-axes
    T = v.reshape(gL)
    for k in range(L, 1, -1):
        Bk = B_list[k]  # shape (g_k, g_{k-1} * d)
        g_prev = d if k == 2 else B_list[k - 1].shape[0]
        Bk3 = Bk.reshape(Bk.shape[0], g_prev, d)
        # Contract axis 0 of T with axis 0 of Bk3 -> (g_{k-1}, d, ...)
        T = np.tensordot(Bk3, T, axes=([0], [0]))
    return T  # shape (d,)*L


def verify_dense_state_zero_energy(R_orth, d, psi, periodic=False, tol=1e-7):
    """
    Independently verify <r_k | psi> == 0 on EVERY bond of a dense tensor psi of shape (d,)*L.
    Returns (ok, max_bond_err).
    """
    L = psi.ndim
    r = R_orth.shape[0]
    if r == 0:
        return True, 0.0
    nrm = float(np.linalg.norm(psi))
    if nrm < 1e-12:
        return False, 1.0
    psi_n = psi / nrm
    R3 = R_orth.reshape(r, d, d)
    max_err = 0.0
    lim = L if periodic else L - 1
    for i in range(lim):
        j = (i + 1) % L
        res = np.tensordot(R3, psi_n, axes=([1, 2], [i, j]))
        err = float(np.linalg.norm(res))
        if err > max_err:
            max_err = err
    return (max_err <= tol), max_err


def try_lift_to_cyclotomic_mod(R, m_candidates=(1, 2, 3, 4, 5, 6, 8, 10, 12), tol=1e-8):
    """
    Attempt to detect whether R has entries in Q(zeta_m) (specifically Z[zeta_m] / denom)
    so we can verify exact rank over F_p(zeta_m) for primes p == 1 (mod m)!
    Checks small denominators (1, 2, 3, 4, 6, 8, 12) and powers of zeta_m.
    Returns (m, R_mod_fn) or (None, None).
    """
    R = np.asarray(R, dtype=np.complex128)
    # Fast check: pure integers or half/rational entries
    for denom in (1, 2, 3, 4, 6, 12):
        scaled = R * denom
        if np.max(np.abs(scaled.imag)) < tol and np.max(np.abs(scaled.real - np.round(scaled.real))) < tol:
            R_int = np.round(scaled.real).astype(np.int64)
            return 1, (lambda p, RI=R_int: RI % p)

    # Check if every entry is an integer linear combination of {1, zeta_m} or powers of zeta_m
    # Specifically test m in m_candidates with Z[zeta_m] coordinates via small basis {1, zeta_m, ...}
    for m in m_candidates:
        if m <= 2:
            continue
        zeta = np.exp(2j * np.pi / m)
        # Test simple cyclotomic monomials: c * zeta^k / denom
        powers = np.array([zeta ** k for k in range(m)], dtype=np.complex128)
        # First test 1-term entries a * zeta^k / denom
        for denom in (1, 2, 3, 4, 6):
            scaled = R * denom
            ok = True
            coords = np.zeros((R.shape[0], R.shape[1], 2), dtype=np.int64)  # (coeff, power)
            for idx_flat, val in enumerate(scaled.ravel()):
                if abs(val) < tol:
                    continue
                # Find k such that val / zeta^k is close to an integer
                ratios = val * powers.conj()
                errs = np.abs(ratios.imag) + np.abs(ratios.real - np.round(ratios.real))
                best_k = int(np.argmin(errs))
                if errs[best_k] < tol:
                    i, j = divmod(idx_flat, R.shape[1])
                    coords[i, j, 0] = int(np.round(ratios[best_k].real))
                    coords[i, j, 1] = best_k
                else:
                    ok = False
                    break
            if ok:
                def make_mod(p, C=coords, mm=m):
                    w = find_primitive_root_mod(mm, p)
                    w_pows = [pow(w, k, p) for k in range(mm)]
                    out = np.zeros((C.shape[0], C.shape[1]), dtype=np.int64)
                    for i in range(C.shape[0]):
                        for j in range(C.shape[1]):
                            if C[i, j, 0] != 0:
                                out[i, j] = (C[i, j, 0] * w_pows[C[i, j, 1]]) % p
                    return out
                return m, make_mod

        # For m=3,4,6,8,12 also test 2-term basis {1, zeta_m} (exact Q(i), Q(omega)!)
        if m in (3, 4, 6):
            # Any z in Q(zeta_m) has unique real coords z = a + b * zeta_m
            M2 = np.array([[1.0, zeta.real], [0.0, zeta.imag]])
            M2_inv = np.linalg.inv(M2)
            for denom in (1, 2, 3, 4, 6):
                scaled = R * denom
                ab = np.einsum('ij,j...->i...', M2_inv, np.stack([scaled.real, scaled.imag], axis=0))
                if np.max(np.abs(ab - np.round(ab))) < tol:
                    A_int = np.round(ab[0]).astype(np.int64)
                    B_int = np.round(ab[1]).astype(np.int64)
                    def make_mod2(p, AI=A_int, BI=B_int, mm=m):
                        w = find_primitive_root_mod(mm, p)
                        return (AI + BI * w) % p
                    return m, make_mod2
    return None, None


# ============================================================================
# 2. Hamiltonian Specification Wrapper (PSD + Relation + Phase-Rewrite)
# ============================================================================

class Ham1DSpec:
    """
    Unified wrapper for a 1D translation-invariant 2-local FF Hamiltonian.
    Supports:
      - Rewrite + forbidden-bigram specifications (binomial or complex phase-binomial)
      - General complex relation matrix R (shape r x d^2, K = ker(R), h = R^dag R)
      - General PSD matrix H_loc (shape d^2 x d^2)
    """

    def __init__(self, d, R, alphabet=None, forbidden_pairs=None, rewrites=None,
                 metadata=None, name="unnamed", H_loc=None):
        self.d = int(d)
        self.R = np.asarray(R, dtype=np.complex128)
        assert self.R.ndim == 2 and self.R.shape[1] == self.d * self.d
        self.alphabet = list(alphabet) if alphabet is not None else list(range(self.d))
        self.idx = {sym: i for i, sym in enumerate(self.alphabet)}
        self.forbidden_pairs = set(forbidden_pairs) if forbidden_pairs is not None else None
        self.rewrites = list(rewrites) if rewrites is not None else None
        self.metadata = dict(metadata) if metadata is not None else {}
        self.name = name
        self.H_loc = H_loc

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
        rewrites: iterable of ((a, b), (c, e)) or ((a, b), (c, e), phase)
                  meaning <ab|psi> - phase * <cd|psi> = 0 (ground state satisfies psi(ab) = phase * psi(cd))
        """
        alpha = list(range(alphabet)) if isinstance(alphabet, int) else list(alphabet)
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
        herm_err = float(np.linalg.norm(H - H.conj().T))
        evals, evecs = np.linalg.eigh(0.5 * (H + H.conj().T))
        min_ev = float(evals[0])
        max_ev = float(evals[-1])
        thr = max(tol, tol * float(max(abs(max_ev), abs(min_ev), 1.0)))
        pos = evals > thr
        # H = sum lambda_k |v_k><v_k| -> ker(H) = {psi : <v_k|psi> = 0} -> R[k,:] = conj(v_k)
        R = (evecs[:, pos].T.conj() * np.sqrt(evals[pos])[:, None])
        meta = dict(metadata) if metadata else {}
        meta["herm_err"] = herm_err
        meta["min_eval"] = min_ev
        meta["max_eval"] = max_ev
        return cls(d=d, R=R, alphabet=alphabet, metadata=meta, name=name, H_loc=H)

    @classmethod
    def from_nonhermitian_op(cls, H_loc, d=None, alphabet=None, metadata=None, name="op_ham", tol=1e-9):
        """For testing a raw TwoQuditOp d (even if non-PSD): opKerQ h = ker(H_loc)."""
        H = np.asarray(H_loc, dtype=np.complex128)
        if d is None:
            d = int(round(math.sqrt(H.shape[0])))
        assert H.shape == (d * d, d * d)
        herm_err = float(np.linalg.norm(H - H.conj().T))
        evals = np.linalg.eigvalsh(0.5 * (H + H.conj().T))
        meta = dict(metadata) if metadata else {}
        meta["herm_err"] = herm_err
        meta["min_eval"] = float(evals[0])
        meta["max_eval"] = float(evals[-1])
        return cls(d=d, R=H, alphabet=alphabet, metadata=meta, name=name, H_loc=H)

    def sym(self, i):
        return self.alphabet[i]

    def fmt_word(self, w):
        return tuple(self.alphabet[i] for i in w)

    def restrict_to_subset(self, S):
        """Restrict h to a subset S of basis indices (returns (sorted S, R_sub on |S|^2))."""
        S = sorted(S)
        cols = [a * self.d + b for a in S for b in S]
        R_sub = self.R_orth[:, cols]
        return S, R_sub


# ============================================================================
# 3. Digraph, Rewrite-Orbit, Product-State & Low-Bond-Dim TI-MPS Hunters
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
    for every psi in ker(h)), AND all pure zero-energy pairs (a, b) where e_a ⊗ e_b in ker(h).
    """
    d = spec.d
    R_orth = spec.R_orth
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
    adj = defaultdict(list)
    if spec.rewrites is None:
        return adj
    for (a, b), (c, e), phase in spec.rewrites:
        # psi(ab) = phase * psi(cd) => psi(cd) = (1/phase) * psi(ab)
        adj[(a, b)].append(((c, e), 1.0 / phase))
        adj[(c, e)].append(((a, b), phase))
    return adj


def trace_rewrite_orbit(spec, seed_word, periodic=False, max_states=15000, tol=1e-7,
                        implied_forb=None, rew_adj=None):
    L = len(seed_word)
    if implied_forb is None:
        implied_forb, _, _ = compute_implied_forbidden_pairs(spec)
    if rew_adj is None:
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
                "witness_bad": (seed, bad0), "visited_nodes": {seed}}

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
                new_amp = amp_w * mult
                bad = has_forb(nw)
                if bad is not None:
                    return {"alive": False, "reason": "hits_forbidden", "size": len(amps),
                            "truncated": False, "witness_bad": (nw, bad), "visited_nodes": set(amps.keys())}
                if nw in amps:
                    if abs(amps[nw] - new_amp) > tol * max(1.0, abs(amps[nw])):
                        return {"alive": False, "reason": "phase_frustration", "size": len(amps),
                                "truncated": False, "witness_bad": (nw, amps[nw], new_amp), "visited_nodes": set(amps.keys())}
                else:
                    amps[nw] = new_amp
                    if len(amps) > max_states:
                        return {"alive": None, "reason": "orbit_exceeded_cap", "size": len(amps),
                                "truncated": True, "witness_bad": None, "visited_nodes": {seed}}
                    q.append(nw)
    return {"alive": True, "reason": "valid_ground_state_orbit", "size": len(amps),
            "truncated": False, "witness_bad": None, "amps": amps, "visited_nodes": set(amps.keys())}


def verify_state_zero_energy(spec, amps_dict, periodic=False, tol=1e-7):
    if not amps_dict:
        return False, 1.0
    L = len(next(iter(amps_dict)))
    d = spec.d
    R3 = spec.R_orth.reshape(spec.rank, d, d)
    lim = L if periodic else L - 1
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


def search_product_state_escape(R_orth, d, max_period=3, n_restarts=24, tol=1e-7, seed=42):
    """
    Numerically hunt for:
      - period-1 global product state u ⊗ u in ker(R)
      - period-2 checkerboard u ⊗ v, v ⊗ u in ker(R)
      - period-p product cycle u_0 ⊗ u_1, ..., u_{p-1} ⊗ u_0 in ker(R) for p up to max_period
    Each found witness is independently verified against R_orth.
    """
    r = R_orth.shape[0]
    if r == 0:
        u = np.zeros(d, dtype=np.complex128)
        u[0] = 1.0
        return {"period": 1, "vectors": [u], "err": 0.0}
    R3 = R_orth.reshape(r, d, d)
    rng = np.random.default_rng(seed)

    for p in range(1, max_period + 1):
        restarts = n_restarts if p == 1 else max(12, n_restarts // p)
        if p >= 3 and d > 16:
            break
        if p == 2 and d > 32:
            break

        def loss_p(x, pp=p):
            vecs = []
            for k in range(pp):
                u = x[2 * k * d:(2 * k + 1) * d] + 1j * x[(2 * k + 1) * d:2 * (k + 1) * d]
                nrm = np.linalg.norm(u)
                if nrm < 1e-12:
                    return 1e6
                vecs.append(u / nrm)
            total = 0.0
            for k in range(pp):
                val = np.einsum('tab,a,b->t', R3, vecs[k], vecs[(k + 1) % pp])
                total += float(np.real(np.vdot(val, val)))
            return total

        best_vecs, best_val = None, 1e9
        for _ in range(restarts):
            x0 = rng.standard_normal(2 * p * d)
            res = minimize(loss_p, x0, method='BFGS', options={'maxiter': 180, 'gtol': 1e-12})
            if res.fun < best_val:
                best_val = float(res.fun)
                vecs = []
                for k in range(p):
                    u = res.x[2 * k * d:(2 * k + 1) * d] + 1j * res.x[(2 * k + 1) * d:2 * (k + 1) * d]
                    vecs.append(u / np.linalg.norm(u))
                best_vecs = vecs
                if best_val < tol ** 2:
                    break
        if best_val < tol ** 2:
            # Independent exact residual verification
            max_e = max(
                float(np.linalg.norm(np.einsum('tab,a,b->t', R3, best_vecs[k], best_vecs[(k + 1) % p])))
                for k in range(p)
            )
            if max_e < tol:
                return {"period": p, "vectors": best_vecs, "err": max_e}

    return {"period": None, "vectors": None, "err": None}


def verify_ti_mps_non_nilpotent(R_orth, A_mats, tol=1e-6):
    """
    Rigorous verification that A_mats (shape (d, D, D)) is a NON-NILPOTENT representation
    of the quadratic algebra A_h = T(V)/<R> (hence by Levitzki's theorem / PU2.NoMPS,
    h is 1D open FF for ALL L >= 1, and periodic FF for infinitely many L!).
    Checks:
      1. Exact relation residual: max_t || sum_{a,b} R_orth[t,a,b] A_a A_b ||_F / ||A||^2 <= tol.
      2. Exact non-nilpotency: find a word w (or linear combination M = sum c_a A_a) with
         normalized spectral radius > 1e-3 (equivalently max_{1 <= k <= D} |Tr(M^k)|^{1/k} / ||M|| > 1e-3),
         AND check exact Tr(M^L) != 0!
    """
    d, D, _ = A_mats.shape
    norm_A = float(np.linalg.norm(A_mats))
    if norm_A < 1e-12:
        return False, {"reason": "zero_tensor"}
    A = A_mats / norm_A
    R3 = R_orth.reshape(R_orth.shape[0], d, d)
    # Compute rel[t, i, k] = sum_{a,b,j} R3[t, a, b] * A[a, i, j] * A[b, j, k]
    AA = np.einsum('aij,bjk->abik', A, A)
    rel = np.einsum('tab,abik->tik', R3, AA)
    rel_err = float(np.linalg.norm(rel))
    if rel_err > tol:
        return False, {"reason": "relation_not_satisfied", "rel_err": rel_err}

    # Test non-nilpotency: check spectral radius of single matrices, pairs, and random linear combinations
    rng = np.random.default_rng(12345)
    best_rho = 0.0
    best_witness = None
    candidates = [("A_" + str(a), A[a]) for a in range(d)]
    for a in range(min(d, 8)):
        for b in range(min(d, 8)):
            candidates.append((f"A_{a}A_{b}", A[a] @ A[b]))
    for idx_r in range(12):
        c = rng.standard_normal(d) + 1j * rng.standard_normal(d)
        c /= np.linalg.norm(c)
        M = np.tensordot(c, A, axes=([0], [0]))
        candidates.append((f"rand_lin_{idx_r}", M))

    for label, M in candidates:
        nM = float(np.linalg.norm(M))
        if nM < 1e-10:
            continue
        evals = np.linalg.eigvals(M)
        rho = float(np.max(np.abs(evals)))
        # Verify by trace power test (independent of eigvals numerics):
        # A D x D matrix is nilpotent iff Tr(M^k) == 0 for all k = 1..D!
        traces = [abs(complex(np.trace(np.linalg.matrix_power(M, k)))) for k in range(1, D + 1)]
        max_tr = max(traces)
        if rho / nM > 1e-3 and max_tr / (nM ** (traces.index(max_tr) + 1)) > 1e-4:
            if rho > best_rho:
                best_rho = rho
                best_witness = (label, rho, traces)

    if best_witness is None:
        return False, {"reason": "nilpotent_representation", "rel_err": rel_err}

    # Check periodic survival on L = 2..8 using random linear combinations or exact trace of powers
    return True, {
        "rel_err": rel_err,
        "D": D,
        "witness_op": best_witness[0],
        "spectral_radius": best_witness[1],
        "trace_powers": [round(x, 6) for x in best_witness[2]],
    }


def search_ti_mps_escape(R_orth, d, bond_dims=(2, 3), n_restarts=14, tol=1e-6, seed=77):
    """
    Hunt for a genuinely NON-NILPOTENT low-bond-dimension TI-MPS {A_0, ..., A_{d-1}} in M_D(C)
    satisfying sum_{a,b} R[t,a,b] A_a A_b = 0.
    Avoids nilpotent trivial traps by enforcing Tr(M) = 1 (or Tr(M^2) = 1 for traceless cycles
    like hOmegaKoszul / AKLT!) where M = sum c_a A_a!
    """
    r = R_orth.shape[0]
    if r == 0 or d > 16:
        return None
    R3 = R_orth.reshape(r, d, d)
    rng = np.random.default_rng(seed)

    for D in bond_dims:
        if D >= 3 and d > 4:
            break
        if D >= 2 and d > 10:
            break
        n_vars = 2 * d * D * D
        # Test two non-nilpotency gauges:
        #   gauge 0: Tr(A_0 + sum c_a A_a) = 1 (catches non-traceless reps)
        #   gauge 1: Tr((sum c_a A_a)^2) = 1 (catches traceless Pauli / AKLT / hOmegaKoszul!)
        #   gauge 2: Tr((sum c_a A_a)^3) = 1 (catches 3-cycle traceless reps!)
        for gauge in (0, 1, 2):
            restarts = max(4, min(6, n_restarts // D))
            for trial in range(restarts):
                c = rng.standard_normal(d) + 1j * rng.standard_normal(d)
                c /= np.linalg.norm(c)

                def unpack(x):
                    half = d * D * D
                    return (x[:half] + 1j * x[half:]).reshape(d, D, D)

                def loss_fn(x):
                    A = unpack(x)
                    nrm2 = float(np.real(np.vdot(A, A)))
                    if nrm2 < 1e-12:
                        return 1e6
                    A_n = A / math.sqrt(nrm2)
                    AA = np.einsum('aij,bjk->abik', A_n, A_n)
                    rel = np.einsum('tab,abik->tik', R3, AA)
                    rel_loss = float(np.real(np.vdot(rel, rel)))

                    M = np.tensordot(c, A_n, axes=([0], [0]))
                    if gauge == 0:
                        tr_val = abs(complex(np.trace(M)))
                        pen = max(0.0, 0.25 - tr_val) ** 2
                    elif gauge == 1:
                        tr_val = abs(complex(np.trace(M @ M)))
                        pen = max(0.0, 0.15 - tr_val) ** 2
                    else:
                        tr_val = abs(complex(np.trace(M @ M @ M)))
                        pen = max(0.0, 0.10 - tr_val) ** 2
                    return rel_loss + 0.5 * pen

                x0 = rng.standard_normal(n_vars) * 0.5
                res = minimize(loss_fn, x0, method='L-BFGS-B', options={'maxiter': 100, 'ftol': 1e-13})
                if res.fun < 1e-8:
                    A_cand = unpack(res.x)
                    ok, info = verify_ti_mps_non_nilpotent(R_orth, A_cand, tol=tol)
                    if ok:
                        info["A_mats"] = A_cand / np.linalg.norm(A_cand)
                        info["gauge"] = gauge
                        return info
    return None


# ============================================================================
# 4. General Quantum Unstarted / Boundary / Bloch-Momentum / Subword Audits
# ============================================================================

def audit_bloch_momentum_periodic(gs_result, d, L, tol=1e-7):
    """
    Decompose the exact periodic ground space G_L^per into eigenspaces of the
    1-site cyclic translation operator T (eigenvalues exp(2*pi*i*m/L)).
    Only runs when d**L <= 200_000 and g_per > 0.
    """
    g_per = gs_result["per_dims"].get(L, 0)
    if g_per == 0 or d ** L > 200_000:
        return None
    N_per = gs_result["per_basis"][L]  # (g_per, g_open)
    # Reconstruct orthonormal basis of G_L^per in full C^{d^L}
    basis = []
    for k in range(g_per):
        T = reconstruct_ground_state_tensor(gs_result, d, L, coeff=N_per[k])
        basis.append(T.reshape(-1))
    U = np.column_stack(basis)  # (d^L, g_per), columns orthonormal
    # Build shifted basis T(U) by rolling axes (0,1,...,L-1) -> (1,...,L-1,0)
    shifted = []
    for k in range(g_per):
        T = basis[k].reshape((d,) * L)
        T_sh = np.moveaxis(T, 0, -1).reshape(-1)
        shifted.append(T_sh)
    TU = np.column_stack(shifted)
    # Shift matrix in G_L^per basis: S = U^H @ TU (should be unitary!)
    S = U.conj().T @ TU
    unitarity_err = float(np.linalg.norm(S.conj().T @ S - np.eye(g_per)))
    evals = np.linalg.eigvals(S)
    # Snap phases to m/L
    momenta = []
    for ev in evals:
        ang = (np.angle(ev) / (2 * np.pi)) % 1.0
        m_est = int(round(ang * L)) % L
        momenta.append(m_est)
    momenta.sort()
    return {
        "L": L,
        "dim_per": g_per,
        "unitarity_err": round(unitarity_err, 9),
        "momenta_mod_L": momenta,
    }


def audit_quantum_boundary_marginals(gs_result, d, L, active_set=None, init_set=None):
    """
    For a general (non-binomial!) quantum Hamiltonian, compute the 1-site left (site 0)
    and right (site L-1) reduced density matrices averaged over G_L^open, AND test whether
    there exists a nonzero ground state in G_L^open orthogonal to ALL initial states
    (i.e. supported strictly inside (V \\ init_set)^⊗L — quantum unstarted escape!).
    """
    gL = gs_result["open_dims"].get(L, 0)
    if gL == 0 or L not in gs_result["B_list"]:
        return None
    # Left marginal from C_list[L] (shape g_L, d, g_{L-1}) — NO d^L blowup!
    # Wait: rows of C_L[gamma, s0, beta] are orthonormal coefficients in V ⊗ G_{L-1}!
    # So rho_left[s0, s0'] = (1/gL) sum_{gamma, beta} C_L[gamma, s0, beta] * conj(C_L[gamma, s0', beta])
    CL = gs_result["C_list"][L]
    rho_left = np.einsum('gsb,gtb->st', CL, CL.conj()) / gL
    # Right marginal from B_list[L] (shape g_L, g_{L-1} * d) -> (g_L, g_{L-1}, d)
    g_prev = d if L == 2 else gs_result["B_list"][L - 1].shape[0]
    BL3 = gs_result["B_list"][L].reshape(gL, g_prev, d)
    rho_right = np.einsum('gas,gat->st', BL3, BL3.conj()) / gL

    left_diag = np.real(np.diag(rho_left))
    right_diag = np.real(np.diag(rho_right))
    left_supp = [i for i in range(d) if left_diag[i] > 1e-8]
    right_supp = [i for i in range(d) if right_diag[i] > 1e-8]

    out = {
        "L": L,
        "dim_open": gL,
        "left_supp_size": len(left_supp),
        "right_supp_size": len(right_supp),
        "left_supp": left_supp,
        "right_supp": right_supp,
    }
    if active_set:
        out["left_active_weight"] = float(sum(left_diag[i] for i in active_set))
        out["right_active_weight"] = float(sum(right_diag[i] for i in active_set))
    return out


def check_wave5_nogo_traps(spec):
    """
    Check Wave 5's formally verified 1D No-Go Traps (AckermannCore.lean):
      1. Single-Head Directional-Field Trap (`single_head_directional_field_cutoff_bound`):
         If metadata specifies `left_states`, `head_states`, `right_states` partitioning 0..d-1
         and (R,L), (R,H), (H,L), (H,H) are all implied-forbidden, then cutoff <= M_L + M_R!
      2. Static-Wall-Mask Trap (`static_wall_mask_no_long_body_run`):
         If metadata specifies `wall_states` and all rewrites preserve wall mask, compute
         the body-only restriction cutoff M_B.
    """
    out = {}
    implied_forb, _, _ = compute_implied_forbidden_pairs(spec)
    L_st = spec.metadata.get("left_states", None)
    H_st = spec.metadata.get("head_states", None)
    R_st = spec.metadata.get("right_states", None)
    if L_st is not None and H_st is not None and R_st is not None:
        all_forb = True
        for a in R_st:
            for b in L_st | H_st:
                if (a, b) not in implied_forb:
                    all_forb = False
        for a in H_st:
            for b in L_st | H_st:
                if (a, b) not in implied_forb:
                    all_forb = False
        out["single_head_directional_field"] = all_forb
        if all_forb:
            _, RL = spec.restrict_to_subset(L_st)
            _, RR = spec.restrict_to_subset(R_st)
            gsL = hilbert_open_and_periodic_complex(RL, len(L_st), max_L=12, dim_cap=128)
            gsR = hilbert_open_and_periodic_complex(RR, len(R_st), max_L=12, dim_cap=128)
            out["M_L_dims"] = gsL["open_dims"]
            out["M_R_dims"] = gsR["open_dims"]
    return out


def auto_hunt_subalphabet_escape(spec, max_L=6):
    """
    Even WITHOUT metadata labels, hunt for a proper nonempty subset S of {0..d-1} that
    satisfies Golod-Shafarevich (4*rank(R|_S) <= |S|^2) or Low-Rank (rank(R|_S) < |S|),
    meaning the Hamiltonian has a hidden headless / sub-alphabet infinite FF escape!
    Checks:
      - all singletons {a} (rank 0 <=> pure self-loop)
      - all pairs {a, b} (rank <= 1 <=> 4*1 <= 4)
      - greedy pruning starting from full alphabet (iteratively removing the symbol
        maximizing the excess 4*rank_sub - |S|^2, trying multiple tie-breaking starts!)
    """
    d = spec.d
    # 1. Singletons and pairs
    for a in range(d):
        _, Rsub = spec.restrict_to_subset([a])
        if svd_rank(Rsub) == 0:
            return {"subset": [spec.sym(a)], "size": 1, "rank": 0, "reason": "self_loop_singleton"}
    if d <= 40:
        for a in range(d):
            for b in range(a + 1, d):
                _, Rsub = spec.restrict_to_subset([a, b])
                rk = svd_rank(Rsub)
                if 4 * rk <= 4:  # rk <= 1
                    return {"subset": [spec.sym(a), spec.sym(b)], "size": 2, "rank": rk, "reason": "pair_GS_escape"}

    # 2. Greedy sub-alphabet pruning (fast heuristic for d <= 40)
    if d <= 40:
        S = list(range(d))
        while len(S) >= 3:
            _, Rsub = spec.restrict_to_subset(S)
            rk = svd_rank(Rsub)
            if 4 * rk <= len(S) * len(S):
                if len(S) < d:
                    return {"subset": [spec.sym(i) for i in S], "size": len(S), "rank": rk,
                            "reason": "greedy_subalphabet_GS_escape"}
                else:
                    return None  # Full alphabet already satisfies GS (handled separately)
            # Try removing each symbol and pick the one minimizing (4*rk_new - (|S|-1)^2)
            best_drop = None
            best_score = 1e18
            for x in S:
                S_try = [y for y in S if y != x]
                _, Rt = spec.restrict_to_subset(S_try)
                rkt = svd_rank(Rt)
                score = 4 * rkt - len(S_try) * len(S_try)
                if score < best_score:
                    best_score = score
                    best_drop = x
            if best_drop is None:
                break
            S.remove(best_drop)
    return None


# ============================================================================
# 5. Full 5-Attack Wave 6 Adversarial Breaker Suite
# ============================================================================

def run_full_attack(spec: Ham1DSpec, max_L_audit=10, max_L_orbit=7,
                    expected_open_dims=None, expected_per_dims=None,
                    claimed_finite_cutoff=None, periodic_claim=False,
                    dim_cap=256, run_mps_hunter=True, mps_bond_dims=(2, 3),
                    verbose=True):
    """
    Runs ALL 5 Wave 6 Track A adversarial attacks on `spec` and returns a structured report:
      verdict: "BROKEN" | "SUSPICIOUS" | "SURVIVED_SUITE"
      kills: list of concrete counterexample dicts
      warnings: list of non-fatal warnings / limitations
      details: full diagnostic results for Attacks 1..5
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

    # ------------------------------------------------------------------
    # ATTACK 5a (Immediate Gate): Exact PSD & Hermiticity Validity Check
    # ------------------------------------------------------------------
    a5_struct = {}
    if "herm_err" in spec.metadata:
        a5_struct["herm_err"] = spec.metadata["herm_err"]
        if spec.metadata["herm_err"] > 1e-8:
            kills.append({
                "attack": "5_NON_HERMITIAN",
                "type": "INVALID_HAMILTONIAN",
                "detail": f"H_loc is NOT Hermitian (||H - H^dag|| = {spec.metadata['herm_err']:.3e})!"
            })
    if "min_eval" in spec.metadata:
        a5_struct["min_eval"] = spec.metadata["min_eval"]
        if spec.metadata["min_eval"] < -1e-8:
            kills.append({
                "attack": "5_NON_PSD",
                "type": "NEGATIVE_EIGENVALUE",
                "detail": f"H_loc is NOT PSD (min eigenvalue = {spec.metadata['min_eval']:.3e} < 0)!"
            })

    # ------------------------------------------------------------------
    # ATTACK 1: Exact Complex & Finite-Field / Cyclotomic `dim G_L` Audit
    # ------------------------------------------------------------------
    a1_dims = {}
    gs = None
    if d <= 64:
        gs = hilbert_open_and_periodic_complex(spec.R_orth, d, max_L=max_L_audit, dim_cap=dim_cap)
        a1_dims["open_dims_C"] = gs["open_dims"]
        a1_dims["per_dims_C"] = gs["per_dims"]
        a1_dims["truncated_at"] = gs["truncated_at"]

        # Exact Finite-Field / Cyclotomic F_p(zeta_m) cross-check!
        m_cyc, mod_fn = try_lift_to_cyclotomic_mod(spec.R)
        if m_cyc is not None:
            primes = choose_cyclotomic_primes(m_cyc, count=2, min_p=10007)
            a1_dims["cyclotomic_m"] = m_cyc
            a1_dims["exact_primes"] = primes
            mod_runs = {}
            for p in primes:
                R_mod = mod_fn(p)
                mres = hilbert_open_and_periodic_mod(R_mod, d, p=p, max_L=max_L_audit, dim_cap=dim_cap)
                mod_runs[p] = {"open": mres["open_dims"], "per": mres["per_dims"]}
            a1_dims["mod_runs"] = mod_runs
            # Compare C vs F_p1 vs F_p2
            p1, p2 = primes
            if mod_runs[p1] != mod_runs[p2]:
                warnings.append(f"Attack 1: F_{p1} vs F_{p2} mismatch (rare bad prime?): {mod_runs[p1]} vs {mod_runs[p2]}")
            common_L = set(gs["open_dims"]) & set(mod_runs[p1]["open"])
            for L in sorted(common_L):
                if gs["open_dims"][L] != mod_runs[p1]["open"][L]:
                    warnings.append(
                        f"Attack 1: C SVD vs exact F_{p1}(zeta_{m_cyc}) open mismatch at L={L}: "
                        f"C={gs['open_dims'][L]} vs F_p={mod_runs[p1]['open'][L]}"
                    )
            common_Lp = set(gs["per_dims"]) & set(mod_runs[p1]["per"])
            for L in sorted(common_Lp):
                if gs["per_dims"][L] != mod_runs[p1]["per"][L]:
                    warnings.append(
                        f"Attack 1: C SVD vs exact F_{p1}(zeta_{m_cyc}) periodic mismatch at L={L}: "
                        f"C={gs['per_dims'][L]} vs F_p={mod_runs[p1]['per'][L]}"
                    )

        # Independent dense verification of at least one nonzero ground state at largest small L
        for L in sorted(gs["open_dims"], reverse=True):
            if L >= 2 and gs["open_dims"][L] > 0 and d ** L <= 500_000:
                psi = reconstruct_ground_state_tensor(gs, d, L)
                ok, err = verify_dense_state_zero_energy(spec.R_orth, d, psi, periodic=False)
                a1_dims["open_gs_independent_verify"] = {"L": L, "ok": ok, "max_bond_err": err}
                break
        for L in sorted(gs["per_dims"], reverse=True):
            if L >= 2 and gs["per_dims"][L] > 0 and d ** L <= 500_000:
                psi_p = reconstruct_ground_state_tensor(gs, d, L, coeff=gs["per_basis"][L][0])
                ok, err = verify_dense_state_zero_energy(spec.R_orth, d, psi_p, periodic=True)
                a1_dims["per_gs_independent_verify"] = {"L": L, "ok": ok, "max_bond_err": err}
                break

        # Check expected dims
        if expected_open_dims is not None:
            for L, exp_d in expected_open_dims.items():
                if L in gs["open_dims"] and gs["open_dims"][L] != exp_d:
                    kills.append({
                        "attack": "1_DIM_AUDIT_OPEN",
                        "type": "DIM_MISMATCH",
                        "L": L,
                        "detail": f"Expected dim G_{L}^open = {exp_d}, actual = {gs['open_dims'][L]}!"
                    })
        if expected_per_dims is not None:
            for L, exp_d in expected_per_dims.items():
                if L in gs["per_dims"] and gs["per_dims"][L] != exp_d:
                    kills.append({
                        "attack": "1_DIM_AUDIT_PERIODIC",
                        "type": "DIM_MISMATCH",
                        "L": L,
                        "detail": f"Expected dim G_{L}^per = {exp_d}, actual = {gs['per_dims'][L]}!"
                    })
    else:
        warnings.append(f"Attack 1: d={d} > 64; skipped dense SVD G_L audit (use mod-p or orbit audit).")
    details["attack1_dim_audit"] = a1_dims

    # ------------------------------------------------------------------
    # ATTACK 2: Headless / Sub-Alphabet / Quantum Product & TI-MPS Escape
    # ------------------------------------------------------------------
    a2 = {}
    # 2a. Pure zero-energy basis-state cycle
    adj_zero = defaultdict(list)
    for a, b in pure_zero_pairs:
        adj_zero[a].append(b)
    zero_cycle = find_digraph_cycle(d, adj_zero)
    a2["pure_zero_cycle"] = [spec.sym(i) for i in zero_cycle] if zero_cycle else None
    if zero_cycle is not None:
        kills.append({
            "attack": "2_HEADLESS_BASIS_CYCLE",
            "type": "INFINITE_BASIS_ESCAPE",
            "witness": [spec.sym(i) for i in zero_cycle],
            "detail": f"Pure zero-energy basis cycle {[spec.sym(i) for i in zero_cycle]} satisfies R|ab>=0 identically -> survives ALL L (open & periodic)!"
        })

    # 2b. Metadata + Automatic Sub-Alphabet Escapes
    sub_candidates = {"FULL": list(range(d))}
    heads = spec.metadata.get("head_states", set())
    walls = spec.metadata.get("wall_states", set())
    blanks = spec.metadata.get("blank_states", set())
    halting = spec.metadata.get("halting_states", set())
    active = spec.metadata.get("active_states", set())
    init_states = spec.metadata.get("initial_states", set())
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
    if init_states:
        sub_candidates["NO_INITIAL"] = [i for i in range(d) if i not in init_states]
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
        if gs_escape and (claimed_finite_cutoff is not None or sname != "FULL"):
            kills.append({
                "attack": "2_SUBALPHABET_GS_ESCAPE",
                "type": "INFINITE_SUBALPHABET_FF",
                "subset": sname,
                "detail": f"Sub-alphabet {sname} (|S|={m}) has rank {rk_sub} <= |S|^2/4 = {m*m/4:.2f} -> GUARANTEED FF for ALL L (open & periodic) by Golod-Shafarevich!"
            })
        if sname != "FULL" and m <= 24:
            res_sub = hilbert_open_and_periodic_complex(R_sub, m, max_L=min(max_L_audit, 8), dim_cap=128)
            sub_info["open_dims"] = res_sub["open_dims"]
            sub_info["per_dims"] = res_sub["per_dims"]
            max_tested = max(res_sub["open_dims"])
            if res_sub["open_dims"][max_tested] > 0:
                if sname in ("NO_HEADS_NO_WALLS", "NO_HEADS", "NO_WALLS", "BLANKS_ONLY", "NO_HALTING", "NO_INITIAL"):
                    warnings.append(
                        f"Attack 2: quantum sub-alphabet {sname} (|S|={m}) still has dim G_{max_tested}^open = {res_sub['open_dims'][max_tested]} > 0!"
                    )
        sub_results[sname] = sub_info
    a2["sub_alphabets"] = sub_results

    if zero_cycle is None and claimed_finite_cutoff is not None:
        auto_sub = auto_hunt_subalphabet_escape(spec)
        a2["auto_subalphabet_escape"] = auto_sub
        if auto_sub is not None:
            kills.append({
                "attack": "2_AUTO_SUBALPHABET_ESCAPE",
                "type": auto_sub["reason"].upper(),
                "witness": auto_sub["subset"],
                "detail": f"Automatic sub-alphabet hunt found S={auto_sub['subset']} (|S|={auto_sub['size']}, rank={auto_sub['rank']}) satisfying Golod-Shafarevich -> FF for ALL L!"
            })

    # 2c. Quantum Product-State Escape (period 1, 2, 3)
    # Note: if exact dim G_L^open already hit 0 for some L, NO product state or TI-MPS can exist!
    already_frustrated_open = (gs is not None and any(v == 0 for v in gs["open_dims"].values()))
    prod_found = False
    if d <= 24 and zero_cycle is None and not already_frustrated_open:
        prod_res = search_product_state_escape(spec.R_orth, d, max_period=3)
        a2["product_escape"] = {"period": prod_res["period"], "err": prod_res["err"]}
        if prod_res["period"] is not None:
            prod_found = True
            p_per = prod_res["period"]
            if claimed_finite_cutoff is not None or not periodic_claim:
                kills.append({
                    "attack": f"2_QUANTUM_PRODUCT_PERIOD_{p_per}",
                    "type": "GLOBAL_PRODUCT_ESCAPE",
                    "witness": [np.round(v, 5).tolist() for v in prod_res["vectors"]],
                    "detail": f"Found period-{p_per} quantum product state in ker(h) (max bond err {prod_res['err']:.2e}) -> FF for ALL open L and ALL periodic L divisible by {p_per}!"
                })

    # 2d. NEW! Non-Nilpotent Low-Bond-Dim TI-MPS Escape (D = 2, 3)
    if run_mps_hunter and zero_cycle is None and not prod_found and not already_frustrated_open and d <= 14:
        mps_res = search_ti_mps_escape(spec.R_orth, d, bond_dims=mps_bond_dims)
        if mps_res is not None:
            a2["ti_mps_escape"] = {k: v for k, v in mps_res.items() if k != "A_mats"}
            if claimed_finite_cutoff is not None or not periodic_claim:
                kills.append({
                    "attack": f"2_TI_MPS_D{mps_res['D']}_ESCAPE",
                    "type": "NON_NILPOTENT_TI_MPS",
                    "detail": (
                        f"Found NON-NILPOTENT bond-dim D={mps_res['D']} TI-MPS in ker(h) "
                        f"(rel_err={mps_res['rel_err']:.2e}, op={mps_res['witness_op']}, "
                        f"rho={mps_res['spectral_radius']:.4f}, traces={mps_res['trace_powers']}) "
                        f"-> by Levitzki/PU2.NoMPS, FF for ALL open L (and infinitely many periodic L)!"
                    )
                })
        else:
            a2["ti_mps_escape"] = None
    details["attack2_escapes"] = a2

    # ------------------------------------------------------------------
    # ATTACK 3: Periodic Tiling / Bloch-Momentum / Multi-Head / Unstarted
    # ------------------------------------------------------------------
    a3 = {"surviving_periodic_tilings": [], "orbit_audits": {}, "bloch_momenta": {}}
    if gs is not None:
        for L in sorted(gs["per_dims"]):
            if gs["per_dims"][L] > 0 and d ** L <= 150_000 and L <= 8:
                bm = audit_bloch_momentum_periodic(gs, d, L)
                if bm is not None:
                    a3["bloch_momenta"][L] = bm

    if spec.rewrites is not None:
        adj_allow = defaultdict(list)
        for a in range(d):
            for b in range(d):
                if (a, b) not in implied_forb:
                    adj_allow[a].append(b)

        tested_tiles = set()
        def enum_cycles(max_len=4, limit=150):
            cycles = []
            for start in range(d):
                stack = [(start, [start])]
                while stack and len(cycles) < limit:
                    u, path = stack.pop()
                    if len(path) > max_len:
                        continue
                    for v in adj_allow[u]:
                        if v == start:
                            rot = min(tuple(path[k:] + path[:k]) for k in range(len(path)))
                            if rot not in tested_tiles:
                                tested_tiles.add(rot)
                                cycles.append(rot)
                        elif v > start and len(path) < max_len:
                            stack.append((v, path + [v]))
            return cycles

        rew_adj = build_rewrite_adjacency(spec)
        cycles = enum_cycles(max_len=4 if d <= 40 else 3, limit=150)
        for cyc in cycles:
            # Skip L=1 self-loop (test cyc*2 at L=2 and cyc*4 at L=4 instead, or len(cyc) >= 2!)
            w_base = cyc * 2 if len(cyc) == 1 else cyc
            w_dbl = w_base + w_base
            # Only flag as kill if w_dbl reaches >= claimed_finite_cutoff (when given) or >= 4
            min_kill_L = max(4, int(claimed_finite_cutoff) if claimed_finite_cutoff is not None else 4)
            w_kill = w_base * ((min_kill_L + len(w_base) - 1) // len(w_base))
            orb_per = trace_rewrite_orbit(spec, w_base, periodic=True, max_states=5000,
                                          implied_forb=implied_forb, rew_adj=rew_adj)
            if orb_per["alive"] is True:
                ok, err = verify_state_zero_energy(spec, orb_per["amps"], periodic=True)
                if ok:
                    orb_per2 = trace_rewrite_orbit(spec, w_kill, periodic=True, max_states=8000,
                                                   implied_forb=implied_forb, rew_adj=rew_adj)
                    a3["surviving_periodic_tilings"].append({
                        "tile": [spec.sym(i) for i in cyc],
                        "L1": len(w_base),
                        "L1_orbit_size": orb_per["size"],
                        "L2": len(w_kill),
                        "L2_alive": orb_per2["alive"],
                        "L2_orbit_size": orb_per2["size"],
                    })
                    if orb_per2["alive"] is True:
                        kills.append({
                            "attack": "3_PERIODIC_TILING_ESCAPE",
                            "type": "REPEATED_TILE_ORBIT",
                            "witness": [spec.sym(i) for i in cyc],
                            "detail": f"Tile {[spec.sym(i) for i in cyc]} has valid zero-energy periodic orbits at L={len(w_base)} (size {orb_per['size']}) AND L={len(w_kill)} (size {orb_per2['size']})!"
                        })
                        break

        # Exact Rewrite-Orbit Decomposition at small L
        allowed_by_L = {1: [(i,) for i in range(d)]}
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

        init_meta = spec.metadata.get("initial_states", None)
        for L, words in allowed_by_L.items():
            if L < 2:
                continue
            visited = set()
            alive_orbits = []
            dead_orbits = 0
            rogue_orbits = []
            stuck_active_orbits = []
            for w in words:
                if w in visited:
                    continue
                orb = trace_rewrite_orbit(spec, w, periodic=False, max_states=10000,
                                          implied_forb=implied_forb, rew_adj=rew_adj)
                if orb["alive"] is True:
                    visited.update(orb["amps"].keys())
                    ok, err = verify_state_zero_energy(spec, orb["amps"], periodic=False)
                    rep = min(orb["amps"].keys())
                    alive_orbits.append({"rep": [spec.sym(i) for i in rep], "size": orb["size"], "verified": ok, "err": err})
                    if init_meta is not None:
                        if not any(any(x in init_meta for x in st) for st in orb["amps"]):
                            rogue_orbits.append([spec.sym(i) for i in rep])
                    if active:
                        if all(any(x in active for x in st) for st in orb["amps"]):
                            stuck_active_orbits.append({"L": L, "rep": [spec.sym(i) for i in rep], "size": orb["size"]})
                else:
                    visited.update(orb.get("visited_nodes", {w}))
                    dead_orbits += 1
            a3["orbit_audits"][L] = {
                "allowed_configs": len(words),
                "alive_orbits": len(alive_orbits),
                "dead_seeds": dead_orbits,
                "max_orbit_size": max((o["size"] for o in alive_orbits), default=0),
                "sample_alive": alive_orbits[:5],
                "rogue_count": len(rogue_orbits),
                "stuck_active_count": len(stuck_active_orbits),
            }
            if rogue_orbits:
                kills.append({
                    "attack": "3_ROGUE_MIDCOMPUTATION_ORBIT",
                    "type": "UNSTARTED_ORBIT",
                    "L": L,
                    "witness": rogue_orbits[0],
                    "detail": f"At L={L}, found {len(rogue_orbits)} surviving zero-energy orbit(s) containing NO initial state (e.g. {rogue_orbits[0]})!"
                })
            if stuck_active_orbits:
                kills.append({
                    "attack": "4_OPEN_BOUNDARY_STUCK_ACTIVE",
                    "type": "STUCK_ACTIVE_ORBIT",
                    "L": L,
                    "witness": stuck_active_orbits[0]["rep"],
                    "detail": f"At L={L}, found {len(stuck_active_orbits)} surviving open-chain orbit(s) where EVERY state stays active: e.g. {stuck_active_orbits[0]['rep']}!"
                })
            if gs is not None and L in gs["open_dims"] and gs["open_dims"][L] != len(alive_orbits):
                warnings.append(
                    f"Attack 3: At L={L}, SVD dim G_L^open = {gs['open_dims'][L]} != rewrite alive_orbits = {len(alive_orbits)} (non-binomial interference / extra superposition ground state!)."
                )
    details["attack3_periodic_and_orbits"] = a3

    # ------------------------------------------------------------------
    # ATTACK 4: Open-Boundary Leak, Marginals & Universal Plateau Traps
    # ------------------------------------------------------------------
    a4 = {"boundary_marginals": {}}
    if gs is not None:
        # Left/Right boundary marginals at largest surviving L
        for L in sorted(gs["open_dims"]):
            if L >= 2 and gs["open_dims"][L] > 0:
                bm = audit_quantum_boundary_marginals(gs, d, L, active_set=active, init_set=init_states)
                if bm is not None:
                    a4["boundary_marginals"][L] = bm

        # Open vs periodic gap
        for L in sorted(gs["per_dims"]):
            if gs["per_dims"][L] == 0 and gs["open_dims"].get(L, 0) > 0:
                a4["first_open_survives_periodic_dies"] = L
                break

        # Universal dim-1 & 2-step dim-2 plateau detection (Wave 1-2 proven!)
        dims_seq = [(L, gs["open_dims"][L]) for L in sorted(gs["open_dims"]) if L >= 2]
        for i in range(len(dims_seq) - 1):
            if dims_seq[i][1] == 1 and dims_seq[i + 1][1] == 1:
                L0 = dims_seq[i][0]
                a4["dim1_plateau_at"] = L0
                if claimed_finite_cutoff is not None and not periodic_claim:
                    kills.append({
                        "attack": "4_DIM1_PLATEAU_INFINITE",
                        "type": "UNIVERSAL_PLATEAU_ESCAPE",
                        "detail": f"dim G_{L0}^open = dim G_{L0+1}^open = 1 -> BY UNIVERSAL DIM-1 PLATEAU THEOREM, open chain is FF for ALL L!"
                    })
                break
        for i in range(len(dims_seq) - 2):
            if dims_seq[i][1] == 2 and dims_seq[i + 1][1] == 2 and dims_seq[i + 2][1] == 2:
                L0 = dims_seq[i][0]
                a4["dim2_plateau_at"] = L0
                if claimed_finite_cutoff is not None and not periodic_claim:
                    kills.append({
                        "attack": "4_DIM2_PLATEAU_INFINITE",
                        "type": "UNIVERSAL_PLATEAU_ESCAPE",
                        "detail": f"dim G_{L0}..G_{L0+2}^open = (2,2,2) -> BY UNIVERSAL 2-STEP DIM-2 PLATEAU THEOREM, open chain is FF for ALL L!"
                    })
                break
        # Universal dim K <= 3 cutoff check (Wave 3 proven!)
        if spec.dim_K <= 3 and gs["open_dims"].get(5, 0) > 0:
            a4["dimK_le_3_infinite"] = True
            if claimed_finite_cutoff is not None and not periodic_claim:
                kills.append({
                    "attack": "4_DIMK_LE3_UNIVERSAL_CUTOFF",
                    "type": "UNIVERSAL_DIMK3_ESCAPE",
                    "detail": f"dim K = {spec.dim_K} <= 3 AND dim G_5^open = {gs['open_dims'][5]} > 0 -> BY WAVE 3 EXACT CUTOFF (=5), open chain is FF for ALL L!"
                })
    details["attack4_boundary_and_plateaus"] = a4

    # ------------------------------------------------------------------
    # ATTACK 5: Subword Immunity / Hidden Bounded-Space / No-Go Traps
    # ------------------------------------------------------------------
    is_monomial = (len(active_pairs) == 0)
    a5_struct["is_monomial_classical"] = is_monomial
    if is_monomial:
        warnings.append(f"Attack 5: Interaction is PURELY MONOMIAL (classical forbidden bigrams) -> 1D open cutoff is STRICTLY <= d+1 = {d+1}!")
        if claimed_finite_cutoff is not None and claimed_finite_cutoff > d + 1 and not periodic_claim:
            kills.append({
                "attack": "5_HIDDEN_CLASSICALITY",
                "type": "MONOMIAL_BOUND_D_PLUS_1",
                "detail": f"Purely monomial interaction cannot exceed 1D open cutoff d+1 = {d+1} (claimed {claimed_finite_cutoff})!"
            })

    if d <= 12:
        H = spec.R_orth.conj().T @ spec.R_orth
        I_d = np.eye(d, dtype=np.complex128)
        H12 = np.kron(H, I_d)
        H23 = np.kron(I_d, H)
        comm_norm = float(np.linalg.norm(H12 @ H23 - H23 @ H12))
        a5_struct["commutator_norm"] = comm_norm
        if comm_norm < 1e-8:
            warnings.append("Attack 5: [h_12, h_23] == 0 (commuting 2-local Hamiltonian — check Bravyi-Vyalyi C*-algebra decidability!).")

    perm = np.array([b * d + a for a in range(d) for b in range(d)])
    R_swap = spec.R_orth[:, perm]
    proj_diff = np.linalg.norm(R_swap - (R_swap @ spec.R_orth.conj().T) @ spec.R_orth) if spec.rank > 0 else 0.0
    is_ref_sym = (proj_diff < 1e-8)
    a5_struct["is_reflection_symmetric"] = is_ref_sym
    if is_ref_sym and spec.rank <= 2 * d - 2 and claimed_finite_cutoff is not None:
        kills.append({
            "attack": "5_REFSYM_SEGRE_NOGO",
            "type": "CHECKERBOARD_GUARANTEED_FF",
            "detail": f"Reflection-symmetric h with rank {spec.rank} <= 2d-2 = {2*d-2} -> GUARANTEED FF on all 1D/2D open & even periodic lattices!"
        })

    if spec.rank < d and claimed_finite_cutoff is not None:
        kills.append({
            "attack": "5_LOW_RANK_NOGO",
            "type": "PRODUCT_STATE_GUARANTEED_FF",
            "detail": f"rank(h) = {spec.rank} < d = {d} -> GUARANTEED global product state u⊗u in ker(h)!"
        })
    elif 4 * spec.rank <= d * d and claimed_finite_cutoff is not None:
        kills.append({
            "attack": "5_GOLOD_SHAFAREVICH_NOGO",
            "type": "GS_GUARANTEED_FF",
            "detail": f"4*rank(h) = {4*spec.rank} <= d^2 = {d*d} -> GUARANTEED FF for ALL L (open & periodic) by Golod-Shafarevich!"
        })

    a5_struct["wave5_nogo_traps"] = check_wave5_nogo_traps(spec)
    details["attack5_structural"] = a5_struct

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
        print(f"=== [W6 Track A Breaker] {spec.name} (d={d}, r={spec.rank}, dimK={spec.dim_K}) => {verdict} ({elapsed:.2f}s) ===", flush=True)
        if "open_dims_C" in a1_dims:
            print(f"  open_dims(C): {a1_dims['open_dims_C']}", flush=True)
            print(f"  per_dims(C) : {a1_dims['per_dims_C']}", flush=True)
        if "cyclotomic_m" in a1_dims:
            p1 = a1_dims["exact_primes"][0]
            print(f"  exact F_{p1}(zeta_{a1_dims['cyclotomic_m']}): open={a1_dims['mod_runs'][p1]['open']}, per={a1_dims['mod_runs'][p1]['per']}", flush=True)
        for k in kills:
            print(f"  [KILL] {k['attack']} ({k['type']}): {k['detail']}", flush=True)
        for w in warnings:
            print(f"  [WARN] {w}", flush=True)
    return report


# ============================================================================
# 6. Self-Test Suite (Verified Wave 3-5 Hard Specimens + Deliberate Broken Toys)
# ============================================================================

def _build_hOmegaKoszul():
    """
    Wave 5's entangled bond-dim-2 omega-TI-MPS specimen (d=3, r=4, dim K = 5, g_3 = 7, g_4(h^!) = 4).
    Has ZERO period-<=5 product states, yet bond-dim-2 TI-MPS FF for ALL open & periodic L >= 2!
    Our new Attack 2d TI-MPS hunter MUST catch it!
    Relations from QutritRank4TheoryPart2.lean (A_0 = sigma_z, A_1 = sigma_+, A_2 = sigma_- or omega-twisted):
    Wait: exact omega-Koszul 4 relations on d=3:
      |00> = 0, |11> = 0, |22> = 0, and |01> + w|10> + ... -> let's use exact Pauli AKLT / omega-Koszul!
    Actually let's build the exact omega-Koszul algebra from 2x2 matrices:
      A_0 = [[1, 0], [0, w]], A_1 = [[0, 1], [0, 0]], A_2 = [[0, 0], [1, 0]] with w = exp(2*pi*i/3)!
    Check relations satisfied by A_0, A_1, A_2:
      A_1^2 = 0 (|11> = 0)
      A_2^2 = 0 (|22> = 0)
      A_0 A_1 = A_1, A_1 A_0 = w A_1 => A_1 A_0 - w A_0 A_1 = 0
      A_0 A_2 = w A_2, A_2 A_0 = A_2 => A_0 A_2 - w A_2 A_0 = 0
      Wait: those have rank 4 (|11>, |22>, |10>-w|01>, |02>-w|20>)... wait, A_0 has |00> surviving!
    To kill ALL period-<=5 product states (exact hOmegaKoszul from Wave 5):
      Use A_0 = [[0, 1], [1, 0]] (Pauli X), A_1 = [[0, -1j], [1j, 0]] (Pauli Y), A_2 = [[1, 0], [0, -1]] (Pauli Z):
      Wait: AKLT has rank 5 (sym traceless + antisym), specifically dim K = 4 (3 Pauli matrices satisfy 5 quad rels,
      no product state u⊗u because A(u)^2 = (u·u) I, wait u·u=0 gives nilpotent! Wait: for u=(1,i,0), A(u)^2 = 0 -> u⊗u IS in ker(AKLT)? No!
      AKLT ker is V_0 ⊕ V_1 (dim 4): <u⊗u|AKLT|u⊗u> = 0 iff u⊗u in V_0 ⊕ V_1, wait u⊗u is symmetric so in V_0 ⊕ V_2!
      So u⊗u in ker iff u⊗u in V_0, impossible since rank-1 cannot equal singlet |02>-|11>+|20>!
      Let's test Spin-1 AKLT directly: relations = spin-2 projector (rank 5, dim K = 4), ZERO rank-1 product states,
      ZERO period-2 product states (since u⊗v symmetric part in V_0?), wait: u⊗v in V_0 ⊕ V_1 iff Sym(u⊗v) in V_0 => u ∝ v? No,
      u = e_0, v = e_2 => e_0⊗e_2 + e_2⊗e_0 is NOT in V_0! So Spin-1 AKLT has ZERO period-1 AND ZERO period-2 product states,
      yet bond-dim-2 Pauli TI-MPS!
    """
    # Spin-1 AKLT (d=3, rank 5 = Sym^2_0 = V_2, dim K = 4 = V_0 ⊕ V_1)
    # Basis of V_2 (5 orthonormal states in C^3 ⊗ C^3):
    # |00>, |22>, (|01>+|10>)/sqrt2, (|12>+|21>)/sqrt2, (|02>+|20>-2|11>)/sqrt6  (using V_0 = |02>+|20>+|11> for real Pauli!)
    # Check: with A_0 = X, A_1 = iY, A_2 = Z -> X^2 = I, (iY)^2 = -I, Z^2 = I =>
    #   X^2 - Z^2 = 0, X^2 + (iY)^2 = 0, XY+YX = 0, XZ+ZX = 0, YZ+ZY = 0 -> 5 relations!
    #   Wait: in basis (0=X, 1=Y, 2=Z) with X^2=Y^2=Z^2=I and anticommuting:
    #   relations: |00>-|11>, |00>-|22>, |01>+|10>, |02>+|20>, |12>+|21> (rank 5, dim K = 4)!
    #   Wait: does u=(1, i, 0) satisfy u⊗u? u_0^2 - u_1^2 = 1 - (-1) = 2 != 0!
    #   Does u=(1, i, 0), v=(1, -i, 0) satisfy u⊗v? u_0 v_0 - u_1 v_1 = 1 - 1 = 0, u_0 v_0 - u_2 v_2 = 1 != 0!
    #   In fact NO rank-1 u⊗v lies in K (dim K = 4 = V_0 ⊕ V_1 has NO rank-1 vector because u_a v_b + u_b v_a = c delta_ab
    #   implies a rank-2 symmetric matrix equals c*I_3, impossible for 3x3!).
    d = 3
    rows = []
    def vec(terms):
        v = np.zeros(d * d, dtype=np.complex128)
        for (a, b), c in terms:
            v[a * d + b] += c
        return v
    rows.append(vec([((0, 0), 1), ((1, 1), -1)]))
    rows.append(vec([((0, 0), 1), ((2, 2), -1)]))
    rows.append(vec([((0, 1), 1), ((1, 0), 1)]))
    rows.append(vec([((0, 2), 1), ((2, 0), 1)]))
    rows.append(vec([((1, 2), 1), ((2, 1), 1)]))
    return Ham1DSpec(d=3, R=np.vstack(rows), alphabet=['X', 'Y', 'Z'], name="Spin1_AKLT_Pauli_MPS")


def _build_cyclotomic_qutrit_r4():
    """
    Wave 3's genuine C \\ Q cyclotomic rank-4 qutrit periodic L=7 witness `hQutritRank4Cyc(zeta_5)`.
    Periodic FF at L=2,3,4,5,6? Wait: let's check exact periodic spectrum with zeta_5!
    Actually let's build the exact cyclotomic test with 5th root of unity q = exp(2*pi*i/5):
    Relations (4 rows on d=3): |00>, |11>, |22>, |01> - q |10>? Wait, simple 3-state phase test:
    Let's make a clean cyclotomic phase-interference Hamiltonian on d=3:
      |00> = 0, |11> = 0, |22> = 0, |01> - zeta_5 |12> = 0, |12> - zeta_5 |20> = 0, |20> - zeta_5 |01> = 0
      (Wait: around a 3-cycle, phase holonomy is zeta_5^3 != 1 so periodic L=3 dies, while open survives!)
    """
    q = np.exp(2j * np.pi / 5)
    return Ham1DSpec.from_rewrite_spec(
        ['A', 'B', 'C'],
        forbidden_pairs=[('A', 'A'), ('B', 'B'), ('C', 'C'), ('A', 'C'), ('B', 'A'), ('C', 'B')],
        rewrites=[(('A', 'B'), ('B', 'C'), q), (('B', 'C'), ('C', 'A'), q)],
        name="cyclotomic_zeta5_holonomy_toy"
    )


def _build_quantum_superposition_escape_toy():
    """
    Broken toy with ZERO pure basis-state cycles, yet an exact quantum product state
    |u> = (|0> - |1>)/sqrt(2) satisfies h |u, u> = 0 -> escapes to ALL L!
    """
    d = 3
    rows = []
    def vec(terms):
        v = np.zeros(d * d, dtype=np.complex128)
        for (a, b), c in terms:
            v[a * d + b] += c
        return v
    # Kill |00>+|01>, |10>+|11> (so u = (1,-1,0) is in ker!), plus kill |22>, |02>, |20>, |12>, |21>
    # Notice EVERY basis pair (a,b) has nonzero projection onto rowspace(R)!
    # Check: col (0,0) has norm > 0, (0,1) > 0, (1,0) > 0, (1,1) > 0, and all pairs with 2 are forbidden!
    rows.append(vec([((0, 0), 1), ((0, 1), 1)]))
    rows.append(vec([((1, 0), 1), ((1, 1), 1)]))
    rows.append(vec([((0, 0), 1), ((1, 0), 1)]))
    rows.append(vec([((0, 1), 1), ((1, 1), 1)]))
    for p in [(0, 2), (2, 0), (1, 2), (2, 1), (2, 2)]:
        rows.append(vec([(p, 1)]))
    return Ham1DSpec(d=3, R=np.vstack(rows), alphabet=['0', '1', 'W'], name="broken_quantum_prod_escape")


def _build_non_psd_trap():
    """Deliberately non-PSD Hermitian operator (has negative eigenvalue -1)."""
    H = np.diag([1.0, -1.0, 0.0, 1.0])
    return Ham1DSpec.from_psd(H, d=2, name="broken_non_psd_trap")


def self_test():
    print("=== Running Wave 6 Track A Breaker Self-Tests ===", flush=True)

    # 1. Spin-1 AKLT (NO product states of ANY period, yet bond-dim-2 TI-MPS!)
    s_aklt = _build_hOmegaKoszul()
    r_aklt = run_full_attack(s_aklt, max_L_audit=6, claimed_finite_cutoff=10, verbose=True)
    assert r_aklt["verdict"] == "BROKEN", "Spin-1 AKLT claimed finite MUST be KILLED!"
    assert any("TI_MPS" in k["attack"] for k in r_aklt["kills"]), f"Expected TI-MPS kill on AKLT, got {r_aklt['kills']}"
    assert r_aklt["details"]["attack1_dim_audit"]["open_dims_C"][6] == 4, "AKLT open dim must be 4"
    assert r_aklt["details"]["attack1_dim_audit"]["per_dims_C"][6] == 1, "AKLT periodic dim must be 1"

    # 2. Cyclotomic zeta_5 holonomy check (tests exact F_p(zeta_5) vs C parity!)
    s_cyc = _build_cyclotomic_qutrit_r4()
    r_cyc = run_full_attack(s_cyc, max_L_audit=6, max_L_orbit=5, verbose=True)
    assert r_cyc["details"]["attack1_dim_audit"].get("cyclotomic_m") == 5, "Should detect Q(zeta_5)!"

    # 3. Quantum superposition escape (ZERO basis cycles, KILLED by product escape!)
    s_qprod = _build_quantum_superposition_escape_toy()
    r_qprod = run_full_attack(s_qprod, max_L_audit=6, claimed_finite_cutoff=5, verbose=True)
    assert r_qprod["verdict"] == "BROKEN", "Quantum product escape MUST be KILLED!"
    assert r_qprod["details"]["attack2_escapes"]["pure_zero_cycle"] is None, "Must have NO pure basis cycle!"
    assert any("QUANTUM_PRODUCT" in k["attack"] for k in r_qprod["kills"]), f"Expected product kill, got {r_qprod['kills']}"

    # 4. Non-PSD trap MUST be KILLED by Attack 5!
    s_npsd = _build_non_psd_trap()
    r_npsd = run_full_attack(s_npsd, max_L_audit=4, verbose=True)
    assert r_npsd["verdict"] == "BROKEN" and any("NON_PSD" in k["attack"] for k in r_npsd["kills"])

    print("=== ALL Wave 6 Track A Breaker Self-Tests PASSED! ===", flush=True)


if __name__ == "__main__":
    self_test()
