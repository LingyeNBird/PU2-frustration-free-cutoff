#!/usr/bin/env python3
"""
Route A:
1. Exact Q verification + graded integer MPS + reduced NC Gröbner basis certificates
   for our ultra-sparse 7-nnz qutrit witnesses:
   - Rank 5 (dim K = 4): 1D open FF at L=5, frustrated at L=6
   - Rank 4 (dim K = 5): 1D open FF at L=7, frustrated at L=8
   - Rank 5 (dim K = 4): 1D periodic FF at L=2,3,4, frustrated at L=5 (and check open L=2..20!)
2. Check 1D periodic cutoff for qutrit rank 6 (dim K = 3): exhaustive F_2 + SA mod 101.
"""
import time
from fractions import Fraction
from collections import defaultdict
import numpy as np

t0 = time.time()

# ---------- Exact Q Linear Algebra Utilities ----------

def q_rref(mat):
    """Exact RREF over Q (list of lists of Fraction). Returns (rref_rows, pivots)."""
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

def q_nullspace(mat, n):
    """Exact basis of right nullspace of mat (m x n) over Q."""
    R, pivs = q_rref(mat)
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivs):
            v[pc] = -R[row_idx][fc]
        basis.append(v)
    return basis

def compute_graded_algebra_exact_Q(rels_int, max_L=12, check_periodic=False):
    """
    Given integer relation rows (each length 9, index 3*a+b),
    computes exact graded algebra A_k = V^{\otimes k} / I_k over Q:
      - dims[k] = dim A_k
      - right-multiplication matrices M[k][c] : A_k -> A_{k+1} (exact Q)
      - left-multiplication matrices Lm[k][c] : A_k -> A_{k+1} (exact Q)
      - basis words B[k]
    Note: A_k is dual to G_k^{open}! So right-mult matrices satisfy
      sum c_{ab} M_k[a] M_{k+1}[b] = 0!
    """
    # Represent basis of A_k as a list of words of length k (normal forms).
    # Actually let's use exact row-space reduction on A_k * V -> A_{k+1}:
    # At k=0: dim 1, basis [()]
    # At k=1: dim 3, basis [(0,), (1,), (2,)]
    # M[0][c] is 1 x 3 matrix (row e_c)
    dims = [1, 3]
    M_right = [
        [[[Fraction(1 if j == c else 0) for j in range(3)]] for c in range(3)]
    ]
    L_left = [
        [[[Fraction(1 if j == c else 0) for j in range(3)]] for c in range(3)]
    ]
    words = [[()], [(0,), (1,), (2,)]]

    # Build A_k -> A_{k+1} inductively:
    # A_{k+1} = (A_k \otimes V) / R_k, where R_k = image of (A_{k-1} \otimes R) inside A_k \otimes V!
    # Wait: an element of A_{k-1} \otimes R is sum_{a,b} r_{ab} (M_{k-1}[a] \otimes e_b) in A_k \otimes V!
    # Indexing of A_k \otimes V: (i, b) -> i * 3 + b (size dims[k] * 3).
    per_dims = []

    for k in range(1, max_L):
        dk_1 = dims[k - 1]
        dk = dims[k]
        if dk == 0:
            dims.append(0)
            M_right.append([[] for _ in range(3)])
            L_left.append([[] for _ in range(3)])
            words.append([])
            if check_periodic:
                per_dims.append(0)
            continue

        # Relations in A_k \otimes V: for each r in rels_int, each row u of A_{k-1}:
        # vector in A_k \otimes V has entry at (i, b) = sum_a r_{ab} M_{k-1}[a][u][i]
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

        # Projection P: (A_k \otimes V) -> A_{k+1} (dk*3 rows, dk1 cols)
        # For free_cols[j], maps to e_j.
        # For pivs[row_idx], maps to -sum_j R_rref[row_idx][free_cols[j]] e_j.
        P = [[Fraction(0)] * dk1 for _ in range(dk * 3)]
        for j, fc in enumerate(free_cols):
            P[fc][j] = Fraction(1)
        for row_idx, pc in enumerate(pivs):
            for j, fc in enumerate(free_cols):
                P[pc][j] = -R_rref[row_idx][fc]

        # Right-mult matrices M_right[k][c]: dk x dk1
        Mk = []
        for c in range(3):
            mat = [P[i * 3 + c][:] for i in range(dk)]
            Mk.append(mat)
        M_right.append(Mk)

        # Basis words
        wk1 = [words[k][fc // 3] + (fc % 3,) for fc in free_cols]
        words.append(wk1)

        # Left-mult matrices L_left[k][b]: dk x dk1
        # Satisfying L_left[k][b] acts on basis element (i, c) -> L_left[k-1][b] applied to i, then right-mult by c!
        # i.e. for basis word w_j = (prev_word_i) ++ [c], b * w_j = (b * prev_word_i) * c
        # Let's compute L_left[k][b] cleanly using the basis words of A_k:
        # Actually by recursion on k:
        # Row j of L_left[k][b] corresponds to basis word words[k][j] = w_prev ++ (c,)
        # Wait: words[k] came from free_cols of A_{k-1} \otimes V, so words[k][j] = words[k-1][i0] ++ (c0,)
        # Therefore b * (words[k-1][i0] * c0) = (b * words[k-1][i0]) * c0 = (L_left[k-1][b][i0]) * M_right[k][c0]!
        Lk = []
        # Reconstruct (i0, c0) for each basis element of A_k:
        # Wait: let's just store parent_idx for words! Or compute via evaluation of word w_j in A_{k+1}:
        for b in range(3):
            mat = [[Fraction(0)] * dk1 for _ in range(dk)]
            for j, w in enumerate(words[k]):
                # Evaluate (b,) + w in A_{k+1} via M_right[0..k]!
                vec = [Fraction(1)]
                for step, ch in enumerate((b,) + w):
                    # vec * M_right[step][ch]
                    nxt = [Fraction(0)] * dims[step + 1]
                    mat_s = M_right[step][ch]
                    for r_i, val in enumerate(vec):
                        if val != 0:
                            for c_i in range(dims[step + 1]):
                                nxt[c_i] += val * mat_s[r_i][c_i]
                    vec = nxt
                mat[j] = vec
            Lk.append(mat)
        L_left.append(Lk)

        # Verify L_left[k-1][b] * M_right[k][c] == M_right[k-1][c] * L_left[k][b] (for k >= 1):
        # Wait: L_left[k-1][b] is (dk_1 x dk), M_right[k][c] is (dk x dk1)
        # M_right[k-1][c] is (dk_1 x dk), L_left[k][b] is (dk x dk1)
        for b in range(3):
            for c in range(3):
                for r_i in range(dk_1):
                    for c_i in range(dk1):
                        lhs = sum(L_left[k - 1][b][r_i][m] * M_right[k][c][m][c_i] for m in range(dk))
                        rhs = sum(M_right[k - 1][c][r_i][m] * L_left[k][b][m][c_i] for m in range(dk))
                        assert lhs == rhs, f"LR comm failed at k={k}"

        if check_periodic:
            # Periodic ring of length L = k + 1 (>= 2):
            # Wrap relation: for each r in rels_int, each row u of A_{L-2} (= A_{k-1}):
            # sum_{a, b} r_{ab} (L_left[k-1][b] * M_right[k][a])[u, :] = 0 in A_{L} (= A_{k+1})
            # Wait: wrap bond is (L-1, 0), so site L-1 is `a` and site 0 is `b`!
            # The state has word `b ++ mid ++ a` where `mid` has length L-2!
            # Wait: `(L_left[L-2][b] * M_right[L-1][a])` maps `mid` (in A_{L-2}) to `b * mid * a` (in A_L)!
            wrap_rows = []
            for r in rels_int:
                for u in range(dk_1):
                    vec = [Fraction(0)] * dk1
                    for a in range(3):
                        for b in range(3):
                            coeff = r[3 * a + b]
                            if coeff != 0:
                                for m in range(dk):
                                    lv = L_left[k - 1][b][u][m]
                                    if lv != 0:
                                        for c_i in range(dk1):
                                            vec[c_i] += coeff * lv * M_right[k][a][m][c_i]
                    if any(x != 0 for x in vec):
                        wrap_rows.append(vec)
            _, wpivs = q_rref(wrap_rows)
            per_dims.append(dk1 - len(wpivs))

    return dims, M_right, L_left, words, per_dims

def scale_matrices_to_int(dims, M_right, L_left=None):
    """Clear denominators in M_right[k] (by scaling each step k by LCM of its denominators)."""
    from math import gcd
    def lcm(a, b): return a * b // gcd(a, b)
    M_int = []
    L_int = [] if L_left is not None else None
    scales = []
    for k in range(len(M_right)):
        d = 1
        for c in range(3):
            for row in M_right[k][c]:
                for x in row:
                    d = lcm(d, x.denominator)
        if L_left is not None and k < len(L_left):
            for c in range(3):
                for row in L_left[k][c]:
                    for x in row:
                        d = lcm(d, x.denominator)
        scales.append(d)
        M_int.append([[[int(x * d) for x in row] for row in M_right[k][c]] for c in range(3)])
        if L_left is not None and k < len(L_left):
            L_int.append([[[int(x * d) for x in row] for row in L_left[k][c]] for c in range(3)])
    return M_int, L_int, scales

# ---------- Reduced NC Gröbner Basis with Derivation Certificates ----------

def compute_nc_gb_with_certs(rels_int, max_deg, ord_weights=(0, 1, 2)):
    """
    Computes homogeneous NC Gröbner basis up to degree max_deg under deglex with letter weights `ord_weights`,
    recording exact derivation certificates!
    Each relation is stored as dict: word (tuple of ints) -> Fraction.
    """
    def word_rank(w):
        r = 0
        for ch in w:
            r = r * 3 + ord_weights[ch]
        return r

    def lm_of(poly):
        return max(poly.keys(), key=lambda w: (len(w), word_rank(w)))

    def norm_monic(poly):
        poly = {w: c for w, c in poly.items() if c != 0}
        if not poly:
            return None, None, Fraction(0)
        lm = lm_of(poly)
        lc = poly[lm]
        return {w: c / lc for w, c in poly.items()}, lm, lc

    def add_poly(p1, p2, scale=Fraction(1)):
        out = dict(p1)
        for w, c in p2.items():
            nv = out.get(w, Fraction(0)) + scale * c
            if nv == 0:
                out.pop(w, None)
            else:
                out[w] = nv
        return out

    # Initial degree-2 relations, reduced via Gaussian elimination under deglex!
    deg2_words = sorted([(a, b) for a in range(3) for b in range(3)], key=word_rank, reverse=True)
    # Build matrix with columns in descending word_rank order
    mat2 = [[Fraction(r[3 * a + b]) for (a, b) in deg2_words] for r in rels_int]
    rref2, pivs2 = q_rref(mat2)

    gb = []  # list of (deg, poly_dict, lm, cert_or_None)
    for row in rref2:
        poly = {deg2_words[j]: row[j] for j in range(9) if row[j] != 0}
        p, lm, _ = norm_monic(poly)
        gb.append((2, p, lm, None))

    def reduce_with_trace(poly, gb_list):
        """Reduce poly modulo gb_list, tracking (coeff, gb_idx, left, right) subtracted."""
        p = dict(poly)
        trace = []  # subtracted terms: p_orig - sum (c, idx, l, r) * gb[idx] = p_rem
        while p:
            # Find highest reducible term
            best = None
            for w in sorted(p.keys(), key=lambda u: (len(u), word_rank(u)), reverse=True):
                # Check if any gb[idx] divides w
                hit = None
                for idx, (d, gp, glm, _) in enumerate(gb_list):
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
            _, gp, _, _ = gb_list[idx]
            trace.append((-coeff, idx, left, right))
            for gw, gc in gp.items():
                nw = left + gw + right
                nv = p.get(nw, Fraction(0)) - coeff * gc
                if nv == 0:
                    p.pop(nw, None)
                else:
                    p[nw] = nv
        return p, trace

    # Compute overlaps degree by degree!
    for deg in range(3, max_deg + 1):
        changed = True
        while changed:
            changed = False
            # Enumerate all overlaps of pairs (i, j) of total length `deg`
            n_gb = len(gb)
            for i in range(n_gb):
                di, pi, lmi, _ = gb[i]
                for j in range(n_gb):
                    dj, pj, lmj, _ = gb[j]
                    # Overlap length ov: 1 <= ov < min(di, dj), di + dj - ov == deg
                    ov = di + dj - deg
                    if not (1 <= ov < min(di, dj)):
                        continue
                    if lmi[di - ov:] != lmj[:ov]:
                        continue
                    # S-polynomial: pi * lmj[ov:] - lmi[:di - ov] * pj
                    r_pad = lmj[ov:]
                    l_pad = lmi[:di - ov]
                    spoly = {}
                    for w, c in pi.items():
                        nw = w + r_pad
                        spoly[nw] = spoly.get(nw, Fraction(0)) + c
                    for w, c in pj.items():
                        nw = l_pad + w
                        spoly[nw] = spoly.get(nw, Fraction(0)) - c
                    spoly = {w: c for w, c in spoly.items() if c != 0}
                    if not spoly:
                        continue
                    rem, trace = reduce_with_trace(spoly, gb)
                    if rem:
                        p_new, lm_new, lc_new = norm_monic(rem)
                        # Note: spoly + sum trace = rem = lc_new * p_new
                        # So comb = [(1, i, (), r_pad), (-1, j, l_pad, ())] + trace produces lc_new * p_new!
                        comb = [(Fraction(1), i, (), r_pad), (Fraction(-1), j, l_pad, ())] + trace
                        gb.append((deg, p_new, lm_new, (lc_new, comb)))
                        changed = True
                        break
                if changed:
                    break

    # Compute normal words B_0, ..., B_{max_deg}
    lms = [lm for (_, _, lm, _) in gb]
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

# ---------- Test All Three Candidate Witnesses ----------

candidates = [
    ("Rank 5 (dim K=4) Open L=6", [
        [1,0,0, 0,0,0, 0,0,0],   # xx
        [0,1,0, 0,0,0, 0,0,0],   # xy
        [0,0,1, 0,0,1, 0,0,0],   # xz + yz
        [0,0,0, 0,1,0,-1,0,0],   # yy - zx
        [0,0,0, 0,0,0, 0,0,1],   # zz
    ], 7, False),
    ("Rank 4 (dim K=5) Open L=8", [
        [1,0,0, 0,0,0, 0,0,0],   # xx
        [0,1,0, 0,1,0, 0,-1,0],  # xy + yy - zy
        [0,0,0, 0,0,1, 0,0,0],   # yz
        [0,0,0, 0,0,0, 1,0,1],   # zx + zz
    ], 9, False),
    ("Rank 5 (dim K=4) Periodic L=5", [
        [1,0,0, 0,0,0, 0,0,-1],  # xx - zz
        [0,0,0, 1,0,0, 0,0,0],   # yx
        [0,0,0, 0,1,0, 0,0,0],   # yy
        [0,0,0, 0,0,1, 0,0,1],   # yz + zz
        [0,0,0, 0,0,0, 0,1,0],   # zy
    ], 10, True),
]

from itertools import permutations

for name, rels, max_L, do_per in candidates:
    print(f"\n================ {name} ================")
    dims, M_r, L_l, words, pdims = compute_graded_algebra_exact_Q(rels, max_L=max_L, check_periodic=do_per)
    print(f"Exact Q open dims (0..{max_L}): {dims}")
    if do_per:
        print(f"Exact Q periodic dims (2..{max_L}): {pdims}")
    M_int, L_int, scales = scale_matrices_to_int(dims, M_r, L_l)
    print(f"Denominator scales: {scales}")
    if not do_per:
        death_L = dims.index(0)
        print(f"EXACT Q DEATH L = {death_L}, FF at L = {death_L - 1} (dim = {dims[death_L - 1]})")
        print(f"Surviving word(s) at L={death_L - 1}: {words[death_L - 1]}")
        # Find best letter ordering (smallest GB!)
        best_ord = None
        best_gb = None
        best_B = None
        for perm in permutations([0, 1, 2]):
            gb, B = compute_nc_gb_with_certs(rels, death_L, ord_weights=perm)
            if len(B[death_L]) == 0:
                if best_gb is None or len(gb) < len(best_gb):
                    best_ord, best_gb, best_B = perm, gb, B
        print(f"Best ord = {best_ord}, |GB| = {len(best_gb)}, |B_k| = {[len(b) for b in best_B]}")
        for idx, (d, p, lm, cert) in enumerate(best_gb):
            print(f"  GB[{idx}] (deg {d}, lm={lm}): {p}")
    else:
        # Check open growth further!
        print(f"Basis words at k=4,5,6: {[len(words[k]) for k in range(len(words))]}")
        for k in range(2, 7):
            print(f"  words[{k}]: {words[k]}")
        # Compute GB up to deg 5 to see periodic death!
        for perm in permutations([0, 1, 2]):
            gb, B = compute_nc_gb_with_certs(rels, 5, ord_weights=perm)
            print(f"  ord={perm}: |GB|={len(gb)}, |B_5|={len(B[5])}, B_5={B[5]}")
            break

# ---------- Part 2: Check Rank 6 (dim K = 3) Periodic Cutoff Exhaustively over F_2 & Targeted over F_101 ----------
print("\n================ Rank 6 (dim K = 3) Periodic Cutoff Check ================")
import subprocess, ctypes

c_src = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

static int mod_inv(int a, int p) {
    a %= p; if (a < 0) a += p;
    int t = 0, nt = 1, r = p, nr = a;
    while (nr) { int q = r / nr; int tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
    return t < 0 ? t + p : t;
}

static int rref_mod(int *A, int rows, int cols, int p, int *pivs) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) if (A[i * cols + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < cols; j++) { int t = A[r*cols+j]; A[r*cols+j] = A[piv*cols+j]; A[piv*cols+j] = t; }
        int inv = mod_inv(A[r*cols+c], p);
        for (int j = c; j < cols; j++) A[r*cols+j] = (A[r*cols+j] * inv) % p;
        for (int i = 0; i < rows; i++) if (i != r && A[i*cols+c] != 0) {
            int f = A[i*cols+c];
            for (int j = c; j < cols; j++) {
                int v = A[i*cols+j] - f * A[r*cols+j];
                v %= p; if (v < 0) v += p;
                A[i*cols+j] = v;
            }
        }
        pivs[r++] = c;
    }
    return r;
}

/* Compute exact periodic dimensions for L = 2, 3, 4, 5 for r_rows relations in M_3(F_p) */
int check_per_rank(const int *rels, int r_rows, int p, int max_L, int *per_out) {
    /* Maintain basis of A_k and right/left mult matrices up to max_L, cap dim <= 60 */
    int dims[10];
    dims[0] = 1; dims[1] = 3;
    int M[8][3][60][60];
    int Lm[8][3][60][60];
    memset(M, 0, sizeof(M));
    memset(Lm, 0, sizeof(Lm));
    for (int c = 0; c < 3; c++) { M[0][c][0][c] = 1; Lm[0][c][0][c] = 1; }
    int word_parent[8][60];
    int word_char[8][60];
    for (int c = 0; c < 3; c++) { word_parent[1][c] = 0; word_char[1][c] = c; }

    int mat[1200 * 180];
    int pivs[180];
    int is_piv[180], free_idx[180];
    int P[180][60];

    for (int k = 1; k < max_L; k++) {
        int dk1 = dims[k-1], dk = dims[k];
        if (dk == 0) {
            for (int l = k; l < max_L; l++) per_out[l - 1] = 0;
            return 0;
        }
        int cols = dk * 3;
        int nrows = 0;
        for (int ri = 0; ri < r_rows; ri++) {
            for (int u = 0; u < dk1; u++) {
                int *row = &mat[nrows * cols];
                memset(row, 0, cols * sizeof(int));
                int nz = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int coeff = rels[ri * 9 + 3*a + b];
                        if (!coeff) continue;
                        for (int i = 0; i < dk; i++) {
                            int mv = M[k-1][a][u][i];
                            if (mv) {
                                int v = (row[i*3 + b] + coeff * mv) % p;
                                if (v < 0) v += p;
                                row[i*3 + b] = v;
                                nz = 1;
                            }
                        }
                    }
                }
                if (nz) nrows++;
            }
        }
        int rk = rref_mod(mat, nrows, cols, p, pivs);
        int dk_next = cols - rk;
        if (dk_next > 60) return -1;
        dims[k+1] = dk_next;
        memset(is_piv, 0, cols * sizeof(int));
        for (int i = 0; i < rk; i++) is_piv[pivs[i]] = 1;
        int nf = 0;
        for (int c = 0; c < cols; c++) if (!is_piv[c]) {
            word_parent[k+1][nf] = c / 3;
            word_char[k+1][nf] = c % 3;
            free_idx[nf++] = c;
        }
        memset(P, 0, sizeof(P));
        for (int j = 0; j < dk_next; j++) P[free_idx[j]][j] = 1;
        for (int i = 0; i < rk; i++) {
            int pc = pivs[i];
            for (int j = 0; j < dk_next; j++) {
                int v = p - mat[i*cols + free_idx[j]];
                if (v == p) v = 0;
                P[pc][j] = v;
            }
        }
        for (int c = 0; c < 3; c++)
            for (int i = 0; i < dk; i++)
                for (int j = 0; j < dk_next; j++)
                    M[k][c][i][j] = P[i*3 + c][j];

        /* Left mult Lm[k][b]: row j corresponds to word_parent[k][j] ++ word_char[k][j].
           So b * (parent * ch) = (b * parent) * ch = Lm[k-1][b][parent] * M[k][ch]! */
        for (int b = 0; b < 3; b++) {
            for (int j = 0; j < dk; j++) {
                int par = word_parent[k][j];
                int ch = word_char[k][j];
                for (int c_i = 0; c_i < dk_next; c_i++) {
                    long long s = 0;
                    for (int m = 0; m < dk; m++)
                        s += (long long)Lm[k-1][b][par][m] * M[k][ch][m][c_i];
                    Lm[k][b][j][c_i] = (int)(s % p);
                }
            }
        }

        /* Periodic dim at L = k + 1 */
        int wrows = 0;
        for (int ri = 0; ri < r_rows; ri++) {
            for (int u = 0; u < dk1; u++) {
                int *row = &mat[wrows * dk_next];
                memset(row, 0, dk_next * sizeof(int));
                int nz = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        int coeff = rels[ri * 9 + 3*a + b];
                        if (!coeff) continue;
                        for (int m = 0; m < dk; m++) {
                            int lv = Lm[k-1][b][u][m];
                            if (!lv) continue;
                            for (int c_i = 0; c_i < dk_next; c_i++) {
                                int mv = M[k][a][m][c_i];
                                if (mv) {
                                    int v = (row[c_i] + coeff * lv * mv) % p;
                                    if (v < 0) v += p;
                                    row[c_i] = v;
                                    nz = 1;
                                }
                            }
                        }
                    }
                }
                if (nz) wrows++;
            }
        }
        int wrk = rref_mod(mat, wrows, dk_next, p, pivs);
        per_out[k - 1] = dk_next - wrk;
    }
    return 1;
}

/* Exhaustive F_2 check of ALL 3-dim subspaces K of F_2^9 (i.e. rank 6)!
   There are 788,035 of them! Actually even faster: iterate over all 6-dim R in RREF over F_2! */
void exhaustive_f2_rank6_periodic(int *hist_death) {
    /* Every 6-dim subspace of F_2^9 has a unique RREF determined by 3 free columns (84 choices)
       and 6*3 = 18 bits above/right of pivots: wait, entries are ONLY in columns AFTER pivot!
       Specifically for pivot p_i and free column f_j, entry is free iff f_j > p_i! */
    int comb[3];
    int rels[54];
    int per_out[8];
    for (int f0 = 0; f0 < 9; f0++)
    for (int f1 = f0 + 1; f1 < 9; f1++)
    for (int f2 = f1 + 1; f2 < 9; f2++) {
        int is_free[9] = {0};
        is_free[f0] = is_free[f1] = is_free[f2] = 1;
        int piv_cols[6], np = 0;
        for (int c = 0; c < 9; c++) if (!is_free[c]) piv_cols[np++] = c;
        int fcols[3] = {f0, f1, f2};
        int pos_r[18], pos_c[18], nbits = 0;
        for (int i = 0; i < 6; i++)
            for (int j = 0; j < 3; j++)
                if (fcols[j] > piv_cols[i]) { pos_r[nbits] = i; pos_c[nbits] = fcols[j]; nbits++; }
        int total = 1 << nbits;
        for (int mask = 0; mask < total; mask++) {
            memset(rels, 0, sizeof(rels));
            for (int i = 0; i < 6; i++) rels[i*9 + piv_cols[i]] = 1;
            for (int b = 0; b < nbits; b++)
                if ((mask >> b) & 1) rels[pos_r[b]*9 + pos_c[b]] = 1;
            int ok = check_per_rank(rels, 6, 2, 6, per_out);
            /* First death L in {2,3,4,5,6}, or 7 if all > 0 */
            int d = 7;
            for (int idx = 0; idx < 5; idx++) {
                if (per_out[idx] == 0) { d = idx + 2; break; }
            }
            hist_death[d]++;
            if (d >= 4 && d <= 6) {
                /* Print first few if any! */
                if (hist_death[d] <= 3) {
                    /* we'll detect from histogram */
                }
            }
        }
    }
}
'''

with open("/tmp/route_a_per_r6.c", "w") as f:
    f.write(c_src)
subprocess.run(["gcc", "-O3", "-shared", "-fPIC", "/tmp/route_a_per_r6.c", "-o", "/tmp/route_a_per_r6.so"], check=True)
lib = ctypes.CDLL("/tmp/route_a_per_r6.so")
hist = (ctypes.c_int * 10)()
t1 = time.time()
lib.exhaustive_f2_rank6_periodic(hist)
print(f"EXHAUSTIVE F_2 ALL 788,035 rank-6 (dim K=3) subspaces periodic first-death (2..6, 7=surv):")
for d in range(2, 8):
    print(f"  L={d}: {hist[d]}")
print(f"Elapsed: {time.time() - t1:.2f}s (total {time.time() - t0:.2f}s)")
