"""
Fast 5s witness & structural check on b025d1:
  1. Explicit ground state Psi_4 (L=4) & frustration proof (L=5) for our ultra-clean
     reflection-symmetric + U(1)-conserving qutrit rank-5 witness hRefSymR5.
  2. Cleanest {-1, 0, 1} reflection-symmetric qutrit rank-4 1D periodic L=5 witness!
  3. Check exact reflection-symmetric r=5 (dim K = 4) when g_3 = 4 & Bijective L_z:
     does K_2 = ker(f_2) ALWAYS force a rank-1 tensor or g_4 >= 4?!
"""
import numpy as np
import sympy as sp

# 1. Exact Q analysis of hRefSymR5:
# Relations: |00>, |22>, |01>+|10>, |12>-|21>, |02>+|20>-2|11>
# (All 5 are reflection-symmetric eigenvectors AND U(1)-conserving!)
R5 = sp.Matrix([
    [1,0,0, 0,0,0, 0,0,0],   # 00
    [0,0,0, 0,0,0, 0,0,1],   # 22
    [0,1,0, 1,0,0, 0,0,0],   # 01 + 10
    [0,0,0, 0,0,1, 0,-1,0],  # 12 - 21
    [0,0,1, 0,-2,0, 1,0,0],  # 02 + 20 - 2*11
])

def exact_gs_Q(R_mat, d, L):
    """Exact nullspace over Q for 1D open chain of length L (d=3, L<=5)."""
    dim = d ** L
    rows = []
    for i in range(L - 1):
        for r_idx in range(R_mat.rows):
            rvec = R_mat.row(r_idx)
            # iterate backgrounds on other L-2 sites
            from itertools import product
            for bg in product(range(d), repeat=L - 2):
                row = [0] * dim
                for a in range(d):
                    for b in range(d):
                        c = rvec[a * d + b]
                        if c == 0: continue
                        cfg = list(bg[:i]) + [a, b] + list(bg[i:])
                        idx = 0
                        for x in cfg: idx = idx * d + x
                        row[idx] += c
                if any(row):
                    rows.append(row)
    M = sp.Matrix(rows)
    return M.nullspace()

print("=== 1. EXACT Q GROUND SPACE OF hRefSymR5 ===", flush=True)
for L in [2, 3, 4, 5]:
    ns = exact_gs_Q(R5, 3, L)
    print(f"  L={L}: dim G_L = {len(ns)}", flush=True)
    if L == 4 and len(ns) == 1:
        v = ns[0]
        # clear denominators
        lcm = sp.ilcm(*[sp.fraction(x)[1] for x in v])
        v = v * lcm
        terms = []
        for idx in range(81):
            if v[idx] != 0:
                s = [idx // 27, (idx // 9) % 3, (idx // 3) % 3, idx % 3]
                terms.append((tuple(s), int(v[idx])))
        print(f"  Exact Psi_4 ({len(terms)} nonzero terms): {terms}", flush=True)

# Also check periodic L=2,3,4,5 for hRefSymR5:
def exact_per_Q(R_mat, d, L):
    dim = d ** L
    rows = []
    from itertools import product
    for i in range(L):
        j = (i + 1) % L
        for r_idx in range(R_mat.rows):
            rvec = R_mat.row(r_idx)
            for bg in product(range(d), repeat=L - 2):
                row = [0] * dim
                for a in range(d):
                    for b in range(d):
                        c = rvec[a * d + b]
                        if c == 0: continue
                        cfg = [0] * L
                        cfg[i] = a; cfg[j] = b
                        bi = 0
                        for pos in range(L):
                            if pos != i and pos != j:
                                cfg[pos] = bg[bi]; bi += 1
                        idx = 0
                        for x in cfg: idx = idx * d + x
                        row[idx] += c
                if any(row):
                    rows.append(row)
    return len(sp.Matrix(rows).nullspace())

print(f"  Periodic L=2,3,4: {[exact_per_Q(R5, 3, L) for L in [2, 3, 4]]}", flush=True)

# 2. Cleanest {-1, 0, 1} reflection-symmetric r=4 (k+=3, k-=2) 1D periodic L=5 witness!
# Remember: need K_+ of dim 3 (so R_+ of dim 3 in Sym^2) and K_- of dim 2 (so R_- of dim 1 in Lambda^2)!
# Wait: R_- = span{|12> - |21>} (1 relation)!
# And we need 3 symmetric relations so NO u (x) u in K_+, FF at L=3 periodic, frustrated at L=5 periodic!
# Try R_+ = {|00>, |11>, |22>} (all diagonal killed!) + R_- = {|12> - |21>}!
print("\n=== 2. CHECKING ULTRA-CLEAN REF-SYM RANK-4 PERIODIC L=5 CANDIDATE ===", flush=True)
R4_per_cand = sp.Matrix([
    [1,0,0, 0,0,0, 0,0,0],   # 00
    [0,0,0, 0,1,0, 0,0,0],   # 11
    [0,0,0, 0,0,0, 0,0,1],   # 22
    [0,0,0, 0,0,1, 0,-1,0],  # 12 - 21
])
print(f"  Candidate 1 (00, 11, 22, 12-21): per L=2,3,4,5 = {[exact_per_Q(R4_per_cand, 3, L) for L in [2, 3, 4, 5]]}", flush=True)
# Note: in Candidate 1, 01, 10, 02, 20, 12+21 are allowed -> 0-1-2-0 cycle on L=3 AND 0-1-2-1-2-0 on L=5!
# Try killing one symmetric pair or mixing: e.g. R_+ = {|00>, |11>-|22>, |01>+|10>} or similar!
import random
rng = random.Random(99)
# Search sparse symmetric 3x6 R_+ + R_- = {|12>-|21>} over p=1000003!
p = 1000003
def per_dims_fast(R_rows, max_L=6):
    R = np.array(R_rows, dtype=np.int64) % p
    # nullspace
    def ns(A):
        A = (A % p).astype(np.int64, copy=True)
        m, n = A.shape
        pivs, r = [], 0
        for c in range(n):
            nz = np.nonzero(A[r:, c])[0]
            if nz.size == 0: continue
            piv = r + int(nz[0])
            if piv != r: A[[r, piv]] = A[[piv, r]]
            inv = pow(int(A[r, c]), p - 2, p)
            if inv != 1: A[r] = (A[r] * inv) % p
            col = A[:, c].copy(); col[r] = 0
            nzr = np.nonzero(col)[0]
            if nzr.size > 0: A[nzr] = (A[nzr] - np.outer(col[nzr], A[r])) % p
            pivs.append(c); r += 1
            if r == m: break
        ps = set(pivs)
        fr = [c for c in range(n) if c not in ps]
        if not fr: return np.zeros((0, n), dtype=np.int64)
        B = np.zeros((len(fr), n), dtype=np.int64)
        B[np.arange(len(fr)), fr] = 1
        if pivs: B[:, pivs] = (-A[:len(pivs), fr].T) % p
        return B
    K = ns(R)
    R3 = R.reshape(R.shape[0], 3, 3)
    P_curr = K.reshape(K.shape[0], 3, 3)
    L_curr = P_curr.copy()
    g_prev, g_curr = 3, K.shape[0]
    pdims = [ns(np.einsum('tyx,axy->ta', R3, P_curr) % p).shape[0]]
    for L in range(3, max_L + 1):
        if g_curr == 0 or g_curr > 30: break
        M = np.einsum('txy,abx->btay', R3, P_curr).reshape(g_prev * R.shape[0], g_curr * 3) % p
        P_nf = ns(M); g_next = P_nf.shape[0]
        if g_next == 0: pdims.append(0); break
        P_next = P_nf.reshape(g_next, g_curr, 3)
        E = np.einsum('cay,axb->cxby', P_next, L_curr) % p
        Mper = np.einsum('tyx,cxby->btc', R3, E).reshape(g_prev * R.shape[0], g_next) % p
        pdims.append(ns(Mper).shape[0])
        if L == max_L: break
        P_flat = P_curr.reshape(g_curr, g_prev * 3)
        A_tmp = P_flat.copy(); inv_mat = np.eye(g_curr, dtype=np.int64); pivs = []; row = 0
        for col in range(g_prev * 3):
            nz = np.nonzero(A_tmp[row:, col])[0]
            if nz.size == 0: continue
            piv = row + int(nz[0])
            if piv != row:
                A_tmp[[row, piv]] = A_tmp[[piv, row]]; inv_mat[[row, piv]] = inv_mat[[piv, row]]
            iv = pow(int(A_tmp[row, col]), p - 2, p)
            if iv != 1: A_tmp[row] = (A_tmp[row]*iv)%p; inv_mat[row] = (inv_mat[row]*iv)%p
            cv = A_tmp[:, col].copy(); cv[row] = 0; nzr = np.nonzero(cv)[0]
            if nzr.size > 0:
                A_tmp[nzr] = (A_tmp[nzr] - np.outer(cv[nzr], A_tmp[row])) % p
                inv_mat[nzr] = (inv_mat[nzr] - np.outer(cv[nzr], inv_mat[row])) % p
            pivs.append(col); row += 1
            if row == g_curr: break
        L_curr = ((E.reshape(g_next * 3, g_prev * 3)[:, pivs] @ inv_mat) % p).reshape(g_next, 3, g_curr)
        g_prev, g_curr, P_curr = g_curr, g_next, P_next
    return pdims

sym_basis = np.array([
    [1,0,0, 0,0,0, 0,0,0], # 00
    [0,1,0, 1,0,0, 0,0,0], # 01+10
    [0,0,1, 0,0,0, 1,0,0], # 02+20
    [0,0,0, 0,1,0, 0,0,0], # 11
    [0,0,0, 0,0,1, 0,1,0], # 12+21
    [0,0,0, 0,0,0, 0,0,1], # 22
], dtype=np.int64)
anti_rel = np.array([[0,0,0, 0,0,1, 0,-1,0]], dtype=np.int64) # 12 - 21

best_r4p = []
for _ in range(1500):
    C = np.array([[rng.choice([-1, 0, 0, 0, 0, 1]) for _ in range(6)] for _ in range(3)], dtype=np.int64)
    R_rows = np.vstack([C @ sym_basis, anti_rel])
    # check rank 4
    if np.linalg.matrix_rank(R_rows.astype(float)) < 4: continue
    pd = per_dims_fast(R_rows, max_L=5)
    if len(pd) >= 4 and pd[0] > 0 and pd[1] > 0 and pd[2] > 0 and pd[3] == 0:
        nnz = int(np.count_nonzero(C))
        best_r4p.append((nnz, C.tolist(), pd))
best_r4p.sort()
print(f"  Cleanest ref-sym rank-4 per L=5 witnesses (top 5): {best_r4p[:5]}", flush=True)
