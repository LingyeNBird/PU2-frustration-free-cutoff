"""
Wave 4 Segre-Symmetry Probe 2 (fast <35s on Colab CPU VM):
  1. Deep SA over F_3, F_5, F_7, F_11, F_29 for Reflection-Symmetric Qutrits r=5 ((3,1),(2,2)) & r=6 ((2,1))
     — testing whether reflection-symmetric qutrit 1D open cutoff is EXACTLY 5 (not 6!) and r=6 is EXACTLY 4 (not 5!).
  2. Test reflection-symmetric dim K = 2 and dim K = 3 at d = 4 (does dim K <= 2 ref-sym have cutoff 3 for ALL d?!)
  3. Deep SA on U(1)-conserving d=3, d=4, d=5 (is U(1) 1D open cutoff = d + 1 or larger?!)
  4. Fixed SU(2)-invariant spin-S (S = 1, 3/2, 2, 5/2) using matrix multiplication @ (not **2!).
  5. Test explicit reflection-symmetric rank-(2d-1) frustrated family for d=2,3,4,5 + 2D open AKLT!
"""
import time, random
import numpy as np

def nullspace_mod(A, p):
    A = (A % p).astype(np.int64, copy=True)
    m, n = A.shape
    if m == 0: return np.eye(n, dtype=np.int64)
    pivs, r = [], 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            A[nz_rows] = (A[nz_rows] - np.outer(col[nz_rows], A[r])) % p
        pivs.append(c); r += 1
        if r == m: break
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    if not free: return np.zeros((0, n), dtype=np.int64)
    B = np.zeros((len(free), n), dtype=np.int64)
    B[np.arange(len(free)), free] = 1
    if pivs: B[:, pivs] = (-A[:len(pivs), free].T) % p
    return B

def rank_mod(A, p):
    A = (A % p).astype(np.int64, copy=True)
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[r+1:, c]
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            idx = r + 1 + nz_rows
            A[idx] = (A[idx] - np.outer(col[nz_rows], A[r])) % p
        r += 1
        if r == m: break
    return r

def hilbert_1d_open_mod(K_basis, d, p, max_L=10, cap=25):
    k = K_basis.shape[0]
    if k == 0: return [0] * (max_L - 1)
    R = nullspace_mod(K_basis, p)
    r = R.shape[0]
    P = (K_basis % p).astype(np.int64, copy=True)
    R3 = R.reshape(r, d, d)
    g_prev, g_curr = d, k
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        if g_curr > cap: dims.append(-1); break
        P3 = P.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P = P_next
        dims.append(g_curr)
    return dims

def sym_antisym_bases(d, p):
    sym_vecs, anti_vecs = [], []
    for i in range(d):
        v = np.zeros(d * d, dtype=np.int64); v[i * d + i] = 1
        sym_vecs.append(v)
        for j in range(i + 1, d):
            vs = np.zeros(d * d, dtype=np.int64); vs[i * d + j] = 1; vs[j * d + i] = 1
            sym_vecs.append(vs)
            va = np.zeros(d * d, dtype=np.int64); va[i * d + j] = 1; va[j * d + i] = p - 1
            anti_vecs.append(va)
    return np.array(sym_vecs, dtype=np.int64), np.array(anti_vecs, dtype=np.int64)

rng = random.Random(123)
t0 = time.time()

# ---------------------------------------------------------------------------
# 1. DEEP SA ON REFLECTION-SYMMETRIC QUTRITS r=5 ((3,1),(2,2)) & r=6 ((2,1))
#    Objective: reward finite L AND reward g_3=3,g_4=2 or g_3=4,g_4=3 shapes!
# ---------------------------------------------------------------------------
print("=== 1. DEEP SA ON REFLECTION-SYMMETRIC QUTRITS (r=5 & r=6) ===", flush=True)
for (kp, km) in [(3,1), (2,2), (2,1)]:
    res_str = []
    for p in [3, 5, 7, 11, 29]:
        S_bas, A_bas = sym_antisym_bases(3, p)
        Km = A_bas[:km]
        best_L, best_H, best_C = 0, None, None
        for _ in range(15):
            while True:
                C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
                if rank_mod(C, p) == kp: break
            def score(Cmat):
                K = np.vstack([(Cmat @ S_bas) % p, Km])
                od = hilbert_1d_open_mod(K, 3, p, max_L=9, cap=20)
                fz = next((i + 2 for i, v in enumerate(od) if v == 0), 0)
                # also give tie-breaker bonus for larger sum of finite Hilbert dims!
                sc = fz * 100 + (sum(od[:fz-2]) if fz > 0 else 0)
                return fz, sc, od
            cur_L, cur_sc, cur_H = score(C)
            if cur_L > best_L: best_L, best_H, best_C = cur_L, cur_H, C.copy()
            for _ in range(250):
                C2 = C.copy()
                i, j = rng.randrange(kp), rng.randrange(6)
                C2[i, j] = rng.randrange(p)
                if rank_mod(C2, p) < kp: continue
                nL, nsc, nH = score(C2)
                if nL > best_L: best_L, best_H, best_C = nL, nH, C2.copy()
                if nsc >= cur_sc or rng.random() < 0.08:
                    C, cur_L, cur_sc, cur_H = C2, nL, nsc, nH
        res_str.append(f"F_{p}:{best_L}{best_H[:best_L-1] if best_H else []}")
        if (kp + km == 4 and best_L >= 6) or (kp + km == 3 and best_L >= 5):
            print(f"  *** SURPRISE HIT (k+={kp},k-={km},F_{p}) L={best_L}: H={best_H} C={best_C.tolist()}", flush=True)
    print(f"  r={9-kp-km} (k+={kp},k-={km}): " + " | ".join(res_str), flush=True)

# ---------------------------------------------------------------------------
# 2. REFLECTION-SYMMETRIC d=4, dim K = 2 and dim K = 3!
# ---------------------------------------------------------------------------
print("\n=== 2. REFLECTION-SYMMETRIC d=4 (dim K = 2, 3, 4) ===", flush=True)
for dimK in [2, 3, 4]:
    for km in range(0, min(6, dimK) + 1):
        kp = dimK - km
        if kp > 10: continue
        S_bas, A_bas = sym_antisym_bases(4, 5)
        max_o, best_H = 0, None
        for _ in range(200):
            if kp > 0:
                while True:
                    C = np.array([[rng.randrange(5) for _ in range(10)] for _ in range(kp)], dtype=np.int64)
                    if rank_mod(C, 5) == kp: break
                Kp = (C @ S_bas) % 5
            if km > 0:
                while True:
                    D = np.array([[rng.randrange(5) for _ in range(6)] for _ in range(km)], dtype=np.int64)
                    if rank_mod(D, 5) == km: break
                Km = (D @ A_bas) % 5
            K = np.vstack([Kp, Km]) if (kp > 0 and km > 0) else (Kp if kp > 0 else Km)
            od = hilbert_1d_open_mod(K, 4, 5, max_L=8, cap=20)
            fz = next((i + 2 for i, v in enumerate(od) if v == 0), 0)
            if fz > max_o: max_o, best_H = fz, od
        print(f"  d=4 dimK={dimK} (k+={kp},k-={km}): max_open={max_o} {best_H}", flush=True)

# ---------------------------------------------------------------------------
# 3. DEEP SA ON U(1)-CONSERVING INTERACTIONS (d=3, d=4, d=5)
# ---------------------------------------------------------------------------
print("\n=== 3. DEEP SA ON U(1)-CONSERVING INTERACTIONS (d=3, 4, 5) ===", flush=True)
def u1_sectors(d):
    secs = {}
    for i in range(d):
        for j in range(d):
            secs.setdefault(i + j, []).append(i * d + j)
    return secs

for d in [3, 4, 5]:
    secs = u1_sectors(d)
    mid_qs = [q for q in sorted(secs) if 0 < q < 2*d - 2]
    for p in [3, 5]:
        best_L, best_H, best_dims = 0, None, None
        for _ in range(20):
            # random dimensions per sector
            sec_mats = {}
            for q in mid_qs:
                m = len(secs[q])
                k = rng.randrange(0, m + 1)
                sec_mats[q] = np.array([[rng.randrange(p) for _ in range(m)] for _ in range(k)], dtype=np.int64) if k > 0 else np.zeros((0, m), dtype=np.int64)
            def eval_u1(sm):
                rows = []
                for q in mid_qs:
                    M = sm[q]
                    if M.shape[0] == 0: continue
                    # dedup / rref
                    idxs = secs[q]
                    full = np.zeros((M.shape[0], d * d), dtype=np.int64)
                    for ri in range(M.shape[0]):
                        for ci, col in enumerate(idxs):
                            full[ri, col] = M[ri, ci]
                    rows.append(full)
                if not rows: return 2, [0]
                K_raw = np.vstack(rows)
                # get independent basis of rowspace of K_raw via double nullspace or simple rref
                # actually nullspace(K_raw) works even with dependent rows! Wait: we want K_basis independent!
                # Let's reduce K_raw to independent rows:
                A = (K_raw % p).copy()
                r = 0; n = d * d; m = A.shape[0]
                for c in range(n):
                    nz = np.nonzero(A[r:, c])[0]
                    if nz.size == 0: continue
                    piv = r + int(nz[0])
                    if piv != r: A[[r, piv]] = A[[piv, r]]
                    inv = pow(int(A[r, c]), p - 2, p)
                    if inv != 1: A[r] = (A[r] * inv) % p
                    col = A[r+1:, c]; nzr = np.nonzero(col)[0]
                    if nzr.size > 0:
                        idx = r + 1 + nzr
                        A[idx] = (A[idx] - np.outer(col[nzr], A[r])) % p
                    r += 1
                    if r == m: break
                K = A[:r]
                od = hilbert_1d_open_mod(K, d, p, max_L=12, cap=25)
                fz = next((i + 2 for i, v in enumerate(od) if v == 0), 0)
                return fz, od
            cur_L, cur_H = eval_u1(sec_mats)
            if cur_L > best_L: best_L, best_H, best_dims = cur_L, cur_H, {q: sec_mats[q].shape[0] for q in mid_qs}
            for _ in range(150):
                q = rng.choice(mid_qs)
                m = len(secs[q])
                sm2 = {qq: sec_mats[qq].copy() for qq in mid_qs}
                act = rng.randrange(3)
                if act == 0 and sm2[q].shape[0] > 0:
                    i, j = rng.randrange(sm2[q].shape[0]), rng.randrange(m)
                    sm2[q][i, j] = rng.randrange(p)
                elif act == 1 and sm2[q].shape[0] < m:
                    newrow = np.array([[rng.randrange(p) for _ in range(m)]], dtype=np.int64)
                    sm2[q] = np.vstack([sm2[q], newrow]) if sm2[q].shape[0] > 0 else newrow
                elif act == 2 and sm2[q].shape[0] > 0:
                    idx = rng.randrange(sm2[q].shape[0])
                    sm2[q] = np.delete(sm2[q], idx, axis=0)
                nL, nH = eval_u1(sm2)
                if nL > best_L: best_L, best_H, best_dims = nL, nH, {qq: sm2[qq].shape[0] for qq in mid_qs}
                if nL >= cur_L or rng.random() < 0.1:
                    sec_mats, cur_L, cur_H = sm2, nL, nH
        print(f"  U(1) SA d={d} F_{p}: best_open={best_L} H={best_H} sec_dims={best_dims}", flush=True)

# ---------------------------------------------------------------------------
# 4. FIXED SU(2)-INVARIANT SPIN-S INTERACTIONS (S = 1, 3/2, 2, 5/2)!
# ---------------------------------------------------------------------------
print("\n=== 4. FIXED SU(2)-INVARIANT SPIN-S (S = 1, 3/2, 2, 5/2) ===", flush=True)
def su2_casimir_eigenspaces(S):
    d = int(round(2 * S + 1))
    ms = [S - i for i in range(d)]
    Sz = np.diag(ms).astype(np.complex128)
    Sp = np.zeros((d, d), dtype=np.complex128)
    for i in range(d - 1):
        m = ms[i + 1]
        Sp[i, i + 1] = np.sqrt(S * (S + 1) - m * (m + 1))
    Sm = Sp.T.conj()
    Sx, Sy = 0.5 * (Sp + Sm), -0.5j * (Sp - Sm)
    I = np.eye(d, dtype=np.complex128)
    Jx = np.kron(Sx, I) + np.kron(I, Sx)
    Jy = np.kron(Sy, I) + np.kron(I, Sy)
    Jz = np.kron(Sz, I) + np.kron(I, Sz)
    J2 = Jx @ Jx + Jy @ Jy + Jz @ Jz
    vals, vecs = np.linalg.eigh(J2)
    spaces = {}
    for J in range(0, int(round(2 * S)) + 1):
        idx = [i for i, v in enumerate(vals) if abs(v - J * (J + 1)) < 1e-6]
        spaces[J] = vecs[:, idx].T
    return spaces

def hilbert_1d_open_complex(K_basis, d, max_L=9, cap=40):
    k = K_basis.shape[0]
    if k == 0: return [0] * (max_L - 1)
    _, s, Vh = np.linalg.svd(K_basis, full_matrices=True)
    rk = int(np.sum(s > 1e-8))
    K_on, R_on = Vh[:rk], Vh[rk:]
    r = R_on.shape[0]
    P = K_on.reshape(rk, d, d)
    R3 = R_on.reshape(r, d, d)
    g_prev, g_curr = d, rk
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0: dims.append(0); continue
        if g_curr > cap: dims.append(-1); break
        M = np.einsum('txy,abx->btay', R3, P).reshape(g_prev * r, g_curr * d)
        _, sv, vh = np.linalg.svd(M, full_matrices=True)
        rkM = int(np.sum(sv > 1e-7))
        null_basis = vh[rkM:]
        g_next = null_basis.shape[0]
        dims.append(g_next)
        P = null_basis.reshape(g_next, g_curr, d)
        g_prev, g_curr = g_curr, g_next
    return dims

for S in [1.0, 1.5, 2.0, 2.5]:
    d = int(round(2 * S + 1))
    maxJ = int(round(2 * S))
    spaces = su2_casimir_eigenspaces(S)
    print(f"Spin S={S} (d={d}), dims={[spaces[J].shape[0] for J in range(maxJ+1)]}:", flush=True)
    for mask in range(1, 1 << maxJ):
        Js = [J for J in range(maxJ) if (mask >> J) & 1]
        K = np.vstack([spaces[J] for J in Js])
        od = hilbert_1d_open_complex(K, d, max_L=9, cap=35)
        fz = next((i + 2 for i, v in enumerate(od) if v == 0), 0)
        if fz > 0 or S <= 1.5 or (len(Js) == maxJ - 1):
            print(f"  K = sum V_{Js} (dim={K.shape[0]}, r={d*d - K.shape[0]}): fz={fz}, G_2..G_9 = {od}", flush=True)

# ---------------------------------------------------------------------------
# 5. CHECK SPIN-1 AKLT (K = V_0 + V_1) ON 2D 2x2 AND 3x3!
# ---------------------------------------------------------------------------
print("\n=== 5. SPIN-1 AKLT (V_0 + V_1) ON 2D 2x2 SQUARE ===", flush=True)
spaces1 = su2_casimir_eigenspaces(1.0)
K_aklt = np.vstack([spaces1[0], spaces1[1]])
_, _, Vh = np.linalg.svd(K_aklt, full_matrices=True)
R_aklt = Vh[4:] # 5 x 9
# Build 2x2 (4 sites, 81 dim) constraints on edges (0,1), (2,3), (0,2), (1,3):
edges_2x2 = [(0,1), (2,3), (0,2), (1,3)]
rows_2x2 = []
for u, v in edges_2x2:
    for rvec in R_aklt:
        # embed rvec on sites u, v for every background on the other 2 sites
        other = [x for x in range(4) if x not in (u, v)]
        for b0 in range(3):
            for b1 in range(3):
                vec = np.zeros(81, dtype=np.complex128)
                for a in range(3):
                    for b in range(3):
                        cfg = [0, 0, 0, 0]
                        cfg[u] = a; cfg[v] = b; cfg[other[0]] = b0; cfg[other[1]] = b1
                        idx = cfg[0]*27 + cfg[1]*9 + cfg[2]*3 + cfg[3]
                        vec[idx] = rvec[a*3 + b]
                rows_2x2.append(vec)
M_2x2 = np.array(rows_2x2)
_, sv, _ = np.linalg.svd(M_2x2)
dim_2x2 = 81 - int(np.sum(sv > 1e-7))
print(f"  Spin-1 AKLT on 2x2 open square: dim G_{{2x2}} = {dim_2x2}", flush=True)

print(f"\nTOTAL TIME: {time.time()-t0:.1f}s", flush=True)
