"""
Ultra-Fast Wave 4 Segre-Symmetry & Physical-Class Exact Probes (PU2).
Runs in ~15-25s total on Colab CPU VM.
"""
import time
import random
import numpy as np
from itertools import product

def nullspace_mod(A, p):
    A = (A % p).astype(np.int64, copy=True)
    m, n = A.shape
    if m == 0:
        return np.eye(n, dtype=np.int64)
    pivs = []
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
    free_cols = [c for c in range(n) if c not in piv_set]
    k = len(free_cols)
    if k == 0:
        return np.zeros((0, n), dtype=np.int64)
    basis = np.zeros((k, n), dtype=np.int64)
    basis[np.arange(k), free_cols] = 1
    if pivs:
        basis[:, pivs] = (-A[:len(pivs), free_cols].T) % p
    return basis

def rank_mod(A, p):
    A = (A % p).astype(np.int64, copy=True)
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
        nz_rows = np.nonzero(col)[0]
        if nz_rows.size > 0:
            idx = r + 1 + nz_rows
            A[idx] = (A[idx] - np.outer(col[nz_rows], A[r])) % p
        r += 1
        if r == m:
            break
    return r

def hilbert_1d_open_mod(K_basis, d, p, max_L=8, cap=18):
    k = K_basis.shape[0]
    if k == 0:
        return [0] * (max_L - 1)
    R = nullspace_mod(K_basis, p)
    r = R.shape[0]
    P = (K_basis % p).astype(np.int64, copy=True)
    R3 = R.reshape(r, d, d)
    g_prev, g_curr = d, k
    dims = [g_curr]
    for L in range(3, max_L + 1):
        if g_curr == 0:
            dims.append(0)
            continue
        if g_curr > cap:
            dims.append(-1)
            break
        P3 = P.reshape(g_curr, g_prev, d)
        M = np.einsum('txy,abx->btay', R3, P3).reshape(g_prev * r, g_curr * d) % p
        P_next = nullspace_mod(M, p)
        g_prev, g_curr = g_curr, P_next.shape[0]
        P = P_next
        dims.append(g_curr)
    return dims

def hilbert_1d_open_and_per_mod(K_basis, d, p, max_L=7, cap=15):
    k = K_basis.shape[0]
    if k == 0:
        return [0] * (max_L - 1), [0] * (max_L - 1)
    R = nullspace_mod(K_basis, p)
    r = R.shape[0]
    R3 = R.reshape(r, d, d)
    P_curr = (K_basis % p).astype(np.int64, copy=True).reshape(k, d, d)
    L_curr = P_curr.copy()
    g_prev, g_curr = d, k
    open_dims = [g_curr]
    Mper2 = np.einsum('tyx,axy->ta', R3, P_curr) % p
    per_dims = [nullspace_mod(Mper2, p).shape[0]]

    for L in range(3, max_L + 1):
        if g_curr == 0:
            open_dims.append(0); per_dims.append(0); continue
        if g_curr > cap:
            open_dims.append(-1); per_dims.append(-1); break
        M = np.einsum('txy,abx->btay', R3, P_curr).reshape(g_prev * r, g_curr * d) % p
        P_next_flat = nullspace_mod(M, p)
        g_next = P_next_flat.shape[0]
        open_dims.append(g_next)
        if g_next == 0:
            per_dims.append(0); g_prev, g_curr = g_curr, 0; continue
        P_next = P_next_flat.reshape(g_next, g_curr, d)
        E = np.einsum('cay,axb->cxby', P_next, L_curr) % p
        Mper = np.einsum('tyx,cxby->btc', R3, E).reshape(g_prev * r, g_next) % p
        per_dims.append(nullspace_mod(Mper, p).shape[0])

        if L == max_L:
            break
        P_flat = P_curr.reshape(g_curr, g_prev * d)
        A_tmp = P_flat.copy()
        inv_mat = np.eye(g_curr, dtype=np.int64)
        pivs = []
        row = 0
        for col in range(g_prev * d):
            nz = np.nonzero(A_tmp[row:, col])[0]
            if nz.size == 0: continue
            piv = row + int(nz[0])
            if piv != row:
                A_tmp[[row, piv]] = A_tmp[[piv, row]]
                inv_mat[[row, piv]] = inv_mat[[piv, row]]
            inv_v = pow(int(A_tmp[row, col]), p - 2, p)
            if inv_v != 1:
                A_tmp[row] = (A_tmp[row] * inv_v) % p
                inv_mat[row] = (inv_mat[row] * inv_v) % p
            cvec = A_tmp[:, col].copy(); cvec[row] = 0
            nz_r = np.nonzero(cvec)[0]
            if nz_r.size > 0:
                A_tmp[nz_r] = (A_tmp[nz_r] - np.outer(cvec[nz_r], A_tmp[row])) % p
                inv_mat[nz_r] = (inv_mat[nz_r] - np.outer(cvec[nz_r], inv_mat[row])) % p
            pivs.append(col); row += 1
            if row == g_curr: break
        E_flat = E.reshape(g_next * d, g_prev * d)
        L_next = ((E_flat[:, pivs] @ inv_mat) % p).reshape(g_next, d, g_curr)
        g_prev, g_curr = g_curr, g_next
        P_curr, L_curr = P_next, L_next
    return open_dims, per_dims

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

def rand_subspace(basis, k, p, rng):
    m = basis.shape[0]
    if k == 0: return np.zeros((0, basis.shape[1]), dtype=np.int64)
    if k == m: return basis.copy()
    while True:
        C = np.array([[rng.randrange(p) for _ in range(m)] for _ in range(k)], dtype=np.int64)
        if rank_mod(C, p) == k:
            return (C @ basis) % p

rng = random.Random(42)
t0 = time.time()

print("=== PROBE 1: REFLECTION-SYMMETRIC QUTRITS (d=3, canonical K_-) ===", flush=True)
for p in [3, 5]:
    S_bas, A_bas = sym_antisym_bases(3, p)
    print(f"--- F_{p} (80 samples/split, r=4..8) ---", flush=True)
    for r in range(4, 9):
        dimK = 9 - r
        for km in range(0, min(3, dimK) + 1):
            kp = dimK - km
            if kp > 6: continue
            Km = A_bas[:km] if km > 0 else np.zeros((0, 9), dtype=np.int64)
            ns = 1 if (kp in (0, 6)) else 80
            max_o, n_fo, max_p, n_fp = 0, 0, 0, 0
            best_o_seq, best_p_seq = None, None
            for _ in range(ns):
                Kp = rand_subspace(S_bas, kp, p, rng)
                K = np.vstack([Kp, Km]) if (kp > 0 and km > 0) else (Kp if kp > 0 else Km)
                od, pd = hilbert_1d_open_and_per_mod(K, 3, p, max_L=7, cap=15)
                for idx, val in enumerate(od):
                    if val == 0:
                        n_fo += 1
                        if idx + 2 > max_o: max_o, best_o_seq = idx + 2, od
                        break
                for idx, val in enumerate(pd):
                    if val == 0:
                        n_fp += 1
                        if idx + 2 > max_p: max_p, best_p_seq = idx + 2, (pd, od)
                        break
            print(f"  r={r} (k+={kp},k-={km}): open_max={max_o} ({n_fo}/{ns}) {best_o_seq} | per_max={max_p} ({n_fp}/{ns}) {best_p_seq}", flush=True)

print(f"[t={time.time()-t0:.1f}s]", flush=True)

print("\n=== PROBE 2: EXHAUSTIVE F_3 (k+=1, k-=1,2,3) & SA ON KEY SPLITS ===", flush=True)
p = 3
S_bas, A_bas = sym_antisym_bases(3, p)
lines_sym = []
for vec in product(range(p), repeat=6):
    for x in vec:
        if x != 0:
            if x == 1: lines_sym.append(np.array(vec, dtype=np.int64))
            break
for km in [1, 2, 3]:
    Km = A_bas[:km]
    do, dp = {}, {}
    for v in lines_sym:
        K = np.vstack([(v @ S_bas) % p, Km])
        od, pd = hilbert_1d_open_and_per_mod(K, 3, p, max_L=7, cap=15)
        fo = next((i + 2 for i, val in enumerate(od) if val == 0), 0)
        fp = next((i + 2 for i, val in enumerate(pd) if val == 0), 0)
        do[fo] = do.get(fo, 0) + 1
        dp[fp] = dp.get(fp, 0) + 1
    print(f"  EXHAUSTIVE F_3 (k+=1, k-={km}, r={8-km}): open={sorted(do.items())}, per={sorted(dp.items())}", flush=True)

def sa_split(kp, km, p, n_restarts=6, steps=120, mode='open'):
    S_bas, A_bas = sym_antisym_bases(3, p)
    Km = A_bas[:km] if km > 0 else np.zeros((0, 9), dtype=np.int64)
    best_L, best_C, best_seq = 0, None, None
    for _ in range(n_restarts):
        while True:
            C = np.array([[rng.randrange(p) for _ in range(6)] for _ in range(kp)], dtype=np.int64)
            if rank_mod(C, p) == kp: break
        def eval_c(Cmat):
            Kp = (Cmat @ S_bas) % p
            K = np.vstack([Kp, Km]) if km > 0 else Kp
            if mode == 'open':
                od = hilbert_1d_open_mod(K, 3, p, max_L=8, cap=18)
                return next((i + 2 for i, val in enumerate(od) if val == 0), 0), od
            else:
                od, pd = hilbert_1d_open_and_per_mod(K, 3, p, max_L=8, cap=16)
                return next((i + 2 for i, val in enumerate(pd) if val == 0), 0), (pd, od)
        cur_L, cur_seq = eval_c(C)
        if cur_L > best_L: best_L, best_C, best_seq = cur_L, C.copy(), cur_seq
        for _ in range(steps):
            C2 = C.copy()
            i, j = rng.randrange(kp), rng.randrange(6)
            C2[i, j] = (C2[i, j] + rng.randrange(1, p)) % p
            if rank_mod(C2, p) < kp: continue
            new_L, new_seq = eval_c(C2)
            if new_L > best_L: best_L, best_C, best_seq = new_L, C2.copy(), new_seq
            if new_L >= cur_L or rng.random() < 0.08:
                C, cur_L, cur_seq = C2, new_L, new_seq
    return best_L, best_C, best_seq

for (kp, km, mode) in [(3,1,'open'), (2,2,'open'), (2,1,'open'),
                       (3,1,'per'), (2,2,'per'), (2,1,'per'), (3,2,'per'), (2,3,'per')]:
    out = []
    for p in [3, 5]:
        bL, bC, bseq = sa_split(kp, km, p, n_restarts=5, steps=100, mode=mode)
        out.append(f"F_{p}:{bL}")
        if bL >= 5:
            print(f"    HIT (k+={kp},k-={km},{mode},F_{p}) L={bL}: seq={bseq} C={bC.tolist()}", flush=True)
    print(f"  SA (k+={kp}, k-={km}, r={9-kp-km}) [{mode}]: " + ", ".join(out), flush=True)

print(f"[t={time.time()-t0:.1f}s]", flush=True)

print("\n=== PROBE 3: U(1)-CONSERVING (d=3, d=4) ===", flush=True)
def u1_sectors(d):
    secs = {}
    for i in range(d):
        for j in range(d):
            secs.setdefault(i + j, []).append(i * d + j)
    return secs

for d in [3, 4]:
    secs = u1_sectors(d)
    mid_qs = [q for q in sorted(secs) if 0 < q < 2*d - 2]
    for p in [3, 5]:
        max_o, max_p = 0, 0
        bo, bp = None, None
        for _ in range(300):
            rows = []
            for q in mid_qs:
                idxs = secs[q]; m = len(idxs); k = rng.randrange(0, m + 1)
                if k == 0: continue
                B = np.zeros((m, d * d), dtype=np.int64)
                for ri, col in enumerate(idxs): B[ri, col] = 1
                rows.append(rand_subspace(B, k, p, rng))
            if not rows: continue
            K = np.vstack(rows)
            if d == 3:
                od, pd = hilbert_1d_open_and_per_mod(K, d, p, max_L=8, cap=18)
                fo = next((i + 2 for i, v in enumerate(od) if v == 0), 0)
                fp = next((i + 2 for i, v in enumerate(pd) if v == 0), 0)
                if fo > max_o: max_o, bo = fo, (K.shape[0], od)
                if fp > max_p: max_p, bp = fp, (K.shape[0], pd, od)
            else:
                od = hilbert_1d_open_mod(K, d, p, max_L=10, cap=22)
                fo = next((i + 2 for i, v in enumerate(od) if v == 0), 0)
                if fo > max_o: max_o, bo = fo, (K.shape[0], od)
        print(f"  U(1) d={d} F_{p}: max_open={max_o} {bo} | max_per={max_p} {bp}", flush=True)

print(f"[t={time.time()-t0:.1f}s]", flush=True)

print("\n=== PROBE 4: SU(2)-INVARIANT SPIN-S (S=1, 3/2, 2) ===", flush=True)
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
    J2 = (np.kron(Sx, I)+np.kron(I, Sx))**2 + (np.kron(Sy, I)+np.kron(I, Sy))**2 + (np.kron(Sz, I)+np.kron(I, Sz))**2
    vals, vecs = np.linalg.eigh(J2)
    spaces = {}
    for J in range(0, int(round(2 * S)) + 1):
        idx = [i for i, v in enumerate(vals) if abs(v - J * (J + 1)) < 1e-6]
        spaces[J] = vecs[:, idx].T
    return spaces

def hilbert_1d_open_complex(K_basis, d, max_L=8, cap=30):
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

for S in [1.0, 1.5, 2.0]:
    d = int(round(2 * S + 1))
    maxJ = int(round(2 * S))
    spaces = su2_casimir_eigenspaces(S)
    print(f"Spin S={S} (d={d}), subsets of {{0..{maxJ-1}}}:", flush=True)
    for mask in range(1, 1 << maxJ):
        Js = [J for J in range(maxJ) if (mask >> J) & 1]
        K = np.vstack([spaces[J] for J in Js])
        od = hilbert_1d_open_complex(K, d, max_L=8, cap=30)
        print(f"  K = sum V_{Js} (dim={K.shape[0]}, r={d*d - K.shape[0]}): G_2..G_8 = {od}", flush=True)

print(f"\nTOTAL TIME: {time.time()-t0:.1f}s", flush=True)
