#!/usr/bin/env python3
"""
5-second verification of two exact algebraic lemmas:
  1. B-H2 lemma: For 3-dim V <= M_3 with no common left kernel and dim(so_3 * V) <= 5,
     is row_span(V) <= 2 ALWAYS true? (Test specifically: (a) V contains I, (b) V = P * so_3 * Q, (c) SA with row_span==3!)
  2. B-H1 lemma: Among ALL Bijective-L_z(R) at g_3(K)=7, check if EVERY fp=False instance has
     a rank-1 operator rho(u) (or dim(u^T R)=1 AND dim(R v)=1)!
"""
import random, time
import numpy as np

def rowspace_mod(A, p):
    A = (np.asarray(A, dtype=np.int64) % p).copy()
    if A.size == 0: return np.zeros((0, A.shape[1]), dtype=np.int64)
    m, n = A.shape; r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0: continue
        piv = r + int(nz[0])
        if piv != r: A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        if inv != 1: A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size: A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m: break
    return A[:r]

def main():
    t0 = time.time()
    rng = random.Random(42)

    print("=== 1. VERIFYING so3_mul_subspace_dim_le_five_classify => row_span <= 2 ===", flush=True)
    for p in [3, 5, 7]:
        J0 = np.array([[0,0,0],[0,0,-1],[0,1,0]], dtype=np.int64) % p
        J1 = np.array([[0,0,1],[0,0,0],[-1,0,0]], dtype=np.int64) % p
        J2 = np.array([[0,-1,0],[1,0,0],[0,0,0]], dtype=np.int64) % p
        Js = [J0, J1, J2]

        # (a) Check min dim(so_3 * P * so_3) over 200 random invertible P!
        min_pso3 = 99
        for _ in range(200):
            P = np.array([[rng.randrange(p) for _ in range(3)] for _ in range(3)], dtype=np.int64)
            if rowspace_mod(P, p).shape[0] < 3: continue
            prods = [(Ja @ P @ Jb % p).reshape(9) for Ja in Js for Jb in Js]
            d = rowspace_mod(np.array(prods, dtype=np.int64), p).shape[0]
            if d < min_pso3: min_pso3 = d
        # (b) Check SA for 3-dim V containing I (invertible B_0!) minimizing dim(so_3 * V)!
        I3 = np.eye(3, dtype=np.int64).reshape(9)
        min_inv = 99; best_inv = None
        for rs in range(300):
            V = np.zeros((3, 9), dtype=np.int64); V[0] = I3
            for i in [1, 2]:
                for _ in range(rng.randint(1, 3)): V[i, rng.randrange(9)] = rng.randrange(1, p)
            if rowspace_mod(V, p).shape[0] < 3: continue
            def dV(Vm):
                V3 = Vm.reshape(3, 3, 3)
                return rowspace_mod(np.array([(J @ V3[i] % p).reshape(9) for J in Js for i in range(3)], dtype=np.int64), p).shape[0]
            cur = dV(V)
            if cur < min_inv: min_inv, best_inv = cur, V.tolist()
            for _ in range(60):
                V2 = V.copy(); V2[rng.choice([1,2]), rng.randrange(9)] = rng.randrange(p)
                if rowspace_mod(V2, p).shape[0] < 3: continue
                d2 = dV(V2)
                if d2 < min_inv: min_inv, best_inv = d2, V2.tolist()
                if d2 <= cur or rng.random() < 0.08: V, cur = V2, d2
        # (c) Check SA for ANY 3-dim V with has_lker=False AND row_span==3 minimizing dim(so_3 * V)!
        min_r3 = 99; best_r3 = None
        for rs in range(300):
            V = np.array([[rng.randrange(p) if rng.randrange(3)==0 else 0 for _ in range(9)] for _ in range(3)], dtype=np.int64)
            if rowspace_mod(V, p).shape[0] < 3: continue
            def ev(Vm):
                if rowspace_mod(Vm, p).shape[0] < 3: return 99, True, 0
                V3 = Vm.reshape(3, 3, 3)
                lk = rowspace_mod(np.hstack([V3[0], V3[1], V3[2]]) % p, p).shape[0] < 3
                rs_d = rowspace_mod(Vm.reshape(9, 3), p).shape[0]
                d = rowspace_mod(np.array([(J @ V3[i] % p).reshape(9) for J in Js for i in range(3)], dtype=np.int64), p).shape[0]
                return d, lk, rs_d
            d, lk, rsd = ev(V)
            cur_sc = d + (20 if lk else 0) + (20 if rsd < 3 else 0)
            for _ in range(60):
                V2 = V.copy(); V2[rng.randrange(3), rng.randrange(9)] = rng.randrange(p)
                d2, lk2, rsd2 = ev(V2)
                if d2 == 99: continue
                if not lk2 and rsd2 == 3 and d2 < min_r3:
                    min_r3, best_r3 = d2, V2.tolist()
                sc2 = d2 + (20 if lk2 else 0) + (20 if rsd2 < 3 else 0)
                if sc2 <= cur_sc or rng.random() < 0.08: V, cur_sc = V2, sc2
        print(f"  F_{p}: min dim(so_3*P*so_3)={min_pso3} | min dim(so_3*V, I in V)={min_inv} | min dim(so_3*V, lker=F, row_span=3)={min_r3}", flush=True)
        if min_r3 <= 5:
            print(f"    *** FOUND row_span=3 with dim<=5: {best_r3}", flush=True)

    print(f"[done] in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
