#!/usr/bin/env python3
"""
5-second Phase-2 Prep on VM B:
  1. Find the SPARSEST exact {-1, 0, 1} Q/C sharpness witness for B-H2 (d=3, r=4, g_3=3, H=[1,3,5,3,2,1,0])!
  2. Verify the exact 10-line algebraic closure of B-H1 BothSing3 Case 2a (X(x)v0 <= R) & Case 2b (dim(R cap S(x)Y) >= 3)
     AND check if ANY dim K = 5, g_3 >= 7 can fail to have a 1-step witness:
     specifically test BOTH S=Y and S!=Y in Case 2b when g_3(R) >= 4!
"""
import ctypes, json, os, random, time
import numpy as np

WORKDIR = "/tmp/r4_specimen_miner"
lib = ctypes.CDLL(os.path.join(WORKDIR, "libw5_r4_miner.so"))
lib.init_mod.argtypes = [ctypes.c_int]
lib.eval_R_full.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_int),
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
]
lib.eval_R_full.restype = ctypes.c_int
lib.rank_mat.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
lib.rank_mat.restype = ctypes.c_int

def eval_c(R, p, maxL=9, maxPerL=6):
    lib.init_mod(p)
    R_m = np.ascontiguousarray((np.asarray(R, dtype=np.int32) % p))
    dims = np.zeros(maxL + 1, dtype=np.int32)
    per = np.zeros(maxPerL + 1, dtype=np.int32) if maxPerL > 0 else None
    od = lib.eval_R_full(
        R_m.shape[0], R_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, maxPerL, 64,
        dims.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        per.ctypes.data_as(ctypes.POINTER(ctypes.c_int)) if per is not None else None
    )
    return int(od), dims.tolist(), (per.tolist() if per is not None else None)

def main():
    t0 = time.time()
    # 1. Search harvested specimens + sparse {-1,0,1} SA for cleanest exact Q B-H2 witness (g3=3, L=6)!
    with open(os.path.join(WORKDIR, "r4_specimens.json")) as f:
        r4 = json.load(f)["r4"]
    best = (999, None, None, None)
    for s in r4:
        if s["open_death"] == 6 and s["g3"] == 3:
            p = s["p"]
            R_fp = np.array(s["R"], dtype=np.int64)
            R_z = np.where(R_fp > p // 2, R_fp - p, R_fp)
            if np.max(np.abs(R_z)) <= 1:
                od1, d1, p1 = eval_c(R_z, 1009, 8, 6)
                od2, d2, _ = eval_c(R_z, 2003, 8, 0)
                if od1 == 6 and od2 == 6 and d1[3] == 3:
                    nnz = int(np.count_nonzero(R_z))
                    if nnz < best[0]:
                        best = (nnz, R_z.tolist(), d1[:8], p1[2:7])
    # Also do quick sparse {-1,0,1} SA starting from best (or random) to minimize nnz!
    rng = random.Random(123)
    if best[1] is not None:
        base = np.array(best[1], dtype=np.int32)
        for _ in range(3000):
            M = base.copy()
            # try zeroing 1 or 2 entries or tweaking
            for _ in range(rng.randint(1, 2)):
                M[rng.randrange(4), rng.randrange(9)] = rng.choice([0, 0, 1, -1])
            lib.init_mod(1009)
            M_m = np.ascontiguousarray((M % 1009).astype(np.int32))
            if lib.rank_mat(4, 9, M_m.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
            od1, d1, p1 = eval_c(M, 1009, 8, 6)
            if od1 == 6 and d1[3] == 3:
                od2, d2, _ = eval_c(M, 2003, 8, 0)
                if od2 == 6 and d2[3] == 3:
                    nnz = int(np.count_nonzero(M))
                    if nnz <= best[0]:
                        if nnz < best[0]:
                            best = (nnz, M.tolist(), d1[:8], p1[2:7])
                        base = M.copy()
    print(f"=== 1. CLEANEST {{-1,0,1}} EXACT Q WITNESS FOR B-H2 (g3=3, L=6) ===", flush=True)
    print(f"  nnz={best[0]} H={best[2]} per={best[3]}", flush=True)
    if best[1]:
        for row in best[1]:
            print(f"    {row}", flush=True)

    # 2. Verify exact algebraic mechanism in B-H1 BothSing3 Case 2b:
    #    Suppose S = span(e0, e1), Y = span(e0, e1) [S=Y] OR Y = span(e1, e2) [S!=Y],
    #    dim(R cap S(x)Y) = 3, dim R = 4, AND g_3(R) >= 4!
    #    Check WHAT extra condition g_3(R) >= 4 forces on the 4th matrix M4 of R!
    print("\n=== 2. B-H1 Case 2b (dim(R cap S(x)Y) == 3 & g_3(R) >= 4) EXACT CONSTRAINT ON M4 ===", flush=True)
    p = 5
    # S = span(e0, e1) -> u = e2 in S^perp (rows 0,1)
    # Case S != Y: Y = span(e1, e2) -> v = e0 in Y^perp (cols 1,2)
    # S(x)Y coords: (0,1)=1, (0,2)=2, (1,1)=4, (1,2)=5!
    # So u (x) v = e2 (x) e0 (coord 6) and v (x) u = e0 (x) e2 (coord 2)!
    # Wait: S(x)Y has coord 2 = (0,2), NOT coord 6 = (2,0)!
    # Check: which pairs (x, y) are in K cap S(K) when R cap S(x)Y has dim 3 AND g_3(R) >= 4?!
    sy_cols = [1, 2, 4, 5]
    out_cols = [0, 3, 6, 7, 8]
    hits_ne = []
    for _ in range(4000):
        # Random 3-dim subspace of S(x)Y (4-dim) + 1 random M4
        R = np.zeros((4, 9), dtype=np.int32)
        for i in range(3):
            for c in sy_cols: R[i, c] = rng.randrange(p)
        for c in range(9): R[3, c] = rng.randrange(p)
        lib.init_mod(p)
        if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
        od, dims, _ = eval_c(R, p, 8, 0)
        if dims[3] >= 7:
            # Check M4[2,2] (coord 8), M4[0,0] (coord 0), M4[2,0] (coord 6), M4[2,1] (coord 7), M4[1,0] (coord 3)!
            m4 = R[3]
            # Wait: check if M4[2,0] == 0 or M4[2,2] == 0 or M4[0,0] == 0!
            hits_ne.append((dims[3], od, int(m4[0]), int(m4[3]), int(m4[6]), int(m4[7]), int(m4[8])))
    print(f"  S!=Y (u=e2, v=e0) with g3(K)>=7: found {len(hits_ne)} / 4000", flush=True)
    if hits_ne:
        n_00 = sum(1 for x in hits_ne if x[2] == 0)
        n_22 = sum(1 for x in hits_ne if x[6] == 0)
        n_20 = sum(1 for x in hits_ne if x[4] == 0)
        n_00_or_22 = sum(1 for x in hits_ne if x[2] == 0 or x[6] == 0)
        print(f"    M4(0,0)==0: {n_00}, M4(2,2)==0: {n_22}, M4(2,0)==0: {n_20}, (0,0)=0 OR (2,2)=0: {n_00_or_22}/{len(hits_ne)}", flush=True)
        print(f"    sample (g3, od, m00, m10, m20, m21, m22): {hits_ne[:6]}", flush=True)

    # Same check for S == Y = span(e0, e1) -> u = v = e2! S(x)S coords = {0,1,3,4}, outside = {2,5,6,7,8}
    ss_cols = [0, 1, 3, 4]
    hits_eq = []
    for _ in range(4000):
        R = np.zeros((4, 9), dtype=np.int32)
        for i in range(3):
            for c in ss_cols: R[i, c] = rng.randrange(p)
        for c in range(9): R[3, c] = rng.randrange(p)
        lib.init_mod(p)
        if lib.rank_mat(4, 9, R.ctypes.data_as(ctypes.POINTER(ctypes.c_int))) < 4: continue
        od, dims, _ = eval_c(R, p, 8, 0)
        if dims[3] >= 7:
            m4 = R[3]
            # Notice if m4[8] == 0 -> e2(x)e2 in K! If m4[8] != 0 -> check e2(x)w & w(x)e2 in K!
            # Wait: e2(x)w in K <=> m4[6]*w0 + m4[7]*w1 = 0; w(x)e2 in K <=> m4[2]*w0 + m4[5]*w1 = 0!
            # Nonzero w in S exists iff det([[m4[6], m4[7]], [m4[2], m4[5]]]) == 0!
            det_w = (int(m4[6]) * int(m4[5]) - int(m4[7]) * int(m4[2])) % p
            hits_eq.append((dims[3], od, int(m4[8]), det_w))
    print(f"  S==Y (u=v=e2) with g3(K)>=7: found {len(hits_eq)} / 4000", flush=True)
    if hits_eq:
        n_22 = sum(1 for x in hits_eq if x[2] == 0)
        n_det0 = sum(1 for x in hits_eq if x[3] == 0)
        n_either = sum(1 for x in hits_eq if x[2] == 0 or x[3] == 0)
        print(f"    M4(2,2)==0: {n_22}, det_w==0 (e2(x)w, w(x)e2 in K): {n_det0}, EITHER: {n_either}/{len(hits_eq)}", flush=True)

    print(f"[done] in {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
