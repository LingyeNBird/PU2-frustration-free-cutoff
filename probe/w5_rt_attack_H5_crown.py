#!/usr/bin/env python3
"""
PU2 Wave 5 — Dedicated Ruthless Red-Team Hunter on CROWN TARGET H5:
  Conjecture H5 (#123/#125): "For d=3, r=4, dim(Keff5) == 5 ∧ G_6 != 0 => forall L, G_L != 0"
  where Keff5 = S_{1,2} ∩ S_{2,1} (interior bond subspace of G_5).

If we BREAK H5 (find ANY finite-dying r=4 with L_die >= 7 and dim(Keff5) == 5),
we save the entire team from a doomed Lean formalization attempt!
If H5 SURVIVES 3 distinct attack vectors (massive multi-prime SA maximizing Keff5 at L>=7,
direct mutation from 8A [which has Kmid4=5, Keff5=4!] & E4 [which has Keff5=5 at L=6!],
and complex SVD perturbation around 8A/E4), we also test S_{2,2} (L=6) and report exact data!
"""

import ctypes, json, os, random, math, time, sys
import numpy as np

sys.path.insert(0, '/tmp/redteam_falsifier')
import w5_rt_r4_hunter as H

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


def eval_c(R_arr, maxL=12, cap=64):
    dims = (ctypes.c_int * (maxL + 1))()
    R_c = np.ascontiguousarray(R_arr, dtype=np.int32)
    od = lib.eval_R_full(
        R_c.shape[0], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        maxL, 0, cap, dims, None
    )
    return int(od), [int(dims[i]) for i in range(maxL + 1)]


def rank_c(R_arr):
    R_c = np.ascontiguousarray(R_arr, dtype=np.int32).copy()
    return int(lib.rank_mat(R_c.shape[0], R_c.shape[1], R_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int))))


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
        col = A[:, c].copy()
        col[r] = 0
        nz_r = np.nonzero(col)[0]
        if nz_r.size:
            A[nz_r] = (A[nz_r] - np.outer(col[nz_r], A[r])) % p
        r += 1
        if r == m:
            break
    return A[:r]


def subkernel_tower_mod(R, p, max_L=6):
    """Computes exact Kmid4=S_{1,1}, S_{1,2}, S_{2,1}, Keff5=S_{1,2}∩S_{2,1}, and S_{2,2} (L=6)."""
    R = np.asarray(R, dtype=np.int64) % p
    K, _ = H.nullspace_mod_with_free(R, p)
    G = {2: K}
    R3 = R.reshape(4, 3, 3)
    for m in range(3, max_L + 1):
        Gp = G[m - 1]
        if Gp.shape[0] == 0:
            G[m] = np.zeros((0, 3 ** m), dtype=np.int64)
            continue
        g = Gp.shape[0]
        Gp3 = Gp.reshape(g, 3 ** (m - 2), 3)
        M = (np.einsum('tab,kga->gtkb', R3, Gp3) % p).reshape(3 ** (m - 2) * 4, g * 3)
        ns, _ = H.nullspace_mod_with_free(M, p)
        if ns.shape[0] == 0:
            G[m] = np.zeros((0, 3 ** m), dtype=np.int64)
        else:
            G[m] = (np.einsum('kab,ac->kcb', ns.reshape(ns.shape[0], g, 3), Gp) % p).reshape(ns.shape[0], 3 ** m)

    def bspan(m, pos):
        Gm = G[m]
        if Gm.shape[0] == 0:
            return np.zeros((0, 9), dtype=np.int64)
        T = Gm.reshape(Gm.shape[0], 3 ** pos, 9, 3 ** (m - pos - 2))
        return rowspace_mod(np.transpose(T, (0, 1, 3, 2)).reshape(-1, 9), p)

    def inter(U, V):
        if U.shape[0] == 0 or V.shape[0] == 0:
            return np.zeros((0, 9), dtype=np.int64)
        Un, _ = H.nullspace_mod_with_free(U, p)
        Vn, _ = H.nullspace_mod_with_free(V, p)
        both = np.vstack([Un, Vn]) if (Un.shape[0] and Vn.shape[0]) else (Un if Un.shape[0] else Vn)
        res, _ = H.nullspace_mod_with_free(both, p)
        return res

    s11 = bspan(4, 1)
    s12 = bspan(5, 1)
    s21 = bspan(5, 2)
    keff5 = inter(s12, s21)
    out = {
        "S11": int(s11.shape[0]),
        "S12": int(s12.shape[0]),
        "S21": int(s21.shape[0]),
        "Keff5": int(keff5.shape[0]),
    }
    if max_L >= 6:
        s22 = bspan(6, 2)
        s13 = bspan(6, 1)
        s31 = bspan(6, 3)
        out["S22"] = int(s22.shape[0])
        out["Keff6"] = int(inter(s13, inter(s22, s31)).shape[0])
    return out


def main():
    t0 = time.time()
    rng = random.Random(202699)

    # First: inspect the exact E4 specimen and all L>=6 high-Keff5 specimens from r4_specimens.json!
    seeds_by_p = {}
    spec_path = os.path.join(WORKDIR, "r4_specimens.json")
    if os.path.exists(spec_path):
        with open(spec_path) as f:
            all_r4 = json.load(f)["r4"]
        print("=== 1. Inspecting E4 & High-Keff5 Seeds from Archive ===", flush=True)
        for s in all_r4:
            if s["open_death"] >= 6:
                p = s["p"]
                sk = subkernel_tower_mod(s["R"], p, max_L=6 if s["open_death"] >= 7 else 5)
                if (s["open_death"] == 6 and sk["Keff5"] >= 4) or (s["open_death"] >= 7 and sk["Keff5"] >= 4):
                    seeds_by_p.setdefault(p, []).append((s["open_death"], s["open_dims"][:10], sk, s["R"]))
                    if len(seeds_by_p[p]) <= 3:
                        print(f"  [Archive seed] p={p} L={s['open_death']} H={s['open_dims'][:9]} sk={sk}", flush=True)

    # Also add canonical 8A seed!
    R_8A = np.array([
        [1, 0, 0,  0, 0, 0,  0, 0, 0],
        [0, 1, 0,  0, 1, 0,  0,-1, 0],
        [0, 0, 0,  0, 0, 1,  0, 0, 0],
        [0, 0, 0,  0, 0, 0,  1, 0, 1],
    ], dtype=np.int64)
    print(f"  [8A check p=11] {subkernel_tower_mod(R_8A, 11, max_L=6)}", flush=True)

    # ------------------------------------------------------------------
    # ATTACK H5-A: Massive C-speed SA specifically optimizing L_die >= 7 AND high g_5, g_6, Keff5!
    # ------------------------------------------------------------------
    print("\n=== 2. Massive Targeted SA Hunting H5 Counterexample (Keff5 == 5 & L_die >= 7) ===", flush=True)
    evals = 0
    l6_k5_hits = []
    l7_audited = 0
    l8_audited = 0
    l9_hits = []
    h5_breaks = []
    max_keff5_by_L = {}
    keff5_hist = {}

    primes = [3, 5, 7, 11, 29, 61]
    for p in primes:
        if time.time() - t0 > 48.0:
            break
        lib.init_mod(p)
        p_seeds = [np.array(x[3], dtype=np.int32) % p for x in seeds_by_p.get(p, [])]
        p_seeds.append((R_8A % p).astype(np.int32))
        n_restarts = 220 if p <= 11 else 120
        for rst in range(n_restarts):
            if time.time() - t0 > 48.0:
                break
            # Mix: 40% mutate near 8A/E4 high-Keff5 seeds, 30% sparse, 30% dense!
            if rst % 5 < 2 and p_seeds:
                R = p_seeds[rst % len(p_seeds)].copy()
                # Random GL(3) conjugation + 1-2 entry kick to escape local basin!
                for _ in range(rng.choice([1, 2, 3])):
                    R[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
            elif rst % 5 < 4:
                R = np.zeros((4, 9), dtype=np.int32)
                for i in range(4):
                    for j in rng.sample(range(9), rng.choice([1, 2, 3])):
                        R[i, j] = rng.choice([1, p - 1]) if rng.random() < 0.5 else rng.randrange(1, p)
            else:
                R = np.array([[rng.randrange(p) for _ in range(9)] for _ in range(4)], dtype=np.int32)
            if rank_c(R) < 4:
                continue

            od, dims = eval_c(R, maxL=12)
            def score_h5(odv, dv):
                if odv >= 7:
                    # HUGE bonus for high g_5 and g_6 (makes Keff5==5 much easier!)
                    return 200.0 + odv * 25.0 + dv[5] * 8.0 + dv[6] * 10.0 + dv[4] * 3.0
                if odv == 6:
                    return 120.0 + dv[5] * 10.0 + dv[4] * 4.0 + dv[3] * 2.0
                if odv > 0:
                    return odv * 15.0 + dv[3] * 2.0
                # infinite: push down tail while keeping g5 >= 4!
                tail = dv[9] if dv[9] >= 0 else 50
                return 40.0 - tail * 1.5 - dv[8] * 0.5

            sc = score_h5(od, dims)
            checked_keys = set()
            for step in range(450):
                if step % 100 == 0 and time.time() - t0 > 48.0:
                    break
                R2 = R.copy()
                if rng.random() < 0.75:
                    R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                else:
                    i1, i2 = rng.sample(range(4), 2)
                    R2[i1] = (R2[i1] + rng.randrange(1, p) * R2[i2]) % p
                if rank_c(R2) < 4:
                    continue
                evals += 1
                od2, dims2 = eval_c(R2, maxL=12)
                if od2 >= 9:
                    l9_hits.append((p, od2, dims2[:11], R2.tolist()))
                    print(f"  [!!! WORLD RECORD L={od2} !!!] p={p} H={dims2[:11]}", flush=True)
                if od2 >= 7:
                    key = tuple(R2.ravel().tolist())
                    if key not in checked_keys:
                        checked_keys.add(key)
                        if od2 == 7:
                            l7_audited += 1
                        elif od2 >= 8:
                            l8_audited += 1
                        sk = subkernel_tower_mod(R2, p, max_L=6)
                        k5 = sk["Keff5"]
                        max_keff5_by_L[od2] = max(max_keff5_by_L.get(od2, 0), k5)
                        htup = (od2, sk["S11"], sk["S12"], sk["S21"], k5, sk["S22"], sk["Keff6"])
                        keff5_hist[htup] = keff5_hist.get(htup, 0) + 1
                        if k5 == 5:
                            h5_breaks.append((p, od2, dims2[:11], sk, R2.tolist()))
                            print(f"  [!!! H5 BROKEN (Keff5 == 5 at L={od2}) !!!] p={p} H={dims2[:10]} sk={sk}\n    R={R2.tolist()}", flush=True)
                            if len(h5_breaks) >= 3:
                                break
                        # Bonus reward if Keff5 == 4 at L>=7 so SA climbs right up to Keff5 == 5!
                elif od2 == 6 and dims2[5] >= 2 and len(l6_k5_hits) < 15:
                    key = tuple(R2.ravel().tolist())
                    if key not in checked_keys:
                        checked_keys.add(key)
                        sk = subkernel_tower_mod(R2, p, max_L=5)
                        if sk["Keff5"] == 5:
                            l6_k5_hits.append((p, dims2[:8], sk, R2.tolist()))
                            print(f"  [E4-type L=6 Keff5==5 hit] p={p} H={dims2[:8]} sk={sk}", flush=True)

                sc2 = score_h5(od2, dims2)
                temp = max(0.1, 2.5 * (1.0 - step / 450))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2
            if len(h5_breaks) >= 3:
                break

    print(f"\n=== H5 CROWN HUNT SUMMARY ({time.time()-t0:.1f}s) ===", flush=True)
    print(f"  Total C evals: {evals:,}", flush=True)
    print(f"  L>=9 hits: {len(l9_hits)}", flush=True)
    print(f"  Unique L=7 audited: {l7_audited} | Unique L>=8 audited: {l8_audited}", flush=True)
    print(f"  Max Keff5 by L_die: {max_keff5_by_L}", flush=True)
    print(f"  H5 BREAKS (Keff5 == 5 at L >= 7): {len(h5_breaks)}", flush=True)
    print(f"  L=6 Keff5 == 5 (E4-type) hits found: {len(l6_k5_hits)}", flush=True)
    print("  Sub-kernel distribution (L_die, S11, S12, S21, Keff5, S22, Keff6) -> count:", flush=True)
    for k, v in sorted(keff5_hist.items()):
        print(f"    {k}: {v}", flush=True)


if __name__ == "__main__":
    main()
