#!/usr/bin/env python3
"""
PU2 Wave 6 — Preemptive 20s Frontier Audit on VM B (`w6_rtq3_preemptive_audit.py`)
1. Certify R_smooth_L7 (exact Q/C smoothness, Hilbert, dual, subkernels).
2. Deeply probe the EXACT narrow g_3=7 frontier slice:
     g_3 = 7 (g_3(h^!) = 4), g_4(h^!) <= 3, !LeftSing3(h^!), !RightSing3(h^!), min_{r,c} >= 2
   by seeding directly from g_3 = 7 orbits (hOmegaKoszul, MPS duals, 4-dim R with g_3(R)=4)!
3. Inspect mined g_3 = 4, 5, 6 extreme L=7,8 specimens from w6_stress_library.json (tensor rank of Phi in G_3(h^!) for g_3=4!).
"""
import json, math, os, random, sys, time
import numpy as np
import sympy as sp

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def main():
    t0 = time.time()
    lib = H.build_wave6_killer_library()

    # 1. Exact check of R_smooth_L7
    print("=== 1. Certifying R_smooth_L7 ===", flush=True)
    R_sm = np.round(lib["R_smooth_L7_g3_4"].real).astype(np.int64)
    od, dims, per, dual = H.eval_c_full(R_sm, 1009, maxL=10, maxPerL=7, maxDualL=5)
    sk = H.subkernel_tower_mod(R_sm, 1009, max_L=6)
    st_fp, _ = H.verify_smooth_cubic(R_sm, p=1009)
    print(f"  p=1009: od={od} H={dims[:9]} per={per[:8]} dual={dual[:6]} sk={sk} det_p1009={st_fp}", flush=True)

    # 2. Inspect mined g_3=4, 5, 6 specimens from w6_stress_library.json
    print("\n=== 2. Inspecting Mined g_3=4, 5, 6 Extreme Specimens ===", flush=True)
    with open("/tmp/redteam_qutrit/w6_stress_library.json") as f:
        mined = json.load(f)
    for k in ["g3_4_finite", "g3_5_finite", "g3_6_finite"]:
        items = mined[k]
        print(f"  [{k}] count={len(items)}:", flush=True)
        for it in items[:4]:
            R = np.array(it["R"], dtype=np.int64)
            p = it["p"]
            sk = H.subkernel_tower_mod(R, p, max_L=min(6, it["L_die"] - 1))
            mrc = H.min_slice_rc_c(R, p)
            print(f"    p={p} L={it['L_die']} H={it['H']} dual={it['H_dual']} min_rc={mrc} sk={sk}", flush=True)

    # 3. Direct targeted search for narrow g_3=7, g_4(h^!)<=3, min_{r,c}>=2, !LeftSing3(h^!), !RightSing3(h^!)
    print("\n=== 3. Targeted Hunt Inside Narrow Slice: g_3=7, g_4(h^!)<=3, min_{r,c}>=2 ===", flush=True)
    # Method 3A: Start from hOmegaKoszul & random dual-MPS(D=2) & sparse g_3=7 seeds, do SA driving g_4(h^!) <= 3!
    # Method 3B: Start directly from a 4-dim subspace G3d <= V^{⊗3}?! Even simpler:
    # Construct R of dim 4 with g_3(R) >= 4 by picking 3 matrices A_0, A_1, A_2 in M_4 (Wait: that's the transfer!)
    # Wait: if !LeftSing3(h^!) & g_3(h^!)=4, then cFirst(e_0) is invertible (after GL_3 change of basis!),
    # so G_3(h^!) = span{ e_0 ⊗ M_k + e_1 ⊗ (T_1 M_k) + e_2 ⊗ (T_2 M_k) : k=0..3 } where {M_0..M_3} is a basis of R!
    # OMG!! CHECK THAT PARAMETRIZATION!!
    # Every 3-tensor Phi_k in G_3(h^!) has slices (Phi_k(0,.,.), Phi_k(1,.,.), Phi_k(2,.,.)) = (M_k, (T1 M)_k, (T2 M)_k) in R^3!
    # AND Phi_k must ALSO lie in V ⊗ R (already true since each slice is in R!) AND R ⊗ V (i.e. right slices in R)!!
    # WAIT A SECOND! Right slices in R means for each c in {0,1,2}, the matrix (a,b) -> Phi_k(a,b,c) lies in R!
    # Let's run C-speed SA seeded from hOmegaKoszul + random 2x2-MPS duals + sparse g3=7 across F_3, F_5, F_7!
    rng = random.Random(77766)
    R_omega = np.round(lib["hOmegaKoszul_g3_7_g4d_4"].real).astype(np.int32)
    tS = time.time()
    evals = 0
    g3_7_seen = 0
    g4d_hist = {}
    narrow_hits = []
    for p in [3, 5, 7]:
        if time.time() - tS > 14.0:
            break
        H.get_c_lib().init_mod(p)
        seeds = [R_omega % p]
        # Add 20 random D=2 MPS duals (all have g_3=7, g_4(h^!)=4!)
        for _ in range(20):
            A = [np.array([[rng.randrange(p) for _ in range(2)] for _ in range(2)], dtype=np.int32) for _ in range(3)]
            Rm = np.zeros((4, 9), dtype=np.int32)
            for a in range(3):
                for b in range(3):
                    Rm[:, 3 * a + b] = ((A[a] @ A[b]) % p).ravel()
            if H.rank_c(Rm, p) == 4:
                seeds.append(Rm)
        for rst in range(220):
            if time.time() - tS > 14.0:
                break
            if rst % 3 < 2:
                R = seeds[rst % len(seeds)].copy()
                # Small 1-2 entry kick!
                for _ in range(rng.choice([1, 2])):
                    R[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
            else:
                # Sparse rank-1 seeded (often hits g_3=7!)
                R = np.zeros((4, 9), dtype=np.int32)
                for i in range(4):
                    u = [rng.randrange(p) for _ in range(3)]
                    v = [rng.randrange(p) for _ in range(3)]
                    for a in range(3):
                        for b in range(3):
                            R[i, 3 * a + b] = (u[a] * v[b]) % p
                    if i >= 2:
                        R[i, rng.randrange(9)] = (R[i, rng.randrange(9)] + rng.randrange(1, p)) % p
            if H.rank_c(R, p) < 4:
                continue
            od, dims, _, dual = H.eval_c_full(R, p, maxL=10, maxPerL=0, maxDualL=5)
            def score(odv, dv, duv, R_cur):
                g3 = dv[3]
                if g3 == 7:
                    g4d = duv[4]
                    mrc = H.min_slice_rc_c(R_cur, p)
                    s = 300.0 + (100.0 if g4d <= 3 else 0.0) - g4d * 25.0 + mrc * 45.0
                    if odv > 0:
                        s += 1000.0
                    return s
                return -abs(g3 - 7) * 50.0 + (duv[3] * 10.0 if duv else 0.0)
            sc = score(od, dims, dual, R)
            for step in range(300):
                if step % 100 == 0 and time.time() - tS > 14.0:
                    break
                R2 = R.copy()
                if rng.random() < 0.8:
                    R2[rng.randrange(4), rng.randrange(9)] = rng.randrange(p)
                else:
                    i1, i2 = rng.sample(range(4), 2)
                    R2[i1] = (R2[i1] + rng.randrange(1, p) * R2[i2]) % p
                if H.rank_c(R2, p) < 4:
                    continue
                evals += 1
                od2, dims2, _, dual2 = H.eval_c_full(R2, p, maxL=10, maxPerL=0, maxDualL=5)
                if dims2[3] == 7:
                    g3_7_seen += 1
                    mrc = H.min_slice_rc_c(R2, p)
                    key = (dual2[4], mrc, od2 > 0)
                    g4d_hist[key] = g4d_hist.get(key, 0) + 1
                    if dual2[4] <= 3 and mrc >= 2 and len(narrow_hits) < 12:
                        diag = H.exact_dual_sing_and_minrc(R2, p=p)
                        sig = (p, tuple(dims2[:9]), tuple(dual2[:6]), diag["left_sing3_dual"], diag["right_sing3_dual"], diag["min_rc_ge2"], diag["has_per2"])
                        if sig not in {x["sig"] for x in narrow_hits}:
                            narrow_hits.append({"sig": sig, "p": p, "od": od2, "H": dims2[:9], "dual": dual2[:6], "diag": diag, "R": R2.tolist()})
                            print(f"  [CANDIDATE g3=7 g4d<=3 mrc>=2!] p={p} od={od2} H={dims2[:9]} dual={dual2[:6]} diag={diag}", flush=True)
                sc2 = score(od2, dims2, dual2, R2)
                temp = max(0.15, 3.0 * (1.0 - step / 300))
                if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / temp):
                    R, sc = R2, sc2

    print(f"  [Narrow Slice Hunt] evals={evals:,}, g3==7 hits={g3_7_seen:,}, hist (g4_dual, min_rc_Fp, finite)={sorted(g4d_hist.items())}", flush=True)
    exact_narrow = [x for x in narrow_hits if x["diag"]["min_rc_ge2"] and not x["diag"]["left_sing3_dual"] and not x["diag"]["right_sing3_dual"]]
    print(f"  [EXACT Narrow Slice Survivors (min_rc>=2, !LSing3, !RSing3 over bar(F_p))]: {len(exact_narrow)} / {len(narrow_hits)}", flush=True)
    for x in exact_narrow:
        print(f"    EXACT SLICE: p={x['p']} od={x['od']} H={x['H']} dual={x['dual']} per2={x['diag']['has_per2']} fp={x['diag']['has_fp']} R={x['R']}", flush=True)

    # Save exact narrow hits into w6_stress_library.json
    mined["g3_7_narrow_exact_audit"] = [{k: v for k, v in x.items() if k != "sig"} for x in narrow_hits]
    with open("/tmp/redteam_qutrit/w6_stress_library.json", "w") as f:
        json.dump(mined, f, indent=2)
    print(f"\nDone in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
