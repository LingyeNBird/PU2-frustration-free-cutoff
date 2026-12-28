#!/usr/bin/env python3
"""
Wave-3 Probe 8 (FAST, < 25s):
  1. Check if the 7-nnz Rank-3 L=11 family (xx + a*xz + b*zy, yy, c*xz + yx + d*zz)
     has a non-constant det(W_11) over C — if so, tuning a complex root jumps Qutrit 1D & 2D
     PERIODIC cutoff from 11 to >= 13 (or 14)!
  2. Also check Rank-3 Period-2 family with TWO phases (q1, q2) (dropping 1 relation from our
     Rank-4 L=7 cyclotomic discovery) to see if det(W_L) factors as (q1^L - 1)(q2^L - 1)!
  3. Also check Rank-4 Period-3 Gr(4, 6) symbolic cyclotomic families for L >= 8!
"""
import os
import time
import ctypes
import numpy as np

t0 = time.time()
WORKDIR = "/tmp/qutrit-2d-and-ranks"
lib = ctypes.CDLL(os.path.join(WORKDIR, "cyc_per.so"))
open_out = (ctypes.c_int * 24)()
per_out = (ctypes.c_int * 24)()

# 1. Check 4-parameter family (a, b, c, d) of the 7-nnz Rank-3 L=11 witness over F_2311 (has z2,z3,z5,z7,z11!)
#    AND test if (a, b, c, d) is just a diagonal gauge (rescaling x, y, z) or has genuine moduli!
#    Wait: rescaling x -> u*x, y -> v*y, z -> w*z scales:
#      xx: u^2, xz: u*w, zy: w*v, yx: v*u, zz: w^2
#    In r0: u^2 xx + a*u*w xz + b*w*v zy = 0 => (a w/u, b w v / u^2)
#    In r2: c*u*w xz + v*u yx + d*w^2 zz = 0 => (c w/v, d w^2 / (u v))
#    There are 2 projective scaling freedoms (w/u, v/u) and 4 parameters (a, b, c, d) => 2 GENUINE MODULI!!
#    Fix gauge u=v=w=1 by fixing c=1, d=1 (Wait: w/v = 1/c, w^2/(uv) = 1/d fixes BOTH ratios!!),
#    so (a, b) are TWO GENUINE GAUGE-INVARIANT MODULI!!
print("=== 1. Sweeping the 2 Genuine Moduli (a, b) of 7-nnz Rank-3 L=11 over F_2311 ===", flush=True)
p = 2311
rng = np.random.default_rng(20261227)
dist1 = {}
best1 = 0
for trial in range(4000):
    if time.time() - t0 > 12: break
    if trial < 2000:
        a = int(rng.integers(1, p)); b = int(rng.integers(1, p))
        e1 = 0; e2 = 0
    else:
        # Also turn on extra Period-3 entries (e1*yx in r0, e2*zz in r0, etc.)!
        a = int(rng.integers(1, p)); b = int(rng.integers(1, p))
        e1 = int(rng.integers(0, p)); e2 = int(rng.integers(0, p))
    arr = [
        1, 0, a, e1, 0, 0, 0, b, e2,
        0, 0, 0, 0, 1, 0, 0, 0, 0,
        0, 0, 1, 1, 0, 0, 0, 0, 1,
    ]
    carr = (ctypes.c_int * 36)(*(arr + [0]*9))
    ret = lib.eval_per(carr, 3, p, 15, open_out, per_out)
    if ret < 0: continue
    death = 16
    for idx in range(14):
        if per_out[idx] == 0: death = idx + 2; break
    dist1[death] = dist1.get(death, 0) + 1
    if death <= 15 and death > best1:
        best1 = death
        if death >= 12:
            print(f"  *** HIT L={death} (a={a}, b={b}, e1={e1}, e2={e2}): open={[open_out[k] for k in range(death+1)]} per={[per_out[k] for k in range(death)]}", flush=True)
print(f"  7-nnz moduli dist={dist1}, best_finite={best1} ({time.time()-t0:.1f}s)", flush=True)

# 2. Sweep Period-3 Gr(3, 6) + Period-2 Gr(3, 7) over F_2311 (which has z3, z5, z7, z11!)
#    Specifically test 2-phase extensions of our Rank-4 L=7 cyclotomic family (dropping 1 relation to Rank 3!):
print("\n=== 2. Testing 2-Phase Rank-3 Extensions of our Rank-4 L=7 Family over F_2311 ===", flush=True)
# In F_2311, find primitive 3rd, 5th, 7th, 11th roots of unity!
# g = 3 is a primitive root mod 2311? Let's find a primitive root g!
def prim_root(p):
    phi = p - 1
    facs = [2, 3, 5, 7, 11]
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
g = prim_root(p)
z3 = pow(g, (p - 1) // 3, p)
z5 = pow(g, (p - 1) // 5, p)
z7 = pow(g, (p - 1) // 7, p)
z11 = pow(g, (p - 1) // 11, p)
print(f"  F_{p} roots: z3={z3}, z5={z5}, z7={z7}, z11={z11}", flush=True)

# Take linear combinations of our 4 Rank-4 relations with q = z5 AND another parameter q2 in {z3, z7, z11, random}!
# Base 4 rels:
#   R0 = 2*xx + q1*xz + zx
#   R1 = xx + yy + zx
#   R2 = yz - zy
#   R3 = zz
# Test 3-relation subspaces of span{R0, R1, R2, R3} + perturbations with q2!
roots_pool = [1, p - 1, 2, p - 2, z3, z5, z7, z11, (z5 * z7) % p, (z3 * z5) % p]
dist2 = {}
best2 = 0
for trial in range(6000):
    if time.time() - t0 > 30: break
    q1 = int(rng.choice(roots_pool))
    q2 = int(rng.choice(roots_pool))
    c1 = int(rng.choice(roots_pool))
    c2 = int(rng.choice(roots_pool))
    mode = trial % 4
    if mode == 0:
        # Replace zz by zz + c1*yz + c2*zy, keep R0, R1
        arr = [
            2, 0, q1, 0, 0, 0, 1, 0, 0,
            1, 0, 0, 0, 1, 0, 1, 0, 0,
            0, 0, 0, 0, 0, 1, 0, (p - q2) % p, c1,
        ]
    elif mode == 1:
        # Keep zz, yz - q2*zy, and ONE mixed relation in {xx, yy, xz, zx}!
        arr = [
            2, 0, q1, 0, c1, 0, 1, 0, 0,
            0, 0, 0, 0, 0, 1, 0, (p - q2) % p, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 1,
        ]
    elif mode == 2:
        # 3-term Period-2 with q1, q2 in r0, r1, r2!
        arr = [
            1, 0, q1, 0, c1, 0, 1, 0, c2,
            0, 0, 0, 0, 1, 1, 0, (p - q2) % p, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 1,
        ]
    else:
        # Period-3 with roots of unity!
        arr = [
            1, 0, q1, 0, 0, 0, 0, q2, 0,
            0, 0, 0, 0, 1, 0, 0, 0, c1,
            0, 0, c2, 1, 0, 0, 0, 0, 1,
        ]
    carr = (ctypes.c_int * 36)(*(arr + [0]*9))
    ret = lib.eval_per(carr, 3, p, 16, open_out, per_out)
    if ret < 0: continue
    death = 17
    for idx in range(15):
        if per_out[idx] == 0: death = idx + 2; break
    dist2[death] = dist2.get(death, 0) + 1
    if death <= 16 and death > best2:
        best2 = death
        if death >= 9:
            print(f"  *** 2-PHASE HIT mode={mode} L={death}: open={[open_out[k] for k in range(death+1)]} per={[per_out[k] for k in range(death)]}", flush=True)
            print(f"      rels={[arr[0:9], arr[9:18], arr[18:27]]}", flush=True)
print(f"  2-phase dist={dist2}, best_finite={best2} ({time.time()-t0:.1f}s)", flush=True)
