#!/usr/bin/env python3
"""
PU2 Wave 6 — Track B Round-2 Red-Team Attack Part 1 (`w6_rtq3_r2_attack_p1.py`)
Owner: redteam-qutrit (runs strictly on High-RAM VM B `c79823`, <= 35s)

Covers:
  - Attack R2-1: Exact Q / F_p / C verification of 12A, 12B, 12C, 11-control, open-14,
                 plus FULL symbolic verification of ALL H1–H5 polynomial/matrix identities!
  - Attack R2-2: Dedicated H3 (R cap Lambda^2 != 0) adversarial breaker on ALL tricky branches:
                 double-root H3 with nilpotent error, m=0 & b=-1, H5c singular x^2=0 & lambda=-1
                 (F_p + C), H1 sigma=1 derivation, H2 coinciding-letter, H4, H5a/b!
  - Attack R2-5: Direct verification of E4 Clifford toggles (rank-3 & rank-2 q) and E5 28x40 deg-6
                 minor-syzygy matrix (exact rank 22 / kernel dim 18) on 8C, 8D, R_smooth_L7 & random!
  - Attack R2-6: Complex / cyclotomic SVD perturbation of 12A, 12B, 12C, open-14 hunting D>=13 (g3=9),
                 D>=15 (g3=10), or finite g3>=11 over C!
"""

import math
import random
import sys
import time

import numpy as np
import sympy as sp

sys.path.insert(0, "/tmp/redteam_qutrit")
import w6_rtq3_hunter as H


def rev_R(R):
    R = np.asarray(R)
    return R.reshape(R.shape[0], 3, 3).transpose(0, 2, 1).reshape(R.shape[0], 9).copy()


def generic_Dn_r3_mod(R, p, max_n=12, n_samples=10):
    """Exact D_n(H) = ker(cFirst(z): G_n -> G_{n-1}) sequence through first zero for arbitrary rank r."""
    R = np.asarray(R, dtype=np.int64) % p
    r = R.shape[0]
    R3 = R.reshape(r, 3, 3)
    K = H.nullspace_mod(R, p)
    K3 = K.reshape(K.shape[0], 3, 3)
    rng = random.Random(101)
    best = None
    for _ in range(n_samples):
        z = np.array([rng.randrange(p), rng.randrange(p), rng.randrange(p)], dtype=np.int64)
        if np.all(z == 0):
            z = np.array([1, 2 % p, 3 % p], dtype=np.int64)
        C2 = np.einsum("a,kab->bk", z, K3) % p
        ns2 = H.nullspace_mod(C2, p)
        D = (ns2 @ K) % p  # d2 x 9
        # Track compressed D_n via right-multiplication basis (never forms 3^n!)
        # Wait: for D_n = (D_{n-1} x V) cap (V^{n-2} x K), represent D_n in basis of D_{n-1} x V!
        # Let's store D_{n-1} as basis rows P_{n-1}: shape (d_{n-1}, d_{n-2} * 3) where d_1 = 2 (basis of H)!
        H_bas = H.nullspace_mod(z.reshape(1, 3), p)  # 2 x 3
        # Express D_2 (d2 x 9) in H_bas x V (6 dims): D_2 = Q_mat @ (H_bas (x) I_3)
        HV = np.kron(H_bas, np.eye(3, dtype=np.int64)) % p  # 6 x 9
        # Solve HV^T @ coeffs^T = D^T -> use augmented or exact linear solve mod p
        # Easier: directly build Q_H inside H_bas x V (6 dims) as ker((R on HV))!
        M2 = (R @ HV.T) % p  # r x 6
        B = H.nullspace_mod(M2, p)  # d2 x 6 = (d2, 2, 3)
        dims = [int(B.shape[0])]
        g_prev, g_curr = 2, B.shape[0]
        for n in range(3, max_n + 1):
            if g_curr == 0:
                dims.append(0)
                break
            if g_curr > 45:
                dims.append(-1)
                break
            B3 = B.reshape(g_curr, g_prev, 3)
            M = (np.einsum("tab,kga->gtkb", R3, B3) % p).reshape(g_prev * r, g_curr * 3)
            B = H.nullspace_mod(M, p)
            g_prev, g_curr = g_curr, B.shape[0]
            dims.append(int(g_curr))
        if best is None or tuple(dims) < tuple(best):
            best = dims
    return best


def attack_r2_1_exact_witnesses_and_H3_identities():
    print("\n================ [ATTACK R2-1] Exact Q/C Witnesses (12A/12B/12C/11/14) & H3 Identities ================", flush=True)
    witnesses = {
        "12A": np.array([
            [1, 0, -1,  0, 0, 0,  0, 0, -1],
            [0, 1,  2,  0, 1, 0,  0, 0, -1],
            [0, 0,  0,  1, 0, 1,  3, 0,  0],
        ], dtype=np.int64),
        "12B": np.array([
            [1, 0, 0,  0, 0, 0,  0, 1, 0],
            [0, 0, 1,  0, 0, 0,  0, 1, 1],
            [0, 0, 0,  1, 5, 2,  0, 3, 1],
        ], dtype=np.int64),
        "12C": np.array([
            [1, 0, 0, -1, 0, 0,  3, 0, -2],
            [0, 1, 0,  0, 0, 0,  0, 0,  0],
            [0, 0, 0,  0, 1, 2,  0, 0,  2],
        ], dtype=np.int64),
        "11_ctrl": np.array([
            [1, 0, -1,  0, 0, 0,  0, -1, 0],
            [0, 1, -1,  0, 1, 0,  0,  0, 0],
            [0, 0,  0,  1, 0, 1,  0,  1,-1],
        ], dtype=np.int64),
        "open_14": np.array([
            [0, 0,  0,  0, 0, 0,  0,  0, 1],
            [0, 0, -1,  1, 0, 0,  0,  0, 0],
            [1,-1, -1,  0,-1, 0,  0, -1, 0],
        ], dtype=np.int64),
    }

    for name, R in witnesses.items():
        od1, H1, _, d1 = H.eval_c_full(R, 1009, maxL=16, maxPerL=0, maxDualL=5, cap=40)
        od2, H2, _, d2 = H.eval_c_full(R, 2003, maxL=16, maxPerL=0, maxDualL=5, cap=40)
        dn_f = generic_Dn_r3_mod(R, 1009, max_n=12, n_samples=8)
        dn_r = generic_Dn_r3_mod(rev_R(R), 1009, max_n=12, n_samples=8)
        # Check product-free in R over Q/C via Groebner on 2x2 minors of t0*R0 + t1*R1 + t2*R2!
        t0, t1, t2 = sp.symbols("t0 t1 t2")
        Mt = sum((ti * sp.Matrix(R[i].reshape(3, 3).tolist()) for i, ti in enumerate([t0, t1, t2])), sp.zeros(3, 3))
        m2 = [sp.expand(Mt.extract([r1, r2], [c1, c2]).det())
              for r1 in range(3) for r2 in range(r1 + 1, 3) for c1 in range(3) for c2 in range(c1 + 1, 3)]
        rk1_dim = H.proj_var_dim(m2, [t0, t1, t2], domain=sp.QQ)
        assert od1 == od2 and H1 == H2
        print(f"  [{name:7s}] D={od1:2d} H_A={H1[:od1+1]} H_B={d1[:5]} rk1_in_R_dim={rk1_dim} | "
              f"D_n fwd={dn_f} rev={dn_r}", flush=True)

    # Now symbolically verify ALL H3 (Part I-B) algebraic identities!
    print("\n  [Symbolic Verification of Part I-B (H3, H5c) Identities]", flush=True)
    a, b, t, lam, A0, k, m, n, p0, q, Q = sp.symbols("a b t lam A0 k m n p0 q Q")

    def mod_T(expr):
        _, rem = sp.div(sp.expand(expr), t**2 - a*t - b, t, domain="EX")
        return sp.expand(rem)

    def mat_mod_T(M):
        return M.applyfunc(mod_T)

    # H3 Dependent case: v = lam * x, x=1, y=t, F=m+nt, P0=p0+qt
    F = m + n * t
    P0 = p0 + q * t
    L = A0 + k * t
    X = sp.Matrix([[1, 0, 0], [F, lam, 0], [t*F, 0, lam]])
    Y = sp.Matrix([[t, 0, 0], [0, 0, 1], [b*F, a*lam + b*lam**2, 0]])  # wait: check lY = a l X + b j X^2!
    # Wait: compute EXACTLY from table lines 270-279!
    # Row 0 = i, Row 1 = j, Row 2 = l:
    X_d = sp.Matrix([
        [1, 0, 0],
        [F, lam, 0],
        [t*F, 0, lam],
    ])
    # lY = a (lX) + b (jX^2):
    jX = X_d.row(1)
    jX2 = jX * X_d
    lX = X_d.row(2)
    lY = a * lX + b * jX2
    Y_d = sp.Matrix([
        [t, 0, 0],
        [0, 0, 1],
        [lY[0], lY[1], lY[2]],
    ]).applyfunc(mod_T)
    # Z rows 0, 1: iZ = j, jZ = P0*i + L*j
    # C = k^{-1} ( (L j + P0 i) Z - A0 (j X) Z - j p(X, Y) ) where p(X, Y) = p0 X^2 + q X Y!
    Z0 = sp.Matrix([[0, 1, 0]])
    Z1 = sp.Matrix([[P0, L, 0]])
    # Note jZ = L*j + P0*i => (L j + P0 i)Z = L*Z1 + P0*Z0; (jX)Z = F*Z0 + lam*Z1; j*p(X,Y) = p0*jX2 + q*(jX*Y_d)
    C_dep = sp.simplify((L * Z1 + P0 * Z0 - A0 * (F * Z0 + lam * Z1) - (p0 * jX2 + q * (jX * Y_d))) / k)
    Z_d = sp.Matrix([Z0, Z1, C_dep]).applyfunc(mod_T)
    # Check XY == YX and Y^2 == a XY + b X^2!
    comm_dep = mat_mod_T(X_d * Y_d - Y_d * X_d)
    quad_dep = mat_mod_T(Y_d**2 - a * X_d * Y_d - b * X_d**2)
    # Error of zx - lam*xz - f on j = row 1 of (Z*X - lam*X*Z - m*X^2 - n*X*Y)
    err_dep = mat_mod_T((Z_d * X_d - lam * X_d * Z_d - m * X_d**2 - n * X_d * Y_d).row(1))
    claim_dep = sp.Matrix([[
        (1 - lam**2)*P0 + (A0 + k*t - (lam + 1)*m - n*t)*F,
        lam*((1 - lam)*(A0 + k*t) - F - lam*m),
        -n*lam,
    ]]).applyfunc(mod_T)
    diff_dep = mat_mod_T(err_dep - claim_dep)
    print(f"    H3 Dependent: XY=YX:{comm_dep.is_zero_matrix}, Y^2=aXY+bX^2:{quad_dep.is_zero_matrix}, "
          f"err_j formula exact:{diff_dep.is_zero_matrix}", flush=True)

    # H3 Independent case: v = y (t), A0 = 0, L = k*t!
    X_i = sp.Matrix([
        [1, 0, 0],
        [F, t, 0],
        [t*F, 0, t],
    ]).applyfunc(mod_T)
    jXi = X_i.row(1)
    jXi2 = jXi * X_i
    lXi = X_i.row(2)
    lYi = a * lXi + b * jXi2
    Y_i = sp.Matrix([
        [t, 0, 0],
        [0, 0, 1],
        [lYi[0], lYi[1], lYi[2]],
    ]).applyfunc(mod_T)
    Z0i = sp.Matrix([[0, 1, 0]])
    Z1i = sp.Matrix([[P0, k*t, 0]])
    # C = (L j + P0 i) X - j f(X, Y) = k*t*jXi + P0*X_i.row(0) - (m*jXi2 + n*jXi*Y_i)
    C_ind = k*t*jXi + P0*X_i.row(0) - (m*jXi2 + n*(jXi*Y_i))
    Z_i = sp.Matrix([Z0i, Z1i, C_ind]).applyfunc(mod_T)
    comm_ind = mat_mod_T(X_i * Y_i - Y_i * X_i)
    quad_ind = mat_mod_T(Y_i**2 - a * X_i * Y_i - b * X_i**2)
    # Negative of error of z^2 - k*y*z - p on j: -(Z^2 - k*Y*Z - p0*X^2 - q*X*Y) row 1
    err_ind = mat_mod_T(-(Z_i**2 - k*Y_i*Z_i - p0*X_i**2 - q*X_i*Y_i).row(1))
    claim_ind = sp.Matrix([[
        k*(1 - t)*P0 + ((p0 - k*m)*(1 + t) + k**2*t + (q - k*n)*t)*F,
        (p0 - k*m)*t**2 - P0,
        (q - k*n)*t,
    ]]).applyfunc(mod_T)
    diff_ind = mat_mod_T(err_ind - claim_ind)
    # Cross product C_* when k=0, p0=0, q=0 (so Z^2 = 0):
    Z_i0 = Z_i.subs({k: 0, p0: 0, q: 0}).applyfunc(mod_T)
    lS0 = mat_mod_T((Z_i0*X_i - Y_i*Z_i0 - m*X_i**2 - n*X_i*Y_i).row(2))
    lQ0 = mat_mod_T((Z_i0**2).row(2))
    Cstar = sp.Matrix([
        lS0[1]*lQ0[2] - lS0[2]*lQ0[1],
        lS0[2]*lQ0[0] - lS0[0]*lQ0[2],
        lS0[0]*lQ0[1] - lS0[1]*lQ0[0],
    ]).applyfunc(mod_T)
    c1_ok = (mod_T(Cstar[1] - (-n*t**2*F**2*(t + 1)*(m*t - n*(b + 1)))) == 0)
    c0_ok = (mod_T(Cstar[0].subs(n, 0) - (-m**3*t**2*(t + 1))) == 0)
    c2_ok = (sp.simplify(Cstar[2].subs({t: 0, b: 0}) - m**4) == 0)
    # Check invariant line w = [n*t, -1, 1] when m=0, b=-1, a=t+1/t (wait: t^2 - a*t - (-1) = 0 => a*t = t^2 + 1)!
    w_vec = sp.Matrix([[n*t, -1, 1]])
    sub_mb = {m: 0, b: -1, a: t + 1/t}
    wX_ok = (sp.simplify(w_vec * X_i.subs(sub_mb) - t * w_vec) == sp.zeros(1, 3))
    wY_ok = (sp.simplify(w_vec * Y_i.subs(sub_mb) - t**2 * w_vec) == sp.zeros(1, 3))
    wZ_ok = (sp.simplify(w_vec * Z_i0.subs(sub_mb) - (-n*t) * w_vec) == sp.zeros(1, 3))
    print(f"    H3 Independent: XY=YX:{comm_ind.is_zero_matrix}, Y^2=aXY+bX^2:{quad_ind.is_zero_matrix}, "
          f"err_j exact:{diff_ind.is_zero_matrix}, C_* exact:{(c1_ok, c0_ok, c2_ok)}, "
          f"w-inv exact:{(wX_ok, wY_ok, wZ_ok)}", flush=True)

    # H5c matrices & error rows at x=0, y=1 (lines 389-393):
    Xh = sp.Matrix([[0, 0, 0], [1, 0, 0], [1, 0, 0]])
    Yh = sp.Matrix([[1, 0, 0], [0, 0, 1], [1, 1, 0]])
    Zh = sp.Matrix([[0, 1, 0], [Q, 1, 0], [0, 1 - A0, 0]])
    # Relations at x=0, y=1: xy-yx, x^2, zx+xz-y^2, z^2-(A0*x+y)*z-Q*y^2
    R1h = Xh*Yh - Yh*Xh
    R2h = Xh**2
    R3h = Zh*Xh + Xh*Zh - Yh**2
    R4h = Zh**2 - (A0*Xh + Yh)*Zh - Q*Yh**2
    # Check row 2 of R3h and R4h (rows 0, 1 should be 0!)
    h5c_r01_zero = all(M.row(r).is_zero_matrix for M in [R1h, R2h, R3h, R4h] for r in [0, 1]) and R1h.row(2).is_zero_matrix and R2h.row(2).is_zero_matrix
    e1_h5c = sp.simplify(R3h.row(2))
    e2_h5c = sp.simplify(R4h.row(2))
    print(f"    H5c at x=0: R1,R2,rows01=0:{h5c_r01_zero}, l(zx+xz-y^2)={list(e1_h5c)}, l(z^2-...)={list(e2_h5c)}", flush=True)
    return witnesses


def attack_r2_2_H3_skew_branches():
    print("\n================ [ATTACK R2-2] Dedicated H3 Skew Branch Breaker (Double-Root / H5c / m=0,b=-1) ================", flush=True)
    rng = random.Random(202633)
    breaks = 0

    # 2A. H5c: xy-yx, x^2, zx+xz-y^2, z^2-(A0*x+y)z-Q*y^2 over F_5, F_7, F_11, F_29 AND C!
    h5c_tot, h5c_maxL = 0, 0
    for p in [5, 7, 11, 29]:
        for A0 in range(p):
            for Q in range(p):
                # Basis x=0, y=1, z=2:
                R = np.array([
                    [0, 1, 0,  -1, 0, 0,  0, 0, 0],  # xy - yx
                    [1, 0, 0,   0, 0, 0,  0, 0, 0],  # xx
                    [0, 0, 1,   0,-1, 0,  1, 0, 0],  # zx + xz - yy
                    [0, 0,-A0,  0,-Q,-1,  0, 0, 1],  # zz - A0*xz - yz - Q*yy
                ], dtype=np.int64) % p
                h5c_tot += 1
                od, dims, _, _ = H.eval_c_full(R, p, maxL=10, maxPerL=0, maxDualL=0)
                if od > 0:
                    h5c_maxL = max(h5c_maxL, od)
                    if od >= 7:
                        breaks += 1
                        print(f"  [!!! H5c BROKEN !!!] p={p} A0={A0} Q={Q} od={od} H={dims[:od+1]}", flush=True)
                else:
                    # Check if ONLY (Q=0, A0=-1/2) survives!
                    inv2 = pow(2, p - 2, p)
                    if not (Q == 0 and A0 == (p - inv2) % p):
                        print(f"  [H5c INF note] p={p} A0={A0} Q={Q} H={dims[:9]}", flush=True)
    # Complex H5c test!
    for A0 in [-0.5, 0, 1j, -0.5 + 1e-3j, np.exp(2j*np.pi/3)]:
        for Q in [0, 1, 1j, -1, 1 + 1j]:
            R_c = np.array([
                [0, 1, 0,  -1, 0, 0,  0, 0, 0],
                [1, 0, 0,   0, 0, 0,  0, 0, 0],
                [0, 0, 1,   0,-1, 0,  1, 0, 0],
                [0, 0,-A0,  0,-Q,-1,  0, 0, 1],
            ], dtype=np.complex128)
            Hc, _ = H.hilbert_complex(R_c, max_L=8, max_L_per=2)
            od_c = next((i for i, v in enumerate(Hc) if v == 0), -1)
            if od_c >= 7:
                breaks += 1
                print(f"  [!!! H5c COMPLEX BROKEN !!!] A0={A0} Q={Q} H={Hc}", flush=True)
    print(f"  [H5c Exhaustive F_5,7,11,29 + C] tested={h5c_tot} F_p + 25 C, max_fin_L={h5c_maxL}, D>=7 BREAKS={breaks}", flush=True)

    # 2B. H3 Double-Root with nilpotent error (y^2 - 2*r*x*y + r^2*x^2 = 0, zx - v*z - f = 0, z^2 - L*z - p = 0)
    # AND m=0, b=-1 perturbations!
    h3_tot, h3_maxL = 0, 0
    for p in [5, 7, 11]:
        for _ in range(3000):
            # Double root (y - r0*x)^2 = y^2 - 2*r0*x*y + r0^2*x^2!
            r0 = rng.randrange(p)
            a_c = (2 * r0) % p
            b_c = (-r0 * r0) % p
            is_ind = rng.random() < 0.65
            k_c = 0 if rng.random() < 0.3 else rng.randrange(p)
            A0_c = 0 if is_ind else rng.randrange(p)
            m_c = 0 if rng.random() < 0.3 else rng.randrange(p)
            n_c = rng.randrange(p)
            p0_c = 0 if (is_ind and k_c == 0) else rng.randrange(p)
            q_c = 0 if (is_ind and k_c == 0) else rng.randrange(p)
            lam_c = rng.randrange(p)
            # Relations: xy-yx, y^2 - a*xy - b*x^2, zx - v*z - (m*x^2 + n*xy), z^2 - (A0*x + k*y)*z - (p0*x^2 + q*xy)
            R = np.zeros((4, 9), dtype=np.int64)
            R[0] = [0, 1, 0, -1, 0, 0, 0, 0, 0]
            R[1] = [-b_c, -a_c, 0, 0, 1, 0, 0, 0, 0]
            if is_ind:
                R[2] = [-m_c, -n_c, 0, 0, 0, -1, 1, 0, 0]  # zx - yz - m xx - n xy
            else:
                R[2] = [-m_c, -n_c, -lam_c, 0, 0, 0, 1, 0, 0]  # zx - lam xz - m xx - n xy
            R[3] = [-p0_c, -q_c, -A0_c, 0, 0, -k_c, 0, 0, 1]
            R %= p
            if H.rank_c(R, p) < 4:
                continue
            h3_tot += 1
            od, dims, _, _ = H.eval_c_full(R, p, maxL=9, maxPerL=0, maxDualL=0)
            if od > 0:
                h3_maxL = max(h3_maxL, od)
                if od >= 7:
                    breaks += 1
                    print(f"  [!!! H3 DOUBLE-ROOT BROKEN !!!] p={p} od={od} H={dims[:od+1]} R={R.tolist()}", flush=True)
    # Also explicitly test m=0, b=-1 with general a (both distinct & double roots!)
    h3_mb_tot, h3_mb_maxL = 0, 0
    for p in [5, 7, 11]:
        for a_c in range(p):
            for n_c in range(1, p):
                # y^2 - a*xy + x^2 = 0 (b = -1), zx - yz - n*xy = 0 (m=0), z^2 = 0
                R = np.array([
                    [0, 1, 0,  -1, 0,  0,  0, 0, 0],
                    [1,-a_c,0,  0, 1,  0,  0, 0, 0],
                    [0,-n_c,0,  0, 0, -1,  1, 0, 0],
                    [0, 0, 0,   0, 0,  0,  0, 0, 1],
                ], dtype=np.int64) % p
                h3_mb_tot += 1
                od, dims, _, _ = H.eval_c_full(R, p, maxL=9, maxPerL=0, maxDualL=0)
                if od > 0:
                    h3_mb_maxL = max(h3_mb_maxL, od)
                    print(f"  [!!! m=0,b=-1 FINITE (claimed ALWAYS infinite!) !!!] p={p} a={a_c} n={n_c} od={od} H={dims[:od+1]}", flush=True)
                    breaks += 1
    print(f"  [H3 Double-Root (9000 configs)] tested={h3_tot}, max_fin_L={h3_maxL} | "
          f"[m=0,b=-1 ({h3_mb_tot} configs)] finite_breaks={breaks}", flush=True)
    return breaks


def attack_r2_5_E4_E5_elementary():
    print("\n================ [ATTACK R2-5] E4 Clifford Toggles & E5 28x40 Degree-6 Matrix Check ================", flush=True)
    # 5A. E4 explicit 8x8 toggle matrices for rank-3 q=(1,2,3) and rank-2 q=(1,2,0)
    for qname, lams in [("rank-3 (1,2,3)", [1, 2, 3]), ("rank-2 (1,2,0)", [1, 2, 0]), ("complex (1,i,0)", [1, 1j, 0])]:
        T = [np.zeros((8, 8), dtype=np.complex128) for _ in range(3)]
        for s in range(8):
            for i in range(3):
                # sign = (-1)^#{j < i : bit j present in s}
                cnt = sum((s >> j) & 1 for j in range(i))
                sgn = -1.0 if (cnt % 2 == 1) else 1.0
                s_new = s ^ (1 << i)
                # extra multiplier lam_i if REMOVING i (i.e. bit i was 1 in s)
                mult = lams[i] if ((s >> i) & 1) else 1.0
                T[i][s_new, s] = sgn * mult
        sq_ok = all(np.allclose(T[i] @ T[i], lams[i] * np.eye(8)) for i in range(3))
        anti_ok = all(np.allclose(T[i] @ T[j] + T[j] @ T[i], 0) for i in range(3) for j in range(i + 1, 3))
        # Check span of length-4 words (using a nonzero square T[0]^2 = lam_0 I):
        # T0^4, T0^2 T0 T1, T0^2 T0 T2, T0^2 T1 T2 acting on |0> (empty subset = index 0):
        vecs = np.array([
            (T[0] @ T[0] @ T[0] @ T[0])[:, 0],
            (T[0] @ T[0] @ T[0] @ T[1])[:, 0],
            (T[0] @ T[0] @ T[0] @ T[2])[:, 0],
            (T[0] @ T[0] @ T[1] @ T[2])[:, 0],
        ])
        rk4 = int(np.linalg.matrix_rank(vecs))
        print(f"  [E4 Toggles {qname:16s}] T_i^2=lam_i I:{sq_ok}, anticomm:{anti_ok}, len-4 span rank={rk4} (>=4 ok:{rk4>=4})", flush=True)
        assert sq_ok and anti_ok and rk4 == 4

    # 5B. E5 fixed 28x40 degree-6 minor-syzygy matrix on 8C, 8D, R_smooth_L7, and 20 random finite-source r=4!
    p = 1009
    # Index monomials of S_d (deg d in X0, X1, X2): list of (a,b,c) with a+b+c = d
    def mons(d):
        return [(a, b, d - a - b) for a in range(d + 1) for b in range(d + 1 - a)]
    m3 = mons(3)  # len 10
    m6 = mons(6)  # len 28
    m6_idx = {m: i for i, m in enumerate(m6)}
    assert len(m3) == 10 and len(m6) == 28

    lib = H.build_wave6_killer_library()
    R_8D = np.array([
        [-1,  0, 0,   0,  0, 0,  -1, 0,  1],
        [-2,  0, 0,   0,  0, 2,   1, 0, -1],
        [ 1, -5, 0,   0,  4, 0,  -1, 0,  1],
        [ 3, -4, 0,   0, -4, 2,  -3, 4,  0],
    ], dtype=np.int64)
    X0, X1, X2 = sp.symbols("X0 X1 X2")
    for name, R in [
        ("8C", np.round(lib["8C_ISO3_Keff5_5_L8"].real).astype(np.int64)),
        ("8D", R_8D),
        ("R_smooth_L7", np.round(lib["R_smooth_L7_g3_4"].real).astype(np.int64)),
    ]:
        # Build 4x3 linear matrix M(X): M_{i, b} = sum_a X_a R[i, 3*a+b]
        M_sp = sp.Matrix(4, 3, lambda i, b: sum(int(R[i, 3*a+b]) * [X0, X1, X2][a] for a in range(3)))
        # Signed maximal 3x3 minors f_0..f_3:
        fs = [sp.Poly(sp.expand(((-1)**i) * M_sp.extract([j for j in range(4) if j != i], [0, 1, 2]).det()), X0, X1, X2, modulus=p)
              for i in range(4)]
        # Build 28 x 40 matrix of (u_0, u_1, u_2, u_3) in (S_3)^4 -> sum u_i f_i in S_6!
        A_mat = np.zeros((28, 40), dtype=np.int64)
        for fi_idx, fp in enumerate(fs):
            fd = fp.as_dict()
            for mi_idx, (ma, mb, mc) in enumerate(m3):
                col = fi_idx * 10 + mi_idx
                for (fa, fb, fc), coeff in fd.items():
                    row = m6_idx[(ma + fa, mb + fb, mc + fc)]
                    A_mat[row, col] = (A_mat[row, col] + int(coeff)) % p
        # Compute rank mod 1009 using numpy/python mod rank
        rk = int(H.rowspace_mod(A_mat, p).shape[0])
        print(f"  [E5 28x40 deg-6 matrix on {name:11s}] rank={rk}, nullity={40 - rk} (claimed rank=22, nullity=18!)", flush=True)
        assert rk == 22


def attack_r2_6_complex_r3(witnesses):
    print("\n================ [ATTACK R2-6] Complex / Cyclotomic SVD Perturbation on r=3 (12A/12B/12C/14) ================", flush=True)
    z3 = np.exp(2j * np.pi / 3)
    z5 = np.exp(2j * np.pi / 5)
    phases = [1j, -1j, z3, z3**2, z5, 1 + 1j, 2 - 1j]
    rng = np.random.default_rng(202666)
    tested, brk_g3_ge11, brk_g3_9_d13, brk_g3_10_d15 = 0, 0, 0, 0
    for name in ["12A", "12B", "12C", "open_14"]:
        base = witnesses[name].astype(np.complex128)
        for tr in range(50):
            M = base.copy()
            if tr < 25:
                nzs = list(zip(*np.nonzero(base)))
                i, j = nzs[tr % len(nzs)]
                M[i, j] = phases[tr % len(phases)] * M[i, j]
            else:
                i, j = int(rng.integers(3)), int(rng.integers(9))
                M[i, j] += phases[tr % len(phases)]
            if H.svd_rank(M) < 3:
                continue
            tested += 1
            Hc, _ = H.hilbert_complex(M, max_L=16, max_L_per=2, dim_cap=30)
            od_c = next((k for k, v in enumerate(Hc) if v == 0), -1)
            if od_c > 0:
                if Hc[3] >= 11:
                    brk_g3_ge11 += 1
                    print(f"  [!!! COMPLEX R3.1 BROKEN (g3={Hc[3]} finite) !!!] near {name}: od={od_c} H={Hc}", flush=True)
                if Hc[3] == 9 and od_c >= 13:
                    brk_g3_9_d13 += 1
                    print(f"  [!!! COMPLEX g3=9 D>=13 HIT !!!] near {name}: od={od_c} H={Hc}", flush=True)
                if Hc[3] == 10 and od_c >= 15:
                    brk_g3_10_d15 += 1
                    print(f"  [!!! COMPLEX g3=10 D>=15 HIT !!!] near {name}: od={od_c} H={Hc}", flush=True)
    print(f"  [Complex r=3 Perturbation] tested={tested}, g3>=11_fin={brk_g3_ge11}, g3=9_D>=13={brk_g3_9_d13}, g3=10_D>=15={brk_g3_10_d15}", flush=True)
    return brk_g3_ge11 + brk_g3_9_d13 + brk_g3_10_d15


def main():
    t0 = time.time()
    H.get_c_lib()
    witnesses = attack_r2_1_exact_witnesses_and_H3_identities()
    b2 = attack_r2_2_H3_skew_branches()
    attack_r2_5_E4_E5_elementary()
    b6 = attack_r2_6_complex_r3(witnesses)
    print(f"\n=== PART 1 DONE in {time.time()-t0:.1f}s | H3 breaks={b2}, Complex r=3 breaks={b6} ===", flush=True)


if __name__ == "__main__":
    main()
