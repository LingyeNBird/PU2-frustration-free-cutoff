import numpy as np
import time

# Exhaustive / adversarial probe of PU2 for 2D qubits (d=2):
# Test whether ANY 2D TI nearest-neighbour qubit interaction (P_H, P_V)
# can be frustration-free on 4x4 yet frustrated on 5x5 (or 3x3 -> 4x4)!
# Specifically test ALL product-state and monomer-dimer structures!

def check_product_state_grid(VH_fn, VV_fn, L):
    """Not used directly; instead we directly test exact qubit kernel dimensions on Lx x Ly grids
    for EVERY engineered degenerate & non-degenerate family of (K_H, K_V)!
    """
    pass

def kernel_dim_grid(P_H, P_V, Lx, Ly, tol=1e-8):
    """Exact kernel dimension on Lx x Ly open grid via site-by-site intersection (fast when dim stays small!)."""
    n = Lx * Ly
    B = np.eye(2, dtype=complex)
    sites = [(r, c) for r in range(Ly) for c in range(Lx)]
    for idx in range(1, n):
        r, c = sites[idx]
        k = B.shape[1]
        if k == 0:
            return 0
        if (1 << (idx + 1)) * 2 * k > 4_000_000:
            return -1  # too large for dense
        V = np.zeros((1 << idx, 2, 2 * k), dtype=complex)
        V[:, 0, :k] = B
        V[:, 1, k:] = B
        V_flat = V.reshape(1 << (idx + 1), 2 * k)
        edges = []
        if c > 0: edges.append((idx - 1, idx, P_H))
        if r > 0: edges.append((idx - Lx, idx, P_V))
        G = np.zeros((2 * k, 2 * k), dtype=complex)
        m = idx + 1
        for q1, q2, P in edges:
            T = V_flat.reshape([2] * m + [2 * k])
            axes = [q1, q2] + [a for a in range(m) if a not in (q1, q2)] + [m]
            Tp = np.transpose(T, axes).reshape(4, -1, 2 * k)
            PT = np.einsum("ab,bpc->apc", P, Tp).reshape(-1, 2 * k)
            G += PT.conj().T @ PT
        G = 0.5 * (G + G.conj().T)
        evals, evecs = np.linalg.eigh(G)
        keep = evals < tol
        if not np.any(keep):
            return 0
        B = V_flat @ evecs[:, keep]
        B, _ = np.linalg.qr(B)
    return B.shape[1]

def proj_from_kernel(vecs):
    M = np.column_stack([np.asarray(v, dtype=complex) for v in vecs])
    Q, _ = np.linalg.qr(M)
    r = int(np.sum(np.linalg.svd(M, compute_uv=False) > 1e-10))
    Q = Q[:, :r]
    return np.eye(4, dtype=complex) - Q @ Q.conj().T

def proj_from_forbidden(vecs):
    if len(vecs) == 0:
        return np.zeros((4, 4), dtype=complex)
    M = np.column_stack([np.asarray(v, dtype=complex) for v in vecs])
    Q, _ = np.linalg.qr(M)
    r = int(np.sum(np.linalg.svd(M, compute_uv=False) > 1e-10))
    Q = Q[:, :r]
    return Q @ Q.conj().T

def test_engineered_2d():
    print("=== Testing ALL engineered degenerate & non-degenerate 2D qubit families ===")
    cases = []

    # 1) 1D failing at L=4 (K_H = span{|01>, |10>+|11>}) x trivial K_V
    cases.append(("1D_fail4_x_triv",
                  proj_from_kernel([[0,1,0,0], [0,0,1,1]]),
                  np.zeros((4,4), dtype=complex)))

    # 2) Degenerate rH=1 (forbids |a>|b>) x Mobius rV=1 (forbids |phi_V> with det != 0)!
    # Say P_H forbids |1>|0>, so K_H allows (0, anything) or (anything, 1) -> u0=|0>, v0=|1>!
    # And P_V forbids |phi_V> corresponding to various Mobius maps M_V!
    # Recall: <u, v | phi> = 0 with |phi> = sum A_{ij} |i>|j> (with conjugate on u,v -> u^*_i v^*_j A_{ij} = 0)
    # Better: define |phi> from A via phi = vec(A^*), then (u x v) perp phi <=> u^T A v = 0!
    def mobius_forbid(A):
        # Forbid vector phi such that <phi | u x v> = u^T A v
        # i.e. phi^*_{ij} = A_{ij} -> phi_{ij} = conj(A_{ij})
        return proj_from_forbidden([np.conj(A).reshape(4)])

    # For P_H forbidding |1>|0> (so u_0=|0>=(1,0) or v_0=|1>=(0,1)):
    # A_H = [[0,0],[1,0]] -> u^T A_H v = u_1 v_0 = 0 <=> u_1=0 (u=|0>) or v_0=0 (v=|1>)!
    PH_deg = mobius_forbid(np.array([[0,0],[1,0]], dtype=complex))
    # Try M_V = period 2, 3, 4, parabolic (z -> z+1), loxodromic (z -> 2z), with different orbits of u0, v0!
    for name, AV in [
        ("swap", [[1,0],[0,-1]]), # u0 v0 - u1 v1 = 0 -> v = (u1, u0) i.e. |0><->|1>
        ("rot_pi/3", [[0,1],[-np.exp(2j*np.pi/3),0]]),
        ("rot_pi/2", [[0,1],[-1j,0]]),
        ("parab_1", [[1,1],[-1,0]]),
        ("parab_2", [[0,1],[-1,1]]),
        ("shift_2", [[1,2],[-1,1]]),
        ("diag_2", [[2,1],[1,-1]]),
        ("tri_1", [[1,1],[1,-1]]),
    ]:
        cases.append((f"degH_x_mobV_{name}", PH_deg, mobius_forbid(np.array(AV, dtype=complex))))

    # 3) What about TWO degenerate rank-1 projectors? P_H = |a><a| x |b><b|, P_V = |c><c| x |d><d|!
    # Wait: that's classical 2-SAT (if |a>,|b>,|c>,|d> orthogonal) or quantum!
    rng = np.random.default_rng(123)
    for t in range(10):
        a = rng.standard_normal(2) + 1j*rng.standard_normal(2)
        b = rng.standard_normal(2) + 1j*rng.standard_normal(2)
        c = rng.standard_normal(2) + 1j*rng.standard_normal(2)
        d = rng.standard_normal(2) + 1j*rng.standard_normal(2)
        cases.append((f"deg_deg_{t}", proj_from_forbidden([np.kron(a, b)]), proj_from_forbidden([np.kron(c, d)])))

    # 4) Monomer-dimer engineering!
    # Suppose K_H = span{|psi_ent>, |0>|0>}? Wait: if |0>|0> in K_H and |0>|0> in K_V, then |0>^N works for all L!
    # So to FORBID |u>|u> while allowing dimer + monomer on 3x3:
    # Need C^2 x |u> in K_H (which AUTOMATICALLY contains |u>|u>!) -> wait: so a horizontal dimer + monomer to its right AUTOMATICALLY forces |u>|u> in K_H!
    # What if |u>|u> is in K_H, NOT in K_V, while |w>|w> is in K_V, NOT in K_H?!
    # TEST THIS!!
    # Let K_H = span{|0>|0>, |1>|0>, |psi_H>} (so C^2 x |0> subset K_H, AND dimer |psi_H> in K_H!)
    # Let K_V = span{|0>|1>, |1>|1>, |psi_V>} (so C^2 x |1> subset K_V, AND |0>|0> NOT in K_V, |1>|1> NOT in K_H!!)
    # Wait: check K_H = C^2 x |0> (rank-2!) and K_V = C^2 x |1> (rank-2!):
    # On 2x2: (0,0) arbitrary, (0,1)=|0>, (1,0)=|1>, (1,1) needs to be |0> (from H) AND |1> (from V) -> FAILS at 2x2!
    # What if K_H = span{C^2 x |0>, |1>|1>} (rank-1: forbids |0>|1>!) and K_V = span{C^2 x |1>, |0>|0>} (rank-1: forbids |1>|0>!)?
    # Check: then |0>^N works (only forbids |0>|1> and |1>|0>)!
    # What if K_H forbids |0>|0> (not |0>|1>!) -> wait if C^2 x |0> subset K_H then |0>|0> IS in K_H!
    # So try: K_H = span{C^2 x |0>, |0>|1> + |1>|1>} (rank-1: forbids |0>|1> - |1>|1> = |->|1>!)
    #         K_V = span{C^2 x |1>, |0>|0> + |1>|0>} (rank-1: forbids |->|0>!)
    # Wait: then |+>^N works!
    # Let's test K_H = C^2 x |0> + 1 entangled vector (rank-1), K_V = |1> x C^2 (rank-2) and variants!
    for name, KH_vecs, KV_vecs in [
        ("dimer_mix_1", [[1,0,0,0],[0,0,1,0]], [[0,0,1,0],[0,0,0,1]]), # C^2 x |0> and |1> x C^2
        ("dimer_mix_2", [[1,0,0,0],[0,0,1,0],[0,1,0,1]], [[0,0,1,0],[0,0,0,1]]), # rH=1, rV=2
        ("dimer_mix_3", [[1,0,0,0],[0,0,1,0],[0,1,1,0]], [[0,1,0,0],[0,0,0,1]]), # rH=1, rV=2
        ("dimer_mix_4", [[0,1,0,0],[0,0,1,1]], [[1,0,0,0],[0,1,0,1]]), # rH=2 (1D fail 4!), rV=2
        ("dimer_mix_5", [[0,1,0,0],[0,0,1,1]], [[1,0,0,0],[0,1,0,0],[0,0,0,1]]), # rH=2 (fail 4), rV=1 (forbids |10>)
        ("dimer_mix_6", [[0,1,0,0],[0,0,1,1]], [[1,0,0,0],[0,0,1,0],[0,0,0,1]]), # rH=2 (fail 4), rV=1 (forbids |01>)
        ("dimer_mix_7", [[0,1,0,0],[0,0,1,1]], [[0,1,0,0],[0,0,1,0],[0,0,0,1]]), # rH=2 (fail 4), rV=1 (forbids |00>)
        ("dimer_mix_8", [[0,1,0,0],[0,0,1,1]], [[1,0,0,0],[0,1,0,0],[0,0,1,0]]), # rH=2 (fail 4), rV=1 (forbids |11>)
    ]:
        cases.append((name, proj_from_kernel(KH_vecs), proj_from_kernel(KV_vecs)))

    # 5) Check classical 2-state (diagonal) Wang-like constraints on 2 colors {0, 1}!
    # There are only 2^4 = 16 subsets of {0,1}^2 for H and 16 for V -> 256 total pairs!
    # Check ALL 256 pairs on 2x2, 3x3, 4x4, 5x5!
    print("=== Checking ALL 256 classical 2-state (diagonal) 2D constraints ===")
    max_cls_fail = 0
    for maskH in range(16):
        for maskV in range(16):
            # Check if there exists a valid coloring on LxL using DP over rows!
            def has_cls(L):
                # Valid rows of length L under maskH
                valid_rows = []
                for row in range(1 << L):
                    ok = True
                    for c in range(L - 1):
                        b1 = (row >> c) & 1
                        b2 = (row >> (c + 1)) & 1
                        if not ((maskH >> (2 * b1 + b2)) & 1):
                            ok = False; break
                    if ok: valid_rows.append(row)
                if not valid_rows: return False
                if L == 1: return True
                # Transition matrix between rows under maskV
                cur = set(valid_rows)
                for _ in range(L - 1):
                    nxt = set()
                    for r1 in cur:
                        for r2 in valid_rows:
                            ok = True
                            for c in range(L):
                                b1 = (r1 >> c) & 1
                                b2 = (r2 >> c) & 1
                                if not ((maskV >> (2 * b1 + b2)) & 1):
                                    ok = False; break
                            if ok: nxt.add(r2)
                    cur = nxt
                    if not cur: return False
                return True
            res = [has_cls(L) for L in [2, 3, 4, 5, 6]]
            if False in res:
                first_f = [2,3,4,5,6][res.index(False)]
                if first_f > max_cls_fail:
                    max_cls_fail = first_f
                    print(f"  [CLASSICAL NEW MAX FAIL L={first_f}] maskH={maskH:04b}, maskV={maskV:04b}, res={res}")
    print(f"All 256 classical 2-state 2D constraints: max first-fail L = {max_cls_fail}")

    print("\n=== Checking engineered quantum 2D cases on 2x2, 3x3, 3x4, 4x3, 4x4 ===")
    for name, PH, PV in cases:
        d22 = kernel_dim_grid(PH, PV, 2, 2)
        d33 = kernel_dim_grid(PH, PV, 3, 3) if d22 > 0 else 0
        d34 = kernel_dim_grid(PH, PV, 3, 4) if d33 > 0 else 0
        d43 = kernel_dim_grid(PH, PV, 4, 3) if d33 > 0 else 0
        print(f"  {name:24s}: 2x2={d22:3d}, 3x3={d33:3d}, 3x4={d34:3d}, 4x3={d43:3d}")

if __name__ == "__main__":
    t0 = time.time()
    test_engineered_2d()
    print(f"Done in {time.time() - t0:.1f}s")
