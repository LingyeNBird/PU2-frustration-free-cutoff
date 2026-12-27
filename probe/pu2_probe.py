import numpy as np
from scipy.linalg import null_space
import time

# Explore PU2: Explicit frustration-freeness cutoffs for qubits (d = 2)
# 1) 1D translation-invariant nearest-neighbour qubit Hamiltonians (open and periodic)
# 2) 2D translation-invariant nearest-neighbour qubit Hamiltonians on open L x L squares

def projector_from_vectors(vecs):
    """Given list of 4-vectors (spanning forbidden space P), return 4x4 Hermitian projector."""
    if len(vecs) == 0:
        return np.zeros((4, 4), dtype=complex)
    M = np.column_stack(vecs)
    Q, _ = np.linalg.qr(M)
    # Keep nonzero cols
    s = np.linalg.svd(M, compute_uv=False)
    r = int(np.sum(s > 1e-10))
    Q = Q[:, :r]
    return Q @ Q.conj().T

def kernel_dim_1d(P_edge, L, periodic=False, tol=1e-9):
    """Exact kernel dimension of 1D TI qubit chain of length L via iterative subspace intersection!
    At step m (chain length m), maintain an orthonormal basis B of ker(H_m) of shape (2^m, k_m).
    To go to m+1: extend B -> B (x) I_2 (shape (2^{m+1}, 2*k_m)), then restrict to ker(P_{m, m+1})!
    """
    # Start at m=1: full C^2
    B = np.eye(2, dtype=complex)
    for m in range(1, L):
        # Extend by 1 qubit on right
        k = B.shape[1]
        if k == 0:
            return 0
        # New basis vectors: B (x) e0 and B (x) e1 -> shape (2^{m+1}, 2k)
        # Apply P_edge on last two qubits (qubits m-1 and m)!
        # Reshape B as (2^{m-1}, 2, k)
        B_r = B.reshape(1 << (m - 1), 2, k)
        # Apply P_edge (reshaped as 2,2, 2,2) to (last_qubit, new_qubit):
        # Actually compute A = (I_{2^{m-1}} (x) P_edge) (B (x) I_2)
        # Shape of B (x) I_2 as tensor: (2^{m-1}, 2, 2, k, 2) where indices are (prefix, q_{m-1}, q_m, basis_idx, new_idx)
        # Let's just form V of shape (2^{m-1}, 4, 2*k) where the 4 is (q_{m-1}, q_m)
        V = np.zeros((1 << (m - 1), 2, 2, 2 * k), dtype=complex)
        V[:, :, 0, :k] = B_r
        V[:, :, 1, k:] = B_r
        V4 = V.reshape(1 << (m - 1), 4, 2 * k)
        # Apply P_edge on axis 1:
        PV = np.einsum("ab,pbc->pac", P_edge, V4).reshape(-1, 2 * k)
        # Compute Gram matrix PV^dag PV (size 2k x 2k) — tiny because k stays small!
        G = PV.conj().T @ PV
        G = 0.5 * (G + G.conj().T)
        evals, evecs = np.linalg.eigh(G)
        keep = evals < tol
        if not np.any(keep):
            return 0
        # New orthonormal basis in C^{2^{m+1}}:
        B = V4.reshape(-1, 2 * k) @ evecs[:, keep]
        # Re-orthonormalize if needed
        if B.shape[1] > 0:
            B, _ = np.linalg.qr(B)
    if periodic and L >= 2:
        # Impose P_edge on (q_{L-1}, q_0)!
        k = B.shape[1]
        # Reshape B as (2 [q_0], 2^{L-2} [mid], 2 [q_{L-1}], k)
        B_r = B.reshape(2, 1 << (L - 2), 2, k)
        # Reorder to (mid, q_{L-1}, q_0, k)
        B_p = np.transpose(B_r, (1, 2, 0, 3)).reshape(1 << (L - 2), 4, k)
        PV = np.einsum("ab,pbc->pac", P_edge, B_p).reshape(-1, k)
        G = PV.conj().T @ PV
        evals = np.linalg.eigvalsh(0.5 * (G + G.conj().T))
        return int(np.sum(evals < tol))
    return B.shape[1]

def test_1d_qubits():
    print("=== Exploring 1D qubit TI frustration-freeness cutoffs ===")
    # Test all rank-2 kernels (which are matrix pencils) and rank-1 / rank-3!
    # Wait: for rank 1 (dim K = 3): always FF (product state |a>^L solves <aa|phi>=0).
    # For rank 3 (dim K = 1): K = span{|psi>}.
    #   If |psi> is entangled -> frustrated at L=3.
    #   If |psi> = |a>|b> with a != b -> frustrated at L=3!
    #   If |psi> = |a>|a> -> FF for all L!
    # So the ONLY interesting rank in 1D qubits is rank 2 (dim K = 2)!
    # Let's test ALL Kronecker normal forms of 2D subspaces of C^2 x C^2 + thousands of random rank-2!
    rng = np.random.default_rng(42)
    max_open_fail = 0
    max_per_fail = 0

    # Construct special rank-2 kernels K (2 basis vectors in C^4):
    special_K = []
    # 1) Jordan / shift-like: span{|01>, |10>} (antiferromagnetic / alternating!)
    special_K.append(("span(|01>,|10>)", [[0,1,0,0], [0,0,1,0]]))
    # 2) span{|01>, |10> + |00>}
    special_K.append(("span(|01>,|10>+|00>)", [[0,1,0,0], [1,0,1,0]]))
    # 3) span{|01>, |11> - |00>}
    special_K.append(("span(|01>,|11>-|00>)", [[0,1,0,0], [-1,0,0,1]]))
    # 4) Two entangled states, e.g. span{|00>+|11>, |01>+c|10>}
    for c in [-1, 1, 2, 1j]:
        special_K.append((f"bell_c={c}", [[1,0,0,1], [0,1,c,0]]))
    # 5) Matrix pencil with no common product eigenvector:
    # A = [[0,1],[0,0]], B = [[1,0],[0,c]] -> vec(A)=[0,1,0,0], vec(B)=[1,0,0,c]
    # Wait: on chain of length L, let's test subtle Kronecker forms!
    for c in [0, 1, -1, 2, 0.5, 1j, np.exp(2j*np.pi/3), np.exp(2j*np.pi/5)]:
        special_K.append((f"pencil_diag_c={c:.2f}", [[0,1,0,0], [1,0,0,c]]))
        # Two orthogonal Bell-like
        special_K.append((f"pencil_skew_c={c:.2f}", [[0,1,-1,0], [1,0,0,c]]))
        # Rotation matrix pencil: K = span{|0>|v0>, |1>|v1>}? No, let's try arbitrary 2x2 matrices M1, M2
        special_K.append((f"shift_rot_c={c:.2f}", [[0,1,0,0], [0,0,1,c]]))
    # 6) K = span{|psi1>, |psi2>} where |psi1> = |0>|a>, |psi2> = |1>|b> -> wait that's deterministic map |0>->|a>, |1>->|b>!
    # If deterministic map is a rotation by angle theta, it's FF for all open L, and on periodic chain depends on theta!
    for k in range(1, 10):
        th = np.pi / k
        special_K.append((f"rot_pi/{k}", [[np.cos(th), np.sin(th), 0, 0], [0, 0, -np.sin(th), np.cos(th)]]))
    # 7) Nilpotent / chain-killing:
    # Suppose K = span{|00> + |11>, |01>}:
    # Wait: on L=2 dim=2; L=3? Let's check!
    special_K.append(("nilp1", [[1,0,0,1], [0,1,0,0]]))
    special_K.append(("nilp2", [[1,0,0,-1], [0,1,0,0]]))
    special_K.append(("nilp3", [[1,0,0,1], [0,1,1,0]]))
    # 8) Random rank-2 (1000 samples) + rank-2 with algebraic perturbations
    for i in range(500):
        G = rng.standard_normal((4, 2)) + 1j * rng.standard_normal((4, 2))
        special_K.append((f"rand_{i}", [G[:,0], G[:,1]]))

    for name, basis in special_K:
        M = np.column_stack([np.asarray(v, dtype=complex) for v in basis])
        Q, _ = np.linalg.qr(M)
        P = np.eye(4, dtype=complex) - Q @ Q.conj().T
        open_dims = [kernel_dim_1d(P, L, periodic=False) for L in range(2, 11)]
        per_dims = [kernel_dim_1d(P, L, periodic=True) for L in range(2, 11)]
        # Find first 0 in open_dims
        first_open_zero = next((L for L, d in zip(range(2, 11), open_dims) if d == 0), None)
        first_per_zero = next((L for L, d in zip(range(2, 11), per_dims) if d == 0), None)
        if first_open_zero is not None and first_open_zero > max_open_fail:
            max_open_fail = first_open_zero
            print(f"[NEW MAX 1D OPEN FAIL L={first_open_zero}] {name}: open_dims={open_dims}")
        if first_per_zero is not None and first_per_zero > max_per_fail:
            max_per_fail = first_per_zero
            print(f"[NEW MAX 1D PER  FAIL L={first_per_zero}] {name}: per_dims={per_dims}")
        if not name.startswith("rand_") and (first_open_zero is not None or (first_per_zero is not None and first_per_zero >= 4)):
            print(f"  {name:22s}: open={open_dims[:7]}, per={per_dims[:7]}")

    print(f"Summary 1D: max open first-fail L = {max_open_fail}, max periodic first-fail L = {max_per_fail}")

# 2D open L x L square kernel dimension via row-by-row (or site-by-site) subspace intersection!
def kernel_dim_2d(P_H, P_V, Lx, Ly, tol=1e-9):
    """Exact kernel dim on Lx x Ly open grid (Lx cols, Ly rows) by adding sites one by one in row-major order!
    Wait: for Lx=Ly=3 (9 qubits, dim=512) and Lx=Ly=4 (16 qubits, dim=65536),
    let's build the exact operator H or intersect sequentially site-by-site!
    """
    n = Lx * Ly
    if n <= 12:
        # Direct sparse/dense intersection site by site
        B = np.eye(2, dtype=complex) # site (0,0)
        sites = [(r, c) for r in range(Ly) for c in range(Lx)]
        for idx in range(1, n):
            r, c = sites[idx]
            k = B.shape[1]
            if k == 0:
                return 0
            # Extend by qubit `idx` at the end
            # New basis V = B (x) I_2 of shape (2^{idx+1}, 2k)
            V = np.zeros((1 << idx, 2, 2 * k), dtype=complex)
            V[:, 0, :k] = B
            V[:, 1, k:] = B
            V_flat = V.reshape(1 << (idx + 1), 2 * k)
            # Edges to check:
            # 1) horizontal edge ((r, c-1), (r, c)) if c > 0 -> qubits (idx-1, idx)
            # 2) vertical edge ((r-1, c), (r, c)) if r > 0 -> qubits (idx-Lx, idx)
            edges = []
            if c > 0:
                edges.append((idx - 1, idx, P_H))
            if r > 0:
                edges.append((idx - Lx, idx, P_V))
            # Build combined Gram matrix sum_e (P_e V)^dag (P_e V)
            G = np.zeros((2 * k, 2 * k), dtype=complex)
            m = idx + 1
            for q1, q2, P in edges:
                # Reshape V_flat as tensor [2]*m + [2*k], move (q1, q2) to front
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
    else:
        raise ValueError("n > 12")

def test_2d_qubits():
    print("\n=== Exploring 2D qubit TI frustration-freeness on L x L ===")
    rng = np.random.default_rng(777)
    # Test all rank pairs (rH, rV) in {1,2,3}^2 on 2x2, 3x3, and rectangular 2x4, 3x4!
    for rH in [1, 2, 3]:
        for rV in [rH, 1, 2, 3]:
            if rV < rH:
                continue
            ff_2x2 = 0
            ff_2x2_fail_3x3 = 0
            ff_3x3 = 0
            ff_3x3_fail_3x4 = 0
            n_trials = 60
            for t in range(n_trials):
                # Random projectors of rank rH, rV (and structured ones for first few trials)
                if t < 15:
                    # Discrete/structured over {0, 1, -1, i}
                    GH = rng.choice([0, 1, -1, 1j], size=(4, rH))
                    GV = rng.choice([0, 1, -1, 1j], size=(4, rV))
                    if np.linalg.matrix_rank(GH) < rH or np.linalg.matrix_rank(GV) < rV:
                        continue
                else:
                    GH = rng.standard_normal((4, rH)) + 1j * rng.standard_normal((4, rH))
                    GV = rng.standard_normal((4, rV)) + 1j * rng.standard_normal((4, rV))
                PH = projector_from_vectors([GH[:, j] for j in range(rH)])
                PV = projector_from_vectors([GV[:, j] for j in range(rV)])
                d22 = kernel_dim_2d(PH, PV, 2, 2)
                if d22 > 0:
                    ff_2x2 += 1
                    d33 = kernel_dim_2d(PH, PV, 3, 3)
                    if d33 == 0:
                        ff_2x2_fail_3x3 += 1
                    else:
                        ff_3x3 += 1
                        d34 = kernel_dim_2d(PH, PV, 3, 4)
                        d43 = kernel_dim_2d(PH, PV, 4, 3)
                        if d34 == 0 or d43 == 0:
                            ff_3x3_fail_3x4 += 1
                            print(f"  !!! FOUND 3x3 FF but 3x4/4x3 FAIL at (rH,rV)=({rH},{rV}) trial {t}: d22={d22}, d33={d33}, d34={d34}, d43={d43}")
            print(f"(rH={rH}, rV={rV}): 2x2 FF={ff_2x2}/{n_trials}, 2x2->3x3 fail={ff_2x2_fail_3x3}, 3x3 FF={ff_3x3}, 3x3->3x4 fail={ff_3x3_fail_3x4}")

if __name__ == "__main__":
    t0 = time.time()
    test_1d_qubits()
    test_2d_qubits()
    print(f"Done in {time.time() - t0:.1f}s")
