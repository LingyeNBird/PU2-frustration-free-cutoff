import sympy as sp
import numpy as np
import time

t0 = time.time()

# Exact integer / F_11 check of det(L_z) vs det(R_z) on K_0, ucol0, and random (4,4,3,1,0) hits!
p = 11
def inv_mod(a, p=p): return pow(int(a) % p, p - 2, p)
def rref_mod(M, p=p):
    M = np.array(M, dtype=int) % p
    m, n = M.shape; pivs = []; r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i, c] % p != 0: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * inv_mod(M[r, c], p)) % p
        for i in range(m):
            if i != r and M[i, c] != 0:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c); r += 1
    return M, pivs
def nullspace_mod(M, p=p):
    R, pivs = rref_mod(M, p); m, n = R.shape; ps = set(pivs)
    free = [c for c in range(n) if c not in ps]; out = []
    for f in free:
        v = np.zeros(n, dtype=int); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-R[i, f]) % p
        out.append(v)
    return np.array(out, dtype=int) if out else np.zeros((0, n), dtype=int)
def rank_mod(M, p=p): return len(rref_mod(M, p)[1])

def compute_chain_dims(R_rows, maxL=6, p=p):
    G = nullspace_mod(R_rows, p)
    dims = [3, len(G)]; Gs = {2: G}
    for L in range(3, maxL + 1):
        prev = Gs[L - 1]; g = len(prev)
        if g == 0: Gs[L] = np.zeros((0, 3**L), dtype=int); dims.append(0); continue
        prev_r = prev.reshape(g, 3**(L - 2), 3)
        E = np.vstack([np.einsum('isa,ab->sib', prev_r, r.reshape(3,3)).reshape(3**(L - 2), g * 3) % p for r in R_rows]) % p
        ns = nullspace_mod(E, p)
        if len(ns) == 0: Gs[L] = np.zeros((0, 3**L), dtype=int); dims.append(0)
        else: Gs[L] = (np.einsum('nib,ij->njb', ns.reshape(len(ns), g, 3), prev) % p).reshape(len(ns), 3**L); dims.append(len(ns))
    return dims, Gs

def analyze_LR(name, R_rows, p=p):
    dims, Gs = compute_chain_dims(R_rows, maxL=6, p=p)
    G2, G3 = Gs[2], Gs[3]
    if len(G2) != 4 or len(G3) != 4:
        print(f"{name}: dims={dims}")
        return
    # Express cFirst(e_a) and cLast(e_a) as 4x4 matrices!
    _, pivs = rref_mod(G2, p)
    G2s = G2[:, pivs]
    aug = np.hstack([G2s, np.eye(4, dtype=int)]) % p
    G2inv = rref_mod(aug, p)[0][:, 4:]
    L_mats = [ (G3.reshape(4, 3, 9)[:, a, :][:, pivs] @ G2inv) % p for a in range(3) ]
    R_mats = [ (G3.reshape(4, 9, 3)[:, :, a][:, pivs] @ G2inv) % p for a in range(3) ]
    # Check ranks over random z in F_p^3:
    z0, z1, z2 = sp.symbols('z0 z1 z2')
    Lp = z0*sp.Matrix(L_mats[0]) + z1*sp.Matrix(L_mats[1]) + z2*sp.Matrix(L_mats[2])
    Rp = z0*sp.Matrix(R_mats[0]) + z1*sp.Matrix(R_mats[1]) + z2*sp.Matrix(R_mats[2])
    detL = sp.Poly(Lp.det(method='berkowitz'), z0, z1, z2, modulus=p)
    detR = sp.Poly(Rp.det(method='berkowitz'), z0, z1, z2, modulus=p)
    print(f"{name}: dims={dims}")
    print(f"  det(L_z) mod {p} = {detL.as_expr()}")
    print(f"  det(R_z) mod {p} = {detR.as_expr()}")
    # Check if detL and detR are proportional!
    if detL.is_zero or detR.is_zero:
        print("  -> ONE IS IDENTICALLY ZERO (BothSing or OneSing!)")
    else:
        ratio = (detL.LC() * inv_mod(detR.LC(), p)) % p
        same = (detL - ratio * detR).is_zero
        print(f"  -> proportional? {same}")

# 1. K_0 over F_11
K0 = np.array([
    [0,1,0, 0,0,0, 0,0,0],
    [0,0,0, 0,0,1, 0,0,0],
    [1,0,0, 1,0,0, 0,0,0],
    [1,1,0, 0,0,0, 1,1,0],
], dtype=int) % p
analyze_LR("K_0", nullspace_mod(K0, p), p)

# 2. ucol0 over F_11: K = span{E01, E12, (e0-e1) x e0, (e0-e2) x e0}
K_ucol = np.array([
    [0,1,0, 0,0,0, 0,0,0],
    [0,0,0, 0,0,1, 0,0,0],
    [1,0,0, p-1,0,0, 0,0,0],
    [1,0,0, 0,0,0, p-1,0,0],
], dtype=int) % p
analyze_LR("ucol0", nullspace_mod(K_ucol, p), p)

# 3. Search 3000 sparse R over F_7 to find ALL (4, 4, 3, 1, 0) and inspect det(L_z) vs det(R_z)!
p7 = 7
rng = np.random.default_rng(123)
found = 0
for trial in range(5000):
    # Bias toward Hessenberg / sparse 5-relations (each relation weight 1-2)
    R = np.zeros((5, 9), dtype=int)
    for i in range(5):
        k = 1 if rng.random() < 0.5 else 2
        cols = rng.choice(9, size=k, replace=False)
        R[i, cols] = rng.integers(1, p7, size=k)
    if rank_mod(R, p7) != 5: continue
    dims, Gs = compute_chain_dims(R, maxL=6, p=p7)
    if dims == [3, 4, 4, 3, 1, 0] or dims == [3, 4, 4, 3, 2, 0]:
        found += 1
        analyze_LR(f"rand#{found}", R, p7)
        if found >= 8: break
print(f"Found {found} random (4,4,3,1/2,0) in {time.time()-t0:.2f}s")
