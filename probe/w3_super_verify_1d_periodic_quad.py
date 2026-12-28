#!/usr/bin/env python3
"""Verify the Ω(d^2 log d) 1D periodic cyclotomic particle-background swap Hamiltonian
`perQuadOp mA mB α` (PU2.BonusScaling Part 3) via exact dense nullspace computation."""

import numpy as np


def build_per_quad_op(mA: int, mB: int, alphas: np.ndarray):
    """Build PSD two-qudit operator on C^{mA + 2*mB}:
    - 0 .. mA-1: particles A_i
    - mA + 2*j: background B_j
    - mA + 2*j + 1: background C_j
    Forbidden: (A,A), (B,B), (C,C), cross-sector (B_j,C_j') / (C_j,B_j') for j != j'.
    Swaps: |A_i, B_j> - conj(α_{ij}) |B_j, A_i>, |A_i, C_j> - |C_j, A_i>.
    """
    d = mA + 2 * mB
    vecs = []

    def ket2(x, y):
        v = np.zeros(d * d, dtype=np.complex128)
        v[x * d + y] = 1.0
        return v

    for i1 in range(mA):
        for i2 in range(mA):
            vecs.append(ket2(i1, i2))
    for j1 in range(mB):
        B1, C1 = mA + 2 * j1, mA + 2 * j1 + 1
        for j2 in range(mB):
            B2, C2 = mA + 2 * j2, mA + 2 * j2 + 1
            vecs.append(ket2(B1, B2))
            vecs.append(ket2(C1, C2))
            if j1 != j2:
                vecs.append(ket2(B1, C2))
                vecs.append(ket2(C1, B2))
    for i in range(mA):
        for j in range(mB):
            B, C = mA + 2 * j, mA + 2 * j + 1
            vecs.append(ket2(i, B) - np.conj(alphas[i, j]) * ket2(B, i))
            vecs.append(ket2(i, C) - ket2(C, i))
    H = sum(np.outer(v, np.conj(v)) for v in vecs)
    return d, H


def periodic_null_dim(d: int, H: np.ndarray, L: int) -> int:
    N = d ** L
    H_tot = np.zeros((N, N), dtype=np.complex128)
    I_d = np.eye(d, dtype=np.complex128)
    for k in range(L - 1):
        op = np.array([[1.0]], dtype=np.complex128)
        for pos in range(L):
            if pos == k:
                op = np.kron(op, H)
            elif pos == k + 1:
                continue
            else:
                op = np.kron(op, I_d)
        H_tot += op
    # Wrap bond (L-1, 0)
    op = np.kron(H, np.eye(d ** (L - 2), dtype=np.complex128))
    perm = np.array([(s % d) * (d ** (L - 1)) + (s // d) for s in range(N)], dtype=np.int64)
    H_tot += op[np.ix_(perm, perm)]
    eigs = np.linalg.eigvalsh(H_tot)
    return int(np.sum(eigs < 1e-9))


if __name__ == "__main__":
    cases = [
        ("d=3 (p=3)", 1, 1, [[np.exp(2j * np.pi / 3)]], range(2, 8)),
        ("d=3 (p=5)", 1, 1, [[np.exp(2j * np.pi / 5)]], range(2, 8)),
        ("d=4 (p=3,5)", 2, 1, [[np.exp(2j * np.pi / 3)], [np.exp(2j * np.pi / 5)]], range(2, 7)),
        ("d=5 (p=3,5,7)", 3, 1, [[np.exp(2j * np.pi / p)] for p in [3, 5, 7]], range(2, 6)),
        (
            "d=6 (p=3,5,7,11)",
            2,
            2,
            [[np.exp(2j * np.pi / 3), np.exp(2j * np.pi / 5)], [np.exp(2j * np.pi / 7), np.exp(2j * np.pi / 11)]],
            range(2, 5),
        ),
    ]
    for name, mA, mB, alphas, Ls in cases:
        d, H = build_per_quad_op(mA, mB, np.array(alphas))
        dims = {L: periodic_null_dim(d, H, L) for L in Ls}
        print(f"{name}: {dims}")
