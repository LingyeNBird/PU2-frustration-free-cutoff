# PU2: Explicit Frustration-Freeness Cutoffs for Small Local Dimension ($d = 2, 3, \dots$) & General 1D Qudit Chains

## Problem Statement (Open Quantum Problems `PU2`, formerly `P20`)
- **References**:
  - Naoto Shiraishi, *Undecidability of frustration-freeness in translation-invariant quantum spin systems* (`arXiv:2611.07337`, Eq. (1));
  - Chen–Chen–Duan–Ji–Zeng (CCDJZ), *No-go theorem for multipartite quantum states and applications to local Hamiltonians* (`arXiv:1004.3787`);
  - Bravyi (2006), *Efficient algorithm for a quantum analogue of 2-SAT*;
  - Movassagh et al. (2010), *Unfrustrated quantum states*; Golod–Shafarevich (1964) / Levitzki's theorem for associative nil algebras.
- **Question**: For translation-invariant nearest-neighbour positive-semidefinite interactions $(h_H, h_V)$ on open $L \times L$ squares (and 1D chains / periodic rings & tori) of local dimension $d$, Shiraishi proved nonconstructively that a uniform finite-size cutoff $L_{\min}(d)$ exists such that frustration-freeness at size $L_{\min}(d)$ implies frustration-freeness for all $L$. Determine explicit cutoffs for small $d$ ($d = 2, 3, \dots$) and clarify the structure and decidability of 1D qudit chains for general $d$.

---

## 1. Complete Exact Solution for Qubits ($d = 2$) — Formally Verified in Lean 4

We prove all four exact qubit ($d = 2$) cutoffs unconditionally (allowing arbitrary anisotropic $h_H \ne h_V$):

| Geometry | Exact Qubit Cutoff $L_{\min}(2)$ | Upper Bound Theorem | Sharpness Witness ($h \succeq 0$) |
| :--- | :---: | :--- | :--- |
| **1D Open Chain** | **$4$** | `PU2.cutoff_1d_open_upper` | $h_{\mathrm{open}} = \|00\rangle\langle 00\| + (\|10\rangle-\|11\rangle)(\langle 10\|-\langle 11\|)$ (FF at $L=3$, frustrated at $L=4$) |
| **2D Open Square** *(main $d=2$ target)* | **$4$** | `PU2.cutoff_2d_open_upper` | $(h_H, h_V) = (h_{\mathrm{open}}, \|\psi^-\rangle\langle\psi^-\|)$ (genuinely 2D, FF at $3\times 3$, frustrated at $4\times 4$) |
| **1D Periodic Ring** | **$3$** | `PU2.cutoff_1d_periodic_upper` | $h_{\mathrm{per}} = \|00\rangle\langle 00\| + \|11\rangle\langle 11\|$ (FF at $L=2$, frustrated at $L=3$) |
| **2D Periodic Torus** | **$3$** | `PU2.cutoff_2d_periodic_upper` | $(h_H, h_V) = (h_{\mathrm{per}}, \|\psi^-\rangle\langle\psi^-\|)$ (FF at $2\times 2$, frustrated at $3\times 3$) |

---

## 2. Qutrits ($d = 3$) & Arbitrary-$d$ Results — Formally Verified in Lean 4

Beyond $d = 2$, we formally prove sharp separations between quantum and classical (diagonal) cutoffs, general algebraic structure theorems for arbitrary $d$, and explicit linear-in-$d$ lower bounds:

| Category | Theorem(s) | Formal Statement |
| :--- | :--- | :--- |
| **Exact Classical Diagonal Baselines** | `diag_1d_open_cutoff_upper`, `diag_1d_open_cutoff_sharp`, `diag_1d_periodic_cutoff_d3_upper`, `diag_1d_periodic_cutoff_d3_sharp` | Diagonal 1D open cutoff is **exactly $d + 1$** for every $d \ge 1$; diagonal 1D periodic cutoff at $d = 3$ is **exactly $3$**. |
| **Qutrit ($d = 3$) 1D & 2D Open Quantum Lower Bound** | `qutrit_1d_open_lower_14`, `qutrit_2d_open_lower_14` | **$L_{\min}^{1D,\mathrm{open}}(3) \ge 14$** and **$L_{\min}^{2D,\mathrm{open}}(3) \ge 14$** ($3.5\times$ classical diagonal $4$), via explicit $\{-1,0,1\}$ rank-3 PSD interaction `hQutritOpen` (FF at $L=13$ via integer graded right-multiplication matrices; frustrated at $L=14$ via its 14-element reduced noncommutative Gröbner basis). |
| **Qutrit ($d = 3$) 1D & 2D Periodic Lower Bound & Open-vs-Periodic Separation** | `qutrit_1d_periodic_lower_11`, `qutrit_2d_periodic_lower_11` | **$L_{\min}^{1D,\mathrm{per}}(3) \ge 11$** and **$L_{\min}^{2D,\mathrm{per}}(3) \ge 11$** ($3.67\times$ classical diagonal $3$), via explicit rank-3 PSD interaction `hQutritPer` that is simultaneously **FF on EVERY open chain $L \ge 0$** (`isFF1DOpenQ_hQutritPer_all`), **FF on every periodic ring $2 \le L \le 10$**, yet **frustrated at periodic $L = 11$** (22-element Gröbner basis + wrap-around dual certificates on all 15 basis words of $B_{11}$). |
| **Explicit Linear-in-$d$ Quantum Lower Bound ($\forall d \ge 1$)** | `qudit_1d_open_linear_lower`, `qudit_2d_open_linear_lower` | For **every $d \ge 1$**, $L_{\min}^{1D,\mathrm{open}}(d), L_{\min}^{2D,\mathrm{open}}(d) \ge 13\lfloor d/3\rfloor + (\text{if } d \bmod 3 = 2 \text{ then } 3 \text{ else } d \bmod 3) + 1$ ($> 4.3\times$ classical diagonal $d + 1$). |
| **Quadratic Algebra Duality** | `finrank_groundSpace1DOpenQ_eq_finrank_quadAlg`, `isFF1DOpenQ_iff_finrank_quadAlg_pos` | Exact isomorphism $\dim_{\mathbb{C}} \mathcal{G}_L^{\mathrm{open}}(h) = \dim_{\mathbb{C}} (T(\mathbb{C}^d) / \langle R_h \rangle)_L$ for all $d, L$, reducing 1D open frustration-freeness to non-nilpotency of the graded quadratic algebra $A_h$. |
| **Golod–Shafarevich / Movassagh Unconditional FF Bounds** | `golod_shafarevich_recurrence`, `golod_shafarevich_1d_open_ff`, `qutrit_rank_le_two_ff`, `qutrit_rank_le_three_ff_le_four` | For all $d \ge 1$, if $4\,\operatorname{rank}(h) \le d^2$ then $h$ is unconditionally 1D open FF for all $L$ (in particular, all qutrit $r \le 2$ interactions are FF for all $L$; all qutrit $r = 3$ interactions are FF for $L \le 4$). |
| **Superadditivity & Exact Coarse-Graining Equivalence** | `superadditivity_1d_open`, `isFF1DOpenQ_coarseBlockOp_iff`, `isFF1DPeriodicQ_coarseBlockOp_iff` | Superadditivity of 1D open witnesses under direct-sum padding; exact $k$-local $\leftrightarrow$ $2$-local blocking equivalence for both 1D open chains and 1D periodic rings. |
| **Levitzki's Theorem & No-TI-MPS Obstruction** | `trace_eq_zero_of_isNilpotent`, `isNilpotent_of_trace_pow_eq_zero`, `levitzki_complex`, `no_ti_mps_of_nil_algebra` | Full formal proof of Levitzki's theorem over $\mathbb{C}$ and consequence: if the quadratic algebra $A_h$ is nil (every homogeneous element is nilpotent, e.g. Golod–Shafarevich nil algebras), then $h$ admits **no nonzero translation-invariant finite-bond-dimension MPS** (open or periodic) of any bond dimension $D$. |

---

## 3. Exact-$\mathbb{Q}$ Computational Exploration (Not Yet Formalized in Lean 4)

Verified over exact rationals $\mathbb{Q}$ (zero floating-point rounding) on Colab via [probe/pu2_qudit_exact_probe.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_qudit_exact_probe.py):
- **Ququart ($d = 4$, rank 6) 1D open lower bound**: $L_{\min}^{1D,\mathrm{open}}(4) \ge 18$ ($3.6\times$ classical diagonal $d + 1 = 5$), with exact Hilbert series `[1, 4, 10, 19, 31, 42, 48, 52, 54, 53, 48, 39, 27, 16, 10, 6, 3, 1, 0]` (`max_den = 39`, FF at $L = 17$, frustrated at $L = 18$).
- **Qutrit ($d = 3$) 2D diagonal baselines**: 2D open diagonal cutoff $= 4$, 2D periodic diagonal cutoff $\ge 5$ (compared to 1D periodic diagonal $= 3$).

---

## 4. What Remains Open in `PU2`

To be completely transparent, the following parts of the broader `PU2` research program remain open:
1. **Explicit upper bound on $L_{\min}(3)$ (and $L_{\min}(d)$ for $d \ge 3$)**: While `qutrit_rank_le_two_ff` settles $r \le 2$ (always FF) and $r \ge 6$ is strongly overconstrained, determining the exact worst-case upper bound for qutrit interactions of intermediate rank $r \in \{3, 4, 5\}$ (and matching our lower bounds $14$ open / $11$ periodic) remains open.
2. **Decidability vs. undecidability of 1D frustration-freeness for arbitrary $d$**: By `isFF1DOpenQ_iff_finrank_quadAlg_pos` and `isFF1DOpenQ_coarseBlockOp_iff`, uniform 1D open frustration-freeness for arbitrary $d$ is equivalent to the **global nilpotency problem for finitely presented graded quadratic associative algebras over $\mathbb{C}$** (whether $\dim (A_h)_L = 0$ for some $L$), which is a major open problem in noncommutative algebra — and `no_ti_mps_of_nil_algebra` rules out using finite-bond-dimension TI-MPS witnesses whenever $A_h$ is nil without being nilpotent.

---

## 5. Lean 4 Proof Architecture (10 Modules, 100% Self-Contained)

1. **[PU2/Basic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/Basic.lean)**: Qubit many-body Hilbert space `(V → Fin 2) → ℂ`, two-site operators `applyTwoSite`, PSD energy equivalence, and lattice frustration-freeness (`IsFF1DOpen`, `IsFF2DOpen`, `IsFF1DPeriodic`, `IsFF2DPeriodic`).
2. **[PU2/SixTypes.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/SixTypes.lean)**: Complex projective line `P1`, `GL(2, ℂ)` Möbius bijections, 3-fixed-point rigidity, commutator bound, and complete 5-shape classification `classify_prodRel`.
3. **[PU2/ProductCutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/ProductCutoffs.lean)**: Exact product-state cutoffs for 1D open ($4$), 1D periodic ($3$), 2D open ($4\times 4$), and 2D periodic ($3\times 3$).
4. **[PU2/CCDJZ.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/CCDJZ.lean)**: Self-contained proof of CCDJZ Theorems 1 & 2 (`ccdjz_thm1`, `exists_monomerDimerSupport`), Bravyi (2006) Lemma 2, and 1D/2D dimer elimination.
5. **[PU2/Cutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/Cutoffs.lean)**: Combines the $d = 2$ pipeline into all 8 exact qubit cutoff & sharpness theorems (`cutoff_{1d,2d}_{open,periodic}_{upper,sharp}`).
6. **[PU2/QuditBasic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuditBasic.lean)**: Arbitrary-$d$ many-body Hilbert space `(V → Fin d) → ℂ`, PSD two-qudit operators, 1D/2D open & periodic frustration-freeness (`IsFF1DOpenQ`, `IsFF2DOpenQ`, `IsFF1DPeriodicQ`, `IsFF2DPeriodicQ`), monotonicity, 2D zero-vertical reduction, and exact diagonal cutoffs.
7. **[PU2/QuadAlg.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuadAlg.lean)**: Exact quadratic algebra duality, Golod–Shafarevich / Movassagh recurrence & unconditional FF theorems, 1D open superadditivity, and exact 1D open & periodic coarse-graining equivalences.
8. **[PU2/NoMPS.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/NoMPS.lean)**: Flag eigenvalues, trace nilpotency criterion, Levitzki's theorem over $\mathbb{C}$ (`levitzki_complex`), and the No-TI-MPS obstruction (`no_ti_mps_of_nil_algebra`).
9. **[PU2/QutritCert.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritCert.lean)**: Pure-kernel reflective verification engine (zero `native_decide`): $O(L D^2)$ list-backed graded matrix evaluator `evalGradedFast`, $O(N \cdot L)$ trimmed 3-way radix `WordTrie` (`normPoly`, `addComb`, `addWrapComb`), and deglex strong-induction Gröbner & wrap-around dual certificate soundness theorems.
10. **[PU2/QutritBounds.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritBounds.lean)** & **[PU2.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2.lean)**: Exact integer certificates and formal proofs of `qutrit_1d_open_lower_14`, `qutrit_2d_open_lower_14`, `qutrit_1d_periodic_lower_11`, `qutrit_2d_periodic_lower_11`, `qudit_1d_open_linear_lower`, and `qudit_2d_open_linear_lower`.

---

## 6. Exploration & Verification Scripts (Run on Colab)
- [probe/pu2_probe.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_probe.py)
- [probe/pu2_exhaustive_2d.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_exhaustive_2d.py)
- [probe/pu2_qudit_exact_probe.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_qudit_exact_probe.py)

---

## 7. Verification & Axiom Audit (Lean `v4.37.0` + Mathlib `v4.37.0`, Compiled on Colab)
- **Full build** `lake build PU2`: **0 errors** across all 10 modules (6,383 jobs, `exit 0`; 0 code warnings in all 5 new modules).
- **Source audit**: `grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' PU2 PU2.lean` returns **0 code occurrences** (only docstring mentions of `"zero sorry, zero native_decide"`).
- **`#print axioms` audit**: Verified strictly `[propext, Classical.choice, Quot.sound]` for all **38** core theorems across `CCDJZ`, `Cutoffs`, `QuditBasic`, `QuadAlg`, `NoMPS`, and `QutritBounds`.
