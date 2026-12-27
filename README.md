# PU2: Explicit Frustration-Freeness Cutoffs for Small Local Dimension ($d = 2, 3, 4, \dots$) & General Qudit Lattices

## Problem Statement (Open Quantum Problems `PU2`, formerly `P20`)
- **References**:
  - Naoto Shiraishi, *Undecidability of frustration-freeness in translation-invariant quantum spin systems* (`arXiv:2611.07337`, Eq. (1));
  - Chen–Chen–Duan–Ji–Zeng (CCDJZ), *No-go theorem for multipartite quantum states and applications to local Hamiltonians* (`arXiv:1004.3787`);
  - Bravyi (2006), *Efficient algorithm for a quantum analogue of 2-SAT*;
  - Movassagh et al. (2010), *Unfrustrated quantum states*; Golod–Shafarevich (1964) / Levitzki's theorem / Hilbert Nullstellensatz & Rees's theorem.
- **Question**: For translation-invariant nearest-neighbour positive-semidefinite interactions $(h_H, h_V)$ on open $L \times L$ squares (and 1D chains / periodic rings & tori) of local dimension $d$, Shiraishi proved nonconstructively that a uniform finite-size cutoff $L_{\min}(d)$ exists such that frustration-freeness at size $L_{\min}(d)$ implies frustration-freeness for all $L$. Determine explicit cutoffs for small $d$ ($d = 2, 3, 4, \dots$) and clarify the structure, scaling, and decidability of general qudit chains and lattices.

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

## 2. Qutrit ($d = 3$) Complete Rank-by-Rank Cutoff Map — Formally Verified in Lean 4

Combining Wave 1 (`QuadAlg`, `QutritBounds`, `QutritRankUpper`, `QutritNewBounds`, `LowRankProduct`) and Wave 2 (`PlateauAndPeriodic`, `UniversalDim2`, `QutritRank5`), every rank $r \in \{0, \dots, 9\}$ of a qutrit interaction $h : \mathrm{Mat}_{9 \times 9}(\mathbb{C})$ ($\dim K = 9 - r$) is characterized as follows:

| Rank $r$ | $\dim K$ | 1D Open Cutoff | 1D Periodic Cutoff | Formal Lean 4 Status |
| :---: | :---: | :---: | :---: | :--- |
| $9$ | $0$ | **$2$** | **$2$** | **Exact** (`cutoff_1d_open_dimK_zero{,_sharp}`, all $d \ge 1$) |
| $8$ | $1$ | **$3$** | **$3$** | **Exact open & periodic** (`cutoff_1d_open_dimK_le_one`, `cutoff_1d_open_dimK_one_sharp`, `cutoff_1d_periodic_dimK_one_sharp`, all $d \ge 1$) |
| $7$ | $2$ | **$4$** | **$3$** | **Exact open & periodic** (`cutoff_1d_open_dimK_le_two{,_sharp}`, `cutoff_1d_periodic_dimK_le_two{,_sharp}`, all $d \ge 1$) |
| $6$ | $3$ | **$5$** | **$4$** | **Exact open AND exact periodic** (`qutrit_rank_ge_six_cutoff_upper`, `qutrit_rank_six_cutoff_sharp`, `qutrit_rank_ge_six_1d_periodic_cutoff_upper`, `qutrit_rank_six_1d_periodic_cutoff_exact`) |
| $5$ | $4$ | **$\ge 6$** *(comp.: $= 6$)* | **$\ge 5$** *(comp.: $= 5$)* | 1D & 2D open $\ge 6$ (`qutrit_rank_five_{1d,2d}_open_lower_6`); 1D & 2D periodic $\ge 5$ + open-vs-periodic separation (`qutrit_rank_five_{1d,2d}_periodic_lower_5`); **upper-bound branches closed in Lean 4**: all $\dim G_L \le 2$ branches (`ff6_dim_le_two_branch_ff`), injective $(g_3=3)$ branch (`qutrit_dimK_four_g3_three_inj_ff`), and full non-$\mathfrak{so}_3$ $(g_3=3, g_4=3)$ closure (`qutrit_dimK_four_g3_three_non_so3_ff`) |
| $4$ | $5$ | **$\ge 8$** *(comp.: $= 8$)* | **$\ge 5$** *(comp.: $= 5$)* | 1D & 2D open $\ge 8$ (`qutrit_rank_four_{1d,2d}_open_lower_8`) |
| $3$ | $6$ | **$\ge 14$** *(comp.: $= 14$)* | **$\ge 11$** *(comp.: $= 11$)* | 1D & 2D open $\ge 14$ (`qutrit_{1d,2d}_open_lower_14`); 1D & 2D periodic $\ge 11$ + open-vs-periodic separation (`qutrit_{1d,2d}_periodic_lower_11`) |
| $\le 2$ | $\ge 7$ | **Always FF ($\forall L$)** | **Always FF ($\forall L \ge 2$)** | **Exact across all 4 geometries** via global product state (`low_rowRank_ff_all_geometries` in `LowRankProduct.lean`) |

> **Milestone**: All qutrit ranks $r \in \{0, 1, 2, 6, 7, 8, 9\}$ are now **100% solved with exact sharp cutoffs in BOTH 1D open and 1D periodic geometries**!

---

## 3. Ququart ($d = 4$) & Small-$d$ Certified Quantum Lower-Bound Records — Formally Verified in Lean 4

Using our pure-kernel sparse integer graded matrix & 4-way radix-trie Gröbner-basis engine (`QuquartCert.lean`, `QuquartBounds.lean`), we establish new certified quantum open lower bounds beating all previous Wave-1 bounds (both `QutritBounds` linear superadditivity and `QuadSuperlinear`'s $\frac{d(d+1)}{2} + 1$) at $d = 4, 5, 7$:

| Local Dim $d$ | Classical Diagonal 1D Open | Wave-1 Formal Lower Bound | **Wave-2 Formal Lower Bound (1D & 2D Open)** | Flagship Lean 4 Theorem(s) |
| :---: | :---: | :---: | :---: | :--- |
| $2$ | $3$ | $4$ *(exact)* | **$4$ *(exact)*** | `cutoff_{1d,2d}_open_{upper,sharp}` |
| $3$ | $4$ | $14$ | **$14$** | `qutrit_{1d,2d}_open_lower_14` |
| **$4$** | $5$ | $15$ | **$\ge 17$** *(pure `{-1,0,1}` rank-6 PSD, 26-elem GB)* | `ququart_1d_open_lower_17`, `ququart_2d_open_lower_17` |
| **$5$** | $6$ | $17$ | **$\ge 18$** *(beats `QutritBounds` $17$ & `VarB(5)` $16$)* | `qudit_d5_open_lower_18`, `qudit_d5_2d_open_lower_18` |
| $6$ | $7$ | $27$ | **$27$** | `qudit_{1d,2d}_open_linear_lower` |
| **$7$** | $8$ | $29$ | **$\ge 30$** *(beats `QutritBounds` $28$ & `VarB(7)` $29$)* | `qudit_d7_open_lower_30`, `qudit_d7_2d_open_lower_30` |
| $d \ge 8$ | $d + 1$ | $\frac{d(d+1)}{2} + 1$ | **$\ge \frac{d(d+1)}{2} + 1 = \Omega(d^2)$** | `qudit_{1d,2d}_open_quadratic_lower` |

---

## 4. Complete Exact Classical Diagonal 1D Periodic Hierarchy (`d = 2..12`, `d = 13 ≥ 13` & Universal Primality) — Formally Verified in Lean 4

In `ClassicalPeriodic.lean`, we resolve the classical diagonal 1D periodic cutoff $L_{\min}^{\mathrm{diag}, 1D, \mathrm{per}}(d)$ completely for every $2 \le d \le 12$, establish the next jump at $d = 13$, and prove a universal primality law for ALL $d \ge 1$:

| Local Dim $d$ | Exact $L_{\min}^{\mathrm{diag}, 1D, \mathrm{per}}(d)$ | Optimal Digraph Structure | Flagship Lean 4 Theorem(s) |
| :---: | :---: | :--- | :--- |
| $2, 3, 4$ | **$3$** | $C_2$ | `diag_1d_periodic_cutoff_d{3,4}_{upper,sharp}` |
| $5, 6$ | **$5$** | $C_2 \sqcup C_3$ | `diag_1d_periodic_cutoff_d{5,6}_{upper,sharp}` |
| **$7, 8, 9$** | **$7$** | $C_2 \sqcup (C_3 \cup C_5)$ *(chorded 5-cycle)* | `diag_1d_periodic_cutoff_d_le_9_upper`, `diag_1d_periodic_cutoff_d7_8_9_exact` |
| **$10, 11, 12$** | **$11$** | $C_2 \sqcup (C_3 \leftrightarrow C_5 \text{ via } C_7)$ *(10-vertex bridged cycle)* | `diag_1d_periodic_cutoff_d_le_12_upper`, `diag_1d_periodic_cutoff_d10_11_12_exact` |
| **$13$** | **$\ge 13$** | $C_2 \sqcup (C_3 \leftrightarrow (C_5 \cup C_7) \text{ via } C_{11})$ *(13-vertex bridged cycle)* | `diag_1d_periodic_cutoff_d13_lower_13` |
| **All $d \ge 1$** | **Always Prime** | Divisibility monotonicity ($a \mid b$) forces smallest frustrated length $M$ to satisfy `Nat.Prime M` | `diag_1d_periodic_dvd_mono`, `diag_1d_periodic_first_frustrated_prime` |

---

## 5. Arbitrary-$d$ Structural Theorems & Exact Symmetry-Sector Cutoffs — Formally Verified in Lean 4

| Category | Flagship Theorem(s) | Formal Statement (All $d \ge 1$ unless noted) |
| :--- | :--- | :--- |
| **Universal Noncommutative Macaulay & Dim-2 Plateau Theorems** | `dim_groundSpace_eq_one_succ_le_one`, `dim_groundSpace_eq_two_succ_le_two`, `dim_groundSpace_le_two_mono`, `dim_groundSpace_eq_two_plateau`, `dim_groundSpace_eq_two_two_step_plateau`, `higher_twisted_assoc_plateau{,_right}`, `two_step_twisted_assoc_plateau{,_right}` | For **every $d \ge 1$** and **$L \ge 2$**: (i) $\dim G_L = 1 \implies \dim G_{L+1} \le 1$; (ii) **Noncommutative Macaulay at dim 2**: $\dim G_L = 2 \implies \dim G_{L+1} \le 2$ (hence $\dim G_L \le 2$ is non-increasing for all $M \ge L$); (iii) **Universal 2-step dim-2 plateau**: $\dim G_L = 2 \land \dim G_{L+2} \ge 1 \implies \forall M, \mathrm{IsFF1DOpenQ}\, h\, M$ (eliminating the `dim G_{L+1} = 2` plateau hypothesis!). |
| **Decoupled Zariski Plateau, Asymmetric CK & Product-State Engines** | `exists_common_surj_inj`, `zariski_two_step_plateau{,_right}`, `ckL3_and_injR3_imp_ff`, `injL3_and_ckR3_imp_ff`, `two_sided_dim2_intersection_imp_prodState`, `period2_prodState_imp_ff`, `qubit_subspace_dimK_ge_three_imp_prodState` | For **every $d \ge 1$**: Zariski decoupling of surjectivity at $L-1$ and injectivity at $L$ over $\mathbb{C}$; universal asymmetric common-kernel reduction (`W_L ≤ G_3` of dim $\le 2$ + right injective element + FF at $L=5 \implies$ FF $\forall M$); universal two-sided dim-2 intersection theorem ($\dim G_L = 3, \dim G_{L+1} \ge 3$ + two-sided dim-2 slice subspaces $\implies \exists u \ne 0, u \otimes u \in K$); universal period-2 product-state theorem; universal 2D qubit-subspace theorem ($\dim(K \cap (S \otimes S)) \ge 3$ for $\dim S = 2 \implies \exists u \ne 0, u \otimes u \in K$). |
| **Superlinear $\Omega(d^2)$ Quantum Lower Bounds** | `qudit_1d_open_quadratic_lower`, `qudit_2d_open_quadratic_lower` | For **every $d \ge 1$**, **$L_{\min}^{1D,\mathrm{open}}(d), L_{\min}^{2D,\mathrm{open}}(d) \ge \frac{d(d+1)}{2} + 1 = \Omega(d^2)$** via the explicit purely binomial PSD interaction `quadSuperlinearOp d`. |
| **Complete Exact Bosonic (Exchange-Symmetric) Cutoffs (All 4 Geometries)** | `sym_1d_open_cutoff_exact`, `sym_1d_periodic_cutoff_exact`, `sym_2d_open_cutoff_exact`, `sym_2d_periodic_cutoff_exact` | For **every $d \ge 1$** and **every** exchange-symmetric interaction ($\ker h \subseteq \mathrm{Sym}^2(\mathbb{C}^d)$): **1D open $= d + 1$**, **1D periodic $= d + 1$** ($d \ge 2$), **2D open $= \lceil\sqrt{d + 1}\rceil$**, **2D periodic $= \lceil\sqrt{d + 1}\rceil$**. |
| **Complete Exact Fermionic (Antisymmetric) Cutoffs (All 4 Geometries)** | `antisym_1d_open_cutoff_exact`, `antisym_1d_periodic_cutoff_exact`, `antisym_2d_open_cutoff_exact`, `antisym_2d_periodic_cutoff_exact` | For **every $d \ge 1$** and **every** antisymmetric interaction ($\ker h \subseteq \Lambda^2(\mathbb{C}^d)$): exact cutoffs **1D open $= d + 1$**, **1D periodic $= d + 1$**, **2D open $= \lceil\sqrt{d + 1}\rceil$**, **2D periodic $= \lceil\sqrt{d + 1}\rceil$**. |
| **Universal Low-Rank Product-State Theorem (Arbitrary Non-Symmetric $h$)** | `exists_prodState_of_symRank_lt`, `low_rank_ff_all_geometries`, `low_rowRank_ff_all_geometries`, `low_rank_2d_anisotropic_ff`, `low_rank_product_sharp` | For **every $d \ge 1$**, if $\dim_{\mathbb{C}} V_2(h) < d$ (in particular, $\operatorname{rank}(h) < d$), then $\exists u \ne 0$ with $\|u\rangle \otimes \|u\rangle \in \ker h$, yielding FF at **every size across all 4 geometries**. For anisotropic 2D pairs with $\operatorname{rank}(h_H) + \operatorname{rank}(h_V) < d$, a common product ground state exists for all 2D grids. Sharp at $\operatorname{rank}(h) = d$. |
| **Exact TI-MPS Characterization** | `ti_mps_iff_exists_nontrivial_simple_rep`, `levitzki_complex`, `no_ti_mps_of_nil_algebra` | For **every $d$ and every $h$**, a nonzero finite-bond-dimension TI-MPS ground state exists simultaneously for all open chains **iff** $A_h$ admits a finite-dimensional representation with a nonzero simple subquotient. |
| **Algebraic Duality, Golod–Shafarevich, Superadditivity & Coarse-Graining** | `finrank_groundSpace1DOpenQ_eq_finrank_quadAlg`, `golod_shafarevich_1d_open_ff`, `superadditivity_1d_open`, `qudit_{1d,2d}_open_linear_lower`, `isFF1D{Open,Periodic}Q_coarseBlockOp_iff` | Exact duality $\dim \mathcal{G}_L^{\mathrm{open}}(h) = \dim (A_h)_L$; Golod–Shafarevich ($4\operatorname{rank}(h) \le d^2 \implies$ 1D open FF $\forall L$); direct-sum superadditivity; exact $k$-local $\leftrightarrow$ $2$-local blocking equivalences. |

---

## 6. Exact-$\mathbb{Q}$ & Multi-Prime Computational Results (Not Yet Formalized in Lean 4)

All computations below were executed remotely on Google Colab CPU VMs:

- **Ququart ($d = 4$, rank $5$) 1D open lower bound $L_{\min}^{1D,\mathrm{open}}(4) \ge 20$** (verified over exact $\mathbb{Q}$ in [probe/route_b_compiler.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_b_compiler.py)): exact Hilbert series `[1, 4, 11, 24, 47, 80, 116, 141, 156, 163, 160, 149, 127, 94, 58, 33, 18, 10, 4, 1, 0]` at the Golod–Shafarevich threshold $r = 5$ (compared to our Lean-certified pure `{-1, 0, 1}` rank-6 witness `hQuquartOpen` at $L = 17$ with `max_dim = 57`).
- **100% Exhaustive $\mathbb{F}_2$ Qutrit Rank-5 Mechanism Audit** (all $[9, 5]_2 = 3{,}309{,}747$ subspaces):
  - Branch 3 ($g_3 = 3, g_4 \ge 3$): `g_4 ≥ 4` occurred **0 times**; **52,752 / 52,752 (100.00%)** satisfy our proved `zariski_two_step_plateau` / `_right` criterion at $L = 3$.
  - Branch 4 ($g_3 \ge 4$): **100.00%** of all 30,590 surviving rank-5 subspaces over $\overline{\mathbb{F}_2}$ are covered by our proved mechanisms in `UniversalDim2.lean` + `QutritRank5.lean` (the single $\mathbb{F}_2$ miss orbit `[1, 450, 4, 72, 16]` has invertible $L_z, R_z$ over $\mathrm{GF}(8)$).
  - $\mathfrak{so}_3 \cdot V + \mathbb{C} S$ Jordan-form survey over $\mathbb{C}$ and $\mathbb{F}_7$: zero genuine $\mathfrak{so}_3$ $(g_3 = 3, g_4 = 3)$ counterexamples found (the single nilpotent $V = J_3(0)$ hit `[1, 3, 4, 3, 3, 3]` has $\operatorname{rk}(c_{\mathrm{First}}) = 3, \dim W_R = 2$, already covered by `injL3_and_ckR3_imp_ff`).
- **Unrestricted Multi-Prime Parallel-Tempering SA on $\operatorname{Gr}(3, 9)(\mathbb{F}_p)$**: over 17,000+ hits of `L = 14` open and 790+ hits of `L = 11` periodic across $p \in \{13, 29, 61, 101\}$ and 18-prime sweeps, with sharp algebraic gaps (`0` hits at `L = 13` open, `0` at `L = 10` periodic, and `0` finite deaths $> 14$ open or $> 11$ periodic).
- **Exhaustive 2D Classical Diagonal Qutrit Census**: across all $512 \times 512$ diagonal pairs $(h_H, h_V)$ on square lattices, the exact maximum finite 2D open cutoff is $4$.

---

## 7. What Remains Open in `PU2`

1. **Completing the formal 1D upper bound for qutrit ($d = 3$) intermediate ranks $r \in \{3, 4, 5\}$** (conjectured exact open cutoffs $14, 8, 6$):
   - For **$r = 5$ ($\dim K = 4$)**: all $\dim G_L \le 2$ branches and the non-$\mathfrak{so}_3$ $(g_3 = 3, g_4 = 3)$ branch are formally proved; closing the remaining pieces requires formalizing (a) non-existence of $\mathfrak{so}_3$ singular multiplication at $(g_3 = 3, g_4 = 3)$ (eliminating $g_4 \ge 4$ when $g_3 = 3$ via Macaulay/rank-3 stratification) and (b) the $g_3 \ge 4$ branch over $\mathbb{C}$.
   - For **$r \in \{3, 4\}$ ($\dim K \in \{5, 6\}$)**: requires higher-dimensional plateau/Macaulay theorems beyond $\dim G_L \le 2$ and cubic-curve / point-scheme stratification of non-singular $3 \times 3$ matrix spaces.
2. **2D anisotropic qutrit cutoff upper & lower bounds**: our formally verified 2D qutrit lower bounds are $14 \times 14$ (open) and $11 \times 11$ (periodic); proving any finite explicit 2D upper bound for $d = 3$ remains open.
3. **Asymptotic growth and decidability of 1D frustration-freeness for arbitrary $d$**: we proved $L_{\min}^{1D,\mathrm{open}}(d) = \Omega(d^2)$ (`QuadSuperlinear.lean`), while exact Bosonic/Fermionic sectors are $\Theta(d)$ (1D) and $\Theta(\sqrt{d})$ (2D). Whether general 1D quantum cutoffs grow polynomially, exponentially, or uncomputably — equivalent to the **global nilpotency problem for finitely presented graded quadratic associative algebras over $\mathbb{C}$** — remains a major open problem in noncommutative algebra.

---

## 8. Lean 4 Proof Architecture (23 Modules + Root `PU2.lean`, 34,013 Lines, 100% Self-Contained)

### Wave 1 (18 Files, 25,040 Lines)
1. **[PU2/Basic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/Basic.lean)** (298 lines): Qubit many-body Hilbert space, two-site operators, PSD energy equivalence, and 1D/2D open & periodic frustration-freeness.
2. **[PU2/SixTypes.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/SixTypes.lean)** (1,033 lines): Complex projective line `P1`, `GL(2, ℂ)` Möbius bijections, 3-fixed-point rigidity, and complete 5-shape classification.
3. **[PU2/ProductCutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/ProductCutoffs.lean)** (1,152 lines): Exact qubit product-state cutoffs across all 4 geometries.
4. **[PU2/CCDJZ.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/CCDJZ.lean)** (2,271 lines): Self-contained proof of CCDJZ Theorems 1 & 2, Bravyi (2006) Lemma 2, and 1D/2D dimer elimination.
5. **[PU2/Cutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/Cutoffs.lean)** (715 lines): All 8 exact qubit ($d = 2$) cutoff & sharpness theorems across all 4 geometries.
6. **[PU2/QuditBasic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuditBasic.lean)** (844 lines): Arbitrary-$d$ Hilbert space, PSD interactions, 1D/2D open & periodic FF, monotonicity, and exact diagonal baselines.
7. **[PU2/QuadAlg.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuadAlg.lean)** (2,010 lines): Quadratic algebra duality, Golod–Shafarevich / Movassagh bounds, superadditivity, and exact $k$-local $\leftrightarrow$ $2$-local blocking equivalences.
8. **[PU2/NoMPS.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/NoMPS.lean)** (718 lines): Trace nilpotency criterion, Levitzki's theorem over $\mathbb{C}$, and No-TI-MPS obstruction for nil algebras.
9. **[PU2/QutritCert.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritCert.lean)** (1,195 lines): Pure-kernel reflective verification engine (`evalGradedFast`, 3-way radix `WordTrie`, deglex Gröbner & wrap-around dual soundness).
10. **[PU2/QutritBounds.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritBounds.lean)** (1,960 lines): Formal proofs of `qutrit_{1d,2d}_open_lower_14`, `qutrit_{1d,2d}_periodic_lower_11`, and `qudit_{1d,2d}_open_linear_lower`.
11. **[PU2/QutritRankUpper.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritRankUpper.lean)** (6,660 lines): Universal dim-1 & twisted-associative plateau theorems, exact arbitrary-$d$ cutoffs for $\dim K \in \{0, 1, 2\}$, singular $3 \times 3$ matrix space classification over $\mathbb{C}$, and exact qutrit rank $r \ge 6$ 1D open cutoff $= 5$.
12. **[PU2/QutritNewBounds.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritNewBounds.lean)** (1,529 lines): Pure-kernel certified rank-stratified qutrit lower bounds ($r = 6$ per $\ge 4$, $r = 5$ open $\ge 6$ & per $\ge 5$, $r = 4$ open $\ge 8$).
13. **[PU2/QuadSuperlinear.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuadSuperlinear.lean)** (975 lines): Explicit binomial PSD family `quadSuperlinearOp d` proving $L_{\min}^{1D,\mathrm{open}}(d), L_{\min}^{2D,\mathrm{open}}(d) \ge \frac{d(d+1)}{2} + 1 = \Omega(d^2)$ for every $d \ge 1$.
14. **[PU2/SymAntisymCutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/SymAntisymCutoffs.lean)** (1,362 lines): Exact TI-MPS iff characterization, normal-element nilpotency bound, classical 1D periodic jump at $d = 5$, and `fermionOp`/`bosonNilOp` sharpness witnesses.
15. **[PU2/BosonicUpper.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/BosonicUpper.lean)** (1,580 lines): Unconditional arbitrary-$d$ exact cutoffs for all exchange-symmetric (bosonic) interactions across all 4 geometries.
16. **[PU2/FermionicAllGeom.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/FermionicAllGeom.lean)** (357 lines): Unconditional arbitrary-$d$ exact cutoffs for all antisymmetric (fermionic) interactions across all 4 geometries.
17. **[PU2/LowRankProduct.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/LowRankProduct.lean)** (368 lines): Universal low-rank product-state theorem ($\dim V_2(h) < d$ or $\operatorname{rank}(h) < d$), anisotropic 2D universality, and exact sharpness at $\operatorname{rank}(h) = d$.

### Wave 2 (6 New Modules + Updated Root `PU2.lean`, +8,973 Lines)
18. **[PU2/PlateauAndPeriodic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/PlateauAndPeriodic.lean)** (1,712 lines): Higher twisted-associative plateaus, universal dim-2 plateau theorem, exact $\dim K = 1$ periodic sharpness, and **exact qutrit rank-$6$ 1D periodic cutoff $= 4$** (`qutrit_rank_six_1d_periodic_cutoff_exact`).
19. **[PU2/UniversalDim2.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/UniversalDim2.lean)** (1,668 lines): Universal 2-step twisted-associative plateau, **Noncommutative Macaulay at dim 2** (`dim_groundSpace_eq_two_succ_le_two`), universal 2-step dim-2 plateau (`dim_groundSpace_eq_two_two_step_plateau`), `ff6_dim_le_two_branch_ff`, and `qutrit_dimK_four_g3_three_inj_ff`.
20. **[PU2/QutritRank5.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritRank5.lean)** (1,727 lines): Decoupled Zariski 2-step plateau over `Polynomial ℂ`, universal asymmetric common-kernel reduction (`ckL3_and_injR3_imp_ff`, `injL3_and_ckR3_imp_ff`), universal two-sided dim-2 intersection theorem, period-2 product-state theorem, universal qubit-subspace theorem, and unified non-$\mathfrak{so}_3$ rank-5 $(g_3=3, g_4=3)$ closure.
21. **[PU2/ClassicalPeriodic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/ClassicalPeriodic.lean)** (1,730 lines): General closed-walk algebra, **Universal Divisibility & Primality Theorem** (`diag_1d_periodic_first_frustrated_prime`), **exact classical diagonal 1D periodic cutoffs for all $d = 2..12$** ($d \in \{2,3,4\} \mapsto 3$, $\{5,6\} \mapsto 5$, $\{7,8,9\} \mapsto 7$, $\{10,11,12\} \mapsto 11$), and bridged-cycle jump at $d = 13$ ($\ge 13$).
22. **[PU2/QuquartCert.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuquartCert.lean)** (843 lines): Pure-kernel sparse integer graded matrix engine (`SparseRow`, `SparseMat`, `checkBondRel4`, `evalSparseGraded_bond_rel_zero`) and 4-way radix-trie NC Gröbner-basis engine (`WordTrie4`, `satisfiesPoly4_of_cert`, `state_eq_zero_of_gb_and_basis4`).
23. **[PU2/QuquartBounds.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuquartBounds.lean)** (1,287 lines) & **[PU2.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2.lean)** (19 lines): Certified pure `{-1, 0, 1}` rank-6 ququart witness `hQuquartOpen` proving **`L_min^{1D,2D,open}(4) ≥ 17`**, plus superadditivity records **`L_min^{1D,2D,open}(5) ≥ 18`** and **`L_min^{1D,2D,open}(7) ≥ 30`**.

---

## 9. Verification & Axiom Audit (Lean `v4.37.0` + Mathlib `v4.37.0`, Compiled on Colab)
- **Byte-for-byte parity**: All **24** local `.lean` files verified identical by SHA256 against the Colab build tree (`mismatches = 0`).
- **Full build** `lake build PU2`: **0 errors** across all 24 files (**7,371 jobs**, `exit 0`; **0 code warnings** across all 6 new Wave-2 modules).
- **Source audit**: Zero non-comment occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` across all 24 `.lean` files (34,013 lines).
- **`#print axioms` audit**: All **52** Wave-2 flagship theorems audited simultaneously via `import PU2` — **52/52 clean**, depending strictly on `[propext, Classical.choice, Quot.sound]` (`0` non-standard axioms). Combined with Wave 1's 91 audited theorems, **143** distinct exported theorems are verified axiom-clean with zero `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`.
