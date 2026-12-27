# PU2: Explicit Frustration-Freeness Cutoffs for Small Local Dimension ($d = 2, 3, \dots$) & General Qudit Lattices

## Problem Statement (Open Quantum Problems `PU2`, formerly `P20`)
- **References**:
  - Naoto Shiraishi, *Undecidability of frustration-freeness in translation-invariant quantum spin systems* (`arXiv:2611.07337`, Eq. (1));
  - Chen–Chen–Duan–Ji–Zeng (CCDJZ), *No-go theorem for multipartite quantum states and applications to local Hamiltonians* (`arXiv:1004.3787`);
  - Bravyi (2006), *Efficient algorithm for a quantum analogue of 2-SAT*;
  - Movassagh et al. (2010), *Unfrustrated quantum states*; Golod–Shafarevich (1964) / Levitzki's theorem / Hilbert Nullstellensatz & Rees's theorem.
- **Question**: For translation-invariant nearest-neighbour positive-semidefinite interactions $(h_H, h_V)$ on open $L \times L$ squares (and 1D chains / periodic rings & tori) of local dimension $d$, Shiraishi proved nonconstructively that a uniform finite-size cutoff $L_{\min}(d)$ exists such that frustration-freeness at size $L_{\min}(d)$ implies frustration-freeness for all $L$. Determine explicit cutoffs for small $d$ ($d = 2, 3, \dots$) and clarify the structure, scaling, and decidability of general qudit chains and lattices.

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

Combining **Route A** (`QutritRankUpper.lean`, `QutritNewBounds.lean`), **Route B** (`LowRankProduct.lean`), and Phase 1 (`QuadAlg.lean`, `QutritBounds.lean`), every rank $r \in \{0, \dots, 9\}$ of a qutrit interaction $h : \mathrm{Mat}_{9 \times 9}(\mathbb{C})$ ($\dim K = 9 - r$) is characterized as follows:

| Rank $r$ | $\dim K$ | 1D Open Cutoff | 1D Periodic Cutoff | Formal Lean 4 Status |
| :---: | :---: | :---: | :---: | :--- |
| $9$ | $0$ | **$2$** | **$2$** | Exact (`cutoff_1d_open_dimK_zero`, `cutoff_1d_open_dimK_zero_sharp`, all $d \ge 1$) |
| $8$ | $1$ | **$3$** | **$3$** | Exact open (`cutoff_1d_open_dimK_le_one`, `cutoff_1d_open_dimK_one_sharp`, all $d \ge 1$); periodic upper $\le 3$ via $\dim K \le 2$ |
| $7$ | $2$ | **$4$** | **$3$** | Exact open & periodic (`cutoff_1d_open_dimK_le_two{,_sharp}`, `cutoff_1d_periodic_dimK_le_two{,_sharp}`, all $d \ge 1$) |
| $6$ | $3$ | **$5$** | **$\ge 4$** *(comp.: $= 4$)* | Exact open (`qutrit_rank_ge_six_cutoff_upper`, `qutrit_rank_six_cutoff_sharp`); 1D & 2D periodic $\ge 4$ (`qutrit_rank_six_{1d,2d}_periodic_lower_4`, strict separation from $r = 7$) |
| $5$ | $4$ | **$\ge 6$** *(comp.: $= 6$)* | **$\ge 5$** *(comp.: $= 5$)* | 1D & 2D open $\ge 6$ (`qutrit_rank_five_{1d,2d}_open_lower_6`); 1D & 2D periodic $\ge 5$ + open-vs-periodic separation (`qutrit_rank_five_{1d,2d}_periodic_lower_5`, open FF $\forall L$, periodic frustrated at $L = 5$) |
| $4$ | $5$ | **$\ge 8$** *(comp.: $= 8$)* | **$\ge 5$** *(comp.: $= 5$)* | 1D & 2D open $\ge 8$ (`qutrit_rank_four_{1d,2d}_open_lower_8`) |
| $3$ | $6$ | **$\ge 14$** *(comp.: $= 14$)* | **$\ge 11$** *(comp.: $= 11$)* | 1D & 2D open $\ge 14$ (`qutrit_{1d,2d}_open_lower_14`); 1D & 2D periodic $\ge 11$ + open-vs-periodic separation (`qutrit_{1d,2d}_periodic_lower_11`) |
| $\le 2$ | $\ge 7$ | **Always FF ($\forall L$)** | **Always FF ($\forall L \ge 2$)** | Exact across **all 4 geometries** via global product state (`low_rowRank_ff_all_geometries` in `LowRankProduct.lean`, upgrading Golod–Shafarevich `qutrit_rank_le_two_ff` from 1D open to all 4 geometries) |

---

## 3. Arbitrary-$d$ Structural Theorems & Exact Symmetry-Sector Cutoffs — Formally Verified in Lean 4

| Category | Flagship Theorem(s) | Formal Statement (All $d \ge 1$ unless noted) |
| :--- | :--- | :--- |
| **Superlinear $\Omega(d^2)$ Quantum Lower Bounds** | `qudit_1d_open_quadratic_lower`, `qudit_2d_open_quadratic_lower` | For **every $d \ge 1$**, **$L_{\min}^{1D,\mathrm{open}}(d), L_{\min}^{2D,\mathrm{open}}(d) \ge \frac{d(d+1)}{2} + 1 = \Omega(d^2)$** via the explicit purely binomial PSD interaction `quadSuperlinearOp d` ($x_0^2 = 0$, $x_i x_j = x_{i+1}^2$ for $i < j$), proved FF at $\frac{d(d+1)}{2}$ via Lehmer-state automaton and frustrated at $\frac{d(d+1)}{2} + 1$ via associativity cascade + base-$d$ `lexWeight` induction. |
| **Complete Exact Bosonic (Exchange-Symmetric) Cutoffs (All 4 Geometries)** | `sym_1d_open_cutoff_exact`, `sym_1d_periodic_cutoff_exact`, `sym_2d_open_cutoff_exact`, `sym_2d_periodic_cutoff_exact` | For **every $d \ge 1$** and **every** exchange-symmetric interaction ($\ker h \subseteq \mathrm{Sym}^2(\mathbb{C}^d)$), the exact cutoffs across all 4 geometries are: **1D open $= d + 1$**, **1D periodic $= d + 1$** ($d \ge 2$), **2D open $= \lceil\sqrt{d + 1}\rceil$** ($L^2 \ge d + 1$), and **2D periodic $= \lceil\sqrt{d + 1}\rceil$** ($L \ge 2, L^2 \ge d + 1$). Proved unconditionally via Hilbert's Nullstellensatz + Rees's theorem + associated-prime avoidance + exact graded Koszul Hilbert-series induction + 2D snake Hamiltonian-path lifting, with sharpness witnessed by `bosonNilOp d ⪰ 0`. |
| **Complete Exact Fermionic (Antisymmetric) Cutoffs (All 4 Geometries)** | `antisym_1d_open_cutoff_exact`, `antisym_1d_periodic_cutoff_exact`, `antisym_2d_open_cutoff_exact`, `antisym_2d_periodic_cutoff_exact` | For **every $d \ge 1$** and **every** antisymmetric interaction ($\ker h \subseteq \Lambda^2(\mathbb{C}^d)$), **no** interaction is FF at or above the exact thresholds: **1D open $= d + 1$**, **1D periodic $= d + 1$**, **2D open $= \lceil\sqrt{d + 1}\rceil$**, and **2D periodic $= \lceil\sqrt{d + 1}\rceil$**. Sharpness across all 4 geometries is witnessed by `fermionOp d ⪰ 0` and universal Slater determinant states `slaterStateV`. |
| **Universal Low-Rank Product-State Theorem (Arbitrary Non-Symmetric $h$)** | `exists_prodState_of_symRank_lt`, `low_rank_ff_all_geometries`, `low_rowRank_ff_all_geometries`, `low_rank_2d_anisotropic_ff`, `low_rank_product_sharp` | For **every $d \ge 1$** and **every** arbitrary (non-symmetric) $h$, if $\dim_{\mathbb{C}} V_2(h) < d$ (in particular, if $\operatorname{rank}(h) < d$), then $\exists u \ne 0$ with $\|u\rangle \otimes \|u\rangle \in \ker h$, so $h$ is FF at **every size across all 4 geometries**. For anisotropic 2D pairs $(h_H, h_V)$ with $\operatorname{rank}(h_H) + \operatorname{rank}(h_V) < d$, a common product ground state exists for all 2D open & periodic grids. Exactly sharp at $\operatorname{rank}(h) = d$ (`diagSameOp d ⪰ 0`). |
| **Exact TI-MPS Characterization** | `no_ti_mps_of_no_nontrivial_simple_rep`, `exists_ti_mps_of_nontrivial_simple_rep`, `ti_mps_iff_exists_nontrivial_simple_rep`, `levitzki_complex`, `no_ti_mps_of_nil_algebra` | For **every $d$ and every $h$**, $h$ admits a nonzero finite-bond-dimension translation-invariant MPS ground state (simultaneously for all open chains) **if and only if** the quadratic algebra $A_h$ admits a finite-dimensional representation with a nonzero simple (irreducible) subquotient — generalizing Levitzki's no-TI-MPS obstruction even to non-nil infinite algebras such as generic 3D Sklyanin algebras $S(a, b, c)$. |
| **Universal Plateau & Singular-Matrix Classification Theorems** | `dim_groundSpace_eq_one_plateau`, `twisted_assoc_plateau`, `twisted_assoc_plateau_right`, `singular_mat3_space_classification`, `normal_nilpotent_step_bound` | Universal $\dim G_L = 1$ plateau theorem (all $d \ge 1, L \ge 2$); twisted-associative plateau theorem (all $d \ge 1$); complete classification of singular $3 \times 3$ matrix spaces over $\mathbb{C}$ (compression spaces or $\mathfrak{so}_3(\mathbb{C})$); normal nilpotent element step bound ($x_z^2 = 0$ + normality adds at most $+1$ to cutoff). |
| **Classical Diagonal Baselines & Non-Monotonicity** | `diag_1d_open_cutoff_upper`, `diag_1d_open_cutoff_sharp`, `diag_1d_periodic_cutoff_d3_{upper,sharp}`, `diag_1d_periodic_d5_jump` | Classical diagonal 1D open cutoff $= d + 1$ ($\forall d \ge 1$); 1D periodic diagonal cutoff $= 3$ at $d = 3$; explicit jump / non-monotonicity at $d = 5$ (disjoint $2$-cycle $\sqcup$ $3$-cycle: FF at $L = 2, 3, 4$, frustrated at $L = 5$, FF at $L = 6$). |
| **Algebraic Duality, Golod–Shafarevich, Superadditivity & Coarse-Graining** | `finrank_groundSpace1DOpenQ_eq_finrank_quadAlg`, `golod_shafarevich_1d_open_ff`, `superadditivity_1d_open`, `qudit_{1d,2d}_open_linear_lower`, `isFF1D{Open,Periodic}Q_coarseBlockOp_iff` | Exact duality $\dim \mathcal{G}_L^{\mathrm{open}}(h) = \dim (A_h)_L$; Golod–Shafarevich ($4\operatorname{rank}(h) \le d^2 \implies$ 1D open FF $\forall L$); direct-sum superadditivity & linear lower bound $\ge 13\lfloor d/3\rfloor + \dots$ (dominates $\Omega(d^2)$ for small $d \le 8$); exact $k$-local $\leftrightarrow$ $2$-local blocking equivalences. |

---

## 4. Exact-$\mathbb{Q}$ & Multi-Prime Computational Results (Not Yet Formalized in Lean 4)

All computations below were executed remotely on Google Colab CPU VMs:

- **Ququart ($d = 4$, rank $5$) 1D open lower bound $L_{\min}^{1D,\mathrm{open}}(4) \ge 20$** (verified over exact rationals $\mathbb{Q}$ in [probe/route_b_compiler.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_b_compiler.py), beating our previous rank-6 witness $L = 18$ in [probe/pu2_qudit_exact_probe.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_qudit_exact_probe.py)): exact Hilbert series `[1, 4, 11, 24, 47, 80, 116, 141, 156, 163, 160, 149, 127, 94, 58, 33, 18, 10, 4, 1, 0]` at the Golod–Shafarevich threshold $r = \lfloor 4^2 / 4 \rfloor + 1 = 5$. Also verified over exact $\mathbb{Q}$: palindromic $d = 4, r = 6$ deformation of `VarB(4)` reaching $L = 14$ (`hs = [1, 4, 10, 18, 27, 35, 40, 40, 35, 27, 18, 10, 4, 1, 0]`), `VarB(d)` exact $q$-factorial Hilbert series $\prod_{k=0}^{d-1} (1 + t + \dots + t^{k+1})$ for $d = 2..6$, and 3D Sklyanin $S(1, 2, 5)$ Hilbert series $\binom{L+2}{2}$ for $L = 0..10$.
- **100% Exhaustive $\mathbb{F}_2$ Qutrit ($d = 3$) Census** ([probe/route_a_rank_census.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_rank_census.py), [probe/route_a_cert_gen_and_2d.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_cert_gen_and_2d.py)):
  - Open cutoffs across every rank over $\mathbb{F}_2$: $r=9 \to 2$, $r=8 \to 3$, $r=7 \to 4$, $r=6 \to 5$, $r=5 \to 6$ (3.3M subspaces), $r=4 \to 8$ (3.3M subspaces), $r=3 \to 9$ (788k subspaces).
  - Periodic rank-6 census (all 788,035 subspaces): exact max periodic death $= 4$ (`L=4: 512, L=5: 0, L=6: 0`).
  - Plateau statistics across >4.5M finite-death algebras ($d = 3, 4, 5$): zero finite-death plateaus at dimensions $1, 2, 3$ (`p1 = p2 = p3 = 0`), while `p4 > 0`.
- **Unrestricted Multi-Prime Parallel-Tempering SA & 2D Moduli Search on $\operatorname{Gr}(3, 9)(\mathbb{F}_p)$** ([probe/route_a_pt_and_witnesses.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_pt_and_witnesses.py), [probe/route_a_stratum_flow_v2.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_stratum_flow_v2.py)–`v5.py`): over 17,000+ hits of `L = 14` open and 790+ hits of `L = 11` periodic across $p \in \{13, 29, 61, 101\}$ and 18-prime sweeps, with sharp algebraic gaps (`0` hits at `L = 13` open, `0` at `L = 10` periodic, and `0` finite deaths $> 14$ open or $> 11$ periodic), strongly supporting sharpness of $L_{\min}^{1D,\mathrm{open}}(3) = 14$ and $L_{\min}^{1D,\mathrm{per}}(3) = 11$.
- **Exhaustive 2D Classical Diagonal Qutrit Census** ([probe/route_a_stratum_flow_v4.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_stratum_flow_v4.py)): across all $512 \times 512$ diagonal pairs $(h_H, h_V)$ on square lattices, the exact maximum finite 2D open cutoff is $4$.

---

## 5. What Remains Open in `PU2`

1. **Formal 1D upper bounds for qutrit ($d = 3$) intermediate ranks $r \in \{3, 4, 5\}$** (conjectured exact open cutoffs $14, 8, 6$) and **rank-$6$ periodic upper bound ($= 4$)**: closing $\dim K \in \{4, 5, 6\}$ requires handling non-singular $3 \times 3$ matrix spaces (cubic-curve / point-scheme stratification and plateau theorems for $\dim G_L \ge 3$).
2. **2D anisotropic qutrit cutoff upper & lower bounds**: our formally verified 2D qutrit lower bounds are $14 \times 14$ (open) and $11 \times 11$ (periodic); closing the gap to/beyond Wakaura's numerical $17 \times 17$ anisotropic 2D candidate and proving a finite 2D upper bound at $d = 3$ remain open.
3. **Asymptotic growth and decidability of 1D frustration-freeness for arbitrary $d$**: we proved $L_{\min}^{1D,\mathrm{open}}(d) = \Omega(d^2)$ (`QuadSuperlinear.lean`), while exact Bosonic/Fermionic sectors are $\Theta(d)$ (1D) and $\Theta(\sqrt{d})$ (2D). Whether general 1D quantum cutoffs grow polynomially, exponentially, or uncomputably — equivalent to the **global nilpotency problem for finitely presented graded quadratic associative algebras over $\mathbb{C}$** — remains a major open problem in noncommutative algebra.

---

## 6. Lean 4 Proof Architecture (17 Modules + Root `PU2.lean`, 25,040 Lines, 100% Self-Contained)

### Phase 1: Qubits ($d = 2$), Algebraic Foundations & Qutrit Certified Lower Bounds
1. **[PU2/Basic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/Basic.lean)** (298 lines): Qubit many-body Hilbert space, two-site operators, PSD energy equivalence, and 1D/2D open & periodic frustration-freeness.
2. **[PU2/SixTypes.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/SixTypes.lean)** (1,033 lines): Complex projective line `P1`, `GL(2, ℂ)` Möbius bijections, 3-fixed-point rigidity, and complete 5-shape classification.
3. **[PU2/ProductCutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/ProductCutoffs.lean)** (1,152 lines): Exact qubit product-state cutoffs for 1D open ($4$), 1D periodic ($3$), 2D open ($4\times 4$), and 2D periodic ($3\times 3$).
4. **[PU2/CCDJZ.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/CCDJZ.lean)** (2,271 lines): Self-contained proof of CCDJZ Theorems 1 & 2, Bravyi (2006) Lemma 2, and 1D/2D dimer elimination.
5. **[PU2/Cutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/Cutoffs.lean)** (715 lines): All 8 exact qubit ($d = 2$) cutoff & sharpness theorems across all 4 geometries.
6. **[PU2/QuditBasic.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuditBasic.lean)** (844 lines): Arbitrary-$d$ Hilbert space, PSD interactions, 1D/2D open & periodic FF, monotonicity, and exact diagonal baselines.
7. **[PU2/QuadAlg.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuadAlg.lean)** (2,010 lines): Quadratic algebra duality, Golod–Shafarevich / Movassagh bounds, superadditivity, and exact $k$-local $\leftrightarrow$ $2$-local blocking equivalences.
8. **[PU2/NoMPS.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/NoMPS.lean)** (718 lines): Trace nilpotency criterion, Levitzki's theorem over $\mathbb{C}$, and No-TI-MPS obstruction for nil algebras.
9. **[PU2/QutritCert.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritCert.lean)** (1,195 lines): Pure-kernel reflective verification engine (`evalGradedFast`, 3-way radix `WordTrie`, deglex Gröbner & wrap-around dual soundness).
10. **[PU2/QutritBounds.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritBounds.lean)** (1,960 lines): Formal proofs of `qutrit_{1d,2d}_open_lower_14`, `qutrit_{1d,2d}_periodic_lower_11`, and `qudit_{1d,2d}_open_linear_lower`.

### Route A: Qutrit ($d = 3$) Rank-Stratified Upper Bounds & Lower Bounds
11. **[PU2/QutritRankUpper.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritRankUpper.lean)** (6,660 lines): Universal dim-1 & twisted-associative plateau theorems, exact arbitrary-$d$ cutoffs for $\dim K \in \{0, 1, 2\}$, singular $3 \times 3$ matrix space classification over $\mathbb{C}$, and exact qutrit rank $r \ge 6$ ($\dim K \le 3$) 1D open cutoff $= 5$.
12. **[PU2/QutritNewBounds.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QutritNewBounds.lean)** (1,529 lines): Pure-kernel certified rank-stratified qutrit lower bounds: rank-6 1D & 2D periodic $\ge 4$, rank-5 1D & 2D open $\ge 6$, rank-5 1D & 2D periodic $\ge 5$ (with open-vs-periodic separation), and rank-4 1D & 2D open $\ge 8$.

### Route B: Arbitrary-$d$ Superlinear Lower Bounds, Exact Bosonic/Fermionic Cutoffs & Universal Low-Rank/TI-MPS Theory
13. **[PU2/QuadSuperlinear.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/QuadSuperlinear.lean)** (975 lines): Explicit binomial PSD family `quadSuperlinearOp d` proving $L_{\min}^{1D,\mathrm{open}}(d), L_{\min}^{2D,\mathrm{open}}(d) \ge \frac{d(d+1)}{2} + 1 = \Omega(d^2)$ for every $d \ge 1$.
14. **[PU2/SymAntisymCutoffs.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/SymAntisymCutoffs.lean)** (1,362 lines): Exact TI-MPS iff characterization (`ti_mps_iff_exists_nontrivial_simple_rep`), normal-element nilpotency bound, classical 1D periodic jump at $d = 5$, product-state universality, and `fermionOp`/`bosonNilOp` sharpness witnesses.
15. **[PU2/BosonicUpper.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/BosonicUpper.lean)** (1,580 lines): Unconditional arbitrary-$d$ exact cutoffs for all exchange-symmetric (bosonic) interactions across all 4 geometries via Nullstellensatz + Rees + Koszul Hilbert-series + 2D snake lifting.
16. **[PU2/FermionicAllGeom.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/FermionicAllGeom.lean)** (357 lines): Unconditional arbitrary-$d$ exact cutoffs for all antisymmetric (fermionic) interactions across all 4 geometries via universal Slater determinant states + 2D snake lifting.
17. **[PU2/LowRankProduct.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2/LowRankProduct.lean)** (368 lines) & **[PU2.lean](file:///home/admin/project/study/PU2-frustration-free-cutoff/lean/PU2.lean)** (13 lines): Regular-sequence linear independence, universal low-rank product-state theorem ($\dim V_2(h) < d$ or $\operatorname{rank}(h) < d \implies$ FF across all 4 geometries), anisotropic 2D universality ($\operatorname{rank}(h_H) + \operatorname{rank}(h_V) < d$), and exact sharpness at $\operatorname{rank}(h) = d$.

---

## 7. Exploration & Verification Scripts (Run on Colab)
- **Phase 1**: [probe/pu2_probe.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_probe.py), [probe/pu2_exhaustive_2d.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_exhaustive_2d.py), [probe/pu2_qudit_exact_probe.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/pu2_qudit_exact_probe.py)
- **Route B**: [probe/route_b_compiler.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_b_compiler.py)
- **Route A**: [probe/route_a_rank_census.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_rank_census.py), [probe/route_a_rank_explore.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_rank_explore.py), [probe/route_a_stratum_flow.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_stratum_flow.py), [probe/route_a_stratum_flow_v2.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_stratum_flow_v2.py)–`v5.py`, [probe/route_a_pt_and_witnesses.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_pt_and_witnesses.py), [probe/route_a_periodic_and_alt.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_periodic_and_alt.py), [probe/route_a_2d_amp_and_1d.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_2d_amp_and_1d.py), [probe/route_a_2d_beat17.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_2d_beat17.py), [probe/route_a_r6per_r4per_and_2dsym.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_r6per_r4per_and_2dsym.py), [probe/route_a_cert_gen_and_2d.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_cert_gen_and_2d.py), [probe/route_a_gen_newbounds_lean.py](file:///home/admin/project/study/PU2-frustration-free-cutoff/probe/route_a_gen_newbounds_lean.py)

---

## 8. Verification & Axiom Audit (Lean `v4.37.0` + Mathlib `v4.37.0`, Compiled on Colab)
- **Byte-for-byte parity**: All **18** local `.lean` files verified identical by SHA256 against the Colab build tree.
- **Full build** `lake build PU2`: **0 errors** across all 18 files (**7,359 jobs**, `exit 0`; 0 code warnings in all 5 new Route B modules).
- **Source audit**: `grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' PU2 PU2.lean` returns **0 code occurrences** (only 4 docstring prose comments).
- **`#print axioms` audit**: Verified strictly `[propext, Classical.choice, Quot.sound]` (`0` non-standard axioms) across all **59** audited theorems (covering all 27 Route B flagship theorems, all 26 Route A flagship theorems, and core Phase 1 theorems; together with the 38 Phase 1 theorems audited previously, **91** distinct exported theorems audited with zero `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`).
