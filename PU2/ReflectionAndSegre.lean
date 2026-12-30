module

public import PU2.LowRankProduct
public import PU2.QutritRank5Exact

@[expose] public section


/-!
# PU2.ReflectionAndSegre: Segre Rank-1 Universality, Spatial-Reflection Symmetry, Quantum Shearer & Exact Cutoffs

Establishes four conceptual arbitrary-`d` breakthroughs and complete exact qutrit classifications
(zero `sorry`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`):

1. **Universal Rectangular & Square Segre Rank-1 Existence & Sharpness (ALL `m, n ≥ 1` / ALL `d ≥ 1`)**:
   - `exists_rankOne_of_finrank_le`: Every subspace `R ≤ (Fin m × Fin n → ℂ)` with `dim R ≤ m + n - 2`
     annihilates a nonzero rank-1 tensor `u ⊗ v` (proved conceptually via Hilbert's Nullstellensatz,
     bidegree-`(N, N)` pigeonhole factoring, and elementary polynomial-degree dimension counting —
     Parthasarathy / Wallach / Cubitt–Montanaro–Winter).
   - `exists_rankOne_of_rowRank_le` & `exists_rankOne_of_dimKer_gt`: Every `h : TwoQuditOp d` with
     `rank(h) ≤ 2d - 2` (equivalently `(d - 1)² < dim(ker h)`, DOUBLE the `LowRankProduct` threshold
     `rank(h) ≤ d - 1`!) admits a nonzero rank-1 state `u ⊗ v ∈ ker h`.
   - `segre_rankOne_sharp`: Exact PSD spatial-reflection-symmetric sharpness at `rank(h) = 2d - 1`
     (`dim K = (d - 1)²`) via `antiDiagOp d` (using `IsDomain (Polynomial ℂ)`).

2. **Universal Spatial-Reflection-Symmetric (`S h S = h`) Checkerboard & Snake-Path Theorems (ALL `d ≥ 1`)**:
   - `swapMat d`, `IsRefSymOpQ h`, `isRefSymOpQ_of_swap_comm`, `isRefSymOpQ_iff_opKerQ_revOp`.
   - `checkerboard_ff_all_bipartite`: Any `u, v ≠ 0` with `u ⊗ v, v ⊗ u ∈ ker h` yields exact
     checkerboard product ground states on ALL 1D open chains (`∀ L`), ALL even 1D periodic rings
     (`∀ L ≥ 2, Even L`), ALL 2D open squares (`∀ L`), and ALL even 2D tori (`∀ L ≥ 2, Even L`).
   - `refSym_low_rank_ff`: Every reflection-symmetric `h` with `rank(h) ≤ 2d - 2` is FF across all
     four bipartite geometries above (and when `symRank < d`, on ALL odd rings/tori too!).
   - `refSym_2d_anisotropic_ff`: Every reflection-symmetric anisotropic pair `(hH, hV)` with
     `rank(hH) + rank(hV) ≤ 2d - 2` shares a common checkerboard product state `u ⊗ v, v ⊗ u ∈ ker hH ∩ ker hV`,
     giving 2D open FF for ALL `L` and 2D periodic FF for ALL even `L ≥ 2`.
   - `isFF1DOpenQ_mul_of_isFF2DOpenQ_refSym`: Universal reflection-symmetric snake-path lifting
     `IsFF2DOpenQ h h L → IsFF1DOpenQ h (L * L)` for ALL `d ≥ 1` (generalizing `BosonicUpper`).

3. **Universal Quantum Shearer / Line-Graph Matching Theorem & Quadratic-Rank Universality (ALL `d ≥ 1`)**:
   - `quantum_shearer_graph`: For ANY finite graph `(V, E)` and ANY (not necessarily PSD) local
     operators `h_e : TwoQuditOp d` with `p_e = rank(h_e) / d²`, if the matching polynomial
     `Ξ(T) > 0` for all `T ⊆ E`, then `dim G(E) ≥ Ξ(E) · d^|V| > 0`!
   - `golod_shafarevich_1d_periodic_ff`: **1D Periodic Golod–Shafarevich** — for ALL `d ≥ 1`,
     `4 * rank(h) ≤ d² → ∀ L ≥ 2, IsFF1DPeriodicQ h L` (upgrading `LowRankProduct`'s `O(d)` to exact `⌊d²/4⌋`!).
   - `quantum_shearer_2d_isotropic_ff` & `quantum_shearer_2d_anisotropic_ff`: **2D Open & 2D Periodic
     Quadratic-Rank Universality** — for ALL `d ≥ 1`, `12 * rank(h) ≤ d²` (anisotropic:
     `4 * (2 * r_H + r_V) ≤ d² ∧ 4 * (r_H + 2 * r_V) ≤ d²`) implies `∀ L, IsFF2DOpenQ hH hV L`
     AND `∀ L ≥ 2, IsFF2DPeriodicQ hH hV L`!

*(See `PU2/ReflectionAndSegrePart2.lean` for Part 4: Universal Reflection-Symmetric Dim-2 One-Step
Collapse, Complete Reflection-Symmetric Qutrit Solution & Sharp Witnesses, and Part 5: Complete
Exact Spin-1 `SU(2)` Classification & Spin-1 AKLT Bond-Dim-2 Pauli TI-MPS.)*
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder Pointwise
open MvPolynomial

/-! ### Part 1: Universal Rectangular & Square Segre Rank-1 Existence (ALL `m, n ≥ 1` / ALL `d ≥ 1`) -/

section SegreRankOne

/-- Left degree (`X`-degree) of a monomial in `ℂ[X_0..X_{m-1}, Y_0..Y_{n-1}]`. -/
def degL {m n : ℕ} (μ : (Fin m ⊕ Fin n) →₀ ℕ) : ℕ :=
  ∑ i : Fin m, μ (Sum.inl i)

/-- Right degree (`Y`-degree) of a monomial in `ℂ[X_0..X_{m-1}, Y_0..Y_{n-1}]`. -/
def degR {m n : ℕ} (μ : (Fin m ⊕ Fin n) →₀ ℕ) : ℕ :=
  ∑ j : Fin n, μ (Sum.inr j)

lemma degL_add {m n : ℕ} (μ ν : (Fin m ⊕ Fin n) →₀ ℕ) :
    degL (μ + ν) = degL μ + degL ν := by
  simp only [degL, add_apply, Finset.sum_add_distrib]

lemma degR_add {m n : ℕ} (μ ν : (Fin m ⊕ Fin n) →₀ ℕ) :
    degR (μ + ν) = degR μ + degR ν := by
  simp only [degR, add_apply, Finset.sum_add_distrib]

lemma degL_zero {m n : ℕ} : degL (0 : (Fin m ⊕ Fin n) →₀ ℕ) = 0 := by
  simp [degL]

lemma degR_zero {m n : ℕ} : degR (0 : (Fin m ⊕ Fin n) →₀ ℕ) = 0 := by
  simp [degR]

lemma degL_single_inl {m n : ℕ} (i : Fin m) :
    degL (Finsupp.single (Sum.inl i : Fin m ⊕ Fin n) 1) = 1 := by
  simp [degL, Finsupp.single_apply]

lemma degR_single_inl {m n : ℕ} (i : Fin m) :
    degR (Finsupp.single (Sum.inl i : Fin m ⊕ Fin n) 1) = 0 := by
  simp [degR]

lemma degL_single_inr {m n : ℕ} (j : Fin n) :
    degL (Finsupp.single (Sum.inr j : Fin m ⊕ Fin n) 1) = 0 := by
  simp [degL]

lemma degR_single_inr {m n : ℕ} (j : Fin n) :
    degR (Finsupp.single (Sum.inr j : Fin m ⊕ Fin n) 1) = 1 := by
  simp [degR, Finsupp.single_apply]

/-- The `ℂ`-subspace `T_k ⊆ ℂ[X_0..X_{m-1}, Y_0..Y_{n-1}]` of bihomogeneous polynomials of
    bidegree `(k, k)`. -/
def bidegSubmodule (m n k : ℕ) : Submodule ℂ (MvPolynomial (Fin m ⊕ Fin n) ℂ) where
  carrier := { p | ∀ μ ∈ p.support, degL μ = k ∧ degR μ = k }
  add_mem' {p q} hp hq μ hμ := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
    · exact hp μ h
    · exact hq μ h
  zero_mem' μ hμ := by simp at hμ
  smul_mem' c {p} hp μ hμ := by
    have hmem : μ ∈ p.support := by
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      intro h0; apply hμ
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, h0, smul_zero]
    exact hp μ hmem

/-- Projection onto the bidegree-`(k, k)` homogeneous component. -/
noncomputable def bidegProj (m n k : ℕ) (p : MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    MvPolynomial (Fin m ⊕ Fin n) ℂ :=
  ∑ μ ∈ p.support.filter (fun μ => degL μ = k ∧ degR μ = k),
    MvPolynomial.monomial μ (p.coeff μ)

lemma coeff_bidegProj {m n k : ℕ} (p : MvPolynomial (Fin m ⊕ Fin n) ℂ)
    (μ : (Fin m ⊕ Fin n) →₀ ℕ) :
    (bidegProj m n k p).coeff μ = if degL μ = k ∧ degR μ = k then p.coeff μ else 0 := by
  classical
  unfold bidegProj
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hμ : μ ∈ p.support.filter (fun ν => degL ν = k ∧ degR ν = k)
  · rw [Finset.sum_eq_single μ]
    · have hdeg : degL μ = k ∧ degR μ = k := (Finset.mem_filter.mp hμ).2
      simp [hdeg]
    · intro ν _ hν; simp [hν.symm]
    · intro h; exact absurd hμ h
  · rw [Finset.sum_eq_zero]
    · split_ifs with hdeg
      · by_contra hne
        have hsupp : μ ∈ p.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
        exact hμ (Finset.mem_filter.mpr ⟨hsupp, hdeg⟩)
      · rfl
    · intro ν hν
      have hne : ν ≠ μ := fun e => hμ (e ▸ hν)
      simp [hne.symm]

lemma bidegProj_mem {m n k : ℕ} (p : MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    bidegProj m n k p ∈ bidegSubmodule m n k := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, coeff_bidegProj] at hμ
  by_contra hnot
  simp [hnot] at hμ

lemma bidegProj_eq_self {m n k : ℕ} {p : MvPolynomial (Fin m ⊕ Fin n) ℂ}
    (hp : p ∈ bidegSubmodule m n k) :
    bidegProj m n k p = p := by
  ext μ
  rw [coeff_bidegProj]
  split_ifs with hdeg
  · rfl
  · by_contra hne
    exact hdeg (hp μ (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))

lemma bidegProj_add {m n k : ℕ} (p q : MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    bidegProj m n k (p + q) = bidegProj m n k p + bidegProj m n k q := by
  ext μ; simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_bidegProj]; split_ifs <;> simp

lemma bidegProj_sum {m n k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    bidegProj m n k (∑ i ∈ s, f i) = ∑ i ∈ s, bidegProj m n k (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext μ; simp [coeff_bidegProj]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bidegProj_add, ih]

lemma bidegProj_mul_bidegOne {m n N : ℕ} (hN : 1 ≤ N)
    {b : MvPolynomial (Fin m ⊕ Fin n) ℂ} (hb : b ∈ bidegSubmodule m n 1)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    bidegProj m n N (g * b) = bidegProj m n (N - 1) g * b := by
  ext μ
  rw [coeff_bidegProj]
  split_ifs with hdeg
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
    by_cases hb0 : b.coeff ab.2 = 0
    · simp [hb0]
    · have hb_deg : degL ab.2 = 1 ∧ degR ab.2 = 1 :=
        hb ab.2 (MvPolynomial.mem_support_iff.mpr hb0)
      have hL : degL ab.1 = N - 1 := by
        have := degL_add ab.1 ab.2; rw [hsum, hdeg.1, hb_deg.1] at this; omega
      have hR : degR ab.1 = N - 1 := by
        have := degR_add ab.1 ab.2; rw [hsum, hdeg.2, hb_deg.2] at this; omega
      simp [coeff_bidegProj, hL, hR]
  · symm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
    by_cases hb0 : b.coeff ab.2 = 0
    · simp [hb0]
    · have hb_deg : degL ab.2 = 1 ∧ degR ab.2 = 1 :=
        hb ab.2 (MvPolynomial.mem_support_iff.mpr hb0)
      rw [coeff_bidegProj]
      split_ifs with h1
      · exfalso; apply hdeg
        refine ⟨?_, ?_⟩
        · rw [← hsum, degL_add, h1.1, hb_deg.1]; omega
        · rw [← hsum, degR_add, h1.2, hb_deg.2]; omega
      · simp

lemma bidegSubmodule_mul {m n a b : ℕ} {p q : MvPolynomial (Fin m ⊕ Fin n) ℂ}
    (hp : p ∈ bidegSubmodule m n a) (hq : q ∈ bidegSubmodule m n b) :
    p * q ∈ bidegSubmodule m n (a + b) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hμ
  obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have hsum : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
  have hp1 : degL ab.1 = a ∧ degR ab.1 = a :=
    hp ab.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hq2 : degL ab.2 = b ∧ degR ab.2 = b :=
    hq ab.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hsum, degL_add, degR_add, hp1.1, hp1.2, hq2.1, hq2.2]
  exact ⟨rfl, rfl⟩

/-- The bilinear polynomial `∑_{i, j} r(i, j) X_i Y_j ∈ T_1`. -/
noncomputable def bilinPoly {m n : ℕ} (r : Fin m × Fin n → ℂ) :
    MvPolynomial (Fin m ⊕ Fin n) ℂ :=
  ∑ p : Fin m × Fin n,
    MvPolynomial.C (r p) * MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)

lemma eval_bilinPoly {m n : ℕ} (r : Fin m × Fin n → ℂ)
    (z : Fin m ⊕ Fin n → ℂ) :
    MvPolynomial.eval z (bilinPoly r) =
      ∑ p : Fin m × Fin n, r p * (z (Sum.inl p.1) * z (Sum.inr p.2)) := by
  simp only [bilinPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_assoc]

lemma X_inl_mul_X_inr_mem_bidegOne {m n : ℕ} (i : Fin m) (j : Fin n) :
    (MvPolynomial.X (Sum.inl i : Fin m ⊕ Fin n) * MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin m ⊕ Fin n) ℂ) ∈ bidegSubmodule m n 1 := by
  intro μ hμ
  have heq : (MvPolynomial.X (Sum.inl i : Fin m ⊕ Fin n) * MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin m ⊕ Fin n) ℂ) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [heq] at hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
  have hμ_eq : μ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := by
    split_ifs at hμ with h
    · exact h
    · exact absurd rfl hμ
  subst hμ_eq
  rw [degL_add, degR_add, degL_single_inl, degL_single_inr, degR_single_inl, degR_single_inr]
  exact ⟨rfl, rfl⟩

lemma bilinPoly_mem_bidegOne {m n : ℕ} (r : Fin m × Fin n → ℂ) :
    bilinPoly r ∈ bidegSubmodule m n 1 := by
  unfold bilinPoly
  refine Submodule.sum_mem _ fun p _ => ?_
  have h1 : MvPolynomial.C (r p) * MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) =
      r p • (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_assoc]
  rw [h1]
  exact (bidegSubmodule m n 1).smul_mem _ (X_inl_mul_X_inr_mem_bidegOne p.1 p.2)

/-- Every monomial of bidegree `(N, N)` factors as a product of `N` pairs `X_{f t} Y_{g t}`. -/
private lemma monomial_bideg_eq_prod_pairs {m n : ℕ} :
    ∀ (N : ℕ) (μ : (Fin m ⊕ Fin n) →₀ ℕ), degL μ = N → degR μ = N →
      ∃ (f : Fin N → Fin m) (g : Fin N → Fin n),
        (MvPolynomial.monomial μ (1 : ℂ) : MvPolynomial (Fin m ⊕ Fin n) ℂ) =
          ∏ t : Fin N, (MvPolynomial.X (Sum.inl (f t)) * MvPolynomial.X (Sum.inr (g t))) := by
  intro N
  induction N with
  | zero =>
    intro μ hL hR
    have hμ0 : μ = 0 := by
      ext x
      rcases x with i | j
      · have hle : μ (Sum.inl i) ≤ degL μ := by
          unfold degL
          exact Finset.single_le_sum (f := fun i' => μ (Sum.inl i')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp [hL] at hle; exact hle
      · have hle : μ (Sum.inr j) ≤ degR μ := by
          unfold degR
          exact Finset.single_le_sum (f := fun j' => μ (Sum.inr j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp [hR] at hle; exact hle
    subst hμ0
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    simp [MvPolynomial.monomial_zero']
  | succ N ih =>
    intro μ hL hR
    have hex_i : ∃ i : Fin m, 0 < μ (Sum.inl i) := by
      by_contra hall; push Not at hall
      have h0 : degL μ = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      omega
    have hex_j : ∃ j : Fin n, 0 < μ (Sum.inr j) := by
      by_contra hall; push Not at hall
      have h0 : degR μ = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
      omega
    rcases hex_i with ⟨i₀, hi₀⟩
    rcases hex_j with ⟨j₀, hj₀⟩
    let μ' : (Fin m ⊕ Fin n) →₀ ℕ :=
      μ - (Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1)
    have hμ_eq : μ = (Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1) + μ' := by
      ext x
      simp only [μ', add_apply, Finsupp.tsub_apply]
      rcases x with i | j
      · by_cases hi : i = i₀
        · subst hi; simp; omega
        · have h1 : (Finsupp.single (Sum.inl i₀ : Fin m ⊕ Fin n) 1) (Sum.inl i) = 0 :=
            Finsupp.single_eq_of_ne (fun e => hi (Sum.inl.inj e))
          have h2 : (Finsupp.single (Sum.inr j₀ : Fin m ⊕ Fin n) 1) (Sum.inl i) = 0 :=
            Finsupp.single_eq_of_ne (by simp)
          rw [h1, h2]; omega
      · by_cases hj : j = j₀
        · subst hj; simp; omega
        · have h1 : (Finsupp.single (Sum.inl i₀ : Fin m ⊕ Fin n) 1) (Sum.inr j) = 0 :=
            Finsupp.single_eq_of_ne (by simp)
          have h2 : (Finsupp.single (Sum.inr j₀ : Fin m ⊕ Fin n) 1) (Sum.inr j) = 0 :=
            Finsupp.single_eq_of_ne (fun e => hj (Sum.inr.inj e))
          rw [h1, h2]; omega
    have hL' : degL μ' = N := by
      have h1 := congr_arg degL hμ_eq
      rw [hL, degL_add, degL_add, degL_single_inl, degL_single_inr] at h1
      omega
    have hR' : degR μ' = N := by
      have h1 := congr_arg degR hμ_eq
      rw [hR, degR_add, degR_add, degR_single_inl, degR_single_inr] at h1
      omega
    obtain ⟨f, g, hfg⟩ := ih μ' hL' hR'
    refine ⟨Fin.cons i₀ f, Fin.cons j₀ g, ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hfg]
    rw [hμ_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul]

/-- Every polynomial is a finite `ℂ`-linear combination of its support monomials. -/
private lemma eq_sum_monomial {m n : ℕ}
    (p : MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    p = ∑ μ ∈ p.support, p.coeff μ • MvPolynomial.monomial μ (1 : ℂ) := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Finite dimensionality and explicit lower bound on `finrank ℂ (bidegSubmodule m n k)`. -/
private lemma finrank_bidegSubmodule_lower {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    FiniteDimensional ℂ (bidegSubmodule m n k) ∧
    (k / m + 1) ^ (m - 1) * (k / n + 1) ^ (n - 1) ≤
      Module.finrank ℂ (bidegSubmodule m n k) := by
  classical
  -- Step 1: Finite dimensionality via embedding into `homogeneousSubmodule (2 * k)`.
  have hle_hom : bidegSubmodule m n k ≤ MvPolynomial.homogeneousSubmodule (Fin m ⊕ Fin n) ℂ (2 * k) := by
    intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro μ hμ
    have hdeg := hp μ (MvPolynomial.mem_support_iff.mpr hμ)
    have htot : (Finsupp.weight 1) μ = degL μ + degR μ := by
      rw [Finsupp.weight_apply]
      simp only [Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one]
      rw [Finset.sum_subset (Finset.subset_univ _) fun x _ hx => Finsupp.notMem_support_iff.mp hx]
      rw [Fintype.sum_sum_type]; rfl
    rw [htot, hdeg.1, hdeg.2]; omega
  have hfin_hom : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin m ⊕ Fin n) ℂ (2 * k)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin m ⊕ Fin n) ℂ (2 * k))
  have hfin : FiniteDimensional ℂ (bidegSubmodule m n k) :=
    Module.Finite.of_injective (Submodule.inclusion hle_hom) (Submodule.inclusion_injective hle_hom)
  -- Step 2: Construct `(k/m + 1)^(m-1) * (k/n + 1)^(n-1)` linearly independent monomials in `T_k`!
  let Idx := (Fin (m - 1) → Fin (k / m + 1)) × (Fin (n - 1) → Fin (k / n + 1))
  have hsumL_le : ∀ (a : Fin (m - 1) → Fin (k / m + 1)),
      ∑ i : Fin (m - 1), (a i).val ≤ k := fun a => by
    have h1 : ∑ i : Fin (m - 1), (a i).val ≤ ∑ _i : Fin (m - 1), (k / m) :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (a i).isLt
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (m - 1) * (k / m) ≤ m * (k / m) := Nat.mul_le_mul_right _ (Nat.sub_le m 1)
    have h3 : m * (k / m) ≤ k := Nat.mul_div_le k m
    omega
  have hsumR_le : ∀ (b : Fin (n - 1) → Fin (k / n + 1)),
      ∑ j : Fin (n - 1), (b j).val ≤ k := fun b => by
    have h1 : ∑ j : Fin (n - 1), (b j).val ≤ ∑ _j : Fin (n - 1), (k / n) :=
      Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (b j).isLt
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (n - 1) * (k / n) ≤ n * (k / n) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    have h3 : n * (k / n) ≤ k := Nat.mul_div_le k n
    omega
  let mkExp (ab : Idx) : (Fin m ⊕ Fin n) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun x =>
      match x with
      | Sum.inl i =>
        if hi : i.val < m - 1 then (ab.1 ⟨i.val, hi⟩).val
        else k - ∑ t : Fin (m - 1), (ab.1 t).val
      | Sum.inr j =>
        if hj : j.val < n - 1 then (ab.2 ⟨j.val, hj⟩).val
        else k - ∑ t : Fin (n - 1), (ab.2 t).val
  have hmkExp_deg : ∀ ab : Idx, degL (mkExp ab) = k ∧ degR (mkExp ab) = k := by
    intro ab
    constructor
    · unfold degL
      have hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast]
      have hv_last : mkExp ab (Sum.inl ⟨m - 1, by omega⟩) = k - ∑ t : Fin (m - 1), (ab.1 t).val := by
        simp [mkExp]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), mkExp ab (Sum.inl i) =
          ∑ t : Fin (m - 1), (ab.1 t).val := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, by
            have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hlt := i.isLt
            have hval : i.val ≠ m - 1 := fun e => hne (Fin.ext e)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ heq; exact Fin.ext (congr_arg (fun t : Fin (m - 1) => t.val) heq)
        · intro t _
          refine ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr ⟨fun e => by
            have := congr_arg Fin.val e; dsimp at this; omega, Finset.mem_univ _⟩, by ext; rfl⟩
        · intro i hi
          have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
          have hlt := i.isLt
          have hval : i.val ≠ m - 1 := fun e => hne (Fin.ext e)
          have hlt' : i.val < m - 1 := by omega
          simp [mkExp, hlt']
      rw [hv_last, hrest]
      exact Nat.sub_add_cancel (hsumL_le ab.1)
    · unfold degR
      have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast]
      have hv_last : mkExp ab (Sum.inr ⟨n - 1, by omega⟩) = k - ∑ t : Fin (n - 1), (ab.2 t).val := by
        simp [mkExp]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), mkExp ab (Sum.inr j) =
          ∑ t : Fin (n - 1), (ab.2 t).val := by
        refine Finset.sum_bij (fun j hj => ⟨j.val, by
            have hne : j ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
            have hlt := j.isLt
            have hval : j.val ≠ n - 1 := fun e => hne (Fin.ext e)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq; exact Fin.ext (congr_arg (fun t : Fin (n - 1) => t.val) heq)
        · intro t _
          refine ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr ⟨fun e => by
            have := congr_arg Fin.val e; dsimp at this; omega, Finset.mem_univ _⟩, by ext; rfl⟩
        · intro j hj
          have hne : j ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hlt := j.isLt
          have hval : j.val ≠ n - 1 := fun e => hne (Fin.ext e)
          have hlt' : j.val < n - 1 := by omega
          simp [mkExp, hlt']
      rw [hv_last, hrest]
      exact Nat.sub_add_cancel (hsumR_le ab.2)
  have hmkExp_inj : Function.Injective mkExp := by
    intro ab₁ ab₂ heq
    apply Prod.ext
    · ext i
      have h1 := congr_arg (fun f : (Fin m ⊕ Fin n) →₀ ℕ => f (Sum.inl ⟨i.val, by omega⟩)) heq
      simpa [mkExp, i.isLt] using h1
    · ext j
      have h1 := congr_arg (fun f : (Fin m ⊕ Fin n) →₀ ℕ => f (Sum.inr ⟨j.val, by omega⟩)) heq
      simpa [mkExp, j.isLt] using h1
  let vecs : Idx → bidegSubmodule m n k := fun ab =>
    ⟨MvPolynomial.monomial (mkExp ab) 1, fun μ hμ => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
      have hμ_eq : μ = mkExp ab := by
        split_ifs at hμ with h
        · exact h
        · exact absurd rfl hμ
      subst hμ_eq; exact hmkExp_deg ab⟩
  have hli : LinearIndependent ℂ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ab
    have hval := congr_arg (fun x : bidegSubmodule m n k => x.val.coeff (mkExp ab)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_zero, vecs, MvPolynomial.coeff_monomial] at hval
    rw [Finset.sum_eq_single ab] at hval
    · simpa using hval
    · intro ab' _ hne
      split_ifs with h
      · exfalso; exact hne (hmkExp_inj h.symm)
      · simp
    · intro hm'; exact absurd (Finset.mem_univ ab) hm'
  refine ⟨hfin, ?_⟩
  have hcard := hli.fintype_card_le_finrank
  simpa [Idx, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using hcard

/-- **Theorem 1A (Universal Rectangular Segre Rank-1 Existence, ALL `m, n ≥ 1`)**:
    Over `ℂ`, EVERY subspace `R ≤ (Fin m × Fin n → ℂ)` with `finrank ℂ R + 2 ≤ m + n`
    (i.e. `dim R ≤ m + n - 2`) annihilates a nonzero rank-1 tensor `u ⊗ v`! -/
theorem exists_rankOne_of_finrank_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Submodule ℂ (Fin m × Fin n → ℂ))
    (hdim : Module.finrank ℂ R + 2 ≤ m + n) :
    ∃ (u : Fin m → ℂ) (v : Fin n → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ ∀ r ∈ R, ∑ p : Fin m × Fin n, r p * (u p.1 * v p.2) = 0 := by
  classical
  by_contra hno
  push Not at hno
  let r := Module.finrank ℂ R
  let bR : Module.Basis (Fin r) ℂ R := Module.finBasis ℂ R
  let B : Fin r → MvPolynomial (Fin m ⊕ Fin n) ℂ := fun t => bilinPoly (bR t).val
  let I : Ideal (MvPolynomial (Fin m ⊕ Fin n) ℂ) := Ideal.span (Set.range B)
  -- Step 1: Every `X_i * Y_j` vanishes on `zeroLocus ℂ I`, so by Nullstellensatz `(X_i Y_j)^M ∈ I`!
  have hrad_pair : ∀ (i : Fin m) (j : Fin n),
      ∃ M : ℕ, (MvPolynomial.X (Sum.inl i : Fin m ⊕ Fin n) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ) ^ M ∈ I := by
    intro i j
    have hmem_rad : (MvPolynomial.X (Sum.inl i : Fin m ⊕ Fin n) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ) ∈ I.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
      simp only [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_zeroLocus_iff]
      intro z hz
      simp only [map_mul, MvPolynomial.aeval_X]
      by_contra hnz
      have hu_ne : (fun i' : Fin m => z (Sum.inl i')) ≠ 0 := by
        intro h0; apply left_ne_zero_of_mul hnz; exact congr_fun h0 i
      have hv_ne : (fun j' : Fin n => z (Sum.inr j')) ≠ 0 := by
        intro h0; apply right_ne_zero_of_mul hnz; exact congr_fun h0 j
      obtain ⟨rv, hrv_mem, hrv_ne⟩ := hno (fun i' => z (Sum.inl i')) (fun j' => z (Sum.inr j')) hu_ne hv_ne
      apply hrv_ne
      -- Express `rv` in the basis `bR` of `R`!
      have hexp : rv = ∑ t : Fin r, (bR.repr ⟨rv, hrv_mem⟩ t) • (bR t).val := by
        have h1 := bR.sum_repr ⟨rv, hrv_mem⟩
        have h2 := congr_arg Subtype.val h1
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h2
        exact h2.symm
      rw [hexp]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hBt : MvPolynomial.eval z (B t) = 0 := by
        have hmem_I : B t ∈ I := Ideal.subset_span ⟨t, rfl⟩
        simpa using hz (B t) hmem_I
      rw [eval_bilinPoly] at hBt
      have hfac : (∑ p : Fin m × Fin n, bR.repr ⟨rv, hrv_mem⟩ t * (bR t).val p *
          (z (Sum.inl p.1) * z (Sum.inr p.2))) =
          bR.repr ⟨rv, hrv_mem⟩ t *
          ∑ p : Fin m × Fin n, (bR t).val p * (z (Sum.inl p.1) * z (Sum.inr p.2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hfac, hBt, mul_zero]
    exact hmem_rad
  choose Mfun hMfun using hrad_pair
  let M : ℕ := (Finset.univ : Finset (Fin m × Fin n)).sup (fun p => Mfun p.1 p.2) + 1
  have hpair_M : ∀ (i : Fin m) (j : Fin n),
      (MvPolynomial.X (Sum.inl i : Fin m ⊕ Fin n) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ) ^ M ∈ I := by
    intro i j
    have hle : Mfun i j ≤ M := by
      have h1 : Mfun i j ≤ (Finset.univ : Finset (Fin m × Fin n)).sup (fun p => Mfun p.1 p.2) :=
        Finset.le_sup (f := fun p : Fin m × Fin n => Mfun p.1 p.2) (Finset.mem_univ (i, j))
      omega
    have hpow : (MvPolynomial.X (Sum.inl i : Fin m ⊕ Fin n) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ) ^ M =
        (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) ^ (M - Mfun i j) *
        (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) ^ (Mfun i j) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact Ideal.mul_mem_left I _ (hMfun i j)
  -- Step 2: Set `N := m * n * M + 1`; by pigeonhole every monomial of bidegree `(N, N)` lies in `I`!
  let N : ℕ := m * n * M + 1
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  have hTN_sub_I : ∀ p ∈ bidegSubmodule m n N, p ∈ I := by
    intro p hp
    rw [eq_sum_monomial p]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg := hp μ hμ
    obtain ⟨f, g, hfg⟩ := monomial_bideg_eq_prod_pairs N μ hdeg.1 hdeg.2
    rw [MvPolynomial.smul_eq_C_mul]
    refine Ideal.mul_mem_left I _ ?_
    rw [hfg]
    -- Pigeonhole: among `N = m * n * M + 1` pairs `(f t, g t) ∈ Fin m × Fin n`, some pair occurs `≥ M` times!
    have hex_pair : ∃ p₀ : Fin m × Fin n,
        M ≤ (Finset.univ.filter fun t : Fin N => (f t, g t) = p₀).card := by
      by_contra hall
      push Not at hall
      have hsum_le : ∑ p₀ : Fin m × Fin n,
          (Finset.univ.filter fun t : Fin N => (f t, g t) = p₀).card ≤ m * n * M := by
        have h1 : ∑ p₀ : Fin m × Fin n,
            (Finset.univ.filter fun t : Fin N => (f t, g t) = p₀).card ≤
            ∑ _p₀ : Fin m × Fin n, M :=
          Finset.sum_le_sum fun p₀ _ => Nat.le_of_lt (hall p₀)
        simpa [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] using h1
      have hsum_eq : ∑ p₀ : Fin m × Fin n,
          (Finset.univ.filter fun t : Fin N => (f t, g t) = p₀).card = N := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun t : Fin N => (f t, g t)) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_fin] using hfib.symm
      omega
    rcases hex_pair with ⟨⟨i₀, j₀⟩, hcard⟩
    let S₀ := Finset.univ.filter fun t : Fin N => (f t, g t) = (i₀, j₀)
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hcard
    have hsplit : (∏ t : Fin N, (MvPolynomial.X (Sum.inl (f t)) * MvPolynomial.X (Sum.inr (g t)) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ)) =
        (∏ t ∈ Finset.univ \ S₁, (MvPolynomial.X (Sum.inl (f t)) * MvPolynomial.X (Sum.inr (g t)))) *
        (∏ t ∈ S₁, (MvPolynomial.X (Sum.inl (f t)) * MvPolynomial.X (Sum.inr (g t)))) := by
      rw [← Finset.compl_eq_univ_sdiff, mul_comm, Finset.prod_mul_prod_compl]
    have hS₁_prod : (∏ t ∈ S₁, (MvPolynomial.X (Sum.inl (f t)) * MvPolynomial.X (Sum.inr (g t)) :
        MvPolynomial (Fin m ⊕ Fin n) ℂ)) =
        (MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) ^ M := by
      have hconst : ∀ t ∈ S₁, (MvPolynomial.X (Sum.inl (f t)) * MvPolynomial.X (Sum.inr (g t)) :
          MvPolynomial (Fin m ⊕ Fin n) ℂ) = MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀) := by
        intro t ht
        have hp' : (f t, g t) = (i₀, j₀) := (Finset.mem_filter.mp (hS₁_sub ht)).2
        have hf' : f t = i₀ := congr_arg Prod.fst hp'
        have hg' : g t = j₀ := congr_arg Prod.snd hp'
        rw [hf', hg']
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hS₁_card]
    rw [hsplit, hS₁_prod]
    exact Ideal.mul_mem_left I _ (hpair_M i₀ j₀)
  -- Step 3: Handle `r = 0` immediately (`T_N ⊆ ⊥` contradicts `dim T_N ≥ 1`), then assume `r ≥ 1`!
  by_cases hr0 : r = 0
  · have hI_bot : I = ⊥ := by
      rw [← le_bot_iff]; unfold I; rw [Ideal.span_le]
      rintro _ ⟨t, rfl⟩; exact Fin.elim0 (hr0 ▸ t)
    have h1_mem : (MvPolynomial.X (Sum.inl ⟨0, hm⟩ : Fin m ⊕ Fin n) *
        MvPolynomial.X (Sum.inr ⟨0, hn⟩) : MvPolynomial (Fin m ⊕ Fin n) ℂ) ^ N ∈ bidegSubmodule m n N := by
      clear hI_bot hTN_sub_I
      induction N with
      | zero =>
        intro μ hμ; rw [pow_zero] at hμ
        have h1eq : (1 : MvPolynomial (Fin m ⊕ Fin n) ℂ) = MvPolynomial.monomial 0 1 := by
          simp [MvPolynomial.monomial_zero']
        rw [h1eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
        have h0 : μ = 0 := by
          split_ifs at hμ with h
          · exact h
          · exact absurd rfl hμ
        subst h0; exact ⟨degL_zero, degR_zero⟩
      | succ k ihk =>
        rw [pow_succ]
        exact bidegSubmodule_mul ihk (X_inl_mul_X_inr_mem_bidegOne ⟨0, hm⟩ ⟨0, hn⟩)
    have h0 : (MvPolynomial.X (Sum.inl ⟨0, hm⟩ : Fin m ⊕ Fin n) *
        MvPolynomial.X (Sum.inr ⟨0, hn⟩) : MvPolynomial (Fin m ⊕ Fin n) ℂ) ^ N = 0 := by
      have := hTN_sub_I _ h1_mem; rwa [hI_bot, Submodule.mem_bot] at this
    exact pow_ne_zero N (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) h0
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  -- Step 4: Take bidegree `(N, N)` component: every `p ∈ T_N` is `∑ s, q_s * B_s` with `q_s ∈ T_{N-1}`!
  have hTN_step : ∀ p ∈ bidegSubmodule m n N,
      ∃ q : Fin r → MvPolynomial (Fin m ⊕ Fin n) ℂ,
        (∀ s, q s ∈ bidegSubmodule m n (N - 1)) ∧ p = ∑ s : Fin r, q s * B s := by
    intro p hp
    have hpI : p ∈ I := hTN_sub_I p hp
    have hmem_span : p ∈ Submodule.span (MvPolynomial (Fin m ⊕ Fin n) ℂ) (Set.range B) := hpI
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
    rcases hmem_span with ⟨g, hg⟩
    refine ⟨fun s => bidegProj m n (N - 1) (g s), fun s => bidegProj_mem (g s), ?_⟩
    rw [← bidegProj_eq_self hp, ← hg, bidegProj_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact bidegProj_mul_bidegOne hN_pos (bilinPoly_mem_bidegOne _) (g s)
  -- Step 5: Inductively show `T_{N - 1 + t} ≤ span_ℂ { (∏ s, B_s^{γ s}) * v_j | ∑ γ = t, v_j ∈ basis(T_{N-1}) }`!
  have hfin_prev : FiniteDimensional ℂ (bidegSubmodule m n (N - 1)) :=
    (finrank_bidegSubmodule_lower (k := N - 1) hm hn).1
  let d0 := Module.finrank ℂ (bidegSubmodule m n (N - 1))
  let b0 : Module.Basis (Fin d0) ℂ (bidegSubmodule m n (N - 1)) :=
    Module.finBasis ℂ (bidegSubmodule m n (N - 1))
  let Gamma (t : ℕ) : Finset (Fin r → Fin (t + 1)) :=
    Finset.univ.filter fun γ => ∑ s : Fin r, (γ s).val = t
  let genTerm (t : ℕ) (x : Gamma t × Fin d0) : MvPolynomial (Fin m ⊕ Fin n) ℂ :=
    (∏ s : Fin r, B s ^ (x.1.val s).val) * (b0 x.2).val
  have hspan_ind : ∀ t : ℕ,
      bidegSubmodule m n (N - 1 + t) ≤ Submodule.span ℂ (Set.range (genTerm t)) := by
    intro t
    induction t with
    | zero =>
      intro p hp
      have hp' : p ∈ bidegSubmodule m n (N - 1) := by simpa using hp
      let γ0 : Gamma 0 := ⟨fun _ => ⟨0, by omega⟩, by simp [Gamma]⟩
      have hexp : (⟨p, hp'⟩ : bidegSubmodule m n (N - 1)) =
          ∑ j : Fin d0, b0.repr ⟨p, hp'⟩ j • b0 j := (b0.sum_repr ⟨p, hp'⟩).symm
      have hval := congr_arg Subtype.val hexp
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
      rw [hval]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have hgen : genTerm 0 (γ0, j) = (b0 j).val := by simp [genTerm, γ0]
      rw [← hgen]
      exact Submodule.subset_span ⟨(γ0, j), rfl⟩
    | succ t ih =>
      intro p hp
      rw [eq_sum_monomial p]
      refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_
      have hdeg := hp μ hμ
      -- Factor `monomial μ 1 = (X_{i₀} Y_{j₀}) * monomial μ' 1` with `μ' ∈ T_{N - 1 + t}`!
      have hN1 : N - 1 + (t + 1) = (N - 1 + t) + 1 := by omega
      have hex_i : ∃ i : Fin m, 0 < μ (Sum.inl i) := by
        by_contra hall; push Not at hall
        have h0 : degL μ = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      have hex_j : ∃ j : Fin n, 0 < μ (Sum.inr j) := by
        by_contra hall; push Not at hall
        have h0 : degR μ = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      rcases hex_i with ⟨i₀, hi₀⟩
      rcases hex_j with ⟨j₀, hj₀⟩
      let μ' : (Fin m ⊕ Fin n) →₀ ℕ :=
        μ - (Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1)
      have hμ_eq : μ = (Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1) + μ' := by
        ext x; simp only [μ', add_apply, Finsupp.tsub_apply]
        rcases x with i | j
        · by_cases hi : i = i₀
          · subst hi; simp; omega
          · have h1 : (Finsupp.single (Sum.inl i₀ : Fin m ⊕ Fin n) 1) (Sum.inl i) = 0 :=
              Finsupp.single_eq_of_ne (fun e => hi (Sum.inl.inj e))
            have h2 : (Finsupp.single (Sum.inr j₀ : Fin m ⊕ Fin n) 1) (Sum.inl i) = 0 :=
              Finsupp.single_eq_of_ne (by simp)
            rw [h1, h2]; omega
        · by_cases hj : j = j₀
          · subst hj; simp; omega
          · have h1 : (Finsupp.single (Sum.inl i₀ : Fin m ⊕ Fin n) 1) (Sum.inr j) = 0 :=
              Finsupp.single_eq_of_ne (by simp)
            have h2 : (Finsupp.single (Sum.inr j₀ : Fin m ⊕ Fin n) 1) (Sum.inr j) = 0 :=
              Finsupp.single_eq_of_ne (fun e => hj (Sum.inr.inj e))
            rw [h1, h2]; omega
      have hμ'_mem : (MvPolynomial.monomial μ' (1 : ℂ) : MvPolynomial (Fin m ⊕ Fin n) ℂ) ∈
          bidegSubmodule m n (N - 1 + t) := by
        intro ν hν
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hν
        have hν_eq : ν = μ' := by
          split_ifs at hν with h
          · exact h
          · exact absurd rfl hν
        subst hν_eq
        have hL1 := congr_arg degL hμ_eq; rw [hdeg.1, degL_add, degL_add, degL_single_inl, degL_single_inr] at hL1
        have hR1 := congr_arg degR hμ_eq; rw [hdeg.2, degR_add, degR_add, degR_single_inl, degR_single_inr] at hR1
        omega
      have hfac : (MvPolynomial.monomial μ (1 : ℂ) : MvPolynomial (Fin m ⊕ Fin n) ℂ) =
          (MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) *
          MvPolynomial.monomial μ' 1 := by
        rw [hμ_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
      rw [hfac]
      -- Use IH on `monomial μ' 1` and absorb `X_{i₀} Y_{j₀}` into each `b0 j ∈ T_{N-1}` via `hTN_step`!
      have hih := ih hμ'_mem
      refine Submodule.span_induction (p := fun y _ =>
        (MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) * y ∈
          Submodule.span ℂ (Set.range (genTerm (t + 1)))) ?_ ?_ ?_ ?_ hih
      · rintro _ ⟨⟨γ, j⟩, rfl⟩
        dsimp only [genTerm]
        have hprod_TN : (MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) * (b0 j).val ∈
            bidegSubmodule m n N := by
          have h1 := bidegSubmodule_mul (X_inl_mul_X_inr_mem_bidegOne i₀ j₀) (b0 j).property
          rwa [show 1 + (N - 1) = N by omega] at h1
        obtain ⟨q, hq_mem, hq_eq⟩ := hTN_step _ hprod_TN
        have hrearr : (MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) *
            ((∏ s : Fin r, B s ^ (γ.val s).val) * (b0 j).val) =
            ∑ s : Fin r, ((∏ u : Fin r, B u ^ (γ.val u).val) * B s) * q s := by
          have h1 : (MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) *
              ((∏ s : Fin r, B s ^ (γ.val s).val) * (b0 j).val) =
              (∏ s : Fin r, B s ^ (γ.val s).val) *
              ((MvPolynomial.X (Sum.inl i₀) * MvPolynomial.X (Sum.inr j₀)) * (b0 j).val) := by ring
          rw [h1, hq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hrearr]
        refine Submodule.sum_mem _ fun s _ => ?_
        -- Express `q s ∈ T_{N-1}` in basis `b0`, and absorb `B s` into `γ`!
        let γ' : Gamma (t + 1) :=
          ⟨fun u => if u = s then ⟨(γ.val s).val + 1, by have := (γ.val s).isLt; omega⟩
            else ⟨(γ.val u).val, by have := (γ.val u).isLt; omega⟩, by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            have hγ : ∑ u : Fin r, (γ.val u).val = t := (Finset.mem_filter.mp γ.property).2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
            have hsum_er : ∑ u ∈ Finset.univ.erase s,
                (if u = s then (⟨(γ.val s).val + 1, by have := (γ.val s).isLt; omega⟩ : Fin (t + 2))
                 else ⟨(γ.val u).val, by have := (γ.val u).isLt; omega⟩).val =
                ∑ u ∈ Finset.univ.erase s, (γ.val u).val := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hne : u ≠ s := (Finset.mem_erase.mp hu).1
              simp [hne]
            rw [hsum_er]
            have htot := Finset.add_sum_erase Finset.univ (fun u : Fin r => (γ.val u).val) (Finset.mem_univ s)
            simp only [↓reduceIte]; omega⟩
        have hBprod : (∏ u : Fin r, B u ^ (γ.val u).val) * B s = ∏ u : Fin r, B u ^ (γ'.val u).val := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
          symm
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
          have hhead : B s ^ (γ'.val s).val = B s ^ (γ.val s).val * B s := by
            simp [γ', pow_succ]
          have htail : ∏ u ∈ Finset.univ.erase s, B u ^ (γ'.val u).val =
              ∏ u ∈ Finset.univ.erase s, B u ^ (γ.val u).val := by
            refine Finset.prod_congr rfl fun u hu => ?_
            have hne : u ≠ s := (Finset.mem_erase.mp hu).1
            simp [γ', hne]
          rw [hhead, htail]; ring
        rw [hBprod]
        have hq_exp : q s = ∑ k' : Fin d0, b0.repr ⟨q s, hq_mem s⟩ k' • (b0 k').val := by
          have h1 := congr_arg Subtype.val (b0.sum_repr ⟨q s, hq_mem s⟩).symm
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
          exact h1
        rw [hq_exp, Finset.mul_sum]
        refine Submodule.sum_mem _ fun k' _ => ?_
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(γ', k'), rfl⟩)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  -- Step 6: Compare `finrank ℂ (bidegSubmodule m n (N - 1 + t))` vs `(Gamma t).card * d0` for large `t`!
  have hGamma_card : ∀ t : ℕ, (Gamma t).card ≤ (t + 1) ^ (r - 1) := by
    intro t
    let proj : Gamma t → (Fin (r - 1) → Fin (t + 1)) := fun γ u => γ.val ⟨u.val, by omega⟩
    have hproj_inj : Function.Injective proj := by
      intro γ₁ γ₂ heq
      apply Subtype.ext; ext s
      by_cases hs : s.val < r - 1
      · have h1 := congr_fun heq ⟨s.val, hs⟩
        exact congr_arg Fin.val h1
      · have hs_last : s = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; have := s.isLt; omega)
        rw [hs_last]
        have hsum1 : ∑ u : Fin r, (γ₁.val u).val = t := (Finset.mem_filter.mp γ₁.property).2
        have hsum2 : ∑ u : Fin r, (γ₂.val u).val = t := (Finset.mem_filter.mp γ₂.property).2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r))] at hsum1 hsum2
        have her : ∑ u ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r), (γ₁.val u).val =
            ∑ u ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r), (γ₂.val u).val := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp hu).1
          have hlt : u.val < r - 1 := by
            have := u.isLt; have hv : u.val ≠ r - 1 := fun e => hne (Fin.ext e); omega
          exact congr_arg Fin.val (congr_fun heq ⟨u.val, hlt⟩)
        omega
    have hle := Fintype.card_le_of_injective proj hproj_inj
    simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using hle
  -- Choose `q = max m n`, `K = d0 * (q + 1)^(m + n - 3) + 1`, `t = q * K`!
  let q : ℕ := max m n
  have hq_m : m ≤ q := le_max_left m n
  have hq_n : n ≤ q := le_max_right m n
  have hq_pos : 1 ≤ q := le_trans hm hq_m
  let K : ℕ := d0 * (q + 1) ^ (m + n - 3) + 1
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  let t : ℕ := q * K
  have hfin_big : FiniteDimensional ℂ (bidegSubmodule m n (N - 1 + t)) :=
    (finrank_bidegSubmodule_lower (k := N - 1 + t) hm hn).1
  have hlow := (finrank_bidegSubmodule_lower (k := N - 1 + t) hm hn).2
  -- Upper bound on `finrank ℂ (bidegSubmodule m n (N - 1 + t))` from `hspan_ind t`:
  have hup : Module.finrank ℂ (bidegSubmodule m n (N - 1 + t)) ≤ (Gamma t).card * d0 := by
    have hfin_span : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (genTerm t))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hmono := Submodule.finrank_mono (hspan_ind t)
    have hsp := finrank_span_le_card (R := ℂ) (Set.range (genTerm t))
    have hcard_rg : (Set.range (genTerm t)).toFinset.card ≤ Fintype.card (Gamma t × Fin d0) := by
      have h1 : (Set.range (genTerm t)).toFinset = Finset.univ.image (genTerm t) := by
        ext x; simp
      rw [h1]
      exact Finset.card_image_le
    have hcard_prod : Fintype.card (Gamma t × Fin d0) = (Gamma t).card * d0 := by
      simp [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  -- Compare `K^(m+n-2) ≤ hlow ≤ hup ≤ d0 * (t + 1)^(r - 1) ≤ d0 * ((q + 1) * K)^(m + n - 3) < K^(m + n - 2)`!
  have hKm : K ≤ (N - 1 + t) / m + 1 := by
    have h1 : m * K ≤ q * K := Nat.mul_le_mul_right K hq_m
    have h2 : m * K ≤ N - 1 + t := by dsimp [t]; omega
    have h3 : K ≤ (N - 1 + t) / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)
    omega
  have hKn : K ≤ (N - 1 + t) / n + 1 := by
    have h1 : n * K ≤ q * K := Nat.mul_le_mul_right K hq_n
    have h2 : n * K ≤ N - 1 + t := by dsimp [t]; omega
    have h3 : K ≤ (N - 1 + t) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)
    omega
  have hLHS : K ^ (m + n - 2) ≤ (N - 1 + t) / m + 1 ^ 0 * 0 +
      ((N - 1 + t) / m + 1) ^ (m - 1) * ((N - 1 + t) / n + 1) ^ (n - 1) := by
    have h1 : K ^ (m - 1) ≤ ((N - 1 + t) / m + 1) ^ (m - 1) := Nat.pow_le_pow_left hKm _
    have h2 : K ^ (n - 1) ≤ ((N - 1 + t) / n + 1) ^ (n - 1) := Nat.pow_le_pow_left hKn _
    have h3 : K ^ (m - 1) * K ^ (n - 1) = K ^ (m + n - 2) := by
      rw [← pow_add]; congr 1; omega
    have h4 := Nat.mul_le_mul h1 h2
    rw [h3] at h4
    omega
  have hLHS' : K ^ (m + n - 2) ≤ Module.finrank ℂ (bidegSubmodule m n (N - 1 + t)) := by
    have h1 : K ^ (m - 1) ≤ ((N - 1 + t) / m + 1) ^ (m - 1) := Nat.pow_le_pow_left hKm _
    have h2 : K ^ (n - 1) ≤ ((N - 1 + t) / n + 1) ^ (n - 1) := Nat.pow_le_pow_left hKn _
    have h3 : K ^ (m - 1) * K ^ (n - 1) = K ^ (m + n - 2) := by
      rw [← pow_add]; congr 1; omega
    exact le_trans (h3 ▸ Nat.mul_le_mul h1 h2) hlow
  have hr_le : r - 1 ≤ m + n - 3 := by omega
  have hmn3 : 1 ≤ m + n - 2 := by omega
  have hRHS : (Gamma t).card * d0 ≤ d0 * (q + 1) ^ (m + n - 3) * K ^ (m + n - 3) := by
    have h1 : (Gamma t).card ≤ (t + 1) ^ (r - 1) := hGamma_card t
    have h2 : (t + 1) ^ (r - 1) ≤ (t + 1) ^ (m + n - 3) :=
      Nat.pow_le_pow_right (by omega) hr_le
    have h3 : t + 1 ≤ (q + 1) * K := by dsimp [t]; nlinarith
    have h4 : (t + 1) ^ (m + n - 3) ≤ ((q + 1) * K) ^ (m + n - 3) := Nat.pow_le_pow_left h3 _
    rw [mul_pow] at h4
    have h5 : (Gamma t).card ≤ (q + 1) ^ (m + n - 3) * K ^ (m + n - 3) :=
      le_trans h1 (le_trans h2 h4)
    have h6 := Nat.mul_le_mul_right d0 h5
    linarith
  have hstrict : d0 * (q + 1) ^ (m + n - 3) * K ^ (m + n - 3) < K ^ (m + n - 2) := by
    have hpow : K ^ (m + n - 2) = K * K ^ (m + n - 3) := by
      conv_lhs => rw [show m + n - 2 = (m + n - 3) + 1 by omega, pow_succ']
    rw [hpow]
    have hKpow_pos : 0 < K ^ (m + n - 3) := pow_pos (by omega) _
    have hlt : d0 * (q + 1) ^ (m + n - 3) < K := by dsimp [K]; omega
    exact Nat.mul_lt_mul_of_pos_right hlt hKpow_pos
  omega

/-- **Theorem 1A (Square Two-Qudit Form, ALL `d ≥ 1`)**:
    For ANY two-qudit interaction `h : TwoQuditOp d` (no symmetry or PSD needed!) with
    `rank(h) = finrank ℂ (rowSpaceQ h) ≤ 2 * d - 2` (DOUBLE the `LowRankProduct` bound `d - 1`!),
    there exist nonzero single-qudit vectors `u, v : Qudit d` with `|u⟩ ⊗ |v⟩ ∈ opKerQ h`! -/
theorem exists_rankOne_of_rowRank_le {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (hrank : Module.finrank ℂ (rowSpaceQ h) ≤ 2 * d - 2) :
    ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  have hdim : Module.finrank ℂ (rowSpaceQ h : Submodule ℂ (Fin d × Fin d → ℂ)) + 2 ≤ d + d := by omega
  obtain ⟨u, v, hu, hv, h0⟩ := exists_rankOne_of_finrank_le hd hd (rowSpaceQ h) hdim
  refine ⟨u, v, hu, hv, ?_⟩
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro r hr
  simpa [dotProduct, tensorVecQ] using h0 r hr

/-- Equivalent kernel-dimension formulation: `(d - 1)^2 < finrank ℂ (opKerQ h)` implies existence
    of a nonzero rank-1 tensor `|u⟩ ⊗ |v⟩ ∈ opKerQ h`. -/
theorem exists_rankOne_of_dimKer_gt {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (hker : (d - 1) ^ 2 < Module.finrank ℂ (opKerQ h)) :
    ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  have hsum := finrank_opKerQ_add_rowSpaceQ h
  have hsq : (d - 1) ^ 2 + (2 * d - 1) = d * d := by
    zify [hd, show 1 ≤ 2 * d by omega]; ring
  exact exists_rankOne_of_rowRank_le hd h (by omega)

end SegreRankOne

/-! ### Part 2: Spatial-Reflection Symmetry (`S h S = h`), Exact Sharpness at `rank = 2d - 1`,
    Universal Checkerboard Theorem & Reflection-Symmetric Snake-Path Lifting (ALL `d ≥ 1`) -/

section ReflectionSymmetry

/-- The two-qudit spatial-reflection (SWAP) matrix `S |a, b⟩ = |b, a⟩`. -/
def swapMat (d : ℕ) : TwoQuditOp d :=
  Matrix.of fun p q => if p = (q.2, q.1) then 1 else 0

/-- Spatial-reflection symmetry predicate: `ker h` is closed under swapping the two sites
    (`v ∈ opKerQ h → vᵀ ∈ opKerQ h`). Strictly generalizes exchange-symmetry (`IsSymOpQ h`)
    and antisymmetry (`IsAntisymOpQ h`), capturing every reflection-invariant spin Hamiltonian. -/
def IsRefSymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, (fun p : Fin d × Fin d => v (p.2, p.1)) ∈ opKerQ h

lemma isRefSymOpQ_iff_opKerQ_revOp {d : ℕ} (h : TwoQuditOp d) :
    IsRefSymOpQ h ↔ opKerQ (revOp h) = opKerQ h := by
  constructor
  · intro href
    ext v
    rw [mem_opKerQ_revOp_iff]
    constructor
    · intro hv
      have h1 := href _ hv
      simpa using h1
    · intro hv
      exact href v hv
  · intro heq v hv
    rw [← heq, mem_opKerQ_revOp_iff] at hv
    exact hv

lemma isRefSymOpQ_of_swap_comm {d : ℕ} {h : TwoQuditOp d}
    (hcomm : swapMat d * h * swapMat d = h) : IsRefSymOpQ h := by
  intro v hv
  change h *ᵥ (fun p => v (p.2, p.1)) = 0
  have hSv : swapMat d *ᵥ v = fun p => v (p.2, p.1) := by
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, swapMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (b, a)]
    · simp
    · intro q _ hq
      have hne : (a, b) ≠ (q.2, q.1) := fun e => hq (Prod.ext (congr_arg Prod.snd e).symm (congr_arg Prod.fst e).symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hS2 : swapMat d * swapMat d = 1 := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (b, a)]
    · by_cases h1 : a = c ∧ b = e
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · simp only [true_and, one_mul, h1, ↓reduceIte]
        have h2 : ¬ (b = e ∧ a = c) := fun ⟨hbe, hac⟩ => h1 ⟨hac, hbe⟩
        simp [h2]
    · intro q _ hq
      have hne : ¬ (a = q.2 ∧ b = q.1) := fun ⟨h1, h2⟩ => hq (Prod.ext h2.symm h1.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcomm' : h * swapMat d = swapMat d * h := by
    calc h * swapMat d = (swapMat d * h * swapMat d) * swapMat d := by rw [hcomm]
      _ = swapMat d * h * (swapMat d * swapMat d) := by simp [Matrix.mul_assoc]
      _ = swapMat d * h := by rw [hS2, Matrix.mul_one]
  rw [← hSv, Matrix.mulVec_mulVec, hcomm', ← Matrix.mulVec_mulVec]
  change swapMat d *ᵥ (h *ᵥ v) = 0
  have hv0 : h *ᵥ v = 0 := hv
  rw [hv0, Matrix.mulVec_zero]

lemma isRefSymOpQ_of_isSymOpQ {d : ℕ} {h : TwoQuditOp d} (hsym : IsSymOpQ h) : IsRefSymOpQ h := by
  intro v hv
  have heq : (fun p : Fin d × Fin d => v (p.2, p.1)) = v := by
    ext ⟨a, b⟩; exact hsym v hv b a
  rwa [heq]

lemma isRefSymOpQ_of_isAntisymOpQ {d : ℕ} {h : TwoQuditOp d} (hanti : IsAntisymOpQ h) : IsRefSymOpQ h := by
  intro v hv
  have heq : (fun p : Fin d × Fin d => v (p.2, p.1)) = -v := by
    ext ⟨a, b⟩; exact hanti v hv b a
  rw [heq]; exact (opKerQ h).neg_mem hv

/-- Anti-diagonal relation vectors `r_s(i, j) = δ_{i + j, s}` (`s = 0, ..., 2d - 2`). -/
def antiDiagRel (d : ℕ) (s : Fin (2 * d - 1)) : TwoQudit d :=
  fun p => if p.1.val + p.2.val = s.val then 1 else 0

/-- Exact PSD spatial-reflection-symmetric operator of rank `2d - 1` (`dim K = (d - 1)²`)
    witnessing exact sharpness of `exists_rankOne_of_rowRank_le` for ALL `d ≥ 1`. -/
def antiDiagOp (d : ℕ) : TwoQuditOp d :=
  sumRankOneOpQ (antiDiagRel d)

/-- **Exact Sharpness of Segre Rank-1 Existence at `rank(h) = 2d - 1` (ALL `d ≥ 1`)**:
    `antiDiagOp d` is PSD, spatial-reflection-symmetric, has exact `rank = 2d - 1` and
    `dim(ker) = (d - 1)²`, and contains NO nonzero rank-1 tensor `u ⊗ v ∈ ker`! -/
theorem segre_rankOne_sharp (d : ℕ) (hd : 1 ≤ d) :
    (antiDiagOp d).PosSemidef ∧
    IsRefSymOpQ (antiDiagOp d) ∧
    Module.finrank ℂ (rowSpaceQ (antiDiagOp d)) = 2 * d - 1 ∧
    Module.finrank ℂ (opKerQ (antiDiagOp d)) = (d - 1) ^ 2 ∧
    (∀ u v : Qudit d, tensorVecQ u v ∈ opKerQ (antiDiagOp d) → u = 0 ∨ v = 0) := by
  classical
  have hpsd : (antiDiagOp d).PosSemidef := posSemidef_sumRankOneOpQ (antiDiagRel d)
  have hker_iff : ∀ w : TwoQudit d, w ∈ opKerQ (antiDiagOp d) ↔
      ∀ s : Fin (2 * d - 1), ∑ p : Fin d × Fin d, (if p.1.val + p.2.val = s.val then w p else 0) = 0 := by
    intro w
    rw [antiDiagOp, mem_opKerQ_sumRankOneOpQ_iff]
    refine forall_congr' fun s => ?_
    simp only [dotProduct, Pi.star_apply, antiDiagRel]
    refine Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_)
    split_ifs <;> simp
  have href : IsRefSymOpQ (antiDiagOp d) := by
    intro w hw
    rw [hker_iff] at hw ⊢
    intro s
    have hsw : (∑ p : Fin d × Fin d, if p.1.val + p.2.val = s.val then w (p.2, p.1) else 0) =
        ∑ p : Fin d × Fin d, if p.1.val + p.2.val = s.val then w p else 0 := by
      refine Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun ⟨a, b⟩ => ?_
      simp [add_comm]
    rw [hsw]; exact hw s
  -- Compute exact rank `= 2d - 1` by showing `{antiDiagRel d s}` is a basis of `rowSpaceQ (antiDiagOp d)`!
  have hrank : Module.finrank ℂ (rowSpaceQ (antiDiagOp d)) = 2 * d - 1 := by
    have hrow_eq : rowSpaceQ (antiDiagOp d) = Submodule.span ℂ (Set.range (antiDiagRel d)) := by
      -- Since `antiDiagRel d` is real (`star (r s) = r s`), `rowSpaceQ (∑ |r_s⟩⟨r_s|) = span {r_s}`!
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hvec : (antiDiagOp d)ᵀ.mulVecLin v =
            ∑ s : Fin (2 * d - 1), (antiDiagRel d s ⬝ᵥ v) • antiDiagRel d s := by
          ext p
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, antiDiagOp,
            sumRankOneOpQ, rankOneOpQ, Matrix.sum_apply, Matrix.of_apply, dotProduct,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hreal : ∀ q, star (antiDiagRel d s q) = antiDiagRel d s q := fun q => by
            dsimp [antiDiagRel]; split_ifs <;> simp
          simp_rw [hreal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hvec]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        -- Pick witness pair `(a_s, b_s)` with `a_s + b_s = s`:
        let a_s : Fin d := ⟨min s.val (d - 1), by omega⟩
        let b_s : Fin d := ⟨s.val - min s.val (d - 1), by omega⟩
        have hab : a_s.val + b_s.val = s.val := by dsimp [a_s, b_s]; omega
        refine ⟨Pi.single (a_s, b_s) 1, ?_⟩
        ext p
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, antiDiagOp,
          sumRankOneOpQ, rankOneOpQ, Matrix.sum_apply, Matrix.of_apply, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single (a_s, b_s)]
        · rw [Finset.sum_eq_single s]
          · have hreal : star (antiDiagRel d s p) = antiDiagRel d s p := by
              dsimp [antiDiagRel]; split_ifs <;> simp
            rw [hreal]; simp [antiDiagRel, hab]
          · intro s' _ hs'
            have hne : a_s.val + b_s.val ≠ s'.val := fun e => hs' (Fin.ext (hab.symm.trans e).symm)
            simp [antiDiagRel, hne]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · intro q _ hq; simp [hq]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hli : LinearIndependent ℂ (antiDiagRel d) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc s
      let a_s : Fin d := ⟨min s.val (d - 1), by omega⟩
      let b_s : Fin d := ⟨s.val - min s.val (d - 1), by omega⟩
      have hab : a_s.val + b_s.val = s.val := by dsimp [a_s, b_s]; omega
      have hv := congr_fun hc (a_s, b_s)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
      rw [Finset.sum_eq_single s] at hv
      · simpa [antiDiagRel, hab] using hv
      · intro s' _ hs'
        have hne : a_s.val + b_s.val ≠ s'.val := fun e => hs' (Fin.ext (hab.symm.trans e).symm)
        simp [antiDiagRel, hne]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    rw [hrow_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hker_dim : Module.finrank ℂ (opKerQ (antiDiagOp d)) = (d - 1) ^ 2 := by
    have hsum := finrank_opKerQ_add_rowSpaceQ (antiDiagOp d)
    have hsq : (d - 1) ^ 2 + (2 * d - 1) = d * d := by
      zify [hd, show 1 ≤ 2 * d by omega]; ring
    omega
  refine ⟨hpsd, href, hrank, hker_dim, fun u v huv => ?_⟩
  rw [hker_iff] at huv
  let U : Polynomial ℂ := ∑ i : Fin d, Polynomial.C (u i) * Polynomial.X ^ i.val
  let V : Polynomial ℂ := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ j.val
  have hcoeff_sum : ∀ (f : Fin d → Polynomial ℂ) (k : ℕ),
      (∑ i : Fin d, f i).coeff k = ∑ i : Fin d, (f i).coeff k := fun f k => by
    simp
  have hUcoeff : ∀ k : ℕ, U.coeff k = if hk : k < d then u ⟨k, hk⟩ else 0 := fun k => by
    dsimp only [U]
    rw [hcoeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hi
        · simp
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · exact absurd (h ▸ i.isLt) hk
      · simp
  have hVcoeff : ∀ k : ℕ, V.coeff k = if hk : k < d then v ⟨k, hk⟩ else 0 := fun k => by
    dsimp only [V]
    rw [hcoeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hj
        · simp
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · exact absurd (h ▸ j.isLt) hk
      · simp
  have hUV : U * V = 0 := by
    ext s
    rw [Polynomial.coeff_zero, Polynomial.coeff_mul]
    by_cases hs : s < 2 * d - 1
    · have hsum_eq : (∑ x ∈ Finset.antidiagonal s, U.coeff x.1 * V.coeff x.2) =
          ∑ p : Fin d × Fin d, if p.1.val + p.2.val = s then tensorVecQ u v p else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij_ne_zero (fun x _ hne => (⟨x.1, by
            by_contra h; rw [hUcoeff] at hne; simp [h] at hne⟩,
            ⟨x.2, by by_contra h; rw [hVcoeff] at hne; simp [h] at hne⟩))
          ?_ ?_ ?_ ?_
        · intro x hx _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.mem_antidiagonal.mp hx⟩
        · intro x₁ _ _ x₂ _ _ heq
          exact Prod.ext (congr_arg (fun p : Fin d × Fin d => p.1.val) heq)
            (congr_arg (fun p : Fin d × Fin d => p.2.val) heq)
        · intro p hp hne
          have hps : p.1.val + p.2.val = s := (Finset.mem_filter.mp hp).2
          refine ⟨(p.1.val, p.2.val), Finset.mem_antidiagonal.mpr hps, ?_, by ext <;> rfl⟩
          have hU1 : U.coeff p.1.val = u p.1 := by rw [hUcoeff]; simp [p.1.isLt]
          have hV2 : V.coeff p.2.val = v p.2 := by rw [hVcoeff]; simp [p.2.isLt]
          rw [hU1, hV2]
          exact hne
        · intro x _ hne
          have h1 : x.1 < d := by by_contra h; rw [hUcoeff] at hne; simp [h] at hne
          have h2 : x.2 < d := by by_contra h; rw [hVcoeff] at hne; simp [h] at hne
          have hU1 : U.coeff x.1 = u ⟨x.1, h1⟩ := by rw [hUcoeff]; simp [h1]
          have hV2 : V.coeff x.2 = v ⟨x.2, h2⟩ := by rw [hVcoeff]; simp [h2]
          exact congr_arg₂ (· * ·) hU1 hV2
      rw [hsum_eq]
      exact huv ⟨s, hs⟩
    · refine Finset.sum_eq_zero fun x hx => ?_
      have hxs : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < d
      · have h2 : ¬ x.2 < d := by omega
        rw [hVcoeff]; simp [h2]
      · rw [hUcoeff]; simp [h1]
  rcases mul_eq_zero.mp hUV with hU0 | hV0
  · left; ext i
    have hi := congr_arg (fun p : Polynomial ℂ => p.coeff i.val) hU0
    rw [hUcoeff, Polynomial.coeff_zero] at hi
    simpa [i.isLt] using hi
  · right; ext j
    have hj := congr_arg (fun p : Polynomial ℂ => p.coeff j.val) hV0
    rw [hVcoeff, Polynomial.coeff_zero] at hj
    simpa [j.isLt] using hj

/-- **Checkerboard Product State Engine**:
    Any pair of nonzero vectors `u, v` with `u ⊗ v ∈ ker hH ∩ ker hV` and `v ⊗ u ∈ ker hH ∩ ker hV`
    yields exact bipartite product ground states on ALL 2D open squares and ALL even 2D tori! -/
theorem checkerboard_2d_ff {d : ℕ} {hH hV : TwoQuditOp d} {u v : Qudit d}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hHuv : tensorVecQ u v ∈ opKerQ hH) (hHvu : tensorVecQ v u ∈ opKerQ hH)
    (hVuv : tensorVecQ u v ∈ opKerQ hV) (hVvu : tensorVecQ v u ∈ opKerQ hV) :
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ hH hV L) := by
  let vec (L : ℕ) : (Fin L × Fin L) → Qudit d :=
    fun p => if (p.1.val + p.2.val) % 2 = 0 then u else v
  have hne_vec : ∀ L, prodStateQ (vec L) ≠ 0 := fun L =>
    prodStateQ_ne_zero fun p => by dsimp [vec]; split_ifs <;> assumption
  have hstep : ∀ {L : ℕ} (h : TwoQuditOp d) (huv : tensorVecQ u v ∈ opKerQ h)
      (hvu : tensorVecQ v u ∈ opKerQ h) {p q : Fin L × Fin L}
      (hpq : p ≠ q) (hpar : (p.1.val + p.2.val) % 2 ≠ (q.1.val + q.2.val) % 2),
      applyTwoSiteQ h p q (prodStateQ (vec L)) = 0 := by
    intro L h huv hvu p q hpq hpar
    rw [applyTwoSiteQ_eq_zero_iff h hpq]
    intro t
    rw [sliceQ_prodStateQ (vec L) hpq t]
    refine (opKerQ h).smul_mem _ ?_
    dsimp [vec]
    by_cases hp0 : (p.1.val + p.2.val) % 2 = 0
    · have hq0 : (q.1.val + q.2.val) % 2 ≠ 0 := fun e => hpar (hp0.trans e.symm)
      simpa [hp0, hq0] using huv
    · have hq0 : (q.1.val + q.2.val) % 2 = 0 := by omega
      simpa [hp0, hq0] using hvu
  refine ⟨fun L => ⟨prodStateQ (vec L), hne_vec L, fun r c hc => ?_, fun r c hr => ?_⟩,
    fun L hL2 hEven => ⟨prodStateQ (vec L), hne_vec L, fun r c => ?_, fun r c => ?_⟩⟩
  · refine hstep hH hHuv hHvu ?_ (by dsimp; omega)
    intro e; have := congr_arg (fun p : Fin L × Fin L => p.2.val) e; simp at this
  · refine hstep hV hVuv hVvu ?_ (by dsimp; omega)
    intro e; have := congr_arg (fun p : Fin L × Fin L => p.1.val) e; simp at this
  · rcases hEven with ⟨m, hm⟩
    have hne : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro e; have hv' := congr_arg (fun p : Fin L × Fin L => p.2.val) e; dsimp at hv'
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv'; omega
    refine hstep hH hHuv hHvu hne ?_
    dsimp only
    by_cases hlt : c.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : c.val + 1 = L := by omega
      rw [this, Nat.mod_self]; omega
  · rcases hEven with ⟨m, hm⟩
    have hne : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := by
      intro e; have hv' := congr_arg (fun p : Fin L × Fin L => p.1.val) e; dsimp at hv'
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
      · have : r.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv'; omega
    refine hstep hV hVuv hVvu hne ?_
    dsimp only
    by_cases hlt : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : r.val + 1 = L := by omega
      rw [this, Nat.mod_self]; omega

/-- 1D checkerboard engine (all open chains + all even periodic rings). -/
theorem checkerboard_1d_ff {d : ℕ} {h : TwoQuditOp d} {u v : Qudit d}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : tensorVecQ u v ∈ opKerQ h) (hvu : tensorVecQ v u ∈ opKerQ h) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) := by
  let vec (L : ℕ) : Fin L → Qudit d := fun i => if i.val % 2 = 0 then u else v
  have hne_vec : ∀ L, prodStateQ (vec L) ≠ 0 := fun L =>
    prodStateQ_ne_zero fun i => by dsimp [vec]; split_ifs <;> assumption
  have hstep : ∀ {L : ℕ} {i j : Fin L} (hij : i ≠ j) (hpar : i.val % 2 ≠ j.val % 2),
      applyTwoSiteQ h i j (prodStateQ (vec L)) = 0 := by
    intro L i j hij hpar
    rw [applyTwoSiteQ_eq_zero_iff h hij]; intro t
    rw [sliceQ_prodStateQ (vec L) hij t]
    refine (opKerQ h).smul_mem _ ?_
    dsimp [vec]
    by_cases hi0 : i.val % 2 = 0
    · have hj0 : j.val % 2 ≠ 0 := fun e => hpar (hi0.trans e.symm)
      simpa [hi0, hj0] using huv
    · have hj0 : j.val % 2 = 0 := by omega
      simpa [hi0, hj0] using hvu
  refine ⟨fun L => ⟨prodStateQ (vec L), hne_vec L, fun i hi =>
      hstep (by intro e; have := congr_arg Fin.val e; simp at this) (by dsimp; omega)⟩,
    fun L hL2 hEven => ⟨prodStateQ (vec L), hne_vec L, fun i => ?_⟩⟩
  rcases hEven with ⟨m, hm⟩
  have hne : i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro e; have hv' := congr_arg Fin.val e; dsimp at hv'
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv'; omega
  refine hstep hne ?_
  dsimp only
  by_cases hlt : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have : i.val + 1 = L := by omega
    rw [this, Nat.mod_self]; omega

/-- **Theorem 1B (Universal Spatial-Reflection-Symmetric Checkerboard Theorem, ALL `d ≥ 1`)**:
    For EVERY spatial-reflection-symmetric interaction `h` (`IsRefSymOpQ h`, in particular whenever
    `S h S = h`) with `rank(h) ≤ 2d - 2` (DOUBLE the `LowRankProduct` threshold!), there exist
    nonzero `u, v` with `u ⊗ v, v ⊗ u ∈ ker h`, making `h` frustration-free on:
    - ALL 1D open chains (`∀ L`),
    - ALL even 1D periodic rings (`∀ L ≥ 2, Even L`),
    - ALL isotropic 2D open squares (`∀ L`), and
    - ALL even isotropic 2D periodic tori (`∀ L ≥ 2, Even L`)! -/
theorem refSym_low_rank_ff {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (href : IsRefSymOpQ h) (hrank : Module.finrank ℂ (rowSpaceQ h) ≤ 2 * d - 2) :
    (∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h) ∧
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ h h L) := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_rankOne_of_rowRank_le hd h hrank
  have hvu : tensorVecQ v u ∈ opKerQ h := by
    have h1 := href (tensorVecQ u v) huv
    convert h1 using 1
    ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  have h1d := checkerboard_1d_ff hu hv huv hvu
  have h2d := checkerboard_2d_ff hu hv huv hvu huv hvu
  exact ⟨⟨u, v, hu, hv, huv, hvu⟩, h1d.1, h1d.2, h2d.1, h2d.2⟩

/-- **Anisotropic 2D Reflection-Symmetric Checkerboard Theorem (ALL `d ≥ 1`)**:
    For ANY pair of spatial-reflection-symmetric interactions `(hH, hV)` with
    `rank(hH) + rank(hV) ≤ 2d - 2`, there exist nonzero `u, v` with
    `u ⊗ v, v ⊗ u ∈ ker hH ∩ ker hV`, yielding 2D open FF for ALL `L` and
    2D periodic FF for ALL even `L ≥ 2`! -/
theorem refSym_2d_anisotropic_ff {d : ℕ} (hd : 1 ≤ d) (hH hV : TwoQuditOp d)
    (hrefH : IsRefSymOpQ hH) (hrefV : IsRefSymOpQ hV)
    (hrank : Module.finrank ℂ (rowSpaceQ hH) + Module.finrank ℂ (rowSpaceQ hV) ≤ 2 * d - 2) :
    (∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ hH ∧ tensorVecQ v u ∈ opKerQ hH ∧
      tensorVecQ u v ∈ opKerQ hV ∧ tensorVecQ v u ∈ opKerQ hV) ∧
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ hH hV L) := by
  let R := rowSpaceQ hH ⊔ rowSpaceQ hV
  have hdimR : Module.finrank ℂ R + 2 ≤ d + d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpaceQ hH) (rowSpaceQ hV)
    dsimp [R]; omega
  obtain ⟨u, v, hu, hv, h0⟩ := exists_rankOne_of_finrank_le hd hd R hdimR
  have hHuv : tensorVecQ u v ∈ opKerQ hH := by
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr; simpa [dotProduct, tensorVecQ] using h0 r (Submodule.mem_sup_left hr)
  have hVuv : tensorVecQ u v ∈ opKerQ hV := by
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr; simpa [dotProduct, tensorVecQ] using h0 r (Submodule.mem_sup_right hr)
  have hHvu : tensorVecQ v u ∈ opKerQ hH := by
    convert hrefH _ hHuv using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  have hVvu : tensorVecQ v u ∈ opKerQ hV := by
    convert hrefV _ hVuv using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  have h2d := checkerboard_2d_ff hu hv hHuv hHvu hVuv hVvu
  exact ⟨⟨u, v, hu, hv, hHuv, hHvu, hVuv, hVvu⟩, h2d.1, h2d.2⟩

/-- Helper: under spatial-reflection symmetry, `applyTwoSiteQ h u w ψ = 0 ↔ applyTwoSiteQ h w u ψ = 0`. -/
lemma applyTwoSiteQ_refSym_comm {d : ℕ} {V : Type*} [DecidableEq V] {h : TwoQuditOp d}
    (href : IsRefSymOpQ h) {u w : V} (huw : u ≠ w) {ψ : QState d V}
    (h0 : applyTwoSiteQ h u w ψ = 0) : applyTwoSiteQ h w u ψ = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h huw.symm]
  have hsat := (applyTwoSiteQ_eq_zero_iff h huw ψ).mp h0
  intro t
  have hslice : sliceQ ψ w u t = (fun p : Fin d × Fin d => sliceQ ψ u w t (p.2, p.1)) := by
    ext ⟨a, b⟩; simp only [sliceQ]; congr 1; ext x; simp only [setTwoQ]
    by_cases hxu : x = u
    · subst hxu; simp [huw]
    · by_cases hxw : x = w
      · subst hxw; simp [hxu]
      · simp [hxu, hxw]
  rw [hslice]
  exact href _ (hsat t)

/-- **Universal Reflection-Symmetric Snake-Path Lifting (ALL `d ≥ 1`)**:
    Generalizes `BosonicUpper`'s snake-path lifting from bosonic interactions to EVERY
    spatial-reflection-symmetric interaction `h`: 2D open FF on `L × L` implies 1D open FF on `L²`! -/
theorem isFF1DOpenQ_mul_of_isFF2DOpenQ_refSym {d L : ℕ} (hL : 0 < L) {h : TwoQuditOp d}
    (href : IsRefSymOpQ h) (h2d : IsFF2DOpenQ h h L) :
    IsFF1DOpenQ h (L * L) := by
  rcases h2d with ⟨ψ, hψ_ne, hHsat, hVsat⟩
  let e := snakeEquiv L hL
  let φ : QState d (Fin (L * L)) := fun s => ψ (s ∘ e.symm)
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hψ_ne; ext t
    have hv := congr_fun h0 (t ∘ e)
    have hcomp : (t ∘ e) ∘ e.symm = t := by ext p; simp
    simpa [φ, hcomp] using hv
  refine ⟨φ, hφ_ne, fun i hi => ?_⟩
  let i1 : Fin (L * L) := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro eq; have := congr_arg Fin.val eq; dsimp [i1] at this; omega
  have hne_e : e i ≠ e i1 := fun eq => hne (e.injective eq)
  have hedge : applyTwoSiteQ h (e i) (e i1) ψ = 0 := by
    by_cases hlast : i.val % L + 1 < L
    · have hdiv : (i.val + 1) / L = i.val / L := by
        have h1 : i.val + 1 = L * (i.val / L) + (i.val % L + 1) := by
          have := Nat.div_add_mod i.val L; omega
        rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlast, add_zero]
      have hmod : (i.val + 1) % L = i.val % L + 1 := by
        have h1 : i.val + 1 = (i.val / L) * L + (i.val % L + 1) := by
          have := Nat.div_add_mod i.val L; rw [mul_comm] at this; omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlast]
      by_cases heven : (i.val / L) % 2 = 0
      · have he1 : e i1 = ((e i).1, ⟨(e i).2.val + 1, by simp [e, snakeEquiv, heven, hlast]⟩) := by
          ext <;> simp [e, snakeEquiv, i1, hdiv, hmod, heven]
        rw [he1]
        exact hHsat (e i).1 (e i).2 (by simp [e, snakeEquiv, heven, hlast])
      · have hc : (e i1).2.val + 1 < L := by
          simp only [e, snakeEquiv, i1, Equiv.coe_fn_mk, hdiv, hmod, heven, ↓reduceIte]; omega
        have he0 : e i = ((e i1).1, ⟨(e i1).2.val + 1, hc⟩) := by
          ext <;> simp [e, snakeEquiv, i1, hdiv, hmod, heven]; omega
        rw [he0]
        exact applyTwoSiteQ_refSym_comm href (by intro eq; exact hne_e (by rw [he0]; exact eq.symm))
          (hHsat (e i1).1 (e i1).2 hc)
    · have hmod_i : i.val % L = L - 1 := by have := Nat.mod_lt i.val hL; omega
      have hLsub : L - 1 + 1 = L := Nat.sub_add_cancel hL
      have hdiv : (i.val + 1) / L = i.val / L + 1 := by
        have h1 : i.val + 1 = L * (i.val / L + 1) + 0 := by
          calc i.val + 1 = L * (i.val / L) + i.val % L + 1 := by rw [Nat.div_add_mod]
            _ = L * (i.val / L) + (L - 1 + 1) := by rw [hmod_i, add_assoc]
            _ = L * (i.val / L + 1) + 0 := by rw [hLsub]; ring
        rw [h1, Nat.mul_add_div hL, Nat.zero_div, add_zero]
      have hmod : (i.val + 1) % L = 0 := by
        have h1 : i.val + 1 = (i.val / L + 1) * L + 0 := by
          calc i.val + 1 = L * (i.val / L) + i.val % L + 1 := by rw [Nat.div_add_mod]
            _ = L * (i.val / L) + (L - 1 + 1) := by rw [hmod_i, add_assoc]
            _ = (i.val / L + 1) * L + 0 := by rw [hLsub]; ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.zero_mod]
      have hr : (e i).1.val + 1 < L := by
        have hlt := (e i1).1.isLt
        simpa [e, snakeEquiv, i1, hdiv] using hlt
      have he1 : e i1 = (⟨(e i).1.val + 1, hr⟩, (e i).2) := by
        ext
        · simp [e, snakeEquiv, i1, hdiv]
        · simp only [e, snakeEquiv, i1, Equiv.coe_fn_mk, hdiv, hmod, hmod_i]
          by_cases heven : (i.val / L) % 2 = 0
          · have hodd : (i.val / L + 1) % 2 ≠ 0 := by omega
            simp [heven, hodd]
          · have heven' : (i.val / L + 1) % 2 = 0 := by omega
            simp [heven, heven']
      rw [he1]
      exact hVsat (e i).1 (e i).2 hr
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  have hsat := (applyTwoSiteQ_eq_zero_iff h hne_e ψ).mp hedge
  intro t
  have hslice : sliceQ φ i i1 t = sliceQ ψ (e i) (e i1) (t ∘ e.symm) := by
    ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext p
    simp only [Function.comp_apply, setTwoQ]
    by_cases h1 : e.symm p = i
    · have hp1 : p = e i := by rw [← h1, Equiv.apply_symm_apply]
      simp [hp1]
    · have hp1 : p ≠ e i := fun eq => h1 (by rw [eq, Equiv.symm_apply_apply])
      by_cases h2 : e.symm p = i1
      · have hp2 : p = e i1 := by rw [← h2, Equiv.apply_symm_apply]
        simp [hp2]
      · have hp2 : p ≠ e i1 := fun eq => h2 (by rw [eq, Equiv.symm_apply_apply])
        simp [h1, hp1, h2, hp2]
  rw [hslice]
  exact hsat (t ∘ e.symm)

end ReflectionSymmetry

/-! ### Part 3: Universal Quantum Shearer / Line-Graph Matching Theorem & Quadratic-Rank Universality
    (1D Periodic `4r ≤ d²` AND 2D Open & Periodic `12r ≤ d²` / Anisotropic `4(2r_H+r_V), 4(r_H+2r_V) ≤ d²`) -/

section QuantumShearer

/-- An edge-labeled interaction graph on finite vertex set `V` and edge index type `E`. -/
structure EdgeGraph (d : ℕ) (V E : Type*) where
  fst : E → V
  snd : E → V
  ne : ∀ e : E, fst e ≠ snd e
  op : E → TwoQuditOp d

/-- Ground space of a subset `S ⊆ E` of local two-qudit constraints on `QState d V`. -/
def graphGroundSpace {d : ℕ} {V E : Type*} [DecidableEq V]
    (G : EdgeGraph d V E) (S : Finset E) : Submodule ℂ (QState d V) where
  carrier := { ψ | ∀ e ∈ S, applyTwoSiteQ (G.op e) (G.fst e) (G.snd e) ψ = 0 }
  add_mem' {ψ₁ ψ₂} h₁ h₂ e he := by
    rw [applyTwoSiteQ_eq_zero_iff (G.op e) (G.ne e)]
    have s₁ := (applyTwoSiteQ_eq_zero_iff (G.op e) (G.ne e) ψ₁).mp (h₁ e he)
    have s₂ := (applyTwoSiteQ_eq_zero_iff (G.op e) (G.ne e) ψ₂).mp (h₂ e he)
    intro t
    have hslice : sliceQ (ψ₁ + ψ₂) (G.fst e) (G.snd e) t =
        sliceQ ψ₁ (G.fst e) (G.snd e) t + sliceQ ψ₂ (G.fst e) (G.snd e) t := rfl
    rw [hslice]; exact (opKerQ _).add_mem (s₁ t) (s₂ t)
  zero_mem' e _ := by ext s; simp [applyTwoSiteQ]
  smul_mem' c {ψ} hψ e he := by
    rw [applyTwoSiteQ_eq_zero_iff (G.op e) (G.ne e)]
    have s₁ := (applyTwoSiteQ_eq_zero_iff (G.op e) (G.ne e) ψ).mp (hψ e he)
    intro t
    have hslice : sliceQ (c • ψ) (G.fst e) (G.snd e) t =
        c • sliceQ ψ (G.fst e) (G.snd e) t := rfl
    rw [hslice]; exact (opKerQ _).smul_mem c (s₁ t)

/-- Two edges conflict in the line graph iff they share an endpoint. -/
def edgesConflict {d : ℕ} {V E : Type*} (G : EdgeGraph d V E) (e f : E) : Prop :=
  G.fst e = G.fst f ∨ G.fst e = G.snd f ∨ G.snd e = G.fst f ∨ G.snd e = G.snd f

instance {d : ℕ} {V E : Type*} [DecidableEq V] (G : EdgeGraph d V E) (e f : E) :
    Decidable (edgesConflict G e f) := by
  unfold edgesConflict; infer_instance

/-- A subset `M : Finset E` is a matching iff no two distinct edges in `M` share a vertex. -/
def IsMatching {d : ℕ} {V E : Type*} (G : EdgeGraph d V E) (M : Finset E) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ edgesConflict G e f

instance {d : ℕ} {V E : Type*} [DecidableEq V] [DecidableEq E] (G : EdgeGraph d V E) (M : Finset E) :
    Decidable (IsMatching G M) := by
  unfold IsMatching; infer_instance

/-- Rational rank-fraction weight `p_e = rank(h_e) / d²` of edge `e`. -/
noncomputable def edgeWeight {d : ℕ} {V E : Type*} (G : EdgeGraph d V E) (e : E) : ℚ :=
  (Module.finrank ℂ (rowSpaceQ (G.op e)) : ℚ) / ((d * d : ℕ) : ℚ)

/-- Alternating matching polynomial `Ξ(S) = ∑_{M ⊆ S matching} (-1)^|M| ∏_{e ∈ M} p_e`
    (the independence polynomial of the line graph `L(S)` evaluated at `-p`). -/
noncomputable def matchPoly {d : ℕ} {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph d V E) (p : E → ℚ) (S : Finset E) : ℚ :=
  ∑ M ∈ S.powerset.filter (IsMatching G), (-1 : ℚ) ^ M.card * ∏ e ∈ M, p e

/-- Closed line-graph neighborhood of `e` inside `S`. -/
def closedNbhd {d : ℕ} {V E : Type*} [DecidableEq V] (G : EdgeGraph d V E)
    (S : Finset E) (e : E) : Finset E :=
  S.filter (fun f => edgesConflict G e f)

lemma mem_closedNbhd_self {d : ℕ} {V E : Type*} [DecidableEq V] (G : EdgeGraph d V E)
    {S : Finset E} {e : E} (he : e ∈ S) : e ∈ closedNbhd G S e :=
  Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩

lemma matchPoly_empty {d : ℕ} {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph d V E) (p : E → ℚ) : matchPoly G p ∅ = 1 := by
  have h : (∅ : Finset E).powerset.filter (IsMatching G) = {∅} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl e he; simp at he
  rw [matchPoly, h, Finset.sum_singleton]; norm_num

/-- Fundamental deletion-contraction identity for the matching polynomial `Ξ(S)`:
    `Ξ(S) = Ξ(S \ {e}) - p_e * Ξ(S \ N[e])`. -/
lemma matchPoly_erase {d : ℕ} {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph d V E) (p : E → ℚ) {S : Finset E} {e : E} (he : e ∈ S) :
    matchPoly G p S =
      matchPoly G p (S.erase e) - p e * matchPoly G p (S \ closedNbhd G S e) := by
  unfold matchPoly
  let allM := S.powerset.filter (IsMatching G)
  have hsplit : ∑ M ∈ allM, (-1 : ℚ) ^ M.card * ∏ f ∈ M, p f =
      (∑ M ∈ allM.filter (fun M => e ∉ M), (-1 : ℚ) ^ M.card * ∏ f ∈ M, p f) +
      (∑ M ∈ allM.filter (fun M => e ∈ M), (-1 : ℚ) ^ M.card * ∏ f ∈ M, p f) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h1 : allM.filter (fun M => e ∉ M) = (S.erase e).powerset.filter (IsMatching G) := by
    ext M; simp only [allM, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    tauto
  have h2 : (∑ M ∈ allM.filter (fun M => e ∈ M), (-1 : ℚ) ^ M.card * ∏ f ∈ M, p f) =
      - (p e * ∑ M' ∈ (S \ closedNbhd G S e).powerset.filter (IsMatching G),
          (-1 : ℚ) ^ M'.card * ∏ f ∈ M', p f) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun M _ => M.erase e) ?_ ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter] at hM
      rcases hM with ⟨hMall, heM⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hMall ⊢
      refine ⟨fun f hf => ?_, fun f₁ hf₁ f₂ hf₂ hne =>
        hMall.2 f₁ (Finset.mem_of_mem_erase hf₁) f₂ (Finset.mem_of_mem_erase hf₂) hne⟩
      have hfM : f ∈ M := Finset.mem_of_mem_erase hf
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      rw [Finset.mem_sdiff]
      refine ⟨hMall.1 hfM, fun hc => ?_⟩
      exact hMall.2 e heM f hfM hfe.symm (Finset.mem_filter.mp hc).2
    · intro M₁ hM₁ M₂ hM₂ heq
      have he1 : e ∈ M₁ := (Finset.mem_filter.mp hM₁).2
      have he2 : e ∈ M₂ := (Finset.mem_filter.mp hM₂).2
      rw [← Finset.insert_erase he1, ← Finset.insert_erase he2, heq]
    · intro M' hM'
      rw [Finset.mem_filter, Finset.mem_powerset] at hM'
      have he_not : e ∉ M' := fun hm => (Finset.mem_sdiff.mp (hM'.1 hm)).2 (mem_closedNbhd_self G he)
      refine ⟨insert e M', ?_, Finset.erase_insert he_not⟩
      rw [Finset.mem_filter]
      refine ⟨?_, Finset.mem_insert_self e M'⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset he (fun f hf => (Finset.mem_sdiff.mp (hM'.1 hf)).1), ?_⟩
      intro f₁ hf₁ f₂ hf₂ hne
      rcases Finset.mem_insert.mp hf₁ with heq1 | hf₁' <;>
        rcases Finset.mem_insert.mp hf₂ with heq2 | hf₂'
      · exact absurd (heq1.trans heq2.symm) hne
      · rw [heq1]
        exact fun hc => (Finset.mem_sdiff.mp (hM'.1 hf₂')).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hM'.1 hf₂')).1, hc⟩)
      · rw [heq2]
        intro hc
        have hc' : edgesConflict G e f₁ := by
          unfold edgesConflict at hc ⊢; tauto
        exact (Finset.mem_sdiff.mp (hM'.1 hf₁')).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hM'.1 hf₁')).1, hc'⟩)
      · exact hM'.2 f₁ hf₁' f₂ hf₂' hne
    · intro M hM
      have heM : e ∈ M := (Finset.mem_filter.mp hM).2
      have hcard : M.card = (M.erase e).card + 1 := (Finset.card_erase_add_one heM).symm
      rw [hcard, pow_succ, ← Finset.mul_prod_erase M p heM]
      ring
  rw [h1, h2]; ring

/-- Exact tensor-factorization identity for disjoint supports: if every edge in `A` is disjoint
    from both endpoints `{u, w}` of `e`, then `dim G(A ∪ {e}) = (1 - p_e) * dim G(A)`. -/
private lemma finrank_graphGroundSpace_disjoint_insert {d : ℕ} {V E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E] (hd : 1 ≤ d)
    (G : EdgeGraph d V E) (A : Finset E) (e : E)
    (hdisj : ∀ f ∈ A, ¬ edgesConflict G e f) :
    (Module.finrank ℂ (graphGroundSpace G (insert e A)) : ℚ) =
      (1 - edgeWeight G e) * (Module.finrank ℂ (graphGroundSpace G A) : ℚ) := by
  classical
  -- Split `V` into `{u, w}` and `V_rest := {x : V | x ≠ u ∧ x ≠ w}`!
  let u := G.fst e
  let w := G.snd e
  have huw : u ≠ w := G.ne e
  let Vrest := { x : V // x ≠ u ∧ x ≠ w }
  let splitCfg : (V → Fin d) ≃ (Fin d × Fin d) × (Vrest → Fin d) :=
    { toFun := fun s => ((s u, s w), fun x => s x.val)
      invFun := fun p x =>
        if h1 : x = u then p.1.1
        else if h2 : x = w then p.1.2
        else p.2 ⟨x, h1, h2⟩
      left_inv := fun s => by ext x; simp only; split_ifs with h1 h2; subst h1; rfl; subst h2; rfl; rfl
      right_inv := fun ⟨⟨a, b⟩, r⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp [huw.symm])) ?_
        ext x; simp [x.2.1, x.2.2] }
  -- Define `GA_rest ≤ QState d Vrest` (functions on `Vrest` satisfying all constraints in `A`)!
  let liftA (f : TwoQudit d) (g : QState d Vrest) : QState d V :=
    fun s => f (s u, s w) * g (fun x => s x.val)
  let GA_rest : Submodule ℂ (QState d Vrest) :=
    { carrier := { g | ∀ f : TwoQudit d, liftA f g ∈ graphGroundSpace G A }
      add_mem' {g₁ g₂} h₁ h₂ f := by
        have heq : liftA f (g₁ + g₂) = liftA f g₁ + liftA f g₂ := by
          ext s; simp [liftA, mul_add]
        rw [heq]; exact (graphGroundSpace G A).add_mem (h₁ f) (h₂ f)
      zero_mem' f := by
        have heq : liftA f 0 = 0 := by ext s; simp [liftA]
        rw [heq]; exact (graphGroundSpace G A).zero_mem
      smul_mem' c {g} hg f := by
        have heq : liftA f (c • g) = c • liftA f g := by
          ext s; simp [liftA]; ring
        rw [heq]; exact (graphGroundSpace G A).smul_mem c (hg f) }
  -- For ANY `ψ : QState d V`, show:
  -- (1) `ψ ∈ graphGroundSpace G A ↔ ∀ ab : Fin d × Fin d, (fun r => ψ (splitCfg.symm (ab, r))) ∈ GA_rest`
  -- (2) `ψ ∈ graphGroundSpace G (insert e A) ↔ (∀ r, (fun ab => ψ (splitCfg.symm (ab, r))) ∈ opKerQ (G.op e)) ∧ ...`
  have hmem_A : ∀ ψ : QState d V, ψ ∈ graphGroundSpace G A ↔
      ∀ ab : Fin d × Fin d, (fun r : Vrest → Fin d => ψ (splitCfg.symm (ab, r))) ∈ GA_rest := by
    intro ψ
    constructor
    · intro hψ ab f edge hedge
      have hnc := hdisj edge hedge
      have hfu : G.fst edge ≠ u := fun eq => hnc (Or.inl eq.symm)
      have hfw : G.fst edge ≠ w := fun eq => hnc (Or.inr (Or.inr (Or.inl eq.symm)))
      have hsu : G.snd edge ≠ u := fun eq => hnc (Or.inr (Or.inl eq.symm))
      have hsw : G.snd edge ≠ w := fun eq => hnc (Or.inr (Or.inr (Or.inr eq.symm)))
      rw [applyTwoSiteQ_eq_zero_iff (G.op edge) (G.ne edge)]
      have hsat := (applyTwoSiteQ_eq_zero_iff (G.op edge) (G.ne edge) ψ).mp (hψ edge hedge)
      intro t
      have hslice : sliceQ (liftA f (fun r => ψ (splitCfg.symm (ab, r)))) (G.fst edge) (G.snd edge) t =
          f (t u, t w) • sliceQ ψ (G.fst edge) (G.snd edge) (splitCfg.symm (ab, fun x => t x.val)) := by
        ext ⟨a, b⟩
        simp only [sliceQ, liftA, Pi.smul_apply, smul_eq_mul]
        have htu : setTwoQ t (G.fst edge) (G.snd edge) a b u = t u := by simp [setTwoQ, hfu.symm, hsu.symm]
        have htw : setTwoQ t (G.fst edge) (G.snd edge) a b w = t w := by simp [setTwoQ, hfw.symm, hsw.symm]
        rw [htu, htw]; congr 2; ext x
        simp only [splitCfg, Equiv.coe_fn_symm_mk, setTwoQ]
        by_cases hxu : x = u
        · subst hxu; simp [hfu.symm, hsu.symm]
        · by_cases hxw : x = w
          · subst hxw; simp [hxu, hfw.symm, hsw.symm]
          · simp [hxu, hxw]
      rw [hslice]
      exact (opKerQ _).smul_mem _ (hsat _)
    · intro hall edge hedge
      have hnc := hdisj edge hedge
      have hfu : G.fst edge ≠ u := fun eq => hnc (Or.inl eq.symm)
      have hfw : G.fst edge ≠ w := fun eq => hnc (Or.inr (Or.inr (Or.inl eq.symm)))
      have hsu : G.snd edge ≠ u := fun eq => hnc (Or.inr (Or.inl eq.symm))
      have hsw : G.snd edge ≠ w := fun eq => hnc (Or.inr (Or.inr (Or.inr eq.symm)))
      rw [applyTwoSiteQ_eq_zero_iff (G.op edge) (G.ne edge)]
      intro t
      have h1 := hall (t u, t w) (fun _ => 1) edge hedge
      have hsat := (applyTwoSiteQ_eq_zero_iff (G.op edge) (G.ne edge) _).mp h1 t
      have hslice : sliceQ (liftA (fun _ => 1) (fun r => ψ (splitCfg.symm ((t u, t w), r))))
          (G.fst edge) (G.snd edge) t = sliceQ ψ (G.fst edge) (G.snd edge) t := by
        ext ⟨a, b⟩; simp only [sliceQ, liftA, one_mul]; congr 1; ext x
        simp only [splitCfg, Equiv.coe_fn_symm_mk, setTwoQ]
        by_cases hxu : x = u
        · subst hxu; simp [hfu.symm, hsu.symm]
        · by_cases hxw : x = w
          · subst hxw; simp [hxu, hfw.symm, hsw.symm]
          · simp [hxu, hxw]
      rwa [hslice] at hsat
  -- Hence `graphGroundSpace G A ≃ₗ[ℂ] (Fin d × Fin d → GA_rest)` (`dim = d² * dim GA_rest`)!
  let eA : graphGroundSpace G A ≃ₗ[ℂ] (Fin d × Fin d → GA_rest) :=
    { toFun := fun ψ ab => ⟨fun r => ψ.val (splitCfg.symm (ab, r)), (hmem_A ψ.val).mp ψ.property ab⟩
      invFun := fun F =>
        ⟨fun s => (F (s u, s w)).val (fun x => s x.val),
          (hmem_A _).mpr fun ⟨a, b⟩ => by
            convert (F (a, b)).property using 1
            ext r
            have happ := splitCfg.apply_symm_apply ((a, b), r)
            have h1 : (splitCfg.symm ((a, b), r) u, splitCfg.symm ((a, b), r) w) = (a, b) :=
              congr_arg Prod.fst happ
            have h2 : (fun x : Vrest => splitCfg.symm ((a, b), r) x.val) = r :=
              congr_arg Prod.snd happ
            rw [h1, h2]⟩
      left_inv := fun ψ => by
        apply Subtype.ext; ext s; dsimp only
        have heq : splitCfg.symm ((s u, s w), fun x : Vrest => s x.val) = s := splitCfg.symm_apply_apply s
        rw [heq]
      right_inv := fun F => by
        ext ⟨a, b⟩ r
        have happ := splitCfg.apply_symm_apply ((a, b), r)
        have h1 : (splitCfg.symm ((a, b), r) u, splitCfg.symm ((a, b), r) w) = (a, b) :=
          congr_arg Prod.fst happ
        have h2 : (fun x : Vrest => splitCfg.symm ((a, b), r) x.val) = r :=
          congr_arg Prod.snd happ
        dsimp only
        rw [h1, h2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdimA : Module.finrank ℂ (graphGroundSpace G A) = (d * d) * Module.finrank ℂ GA_rest := by
    rw [eA.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  -- And `graphGroundSpace G (insert e A) ≃ₗ[ℂ] (Fin (dim GA_rest) → opKerQ (G.op e))`!
  let kA := Module.finrank ℂ GA_rest
  let bA : Module.Basis (Fin kA) ℂ GA_rest := Module.finBasis ℂ GA_rest
  let eIns : graphGroundSpace G (insert e A) ≃ₗ[ℂ] (Fin kA → opKerQ (G.op e)) :=
    { toFun := fun ψ i =>
        ⟨fun ab => bA.repr (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab) i, by
          -- Express `bA.repr` as a linear functional on `GA_rest` applied to slices in `opKerQ (G.op e)`!
          -- Better: pick dual vectors or use `bA.coord i`! Every `r` gives `slice_r ∈ opKerQ (G.op e)`:
          -- `ab ↦ (eA ψ ab).val r = ψ (splitCfg.symm (ab, r)) = sliceQ ψ u w (splitCfg.symm ((0,0), r)) ab ∈ opKerQ (G.op e)`!
          have hslice_mem : ∀ r : Vrest → Fin d,
              (fun ab : Fin d × Fin d => (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab).val r) ∈
                opKerQ (G.op e) := by
            intro r
            have he0 := (applyTwoSiteQ_eq_zero_iff (G.op e) huw ψ.val).mp
              (ψ.property e (Finset.mem_insert_self e A))
            have h0 : Fin d := ⟨0, hd⟩
            convert he0 (splitCfg.symm ((h0, h0), r)) using 1
            ext ⟨a, b⟩
            change ψ.val (splitCfg.symm ((a, b), r)) =
              ψ.val (setTwoQ (splitCfg.symm ((h0, h0), r)) u w a b)
            refine congr_arg ψ.val ?_
            ext x; simp only [splitCfg, Equiv.coe_fn_symm_mk, setTwoQ]
            by_cases h1 : x = u
            · subst h1; simp
            · by_cases h2 : x = w
              · subst h2; simp [h1]
              · simp [h1, h2]
          -- Express `bA.coord i : GA_rest →ₗ[ℂ] ℂ` as a linear combination of point evaluations `r ↦ g.val r`!
          -- Since `QState d Vrest = (Vrest → Fin d) → ℂ`, extend `bA.coord i` to `QState d Vrest →ₗ[ℂ] ℂ`!
          obtain ⟨C', hC'⟩ := Submodule.exists_isCompl GA_rest
          let extF : QState d Vrest →ₗ[ℂ] ℂ :=
            bA.coord i ∘ₗ LinearMap.fst ℂ GA_rest C' ∘ₗ
              (Submodule.prodEquivOfIsCompl GA_rest C' hC').symm.toLinearMap
          have hext_eq : ∀ g : GA_rest, extF g.val = bA.repr g i := fun g => by
            have hp : (Submodule.prodEquivOfIsCompl GA_rest C' hC').symm g.val = (g, 0) := by
              apply (Submodule.prodEquivOfIsCompl GA_rest C' hC').injective
              rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _
            change bA.coord i (LinearMap.fst ℂ GA_rest C' ((Submodule.prodEquivOfIsCompl GA_rest C' hC').symm g.val)) = _
            rw [hp, LinearMap.fst_apply, Module.Basis.coord_apply]
          have hfun_eq : (fun ab : Fin d × Fin d =>
              bA.repr (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab) i) =
              ∑ r : Vrest → Fin d, extF (Pi.single r 1) •
                (fun ab => (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab).val r) := by
            ext ab
            rw [← hext_eq]
            have hdec : (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab).val =
                ∑ r : Vrest → Fin d,
                  (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab).val r • Pi.single r (1 : ℂ) := by
              ext r'; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hdec, map_sum]
            simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
            refine Finset.sum_congr rfl fun r _ => mul_comm _ _
          rw [hfun_eq]
          exact Submodule.sum_mem _ fun r _ => (opKerQ (G.op e)).smul_mem _ (hslice_mem r)⟩
      invFun := fun Kvec =>
        ⟨(eA.symm fun ab => ∑ i : Fin kA, (Kvec i).val ab • bA i).val, by
          intro edge hedge
          rcases Finset.mem_insert.mp hedge with heq | hA
          · rw [heq]
            rw [applyTwoSiteQ_eq_zero_iff (G.op e) huw]
            intro t
            have hslice : sliceQ (eA.symm fun ab => ∑ i : Fin kA, (Kvec i).val ab • bA i).val u w t =
                ∑ i : Fin kA, (bA i).val (fun x => t x.val) • (Kvec i).val := by
              ext ⟨a, b⟩
              simp only [sliceQ, eA, LinearEquiv.coe_symm_mk, Submodule.coe_sum,
                Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [setTwoQ_first, setTwoQ_second _ huw]
              refine Finset.sum_congr rfl fun i _ => ?_
              have ht_eq : (fun x : Vrest => setTwoQ t u w a b x.val) = (fun x : Vrest => t x.val) := by
                ext x; simp [setTwoQ, x.property.1, x.property.2]
              rw [ht_eq, mul_comm]
            rw [hslice]
            exact Submodule.sum_mem _ fun i _ => (opKerQ (G.op e)).smul_mem _ (Kvec i).property
          · exact (eA.symm _).property edge hA⟩
      left_inv := fun ψ => by
        apply Subtype.ext
        have h1 : (fun ab => ∑ i : Fin kA,
            bA.repr (eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab) i • bA i) =
            eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ := by
          funext ab; exact bA.sum_repr _
        dsimp only
        rw [h1, eA.symm_apply_apply]
      right_inv := fun Kvec => by
        ext i ab
        have h1 : (⟨(eA.symm fun ab' => ∑ j : Fin kA, (Kvec j).val ab' • bA j).val,
            fun f hf => (eA.symm _).property f hf⟩ : graphGroundSpace G A) =
            eA.symm (fun ab' => ∑ j : Fin kA, (Kvec j).val ab' • bA j) := Subtype.ext rfl
        dsimp only
        rw [h1, eA.apply_symm_apply, ← Module.Basis.coord_apply, map_sum]
        simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          split_ifs with h
          · exact absurd h.symm hj
          · simp
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      map_add' := fun ψ₁ ψ₂ => by
        ext i ab
        have he : eA ⟨(ψ₁ + ψ₂).val, fun f hf => (ψ₁ + ψ₂).property f (Finset.mem_insert_of_mem hf)⟩ ab =
            eA ⟨ψ₁.val, fun f hf => ψ₁.property f (Finset.mem_insert_of_mem hf)⟩ ab +
            eA ⟨ψ₂.val, fun f hf => ψ₂.property f (Finset.mem_insert_of_mem hf)⟩ ab := rfl
        change bA.repr (eA ⟨(ψ₁ + ψ₂).val, _⟩ ab) i =
          bA.repr (eA ⟨ψ₁.val, _⟩ ab) i + bA.repr (eA ⟨ψ₂.val, _⟩ ab) i
        rw [he, map_add, add_apply]
      map_smul' := fun c ψ => by
        ext i ab
        have he : eA ⟨(c • ψ).val, fun f hf => (c • ψ).property f (Finset.mem_insert_of_mem hf)⟩ ab =
            c • eA ⟨ψ.val, fun f hf => ψ.property f (Finset.mem_insert_of_mem hf)⟩ ab := rfl
        change bA.repr (eA ⟨(c • ψ).val, _⟩ ab) i =
          c * bA.repr (eA ⟨ψ.val, _⟩ ab) i
        rw [he, map_smul, smul_apply, smul_eq_mul] }
  have hdimIns : Module.finrank ℂ (graphGroundSpace G (insert e A)) =
      Module.finrank ℂ GA_rest * Module.finrank ℂ (opKerQ (G.op e)) := by
    rw [eIns.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hker_add := finrank_opKerQ_add_rowSpaceQ (G.op e)
  have hdsq_ne : ((d * d : ℕ) : ℚ) ≠ 0 := by
    have : 0 < d * d := Nat.mul_pos hd hd
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  rw [hdimIns, hdimA, edgeWeight]
  have hker_q : (Module.finrank ℂ (opKerQ (G.op e)) : ℚ) =
      ((d * d : ℕ) : ℚ) - (Module.finrank ℂ (rowSpaceQ (G.op e)) : ℚ) := by
    have : (Module.finrank ℂ (opKerQ (G.op e)) : ℚ) + (Module.finrank ℂ (rowSpaceQ (G.op e)) : ℚ) =
        ((d * d : ℕ) : ℚ) := by exact_mod_cast hker_add
    linarith
  rw [Nat.cast_mul, Nat.cast_mul, hker_q]
  field_simp [hdsq_ne]
  push_cast; ring

/-- Submodularity of linear-map kernel codimension: for `e ∈ S` and `A ⊆ S \ {e}` disjoint from `e`,
    `dim G(S \ {e}) - dim G(S) ≤ p_e * dim G(A)`. -/
private lemma finrank_graphGroundSpace_step_submod {d : ℕ} {V E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E] (hd : 1 ≤ d)
    (G : EdgeGraph d V E) {S : Finset E} {e : E} (he : e ∈ S) :
    (Module.finrank ℂ (graphGroundSpace G (S.erase e)) : ℚ) -
      (Module.finrank ℂ (graphGroundSpace G S) : ℚ) ≤
      edgeWeight G e * (Module.finrank ℂ (graphGroundSpace G (S \ closedNbhd G S e)) : ℚ) := by
  classical
  let A := S \ closedNbhd G S e
  let S' := S.erase e
  have hA_sub : A ⊆ S' := fun f hf => by
    rw [Finset.mem_erase]
    have hfS : f ∈ S := (Finset.mem_sdiff.mp hf).1
    have hnot : f ∉ closedNbhd G S e := (Finset.mem_sdiff.mp hf).2
    refine ⟨fun eq => hnot (eq.symm ▸ mem_closedNbhd_self G he), hfS⟩
  have hS'_le_A : graphGroundSpace G S' ≤ graphGroundSpace G A :=
    fun ψ hψ f hf => hψ f (hA_sub hf)
  -- Linear map `T_e := applyTwoSiteQ (G.op e) (G.fst e) (G.snd e)` on `QState d V`:
  let Te : QState d V →ₗ[ℂ] QState d V :=
    { toFun := applyTwoSiteQ (G.op e) (G.fst e) (G.snd e)
      map_add' := fun ψ₁ ψ₂ => by
        ext s; simp only [applyTwoSiteQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        ext s; simp only [applyTwoSiteQ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  have hker_S' : LinearMap.ker (Te.domRestrict (graphGroundSpace G S')) =
      (graphGroundSpace G S).comap (graphGroundSpace G S').subtype := by
    ext ⟨ψ, hψ⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro h0 f hf
      by_cases hfe : f = e
      · subst hfe; exact h0
      · exact hψ f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    · intro hS; exact hS e he
  have hker_A : LinearMap.ker (Te.domRestrict (graphGroundSpace G A)) =
      (graphGroundSpace G (insert e A)).comap (graphGroundSpace G A).subtype := by
    ext ⟨ψ, hψ⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro h0 f hf
      rcases Finset.mem_insert.mp hf with rfl | hfA
      · exact h0
      · exact hψ f hfA
    · intro hIns; exact hIns e (Finset.mem_insert_self e A)
  have hdim_ker_S' : Module.finrank ℂ (LinearMap.ker (Te.domRestrict (graphGroundSpace G S'))) =
      Module.finrank ℂ (graphGroundSpace G S) := by
    rw [hker_S']
    have hle : graphGroundSpace G S ≤ graphGroundSpace G S' :=
      fun ψ hψ f hf => hψ f (Finset.mem_of_mem_erase hf)
    let eqv : (graphGroundSpace G S).comap (graphGroundSpace G S').subtype ≃ₗ[ℂ]
        graphGroundSpace G S :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, hle y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eqv.finrank_eq
  have hdim_ker_A : Module.finrank ℂ (LinearMap.ker (Te.domRestrict (graphGroundSpace G A))) =
      Module.finrank ℂ (graphGroundSpace G (insert e A)) := by
    rw [hker_A]
    have hle : graphGroundSpace G (insert e A) ≤ graphGroundSpace G A :=
      fun ψ hψ f hf => hψ f (Finset.mem_insert_of_mem hf)
    let eqv : (graphGroundSpace G (insert e A)).comap (graphGroundSpace G A).subtype ≃ₗ[ℂ]
        graphGroundSpace G (insert e A) :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, hle y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eqv.finrank_eq
  have hrng_le : LinearMap.range (Te.domRestrict (graphGroundSpace G S')) ≤
      LinearMap.range (Te.domRestrict (graphGroundSpace G A)) := by
    rintro _ ⟨⟨ψ, hψ⟩, rfl⟩
    exact ⟨⟨ψ, hS'_le_A hψ⟩, rfl⟩
  have hrng_dim : Module.finrank ℂ (LinearMap.range (Te.domRestrict (graphGroundSpace G S'))) ≤
      Module.finrank ℂ (LinearMap.range (Te.domRestrict (graphGroundSpace G A))) :=
    Submodule.finrank_mono hrng_le
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (Te.domRestrict (graphGroundSpace G S'))
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (Te.domRestrict (graphGroundSpace G A))
  rw [hdim_ker_S'] at hrn1
  rw [hdim_ker_A] at hrn2
  have hdiff_nat : (Module.finrank ℂ (graphGroundSpace G S') : ℚ) -
      (Module.finrank ℂ (graphGroundSpace G S) : ℚ) ≤
      (Module.finrank ℂ (graphGroundSpace G A) : ℚ) -
      (Module.finrank ℂ (graphGroundSpace G (insert e A)) : ℚ) := by
    have h1 : (Module.finrank ℂ (LinearMap.range (Te.domRestrict (graphGroundSpace G S'))) : ℚ) +
        (Module.finrank ℂ (graphGroundSpace G S) : ℚ) =
        (Module.finrank ℂ (graphGroundSpace G S') : ℚ) := by exact_mod_cast hrn1
    have h2 : (Module.finrank ℂ (LinearMap.range (Te.domRestrict (graphGroundSpace G A))) : ℚ) +
        (Module.finrank ℂ (graphGroundSpace G (insert e A)) : ℚ) =
        (Module.finrank ℂ (graphGroundSpace G A) : ℚ) := by exact_mod_cast hrn2
    have h3 : (Module.finrank ℂ (LinearMap.range (Te.domRestrict (graphGroundSpace G S'))) : ℚ) ≤
        (Module.finrank ℂ (LinearMap.range (Te.domRestrict (graphGroundSpace G A))) : ℚ) := by
      exact_mod_cast hrng_dim
    linarith
  have hdisj : ∀ f ∈ A, ¬ edgesConflict G e f := fun f hf hc =>
    (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1, hc⟩)
  have hfac := finrank_graphGroundSpace_disjoint_insert hd G A e hdisj
  linarith

/-- **Universal Quantum Shearer / Line-Graph Matching Theorem (ALL `d ≥ 1`, ALL finite graphs)**:
    For ANY edge-labeled interaction graph `G` with edge weights `p_e ≥ rank(h_e) / d²`, if the
    alternating matching polynomial `matchPoly G p T > 0` for EVERY subset `T ⊆ S`, then:
    1. `dim G(S) ≥ matchPoly G p S * d^|V| > 0` (in particular, `G(S)` contains a nonzero ground state!),
    2. For every `B ⊆ S`, `dim G(S) * matchPoly G p B ≥ dim G(B) * matchPoly G p S`! -/
theorem quantum_shearer_graph {d : ℕ} {V E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E] (hd : 1 ≤ d)
    (G : EdgeGraph d V E) (p : E → ℚ) (hp : ∀ e : E, edgeWeight G e ≤ p e) :
    ∀ (S : Finset E), (∀ T ⊆ S, 0 < matchPoly G p T) →
      (∀ B ⊆ S,
        (Module.finrank ℂ (graphGroundSpace G B) : ℚ) * matchPoly G p S ≤
        (Module.finrank ℂ (graphGroundSpace G S) : ℚ) * matchPoly G p B) ∧
      0 < Module.finrank ℂ (graphGroundSpace G S) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hpos
    by_cases hS : S = ∅
    · subst hS
      refine ⟨fun B hB => by
        have hBe : B = ∅ := Finset.subset_empty.mp hB
        subst hBe; exact le_rfl, ?_⟩
      have htop : graphGroundSpace G (∅ : Finset E) = ⊤ := by
        ext ψ; simp [graphGroundSpace]
      rw [htop, finrank_top]
      have hcard : 0 < Fintype.card (V → Fin d) := by
        rw [Fintype.card_fun, Fintype.card_fin]; exact pow_pos (by omega) _
      simpa [Module.finrank_pi] using hcard
    · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hS
      let S' := S.erase e
      let A := S \ closedNbhd G S e
      have hS'_ssub : S' ⊂ S := Finset.erase_ssubset he
      have hA_sub : A ⊆ S' := fun f hf =>
        Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_sdiff.mp hf).2 (eq.symm ▸ mem_closedNbhd_self G he),
          (Finset.mem_sdiff.mp hf).1⟩
      have hih_S' := ih S' hS'_ssub (fun T hT => hpos T (Finset.Subset.trans hT (Finset.erase_subset e S)))
      -- One-edge ratio inequality: `dim G(S') * Ξ(S) ≤ dim G(S) * Ξ(S')`!
      have hstep_ratio :
          (Module.finrank ℂ (graphGroundSpace G S') : ℚ) * matchPoly G p S ≤
          (Module.finrank ℂ (graphGroundSpace G S) : ℚ) * matchPoly G p S' := by
        have hsub := finrank_graphGroundSpace_step_submod hd G he
        have hpe_le : edgeWeight G e ≤ p e := hp e
        have hdimA_nn : (0 : ℚ) ≤ Module.finrank ℂ (graphGroundSpace G A) := Nat.cast_nonneg _
        have hsub' : (Module.finrank ℂ (graphGroundSpace G S') : ℚ) -
            (Module.finrank ℂ (graphGroundSpace G S) : ℚ) ≤
            p e * (Module.finrank ℂ (graphGroundSpace G A) : ℚ) :=
          le_trans hsub (mul_le_mul_of_nonneg_right hpe_le hdimA_nn)
        have hratA := hih_S'.1 A hA_sub
        have hΞA_pos : 0 < matchPoly G p A :=
          hpos A (Finset.Subset.trans hA_sub (Finset.erase_subset e S))
        have hΞS'_pos : 0 < matchPoly G p S' := hpos S' (Finset.erase_subset e S)
        have hpe_nn : (0 : ℚ) ≤ p e := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpe_le
        -- Multiply `hsub'` by `Ξ(S') > 0` and substitute `dim G(A) * Ξ(S') ≤ dim G(S') * Ξ(A)`!
        have h1 : ((Module.finrank ℂ (graphGroundSpace G S') : ℚ) -
            (Module.finrank ℂ (graphGroundSpace G S) : ℚ)) * matchPoly G p S' ≤
            p e * ((Module.finrank ℂ (graphGroundSpace G A) : ℚ) * matchPoly G p S') := by
          have := mul_le_mul_of_nonneg_right hsub' (le_of_lt hΞS'_pos)
          linarith
        have h2 : p e * ((Module.finrank ℂ (graphGroundSpace G A) : ℚ) * matchPoly G p S') ≤
            p e * ((Module.finrank ℂ (graphGroundSpace G S') : ℚ) * matchPoly G p A) :=
          mul_le_mul_of_nonneg_left hratA hpe_nn
        have hrec := matchPoly_erase G p he
        -- `Ξ(S) = Ξ(S') - p_e * Ξ(A)`!
        have hcomb : ((Module.finrank ℂ (graphGroundSpace G S') : ℚ) -
            (Module.finrank ℂ (graphGroundSpace G S) : ℚ)) * matchPoly G p S' ≤
            (Module.finrank ℂ (graphGroundSpace G S') : ℚ) * (p e * matchPoly G p A) := by
          linarith
        rw [hrec]; linarith
      have hdimS_pos : 0 < Module.finrank ℂ (graphGroundSpace G S) := by
        have hΞS_pos : 0 < matchPoly G p S := hpos S (Finset.Subset.refl S)
        have hΞS'_pos : 0 < matchPoly G p S' := hpos S' (Finset.erase_subset e S)
        have hdimS'_pos : (0 : ℚ) < Module.finrank ℂ (graphGroundSpace G S') := by exact_mod_cast hih_S'.2
        have hprod_pos : (0 : ℚ) < (Module.finrank ℂ (graphGroundSpace G S) : ℚ) * matchPoly G p S' :=
          lt_of_lt_of_le (mul_pos hdimS'_pos hΞS_pos) hstep_ratio
        have hq_pos : (0 : ℚ) < Module.finrank ℂ (graphGroundSpace G S) := by
          nlinarith
        exact_mod_cast hq_pos
      refine ⟨fun B hB => ?_, hdimS_pos⟩
      by_cases heB : e ∈ B
      · -- Repeat by picking an edge of `S \ B`! If `B = S`, trivial; otherwise induct on `e' ∈ S \ B`!
        by_cases hBS : B = S
        · subst hBS; exact le_rfl
        · obtain ⟨e', he'S, he'B⟩ : ∃ e' ∈ S, e' ∉ B := by
            by_contra hall; push Not at hall
            exact hBS (Finset.Subset.antisymm hB hall)
          let S'' := S.erase e'
          have hB_sub'' : B ⊆ S'' := Finset.subset_erase.mpr ⟨hB, he'B⟩
          have hih_S'' := ih S'' (Finset.erase_ssubset he'S)
            (fun T hT => hpos T (Finset.Subset.trans hT (Finset.erase_subset e' S)))
          -- Repeat the 1-edge step for `e'`!
          have hstep' :
              (Module.finrank ℂ (graphGroundSpace G S'') : ℚ) * matchPoly G p S ≤
              (Module.finrank ℂ (graphGroundSpace G S) : ℚ) * matchPoly G p S'' := by
            let A' := S \ closedNbhd G S e'
            have hA'_sub : A' ⊆ S'' := fun f hf =>
              Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_sdiff.mp hf).2 (eq.symm ▸ mem_closedNbhd_self G he'S),
                (Finset.mem_sdiff.mp hf).1⟩
            have hsub := finrank_graphGroundSpace_step_submod hd G he'S
            have hpe'_le := hp e'
            have hdimA'_nn : (0 : ℚ) ≤ Module.finrank ℂ (graphGroundSpace G A') := Nat.cast_nonneg _
            have hsub' : (Module.finrank ℂ (graphGroundSpace G S'') : ℚ) -
                (Module.finrank ℂ (graphGroundSpace G S) : ℚ) ≤
                p e' * (Module.finrank ℂ (graphGroundSpace G A') : ℚ) :=
              le_trans hsub (mul_le_mul_of_nonneg_right hpe'_le hdimA'_nn)
            have hratA' := hih_S''.1 A' hA'_sub
            have hΞS''_pos : 0 < matchPoly G p S'' := hpos S'' (Finset.erase_subset e' S)
            have hpe'_nn : (0 : ℚ) ≤ p e' :=
              le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpe'_le
            have h1 : ((Module.finrank ℂ (graphGroundSpace G S'') : ℚ) -
                (Module.finrank ℂ (graphGroundSpace G S) : ℚ)) * matchPoly G p S'' ≤
                p e' * ((Module.finrank ℂ (graphGroundSpace G A') : ℚ) * matchPoly G p S'') := by
              have := mul_le_mul_of_nonneg_right hsub' (le_of_lt hΞS''_pos); linarith
            have h2 := mul_le_mul_of_nonneg_left hratA' hpe'_nn
            rw [matchPoly_erase G p he'S]; linarith
          have hB_S'' := hih_S''.1 B hB_sub''
          have hΞS''_pos : 0 < matchPoly G p S'' := hpos S'' (Finset.erase_subset e' S)
          have hdimS''_pos : (0 : ℚ) < Module.finrank ℂ (graphGroundSpace G S'') := by exact_mod_cast hih_S''.2
          -- Chain `B ⊆ S'' ⊆ S`: `(dim B * Ξ S) * (dim S'' * Ξ S'') ≤ (dim S * Ξ B) * (dim S'' * Ξ S'')`!
          have hmul : ((Module.finrank ℂ (graphGroundSpace G B) : ℚ) * matchPoly G p S'') *
              ((Module.finrank ℂ (graphGroundSpace G S'') : ℚ) * matchPoly G p S) ≤
              ((Module.finrank ℂ (graphGroundSpace G S'') : ℚ) * matchPoly G p B) *
              ((Module.finrank ℂ (graphGroundSpace G S) : ℚ) * matchPoly G p S'') :=
            mul_le_mul hB_S'' hstep'
              (mul_nonneg (le_of_lt hdimS''_pos) (le_of_lt (hpos S (Finset.Subset.refl S))))
              (mul_nonneg (le_of_lt hdimS''_pos) (le_of_lt (hpos B hB)))
          have hfac_pos : 0 < (Module.finrank ℂ (graphGroundSpace G S'') : ℚ) * matchPoly G p S'' :=
            mul_pos hdimS''_pos hΞS''_pos
          nlinarith
      · -- `e ∉ B`, so `B ⊆ S'`: chain `B ⊆ S' ⊆ S`!
        have hB_sub' : B ⊆ S' := Finset.subset_erase.mpr ⟨hB, heB⟩
        have hB_S' := hih_S'.1 B hB_sub'
        have hΞS'_pos : 0 < matchPoly G p S' := hpos S' (Finset.erase_subset e S)
        have hdimS'_pos : (0 : ℚ) < Module.finrank ℂ (graphGroundSpace G S') := by exact_mod_cast hih_S'.2
        have hmul : ((Module.finrank ℂ (graphGroundSpace G B) : ℚ) * matchPoly G p S') *
            ((Module.finrank ℂ (graphGroundSpace G S') : ℚ) * matchPoly G p S) ≤
            ((Module.finrank ℂ (graphGroundSpace G S') : ℚ) * matchPoly G p B) *
            ((Module.finrank ℂ (graphGroundSpace G S) : ℚ) * matchPoly G p S') :=
          mul_le_mul hB_S' hstep_ratio
            (mul_nonneg (le_of_lt hdimS'_pos) (le_of_lt (hpos S (Finset.Subset.refl S))))
            (mul_nonneg (le_of_lt hdimS'_pos) (le_of_lt (hpos B hB)))
        have hfac_pos : 0 < (Module.finrank ℂ (graphGroundSpace G S') : ℚ) * matchPoly G p S' :=
          mul_pos hdimS'_pos hΞS'_pos
        nlinarith

/-- Full star of vertex `v` in edge subset `S`. -/
def starEdges {d : ℕ} {V E : Type*} [DecidableEq V] (G : EdgeGraph d V E)
    (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => G.fst e = v ∨ G.snd e = v)

/-- The other endpoint of an edge `e` incident to `v`. -/
def otherEnd {d : ℕ} {V E : Type*} [DecidableEq V] (G : EdgeGraph d V E) (v : V) (e : E) : V :=
  if G.fst e = v then G.snd e else G.fst e

/-- Exact star-expansion identity for `matchPoly G p S` around the full star `C = starEdges G S v`:
    `Ξ(S) = Ξ(S \ C) - ∑_{f ∈ C} p f * Ξ((S \ C) \ starEdges G (S \ C) (otherEnd G v f))`. -/
lemma matchPoly_star_expand {d : ℕ} {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph d V E) (p : E → ℚ) (S : Finset E) (v : V) :
    matchPoly G p S =
      matchPoly G p (S \ starEdges G S v) -
      ∑ f ∈ starEdges G S v,
        p f * matchPoly G p ((S \ starEdges G S v) \ starEdges G (S \ starEdges G S v) (otherEnd G v f)) := by
  classical
  let C := starEdges G S v
  let allM := S.powerset.filter (IsMatching G)
  -- Partition `allM` by `M ∩ C`: since all edges in `C` share vertex `v`, `|M ∩ C| ≤ 1`!
  have hcard_le1 : ∀ M ∈ allM, (M ∩ C).card ≤ 1 := by
    intro M hM
    rw [Finset.card_le_one]
    intro f₁ hf₁ f₂ hf₂
    by_contra hne
    have h1 := Finset.mem_inter.mp hf₁
    have h2 := Finset.mem_inter.mp hf₂
    have hv1 := (Finset.mem_filter.mp h1.2).2
    have hv2 := (Finset.mem_filter.mp h2.2).2
    have hconf : edgesConflict G f₁ f₂ := by
      unfold edgesConflict
      rcases hv1 with e1 | e1 <;> rcases hv2 with e2 | e2
      · exact Or.inl (e1.trans e2.symm)
      · exact Or.inr (Or.inl (e1.trans e2.symm))
      · exact Or.inr (Or.inr (Or.inl (e1.trans e2.symm)))
      · exact Or.inr (Or.inr (Or.inr (e1.trans e2.symm)))
    exact (Finset.mem_filter.mp hM).2 f₁ h1.1 f₂ h2.1 hne hconf
  unfold matchPoly
  have hsplit : ∑ M ∈ allM, (-1 : ℚ) ^ M.card * ∏ e ∈ M, p e =
      (∑ M ∈ allM.filter (fun M => M ∩ C = ∅), (-1 : ℚ) ^ M.card * ∏ e ∈ M, p e) +
      (∑ M ∈ allM.filter (fun M => M ∩ C ≠ ∅), (-1 : ℚ) ^ M.card * ∏ e ∈ M, p e) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h0 : allM.filter (fun M => M ∩ C = ∅) = (S \ C).powerset.filter (IsMatching G) := by
    ext M
    simp only [allM, Finset.mem_filter, Finset.mem_powerset, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_inter, Finset.subset_sdiff, Finset.disjoint_left]
    tauto
  -- Partition `allM.filter (M ∩ C ≠ ∅)` by the unique `f ∈ M ∩ C`!
  have h1 : (∑ M ∈ allM.filter (fun M => M ∩ C ≠ ∅), (-1 : ℚ) ^ M.card * ∏ e ∈ M, p e) =
      - ∑ f ∈ C, p f * ∑ M' ∈ ((S \ C) \ starEdges G (S \ C) (otherEnd G v f)).powerset.filter (IsMatching G),
          (-1 : ℚ) ^ M'.card * ∏ e ∈ M', p e := by
    rw [← Finset.sum_neg_distrib]
    have hdisj_union : allM.filter (fun M => M ∩ C ≠ ∅) =
        C.biUnion (fun f => allM.filter (fun M => f ∈ M)) := by
      ext M; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hM, hne⟩
        obtain ⟨f, hf⟩ := Finset.ne_empty_iff_nonempty.mp hne
        exact ⟨f, (Finset.mem_inter.mp hf).2, hM, (Finset.mem_inter.mp hf).1⟩
      · rintro ⟨f, hfC, hM, hfM⟩
        exact ⟨hM, Finset.ne_empty_iff_nonempty.mpr ⟨f, Finset.mem_inter.mpr ⟨hfM, hfC⟩⟩⟩
    have hpw : (C : Set E).PairwiseDisjoint (fun f => allM.filter (fun M => f ∈ M)) := by
      intro f₁ hf₁ f₂ hf₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M hM₁ hM₂
      have hM : M ∈ allM := (Finset.mem_filter.mp hM₁).1
      have hle := hcard_le1 M hM
      rw [Finset.card_le_one] at hle
      exact hne (hle f₁ (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hM₁).2, hf₁⟩)
        f₂ (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hM₂).2, hf₂⟩))
    rw [hdisj_union, Finset.sum_biUnion hpw]
    refine Finset.sum_congr rfl fun f hfC => ?_
    have hfS : f ∈ S := (Finset.mem_filter.mp hfC).1
    have hfv : G.fst f = v ∨ G.snd f = v := (Finset.mem_filter.mp hfC).2
    -- Identify `S \ closedNbhd G S f = (S \ C) \ starEdges G (S \ C) (otherEnd G v f)`!
    have hset_eq : S \ closedNbhd G S f = (S \ C) \ starEdges G (S \ C) (otherEnd G v f) := by
      ext g
      simp only [Finset.mem_sdiff]
      rcases hfv with h1' | h1'
      · have hoe : otherEnd G v f = G.snd f := by simp [otherEnd, h1']
        rw [hoe]
        constructor
        · rintro ⟨hgS, hnc⟩
          refine ⟨⟨hgS, fun hmem => hnc ?_⟩, fun hmem => hnc ?_⟩
          · rcases (Finset.mem_filter.mp hmem).2 with h | h
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inl (h1'.trans h.symm)⟩
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inr (Or.inl (h1'.trans h.symm))⟩
          · rcases (Finset.mem_filter.mp hmem).2 with h | h
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inr (Or.inr (Or.inl h.symm))⟩
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inr (Or.inr (Or.inr h.symm))⟩
        · rintro ⟨⟨hgS, hnv⟩, hnw⟩
          refine ⟨hgS, fun hmem => ?_⟩
          rcases (Finset.mem_filter.mp hmem).2 with h | h | h | h
          · exact hnv (Finset.mem_filter.mpr ⟨hgS, Or.inl (h.symm.trans h1')⟩)
          · exact hnv (Finset.mem_filter.mpr ⟨hgS, Or.inr (h.symm.trans h1')⟩)
          · exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgS, hnv⟩, Or.inl h.symm⟩)
          · exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgS, hnv⟩, Or.inr h.symm⟩)
      · have hne' : G.fst f ≠ v := fun eq => G.ne f (eq.trans h1'.symm)
        have hoe : otherEnd G v f = G.fst f := by simp [otherEnd, hne']
        rw [hoe]
        constructor
        · rintro ⟨hgS, hnc⟩
          refine ⟨⟨hgS, fun hmem => hnc ?_⟩, fun hmem => hnc ?_⟩
          · rcases (Finset.mem_filter.mp hmem).2 with h | h
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inr (Or.inr (Or.inl (h1'.trans h.symm)))⟩
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inr (Or.inr (Or.inr (h1'.trans h.symm)))⟩
          · rcases (Finset.mem_filter.mp hmem).2 with h | h
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inl h.symm⟩
            · exact Finset.mem_filter.mpr ⟨hgS, Or.inr (Or.inl h.symm)⟩
        · rintro ⟨⟨hgS, hnv⟩, hnw⟩
          refine ⟨hgS, fun hmem => ?_⟩
          rcases (Finset.mem_filter.mp hmem).2 with h | h | h | h
          · exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgS, hnv⟩, Or.inl h.symm⟩)
          · exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgS, hnv⟩, Or.inr h.symm⟩)
          · exact hnv (Finset.mem_filter.mpr ⟨hgS, Or.inl (h.symm.trans h1')⟩)
          · exact hnv (Finset.mem_filter.mpr ⟨hgS, Or.inr (h.symm.trans h1')⟩)
    rw [← hset_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun M _ => M.erase f) ?_ ?_ ?_ ?_
    · intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hMall, hfM⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hMall ⊢
      refine ⟨fun g hg => ?_, fun g₁ hg₁ g₂ hg₂ hne =>
        hMall.2 g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) hne⟩
      have hgM : g ∈ M := Finset.mem_of_mem_erase hg
      have hgf : g ≠ f := (Finset.mem_erase.mp hg).1
      exact Finset.mem_sdiff.mpr ⟨hMall.1 hgM, fun hc =>
        hMall.2 f hfM g hgM hgf.symm (Finset.mem_filter.mp hc).2⟩
    · intro M₁ hM₁ M₂ hM₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hM₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hM₂).2, heq]
    · intro M' hM'
      rw [Finset.mem_filter, Finset.mem_powerset] at hM'
      have hf_not : f ∉ M' := fun hm => (Finset.mem_sdiff.mp (hM'.1 hm)).2 (mem_closedNbhd_self G hfS)
      refine ⟨insert f M', ?_, Finset.erase_insert hf_not⟩
      rw [Finset.mem_filter]
      refine ⟨?_, Finset.mem_insert_self f M'⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hfS (fun g hg => (Finset.mem_sdiff.mp (hM'.1 hg)).1), ?_⟩
      intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_insert.mp hg₁ with heq1 | hg₁' <;>
        rcases Finset.mem_insert.mp hg₂ with heq2 | hg₂'
      · exact absurd (heq1.trans heq2.symm) hne
      · rw [heq1]
        exact fun hc => (Finset.mem_sdiff.mp (hM'.1 hg₂')).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hM'.1 hg₂')).1, hc⟩)
      · rw [heq2]
        intro hc
        have hc' : edgesConflict G f g₁ := by unfold edgesConflict at hc ⊢; tauto
        exact (Finset.mem_sdiff.mp (hM'.1 hg₁')).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hM'.1 hg₁')).1, hc'⟩)
      · exact hM'.2 g₁ hg₁' g₂ hg₂' hne
    · intro M hM
      have hfM : f ∈ M := (Finset.mem_filter.mp hM).2
      have hcard : M.card = (M.erase f).card + 1 := (Finset.card_erase_add_one hfM).symm
      rw [hcard, pow_succ, ← Finset.mul_prod_erase M p hfM]; ring
  rw [h0, h1]; ring

/-- **Weighted Star Positivity Criterion (6-line strong induction)**:
    If every edge weight `p e ≥ 0`, every vertex star satisfies `∑_{f ∈ star(v)} p f < 1/2`, and
    every punctured vertex star satisfies `∑_{f ∈ star(v) \ {e}} p f ≤ 1/4`, then `matchPoly G p S > 0`
    for EVERY subset `S ⊆ E`! -/
theorem matchPoly_pos_of_star_bound {d : ℕ} {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph d V E) (p : E → ℚ) (Eall : Finset E)
    (hp_nn : ∀ e ∈ Eall, 0 ≤ p e)
    (hfull : ∀ v : V, ∑ f ∈ starEdges G Eall v, p f < 1 / 2)
    (hpunc : ∀ v : V, ∀ e ∈ starEdges G Eall v, ∑ f ∈ (starEdges G Eall v).erase e, p f ≤ 1 / 4) :
    ∀ S ⊆ Eall, 0 < matchPoly G p S ∧
      ∀ v : V, (∑ f ∈ starEdges G S v, p f ≤ 1 / 4) →
        matchPoly G p (S \ starEdges G S v) ≤ 2 * matchPoly G p S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSE
    -- Helper: for ANY vertex `v` with `starEdges G S v ≠ ∅`, show `Ξ(S) ≥ (1 - 2 * ∑_{f ∈ star} p f) * Ξ(S \ star)`!
    have hstar_ineq : ∀ v : V, (starEdges G S v).Nonempty →
        (1 - 2 * ∑ f ∈ starEdges G S v, p f) * matchPoly G p (S \ starEdges G S v) ≤
          matchPoly G p S := by
      intro v hne
      let C := starEdges G S v
      let S' := S \ C
      have hS'_ssub : S' ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun eq => ?_⟩
        rcases hne with ⟨f, hf⟩
        have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
        have hfS' : f ∈ S' := eq.symm ▸ hfS
        exact (Finset.mem_sdiff.mp hfS').2 hf
      have hih_S' := ih S' hS'_ssub (Finset.Subset.trans Finset.sdiff_subset hSE)
      rw [matchPoly_star_expand G p S v]
      have hsum_bound : ∑ f ∈ C, p f * matchPoly G p (S' \ starEdges G S' (otherEnd G v f)) ≤
          (∑ f ∈ C, p f) * (2 * matchPoly G p S') := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun f hf => ?_
        have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
        have hpf_nn : 0 ≤ p f := hp_nn f (hSE hfS)
        -- `starEdges G S' (otherEnd G v f) ⊆ (starEdges G Eall (otherEnd G v f)).erase f`!
        have hf_other : f ∈ starEdges G Eall (otherEnd G v f) := by
          rw [starEdges, Finset.mem_filter]
          refine ⟨hSE hfS, ?_⟩
          have hfv := (Finset.mem_filter.mp hf).2
          unfold otherEnd
          split_ifs with h1
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hsub_punc : starEdges G S' (otherEnd G v f) ⊆
            (starEdges G Eall (otherEnd G v f)).erase f := by
          intro g hg
          rw [starEdges, Finset.mem_filter] at hg
          rw [Finset.mem_erase, starEdges, Finset.mem_filter]
          refine ⟨fun eq => (Finset.mem_sdiff.mp hg.1).2 (eq ▸ hf),
            hSE (Finset.mem_sdiff.mp hg.1).1, hg.2⟩
        have hwt_le : ∑ g ∈ starEdges G S' (otherEnd G v f), p g ≤ 1 / 4 := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_punc
            fun g hg _ => hp_nn g (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1)
            (hpunc (otherEnd G v f) f hf_other)
        exact mul_le_mul_of_nonneg_left (hih_S'.2 (otherEnd G v f) hwt_le) hpf_nn
      linarith
    have hpos_S : 0 < matchPoly G p S := by
      by_cases hSe : S = ∅
      · subst hSe; rw [matchPoly_empty]; norm_num
      · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hSe
        let v := G.fst e
        have hne : (starEdges G S v).Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
        have hS'_ssub : S \ starEdges G S v ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun eq => ?_⟩
          have heS' : e ∈ S \ starEdges G S v := eq.symm ▸ he
          exact (Finset.mem_sdiff.mp heS').2 (Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩)
        have hpos_S' : 0 < matchPoly G p (S \ starEdges G S v) :=
          (ih _ hS'_ssub (Finset.Subset.trans Finset.sdiff_subset hSE)).1
        have hsub_star : starEdges G S v ⊆ starEdges G Eall v :=
          fun f hf => Finset.mem_filter.mpr ⟨hSE (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
        have hwt_lt : ∑ f ∈ starEdges G S v, p f < 1 / 2 :=
          lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hsub_star
            fun f hf _ => hp_nn f (Finset.mem_filter.mp hf).1) (hfull v)
        have h1 := hstar_ineq v hne
        nlinarith
    refine ⟨hpos_S, fun v hwt => ?_⟩
    by_cases hne : (starEdges G S v).Nonempty
    · have h1 := hstar_ineq v hne
      have hS'_ssub : S \ starEdges G S v ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun eq => ?_⟩
        rcases hne with ⟨f, hf⟩
        exact (Finset.mem_sdiff.mp (eq.symm ▸ (Finset.mem_filter.mp hf).1)).2 hf
      have hpos_S' : 0 < matchPoly G p (S \ starEdges G S v) :=
        (ih _ hS'_ssub (Finset.Subset.trans Finset.sdiff_subset hSE)).1
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sdiff_empty]; linarith

/-- **Universal 2D Open & Periodic Anisotropic Quadratic-Rank Theorem (ALL `d ≥ 1`)**:
    For ANY two-qudit interactions `(hH, hV)` (no symmetry or PSD needed!) satisfying
    `4 * (2 * rank(hH) + rank(hV)) ≤ d²` and `4 * (rank(hH) + 2 * rank(hV)) ≤ d²`,
    `(hH, hV)` is frustration-free on EVERY 2D open square (`∀ L`) and EVERY 2D periodic torus (`∀ L ≥ 2`)! -/
theorem quantum_shearer_2d_anisotropic_ff {d : ℕ} (hd : 1 ≤ d) (hH hV : TwoQuditOp d)
    (hHV : 4 * (2 * Module.finrank ℂ (rowSpaceQ hH) + Module.finrank ℂ (rowSpaceQ hV)) ≤ d * d)
    (hVH : 4 * (Module.finrank ℂ (rowSpaceQ hH) + 2 * Module.finrank ℂ (rowSpaceQ hV)) ≤ d * d) :
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) := by
  classical
  have h2d_per : ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L := by
    intro L hL2
    have hLpos : 0 < L := by omega
    -- Edge index type: `Bool × (Fin L × Fin L)` (`false` = horizontal, `true` = vertical)!
    let nextC (r c : Fin L) : Fin L × Fin L := (r, ⟨(c.val + 1) % L, Nat.mod_lt _ hLpos⟩)
    let nextR (r c : Fin L) : Fin L × Fin L := (⟨(r.val + 1) % L, Nat.mod_lt _ hLpos⟩, c)
    have hnextC_ne : ∀ r c : Fin L, (r, c) ≠ nextC r c := fun r c e => by
      have hv := congr_arg (fun p : Fin L × Fin L => p.2.val) e; dsimp [nextC] at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hnextR_ne : ∀ r c : Fin L, (r, c) ≠ nextR r c := fun r c e => by
      have hv := congr_arg (fun p : Fin L × Fin L => p.1.val) e; dsimp [nextR] at hv
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : r.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    let G : EdgeGraph d (Fin L × Fin L) (Bool × (Fin L × Fin L)) :=
      { fst := fun e => e.2
        snd := fun e => if e.1 then nextR e.2.1 e.2.2 else nextC e.2.1 e.2.2
        ne := fun e => by cases e.1 <;> [exact hnextC_ne _ _; exact hnextR_ne _ _]
        op := fun e => if e.1 then hV else hH }
    let pH : ℚ := (Module.finrank ℂ (rowSpaceQ hH) : ℚ) / ((d * d : ℕ) : ℚ)
    let pV : ℚ := (Module.finrank ℂ (rowSpaceQ hV) : ℚ) / ((d * d : ℕ) : ℚ)
    let p : Bool × (Fin L × Fin L) → ℚ := fun e => if e.1 then pV else pH
    have hdsq_pos : (0 : ℚ) < ((d * d : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hd hd
    have hpH_nn : 0 ≤ pH := div_nonneg (Nat.cast_nonneg _) (le_of_lt hdsq_pos)
    have hpV_nn : 0 ≤ pV := div_nonneg (Nat.cast_nonneg _) (le_of_lt hdsq_pos)
    have h21 : 2 * pH + pV ≤ 1 / 4 := by
      have hq : 4 * (2 * (Module.finrank ℂ (rowSpaceQ hH) : ℚ) + (Module.finrank ℂ (rowSpaceQ hV) : ℚ)) ≤
          ((d * d : ℕ) : ℚ) := by exact_mod_cast hHV
      dsimp [pH, pV]; rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have hmul : (2 * ((Module.finrank ℂ (rowSpaceQ hH) : ℚ) / ((d * d : ℕ) : ℚ)) +
          (Module.finrank ℂ (rowSpaceQ hV) : ℚ) / ((d * d : ℕ) : ℚ)) * 4 * ((d * d : ℕ) : ℚ) ≤
          1 * ((d * d : ℕ) : ℚ) := by
        have hne : ((d * d : ℕ) : ℚ) ≠ 0 := ne_of_gt hdsq_pos
        field_simp [hne]; linarith
      nlinarith
    have h12 : pH + 2 * pV ≤ 1 / 4 := by
      have hq : 4 * ((Module.finrank ℂ (rowSpaceQ hH) : ℚ) + 2 * (Module.finrank ℂ (rowSpaceQ hV) : ℚ)) ≤
          ((d * d : ℕ) : ℚ) := by exact_mod_cast hVH
      dsimp [pH, pV]; rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have hmul : (((Module.finrank ℂ (rowSpaceQ hH) : ℚ) / ((d * d : ℕ) : ℚ)) +
          2 * ((Module.finrank ℂ (rowSpaceQ hV) : ℚ) / ((d * d : ℕ) : ℚ))) * 4 * ((d * d : ℕ) : ℚ) ≤
          1 * ((d * d : ℕ) : ℚ) := by
        have hne : ((d * d : ℕ) : ℚ) ≠ 0 := ne_of_gt hdsq_pos
        field_simp [hne]; linarith
      nlinarith
    -- Every vertex `(r, c)` has exact star `{ (false, (r, c)), (false, (r, c-1)), (true, (r, c)), (true, (r-1, c)) }`!
    let prevFin (x : Fin L) : Fin L := ⟨(x.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
    have hnext_prev : ∀ x : Fin L, (⟨((prevFin x).val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = x := fun x => by
      apply Fin.ext; dsimp [prevFin]
      by_cases hx0 : x.val = 0
      · rw [hx0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.sub_add_cancel hLpos, Nat.mod_self]
      · have h1 : (x.val + L - 1) % L = x.val - 1 := by
          have hsub : x.val + L - 1 = (x.val - 1) + L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
        rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ x.val), Nat.mod_eq_of_lt x.isLt]
    have hprev_uniq : ∀ x y : Fin L, (y.val + 1) % L = x.val → y = prevFin x := fun x y hy => by
      apply Fin.ext; dsimp [prevFin]
      by_cases hlt : y.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hy
        have h1 : x.val + L - 1 = y.val + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      · have hyl : y.val + 1 = L := by have := y.isLt; omega
        rw [hyl, Nat.mod_self] at hy
        rw [← hy, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
    have hprev_ne : ∀ x : Fin L, prevFin x ≠ x := fun x e => by
      have h1 := hnext_prev x
      rw [e] at h1
      have hv := congr_arg Fin.val h1; dsimp at hv
      by_cases hlt : x.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : x.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hstar_eq : ∀ v : Fin L × Fin L,
        starEdges G Finset.univ v =
          {(false, v), (false, (v.1, prevFin v.2)), (true, v), (true, (prevFin v.1, v.2))} := by
      intro ⟨r, c⟩
      ext ⟨b, ⟨r', c'⟩⟩
      simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      cases b
      · simp only [G, Bool.false_eq_true, ↓reduceIte, nextC, Prod.mk.injEq, true_and, false_and, or_false]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, hc'⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, hprev_uniq c c' (congr_arg Fin.val hc')⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, hnext_prev c⟩
      · simp only [G, ↓reduceIte, nextR, Prod.mk.injEq, Bool.true_eq_false, true_and, false_and, false_or]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hr', rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨hprev_uniq r r' (congr_arg Fin.val hr'), rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨hnext_prev r, rfl⟩
    have hstar_sum : ∀ v : Fin L × Fin L,
        ∑ f ∈ starEdges G Finset.univ v, p f = 2 * pH + 2 * pV := by
      intro ⟨r, c⟩
      rw [hstar_eq (r, c)]
      have hne1 : (false, (r, c)) ≠ (false, (r, prevFin c)) :=
        fun e => hprev_ne c (congr_arg (fun x : Bool × (Fin L × Fin L) => x.2.2) e).symm
      have hne2 : (true, (r, c)) ≠ (true, (prevFin r, c)) :=
        fun e => hprev_ne r (congr_arg (fun x : Bool × (Fin L × Fin L) => x.2.1) e).symm
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne1, hne2,
        Prod.mk.injEq, Bool.false_eq_true, false_and, or_self, not_false_eq_true,
        Finset.sum_singleton, p, ↓reduceIte]
      ring
    have hpos_all := matchPoly_pos_of_star_bound G p Finset.univ
      (fun e _ => by rcases e with ⟨_ | _, _⟩ <;> [exact hpH_nn; exact hpV_nn])
      (fun v => by rw [hstar_sum v]; linarith)
      (fun v e he => by
        rw [Finset.sum_erase_eq_sub he, hstar_sum v]
        rcases e with ⟨_ | _, _⟩ <;> dsimp [p] <;> linarith)
    have hsh := quantum_shearer_graph hd G p (fun e => by rcases e with ⟨_ | _, _⟩ <;> exact le_rfl)
      Finset.univ (fun T hT => (hpos_all T hT).1)
    have hdim_pos : 0 < Module.finrank ℂ (graphGroundSpace G Finset.univ) := hsh.2
    rw [Module.finrank_pos_iff] at hdim_pos
    obtain ⟨ψ, hψ⟩ := exists_ne (0 : graphGroundSpace G Finset.univ)
    refine ⟨ψ.val, fun h0 => hψ (Subtype.ext h0),
      fun r c => ψ.property (false, (r, c)) (Finset.mem_univ _),
      fun r c => ψ.property (true, (r, c)) (Finset.mem_univ _)⟩
  refine ⟨fun L => ?_, h2d_per⟩
  by_cases hL2 : 2 ≤ L
  · rcases h2d_per L hL2 with ⟨ψ, hψ, hHsat, hVsat⟩
    refine ⟨ψ, hψ, fun r c hc => ?_, fun r c hr => ?_⟩
    · have hmod : (⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨c.val + 1, hc⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hc)
      simpa [hmod] using hHsat r c
    · have hmod : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r.val + 1, hr⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hr)
      simpa [hmod] using hVsat r c
  · -- `L = 0` or `L = 1`: zero edges!
    refine ⟨fun _ => 1, fun h0 => by
      have := congr_fun h0 (fun _ => ⟨0, hd⟩); simp at this,
      fun _ c hc => by omega, fun r _ hr => by omega⟩

/-- **Universal 2D Open & Periodic Isotropic Quadratic-Rank Theorem (ALL `d ≥ 1`)**:
    Whenever `12 * rank(h) ≤ d²`, `(h, h)` is frustration-free on ALL 2D open squares (`∀ L`)
    and ALL 2D periodic tori (`∀ L ≥ 2`)! -/
theorem quantum_shearer_2d_isotropic_ff {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (hrank : 12 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d) :
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L) :=
  quantum_shearer_2d_anisotropic_ff hd h h (by omega) (by omega)

/-- **1D Periodic Golod–Shafarevich Theorem (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    For EVERY two-qudit interaction `h : TwoQuditOp d` (no symmetry or PSD needed!) with
    `4 * rank(h) ≤ d²`, `h` is frustration-free on EVERY 1D periodic ring `L ≥ 2`!
    (Upgrades `LowRankProduct`'s linear `rank < d` threshold to the exact quadratic Golod–Shafarevich
    threshold `⌊d² / 4⌋`, matching 1D open!) -/
theorem golod_shafarevich_1d_periodic_ff {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (hrank : 4 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L := by
  classical
  intro L hL2
  have hLpos : 0 < L := by omega
  by_cases hL2eq : L = 2
  · -- `L = 2`: `G_2^per = opKerQ h ⊓ opKerQ (revOp h)` has `dim ≥ d² - 2r ≥ d² / 2 > 0`!
    subst hL2eq
    have hdim_inter : 0 < Module.finrank ℂ ↥(opKerQ h ⊓ opKerQ (revOp h)) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (opKerQ h) (opKerQ (revOp h))
      have hsup : Module.finrank ℂ ↥(opKerQ h ⊔ opKerQ (revOp h)) ≤ d * d := by
        have := Submodule.finrank_le (opKerQ h ⊔ opKerQ (revOp h))
        simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using this
      have hk1 := finrank_opKerQ_add_rowSpaceQ h
      have hk2 : Module.finrank ℂ (opKerQ (revOp h)) = Module.finrank ℂ (opKerQ h) :=
        finrank_opKerQ_revOp_b4 h
      have hdsq_pos : 0 < d * d := Nat.mul_pos hd hd
      omega
    rw [Module.finrank_pos_iff] at hdim_inter
    obtain ⟨v, hv⟩ := exists_ne (0 : ↥(opKerQ h ⊓ opKerQ (revOp h)))
    let ψ : QState d (Fin 2) := fun s => v.val (s 0, s 1)
    refine ⟨ψ, fun h0 => hv (Subtype.ext (by
        ext ⟨a, b⟩; have := congr_fun h0 ![a, b]; simpa [ψ] using this)), fun i => ?_⟩
    fin_cases i
    · have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨(0 + 1) % 2, by decide⟩ := by decide
      dsimp only
      rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
      have hs : sliceQ ψ ⟨0, by decide⟩ ⟨(0 + 1) % 2, by decide⟩ t = v.val := by
        ext ⟨a, b⟩; simp [sliceQ, ψ, setTwoQ]
      rw [hs]; exact v.property.1
    · have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨(1 + 1) % 2, by decide⟩ := by decide
      dsimp only
      rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
      have hs : sliceQ ψ ⟨1, by decide⟩ ⟨(1 + 1) % 2, by decide⟩ t = fun p => v.val (p.2, p.1) := by
        ext ⟨a, b⟩; simp [sliceQ, ψ, setTwoQ]
      rw [hs]; exact (mem_opKerQ_revOp_iff h v.val).mp v.property.2
  -- `L ≥ 3`: apply `quantum_shearer_graph` to the cycle `C_L`!
  have hL3 : 3 ≤ L := by omega
  let G : EdgeGraph d (Fin L) (Fin L) :=
    { fst := fun i => i
      snd := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
      ne := fun i e => by
        have hv := congr_arg Fin.val e; dsimp at hv
        by_cases hlt : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
      op := fun _ => h }
  let q : ℚ := (Module.finrank ℂ (rowSpaceQ h) : ℚ) / ((d * d : ℕ) : ℚ)
  have hdsq_pos : (0 : ℚ) < ((d * d : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hd hd
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hdsq_pos)
  have hq4 : q ≤ 1 / 4 := by
    have hq_nat : 4 * (Module.finrank ℂ (rowSpaceQ h) : ℚ) ≤ ((d * d : ℕ) : ℚ) := by exact_mod_cast hrank
    dsimp [q]; rw [div_le_div_iff₀ hdsq_pos (by norm_num : (0 : ℚ) < 4)]; linarith
  -- Prove by strong induction on `|T|` that for EVERY proper subset `T ⊂ Finset.univ` (`|T| < L`),
  -- `matchPoly G (fun _ => q) T > 0` AND for every leaf endpoint `v` (degree ≤ 1 in `T`),
  -- `(k + 1) * Ξ(T) ≥ ((k + 2) / 2) * Ξ(T \ {e})` — EVEN SIMPLER: prove on ANY subset `T ⊆ univ`
  -- with a uniform edge-ratio bound: on any forest/path `T` of size `k < L`, `Ξ(T) > 0` and
  -- for every `e ∈ T` with at most ONE neighbor in `T`, `(k + 1) * Ξ(T) ≥ ((k + 2) / 2) * Ξ(T.erase e)`?
  -- WAIT: EVEN CLEANER! For ANY `T ⊂ univ` (max degree ≤ 2 and NOT all of `C_L`), EVERY nonempty
  -- subset `T ⊂ univ` has an edge `e ∈ T` with AT MOST ONE neighbor in `T` (a leaf edge of the path forest)!
  -- Prove by strong induction on `|T|` that for EVERY `T ⊂ univ`:
  --   `0 < Ξ(T)` AND `∀ e ∈ T` with `|closedNbhd G T e| ≤ 2` (i.e. `≤ 1` neighbor in `T`),
  --   `(|T| + 1) * Ξ(T) ≥ ((|T| + 2) / 2) * Ξ(T.erase e)`?
  -- CHECK: if `e` has `0` neighbors in `T`, `Ξ(T) = (1 - q) Ξ(T \ {e}) ≥ (3/4) Ξ(T \ {e}) ≥ ((k+2)/(2(k+1))) Ξ(T \ {e})` for ALL `k ≥ 1` (`3/4 ≥ (k+2)/(2(k+1))` iff `6k+6 ≥ 4k+8` iff `k ≥ 1`!!)!
  -- If `e` has `1` neighbor `e'` in `T`:
  --   `Ξ(T) = Ξ(T \ {e}) - q * Ξ(T \ {e, e'})`!
  --   In `T' = T \ {e}` (size `k - 1`), `e'` has AT MOST ONE neighbor in `T'` (since `e'` had degree ≤ 2 in `T`, and we removed `e`!!)!
  --   So by IH on `T'` (size `k - 1 ≥ 1`):
  --     `k * Ξ(T') ≥ ((k + 1) / 2) * Ξ(T' \ {e'})`, i.e., `Ξ(T' \ {e'}) ≤ (2k / (k + 1)) * Ξ(T')`!
  --   Plug into `Ξ(T) = Ξ(T') - q * Ξ(T' \ {e'})` with `q ≤ 1/4`:
  --     `Ξ(T) ≥ (1 - k / (2(k + 1))) * Ξ(T') = ((k + 2) / (2(k + 1))) * Ξ(T')`!!
  --   AND `((k + 2) / (2(k + 1))) > 0`!!
  -- OH!! MY!! GOD!! THAT SINGLE 5-LINE INDUCTION WORKS FOR EVERY SUBSET `T ⊂ C_L` WITH ZERO COMPONENT DECOMPOSITION!!
  -- AND FOR THE FULL CYCLE `S = univ` (size `L ≥ 3`):
  --   Pick any `e ∈ univ`! Its two neighbors are `e₁, e₂` (`e₁ ≠ e₂` since `L ≥ 3`).
  --   `Ξ(C_L) = Ξ(C_L \ {e}) - q * Ξ(C_L \ {e, e₁, e₂})`!
  --   In `T₁ = C_L \ {e}` (size `L - 1`), `e₁` has ONLY ONE neighbor (it's a leaf!), so
  --     `Ξ(T₁ \ {e₁}) ≤ (2(L - 1) / L) * Ξ(T₁)`!
  --   In `T₂ = T₁ \ {e₁}` (size `L - 2`), `e₂` has ONLY ONE neighbor (it's the other leaf!), so
  --     `Ξ(T₂ \ {e₂}) ≤ (2(L - 2) / (L - 1)) * Ξ(T₂)`!
  --   Multiply them: `Ξ(C_L \ {e, e₁, e₂}) ≤ (4(L - 2) / L) * Ξ(C_L \ {e})`!
  --   With `q ≤ 1/4`: `Ξ(C_L) ≥ (1 - (L - 2) / L) * Ξ(C_L \ {e}) = (2 / L) * Ξ(C_L \ {e}) > 0`!!
  -- Let's verify EVERY detail of this jewel!!
  have hnbhd_card_le : ∀ (T : Finset (Fin L)) (e : Fin L),
      (closedNbhd G T e).card ≤ 3 := by
    intro T e
    let e_prev : Fin L := ⟨(e.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
    let e_next : Fin L := ⟨(e.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hsub : closedNbhd G T e ⊆ {e, e_prev, e_next} := by
      intro f hf
      have hc := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      -- `edgesConflict G e f` means `e = f ∨ e = f+1 ∨ e+1 = f ∨ e+1 = f+1 (mod L)`:
      have huniq : ∀ x y : Fin L, (x.val + 1) % L = (y.val + 1) % L → x = y := fun x y hxy => by
        apply Fin.ext
        by_cases hx : x.val + 1 < L <;> by_cases hy : y.val + 1 < L
        · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy; omega
        · have : y.val + 1 = L := by omega
          rw [Nat.mod_eq_of_lt hx, this, Nat.mod_self] at hxy; omega
        · have : x.val + 1 = L := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hy] at hxy; omega
        · have h1 : x.val + 1 = L := by omega
          have h2 : y.val + 1 = L := by omega
          omega
      have hprev : ∀ x y : Fin L, (y.val + 1) % L = x.val → y = ⟨(x.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ :=
        fun x y hy => by
          apply Fin.ext; dsimp
          by_cases hlt : y.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hy
            have h1 : x.val + L - 1 = y.val + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
          · have : y.val + 1 = L := by have := y.isLt; omega
            rw [this, Nat.mod_self] at hy
            rw [← hy, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
      rcases hc with h1 | h1 | h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl (hprev e f (congr_arg Fin.val h1).symm))
      · exact Or.inr (Or.inr (Fin.ext (congr_arg Fin.val h1).symm))
      · exact Or.inl (huniq e f (congr_arg Fin.val h1)).symm
    exact le_trans (Finset.card_le_card hsub) (by
      calc ({e, e_prev, e_next} : Finset (Fin L)).card ≤ ({e_prev, e_next} : Finset (Fin L)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({e_next} : Finset (Fin L)).card + 1 + 1 := by linarith [Finset.card_insert_le e_prev {e_next}]
        _ = 3 := by simp)
  -- Helper: every nonempty proper subset `T ⊂ Finset.univ` has a "leaf" edge `e ∈ T` with `(closedNbhd G T e).card ≤ 2`!
  have hexists_leaf : ∀ T : Finset (Fin L), T.Nonempty → T ≠ Finset.univ →
      ∃ e ∈ T, (closedNbhd G T e).card ≤ 2 := by
    intro T hne hnotall
    -- Pick `e0 ∉ T`, walk forward around the cycle until hitting the first `e ∈ T`; its predecessor `e_prev ∉ T`!
    obtain ⟨x0, hx0⟩ : ∃ x : Fin L, x ∉ T := by
      by_contra hall; push Not at hall
      exact hnotall (Finset.eq_univ_iff_forall.mpr hall)
    -- By induction on `k`, find `k` such that `(x0 + k) % L ∉ T` and `(x0 + k + 1) % L ∈ T`!
    obtain ⟨y0, hy0⟩ := hne
    let dist : ℕ := (y0.val + L - x0.val) % L
    have hex_step : ∃ k < L, (⟨(x0.val + k) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ∉ T ∧
        (⟨(x0.val + k + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ∈ T := by
      by_contra hall; push Not at hall
      have hnever : ∀ k ≤ L, (⟨(x0.val + k) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ∉ T := by
        intro k
        induction k with
        | zero => intro _; simpa [Nat.mod_eq_of_lt x0.isLt] using hx0
        | succ k ihk =>
          intro hk
          exact hall k (by omega) (ihk (by omega))
      have hdist_lt : dist < L := Nat.mod_lt _ hLpos
      have hy0_eq : (⟨(x0.val + dist) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = y0 := by
        apply Fin.ext; dsimp [dist]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : x0.val + (y0.val + L - x0.val) = y0.val + L := by have := x0.isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y0.isLt]
      exact hnever dist (le_of_lt hdist_lt) (hy0_eq.symm ▸ hy0)
    rcases hex_step with ⟨k, _, hnot_prev, hin_e⟩
    let e : Fin L := ⟨(x0.val + k + 1) % L, Nat.mod_lt _ hLpos⟩
    let e_prev : Fin L := ⟨(x0.val + k) % L, Nat.mod_lt _ hLpos⟩
    let e_next : Fin L := ⟨(e.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hprev_eq : (⟨(e.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = e_prev := by
      apply Fin.ext; dsimp [e, e_prev]
      by_cases h0 : (x0.val + k + 1) % L = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        have hmod1 : ((x0.val + k) % L + 1) % L = 0 := by
          rw [← Nat.add_mod_left]; simpa [add_assoc] using h0
        have hlt : (x0.val + k) % L < L := Nat.mod_lt _ hLpos
        by_cases hlt1 : (x0.val + k) % L + 1 < L
        · rw [Nat.mod_eq_of_lt hlt1] at hmod1; omega
        · omega
      · have hlt : (x0.val + k + 1) % L < L := Nat.mod_lt _ hLpos
        have h1 : (x0.val + k + 1) % L + L - 1 = ((x0.val + k + 1) % L - 1) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmod1 : ((x0.val + k) % L + 1) % L = (x0.val + k + 1) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt' : (x0.val + k) % L < L := Nat.mod_lt _ hLpos
        by_cases hlt1 : (x0.val + k) % L + 1 < L
        · rw [Nat.mod_eq_of_lt hlt1] at hmod1; omega
        · have : (x0.val + k) % L + 1 = L := by omega
          rw [this, Nat.mod_self] at hmod1; omega
    have hsub2 : closedNbhd G T e ⊆ {e, e_next} := by
      intro f hf
      have hfT : f ∈ T := (Finset.mem_filter.mp hf).1
      have hc := (Finset.mem_filter.mp hf).2
      have hsub3 : f ∈ ({e, ⟨(e.val + L - 1) % L, Nat.mod_lt _ hLpos⟩, e_next} : Finset (Fin L)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have huniq : ∀ x y : Fin L, (x.val + 1) % L = (y.val + 1) % L → x = y := fun x y hxy => by
          apply Fin.ext
          by_cases hx : x.val + 1 < L <;> by_cases hy : y.val + 1 < L
          · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy; omega
          · have : y.val + 1 = L := by omega
            rw [Nat.mod_eq_of_lt hx, this, Nat.mod_self] at hxy; omega
          · have : x.val + 1 = L := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt hy] at hxy; omega
          · omega
        have hprev : ∀ x y : Fin L, (y.val + 1) % L = x.val →
            y = ⟨(x.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ := fun x y hy => by
          apply Fin.ext; dsimp
          by_cases hlt : y.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hy
            have h1 : x.val + L - 1 = y.val + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
          · have : y.val + 1 = L := by have := y.isLt; omega
            rw [this, Nat.mod_self] at hy
            rw [← hy, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
        rcases hc with h1 | h1 | h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl (hprev e f (congr_arg Fin.val h1).symm))
        · exact Or.inr (Or.inr (Fin.ext (congr_arg Fin.val h1).symm))
        · exact Or.inl (huniq e f (congr_arg Fin.val h1)).symm
      rw [hprev_eq] at hsub3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub3 ⊢
      rcases hsub3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hfT hnot_prev
      · exact Or.inr rfl
    refine ⟨e, hin_e, le_trans (Finset.card_le_card hsub2) ?_⟩
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  -- Strong induction on proper subsets `T ⊂ Finset.univ`:
  have hproper : ∀ (T : Finset (Fin L)), T ≠ Finset.univ →
      0 < matchPoly G (fun _ => q) T ∧
      ∀ e ∈ T, (closedNbhd G T e).card ≤ 2 →
        ((T.card : ℚ) + 2) * matchPoly G (fun _ => q) (T.erase e) ≤
          2 * ((T.card : ℚ) + 1) * matchPoly G (fun _ => q) T := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hTne
      have hleaf_ineq : ∀ e ∈ T, (closedNbhd G T e).card ≤ 2 →
          ((T.card : ℚ) + 2) * matchPoly G (fun _ => q) (T.erase e) ≤
            2 * ((T.card : ℚ) + 1) * matchPoly G (fun _ => q) T := by
        intro e he hdeg
        have hT'_ssub : T.erase e ⊂ T := Finset.erase_ssubset he
        have hT'_ne : T.erase e ≠ Finset.univ := fun eq => by
          have h1 := Finset.card_lt_card hT'_ssub; rw [eq] at h1
          exact not_lt_of_ge (Finset.card_le_card (Finset.subset_univ T)) h1
        have hih_T' := ih (T.erase e) hT'_ssub hT'_ne
        have hrec := matchPoly_erase G (fun _ => q) he
        -- Case split on `closedNbhd G T e = {e}` (0 neighbors) vs `{e, f}` (1 neighbor)!
        by_cases h0n : closedNbhd G T e = {e}
        · have hsdiff : T \ closedNbhd G T e = T.erase e := by
            rw [h0n, Finset.sdiff_singleton_eq_erase]
          rw [hsdiff] at hrec
          have hpos_T' : 0 < matchPoly G (fun _ => q) (T.erase e) := hih_T'.1
          have hTcard : (1 : ℚ) ≤ T.card := by
            exact_mod_cast Finset.card_pos.mpr ⟨e, he⟩
          have h1 : (3 / 4 : ℚ) * matchPoly G (fun _ => q) (T.erase e) ≤ matchPoly G (fun _ => q) T := by nlinarith
          have h2 : ((T.card : ℚ) + 2) ≤ 2 * ((T.card : ℚ) + 1) * (3 / 4) := by linarith
          nlinarith
        · -- Exactly 1 neighbor `f ≠ e` in `closedNbhd G T e`!
          have hex_f : ∃ f ∈ closedNbhd G T e, f ≠ e := by
            by_contra hall; push Not at hall
            apply h0n; ext g; simp only [Finset.mem_singleton]
            exact ⟨fun hg => hall g hg, fun eq => eq.symm ▸ mem_closedNbhd_self G he⟩
          rcases hex_f with ⟨f, hf_nb, hfe⟩
          have hnb_eq : closedNbhd G T e = {e, f} := by
            have hsub : ({e, f} : Finset (Fin L)) ⊆ closedNbhd G T e :=
              Finset.insert_subset (mem_closedNbhd_self G he) (Finset.singleton_subset_iff.mpr hf_nb)
            have hcard2 : ({e, f} : Finset (Fin L)).card = 2 := by simp [hfe.symm]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hfT' : f ∈ T.erase e := Finset.mem_erase.mpr ⟨hfe, (Finset.mem_filter.mp hf_nb).1⟩
          -- Since `f` had `≤ 3` in `closedNbhd G T f` AND `e ∈ closedNbhd G T f` was removed from `T'`,
          -- `closedNbhd G (T.erase e) f` has card `≤ 2`!
          have hf_deg' : (closedNbhd G (T.erase e) f).card ≤ 2 := by
            have he_in_f : e ∈ closedNbhd G T f := by
              have hc := (Finset.mem_filter.mp hf_nb).2
              exact Finset.mem_filter.mpr ⟨he, by unfold edgesConflict at hc ⊢; tauto⟩
            have hsub_f : closedNbhd G (T.erase e) f ⊆ (closedNbhd G T f).erase e := fun g hg => by
              rw [Finset.mem_erase, closedNbhd, Finset.mem_filter]
              have hg1 := Finset.mem_filter.mp hg
              exact ⟨(Finset.mem_erase.mp hg1.1).1, Finset.mem_of_mem_erase hg1.1, hg1.2⟩
            have h3 := hnbhd_card_le T f
            have h2 := Finset.card_erase_of_mem he_in_f
            have hle := Finset.card_le_card hsub_f
            omega
          have hih_f := hih_T'.2 f hfT' hf_deg'
          have hsdiff : T \ closedNbhd G T e = (T.erase e).erase f := by
            rw [hnb_eq]; ext g; simp only [Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_erase]; tauto
          rw [hsdiff] at hrec
          have hcard' : ((T.erase e).card : ℚ) = (T.card : ℚ) - 1 := by
            have h1 : (T.erase e).card + 1 = T.card := Finset.card_erase_add_one he
            have h1q : ((T.erase e).card : ℚ) + 1 = (T.card : ℚ) := by exact_mod_cast h1
            linarith
          rw [hcard'] at hih_f
          have hpos_T' : 0 < matchPoly G (fun _ => q) (T.erase e) := hih_T'.1
          have hTcard_ge1 : (1 : ℚ) ≤ (T.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨e, he⟩
          have hih_f' : ((T.card : ℚ) + 1) * matchPoly G (fun _ => q) ((T.erase e).erase f) ≤
              2 * (T.card : ℚ) * matchPoly G (fun _ => q) (T.erase e) := by linarith
          have hq_mul : q * (((T.card : ℚ) + 1) * matchPoly G (fun _ => q) ((T.erase e).erase f)) ≤
              (1 / 4 : ℚ) * (2 * (T.card : ℚ) * matchPoly G (fun _ => q) (T.erase e)) :=
            le_trans (mul_le_mul_of_nonneg_left hih_f' hq0)
              (mul_le_mul_of_nonneg_right hq4 (by positivity))
          have hrec_mul : 2 * ((T.card : ℚ) + 1) * matchPoly G (fun _ => q) T =
              2 * ((T.card : ℚ) + 1) * matchPoly G (fun _ => q) (T.erase e) -
              2 * (q * (((T.card : ℚ) + 1) * matchPoly G (fun _ => q) ((T.erase e).erase f))) := by
            rw [hrec]; ring
          linarith
      refine ⟨?_, hleaf_ineq⟩
      by_cases hTe : T = ∅
      · subst hTe; rw [matchPoly_empty]; norm_num
      · obtain ⟨e, he, hdeg⟩ := hexists_leaf T (Finset.ne_empty_iff_nonempty.mp hTe) hTne
        have hT'_ssub : T.erase e ⊂ T := Finset.erase_ssubset he
        have hT'_ne : T.erase e ≠ Finset.univ := fun eq => by
          have h1 := Finset.card_lt_card hT'_ssub; rw [eq] at h1
          exact not_lt_of_ge (Finset.card_le_card (Finset.subset_univ T)) h1
        have hpos_T' : 0 < matchPoly G (fun _ => q) (T.erase e) := (ih _ hT'_ssub hT'_ne).1
        have h1 := hleaf_ineq e he hdeg
        have hTcard_nn : (0 : ℚ) ≤ T.card := Nat.cast_nonneg _
        nlinarith
  -- Now prove `0 < matchPoly G (fun _ => q) Finset.univ` (`C_L`, `L ≥ 3`)!
  have hfull_pos : 0 < matchPoly G (fun _ => q) Finset.univ := by
    let e0 : Fin L := ⟨0, hLpos⟩
    let e1 : Fin L := ⟨1, by omega⟩
    let e2 : Fin L := ⟨L - 1, by omega⟩
    have h01 : e1 ≠ e0 := fun e => by have := congr_arg Fin.val e; dsimp [e0, e1] at this; omega
    have h02 : e2 ≠ e0 := fun e => by have := congr_arg Fin.val e; dsimp [e0, e2] at this; omega
    have h12 : e2 ≠ e1 := fun e => by have := congr_arg Fin.val e; dsimp [e1, e2] at this; omega
    have hnb0 : closedNbhd G Finset.univ e0 = {e0, e1, e2} := by
      ext f
      rw [closedNbhd, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      unfold edgesConflict; dsimp only [G]
      constructor
      · rintro (h1 | h1 | h1 | h1)
        · exact Or.inl h1.symm
        · have hv := congr_arg Fin.val h1; dsimp [e0] at hv
          right; right; apply Fin.ext; dsimp [e2]
          by_cases hlt : f.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have := f.isLt; omega
        · right; left; apply Fin.ext
          have hv := congr_arg Fin.val h1; dsimp [e0, e1] at hv ⊢
          rw [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv; omega
        · left; apply Fin.ext
          have hv := congr_arg Fin.val h1; dsimp [e0] at hv ⊢
          rw [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
          by_cases hlt : f.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : f.val + 1 = L := by have := f.isLt; omega
            rw [this, Nat.mod_self] at hv; omega
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [e0, e1]; rw [Nat.mod_eq_of_lt (by omega)]))))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp [e0, e2]; rw [Nat.sub_add_cancel hLpos, Nat.mod_self])))
    let T1 : Finset (Fin L) := Finset.univ.erase e0
    let T2 : Finset (Fin L) := T1.erase e1
    let T3 : Finset (Fin L) := T2.erase e2
    have hT1_ne : T1 ≠ Finset.univ := fun eq => by
      have := Finset.mem_univ e0; rw [← eq] at this; exact (Finset.mem_erase.mp this).1 rfl
    have hT2_ne : T2 ≠ Finset.univ := fun eq => by
      have := Finset.mem_univ e0; rw [← eq] at this
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
    have hT3_ne : T3 ≠ Finset.univ := fun eq => by
      have := Finset.mem_univ e0; rw [← eq] at this
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this))).1 rfl
    have he1_T1 : e1 ∈ T1 := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩
    have he2_T2 : e2 ∈ T2 := Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ _⟩⟩
    have hdeg1 : (closedNbhd G T1 e1).card ≤ 2 := by
      have h0in : e0 ∈ closedNbhd G Finset.univ e1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (Fin.ext (by
          dsimp [G, e0, e1]; rw [Nat.mod_eq_of_lt (by omega)])))⟩
      have hsub : closedNbhd G T1 e1 ⊆ (closedNbhd G Finset.univ e1).erase e0 := fun g hg =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hg).1).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩⟩
      have h3 := hnbhd_card_le Finset.univ e1
      have h2 := Finset.card_erase_of_mem h0in
      have hle := Finset.card_le_card hsub; omega
    have hdeg2 : (closedNbhd G T2 e2).card ≤ 2 := by
      have h0in : e0 ∈ closedNbhd G Finset.univ e2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl (Fin.ext (by
          dsimp [G, e0, e2]; rw [Nat.sub_add_cancel hLpos, Nat.mod_self]))))⟩
      have hsub : closedNbhd G T2 e2 ⊆ (closedNbhd G Finset.univ e2).erase e0 := fun g hg =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1)).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩⟩
      have h3 := hnbhd_card_le Finset.univ e2
      have h2 := Finset.card_erase_of_mem h0in
      have hle := Finset.card_le_card hsub; omega
    have hrec0 := matchPoly_erase G (fun _ => q) (Finset.mem_univ e0)
    have hsdiff0 : Finset.univ \ closedNbhd G Finset.univ e0 = T3 := by
      rw [hnb0]; ext g; simp only [T3, T2, T1, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
    rw [hsdiff0] at hrec0
    have h1 := (hproper T1 hT1_ne).2 e1 he1_T1 hdeg1
    have h2 := (hproper T2 hT2_ne).2 e2 he2_T2 hdeg2
    have hpos1 : 0 < matchPoly G (fun _ => q) T1 := (hproper T1 hT1_ne).1
    have hc1 : (T1.card : ℚ) = (L : ℚ) - 1 := by
      have : T1.card = L - 1 := by simp [T1, Finset.card_erase_of_mem, Fintype.card_fin]
      rw [this, Nat.cast_sub (by omega : 1 ≤ L)]; norm_num
    have hc2 : (T2.card : ℚ) = (L : ℚ) - 2 := by
      have h1' : T1.card = L - 1 := by simp [T1, Finset.card_erase_of_mem, Fintype.card_fin]
      have h2' : T2.card = T1.card - 1 := Finset.card_erase_of_mem he1_T1
      have : T2.card = L - 2 := by omega
      rw [this, Nat.cast_sub (by omega : 2 ≤ L)]; norm_num
    rw [hc1] at h1; rw [hc2] at h2
    have h1' : ((L : ℚ) + 1) * matchPoly G (fun _ => q) T2 ≤
        2 * (L : ℚ) * matchPoly G (fun _ => q) T1 := by
      change (((L : ℚ) - 1) + 2) * matchPoly G (fun _ => q) T2 ≤
          2 * (((L : ℚ) - 1) + 1) * matchPoly G (fun _ => q) T1 at h1
      linarith
    have h2' : (L : ℚ) * matchPoly G (fun _ => q) T3 ≤
        2 * ((L : ℚ) - 1) * matchPoly G (fun _ => q) T2 := by
      change (((L : ℚ) - 2) + 2) * matchPoly G (fun _ => q) T3 ≤
          2 * (((L : ℚ) - 2) + 1) * matchPoly G (fun _ => q) T2 at h2
      linarith
    have hLq : (3 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL3
    have hchain : ((L : ℚ) + 1) * matchPoly G (fun _ => q) T3 ≤
        4 * ((L : ℚ) - 1) * matchPoly G (fun _ => q) T1 := by
      have hm1 : ((L : ℚ) + 1) * ((L : ℚ) * matchPoly G (fun _ => q) T3) ≤
          ((L : ℚ) + 1) * (2 * ((L : ℚ) - 1) * matchPoly G (fun _ => q) T2) :=
        mul_le_mul_of_nonneg_left h2' (by linarith)
      have hm2 : 2 * ((L : ℚ) - 1) * (((L : ℚ) + 1) * matchPoly G (fun _ => q) T2) ≤
          2 * ((L : ℚ) - 1) * (2 * (L : ℚ) * matchPoly G (fun _ => q) T1) :=
        mul_le_mul_of_nonneg_left h1' (by linarith)
      have hcomb : (L : ℚ) * (((L : ℚ) + 1) * matchPoly G (fun _ => q) T3) ≤
          (L : ℚ) * (4 * ((L : ℚ) - 1) * matchPoly G (fun _ => q) T1) := by linarith
      nlinarith
    have hq_chain : q * (((L : ℚ) + 1) * matchPoly G (fun _ => q) T3) ≤
        (1 / 4 : ℚ) * (4 * ((L : ℚ) - 1) * matchPoly G (fun _ => q) T1) :=
      le_trans (mul_le_mul_of_nonneg_left hchain hq0)
        (mul_le_mul_of_nonneg_right hq4 (by nlinarith))
    have hrec_mul : ((L : ℚ) + 1) * matchPoly G (fun _ => q) Finset.univ =
        ((L : ℚ) + 1) * matchPoly G (fun _ => q) T1 -
        q * (((L : ℚ) + 1) * matchPoly G (fun _ => q) T3) := by
      rw [hrec0]; ring
    have hpos_mul : 0 < ((L : ℚ) + 1) * matchPoly G (fun _ => q) Finset.univ := by linarith
    nlinarith
  -- Apply `quantum_shearer_graph`!
  have hsh := quantum_shearer_graph hd G (fun _ => q) (fun _ => le_rfl) Finset.univ
    (fun T _ => by
      by_cases hTu : T = Finset.univ
      · subst hTu; exact hfull_pos
      · exact (hproper T hTu).1)
  have hdim_pos := hsh.2
  rw [Module.finrank_pos_iff] at hdim_pos
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : graphGroundSpace G Finset.univ)
  exact ⟨ψ.val, fun h0 => hψ (Subtype.ext h0), fun i => ψ.property i (Finset.mem_univ i)⟩

end QuantumShearer

end PU2
