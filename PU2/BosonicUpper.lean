module

public import PU2.SymAntisymCutoffs
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Depth.Rees
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Regular.Category

@[expose] public section


/-!
# PU2.BosonicUpper: Complete Exact Cutoffs for All Exchange-Symmetric (Bosonic) Hamiltonians

This module proves the full, unconditional arbitrary-`d` upper bound for every
exchange-symmetric (bosonic / commutative) nearest-neighbour two-qudit interaction `h`
(`ker h ⊆ Sym²(ℂ^d)`), completing the exact cutoff characterization across all four
lattice geometries:

1. **1D Open Bosonic Cutoff `= d + 1`** (`∀ d ≥ 1`):
   `sym_1d_open_cutoff_upper` + `bosonNilOp_exact_cutoffs`.
2. **1D Periodic Bosonic Cutoff `= d + 1`** (`∀ d ≥ 2`):
   `sym_1d_periodic_cutoff_upper` + `bosonNilOp_exact_cutoffs`.
3. **2D Open Bosonic Cutoff `= ⌈√(d + 1)⌉`** (`∀ d ≥ 1`, exact threshold `L² ≥ d + 1`):
   `sym_2d_open_cutoff_upper` + `bosonNilOp_exact_cutoffs`.
4. **2D Periodic Bosonic Cutoff `= ⌈√(d + 1)⌉`** (`∀ d ≥ 1`, exact threshold `L² ≥ d + 1` for `L ≥ 2`):
   `sym_2d_periodic_cutoff_upper` + `bosonNilOp_2d_periodic_ff`.

### Proof Architecture (Zero `sorry`, Zero `native_decide`, Zero Custom Axioms)
1. **Finite-Union Subspace Avoidance over `ℂ`** (`exists_not_mem_biUnion_subspace`):
   No `ℂ`-vector space is a finite union of proper subspaces.
2. **Coordinate Regular Sequence** (`isRegular_X_list`):
   `[X 0, ..., X (d - 1)]` is a regular sequence on `S = ℂ[X_0, ..., X_{d-1}]` (by induction on `d`).
3. **Homogeneous Degree-2 Regular Sequence via Nullstellensatz + Rees's Theorem**
   (`exists_homogeneous_deg2_isRegular`):
   If the quadratic relations `V₂ ⊆ S₂` have no common nontrivial zero in `ℂ^d`, then
   Hilbert's Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`) gives
   `√I = m = (X_0, ..., X_{d-1})`. By Rees's theorem (`ModuleCat.subsingleton_ext_of_exists_isRegular`),
   `Ext^i_S(S/I, S) = 0` for `i < d`. Inductively avoiding the finite set `associatedPrimes S M`
   inside `V₂` produces a homogeneous degree-2 `S`-regular sequence `[q_1, ..., q_d]` in `V₂`.
4. **Exact Graded Koszul Hilbert-Series Induction** (`homogeneousSubmodule_le_ideal_of_deg2_isRegular`):
   The truncated generating polynomial `(1 + t)^k * (1 + t + ... + t^N)^(d - k)` satisfies the
   exact recurrence `c(k+1, m, n) + c(k, m+1, n-2) = c(k, m+1, n)`, matching the graded quotient
   dimensions of `S / (q_1, ..., q_k)` and forcing `(S / (q_1, ..., q_d))_{d+1} = 0`, hence
   `S_{d+1} ⊆ (q_1, ..., q_d) ⊆ I`.
5. **Symmetric Multilinear Functional & 2D Snake-Path Lifting**:
   Any ground state of an exchange-symmetric interaction on `Fin (d + 1)` is `S_{d+1}`-invariant,
   inducing a linear functional on `S_{d+1}` vanishing on `I ∩ S_{d+1} = S_{d+1}`, hence `ψ = 0`.
   For 2D `L × L` grids with `L² ≥ d + 1`, a snake Hamiltonian path lifts directly to 1D length `L²`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder Pointwise
open MvPolynomial CategoryTheory Abelian RingTheory.Sequence

/-! ### Part 1: Finite-Union Subspace Avoidance over `ℂ` -/

/-- No `ℂ`-vector space is covered by finitely many proper `ℂ`-subspaces. -/
lemma exists_not_mem_biUnion_subspace {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (W : ι → Submodule ℂ V) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih (fun i hi => hW i (Finset.mem_insert_of_mem hi))
    by_cases hua : u ∉ W a
    · refine ⟨u, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hua
      · exact hu i his
    · push Not at hua
      have hWa_ne : W a ≠ ⊤ := hW a (Finset.mem_insert_self a s)
      have hex_w : ∃ w : V, w ∉ W a := by
        by_contra hall
        push Not at hall
        exact hWa_ne (Submodule.eq_top_iff'.mpr hall)
      rcases hex_w with ⟨w, hwa⟩
      -- For each `i ∈ s`, `{c : ℂ | w + c • u ∈ W i}` has at most one element!
      let B (i : ι) : Set ℂ := { c : ℂ | w + c • u ∈ W i }
      have hB_fin : ∀ i ∈ s, (B i).Finite := by
        intro i hi
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
        by_contra hne
        have hsub : (c₁ - c₂) • u ∈ W i := by
          have h1 : (w + c₁ • u) - (w + c₂ • u) ∈ W i := (W i).sub_mem hc₁ hc₂
          simpa [sub_smul] using h1
        have hinv : (c₁ - c₂)⁻¹ • ((c₁ - c₂) • u) ∈ W i := (W i).smul_mem _ hsub
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        exact hu i hi hinv
      let Bad : Set ℂ := {0} ∪ ⋃ i ∈ s, B i
      have hBad_fin : Bad.Finite :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion hB_fin)
      have hex_c : ∃ c : ℂ, c ∉ Bad := (Set.infinite_univ.sdiff hBad_fin).nonempty.imp fun c hc => hc.2
      rcases hex_c with ⟨c₀, hc₀⟩
      refine ⟨w + c₀ • u, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hi_eq | his
      · rw [hi_eq]
        intro hmem
        have hcu : c₀ • u ∈ W a := (W a).smul_mem c₀ hua
        have hw_mem : w ∈ W a := by
          have := (W a).sub_mem hmem hcu
          simpa using this
        exact hwa hw_mem
      · intro hmem
        exact hc₀ (Or.inr (Set.mem_biUnion his hmem))

/-! ### Part 2: Coordinate Regular Sequence `[X 0, ..., X (d - 1)]` in `MvPolynomial (Fin d) ℂ` -/

/-- Auxiliary evaluation algebra hom `ℂ[X_0, ..., X_n] →ₐ[ℂ] ℂ[X_0, ..., X_{n-1}]`
    killing `X 0` and shifting `X i.succ ↦ X i`. -/
noncomputable def killZeroHom (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin n) ℂ) MvPolynomial.X)

lemma killZeroHom_comp_rename (n : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    killZeroHom n (MvPolynomial.rename Fin.succ p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [killZeroHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    simp [killZeroHom]

lemma ker_killZeroHom (n : ℕ) :
    RingHom.ker (killZeroHom n).toRingHom =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)} := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    -- Show `p - rename Fin.succ (killZeroHom n p) ∈ Ideal.span {X 0}` by induction on `p`!
    have hdiff : ∀ q : MvPolynomial (Fin (n + 1)) ℂ,
        q - MvPolynomial.rename Fin.succ (killZeroHom n q) ∈
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)} := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [killZeroHom]
      | add q₁ q₂ h₁ h₂ =>
        have : (q₁ + q₂) - MvPolynomial.rename Fin.succ (killZeroHom n (q₁ + q₂)) =
            (q₁ - MvPolynomial.rename Fin.succ (killZeroHom n q₁)) +
            (q₂ - MvPolynomial.rename Fin.succ (killZeroHom n q₂)) := by
          simp only [map_add]; ring
        rw [this]
        exact Ideal.add_mem _ h₁ h₂
      | mul_X q i hq =>
        refine Fin.cases ?_ ?_ i
        · simp only [killZeroHom, map_mul, aeval_X, Fin.cases_zero, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ q (Ideal.subset_span rfl)
        · intro j
          have heq : q * X j.succ - rename Fin.succ (killZeroHom n (q * X j.succ)) =
              (q - rename Fin.succ (killZeroHom n q)) * X j.succ := by
            simp only [killZeroHom, map_mul, aeval_X, Fin.cases_succ, rename_X]; ring
          rw [heq]
          exact Ideal.mul_mem_right _ _ hq
    have hmem := hdiff p
    have hp0 : killZeroHom n p = 0 := hp
    simpa [hp0] using hmem
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [killZeroHom]

/-- `MvPolynomial (Fin (n + 1)) ℂ ⧸ (X 0) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ`. -/
noncomputable def quotXZeroEquiv (n : ℕ) :
    (MvPolynomial (Fin (n + 1)) ℂ ⧸
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)}) ≃+*
      MvPolynomial (Fin n) ℂ :=
  (Ideal.quotEquivOfEq (ker_killZeroHom n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (killZeroHom n).toRingHom)
      fun p => ⟨MvPolynomial.rename Fin.succ p, killZeroHom_comp_rename n p⟩)

lemma quotXZeroEquiv_mk (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    quotXZeroEquiv n (Ideal.Quotient.mk _ p) = killZeroHom n p := by
  rfl

/-- The coordinate sequence `[X 0, ..., X (d - 1)]` is a regular sequence on `MvPolynomial (Fin d) ℂ`. -/
theorem isRegular_X_list (d : ℕ) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin d) ℂ)
      (List.ofFn (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ)) := by
  induction d with
  | zero =>
    simp only [List.ofFn_zero]
    exact IsRegular.nil (MvPolynomial (Fin 0) ℂ) (MvPolynomial (Fin 0) ℂ)
  | succ n ih =>
    rw [List.ofFn_succ, isRegular_cons_iff']
    refine ⟨?_, ?_⟩
    · -- `X 0` is regular on the integral domain `MvPolynomial (Fin (n + 1)) ℂ`.
      exact fun a b hab => mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hab
    · -- Transport `ih` across `QuotSMulTop (X 0) S_{n+1} ≃ S_{n+1} ⧸ (X 0) ≃ S_n`!
      have hsmul_top : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ) •
          (⊤ : Submodule (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (n + 1)) ℂ)) =
          Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)} := by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
      let e1 : QuotSMulTop (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)
          (MvPolynomial (Fin (n + 1)) ℂ) ≃+
          (MvPolynomial (Fin (n + 1)) ℂ ⧸
            Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)}) :=
        Submodule.quotEquivOfEq _ _ hsmul_top
      have : RingHomInvPair (quotXZeroEquiv n).toRingHom (quotXZeroEquiv n).symm.toRingHom :=
        ⟨RingHom.ext (quotXZeroEquiv n).symm_apply_apply, RingHom.ext (quotXZeroEquiv n).apply_symm_apply⟩
      have : RingHomInvPair (quotXZeroEquiv n).symm.toRingHom (quotXZeroEquiv n).toRingHom :=
        ⟨RingHom.ext (quotXZeroEquiv n).apply_symm_apply, RingHom.ext (quotXZeroEquiv n).symm_apply_apply⟩
      let e : QuotSMulTop (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)
          (MvPolynomial (Fin (n + 1)) ℂ) ≃ₛₗ[(quotXZeroEquiv n).toRingHom]
          MvPolynomial (Fin n) ℂ :=
        { toFun := fun q => quotXZeroEquiv n (e1 q)
          invFun := fun p => e1.symm ((quotXZeroEquiv n).symm p)
          left_inv := fun q => by simp
          right_inv := fun p => by simp
          map_add' := fun x y => by simp
          map_smul' := fun r q => by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
            obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
            change quotXZeroEquiv n (Ideal.Quotient.mk _ (b * a)) =
              quotXZeroEquiv n (Ideal.Quotient.mk _ b) * quotXZeroEquiv n (Ideal.Quotient.mk _ a)
            rw [← map_mul, ← map_mul] }
      have hmap : ((List.ofFn fun i : Fin n => (MvPolynomial.X i.succ : MvPolynomial (Fin (n + 1)) ℂ)).map
          (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)}))).map
          (quotXZeroEquiv n).toRingHom =
          List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ) := by
        simp [List.map_ofFn, Function.comp_def, quotXZeroEquiv_mk, killZeroHom]
      rw [LinearEquiv.isRegular_congr' (σ := (quotXZeroEquiv n).toRingHom)
        (σ' := (quotXZeroEquiv n).symm.toRingHom) e, hmap]
      exact ih

/-! ### Part 3: Homogeneous Degree-2 Regular Sequence via Nullstellensatz & Rees's Theorem -/

lemma ker_eval_zero (d : ℕ) :
    RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) =
      Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ)) := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hdiff : ∀ q : MvPolynomial (Fin d) ℂ,
        q - MvPolynomial.C (MvPolynomial.eval 0 q) ∈
          Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ h₁ h₂ =>
        have : (q₁ + q₂) - C (eval 0 (q₁ + q₂)) =
            (q₁ - C (eval 0 q₁)) + (q₂ - C (eval 0 q₂)) := by simp [map_add]; ring
        rw [this]
        exact Ideal.add_mem _ h₁ h₂
      | mul_X q i _ =>
        simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ q (Ideal.subset_span ⟨i, rfl⟩)
    have hp' : MvPolynomial.eval (0 : Fin d → ℂ) p = 0 := hp
    have h := hdiff p
    rw [hp', map_zero, sub_zero] at h
    exact h
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

private lemma finsupp_degree_eq_sum {d : ℕ} (m : Fin d →₀ ℕ) :
    m.degree = ∑ i : Fin d, m i := by
  change ∑ i ∈ m.support, m i = ∑ i : Fin d, m i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

lemma eval_zero_of_isHomogeneous_pos {d n : ℕ} (hn : 0 < n) {q : MvPolynomial (Fin d) ℂ}
    (hq : q.IsHomogeneous n) : MvPolynomial.eval (0 : Fin d → ℂ) q = 0 := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg : m.degree = n := (hq.degree_eq_sum_deg_support hm).symm
  have hne : m ≠ 0 := by
    intro h0; subst h0; simp at hdeg; omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  have hprod0 : (∏ j : Fin d, (0 : ℂ) ^ m j) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact zero_pow (by simpa using hi)
  simp only [Pi.zero_apply]
  rw [hprod0, mul_zero]

private lemma smul_top_quotSMulTop_lt {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {I : Ideal R} {r : R} (hr : r ∈ I)
    (hI : I • (⊤ : Submodule R M) < ⊤) :
    I • (⊤ : Submodule R (QuotSMulTop r M)) < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro heq
  apply hI.ne
  have hcom := congrArg (Submodule.comap (Submodule.mkQ _)) heq
  simpa [Submodule.comap_smul_top_of_surjective I _ (Submodule.mkQ_surjective _),
    Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem I).mpr hr),
    ← Submodule.ideal_span_singleton_smul] using hcom

/-- **Homogeneous Degree-2 Regular Sequence Construction (Nullstellensatz + Rees + Associated Primes)**:
    If `V₂ ⊆ S₂` is a `ℂ`-subspace of homogeneous degree-2 polynomials in `S = ℂ[X_0, ..., X_{d-1}]`
    with no common nontrivial zero in `ℂ^d`, then there exists an `S`-regular sequence
    `rs = [q_1, ..., q_d]` of length `d` consisting ENTIRELY of elements `q_i ∈ V₂`! -/
theorem exists_homogeneous_deg2_isRegular {d : ℕ}
    (V₂ : Submodule ℂ (MvPolynomial (Fin d) ℂ))
    (hdeg2 : ∀ q ∈ V₂, q.IsHomogeneous 2)
    (hzero : ∀ u : Fin d → ℂ, (∀ q ∈ V₂, MvPolynomial.eval u q = 0) → u = 0) :
    ∃ rs : List (MvPolynomial (Fin d) ℂ),
      rs.length = d ∧ (∀ q ∈ rs, q ∈ V₂) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin d) ℂ) rs := by
  classical
  let S := MvPolynomial (Fin d) ℂ
  let I : Ideal S := Ideal.span (V₂ : Set S)
  let m : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin d → S))
  -- Step 1: `I ≤ m` and `zeroLocus ℂ I = {0}`, hence `I.radical = m` by Nullstellensatz!
  have hI_le_m : I ≤ m := by
    rw [Ideal.span_le]
    intro q hq
    dsimp only [m]
    rw [SetLike.mem_coe, ← ker_eval_zero d, RingHom.mem_ker]
    exact eval_zero_of_isHomogeneous_pos (by omega) (hdeg2 q hq)
  have hzl_eq : MvPolynomial.zeroLocus (K := ℂ) I = {0} := by
    ext u
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      refine hzero u fun q hq => ?_
      have := hu q (Ideal.subset_span hq)
      simpa using this
    · rintro rfl q hq
      have hm_mem : q ∈ RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) := by
        rw [ker_eval_zero d]; exact hI_le_m hq
      simpa [RingHom.mem_ker] using hm_mem
  have hrad : I.radical = m := by
    dsimp only [m]
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hzl_eq, ← ker_eval_zero d]
    ext p
    simp [RingHom.mem_ker]
  -- Step 2: `m • ⊤ < ⊤` on `S`, and `Module.support S (S ⧸ I) ⊆ PrimeSpectrum.zeroLocus m`.
  have hm_ne_top : m ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) := by
      rw [ker_eval_zero d]; change (1 : S) ∈ m; rw [htop]; trivial
    simp [RingHom.mem_ker] at h1
  have hm_smul_lt : m • (⊤ : Submodule S S) < ⊤ := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr hm_ne_top
  have hI_smul_lt : I • (⊤ : Submodule S S) < ⊤ :=
    lt_of_le_of_lt (Submodule.smul_mono hI_le_m le_rfl) hm_smul_lt
  have hsupp_sub : Module.support S (ModuleCat.of S (S ⧸ I)) ⊆ PrimeSpectrum.zeroLocus (m : Set S) := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, ← PrimeSpectrum.zeroLocus_radical, hrad]
  -- Step 3: Apply Rees's theorem (`subsingleton_ext_of_exists_isRegular`) to `xs = List.ofFn X`!
  let N : ModuleCat.{0} S := ModuleCat.of S (S ⧸ I)
  have hExt_S : ∀ i < d, Subsingleton (Ext N (ModuleCat.of S S) i) := by
    have hxs_mem : ∀ r ∈ List.ofFn (MvPolynomial.X : Fin d → S), r ∈ m := by
      intro r hr
      rw [List.mem_ofFn] at hr
      rcases hr with ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j, rfl⟩
    have hrees := ModuleCat.subsingleton_ext_of_exists_isRegular m N hsupp_sub
      (ModuleCat.of S S) hm_smul_lt (List.ofFn (MvPolynomial.X : Fin d → S))
      hxs_mem (isRegular_X_list d)
    intro i hi
    exact hrees i (by simpa using hi)
  -- Step 4: Inductively build an `M`-regular sequence of length `n` inside `V₂`!
  have hind : ∀ (n : ℕ) (M : ModuleCat.{0} S) [Module.Finite S M],
      I • (⊤ : Submodule S M) < ⊤ →
      (∀ i < n, Subsingleton (Ext N M i)) →
      ∃ rs : List S, rs.length = n ∧ (∀ q ∈ rs, q ∈ V₂) ∧ RingTheory.Sequence.IsRegular M rs := by
    intro n
    induction n with
    | zero =>
      intro M _ hlt _
      have : Nontrivial M := (Submodule.nontrivial_iff S).mp (nontrivial_of_lt _ _ hlt)
      exact ⟨[], rfl, by simp, IsRegular.nil S M⟩
    | succ n ih =>
      intro M _ hlt hExt
      -- Extract an `M`-regular element `x ∈ I` from `Ext^0(S/I, M) = 0`.
      have hsubHom : Subsingleton (N ⟶ M) := Ext.addEquiv₀.subsingleton_congr.mp (hExt 0 (Nat.zero_lt_succ n))
      have hsubLinN : Subsingleton (N →ₗ[S] M) := ModuleCat.homAddEquiv.symm.subsingleton
      have hsubLin : Subsingleton ((S ⧸ I) →ₗ[S] M) := hsubLinN
      obtain ⟨x, hx_ann, hx_reg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hsubLin
      have hx_I : x ∈ I := by rwa [Ideal.annihilator_quotient] at hx_ann
      -- Use finiteness of `associatedPrimes S M` + subspace avoidance to pick `q ∈ V₂` regular on `M`!
      have hAss_fin : (associatedPrimes S M).Finite := associatedPrimes.finite S M
      let sAss : Finset (Ideal S) := hAss_fin.toFinset
      let W (p : Ideal S) : Submodule ℂ V₂ :=
        (p.restrictScalars ℂ).comap V₂.subtype
      have hW_ne_top : ∀ p ∈ sAss, W p ≠ ⊤ := by
        intro p hp htop
        have hp_ass : p ∈ associatedPrimes S M := hAss_fin.mem_toFinset.mp hp
        have hV₂_le : (V₂ : Set S) ⊆ (p : Set S) := by
          intro q hq
          have hmem : (⟨q, hq⟩ : V₂) ∈ W p := htop ▸ Submodule.mem_top
          exact hmem
        have hI_le_p : I ≤ p := Ideal.span_le.mpr hV₂_le
        have hx_p : x ∈ ⋃ P ∈ associatedPrimes S M, (P : Set S) :=
          Set.mem_biUnion hp_ass (hI_le_p hx_I)
        rw [biUnion_associatedPrimes_eq_zero_divisors S M] at hx_p
        rcases hx_p with ⟨m₀, hm₀_ne, hxm₀⟩
        have h0 : x • m₀ = x • (0 : M) := by rw [hxm₀, smul_zero]
        exact hm₀_ne (hx_reg h0)
      obtain ⟨⟨q, hq_V₂⟩, hq_avoid⟩ := exists_not_mem_biUnion_subspace sAss W hW_ne_top
      have hq_reg : IsSMulRegular M q := by
        intro m₁ m₂ hm
        dsimp only at hm
        have hsub0 : q • (m₁ - m₂) = 0 := by rw [smul_sub, hm, sub_self]
        by_contra hne
        have hzd : q ∈ { r : S | ∃ y : M, y ≠ 0 ∧ r • y = 0 } :=
          ⟨m₁ - m₂, sub_ne_zero.mpr hne, hsub0⟩
        rw [← biUnion_associatedPrimes_eq_zero_divisors S M] at hzd
        rcases Set.mem_iUnion₂.mp hzd with ⟨p, hp_ass, hqp⟩
        exact hq_avoid p (hAss_fin.mem_toFinset.mpr hp_ass) hqp
      -- Descend `Ext` vanishing to `QuotSMulTop q M` via the covariant long exact sequence!
      have hExt' : ∀ i < n, Subsingleton (Ext N (ModuleCat.of S (QuotSMulTop q M)) i) := by
        intro i hi
        have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExt i (by omega))
        have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExt (i + 1) (by omega))
        exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
          ((Ext.covariant_sequence_exact₃' N (IsSMulRegular.smulShortComplex_shortExact hq_reg)) i (i + 1) rfl)
          (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
      have hq_I : q ∈ I := Ideal.subset_span hq_V₂
      obtain ⟨rs, hlen, hmem, hreg⟩ :=
        ih (ModuleCat.of S (QuotSMulTop q M)) (smul_top_quotSMulTop_lt hq_I hlt) hExt'
      refine ⟨q :: rs, by simp [hlen], ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrs
        · exact hq_V₂
        · exact hmem r hrs
      · rw [isRegular_cons_iff]
        exact ⟨hq_reg, hreg⟩
  exact hind d (ModuleCat.of S S) hI_smul_lt hExt_S

/-! ### Part 4: Exact Graded Koszul Hilbert-Series Induction (`S_{d+1} ⊆ Ideal.ofList rs`) -/

/-- Homogeneous component of a product with a homogeneous degree-2 polynomial. -/
lemma homogeneousComponent_mul_deg2 {d : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : q.IsHomogeneous 2) (g : MvPolynomial (Fin d) ℂ) (n : ℕ) :
    MvPolynomial.homogeneousComponent n (g * q) =
      if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) g * q else 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hdeg h2 h2
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    by_cases hq0 : q.coeff ab.2 = 0
    · simp [hq0]
    · have hab2 : ab.2.degree = 2 := (hq.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hq0)).symm
      have hab1 : ab.1.degree = n - 2 := by
        have htot : (ab.1 + ab.2).degree = ab.1.degree + ab.2.degree := map_add _ _ _
        rw [hsum, hdeg] at htot
        omega
      simp [MvPolynomial.coeff_homogeneousComponent, hab1]
  · have hzero_c : (0 : MvPolynomial (Fin d) ℂ).coeff m = 0 := rfl
    rw [hzero_c, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    by_cases hq0 : q.coeff ab.2 = 0
    · simp [hq0]
    · have hab2 : ab.2.degree = 2 := (hq.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hq0)).symm
      have htot : (ab.1 + ab.2).degree = ab.1.degree + ab.2.degree := map_add _ _ _
      rw [hsum, hdeg] at htot
      omega
  · have hmul_hom : (MvPolynomial.homogeneousComponent (n - 2) g * q).IsHomogeneous n := by
      have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous (n - 2) g).mul hq
      rwa [Nat.sub_add_cancel h2] at h1
    exact (hmul_hom.coeff_eq_zero hdeg).symm
  · simp

/-- Every `f ∈ Ideal.ofList qs` (with degree-2 homogeneous generators `qs`) has every
    homogeneous component in `Ideal.ofList qs`. -/
lemma ofList_deg2_homogeneous_and_split {d : ℕ} :
    ∀ (qs : List (MvPolynomial (Fin d) ℂ)), (∀ q ∈ qs, q.IsHomogeneous 2) →
      ∀ (f : MvPolynomial (Fin d) ℂ), f ∈ Ideal.ofList qs →
        ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ Ideal.ofList qs := by
  intro qs
  induction qs with
  | nil =>
    intro _ f hf n
    have h0 : f = 0 := by simpa [Ideal.ofList] using hf
    subst h0; simp
  | cons q qs ih =>
    intro hqs f hf n
    have hq2 : q.IsHomogeneous 2 := hqs q (List.mem_cons_self ..)
    have hqs2 : ∀ r ∈ qs, r.IsHomogeneous 2 := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    have hsup : Ideal.ofList (q :: qs) = Ideal.span {q} ⊔ Ideal.ofList qs := by
      simp only [Ideal.ofList]
      rw [← Ideal.span_union]
      congr 1; ext r; simp
    rw [hsup, Submodule.mem_sup] at hf ⊢
    rcases hf with ⟨u, hu, v, hv, rfl⟩
    rw [Ideal.mem_span_singleton] at hu
    rcases hu with ⟨g, rfl⟩
    rw [map_add, mul_comm q g, homogeneousComponent_mul_deg2 hq2 g n]
    refine ⟨if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) g * q else 0, ?_,
      MvPolynomial.homogeneousComponent n v, ih hqs2 v hv n, rfl⟩
    split_ifs
    · rw [Ideal.mem_span_singleton]; exact ⟨_, mul_comm _ _⟩
    · exact Ideal.zero_mem _

/-- Truncated Koszul generating polynomial `(1 + t)^k * (1 + t + ... + t^N)^m` in `Polynomial ℕ`. -/
noncomputable def koszulPoly (N k m : ℕ) : Polynomial ℕ :=
  (1 + Polynomial.X) ^ k * (∑ j ∈ Finset.range (N + 1), Polynomial.X ^ j) ^ m

lemma koszulPoly_step_coeff (N k m n : ℕ) (hn : n ≤ N) :
    (koszulPoly N (k + 1) m).coeff n +
      (if 2 ≤ n then (koszulPoly N k (m + 1)).coeff (n - 2) else 0) =
      (koszulPoly N k (m + 1)).coeff n := by
  -- Work in `Polynomial ℤ` using `(1 - X) * ∑_{j=0}^N X^j = 1 - X^{N+1}`!
  let G : Polynomial ℤ := ∑ j ∈ Finset.range (N + 1), Polynomial.X ^ j
  have hgeom : (1 - Polynomial.X) * G = 1 - Polynomial.X ^ (N + 1) := by
    have := geom_sum_mul (Polynomial.X : Polynomial ℤ) (N + 1)
    have hneg : (1 - Polynomial.X) * G = -(G * (Polynomial.X - 1)) := by ring
    rw [hneg, this]; ring
  let A : Polynomial ℤ := (1 + Polynomial.X) ^ k * G ^ m
  have hid : (1 + Polynomial.X) * A + Polynomial.X ^ 2 * (A * G) =
      A * G + (1 + Polynomial.X) * A * Polynomial.X ^ (N + 1) := by
    have h1 : (1 - Polynomial.X ^ 2) * (A * G) =
        (1 + Polynomial.X) * A * (1 - Polynomial.X ^ (N + 1)) := by
      calc (1 - Polynomial.X ^ 2) * (A * G)
          = (1 + Polynomial.X) * A * ((1 - Polynomial.X) * G) := by ring
        _ = (1 + Polynomial.X) * A * (1 - Polynomial.X ^ (N + 1)) := by rw [hgeom]
    linear_combination -h1
  have hcoeff_id := congr_arg (fun p : Polynomial ℤ => p.coeff n) hid
  have hhigh : ((1 + Polynomial.X) * A * Polynomial.X ^ (N + 1)).coeff n = 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    simp [show ¬ N + 1 ≤ n by omega]
  rw [Polynomial.coeff_add, Polynomial.coeff_add, hhigh, add_zero] at hcoeff_id
  -- Match casts from `Polynomial ℕ` to `Polynomial ℤ`.
  have hcast : ∀ (a b j : ℕ), ((koszulPoly N a b).coeff j : ℤ) =
      (((1 + Polynomial.X : Polynomial ℤ) ^ a * G ^ b)).coeff j := by
    intro a b j
    have hmap : Polynomial.map (Nat.castRingHom ℤ) (koszulPoly N a b) =
        (1 + Polynomial.X : Polynomial ℤ) ^ a * G ^ b := by
      simp [koszulPoly, G, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_sum]
    rw [← hmap, Polynomial.coeff_map]
    rfl
  have hcast2 : ∀ (a b : ℕ),
      (if 2 ≤ n then ((koszulPoly N a b).coeff (n - 2) : ℤ) else 0) =
      (Polynomial.X ^ 2 * ((1 + Polynomial.X : Polynomial ℤ) ^ a * G ^ b)).coeff n := by
    intro a b
    rw [mul_comm (Polynomial.X ^ 2), Polynomial.coeff_mul_X_pow']
    split_ifs with h2
    · exact hcast a b (n - 2)
    · rfl
  have h1 : (1 + Polynomial.X) * A = (1 + Polynomial.X) ^ (k + 1) * G ^ m := by
    dsimp only [A]; rw [pow_succ']; ring
  have h2 : A * G = (1 + Polynomial.X) ^ k * G ^ (m + 1) := by
    dsimp only [A]; rw [pow_succ]; ring
  rw [h1, h2] at hcoeff_id
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, hcast (k + 1) m n, hcast k (m + 1) n]
  have hite : ((if 2 ≤ n then (koszulPoly N k (m + 1)).coeff (n - 2) else 0 : ℕ) : ℤ) =
      if 2 ≤ n then ((koszulPoly N k (m + 1)).coeff (n - 2) : ℤ) else 0 := by
    split_ifs <;> simp
  rw [hite, hcast2 k (m + 1)]
  exact hcoeff_id

/-- Base case (`k = 0`): `finrank ℂ (homogeneousSubmodule (Fin d) ℂ n) = (koszulPoly N 0 d).coeff n`
    for every `n ≤ N`. -/
lemma finrank_homogeneousSubmodule_eq_koszulPoly (d N n : ℕ) (hn : n ≤ N) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ n) =
      (koszulPoly N 0 d).coeff n := by
  classical
  -- Step 1: `finrank` equals `card { m : Fin d → ℕ | ∑ i, m i = n }` via monomial basis!
  let T : Finset (Fin d → ℕ) :=
    (Finset.univ : Finset (Fin d → Fin (N + 1))).image (fun f i => (f i).val) |>.filter
      (fun f => ∑ i : Fin d, f i = n)
  let bFun (f : T) : MvPolynomial.homogeneousSubmodule (Fin d) ℂ n :=
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f.val) 1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      refine MvPolynomial.isHomogeneous_monomial 1 ?_
      have hf : ∑ i : Fin d, f.val i = n := (Finset.mem_filter.mp f.property).2
      rw [finsupp_degree_eq_sum]
      simpa using hf⟩
  have hb_li : LinearIndependent ℂ bFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc f
    have hval := congr_arg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, bFun] at hval
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin d) ℂ =>
      p.coeff (Finsupp.equivFunOnFinite.symm f.val)) hval
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
      MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single f] at hcoeff
    · simpa using hcoeff
    · intro g _ hgf
      have hne : Finsupp.equivFunOnFinite.symm g.val ≠ Finsupp.equivFunOnFinite.symm f.val :=
        fun e => hgf (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective e))
      simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ f) hm
  have hb_span : ⊤ ≤ Submodule.span ℂ (Set.range bFun) := by
    intro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hexp : p = ∑ m ∈ p.support, p.coeff m • MvPolynomial.monomial m (1 : ℂ) := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmem_T : ∀ m ∈ p.support, (fun i : Fin d => m i) ∈ T := by
      intro m hm
      have hdeg : m.degree = n := (hp.degree_eq_sum_deg_support hm).symm
      have hsum : ∑ i : Fin d, m i = n := by
        rw [finsupp_degree_eq_sum] at hdeg
        exact hdeg
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => ⟨m i, by
        have hle : m i ≤ ∑ j : Fin d, m j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩, Finset.mem_univ _, rfl⟩, hsum⟩
    have hsub_eq : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin d) ℂ n) =
        ∑ m ∈ p.support.attach, p.coeff m.val • bFun ⟨fun i => m.val i, hmem_T m.val m.property⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bFun]
      rw [← Finset.sum_attach p.support (fun m => p.coeff m • MvPolynomial.monomial m (1 : ℂ))] at hexp
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 2; ext i; simp
    rw [hsub_eq]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let B : Module.Basis T ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ n) :=
    Module.Basis.mk hb_li hb_span
  have hfin : Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ n) = T.card := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_coe]
  rw [hfin]
  -- Step 2: Prove `T.card = ((∑_{j=0}^N X^j)^d).coeff n` by induction on `d`!
  have hcard_poly : ∀ (m : ℕ) (k : ℕ), k ≤ N →
      (((Finset.univ : Finset (Fin m → Fin (N + 1))).image (fun f i => (f i).val)).filter
        (fun f => ∑ i : Fin m, f i = k)).card =
      ((∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ m).coeff k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      simp only [pow_zero, Polynomial.coeff_one]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · simp [hk0, Ne.symm hk0]
    | succ m ihm =>
      intro k hk
      rw [pow_succ, Polynomial.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        ((∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ m).coeff a *
        (∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j).coeff b) k]
      -- Simplify the second factor (`= 1` since `k - a ≤ k ≤ N`).
      have hsec : ∀ a ∈ Finset.range (k + 1),
          (∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j).coeff (k - a) = 1 := by
        intro a ha
        have ha_le : k - a < N + 1 := by rw [Finset.mem_range] at ha; omega
        change (Polynomial.lcoeff ℕ (k - a)) (∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j) = 1
        rw [map_sum]
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Finset.mem_range.mpr ha_le]
      have hsum_rhs :
          (∑ a ∈ Finset.range (k + 1),
            ((∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ m).coeff a *
            (∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℕ) ^ j).coeff (k - a)) =
          ∑ a ∈ Finset.range (k + 1),
            (((Finset.univ : Finset (Fin m → Fin (N + 1))).image (fun f i => (f i).val)).filter
              (fun f => ∑ i : Fin m, f i = a)).card := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hsec a ha, mul_one, ← ihm a (by rw [Finset.mem_range] at ha; omega)]
      rw [hsum_rhs]
      -- Partition `T_{m+1, k}` by the sum `a = ∑_{i : Fin m} f (i.castSucc) ∈ range (k + 1)`!
      let T' := ((Finset.univ : Finset (Fin (m + 1) → Fin (N + 1))).image (fun f i => (f i).val)).filter
        (fun f => ∑ i : Fin (m + 1), f i = k)
      rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (m + 1) → ℕ => ∑ i : Fin m, f i.castSucc)
        (t := Finset.range (k + 1))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ k := by rw [Finset.mem_range] at ha; omega
        refine Finset.card_bij (fun f _ => fun i : Fin m => f i.castSucc) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          rcases Finset.mem_filter.mp hf.1 with ⟨himg, hsum⟩
          rcases Finset.mem_image.mp himg with ⟨g, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => g i.castSucc, Finset.mem_univ _, rfl⟩, hf.2⟩
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
          have ha1 := (Finset.mem_filter.mp hf₁).2
          have ha2 := (Finset.mem_filter.mp hf₂).2
          rw [Fin.sum_univ_castSucc] at h1 h2
          ext j
          refine Fin.lastCases ?_ ?_ j
          · omega
          · intro i; exact congr_fun heq i
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨himg, hsum⟩
          rcases Finset.mem_image.mp himg with ⟨g, _, rfl⟩
          let g' : Fin (m + 1) → Fin (N + 1) := Fin.snoc g ⟨k - a, by omega⟩
          refine ⟨fun i => (g' i).val, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g', Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
            · rw [Fin.sum_univ_castSucc]
              simp only [g', Fin.snoc_castSucc, Fin.snoc_last]
              dsimp only at hsum
              omega
            · simp [g', Fin.snoc_castSucc, hsum]
          · ext i; simp [g', Fin.snoc_castSucc]
      · intro f hf
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        have hsum := (Finset.mem_filter.mp hf).2
        rw [Fin.sum_univ_castSucc] at hsum
        omega
  simpa [koszulPoly] using hcard_poly d n hn

/-- **Graded Koszul Exact-Sequence Step**:
    If `J = Ideal.ofList qs` (with all `q' ∈ qs` homogeneous of degree 2) and `q` is homogeneous
    of degree 2 and `IsSMulRegular (S ⧸ J) q`, then for EVERY `n : ℕ`:
    `hdim (q :: qs) n + (if 2 ≤ n then hdim qs (n - 2) else 0) = hdim qs n`. -/
lemma graded_quotient_finrank_step {d : ℕ} (qs : List (MvPolynomial (Fin d) ℂ))
    (hqs : ∀ r ∈ qs, r.IsHomogeneous 2) (q : MvPolynomial (Fin d) ℂ) (hq : q.IsHomogeneous 2)
    (hreg : IsSMulRegular (MvPolynomial (Fin d) ℂ ⧸ Ideal.ofList qs) q) (n : ℕ) :
    let H (m : ℕ) := MvPolynomial.homogeneousSubmodule (Fin d) ℂ m
    let U (l : List (MvPolynomial (Fin d) ℂ)) (m : ℕ) : Submodule ℂ (H m) :=
      ((Ideal.ofList l).restrictScalars ℂ).comap (H m).subtype
    Module.finrank ℂ (H n ⧸ U (q :: qs) n) +
      (if 2 ≤ n then Module.finrank ℂ (H (n - 2) ⧸ U qs (n - 2)) else 0) =
      Module.finrank ℂ (H n ⧸ U qs n) := by
  classical
  intro H U
  have : ∀ m, FiniteDimensional ℂ (H m) := fun m =>
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin d) ℂ m)
  have hsup : Ideal.ofList (q :: qs) = Ideal.span {q} ⊔ Ideal.ofList qs := by
    simp only [Ideal.ofList]
    rw [← Ideal.span_union]
    congr 1; ext r; simp
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte]
    -- Define the injective linear map `μ : (H (n - 2) ⧸ U qs (n - 2)) →ₗ[ℂ] (H n ⧸ U qs n)` via `p ↦ q * p`.
    let mulRaw : H (n - 2) →ₗ[ℂ] H n :=
      { toFun := fun p => ⟨q * p.val, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have h1 := hq.mul ((MvPolynomial.mem_homogeneousSubmodule (n - 2) p.val).mp p.property)
          rwa [show 2 + (n - 2) = n by omega] at h1⟩
        map_add' := fun x y => Subtype.ext (mul_add q x.val y.val)
        map_smul' := fun c x => Subtype.ext (by simp [Algebra.mul_smul_comm]) }
    let μ : (H (n - 2) ⧸ U qs (n - 2)) →ₗ[ℂ] (H n ⧸ U qs n) :=
      (U qs (n - 2)).mapQ (U qs n) mulRaw (fun p hp => by
        change q * p.val ∈ Ideal.ofList qs
        exact Ideal.mul_mem_left _ q hp)
    -- Step 1: `μ` is injective because `q` is regular on `S ⧸ Ideal.ofList qs`!
    have hμ_inj : Function.Injective μ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [LinearMap.mem_ker] at hx
      change (U qs n).mkQ (mulRaw p) = 0 at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      have hqp : q * p.val ∈ Ideal.ofList qs := hx
      have hq0 : q • (Ideal.Quotient.mk (Ideal.ofList qs) p.val) = 0 := by
        change Ideal.Quotient.mk (Ideal.ofList qs) (q * p.val) = 0
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hqp
      have hp0 : Ideal.Quotient.mk (Ideal.ofList qs) p.val = 0 :=
        hreg (by simpa using hq0)
      have hp_mem : p ∈ U qs (n - 2) := (Ideal.Quotient.eq_zero_iff_mem).mp hp0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hp_mem
    -- Step 2: `LinearMap.range μ` equals `(U (q :: qs) n).map (U qs n).mkQ`!
    have hrange_eq : LinearMap.range μ = (U (q :: qs) n).map (U qs n).mkQ := by
      ext y
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (U qs n) y
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective (U qs (n - 2)) x
        have hdiff : mulRaw p - f ∈ U qs n := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change (U qs n).mkQ (mulRaw p) - (U qs n).mkQ f = 0
          exact sub_eq_zero.mpr hx
        refine ⟨f, ?_, rfl⟩
        change f.val ∈ Ideal.ofList (q :: qs)
        rw [hsup]
        have h1 : q * p.val ∈ Ideal.span {q} ⊔ Ideal.ofList qs :=
          Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨p.val, rfl⟩)
        have h2 : q * p.val - f.val ∈ Ideal.span {q} ⊔ Ideal.ofList qs :=
          Submodule.mem_sup_right hdiff
        have h3 := Submodule.sub_mem _ h1 h2
        simpa using h3
      · rintro ⟨f', hf', heq⟩
        have hdiff : f' - f ∈ U qs n := by
          rw [← Submodule.Quotient.mk_eq_zero]; exact sub_eq_zero.mpr heq
        have hf_mem : f.val ∈ Ideal.ofList (q :: qs) := by
          have hqs_le : Ideal.ofList qs ≤ Ideal.ofList (q :: qs) := by rw [hsup]; exact le_sup_right
          have hsub := Ideal.sub_mem _ hf' (hqs_le hdiff)
          simpa using hsub
        rw [hsup, Submodule.mem_sup] at hf_mem
        rcases hf_mem with ⟨u, hu, v, hv, hsum⟩
        rw [Ideal.mem_span_singleton] at hu
        rcases hu with ⟨g, rfl⟩
        -- Take degree-`n` homogeneous component of `f.val = q * g + v`!
        have hf_hom := congr_arg (MvPolynomial.homogeneousComponent n) hsum
        rw [MvPolynomial.homogeneousComponent_of_mem f.property, map_add, mul_comm q g,
          homogeneousComponent_mul_deg2 hq g n] at hf_hom
        simp only [hn2, ↓reduceIte] at hf_hom
        let p : H (n - 2) := ⟨MvPolynomial.homogeneousComponent (n - 2) g,
          MvPolynomial.mem_homogeneousSubmodule (n - 2) _ |>.mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous (n - 2) g)⟩
        refine ⟨(U qs (n - 2)).mkQ p, ?_⟩
        change (U qs n).mkQ (mulRaw p) = (U qs n).mkQ f
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change q * p.val - f.val ∈ Ideal.ofList qs
        have hsub_eq : q * p.val - f.val = - MvPolynomial.homogeneousComponent n v := by
          dsimp only [p]; rw [← hf_hom]; ring
        rw [hsub_eq]
        exact Submodule.neg_mem _ (ofList_deg2_homogeneous_and_split qs hqs v hv n)
    -- Step 3: Rank-nullity on `H n ⧸ U qs n` with submodule `range μ = (U (q::qs) n).map mkQ`!
    have hle : U qs n ≤ U (q :: qs) n := fun f hf => by
      change f.val ∈ Ideal.ofList (q :: qs)
      rw [hsup]; exact Submodule.mem_sup_right hf
    let eQ : ((H n ⧸ U qs n) ⧸ (U (q :: qs) n).map (U qs n).mkQ) ≃ₗ[ℂ] (H n ⧸ U (q :: qs) n) :=
      Submodule.quotientQuotientEquivQuotient (U qs n) (U (q :: qs) n) hle
    have hdim_q := Submodule.finrank_quotient_add_finrank ((U (q :: qs) n).map (U qs n).mkQ)
    rw [eQ.finrank_eq, ← hrange_eq, LinearMap.finrank_range_of_inj hμ_inj] at hdim_q
    exact hdim_q
  · simp only [hn2, ↓reduceIte, add_zero]
    -- For `n < 2`, `U (q :: qs) n = U qs n`!
    have hUeq : U (q :: qs) n = U qs n := by
      apply le_antisymm
      · intro f hf
        change f.val ∈ Ideal.ofList (q :: qs) at hf
        rw [hsup, Submodule.mem_sup] at hf
        rcases hf with ⟨u, hu, v, hv, hsum⟩
        rw [Ideal.mem_span_singleton] at hu
        rcases hu with ⟨g, rfl⟩
        have hf_hom := congr_arg (MvPolynomial.homogeneousComponent n) hsum
        rw [MvPolynomial.homogeneousComponent_of_mem f.property, map_add, mul_comm q g,
          homogeneousComponent_mul_deg2 hq g n] at hf_hom
        simp only [hn2, ↓reduceIte, zero_add] at hf_hom
        change f.val ∈ Ideal.ofList qs
        rw [← hf_hom]
        exact ofList_deg2_homogeneous_and_split qs hqs v hv n
      · intro f hf
        change f.val ∈ Ideal.ofList (q :: qs)
        rw [hsup]; exact Submodule.mem_sup_right hf
    rw [hUeq]

/-- **Koszul Vanishing Theorem (`S_{d+1} ⊆ Ideal.ofList rs`)**:
    For ANY `S`-regular sequence `rs` of length `d` consisting of homogeneous degree-2 polynomials
    in `S = ℂ[X_0, ..., X_{d-1}]`, EVERY homogeneous polynomial of degree `d + 1` lies in
    `Ideal.ofList rs`! -/
theorem homogeneousSubmodule_le_ideal_of_deg2_isRegular {d : ℕ}
    (rs : List (MvPolynomial (Fin d) ℂ)) (hlen : rs.length = d)
    (hdeg : ∀ q ∈ rs, q.IsHomogeneous 2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin d) ℂ) rs) :
    ∀ f : MvPolynomial (Fin d) ℂ, f.IsHomogeneous (d + 1) → f ∈ Ideal.ofList rs := by
  classical
  let N := d + 1
  let H (m : ℕ) := MvPolynomial.homogeneousSubmodule (Fin d) ℂ m
  let U (l : List (MvPolynomial (Fin d) ℂ)) (m : ℕ) : Submodule ℂ (H m) :=
    ((Ideal.ofList l).restrictScalars ℂ).comap (H m).subtype
  have : ∀ m, FiniteDimensional ℂ (H m) := fun m =>
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin d) ℂ m)
  -- Induct on prefixes of `rs` (in reverse, i.e., induct on `k ≤ d` taking `rs.take k`)!
  have hprefix : ∀ k : ℕ, k ≤ d → ∀ n : ℕ, n ≤ N →
      Module.finrank ℂ (H n ⧸ U (rs.take k) n) = (koszulPoly N k (d - k)).coeff n := by
    intro k
    induction k with
    | zero =>
      intro _ n hn
      have hU0 : U (rs.take 0) n = ⊥ := by
        ext ⟨f, hf⟩
        simp [U, Ideal.ofList]
      let e := Submodule.quotEquivOfEqBot (U (rs.take 0) n) hU0
      rw [e.finrank_eq, Nat.sub_zero]
      exact finrank_homogeneousSubmodule_eq_koszulPoly d N n hn
    | succ k ih =>
      intro hk n hn
      have hk_lt : k < rs.length := by omega
      let q := rs[k]'hk_lt
      have htake : rs.take (k + 1) = rs.take k ++ [q] := List.take_succ_eq_append_getElem hk_lt
      -- `Ideal.ofList (rs.take k ++ [q]) = Ideal.ofList (q :: rs.take k)`!
      have hofList_eq : Ideal.ofList (rs.take (k + 1)) = Ideal.ofList (q :: rs.take k) := by
        rw [htake]
        simp only [Ideal.ofList]
        congr 1; ext r; simp [or_comm]
      have hU_eq : U (rs.take (k + 1)) n = U (q :: rs.take k) n := by
        simp [U, hofList_eq]
      rw [hU_eq]
      -- Extract `IsSMulRegular (S ⧸ Ideal.ofList (rs.take k)) q` from `IsRegular S rs`!
      have hreg_q : IsSMulRegular (MvPolynomial (Fin d) ℂ ⧸ Ideal.ofList (rs.take k)) q := by
        have hsplit : rs = rs.take k ++ q :: rs.drop (k + 1) := by
          conv_lhs => rw [← List.take_append_drop k rs]
          rw [← List.cons_getElem_drop_succ (h := hk_lt)]
        rw [hsplit] at hreg
        have hweak := hreg.1
        rw [isWeaklyRegular_append_iff] at hweak
        have hcons := hweak.2
        rw [isWeaklyRegular_cons_iff'] at hcons
        -- Transport `hcons.1` across `S ⧸ Ideal.ofList (rs.take k) • ⊤ ≃ₗ S ⧸ Ideal.ofList (rs.take k)`.
        have heq_sub : Ideal.ofList (rs.take k) • (⊤ : Submodule (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin d) ℂ)) =
            Ideal.ofList (rs.take k) := by rw [smul_eq_mul, Ideal.mul_top]
        let e : (MvPolynomial (Fin d) ℂ ⧸ (Ideal.ofList (rs.take k) • (⊤ : Submodule _ _))) ≃ₗ[MvPolynomial (Fin d) ℂ]
            (MvPolynomial (Fin d) ℂ ⧸ Ideal.ofList (rs.take k)) :=
          Submodule.quotEquivOfEq _ _ heq_sub
        intro x y hxy
        apply e.symm.injective
        apply hcons.1
        dsimp only at hxy ⊢
        rw [← map_smul, ← map_smul, hxy]
      have hqs_deg : ∀ r ∈ rs.take k, r.IsHomogeneous 2 :=
        fun r hr => hdeg r (List.mem_of_mem_take hr)
      have hq_deg : q.IsHomogeneous 2 := hdeg q (List.getElem_mem hk_lt)
      have hstep := graded_quotient_finrank_step (rs.take k) hqs_deg q hq_deg hreg_q n
      have hprev1 := ih (by omega) n hn
      have hprev2 : (if 2 ≤ n then Module.finrank ℂ (H (n - 2) ⧸ U (rs.take k) (n - 2)) else 0) =
          if 2 ≤ n then (koszulPoly N k (d - k)).coeff (n - 2) else 0 := by
        split_ifs with h2
        · exact ih (by omega) (n - 2) (by omega)
        · rfl
      have hsub_eq : d - k = (d - (k + 1)) + 1 := by omega
      have hpoly := koszulPoly_step_coeff N k (d - (k + 1)) n hn
      rw [← hsub_eq] at hpoly
      change Module.finrank ℂ (H n ⧸ U (q :: rs.take k) n) +
          (if 2 ≤ n then Module.finrank ℂ (H (n - 2) ⧸ U (rs.take k) (n - 2)) else 0) =
          Module.finrank ℂ (H n ⧸ U (rs.take k) n) at hstep
      rw [hprev1, hprev2] at hstep
      omega
  -- Evaluate at `k = d, n = d + 1`!
  have hfinal := hprefix d le_rfl (d + 1) le_rfl
  rw [show rs.take d = rs from List.take_of_length_le (by omega), Nat.sub_self] at hfinal
  have hzero_coeff : (koszulPoly N d 0).coeff (d + 1) = 0 := by
    simp only [koszulPoly, pow_zero, mul_one]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg_le : ((1 + Polynomial.X : Polynomial ℕ) ^ d).natDegree ≤ d * (1 + Polynomial.X : Polynomial ℕ).natDegree :=
      Polynomial.natDegree_pow_le
    have h1x : (1 + Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := by
      simp
    have hmul : d * (1 + Polynomial.X : Polynomial ℕ).natDegree ≤ d * 1 :=
      Nat.mul_le_mul_left d h1x
    omega
  rw [hzero_coeff] at hfinal
  have htop : U rs (d + 1) = ⊤ := by
    have h1 := Submodule.finrank_quotient_add_finrank (U rs (d + 1))
    rw [hfinal, zero_add] at h1
    exact Submodule.eq_top_of_finrank_eq h1
  intro f hf
  have hmem : (⟨f, (MvPolynomial.mem_homogeneousSubmodule (d + 1) f).mpr hf⟩ : H (d + 1)) ∈ U rs (d + 1) := by
    rw [htop]; trivial
  exact hmem

/-! ### Part 5: Bridge to Exchange-Symmetric Spin Chains & Exact Cutoffs Across All 4 Geometries -/

/-- Quadratic polynomial `Q_r = ∑_{i, j} r(i, j) X_i X_j` associated to `r : TwoQudit d`. -/
noncomputable def quadPoly {d : ℕ} (r : TwoQudit d) : MvPolynomial (Fin d) ℂ :=
  ∑ p : Fin d × Fin d, MvPolynomial.C (r p) * (MvPolynomial.X p.1 * MvPolynomial.X p.2)

lemma quadPoly_isHomogeneous {d : ℕ} (r : TwoQudit d) : (quadPoly r).IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun p _ => ?_
  have h2 : (MvPolynomial.X p.1 * MvPolynomial.X p.2 : MvPolynomial (Fin d) ℂ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ p.1).mul (MvPolynomial.isHomogeneous_X ℂ p.2)
  exact h2.C_mul (r p)

lemma eval_quadPoly {d : ℕ} (r : TwoQudit d) (u : Qudit d) :
    MvPolynomial.eval u (quadPoly r) = r ⬝ᵥ tensorVecQ u u := by
  simp only [quadPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
    tensorVecQ]

/-- Any 1D open ground state of an exchange-symmetric interaction `h` is invariant under ALL
    permutations `σ : Equiv.Perm (Fin L)`. -/
lemma symOp_groundState_perm_invariant {d L : ℕ} {h : TwoQuditOp d} (hsym : IsSymOpQ h)
    {ψ : QState d (Fin L)} (hψ : ψ ∈ GroundSpace1DOpenQ h L) :
    ∀ (σ : Equiv.Perm (Fin L)) (s : Fin L → Fin d), ψ (s ∘ σ) = ψ s := by
  have hadj : ∀ (i : Fin L) (hi : i.val + 1 < L) (s : Fin L → Fin d),
      ψ (s ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = ψ s := by
    intro i hi s
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) s
    have hsw := hsym _ hker (s ⟨i.val + 1, hi⟩) (s i)
    simp only [sliceQ, setTwoQ_self] at hsw
    rw [comp_swap_adj_eq_setTwoQ s i hi]
    exact hsw
  -- Any transposition `Equiv.swap i j` (`i < j`) is a product of adjacent swaps!
  have hswap_lt : ∀ (gap : ℕ) (i j : Fin L), i.val < j.val → j.val - i.val = gap →
      ∀ s : Fin L → Fin d, ψ (s ∘ Equiv.swap i j) = ψ s := by
    intro gap
    induction gap with
    | zero => intro i j hij hgap _; omega
    | succ g ih =>
      intro i j hij hgap s
      have hi : i.val + 1 < L := by omega
      let i1 : Fin L := ⟨i.val + 1, hi⟩
      by_cases hg : g = 0
      · have hj : j = i1 := Fin.ext (by dsimp [i1]; omega)
        subst hj; exact hadj i hi s
      · have hlt' : i1.val < j.val := by dsimp [i1]; omega
        have hgap' : j.val - i1.val = g := by dsimp [i1]; omega
        have hne_i_i1 : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
        have hne_i_j : i ≠ j := by intro e; rw [e] at hij; exact lt_irrefl _ hij
        have hne_i1_j : i1 ≠ j := by intro e; rw [e] at hlt'; exact lt_irrefl _ hlt'
        -- `swap i j = swap i i1 * swap i1 j * swap i i1`!
        have hconj : Equiv.swap i j = (Equiv.swap i i1).trans ((Equiv.swap i1 j).trans (Equiv.swap i i1)) := by
          ext k
          simp only [Equiv.trans_apply]
          by_cases h1 : k = i
          · subst h1; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_i_j.symm hne_i1_j.symm]
          · by_cases h2 : k = j
            · subst h2; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_i_j.symm hne_i1_j.symm]
            · by_cases h3 : k = i1
              · subst h3; simp [Equiv.swap_apply_right, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hne_i_i1 hne_i_j]
              · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h3,
                  Equiv.swap_apply_of_ne_of_ne h3 h2]
        have hcomp : s ∘ Equiv.swap i j =
            ((s ∘ Equiv.swap i i1) ∘ Equiv.swap i1 j) ∘ Equiv.swap i i1 := by
          rw [hconj]; rfl
        rw [hcomp, hadj i hi, ih i1 j hlt' hgap', hadj i hi]
  have hswap : ∀ (i j : Fin L) (s : Fin L → Fin d), ψ (s ∘ Equiv.swap i j) = ψ s := by
    intro i j s
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : i.val < j.val
      · exact hswap_lt (j.val - i.val) i j h2 rfl s
      · have h3 : j.val < i.val := by have : i.val ≠ j.val := fun e => h1 (Fin.ext e); omega
        rw [Equiv.swap_comm]
        exact hswap_lt (i.val - j.val) j i h3 rfl s
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro s; rfl
  | swap_mul f x y _ ih =>
    intro s
    have hcomp : s ∘ (Equiv.swap x y * f) = (s ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih, hswap x y]

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ, ih]; rfl

/-- Letter-multiplicity Finsupp of a configuration `s : Fin L → Fin d`. -/
noncomputable def wordCount {d L : ℕ} (s : Fin L → Fin d) : Fin d →₀ ℕ :=
  ∑ k : Fin L, Finsupp.single (s k) 1

lemma wordCount_degree {d L : ℕ} (s : Fin L → Fin d) : (wordCount s).degree = L := by
  unfold wordCount
  rw [finsupp_degree_eq_sum]
  simp_rw [finset_sum_finsupp_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp

lemma wordCount_eq_iff_perm {d L : ℕ} (s₁ s₂ : Fin L → Fin d) :
    wordCount s₁ = wordCount s₂ ↔ ∃ σ : Equiv.Perm (Fin L), s₁ ∘ σ = s₂ := by
  classical
  constructor
  · intro heq
    have hcard : ∀ a : Fin d, (Finset.univ.filter fun k => s₁ k = a).card =
        (Finset.univ.filter fun k => s₂ k = a).card := by
      intro a
      have ha := congr_arg (fun f : Fin d →₀ ℕ => f a) heq
      simp only [wordCount, finset_sum_finsupp_apply, Finsupp.single_apply, Finset.sum_boole,
        Nat.cast_id] at ha
      simpa [eq_comm] using ha
    -- Build a bijection between fibers of `s₂` and `s₁` for each `a : Fin d`.
    have hex_e : ∀ a : Fin d,
        Nonempty ({k : Fin L // s₂ k = a} ≃ {k : Fin L // s₁ k = a}) := by
      intro a
      apply Fintype.card_eq.mp
      simp only [Fintype.card_subtype]
      exact (hcard a).symm
    let e (a : Fin d) : {k : Fin L // s₂ k = a} ≃ {k : Fin L // s₁ k = a} :=
      Classical.choice (hex_e a)
    let fwd : Fin L → Fin L := fun k => (e (s₂ k) ⟨k, rfl⟩).val
    let bwd : Fin L → Fin L := fun k => ((e (s₁ k)).symm ⟨k, rfl⟩).val
    have hfwd_s : ∀ k, s₁ (fwd k) = s₂ k := fun k => (e (s₂ k) ⟨k, rfl⟩).property
    have hbwd_s : ∀ k, s₂ (bwd k) = s₁ k := fun k => ((e (s₁ k)).symm ⟨k, rfl⟩).property
    have hcast_symm : ∀ (a b : Fin d) (h : a = b) (j : Fin L) (hj : s₁ j = a),
        ((e a).symm ⟨j, hj⟩).val = ((e b).symm ⟨j, hj.trans h⟩).val := by
      rintro a _ rfl j hj; rfl
    have hcast_fwd : ∀ (a b : Fin d) (h : a = b) (j : Fin L) (hj : s₂ j = a),
        (e a ⟨j, hj⟩).val = (e b ⟨j, hj.trans h⟩).val := by
      rintro a _ rfl j hj; rfl
    refine ⟨{ toFun := fwd, invFun := bwd, left_inv := ?_, right_inv := ?_ }, funext hfwd_s⟩
    · intro k
      have h1 : (⟨fwd k, hfwd_s k⟩ : {j : Fin L // s₁ j = s₂ k}) = e (s₂ k) ⟨k, rfl⟩ := rfl
      have h2 : ((e (s₂ k)).symm (e (s₂ k) ⟨k, rfl⟩)).val = k := by simp
      dsimp only [bwd]
      rw [hcast_symm (s₁ (fwd k)) (s₂ k) (hfwd_s k) (fwd k) rfl, h1]
      exact h2
    · intro k
      have h1 : (⟨bwd k, hbwd_s k⟩ : {j : Fin L // s₂ j = s₁ k}) = (e (s₁ k)).symm ⟨k, rfl⟩ := rfl
      have h2 : (e (s₁ k) ((e (s₁ k)).symm ⟨k, rfl⟩)).val = k := by simp
      dsimp only [fwd]
      rw [hcast_fwd (s₂ (bwd k)) (s₁ k) (hbwd_s k) (bwd k) rfl, h1]
      exact h2
  · rintro ⟨σ, rfl⟩
    unfold wordCount
    exact (Fintype.sum_equiv σ (fun x => Finsupp.single (s₁ (σ x)) 1)
      (fun y => Finsupp.single (s₁ y) 1) fun _ => rfl).symm

lemma exists_word_of_degree {d L : ℕ} (m : Fin d →₀ ℕ) (hm : m.degree = L) :
    ∃ s : Fin L → Fin d, wordCount s = m := by
  classical
  -- Build a list of length `L` by concatenating `m a` copies of `a` for each `a : Fin d`.
  let lst : List (Fin d) := (List.finRange d).flatMap fun a => List.replicate (m a) a
  have hlen : lst.length = L := by
    have h1 : lst.length = ∑ a : Fin d, m a := by
      simp only [lst, List.length_flatMap, List.length_replicate, list_sum_map_finRange]
    rw [finsupp_degree_eq_sum] at hm
    exact h1.trans hm
  let s : Fin L → Fin d := fun k => lst[k.val]'(by omega)
  refine ⟨s, ?_⟩
  ext a
  simp only [wordCount, finset_sum_finsupp_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  have hcnt : (Finset.univ.filter fun k : Fin L => a = s k).card = lst.count a := by
    have hofFn : List.ofFn s = lst := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2; simp [s]
    rw [← hofFn, List.count_ofFn]
    congr 1; ext k; simp [eq_comm]
  rw [hcnt]
  simp only [lst, List.count_flatMap, list_sum_map_finRange]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    dsimp only [Function.comp_apply]
    rw [List.count_replicate]
    simp only [beq_iff_eq]
    split_ifs with h
    · exact absurd h hba
    · rfl
  · intro hm'; exact absurd (Finset.mem_univ a) hm'

lemma prod_X_eq_monomial_wordCount {d L : ℕ} (s : Fin L → Fin d) :
    (∏ k : Fin L, (MvPolynomial.X (s k) : MvPolynomial (Fin d) ℂ)) =
      MvPolynomial.monomial (wordCount s) 1 := by
  classical
  have hgen : ∀ (t : Finset (Fin L)),
      (∏ k ∈ t, (MvPolynomial.X (s k) : MvPolynomial (Fin d) ℂ)) =
        MvPolynomial.monomial (∑ k ∈ t, Finsupp.single (s k) 1) 1 := by
    intro t
    induction t using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact hgen Finset.univ

/-- **Main Bosonic / Exchange-Symmetric 1D Open Upper Bound (ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY exchange-symmetric interaction `h : TwoQuditOp d`
    (`ker h ⊆ Sym²(ℂ^d)`), if `h` is 1D open frustration-free at length `L = d + 1`, then
    there exists a nonzero single-qudit vector `u : Qudit d` with `|u⟩ ⊗ |u⟩ ∈ ker h`!
    In particular, `h` is frustration-free at EVERY size across all four lattice geometries! -/
theorem sym_1d_open_cutoff_upper {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d) (hsym : IsSymOpQ h)
    (hff : IsFF1DOpenQ h (d + 1)) :
    ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  classical
  by_contra hno
  push Not at hno
  -- Build the subspace `V₂ = { quadPoly r | r ∈ rowSpaceQ h } ⊆ S₂`.
  let quadLin : TwoQudit d →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
    { toFun := quadPoly
      map_add' := fun r₁ r₂ => by
        simp only [quadPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        simp only [quadPoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
          Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc] }
  let V₂ : Submodule ℂ (MvPolynomial (Fin d) ℂ) := (rowSpaceQ h).map quadLin
  have hdeg2 : ∀ q ∈ V₂, q.IsHomogeneous 2 := by
    rintro _ ⟨r, _, rfl⟩; exact quadPoly_isHomogeneous r
  have hzero : ∀ u : Fin d → ℂ, (∀ q ∈ V₂, MvPolynomial.eval u q = 0) → u = 0 := by
    intro u hu
    by_contra hu_ne
    have hker : tensorVecQ u u ∈ opKerQ h := by
      rw [mem_opKerQ_iff_forall_rowSpaceQ]
      intro r hr
      have := hu (quadPoly r) ⟨r, hr, rfl⟩
      rwa [eval_quadPoly] at this
    exact hno u hu_ne hker
  -- By Nullstellensatz + Rees + Koszul, every homogeneous degree-`(d+1)` polynomial lies in `I = Ideal.span V₂`!
  obtain ⟨rs, hlen, hrs_mem, hreg⟩ := exists_homogeneous_deg2_isRegular V₂ hdeg2 hzero
  have hrs_deg : ∀ q ∈ rs, q.IsHomogeneous 2 := fun q hq => hdeg2 q (hrs_mem q hq)
  have hall_in_I : ∀ f : MvPolynomial (Fin d) ℂ, f.IsHomogeneous (d + 1) →
      f ∈ Ideal.span (V₂ : Set (MvPolynomial (Fin d) ℂ)) := by
    intro f hf
    have hmem := homogeneousSubmodule_le_ideal_of_deg2_isRegular rs hlen hrs_deg hreg f hf
    have hle : Ideal.ofList rs ≤ Ideal.span (V₂ : Set (MvPolynomial (Fin d) ℂ)) :=
      Ideal.span_le.mpr fun q hq => Ideal.subset_span (hrs_mem q hq)
    exact hle hmem
  -- Now take a nonzero ground state `ψ ∈ GroundSpace1DOpenQ h (d + 1)` and derive `ψ = 0`!
  rcases hff with ⟨ψ, hψ_ne, hψ_bonds⟩
  have hψ_perm := symOp_groundState_perm_invariant hsym hψ_bonds
  -- Define the well-defined `ℂ`-linear functional `Λ : S →ₗ[ℂ] ℂ` evaluating degree-`(d+1)` monomials on `ψ`!
  let valMon (m : Fin d →₀ ℕ) : ℂ :=
    if hm : m.degree = d + 1 then ψ (Classical.choose (exists_word_of_degree m hm)) else 0
  have hvalMon_eq : ∀ s : Fin (d + 1) → Fin d, valMon (wordCount s) = ψ s := by
    intro s
    have hdeg := wordCount_degree s
    simp only [valMon, hdeg, ↓reduceDIte]
    have hspec := Classical.choose_spec (exists_word_of_degree (wordCount s) hdeg)
    obtain ⟨σ, hσ⟩ := (wordCount_eq_iff_perm _ s).mp hspec
    have hperm := hψ_perm σ (Classical.choose (exists_word_of_degree (wordCount s) hdeg))
    rw [hσ] at hperm
    exact hperm.symm
  let Λ : MvPolynomial (Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑ m ∈ f.support, f.coeff m * valMon m
      map_add' := fun f g => by
        have hsub1 : f.support ⊆ f.support ∪ g.support := Finset.subset_union_left
        have hsub2 : g.support ⊆ f.support ∪ g.support := Finset.subset_union_right
        have hsub3 : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
        rw [Finset.sum_subset hsub1 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
            Finset.sum_subset hsub2 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
            Finset.sum_subset hsub3 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by
          rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        have hsub : (c • f).support ⊆ f.support := fun m hm => by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          intro h0
          apply hm
          rw [AddMonoidAlgebra.coeff_smul, smul_apply, h0, smul_zero]
        rw [Finset.sum_subset hsub (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])]
        refine Finset.sum_congr rfl fun m _ => by
          rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_assoc] }
  have hΛ_mon : ∀ (m : Fin d →₀ ℕ) (c : ℂ), Λ (MvPolynomial.monomial m c) = c * valMon m := by
    intro m c
    by_cases hc : c = 0
    · subst hc; simp
    · simp [Λ, MvPolynomial.support_monomial, hc]
  -- Step A: `Λ (monomial m 1 * quadPoly r) = 0` for every `m` and `r ∈ rowSpaceQ h`!
  have hΛ_mon_quad : ∀ (m : Fin d →₀ ℕ) (r : TwoQudit d), r ∈ rowSpaceQ h →
      Λ (MvPolynomial.monomial m 1 * quadPoly r) = 0 := by
    intro m r hr
    have hexp : MvPolynomial.monomial m 1 * quadPoly r =
        ∑ p : Fin d × Fin d,
          MvPolynomial.monomial (m + Finsupp.single p.1 1 + Finsupp.single p.2 1) (r p) := by
      simp only [quadPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, ← MvPolynomial.monomial_zero', MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial]
      simp [add_assoc]
    rw [hexp, map_sum]
    simp_rw [hΛ_mon]
    by_cases hdeg : m.degree + 2 = d + 1
    · have hm_deg : m.degree = d - 1 := by omega
      obtain ⟨t, ht⟩ := exists_word_of_degree m hm_deg
      let z0 : Fin d := ⟨0, hd⟩
      let i0 : Fin (d + 1) := ⟨0, by omega⟩
      let i1 : Fin (d + 1) := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i0, i1] at this; omega
      let tFull : Fin (d + 1) → Fin d := fun k =>
        if h2 : k.val < 2 then z0 else t ⟨k.val - 2, by omega⟩
      have hwc : ∀ p : Fin d × Fin d,
          wordCount (setTwoQ tFull i0 i1 p.1 p.2) =
            m + Finsupp.single p.1 1 + Finsupp.single p.2 1 := by
        intro p
        unfold wordCount
        have hmem0 : i0 ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ i0
        have hmem1 : i1 ∈ (Finset.univ : Finset (Fin (d + 1))).erase i0 :=
          Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
        rw [setTwoQ_first, setTwoQ_second _ hne01]
        have htail : (∑ k ∈ ((Finset.univ : Finset (Fin (d + 1))).erase i0).erase i1,
            Finsupp.single (setTwoQ tFull i0 i1 p.1 p.2 k) 1) = wordCount t := by
          unfold wordCount
          refine Finset.sum_bij (fun k hk => ⟨k.val - 2, by
            have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hv0 : k.val ≠ 0 := fun e => hk0 (Fin.ext e)
            have hv1 : k.val ≠ 1 := fun e => hk1 (Fin.ext e)
            have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1a : k₁.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1 (Fin.ext e)
            have h1b : k₁.val ≠ 1 := fun e => (Finset.mem_erase.mp hk₁).1 (Fin.ext e)
            have h2a : k₂.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1 (Fin.ext e)
            have h2b : k₂.val ≠ 1 := fun e => (Finset.mem_erase.mp hk₂).1 (Fin.ext e)
            have hv := congr_arg Fin.val heq
            exact Fin.ext (by dsimp at hv; omega)
          · intro j _
            refine ⟨⟨j.val + 2, by have := j.isLt; omega⟩, ?_, Fin.ext (by simp)⟩
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, Finset.mem_univ _⟩
            · intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
            · intro e; have := congr_arg Fin.val e; dsimp [i0] at this; omega
          · intro k hk
            have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hge : ¬ k.val ≤ 1 := by
              have hv0 : k.val ≠ 0 := fun e => hk0 (Fin.ext e)
              have hv1 : k.val ≠ 1 := fun e => hk1 (Fin.ext e)
              omega
            simp [setTwoQ, hk0, hk1, tFull, hge]
        rw [htail, ht]
        abel
      have hker := ((applyTwoSiteQ_eq_zero_iff h hne01 ψ).mp (hψ_bonds i0 (by dsimp [i0]; omega))) tFull
      have hdot0 : r ⬝ᵥ sliceQ ψ i0 i1 tFull = 0 :=
        (mem_opKerQ_iff_forall_rowSpaceQ h _).mp hker r hr
      have heq_dot : (∑ p : Fin d × Fin d, r p * valMon (m + Finsupp.single p.1 1 + Finsupp.single p.2 1)) =
          r ⬝ᵥ sliceQ ψ i0 i1 tFull := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hwc p, hvalMon_eq]
        rfl
      rw [heq_dot, hdot0]
    · refine Finset.sum_eq_zero fun p _ => ?_
      have hne_deg : (m + Finsupp.single p.1 1 + Finsupp.single p.2 1).degree ≠ d + 1 := by
        have hsingle : ∀ a : Fin d, (Finsupp.single a 1).degree = 1 := fun a => by
          rw [finsupp_degree_eq_sum]; simp [Finsupp.single_apply]
        have htot : (m + Finsupp.single p.1 1 + Finsupp.single p.2 1).degree = m.degree + 2 := by
          rw [map_add, map_add, hsingle, hsingle]
        rw [htot]; exact hdeg
      simp only [valMon, hne_deg, ↓reduceDIte, mul_zero]
  -- Step B: `Λ (g * q) = 0` for any `g` and `q ∈ V₂`, hence `Λ f = 0` for all `f ∈ Ideal.span V₂`!
  have hΛ_ideal : ∀ f ∈ Ideal.span (V₂ : Set (MvPolynomial (Fin d) ℂ)), Λ f = 0 := by
    intro f hf
    rw [Submodule.mem_span_set] at hf
    rcases hf with ⟨c, hc_supp, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqV : q ∈ V₂ := hc_supp hq
    rcases hqV with ⟨r, hr, rfl⟩
    change Λ (c (quadPoly r) * quadPoly r) = 0
    conv_lhs => rw [(c (quadPoly r)).as_sum]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hsmul : MvPolynomial.monomial m ((c (quadPoly r)).coeff m) * quadPoly r =
        (c (quadPoly r)).coeff m • (MvPolynomial.monomial m 1 * quadPoly r) := by
      rw [← Algebra.smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, hΛ_mon_quad m r hr, smul_zero]
  -- Step C: Contradiction `ψ = 0`!
  apply hψ_ne
  ext s
  have hmon_hom : (MvPolynomial.monomial (wordCount s) (1 : ℂ)).IsHomogeneous (d + 1) :=
    MvPolynomial.isHomogeneous_monomial 1 (wordCount_degree s)
  have hmem := hall_in_I _ hmon_hom
  have h0 := hΛ_ideal _ hmem
  rw [hΛ_mon, one_mul, hvalMon_eq s] at h0
  exact h0

/-- **Complete Exact 1D Open Cutoff for Exchange-Symmetric (Bosonic) Interactions (`= d + 1`)**:
    1. Upper bound: `IsFF1DOpenQ h (d + 1)` implies FF for EVERY `L` (all 4 geometries).
    2. Sharpness: `bosonNilOp d ⪰ 0` is exchange-symmetric, FF at `L = d`, frustrated at `L = d + 1`. -/
theorem sym_1d_open_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    (∀ h : TwoQuditOp d, IsSymOpQ h → IsFF1DOpenQ h (d + 1) → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsSymOpQ h ∧
      IsFF1DOpenQ h d ∧ ¬ IsFF1DOpenQ h (d + 1)) := by
  refine ⟨fun h hsym hff => (prodStateQ_ff_all_geometries h (sym_1d_open_cutoff_upper hd h hsym hff)).1, ?_⟩
  obtain ⟨hpsd, hsym, ⟨hff, hfr⟩, _, _⟩ := bosonNilOp_exact_cutoffs d
  exact ⟨bosonNilOp d, hpsd, hsym, hff, hfr⟩

/-- **Complete Exact 1D Periodic Cutoff for Exchange-Symmetric (Bosonic) Interactions (`= d + 1`, `d ≥ 2`)**:
    1. Upper bound: `IsFF1DPeriodicQ h (d + 1)` implies FF for EVERY periodic ring `L ≥ 2`.
    2. Sharpness: `bosonNilOp d ⪰ 0` is exchange-symmetric, FF on ALL periodic rings `2 ≤ L ≤ d`,
       and frustrated at `L = d + 1`. -/
theorem sym_1d_periodic_cutoff_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ h : TwoQuditOp d, IsSymOpQ h → IsFF1DPeriodicQ h (d + 1) →
      ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsSymOpQ h ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ d → IsFF1DPeriodicQ h L) ∧ ¬ IsFF1DPeriodicQ h (d + 1)) := by
  refine ⟨fun h hsym hper => ?_, ?_⟩
  · have hopen : IsFF1DOpenQ h (d + 1) := by
      rcases hper with ⟨ψ, hψ_ne, hsat⟩
      refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
      have hmod : (⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) =
          ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      simpa [hmod] using hsat i
    exact (prodStateQ_ff_all_geometries h (sym_1d_open_cutoff_upper (by omega) h hsym hopen)).2.1
  · obtain ⟨hpsd, hsym, _, ⟨hper_le, hper_fr⟩, _⟩ := bosonNilOp_exact_cutoffs d
    exact ⟨bosonNilOp d, hpsd, hsym, hper_le, hper_fr (by omega)⟩

/-- Helper: for an exchange-symmetric operator `h`, `applyTwoSiteQ h u w ψ = 0 ↔ applyTwoSiteQ h w u ψ = 0`. -/
lemma applyTwoSiteQ_sym_comm {d : ℕ} {V : Type*} [DecidableEq V] {h : TwoQuditOp d}
    (hsym : IsSymOpQ h) {u w : V} (huw : u ≠ w) {ψ : QState d V}
    (h0 : applyTwoSiteQ h u w ψ = 0) : applyTwoSiteQ h w u ψ = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h huw.symm]
  have hsat := (applyTwoSiteQ_eq_zero_iff h huw ψ).mp h0
  intro t
  have hslice : sliceQ ψ w u t = sliceQ ψ u w t := by
    ext ⟨a, b⟩
    have hker := hsat t
    have hsw := hsym _ hker b a
    have hset : setTwoQ t w u a b = setTwoQ t u w b a := by
      ext k; simp only [setTwoQ]
      by_cases h1 : k = u
      · subst h1; simp [huw]
      · by_cases h2 : k = w
        · subst h2; simp [h1]
        · simp [h1, h2]
    simpa [sliceQ, hset] using hsw
  rw [hslice]
  exact hsat t

/-- Snake Hamiltonian-path bijection `Fin (L * L) ≃ Fin L × Fin L` for `0 < L`. -/
def snakeEquiv (L : ℕ) (hL : 0 < L) : Fin (L * L) ≃ Fin L × Fin L where
  toFun k :=
    let r := k.val / L
    let c := if r % 2 = 0 then k.val % L else L - 1 - k.val % L
    (⟨r, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨c, by
      dsimp only [c]
      split_ifs
      · exact Nat.mod_lt _ hL
      · have := Nat.mod_lt k.val hL; omega⟩)
  invFun p :=
    let off := if p.1.val % 2 = 0 then p.2.val else L - 1 - p.2.val
    ⟨p.1.val * L + off, by
      have h1 : p.1.val + 1 ≤ L := p.1.isLt
      have h2 : off < L := by dsimp only [off]; split_ifs <;> have := p.2.isLt <;> omega
      nlinarith⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    have hmod : k.val % L < L := Nat.mod_lt _ hL
    have hdiv : k.val / L * L + k.val % L = k.val := by
      rw [mul_comm]; exact Nat.div_add_mod k.val L
    split_ifs <;> omega
  right_inv p := by
    ext
    · dsimp only
      have hoff : (if p.1.val % 2 = 0 then p.2.val else L - 1 - p.2.val) < L := by
        split_ifs <;> have := p.2.isLt <;> omega
      rw [mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt hoff, add_zero]
    · dsimp only
      have hoff : (if p.1.val % 2 = 0 then p.2.val else L - 1 - p.2.val) < L := by
        split_ifs <;> have := p.2.isLt <;> omega
      have hdiv : (p.1.val * L + if p.1.val % 2 = 0 then p.2.val else L - 1 - p.2.val) / L = p.1.val := by
        rw [mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt hoff, add_zero]
      have hmod : (p.1.val * L + if p.1.val % 2 = 0 then p.2.val else L - 1 - p.2.val) % L =
          if p.1.val % 2 = 0 then p.2.val else L - 1 - p.2.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoff]
      rw [hdiv, hmod]
      have hp2 : p.2.val < L := p.2.isLt
      split_ifs <;> omega

/-- **Snake-Path Lifting**: Any 2D open ground state of an isotropic exchange-symmetric interaction
    `(h, h)` on an `L × L` grid lifts to a 1D open ground state on a chain of length `L * L`! -/
lemma isFF1DOpenQ_mul_of_isFF2DOpenQ_sym {d L : ℕ} (hL : 0 < L) {h : TwoQuditOp d}
    (hsym : IsSymOpQ h) (h2d : IsFF2DOpenQ h h L) :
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
  -- Show `applyTwoSiteQ h (e i) (e i1) ψ = 0`!
  have hedge : applyTwoSiteQ h (e i) (e i1) ψ = 0 := by
    by_cases hlast : i.val % L + 1 < L
    · -- Same row `r = i / L`!
      have hdiv : (i.val + 1) / L = i.val / L := by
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
        exact applyTwoSiteQ_sym_comm hsym (by intro eq; exact hne_e (by rw [he0]; exact eq.symm))
          (hHsat (e i1).1 (e i1).2 hc)
    · -- End of row (`i % L = L - 1`): step vertically to `(r + 1, c)`!
      have hmod_i : i.val % L = L - 1 := by have := Nat.mod_lt i.val hL; omega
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
  -- Transport `applyTwoSiteQ h (e i) (e i1) ψ = 0` back to `φ` via `e`!
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  have hsat := (applyTwoSiteQ_eq_zero_iff h hne_e ψ).mp hedge
  intro t
  have hslice : sliceQ φ i i1 t = sliceQ ψ (e i) (e i1) (t ∘ e.symm) := by
    ext ⟨a, b⟩
    simp only [sliceQ, φ]
    congr 1; ext p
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

/-- **Complete Exact 2D Open Cutoff for Isotropic Exchange-Symmetric (Bosonic) Interactions (`L² ≥ d + 1`)**:
    For EVERY `d ≥ 1`, any exchange-symmetric interaction `h` that is 2D open FF on an `L × L`
    grid with `d + 1 ≤ L * L` (i.e. `L ≥ ⌈√(d + 1)⌉`) is FF on ALL `L' × L'` grids (open & periodic);
    sharpness is witnessed by `bosonNilOp d` (FF whenever `L * L ≤ d`, frustrated whenever `d + 1 ≤ L * L`). -/
theorem sym_2d_open_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    (∀ (h : TwoQuditOp d) (L : ℕ), IsSymOpQ h → d + 1 ≤ L * L →
      IsFF2DOpenQ h h L → ∀ L' : ℕ, IsFF2DOpenQ h h L') ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsSymOpQ h ∧
      (∀ L : ℕ, L * L ≤ d → IsFF2DOpenQ h h L) ∧
      (∀ L : ℕ, d + 1 ≤ L * L → ¬ IsFF2DOpenQ h h L)) := by
  refine ⟨fun h L hsym hLL h2d => ?_, ?_⟩
  · have hLpos : 0 < L := by nlinarith
    have h1d_big : IsFF1DOpenQ h (L * L) := isFF1DOpenQ_mul_of_isFF2DOpenQ_sym hLpos hsym h2d
    have h1d : IsFF1DOpenQ h (d + 1) := isFF1DOpenQ_mono hLL h1d_big
    exact (prodStateQ_ff_all_geometries h (sym_1d_open_cutoff_upper hd h hsym h1d)).2.2.1
  · obtain ⟨hpsd, hsym, ⟨_, h1d_fr⟩, _, h2d_ff⟩ := bosonNilOp_exact_cutoffs d
    refine ⟨bosonNilOp d, hpsd, hsym, h2d_ff, fun L hLL h2d => ?_⟩
    have hLpos : 0 < L := by nlinarith
    exact h1d_fr (isFF1DOpenQ_mono hLL (isFF1DOpenQ_mul_of_isFF2DOpenQ_sym hLpos hsym h2d))

/-- **Complete Exact 2D Periodic Cutoff for Isotropic Exchange-Symmetric (Bosonic) Interactions (`L² ≥ d + 1`)**:
    For EVERY `d ≥ 1`, any exchange-symmetric interaction `h` that is 2D periodic FF on an `L × L`
    torus with `2 ≤ L` and `d + 1 ≤ L * L` is FF on ALL `L' × L'` tori (`L' ≥ 2`);
    sharpness is witnessed by `bosonNilOp d` (2D periodic FF whenever `2 ≤ L, L * L ≤ d`, frustrated
    whenever `2 ≤ L, d + 1 ≤ L * L`). -/
theorem sym_2d_periodic_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    (∀ (h : TwoQuditOp d) (L : ℕ), IsSymOpQ h → 2 ≤ L → d + 1 ≤ L * L →
      IsFF2DPeriodicQ h h L → ∀ L' : ℕ, 2 ≤ L' → IsFF2DPeriodicQ h h L') ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsSymOpQ h ∧
      (∀ L : ℕ, 2 ≤ L → L * L ≤ d → IsFF2DPeriodicQ h h L) ∧
      (∀ L : ℕ, 2 ≤ L → d + 1 ≤ L * L → ¬ IsFF2DPeriodicQ h h L)) := by
  have hper_to_open : ∀ (h : TwoQuditOp d) (L : ℕ), IsFF2DPeriodicQ h h L → IsFF2DOpenQ h h L := by
    intro h L ⟨ψ, hψ_ne, hH, hV⟩
    refine ⟨ψ, hψ_ne, fun r c hc => ?_, fun r c hr => ?_⟩
    · have hmod : (⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨c.val + 1, hc⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hc)
      simpa [hmod] using hH r c
    · have hmod : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r.val + 1, hr⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hr)
      simpa [hmod] using hV r c
  refine ⟨fun h L hsym hL2 hLL hper => ?_, ?_⟩
  · have h1d := isFF1DOpenQ_mono hLL (isFF1DOpenQ_mul_of_isFF2DOpenQ_sym (by omega) hsym (hper_to_open h L hper))
    exact (prodStateQ_ff_all_geometries h (sym_1d_open_cutoff_upper hd h hsym h1d)).2.2.2
  · obtain ⟨hpsd, hsym, ⟨_, h1d_fr⟩, _, _⟩ := bosonNilOp_exact_cutoffs d
    refine ⟨bosonNilOp d, hpsd, hsym, fun L hL2 hLL => ?_, fun L hL2 hLL hper => ?_⟩
    · refine ⟨injState d (Fin L × Fin L), ?_, ?_, ?_⟩
      · intro h0
        let emb : Fin L × Fin L → Fin d := fun p =>
          ⟨p.1.val * L + p.2.val, by have h1 : p.1.val + 1 ≤ L := p.1.isLt; have h2 : p.2.val < L := p.2.isLt; nlinarith⟩
        have hinj : Function.Injective emb := by
          intro p q hpq
          have hv : p.1.val * L + p.2.val = q.1.val * L + q.2.val := congr_arg Fin.val hpq
          have h1 : p.1.val = q.1.val := by have hp2 := p.2.isLt; have hq2 := q.2.isLt; nlinarith
          have h2 : p.2.val = q.2.val := by nlinarith
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        have hv := congr_fun h0 emb
        simp [injState, hinj] at hv
      · intro r c
        refine injState_satisfies_bosonNilOp ?_
        intro e; have hv := congr_arg (fun p : Fin L × Fin L => p.2.val) e; dsimp at hv
        by_cases hlt : c.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : c.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
      · intro r c
        refine injState_satisfies_bosonNilOp ?_
        intro e; have hv := congr_arg (fun p : Fin L × Fin L => p.1.val) e; dsimp at hv
        by_cases hlt : r.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : r.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
    · exact h1d_fr (isFF1DOpenQ_mono hLL (isFF1DOpenQ_mul_of_isFF2DOpenQ_sym (by omega) hsym (hper_to_open _ L hper)))

end PU2
