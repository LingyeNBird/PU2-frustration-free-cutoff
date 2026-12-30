module

public import PU2.QuadAlg
public import Mathlib.Algebra.Lie.Engel
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section


/-!
# PU2.NoMPS: Levitzki's Theorem over `ℂ` and the No-TI-MPS Obstruction for 1D Qudits

This module proves the structural obstruction ruling out naive finite-bond-dimension
translation-invariant Matrix Product State (TI-MPS) certificates for general 1D frustration-free
Hamiltonians (Target 2 of `PU2`):

1. **Flag Eigenvalue Decomposition & Trace Criterion over `ℂ`**:
   - `trace_eq_zero_of_isNilpotent`: every nilpotent endomorphism of a finite-dimensional
     `ℂ`-vector space has trace `0`.
   - `isNilpotent_of_trace_pow_eq_zero`: if `tr(f^k) = 0` for all `k ≥ 1`, then `f` is nilpotent.

2. **Levitzki's Theorem over `ℂ`** (`levitzki_complex`):
   Every multiplicative semigroup `S ⊆ End_ℂ(V)` consisting of nilpotent endomorphisms of a
   finite-dimensional `ℂ`-vector space `V` is jointly nilpotent of index `≤ finrank ℂ V`:
   every product `f_1 * ⋯ * f_n = 0` (`n = finrank ℂ V`, `f_i ∈ S`).
   (Proved cleanly via trace linearity + Engel's theorem `LieModule.isNilpotent_iff_forall`.)

3. **No-TI-MPS Obstruction for Nil Quadratic Algebras** (`no_ti_mps_of_nil_algebra`):
   If a 1D nearest-neighbour interaction `h` has a nil quadratic algebra (for every nonempty word
   `w`, some power `w^m` lies in `QuadIdeal (rowSpaceQ h)`), then EVERY finite-bond-dimension
   translation-invariant MPS `(D, A, l, r)` whose states lie in `GroundSpace1DOpenQ h L` for all
   `L` vanishes identically for all `L ≥ D`!
   In particular, blocking an infinite finitely presented homogeneous nilsemigroup (such as
   Ivanov-Pogodaev & Kanel-Belov's `w^9 = 0` construction) produces an everywhere-FF 1D
   nearest-neighbour Hamiltonian with NO nonzero finite-bond-dimension TI-MPS ground state.
-/

namespace PU2

open scoped BigOperators Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Flag Eigenvalues and Trace Nilpotency Criterion over `ℂ` -/

/-- Product of linear operators `(f - c_0 I) ∘ ... ∘ (f - c_{k-1} I)`. -/
def flagPoly {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) :
    List ℂ → Module.End ℂ V
  | [] => 1
  | c :: cs => (f - c • 1) * flagPoly f cs

lemma flagPoly_zeros {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) :
    ∀ n : ℕ, flagPoly f (List.replicate n 0) = f ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, flagPoly, zero_smul, sub_zero, pow_succ', flagPoly_zeros f n]

/-- Flag eigenvalue decomposition of any endomorphism `f` on an `n`-dimensional `ℂ`-vector space. -/
lemma exists_flag_eigenvalues :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (f : Module.End ℂ V),
      ∃ μ : Fin n → ℂ,
        (∀ k : ℕ, LinearMap.trace ℂ V (f ^ k) = ∑ i : Fin n, (μ i) ^ k) ∧
        flagPoly f (List.ofFn μ) = 0 ∧
        (∀ m : ℕ, f ^ m = 0 → ∀ i : Fin n, μ i = 0)
  | 0, V, _, _, _, hdim, f => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    refine ⟨Fin.elim0, ?_, ?_, fun _ _ i => Fin.elim0 i⟩
    · intro k
      have h0 : f ^ k = 0 := Subsingleton.elim _ _
      rw [h0, map_zero]; simp
    · ext v; exact Subsingleton.elim _ _
  | n + 1, V, _, _, _, hdim, f => by
    classical
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    have hfv₀ : f v₀ = c • v₀ := (Module.End.mem_eigenspace_iff).mp hv₀_mem
    let L : Submodule ℂ V := Submodule.span ℂ {v₀}
    have hL_inv : ∀ x ∈ L, f x ∈ L := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨a, rfl⟩
      exact ⟨a * c, by rw [map_smul, hfv₀, smul_smul, mul_comm]⟩
    have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀_ne
    let Q := V ⧸ L
    have hQ_dim : Module.finrank ℂ Q = n := by
      have h := Submodule.finrank_quotient_add_finrank L
      dsimp only [Q]
      omega
    let fQ : Module.End ℂ Q := L.mapQ L f (by
      intro x hx; rw [Submodule.mem_comap]; exact hL_inv x hx)
    have hfQ_mk : ∀ v : V, fQ (L.mkQ v) = L.mkQ (f v) := fun v => rfl
    have hfQ_pow : ∀ (k : ℕ) (v : V), (fQ ^ k) (L.mkQ v) = L.mkQ ((f ^ k) v) := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        simp only [pow_succ', mul_apply_eq_comp, ih, hfQ_mk]
    have hfv₀_pow : ∀ k : ℕ, (f ^ k) v₀ = c ^ k • v₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [pow_succ', mul_apply_eq_comp, ih, map_smul, hfv₀, smul_smul]
        ring_nf
    obtain ⟨μ', hμ'_tr, hμ'_ann, hμ'_nil⟩ := exists_flag_eigenvalues n hQ_dim fQ
    -- Construct a flag basis `b = Fin.cons v₀ w` of `V` lifting `bQ = finBasis ℂ Q`.
    let bQ : Module.Basis (Fin n) ℂ Q := Module.finBasisOfFinrankEq ℂ Q hQ_dim
    have hlift : ∀ i : Fin n, ∃ w : V, L.mkQ w = bQ i := fun i => Submodule.mkQ_surjective L (bQ i)
    let w : Fin n → V := fun i => Classical.choose (hlift i)
    have hw_mk : ∀ i : Fin n, L.mkQ (w i) = bQ i := fun i => Classical.choose_spec (hlift i)
    let bVec : Fin (n + 1) → V := Fin.cons v₀ w
    have hb_li : LinearIndependent ℂ bVec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmk : L.mkQ (∑ i : Fin (n + 1), g i • bVec i) = 0 := by rw [hg, map_zero]
      rw [Fin.sum_univ_succ, map_add, map_smul, map_sum] at hmk
      have hv₀_mk : L.mkQ v₀ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl)
      simp only [bVec, Fin.cons_zero, Fin.cons_succ, hv₀_mk, smul_zero, zero_add,
        map_smul, hw_mk] at hmk
      have hg_tail : ∀ i : Fin n, g i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun i => g i.succ) hmk
      rw [Fin.sum_univ_succ] at hg
      simp only [bVec, Fin.cons_zero, Fin.cons_succ, hg_tail, zero_smul, Finset.sum_const_zero,
        add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv₀_ne
      intro i
      refine Fin.cases hg0 hg_tail i
    let b : Module.Basis (Fin (n + 1)) ℂ V :=
      basisOfLinearIndependentOfCardEqFinrank hb_li (by simp [hdim])
    have hb_apply : ∀ i : Fin (n + 1), b i = bVec i := fun i => by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨Fin.cons c μ', ?_, ?_, ?_⟩
    · -- Trace identity: `tr(f^k) = c^k + tr(fQ^k)`.
      intro k
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      congr 1
      · -- `(0, 0)` diagonal entry of `toMatrix b b (f^k)` is `c^k`.
        have hrepr : b.repr ((f ^ k) (b 0)) = c ^ k • Finsupp.single 0 1 := by
          rw [hb_apply 0]
          change b.repr ((f ^ k) v₀) = _
          rw [hfv₀_pow k, map_smul]
          have h0 : b 0 = v₀ := hb_apply 0
          rw [← h0, b.repr_self]
        simp [Matrix.diag, LinearMap.toMatrix_apply, hrepr]
      · -- Tail sum matches `tr(fQ^k) = ∑ i, (μ' i)^k`.
        rw [← hμ'_tr k, LinearMap.trace_eq_matrix_trace ℂ bQ, Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        -- Show `(b.repr ((f^k) (b i.succ))) i.succ = (bQ.repr ((fQ^k) (bQ i))) i`
        have hexp := b.sum_repr ((f ^ k) (b i.succ))
        have hmk := congr_arg L.mkQ hexp
        rw [map_sum, Fin.sum_univ_succ] at hmk
        have hv₀_mk : L.mkQ v₀ = 0 :=
          (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl)
        simp only [map_smul, hb_apply, bVec, Fin.cons_zero, Fin.cons_succ, hv₀_mk, smul_zero,
          zero_add, hw_mk, ← hfQ_pow k (w i)] at hmk
        have huniq := congr_arg (fun q => bQ.repr q i) hmk
        simp [bQ.repr_self, Finsupp.single_apply] at huniq
        simpa [Matrix.diag, LinearMap.toMatrix_apply, hb_apply, bVec] using huniq
    · -- Annihilation: `(f - c • 1) * flagPoly f (List.ofFn μ') = 0`.
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, flagPoly]
      -- First prove `L.mkQ (flagPoly f cs v) = flagPoly fQ cs (L.mkQ v)` for any list `cs`.
      have hflag_mk : ∀ (cs : List ℂ) (v : V), L.mkQ (flagPoly f cs v) = flagPoly fQ cs (L.mkQ v) := by
        intro cs
        induction cs with
        | nil => intro v; rfl
        | cons a as ih =>
          intro v
          simp only [flagPoly, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, map_sub, map_smul, ← hfQ_mk, ih]
      ext v
      have hmem : flagPoly f (List.ofFn μ') v ∈ L := by
        rw [← Submodule.Quotient.mk_eq_zero L]
        change L.mkQ (flagPoly f (List.ofFn μ') v) = 0
        rw [hflag_mk, hμ'_ann]; rfl
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨a, ha⟩
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, LinearMap.zero_apply, ← ha, map_smul, hfv₀, sub_self, smul_zero]
    · -- Nilpotency: `f^m = 0 → ∀ i, Fin.cons c μ' i = 0`.
      intro m hm
      have hc0 : c = 0 := by
        have h0 : (f ^ m) v₀ = 0 := by rw [hm]; rfl
        rw [hfv₀_pow m] at h0
        exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hv₀_ne)
      have hfQm : fQ ^ m = 0 := by
        ext q
        simp only [LinearMap.comp_apply]
        rw [hfQ_pow m q, hm]; simp
      intro i
      refine Fin.cases hc0 (hμ'_nil m hfQm) i

/-- Every nilpotent endomorphism of a finite-dimensional `ℂ`-vector space has trace `0`. -/
theorem trace_eq_zero_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} (hf : IsNilpotent f) :
    LinearMap.trace ℂ V f = 0 := by
  rcases hf with ⟨m, hm⟩
  obtain ⟨μ, htr, _, hnil⟩ := exists_flag_eigenvalues (Module.finrank ℂ V) rfl f
  have h1 := htr 1
  simp only [pow_one] at h1
  rw [h1]
  exact Finset.sum_eq_zero fun i _ => hnil m hm i

/-- If `tr(f^k) = 0` for all `k ≥ 1`, then `f : End_ℂ(V)` is nilpotent (`f^(dim V) = 0`). -/
theorem isNilpotent_of_trace_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (htr0 : ∀ k : ℕ, 1 ≤ k → LinearMap.trace ℂ V (f ^ k) = 0) :
    IsNilpotent f := by
  classical
  let n := Module.finrank ℂ V
  obtain ⟨μ, htr, hann, _⟩ := exists_flag_eigenvalues n rfl f
  have hμ0 : ∀ i : Fin n, μ i = 0 := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨i₀, hi₀⟩
    let z₀ : ℂ := μ i₀
    let S : Finset ℂ := (Finset.univ.image μ).erase 0
    have hz₀ : z₀ ∈ S := Finset.mem_erase.mpr ⟨hi₀, Finset.mem_image_of_mem μ (Finset.mem_univ i₀)⟩
    let P : Polynomial ℂ := Polynomial.X * ∏ z ∈ S.erase z₀, (Polynomial.X - Polynomial.C z)
    have hP0 : P.eval 0 = 0 := by simp [P]
    have hPz0 : P.eval z₀ ≠ 0 := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C]
      refine mul_ne_zero hi₀ (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
      exact sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm
    -- Evaluate `∑ i, P.eval (μ i)` in two ways!
    have hsum_zero : ∑ i : Fin n, P.eval (μ i) = 0 := by
      have hexp : ∀ a : ℂ, P.eval a =
          ∑ k ∈ (Finset.range (P.natDegree + 1)).erase 0, P.coeff k * a ^ k := by
        intro a
        rw [Polynomial.eval_eq_sum_range]
        have h0mem : (0 : ℕ) ∈ Finset.range (P.natDegree + 1) :=
          Finset.mem_range.mpr (Nat.succ_pos _)
        rw [← Finset.add_sum_erase _ _ h0mem]
        have hc0 : P.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP0
        simp [hc0]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      rw [← Finset.mul_sum, ← htr k, htr0 k hk1, mul_zero]
    have hsum_nz : ∑ i : Fin n, P.eval (μ i) ≠ 0 := by
      have hfilt : ∑ i : Fin n, P.eval (μ i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => μ i = z₀), P.eval z₀ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases he : μ i = z₀
        · simp [he]
        · simp only [he, ↓reduceIte]
          by_cases h0 : μ i = 0
          · rw [h0, hP0]
          · have hmem : μ i ∈ S.erase z₀ :=
              Finset.mem_erase.mpr ⟨he, Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem μ (Finset.mem_univ i)⟩⟩
            simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
              Polynomial.eval_sub, Polynomial.eval_C]
            have hprod0 : ∏ z ∈ S.erase z₀, (μ i - z) = 0 :=
              Finset.prod_eq_zero hmem (sub_self _)
            rw [hprod0, mul_zero]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin n => μ i = z₀)).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne') hPz0
    exact hsum_nz hsum_zero
  have hlist : List.ofFn μ = List.replicate n 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp [hμ0]
  rw [hlist, flagPoly_zeros] at hann
  exact ⟨n, hann⟩

/-! ### Part 2: Levitzki's Theorem over `ℂ` (via Trace + Engel's Theorem) -/

/-- **Levitzki's Theorem over `ℂ`**:
    Any multiplicative semigroup `S` of nilpotent endomorphisms of a finite-dimensional
    `ℂ`-vector space `V` is jointly nilpotent of index `≤ finrank ℂ V`. -/
theorem levitzki_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Set (Module.End ℂ V))
    (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hnil : ∀ f ∈ S, IsNilpotent f) :
    ∀ (f : Fin (Module.finrank ℂ V) → Module.End ℂ V), (∀ i, f i ∈ S) →
      (List.ofFn f).prod = 0 := by
  classical
  -- Let `B = span_ℂ(S)` as a submodule of `End_ℂ(V)`.
  let B : Submodule ℂ (Module.End ℂ V) := Submodule.span ℂ S
  have hB_mul : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro a ha y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro b hb; exact Submodule.subset_span (hmul a ha b hb)
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact B.add_mem hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact B.smul_mem c hu
    · intro y _; simp
    · intro u v _ _ hu hv y hy; rw [add_mul]; exact B.add_mem (hu y hy) (hv y hy)
    · intro c u _ hu y hy; rw [smul_mul_assoc]; exact B.smul_mem c (hu y hy)
  have hB_tr0 : ∀ x ∈ B, LinearMap.trace ℂ V x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro a ha; exact trace_eq_zero_of_isNilpotent (hnil a ha)
    · simp
    · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
    · intro c u _ hu; rw [map_smul, hu, smul_zero]
  have hB_pow : ∀ x ∈ B, ∀ k : ℕ, 1 ≤ k → x ^ k ∈ B := by
    intro x hx k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      have : x ^ (1 + (m + 1)) = x ^ (1 + m) * x := by rw [← add_assoc, pow_succ]
      rw [this]
      exact hB_mul _ ih _ hx
  have hB_nil : ∀ x ∈ B, IsNilpotent x := fun x hx =>
    isNilpotent_of_trace_pow_eq_zero fun k hk => hB_tr0 _ (hB_pow x hx k hk)
  -- Upgrade `B` to a `LieSubalgebra ℂ (Module.End ℂ V)`.
  let L : LieSubalgebra ℂ (Module.End ℂ V) :=
    { B with
      lie_mem' := fun {x y} hx hy => B.sub_mem (hB_mul x hx y hy) (hB_mul y hy x hx) }
  -- Apply Mathlib's Engel's theorem (`LieModule.isNilpotent_iff_forall`).
  have hL_nil : LieModule.IsNilpotent L V := by
    rw [LieModule.isNilpotent_iff_forall (R := ℂ)]
    intro x
    exact hB_nil x.val x.property
  -- Extract the exact lower central series bound `lcs (finrank ℂ V) = ⊥`.
  obtain ⟨N, hN⟩ := hL_nil.nilpotent (R := ℂ)
  have hlcs_anti : ∀ k, LieModule.lowerCentralSeries ℂ L V (k + 1) ≤
      LieModule.lowerCentralSeries ℂ L V k :=
    fun k => LieModule.antitone_lowerCentralSeries ℂ L V (Nat.le_succ k)
  have hlcs_stab : ∀ k, LieModule.lowerCentralSeries ℂ L V (k + 1) =
      LieModule.lowerCentralSeries ℂ L V k → LieModule.lowerCentralSeries ℂ L V k = ⊥ := by
    intro k hstab
    have hall : ∀ j, LieModule.lowerCentralSeries ℂ L V (k + j) =
        LieModule.lowerCentralSeries ℂ L V k := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← add_assoc, LieModule.lowerCentralSeries_succ, ih, ← LieModule.lowerCentralSeries_succ, hstab]
    by_cases hle : k ≤ N
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [← hall j, hN]
    · have hle' : N ≤ k := by omega
      exact le_antisymm ((LieModule.antitone_lowerCentralSeries ℂ L V hle').trans hN.le) bot_le
  have hlcs_dim : ∀ k, LieModule.lowerCentralSeries ℂ L V k ≠ ⊥ →
      Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L V k : Submodule ℂ V) + k ≤
        Module.finrank ℂ V := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [LieModule.lowerCentralSeries_zero, add_zero]
      exact Submodule.finrank_le _
    | succ k ih =>
      intro hne
      have hne_prev : LieModule.lowerCentralSeries ℂ L V k ≠ ⊥ := by
        intro hbot
        apply hne
        exact le_antisymm ((hlcs_anti k).trans hbot.le) bot_le
      have hlt_sub : (LieModule.lowerCentralSeries ℂ L V (k + 1) : Submodule ℂ V) <
          (LieModule.lowerCentralSeries ℂ L V k : Submodule ℂ V) := by
        refine lt_of_le_of_ne (hlcs_anti k) ?_
        intro heq
        exact hne_prev (hlcs_stab k (SetLike.ext fun v => by simpa using SetLike.ext_iff.mp heq v))
      have hlt_dim : Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L V (k + 1) : Submodule ℂ V) <
          Module.finrank ℂ (LieModule.lowerCentralSeries ℂ L V k : Submodule ℂ V) :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hprev := ih hne_prev
      omega
  have hlcs_n : LieModule.lowerCentralSeries ℂ L V (Module.finrank ℂ V) = ⊥ := by
    by_contra hne
    have hle := hlcs_dim (Module.finrank ℂ V) hne
    have hpos : 0 < Module.finrank ℂ
        (LieModule.lowerCentralSeries ℂ L V (Module.finrank ℂ V) : Submodule ℂ V) := by
      rw [Module.finrank_pos_iff]
      have hsub_ne : (LieModule.lowerCentralSeries ℂ L V (Module.finrank ℂ V) : Submodule ℂ V) ≠ ⊥ :=
        fun h => hne (SetLike.ext fun v => by simpa using SetLike.ext_iff.mp h v)
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
      exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congr_arg Subtype.val h)⟩⟩
    omega
  -- Every product of `k` elements of `L` maps `V` into `lcs k`.
  have hprod_mem : ∀ (xs : List L) (v : V),
      (xs.map Subtype.val).prod v ∈ LieModule.lowerCentralSeries ℂ L V xs.length := by
    intro xs
    induction xs with
    | nil => intro v; simp [LieModule.lowerCentralSeries_zero]
    | cons x xs ih =>
      intro v
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_apply_eq_comp,
        LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (ih v)
  intro f hf
  let xs : List L := List.ofFn fun i => ⟨f i, Submodule.subset_span (hf i)⟩
  have hmap : xs.map Subtype.val = List.ofFn f := by
    simp [xs, List.map_ofFn, Function.comp_def]
  have hlen : xs.length = Module.finrank ℂ V := by simp [xs]
  ext v
  have hmem := hprod_mem xs v
  rw [hmap, hlen, hlcs_n] at hmem
  exact hmem

/-! ### Part 3: No-TI-MPS Obstruction for Nil Quadratic Algebras -/

/-- Product of MPS transfer matrices along a word `w : List (Fin d)`. -/
def mpsWordProd {d D : ℕ} (A : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    List (Fin d) → Matrix (Fin D) (Fin D) ℂ
  | [] => 1
  | c :: cs => A c * mpsWordProd A cs

lemma mpsWordProd_append {d D : ℕ} (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (u v : List (Fin d)) :
    mpsWordProd A (u ++ v) = mpsWordProd A u * mpsWordProd A v := by
  induction u with
  | nil => simp [mpsWordProd]
  | cons c cs ih => simp [mpsWordProd, ih, Matrix.mul_assoc]

lemma mpsWordProd_replicate_concat {d D : ℕ} (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (w : List (Fin d)) (m : ℕ) :
    mpsWordProd A (List.replicate m w).flatten = (mpsWordProd A w) ^ m := by
  induction m with
  | zero => simp [mpsWordProd]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, mpsWordProd_append, ih, pow_succ']

/-- Translation-invariant open-boundary MPS state at chain length `L`. -/
def mpsState {d D : ℕ} (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (l r : Fin D → ℂ) (L : ℕ) : QState d (Fin L) :=
  fun s => l ⬝ᵥ (mpsWordProd A (List.ofFn s) *ᵥ r)

/-- A word `w : List (Fin d)` evaluates to zero in `QuadAlg (rowSpaceQ h)` if every ground state
    `ψ ∈ GroundSpace1DOpenQ h w.length` vanishes on `w` (equivalently `Pi.single w 1 ∈ QuadIdeal`).
    We state nilness directly on `QuadIdeal`: every nonempty word `w` has a power `w^m` in
    `QuadIdeal (rowSpaceQ h) (m * w.length)`. -/
def IsNilQuadAlg {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ (w : List (Fin d)), w ≠ [] →
    ∃ m : ℕ, 1 ≤ m ∧
      (Pi.single (fun i : Fin (m * w.length) =>
        (List.replicate m w).flatten[i.val]'(by simp [List.length_flatten])) (1 : ℂ) :
        QState d (Fin (m * w.length))) ∈ QuadIdeal (rowSpaceQ h) (m * w.length)

/-- Product of endomorphisms along a word `w : List (Fin d)`. -/
def wordEnd {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (F : Fin d → Module.End ℂ Q) : List (Fin d) → Module.End ℂ Q
  | [] => 1
  | c :: cs => F c * wordEnd F cs

lemma wordEnd_append {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (F : Fin d → Module.End ℂ Q) (u v : List (Fin d)) :
    wordEnd F (u ++ v) = wordEnd F u * wordEnd F v := by
  induction u with
  | nil => simp [wordEnd]
  | cons c cs ih => simp [wordEnd, ih, mul_assoc]

lemma wordEnd_pow {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (F : Fin d → Module.End ℂ Q) (w : List (Fin d)) (m : ℕ) :
    wordEnd F (List.replicate m w).flatten = (wordEnd F w) ^ m := by
  induction m with
  | zero => simp [wordEnd]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, wordEnd_append, ih, pow_succ']

/-- **No-TI-MPS Obstruction Theorem**:
    If the quadratic algebra of `h` is nil (`IsNilQuadAlg h`), then ANY finite-bond-dimension
    translation-invariant MPS `(D, A, l, r)` whose states `mpsState A l r L` are valid 1D open
    ground states for all `L` MUST vanish identically for every chain length `L ≥ D`! -/
theorem no_ti_mps_of_nil_algebra {d D : ℕ} (h : TwoQuditOp d) (hnil : IsNilQuadAlg h)
    (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ)
    (hff : ∀ L : ℕ, mpsState A l r L ∈ GroundSpace1DOpenQ h L) :
    ∀ L : ℕ, D ≤ L → mpsState A l r L = 0 := by
  classical
  -- Step 1: Build the reachable subspace `U = span { mpsWordProd A v *ᵥ r }` and the
  -- unobservable subspace `K = { u ∈ U | ∀ w, l ⬝ᵥ (mpsWordProd A w *ᵥ u) = 0 }`.
  let U : Submodule ℂ (Fin D → ℂ) :=
    Submodule.span ℂ (Set.range fun v : List (Fin d) => mpsWordProd A v *ᵥ r)
  let K : Submodule ℂ U :=
    { carrier := { u | ∀ w : List (Fin d), l ⬝ᵥ (mpsWordProd A w *ᵥ u.val) = 0 }
      add_mem' := fun {u₁ u₂} h₁ h₂ w => by
        simp [Matrix.mulVec_add, dotProduct_add, h₁ w, h₂ w]
      zero_mem' := fun w => by simp
      smul_mem' := fun c {u} hu w => by
        simp [Matrix.mulVec_smul, dotProduct_smul, hu w] }
  -- Show `U` is `A c`-invariant and `K` is `A c`-invariant.
  have hU_inv : ∀ (c : Fin d) (u : Fin D → ℂ), u ∈ U → A c *ᵥ u ∈ U := by
    intro c u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨v, rfl⟩
      have hcons : A c *ᵥ (mpsWordProd A v *ᵥ r) = mpsWordProd A (c :: v) *ᵥ r := by
        rw [mpsWordProd, Matrix.mulVec_mulVec]
      rw [hcons]
      exact Submodule.subset_span ⟨c :: v, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact U.add_mem hx hy
    · intro a x _ hx; rw [Matrix.mulVec_smul]; exact U.smul_mem a hx
  let AU (c : Fin d) : Module.End ℂ U :=
    { toFun := fun u => ⟨A c *ᵥ u.val, hU_inv c u.val u.property⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by
        change A c *ᵥ (u₁.val + u₂.val) = A c *ᵥ u₁.val + A c *ᵥ u₂.val
        exact Matrix.mulVec_add (A c) u₁.val u₂.val)
      map_smul' := fun a u => Subtype.ext (by
        change A c *ᵥ (a • u.val) = a • (A c *ᵥ u.val)
        exact Matrix.mulVec_smul (A c) a u.val) }
  have hK_inv : ∀ (c : Fin d) (u : U), u ∈ K → AU c u ∈ K := by
    intro c u hu w
    change l ⬝ᵥ (mpsWordProd A w *ᵥ (A c *ᵥ u.val)) = 0
    have happ : mpsWordProd A w *ᵥ (A c *ᵥ u.val) = mpsWordProd A (w ++ [c]) *ᵥ u.val := by
      rw [mpsWordProd_append, mpsWordProd, mpsWordProd, Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [happ]
    exact hu (w ++ [c])
  -- Quotient space `Q = U ⧸ K` with `finrank ℂ Q ≤ D` and induced operators `AQ c : End_ℂ(Q)`.
  let Q := U ⧸ K
  have hQ_dim : Module.finrank ℂ Q ≤ D := by
    have h1 : Module.finrank ℂ Q ≤ Module.finrank ℂ U := by
      have := Submodule.finrank_quotient_add_finrank K
      dsimp only [Q]; omega
    have h2 : Module.finrank ℂ U ≤ Module.finrank ℂ (Fin D → ℂ) := Submodule.finrank_le U
    have h3 : Module.finrank ℂ (Fin D → ℂ) = D := by simp
    omega
  let AQ (c : Fin d) : Module.End ℂ Q :=
    K.mapQ K (AU c) (fun u hu => hK_inv c u hu)
  have hAQword_mk : ∀ (w : List (Fin d)) (u : U),
      wordEnd AQ w (K.mkQ u) = K.mkQ ⟨mpsWordProd A w *ᵥ u.val, by
        induction w with
        | nil => simp [mpsWordProd]
        | cons c cs ih =>
          rw [mpsWordProd, ← Matrix.mulVec_mulVec]
          exact hU_inv c _ ih⟩ := by
    intro w
    induction w with
    | nil => intro u; simp [wordEnd, mpsWordProd]
    | cons c cs ih =>
      intro u
      simp only [wordEnd, mul_apply_eq_comp, ih]
      change K.mkQ (AU c _) = _
      congr 1; ext; simp [AU, mpsWordProd, Matrix.mulVec_mulVec]
  -- Step 2: Every state `ψ ∈ GroundSpace1DOpenQ h N` is orthogonal to `QuadIdeal (rowSpaceQ h) N`.
  have hortho : ∀ (N : ℕ) (ψ : QState d (Fin N)), ψ ∈ GroundSpace1DOpenQ h N →
      ∀ z ∈ QuadIdeal (rowSpaceQ h) N, z ⬝ᵥ ψ = 0 := by
    intro N ψ hψ z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, hi, t, rel, hrel, rfl⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hslice := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) t
      rw [mem_opKerQ_iff_forall_rowSpaceQ] at hslice
      rw [embedRelQ_dotProduct]
      exact hslice rel hrel
    · simp
    · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_dotProduct, hx, smul_zero]
  -- Step 3: For fixed prefix `u` and suffix `v`, `s ↦ mpsState A l r (u.length + N + v.length) (u ++ s ++ v)`
  -- belongs to `GroundSpace1DOpenQ h N`.
  have hmid_ground : ∀ (u v : List (Fin d)) (N : ℕ),
      (fun s : Fin N → Fin d => l ⬝ᵥ (mpsWordProd A (u ++ List.ofFn s ++ v) *ᵥ r)) ∈
        GroundSpace1DOpenQ h N := by
    intro u v N i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    let M := u.length + N + v.length
    let iM : Fin M := ⟨u.length + i.val, by omega⟩
    let i1M : Fin M := ⟨u.length + i.val + 1, by omega⟩
    have hneM : iM ≠ i1M := by intro e; have := congr_arg Fin.val e; simp [iM, i1M] at this
    let T : Fin M → Fin d := fun k =>
      if h1 : k.val < u.length then u[k.val]'h1
      else if h2 : k.val < u.length + N then t ⟨k.val - u.length, by omega⟩
      else v[k.val - (u.length + N)]'(by omega)
    have hsatM := ((applyTwoSiteQ_eq_zero_iff h hneM (mpsState A l r M)).mp
      (hff M iM (by dsimp [iM]; omega))) T
    have hslice : sliceQ (fun s : Fin N → Fin d =>
        l ⬝ᵥ (mpsWordProd A (u ++ List.ofFn s ++ v) *ᵥ r)) i ⟨i.val + 1, hi⟩ t =
        sliceQ (mpsState A l r M) iM i1M T := by
      ext ⟨a, b⟩
      simp only [sliceQ, mpsState]
      congr 3
      apply List.ext_getElem
      · simp [M]; omega
      · intro k hk1 hk2
        have hkM : k < M := by simpa using hk2
        simp only [List.getElem_ofFn]
        by_cases h1 : k < u.length
        · have hne1 : (⟨k, hkM⟩ : Fin M) ≠ iM := by
            intro e; have := congr_arg Fin.val e; dsimp [iM] at this; omega
          have hne2 : (⟨k, hkM⟩ : Fin M) ≠ i1M := by
            intro e; have := congr_arg Fin.val e; dsimp [i1M] at this; omega
          simp only [List.append_assoc, List.getElem_append_left h1, setTwoQ, hne1, hne2,
            ↓reduceIte, T, h1, ↓reduceDIte]
        · by_cases h2 : k < u.length + N
          · have hk' : k - u.length < N := by omega
            have hget : (u ++ List.ofFn (setTwoQ t i ⟨i.val + 1, hi⟩ a b) ++ v)[k]'hk1 =
                setTwoQ t i ⟨i.val + 1, hi⟩ a b ⟨k - u.length, hk'⟩ := by
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by omega)]
              simp
            rw [hget]
            by_cases he1 : k = u.length + i.val
            · have e1 : (⟨k - u.length, hk'⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
              have e1M : (⟨k, hkM⟩ : Fin M) = iM := Fin.ext (by dsimp [iM]; omega)
              simp [e1, e1M, setTwoQ_first]
            · have e1 : (⟨k - u.length, hk'⟩ : Fin N) ≠ i := by
                intro e; exact he1 (by have := congr_arg Fin.val e; dsimp at this; omega)
              have e1M : (⟨k, hkM⟩ : Fin M) ≠ iM := by
                intro e; exact he1 (by have := congr_arg Fin.val e; dsimp [iM] at this; omega)
              by_cases he2 : k = u.length + i.val + 1
              · have e2 : (⟨k - u.length, hk'⟩ : Fin N) = ⟨i.val + 1, hi⟩ :=
                  Fin.ext (by dsimp; omega)
                have e2M : (⟨k, hkM⟩ : Fin M) = i1M := Fin.ext (by dsimp [i1M]; omega)
                simp [e2, e2M, setTwoQ_second _ hne, setTwoQ_second _ hneM]
              · have e2 : (⟨k - u.length, hk'⟩ : Fin N) ≠ ⟨i.val + 1, hi⟩ := by
                  intro e; exact he2 (by have := congr_arg Fin.val e; dsimp at this; omega)
                have e2M : (⟨k, hkM⟩ : Fin M) ≠ i1M := by
                  intro e; exact he2 (by have := congr_arg Fin.val e; dsimp [i1M] at this; omega)
                simp [setTwoQ, e1, e2, e1M, e2M, T, h1, h2]
          · have hne1 : (⟨k, hkM⟩ : Fin M) ≠ iM := by
              intro e; have := congr_arg Fin.val e; dsimp [iM] at this; omega
            have hne2 : (⟨k, hkM⟩ : Fin M) ≠ i1M := by
              intro e; have := congr_arg Fin.val e; dsimp [i1M] at this; omega
            have hget : (u ++ List.ofFn (setTwoQ t i ⟨i.val + 1, hi⟩ a b) ++ v)[k]'hk1 =
                v[k - (u.length + N)]'(by omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              simp
            rw [hget]
            simp [setTwoQ, hne1, hne2, T, h1, h2]
    rw [hslice]
    exact hsatM
  -- Step 4: Every nonempty word operator `wordEnd AQ w` is nilpotent on `Q`!
  let S : Set (Module.End ℂ Q) := { f | ∃ w : List (Fin d), w ≠ [] ∧ f = wordEnd AQ w }
  have hS_mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    exact ⟨w₁ ++ w₂, List.append_ne_nil_of_left_ne_nil hw₁ w₂, (wordEnd_append AQ w₁ w₂).symm⟩
  have hS_nil : ∀ f ∈ S, IsNilpotent f := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨m, hm1, hm_ideal⟩ := hnil w hw
    refine ⟨m, ?_⟩
    rw [← wordEnd_pow AQ w m]
    ext u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [hAQword_mk]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro pref
    -- Show `l ⬝ᵥ (mpsWordProd A pref *ᵥ (mpsWordProd A (w^m) *ᵥ u.val)) = 0` by induction on `u ∈ U`.
    have hu_gen : ∀ x ∈ U,
        l ⬝ᵥ (mpsWordProd A pref *ᵥ (mpsWordProd A (List.replicate m w).flatten *ᵥ x)) = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨suff, rfl⟩
        have hψ := hmid_ground pref suff (m * w.length)
        have h0 := hortho (m * w.length) _ hψ _ hm_ideal
        let s0 : Fin (m * w.length) → Fin d := fun i =>
          (List.replicate m w).flatten[i.val]'(by simp [List.length_flatten])
        have hs0_eq : List.ofFn s0 = (List.replicate m w).flatten := by
          apply List.ext_getElem
          · simp [List.length_flatten]
          · intro k hk1 hk2; simp [s0]
        have hdot : (Pi.single s0 (1 : ℂ) : QState d (Fin (m * w.length))) ⬝ᵥ
            (fun s => l ⬝ᵥ (mpsWordProd A (pref ++ List.ofFn s ++ suff) *ᵥ r)) =
            l ⬝ᵥ (mpsWordProd A (pref ++ (List.replicate m w).flatten ++ suff) *ᵥ r) := by
          simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs0_eq]
        rw [hdot, mpsWordProd_append, mpsWordProd_append, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec] at h0
        exact h0
      · simp
      · intro x₁ x₂ _ _ h₁ h₂
        simp only [Matrix.mulVec_add, dotProduct_add, h₁, h₂, add_zero]
      · intro a x₁ _ h₁
        simp only [Matrix.mulVec_smul, dotProduct_smul, h₁, smul_zero]
    exact hu_gen u.val u.property
  -- Step 5: Apply Levitzki's theorem to `S` on `Q`!
  intro L hL
  ext s
  have hQleL : Module.finrank ℂ Q ≤ L := le_trans hQ_dim hL
  let nQ := Module.finrank ℂ Q
  let f : Fin nQ → Module.End ℂ Q := fun i => AQ (s ⟨i.val, lt_of_lt_of_le i.isLt hQleL⟩)
  have hf_mem : ∀ i : Fin nQ, f i ∈ S := fun i =>
    ⟨[s ⟨i.val, lt_of_lt_of_le i.isLt hQleL⟩], List.cons_ne_nil _ _, by simp [f, wordEnd]⟩
  have hlev := levitzki_complex S hS_mul hS_nil f hf_mem
  -- Split `List.ofFn s = w_pref ++ w_suff` where `w_pref` has length `nQ`.
  let w_pref : List (Fin d) := List.ofFn fun i : Fin nQ => s ⟨i.val, lt_of_lt_of_le i.isLt hQleL⟩
  let w_suff : List (Fin d) := List.ofFn fun j : Fin (L - nQ) => s ⟨nQ + j.val, by omega⟩
  have hsplit : List.ofFn s = w_pref ++ w_suff := by
    apply List.ext_getElem
    · simp [w_pref, w_suff]; omega
    · intro k hk1 hk2
      by_cases hk : k < nQ
      · simp [w_pref, List.getElem_append_left, hk]
      · simp only [List.getElem_ofFn]
        rw [List.getElem_append_right (by simp [w_pref]; omega)]
        simp only [w_pref, w_suff, List.length_ofFn, List.getElem_ofFn]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hAQ_pref : wordEnd AQ w_pref = (List.ofFn f).prod := by
    have hgen : ∀ (m : ℕ) (g : Fin m → Fin d),
        wordEnd AQ (List.ofFn g) = (List.ofFn fun i => AQ (g i)).prod := by
      intro m
      induction m with
      | zero => intro g; simp [wordEnd]
      | succ m ih =>
        intro g
        rw [List.ofFn_succ, List.ofFn_succ, wordEnd, List.prod_cons, ih]
    exact hgen nQ _
  have hpref0 : wordEnd AQ w_pref = 0 := by rw [hAQ_pref, hlev]
  let u_suff : U := ⟨mpsWordProd A w_suff *ᵥ r, Submodule.subset_span ⟨w_suff, rfl⟩⟩
  have hmk0 : K.mkQ ⟨mpsWordProd A w_pref *ᵥ u_suff.val, by
      have : mpsWordProd A w_pref *ᵥ u_suff.val = mpsWordProd A (w_pref ++ w_suff) *ᵥ r := by
        simp [u_suff, mpsWordProd_append, Matrix.mulVec_mulVec]
      rw [this]; exact Submodule.subset_span ⟨w_pref ++ w_suff, rfl⟩⟩ = 0 := by
    rw [← hAQword_mk w_pref u_suff, hpref0]; rfl
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk0
  have hnil0 := hmk0 []
  simp only [mpsWordProd, Matrix.one_mulVec] at hnil0
  change l ⬝ᵥ (mpsWordProd A (List.ofFn s) *ᵥ r) = 0
  rw [hsplit, mpsWordProd_append, ← Matrix.mulVec_mulVec]
  exact hnil0

end PU2
