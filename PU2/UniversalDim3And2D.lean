module

public import PU2.UniversalDim2
public import PU2.BosonicUpper
public import PU2.FermionicAllGeom
public import PU2.ClassicalPeriodic
public import Mathlib.NumberTheory.Bertrand

@[expose] public section


/-!
# PU2.UniversalDim3And2D: Universal All-`d` Cutoffs for `dim K ≤ 3` (1D), Low-Dim 2D Grids, Anyons & Classical Periodic

Establishes five major families of **unconditional arbitrary-`d`** theorems for translation-invariant
frustration-free quantum spin systems (zero `sorry`, zero `native_decide`, standard Lean logic only):

1. **Exact Arbitrary-`d` `dim K ≤ 3` 1D Open (`= 5`) & 1D Periodic (`= 4`) Cutoffs (ALL `d ≥ 1`)**:
   - `rank_le_two_mat3_space_classification`: For EVERY `s ≥ 4`, every linear space of `3 × s`
     matrices of bounded rank `≤ 2` with no common left or right kernel is a `(1, 1)`-compression
     space (`∃` hyperplane `H ≤ ℂ^s`, `∃ w ∈ ℂ^3`, `∀ z, M z (H) ⊆ span {w}`).
   - `dimK_eq_three_g3_ge_three_ff_all_d`: For EVERY `d ≥ 1`, `dim (opKerQ h) = 3 ∧ 3 ≤ dim G_3(h)`
     implies `∀ L, IsFF1DOpenQ h L`!
   - `cutoff_1d_open_dimK_le_three` & `cutoff_1d_open_dimK_three_exact`: Exact 1D open cutoff `= 5`
     for ALL `d ≥ 1` (sharp for all `d ≥ 3`).
   - `cutoff_1d_periodic_dimK_le_three` & `cutoff_1d_periodic_dimK_three_exact`: Exact 1D periodic
     cutoff `= 4` for ALL `d ≥ 1` (sharp for all `d ≥ 3`).

2. **Exact Arbitrary-`d` 2D Open & 2D Periodic Cutoffs for `dim K_H ≤ 1` (ALL `d ≥ 1`)**:
   - `cutoff_2d_dimK_le_one_both` & `cutoff_2d_dimK_one_both_exact`: When BOTH `dim K_H ≤ 1` and
     `dim K_V ≤ 1`, exact 2D open AND periodic cutoff is **`2`** (`IsFF2DOpenQ hH hV 2 → ∀ L`!).
   - `cutoff_2d_open_dimKH_le_one_arbV` & `cutoff_2d_open_dimKH_one_arbV_exact`: When `dim K_H ≤ 1`
     and **`h_V` is COMPLETELY ARBITRARY**, exact 2D open cutoff is **`3`** (and yields a common
     product state `u ⊗ u ∈ K_H ∩ K_V`, hence ALL 4 geometries!).
   - `cutoff_2d_periodic_dimKH_le_one_arbV` & `cutoff_2d_periodic_dimKH_one_arbV_exact`: Exact 2D
     periodic cutoff `= 3` for `dim K_H ≤ 1` and arbitrary `h_V`.

3. **Exact Arbitrary-`d` 2D Open (`= 3`!!) & 2D Periodic (`= 3`) Cutoffs for `dim K_H ≤ 2, dim K_V ≤ 2` (ALL `d ≥ 1`)**:
   - `dimK_eq_two_g3_eq_two_imp_subspace2`: Universal structural theorem (ALL `d ≥ 1`) proving
     `dim (opKerQ h) = 2 ∧ dim G_3(h) = 2 → ∃ S ≤ ℂ^d, dim S = 2 ∧ opKerQ h ≤ S ⊗ S`!
   - `cutoff_2d_open_dimK_le_two` & `cutoff_2d_open_dimK_two_exact`: Surprising **2D cutoff collapse**:
     for EVERY `d ≥ 1` and EVERY pair `(h_H, h_V)` with `dim K_H ≤ 2, dim K_V ≤ 2`,
     `IsFF2DOpenQ hH hV 3 → ∀ L, IsFF2DOpenQ hH hV L` — exact 2D open cutoff **`= 3`**, strictly
     smaller than the 1D open cutoff `= 4`! (Sharp with `dim K_H = dim K_V = 2` for all `d ≥ 2`.)
   - `cutoff_2d_periodic_dimK_le_two` & `cutoff_2d_periodic_dimK_two_exact`: Exact 2D periodic
     cutoff **`= 3`** for ALL `d ≥ 1` whenever `dim K_H ≤ 2, dim K_V ≤ 2`.

4. **Exact Arbitrary-`d` Hardcore Anyonic / `q`-Fermionic Cutoffs & `q`-Bosonic Separation (ALL `d ≥ 1`)**:
   - `anyonic_1d_open_cutoff_upper`, `anyonic_1d_open_cutoff_exact`, `anyonic_1d_periodic_cutoff_upper`,
     `anyonic_2d_open_cutoff_upper`, `anyonic_2d_periodic_cutoff_upper`: For ANY nonzero exchange
     matrix `q : Fin d → Fin d → ℂ` with `q a a ≠ 1`, every `q`-symmetric interaction
     (`v(b, a) = q a b * v(a, b)`) is frustrated for all `L ≥ d + 1` (1D open & periodic) and
     all `L² ≥ d + 1` (2D open & periodic when `q a b * q b a = 1`), with exact PSD sharpness at `L = d`
     in 1D open via the braided Slater state!
   - `qbosonic_beats_bosonic_d2`: Explicit PSD `q`-bosonic (`q = 2`, `q_{ii} = 1`) qubit witness
     FF at `L = 3` and frustrated at `L = 4 > d + 1 = 3`, proving breaking `q = 1` strictly breaks
     the bosonic `d + 1` law already at `d = 2`!

5. **Universal All-`d` Classical Diagonal 1D Periodic Upper Bound (Sub-Quadratic `O(d^{3/2} √log d)` & `d² - d - 1`)**:
   - `diag_1d_periodic_cutoff_subquad_upper`: For EVERY `d ≥ 3` and EVERY `adj : Fin d → Fin d → Bool`,
     periodic FF at all primes `p ≤ B` (where `d ≤ B` and `∀ s ≥ 2, Σ_{q < s prime} q + s + 1 ≤ d →
     s * (d - Σ_{q < s prime} q) - 1 ≤ B`) implies periodic FF for EVERY `L ≥ 2`!
   - `diag_1d_periodic_cutoff_quad_upper`: Clean closed-form corollary for ALL `d ≥ 2`: periodic FF
     at all primes `p ≤ max 3 (d * d - d - 1)` implies periodic FF for EVERY `L ≥ 2`!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Shared Linear-Algebra Helpers -/

private lemma exists_functional_vanishing_on' {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) {v : V} (hv : v ∉ S) :
    ∃ γ : V →ₗ[ℂ] ℂ, (∀ s ∈ S, γ s = 0) ∧ γ v ≠ 0 := by
  classical
  let b := Module.finBasis ℂ (V ⧸ S)
  have hq : S.mkQ v ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hex : ∃ k, b.repr (S.mkQ v) k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hq; exact b.repr.injective (by ext k; simpa [Submodule.mkQ_apply] using hall k)
  rcases hex with ⟨k, hk⟩
  refine ⟨b.coord k ∘ₗ S.mkQ, fun s hs => ?_, hk⟩
  change b.coord k (Submodule.Quotient.mk s) = 0
  rw [(Submodule.Quotient.mk_eq_zero S).mpr hs, map_zero]

private lemma linearMap_apply_eq_sum' {d : ℕ} (f : Qudit d →ₗ[ℂ] ℂ) (v : Qudit d) :
    f v = ∑ a : Fin d, f (Pi.single a 1) * v a := by
  have hv : v = ∑ a : Fin d, v a • Pi.single a (1 : ℂ) := by
    ext a'; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]

private lemma exists_dual_pair' {d : ℕ} {u₁ u₂ : Qudit d} (hli : LinearIndependent ℂ ![u₁, u₂]) :
    ∃ f₁ f₂ : Qudit d →ₗ[ℂ] ℂ,
      f₁ u₁ = 1 ∧ f₁ u₂ = 0 ∧ f₂ u₁ = 0 ∧ f₂ u₂ = 1 := by
  classical
  let S : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![u₁, u₂])
  let b : Module.Basis (Fin 2) ℂ S := Module.Basis.span hli
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  let proj : Qudit d →ₗ[ℂ] S :=
    LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
  have hproj : ∀ k : Fin 2, proj (![u₁, u₂] k) = b k := fun k => by
    have hm : ![u₁, u₂] k ∈ S := Submodule.subset_span ⟨k, rfl⟩
    have heq : (Submodule.prodEquivOfIsCompl S S' hS').symm (![u₁, u₂] k) = (⟨![u₁, u₂] k, hm⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl S S' hS').injective
      rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _
    change LinearMap.fst ℂ S S' ((Submodule.prodEquivOfIsCompl S S' hS').symm (![u₁, u₂] k)) = b k
    rw [heq, LinearMap.fst_apply]
    apply Subtype.ext; change ![u₁, u₂] k = ((Module.Basis.span hli) k : Qudit d)
    rw [Module.Basis.span_apply]
  refine ⟨b.coord 0 ∘ₗ proj, b.coord 1 ∘ₗ proj, ?_, ?_, ?_, ?_⟩
  · change b.coord 0 (proj (![u₁, u₂] 0)) = 1; rw [hproj 0]; simp
  · change b.coord 0 (proj (![u₁, u₂] 1)) = 0; rw [hproj 1]; simp
  · change b.coord 1 (proj (![u₁, u₂] 0)) = 0; rw [hproj 0]; simp
  · change b.coord 1 (proj (![u₁, u₂] 1)) = 1; rw [hproj 1]; simp

private lemma exists_dual_triple' {d : ℕ} {u₁ u₂ u₃ : Qudit d}
    (hli : LinearIndependent ℂ ![u₁, u₂, u₃]) :
    ∃ f₁ f₂ f₃ : Qudit d →ₗ[ℂ] ℂ,
      f₁ u₁ = 1 ∧ f₁ u₂ = 0 ∧ f₁ u₃ = 0 ∧
      f₂ u₁ = 0 ∧ f₂ u₂ = 1 ∧ f₂ u₃ = 0 ∧
      f₃ u₁ = 0 ∧ f₃ u₂ = 0 ∧ f₃ u₃ = 1 := by
  classical
  let S : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![u₁, u₂, u₃])
  let b : Module.Basis (Fin 3) ℂ S := Module.Basis.span hli
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  let proj : Qudit d →ₗ[ℂ] S :=
    LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
  have hproj : ∀ k : Fin 3, proj (![u₁, u₂, u₃] k) = b k := fun k => by
    have hm : ![u₁, u₂, u₃] k ∈ S := Submodule.subset_span ⟨k, rfl⟩
    have heq : (Submodule.prodEquivOfIsCompl S S' hS').symm (![u₁, u₂, u₃] k) =
        (⟨![u₁, u₂, u₃] k, hm⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl S S' hS').injective
      rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _
    change LinearMap.fst ℂ S S' ((Submodule.prodEquivOfIsCompl S S' hS').symm (![u₁, u₂, u₃] k)) = b k
    rw [heq, LinearMap.fst_apply]
    apply Subtype.ext; change ![u₁, u₂, u₃] k = ((Module.Basis.span hli) k : Qudit d)
    rw [Module.Basis.span_apply]
  refine ⟨b.coord 0 ∘ₗ proj, b.coord 1 ∘ₗ proj, b.coord 2 ∘ₗ proj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change b.coord 0 (proj (![u₁, u₂, u₃] 0)) = 1; rw [hproj 0]; simp
  · change b.coord 0 (proj (![u₁, u₂, u₃] 1)) = 0; rw [hproj 1]; simp
  · change b.coord 0 (proj (![u₁, u₂, u₃] 2)) = 0; rw [hproj 2]; simp
  · change b.coord 1 (proj (![u₁, u₂, u₃] 0)) = 0; rw [hproj 0]; simp
  · change b.coord 1 (proj (![u₁, u₂, u₃] 1)) = 1; rw [hproj 1]; simp
  · change b.coord 1 (proj (![u₁, u₂, u₃] 2)) = 0; rw [hproj 2]; simp
  · change b.coord 2 (proj (![u₁, u₂, u₃] 0)) = 0; rw [hproj 0]; simp
  · change b.coord 2 (proj (![u₁, u₂, u₃] 1)) = 0; rw [hproj 1]; simp
  · change b.coord 2 (proj (![u₁, u₂, u₃] 2)) = 1; rw [hproj 2]; simp

private lemma linear_pair_prod_zero_imp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α β : V →ₗ[ℂ] ℂ) (hprod : ∀ z : V, α z * β z = 0)
    {z₁ : V} (hα : α z₁ ≠ 0) : ∀ z : V, β z = 0 := by
  have hβ1 : β z₁ = 0 := (mul_eq_zero.mp (hprod z₁)).resolve_left hα
  intro z
  by_cases hαz : α z ≠ 0
  · exact (mul_eq_zero.mp (hprod z)).resolve_left hαz
  · push Not at hαz
    have h1 := hprod (z₁ + z)
    rw [map_add, map_add, hαz, add_zero, hβ1, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hα

private lemma linear_triple_prod_zero_imp' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α β γ : V →ₗ[ℂ] ℂ) (hprod : ∀ z : V, α z * β z * γ z = 0)
    {z₁ z₂ : V} (hα : α z₁ ≠ 0) (hβ : β z₂ ≠ 0) :
    ∀ z : V, γ z = 0 := by
  have hexw : ∃ w : V, α w ≠ 0 ∧ β w ≠ 0 := by
    by_cases h1 : β z₁ ≠ 0
    · exact ⟨z₁, hα, h1⟩
    · push Not at h1
      by_cases h2 : α z₂ ≠ 0
      · exact ⟨z₂, h2, hβ⟩
      · push Not at h2
        refine ⟨z₁ + z₂, ?_, ?_⟩
        · rw [map_add, h2, add_zero]; exact hα
        · rw [map_add, h1, zero_add]; exact hβ
  rcases hexw with ⟨w, hαw, hβw⟩
  intro z
  let r₁ : ℂ := -(α z / α w)
  let r₂ : ℂ := -(β z / β w)
  have hgood : ∀ t : ℂ, t ≠ r₁ → t ≠ r₂ → t * γ w + γ z = 0 := by
    intro t ht1 ht2
    have hαt : α (t • w + z) ≠ 0 := by
      intro h0; rw [map_add, map_smul, smul_eq_mul] at h0
      apply ht1; dsimp only [r₁]; field_simp [hαw]; linear_combination h0
    have hβt : β (t • w + z) ≠ 0 := by
      intro h0; rw [map_add, map_smul, smul_eq_mul] at h0
      apply ht2; dsimp only [r₂]; field_simp [hβw]; linear_combination h0
    have hγt : γ (t • w + z) = 0 :=
      (mul_eq_zero.mp (hprod (t • w + z))).resolve_left (mul_ne_zero hαt hβt)
    rw [map_add, map_smul, smul_eq_mul] at hγt
    exact hγt
  have hpair : ∃ t₁ t₂ : ℂ, t₁ ≠ t₂ ∧ t₁ ≠ r₁ ∧ t₁ ≠ r₂ ∧ t₂ ≠ r₁ ∧ t₂ ≠ r₂ := by
    let S : Finset ℂ := {0, 1, 2, 3}
    let bad : Finset ℂ := {r₁, r₂}
    have hcardS : S.card = 4 := by norm_num [S]
    have hcard_bad : bad.card ≤ 2 := Finset.card_le_two
    have hcard_sdiff : 2 ≤ (S \ bad).card := by
      have h1 := Finset.card_sdiff_add_card_inter S bad
      have h2 : (S ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ bad).card)
    have ht₁' := Finset.mem_sdiff.mp ht₁
    have ht₂' := Finset.mem_sdiff.mp ht₂
    simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁' ht₂'
    exact ⟨t₁, t₂, hne, ht₁'.2.1, ht₁'.2.2, ht₂'.2.1, ht₂'.2.2⟩
  rcases hpair with ⟨t₁, t₂, hne, h11, h12, h21, h22⟩
  have e1 := hgood t₁ h11 h12
  have e2 := hgood t₂ h21 h22
  have hsub : (t₁ - t₂) * γ w = 0 := by linear_combination e1 - e2
  have hγw : γ w = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  linear_combination e1 - t₁ * hγw

/-! ### Part 1: Exact Arbitrary-`d` `dim K ≤ 3` 1D Open (`= 5`) & 1D Periodic (`= 4`) Cutoffs -/

/-- Helper for `rank_le_two_mat3_space_classification`: for any linear family `F` of rank-`≤ 2`
    `3 × s` matrices with `F z₀ = E₀₀ + E₁₁`, the vanishing of every `3 × 3` minor `(0, 1, j)`
    along `z₀ + t • z` yields the three polynomial coefficient identities (linear, quadratic, cubic). -/
private lemma mat3_rk2_poly_identities {s : ℕ} (hs : 4 ≤ s) (z₀ : Qudit s)
    (F : Qudit s →ₗ[ℂ] Matrix (Fin 3) (Fin s) ℂ)
    (hFrk : ∀ z, Module.finrank ℂ (LinearMap.range (F z).mulVecLin) ≤ 2)
    (hFz0 : ∀ i j, F z₀ i j = if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1 else 0)
    (z : Qudit s) (j : Fin s) (hj2 : 2 ≤ j.val) :
    F z 2 j = 0 ∧
    F z 0 j * F z 2 ⟨0, by omega⟩ + F z 1 j * F z 2 ⟨1, by omega⟩ = 0 ∧
    (- F z 0 ⟨0, by omega⟩ * F z 1 j * F z 2 ⟨1, by omega⟩ +
      F z 0 ⟨1, by omega⟩ * F z 1 j * F z 2 ⟨0, by omega⟩ +
      F z 0 j * F z 1 ⟨0, by omega⟩ * F z 2 ⟨1, by omega⟩ -
      F z 0 j * F z 1 ⟨1, by omega⟩ * F z 2 ⟨0, by omega⟩ = 0) := by
  let i0s : Fin s := ⟨0, by omega⟩
  let i1s : Fin s := ⟨1, by omega⟩
  have hsub3_det0 : ∀ (A : Matrix (Fin 3) (Fin s) ℂ),
      Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ 2 →
      (Matrix.of fun r (c : Fin 3) => A r (![i0s, i1s, j] c)).det = 0 := by
    intro A hArk
    let S3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c => A r (![i0s, i1s, j] c)
    let emb : Qudit 3 →ₗ[ℂ] Qudit s :=
      { toFun := fun x => x 0 • (Pi.single i0s 1 : Qudit s) + x 1 • (Pi.single i1s 1 : Qudit s) + x 2 • (Pi.single j 1 : Qudit s)
        map_add' := fun x y => by ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun c x => by ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hS3_eq : S3.mulVecLin = A.mulVecLin.comp emb := by
      apply LinearMap.ext; intro x; ext r
      change (S3 *ᵥ x) r = (A *ᵥ (x 0 • (Pi.single i0s 1 : Qudit s) +
          x 1 • (Pi.single i1s 1 : Qudit s) + x 2 • (Pi.single j 1 : Qudit s))) r
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, S3, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hS3_rk : Module.finrank ℂ (LinearMap.range S3.mulVecLin) ≤ 2 := by
      rw [hS3_eq]
      exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hArk
    by_contra hdet_ne
    have hunit : IsUnit S3.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinj : Function.Injective S3.mulVecLin := fun x y hxy => by
      have h1 := congr_arg (S3⁻¹ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
    have htot3 : Module.finrank ℂ (Qudit 3) = 3 := Module.finrank_fin_fun ℂ
    have hrn := LinearMap.finrank_range_add_finrank_ker S3.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, htot3] at hrn
    omega
  have hdet_t : ∀ t : ℂ,
      t * F z 2 j +
      t ^ 2 * (F z 0 i0s * F z 2 j + F z 1 i1s * F z 2 j - F z 1 j * F z 2 i1s - F z 0 j * F z 2 i0s) +
      t ^ 3 * (F z 0 i0s * F z 1 i1s * F z 2 j - F z 0 i0s * F z 1 j * F z 2 i1s -
        F z 0 i1s * F z 1 i0s * F z 2 j + F z 0 i1s * F z 1 j * F z 2 i0s +
        F z 0 j * F z 1 i0s * F z 2 i1s - F z 0 j * F z 1 i1s * F z 2 i0s) = 0 := by
    intro t
    have h0 := hsub3_det0 (F (z₀ + t • z)) (hFrk _)
    rw [Matrix.det_fin_three] at h0
    simp only [Matrix.of_apply, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    have h00 : F z₀ 0 i0s = 1 := by simp [hFz0, i0s]
    have h01 : F z₀ 0 i1s = 0 := by simp [hFz0, i1s]
    have h0j : F z₀ 0 j = 0 := by simp [hFz0, hj0]
    have h10 : F z₀ 1 i0s = 0 := by simp [hFz0, i0s]
    have h11 : F z₀ 1 i1s = 1 := by simp [hFz0, i1s]
    have h1j : F z₀ 1 j = 0 := by simp [hFz0, hj1]
    have h20 : F z₀ 2 i0s = 0 := by simp [hFz0, i0s]
    have h21 : F z₀ 2 i1s = 0 := by simp [hFz0, i1s]
    have h2j : F z₀ 2 j = 0 := by simp [hFz0, hj0, hj1]
    change (F z₀ 0 i0s + t * F z 0 i0s) * (F z₀ 1 i1s + t * F z 1 i1s) * (F z₀ 2 j + t * F z 2 j) -
        (F z₀ 0 i0s + t * F z 0 i0s) * (F z₀ 1 j + t * F z 1 j) * (F z₀ 2 i1s + t * F z 2 i1s) -
        (F z₀ 0 i1s + t * F z 0 i1s) * (F z₀ 1 i0s + t * F z 1 i0s) * (F z₀ 2 j + t * F z 2 j) +
        (F z₀ 0 i1s + t * F z 0 i1s) * (F z₀ 1 j + t * F z 1 j) * (F z₀ 2 i0s + t * F z 2 i0s) +
        (F z₀ 0 j + t * F z 0 j) * (F z₀ 1 i0s + t * F z 1 i0s) * (F z₀ 2 i1s + t * F z 2 i1s) -
        (F z₀ 0 j + t * F z 0 j) * (F z₀ 1 i1s + t * F z 1 i1s) * (F z₀ 2 i0s + t * F z 2 i0s) = 0 at h0
    rw [h00, h01, h0j, h10, h11, h1j, h20, h21, h2j] at h0
    linear_combination h0
  have e1 := hdet_t 1
  have em1 := hdet_t (-1)
  have e2 := hdet_t 2
  have hdj : F z 2 j = 0 := by
    have hodd1 : (2 : ℂ) * F z 2 j + 2 * (F z 0 i0s * F z 1 i1s * F z 2 j - F z 0 i0s * F z 1 j * F z 2 i1s -
        F z 0 i1s * F z 1 i0s * F z 2 j + F z 0 i1s * F z 1 j * F z 2 i0s +
        F z 0 j * F z 1 i0s * F z 2 i1s - F z 0 j * F z 1 i1s * F z 2 i0s) = 0 := by linear_combination e1 - em1
    have heven : (2 : ℂ) * (F z 0 i0s * F z 2 j + F z 1 i1s * F z 2 j - F z 1 j * F z 2 i1s - F z 0 j * F z 2 i0s) = 0 := by
      linear_combination e1 + em1
    have h6 : (6 : ℂ) * F z 2 j = 0 := by linear_combination 4 * hodd1 + 2 * heven - e2
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  rw [hdj] at e1 em1
  have hquad : F z 0 j * F z 2 i0s + F z 1 j * F z 2 i1s = 0 := by
    have h2 : (-2 : ℂ) * (F z 0 j * F z 2 i0s + F z 1 j * F z 2 i1s) = 0 := by
      linear_combination e1 + em1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcub : - F z 0 i0s * F z 1 j * F z 2 i1s + F z 0 i1s * F z 1 j * F z 2 i0s +
      F z 0 j * F z 1 i0s * F z 2 i1s - F z 0 j * F z 1 i1s * F z 2 i0s = 0 := by
    have h2 : (2 : ℂ) * (- F z 0 i0s * F z 1 j * F z 2 i1s + F z 0 i1s * F z 1 j * F z 2 i0s +
        F z 0 j * F z 1 i0s * F z 2 i1s - F z 0 j * F z 1 i1s * F z 2 i0s) = 0 := by
      linear_combination e1 - em1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hdj, hquad, hcub⟩

/-- Helper for `rank_le_two_mat3_space_classification` (Subcase 1a): when the two row-2 linear
    functionals `N z 2 0` and `N z 2 1` are linearly dependent, a top-left `2 × 2` rotation produces
    a `(1, 1)`-compression space for `N`. -/
private lemma mat3_rk2_subcase1a {s : ℕ} (hs : 4 ≤ s)
    (N : Qudit s →ₗ[ℂ] Matrix (Fin 3) (Fin s) ℂ) (z₀ : Qudit s)
    (hN_rk : ∀ z, Module.finrank ℂ (LinearMap.range (N z).mulVecLin) ≤ 2)
    (hNz0 : ∀ i j, N z₀ i j = if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1 else 0)
    (hN_no_left : ∀ u : Qudit 3, (∀ z : Qudit s, (N z)ᵀ *ᵥ u = 0) → u = 0)
    (hN_no_right : ∀ v : Qudit s, (∀ z : Qudit s, N z *ᵥ v = 0) → v = 0)
    (α β : ℂ) (hαβ_ne : α ≠ 0 ∨ β ≠ 0)
    (hdep : ∀ z : Qudit s, α * N z 2 ⟨0, by omega⟩ + β * N z 2 ⟨1, by omega⟩ = 0) :
    ∃ H : Submodule ℂ (Qudit s), Module.finrank ℂ H = s - 1 ∧
      ∃ w : Qudit 3, ∀ z : Qudit s, ∀ y ∈ H, N z *ᵥ y ∈ Submodule.span ℂ {w} := by
  obtain ⟨R, Rinv, hRR, hR_col1⟩ : ∃ (R Rinv : Matrix (Fin 2) (Fin 2) ℂ),
      Rinv * R = 1 ∧ R 0 1 = α ∧ R 1 1 = β := by
    by_cases hα : α ≠ 0
    · let M0 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, α], ![1, β]]
      have hM0 : IsUnit M0.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [M0, hα]
      exact ⟨M0, M0⁻¹, Matrix.nonsing_inv_mul M0 hM0, by simp [M0], by simp [M0]⟩
    · push Not at hα
      have hβ : β ≠ 0 := hαβ_ne.resolve_left (by simp [hα])
      let M0 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, α], ![0, β]]
      have hM0 : IsUnit M0.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [M0, hβ]
      exact ⟨M0, M0⁻¹, Matrix.nonsing_inv_mul M0 hM0, by simp [M0], by simp [M0]⟩
  let P' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then Rinv ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val = 2 then 1 else 0
  let Q' : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then R ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  let P'inv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then R ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val = 2 then 1 else 0
  let Q'inv : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then Rinv ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  have hP'mul : P' * P'inv = 1 := by
    have h0lt : (0 : Fin 3).val < 2 := by decide
    have h1lt : (1 : Fin 3).val < 2 := by decide
    have h2lt : ¬ (2 : Fin 3).val < 2 := by decide
    have h2lt2 : ¬ (2 : ℕ) < 2 := by decide
    have h0ne2 : (0 : Fin 3).val ≠ 2 := by decide
    have h1ne2 : (1 : Fin 3).val ≠ 2 := by decide
    have h2eq2 : (2 : Fin 3).val = 2 := rfl
    ext i j; simp only [Matrix.mul_apply, P', P'inv, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · have hval := congr_fun (congr_fun hRR ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hval
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte] at hval
          simp only [hi, h0lt, h1lt, h2lt, ↓reduceDIte, ↓reduceIte, zero_mul, add_zero]
          exact hval
        · have hne2 : (⟨i.val, hi⟩ : Fin 2) ≠ ⟨j.val, hj⟩ :=
            fun e => hij (Fin.ext (congr_arg (Fin.val : Fin 2 → ℕ) e))
          simp only [hne2, ↓reduceIte] at hval
          simp only [hi, hj, hij, h0lt, h1lt, h2lt, ↓reduceDIte, ↓reduceIte, zero_mul, add_zero]
          exact hval
      · have hne : i ≠ j := fun e => hj (e ▸ hi)
        simp only [hi, hj, hne, h0lt, h1lt, h2lt, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul, add_zero]
    · have hi2 : i = 2 := Fin.ext (by have := i.isLt; omega)
      subst hi2
      by_cases hj : j.val < 2
      · have hne : (2 : Fin 3) ≠ j := fun e => by subst e; exact h2lt hj
        have hjne2 : j.val ≠ 2 := by omega
        simp only [hj, hjne2, hne, h0lt, h1lt, h0ne2, h1ne2, h2eq2, h2lt2, ↓reduceDIte, ↓reduceIte,
          mul_zero, zero_mul, add_zero]
      · have hj2 : j = 2 := Fin.ext (by have := j.isLt; omega)
        subst hj2
        simp only [h0lt, h1lt, h0ne2, h1ne2, h2eq2, h2lt2, ↓reduceDIte, ↓reduceIte,
          zero_mul, add_zero, zero_add, mul_one]
  have hQ'mul : Q'inv * Q' = 1 := by
    ext i j; simp only [Matrix.mul_apply, Q', Q'inv, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · let i0 : Fin s := ⟨0, by omega⟩
        let i1 : Fin s := ⟨1, by omega⟩
        have hi0 : i0.val < 2 := by dsimp [i0]; omega
        have hi1 : i1.val < 2 := by dsimp [i1]; omega
        have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
            (if hi' : i.val < 2 then if hk : k.val < 2 then Rinv ⟨i.val, hi'⟩ ⟨k.val, hk⟩ else 0 else if i = k then 1 else 0) *
            (if hk : k.val < 2 then if hj' : j.val < 2 then R ⟨k.val, hk⟩ ⟨j.val, hj'⟩ else 0 else if k = j then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k.val ≠ 1 := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
          have hk0 : k.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext e)
          have hkge : ¬ k.val < 2 := by omega
          simp only [hi, hkge, ↓reduceDIte, zero_mul]
        rw [hrest, add_zero]
        have hval := congr_fun (congr_fun hRR ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hval
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte] at hval
          simp only [hi, hi0, hi1, ↓reduceDIte, ↓reduceIte]
          exact hval
        · have hne2 : (⟨i.val, hi⟩ : Fin 2) ≠ ⟨j.val, hj⟩ :=
            fun e => hij (Fin.ext (congr_arg (Fin.val : Fin 2 → ℕ) e))
          simp only [hne2, ↓reduceIte] at hval
          simp only [hi, hj, hij, hi0, hi1, ↓reduceDIte, ↓reduceIte]
          exact hval
      · refine (Finset.sum_eq_zero fun k _ => ?_).trans (by simp [show i ≠ j from fun e => hj (e ▸ hi)])
        by_cases hk : k.val < 2
        · simp only [hi, hj, hk, ↓reduceDIte, mul_zero]
        · simp only [hi, hk, ↓reduceDIte, zero_mul]
    · rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul]
      · intro k _ hki
        simp only [hi, ↓reduceDIte, Ne.symm hki, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
  have hP'unit : IsUnit P'.det := by
    have hd1 := congr_arg Matrix.det hP'mul
    rw [Matrix.det_mul, Matrix.det_one] at hd1
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd1)
  have hP'mul' : P'inv * P' = 1 := by
    have hinv : P'inv = P'⁻¹ := by
      calc P'inv = 1 * P'inv := (Matrix.one_mul _).symm
        _ = (P'⁻¹ * P') * P'inv := by rw [Matrix.nonsing_inv_mul _ hP'unit]
        _ = P'⁻¹ * (P' * P'inv) := Matrix.mul_assoc _ _ _
        _ = P'⁻¹ := by rw [hP'mul, Matrix.mul_one]
    rw [hinv, Matrix.nonsing_inv_mul _ hP'unit]
  have hQ'unit : IsUnit Q'.det := by
    have hd1 := congr_arg Matrix.det hQ'mul
    rw [Matrix.det_mul, Matrix.det_one] at hd1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd1)
  have hQmul' : Q' * Q'inv = 1 := by
    have hinv : Q'inv = Q'⁻¹ := by
      calc Q'inv = Q'inv * 1 := (Matrix.mul_one _).symm
        _ = Q'inv * (Q' * Q'⁻¹) := by rw [Matrix.mul_nonsing_inv _ hQ'unit]
        _ = (Q'inv * Q') * Q'⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = Q'⁻¹ := by rw [hQ'mul, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv _ hQ'unit]
  let N' : Qudit s →ₗ[ℂ] Matrix (Fin 3) (Fin s) ℂ :=
    { toFun := fun z => P' * N z * Q'
      map_add' := fun a b => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hN'z0 : ∀ i j, N' z₀ i j =
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1 else 0 := by
    intro i j
    dsimp only [N', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_apply]
    have hPN : ∀ (r : Fin 3) (k : Fin s), (P' * N z₀) r k =
        if hr : r.val < 2 then if hk : k.val < 2 then Rinv ⟨r.val, hr⟩ ⟨k.val, hk⟩ else 0 else 0 := by
      intro r k
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [P', Matrix.of_apply, hNz0]
      by_cases hr : r.val < 2
      · by_cases hk : k.val < 2
        · have hk01 : k.val = 0 ∨ k.val = 1 := by omega
          rcases hk01 with h0 | h1
          · simp [hr, h0]
          · simp [hr, h1]
        · have hk0 : k.val ≠ 0 := by omega
          have hk1 : k.val ≠ 1 := by omega
          simp [hr, hk, hk0, hk1]
      · simp [hr]
    simp_rw [hPN]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · let i0 : Fin s := ⟨0, by omega⟩
        let i1 : Fin s := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
            (if hr : i.val < 2 then if hk : k.val < 2 then Rinv ⟨i.val, hr⟩ ⟨k.val, hk⟩ else 0 else 0) * Q' k j = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k.val ≠ 1 := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
          have hk0 : k.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext e)
          have hkge : ¬ k.val < 2 := by omega
          simp [hi, hkge]
        rw [hrest, add_zero]
        have hval := congr_fun (congr_fun hRR ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hval
        have hi0 : i0.val < 2 := by dsimp [i0]; omega
        have hi1 : i1.val < 2 := by dsimp [i1]; omega
        have hlhs : (if hr : i.val < 2 then if hk : i0.val < 2 then Rinv ⟨i.val, hr⟩ ⟨i0.val, hk⟩ else 0 else 0) * Q' i0 j +
            (if hr : i.val < 2 then if hk : i1.val < 2 then Rinv ⟨i.val, hr⟩ ⟨i1.val, hk⟩ else 0 else 0) * Q' i1 j =
            Rinv ⟨i.val, hi⟩ 0 * R 0 ⟨j.val, hj⟩ + Rinv ⟨i.val, hi⟩ 1 * R 1 ⟨j.val, hj⟩ := by
          simp only [hi, hj, hi0, hi1, Q', Matrix.of_apply, ↓reduceDIte]; rfl
        rw [hlhs, hval]
        have hi01 : i.val = 0 ∨ i.val = 1 := by omega
        have hj01 : j.val = 0 ∨ j.val = 1 := by omega
        rcases hi01 with h1 | h1 <;> rcases hj01 with h2 | h2 <;> simp [h1, h2]
      · refine (Finset.sum_eq_zero fun k _ => ?_).trans ?_
        · by_cases hk : k.val < 2
          · simp only [hi, hj, hk, Q', Matrix.of_apply, ↓reduceDIte, mul_zero]
          · simp only [hi, hk, ↓reduceDIte, zero_mul]
        · have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          simp [hj0, hj1]
    · refine (Finset.sum_eq_zero fun k _ => ?_).trans ?_
      · simp [hi]
      · have hi0 : i.val ≠ 0 := by omega
        have hi1 : i.val ≠ 1 := by omega
        simp [hi0, hi1]
  have hN'_rk : ∀ z, Module.finrank ℂ (LinearMap.range (N' z).mulVecLin) ≤ 2 := by
    intro z
    have hcomp : (N' z).mulVecLin = P'.mulVecLin.comp ((N z).mulVecLin.comp Q'.mulVecLin) := by
      apply LinearMap.ext; intro v; simp [N', Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomp, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans
      ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (hN_rk z))
  have hN'_row2_1 : ∀ z : Qudit s, N' z 2 ⟨1, by omega⟩ = 0 := by
    intro z
    dsimp only [N', LinearMap.coe_mk, AddHom.coe_mk]
    have hP2 : ∀ k : Fin s, (P' * N z) 2 k = N z 2 k := fun k => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [P']
    rw [Matrix.mul_apply]
    simp_rw [hP2]
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, N z 2 k * Q' k i1 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k.val ≠ 1 := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
      have hk0 : k.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext e)
      have hkge : ¬ k.val < 2 := by omega
      have hne : k ≠ i1 := fun e => hk1 (congr_arg Fin.val e)
      simp only [Q', Matrix.of_apply, hkge, hne, ↓reduceDIte, ↓reduceIte, mul_zero]
    rw [hrest, add_zero]
    have h01_eq : N z 2 i0 * Q' i0 i1 + N z 2 i1 * Q' i1 i1 =
        α * N z 2 ⟨0, by omega⟩ + β * N z 2 ⟨1, by omega⟩ := by
      simp [Q', i0, i1, hR_col1.1, hR_col1.2]; ring
    rw [h01_eq]
    exact hdep z
  have hN'_no_left : ∀ u : Qudit 3, (∀ z : Qudit s, (N' z)ᵀ *ᵥ u = 0) → u = 0 := by
    intro u hu
    have hP'u : P'ᵀ *ᵥ u = 0 := by
      refine hN_no_left (P'ᵀ *ᵥ u) fun z => ?_
      have h1 := hu z
      dsimp only [N', LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
      have h2 := congr_arg (Q'invᵀ *ᵥ ·) h1
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul] at h2
      rwa [hQmul', Matrix.transpose_one, Matrix.one_mulVec] at h2
    have h3 := congr_arg (P'invᵀ *ᵥ ·) hP'u
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hP'mul,
      Matrix.transpose_one, Matrix.one_mulVec] at h3
  have hN'_no_right : ∀ v : Qudit s, (∀ z : Qudit s, N' z *ᵥ v = 0) → v = 0 := by
    intro v hv
    have hQv : Q' *ᵥ v = 0 := by
      refine hN_no_right (Q' *ᵥ v) fun z => ?_
      have h1 := hv z
      dsimp only [N', LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
      have h2 := congr_arg (P'inv *ᵥ ·) h1
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hP'mul', Matrix.one_mulVec] at h2
    have h3 := congr_arg (Q'inv *ᵥ ·) hQv
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hQ'mul, Matrix.one_mulVec] at h3
  have hex_c0 : ∃ z₁ : Qudit s, N' z₁ 2 ⟨0, by omega⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := hN'_no_left (Pi.single 2 1) fun z => by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      by_cases hj0 : j.val = 0
      · exact (show j = ⟨0, by omega⟩ from Fin.ext hj0) ▸ hall z
      · by_cases hj1 : j.val = 1
        · exact (show j = ⟨1, by omega⟩ from Fin.ext hj1) ▸ hN'_row2_1 z
        · exact (mat3_rk2_poly_identities hs z₀ N' hN'_rk hN'z0 z j (by omega)).1
    have := congr_fun h0 2; simp at this
  rcases hex_c0 with ⟨z₁, hz₁_ne⟩
  let c0' : Qudit s →ₗ[ℂ] ℂ :=
    { toFun := fun z => N' z 2 ⟨0, by omega⟩
      map_add' := fun a b => by simp only [map_add, Matrix.add_apply]
      map_smul' := fun c a => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hN'_0j : ∀ (j : Fin s), 2 ≤ j.val → ∀ z : Qudit s, N' z 0 j = 0 := by
    intro j hj2
    let b0j : Qudit s →ₗ[ℂ] ℂ :=
      { toFun := fun z => N' z 0 j
        map_add' := fun a b => by simp only [map_add, Matrix.add_apply]
        map_smul' := fun c a => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
    exact linear_pair_prod_zero_imp c0' b0j (fun z => by
      have h := (mat3_rk2_poly_identities hs z₀ N' hN'_rk hN'z0 z j hj2).2.1
      rw [hN'_row2_1 z, mul_zero, add_zero] at h
      change N' z 2 ⟨0, by omega⟩ * N' z 0 j = 0
      linear_combination h) hz₁_ne
  let j₂ : Fin s := ⟨2, by omega⟩
  have hex_b12 : ∃ z₂ : Qudit s, N' z₂ 1 j₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := hN'_no_right (Pi.single j₂ 1) fun z => by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      fin_cases i
      · exact hN'_0j j₂ (by dsimp [j₂]; omega) z
      · exact hall z
      · exact (mat3_rk2_poly_identities hs z₀ N' hN'_rk hN'z0 z j₂ (by dsimp [j₂]; omega)).1
    have := congr_fun h0 j₂; simp at this
  rcases hex_b12 with ⟨z₂, hz₂_ne⟩
  have hN'_01 : ∀ z : Qudit s, N' z 0 ⟨1, by omega⟩ = 0 := by
    let b12 : Qudit s →ₗ[ℂ] ℂ :=
      { toFun := fun z => N' z 1 j₂
        map_add' := fun a b => by simp only [map_add, Matrix.add_apply]
        map_smul' := fun c a => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
    let a01 : Qudit s →ₗ[ℂ] ℂ :=
      { toFun := fun z => N' z 0 ⟨1, by omega⟩
        map_add' := fun a b => by simp only [map_add, Matrix.add_apply]
        map_smul' := fun c a => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
    exact linear_triple_prod_zero_imp' c0' b12 a01 (fun z => by
      have h := (mat3_rk2_poly_identities hs z₀ N' hN'_rk hN'z0 z j₂ (by dsimp [j₂]; omega)).2.2
      rw [hN'_row2_1 z, hN'_0j j₂ (by dsimp [j₂]; omega) z] at h
      change N' z 2 ⟨0, by omega⟩ * N' z 1 j₂ * N' z 0 ⟨1, by omega⟩ = 0
      linear_combination h) hz₁_ne hz₂_ne
  let f0 : Qudit s →ₗ[ℂ] ℂ :=
    { toFun := fun u => (Q'inv *ᵥ u) ⟨0, by omega⟩
      map_add' := fun a b => by simp [Matrix.mulVec_add]
      map_smul' := fun c a => by simp [Matrix.mulVec_smul] }
  let H : Submodule ℂ (Qudit s) := LinearMap.ker f0
  have hf0_surj : Function.Surjective f0 := fun c =>
    ⟨c • (Q' *ᵥ Pi.single ⟨0, by omega⟩ 1), by
      simp only [f0, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_mulVec, hQ'mul, Matrix.one_mulVec, Pi.single_eq_same, mul_one]⟩
  have hdimH : Module.finrank ℂ H = s - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f0
    rw [LinearMap.range_eq_top.mpr hf0_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    change Module.finrank ℂ (LinearMap.ker f0) = s - 1
    omega
  let w : Qudit 3 := P'inv *ᵥ Pi.single 1 1
  refine ⟨H, hdimH, w, fun z u hu => ?_⟩
  let y : Qudit s := Q'inv *ᵥ u
  have hy0 : y ⟨0, by omega⟩ = 0 := hu
  have hu_eq : u = Q' *ᵥ y := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, hQmul', Matrix.one_mulVec]
  have hN'y0 : (N' z *ᵥ y) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hy0, mul_zero]
    · by_cases hj1 : j.val = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hN'_01 z, zero_mul]
      · rw [hN'_0j j (by omega) z, zero_mul]
  have hN'y2 : (N' z *ᵥ y) 2 = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hy0, mul_zero]
    · by_cases hj1 : j.val = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hN'_row2_1 z, zero_mul]
      · rw [(mat3_rk2_poly_identities hs z₀ N' hN'_rk hN'z0 z j (by omega)).1, zero_mul]
  have hN'y_eq : N' z *ᵥ y = (N' z *ᵥ y) 1 • Pi.single 1 1 := by
    ext i; fin_cases i
    · simp [hN'y0]
    · simp
    · simp [hN'y2]
  rw [Submodule.mem_span_singleton]
  refine ⟨(N' z *ᵥ y) 1, ?_⟩
  have hback : N z *ᵥ u = P'inv *ᵥ (N' z *ᵥ y) := by
    rw [hu_eq]
    dsimp only [N', LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.mulVec_mulVec]
    congr 1
    calc N z * Q' = 1 * (N z * Q') := (Matrix.one_mul _).symm
      _ = (P'inv * P') * (N z * Q') := by rw [hP'mul']
      _ = P'inv * (P' * N z * Q') := by simp [Matrix.mul_assoc]
  change (N' z *ᵥ y) 1 • (P'inv *ᵥ Pi.single 1 1) = N z *ᵥ u
  rw [hback, ← Matrix.mulVec_smul, ← hN'y_eq]

/-- **Classification of Bounded-Rank-`≤ 2` Spaces in `M_{3 × s}(ℂ)` (`s ≥ 4`)**:
    Any linear family `M : Qudit s →ₗ[ℂ] Matrix (Fin 3) (Fin s) ℂ` whose image consists solely of
    matrices of rank `≤ 2` and has no common left kernel in `ℂ^3` and no common right kernel in `ℂ^s`
    is ALWAYS a `(1, 1)`-compression space: there exists a hyperplane `H ≤ ℂ^s` (`finrank H = s - 1`)
    and a vector `w ∈ ℂ^3` such that `∀ z, ∀ u ∈ H, M z *ᵥ u ∈ span {w}`! -/
theorem rank_le_two_mat3_space_classification {s : ℕ} (hs : 4 ≤ s)
    (M : Qudit s →ₗ[ℂ] Matrix (Fin 3) (Fin s) ℂ)
    (hrk : ∀ z : Qudit s, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 2)
    (hno_right : ∀ v : Qudit s, (∀ z : Qudit s, M z *ᵥ v = 0) → v = 0)
    (hno_left : ∀ u : Qudit 3, (∀ z : Qudit s, (M z)ᵀ *ᵥ u = 0) → u = 0) :
    ∃ H : Submodule ℂ (Qudit s), Module.finrank ℂ H = s - 1 ∧
      ∃ w : Qudit 3, ∀ z : Qudit s, ∀ u ∈ H, M z *ᵥ u ∈ Submodule.span ℂ {w} := by
  classical
  by_cases hrank1 : ∀ z : Qudit s, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 1
  · -- **Case 0**: Every `M z` has rank `≤ 1` → immediate `(1, 1)`-compression!
    have hexz : ∃ z₀ : Qudit s, M z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hno_right (Pi.single ⟨0, by omega⟩ 1) (fun z => by rw [hall z, Matrix.zero_mulVec])
      have := congr_fun h0 ⟨0, by omega⟩; simp at this
    rcases hexz with ⟨z₀, hz₀⟩
    have hex_v1 : ∃ v₁ : Qudit s, M z₀ *ᵥ v₁ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hz₀; ext i j
      have := congr_fun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rcases hex_v1 with ⟨v₁, hv₁⟩
    let u₀ : Qudit 3 := M z₀ *ᵥ v₁
    have hdim_z0 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) := by
        rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨u₀, ⟨v₁, rfl⟩⟩, 0, fun e => hv₁ (congr_arg Subtype.val e)⟩⟩
      have hle := hrank1 z₀
      omega
    let H : Submodule ℂ (Qudit s) := LinearMap.ker (M z₀).mulVecLin
    have hdimH : Module.finrank ℂ H = s - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
      have htot : Module.finrank ℂ (Qudit s) = s := Module.finrank_fin_fun ℂ
      rw [htot, hdim_z0] at hrn
      change Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = s - 1
      omega
    refine ⟨H, hdimH, u₀, fun z u hu => ?_⟩
    by_cases hzu : M z *ᵥ u = 0
    · rw [hzu]; exact Submodule.zero_mem _
    · have hspan_of_rk1 : ∀ (z' : Qudit s) (x y : Qudit s), M z' *ᵥ x ≠ 0 →
          M z' *ᵥ y ∈ Submodule.span ℂ {M z' *ᵥ x} := by
        intro z' x y hx'
        have hle1 : Module.finrank ℂ (LinearMap.range (M z').mulVecLin) ≤ 1 := hrank1 z'
        have hsub : Submodule.span ℂ {M z' *ᵥ x} ≤ LinearMap.range (M z').mulVecLin := by
          rw [Submodule.span_le]; rintro _ rfl; exact ⟨x, rfl⟩
        have hdim_sp : Module.finrank ℂ (Submodule.span ℂ {M z' *ᵥ x}) = 1 := finrank_span_singleton hx'
        have heq := Submodule.eq_of_le_of_finrank_le hsub (by omega)
        rw [heq]; exact ⟨y, rfl⟩
      have h1 : M z *ᵥ v₁ ∈ Submodule.span ℂ {M z *ᵥ u} := hspan_of_rk1 z u v₁ hzu
      have hsum_u : M (z₀ + z) *ᵥ u = M z *ᵥ u := by
        rw [map_add, Matrix.add_mulVec]
        have hu0 : M z₀ *ᵥ u = 0 := hu
        rw [hu0, zero_add]
      have h2 : M (z₀ + z) *ᵥ v₁ ∈ Submodule.span ℂ {M z *ᵥ u} := by
        have h2' := hspan_of_rk1 (z₀ + z) u v₁ (by rw [hsum_u]; exact hzu)
        rwa [hsum_u] at h2'
      have hu0_eq : u₀ = M (z₀ + z) *ᵥ v₁ - M z *ᵥ v₁ := by
        rw [map_add, Matrix.add_mulVec]; simp [u₀]
      have hu0_mem : u₀ ∈ Submodule.span ℂ {M z *ᵥ u} := by
        rw [hu0_eq]; exact Submodule.sub_mem _ h2 h1
      rw [Submodule.mem_span_singleton] at hu0_mem ⊢
      rcases hu0_mem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hv₁ hc.symm
      exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · -- **Case 1**: Some `z₀` has `rank (M z₀) = 2`!
    push Not at hrank1
    rcases hrank1 with ⟨z₀, hz₀_gt1⟩
    have hrk_z0 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 2 := by
      have hle := hrk z₀; omega
    -- Choose basis `{w₀, w₁}` of `range (M z₀)` and extend by `w₂ ∉ range (M z₀)` to a basis of `ℂ^3`.
    let r₀ := LinearMap.range (M z₀).mulVecLin
    let br₀ : Module.Basis (Fin 2) ℂ r₀ := Module.finBasisOfFinrankEq ℂ r₀ hrk_z0
    let w₀ : Qudit 3 := (br₀ 0).val
    let w₁ : Qudit 3 := (br₀ 1).val
    have hex_w2 : ∃ w₂ : Qudit 3, w₂ ∉ r₀ := by
      by_contra hall; push Not at hall
      have htop : LinearMap.range (M z₀).mulVecLin = ⊤ := eq_top_iff.mpr fun x _ => hall x
      rw [htop, finrank_top] at hrk_z0; simp at hrk_z0
    rcases hex_w2 with ⟨w₂, hw₂_nmem⟩
    have hw_li : LinearIndependent ℂ ![w₀, w₁, w₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
      have hg2 : g 2 = 0 := by
        by_contra h2; apply hw₂_nmem
        have heq : w₂ = (-(g 0 / g 2)) • w₀ + (-(g 1 / g 2)) • w₁ := by
          ext i; have hi := congr_fun hg i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
          apply mul_left_cancel₀ h2
          rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
            mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
          linear_combination hi
        rw [heq]; exact r₀.add_mem (r₀.smul_mem _ (br₀ 0).2) (r₀.smul_mem _ (br₀ 1).2)
      rw [hg2, zero_smul, add_zero] at hg
      have hsub : g 0 • br₀ 0 + g 1 • br₀ 1 = 0 := Subtype.ext hg
      have h01 := Fintype.linearIndependent_iff.mp br₀.linearIndependent ![g 0, g 1]
        (by rw [Fin.sum_univ_two]; exact hsub)
      intro i; fin_cases i; exact h01 0; exact h01 1; exact hg2
    let Pinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => ![w₀, w₁, w₂] j i
    have hPinv_unit : IsUnit Pinv.det := by
      rw [isUnit_iff_ne_zero]; intro hd0
      obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      apply hc_ne; funext j
      refine Fintype.linearIndependent_iff.mp hw_li c ?_ j
      ext i
      have hi := congr_fun hc0 i
      simpa [Pinv, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hi
    let P : Matrix (Fin 3) (Fin 3) ℂ := Pinv⁻¹
    have hP_unit : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      have h1 : (P * Pinv).det = 1 := by rw [Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1; exact zero_ne_one h1
    -- Preimages `v₀, v₁` of `w₀, w₁` and basis of `ker (M z₀)` (dim `s - 2`).
    obtain ⟨v₀, hv₀⟩ := (br₀ 0).2
    obtain ⟨v₁, hv₁⟩ := (br₀ 1).2
    let k₀ := LinearMap.ker (M z₀).mulVecLin
    have hk₀_dim : Module.finrank ℂ k₀ = s - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
      have htot : Module.finrank ℂ (Qudit s) = s := Module.finrank_fin_fun ℂ
      rw [htot, hrk_z0] at hrn
      change Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = s - 2
      omega
    let bk₀ : Module.Basis (Fin (s - 2)) ℂ k₀ := Module.finBasisOfFinrankEq ℂ k₀ hk₀_dim
    let qCol (j : Fin s) : Qudit s :=
      if j.val = 0 then v₀
      else if j.val = 1 then v₁
      else (bk₀ ⟨j.val - 2, by omega⟩).val
    have hqCol_li : LinearIndependent ℂ qCol := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hMz := congr_arg (M z₀ *ᵥ ·) hg
      rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hMz
      have hsplit : (∑ j : Fin s, M z₀ *ᵥ (g j • qCol j)) =
          g ⟨0, by omega⟩ • w₀ + g ⟨1, by omega⟩ • w₁ := by
        let i0 : Fin s := ⟨0, by omega⟩
        let i1 : Fin s := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, M z₀ *ᵥ (g j • qCol j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : j.val ≠ 1 := fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e)
          have hj0 : j.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext e)
          rw [Matrix.mulVec_smul]
          have hker : M z₀ *ᵥ qCol j = 0 := by
            simp only [qCol, hj0, hj1, ↓reduceIte]
            exact (bk₀ ⟨j.val - 2, by omega⟩).2
          rw [hker, smul_zero]
        rw [hrest, add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [qCol, i0, i1, ↓reduceIte, Nat.one_ne_zero]
        change g ⟨0, by omega⟩ • ((M z₀).mulVecLin v₀) + g ⟨1, by omega⟩ • ((M z₀).mulVecLin v₁) = _
        rw [hv₀, hv₁]
      rw [hsplit] at hMz
      have hsub : g ⟨0, by omega⟩ • br₀ 0 + g ⟨1, by omega⟩ • br₀ 1 = 0 := Subtype.ext hMz
      have h01 := Fintype.linearIndependent_iff.mp br₀.linearIndependent ![g ⟨0, by omega⟩, g ⟨1, by omega⟩]
        (by rw [Fin.sum_univ_two]; exact hsub)
      have hg0 : g ⟨0, by omega⟩ = 0 := h01 0
      have hg1 : g ⟨1, by omega⟩ = 0 := h01 1
      have hksum : ∑ t : Fin (s - 2), g ⟨t.val + 2, by omega⟩ • bk₀ t = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero, ← hg]
        let i0 : Fin s := ⟨0, by omega⟩
        let i1 : Fin s := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
          hg0, hg1, zero_smul, zero_smul, zero_add, zero_add]
        refine Finset.sum_bij (fun t _ => (⟨t.val + 2, by omega⟩ : Fin s)) ?_ ?_ ?_ ?_
        · intro t _
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; omega,
            fun e => by have := congr_arg Fin.val e; dsimp [i0] at this; omega, Finset.mem_univ _⟩
        · intro t₁ _ t₂ _ e; exact Fin.ext (by have := congr_arg Fin.val e; dsimp at this; omega)
        · intro j hj
          have hj1 : j.val ≠ 1 := fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e)
          have hj0 : j.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext e)
          exact ⟨⟨j.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro t _
          have hne1 : t.val + 2 ≠ 1 := by omega
          simp [qCol, hne1]
      have hkt := Fintype.linearIndependent_iff.mp bk₀.linearIndependent _ hksum
      intro j
      by_cases h0 : j.val = 0
      · exact (show j = ⟨0, by omega⟩ from Fin.ext h0) ▸ hg0
      · by_cases h1 : j.val = 1
        · exact (show j = ⟨1, by omega⟩ from Fin.ext h1) ▸ hg1
        · exact (show j = ⟨(j.val - 2) + 2, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hkt ⟨j.val - 2, by omega⟩
    let Q : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => qCol j i
    have hQ_unit : IsUnit Q.det := by
      rw [isUnit_iff_ne_zero]; intro hd0
      obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      apply hc_ne; funext j
      refine Fintype.linearIndependent_iff.mp hqCol_li c ?_ j
      ext i; have hi := congr_fun hc0 i
      simpa [Q, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hi
    -- Define transformed family `N z := P * M z * Q`.
    let N : Qudit s →ₗ[ℂ] Matrix (Fin 3) (Fin s) ℂ :=
      { toFun := fun z => P * M z * Q
        map_add' := fun z₁ z₂ => by simp [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c z => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
    have hPinv_col : ∀ j : Fin 3, Pinv *ᵥ Pi.single j 1 = ![w₀, w₁, w₂] j := fun j => by
      ext i; simp [Pinv, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hP_w : ∀ j : Fin 3, P *ᵥ ![w₀, w₁, w₂] j = Pi.single j 1 := fun j => by
      rw [← hPinv_col j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mulVec]
    have hQ_col : ∀ j : Fin s, Q *ᵥ Pi.single j 1 = qCol j := fun j => by
      ext i; simp [Q, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hNz0 : ∀ (i : Fin 3) (j : Fin s),
        N z₀ i j = if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1 else 0 := by
      intro i j
      have hcol : N z₀ *ᵥ Pi.single j 1 = P *ᵥ (M z₀ *ᵥ qCol j) := by
        dsimp only [N, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_col j]
      have hij : N z₀ i j = (N z₀ *ᵥ Pi.single j 1) i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hij, hcol]
      by_cases hj0 : j.val = 0
      · simp only [qCol, hj0, ↓reduceIte]
        have h1 : M z₀ *ᵥ v₀ = ![w₀, w₁, w₂] 0 := hv₀
        rw [h1, hP_w 0]; fin_cases i <;> simp
      · by_cases hj1 : j.val = 1
        · simp only [qCol, hj1, Nat.one_ne_zero, ↓reduceIte]
          have h1 : M z₀ *ᵥ v₁ = ![w₀, w₁, w₂] 1 := hv₁
          rw [h1, hP_w 1]; fin_cases i <;> simp
        · have hj0' : j.val ≠ 0 := hj0
          have hj1' : j.val ≠ 1 := hj1
          simp only [qCol, hj0', hj1', ↓reduceIte]
          have hker : M z₀ *ᵥ (bk₀ ⟨j.val - 2, by omega⟩).val = 0 := (bk₀ ⟨j.val - 2, by omega⟩).2
          rw [hker, Matrix.mulVec_zero, Pi.zero_apply]; simp
    have hN_rk : ∀ z : Qudit s, Module.finrank ℂ (LinearMap.range (N z).mulVecLin) ≤ 2 := by
      intro z
      have hcomp : (N z).mulVecLin = P.mulVecLin.comp ((M z).mulVecLin.comp Q.mulVecLin) := by
        apply LinearMap.ext; intro v
        simp [N, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hcomp, LinearMap.range_comp]
      calc Module.finrank ℂ ((LinearMap.range ((M z).mulVecLin.comp Q.mulVecLin)).map P.mulVecLin)
          ≤ Module.finrank ℂ (LinearMap.range ((M z).mulVecLin.comp Q.mulVecLin)) := Submodule.finrank_map_le _ _
        _ ≤ Module.finrank ℂ (LinearMap.range (M z).mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
        _ ≤ 2 := hrk z
    have hN_no_right : ∀ v : Qudit s, (∀ z : Qudit s, N z *ᵥ v = 0) → v = 0 := by
      intro v hv
      have hQv : Q *ᵥ v = 0 := by
        refine hno_right (Q *ᵥ v) fun z => ?_
        have h1 := hv z
        dsimp only [N, LinearMap.coe_mk, AddHom.coe_mk] at h1
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
        have h2 := congr_arg (Pinv *ᵥ ·) h1
        rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPinv_unit,
          Matrix.one_mulVec] at h2
      have h3 := congr_arg (Q⁻¹ *ᵥ ·) hQv
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit,
        Matrix.one_mulVec] at h3
    have hN_no_left : ∀ u : Qudit 3, (∀ z : Qudit s, (N z)ᵀ *ᵥ u = 0) → u = 0 := by
      intro u hu
      have hPu : Pᵀ *ᵥ u = 0 := by
        refine hno_left (Pᵀ *ᵥ u) fun z => ?_
        have h1 := hu z
        dsimp only [N, LinearMap.coe_mk, AddHom.coe_mk] at h1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
        have hQTu : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
        have h2 := congr_arg ((Qᵀ)⁻¹ *ᵥ ·) h1
        rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQTu,
          Matrix.one_mulVec] at h2
      have hPTu : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
      have h3 := congr_arg ((Pᵀ)⁻¹ *ᵥ ·) hPu
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPTu,
        Matrix.one_mulVec] at h3
    let i0s : Fin s := ⟨0, by omega⟩
    let i1s : Fin s := ⟨1, by omega⟩
    let c0Lin : Qudit s →ₗ[ℂ] ℂ :=
      { toFun := fun z => N z 2 ⟨0, by omega⟩
        map_add' := fun a b => by simp only [map_add, Matrix.add_apply]
        map_smul' := fun c a => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
    let c1Lin : Qudit s →ₗ[ℂ] ℂ :=
      { toFun := fun z => N z 2 ⟨1, by omega⟩
        map_add' := fun a b => by simp only [map_add, Matrix.add_apply]
        map_smul' := fun c a => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
    by_cases hcli : LinearIndependent ℂ ![c0Lin, c1Lin]
    · -- **Subcase 1b**: `c0Lin, c1Lin` linearly independent → columns `2, 3` proportional → common right kernel!
      exfalso
      let evalC : Qudit s →ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun z => ![c0Lin z, c1Lin z]
          map_add' := fun a b => by ext i; fin_cases i <;> simp
          map_smul' := fun c a => by ext i; fin_cases i <;> simp }
      have heval_surj : Function.Surjective evalC := by
        rw [← LinearMap.range_eq_top]
        by_contra hne
        have hlt : Module.finrank ℂ (LinearMap.range evalC) < 2 := by
          have hle : Module.finrank ℂ (LinearMap.range evalC) ≤ 2 :=
            (Submodule.finrank_le _).trans (by simp)
          have hne2 : Module.finrank ℂ (LinearMap.range evalC) ≠ 2 := fun h2 =>
            hne (Submodule.eq_top_of_finrank_eq (by rw [h2]; simp))
          omega
        have hex_not : ∃ v : Fin 2 → ℂ, v ∉ LinearMap.range evalC := by
          by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun v _ => hall v)
        rcases hex_not with ⟨v, hv⟩
        obtain ⟨γ, hγ_r, hγ_v⟩ := exists_functional_vanishing_on' (LinearMap.range evalC) hv
        let a0 := γ (Pi.single 0 1)
        let a1 := γ (Pi.single 1 1)
        have hdep : a0 • c0Lin + a1 • c1Lin = 0 := by
          apply LinearMap.ext; intro z
          have h0 := hγ_r (evalC z) ⟨z, rfl⟩
          rw [linearMap_apply_eq_sum' γ (evalC z), Fin.sum_univ_two] at h0
          simpa [a0, a1, evalC, mul_comm] using h0
        have hz := Fintype.linearIndependent_iff.mp hcli ![a0, a1] (by rw [Fin.sum_univ_two]; exact hdep)
        apply hγ_v; rw [linearMap_apply_eq_sum' γ v, Fin.sum_univ_two]
        have hz0 : a0 = 0 := hz 0
        have hz1 : a1 = 0 := hz 1
        simp [a0, a1] at hz0 hz1
        simp [hz0, hz1]
      obtain ⟨z₁, hz₁⟩ := heval_surj ![1, 0]
      obtain ⟨z₂, hz₂⟩ := heval_surj ![0, 1]
      have hz₁_0 : N z₁ 2 i0s = 1 := congr_fun hz₁ 0
      have hz₁_1 : N z₁ 2 i1s = 0 := congr_fun hz₁ 1
      have hz₂_0 : N z₂ 2 i0s = 0 := congr_fun hz₂ 0
      have hz₂_1 : N z₂ 2 i1s = 1 := congr_fun hz₂ 1
      have hcol_prop : ∀ (j : Fin s), 2 ≤ j.val →
          ∀ z : Qudit s, N z 0 j = N z₂ 0 j * c1Lin z ∧ N z 1 j = -(N z₂ 0 j * c0Lin z) ∧ N z 2 j = 0 := by
        intro j hj2
        let μ := N z₂ 0 j
        have hq : ∀ z : Qudit s, N z 0 j * N z 2 i0s + N z 1 j * N z 2 i1s = 0 :=
          fun z => (mat3_rk2_poly_identities hs z₀ N hN_rk hNz0 z j hj2).2.1
        have h10 : N z₁ 0 j = 0 := by have h := hq z₁; rw [hz₁_0, hz₁_1] at h; linear_combination h
        have h21 : N z₂ 1 j = 0 := by have h := hq z₂; rw [hz₂_0, hz₂_1] at h; linear_combination h
        have h11 : N z₁ 1 j = -μ := by
          have h := hq (z₁ + z₂)
          simp only [map_add, Matrix.add_apply, hz₁_0, hz₁_1, hz₂_0, hz₂_1, h10, h21,
            add_zero, zero_add, mul_one] at h
          linear_combination h
        intro z
        let u : Qudit s := z - c0Lin z • z₁ - c1Lin z • z₂
        have hu0 : N u 2 i0s = 0 := by
          simp [u, map_sub, map_smul, hz₁_0, hz₂_0, c0Lin, i0s]
        have hu1 : N u 2 i1s = 0 := by
          simp [u, map_sub, map_smul, hz₁_1, hz₂_1, c1Lin, i1s]
        have hNu0 : N u 0 j = 0 := by
          have h := hq (z₁ + u)
          simp only [map_add, Matrix.add_apply, hz₁_0, hz₁_1, hu0, hu1, h10, add_zero, zero_add,
            mul_one, mul_zero] at h
          exact h
        have hNu1 : N u 1 j = 0 := by
          have h := hq (z₂ + u)
          simp only [map_add, Matrix.add_apply, hz₂_0, hz₂_1, hu0, hu1, h21, add_zero, zero_add,
            mul_one, mul_zero] at h
          exact h
        have hz_eq : z = u + c0Lin z • z₁ + c1Lin z • z₂ := by dsimp [u]; abel
        refine ⟨?_, ?_, (mat3_rk2_poly_identities hs z₀ N hN_rk hNz0 z j hj2).1⟩
        · conv_lhs => rw [hz_eq]
          simp [map_add, map_smul, hNu0, h10]; ring
        · conv_lhs => rw [hz_eq]
          simp [map_add, map_smul, hNu1, h21, h11, μ]; ring
      let j₂ : Fin s := ⟨2, by omega⟩
      let j₃ : Fin s := ⟨3, by omega⟩
      have hj23 : j₂ ≠ j₃ := by intro e; have := congr_arg Fin.val e; simp [j₂, j₃] at this
      let μ₂ := N z₂ 0 j₂
      let μ₃ := N z₂ 0 j₃
      let v : Qudit s := if μ₂ = 0 then Pi.single j₂ 1 else μ₃ • Pi.single j₂ 1 - μ₂ • Pi.single j₃ 1
      have hv_ne : v ≠ 0 := by
        by_cases hμ : μ₂ = 0
        · intro h0; have := congr_fun h0 j₂; simp [v, hμ] at this
        · intro h0; have := congr_fun h0 j₃; simp [v, hμ, hj23.symm] at this
      apply hv_ne
      refine hN_no_right v fun z => ?_
      have h2 := hcol_prop j₂ (by dsimp [j₂]; omega) z
      have h3 := hcol_prop j₃ (by dsimp [j₃]; omega) z
      by_cases hμ : μ₂ = 0
      · ext i
        simp only [v, hμ, ↓reduceIte, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, Pi.zero_apply]
        fin_cases i <;> dsimp only
        · change N z 0 j₂ = 0; rw [h2.1, show N z₂ 0 j₂ = 0 from hμ, zero_mul]
        · change N z 1 j₂ = 0; rw [h2.2.1, show N z₂ 0 j₂ = 0 from hμ, zero_mul, neg_zero]
        · exact h2.2.2
      · have hv_eq : v = μ₃ • Pi.single j₂ (1 : ℂ) - μ₂ • Pi.single j₃ (1 : ℂ) := by
          simp only [v, hμ, ↓reduceIte]
        rw [hv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        fin_cases i <;> dsimp only
        · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h2.1, h3.1]; dsimp [μ₂, μ₃]; ring
        · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h2.2.1, h3.2.1]; dsimp [μ₂, μ₃]; ring
        · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h2.2.2, h3.2.2]; ring
    · -- **Subcase 1a**: `c0Lin, c1Lin` linearly dependent → delegate to `mat3_rk2_subcase1a` and pull back!
      rw [Fintype.linearIndependent_iff] at hcli; push Not at hcli
      rcases hcli with ⟨g, hg_sum, k₀_idx, hk₀_ne⟩
      rw [Fin.sum_univ_two] at hg_sum
      have hαβ_ne : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
        fin_cases k₀_idx; exact Or.inl hk₀_ne; exact Or.inr hk₀_ne
      have hdep : ∀ z : Qudit s, g 0 * N z 2 ⟨0, by omega⟩ + g 1 * N z 2 ⟨1, by omega⟩ = 0 := fun z => by
        simpa [c0Lin, c1Lin] using LinearMap.congr_fun hg_sum z
      obtain ⟨HN, hHN_dim, wN, hHN_prop⟩ :=
        mat3_rk2_subcase1a hs N z₀ hN_rk hNz0 hN_no_left hN_no_right (g 0) (g 1) hαβ_ne hdep
      let eQ : Qudit s ≃ₗ[ℂ] Qudit s :=
        { toFun := fun y => Q *ᵥ y
          invFun := fun u => Q⁻¹ *ᵥ u
          left_inv := fun y => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit]
          right_inv := fun u => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_unit]
          map_add' := fun a b => Matrix.mulVec_add Q a b
          map_smul' := fun c a => Matrix.mulVec_smul Q c a }
      refine ⟨HN.map eQ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hHN_dim], Pinv *ᵥ wN, fun z u hu => ?_⟩
      rcases hu with ⟨y, hy, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hHN_prop z y hy)
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      have hback : M z *ᵥ (Q *ᵥ y) = Pinv *ᵥ (N z *ᵥ y) := by
        dsimp only [N, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Matrix.mulVec_mulVec]
        congr 1
        calc M z * Q = 1 * (M z * Q) := (Matrix.one_mul _).symm
          _ = (Pinv * P) * (M z * Q) := by rw [Matrix.mul_nonsing_inv _ hPinv_unit]
          _ = Pinv * (P * M z * Q) := by simp [Matrix.mul_assoc]
      change c • (Pinv *ᵥ wN) = M z *ᵥ (Q *ᵥ y)
      rw [hback, ← hc, Matrix.mulVec_smul]

/-- **Arbitrary-`d` Compression-Pair Theorem (`dim K = 3`, `s ≥ 3`)**:
    If `dim (QuadAlg (rowSpaceQ h) 2) = 3` and BOTH left and right multiplication are `(1, 1)`-compression
    spaces on hyperplanes `U, U' ≤ Qudit s` (`finrank U = finrank U' = s - 1`), then either
    `∃ v ≠ 0, v ⊗ v ∈ opKerQ h`, or `dim (QuadAlg (rowSpaceQ h) 3) ≤ 1`! -/
private lemma compression_pair_all_d_ff_or_small {s : ℕ} (hs : 3 ≤ s) (h : TwoQuditOp s)
    (hdim2 : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 2) = 3)
    (U U' : Submodule ℂ (Qudit s))
    (hdimU : Module.finrank ℂ U = s - 1) (hdimU' : Module.finrank ℂ U' = s - 1)
    (w w' : QuadAlg (rowSpaceQ h) 2)
    (hL_comp : ∀ z : Qudit s, ∀ u ∈ U, algMul11 (rowSpaceQ h) z u ∈ Submodule.span ℂ {w})
    (hR_comp : ∀ u' ∈ U', ∀ z : Qudit s, algMul11 (rowSpaceQ h) u' z ∈ Submodule.span ℂ {w'}) :
    (∃ v : Qudit s, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h) ∨
    Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) ≤ 1 := by
  classical
  let R := rowSpaceQ h
  change Module.finrank ℂ (QuadAlg R 2) = 3 at hdim2
  change ∀ z : Qudit s, ∀ u ∈ U, algMul11 R z u ∈ Submodule.span ℂ {w} at hL_comp
  change ∀ u' ∈ U', ∀ z : Qudit s, algMul11 R u' z ∈ Submodule.span ℂ {w'} at hR_comp
  have hrank1_dual : ∀ (f : Qudit s →ₗ[ℂ] ℂ) (η : QuadAlg R 2 →ₗ[ℂ] ℂ),
      f ≠ 0 → (∀ x y : Qudit s, η (algMul11 R x y) = f x * f y) →
      ∃ v : Qudit s, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h := by
    intro f η hf_ne hη
    let v : Qudit s := fun a => f (Pi.single a 1)
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hf_ne; apply LinearMap.ext; intro x
      rw [linearMap_apply_eq_sum' f x]
      exact Finset.sum_eq_zero fun a _ => by rw [show f (Pi.single a 1) = 0 from congr_fun hv0 a, zero_mul]
    refine ⟨v, hv_ne, ?_⟩
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    have h0 := congr_arg η (algMul11_rel_eq_zero (hd := by omega) R hr)
    rw [map_sum, map_zero] at h0
    simp only [map_smul, smul_eq_mul, hη] at h0
    exact h0
  have hA2_span : ∀ (M : Submodule ℂ (QuadAlg R 2)),
      (∀ x y : Qudit s, algMul11 R x y ∈ M) → M = ⊤ := by
    intro M hM; rw [eq_top_iff]; intro q _
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) q
    have hφ_exp : φ = ∑ p : Fin s × Fin s,
        φ ![p.1, p.2] • (fun t : Fin 2 → Fin s =>
          (Pi.single p.1 (1 : ℂ) : Qudit s) (t 0) * (Pi.single p.2 (1 : ℂ) : Qudit s) (t 1)) := by
      ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (t 0, t 1)]
      · have ht : ![t 0, t 1] = t := by funext i; fin_cases i <;> rfl
        simp [ht]
      · intro ⟨a, b⟩ _ hne
        by_cases ha : t 0 = a
        · have hb : t 1 ≠ b := fun e => hne (Prod.ext ha.symm e.symm)
          simp [ha, hb]
        · simp [Pi.single_apply, ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hφ_exp, map_sum]
    exact Submodule.sum_mem _ fun ⟨a, b⟩ _ => by
      rw [map_smul]; exact M.smul_mem _ (hM (Pi.single a 1) (Pi.single b 1))
  have hhyper_decomp : ∀ (H : Submodule ℂ (Qudit s)), Module.finrank ℂ H = s - 1 →
      ∀ {v : Qudit s}, v ∉ H → ∀ x : Qudit s, ∃ u ∈ H, ∃ c : ℂ, x = u + c • v := by
    intro H hdimH v hv
    have htop : H ⊔ Submodule.span ℂ {v} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hlt : Module.finrank ℂ H < Module.finrank ℂ ↥(H ⊔ Submodule.span ℂ {v}) :=
        Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne le_sup_left (fun heq => hv (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))))
      have hle : Module.finrank ℂ ↥(H ⊔ Submodule.span ℂ {v}) ≤ s :=
        (Submodule.finrank_le _).trans (by simp [Qudit])
      have htot : Module.finrank ℂ (Qudit s) = s := by simp [Qudit]
      rw [htot]; omega
    intro x
    have hx : x ∈ H ⊔ Submodule.span ℂ {v} := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
    exact ⟨u, hu, c, rfl⟩
  by_cases hUU : ∃ u' ∈ U', ∃ u ∈ U, algMul11 R u' u ≠ 0
  · -- **Subcase (a)**: `U' · U ≠ 0` → `span {w} = span {w'}` → `dim A_2 ≤ 2`, contradiction!
    exfalso
    rcases hUU with ⟨u'₀, hu'₀, u₀, hu₀, hne⟩
    let q₀ := algMul11 R u'₀ u₀
    have hq₀_w : q₀ ∈ Submodule.span ℂ {w} := hL_comp u'₀ u₀ hu₀
    have hq₀_w' : q₀ ∈ Submodule.span ℂ {w'} := hR_comp u'₀ hu'₀ u₀
    have hsp_w : Submodule.span ℂ {w} ≤ Submodule.span ℂ {q₀} := by
      rw [Submodule.mem_span_singleton] at hq₀_w; rcases hq₀_w with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hne hc.symm
      rw [Submodule.span_le]; rintro _ rfl
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    have hsp_w' : Submodule.span ℂ {w'} ≤ Submodule.span ℂ {q₀} := by
      rw [Submodule.mem_span_singleton] at hq₀_w'; rcases hq₀_w' with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hne hc.symm
      rw [Submodule.span_le]; rintro _ rfl
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    have hex_v : ∃ v : Qudit s, v ∉ U := by
      by_contra hall; push Not at hall
      have htop : U = ⊤ := eq_top_iff.mpr fun x _ => hall x
      rw [htop, finrank_top] at hdimU; simp [Qudit] at hdimU; omega
    have hex_v' : ∃ v' : Qudit s, v' ∉ U' := by
      by_contra hall; push Not at hall
      have htop : U' = ⊤ := eq_top_iff.mpr fun x _ => hall x
      rw [htop, finrank_top] at hdimU'; simp [Qudit] at hdimU'; omega
    rcases hex_v with ⟨v, hv⟩; rcases hex_v' with ⟨v', hv'⟩
    let M2 : Submodule ℂ (QuadAlg R 2) := Submodule.span ℂ {q₀, algMul11 R v' v}
    have hM2_top : M2 = ⊤ := hA2_span M2 fun x y => by
      obtain ⟨u', hu', a, rfl⟩ := hhyper_decomp U' hdimU' hv' x
      obtain ⟨u, hu, b, rfl⟩ := hhyper_decomp U hdimU hv y
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      have h1 : algMul11 R u' u ∈ M2 := Submodule.span_mono (by simp) (hsp_w (hL_comp u' u hu))
      have h2 : algMul11 R u' v ∈ M2 := Submodule.span_mono (by simp) (hsp_w' (hR_comp u' hu' v))
      have h3 : algMul11 R v' u ∈ M2 := Submodule.span_mono (by simp) (hsp_w (hL_comp v' u hu))
      have h4 : algMul11 R v' v ∈ M2 := Submodule.subset_span (by simp)
      exact M2.add_mem (M2.add_mem h1 (M2.smul_mem _ h3))
        (M2.smul_mem _ (M2.add_mem h2 (M2.smul_mem _ h4)))
    have hdim_le2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
      calc Module.finrank ℂ (QuadAlg R 2)
          = Module.finrank ℂ M2 := by rw [hM2_top, finrank_top]
        _ ≤ ({q₀, algMul11 R v' v} : Finset (QuadAlg R 2)).card := by
            simpa using finrank_span_le_card ({q₀, algMul11 R v' v} : Set (QuadAlg R 2))
        _ ≤ 2 := Finset.card_le_two
    omega
  · push Not at hUU
    -- Now `∀ u' ∈ U', ∀ u ∈ U, algMul11 R u' u = 0`!
    by_cases hUeq : U = U'
    · -- **Subcase (b1)**: `U = U'` → rank-1 dual functional → `v ⊗ v ∈ opKerQ h`!
      left; subst hUeq
      have hex_v : ∃ v : Qudit s, v ∉ U := by
        by_contra hall; push Not at hall
        have htop : U = ⊤ := eq_top_iff.mpr fun x _ => hall x
        rw [htop, finrank_top] at hdimU; simp [Qudit] at hdimU; omega
      rcases hex_v with ⟨v, hv⟩
      obtain ⟨f, hf_U, hf_v⟩ := exists_functional_vanishing_on' U hv
      let f1 : Qudit s →ₗ[ℂ] ℂ := (f v)⁻¹ • f
      have hf1_v : f1 v = 1 := by simp [f1, inv_mul_cancel₀ hf_v]
      have hf1_U : ∀ u ∈ U, f1 u = 0 := fun u hu => by simp [f1, hf_U u hu]
      have hf1_ne : f1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hf1_v, h0]; rfl)
      have hdecomp : ∀ x : Qudit s, x - f1 x • v ∈ U := fun x => by
        obtain ⟨u, hu, c, rfl⟩ := hhyper_decomp U hdimU hv x
        have hfx : f1 (u + c • v) = c := by rw [map_add, map_smul, hf1_U u hu, hf1_v]; simp
        rw [hfx]; simpa using hu
      let Sww : Submodule ℂ (QuadAlg R 2) := Submodule.span ℂ {w, w'}
      have hvv_nmem : algMul11 R v v ∉ Sww := by
        intro hmem
        have htop : Sww = ⊤ := hA2_span Sww fun x y => by
          have hx : x = (x - f1 x • v) + f1 x • v := by abel
          have hy : y = (y - f1 y • v) + f1 y • v := by abel
          rw [hx, hy]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
          have h1 : algMul11 R (x - f1 x • v) (y - f1 y • v) = 0 := hUU _ (hdecomp x) _ (hdecomp y)
          have h2 : algMul11 R (x - f1 x • v) v ∈ Sww :=
            Submodule.span_mono (by simp) (hR_comp _ (hdecomp x) v)
          have h3 : algMul11 R v (y - f1 y • v) ∈ Sww :=
            Submodule.span_mono (by simp) (hL_comp v _ (hdecomp y))
          rw [h1, zero_add]
          exact Sww.add_mem (Sww.smul_mem _ h3) (Sww.smul_mem _ (Sww.add_mem h2 (Sww.smul_mem _ hmem)))
        have hle2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
          calc Module.finrank ℂ (QuadAlg R 2)
              = Module.finrank ℂ Sww := by rw [htop, finrank_top]
            _ ≤ ({w, w'} : Finset (QuadAlg R 2)).card := by
                simpa using finrank_span_le_card ({w, w'} : Set (QuadAlg R 2))
            _ ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨η0, hη0_S, hη0_vv⟩ := exists_functional_vanishing_on' Sww hvv_nmem
      let η : QuadAlg R 2 →ₗ[ℂ] ℂ := (η0 (algMul11 R v v))⁻¹ • η0
      have hη_S : ∀ q ∈ Sww, η q = 0 := fun q hq => by simp [η, hη0_S q hq]
      have hη_vv : η (algMul11 R v v) = 1 := by simp [η, inv_mul_cancel₀ hη0_vv]
      refine hrank1_dual f1 η hf1_ne fun x y => ?_
      have hx : x = (x - f1 x • v) + f1 x • v := by abel
      have hy : y = (y - f1 y • v) + f1 y • v := by abel
      conv_lhs => rw [hx, hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      have h1 : algMul11 R (x - f1 x • v) (y - f1 y • v) = 0 := hUU _ (hdecomp x) _ (hdecomp y)
      have h2 : η (algMul11 R (x - f1 x • v) v) = 0 :=
        hη_S _ (Submodule.span_mono (by simp) (hR_comp _ (hdecomp x) v))
      have h3 : η (algMul11 R v (y - f1 y • v)) = 0 :=
        hη_S _ (Submodule.span_mono (by simp) (hL_comp v _ (hdecomp y)))
      rw [h1, map_zero, zero_add, h2, h3, hη_vv]; ring
    · -- **Subcase (b2)**: `U ≠ U'`! Write `ℂ^s = ℂ e₀ ⊕ W ⊕ ℂ e₂` with `W = U ⊓ U'`, `e₀ ∈ U' \ U`, `e₂ ∈ U \ U'`!
      let W : Submodule ℂ (Qudit s) := U ⊓ U'
      have hex_e0 : ∃ e₀ ∈ U', e₀ ∉ U := by
        by_contra hall; push Not at hall
        exact hUeq (Submodule.eq_of_le_of_finrank_le hall (by omega)).symm
      have hex_e2 : ∃ e₂ ∈ U, e₂ ∉ U' := by
        by_contra hall; push Not at hall
        exact hUeq (Submodule.eq_of_le_of_finrank_le hall (by omega))
      rcases hex_e0 with ⟨e₀, he₀_U', he₀_nU⟩
      rcases hex_e2 with ⟨e₂, he₂_U, he₂_nU'⟩
      obtain ⟨f₀_raw, hf₀_U, hf₀_e0⟩ := exists_functional_vanishing_on' U he₀_nU
      obtain ⟨f₂_raw, hf₂_U', hf₂_e2⟩ := exists_functional_vanishing_on' U' he₂_nU'
      let f₀ : Qudit s →ₗ[ℂ] ℂ := (f₀_raw e₀)⁻¹ • f₀_raw
      let f₂ : Qudit s →ₗ[ℂ] ℂ := (f₂_raw e₂)⁻¹ • f₂_raw
      have hf₀_e0_1 : f₀ e₀ = 1 := by simp [f₀, inv_mul_cancel₀ hf₀_e0]
      have hf₀_U_0 : ∀ u ∈ U, f₀ u = 0 := fun u hu => by simp [f₀, hf₀_U u hu]
      have hf₂_e2_1 : f₂ e₂ = 1 := by simp [f₂, inv_mul_cancel₀ hf₂_e2]
      have hf₂_U'_0 : ∀ u ∈ U', f₂ u = 0 := fun u hu => by simp [f₂, hf₂_U' u hu]
      -- Every `x : Qudit s` decomposes as `f₀ x • e₀ + w_x + f₂ x • e₂` with `w_x ∈ W = U ⊓ U'`!
      have hdecomp_all : ∀ x : Qudit s, x - f₀ x • e₀ - f₂ x • e₂ ∈ W := by
        intro x
        constructor
        · obtain ⟨u, hu, c, rfl⟩ := hhyper_decomp U hdimU he₀_nU x
          have hfx : f₀ (u + c • e₀) = c := by rw [map_add, map_smul, hf₀_U_0 u hu, hf₀_e0_1]; simp
          rw [hfx]
          have heq : u + c • e₀ - c • e₀ - f₂ (u + c • e₀) • e₂ = u - f₂ (u + c • e₀) • e₂ := by abel
          rw [heq]; exact U.sub_mem hu (U.smul_mem _ he₂_U)
        · obtain ⟨u', hu', c, rfl⟩ := hhyper_decomp U' hdimU' he₂_nU' x
          have hfx : f₂ (u' + c • e₂) = c := by rw [map_add, map_smul, hf₂_U'_0 u' hu', hf₂_e2_1]; simp
          rw [hfx]
          have heq : u' + c • e₂ - f₀ (u' + c • e₂) • e₀ - c • e₂ = u' - f₀ (u' + c • e₂) • e₀ := by abel
          rw [heq]; exact U'.sub_mem hu' (U'.smul_mem _ he₀_U')
      -- Span `{w', w, e₂ · e₀} = ⊤` in `QuadAlg R 2` (dim 3), hence a BASIS!
      have hmul_expand : ∀ (u₁ u₂ v₁ v₂ : Qudit s) (c₁ c₂ : ℂ),
          algMul11 R (u₁ + c₁ • u₂) (c₂ • v₁ + v₂) =
            c₂ • algMul11 R u₁ v₁ + algMul11 R u₁ v₂ +
            c₁ • (c₂ • algMul11 R u₂ v₁ + algMul11 R u₂ v₂) := fun u₁ u₂ v₁ v₂ c₁ c₂ => by
        rw [map_add (algMul11 R), LinearMap.add_apply, map_smul (algMul11 R), LinearMap.smul_apply]
        rw [map_add (algMul11 R u₁), map_smul (algMul11 R u₁), map_add (algMul11 R u₂), map_smul (algMul11 R u₂)]
      have hspan3 : Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) = ⊤ := by
        refine hA2_span _ fun x y => ?_
        let wx := x - f₀ x • e₀ - f₂ x • e₂
        let wy := y - f₀ y • e₀ - f₂ y • e₂
        have hwx : wx ∈ W := hdecomp_all x
        have hwy : wy ∈ W := hdecomp_all y
        have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
        have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
        have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwx.2
        have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
        have h1 : algMul11 R (f₀ x • e₀ + wx) (wy + f₂ y • e₂) = 0 := hUU _ hxU' _ hyU
        have h2 : algMul11 R (f₀ x • e₀ + wx) e₀ ∈ Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) :=
          Submodule.span_mono (by rintro _ rfl; exact ⟨0, rfl⟩) (hR_comp _ hxU' e₀)
        have h3 : algMul11 R e₂ (wy + f₂ y • e₂) ∈ Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) :=
          Submodule.span_mono (by rintro _ rfl; exact ⟨1, rfl⟩) (hL_comp e₂ _ hyU)
        have h4 : algMul11 R e₂ e₀ ∈ Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) :=
          Submodule.subset_span ⟨2, rfl⟩
        rw [hx, hy, hmul_expand, h1, add_zero]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ h2)
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h4) h3))
      have hli3 : LinearIndependent ℂ ![w', w, algMul11 R e₂ e₀] :=
        linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan3]) (by rw [hdim2]; simp)
      let bA : Module.Basis (Fin 3) ℂ (QuadAlg R 2) :=
        basisOfLinearIndependentOfCardEqFinrank hli3 (by rw [hdim2]; simp)
      obtain ⟨α₀, hα₀⟩ := Submodule.mem_span_singleton.mp (hR_comp e₀ he₀_U' e₀)
      obtain ⟨β₂, hβ₂⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ e₂ he₂_U)
      by_cases hWe0 : ∀ u ∈ W, algMul11 R u e₀ = 0
      · -- `W · e₀ = 0`: ONLY `e₀ · e₀ = α₀ • w'` hits `w'` → `v ⊗ v ∈ opKerQ h`!
        left
        have hα0_ne : α₀ ≠ 0 := by
          intro h0
          have htop2 : Submodule.span ℂ {w, algMul11 R e₂ e₀} = ⊤ := hA2_span _ fun x y => by
            let wx := x - f₀ x • e₀ - f₂ x • e₂
            let wy := y - f₀ y • e₀ - f₂ y • e₂
            have hwx : wx ∈ W := hdecomp_all x
            have hwy : wy ∈ W := hdecomp_all y
            have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
            have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
            have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwx.2
            have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
            have h1 : algMul11 R (f₀ x • e₀ + wx) (wy + f₂ y • e₂) = 0 := hUU _ hxU' _ hyU
            have h2 : algMul11 R (f₀ x • e₀ + wx) e₀ = 0 := by
              rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hWe0 wx hwx, ← hα₀, h0, zero_smul, smul_zero, add_zero]
            have h3 : algMul11 R e₂ (wy + f₂ y • e₂) ∈ Submodule.span ℂ {w, algMul11 R e₂ e₀} :=
              Submodule.span_mono (by simp) (hL_comp e₂ _ hyU)
            have h4 : algMul11 R e₂ e₀ ∈ Submodule.span ℂ {w, algMul11 R e₂ e₀} := Submodule.subset_span (by simp)
            rw [hx, hy, hmul_expand, h1, h2, smul_zero, add_zero, zero_add]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h4) h3)
          have hle2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
            calc Module.finrank ℂ (QuadAlg R 2)
                = Module.finrank ℂ (Submodule.span ℂ {w, algMul11 R e₂ e₀}) := by rw [htop2, finrank_top]
              _ ≤ ({w, algMul11 R e₂ e₀} : Finset (QuadAlg R 2)).card := by
                  simpa using finrank_span_le_card ({w, algMul11 R e₂ e₀} : Set (QuadAlg R 2))
              _ ≤ 2 := Finset.card_le_two
          omega
        let η : QuadAlg R 2 →ₗ[ℂ] ℂ := α₀⁻¹ • bA.coord 0
        have hf0_ne : f₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← hf₀_e0_1, h0]; rfl)
        have hη_w' : η w' = α₀⁻¹ := by
          have hw' : w' = bA 0 := by simp [bA]
          rw [hw']; simp [η]
        have hη_w : η w = 0 := by
          have hw : w = bA 1 := by simp [bA]
          rw [hw]; simp [η]
        have hη_20 : η (algMul11 R e₂ e₀) = 0 := by
          have h20 : algMul11 R e₂ e₀ = bA 2 := by simp [bA]
          rw [h20]; simp [η]
        refine hrank1_dual f₀ η hf0_ne fun x y => ?_
        let wx := x - f₀ x • e₀ - f₂ x • e₂
        let wy := y - f₀ y • e₀ - f₂ y • e₂
        have hwx : wx ∈ W := hdecomp_all x
        have hwy : wy ∈ W := hdecomp_all y
        have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
        have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
        have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwx.2
        have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
        have h1 : algMul11 R (f₀ x • e₀ + wx) (wy + f₂ y • e₂) = 0 := hUU _ hxU' _ hyU
        have h3 : η (algMul11 R e₂ (wy + f₂ y • e₂)) = 0 := by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ _ hyU)
          rw [← hc, map_smul, hη_w, smul_zero]
        have hmul : algMul11 R x y = (f₀ x * f₀ y * α₀) • w' +
            f₂ x • (f₀ y • algMul11 R e₂ e₀ + algMul11 R e₂ (wy + f₂ y • e₂)) := by
          conv_lhs => rw [hx, hy]
          rw [hmul_expand, h1, add_zero]
          have h0 : algMul11 R (f₀ x • e₀ + wx) e₀ = (f₀ x * α₀) • w' := by
            rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hWe0 wx hwx, add_zero, ← hα₀, smul_smul]
          rw [h0, smul_smul]; congr 2; ring
        rw [hmul, map_add, map_smul, map_smul, map_add, map_smul, hη_w', hη_20, h3]
        simp only [smul_eq_mul, mul_zero, add_zero]
        have : α₀ * α₀⁻¹ = 1 := mul_inv_cancel₀ hα0_ne
        linear_combination (f₀ x * f₀ y) * this
      · by_cases he2W : ∀ u ∈ W, algMul11 R e₂ u = 0
        · -- `e₂ · W = 0`: ONLY `e₂ · e₂ = β₂ • w` hits `w` → `v ⊗ v ∈ opKerQ h`!
          left
          have hβ2_ne : β₂ ≠ 0 := by
            intro h0
            have htop2 : Submodule.span ℂ {w', algMul11 R e₂ e₀} = ⊤ := hA2_span _ fun x y => by
              let wx := x - f₀ x • e₀ - f₂ x • e₂
              let wy := y - f₀ y • e₀ - f₂ y • e₂
              have hwx : wx ∈ W := hdecomp_all x
              have hwy : wy ∈ W := hdecomp_all y
              have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
              have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
              have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwx.2
              have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
              have h1 : algMul11 R (f₀ x • e₀ + wx) (wy + f₂ y • e₂) = 0 := hUU _ hxU' _ hyU
              have h2 : algMul11 R (f₀ x • e₀ + wx) e₀ ∈ Submodule.span ℂ {w', algMul11 R e₂ e₀} :=
                Submodule.span_mono (by simp) (hR_comp _ hxU' e₀)
              have h3 : algMul11 R e₂ (wy + f₂ y • e₂) = 0 := by
                rw [map_add, map_smul, he2W wy hwy, ← hβ₂, h0, zero_smul, smul_zero, add_zero]
              have h4 : algMul11 R e₂ e₀ ∈ Submodule.span ℂ {w', algMul11 R e₂ e₀} := Submodule.subset_span (by simp)
              rw [hx, hy, hmul_expand, h1, h3, add_zero, add_zero]
              exact Submodule.add_mem _ (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h4))
            have hle2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
              calc Module.finrank ℂ (QuadAlg R 2)
                  = Module.finrank ℂ (Submodule.span ℂ {w', algMul11 R e₂ e₀}) := by rw [htop2, finrank_top]
                _ ≤ ({w', algMul11 R e₂ e₀} : Finset (QuadAlg R 2)).card := by
                    simpa using finrank_span_le_card ({w', algMul11 R e₂ e₀} : Set (QuadAlg R 2))
                _ ≤ 2 := Finset.card_le_two
            omega
          let η : QuadAlg R 2 →ₗ[ℂ] ℂ := β₂⁻¹ • bA.coord 1
          have hf2_ne : f₂ ≠ 0 := fun h0 => one_ne_zero (by rw [← hf₂_e2_1, h0]; rfl)
          have hη_w' : η w' = 0 := by
            have hw' : w' = bA 0 := by simp [bA]
            rw [hw']; simp [η]
          have hη_w : η w = β₂⁻¹ := by
            have hw : w = bA 1 := by simp [bA]
            rw [hw]; simp [η]
          have hη_20 : η (algMul11 R e₂ e₀) = 0 := by
            have h20 : algMul11 R e₂ e₀ = bA 2 := by simp [bA]
            rw [h20]; simp [η]
          refine hrank1_dual f₂ η hf2_ne fun x y => ?_
          let wx := x - f₀ x • e₀ - f₂ x • e₂
          let wy := y - f₀ y • e₀ - f₂ y • e₂
          have hwx : wx ∈ W := hdecomp_all x
          have hwy : wy ∈ W := hdecomp_all y
          have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
          have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
          have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwx.2
          have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
          have h1 : algMul11 R (f₀ x • e₀ + wx) (wy + f₂ y • e₂) = 0 := hUU _ hxU' _ hyU
          have h2 : η (algMul11 R (f₀ x • e₀ + wx) e₀) = 0 := by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hR_comp _ hxU' e₀)
            rw [← hc, map_smul, hη_w', smul_zero]
          have hmul : algMul11 R x y = f₀ y • algMul11 R (f₀ x • e₀ + wx) e₀ +
              f₂ x • (f₀ y • algMul11 R e₂ e₀ + (f₂ y * β₂) • w) := by
            conv_lhs => rw [hx, hy]
            rw [hmul_expand, h1, add_zero]
            have h3 : algMul11 R e₂ (wy + f₂ y • e₂) = (f₂ y * β₂) • w := by
              rw [map_add, he2W wy hwy, zero_add, map_smul, ← hβ₂, smul_smul]
            rw [h3]
          rw [hmul, map_add η, map_smul η, map_smul η, map_add η, map_smul η, map_smul η, h2, hη_20, hη_w]
          simp only [smul_eq_mul, mul_zero, zero_add]
          have : β₂ * β₂⁻¹ = 1 := mul_inv_cancel₀ hβ2_ne
          linear_combination (f₂ x * f₂ y) * this
        · -- Both `W · e₀ ≠ 0` AND `e₂ · W ≠ 0` → `QuadAlg R 3 ≤ span {algMulR2 R e₀ w}`, so `dim A_3 ≤ 1`!
          right
          push Not at hWe0 he2W
          rcases hWe0 with ⟨u₁, hu₁_W, hu₁_ne⟩
          rcases he2W with ⟨u₂, hu₂_W, hu₂_ne⟩
          obtain ⟨α₁, hα₁⟩ := Submodule.mem_span_singleton.mp (hR_comp u₁ hu₁_W.2 e₀)
          obtain ⟨β₁, hβ₁⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ u₂ hu₂_W.1)
          have hα₁_ne : α₁ ≠ 0 := by intro h0; rw [h0, zero_smul] at hα₁; exact hu₁_ne hα₁.symm
          have hβ₁_ne : β₁ ≠ 0 := by intro h0; rw [h0, zero_smul] at hβ₁; exact hu₂_ne hβ₁.symm
          have h00_rel : algMul11 R e₀ e₀ = (α₀ / α₁) • algMul11 R u₁ e₀ := by
            rw [← hα₀, ← hα₁, smul_smul, div_mul_cancel₀ _ hα₁_ne]
          have h22_rel : algMul11 R e₂ e₂ = (β₂ / β₁) • algMul11 R e₂ u₂ := by
            rw [← hβ₂, ← hβ₁, smul_smul, div_mul_cancel₀ _ hβ₁_ne]
          let g : QuadAlg R 3 := algMulR2 R e₀ w
          -- Show `algMulL2 R x (algMul11 R y z) ∈ span {g}` for ALL `x, y, z : Qudit s`!
          have htriple_all : ∀ x y z : Qudit s, algMulL2 R x (algMul11 R y z) ∈ Submodule.span ℂ {g} := by
            -- First show `U' · A_1 · A_1 = 0` and `A_1 · A_1 · U = 0`!
            have hU'_kill : ∀ u' ∈ U', ∀ y z : Qudit s, algMulL2 R u' (algMul11 R y z) = 0 := by
              intro u' hu' y z
              let wy := y - f₀ y • e₀ - f₂ y • e₂
              have hwy : wy ∈ W := hdecomp_all y
              have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
              have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
              rw [hy, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
              have h2 : algMulL2 R u' (algMul11 R (wy + f₂ y • e₂) z) = 0 := by
                rw [algMul_assoc, hUU u' hu' _ hyU, map_zero]
              rw [h2, add_zero]
              let wz := z - f₀ z • e₀ - f₂ z • e₂
              have hwz : wz ∈ W := hdecomp_all z
              have hz : z = f₀ z • e₀ + (wz + f₂ z • e₂) := by dsimp [wz]; abel
              have hzU : wz + f₂ z • e₂ ∈ U := U.add_mem hwz.1 (U.smul_mem _ he₂_U)
              rw [hz, map_add, map_smul, map_add, map_smul, hUU e₀ he₀_U' _ hzU, map_zero, add_zero,
                h00_rel, map_smul, algMul_assoc, hUU u' hu' u₁ hu₁_W.1, map_zero, smul_zero, smul_zero, smul_zero]
            have hU_kill : ∀ x y : Qudit s, ∀ u ∈ U, algMulL2 R x (algMul11 R y u) = 0 := by
              intro x y u hu
              let wy := y - f₀ y • e₀ - f₂ y • e₂
              have hwy : wy ∈ W := hdecomp_all y
              have hy : y = (f₀ y • e₀ + wy) + f₂ y • e₂ := by dsimp [wy]; abel
              have hyU' : f₀ y • e₀ + wy ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwy.2
              rw [hy, map_add, LinearMap.add_apply, hUU _ hyU' u hu, zero_add,
                map_smul, LinearMap.smul_apply, map_smul]
              let wx := x - f₀ x • e₀ - f₂ x • e₂
              have hwx : wx ∈ W := hdecomp_all x
              have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
              have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') hwx.2
              have haddL : ∀ x₁ x₂ v, algMulL2 R (x₁ + x₂) v = algMulL2 R x₁ v + algMulL2 R x₂ v :=
                fun x₁ x₂ v => LinearMap.congr_fun (map_add (algMulLLin R 2) x₁ x₂) v
              have hsmulL : ∀ (c : ℂ) x₁ v, algMulL2 R (c • x₁) v = c • algMulL2 R x₁ v :=
                fun c x₁ v => LinearMap.congr_fun (map_smul (algMulLLin R 2) c x₁) v
              rw [hx, haddL, hsmulL, algMul_assoc, hUU _ hxU' e₂ he₂_U, map_zero, zero_add,
                algMul_assoc, h22_rel, map_smul, ← algMul_assoc, hUU u₂ hu₂_W.2 u hu, map_zero,
                smul_zero, smul_zero, smul_zero]
            intro x y z
            let wx := x - f₀ x • e₀ - f₂ x • e₂
            let wz := z - f₀ z • e₀ - f₂ z • e₂
            have hxU' : f₀ x • e₀ + wx ∈ U' := U'.add_mem (U'.smul_mem _ he₀_U') (hdecomp_all x).2
            have hzU : wz + f₂ z • e₂ ∈ U := U.add_mem (hdecomp_all z).1 (U.smul_mem _ he₂_U)
            have hx : x = (f₀ x • e₀ + wx) + f₂ x • e₂ := by dsimp [wx]; abel
            have hz : z = f₀ z • e₀ + (wz + f₂ z • e₂) := by dsimp [wz]; abel
            have haddL : ∀ x₁ x₂ v, algMulL2 R (x₁ + x₂) v = algMulL2 R x₁ v + algMulL2 R x₂ v :=
              fun x₁ x₂ v => LinearMap.congr_fun (map_add (algMulLLin R 2) x₁ x₂) v
            have hsmulL : ∀ (c : ℂ) x₁ v, algMulL2 R (c • x₁) v = c • algMulL2 R x₁ v :=
              fun c x₁ v => LinearMap.congr_fun (map_smul (algMulLLin R 2) c x₁) v
            rw [hx, haddL, hU'_kill _ hxU' y z, zero_add, hsmulL]
            refine Submodule.smul_mem _ _ ?_
            rw [hz, map_add, map_smul, map_add, map_smul, hU_kill e₂ y _ hzU, add_zero]
            refine Submodule.smul_mem _ _ ?_
            -- Now reduce `e₂ · (y · e₀)`!
            let wy := y - f₀ y • e₀ - f₂ y • e₂
            have hwy : wy ∈ W := hdecomp_all y
            have hy : y = f₀ y • e₀ + (wy + f₂ y • e₂) := by dsimp [wy]; abel
            have hyU : wy + f₂ y • e₂ ∈ U := U.add_mem hwy.1 (U.smul_mem _ he₂_U)
            rw [hy, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
            · rw [h00_rel, map_smul, algMul_assoc]
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ u₁ hu₁_W.1)
              rw [← hc, map_smul]
              exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            · rw [algMul_assoc]
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ _ hyU)
              rw [← hc, map_smul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          have hA3_le : (⊤ : Submodule ℂ (QuadAlg R 3)) ≤ Submodule.span ℂ {g} := by
            intro q _
            obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) q
            have hΦ_exp : Φ = ∑ t : Fin 3 → Fin s,
                Φ t • mulLQ (Pi.single (t 0) 1) (fun r =>
                  (Pi.single (t 1) (1 : ℂ) : Qudit s) (r 0) * (Pi.single (t 2) (1 : ℂ) : Qudit s) (r 1)) := by
              ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulLQ, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Finset.sum_eq_single r]
              · simp [Fin.tail]
              · intro t _ ht
                have hex : ∃ k : Fin 3, r k ≠ t k := by
                  by_contra hall; push Not at hall; exact ht (funext hall).symm
                rcases hex with ⟨k, hk⟩
                have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
                have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
                have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
                fin_cases k <;> simp only [h0, h1, h2] at hk <;> simp [Fin.tail, Pi.single_apply, hk]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hΦ_exp, map_sum]
            refine Submodule.sum_mem _ fun t _ => ?_
            rw [map_smul]; refine Submodule.smul_mem _ _ ?_
            exact htriple_all (Pi.single (t 0) 1) (Pi.single (t 1) 1) (Pi.single (t 2) 1)
          calc Module.finrank ℂ (QuadAlg R 3)
              = Module.finrank ℂ (⊤ : Submodule ℂ (QuadAlg R 3)) := (finrank_top _ _).symm
            _ ≤ Module.finrank ℂ (Submodule.span ℂ {g}) := Submodule.finrank_mono hA3_le
            _ ≤ 1 := (finrank_span_le_card _).trans (by simp)

/-- **Arbitrary-`d` Support-Reduction Step (`dim K = 3, dim G_3 ≥ 3, dim KR ≤ 2 → ∀ L, IsFF1DOpenQ`)**:
    Generalizes `qutrit_dimK_three_support_step` to EVERY local dimension `d ≥ 1`! -/
private lemma dimK_eq_three_support_step_all_d {d : ℕ} (h' : TwoQuditOp d)
    (hK' : Module.finrank ℂ (opKerQ h') = 3)
    (h3' : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3))
    (hKR_le2 : Module.finrank ℂ ↥(opKerQ h' ⊓ tensorSubspace ⊤
      (Submodule.span ℂ { u : Qudit d | ∃ M ∈ opKerQ h', ∃ b : Fin d, u = fun a => M (a, b) } ⊓
       Submodule.span ℂ { w : Qudit d | ∃ M ∈ opKerQ h', ∃ a : Fin d, w = fun b => M (a, b) })) ≤ 2) :
    ∀ L : ℕ, IsFF1DOpenQ h' L := by
  classical
  let LK := Submodule.span ℂ { u : Qudit d | ∃ M ∈ opKerQ h', ∃ b : Fin d, u = fun a => M (a, b) }
  let RK := Submodule.span ℂ { w : Qudit d | ∃ M ∈ opKerQ h', ∃ a : Fin d, w = fun b => M (a, b) }
  let S := LK ⊓ RK
  let KR := opKerQ h' ⊓ tensorSubspace ⊤ S
  change Module.finrank ℂ KR ≤ 2 at hKR_le2
  have hG3_KR : ∀ (Φ : GroundSpace1DOpenQ h' 3) (c : Fin d),
      (fun p : Fin d × Fin d => Φ.val ![p.1, p.2, c]) ∈ KR := by
    intro Φ c
    have h01 := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ.val).mp
      (Φ.2 0 (by decide))) (fun _ => c)
    have hM_mem : (fun p : Fin d × Fin d => Φ.val ![p.1, p.2, c]) ∈ opKerQ h' := by
      convert h01 using 1; ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg Φ.val
      funext k; fin_cases k <;> simp [setTwoQ]
    refine ⟨hM_mem, (mem_tensorSubspace_iff_slices ⊤ S _).mpr ⟨fun _ => trivial, fun a => ?_⟩⟩
    have h12 := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ.val).mp
      (Φ.2 1 (by decide))) (fun _ => a)
    have hN_mem : (fun p : Fin d × Fin d => Φ.val ![a, p.1, p.2]) ∈ opKerQ h' := by
      convert h12 using 1; ext ⟨b, c'⟩; simp only [sliceQ]; apply congr_arg Φ.val
      funext k; fin_cases k <;> simp [setTwoQ]
    exact ⟨Submodule.subset_span ⟨_, hN_mem, c, rfl⟩, Submodule.subset_span ⟨_, hM_mem, a, rfl⟩⟩
  have hG3_12 : ∀ (Φ : GroundSpace1DOpenQ h' 3) (a : Fin d),
      (fun p : Fin d × Fin d => Φ.val ![a, p.1, p.2]) ∈ opKerQ h' := by
    intro Φ a
    have h12 := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ.val).mp
      (Φ.2 1 (by decide))) (fun _ => a)
    convert h12 using 1; ext ⟨b, c⟩; simp only [sliceQ]; apply congr_arg Φ.val
    funext k; fin_cases k <;> simp [setTwoQ]
  by_cases hKR0 : Module.finrank ℂ KR = 0
  · exfalso
    have hbot : KR = ⊥ := Submodule.finrank_eq_zero.mp hKR0
    have hG3_bot : GroundSpace1DOpenQ h' 3 = ⊥ := by
      rw [eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]; ext s
      have hmem := hG3_KR ⟨Φ, hΦ⟩ (s 2)
      rw [hbot, Submodule.mem_bot] at hmem
      have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
      rw [hs]; exact congr_fun hmem (s 0, s 1)
    rw [hG3_bot, finrank_bot] at h3'; omega
  · by_cases hKR1 : Module.finrank ℂ KR = 1
    · -- `dim KR = 1`: `KR = span {M₀}` → `wMap : G_3(h') ↪ W := range wMap` (`dim W ≥ 3`),
      -- and `w ↦ v ⊗ w` injects `W` into `opKerQ h'` (`dim = 3`), forcing `opKerQ h' = v ⊗ W`,
      -- hence `M₀ = v ⊗ w₀` with `v = v(a₀) • w₀ ∈ W`, giving `v ⊗ v ∈ opKerQ h'` for EVERY `d`!
      let bKR := Module.finBasisOfFinrankEq ℂ KR hKR1
      let M₀ : TwoQudit d := (bKR 0).val
      have hM₀_ne : M₀ ≠ 0 := fun h0 => bKR.ne_zero 0 (Subtype.ext h0)
      have hexM : ∃ a₀ b₀ : Fin d, M₀ (a₀, b₀) ≠ 0 := by
        by_contra hall; push Not at hall; apply hM₀_ne; ext ⟨a, b⟩; exact hall a b
      rcases hexM with ⟨a₀, b₀, hM₀_nz⟩
      let wMap : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] Qudit d :=
        { toFun := fun Φ c => bKR.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_KR Φ c⟩ 0
          map_add' := fun Φ₁ Φ₂ => by
            ext c
            have heq : (⟨fun p => (Φ₁ + Φ₂).val ![p.1, p.2, c], hG3_KR (Φ₁ + Φ₂) c⟩ : KR) =
                ⟨fun p => Φ₁.val ![p.1, p.2, c], hG3_KR Φ₁ c⟩ +
                ⟨fun p => Φ₂.val ![p.1, p.2, c], hG3_KR Φ₂ c⟩ := rfl
            rw [heq, map_add]; rfl
          map_smul' := fun α Φ => by
            ext c
            have heq : (⟨fun p => (α • Φ).val ![p.1, p.2, c], hG3_KR (α • Φ) c⟩ : KR) =
                α • ⟨fun p => Φ.val ![p.1, p.2, c], hG3_KR Φ c⟩ := rfl
            rw [heq, map_smul]; rfl }
      have hΦ_eq : ∀ (Φ : GroundSpace1DOpenQ h' 3) (a b c : Fin d),
          Φ.val ![a, b, c] = M₀ (a, b) * wMap Φ c := by
        intro Φ c_a c_b c
        have h1 := (bKR.sum_repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_KR Φ c⟩).symm
        rw [Fin.sum_univ_one] at h1
        have h2 := congr_fun (congr_arg Subtype.val h1) (c_a, c_b)
        simpa [M₀, wMap, mul_comm] using h2
      have hw_inj : Function.Injective wMap := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]
        apply Subtype.ext; ext s
        have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
        rw [hs, hΦ_eq Φ (s 0) (s 1) (s 2), show wMap Φ (s 2) = 0 from congr_fun hΦ (s 2), mul_zero]; rfl
      let v : Qudit d := fun b => M₀ (a₀, b)
      have hv_ne : v ≠ 0 := fun h0 => hM₀_nz (congr_fun h0 b₀)
      let W := LinearMap.range wMap
      have hW_ge3 : 3 ≤ Module.finrank ℂ W := by
        have hrn := LinearMap.finrank_range_add_finrank_ker wMap
        rw [LinearMap.ker_eq_bot.mpr hw_inj, finrank_bot, add_zero] at hrn
        change 3 ≤ Module.finrank ℂ (LinearMap.range wMap); omega
      let tenV : W →ₗ[ℂ] opKerQ h' :=
        { toFun := fun w => ⟨tensorVecQ v w.val, by
            rcases w.2 with ⟨Φ, hΦ⟩
            have hmem := hG3_12 Φ a₀
            convert hmem using 1
            ext ⟨b, c⟩; rw [hΦ_eq Φ a₀ b c, hΦ]; rfl⟩
          map_add' := fun w₁ w₂ => by apply Subtype.ext; ext ⟨b, c⟩; simp [tensorVecQ, mul_add]
          map_smul' := fun α w => by apply Subtype.ext; ext ⟨b, c⟩; simp [tensorVecQ]; ring }
      have htenV_inj : Function.Injective tenV := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
        apply Subtype.ext; ext c
        have h1 := congr_fun (congr_arg Subtype.val hw) (b₀, c)
        simp only [tenV, LinearMap.coe_mk, AddHom.coe_mk, tensorVecQ, Submodule.coe_zero, Pi.zero_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left hM₀_nz
      have hW_eq3 : Module.finrank ℂ W = 3 := by
        have hle := LinearMap.finrank_le_finrank_of_injective htenV_inj
        omega
      have htenV_surj : Function.Surjective tenV :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hW_eq3, hK'])).mp htenV_inj
      obtain ⟨w₀, hw₀⟩ := htenV_surj ⟨M₀, (bKR 0).2.1⟩
      have hv_eq_smul : v = v a₀ • w₀.val := by
        ext b
        have h1 := congr_fun (congr_arg Subtype.val hw₀) (a₀, b)
        simpa [tenV, tensorVecQ, v] using h1.symm
      have hva₀ : v a₀ ≠ 0 := by
        intro h0; apply hv_ne; rw [hv_eq_smul, h0, zero_smul]
      have hv_mem_W : v ∈ W := by rw [hv_eq_smul]; exact W.smul_mem _ w₀.2
      have hvv : tensorVecQ v v ∈ opKerQ h' := (tenV ⟨v, hv_mem_W⟩).2
      exact isFF1DOpenQ_of_tensorSelf_mem hv_ne hvv
    · -- `dim KR = 2`: identical to `qutrit_dimK_three_support_step`, verbatim for ANY `d`!
      have hKR2 : Module.finrank ℂ KR = 2 := by omega
      let hKR := opOfSubspace KR
      have hkerKR : opKerQ hKR = KR := opKerQ_opOfSubspace KR
      by_cases hG3_KR_ge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ hKR 3)
      · have hff := dimK_eq_two_g3_ge_two_ff hKR (by rw [hkerKR, hKR2]) hG3_KR_ge2
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [hkerKR]; exact inf_le_left) (hff L)
      · have hG3_KR_le1 : Module.finrank ℂ (GroundSpace1DOpenQ hKR 3) ≤ 1 := by omega
        have hexB : ∃ B ∈ opKerQ h', B ∉ KR := by
          by_contra hall; push Not at hall
          have hle : opKerQ h' ≤ KR := fun M hM => hall M hM
          have := Submodule.finrank_mono hle; omega
        rcases hexB with ⟨B, hB_K, hB_nKR⟩
        have hB_nTS : B ∉ tensorSubspace ⊤ S := fun hts => hB_nKR ⟨hB_K, hts⟩
        have hex_a0 : ∃ a₀ : Fin d, (fun b => B (a₀, b)) ∉ S := by
          by_contra hall; push Not at hall
          exact hB_nTS ((mem_tensorSubspace_iff_slices ⊤ S B).mpr ⟨fun _ => trivial, hall⟩)
        rcases hex_a0 with ⟨a₀, ha₀⟩
        obtain ⟨γ, hγ_S, hγ_Ba0⟩ := exists_functional_vanishing_on' S ha₀
        let u : Qudit d := fun b => γ (fun c => B (b, c))
        have hu_a0 : u a₀ ≠ 0 := hγ_Ba0
        have hu_ne : u ≠ 0 := fun h0 => hu_a0 (congr_fun h0 a₀)
        have hK_decomp : ∀ M ∈ opKerQ h', M - (γ (fun c => M (a₀, c)) / u a₀) • B ∈ KR := by
          have htop : KR ⊔ Submodule.span ℂ {B} = opKerQ h' := by
            have hle : KR ⊔ Submodule.span ℂ {B} ≤ opKerQ h' :=
              sup_le inf_le_left (Submodule.span_le.mpr (by rintro _ rfl; exact hB_K))
            have hlt : Module.finrank ℂ KR < Module.finrank ℂ ↥(KR ⊔ Submodule.span ℂ {B} : Submodule ℂ (TwoQudit d)) :=
              Submodule.finrank_lt_finrank_of_lt
                (lt_of_le_of_ne le_sup_left (fun heq => hB_nKR (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))))
            exact Submodule.eq_of_le_of_finrank_le hle (by omega)
          intro M hM
          rw [← htop] at hM
          rcases Submodule.mem_sup.mp hM with ⟨M₀, hM₀, y, hy, rfl⟩
          rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
          have hγM0 : γ (fun b => M₀ (a₀, b)) = 0 :=
            hγ_S _ (((mem_tensorSubspace_iff_slices ⊤ S M₀).mp hM₀.2).2 a₀)
          have hγsum : γ (fun b => (M₀ + c • B) (a₀, b)) = c * u a₀ := by
            have hfun : (fun b => (M₀ + c • B) (a₀, b)) = (fun b => M₀ (a₀, b)) + c • (fun b => B (a₀, b)) := rfl
            rw [hfun, map_add, map_smul, hγM0, zero_add, smul_eq_mul]
          rw [hγsum, mul_div_cancel_right₀ _ hu_a0]
          simpa using hM₀
        let π : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] Qudit d :=
          { toFun := fun Φ a => γ (fun c => Φ.val ![a, a₀, c]) / u a₀
            map_add' := fun Φ₁ Φ₂ => by
              ext a
              have hfun : (fun c => (Φ₁ + Φ₂).val ![a, a₀, c]) =
                  (fun c => Φ₁.val ![a, a₀, c]) + (fun c => Φ₂.val ![a, a₀, c]) := rfl
              rw [hfun, map_add, add_div]; rfl
            map_smul' := fun α Φ => by
              ext a
              have hfun : (fun c => (α • Φ).val ![a, a₀, c]) = α • (fun c => Φ.val ![a, a₀, c]) := rfl
              rw [hfun, map_smul, smul_eq_mul, mul_div_assoc]; rfl }
        have hπ_KR : ∀ Φ : GroundSpace1DOpenQ h' 3, tensorVecQ (π Φ) u ∈ KR := by
          intro Φ
          have heq : tensorVecQ (π Φ) u =
              ∑ c : Fin d, γ (Pi.single c 1) • (fun p : Fin d × Fin d => Φ.val ![p.1, p.2, c]) := by
            ext ⟨a, b⟩
            have hN0 := hK_decomp _ (hG3_12 Φ a)
            have hγN0 : γ (fun c => ((fun p : Fin d × Fin d => Φ.val ![a, p.1, p.2]) -
                (π Φ a) • B) (b, c)) = 0 :=
              hγ_S _ (((mem_tensorSubspace_iff_slices ⊤ S _).mp hN0.2).2 b)
            have hsub : (fun c => ((fun p : Fin d × Fin d => Φ.val ![a, p.1, p.2]) - (π Φ a) • B) (b, c)) =
                (fun c => Φ.val ![a, b, c]) - (π Φ a) • (fun c => B (b, c)) := rfl
            rw [hsub, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hγN0
            simp only [tensorVecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← linearMap_apply_eq_sum' γ (fun c => Φ.val ![a, b, c]), hγN0]
          rw [heq]
          exact Submodule.sum_mem _ fun c _ => KR.smul_mem _ (hG3_KR Φ c)
        have hkerπ_le1 : Module.finrank ℂ (LinearMap.ker π) ≤ 1 := by
          let inj : LinearMap.ker π →ₗ[ℂ] GroundSpace1DOpenQ hKR 3 :=
            { toFun := fun Φ => ⟨Φ.val.val, fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff hKR hne]; intro t; rw [hkerKR]
                fin_cases i
                · have h := hG3_KR Φ.val (t 2)
                  convert h using 1; ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg Φ.val.val
                  funext k; fin_cases k <;> simp [setTwoQ]
                · have hN0 := hK_decomp _ (hG3_12 Φ.val (t 0))
                  have hπ0 : γ (fun c => Φ.val.val ![t 0, a₀, c]) / u a₀ = 0 := congr_fun Φ.2 (t 0)
                  rw [hπ0, zero_smul, sub_zero] at hN0
                  convert hN0 using 1; ext ⟨b, c⟩; simp only [sliceQ]; apply congr_arg Φ.val.val
                  funext k; fin_cases k <;> simp [setTwoQ]
                · simp at hi⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hinj : Function.Injective inj := by
            intro a b e; apply Subtype.ext; apply Subtype.ext
            exact congr_arg (fun x : GroundSpace1DOpenQ hKR 3 => x.val) e
          exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hG3_KR_le1
        have hrangeπ_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range π) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker π
          omega
        let bRπ := Module.finBasis ℂ (LinearMap.range π)
        let x₁ : Qudit d := (bRπ ⟨0, by omega⟩).val
        let x₂ : Qudit d := (bRπ ⟨1, by omega⟩).val
        obtain ⟨Φ₁, hΦ₁⟩ := (bRπ ⟨0, by omega⟩).2
        obtain ⟨Φ₂, hΦ₂⟩ := (bRπ ⟨1, by omega⟩).2
        have hx₁u : tensorVecQ x₁ u ∈ KR := by rw [show x₁ = π Φ₁ from hΦ₁.symm]; exact hπ_KR Φ₁
        have hx₂u : tensorVecQ x₂ u ∈ KR := by rw [show x₂ = π Φ₂ from hΦ₂.symm]; exact hπ_KR Φ₂
        have hx_li : LinearIndependent ℂ ![x₁, x₂] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
          have hsum : ∑ i : Fin (Module.finrank ℂ (LinearMap.range π)),
              (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bRπ i = 0 := by
            let i0 : Fin (Module.finrank ℂ (LinearMap.range π)) := ⟨0, by omega⟩
            let i1 : Fin (Module.finrank ℂ (LinearMap.range π)) := ⟨1, by omega⟩
            have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
            have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
                (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bRπ i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
              have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              simp [h1, h2]
            rw [hrest, add_zero]; apply Subtype.ext; simpa [i0, i1, x₁, x₂] using hg
          have hz := Fintype.linearIndependent_iff.mp bRπ.linearIndependent _ hsum
          intro j; fin_cases j
          · simpa using hz ⟨0, by omega⟩
          · simpa using hz ⟨1, by omega⟩
        let U : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![x₁, x₂])
        by_cases huU : u ∈ U
        · have huu : tensorVecQ u u ∈ opKerQ h' := by
            have hsub : ∀ x ∈ U, tensorVecQ x u ∈ KR := by
              intro x hx
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
              · rintro _ ⟨k, rfl⟩
                have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
                rcases hk with rfl | rfl; exact hx₁u; exact hx₂u
              · have : tensorVecQ (0 : Qudit d) u = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
                rw [this]; exact KR.zero_mem
              · intro y₁ y₂ _ _ hy₁ hy₂
                have : tensorVecQ (y₁ + y₂) u = tensorVecQ y₁ u + tensorVecQ y₂ u := by
                  ext ⟨a, b⟩; simp [tensorVecQ, add_mul]
                rw [this]; exact KR.add_mem hy₁ hy₂
              · intro c y _ hy
                have : tensorVecQ (c • y) u = c • tensorVecQ y u := by
                  ext ⟨a, b⟩; simp [tensorVecQ]; ring
                rw [this]; exact KR.smul_mem c hy
            exact (hsub u huU).1
          exact isFF1DOpenQ_of_tensorSelf_mem hu_ne huu
        · exfalso
          have hxu_li : LinearIndependent ℂ ![tensorVecQ x₁ u, tensorVecQ x₂ u] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hx0 : g 0 • x₁ + g 1 • x₂ = 0 := by
              ext a; have ha := congr_fun hg (a, a₀)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, tensorVecQ,
                Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
              exact mul_right_cancel₀ hu_a0 (by linear_combination ha)
            exact Fintype.linearIndependent_iff.mp hx_li g (by rw [Fin.sum_univ_two]; exact hx0)
          have hKR_eq : KR = Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u]) := by
            have hle : Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u]) ≤ KR := by
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
              have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
              rcases hk with rfl | rfl; exact hx₁u; exact hx₂u
            have hdim_sp : Module.finrank ℂ (Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u])) = 2 := by
              rw [finrank_span_eq_card hxu_li, Fintype.card_fin]
            exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
          have h3li : LinearIndependent ℂ ![x₁, x₂, u] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
            have hg2 : g 2 = 0 := by
              by_contra h2; apply huU
              have heq : u = (-(g 0 / g 2)) • x₁ + (-(g 1 / g 2)) • x₂ := by
                ext i; have hi := congr_fun hg i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
                apply mul_left_cancel₀ h2
                rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
                  mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
                linear_combination hi
              rw [heq]; exact U.add_mem (U.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
                (U.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
            rw [hg2, zero_smul, add_zero] at hg
            have h01 := Fintype.linearIndependent_iff.mp hx_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hg)
            intro i; fin_cases i; exact h01 0; exact h01 1; exact hg2
          obtain ⟨f₁, f₂, fu, hf11, hf12, hf1u, hf21, hf22, hf2u, hfu1, hfu2, hfuu⟩ := exists_dual_triple' h3li
          let Wu : Submodule ℂ (Qudit d) :=
            { carrier := { w | tensorVecQ u w ∈ opKerQ h' }
              add_mem' := fun {w₁ w₂} h₁ h₂ => by
                change tensorVecQ u (w₁ + w₂) ∈ opKerQ h'
                have : tensorVecQ u (w₁ + w₂) = tensorVecQ u w₁ + tensorVecQ u w₂ := by
                  ext ⟨a, b⟩; simp [tensorVecQ, mul_add]
                rw [this]; exact (opKerQ h').add_mem h₁ h₂
              zero_mem' := by
                change tensorVecQ u (0 : Qudit d) ∈ opKerQ h'
                have : tensorVecQ u (0 : Qudit d) = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
                rw [this]; exact (opKerQ h').zero_mem
              smul_mem' := fun c {w} hw => by
                change tensorVecQ u (c • w) ∈ opKerQ h'
                have : tensorVecQ u (c • w) = c • tensorVecQ u w := by
                  ext ⟨a, b⟩; simp [tensorVecQ]; ring
                rw [this]; exact (opKerQ h').smul_mem c hw }
          have hΦ_Wu : ∀ Φ : GroundSpace1DOpenQ h' 3,
              let w₁ : Qudit d := fun c => f₁ (fun a => Φ.val ![a, a₀, c]) / u a₀
              let w₂ : Qudit d := fun c => f₂ (fun a => Φ.val ![a, a₀, c]) / u a₀
              w₁ ∈ Wu ∧ w₂ ∈ Wu ∧ ∀ a b c : Fin d, Φ.val ![a, b, c] = x₁ a * u b * w₁ c + x₂ a * u b * w₂ c := by
            intro Φ
            let bSp := Module.Basis.span hxu_li
            have hG3_sp : ∀ c : Fin d, (fun p : Fin d × Fin d => Φ.val ![p.1, p.2, c]) ∈
                Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u]) := fun c => by
              rw [← hKR_eq]; exact hG3_KR Φ c
            have hform : ∀ c : Fin d,
                let α := bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0
                let β := bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1
                ∀ a b : Fin d, Φ.val ![a, b, c] = x₁ a * u b * α + x₂ a * u b * β := by
              intro c
              have h1 := (bSp.sum_repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩).symm
              rw [Fin.sum_univ_two] at h1
              have hb0 : (bSp 0).val = tensorVecQ x₁ u := by dsimp [bSp]; rw [Module.Basis.span_apply]; rfl
              have hb1 : (bSp 1).val = tensorVecQ x₂ u := by dsimp [bSp]; rw [Module.Basis.span_apply]; rfl
              dsimp only; intro a b
              have h2 := congr_fun (congr_arg Subtype.val h1) (a, b)
              simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, hb0, hb1, tensorVecQ] at h2
              linear_combination h2
            have hw1_eq : ∀ c : Fin d, f₁ (fun a => Φ.val ![a, a₀, c]) / u a₀ =
                bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0 := by
              intro c
              have hfun : (fun a => Φ.val ![a, a₀, c]) =
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0) • x₁ +
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1) • x₂ := by
                ext a; rw [hform c a a₀]; simp; ring
              rw [hfun, map_add, map_smul, map_smul, hf11, hf12]; simp [mul_div_cancel_left₀ _ hu_a0]
            have hw2_eq : ∀ c : Fin d, f₂ (fun a => Φ.val ![a, a₀, c]) / u a₀ =
                bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1 := by
              intro c
              have hfun : (fun a => Φ.val ![a, a₀, c]) =
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0) • x₁ +
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1) • x₂ := by
                ext a; rw [hform c a a₀]; simp; ring
              rw [hfun, map_add, map_smul, map_smul, hf21, hf22]; simp [mul_div_cancel_left₀ _ hu_a0]
            have hΦ_exp : ∀ a b c : Fin d,
                Φ.val ![a, b, c] = x₁ a * u b * (f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀) +
                  x₂ a * u b * (f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀) := fun a b c => by
              rw [hw1_eq c, hw2_eq c]; exact hform c a b
            refine ⟨?_, ?_, hΦ_exp⟩
            · change tensorVecQ u (fun c => f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀) ∈ opKerQ h'
              have heq : tensorVecQ u (fun c => f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀) =
                  ∑ a : Fin d, f₁ (Pi.single a 1) • (fun p : Fin d × Fin d => Φ.val ![a, p.1, p.2]) := by
                ext ⟨b, c⟩
                simp only [tensorVecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← linearMap_apply_eq_sum' f₁ (fun a => Φ.val ![a, b, c])]
                have hfun : (fun a => Φ.val ![a, b, c]) =
                    (u b * (f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₁ +
                    (u b * (f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₂ := by
                  ext a; rw [hΦ_exp a b c]; simp; ring
                rw [hfun, map_add, map_smul, map_smul, hf11, hf12]; simp
              rw [heq]; exact Submodule.sum_mem _ fun a _ => (opKerQ h').smul_mem _ (hG3_12 Φ a)
            · change tensorVecQ u (fun c => f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀) ∈ opKerQ h'
              have heq : tensorVecQ u (fun c => f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀) =
                  ∑ a : Fin d, f₂ (Pi.single a 1) • (fun p : Fin d × Fin d => Φ.val ![a, p.1, p.2]) := by
                ext ⟨b, c⟩
                simp only [tensorVecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← linearMap_apply_eq_sum' f₂ (fun a => Φ.val ![a, b, c])]
                have hfun : (fun a => Φ.val ![a, b, c]) =
                    (u b * (f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₁ +
                    (u b * (f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₂ := by
                  ext a; rw [hΦ_exp a b c]; simp; ring
                rw [hfun, map_add, map_smul, map_smul, hf21, hf22]; simp
              rw [heq]; exact Submodule.sum_mem _ fun a _ => (opKerQ h').smul_mem _ (hG3_12 Φ a)
          let pairMap : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] Wu × Wu :=
            { toFun := fun Φ =>
                (⟨fun c => f₁ (fun a => Φ.val ![a, a₀, c]) / u a₀, (hΦ_Wu Φ).1⟩,
                 ⟨fun c => f₂ (fun a => Φ.val ![a, a₀, c]) / u a₀, (hΦ_Wu Φ).2.1⟩)
              map_add' := fun Φ₁ Φ₂ => by
                apply Prod.ext <;> apply Subtype.ext <;> ext c <;>
                  · have hfun : (fun a => (Φ₁ + Φ₂).val ![a, a₀, c]) =
                        (fun a => Φ₁.val ![a, a₀, c]) + (fun a => Φ₂.val ![a, a₀, c]) := rfl
                    change _ / u a₀ = _ / u a₀ + _ / u a₀
                    rw [hfun, map_add, add_div]
              map_smul' := fun α Φ => by
                apply Prod.ext <;> apply Subtype.ext <;> ext c <;>
                  · have hfun : (fun a => (α • Φ).val ![a, a₀, c]) = α • (fun a => Φ.val ![a, a₀, c]) := rfl
                    change _ / u a₀ = α * (_ / u a₀)
                    rw [hfun, map_smul, smul_eq_mul, mul_div_assoc] }
          have hpair_inj : Function.Injective pairMap := by
            rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]
            apply Subtype.ext; ext s
            have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
            rw [hs, (hΦ_Wu Φ).2.2 (s 0) (s 1) (s 2)]
            have h1 : f₁ (fun a => Φ.val ![a, a₀, s 2]) / u a₀ = 0 :=
              congr_fun (congr_arg (fun p : Wu × Wu => p.1.val) hΦ) (s 2)
            have h2 : f₂ (fun a => Φ.val ![a, a₀, s 2]) / u a₀ = 0 :=
              congr_fun (congr_arg (fun p : Wu × Wu => p.2.val) hΦ) (s 2)
            dsimp only; rw [h1, h2]; simp
          have hWu_ge2 : 2 ≤ Module.finrank ℂ Wu := by
            have hle := LinearMap.finrank_le_finrank_of_injective hpair_inj
            rw [Module.finrank_prod] at hle; omega
          let bW := Module.finBasis ℂ Wu
          let y₁ : Qudit d := (bW ⟨0, by omega⟩).val
          let y₂ : Qudit d := (bW ⟨1, by omega⟩).val
          have hy_li : LinearIndependent ℂ ![y₁, y₂] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hsum : ∑ i : Fin (Module.finrank ℂ Wu),
                (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bW i = 0 := by
              let i0 : Fin (Module.finrank ℂ Wu) := ⟨0, by omega⟩
              let i1 : Fin (Module.finrank ℂ Wu) := ⟨1, by omega⟩
              have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
              have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
                  (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bW i = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
                have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                simp [h1, h2]
              rw [hrest, add_zero]; apply Subtype.ext; simpa [i0, i1, y₁, y₂] using hg
            have hz := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsum
            intro j; fin_cases j
            · simpa using hz ⟨0, by omega⟩
            · simpa using hz ⟨1, by omega⟩
          have h4li : LinearIndependent ℂ
              ![(⟨tensorVecQ x₁ u, hx₁u.1⟩ : opKerQ h'), ⟨tensorVecQ x₂ u, hx₂u.1⟩,
                ⟨tensorVecQ u y₁, (bW ⟨0, by omega⟩).2⟩, ⟨tensorVecQ u y₂, (bW ⟨1, by omega⟩).2⟩] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
            have hval := congr_arg Subtype.val hg
            have hy0 : g 2 • y₁ + g 3 • y₂ = 0 := by
              ext b
              have hfun : (fun a => (g 0 • tensorVecQ x₁ u + g 1 • tensorVecQ x₂ u +
                  g 2 • tensorVecQ u y₁ + g 3 • tensorVecQ u y₂) (a, b)) = 0 := by
                ext a; simpa using congr_fun hval (a, b)
              have hsum : (fun a => (g 0 • tensorVecQ x₁ u + g 1 • tensorVecQ x₂ u +
                  g 2 • tensorVecQ u y₁ + g 3 • tensorVecQ u y₂) (a, b)) =
                  (g 0 * u b) • x₁ + (g 1 * u b) • x₂ + (g 2 * y₁ b + g 3 * y₂ b) • u := by
                ext a; simp [tensorVecQ]; ring
              have hfu0 := congr_arg fu (hsum.symm.trans hfun)
              simp only [map_add, map_smul, map_zero, hfu1, hfu2, hfuu, smul_eq_mul,
                mul_zero, zero_add, mul_one] at hfu0
              exact hfu0
            have h23 := Fintype.linearIndependent_iff.mp hy_li ![g 2, g 3] (by rw [Fin.sum_univ_two]; exact hy0)
            have hg2 : g 2 = 0 := h23 0
            have hg3 : g 3 = 0 := h23 1
            have h01_eq : g 0 • tensorVecQ x₁ u + g 1 • tensorVecQ x₂ u = 0 := by
              simpa [hg2, hg3] using hval
            have h01 := Fintype.linearIndependent_iff.mp hxu_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact h01_eq)
            intro i; fin_cases i
            · exact h01 0
            · exact h01 1
            · exact hg2
            · exact hg3
          have h4le := h4li.fintype_card_le_finrank
          rw [Fintype.card_fin, hK'] at h4le; omega

private lemma finrank_groundSpace1DOpenQ_revOp' {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) = Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
    { toFun := fun ψ => ⟨fun s => ψ.val (fun k => s (Fin.rev k)), fun i hi => by
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t; rw [mem_opKerQ_revOp_iff]
        let j : Fin n := ⟨n - 2 - i.val, by omega⟩
        have hj : j.val + 1 < n := by dsimp [j]; omega
        have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ.val).mp (ψ.2 j hj)) (fun k => t (Fin.rev k))
        have hslice : (fun p : Fin d × Fin d =>
            sliceQ (fun s => ψ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
            sliceQ ψ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) := by
          ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg ψ.val; funext k; simp only [setTwoQ]
          have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          by_cases h1 : k = j
          · subst h1; have hr1 := hrev_i1.mpr rfl; simp [hr1, hne.symm]
          · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
            by_cases h2 : k = ⟨j.val + 1, hj⟩
            · subst h2; have hr0 := hrev_i.mpr rfl; simp [hr0, h1]
            · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e); simp [hr0, hr1, h1, h2]
        rwa [hslice]⟩
      invFun := fun φ => ⟨fun s => φ.val (fun k => s (Fin.rev k)), fun i hi => by
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
        let j : Fin n := ⟨n - 2 - i.val, by omega⟩
        have hj : j.val + 1 < n := by dsimp [j]; omega
        have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hsatj := ((applyTwoSiteQ_eq_zero_iff (revOp h) hnej φ.val).mp (φ.2 j hj)) (fun k => t (Fin.rev k))
        rw [mem_opKerQ_revOp_iff] at hsatj
        have hslice : sliceQ (fun s => φ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t =
            (fun p : Fin d × Fin d => sliceQ φ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) (p.2, p.1)) := by
          ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg φ.val; funext k; simp only [setTwoQ]
          have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          by_cases h1 : k = j
          · subst h1; have hr1 := hrev_i1.mpr rfl; simp [hr1, hne.symm]
          · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
            by_cases h2 : k = ⟨j.val + 1, hj⟩
            · subst h2; have hr0 := hrev_i.mpr rfl; simp [hr0, h1]
            · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e); simp [hr0, hr1, h1, h2]
        rwa [hslice]⟩
      left_inv := fun _ => Subtype.ext (by ext s; simp [Fin.rev_rev])
      right_inv := fun _ => Subtype.ext (by ext s; simp [Fin.rev_rev])
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact eG.finrank_eq.symm

/-- **Universal Arbitrary-`d` `dim K = 3, dim G_3 ≥ 3` Plateau Theorem (ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY two-qudit interaction `h : TwoQuditOp d`,
    if `dim (opKerQ h) = 3` and `3 ≤ dim (GroundSpace1DOpenQ h 3)`, then `h` is 1D open
    frustration-free for EVERY chain length `L : ℕ`! -/
theorem dimK_eq_three_g3_ge_three_ff_all_d {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) = 3)
    (hdim3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    let LK := Submodule.span ℂ { u : Qudit d | ∃ M ∈ opKerQ h, ∃ b : Fin d, u = fun a => M (a, b) }
    let RK := Submodule.span ℂ { w : Qudit d | ∃ M ∈ opKerQ h, ∃ a : Fin d, w = fun b => M (a, b) }
    let S := LK ⊓ RK
    let KR := opKerQ h ⊓ tensorSubspace ⊤ S
    let KL := opKerQ h ⊓ tensorSubspace S ⊤
    by_cases hKR_le2 : Module.finrank ℂ KR ≤ 2
    · exact dimK_eq_three_support_step_all_d h hdimK hdim3 hKR_le2
    · by_cases hKL_le2 : Module.finrank ℂ KL ≤ 2
      · have hrev_dimK : Module.finrank ℂ (opKerQ (revOp h)) = 3 := by
          rw [← finrank_groundSpace1DOpenQ_two_eq_opKerQ, finrank_groundSpace1DOpenQ_revOp',
            finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]
        have hrev_dim3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) := by
          rw [finrank_groundSpace1DOpenQ_revOp']; exact hdim3
        have hrev_KR_le2 : Module.finrank ℂ ↥(opKerQ (revOp h) ⊓ tensorSubspace ⊤
            (Submodule.span ℂ { u : Qudit d | ∃ M ∈ opKerQ (revOp h), ∃ b : Fin d, u = fun a => M (a, b) } ⊓
             Submodule.span ℂ { w : Qudit d | ∃ M ∈ opKerQ (revOp h), ∃ a : Fin d, w = fun b => M (a, b) })) ≤ 2 := by
          let swapMap : TwoQudit d ≃ₗ[ℂ] TwoQudit d :=
            { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl,
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hSrev :
              (Submodule.span ℂ { u : Qudit d | ∃ M ∈ opKerQ (revOp h), ∃ b : Fin d, u = fun a => M (a, b) } ⊓
               Submodule.span ℂ { w : Qudit d | ∃ M ∈ opKerQ (revOp h), ∃ a : Fin d, w = fun b => M (a, b) }) = S := by
            have hL : Submodule.span ℂ { u : Qudit d | ∃ M ∈ opKerQ (revOp h), ∃ b : Fin d, u = fun a => M (a, b) } = RK := by
              congr 1; ext u; constructor
              · rintro ⟨M, hM, b, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h M).mp hM, b, rfl⟩
              · rintro ⟨M, hM, a, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h _).mpr hM, a, rfl⟩
            have hR : Submodule.span ℂ { w : Qudit d | ∃ M ∈ opKerQ (revOp h), ∃ a : Fin d, w = fun b => M (a, b) } = LK := by
              congr 1; ext w; constructor
              · rintro ⟨M, hM, a, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h M).mp hM, a, rfl⟩
              · rintro ⟨M, hM, b, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h _).mpr hM, b, rfl⟩
            rw [hL, hR, inf_comm]
          rw [hSrev]
          have hmap : (opKerQ (revOp h) ⊓ tensorSubspace ⊤ S).map swapMap.toLinearMap = KL := by
            ext M; constructor
            · rintro ⟨N, ⟨hN1, hN2⟩, rfl⟩
              refine ⟨(mem_opKerQ_revOp_iff h N).mp hN1, (mem_tensorSubspace_iff_slices S ⊤ _).mpr
                ⟨fun b => ((mem_tensorSubspace_iff_slices ⊤ S N).mp hN2).2 b, fun _ => trivial⟩⟩
            · rintro ⟨hM1, hM2⟩
              refine ⟨swapMap M, ⟨(mem_opKerQ_revOp_iff h _).mpr hM1, (mem_tensorSubspace_iff_slices ⊤ S _).mpr
                ⟨fun _ => trivial, fun a => ((mem_tensorSubspace_iff_slices S ⊤ M).mp hM2).1 a⟩⟩, rfl⟩
          have hfeq : Module.finrank ℂ ↥(opKerQ (revOp h) ⊓ tensorSubspace ⊤ S) = Module.finrank ℂ KL := by
            rw [← hmap]
            exact (Submodule.equivMapOfInjective swapMap.toLinearMap swapMap.injective _).finrank_eq
          rw [hfeq]; exact hKL_le2
        have hff := dimK_eq_three_support_step_all_d (revOp h) hrev_dimK hrev_dim3 hrev_KR_le2
        intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hff L)
      · -- Both `dim KR = 3` and `dim KL = 3`, so `opKerQ h ≤ tensorSubspace S S`!
        have hKR_eq : KR = opKerQ h := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
        have hKL_eq : KL = opKerQ h := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
        have hK_SS : opKerQ h ≤ tensorSubspace S S := by
          intro M hM
          have h1 : M ∈ tensorSubspace ⊤ S := (hKR_eq ▸ hM).2
          have h2 : M ∈ tensorSubspace S ⊤ := (hKL_eq ▸ hM).2
          exact (mem_tensorSubspace_iff_slices S S M).mpr
            ⟨((mem_tensorSubspace_iff_slices S ⊤ M).mp h2).1,
             ((mem_tensorSubspace_iff_slices ⊤ S M).mp h1).2⟩
        by_cases hS_lt : Module.finrank ℂ S < d
        · -- Strict dimension drop: restrict to `S` and apply strong induction hypothesis!
          obtain ⟨hS, hkerS_dim, hGS_dim, hlift, _, _⟩ := restrict_to_subspace h S rfl hK_SS
          have hffS := ih (Module.finrank ℂ S) hS_lt hS (by rw [hkerS_dim, hdimK])
            (by rw [hGS_dim 3 (by decide)]; exact hdim3)
          intro L; exact hlift L (hffS L)
        · -- `S = ⊤`, so `LK = RK = ⊤`!
          have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
            push Not at hS_lt
            have hle : Module.finrank ℂ S ≤ d := (Submodule.finrank_le _).trans (by simp [Qudit])
            have htot : Module.finrank ℂ (Qudit d) = d := by simp [Qudit]
            rw [htot]; omega)
          have hLK_top : LK = ⊤ := top_unique (hS_top ▸ inf_le_left)
          have hRK_top : RK = ⊤ := top_unique (hS_top ▸ inf_le_right)
          by_cases hd2 : d ≤ 2
          · by_cases hd2eq : d = 2
            · subst hd2eq
              have hrk : Module.finrank ℂ (rowSpaceQ h) = 1 := by
                have h1 := finrank_opKerQ_add_rowSpaceQ h; omega
              exact golod_shafarevich_1d_open_ff (by decide) h (by omega)
            · exfalso
              have h1 := finrank_opKerQ_add_rowSpaceQ h
              have : d ≤ 1 := by omega
              nlinarith
          · by_cases hd3 : d = 3
            · subst hd3
              exact qutrit_dimK_three_g3_ge_three_ff h hdimK hdim3
            · -- **`4 ≤ d` with `LK = RK = ⊤`!**
              have hd4 : 4 ≤ d := by omega
              let R := rowSpaceQ h
              have hdimA2 : Module.finrank ℂ (QuadAlg R 2) = 3 := by
                rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
                exact hdimK
              have hdimA3 : 3 ≤ Module.finrank ℂ (QuadAlg R 3) := by
                rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
              let bA2 : Module.Basis (Fin 3) ℂ (QuadAlg R 2) :=
                Module.finBasisOfFinrankEq ℂ (QuadAlg R 2) hdimA2
              let ML : Qudit d →ₗ[ℂ] Matrix (Fin 3) (Fin d) ℂ :=
                { toFun := fun z => Matrix.of fun i j => bA2.repr (algMul11 R z (Pi.single j 1)) i
                  map_add' := fun z₁ z₂ => by ext i j; simp [map_add]
                  map_smul' := fun c z => by ext i j; simp [map_smul] }
              let MR : Qudit d →ₗ[ℂ] Matrix (Fin 3) (Fin d) ℂ :=
                { toFun := fun z => Matrix.of fun i j => bA2.repr (algMul11 R (Pi.single j 1) z) i
                  map_add' := fun z₁ z₂ => by ext i j; simp [map_add]
                  map_smul' := fun c z => by ext i j; simp [map_smul] }
              have hML_spec : ∀ z y : Qudit d, ML z *ᵥ y = fun i => bA2.repr (algMul11 R z y) i := by
                intro z y; ext i
                have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : ℂ) := by
                  ext k; simp [Finset.sum_apply, Pi.single_apply]
                change (ML z *ᵥ y) i = bA2.coord i (algMul11 R z y)
                conv_rhs => rw [hy, map_sum, map_sum]
                simp only [Matrix.mulVec, dotProduct, ML, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
                  map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
              have hMR_spec : ∀ z x : Qudit d, MR z *ᵥ x = fun i => bA2.repr (algMul11 R x z) i := by
                intro z x; ext i
                have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℂ) := by
                  ext k; simp [Finset.sum_apply, Pi.single_apply]
                change (MR z *ᵥ x) i = bA2.coord i (algMul11 R x z)
                conv_rhs => rw [hx, map_sum, LinearMap.sum_apply, map_sum]
                simp only [Matrix.mulVec, dotProduct, MR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
                  map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
              -- Case I: Some `z` makes `ML z` or `MR z` have rank 3 (surjective!) → `two_step_twisted_assoc_plateau`!
              by_cases hML_surj : ∃ z : Qudit d, 3 ≤ Module.finrank ℂ (LinearMap.range (ML z).mulVecLin)
              · rcases hML_surj with ⟨z, hz3⟩
                have htop_r : LinearMap.range (ML z).mulVecLin = ⊤ :=
                  Submodule.eq_top_of_finrank_eq (by
                    have hle : Module.finrank ℂ (LinearMap.range (ML z).mulVecLin) ≤ 3 :=
                      (Submodule.finrank_le _).trans (by simp)
                    have htot : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
                    rw [htot]; omega)
                have hsurj_L1 : Function.Surjective (algMulL R 1 z) := by
                  intro q
                  have hmem : (fun i => bA2.repr q i) ∈ LinearMap.range (ML z).mulVecLin := by
                    rw [htop_r]; trivial
                  rcases hmem with ⟨y, hy⟩
                  refine ⟨(QuadIdeal R 1).mkQ (fun s => y (s 0)), ?_⟩
                  have heq_alg : algMulL R 1 z ((QuadIdeal R 1).mkQ (fun s => y (s 0))) = algMul11 R z y := by
                    change (QuadIdeal R 2).mkQ (mulLQ z (fun s => y (s 0))) =
                      (QuadIdeal R 2).mkQ (fun s => z (s 0) * y (s 1))
                    exact congr_arg _ (by ext s; simp [mulLQ, Fin.tail])
                  rw [heq_alg]
                  apply bA2.repr.injective; ext i
                  have h1 := congr_fun (hML_spec z y) i
                  rw [← h1]; exact congr_fun hy i
                have hpos2 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 2) := by
                  rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]; omega
                have hplat : Module.finrank ℂ (GroundSpace1DOpenQ h 2) ≤
                    Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
                  rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]; exact hdim3
                exact (two_step_twisted_assoc_plateau (L := 2) le_rfl h hpos2 z hsurj_L1 hplat).2
              · by_cases hMR_surj : ∃ z : Qudit d, 3 ≤ Module.finrank ℂ (LinearMap.range (MR z).mulVecLin)
                · rcases hMR_surj with ⟨z, hz3⟩
                  have htop_r : LinearMap.range (MR z).mulVecLin = ⊤ :=
                    Submodule.eq_top_of_finrank_eq (by
                      have hle : Module.finrank ℂ (LinearMap.range (MR z).mulVecLin) ≤ 3 :=
                        (Submodule.finrank_le _).trans (by simp)
                      have htot : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
                      rw [htot]; omega)
                  have hsurj_R1 : Function.Surjective (algMulR R 1 z) := by
                    intro q
                    have hmem : (fun i => bA2.repr q i) ∈ LinearMap.range (MR z).mulVecLin := by
                      rw [htop_r]; trivial
                    rcases hmem with ⟨x, hx⟩
                    refine ⟨(QuadIdeal R 1).mkQ (fun s => x (s 0)), ?_⟩
                    have heq_alg : algMulR R 1 z ((QuadIdeal R 1).mkQ (fun s => x (s 0))) = algMul11 R x z := by
                      change (QuadIdeal R 2).mkQ (mulRQ z (fun s => x (s 0))) =
                        (QuadIdeal R 2).mkQ (fun s => x (s 0) * z (s 1))
                      exact congr_arg _ (by ext s; simp [mulRQ, Fin.init])
                    rw [heq_alg]
                    apply bA2.repr.injective; ext i
                    have h1 := congr_fun (hMR_spec z x) i
                    rw [← h1]; exact congr_fun hx i
                  have hpos2 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 2) := by
                    rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]; omega
                  have hplat : Module.finrank ℂ (GroundSpace1DOpenQ h 2) ≤
                      Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
                    rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]; exact hdim3
                  exact (two_step_twisted_assoc_plateau_right (L := 2) le_rfl h hpos2 z hsurj_R1 hplat).2
                · -- Case II: BOTH `ML` and `MR` have rank `≤ 2` everywhere in `M_{3 × d}(ℂ)` (`d ≥ 4`)!
                  push Not at hML_surj hMR_surj
                  have hML_rk : ∀ z : Qudit d, Module.finrank ℂ (LinearMap.range (ML z).mulVecLin) ≤ 2 :=
                    fun z => by have := hML_surj z; omega
                  have hMR_rk : ∀ z : Qudit d, Module.finrank ℂ (LinearMap.range (MR z).mulVecLin) ≤ 2 :=
                    fun z => by have := hMR_surj z; omega
                  have hdot_mul0 : ∀ x y : Qudit d, algMul11 R x y = 0 →
                      ∀ M ∈ opKerQ h, ∑ a : Fin d, ∑ b : Fin d, x a * y b * M (a, b) = 0 := by
                    intro x y hxy M hM
                    have hmem : (fun s : Fin 2 → Fin d => x (s 0) * y (s 1)) ∈ QuadIdeal R 2 := by
                      change Submodule.Quotient.mk (fun s : Fin 2 → Fin d => x (s 0) * y (s 1)) = 0 at hxy
                      exact (Submodule.Quotient.mk_eq_zero _).mp hxy
                    have hΦ : (fun s : Fin 2 → Fin d => M (s 0, s 1)) ∈ GroundSpace1DOpenQ h 2 := by
                      intro i hi; have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
                      subst hi0
                      rw [applyTwoSiteQ_eq_zero_iff h (by intro e; have := congr_arg Fin.val e; simp at this)]
                      intro t; convert hM using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ]
                    have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hmem hΦ
                    let e2 : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
                      { toFun := fun p => ![p.1, p.2], invFun := fun s => (s 0, s 1),
                        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun s => by funext i; fin_cases i <;> rfl }
                    have hs := (Fintype.sum_equiv e2 _ _ fun _ => rfl).trans h0
                    simpa [dotProduct, Fintype.sum_prod_type, e2] using hs
                  have hleft_ann : ∀ z : Qudit d, (∀ y : Qudit d, algMul11 R z y = 0) → z = 0 := by
                    intro z hz
                    have hperp : ∀ u ∈ LK, z ⬝ᵥ u = 0 := by
                      intro u hu
                      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
                      · rintro _ ⟨M, hM, b, rfl⟩
                        have h0 := hdot_mul0 z (Pi.single b 1) (hz (Pi.single b 1)) M hM
                        simpa [dotProduct, Pi.single_apply] using h0
                      · simp
                      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
                      · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
                    ext a; have ha := hperp (Pi.single a 1) (by rw [hLK_top]; trivial)
                    simpa [dotProduct, Pi.single_apply] using ha
                  have hright_ann : ∀ y : Qudit d, (∀ z : Qudit d, algMul11 R z y = 0) → y = 0 := by
                    intro y hy
                    have hperp : ∀ w ∈ RK, y ⬝ᵥ w = 0 := by
                      intro w hw
                      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
                      · rintro _ ⟨M, hM, a, rfl⟩
                        have h0 := hdot_mul0 (Pi.single a 1) y (hy (Pi.single a 1)) M hM
                        simpa [dotProduct, Pi.single_apply] using h0
                      · simp
                      · intro x y' _ _ hx hy'; rw [dotProduct_add, hx, hy', add_zero]
                      · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
                    ext b; have hb := hperp (Pi.single b 1) (by rw [hRK_top]; trivial)
                    simpa [dotProduct, Pi.single_apply] using hb
                  have hML_no_right : ∀ v : Qudit d, (∀ z : Qudit d, ML z *ᵥ v = 0) → v = 0 := by
                    intro v hv; refine hright_ann v fun z => bA2.repr.injective ?_
                    ext i; have h := congr_fun (hML_spec z v) i; rw [hv z] at h; simpa using h.symm
                  have hMR_no_right : ∀ v : Qudit d, (∀ z : Qudit d, MR z *ᵥ v = 0) → v = 0 := by
                    intro v hv; refine hleft_ann v fun z => bA2.repr.injective ?_
                    ext i; have h := congr_fun (hMR_spec z v) i; rw [hv z] at h; simpa using h.symm
                  have hno_left_gen : ∀ u : Qudit 3,
                      (∀ x y : Qudit d, u ⬝ᵥ (fun i => bA2.repr (algMul11 R x y) i) = 0) → u = 0 := by
                    intro u hu
                    let η : QuadAlg R 2 →ₗ[ℂ] ℂ :=
                      { toFun := fun q => u ⬝ᵥ (fun i => bA2.repr q i)
                        map_add' := fun q₁ q₂ => by simp [dotProduct, mul_add, Finset.sum_add_distrib]
                        map_smul' := fun c q => by simp [dotProduct, Finset.mul_sum, mul_left_comm] }
                    have hη0 : ∀ q : QuadAlg R 2, η q = 0 := by
                      intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) q
                      have hφ_exp : φ = ∑ p : Fin d × Fin d,
                          φ ![p.1, p.2] • (fun s : Fin 2 → Fin d =>
                            (Pi.single p.1 (1 : ℂ) : Qudit d) (s 0) * (Pi.single p.2 (1 : ℂ) : Qudit d) (s 1)) := by
                        ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                        rw [Finset.sum_eq_single (s 0, s 1)]
                        · have hs : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
                          simp [hs]
                        · intro ⟨a, b⟩ _ hne
                          by_cases ha : s 0 = a
                          · have hb : s 1 ≠ b := fun e => hne (Prod.ext ha.symm e.symm)
                            simp [ha, hb]
                          · simp [Pi.single_apply, ha]
                        · intro hm; exact absurd (Finset.mem_univ _) hm
                      rw [hφ_exp, map_sum, map_sum]
                      refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
                      have h0 : η ((QuadIdeal R 2).mkQ fun s =>
                          (Pi.single a (1 : ℂ) : Qudit d) (s 0) * (Pi.single b (1 : ℂ) : Qudit d) (s 1)) = 0 :=
                        hu (Pi.single a 1) (Pi.single b 1)
                      rw [map_smul, map_smul, smul_eq_mul, h0, mul_zero]
                    ext i; have hi := hη0 (bA2 i); simpa [η, dotProduct, Finsupp.single_apply] using hi
                  have hML_no_left : ∀ u : Qudit 3, (∀ z : Qudit d, (ML z)ᵀ *ᵥ u = 0) → u = 0 := by
                    intro u hu; refine hno_left_gen u fun z y => ?_
                    rw [← hML_spec z y]
                    have hcomm : u ⬝ᵥ (ML z *ᵥ y) = ((ML z)ᵀ *ᵥ u) ⬝ᵥ y := by
                      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
                    rw [hcomm, hu z, zero_dotProduct]
                  have hMR_no_left : ∀ u : Qudit 3, (∀ z : Qudit d, (MR z)ᵀ *ᵥ u = 0) → u = 0 := by
                    intro u hu; refine hno_left_gen u fun x z => ?_
                    rw [← hMR_spec z x]
                    have hcomm : u ⬝ᵥ (MR z *ᵥ x) = ((MR z)ᵀ *ᵥ u) ⬝ᵥ x := by
                      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
                    rw [hcomm, hu z, zero_dotProduct]
                  obtain ⟨U, hdimU, wVec, hL_comp_vec⟩ :=
                    rank_le_two_mat3_space_classification hd4 ML hML_rk hML_no_right hML_no_left
                  obtain ⟨U', hdimU', w'Vec, hR_comp_vec⟩ :=
                    rank_le_two_mat3_space_classification hd4 MR hMR_rk hMR_no_right hMR_no_left
                  let w : QuadAlg R 2 := bA2.repr.symm (Finsupp.equivFunOnFinite.symm wVec)
                  let w' : QuadAlg R 2 := bA2.repr.symm (Finsupp.equivFunOnFinite.symm w'Vec)
                  have hL_comp : ∀ z : Qudit d, ∀ u ∈ U, algMul11 R z u ∈ Submodule.span ℂ {w} := by
                    intro z u hu
                    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_comp_vec z u hu)
                    rw [Submodule.mem_span_singleton]; refine ⟨c, ?_⟩
                    apply bA2.repr.injective; ext i
                    have hw : bA2.repr w i = wVec i := by
                      change (bA2.repr (bA2.repr.symm (Finsupp.equivFunOnFinite.symm wVec))) i = wVec i
                      rw [LinearEquiv.apply_symm_apply]; rfl
                    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hw]
                    exact congr_fun (hc.trans (hML_spec z u)) i
                  have hR_comp : ∀ u' ∈ U', ∀ z : Qudit d, algMul11 R u' z ∈ Submodule.span ℂ {w'} := by
                    intro u' hu' z
                    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hR_comp_vec z u' hu')
                    rw [Submodule.mem_span_singleton]; refine ⟨c, ?_⟩
                    apply bA2.repr.injective; ext i
                    have hw' : bA2.repr w' i = w'Vec i := by
                      change (bA2.repr (bA2.repr.symm (Finsupp.equivFunOnFinite.symm w'Vec))) i = w'Vec i
                      rw [LinearEquiv.apply_symm_apply]; rfl
                    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hw']
                    exact congr_fun (hc.trans (hMR_spec z u')) i
                  rcases compression_pair_all_d_ff_or_small (by omega) h hdimA2 U U' hdimU hdimU' w w' hL_comp hR_comp with
                    ⟨v, hv_ne, hvv⟩ | hle1
                  · exact isFF1DOpenQ_of_tensorSelf_mem hv_ne hvv
                  · exfalso; change Module.finrank ℂ (QuadAlg R 3) ≤ 1 at hle1; omega

/-- **Exact Arbitrary-`d` `dim K ≤ 3` 1D Open Cutoff Upper Bound (`= 5`, ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY two-qudit interaction `h : TwoQuditOp d` with
    `finrank ℂ (opKerQ h) ≤ 3` (equivalently `rank(h) ≥ d² - 3`), 1D open frustration-freeness at
    length `L = 5` implies 1D open frustration-freeness for EVERY chain length `L : ℕ`! -/
theorem cutoff_1d_open_dimK_le_three {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) ≤ 3) (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases hle2 : Module.finrank ℂ (opKerQ h) ≤ 2
  · exact cutoff_1d_open_dimK_le_two h hle2 (isFF1DOpenQ_mono (by omega) h5)
  · have hdimK3 : Module.finrank ℂ (opKerQ h) = 3 := by omega
    have h3 : IsFF1DOpenQ h 3 := isFF1DOpenQ_mono (by omega) h5
    have h4 : IsFF1DOpenQ h 4 := isFF1DOpenQ_mono (by omega) h5
    have hg3_pos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
      (isFF1DOpenQ_iff_finrank_pos h 3).mp h3
    have hg4_pos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
      (isFF1DOpenQ_iff_finrank_pos h 4).mp h4
    by_cases hg3_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (by omega) h hg3_1 h4).1
    · by_cases hg3_2 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2
      · by_cases hg4_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 1
        · exact (dim_groundSpace_eq_one_plateau_ff (by omega) h hg4_1 h5).1
        · exact (dim_groundSpace_eq_two_two_step_plateau (by omega) h hg3_2
            (show 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (3 + 1)) by
              change 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4); omega)).2
      · exact dimK_eq_three_g3_ge_three_ff_all_d h hdimK3 (by omega)

/-- Helper: cyclic shift of a periodic 4-ring ground state is again a periodic 4-ring ground state (ALL `d`). -/
private lemma shift_periodic4_all_d {d : ℕ} {h : TwoQuditOp d} {ψ : QState d (Fin 4)}
    (hsat : ∀ i : Fin 4, applyTwoSiteQ h i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ ψ = 0) :
    ∀ i : Fin 4, applyTwoSiteQ h i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      (fun s => ψ (fun k => s ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)) = 0 := by
  let rot : Equiv.Perm (Fin 4) :=
    { toFun := fun k => ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
      invFun := fun k => ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      left_inv := fun k => by fin_cases k <;> decide
      right_inv := fun k => by fin_cases k <;> decide }
  intro i
  have hne : i ≠ ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  let j : Fin 4 := rot.symm i
  have hnej : j ≠ ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
    have h4 : ∀ k : Fin 4, k ≠ ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := fun k => by fin_cases k <;> decide
    exact h4 j
  have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ).mp (hsat j)) (t ∘ rot)
  have hslice : sliceQ (fun s => ψ (s ∘ rot)) i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ t =
      sliceQ ψ j ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ (t ∘ rot) := by
    ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg ψ; funext k
    fin_cases i <;> fin_cases k <;> simp [j, rot, setTwoQ]
  change sliceQ (fun s => ψ (s ∘ rot)) i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ t ∈ opKerQ h
  rw [hslice]; exact hsatj

/-- Arbitrary-`d` `dim G_3 = 2, dim G_4 = 1, IsFF1DPeriodicQ h 4 → ∀ L, IsFF1DOpenQ h L`. -/
private lemma g3_two_g4_one_per4_ff_all_d {d : ℕ} (h : TwoQuditOp d)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 1)
    (hper4 : IsFF1DPeriodicQ h 4) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  rcases hper4 with ⟨Ψ, hΨ_ne, hΨ_sat⟩
  have hΨ_mem4 : Ψ ∈ GroundSpace1DOpenQ h 4 := fun i hi => by
    have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact hΨ_sat i
  let TΨ : QState d (Fin 4) := fun s => Ψ (fun k => s ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
  have hTΨ_mem4 : TΨ ∈ GroundSpace1DOpenQ h 4 := fun i hi => by
    have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact shift_periodic4_all_d hΨ_sat i
  have hTΨ_eq : ∃ lam : ℂ, lam ≠ 0 ∧ TΨ = lam • Ψ := by
    let b4 : Module.Basis (Fin 1) ℂ (GroundSpace1DOpenQ h 4) :=
      Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h 4) hdim4
    have hspan4 : ∀ φ ∈ GroundSpace1DOpenQ h 4, ∃ c : ℂ, φ = c • (b4 0).val := fun φ hφ => by
      refine ⟨b4.repr ⟨φ, hφ⟩ 0, ?_⟩
      have h1 := (b4.sum_repr ⟨φ, hφ⟩).symm; rw [Fin.sum_univ_one] at h1
      exact congr_arg Subtype.val h1
    obtain ⟨c1, hc1⟩ := hspan4 Ψ hΨ_mem4
    obtain ⟨c2, hc2⟩ := hspan4 TΨ hTΨ_mem4
    have hc1_ne : c1 ≠ 0 := by intro h0; apply hΨ_ne; rw [hc1, h0, zero_smul]
    have hTΨ_ne : TΨ ≠ 0 := by
      intro h0; apply hΨ_ne; ext s
      have h1 := congr_fun h0 (fun k => s ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
      have heq : (fun k : Fin 4 => s ⟨(((k.val + 3) % 4) + 1) % 4, Nat.mod_lt _ (by decide)⟩) = s := by
        funext k; fin_cases k <;> rfl
      change Ψ (fun k => s ⟨(((k.val + 3) % 4) + 1) % 4, Nat.mod_lt _ (by decide)⟩) = 0 at h1
      rwa [heq] at h1
    have hc2_ne : c2 ≠ 0 := by intro h0; apply hTΨ_ne; rw [hc2, h0, zero_smul]
    refine ⟨c2 * c1⁻¹, mul_ne_zero hc2_ne (inv_ne_zero hc1_ne), ?_⟩
    rw [hc2, hc1, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one]
  rcases hTΨ_eq with ⟨lam, hlam_ne, hTΨ_lam⟩
  let fib0 : (Fin 3 → Fin d) → Qudit d := fun t a => Ψ (Fin.cons a t)
  let S : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range fib0)
  have hdimS_le2 : Module.finrank ℂ S ≤ 2 := by
    let b3 : Module.Basis (Fin 2) ℂ (GroundSpace1DOpenQ h 3) :=
      Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h 3) hdim3
    let x0 : Qudit d := fun a => b3.repr ⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ_mem4 a⟩ 0
    let x1 : Qudit d := fun a => b3.repr ⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ_mem4 a⟩ 1
    let g2 : (Fin 2 → ℂ) →ₗ[ℂ] Qudit d :=
      { toFun := fun c => c 0 • x0 + c 1 • x1
        map_add' := fun c₁ c₂ => by ext a; simp; ring
        map_smul' := fun r c => by ext a; simp; ring }
    have hS_le : S ≤ LinearMap.range g2 := by
      rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
      refine ⟨![(b3 0).val t, (b3 1).val t], ?_⟩; ext a
      have h1 := (b3.sum_repr ⟨fun t' => Ψ (Fin.cons a t'), cons_mem_groundSpace1DOpenQ hΨ_mem4 a⟩).symm
      rw [Fin.sum_univ_two] at h1
      have h2 := congr_fun (congr_arg Subtype.val h1) t
      simp only [g2, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        fib0, x0, x1] at h2 ⊢
      linear_combination h2.symm
    calc Module.finrank ℂ S ≤ Module.finrank ℂ (LinearMap.range g2) := Submodule.finrank_mono hS_le
      _ ≤ Module.finrank ℂ (Fin 2 → ℂ) := LinearMap.finrank_range_le g2
      _ = 2 := by simp
  -- If `d ≤ 1`, then `dim G_3 ≤ 1 < 2`, impossible! So `2 ≤ d`, hence `S` extends to a 2D subspace `S2`!
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d ≤ 1 := by omega
    have hcard : Fintype.card (Fin 3 → Fin d) ≤ 1 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      interval_cases d <;> decide
    have hle1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 1 := by
      calc Module.finrank ℂ (GroundSpace1DOpenQ h 3)
          ≤ Module.finrank ℂ (QState d (Fin 3)) := Submodule.finrank_le _
        _ = Fintype.card (Fin 3 → Fin d) := Module.finrank_fintype_fun_eq_card ℂ
        _ ≤ 1 := hcard
    omega
  have hex_S2 : ∃ S2 : Submodule ℂ (Qudit d), S ≤ S2 ∧ Module.finrank ℂ S2 = 2 := by
    by_cases h2 : Module.finrank ℂ S = 2
    · exact ⟨S, le_rfl, h2⟩
    · obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
      have hsum := Submodule.finrank_add_eq_of_isCompl hS'
      have hdimd : Module.finrank ℂ (Qudit d) = d := by simp [Qudit]
      rw [hdimd] at hsum
      let bS' := Module.finBasis ℂ S'
      let k_add := 2 - Module.finrank ℂ S
      have hk_le : k_add ≤ Module.finrank ℂ S' := by omega
      let T : Submodule ℂ (Qudit d) :=
        Submodule.span ℂ (Set.range fun j : Fin k_add => (bS' ⟨j.val, by omega⟩ : Qudit d))
      have hT_le : T ≤ S' := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (bS' ⟨j.val, by omega⟩).2
      have hT_li : LinearIndependent ℂ (fun j : Fin k_add => (bS' ⟨j.val, by omega⟩ : Qudit d)) := by
        have h1 : LinearIndependent ℂ (fun j : Fin k_add => bS' ⟨j.val, by omega⟩) :=
          bS'.linearIndependent.comp (fun j : Fin k_add => (⟨j.val, by omega⟩ : Fin (Module.finrank ℂ S')))
            (fun _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))
        exact h1.map' S'.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      have hT_dim : Module.finrank ℂ T = k_add := by
        rw [finrank_span_eq_card hT_li, Fintype.card_fin]
      have hinf : S ⊓ T = ⊥ := by
        rw [eq_bot_iff]; exact (inf_le_inf_left S hT_le).trans hS'.disjoint.le_bot
      refine ⟨S ⊔ T, le_sup_left, ?_⟩
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq S T
      rw [hinf, finrank_bot, add_zero, hT_dim] at hsup
      omega
  rcases hex_S2 with ⟨S2, hS_le_S2, hdimS2⟩
  have hfib_all : ∀ (a b c : Fin d),
      (fun x => Ψ ![x, a, b, c]) ∈ S2 ∧
      (fun x => Ψ ![a, x, b, c]) ∈ S2 ∧
      (fun x => Ψ ![a, b, x, c]) ∈ S2 ∧
      (fun x => Ψ ![a, b, c, x]) ∈ S2 := by
    have hT : ∀ s0 s1 s2 s3 : Fin d, Ψ ![s3, s0, s1, s2] = lam * Ψ ![s0, s1, s2, s3] := fun s0 s1 s2 s3 => by
      have h1 := congr_fun hTΨ_lam ![s0, s1, s2, s3]
      have hvec : (fun k : Fin 4 => ![s0, s1, s2, s3] ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩) =
          ![s3, s0, s1, s2] := by funext k; fin_cases k <;> rfl
      change Ψ (fun k => ![s0, s1, s2, s3] ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩) =
        lam * Ψ ![s0, s1, s2, s3] at h1
      rwa [hvec] at h1
    intro a b c
    have h0 : (fun x => Ψ ![x, a, b, c]) ∈ S2 := hS_le_S2 (Submodule.subset_span ⟨![a, b, c], rfl⟩)
    refine ⟨h0, ?_, ?_, ?_⟩
    · have heq : (fun x => Ψ ![a, x, b, c]) = lam • (fun x => Ψ ![x, b, c, a]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]; exact hT x b c a
      rw [heq]; exact S2.smul_mem _ (hS_le_S2 (Submodule.subset_span ⟨![b, c, a], rfl⟩))
    · have heq : (fun x => Ψ ![a, b, x, c]) = (lam * lam) • (fun x => Ψ ![x, c, a, b]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT b x c a; have h2 := hT x c a b
        linear_combination h1 + lam * h2
      rw [heq]; exact S2.smul_mem _ (hS_le_S2 (Submodule.subset_span ⟨![c, a, b], rfl⟩))
    · have heq : (fun x => Ψ ![a, b, c, x]) = lam⁻¹ • (fun x => Ψ ![x, a, b, c]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT a b c x; field_simp [hlam_ne]; linear_combination h1.symm
      rw [heq]; exact S2.smul_mem lam⁻¹ h0
  let K_res : Submodule ℂ (TwoQudit d) := opKerQ h ⊓ tensorSubspace S2 S2
  let h_res : TwoQuditOp d := opOfSubspace K_res
  have hker_res : opKerQ h_res = K_res := opKerQ_opOfSubspace K_res
  have hres_ff4 : IsFF1DOpenQ h_res 4 := by
    refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h_res hne]; intro t; rw [hker_res]
    refine ⟨((applyTwoSiteQ_eq_zero_iff h hne Ψ).mp (hΨ_mem4 i hi)) t, ?_⟩
    show sliceQ Ψ i ⟨i.val + 1, hi⟩ t ∈ tensorSubspace S2 S2
    rw [mem_tensorSubspace_iff_slices]
    fin_cases i
    · dsimp only; refine ⟨fun b => ?_, fun a => ?_⟩
      · convert (hfib_all b (t 2) (t 3)).1 using 1
        ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert (hfib_all a (t 2) (t 3)).2.1 using 1
        ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    · dsimp only; refine ⟨fun b => ?_, fun a => ?_⟩
      · convert (hfib_all (t 0) b (t 3)).2.1 using 1
        ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert (hfib_all (t 0) a (t 3)).2.2.1 using 1
        ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    · dsimp only; refine ⟨fun b => ?_, fun a => ?_⟩
      · convert (hfib_all (t 0) (t 1) b).2.2.1 using 1
        ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert (hfib_all (t 0) (t 1) a).2.2.2 using 1
        ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    · simp at hi
  obtain ⟨hS, _, _, hlift, hiffO, _⟩ :=
    restrict_to_subspace h_res S2 hdimS2 (by rw [hker_res]; exact inf_le_right)
  have hS_ff4 : IsFF1DOpen hS 4 := (isFF1DOpenQ_two_iff hS 4).mp ((hiffO 4 (by decide)).mpr hres_ff4)
  have hS_all := cutoff_1d_open_upper hS hS_ff4
  intro L
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hker_res]; exact inf_le_left)
    (hlift L ((isFF1DOpenQ_two_iff hS L).mpr (hS_all L)))

/-- **Exact Arbitrary-`d` `dim K ≤ 3` 1D Periodic Cutoff Upper Bound (`= 4`, ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY two-qudit interaction `h : TwoQuditOp d` with
    `finrank ℂ (opKerQ h) ≤ 3`, 1D periodic frustration-freeness on a 4-ring (`IsFF1DPeriodicQ h 4`)
    implies 1D open frustration-freeness for EVERY chain length `L : ℕ`! -/
theorem cutoff_1d_periodic_dimK_le_three {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) ≤ 3) (hper4 : IsFF1DPeriodicQ h 4) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have hopen4 : IsFF1DOpenQ h 4 := by
    rcases hper4 with ⟨ψ, hψ, hsat⟩
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact hsat i
  by_cases hle2 : Module.finrank ℂ (opKerQ h) ≤ 2
  · exact cutoff_1d_open_dimK_le_two h hle2 hopen4
  · have hdimK3 : Module.finrank ℂ (opKerQ h) = 3 := by omega
    have hpos3 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
      (isFF1DOpenQ_iff_finrank_pos h 3).mp (isFF1DOpenQ_mono (by decide : 3 ≤ 4) hopen4)
    have hpos4 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
      (isFF1DOpenQ_iff_finrank_pos h 4).mp hopen4
    by_cases h3eq1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h3eq1 hopen4).1
    · by_cases h3ge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)
      · exact dimK_eq_three_g3_ge_three_ff_all_d h hdimK3 h3ge3
      · have hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2 := by omega
        by_cases h4ge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4)
        · exact (dim_groundSpace_eq_two_two_step_plateau (by decide) h hdim3 h4ge2).2
        · exact g3_two_g4_one_per4_ff_all_d h hdim3 (by omega) hper4

/-- Helper: zero-pad any qutrit operator `h₃ : TwoQuditOp 3` into `TwoQuditOp d` (`3 ≤ d`), preserving
    `PosSemidef`, `finrank (opKerQ)`, `IsFF1DOpenQ` (`L ≥ 2`), and `IsFF1DPeriodicQ` (`L ≥ 2`). -/
private lemma pad_op_from_three {d : ℕ} (hd : 3 ≤ d) (h₃ : TwoQuditOp 3) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      Module.finrank ℂ (opKerQ h) = Module.finrank ℂ (opKerQ h₃) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF1DOpenQ h L ↔ IsFF1DOpenQ h₃ L)) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ IsFF1DPeriodicQ h₃ L)) := by
  classical
  let emb : TwoQudit 3 →ₗ[ℂ] TwoQudit d :=
    { toFun := fun v p => if h1 : p.1.val < 3 then if h2 : p.2.val < 3 then v (⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩) else 0 else 0
      map_add' := fun u v => by ext ⟨a, b⟩; dsimp only; by_cases h1 : a.val < 3 <;> by_cases h2 : b.val < 3 <;> simp [h1, h2]
      map_smul' := fun c v => by ext ⟨a, b⟩; dsimp only; by_cases h1 : a.val < 3 <;> by_cases h2 : b.val < 3 <;> simp [h1, h2] }
  have hemb_inj : Function.Injective emb := by
    intro u v huv; ext ⟨a, b⟩
    have h1 := congr_fun huv (⟨a.val, by omega⟩, ⟨b.val, by omega⟩)
    simpa [emb, a.isLt, b.isLt] using h1
  let K : Submodule ℂ (TwoQudit d) := (opKerQ h₃).map emb
  obtain ⟨h, h_psd, hker⟩ : ∃ h : TwoQuditOp d, h.PosSemidef ∧ opKerQ h = K :=
    ⟨opOfSubspace K, opOfSubspace_posSemidef K, opKerQ_opOfSubspace K⟩
  have hdim : Module.finrank ℂ (opKerQ h) = Module.finrank ℂ (opKerQ h₃) := by
    rw [hker]
    exact (Submodule.equivMapOfInjective emb hemb_inj (opKerQ h₃)).finrank_eq.symm
  have hmem_emb : ∀ v : TwoQudit d, v ∈ K →
      (∀ a b : Fin d, ¬ (a.val < 3 ∧ b.val < 3) → v (a, b) = 0) ∧
      (fun p : Fin 3 × Fin 3 => v (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) ∈ opKerQ h₃ := by
    rintro v ⟨u, hu, rfl⟩
    refine ⟨fun a b hnot => ?_, ?_⟩
    · dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnot
      · rfl
      · rfl
    · have heq : (fun p : Fin 3 × Fin 3 => emb u (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) = u := by
        ext ⟨a, b⟩; simp [emb, a.isLt, b.isLt]
      rwa [heq]
  refine ⟨h, h_psd, hdim, fun L hL => ?_, fun L hL => ?_⟩
  · constructor
    · rintro ⟨ψ, hψ_ne, hsat⟩
      let φ : QState 3 (Fin L) := fun s => ψ (fun k => ⟨(s k).val, by omega⟩)
      have hψ_supp : ∀ s : Fin L → Fin d, (∃ k : Fin L, ¬ (s k).val < 3) → ψ s = 0 := by
        rintro s ⟨k, hk⟩
        by_cases hk1 : k.val + 1 < L
        · have hne : k ≠ ⟨k.val + 1, hk1⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsl := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat k hk1)) s
          rw [hker] at hsl
          have h0 := (hmem_emb _ hsl).1 (s k) (s ⟨k.val + 1, hk1⟩) (fun ⟨h1, _⟩ => hk h1)
          simpa [sliceQ, setTwoQ_self] using h0
        · have hkpos : 0 < k.val := by have := k.isLt; omega
          let k' : Fin L := ⟨k.val - 1, by omega⟩
          have hk'1 : k'.val + 1 < L := by dsimp [k']; omega
          have hkeq : (⟨k'.val + 1, hk'1⟩ : Fin L) = k := Fin.ext (by dsimp [k']; omega)
          have hne : k' ≠ ⟨k'.val + 1, hk'1⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsl := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat k' hk'1)) s
          rw [hker] at hsl
          have h0 := (hmem_emb _ hsl).1 (s k') (s ⟨k'.val + 1, hk'1⟩) (fun ⟨_, h2⟩ => hk (hkeq ▸ h2))
          simpa [sliceQ, setTwoQ_self] using h0
      have hφ_ne : φ ≠ 0 := by
        intro h0; apply hψ_ne; ext s
        by_cases hall : ∀ k : Fin L, (s k).val < 3
        · have h1 := congr_fun h0 (fun k => ⟨(s k).val, hall k⟩)
          simpa [φ] using h1
        · push Not at hall; rcases hall with ⟨k, hk⟩; exact hψ_supp s ⟨k, by omega⟩
      refine ⟨φ, hφ_ne, fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h₃ hne]; intro t
      have hsl := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat i hi)) (fun k => ⟨(t k).val, by omega⟩)
      rw [hker] at hsl
      convert (hmem_emb _ hsl).2 using 1
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext k; simp only [setTwoQ]; split_ifs <;> rfl
    · rintro ⟨φ, hφ_ne, hsat⟩
      let ψ : QState d (Fin L) := fun s =>
        if hs : ∀ k : Fin L, (s k).val < 3 then φ (fun k => ⟨(s k).val, hs k⟩) else 0
      have hψ_ne : ψ ≠ 0 := by
        intro h0; apply hφ_ne; ext t
        have h1 := congr_fun h0 (fun k => ⟨(t k).val, by omega⟩)
        have hall : ∀ k : Fin L, ((⟨(t k).val, by omega⟩ : Fin d).val < 3) := fun k => (t k).isLt
        simpa [ψ, hall] using h1
      refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; rw [hker]
      by_cases hother : ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → (t k).val < 3
      · let t3 : Fin L → Fin 3 := fun k =>
          if h1 : k = i then 0 else if h2 : k = ⟨i.val + 1, hi⟩ then 0 else ⟨(t k).val, hother k h1 h2⟩
        refine ⟨sliceQ φ i ⟨i.val + 1, hi⟩ t3, ((applyTwoSiteQ_eq_zero_iff h₃ hne φ).mp (hsat i hi)) t3, ?_⟩
        ext ⟨a, b⟩
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, sliceQ, ψ]
        by_cases ha : a.val < 3
        · by_cases hb : b.val < 3
          · have hall : ∀ k : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b k).val < 3 := by
              intro k; simp only [setTwoQ]; split_ifs with h1 h2
              · exact ha
              · exact hb
              · exact hother k h1 h2
            simp only [ha, hb, hall, implies_true, ↓reduceDIte]
            congr 1; funext k; simp only [setTwoQ, t3]; split_ifs <;> rfl
          · have hnot : ¬ ∀ k : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b k).val < 3 := fun hall =>
              hb (by simpa [setTwoQ_second _ hne] using hall ⟨i.val + 1, hi⟩)
            simp [ha, hb, hnot]
        · have hnot : ¬ ∀ k : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b k).val < 3 := fun hall =>
            ha (by simpa [setTwoQ_first] using hall i)
          simp [ha, hnot]
      · push Not at hother; rcases hother with ⟨k₀, hk1, hk2, hk3⟩
        have hzero : sliceQ ψ i ⟨i.val + 1, hi⟩ t = 0 := by
          ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
          have hnot : ¬ ∀ k : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b k).val < 3 := fun hall => by
            have h1 := hall k₀; simp [setTwoQ, hk1, hk2] at h1; omega
          simp [hnot]
        rw [hzero]; exact K.zero_mem
  · constructor
    · rintro ⟨ψ, hψ_ne, hsat⟩
      let φ : QState 3 (Fin L) := fun s => ψ (fun k => ⟨(s k).val, by omega⟩)
      have hψ_supp : ∀ s : Fin L → Fin d, (∃ k : Fin L, ¬ (s k).val < 3) → ψ s = 0 := by
        rintro s ⟨k, hk⟩
        let k1 : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        have hne : k ≠ k1 := by
          intro e; have hv := congr_arg Fin.val e; dsimp [k1] at hv
          by_cases hlt : k.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : k.val + 1 = L := by omega
            rw [this, Nat.mod_self] at hv; omega
        have hsl := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat k)) s
        rw [hker] at hsl
        have h0 := (hmem_emb _ hsl).1 (s k) (s k1) (fun ⟨h1, _⟩ => hk h1)
        simpa [sliceQ, setTwoQ_self] using h0
      have hφ_ne : φ ≠ 0 := by
        intro h0; apply hψ_ne; ext s
        by_cases hall : ∀ k : Fin L, (s k).val < 3
        · have h1 := congr_fun h0 (fun k => ⟨(s k).val, hall k⟩)
          simpa [φ] using h1
        · push Not at hall; rcases hall with ⟨k, hk⟩; exact hψ_supp s ⟨k, by omega⟩
      refine ⟨φ, hφ_ne, fun i => ?_⟩
      let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ i1 := by
        intro e; have hv := congr_arg Fin.val e; dsimp [i1] at hv
        by_cases hlt : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
      rw [applyTwoSiteQ_eq_zero_iff h₃ hne]; intro t
      have hsl := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat i)) (fun k => ⟨(t k).val, by omega⟩)
      rw [hker] at hsl
      convert (hmem_emb _ hsl).2 using 1
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext k; simp only [setTwoQ]; split_ifs <;> rfl
    · rintro ⟨φ, hφ_ne, hsat⟩
      let ψ : QState d (Fin L) := fun s =>
        if hs : ∀ k : Fin L, (s k).val < 3 then φ (fun k => ⟨(s k).val, hs k⟩) else 0
      have hψ_ne : ψ ≠ 0 := by
        intro h0; apply hφ_ne; ext t
        have h1 := congr_fun h0 (fun k => ⟨(t k).val, by omega⟩)
        have hall : ∀ k : Fin L, ((⟨(t k).val, by omega⟩ : Fin d).val < 3) := fun k => (t k).isLt
        simpa [ψ, hall] using h1
      refine ⟨ψ, hψ_ne, fun i => ?_⟩
      let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ i1 := by
        intro e; have hv := congr_arg Fin.val e; dsimp [i1] at hv
        by_cases hlt : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
      rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; rw [hker]
      by_cases hother : ∀ k : Fin L, k ≠ i → k ≠ i1 → (t k).val < 3
      · let t3 : Fin L → Fin 3 := fun k =>
          if h1 : k = i then 0 else if h2 : k = i1 then 0 else ⟨(t k).val, hother k h1 h2⟩
        refine ⟨sliceQ φ i i1 t3, ((applyTwoSiteQ_eq_zero_iff h₃ hne φ).mp (hsat i)) t3, ?_⟩
        ext ⟨a, b⟩
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, sliceQ, ψ]
        by_cases ha : a.val < 3
        · by_cases hb : b.val < 3
          · have hall : ∀ k : Fin L, (setTwoQ t i i1 a b k).val < 3 := by
              intro k; simp only [setTwoQ]; split_ifs with h1 h2
              · exact ha
              · exact hb
              · exact hother k h1 h2
            simp only [ha, hb, hall, implies_true, ↓reduceDIte]
            congr 1; funext k; simp only [setTwoQ, t3]; split_ifs <;> rfl
          · have hnot : ¬ ∀ k : Fin L, (setTwoQ t i i1 a b k).val < 3 := fun hall =>
              hb (by simpa [setTwoQ_second _ hne] using hall i1)
            simp [ha, hb, hnot]
        · have hnot : ¬ ∀ k : Fin L, (setTwoQ t i i1 a b k).val < 3 := fun hall =>
            ha (by simpa [setTwoQ_first] using hall i)
          simp [ha, hnot]
      · push Not at hother; rcases hother with ⟨k₀, hk1, hk2, hk3⟩
        have hzero : sliceQ ψ i i1 t = 0 := by
          ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
          have hnot : ¬ ∀ k : Fin L, (setTwoQ t i i1 a b k).val < 3 := fun hall => by
            have h1 := hall k₀; simp [setTwoQ, hk1, hk2] at h1; omega
          simp [hnot]
        rw [hzero]; exact K.zero_mem

/-- **Complete Exact Arbitrary-`d` `dim K ≤ 3` 1D Open Cutoff (`= 5`, ALL `d ≥ 3`)**:
    1. Upper bound: `finrank ℂ (opKerQ h) ≤ 3 → IsFF1DOpenQ h 5 → ∀ L, IsFF1DOpenQ h L`.
    2. Sharpness: explicit PSD interaction of rank `d² - 3` (`dim K = 3`), FF at `L = 4`, frustrated at `L = 5`. -/
theorem cutoff_1d_open_dimK_three_exact {d : ℕ} (hd : 3 ≤ d) :
    (∀ h : TwoQuditOp d, Module.finrank ℂ (opKerQ h) ≤ 3 →
      IsFF1DOpenQ h 5 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d - 3 ∧
      IsFF1DOpenQ h 4 ∧ ¬ IsFF1DOpenQ h 5) := by
  refine ⟨fun h => cutoff_1d_open_dimK_le_three h, ?_⟩
  obtain ⟨h₃, _, hrk₃, h4, h5⟩ := qutrit_rank_six_cutoff_sharp
  have hdimK₃ : Module.finrank ℂ (opKerQ h₃) = 3 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h₃; omega
  obtain ⟨h, hpsd, hdimK, hiffO, _⟩ := pad_op_from_three hd h₃
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d - 3 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have : 3 ≤ d * d := by nlinarith
    omega
  exact ⟨h, hpsd, hrk, (hiffO 4 (by decide)).mpr h4, fun h' => h5 ((hiffO 5 (by decide)).mp h')⟩

/-- **Complete Exact Arbitrary-`d` `dim K ≤ 3` 1D Periodic Cutoff (`= 4`, ALL `d ≥ 3`)**:
    1. Upper bound: `finrank ℂ (opKerQ h) ≤ 3 → IsFF1DPeriodicQ h 4 → ∀ L, IsFF1DOpenQ h L`.
    2. Sharpness: explicit PSD interaction of rank `d² - 3` (`dim K = 3`), periodic FF at `L = 2, 3`,
       and periodic frustrated at `L = 4`. -/
theorem cutoff_1d_periodic_dimK_three_exact {d : ℕ} (hd : 3 ≤ d) :
    (∀ h : TwoQuditOp d, Module.finrank ℂ (opKerQ h) ≤ 3 →
      IsFF1DPeriodicQ h 4 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d - 3 ∧
      IsFF1DPeriodicQ h 2 ∧ IsFF1DPeriodicQ h 3 ∧ ¬ IsFF1DPeriodicQ h 4) := by
  refine ⟨fun h => cutoff_1d_periodic_dimK_le_three h, ?_⟩
  obtain ⟨h₃, _, hrk₃, h2, h3, h4⟩ := qutrit_rank_six_1d_periodic_cutoff_exact.2
  have hdimK₃ : Module.finrank ℂ (opKerQ h₃) = 3 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h₃; omega
  obtain ⟨h, hpsd, hdimK, _, hiffP⟩ := pad_op_from_three hd h₃
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d - 3 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have : 3 ≤ d * d := by nlinarith
    omega
  exact ⟨h, hpsd, hrk, (hiffP 2 (by decide)).mpr h2, (hiffP 3 (by decide)).mpr h3,
    fun h' => h4 ((hiffP 4 (by decide)).mp h')⟩


/-! ### Part 2: Exact Arbitrary-`d` 2D Open & Periodic Cutoffs for `dim K_H ≤ 1` (ALL `d ≥ 1`) -/

/-- Helper: restrict a 2D open ground state on `Fin L × Fin L` (`1 ≤ L`) to row `0` (`hH`). -/
private lemma isFF1DOpenQ_of_isFF2DOpenQ_row {d L : ℕ} (hL : 1 ≤ L) (hH hV : TwoQuditOp d)
    (h2d : IsFF2DOpenQ hH hV L) : IsFF1DOpenQ hH L := by
  rcases h2d with ⟨ψ, hψ, hHsat, _⟩
  have hex : ∃ s₀ : (Fin L × Fin L) → Fin d, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let r0 : Fin L := ⟨0, hL⟩
  let embed (t : Fin L → Fin d) : (Fin L × Fin L) → Fin d := fun p => if p.1 = r0 then t p.2 else s₀ p
  let φ : QState d (Fin L) := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun c => s₀ (r0, c))
    have heq : embed (fun c => s₀ (r0, c)) = s₀ := by
      ext ⟨r, c⟩; simp only [embed]; split_ifs with hr; subst hr; rfl; rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun c hc => ?_⟩
  have hne1 : c ≠ ⟨c.val + 1, hc⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hne2 : (r0, c) ≠ (r0, ⟨c.val + 1, hc⟩) := fun e => hne1 (congr_arg Prod.snd e)
  rw [applyTwoSiteQ_eq_zero_iff hH hne1]
  have hsat := (applyTwoSiteQ_eq_zero_iff hH hne2 ψ).mp (hHsat r0 c hc)
  intro t
  have hslice : sliceQ φ c ⟨c.val + 1, hc⟩ t = sliceQ ψ (r0, c) (r0, ⟨c.val + 1, hc⟩) (embed t) := by
    ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext ⟨r, k⟩
    simp only [embed, setTwoQ]
    by_cases hr : r = r0
    · subst hr
      by_cases hkc : k = c
      · subst hkc; simp
      · by_cases hkc1 : k = ⟨c.val + 1, hc⟩
        · subst hkc1; simp [hkc]
        · simp [hkc, hkc1]
    · simp [hr]
  rw [hslice]; exact hsat (embed t)

/-- Helper: swap rows and columns in 2D open frustration-freeness. -/
private lemma isFF2DOpenQ_swap {d L : ℕ} {hH hV : TwoQuditOp d}
    (h2d : IsFF2DOpenQ hH hV L) : IsFF2DOpenQ hV hH L := by
  rcases h2d with ⟨ψ, hψ, hHsat, hVsat⟩
  let φ : QState d (Fin L × Fin L) := fun s => ψ (fun p => s (p.2, p.1))
  have hφ : φ ≠ 0 := by
    intro h0; apply hψ; ext s
    have h1 := congr_fun h0 (fun p => s (p.2, p.1))
    simpa [φ] using h1
  refine ⟨φ, hφ, fun r c hc => ?_, fun r c hr => ?_⟩
  · have hne1 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
    have hne2 : (c, r) ≠ (⟨c.val + 1, hc⟩, r) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hV hne1]; intro t
    have hsat := (applyTwoSiteQ_eq_zero_iff hV hne2 ψ).mp (hVsat c r hc) (fun p => t (p.2, p.1))
    have hslice : sliceQ φ (r, c) (r, ⟨c.val + 1, hc⟩) t = sliceQ ψ (c, r) (⟨c.val + 1, hc⟩, r) (fun p => t (p.2, p.1)) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext ⟨x, y⟩; simp only [setTwoQ]
      by_cases h1 : (y, x) = (r, c)
      · have h2 : (x, y) = (c, r) := by rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
        simp [h1, h2]
      · have h2 : (x, y) ≠ (c, r) := fun e => h1 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
        by_cases h3 : (y, x) = (r, ⟨c.val + 1, hc⟩)
        · have h4 : (x, y) = (⟨c.val + 1, hc⟩, r) := by rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; rfl
          simp [h3, h4]
        · have h4 : (x, y) ≠ (⟨c.val + 1, hc⟩, r) := fun e => h3 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
          simp [h1, h2, h3, h4]
    rw [hslice]; exact hsat
  · have hne1 : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
    have hne2 : (c, r) ≠ (c, ⟨r.val + 1, hr⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hH hne1]; intro t
    have hsat := (applyTwoSiteQ_eq_zero_iff hH hne2 ψ).mp (hHsat c r hr) (fun p => t (p.2, p.1))
    have hslice : sliceQ φ (r, c) (⟨r.val + 1, hr⟩, c) t = sliceQ ψ (c, r) (c, ⟨r.val + 1, hr⟩) (fun p => t (p.2, p.1)) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext ⟨x, y⟩; simp only [setTwoQ]
      by_cases h1 : (y, x) = (r, c)
      · have h2 : (x, y) = (c, r) := by rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
        simp [h1, h2]
      · have h2 : (x, y) ≠ (c, r) := fun e => h1 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
        by_cases h3 : (y, x) = (⟨r.val + 1, hr⟩, c)
        · have h4 : (x, y) = (c, ⟨r.val + 1, hr⟩) := by rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; rfl
          simp [h3, h4]
        · have h4 : (x, y) ≠ (c, ⟨r.val + 1, hr⟩) := fun e => h3 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
          simp [h1, h2, h3, h4]
    rw [hslice]; exact hsat

/-- Helper: swap rows and columns in 2D periodic frustration-freeness. -/
private lemma isFF2DPeriodicQ_swap {d L : ℕ} (hL : 2 ≤ L) {hH hV : TwoQuditOp d}
    (h2d : IsFF2DPeriodicQ hH hV L) : IsFF2DPeriodicQ hV hH L := by
  rcases h2d with ⟨ψ, hψ, hHsat, hVsat⟩
  let φ : QState d (Fin L × Fin L) := fun s => ψ (fun p => s (p.2, p.1))
  have hφ : φ ≠ 0 := by
    intro h0; apply hψ; ext s
    have h1 := congr_fun h0 (fun p => s (p.2, p.1))
    simpa [φ] using h1
  have hnxt_ne : ∀ i : Fin L, i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := fun i => by
    intro e; have hv := congr_arg Fin.val e; dsimp at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  refine ⟨φ, hφ, fun r c => ?_, fun r c => ?_⟩
  · let c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne1 : (r, c) ≠ (r, c') := fun e => hnxt_ne c (congr_arg Prod.snd e)
    have hne2 : (c, r) ≠ (c', r) := fun e => hnxt_ne c (congr_arg Prod.fst e)
    rw [applyTwoSiteQ_eq_zero_iff hV hne1]; intro t
    have hsat := (applyTwoSiteQ_eq_zero_iff hV hne2 ψ).mp (hVsat c r) (fun p => t (p.2, p.1))
    have hslice : sliceQ φ (r, c) (r, c') t = sliceQ ψ (c, r) (c', r) (fun p => t (p.2, p.1)) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext ⟨x, y⟩; simp only [setTwoQ]
      by_cases h1 : (y, x) = (r, c)
      · have h2 : (x, y) = (c, r) := by rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
        simp [h1, h2]
      · have h2 : (x, y) ≠ (c, r) := fun e => h1 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
        by_cases h3 : (y, x) = (r, c')
        · have h4 : (x, y) = (c', r) := by rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; rfl
          simp [h3, h4]
        · have h4 : (x, y) ≠ (c', r) := fun e => h3 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
          simp [h1, h2, h3, h4]
    rw [hslice]; exact hsat
  · let r' : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne1 : (r, c) ≠ (r', c) := fun e => hnxt_ne r (congr_arg Prod.fst e)
    have hne2 : (c, r) ≠ (c, r') := fun e => hnxt_ne r (congr_arg Prod.snd e)
    rw [applyTwoSiteQ_eq_zero_iff hH hne1]; intro t
    have hsat := (applyTwoSiteQ_eq_zero_iff hH hne2 ψ).mp (hHsat c r) (fun p => t (p.2, p.1))
    have hslice : sliceQ φ (r, c) (r', c) t = sliceQ ψ (c, r) (c, r') (fun p => t (p.2, p.1)) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext ⟨x, y⟩; simp only [setTwoQ]
      by_cases h1 : (y, x) = (r, c)
      · have h2 : (x, y) = (c, r) := by rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
        simp [h1, h2]
      · have h2 : (x, y) ≠ (c, r) := fun e => h1 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
        by_cases h3 : (y, x) = (r', c)
        · have h4 : (x, y) = (c, r') := by rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; rfl
          simp [h3, h4]
        · have h4 : (x, y) ≠ (c, r') := fun e => h3 (by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; rfl)
          simp [h1, h2, h3, h4]
    rw [hslice]; exact hsat

/-- Helper: 2D periodic FF implies 2D open FF (anisotropic). -/
private lemma isFF2DOpenQ_of_isFF2DPeriodicQ' {d L : ℕ} {hH hV : TwoQuditOp d}
    (hper : IsFF2DPeriodicQ hH hV L) : IsFF2DOpenQ hH hV L := by
  rcases hper with ⟨ψ, hψ, hHsat, hVsat⟩
  refine ⟨ψ, hψ, fun r c hc => ?_, fun r c hr => ?_⟩
  · have hmod : (⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨c.val + 1, hc⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hc)
    rw [← hmod]; exact hHsat r c
  · have hmod : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r.val + 1, hr⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    rw [← hmod]; exact hVsat r c

/-- Helper: a common product vector `u ⊗ u ∈ opKerQ hH ∩ opKerQ hV` gives 2D open AND periodic FF at all `L`. -/
private lemma common_prodState_ff_2d {d : ℕ} {hH hV : TwoQuditOp d} {u : Qudit d}
    (hu_ne : u ≠ 0) (huH : tensorVecQ u u ∈ opKerQ hH) (huV : tensorVecQ u u ∈ opKerQ hV) :
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) := by
  refine ⟨fun L => ?_, fun L hL => ?_⟩
  · refine ⟨prodStateQ (fun _ : Fin L × Fin L => u), prodStateQ_const_ne_zero hu_ne,
      fun r c hc => prodStateQ_satisfies_edge huH (by intro e; have := congr_arg (fun x => x.2.val) e; simp at this),
      fun r c hr => prodStateQ_satisfies_edge huV (by intro e; have := congr_arg (fun x => x.1.val) e; simp at this)⟩
  · refine ⟨prodStateQ (fun _ : Fin L × Fin L => u), prodStateQ_const_ne_zero hu_ne, fun r c => ?_, fun r c => ?_⟩
    · refine prodStateQ_satisfies_edge huH ?_
      intro e; have hv := congr_arg (fun x : Fin L × Fin L => x.2.val) e; dsimp at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    · refine prodStateQ_satisfies_edge huV ?_
      intro e; have hv := congr_arg (fun x : Fin L × Fin L => x.1.val) e; dsimp at hv
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : r.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega

/-- Helper: if `dim (opKerQ h) = 1` and `IsFF1DOpenQ h 3`, then `∃ u ≠ 0, u ⊗ u ∈ opKerQ h`. -/
private lemma dimK_eq_one_ff3_imp_prod {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (opKerQ h) = 1) (h3 : IsFF1DOpenQ h 3) :
    ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  classical
  let b : Module.Basis (Fin 1) ℂ (opKerQ h) := Module.finBasisOfFinrankEq ℂ (opKerQ h) hdim
  let M : TwoQudit d := (b 0).val
  have hM_mem : M ∈ opKerQ h := (b 0).2
  have hM_ne : M ≠ 0 := fun h0 => b.ne_zero 0 (Subtype.ext h0)
  have hspan : ∀ x ∈ opKerQ h, ∃ c : ℂ, x = c • M := fun x hx => by
    refine ⟨b.repr ⟨x, hx⟩ 0, ?_⟩
    have h1 := (b.sum_repr ⟨x, hx⟩).symm; rw [Fin.sum_univ_one] at h1
    exact congr_arg Subtype.val h1
  rcases h3 with ⟨ψ, hψ_ne, hsat⟩
  have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp (hsat 0 (by decide))
  have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp (hsat 1 (by decide))
  have hL : ∀ c : Fin d, ∃ α : ℂ, ∀ a b : Fin d, ψ ![a, b, c] = α * M (a, b) := fun c => by
    have hm : (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) ∈ opKerQ h := by
      convert h01 (fun _ => c) using 1
      ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    obtain ⟨α, hα⟩ := hspan _ hm
    exact ⟨α, fun a b => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hα (a, b)⟩
  have hR : ∀ a : Fin d, ∃ β : ℂ, ∀ b c : Fin d, ψ ![a, b, c] = β * M (b, c) := fun a => by
    have hm : (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) ∈ opKerQ h := by
      convert h12 (fun _ => a) using 1
      ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    obtain ⟨β, hβ⟩ := hspan _ hm
    exact ⟨β, fun b c => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hβ (b, c)⟩
  choose α hα using hL
  choose β hβ using hR
  have hex : ∃ a₀ b₀ c₀ : Fin d, ψ ![a₀, b₀, c₀] ≠ 0 := by
    by_contra hall; push Not at hall; apply hψ_ne; ext s
    have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]; exact hall (s 0) (s 1) (s 2)
  rcases hex with ⟨a₀, b₀, c₀, hψ0⟩
  have hα0 : α c₀ ≠ 0 := fun h0 => hψ0 (by rw [hα c₀ a₀ b₀, h0, zero_mul])
  have hβ0 : β a₀ ≠ 0 := fun h0 => hψ0 (by rw [hβ a₀ b₀ c₀, h0, zero_mul])
  have hM_fact : ∀ a b : Fin d, M (a, b) = (α c₀)⁻¹ * (β a * M (b, c₀)) := fun a b => by
    have heq : α c₀ * M (a, b) = β a * M (b, c₀) := by rw [← hα c₀ a b, hβ a b c₀]
    field_simp [hα0]; linear_combination heq
  let u : Qudit d := fun a => β a
  let v : Qudit d := fun b => M (b, c₀)
  have hu_ne : u ≠ 0 := fun h0 => hβ0 (congr_fun h0 a₀)
  have hv0 : v b₀ ≠ 0 := fun h0 => by
    have h1 := hM_fact a₀ b₀
    rw [show M (b₀, c₀) = 0 from h0, mul_zero, mul_zero] at h1
    exact hψ0 (by rw [hα c₀ a₀ b₀, h1, mul_zero])
  have hv_eq : ∀ b : Fin d, v b = (v c₀ / α c₀) * u b := fun b => by
    dsimp only [u, v]; rw [hM_fact b c₀]; ring
  have hv_c0_ne : v c₀ ≠ 0 := fun h0 => hv0 (by rw [hv_eq b₀, h0, zero_div, zero_mul])
  have hM_uu : M = ((α c₀)⁻¹ * (v c₀ / α c₀)) • tensorVecQ u u := by
    ext ⟨a, b⟩; simp only [Pi.smul_apply, smul_eq_mul, tensorVecQ]
    rw [hM_fact a b]
    change (α c₀)⁻¹ * (u a * v b) = _
    rw [hv_eq b]; ring
  have hcoef_ne : (α c₀)⁻¹ * (v c₀ / α c₀) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hα0) (div_ne_zero hv_c0_ne hα0)
  refine ⟨u, hu_ne, ?_⟩
  have hsm := (opKerQ h).smul_mem ((α c₀)⁻¹ * (v c₀ / α c₀))⁻¹ hM_mem
  rw [hM_uu, smul_smul, inv_mul_cancel₀ hcoef_ne, one_smul] at hsm
  exact hsm

/-- **Exact Arbitrary-`d` 2D Cutoff for `dim K_H ≤ 1, dim K_V ≤ 1` (`= 2`, ALL `d ≥ 1`)**:
    When BOTH horizontal and vertical kernels have dimension `≤ 1`, 2D open frustration-freeness
    on a `2 × 2` plaquette (`IsFF2DOpenQ hH hV 2`) ALREADY forces a common product ground state
    `u ⊗ u ∈ opKerQ hH ∩ opKerQ hV`, hence 2D open FF for EVERY `L` and 2D periodic FF for EVERY `L ≥ 2`! -/
theorem cutoff_2d_dimK_le_one_both {d : ℕ} (hH hV : TwoQuditOp d)
    (hdimH : Module.finrank ℂ (opKerQ hH) ≤ 1)
    (hdimV : Module.finrank ℂ (opKerQ hV) ≤ 1)
    (h2 : IsFF2DOpenQ hH hV 2) :
    (∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ hH ∧ tensorVecQ u u ∈ opKerQ hV) ∧
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) := by
  classical
  rcases h2 with ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
  let mk2 (a b c d' : Fin d) : Fin 2 × Fin 2 → Fin d := fun p =>
    if p.1 = 0 then (if p.2 = 0 then a else b) else (if p.2 = 0 then c else d')
  let F (a b c d' : Fin d) : ℂ := Ψ (mk2 a b c d')
  have hex : ∃ a₀ b₀ c₀ d₀ : Fin d, F a₀ b₀ c₀ d₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hΨ_ne; ext s
    have hs : s = mk2 (s (0, 0)) (s (0, 1)) (s (1, 0)) (s (1, 1)) := by
      ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> rfl
    rw [hs]; exact hall _ _ _ _
  rcases hex with ⟨a₀, b₀, c₀, d₀, hF0⟩
  have hH0 := (applyTwoSiteQ_eq_zero_iff hH (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (0, ⟨1, by decide⟩)) Ψ).mp (hHsat 0 0 (by decide))
  have hH1 := (applyTwoSiteQ_eq_zero_iff hH (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (1, ⟨1, by decide⟩)) Ψ).mp (hHsat 1 0 (by decide))
  have hV0 := (applyTwoSiteQ_eq_zero_iff hV (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (⟨1, by decide⟩, 0)) Ψ).mp (hVsat 0 0 (by decide))
  have hV1 := (applyTwoSiteQ_eq_zero_iff hV (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (⟨1, by decide⟩, 1)) Ψ).mp (hVsat 0 1 (by decide))
  have hF_H0 : ∀ c d' : Fin d, (fun p : Fin d × Fin d => F p.1 p.2 c d') ∈ opKerQ hH := fun c d' => by
    convert hH0 (mk2 a₀ b₀ c d') using 1
    ext ⟨a, b⟩; simp only [sliceQ, F]; congr 1; ext ⟨r, k⟩; fin_cases r <;> fin_cases k <;> simp [mk2, setTwoQ]
  have hF_H1 : ∀ a b : Fin d, (fun p : Fin d × Fin d => F a b p.1 p.2) ∈ opKerQ hH := fun a b => by
    convert hH1 (mk2 a b c₀ d₀) using 1
    ext ⟨c, d'⟩; simp only [sliceQ, F]; congr 1; ext ⟨r, k⟩; fin_cases r <;> fin_cases k <;> simp [mk2, setTwoQ]
  have hF_V0 : ∀ b d' : Fin d, (fun p : Fin d × Fin d => F p.1 b p.2 d') ∈ opKerQ hV := fun b d' => by
    convert hV0 (mk2 a₀ b c₀ d') using 1
    ext ⟨a, c⟩; simp only [sliceQ, F]; congr 1; ext ⟨r, k⟩; fin_cases r <;> fin_cases k <;> simp [mk2, setTwoQ]
  have hF_V1 : ∀ a c : Fin d, (fun p : Fin d × Fin d => F a p.1 c p.2) ∈ opKerQ hV := fun a c => by
    convert hV1 (mk2 a b₀ c d₀) using 1
    ext ⟨b, d'⟩; simp only [sliceQ, F]; congr 1; ext ⟨r, k⟩; fin_cases r <;> fin_cases k <;> simp [mk2, setTwoQ]
  have hdimH1 : Module.finrank ℂ (opKerQ hH) = 1 := by
    have hpos : 0 < Module.finrank ℂ (opKerQ hH) := by
      rw [Module.finrank_pos_iff]
      refine ⟨⟨⟨fun p => F p.1 p.2 c₀ d₀, hF_H0 c₀ d₀⟩, 0, fun e => hF0 (congr_fun (congr_arg Subtype.val e) (a₀, b₀))⟩⟩
    omega
  have hdimV1 : Module.finrank ℂ (opKerQ hV) = 1 := by
    have hpos : 0 < Module.finrank ℂ (opKerQ hV) := by
      rw [Module.finrank_pos_iff]
      refine ⟨⟨⟨fun p => F p.1 b₀ p.2 d₀, hF_V0 b₀ d₀⟩, 0, fun e => hF0 (congr_fun (congr_arg Subtype.val e) (a₀, c₀))⟩⟩
    omega
  let bH := Module.finBasisOfFinrankEq ℂ (opKerQ hH) hdimH1
  let bV := Module.finBasisOfFinrankEq ℂ (opKerQ hV) hdimV1
  let M : TwoQudit d := (bH 0).val
  let N : TwoQudit d := (bV 0).val
  have hM_mem : M ∈ opKerQ hH := (bH 0).2
  have hN_mem : N ∈ opKerQ hV := (bV 0).2
  have hM_ne : M ≠ 0 := fun h0 => bH.ne_zero 0 (Subtype.ext h0)
  have hN_ne : N ≠ 0 := fun h0 => bV.ne_zero 0 (Subtype.ext h0)
  have hspanH : ∀ x ∈ opKerQ hH, ∃ c : ℂ, x = c • M := fun x hx => by
    refine ⟨bH.repr ⟨x, hx⟩ 0, ?_⟩
    have h1 := (bH.sum_repr ⟨x, hx⟩).symm; rw [Fin.sum_univ_one] at h1
    exact congr_arg Subtype.val h1
  have hspanV : ∀ x ∈ opKerQ hV, ∃ c : ℂ, x = c • N := fun x hx => by
    refine ⟨bV.repr ⟨x, hx⟩ 0, ?_⟩
    have h1 := (bV.sum_repr ⟨x, hx⟩).symm; rw [Fin.sum_univ_one] at h1
    exact congr_arg Subtype.val h1
  have hF_MM : ∃ lam : ℂ, lam ≠ 0 ∧ ∀ a b c d' : Fin d, F a b c d' = lam * M (a, b) * M (c, d') := by
    have h1 : ∀ c d', ∃ α : ℂ, ∀ a b, F a b c d' = α * M (a, b) := fun c d' => by
      obtain ⟨α, hα⟩ := hspanH _ (hF_H0 c d')
      exact ⟨α, fun a b => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hα (a, b)⟩
    have h2 : ∀ a b, ∃ β : ℂ, ∀ c d', F a b c d' = β * M (c, d') := fun a b => by
      obtain ⟨β, hβ⟩ := hspanH _ (hF_H1 a b)
      exact ⟨β, fun c d' => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hβ (c, d')⟩
    choose α hα using h1
    choose β hβ using h2
    have hM0 : M (a₀, b₀) ≠ 0 := fun h0 => hF0 (by rw [hα c₀ d₀ a₀ b₀, h0, mul_zero])
    let lam := β a₀ b₀ / M (a₀, b₀)
    have hα_eq : ∀ c d', α c d' = lam * M (c, d') := fun c d' => by
      have heq : α c d' * M (a₀, b₀) = β a₀ b₀ * M (c, d') := by rw [← hα c d' a₀ b₀, hβ a₀ b₀ c d']
      dsimp only [lam]; field_simp [hM0]; linear_combination heq
    have hF_eq : ∀ a b c d', F a b c d' = lam * M (a, b) * M (c, d') := fun a b c d' => by
      rw [hα c d' a b, hα_eq c d']; ring
    have hlam : lam ≠ 0 := fun h0 => hF0 (by rw [hF_eq a₀ b₀ c₀ d₀, h0, zero_mul, zero_mul])
    exact ⟨lam, hlam, hF_eq⟩
  have hF_NN : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ a b c d' : Fin d, F a b c d' = μ * N (a, c) * N (b, d') := by
    have h1 : ∀ b d', ∃ α : ℂ, ∀ a c, F a b c d' = α * N (a, c) := fun b d' => by
      obtain ⟨α, hα⟩ := hspanV _ (hF_V0 b d')
      exact ⟨α, fun a c => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hα (a, c)⟩
    have h2 : ∀ a c, ∃ β : ℂ, ∀ b d', F a b c d' = β * N (b, d') := fun a c => by
      obtain ⟨β, hβ⟩ := hspanV _ (hF_V1 a c)
      exact ⟨β, fun b d' => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hβ (b, d')⟩
    choose α hα using h1
    choose β hβ using h2
    have hN0 : N (a₀, c₀) ≠ 0 := fun h0 => hF0 (by rw [hα b₀ d₀ a₀ c₀, h0, mul_zero])
    let μ := β a₀ c₀ / N (a₀, c₀)
    have hα_eq : ∀ b d', α b d' = μ * N (b, d') := fun b d' => by
      have heq : α b d' * N (a₀, c₀) = β a₀ c₀ * N (b, d') := by rw [← hα b d' a₀ c₀, hβ a₀ c₀ b d']
      dsimp only [μ]; field_simp [hN0]; linear_combination heq
    have hF_eq : ∀ a b c d', F a b c d' = μ * N (a, c) * N (b, d') := fun a b c d' => by
      rw [hα b d' a c, hα_eq b d']; ring
    have hμ : μ ≠ 0 := fun h0 => hF0 (by rw [hF_eq a₀ b₀ c₀ d₀, h0, zero_mul, zero_mul])
    exact ⟨μ, hμ, hF_eq⟩
  rcases hF_MM with ⟨lam, hlam, hMM⟩
  rcases hF_NN with ⟨μ, hμ, hNN⟩
  have hEq : ∀ a b c d', lam * M (a, b) * M (c, d') = μ * N (a, c) * N (b, d') :=
    fun a b c d' => by rw [← hMM, hNN]
  have hMcd : M (c₀, d₀) ≠ 0 := fun h0 => hF0 (by rw [hMM a₀ b₀ c₀ d₀, h0, mul_zero])
  let u : Qudit d := fun a => N (a, c₀)
  let v : Qudit d := fun b => N (b, d₀)
  let κ : ℂ := μ / (lam * M (c₀, d₀))
  have hκ_ne : κ ≠ 0 := div_ne_zero hμ (mul_ne_zero hlam hMcd)
  have hM_uv : ∀ a b, M (a, b) = κ * (u a * v b) := fun a b => by
    have h1 := hEq a b c₀ d₀
    dsimp only [κ, u, v]; field_simp [hlam, hMcd]; linear_combination h1
  have hu_a0 : u a₀ ≠ 0 := fun h0 => by
    have h1 := hM_uv a₀ b₀; rw [h0, zero_mul, mul_zero] at h1
    exact hF0 (by rw [hMM a₀ b₀ c₀ d₀, h1, mul_zero, zero_mul])
  have hv_b0 : v b₀ ≠ 0 := fun h0 => by
    have h1 := hM_uv a₀ b₀; rw [h0, mul_zero, mul_zero] at h1
    exact hF0 (by rw [hMM a₀ b₀ c₀ d₀, h1, mul_zero, zero_mul])
  have hEq2 : ∀ a b c d', (lam * κ ^ 2) * (u a * v b * u c * v d') = μ * N (a, c) * N (b, d') := fun a b c d' => by
    have h1 := hEq a b c d'; rw [hM_uv a b, hM_uv c d'] at h1; linear_combination h1
  have hNaa : N (a₀, a₀) ≠ 0 ∧ N (b₀, b₀) ≠ 0 := by
    have h1 := hEq2 a₀ b₀ a₀ b₀
    have hlhs : (lam * κ ^ 2) * (u a₀ * v b₀ * u a₀ * v b₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlam (pow_ne_zero 2 hκ_ne))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hu_a0 hv_b0) hu_a0) hv_b0)
    constructor
    · intro h0; rw [h0, mul_zero, zero_mul] at h1; exact hlhs h1
    · intro h0; rw [h0, mul_zero] at h1; exact hlhs h1
  let C₁ : ℂ := lam * κ ^ 2 * v b₀ ^ 2 / (μ * N (b₀, b₀))
  let C₂ : ℂ := lam * κ ^ 2 * u a₀ ^ 2 / (μ * N (a₀, a₀))
  have hC₁_ne : C₁ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hlam (pow_ne_zero 2 hκ_ne)) (pow_ne_zero 2 hv_b0))
    (mul_ne_zero hμ hNaa.2)
  have hC₂_ne : C₂ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hlam (pow_ne_zero 2 hκ_ne)) (pow_ne_zero 2 hu_a0))
    (mul_ne_zero hμ hNaa.1)
  have hN_uu : ∀ a c, N (a, c) = C₁ * (u a * u c) := fun a c => by
    have h1 := hEq2 a b₀ c b₀
    dsimp only [C₁]; field_simp [hμ, hNaa.2]; linear_combination h1.symm
  have hN_vv : ∀ b d', N (b, d') = C₂ * (v b * v d') := fun b d' => by
    have h1 := hEq2 a₀ b a₀ d'
    dsimp only [C₂]; field_simp [hμ, hNaa.1]; linear_combination h1.symm
  have hva0 : v a₀ ≠ 0 := by
    intro h0
    have h1 : C₁ * (u a₀ * u a₀) = C₂ * (v a₀ * v a₀) := by rw [← hN_uu a₀ a₀, hN_vv a₀ a₀]
    rw [h0, mul_zero, mul_zero] at h1
    exact mul_ne_zero hC₁_ne (mul_ne_zero hu_a0 hu_a0) h1
  let γ : ℂ := (C₁ * u a₀) / (C₂ * v a₀)
  have hγ_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero hC₁_ne hu_a0) (mul_ne_zero hC₂_ne hva0)
  have hv_eq_u : ∀ x, v x = γ * u x := fun x => by
    have h1 : C₁ * (u x * u a₀) = C₂ * (v x * v a₀) := by rw [← hN_uu x a₀, hN_vv x a₀]
    dsimp only [γ]; field_simp [hC₂_ne, hva0]; linear_combination h1.symm
  have hu_ne : u ≠ 0 := fun h0 => hu_a0 (congr_fun h0 a₀)
  have huH : tensorVecQ u u ∈ opKerQ hH := by
    have hM_eq : M = (κ * γ) • tensorVecQ u u := by
      ext ⟨a, b⟩; simp only [Pi.smul_apply, smul_eq_mul, tensorVecQ]
      rw [hM_uv a b, hv_eq_u b]; ring
    have hsm := (opKerQ hH).smul_mem (κ * γ)⁻¹ hM_mem
    rwa [hM_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero hκ_ne hγ_ne), one_smul] at hsm
  have huV : tensorVecQ u u ∈ opKerQ hV := by
    have hN_eq : N = C₁ • tensorVecQ u u := by
      ext ⟨a, c⟩; simp only [Pi.smul_apply, smul_eq_mul, tensorVecQ]; exact hN_uu a c
    have hsm := (opKerQ hV).smul_mem C₁⁻¹ hN_mem
    rwa [hN_eq, smul_smul, inv_mul_cancel₀ hC₁_ne, one_smul] at hsm
  exact ⟨⟨u, hu_ne, huH, huV⟩, common_prodState_ff_2d hu_ne huH huV⟩

/-- **Exact Sharpness of `dim K_H = dim K_V = 1` 2D Cutoff (`= 2`, ALL `d ≥ 2`)**. -/
theorem cutoff_2d_dimK_one_both_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ hH hV : TwoQuditOp d, Module.finrank ℂ (opKerQ hH) ≤ 1 → Module.finrank ℂ (opKerQ hV) ≤ 1 →
      IsFF2DOpenQ hH hV 2 → (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L)) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 1 ∧
      IsFF2DOpenQ h h 1 ∧ ¬ IsFF2DOpenQ h h 2 ∧ ¬ IsFF2DPeriodicQ h h 2) := by
  refine ⟨fun hH hV h1 h2 hff => (cutoff_2d_dimK_le_one_both hH hV h1 h2 hff).2, ?_⟩
  let e01 : TwoQudit d := Pi.single (⟨0, by omega⟩, ⟨1, by omega⟩) 1
  have he01_ne : e01 ≠ 0 := by intro h0; have := congr_fun h0 (⟨0, by omega⟩, ⟨1, by omega⟩); simp [e01] at this
  let h : TwoQuditOp d := opOfSubspace (Submodule.span ℂ {e01})
  have hker : opKerQ h = Submodule.span ℂ {e01} := opKerQ_opOfSubspace _
  have hdim1 : Module.finrank ℂ (opKerQ h) = 1 := by rw [hker]; exact finrank_span_singleton he01_ne
  have hnot2 : ¬ IsFF2DOpenQ h h 2 := by
    intro h2
    obtain ⟨⟨u, hu_ne, huH, _⟩, _⟩ := cutoff_2d_dimK_le_one_both h h (by omega) (by omega) h2
    rw [hker, Submodule.mem_span_singleton] at huH
    rcases huH with ⟨c, hc⟩
    apply hu_ne; ext a
    have h1 := congr_fun hc (a, a)
    simp only [Pi.smul_apply, smul_eq_mul, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq] at h1
    have hne : ¬ (a = ⟨0, by omega⟩ ∧ a = ⟨1, by omega⟩) := by
      rintro ⟨h0, h1'⟩; have := congr_arg Fin.val (h0.symm.trans h1'); simp at this
    simp [hne] at h1; exact h1
  refine ⟨h, opOfSubspace_posSemidef _, hdim1, ?_, hnot2, fun hper => hnot2 (isFF2DOpenQ_of_isFF2DPeriodicQ' hper)⟩
  refine ⟨fun _ => 1, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (fun _ => ⟨0, by omega⟩)),
    fun r c hc => by omega, fun r c hr => by omega⟩

/-- **Exact Arbitrary-`d` 2D Open Cutoff for `dim K_H ≤ 1` with ARBITRARY `h_V` (`= 3`, ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1`, EVERY `hH` with `dim (opKerQ hH) ≤ 1`, and **COMPLETELY ARBITRARY**
    vertical interaction `hV : TwoQuditOp d` (any rank, any kernel dimension!), `IsFF2DOpenQ hH hV 3`
    forces a common product state `u ⊗ u ∈ opKerQ hH ∩ opKerQ hV`, hence 2D open FF for EVERY `L`
    and 2D periodic FF for EVERY `L ≥ 2`! -/
theorem cutoff_2d_open_dimKH_le_one_arbV {d : ℕ} (hH hV : TwoQuditOp d)
    (hdimH : Module.finrank ℂ (opKerQ hH) ≤ 1)
    (h3 : IsFF2DOpenQ hH hV 3) :
    (∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ hH ∧ tensorVecQ u u ∈ opKerQ hV) ∧
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) := by
  have h1d3 : IsFF1DOpenQ hH 3 := isFF1DOpenQ_of_isFF2DOpenQ_row (by decide) hH hV h3
  have h1d2 : IsFF1DOpenQ hH 2 := isFF1DOpenQ_mono (by decide) h1d3
  have hdimH1 : Module.finrank ℂ (opKerQ hH) = 1 := by
    have hpos : 0 < Module.finrank ℂ (opKerQ hH) := by
      have h2 := (isFF1DOpenQ_iff_finrank_pos hH 2).mp h1d2
      rwa [finrank_groundSpace1DOpenQ_two_eq_opKerQ hH] at h2
    omega
  obtain ⟨u, hu_ne, huH⟩ := dimK_eq_one_ff3_imp_prod hH hdimH1 h1d3
  have hspanH : opKerQ hH = Submodule.span ℂ {tensorVecQ u u} := by
    have hle : Submodule.span ℂ {tensorVecQ u u} ≤ opKerQ hH := by
      rw [Submodule.span_le]; rintro _ rfl; exact huH
    have huu_ne : tensorVecQ u u ≠ 0 := by
      have hex : ∃ a, u a ≠ 0 := by by_contra h0; push Not at h0; exact hu_ne (funext h0)
      rcases hex with ⟨a, ha⟩
      intro h0; exact mul_ne_zero ha ha (by simpa [tensorVecQ] using congr_fun h0 (a, a))
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton huu_ne, hdimH1])).symm
  rcases h3 with ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
  have hex : ∃ s₀ : (Fin 3 × Fin 3) → Fin d, Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  have hrow_factor : ∀ (r : Fin 3) (s : Fin 3 × Fin 3 → Fin d),
      ∃ α : ℂ, ∀ a b : Fin d, Ψ (setTwoQ s (r, 0) (r, 1) a b) = α * (u a * u b) := fun r s => by
    have hne01 : (r, (0 : Fin 3)) ≠ (r, ⟨1, by decide⟩) := fun e =>
      (by decide : (0 : Fin 3) ≠ 1) (congr_arg Prod.snd e)
    have hm := ((applyTwoSiteQ_eq_zero_iff hH hne01 Ψ).mp (hHsat r 0 (by decide))) s
    rw [hspanH, Submodule.mem_span_singleton] at hm
    rcases hm with ⟨α, hα⟩
    exact ⟨α, fun a b => by simpa [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ] using (congr_fun hα (a, b)).symm⟩
  obtain ⟨α₀, hα₀⟩ := hrow_factor 0 s₀
  have hΨ_s0_eq : Ψ s₀ = α₀ * (u (s₀ (0, 0)) * u (s₀ (0, 1))) := by
    have h1 := hα₀ (s₀ (0, 0)) (s₀ (0, 1)); rwa [setTwoQ_self] at h1
  have hu00 : u (s₀ (0, 0)) ≠ 0 := fun h0 => hs₀ (by rw [hΨ_s0_eq, h0, zero_mul, mul_zero])
  have hstep0 : ∀ a : Fin d, Ψ (Function.update s₀ (0, 0) a) = (u a / u (s₀ (0, 0))) * Ψ s₀ := fun a => by
    have heq : setTwoQ s₀ (0, 0) (0, 1) a (s₀ (0, 1)) = Function.update s₀ (0, 0) a := by
      ext p; simp only [setTwoQ, Function.update]
      by_cases h1 : p = (0, 0)
      · subst h1; simp
      · by_cases h2 : p = (0, 1)
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [← heq, hα₀ a (s₀ (0, 1)), hΨ_s0_eq]; field_simp [hu00]
  obtain ⟨α₁, hα₁⟩ := hrow_factor 1 s₀
  have hΨ_s0_eq1 : Ψ s₀ = α₁ * (u (s₀ (1, 0)) * u (s₀ (1, 1))) := by
    have h1 := hα₁ (s₀ (1, 0)) (s₀ (1, 1)); rwa [setTwoQ_self] at h1
  have hu10 : u (s₀ (1, 0)) ≠ 0 := fun h0 => hs₀ (by rw [hΨ_s0_eq1, h0, zero_mul, mul_zero])
  have hsliceV : sliceQ Ψ (0, 0) (1, 0) s₀ = (Ψ s₀ / (u (s₀ (0, 0)) * u (s₀ (1, 0)))) • tensorVecQ u u := by
    ext ⟨a, b⟩
    simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
    obtain ⟨β, hβ⟩ := hrow_factor 1 (Function.update s₀ (0, 0) a)
    have hupd_10 : Function.update s₀ (0, 0) a (1, 0) = s₀ (1, 0) := by simp
    have hupd_11 : Function.update s₀ (0, 0) a (1, 1) = s₀ (1, 1) := by simp
    have hbase : Ψ (Function.update s₀ (0, 0) a) = β * (u (s₀ (1, 0)) * u (s₀ (1, 1))) := by
      have h1 := hβ (s₀ (1, 0)) (s₀ (1, 1))
      rw [← hupd_10, ← hupd_11, setTwoQ_self] at h1; exact h1
    have hset : setTwoQ (Function.update s₀ (0, 0) a) (1, 0) (1, 1) b (s₀ (1, 1)) =
        setTwoQ s₀ (0, 0) (1, 0) a b := by
      ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [setTwoQ, Function.update]
    rw [← hset, hβ b (s₀ (1, 1))]
    have h2 : u (s₀ (1, 0)) * (β * (u b * u (s₀ (1, 1)))) = u b * Ψ (Function.update s₀ (0, 0) a) := by
      rw [hbase]; ring
    apply mul_left_cancel₀ hu10
    rw [h2, hstep0 a]; field_simp [hu00, hu10]
  have hmemV := ((applyTwoSiteQ_eq_zero_iff hV (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (⟨1, by decide⟩, 0)) Ψ).mp (hVsat 0 0 (by decide))) s₀
  change sliceQ Ψ (0, 0) (1, 0) s₀ ∈ opKerQ hV at hmemV
  rw [hsliceV] at hmemV
  have hc_ne : Ψ s₀ / (u (s₀ (0, 0)) * u (s₀ (1, 0))) ≠ 0 := div_ne_zero hs₀ (mul_ne_zero hu00 hu10)
  have huV : tensorVecQ u u ∈ opKerQ hV := by
    have hsm := (opKerQ hV).smul_mem (Ψ s₀ / (u (s₀ (0, 0)) * u (s₀ (1, 0))))⁻¹ hmemV
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsm
  exact ⟨⟨u, hu_ne, huH, huV⟩, common_prodState_ff_2d hu_ne huH huV⟩

/-- **Exact Sharpness of `dim K_H ≤ 1`, Arbitrary `h_V` 2D Open Cutoff (`= 3`, ALL `d ≥ 2`)**. -/
theorem cutoff_2d_open_dimKH_one_arbV_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ hH hV : TwoQuditOp d, Module.finrank ℂ (opKerQ hH) ≤ 1 →
      IsFF2DOpenQ hH hV 3 → ∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ Module.finrank ℂ (opKerQ hH) = 1 ∧
      IsFF2DOpenQ hH hV 2 ∧ ¬ IsFF2DOpenQ hH hV 3) := by
  refine ⟨fun hH hV h1 h3 => (cutoff_2d_open_dimKH_le_one_arbV hH hV h1 h3).2.1, ?_⟩
  let e01 : TwoQudit d := Pi.single (⟨0, by omega⟩, ⟨1, by omega⟩) 1
  have he01_ne : e01 ≠ 0 := by intro h0; have := congr_fun h0 (⟨0, by omega⟩, ⟨1, by omega⟩); simp [e01] at this
  let hH : TwoQuditOp d := opOfSubspace (Submodule.span ℂ {e01})
  have hker : opKerQ hH = Submodule.span ℂ {e01} := opKerQ_opOfSubspace _
  have hdim1 : Module.finrank ℂ (opKerQ hH) = 1 := by rw [hker]; exact finrank_span_singleton he01_ne
  have hff2 : IsFF2DOpenQ hH 0 2 := by
    rw [isFF2DOpenQ_zeroV_iff hH (by decide)]
    refine ⟨fun s => e01 (s 0, s 1), fun h0 => he01_ne (by ext ⟨a, b⟩; simpa using congr_fun h0 ![a, b]),
      fun i hi => ?_⟩
    have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi0
    have hne01 : (0 : Fin 2) ≠ ⟨(0 : Fin 2).val + 1, hi⟩ := by
      intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hH hne01]
    intro t; rw [hker]
    have htv : sliceQ (fun s => e01 (s 0, s 1)) 0 ⟨(0 : Fin 2).val + 1, hi⟩ t = e01 := by
      ext ⟨a, b⟩; simp [sliceQ, setTwoQ]
    rw [htv]; exact Submodule.subset_span (Set.mem_singleton e01)
  have hnot3 : ¬ IsFF2DOpenQ hH 0 3 := by
    intro h3
    obtain ⟨⟨u, hu_ne, huH, _⟩, _⟩ := cutoff_2d_open_dimKH_le_one_arbV hH 0 (by omega) h3
    rw [hker, Submodule.mem_span_singleton] at huH
    rcases huH with ⟨c, hc⟩
    apply hu_ne; ext a
    have h1 := congr_fun hc (a, a)
    simp only [Pi.smul_apply, smul_eq_mul, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq] at h1
    have hne : ¬ (a = ⟨0, by omega⟩ ∧ a = ⟨1, by omega⟩) := by
      rintro ⟨h0, h1'⟩; have := congr_arg Fin.val (h0.symm.trans h1'); simp at this
    simp [hne] at h1; exact h1
  exact ⟨hH, 0, opOfSubspace_posSemidef _, Matrix.PosSemidef.zero, hdim1, hff2, hnot3⟩

/-- **Exact Arbitrary-`d` 2D Periodic Cutoff for `dim K_H ≤ 1` with ARBITRARY `h_V` (`= 3`, ALL `d ≥ 1`)**. -/
theorem cutoff_2d_periodic_dimKH_le_one_arbV {d : ℕ} (hH hV : TwoQuditOp d)
    (hdimH : Module.finrank ℂ (opKerQ hH) ≤ 1)
    (hper3 : IsFF2DPeriodicQ hH hV 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L :=
  (cutoff_2d_open_dimKH_le_one_arbV hH hV hdimH (isFF2DOpenQ_of_isFF2DPeriodicQ' hper3)).2.2

/-- **Exact Sharpness of `dim K_H ≤ 1`, Arbitrary `h_V` 2D Periodic Cutoff (`= 3`, ALL `d ≥ 2`)**. -/
theorem cutoff_2d_periodic_dimKH_one_arbV_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ hH hV : TwoQuditOp d, Module.finrank ℂ (opKerQ hH) ≤ 1 →
      IsFF2DPeriodicQ hH hV 3 → ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) ∧
    (∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ Module.finrank ℂ (opKerQ hH) = 1 ∧
      IsFF2DPeriodicQ hH hV 2 ∧ ¬ IsFF2DPeriodicQ hH hV 3) := by
  refine ⟨fun hH hV h1 h3 => cutoff_2d_periodic_dimKH_le_one_arbV hH hV h1 h3, ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  let sing : TwoQudit d := Pi.single (i0, i1) 1 - Pi.single (i1, i0) 1
  have hsing_ne : sing ≠ 0 := by
    intro h0; have := congr_fun h0 (i0, i1)
    simp [sing, Prod.mk.injEq, hi01] at this
  let hH : TwoQuditOp d := opOfSubspace (Submodule.span ℂ {sing})
  have hker : opKerQ hH = Submodule.span ℂ {sing} := opKerQ_opOfSubspace _
  have hdim1 : Module.finrank ℂ (opKerQ hH) = 1 := by rw [hker]; exact finrank_span_singleton hsing_ne
  have hper2 : IsFF2DPeriodicQ hH 0 2 := by
    rw [isFF2DPeriodicQ_zeroV_iff hH (by decide)]
    refine ⟨fun s => sing (s 0, s 1), fun h0 => hsing_ne (by ext ⟨a, b⟩; simpa using congr_fun h0 ![a, b]), fun i => ?_⟩
    have hne : i ≠ ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
    rw [applyTwoSiteQ_eq_zero_iff hH hne]
    intro t; rw [hker]
    fin_cases i
    · dsimp only
      have htv : sliceQ (fun s => sing (s 0, s 1)) ⟨0, by decide⟩ ⟨(0 + 1) % 2, Nat.mod_lt _ (by decide)⟩ t = sing := by
        ext ⟨a, b⟩; simp [sliceQ, setTwoQ]
      rw [htv]; exact Submodule.subset_span (Set.mem_singleton sing)
    · dsimp only
      have hneg : sliceQ (fun s => sing (s 0, s 1)) ⟨1, by decide⟩ ⟨(1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ t = (-1 : ℂ) • sing := by
        ext ⟨a, b⟩; simp only [sliceQ, setTwoQ, Pi.smul_apply, smul_eq_mul, sing, Pi.sub_apply,
          Pi.single_apply, Prod.mk.injEq]
        by_cases h1 : a = i0 ∧ b = i1
        · rcases h1 with ⟨rfl, rfl⟩; simp [hi01, hi01.symm]
        · by_cases h2 : a = i1 ∧ b = i0
          · rcases h2 with ⟨rfl, rfl⟩; simp [hi01, hi01.symm]
          · have hba1 : ¬ (b = i0 ∧ a = i1) := fun ⟨h3, h4⟩ => h2 ⟨h4, h3⟩
            have hba2 : ¬ (b = i1 ∧ a = i0) := fun ⟨h3, h4⟩ => h1 ⟨h4, h3⟩
            simp [h1, h2, hba1, hba2]
      rw [hneg]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton sing))
  have hnot3 : ¬ IsFF2DPeriodicQ hH 0 3 := by
    intro h3
    obtain ⟨⟨u, hu_ne, huH, _⟩, _⟩ :=
      cutoff_2d_open_dimKH_le_one_arbV hH 0 (by omega) (isFF2DOpenQ_of_isFF2DPeriodicQ' h3)
    rw [hker, Submodule.mem_span_singleton] at huH
    rcases huH with ⟨c, hc⟩
    apply hu_ne; ext a
    have h1 := congr_fun hc (a, a)
    simp only [Pi.smul_apply, smul_eq_mul, tensorVecQ, sing, Pi.sub_apply, Pi.single_apply, Prod.mk.injEq] at h1
    have hne1 : ¬ (a = i0 ∧ a = i1) := fun ⟨h0, h1'⟩ => hi01 (h0.symm.trans h1')
    have hne2 : ¬ (a = i1 ∧ a = i0) := fun ⟨h0, h1'⟩ => hi01 (h1'.symm.trans h0)
    simp [hne1, hne2] at h1; exact h1
  exact ⟨hH, 0, opOfSubspace_posSemidef _, Matrix.PosSemidef.zero, hdim1, hper2, hnot3⟩

/-! ### Part 3: Exact Arbitrary-`d` 2D Open (`= 3`!) & 2D Periodic (`= 3`) Cutoffs for `dim K_H, dim K_V ≤ 2` -/

/-- Helper: extend any subspace `T ≤ Qudit d` of dimension `≤ 2` to a 2-dimensional subspace (`2 ≤ d`). -/
private lemma extend_subspace_to_dim2 {d : ℕ} (hd : 2 ≤ d) (T : Submodule ℂ (Qudit d))
    (hT : Module.finrank ℂ T ≤ 2) :
    ∃ S : Submodule ℂ (Qudit d), T ≤ S ∧ Module.finrank ℂ S = 2 := by
  classical
  by_cases h2 : Module.finrank ℂ T = 2
  · exact ⟨T, le_rfl, h2⟩
  · obtain ⟨T', hT'⟩ := Submodule.exists_isCompl T
    have hsum := Submodule.finrank_add_eq_of_isCompl hT'
    have hdimd : Module.finrank ℂ (Qudit d) = d := by simp [Qudit]
    rw [hdimd] at hsum
    let bT' := Module.finBasis ℂ T'
    let k_add := 2 - Module.finrank ℂ T
    have hk_le : k_add ≤ Module.finrank ℂ T' := by omega
    let U : Submodule ℂ (Qudit d) :=
      Submodule.span ℂ (Set.range fun j : Fin k_add => (bT' ⟨j.val, by omega⟩ : Qudit d))
    have hU_le : U ≤ T' := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (bT' ⟨j.val, by omega⟩).2
    have hU_li : LinearIndependent ℂ (fun j : Fin k_add => (bT' ⟨j.val, by omega⟩ : Qudit d)) := by
      have h1 : LinearIndependent ℂ (fun j : Fin k_add => bT' ⟨j.val, by omega⟩) :=
        bT'.linearIndependent.comp (fun j : Fin k_add => (⟨j.val, by omega⟩ : Fin (Module.finrank ℂ T')))
          (fun _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))
      exact h1.map' T'.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hU_dim : Module.finrank ℂ U = k_add := by
      rw [finrank_span_eq_card hU_li, Fintype.card_fin]
    have hinf : T ⊓ U = ⊥ := by
      rw [eq_bot_iff]; exact (inf_le_inf_left T hU_le).trans hT'.disjoint.le_bot
    refine ⟨T ⊔ U, le_sup_left, ?_⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq T U
    rw [hinf, finrank_bot, add_zero, hU_dim] at hsup
    omega

private lemma tensorVecQ_mem_tensorSubspace {d : ℕ} {U W : Submodule ℂ (Qudit d)}
    {u w : Qudit d} (hu : u ∈ U) (hw : w ∈ W) :
    tensorVecQ u w ∈ tensorSubspace U W :=
  (mem_tensorSubspace_iff_slices U W _).mpr
    ⟨fun b => by
       have h : (fun a => tensorVecQ u w (a, b)) = w b • u := by ext a; simp [tensorVecQ, mul_comm]
       rw [h]; exact U.smul_mem (w b) hu,
     fun a => by
       have h : (fun b => tensorVecQ u w (a, b)) = u a • w := by ext b; simp [tensorVecQ]
       rw [h]; exact W.smul_mem (u a) hw⟩

/-- **Universal Structural Reduction (`dim K = 2 ∧ dim G_3 = 2 → K ≤ S ⊗ S, dim S = 2`, ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY two-qudit operator `h : TwoQuditOp d`, if `dim K = 2`
    and `dim G_3(h) = 2`, then `opKerQ h` MUST be supported inside a single 2-dimensional single-qudit
    subspace `S ≤ ℂ^d` (`opKerQ h ≤ S ⊗ S`)! -/
theorem dimK_eq_two_g3_eq_two_imp_subspace2 {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) = 2)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2) :
    ∃ S : Submodule ℂ (Qudit d), Module.finrank ℂ S = 2 ∧ opKerQ h ≤ tensorSubspace S S := by
  classical
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hcard : Fintype.card (Fin d × Fin d) ≤ 1 := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have : d ≤ 1 := by omega
      interval_cases d <;> decide
    have hle : Module.finrank ℂ (opKerQ h) ≤ 1 := by
      calc Module.finrank ℂ (opKerQ h) ≤ Module.finrank ℂ (TwoQudit d) := Submodule.finrank_le _
        _ = Fintype.card (Fin d × Fin d) := Module.finrank_fintype_fun_eq_card ℂ
        _ ≤ 1 := hcard
    omega
  have h3 : IsFF1DOpenQ h 3 := (isFF1DOpenQ_iff_finrank_pos h 3).mpr (by omega)
  rcases dimK_eq_two_classify h hdimK h3 with
    ⟨u, hu_ne, huu⟩ | ⟨S, hSdim, hSle⟩ | ⟨x, v, w, hli, hK⟩
  · -- Case 1: `u ⊗ u ∈ opKerQ h`. Complete `{u ⊗ u}` to a basis `{u ⊗ u, M}` of `opKerQ h`.
    have huu_ne : tensorVecQ u u ≠ 0 := by
      have hex : ∃ a, u a ≠ 0 := by by_contra h0; push Not at h0; exact hu_ne (funext h0)
      rcases hex with ⟨a, ha⟩
      intro h0; exact mul_ne_zero ha ha (by simpa [tensorVecQ] using congr_fun h0 (a, a))
    have hexM : ∃ M ∈ opKerQ h, M ∉ Submodule.span ℂ {tensorVecQ u u} := by
      by_contra hall; push Not at hall
      have hle : opKerQ h ≤ Submodule.span ℂ {tensorVecQ u u} := fun x hx => hall x hx
      have h1 := Submodule.finrank_mono hle
      rw [hdimK, finrank_span_singleton huu_ne] at h1; omega
    rcases hexM with ⟨M, hM_mem, hM_nmem⟩
    have hK_eq_span : ∀ X ∈ opKerQ h, ∃ α β : ℂ, X = α • tensorVecQ u u + β • M := by
      have hliKM : LinearIndependent ℂ ![tensorVecQ u u, M] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
        have hg1 : g 1 = 0 := by
          by_contra h1; apply hM_nmem; rw [Submodule.mem_span_singleton]
          refine ⟨-(g 0 / g 1), ?_⟩
          ext p; have hp := congr_fun hg p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hp ⊢
          apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination -hp
        rw [hg1, zero_smul, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right huu_ne
        intro k; fin_cases k; exact hg0; exact hg1
      have hle_sp : Submodule.span ℂ {tensorVecQ u u, M} ≤ opKerQ h := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl); exact huu; exact hM_mem
      have hdim_sp : Module.finrank ℂ (Submodule.span ℂ {tensorVecQ u u, M}) = 2 := by
        have hrange : Set.range ![tensorVecQ u u, M] = {tensorVecQ u u, M} := by
          ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨k, rfl⟩; fin_cases k; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
        rw [← hrange, finrank_span_eq_card hliKM, Fintype.card_fin]
      have heq := Submodule.eq_of_le_of_finrank_eq hle_sp (by rw [hdim_sp, hdimK])
      intro X hX; rw [← heq, Submodule.mem_span_pair] at hX
      rcases hX with ⟨α, β, hX⟩; exact ⟨α, β, hX.symm⟩
    -- Helper: if `M ∈ tensorSubspace T T` with `u ∈ T` and `finrank T ≤ 2`, we are done!
    have hfinish : ∀ T : Submodule ℂ (Qudit d), u ∈ T → M ∈ tensorSubspace T T →
        Module.finrank ℂ T ≤ 2 →
        ∃ S : Submodule ℂ (Qudit d), Module.finrank ℂ S = 2 ∧ opKerQ h ≤ tensorSubspace S S := by
      intro T huT hMT hTdim
      obtain ⟨S, hTS, hSdim⟩ := extend_subspace_to_dim2 hd2 T hTdim
      refine ⟨S, hSdim, fun X hX => ?_⟩
      obtain ⟨α, β, rfl⟩ := hK_eq_span X hX
      have hsub : tensorSubspace T T ≤ tensorSubspace S S := fun Y hY => by
        rw [mem_tensorSubspace_iff_slices] at hY ⊢
        exact ⟨fun b => hTS (hY.1 b), fun a => hTS (hY.2 a)⟩
      exact (tensorSubspace S S).add_mem
        ((tensorSubspace S S).smul_mem α (tensorVecQ_mem_tensorSubspace (hTS huT) (hTS huT)))
        ((tensorSubspace S S).smul_mem β (hsub hMT))
    -- Pick `Φ ∈ G_3(h)` linearly independent from `U3 := u ⊗ u ⊗ u`!
    let U3 : QState d (Fin 3) := prodStateQ (fun _ : Fin 3 => u)
    have hU3_ne : U3 ≠ 0 := prodStateQ_const_ne_zero hu_ne
    have hU3_mem : U3 ∈ GroundSpace1DOpenQ h 3 := fun i hi =>
      prodStateQ_satisfies_edge huu (by intro e; have := congr_arg Fin.val e; simp at this)
    have hexΦ : ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ∉ Submodule.span ℂ {U3} := by
      by_contra hall; push Not at hall
      have hle : GroundSpace1DOpenQ h 3 ≤ Submodule.span ℂ {U3} := fun x hx => hall x hx
      have h1 := Submodule.finrank_mono hle
      rw [hdim3, finrank_span_singleton hU3_ne] at h1; omega
    rcases hexΦ with ⟨Φ, hΦ_mem, hΦ_nmem⟩
    have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp (hΦ_mem 0 (by decide))
    have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ).mp (hΦ_mem 1 (by decide))
    have hL : ∀ c : Fin d, ∃ α β : ℂ, ∀ a b : Fin d, Φ ![a, b, c] = u a * u b * α + M (a, b) * β := fun c => by
      have hm : (fun p : Fin d × Fin d => Φ ![p.1, p.2, c]) ∈ opKerQ h := by
        convert h01 (fun _ => c) using 1
        ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      obtain ⟨α, β, hαβ⟩ := hK_eq_span _ hm
      exact ⟨α, β, fun a b => by
        have h1 := congr_fun hαβ (a, b); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at h1
        linear_combination h1⟩
    have hR : ∀ a : Fin d, ∃ α β : ℂ, ∀ b c : Fin d, Φ ![a, b, c] = α * u b * u c + β * M (b, c) := fun a => by
      have hm : (fun p : Fin d × Fin d => Φ ![a, p.1, p.2]) ∈ opKerQ h := by
        convert h12 (fun _ => a) using 1
        ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      obtain ⟨α, β, hαβ⟩ := hK_eq_span _ hm
      exact ⟨α, β, fun b c => by
        have h1 := congr_fun hαβ (b, c); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at h1
        linear_combination h1⟩
    choose w₁ w₂ hw using hL
    choose x₁ x₂ hx using hR
    have hEq : ∀ a b c : Fin d,
        u a * u b * w₁ c + M (a, b) * w₂ c = x₁ a * u b * u c + x₂ a * M (b, c) :=
      fun a b c => by rw [← hw c a b, hx a b c]
    have hex_u0 : ∃ a₀ : Fin d, u a₀ ≠ 0 := by by_contra h0; push Not at h0; exact hu_ne (funext h0)
    rcases hex_u0 with ⟨a₀, hua0⟩
    -- Subcase A: `w₂ = 0`
    by_cases hw2_zero : w₂ = 0
    · have hw1_nmem : w₁ ∉ Submodule.span ℂ {u} := by
        intro hmem; rw [Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨α, hα⟩
        apply hΦ_nmem; rw [Submodule.mem_span_singleton]; refine ⟨α, ?_⟩
        ext s; have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
        rw [hs, hw (s 2) (s 0) (s 1), hw2_zero]
        simp only [Pi.zero_apply, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, U3, prodStateQ,
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have h1 := congr_fun hα (s 2); simp only [Pi.smul_apply, smul_eq_mul] at h1
        rw [← h1]; ring
      have hx2_a0 : x₂ a₀ ≠ 0 := by
        intro h0; apply hw1_nmem; rw [Submodule.mem_span_singleton]
        refine ⟨x₁ a₀ / u a₀, ?_⟩; ext c
        have h1 := hEq a₀ a₀ c; rw [hw2_zero, h0] at h1
        simp only [Pi.zero_apply, mul_zero, add_zero, zero_mul, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have h2 : u a₀ * (u a₀ * w₁ c - x₁ a₀ * u c) = 0 := by linear_combination h1
        have h3 := (mul_eq_zero.mp h2).resolve_left hua0
        field_simp [hua0]; linear_combination -h3
      let v : Qudit d := fun c => (u a₀ * w₁ c - x₁ a₀ * u c) / x₂ a₀
      have hM_uv : M = tensorVecQ u v := by
        ext ⟨b, c⟩; have h1 := hEq a₀ b c; rw [hw2_zero] at h1
        simp only [Pi.zero_apply, mul_zero, add_zero, tensorVecQ, v] at h1 ⊢
        field_simp [hx2_a0]; linear_combination -h1
      let T := Submodule.span ℂ {u, v}
      have hT_dim : Module.finrank ℂ T ≤ 2 :=
        (finrank_span_le_card _).trans (by
          have : ({u, v} : Set (Qudit d)).toFinset = ({u, v} : Finset (Qudit d)) := by ext x; simp
          rw [this]; exact Finset.card_le_two)
      have hM_T : M ∈ tensorSubspace T T := by
        rw [hM_uv]
        exact tensorVecQ_mem_tensorSubspace (Submodule.subset_span (Or.inl rfl))
          (Submodule.subset_span (Or.inr rfl))
      exact hfinish T (Submodule.subset_span (Or.inl rfl)) hM_T hT_dim
    -- Subcase B: `x₂ = 0`
    by_cases hx2_zero : x₂ = 0
    · have hx1_nmem : x₁ ∉ Submodule.span ℂ {u} := by
        intro hmem; rw [Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨α, hα⟩
        apply hΦ_nmem; rw [Submodule.mem_span_singleton]; refine ⟨α, ?_⟩
        ext s; have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
        rw [hs, hx (s 0) (s 1) (s 2), hx2_zero]
        simp only [Pi.zero_apply, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, U3, prodStateQ,
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have h1 := congr_fun hα (s 0); simp only [Pi.smul_apply, smul_eq_mul] at h1
        rw [← h1]; ring
      have hw2_a0 : w₂ a₀ ≠ 0 := by
        intro h0; apply hx1_nmem; rw [Submodule.mem_span_singleton]
        refine ⟨w₁ a₀ / u a₀, ?_⟩; ext a
        have h1 := hEq a a₀ a₀; rw [hx2_zero, h0] at h1
        simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have h2 : u a₀ * (u a * w₁ a₀ - x₁ a * u a₀) = 0 := by linear_combination h1
        have h3 := (mul_eq_zero.mp h2).resolve_left hua0
        field_simp [hua0]; linear_combination h3
      let v : Qudit d := fun a => (x₁ a * u a₀ - u a * w₁ a₀) / w₂ a₀
      have hM_vu : M = tensorVecQ v u := by
        ext ⟨a, b⟩; have h1 := hEq a b a₀; rw [hx2_zero] at h1
        simp only [Pi.zero_apply, zero_mul, add_zero, tensorVecQ, v] at h1 ⊢
        field_simp [hw2_a0]; linear_combination h1
      let T := Submodule.span ℂ {u, v}
      have hT_dim : Module.finrank ℂ T ≤ 2 :=
        (finrank_span_le_card _).trans (by
          have : ({u, v} : Set (Qudit d)).toFinset = ({u, v} : Finset (Qudit d)) := by ext x; simp
          rw [this]; exact Finset.card_le_two)
      have hM_T : M ∈ tensorSubspace T T := by
        rw [hM_vu]
        exact tensorVecQ_mem_tensorSubspace (Submodule.subset_span (Or.inr rfl))
          (Submodule.subset_span (Or.inl rfl))
      exact hfinish T (Submodule.subset_span (Or.inl rfl)) hM_T hT_dim
    -- Subcase C: `w₂ ∉ span {u}`
    by_cases hw2_nmem : w₂ ∉ Submodule.span ℂ {u}
    · obtain ⟨g0, hg0_u, hg0_w2⟩ := exists_functional_vanishing_on' (Submodule.span ℂ {u}) hw2_nmem
      let g : Qudit d →ₗ[ℂ] ℂ := (g0 w₂)⁻¹ • g0
      have hgu : g u = 0 := by simp [g, hg0_u u (Submodule.subset_span rfl)]
      have hgw2 : g w₂ = 1 := by simp [g, inv_mul_cancel₀ hg0_w2]
      let v : Qudit d := fun b => g (fun c => M (b, c))
      let M' : TwoQudit d := M + g w₁ • tensorVecQ u u
      have hM'_eq : M' = tensorVecQ x₂ v := by
        ext ⟨a, b⟩
        have hlin : g (fun c => u a * u b * w₁ c + M (a, b) * w₂ c) =
            g (fun c => x₁ a * u b * u c + x₂ a * M (b, c)) :=
          congr_arg g (funext fun c => hEq a b c)
        have hL' : g (fun c => u a * u b * w₁ c + M (a, b) * w₂ c) =
            (u a * u b) * g w₁ + M (a, b) := by
          have hf : (fun c => u a * u b * w₁ c + M (a, b) * w₂ c) = (u a * u b) • w₁ + M (a, b) • w₂ := by
            ext c; simp
          rw [hf, map_add, map_smul, map_smul, hgw2]; simp
        have hR' : g (fun c => x₁ a * u b * u c + x₂ a * M (b, c)) = x₂ a * v b := by
          have hf : (fun c => x₁ a * u b * u c + x₂ a * M (b, c)) = (x₁ a * u b) • u + x₂ a • (fun c => M (b, c)) := by
            ext c; simp
          rw [hf, map_add, map_smul, map_smul, hgu]; simp [v]
        rw [hL', hR'] at hlin
        simp only [M', Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ]
        linear_combination hlin
      by_cases hx2_mem : x₂ ∈ Submodule.span ℂ {u}
      · rw [Submodule.mem_span_singleton] at hx2_mem; rcases hx2_mem with ⟨α, rfl⟩
        let T := Submodule.span ℂ {u, v}
        have hT_dim : Module.finrank ℂ T ≤ 2 :=
          (finrank_span_le_card _).trans (by
            have : ({u, v} : Set (Qudit d)).toFinset = ({u, v} : Finset (Qudit d)) := by ext x; simp
            rw [this]; exact Finset.card_le_two)
        have hM_T : M ∈ tensorSubspace T T := by
          have h1 : M = M' - g w₁ • tensorVecQ u u := by dsimp [M']; abel
          rw [h1, hM'_eq]
          refine (tensorSubspace T T).sub_mem ?_
            ((tensorSubspace T T).smul_mem _ (tensorVecQ_mem_tensorSubspace
              (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inl rfl))))
          exact tensorVecQ_mem_tensorSubspace
            (T.smul_mem α (Submodule.subset_span (Or.inl rfl))) (Submodule.subset_span (Or.inr rfl))
        exact hfinish T (Submodule.subset_span (Or.inl rfl)) hM_T hT_dim
      · -- `x₂ ∉ span {u}`: contract `a` with `f` (`f u = 0, f x₂ = 1`) → forces `v ∈ span {u, x₂}`!
        obtain ⟨f0, hf0_u, hf0_x2⟩ := exists_functional_vanishing_on' (Submodule.span ℂ {u}) hx2_mem
        let f : Qudit d →ₗ[ℂ] ℂ := (f0 x₂)⁻¹ • f0
        have hfu : f u = 0 := by simp [f, hf0_u u (Submodule.subset_span rfl)]
        have hfx2 : f x₂ = 1 := by simp [f, inv_mul_cancel₀ hf0_x2]
        let x₁' : Qudit d := x₁ - g w₁ • x₂
        have hEq' : ∀ a b c : Fin d,
            u a * u b * (w₁ c - g w₁ * w₂ c) + x₂ a * v b * w₂ c =
              x₁' a * u b * u c + x₂ a * (x₂ b * v c) := fun a b c => by
          have h1 := hEq a b c
          have hMab : M (a, b) = x₂ a * v b - g w₁ * (u a * u b) := by
            have := congr_fun hM'_eq (a, b); simp only [M', Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at this
            linear_combination this
          have hMbc : M (b, c) = x₂ b * v c - g w₁ * (u b * u c) := by
            have := congr_fun hM'_eq (b, c); simp only [M', Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at this
            linear_combination this
          simp only [x₁', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [hMab, hMbc] at h1; linear_combination h1
        have hbc : ∀ b c : Fin d, v b * w₂ c = f x₁' * (u b * u c) + x₂ b * v c := fun b c => by
          have hlin : f (fun a => u a * u b * (w₁ c - g w₁ * w₂ c) + x₂ a * v b * w₂ c) =
              f (fun a => x₁' a * u b * u c + x₂ a * (x₂ b * v c)) :=
            congr_arg f (funext fun a => hEq' a b c)
          have hL' : f (fun a => u a * u b * (w₁ c - g w₁ * w₂ c) + x₂ a * v b * w₂ c) = v b * w₂ c := by
            have hf : (fun a => u a * u b * (w₁ c - g w₁ * w₂ c) + x₂ a * v b * w₂ c) =
                (u b * (w₁ c - g w₁ * w₂ c)) • u + (v b * w₂ c) • x₂ := by ext a; simp; ring
            rw [hf, map_add, map_smul, map_smul, hfu, hfx2]; simp
          have hR' : f (fun a => x₁' a * u b * u c + x₂ a * (x₂ b * v c)) = f x₁' * (u b * u c) + x₂ b * v c := by
            have hf : (fun a => x₁' a * u b * u c + x₂ a * (x₂ b * v c)) =
                (u b * u c) • x₁' + (x₂ b * v c) • x₂ := by ext a; simp; ring
            rw [hf, map_add, map_smul, map_smul, hfx2]; simp; ring
          rw [hL', hR'] at hlin; exact hlin
        let T := Submodule.span ℂ {u, x₂}
        have hv_mem_T : v ∈ T := by
          by_contra hv_nmem
          obtain ⟨γ, hγT, hγv⟩ := exists_functional_vanishing_on' T hv_nmem
          have hγu : γ u = 0 := hγT u (Submodule.subset_span (Or.inl rfl))
          have hγx2 : γ x₂ = 0 := hγT x₂ (Submodule.subset_span (Or.inr rfl))
          apply hw2_zero; ext c
          have hlin : γ (fun b => v b * w₂ c) = γ (fun b => f x₁' * (u b * u c) + x₂ b * v c) :=
            congr_arg γ (funext fun b => hbc b c)
          have hL' : γ (fun b => v b * w₂ c) = w₂ c * γ v := by
            have hf : (fun b => v b * w₂ c) = w₂ c • v := by ext b; simp [mul_comm]
            rw [hf, map_smul, smul_eq_mul]
          have hR' : γ (fun b => f x₁' * (u b * u c) + x₂ b * v c) = 0 := by
            have hf : (fun b => f x₁' * (u b * u c) + x₂ b * v c) = (f x₁' * u c) • u + v c • x₂ := by
              ext b; simp; ring
            rw [hf, map_add, map_smul, map_smul, hγu, hγx2]; simp
          rw [hL', hR'] at hlin
          exact (mul_eq_zero.mp hlin).resolve_right hγv
        have hT_dim : Module.finrank ℂ T ≤ 2 :=
          (finrank_span_le_card _).trans (by
            have : ({u, x₂} : Set (Qudit d)).toFinset = ({u, x₂} : Finset (Qudit d)) := by ext x; simp
            rw [this]; exact Finset.card_le_two)
        have hM_T : M ∈ tensorSubspace T T := by
          have h1 : M = M' - g w₁ • tensorVecQ u u := by dsimp [M']; abel
          rw [h1, hM'_eq]
          exact (tensorSubspace T T).sub_mem
            (tensorVecQ_mem_tensorSubspace (Submodule.subset_span (Or.inr rfl)) hv_mem_T)
            ((tensorSubspace T T).smul_mem _ (tensorVecQ_mem_tensorSubspace
              (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inl rfl))))
        exact hfinish T (Submodule.subset_span (Or.inl rfl)) hM_T hT_dim
    -- Subcase D: `x₂ ∉ span {u}` (mirror of Subcase C)
    by_cases hx2_nmem : x₂ ∉ Submodule.span ℂ {u}
    · obtain ⟨f0, hf0_u, hf0_x2⟩ := exists_functional_vanishing_on' (Submodule.span ℂ {u}) hx2_nmem
      let f : Qudit d →ₗ[ℂ] ℂ := (f0 x₂)⁻¹ • f0
      have hfu : f u = 0 := by simp [f, hf0_u u (Submodule.subset_span rfl)]
      have hfx2 : f x₂ = 1 := by simp [f, inv_mul_cancel₀ hf0_x2]
      let v : Qudit d := fun b => f (fun a => M (a, b))
      let M' : TwoQudit d := M + f x₁ • tensorVecQ u u
      have hM'_eq : M' = tensorVecQ v w₂ := by
        ext ⟨b, c⟩
        have hlin : f (fun a => u a * u b * w₁ c + M (a, b) * w₂ c) =
            f (fun a => x₁ a * u b * u c + x₂ a * M (b, c)) :=
          congr_arg f (funext fun a => hEq a b c)
        have hL' : f (fun a => u a * u b * w₁ c + M (a, b) * w₂ c) = v b * w₂ c := by
          have hf : (fun a => u a * u b * w₁ c + M (a, b) * w₂ c) =
              (u b * w₁ c) • u + w₂ c • (fun a => M (a, b)) := by ext a; simp; ring
          rw [hf, map_add, map_smul, map_smul, hfu]; simp [v]; ring
        have hR' : f (fun a => x₁ a * u b * u c + x₂ a * M (b, c)) = (u b * u c) * f x₁ + M (b, c) := by
          have hf : (fun a => x₁ a * u b * u c + x₂ a * M (b, c)) = (u b * u c) • x₁ + M (b, c) • x₂ := by
            ext a; simp; ring
          rw [hf, map_add, map_smul, map_smul, hfx2]; simp
        rw [hL', hR'] at hlin
        simp only [M', Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ]
        linear_combination -hlin
      push Not at hw2_nmem
      rw [Submodule.mem_span_singleton] at hw2_nmem; rcases hw2_nmem with ⟨α, rfl⟩
      let T := Submodule.span ℂ {u, v}
      have hT_dim : Module.finrank ℂ T ≤ 2 :=
        (finrank_span_le_card _).trans (by
          have : ({u, v} : Set (Qudit d)).toFinset = ({u, v} : Finset (Qudit d)) := by ext x; simp
          rw [this]; exact Finset.card_le_two)
      have hM_T : M ∈ tensorSubspace T T := by
        have h1 : M = M' - f x₁ • tensorVecQ u u := by dsimp [M']; abel
        rw [h1, hM'_eq]
        exact (tensorSubspace T T).sub_mem
          (tensorVecQ_mem_tensorSubspace (Submodule.subset_span (Or.inr rfl))
            (T.smul_mem α (Submodule.subset_span (Or.inl rfl))))
          ((tensorSubspace T T).smul_mem _ (tensorVecQ_mem_tensorSubspace
            (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inl rfl))))
      exact hfinish T (Submodule.subset_span (Or.inl rfl)) hM_T hT_dim
    -- Subcase E: BOTH `w₂ ∈ span {u}` and `x₂ ∈ span {u}` (and nonzero)!
    · push Not at hw2_nmem hx2_nmem
      rw [Submodule.mem_span_singleton] at hw2_nmem hx2_nmem
      rcases hw2_nmem with ⟨α, hα_eq⟩
      rcases hx2_nmem with ⟨β, hβ_eq⟩
      have hα_ne : α ≠ 0 := fun h0 => hw2_zero (by rw [← hα_eq, h0, zero_smul])
      have hβ_ne : β ≠ 0 := fun h0 => hx2_zero (by rw [← hβ_eq, h0, zero_smul])
      have hEqE : ∀ a b c : Fin d,
          u a * u b * w₁ c + α * M (a, b) * u c = x₁ a * u b * u c + β * u a * M (b, c) := fun a b c => by
        have h1 := hEq a b c
        rw [← hα_eq, ← hβ_eq] at h1
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        linear_combination h1
      let f₀ : Qudit d →ₗ[ℂ] ℂ :=
        { toFun := fun v => (u a₀)⁻¹ * v a₀
          map_add' := fun x y => by simp; ring
          map_smul' := fun c x => by simp; ring }
      have hf0u : f₀ u = 1 := by simp [f₀, inv_mul_cancel₀ hua0]
      let z : Qudit d := fun b => f₀ (fun c => M (b, c))
      let p : Qudit d := fun a => x₁ a - f₀ w₁ * u a
      have hαM : ∀ a b : Fin d, α * M (a, b) = p a * u b + β * u a * z b := fun a b => by
        have hlin := congr_arg f₀ (funext fun c => hEqE a b c)
        have hL' : f₀ (fun c => u a * u b * w₁ c + α * M (a, b) * u c) =
            (u a * u b) * f₀ w₁ + α * M (a, b) := by
          have hf : (fun c => u a * u b * w₁ c + α * M (a, b) * u c) = (u a * u b) • w₁ + (α * M (a, b)) • u := by
            ext c; simp
          rw [hf, map_add, map_smul, map_smul, hf0u]; simp
        have hR' : f₀ (fun c => x₁ a * u b * u c + β * u a * M (b, c)) = x₁ a * u b + β * u a * z b := by
          have hf : (fun c => x₁ a * u b * u c + β * u a * M (b, c)) = (x₁ a * u b) • u + (β * u a) • (fun c => M (b, c)) := by
            ext c; simp
          rw [hf, map_add, map_smul, map_smul, hf0u]; simp [z]
        rw [hL', hR'] at hlin; dsimp only [p]; linear_combination hlin
      have hbcE : ∀ b c : Fin d,
          u b * (α * w₁ c - α * f₀ w₁ * u c - β ^ 2 * z c) + β * (α * z b - p b) * u c = 0 := fun b c => by
        have h1 := hEqE a₀ b c
        have h2 := hαM a₀ b
        have h3 := hαM b c
        have hmul : u a₀ * (u b * (α * w₁ c - α * f₀ w₁ * u c - β ^ 2 * z c) + β * (α * z b - p b) * u c) = 0 := by
          dsimp only [p] at h2 ⊢
          linear_combination α * h1 - α * u c * h2 + β * u a₀ * h3
        exact (mul_eq_zero.mp hmul).resolve_left hua0
      have hdiff_mem : α • z - p ∈ Submodule.span ℂ {u} := by
        by_contra hnm
        obtain ⟨γ, hγu, hγne⟩ := exists_functional_vanishing_on' (Submodule.span ℂ {u}) hnm
        have hγu0 : γ u = 0 := hγu u (Submodule.subset_span rfl)
        have hlin := congr_arg γ (funext fun b => hbcE b a₀)
        have hf : (fun b => u b * (α * w₁ a₀ - α * f₀ w₁ * u a₀ - β ^ 2 * z a₀) + β * (α * z b - p b) * u a₀) =
            (α * w₁ a₀ - α * f₀ w₁ * u a₀ - β ^ 2 * z a₀) • u + (β * u a₀) • (α • z - p) := by
          ext b; simp; ring
        change γ _ = γ 0 at hlin
        rw [hf, map_add, map_smul, map_smul, hγu0, smul_zero, zero_add, map_zero, smul_eq_mul] at hlin
        exact hγne ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hβ_ne hua0))
      let T := Submodule.span ℂ {u, z}
      have hp_mem : p ∈ T := by
        have h1 : p = α • z - (α • z - p) := by abel
        rw [h1]
        have hle : Submodule.span ℂ {u} ≤ T := Submodule.span_mono (by simp)
        exact T.sub_mem (T.smul_mem α (Submodule.subset_span (Or.inr rfl))) (hle hdiff_mem)
      have hT_dim : Module.finrank ℂ T ≤ 2 :=
        (finrank_span_le_card _).trans (by
          have : ({u, z} : Set (Qudit d)).toFinset = ({u, z} : Finset (Qudit d)) := by ext x; simp
          rw [this]; exact Finset.card_le_two)
      have hM_T : M ∈ tensorSubspace T T := by
        have hM_eq : M = α⁻¹ • (tensorVecQ p u + β • tensorVecQ u z) := by
          ext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, tensorVecQ]
          have h1 := hαM a b; field_simp [hα_ne]; linear_combination h1
        rw [hM_eq]
        exact (tensorSubspace T T).smul_mem α⁻¹
          ((tensorSubspace T T).add_mem
            (tensorVecQ_mem_tensorSubspace hp_mem (Submodule.subset_span (Or.inl rfl)))
            ((tensorSubspace T T).smul_mem β
              (tensorVecQ_mem_tensorSubspace (Submodule.subset_span (Or.inl rfl))
                (Submodule.subset_span (Or.inr rfl)))))
      exact hfinish T (Submodule.subset_span (Or.inl rfl)) hM_T hT_dim
  · -- Case 2: already done!
    exact ⟨S, hSdim, hSle⟩
  · -- Case 3: `indep_chain_obstructions` forces `dim G_3 ≤ 1`, contradicting `dim G_3 = 2`!
    have hle1 := (indep_chain_obstructions h hli hK).1
    omega

/-- Tensor-product state lift from `ℂ^m` to `ℂ^d` along single-site embedding `E`. -/
private def liftStateQ {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (E : Matrix (Fin d) (Fin m) ℂ) (φ : QState m V) : QState d V :=
  fun s => ∑ t : V → Fin m, (∏ v : V, E (s v) (t v)) * φ t

/-- Tensor-product state pull from `ℂ^d` to `ℂ^m` along single-site projection `P`. -/
private def pullStateQ {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix (Fin m) (Fin d) ℂ) (ψ : QState d V) : QState m V :=
  fun t => ∑ s : V → Fin d, (∏ v : V, P (t v) (s v)) * ψ s

private lemma pullStateQ_liftStateQ {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (E : Matrix (Fin d) (Fin m) ℂ) (P : Matrix (Fin m) (Fin d) ℂ)
    (hPE : P * E = 1) (φ : QState m V) :
    pullStateQ P (liftStateQ E φ) = φ := by
  ext t
  simp only [pullStateQ, liftStateQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t' : V → Fin m,
      (∑ s : V → Fin d, (∏ v : V, P (t v) (s v)) * ((∏ v : V, E (s v) (t' v)) * φ t')) =
        (∏ v : V, if t v = t' v then (1 : ℂ) else 0) * φ t' := fun t' => by
    have h1 : (∑ s : V → Fin d, (∏ v : V, P (t v) (s v)) * ((∏ v : V, E (s v) (t' v)) * φ t')) =
        (∑ s : V → Fin d, ∏ v : V, (P (t v) (s v) * E (s v) (t' v))) * φ t' := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
    rw [h1, ← Fintype.prod_sum (fun v a => P (t v) a * E a (t' v))]
    congr 1; refine Finset.prod_congr rfl fun v _ => ?_
    have hpe := congr_fun (congr_fun hPE (t v)) (t' v)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hpe
  simp_rw [hterm]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ hne
    have hex : ∃ v : V, t v ≠ t' v := by by_contra h0; push Not at h0; exact hne (funext h0).symm
    rcases hex with ⟨v, hv⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ t) hm

private lemma liftStateQ_pullStateQ_of_fib {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (S : Submodule ℂ (Qudit d))
    (E : Matrix (Fin d) (Fin m) ℂ) (P : Matrix (Fin m) (Fin d) ℂ)
    (hEP_on_S : ∀ u ∈ S, E *ᵥ (P *ᵥ u) = u) (ψ : QState d V)
    (hfib : ∀ (v : V) (s : V → Fin d), (fun a => ψ (Function.update s v a)) ∈ S) :
    liftStateQ E (pullStateQ P ψ) = ψ := by
  have hstep : ∀ (U : Finset V) (s : V → Fin d),
      ∑ r : V → Fin d, (∏ v ∈ U, ∑ i : Fin m, E (s v) i * P i (r v)) *
        (∏ v ∈ Uᶜ, if r v = s v then (1 : ℂ) else 0) * ψ r = ψ s := by
    intro U
    induction U using Finset.induction with
    | empty =>
      intro s
      simp only [Finset.prod_empty, one_mul, Finset.compl_empty]
      rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hne
        have hex : ∃ v : V, r v ≠ s v := by by_contra h0; push Not at h0; exact hne (funext h0)
        rcases hex with ⟨v, hv⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    | @insert u U hu ih =>
      intro s
      have hcomp : (insert u U)ᶜ = Uᶜ.erase u := by ext v; simp
      have hu_mem : u ∈ Uᶜ := Finset.mem_compl.mpr hu
      have hsum_split :
          (∑ r : V → Fin d, (∏ v ∈ insert u U, ∑ i : Fin m, E (s v) i * P i (r v)) *
            (∏ v ∈ (insert u U)ᶜ, if r v = s v then (1 : ℂ) else 0) * ψ r) =
          ∑ a : Fin d, (∑ i : Fin m, E (s u) i * P i a) *
            (∑ r : V → Fin d, (∏ v ∈ U, ∑ i : Fin m, E (Function.update s u a v) i * P i (r v)) *
              (∏ v ∈ Uᶜ, if r v = Function.update s u a v then (1 : ℂ) else 0) * ψ r) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.prod_insert hu, Finset.sum_eq_single (r u)]
        · have h1 : (∏ v ∈ U, ∑ i : Fin m, E (Function.update s u (r u) v) i * P i (r v)) =
              ∏ v ∈ U, ∑ i : Fin m, E (s v) i * P i (r v) :=
            Finset.prod_congr rfl fun v hv => by
              have hvu : v ≠ u := fun e => hu (e ▸ hv)
              simp [Function.update, hvu]
          have h2 : (∏ v ∈ Uᶜ, if r v = Function.update s u (r u) v then (1 : ℂ) else 0) =
              ∏ v ∈ (insert u U)ᶜ, if r v = s v then (1 : ℂ) else 0 := by
            rw [← Finset.mul_prod_erase Uᶜ _ hu_mem, ← hcomp]
            simp only [Function.update_self, ↓reduceIte, one_mul]
            refine Finset.prod_congr rfl fun v hv => ?_
            have hvu : v ≠ u := (Finset.mem_erase.mp (hcomp ▸ hv)).1
            simp [Function.update, hvu]
          rw [h1, h2]; ring
        · intro a _ hne
          have h0 : (∏ v ∈ Uᶜ, if r v = Function.update s u a v then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero hu_mem (by simp [Function.update_self, Ne.symm hne])
          rw [h0, mul_zero, zero_mul, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ (r u)) hm
      rw [hsum_split]
      simp_rw [ih]
      have hEP := congr_fun (hEP_on_S (fun a => ψ (Function.update s u a)) (hfib u s)) (s u)
      simp only [Matrix.mulVec, dotProduct, Function.update_eq_self] at hEP
      conv_rhs => rw [← hEP]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  ext s
  have hfull := hstep Finset.univ s
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one] at hfull
  rw [← hfull]
  simp only [liftStateQ, pullStateQ, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfac : (∑ t : V → Fin m, (∏ v : V, E (s v) (t v)) * ((∏ v : V, P (t v) (r v)) * ψ r)) =
      (∑ t : V → Fin m, ∏ v : V, (E (s v) (t v) * P (t v) (r v))) * ψ r := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hfac, ← Fintype.prod_sum (fun v i => E (s v) i * P i (r v))]

private lemma sum_split_twoQ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {u w : V} (huw : u ≠ w)
    (F : (V → Fin n) → ℂ) :
    (∑ t : V → Fin n, F t) =
      ∑ bg : { k : V // k ≠ u ∧ k ≠ w } → Fin n,
        ∑ p : Fin n × Fin n,
          F (fun k => if h1 : k = u then p.1 else if h2 : k = w then p.2 else bg ⟨k, h1, h2⟩) := by
  let e : ({ k : V // k ≠ u ∧ k ≠ w } → Fin n) × (Fin n × Fin n) ≃ (V → Fin n) :=
    { toFun := fun ⟨bg, ⟨a, b⟩⟩ k =>
        if h1 : k = u then a else if h2 : k = w then b else bg ⟨k, h1, h2⟩
      invFun := fun t => (fun k => t k.val, (t u, t w))
      left_inv := fun ⟨bg, ⟨a, b⟩⟩ => by
        ext k
        · simp [k.2.1, k.2.2]
        · simp
        · simp [huw.symm]
      right_inv := fun t => by
        funext k; dsimp only; split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl }
  symm
  exact (Fintype.sum_prod_type _).symm.trans (Fintype.sum_equiv e _ _ (fun _ => rfl))

private lemma prod_split_twoQ {V : Type} [Fintype V] [DecidableEq V] {u w : V} (huw : u ≠ w)
    (g : V → ℂ) :
    (∏ k : V, g k) = g u * g w * (∏ k : { k : V // k ≠ u ∧ k ≠ w }, g k.val) := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ u),
    ← Finset.mul_prod_erase (Finset.univ.erase u) g (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
    ← mul_assoc]
  congr 1; symm
  refine Finset.prod_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k _; rw [Finset.mem_erase, Finset.mem_erase]; exact ⟨k.2.2, k.2.1, Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h; exact Subtype.ext h
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact ⟨⟨k, hk.2.1, hk.1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma liftStateQ_satisfiesEdgeQ {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (E : Matrix (Fin d) (Fin m) ℂ) (E2 : Matrix (Fin d × Fin d) (Fin m × Fin m) ℂ)
    (hE2 : ∀ p q, E2 p q = E p.1 q.1 * E p.2 q.2)
    (h₀ : TwoQuditOp d) (h₀S : TwoQuditOp m) (hker : opKerQ h₀S = (opKerQ h₀).comap E2.mulVecLin)
    {u w : V} (huw : u ≠ w) (φ : QState m V)
    (hsat : SatisfiesEdgeQ (opKerQ h₀S) u w φ) :
    SatisfiesEdgeQ (opKerQ h₀) u w (liftStateQ E φ) := by
  intro s
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : sliceQ (liftStateQ E φ) u w s = 0 := by
      ext ⟨a, b⟩; simp only [sliceQ, liftStateQ, Pi.zero_apply]
      exact Finset.sum_eq_zero fun t _ => Fin.elim0 (t u)
    rw [h0]; exact (opKerQ h₀).zero_mem
  · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
    let extendBg (bg : { k : V // k ≠ u ∧ k ≠ w } → Fin m) : V → Fin m :=
      fun k => if h1 : k = u then i0 else if h2 : k = w then i0 else bg ⟨k, h1, h2⟩
    have hslice : sliceQ (liftStateQ E φ) u w s =
        ∑ bg : { k : V // k ≠ u ∧ k ≠ w } → Fin m,
          (∏ k : { k : V // k ≠ u ∧ k ≠ w }, E (s k.val) (bg k)) •
            (E2 *ᵥ sliceQ φ u w (extendBg bg)) := by
      ext ⟨a, b⟩
      simp only [sliceQ, liftStateQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, hE2]
      rw [sum_split_twoQ huw]
      refine Finset.sum_congr rfl fun bg _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      let f : V → Fin m := fun k => if h1 : k = u then p.1 else if h2 : k = w then p.2 else bg ⟨k, h1, h2⟩
      have hpf : (∏ k : V, E (setTwoQ s u w a b k) (f k)) =
          E a p.1 * E b p.2 * (∏ k : { k : V // k ≠ u ∧ k ≠ w }, E (s k.val) (bg k)) := by
        rw [prod_split_twoQ huw]
        simp only [setTwoQ_first, setTwoQ_second _ huw, f, ↓reduceDIte, huw.symm]
        congr 1; refine Finset.prod_congr rfl fun k _ => ?_
        simp [setTwoQ, k.2.1, k.2.2]
      have hf_eq : f = setTwoQ (extendBg bg) u w p.1 p.2 := by
        funext k; simp only [f, setTwoQ, extendBg]; split_ifs <;> rfl
      change (∏ k : V, E (setTwoQ s u w a b k) (f k)) * φ f = _
      rw [hpf, hf_eq]; ring
    rw [hslice]
    refine (opKerQ h₀).sum_mem fun bg _ => (opKerQ h₀).smul_mem _ ?_
    have hmem := hsat (extendBg bg)
    rwa [hker] at hmem

private lemma pullStateQ_satisfiesEdgeQ {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (S : Submodule ℂ (Qudit d))
    (P : Matrix (Fin m) (Fin d) ℂ)
    (E2 : Matrix (Fin d × Fin d) (Fin m × Fin m) ℂ)
    (P2 : Matrix (Fin m × Fin m) (Fin d × Fin d) ℂ)
    (hP2 : ∀ q p, P2 q p = P q.1 p.1 * P q.2 p.2)
    (hE2P2 : ∀ v ∈ tensorSubspace S S, E2 *ᵥ (P2 *ᵥ v) = v)
    (h₀ : TwoQuditOp d) (h₀S : TwoQuditOp m)
    (hsub : opKerQ h₀ ≤ tensorSubspace S S) (hker : opKerQ h₀S = (opKerQ h₀).comap E2.mulVecLin)
    {u w : V} (huw : u ≠ w) (ψ : QState d V)
    (hsat : SatisfiesEdgeQ (opKerQ h₀) u w ψ) :
    SatisfiesEdgeQ (opKerQ h₀S) u w (pullStateQ P ψ) := by
  intro t
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : sliceQ (pullStateQ P ψ) u w t = 0 := by
      ext ⟨i, j⟩; simp only [sliceQ, pullStateQ, Pi.zero_apply]
      exact Finset.sum_eq_zero fun s _ => Fin.elim0 (s u)
    rw [h0]; exact (opKerQ h₀S).zero_mem
  · let a0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    let extendBg (bg : { k : V // k ≠ u ∧ k ≠ w } → Fin d) : V → Fin d :=
      fun k => if h1 : k = u then a0 else if h2 : k = w then a0 else bg ⟨k, h1, h2⟩
    have hslice : sliceQ (pullStateQ P ψ) u w t =
        ∑ bg : { k : V // k ≠ u ∧ k ≠ w } → Fin d,
          (∏ k : { k : V // k ≠ u ∧ k ≠ w }, P (t k.val) (bg k)) •
            (P2 *ᵥ sliceQ ψ u w (extendBg bg)) := by
      ext ⟨i, j⟩
      simp only [sliceQ, pullStateQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, hP2]
      rw [sum_split_twoQ huw]
      refine Finset.sum_congr rfl fun bg _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      let f : V → Fin d := fun k => if h1 : k = u then p.1 else if h2 : k = w then p.2 else bg ⟨k, h1, h2⟩
      have hpf : (∏ k : V, P (setTwoQ t u w i j k) (f k)) =
          P i p.1 * P j p.2 * (∏ k : { k : V // k ≠ u ∧ k ≠ w }, P (t k.val) (bg k)) := by
        rw [prod_split_twoQ huw]
        simp only [setTwoQ_first, setTwoQ_second _ huw, f, ↓reduceDIte, huw.symm]
        congr 1; refine Finset.prod_congr rfl fun k _ => ?_
        simp [setTwoQ, k.2.1, k.2.2]
      have hf_eq : f = setTwoQ (extendBg bg) u w p.1 p.2 := by
        funext k; simp only [f, setTwoQ, extendBg]; split_ifs <;> rfl
      change (∏ k : V, P (setTwoQ t u w i j k) (f k)) * ψ f = _
      rw [hpf, hf_eq]; ring
    rw [hslice]
    refine (opKerQ h₀S).sum_mem fun bg _ => (opKerQ h₀S).smul_mem _ ?_
    rw [hker]; change E2 *ᵥ (P2 *ᵥ sliceQ ψ u w (extendBg bg)) ∈ opKerQ h₀
    rw [hE2P2 _ (hsub (hsat (extendBg bg)))]
    exact hsat (extendBg bg)

/-- Helper: restrict a 2D pair `(hH, hV)` simultaneously to a common `m`-dimensional subspace `S ≤ ℂ^d`
    when `opKerQ hH ≤ S ⊗ S` and `opKerQ hV ≤ S ⊗ S`. Preserves `finrank (opKerQ)`, `IsFF2DOpenQ` (`L ≥ 2`),
    and `IsFF2DPeriodicQ` (`L ≥ 2`). -/
private lemma restrict_2d_to_subspace {d m : ℕ} (hH hV : TwoQuditOp d) (S : Submodule ℂ (Qudit d))
    (hdim : Module.finrank ℂ S = m)
    (hsubH : opKerQ hH ≤ tensorSubspace S S) (hsubV : opKerQ hV ≤ tensorSubspace S S) :
    ∃ hHS hVS : TwoQuditOp m,
      Module.finrank ℂ (opKerQ hHS) = Module.finrank ℂ (opKerQ hH) ∧
      Module.finrank ℂ (opKerQ hVS) = Module.finrank ℂ (opKerQ hV) ∧
      (∀ L : ℕ, IsFF2DOpenQ hHS hVS L → IsFF2DOpenQ hH hV L) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF2DOpenQ hHS hVS L ↔ IsFF2DOpenQ hH hV L)) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF2DPeriodicQ hHS hVS L ↔ IsFF2DPeriodicQ hH hV L)) := by
  let bS : Module.Basis (Fin m) ℂ S := Module.finBasisOfFinrankEq ℂ S hdim
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  let eS := Submodule.prodEquivOfIsCompl S S' hS'
  let projS : Qudit d →ₗ[ℂ] S := LinearMap.fst ℂ S S' ∘ₗ eS.symm.toLinearMap
  have hprojS_id : ∀ u ∈ S, (projS u : Qudit d) = u := fun u hu => by
    have h2 : eS.symm u = (⟨u, hu⟩, 0) := eS.injective (by rw [eS.apply_symm_apply]; simp [eS])
    simp [projS, h2]
  let E : Matrix (Fin d) (Fin m) ℂ := Matrix.of fun a i => (bS i : Qudit d) a
  let P : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun i a => bS.coord i (projS (Pi.single a 1))
  have hPE : P * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, E, Matrix.of_apply, Matrix.one_apply]
    have hlin : ∑ a : Fin d, bS.coord i (projS (Pi.single a 1)) * (bS j : Qudit d) a =
        bS.coord i (projS (bS j : Qudit d)) := by
      have hexp : (bS j : Qudit d) = ∑ a : Fin d, (bS j : Qudit d) a • Pi.single a (1 : ℂ) := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    have hproj_j : projS (bS j : Qudit d) = bS j := Subtype.ext (hprojS_id (bS j) (bS j).2)
    rw [hproj_j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hEP_on_S : ∀ u ∈ S, E *ᵥ (P *ᵥ u) = u := fun u hu => by
    have hPu : ∀ i, (P *ᵥ u) i = bS.coord i (projS u) := fun i => by
      have hexp : u = ∑ a : Fin d, u a • Pi.single a (1 : ℂ) := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum, map_sum]
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
    have hproj : projS u = ∑ i, bS.coord i (projS u) • bS i := (bS.sum_repr (projS u)).symm
    have h2 := congr_arg S.subtype hproj
    simp only [Submodule.coe_subtype, map_sum, map_smul] at h2
    rw [hprojS_id u hu] at h2
    ext a; rw [Matrix.mulVec, dotProduct]; simp_rw [hPu, E, Matrix.of_apply]
    have h3 := congr_fun h2 a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
    conv_rhs => rw [h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let E2 : Matrix (Fin d × Fin d) (Fin m × Fin m) ℂ := Matrix.of fun p q => E p.1 q.1 * E p.2 q.2
  let P2 : Matrix (Fin m × Fin m) (Fin d × Fin d) ℂ := Matrix.of fun q p => P q.1 p.1 * P q.2 p.2
  have hE2_def : ∀ p q, E2 p q = E p.1 q.1 * E p.2 q.2 := fun _ _ => rfl
  have hP2_def : ∀ q p, P2 q p = P q.1 p.1 * P q.2 p.2 := fun _ _ => rfl
  have hP2E2 : P2 * E2 = 1 := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.mul_apply, P2, E2, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hfac : (∑ a : Fin d, ∑ b : Fin d, P i1 a * P i2 b * (E a j1 * E b j2)) =
        (∑ a : Fin d, P i1 a * E a j1) * (∑ b : Fin d, P i2 b * E b j2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac]
    have h1 := congr_fun (congr_fun hPE i1) j1
    have h2 := congr_fun (congr_fun hPE i2) j2
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h2; rw [h1, h2]
    by_cases e1 : i1 = j1 <;> by_cases e2 : i2 = j2 <;> simp [e1, e2]
  have hE2P2_on_SS : ∀ v ∈ tensorSubspace S S, E2 *ᵥ (P2 *ᵥ v) = v := fun v hv => by
    rw [mem_tensorSubspace_iff_slices] at hv
    have h1 : ∀ a b, (E2 *ᵥ (P2 *ᵥ v)) (a, b) =
        ∑ a' : Fin d, (∑ i : Fin m, E a i * P i a') *
          (∑ b' : Fin d, (∑ j : Fin m, E b j * P j b') * v (a', b')) := fun a b => by
      simp only [Matrix.mulVec, dotProduct, E2, P2, Matrix.of_apply, Fintype.sum_prod_type]
      conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]
      have hswap : ∀ f : Fin m → Fin m → Fin d → Fin d → ℂ,
          (∑ i, ∑ j, ∑ a', ∑ b', f i j a' b') = (∑ a', ∑ i, ∑ b', ∑ j, f i j a' b') := fun f => by
        calc (∑ i, ∑ j, ∑ a', ∑ b', f i j a' b')
            = ∑ i, ∑ a', ∑ j, ∑ b', f i j a' b' := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a', ∑ i, ∑ j, ∑ b', f i j a' b' := Finset.sum_comm
          _ = ∑ a', ∑ i, ∑ b', ∑ j, f i j a' b' :=
              Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hswap]; refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    ext ⟨a, b⟩; rw [h1 a b]
    have hinner : ∀ a', ∑ b' : Fin d, (∑ j : Fin m, E b j * P j b') * v (a', b') = v (a', b) := fun a' => by
      have h := congr_fun (hEP_on_S (fun b' => v (a', b')) (hv.2 a')) b
      simp only [Matrix.mulVec, dotProduct] at h
      conv_rhs => rw [← h]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring
    simp_rw [hinner]
    have houter := congr_fun (hEP_on_S (fun a' => v (a', b)) (hv.1 b)) a
    simp only [Matrix.mulVec, dotProduct] at houter
    conv_rhs => rw [← houter]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => by ring
  let KHS : Submodule ℂ (TwoQudit m) := (opKerQ hH).comap E2.mulVecLin
  let KVS : Submodule ℂ (TwoQudit m) := (opKerQ hV).comap E2.mulVecLin
  obtain ⟨hHS, hkerHS⟩ : ∃ h : TwoQuditOp m, opKerQ h = KHS := ⟨opOfSubspace KHS, opKerQ_opOfSubspace KHS⟩
  obtain ⟨hVS, hkerVS⟩ : ∃ h : TwoQuditOp m, opKerQ h = KVS := ⟨opOfSubspace KVS, opKerQ_opOfSubspace KVS⟩
  have hker_dim : ∀ (h₀ : TwoQuditOp d) (h₀S : TwoQuditOp m),
      opKerQ h₀ ≤ tensorSubspace S S → opKerQ h₀S = (opKerQ h₀).comap E2.mulVecLin →
      Module.finrank ℂ (opKerQ h₀S) = Module.finrank ℂ (opKerQ h₀) := fun h₀ h₀S hsub hker => by
    let eK : opKerQ h₀S ≃ₗ[ℂ] opKerQ h₀ :=
      { toFun := fun w => ⟨E2 *ᵥ w.val, by let x := w.val; have hx : x ∈ opKerQ h₀S := w.2; rwa [hker] at hx⟩
        invFun := fun v => ⟨P2 *ᵥ v.val, by
          rw [hker]; change E2 *ᵥ (P2 *ᵥ v.val) ∈ opKerQ h₀; rw [hE2P2_on_SS v.val (hsub v.2)]; exact v.2⟩
        left_inv := fun w => Subtype.ext (by simp [Matrix.mulVec_mulVec, hP2E2])
        right_inv := fun v => Subtype.ext (hE2P2_on_SS v.val (hsub v.2))
        map_add' := fun x y => Subtype.ext (by simp [Matrix.mulVec_add])
        map_smul' := fun c x => Subtype.ext (by simp [Matrix.mulVec_smul]) }
    exact eK.finrank_eq
  have hlift_2d_open : ∀ L : ℕ, IsFF2DOpenQ hHS hVS L → IsFF2DOpenQ hH hV L := by
    intro L ⟨φ, hφ_ne, hHsat, hVsat⟩
    have hne : liftStateQ E φ ≠ 0 := fun h0 =>
      hφ_ne (by rw [← pullStateQ_liftStateQ E P hPE φ, h0]; ext t; simp [pullStateQ])
    refine ⟨liftStateQ E φ, hne, fun r c hc => ?_, fun r c hr => ?_⟩
    · have h1 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
      exact (applyTwoSiteQ_eq_zero_iff hH h1 _).mpr
        (liftStateQ_satisfiesEdgeQ E E2 hE2_def hH hHS hkerHS h1 φ ((applyTwoSiteQ_eq_zero_iff hHS h1 φ).mp (hHsat r c hc)))
    · have h1 : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
      exact (applyTwoSiteQ_eq_zero_iff hV h1 _).mpr
        (liftStateQ_satisfiesEdgeQ E E2 hE2_def hV hVS hkerVS h1 φ ((applyTwoSiteQ_eq_zero_iff hVS h1 φ).mp (hVsat r c hr)))
  refine ⟨hHS, hVS, hker_dim hH hHS hsubH hkerHS, hker_dim hV hVS hsubV hkerVS, hlift_2d_open,
    fun L hL => ⟨hlift_2d_open L, ?_⟩, fun L hL => ⟨?_, ?_⟩⟩
  · -- Pull 2D open `L ≥ 2`
    rintro ⟨ψ, hψ_ne, hHsat, hVsat⟩
    have hfib : ∀ (p : Fin L × Fin L) (s : Fin L × Fin L → Fin d),
        (fun a => ψ (Function.update s p a)) ∈ S := fun ⟨r, c⟩ s => by
      by_cases hc1 : c.val + 1 < L
      · have hne : (r, c) ≠ (r, ⟨c.val + 1, hc1⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        have hm := hsubH (((applyTwoSiteQ_eq_zero_iff hH hne ψ).mp (hHsat r c hc1)) s)
        rw [mem_tensorSubspace_iff_slices] at hm
        have heq : (fun a => ψ (Function.update s (r, c) a)) =
            fun a => sliceQ ψ (r, c) (r, ⟨c.val + 1, hc1⟩) s (a, s (r, ⟨c.val + 1, hc1⟩)) := by
          ext a; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
          by_cases h1 : q = (r, c)
          · subst h1; simp
          · by_cases h2 : q = (r, ⟨c.val + 1, hc1⟩)
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [heq]; exact hm.1 (s (r, ⟨c.val + 1, hc1⟩))
      · have hcpos : 0 < c.val := by have := c.isLt; omega
        let c' : Fin L := ⟨c.val - 1, by omega⟩
        have hc'1 : c'.val + 1 < L := by dsimp [c']; omega
        have hceq : (⟨c'.val + 1, hc'1⟩ : Fin L) = c := Fin.ext (by dsimp [c']; omega)
        have hne : (r, c') ≠ (r, ⟨c'.val + 1, hc'1⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        have hm := hsubH (((applyTwoSiteQ_eq_zero_iff hH hne ψ).mp (hHsat r c' hc'1)) s)
        rw [mem_tensorSubspace_iff_slices] at hm
        have heq : (fun b => ψ (Function.update s (r, c) b)) =
            fun b => sliceQ ψ (r, c') (r, ⟨c'.val + 1, hc'1⟩) s (s (r, c'), b) := by
          ext b; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
          by_cases h1 : q = (r, c')
          · subst h1; have hne' : (r, c') ≠ (r, c) := by rw [← hceq]; exact hne
            simp [hne']
          · by_cases h2 : q = (r, ⟨c'.val + 1, hc'1⟩)
            · subst h2
              have hne' : c ≠ c' := fun e => hne (Prod.ext rfl (e.symm.trans hceq.symm))
              simp [hceq, hne']
            · have h2' : q ≠ (r, c) := by rwa [← hceq]
              simp [h1, h2, h2']
        rw [heq]; exact hm.2 (s (r, c'))
    have hne : pullStateQ P ψ ≠ 0 := fun h0 =>
      hψ_ne (by rw [← liftStateQ_pullStateQ_of_fib S E P hEP_on_S ψ hfib, h0]; ext s; simp [liftStateQ])
    refine ⟨pullStateQ P ψ, hne, fun r c hc => ?_, fun r c hr => ?_⟩
    · have h1 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
      exact (applyTwoSiteQ_eq_zero_iff hHS h1 _).mpr
        (pullStateQ_satisfiesEdgeQ S P E2 P2 hP2_def hE2P2_on_SS hH hHS hsubH hkerHS h1 ψ ((applyTwoSiteQ_eq_zero_iff hH h1 ψ).mp (hHsat r c hc)))
    · have h1 : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
      exact (applyTwoSiteQ_eq_zero_iff hVS h1 _).mpr
        (pullStateQ_satisfiesEdgeQ S P E2 P2 hP2_def hE2P2_on_SS hV hVS hsubV hkerVS h1 ψ ((applyTwoSiteQ_eq_zero_iff hV h1 ψ).mp (hVsat r c hr)))
  · -- Lift 2D periodic `L ≥ 2`
    rintro ⟨φ, hφ_ne, hHsat, hVsat⟩
    have hne : liftStateQ E φ ≠ 0 := fun h0 =>
      hφ_ne (by rw [← pullStateQ_liftStateQ E P hPE φ, h0]; ext t; simp [pullStateQ])
    have hnxt_ne : ∀ i : Fin L, i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := fun i => by
      intro e; have hv := congr_arg Fin.val e; dsimp at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = L := by have := i.isLt; omega
        rw [this, Nat.mod_self] at hv; omega
    refine ⟨liftStateQ E φ, hne, fun r c => ?_, fun r c => ?_⟩
    · have h1 : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun e => hnxt_ne c (congr_arg Prod.snd e)
      exact (applyTwoSiteQ_eq_zero_iff hH h1 _).mpr
        (liftStateQ_satisfiesEdgeQ E E2 hE2_def hH hHS hkerHS h1 φ ((applyTwoSiteQ_eq_zero_iff hHS h1 φ).mp (hHsat r c)))
    · have h1 : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := fun e => hnxt_ne r (congr_arg Prod.fst e)
      exact (applyTwoSiteQ_eq_zero_iff hV h1 _).mpr
        (liftStateQ_satisfiesEdgeQ E E2 hE2_def hV hVS hkerVS h1 φ ((applyTwoSiteQ_eq_zero_iff hVS h1 φ).mp (hVsat r c)))
  · -- Pull 2D periodic `L ≥ 2`
    rintro ⟨ψ, hψ_ne, hHsat, hVsat⟩
    have hnxt_ne : ∀ i : Fin L, i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := fun i => by
      intro e; have hv := congr_arg Fin.val e; dsimp at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = L := by have := i.isLt; omega
        rw [this, Nat.mod_self] at hv; omega
    have hfib : ∀ (p : Fin L × Fin L) (s : Fin L × Fin L → Fin d),
        (fun a => ψ (Function.update s p a)) ∈ S := fun ⟨r, c⟩ s => by
      let c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hne : (r, c) ≠ (r, c') := fun e => hnxt_ne c (congr_arg Prod.snd e)
      have hm := hsubH (((applyTwoSiteQ_eq_zero_iff hH hne ψ).mp (hHsat r c)) s)
      rw [mem_tensorSubspace_iff_slices] at hm
      have heq : (fun a => ψ (Function.update s (r, c) a)) =
          fun a => sliceQ ψ (r, c) (r, c') s (a, s (r, c')) := by
        ext a; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
        by_cases h1 : q = (r, c)
        · subst h1; simp
        · by_cases h2 : q = (r, c')
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [heq]; exact hm.1 (s (r, c'))
    have hne : pullStateQ P ψ ≠ 0 := fun h0 =>
      hψ_ne (by rw [← liftStateQ_pullStateQ_of_fib S E P hEP_on_S ψ hfib, h0]; ext s; simp [liftStateQ])
    refine ⟨pullStateQ P ψ, hne, fun r c => ?_, fun r c => ?_⟩
    · have h1 : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun e => hnxt_ne c (congr_arg Prod.snd e)
      exact (applyTwoSiteQ_eq_zero_iff hHS h1 _).mpr
        (pullStateQ_satisfiesEdgeQ S P E2 P2 hP2_def hE2P2_on_SS hH hHS hsubH hkerHS h1 ψ ((applyTwoSiteQ_eq_zero_iff hH h1 ψ).mp (hHsat r c)))
    · have h1 : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := fun e => hnxt_ne r (congr_arg Prod.fst e)
      exact (applyTwoSiteQ_eq_zero_iff hVS h1 _).mpr
        (pullStateQ_satisfiesEdgeQ S P E2 P2 hP2_def hE2P2_on_SS hV hVS hsubV hkerVS h1 ψ ((applyTwoSiteQ_eq_zero_iff hV h1 ψ).mp (hVsat r c)))

/-- Helper: a 2D qubit subspace `K` (`finrank ℂ K ≤ 2`) cannot have `RelShape` `mobius` or `cross`. -/
private lemma relShape_not_mobius_of_dim_le_two {K : Submodule ℂ TwoQubit}
    (hdim : Module.finrank ℂ K ≤ 2) {M : Mat2} (hM : M.det ≠ 0)
    (hR : ∀ p q, ProdRel K p q ↔ q = mobiusEquiv M hM p) : False := by
  let u0 : NzQubit := ⟨![1, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩
  let u1 : NzQubit := ⟨![0, 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))⟩
  let u2 : NzQubit := ⟨![1, 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩
  let p0 : P1 := Quotient.mk p1Setoid u0
  let p1 : P1 := Quotient.mk p1Setoid u1
  let p2 : P1 := Quotient.mk p1Setoid u2
  have hp01 : p0 ≠ p1 := fun h => by have := (mkP1_eq_iff u0 u1).mp h; simp [Collinear, u0, u1] at this
  have hp02 : p0 ≠ p2 := fun h => by have := (mkP1_eq_iff u0 u2).mp h; simp [Collinear, u0, u2] at this
  have hp12 : p1 ≠ p2 := fun h => by have := (mkP1_eq_iff u1 u2).mp h; simp [Collinear, u1, u2] at this
  obtain ⟨v0, hv0⟩ := Quotient.exists_rep (mobiusEquiv M hM p0)
  obtain ⟨v1, hv1⟩ := Quotient.exists_rep (mobiusEquiv M hM p1)
  obtain ⟨v2, hv2⟩ := Quotient.exists_rep (mobiusEquiv M hM p2)
  have hq01 : (Quotient.mk p1Setoid v0 : P1) ≠ Quotient.mk p1Setoid v1 := by
    rw [hv0, hv1]; exact (mobiusEquiv M hM).injective.ne hp01
  have hq02 : (Quotient.mk p1Setoid v0 : P1) ≠ Quotient.mk p1Setoid v2 := by
    rw [hv0, hv2]; exact (mobiusEquiv M hM).injective.ne hp02
  have hq12 : (Quotient.mk p1Setoid v1 : P1) ≠ Quotient.mk p1Setoid v2 := by
    rw [hv1, hv2]; exact (mobiusEquiv M hM).injective.ne hp12
  have hm0 : tensorVec u0.1 v0.1 ∈ K := by
    rw [← prodRel_mk, hR, hv0]
  have hm1 : tensorVec u1.1 v1.1 ∈ K := by
    rw [← prodRel_mk, hR, hv1]
  have hm2 : tensorVec u2.1 v2.1 ∈ K := by
    rw [← prodRel_mk, hR, hv2]
  have hli : LinearIndependent ℂ ![(⟨tensorVec u0.1 v0.1, hm0⟩ : K), ⟨tensorVec u1.1 v1.1, hm1⟩, ⟨tensorVec u2.1 v2.1, hm2⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval := congr_arg Subtype.val hc
    rw [Fin.sum_univ_three] at hval
    have hdot : ∀ (a b : Qubit),
        c 0 * ((u0.1 0 * a 0 + u0.1 1 * a 1) * (v0.1 0 * b 0 + v0.1 1 * b 1)) +
        c 1 * ((u1.1 0 * a 0 + u1.1 1 * a 1) * (v1.1 0 * b 0 + v1.1 1 * b 1)) +
        c 2 * ((u2.1 0 * a 0 + u2.1 1 * a 1) * (v2.1 0 * b 0 + v2.1 1 * b 1)) = 0 := fun a b => by
      have e00 := congr_fun hval (0, 0); have e01 := congr_fun hval (0, 1)
      have e10 := congr_fun hval (1, 0); have e11 := congr_fun hval (1, 1)
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, tensorVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at e00 e01 e10 e11
      linear_combination a 0 * b 0 * e00 + a 0 * b 1 * e01 + a 1 * b 0 * e10 + a 1 * b 1 * e11
    have hperp_self : ∀ x : NzQubit, x.1 0 * perp2 x.1 0 + x.1 1 * perp2 x.1 1 = 0 := fun x =>
      (dot_perp2_eq_zero_iff x x).mpr (collinear_equiv.refl x)
    have hperp_ne : ∀ x y : NzQubit, (Quotient.mk p1Setoid x : P1) ≠ Quotient.mk p1Setoid y →
        x.1 0 * perp2 y.1 0 + x.1 1 * perp2 y.1 1 ≠ 0 := fun x y hxy h0 =>
      hxy ((mkP1_eq_iff x y).mpr ((dot_perp2_eq_zero_iff x y).mp h0))
    have hc2 : c 2 = 0 := by
      have h := hdot (perp2 u0.1) (perp2 v1.1)
      rw [hperp_self u0, zero_mul, mul_zero, zero_add, hperp_self v1, mul_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hperp_ne u2 u0 hp02.symm) (hperp_ne v2 v1 hq12.symm))
    have hc1 : c 1 = 0 := by
      have h := hdot (perp2 u0.1) (perp2 v2.1)
      rw [hperp_self u0, zero_mul, mul_zero, zero_add, hperp_self v2, mul_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hperp_ne u1 u0 hp01.symm) (hperp_ne v1 v2 hq12))
    have hc0 : c 0 = 0 := by
      have h := hdot (perp2 u1.1) (perp2 v2.1)
      rw [hperp_self u1, zero_mul, mul_zero, add_zero, hperp_self v2, mul_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hperp_ne u0 u1 hp01) (hperp_ne v0 v2 hq02))
    intro k; fin_cases k; exact hc0; exact hc1; exact hc2
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

private lemma relShape_not_cross_of_dim_le_two {K : Submodule ℂ TwoQubit}
    (hdim : Module.finrank ℂ K ≤ 2) {a b : P1}
    (hR : ∀ p q, ProdRel K p q ↔ p = a ∨ q = b) : False := by
  let u0 : NzQubit := ⟨![1, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩
  let u1 : NzQubit := ⟨![0, 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))⟩
  have hp01 : (Quotient.mk p1Setoid u0 : P1) ≠ Quotient.mk p1Setoid u1 := fun h => by
    have := (mkP1_eq_iff u0 u1).mp h; simp [Collinear, u0, u1] at this
  obtain ⟨ua, hua⟩ := Quotient.exists_rep a
  obtain ⟨vb, hvb⟩ := Quotient.exists_rep b
  have hex_up : ∃ up : NzQubit, (Quotient.mk p1Setoid up : P1) ≠ a := by
    by_cases h0 : (Quotient.mk p1Setoid u0 : P1) ≠ a
    · exact ⟨u0, h0⟩
    · push Not at h0; exact ⟨u1, fun h1 => hp01 (h0.trans h1.symm)⟩
  rcases hex_up with ⟨up, hup_ne⟩
  have hm0 : tensorVec ua.1 u0.1 ∈ K := by rw [← prodRel_mk, hR]; exact Or.inl hua
  have hm1 : tensorVec ua.1 u1.1 ∈ K := by rw [← prodRel_mk, hR]; exact Or.inl hua
  have hm2 : tensorVec up.1 vb.1 ∈ K := by rw [← prodRel_mk, hR]; exact Or.inr hvb
  have hli : LinearIndependent ℂ ![(⟨tensorVec ua.1 u0.1, hm0⟩ : K), ⟨tensorVec ua.1 u1.1, hm1⟩, ⟨tensorVec up.1 vb.1, hm2⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval := congr_arg Subtype.val hc
    rw [Fin.sum_univ_three] at hval
    have hdot : ∀ (x y : Qubit),
        c 0 * ((ua.1 0 * x 0 + ua.1 1 * x 1) * (u0.1 0 * y 0 + u0.1 1 * y 1)) +
        c 1 * ((ua.1 0 * x 0 + ua.1 1 * x 1) * (u1.1 0 * y 0 + u1.1 1 * y 1)) +
        c 2 * ((up.1 0 * x 0 + up.1 1 * x 1) * (vb.1 0 * y 0 + vb.1 1 * y 1)) = 0 := fun x y => by
      have e00 := congr_fun hval (0, 0); have e01 := congr_fun hval (0, 1)
      have e10 := congr_fun hval (1, 0); have e11 := congr_fun hval (1, 1)
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, tensorVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at e00 e01 e10 e11
      linear_combination x 0 * y 0 * e00 + x 0 * y 1 * e01 + x 1 * y 0 * e10 + x 1 * y 1 * e11
    have hperp_self : ∀ x : NzQubit, x.1 0 * perp2 x.1 0 + x.1 1 * perp2 x.1 1 = 0 := fun x =>
      (dot_perp2_eq_zero_iff x x).mpr (collinear_equiv.refl x)
    have hperp_up : up.1 0 * perp2 ua.1 0 + up.1 1 * perp2 ua.1 1 ≠ 0 := fun h0 =>
      hup_ne (hua ▸ (mkP1_eq_iff up ua).mpr ((dot_perp2_eq_zero_iff up ua).mp h0))
    have hc2 : c 2 = 0 := by
      rcases nzQubit_cases vb with hvb0 | hvb1
      · have h := hdot (perp2 ua.1) ![1, 0]
        rw [hperp_self ua, zero_mul, mul_zero, zero_mul, mul_zero, zero_add, zero_add] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hperp_up hvb0)
      · have h := hdot (perp2 ua.1) ![0, 1]
        rw [hperp_self ua, zero_mul, mul_zero, zero_mul, mul_zero, zero_add, zero_add] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hperp_up hvb1)
    have hc01 : c 0 = 0 ∧ c 1 = 0 := by
      rcases nzQubit_cases ua with hua0 | hua1
      · have e0 := congr_fun hval (0, 0); have e1 := congr_fun hval (0, 1)
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, tensorVec, hc2, zero_mul, add_zero, zero_add,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, u0, u1, mul_one, mul_zero] at e0 e1
        exact ⟨(mul_eq_zero.mp e0).resolve_right hua0, (mul_eq_zero.mp e1).resolve_right hua0⟩
      · have e0 := congr_fun hval (1, 0); have e1 := congr_fun hval (1, 1)
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, tensorVec, hc2, zero_mul, add_zero, zero_add,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, u0, u1, mul_one, mul_zero] at e0 e1
        exact ⟨(mul_eq_zero.mp e0).resolve_right hua1, (mul_eq_zero.mp e1).resolve_right hua1⟩
    intro k; fin_cases k; exact hc01.1; exact hc01.2; exact hc2
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- **Qubit 2D Open Cutoff Collapse (`= 3` when `dim K_H ≤ 2, dim K_V ≤ 2`)**:
    For qubits (`d = 2`), when BOTH kernels have dimension `≤ 2`, `IsFF2DOpen hH hV 3` ALREADY
    implies `IsFF2DOpen hH hV L` for EVERY `L : ℕ` (strictly beating the general qubit cutoff `4`)! -/
theorem qubit_2d_open_dimK_le_two_cutoff3 (hH hV : TwoQubitOp)
    (hdimH : Module.finrank ℂ (opKer hH) ≤ 2)
    (hdimV : Module.finrank ℂ (opKer hV) ≤ 2)
    (h3 : IsFF2DOpen hH hV 3) :
    ∀ L : ℕ, IsFF2DOpen hH hV L := by
  have hHt : opKer hH ≠ ⊤ := fun ht => by
    rw [ht, finrank_top] at hdimH
    have : Module.finrank ℂ TwoQubit = 4 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    omega
  have hVt : opKer hV ≠ ⊤ := fun ht => by
    rw [ht, finrank_top] at hdimV
    have : Module.finrank ℂ TwoQubit = 4 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    omega
  rcases h3 with ⟨ψ, hψ, hHsat, hVsat⟩
  have hH' : ∀ (r c : Fin 3) (hc : c.val + 1 < 3), SatisfiesEdge (opKer hH) (r, c) (r, ⟨c.val + 1, hc⟩) ψ := by
    intro r c hc
    have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
    exact (applyTwoSite_eq_zero_iff hH hne ψ).mp (hHsat r c hc)
  have hV' : ∀ (r c : Fin 3) (hr : r.val + 1 < 3), SatisfiesEdge (opKer hV) (r, c) (⟨r.val + 1, hr⟩, c) ψ := by
    intro r c hr
    have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
    exact (applyTwoSite_eq_zero_iff hV hne ψ).mp (hVsat r c hr)
  obtain ⟨z, hzH, hzV⟩ := exists_prod_2D_open_of_ff hHt hVt (by decide) hψ hH' hV'
  have hfrom_valid : (∀ L : ℕ, Valid2DOpen (ProdRel (opKer hH)) (ProdRel (opKer hV)) L) →
      ∀ L : ℕ, IsFF2DOpen hH hV L := by
    intro hall L
    rcases hall L with ⟨w, hwH, hwV⟩
    obtain ⟨φ, hφ, hφH, hφV⟩ := exists_prodState_2D_open w hwH hwV
    refine ⟨φ, hφ, ?_, ?_⟩
    · intro r c hc
      have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
      exact (applyTwoSite_eq_zero_iff hH hne φ).mpr (hφH r c hc)
    · intro r c hr
      have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
      exact (applyTwoSite_eq_zero_iff hV hne φ).mpr (hφV r c hr)
  apply hfrom_valid
  have hSH := classify_prodRel hHt
  have hSV := classify_prodRel hVt
  cases hSH with
  | mobius M hM hRH => exact absurd hRH (relShape_not_mobius_of_dim_le_two hdimH hM)
  | cross a b hRH => exact absurd hRH (relShape_not_cross_of_dim_le_two hdimH)
  | leftLine a hRH =>
    have h00 : z 0 0 = a := (hRH _ _).mp (hzH 0 0 (by decide))
    have h10 : z 1 0 = a := (hRH _ _).mp (hzH 1 0 (by decide))
    have hVaa : ProdRel (opKer hV) a a := by
      have h := hzV 0 0 (by decide); change ProdRel (opKer hV) (z 0 0) (z 1 0) at h; rwa [h00, h10] at h
    exact valid2DOpen_of_const ((hRH a a).mpr rfl) hVaa
  | rightLine b hRH =>
    have h01 : z 0 1 = b := (hRH _ _).mp (hzH 0 0 (by decide))
    have h11 : z 1 1 = b := (hRH _ _).mp (hzH 1 0 (by decide))
    have hVbb : ProdRel (opKer hV) b b := by
      have h := hzV 0 1 (by decide); change ProdRel (opKer hV) (z 0 1) (z 1 1) at h; rwa [h01, h11] at h
    exact valid2DOpen_of_const ((hRH b b).mpr rfl) hVbb
  | partialBij2 a₁ a₂ hdomH hfunH hinjH =>
    cases hSV with
    | mobius M hM hRV => exact absurd hRV (relShape_not_mobius_of_dim_le_two hdimV hM)
    | cross a b hRV => exact absurd hRV (relShape_not_cross_of_dim_le_two hdimV)
    | leftLine a hRV =>
      have h00 : z 0 0 = a := (hRV _ _).mp (hzV 0 0 (by decide))
      have h01 : z 0 1 = a := (hRV _ _).mp (hzV 0 1 (by decide))
      have hHaa : ProdRel (opKer hH) a a := by
        have h := hzH 0 0 (by decide); change ProdRel (opKer hH) (z 0 0) (z 0 1) at h; rwa [h00, h01] at h
      exact valid2DOpen_of_const hHaa ((hRV a a).mpr rfl)
    | rightLine b hRV =>
      have h10 : z 1 0 = b := (hRV _ _).mp (hzV 0 0 (by decide))
      have h11 : z 1 1 = b := (hRV _ _).mp (hzV 0 1 (by decide))
      have hHbb : ProdRel (opKer hH) b b := by
        have h := hzH 1 0 (by decide); change ProdRel (opKer hH) (z 1 0) (z 1 1) at h; rwa [h10, h11] at h
      exact valid2DOpen_of_const hHbb ((hRV b b).mpr rfl)
    | partialBij2 b₁ b₂ hdomV hfunV hinjV =>
      let p00 := z 0 0; let p01 := z 0 1; let p02 := z 0 2
      let p10 := z 1 0; let p11 := z 1 1; let p20 := z 2 0
      have hH00 : ProdRel (opKer hH) p00 p01 := hzH 0 0 (by decide)
      have hH01 : ProdRel (opKer hH) p01 p02 := hzH 0 1 (by decide)
      have hH10 : ProdRel (opKer hH) p10 p11 := hzH 1 0 (by decide)
      have hH11 : ProdRel (opKer hH) p11 (z 1 2) := hzH 1 1 (by decide)
      have hH20 : ProdRel (opKer hH) p20 (z 2 1) := hzH 2 0 (by decide)
      have hV00 : ProdRel (opKer hV) p00 p10 := hzV 0 0 (by decide)
      have hV01 : ProdRel (opKer hV) p01 p11 := hzV 0 1 (by decide)
      have hV02 : ProdRel (opKer hV) p02 (z 1 2) := hzV 0 2 (by decide)
      have hV10 : ProdRel (opKer hV) p10 p20 := hzV 1 0 (by decide)
      -- Helper: if `x ≠ y` and `x, y ∈ {u₁, u₂}` and `t ∈ {u₁, u₂}`, then `t = x ∨ t = y`!
      have hmem2 : ∀ {u₁ u₂ x y t : P1}, x ≠ y → (x = u₁ ∨ x = u₂) → (y = u₁ ∨ y = u₂) →
          (t = u₁ ∨ t = u₂) → t = x ∨ t = y := by
        intro u₁ u₂ x y t hxy hx hy ht
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact ht
        · exact ht.symm
        · exact absurd rfl hxy
      by_cases h00_01 : p00 = p01
      · have hH_loop0 : ProdRel (opKer hH) p00 p00 := by rwa [← h00_01] at hH00
        by_cases h10_00 : p10 = p00
        · have hV_loop0 : ProdRel (opKer hV) p00 p00 := by rwa [h10_00] at hV00
          exact valid2DOpen_of_const hH_loop0 hV_loop0
        · have hp11_eq : p11 = p10 := hfunV p00 p11 p10 (by rwa [← h00_01] at hV01) hV00
          have hH_loop1 : ProdRel (opKer hH) p10 p10 := by rwa [hp11_eq] at hH10
          have hp20_in : p20 = p00 ∨ p20 = p10 :=
            hmem2 (Ne.symm h10_00) (hdomH _ _ hH00) (hdomH _ _ hH10) (hdomH _ _ hH20)
          rcases hp20_in with hp20 | hp20
          · -- Alternating constant rows `(p00, p10)`!
            have hV10' : ProdRel (opKer hV) p10 p00 := by rwa [hp20] at hV10
            intro L
            refine ⟨fun r _ => if r.val % 2 = 0 then p00 else p10, fun r c hc => ?_, fun r c hr => ?_⟩
            · dsimp only; split_ifs; exact hH_loop0; exact hH_loop1
            · dsimp only
              by_cases hre : r.val % 2 = 0
              · have hr1 : (r.val + 1) % 2 ≠ 0 := by omega
                simp [hre, hr1, hV00]
              · have hr1 : (r.val + 1) % 2 = 0 := by omega
                simp [hre, hr1, hV10']
          · have hV_loop1 : ProdRel (opKer hV) p10 p10 := by rwa [hp20] at hV10
            exact valid2DOpen_of_const hH_loop1 hV_loop1
      · -- `p00 ≠ p01`, so `{a₁, a₂} = {p00, p01}`!
        have hp10_in : p10 = p00 ∨ p10 = p01 :=
          hmem2 h00_01 (hdomH _ _ hH00) (hdomH _ _ hH01) (hdomH _ _ hH10)
        rcases hp10_in with hp10 | hp10
        · have hV_loop0 : ProdRel (opKer hV) p00 p00 := by rwa [hp10] at hV00
          have hp11_eq : p11 = p01 := hfunH p00 p11 p01 (by rwa [hp10] at hH10) hH00
          have hV_loop1 : ProdRel (opKer hV) p01 p01 := by rwa [hp11_eq] at hV01
          have hp02_in : p02 = p00 ∨ p02 = p01 :=
            hmem2 h00_01 (hdomV _ _ hV_loop0) (hdomV _ _ hV_loop1) (hdomV _ _ hV02)
          rcases hp02_in with hp02 | hp02
          · -- Alternating constant columns `(p00, p01)`!
            have hH01' : ProdRel (opKer hH) p01 p00 := by rwa [hp02] at hH01
            intro L
            refine ⟨fun _ c => if c.val % 2 = 0 then p00 else p01, fun r c hc => ?_, fun r c hr => ?_⟩
            · dsimp only
              by_cases hce : c.val % 2 = 0
              · have hc1 : (c.val + 1) % 2 ≠ 0 := by omega
                simp [hce, hc1, hH00]
              · have hc1 : (c.val + 1) % 2 = 0 := by omega
                simp [hce, hc1, hH01']
            · dsimp only; split_ifs; exact hV_loop0; exact hV_loop1
          · have hH_loop1 : ProdRel (opKer hH) p01 p01 := by rwa [hp02] at hH01
            exact valid2DOpen_of_const hH_loop1 hV_loop1
        · -- `p10 = p01`
          have hV00' : ProdRel (opKer hV) p00 p01 := by rwa [hp10] at hV00
          have hp11_in : p11 = p00 ∨ p11 = p01 :=
            hmem2 h00_01 (hdomH _ _ hH00) (hdomH _ _ hH01) (hdomH _ _ hH11)
          rcases hp11_in with hp11 | hp11
          · -- Checkerboard `(p00, p01)`!
            have hH10' : ProdRel (opKer hH) p01 p00 := by rwa [hp10, hp11] at hH10
            have hV01' : ProdRel (opKer hV) p01 p00 := by rwa [hp11] at hV01
            intro L
            refine ⟨fun r c => if (r.val + c.val) % 2 = 0 then p00 else p01, fun r c hc => ?_, fun r c hr => ?_⟩
            · dsimp only
              by_cases he : (r.val + c.val) % 2 = 0
              · have he1 : (r.val + (c.val + 1)) % 2 ≠ 0 := by omega
                simp [he, he1, hH00]
              · have he1 : (r.val + (c.val + 1)) % 2 = 0 := by omega
                simp [he, he1, hH10']
            · dsimp only
              by_cases he : (r.val + c.val) % 2 = 0
              · have he1 : ((r.val + 1) + c.val) % 2 ≠ 0 := by omega
                simp [he, he1, hV00']
              · have he1 : ((r.val + 1) + c.val) % 2 = 0 := by omega
                simp [he, he1, hV01']
          · have hH_loop1 : ProdRel (opKer hH) p01 p01 := by rwa [hp10, hp11] at hH10
            have hV_loop1 : ProdRel (opKer hV) p01 p01 := by rwa [hp11] at hV01
            exact valid2DOpen_of_const hH_loop1 hV_loop1

/-- Helper: if `opKerQ h = span {x ⊗ v, v ⊗ w}` (`x, v, w` LI), every `φ ∈ GroundSpace1DOpenQ h 3`
    is a scalar multiple of `x ⊗ v ⊗ w`. -/
private lemma indep_chain_g3_form {d : ℕ} (h : TwoQuditOp d) {x v w : Qudit d}
    (hli : LinearIndependent ℂ ![x, v, w])
    (hK : opKerQ h = Submodule.span ℂ {tensorVecQ x v, tensorVecQ v w})
    {φ : QState d (Fin 3)} (hφ : φ ∈ GroundSpace1DOpenQ h 3) :
    ∃ c : ℂ, ∀ s : Fin 3 → Fin d, φ s = c * (x (s 0) * v (s 1) * w (s 2)) := by
  classical
  obtain ⟨fx, fv, fw, hfx_x, hfx_v, hfx_w, hfv_x, hfv_v, hfv_w, hfw_x, hfw_v, hfw_w⟩ :=
    exists_dual_triple' hli
  have hmem_K : ∀ M ∈ opKerQ h, ∃ α β : ℂ, M = α • tensorVecQ x v + β • tensorVecQ v w := by
    intro M hM; rw [hK, Submodule.mem_span_pair] at hM; rcases hM with ⟨α, β, hM⟩; exact ⟨α, β, hM.symm⟩
  have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) φ).mp (hφ 0 (by decide))
  have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) φ).mp (hφ 1 (by decide))
  have hL : ∀ c : Fin d, ∃ α β : ℂ, ∀ a b : Fin d, φ ![a, b, c] = α * x a * v b + β * v a * w b := fun c => by
    have hm : (fun p : Fin d × Fin d => φ ![p.1, p.2, c]) ∈ opKerQ h := by
      convert h01 (fun _ => c) using 1
      ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    obtain ⟨α, β, hαβ⟩ := hmem_K _ hm
    exact ⟨α, β, fun a b => by
      have h1 := congr_fun hαβ (a, b); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at h1
      linear_combination h1⟩
  have hR : ∀ a : Fin d, ∃ γ δ : ℂ, ∀ b c : Fin d, φ ![a, b, c] = γ * x b * v c + δ * v b * w c := fun a => by
    have hm : (fun p : Fin d × Fin d => φ ![a, p.1, p.2]) ∈ opKerQ h := by
      convert h12 (fun _ => a) using 1
      ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    obtain ⟨γ, δ, hγδ⟩ := hmem_K _ hm
    exact ⟨γ, δ, fun b c => by
      have h1 := congr_fun hγδ (b, c); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at h1
      linear_combination h1⟩
  choose α β hαβ using hL
  choose γ δ hγδ using hR
  -- Contract `b` with `fw`: `β c * v a = 0`, and since `v ≠ 0`, `β c = 0`!
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0, map_zero] at hfv_v; exact zero_ne_one hfv_v
  have hβ0 : ∀ c : Fin d, β c = 0 := fun c => by
    by_contra hne; apply hv_ne; ext a
    have hlin : fw (fun b => α c * x a * v b + β c * v a * w b) =
        fw (fun b => γ a * x b * v c + δ a * v b * w c) :=
      congr_arg fw (funext fun b => by rw [← hαβ c a b, hγδ a b c])
    have h1 : fw (fun b => α c * x a * v b + β c * v a * w b) = β c * v a := by
      have hf : (fun b => α c * x a * v b + β c * v a * w b) = (α c * x a) • v + (β c * v a) • w := by ext b; simp
      rw [hf, map_add, map_smul, map_smul, hfw_v, hfw_w]; simp
    have h2 : fw (fun b => γ a * x b * v c + δ a * v b * w c) = 0 := by
      have hf : (fun b => γ a * x b * v c + δ a * v b * w c) = (γ a * v c) • x + (δ a * w c) • v := by ext b; simp; ring
      rw [hf, map_add, map_smul, map_smul, hfw_x, hfw_v]; simp
    rw [h1, h2] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hne
  -- Contract `b` with `fv`: `α c * x a = δ a * w c`, then contract `a` with `fx`!
  have hα_eq : ∀ a c : Fin d, α c * x a = δ a * w c := fun a c => by
    have hlin : fv (fun b => α c * x a * v b + β c * v a * w b) =
        fv (fun b => γ a * x b * v c + δ a * v b * w c) :=
      congr_arg fv (funext fun b => by rw [← hαβ c a b, hγδ a b c])
    have h1 : fv (fun b => α c * x a * v b + β c * v a * w b) = α c * x a := by
      have hf : (fun b => α c * x a * v b + β c * v a * w b) = (α c * x a) • v + (β c * v a) • w := by ext b; simp
      rw [hf, map_add, map_smul, map_smul, hfv_v, hfv_w]; simp
    have h2 : fv (fun b => γ a * x b * v c + δ a * v b * w c) = δ a * w c := by
      have hf : (fun b => γ a * x b * v c + δ a * v b * w c) = (γ a * v c) • x + (δ a * w c) • v := by ext b; simp; ring
      rw [hf, map_add, map_smul, map_smul, hfv_x, hfv_v]; simp
    rw [h1, h2] at hlin; exact hlin
  let constC : ℂ := fx δ
  have hα_w : ∀ c : Fin d, α c = constC * w c := fun c => by
    have hlin := congr_arg fx (funext fun a => hα_eq a c)
    have h1 : fx (fun a => α c * x a) = α c := by
      have hf : (fun a => α c * x a) = α c • x := by ext a; simp
      rw [hf, map_smul, hfx_x]; simp
    have h2 : fx (fun a => δ a * w c) = constC * w c := by
      have hf : (fun a => δ a * w c) = w c • δ := by ext a; simp [mul_comm]
      rw [hf, map_smul, smul_eq_mul]; ring
    rw [h1, h2] at hlin; exact hlin
  refine ⟨constC, fun s => ?_⟩
  have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
  rw [hs, hαβ (s 2) (s 0) (s 1), hβ0 (s 2), hα_w (s 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero]
  ring

/-- Helper: given a 2D open `3 × 3` state `Ψ ≠ 0` where `dim K_H = 2, dim K_V = 2`, either
    there exists a common product state `u ⊗ u ∈ K_H ∩ K_V`, OR `opKerQ hH ≤ S_H ⊗ S_H` (`dim S_H = 2`). -/
private lemma dim2_row_dichotomy {d : ℕ} (hH hV : TwoQuditOp d)
    (hdimH : Module.finrank ℂ (opKerQ hH) = 2)
    (hdimV : Module.finrank ℂ (opKerQ hV) = 2)
    (h3 : IsFF2DOpenQ hH hV 3) :
    (∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ hH ∧ tensorVecQ u u ∈ opKerQ hV) ∨
    (∃ S : Submodule ℂ (Qudit d), Module.finrank ℂ S = 2 ∧ opKerQ hH ≤ tensorSubspace S S) := by
  classical
  have h1d3 : IsFF1DOpenQ hH 3 := isFF1DOpenQ_of_isFF2DOpenQ_row (by decide) hH hV h3
  have hg3_pos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ hH 3) :=
    (isFF1DOpenQ_iff_finrank_pos hH 3).mp h1d3
  have hg3_le2 : Module.finrank ℂ (GroundSpace1DOpenQ hH 3) ≤ 2 := by
    have hg2 : Module.finrank ℂ (GroundSpace1DOpenQ hH 2) = 2 := by
      rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ hH, hdimH]
    exact dim_groundSpace_eq_two_succ_le_two (by decide) hH hg2
  by_cases hg3_eq2 : Module.finrank ℂ (GroundSpace1DOpenQ hH 3) = 2
  · exact Or.inr (dimK_eq_two_g3_eq_two_imp_subspace2 hH hdimH hg3_eq2)
  · have hg3_eq1 : Module.finrank ℂ (GroundSpace1DOpenQ hH 3) = 1 := by omega
    rcases dimK_eq_two_classify hH hdimH h1d3 with
      ⟨u, hu_ne, huH⟩ | ⟨S, hSdim, hSle⟩ | ⟨x, v, w, hli, hK⟩
    · -- `dim G_3(hH) = 1` and `u ⊗ u ⊗ u ∈ G_3(hH)` → every row of `Ψ` is `∝ u ⊗ u ⊗ u` → `u ⊗ u ∈ K_V`!
      let U3 : QState d (Fin 3) := prodStateQ (fun _ : Fin 3 => u)
      have hU3_ne : U3 ≠ 0 := prodStateQ_const_ne_zero hu_ne
      have hU3_mem : U3 ∈ GroundSpace1DOpenQ hH 3 := fun i hi =>
        prodStateQ_satisfies_edge huH (by intro e; have := congr_arg Fin.val e; simp at this)
      have hspanG3 : GroundSpace1DOpenQ hH 3 = Submodule.span ℂ {U3} := by
        have hle : Submodule.span ℂ {U3} ≤ GroundSpace1DOpenQ hH 3 := by
          rw [Submodule.span_le]; rintro _ rfl; exact hU3_mem
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hU3_ne, hg3_eq1])).symm
      rcases h3 with ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
      have hex : ∃ s₀ : (Fin 3 × Fin 3) → Fin d, Ψ s₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
      rcases hex with ⟨s₀, hs₀⟩
      have hrow : ∀ (r : Fin 3) (s : Fin 3 × Fin 3 → Fin d),
          ∃ α : ℂ, ∀ t : Fin 3 → Fin d,
            Ψ (fun p => if p.1 = r then t p.2 else s p) = α * (u (t 0) * u (t 1) * u (t 2)) := fun r s => by
        let φ : QState d (Fin 3) := fun t => Ψ (fun p => if p.1 = r then t p.2 else s p)
        have hφ_mem : φ ∈ GroundSpace1DOpenQ hH 3 := fun c hc => by
          have hne1 : c ≠ ⟨c.val + 1, hc⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hne2 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := fun e => hne1 (congr_arg Prod.snd e)
          rw [applyTwoSiteQ_eq_zero_iff hH hne1]; intro t
          have hm := ((applyTwoSiteQ_eq_zero_iff hH hne2 Ψ).mp (hHsat r c hc)) (fun p => if p.1 = r then t p.2 else s p)
          convert hm using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext ⟨r', k⟩
          simp only [setTwoQ]
          by_cases hr' : r' = r
          · subst hr'
            by_cases h1 : k = c
            · subst h1; simp
            · by_cases h2 : k = ⟨c.val + 1, hc⟩
              · subst h2; simp [h1]
              · simp [h1, h2]
          · simp [hr']
        rw [hspanG3, Submodule.mem_span_singleton] at hφ_mem
        rcases hφ_mem with ⟨α, hα⟩
        exact ⟨α, fun t => by
          have h1 := congr_fun hα t
          simp only [Pi.smul_apply, smul_eq_mul, U3, prodStateQ, Fin.prod_univ_three, φ] at h1
          linear_combination -h1⟩
      obtain ⟨α₀, hα₀⟩ := hrow 0 s₀
      have hs0_0 : Ψ s₀ = α₀ * (u (s₀ (0, 0)) * u (s₀ (0, 1)) * u (s₀ (0, 2))) := by
        have h1 := hα₀ (fun c => s₀ (0, c))
        have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 0 then s₀ (0, p.2) else s₀ p) = s₀ := by
          ext ⟨r, c⟩; split_ifs with hr; subst hr; rfl; rfl
        rwa [heq] at h1
      have hu00 : u (s₀ (0, 0)) ≠ 0 := fun h0 => hs₀ (by rw [hs0_0, h0, zero_mul, zero_mul, mul_zero])
      have hupd0 : ∀ a : Fin d, Ψ (Function.update s₀ (0, 0) a) = (u a / u (s₀ (0, 0))) * Ψ s₀ := fun a => by
        let t : Fin 3 → Fin d := fun c => if c = 0 then a else s₀ (0, c)
        have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 0 then t p.2 else s₀ p) = Function.update s₀ (0, 0) a := by
          ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [t, Function.update]
        have h1 := hα₀ t; rw [heq] at h1; simp only [t, ↓reduceIte] at h1
        have hne1 : (1 : Fin 3) ≠ 0 := by decide
        have hne2 : (2 : Fin 3) ≠ 0 := by decide
        simp only [hne1, hne2, ↓reduceIte] at h1
        rw [h1, hs0_0]; field_simp [hu00]
      obtain ⟨α₁, hα₁⟩ := hrow 1 s₀
      have hs0_1 : Ψ s₀ = α₁ * (u (s₀ (1, 0)) * u (s₀ (1, 1)) * u (s₀ (1, 2))) := by
        have h1 := hα₁ (fun c => s₀ (1, c))
        have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 1 then s₀ (1, p.2) else s₀ p) = s₀ := by
          ext ⟨r, c⟩; split_ifs with hr; subst hr; rfl; rfl
        rwa [heq] at h1
      have hu10 : u (s₀ (1, 0)) ≠ 0 := fun h0 => hs₀ (by rw [hs0_1, h0, zero_mul, zero_mul, mul_zero])
      have hsliceV : sliceQ Ψ (0, 0) (1, 0) s₀ = (Ψ s₀ / (u (s₀ (0, 0)) * u (s₀ (1, 0)))) • tensorVecQ u u := by
        ext ⟨a, b⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
        obtain ⟨β, hβ⟩ := hrow 1 (Function.update s₀ (0, 0) a)
        have hbase : Ψ (Function.update s₀ (0, 0) a) = β * (u (s₀ (1, 0)) * u (s₀ (1, 1)) * u (s₀ (1, 2))) := by
          have h1 := hβ (fun c => s₀ (1, c))
          have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 1 then s₀ (1, p.2) else Function.update s₀ (0, 0) a p) =
              Function.update s₀ (0, 0) a := by
            ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [Function.update]
          rwa [heq] at h1
        let t : Fin 3 → Fin d := fun c => if c = 0 then b else s₀ (1, c)
        have hset : (fun p : Fin 3 × Fin 3 => if p.1 = 1 then t p.2 else Function.update s₀ (0, 0) a p) =
            setTwoQ s₀ (0, 0) (1, 0) a b := by
          ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [t, setTwoQ, Function.update]
        have h1 := hβ t; rw [hset] at h1
        have hne1 : (1 : Fin 3) ≠ 0 := by decide
        have hne2 : (2 : Fin 3) ≠ 0 := by decide
        simp only [t, ↓reduceIte, hne1, hne2] at h1
        rw [h1]
        apply mul_left_cancel₀ hu10
        have h2 : u (s₀ (1, 0)) * (β * (u b * u (s₀ (1, 1)) * u (s₀ (1, 2)))) =
            u b * Ψ (Function.update s₀ (0, 0) a) := by rw [hbase]; ring
        rw [h2, hupd0 a]; field_simp [hu00, hu10]
      have hmemV := ((applyTwoSiteQ_eq_zero_iff hV (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (⟨1, by decide⟩, 0)) Ψ).mp (hVsat 0 0 (by decide))) s₀
      change sliceQ Ψ (0, 0) (1, 0) s₀ ∈ opKerQ hV at hmemV
      rw [hsliceV] at hmemV
      have hc_ne : Ψ s₀ / (u (s₀ (0, 0)) * u (s₀ (1, 0))) ≠ 0 := div_ne_zero hs₀ (mul_ne_zero hu00 hu10)
      have huV : tensorVecQ u u ∈ opKerQ hV := by
        have hsm := (opKerQ hV).smul_mem (Ψ s₀ / (u (s₀ (0, 0)) * u (s₀ (1, 0))))⁻¹ hmemV
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsm
      exact Or.inl ⟨u, hu_ne, huH, huV⟩
    · exact Or.inr ⟨S, hSdim, hSle⟩
    · -- Case 3 (`opKerQ hH = span {x ⊗ v, v ⊗ w}`): forces `x ⊗ x, v ⊗ v, w ⊗ w ∈ opKerQ hV`, impossible since `dim K_V = 2`!
      exfalso
      rcases h3 with ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
      have hex : ∃ s₀ : (Fin 3 × Fin 3) → Fin d, Ψ s₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
      rcases hex with ⟨s₀, hs₀⟩
      have hrow : ∀ (r : Fin 3) (s : Fin 3 × Fin 3 → Fin d),
          ∃ α : ℂ, ∀ t : Fin 3 → Fin d,
            Ψ (fun p => if p.1 = r then t p.2 else s p) = α * (x (t 0) * v (t 1) * w (t 2)) := fun r s => by
        let φ : QState d (Fin 3) := fun t => Ψ (fun p => if p.1 = r then t p.2 else s p)
        have hφ_mem : φ ∈ GroundSpace1DOpenQ hH 3 := fun c hc => by
          have hne1 : c ≠ ⟨c.val + 1, hc⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hne2 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := fun e => hne1 (congr_arg Prod.snd e)
          rw [applyTwoSiteQ_eq_zero_iff hH hne1]; intro t
          have hm := ((applyTwoSiteQ_eq_zero_iff hH hne2 Ψ).mp (hHsat r c hc)) (fun p => if p.1 = r then t p.2 else s p)
          convert hm using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext ⟨r', k⟩
          simp only [setTwoQ]
          by_cases hr' : r' = r
          · subst hr'
            by_cases h1 : k = c
            · subst h1; simp
            · by_cases h2 : k = ⟨c.val + 1, hc⟩
              · subst h2; simp [h1]
              · simp [h1, h2]
          · simp [hr']
        exact indep_chain_g3_form hH hli hK hφ_mem
      let ucol : Fin 3 → Qudit d := ![x, v, w]
      have hcol_mem : ∀ c : Fin 3, tensorVecQ (ucol c) (ucol c) ∈ opKerQ hV := fun c => by
        obtain ⟨α₀, hα₀⟩ := hrow 0 s₀
        have hs0_0 : Ψ s₀ = α₀ * (ucol 0 (s₀ (0, 0)) * ucol 1 (s₀ (0, 1)) * ucol 2 (s₀ (0, 2))) := by
          have h1 := hα₀ (fun k => s₀ (0, k))
          have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 0 then s₀ (0, p.2) else s₀ p) = s₀ := by
            ext ⟨r, k⟩; split_ifs with hr; subst hr; rfl; rfl
          simpa [heq, ucol] using h1
        have hu0 : ucol c (s₀ (0, c)) ≠ 0 := by
          fin_cases c
          · change ucol 0 (s₀ (0, 0)) ≠ 0; intro h0; exact hs₀ (by rw [hs0_0, h0]; ring)
          · change ucol 1 (s₀ (0, 1)) ≠ 0; intro h0; exact hs₀ (by rw [hs0_0, h0]; ring)
          · change ucol 2 (s₀ (0, 2)) ≠ 0; intro h0; exact hs₀ (by rw [hs0_0, h0]; ring)
        have hupd0 : ∀ a : Fin d, Ψ (Function.update s₀ (0, c) a) = (ucol c a / ucol c (s₀ (0, c))) * Ψ s₀ := fun a => by
          let t : Fin 3 → Fin d := Function.update (fun k => s₀ (0, k)) c a
          have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 0 then t p.2 else s₀ p) = Function.update s₀ (0, c) a := by
            ext ⟨r, k⟩; simp only [t, Function.update]
            by_cases hr : r = 0
            · subst hr; by_cases hk : k = c; subst hk; simp; simp [hk]
            · simp [hr]
          have h1 := hα₀ t; rw [heq] at h1
          rw [div_mul_eq_mul_div, eq_div_iff hu0, h1, hs0_0]
          fin_cases c <;> (dsimp only [t, ucol]; simp; ring)
        obtain ⟨α₁, hα₁⟩ := hrow 1 s₀
        have hs0_1 : Ψ s₀ = α₁ * (ucol 0 (s₀ (1, 0)) * ucol 1 (s₀ (1, 1)) * ucol 2 (s₀ (1, 2))) := by
          have h1 := hα₁ (fun k => s₀ (1, k))
          have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 1 then s₀ (1, p.2) else s₀ p) = s₀ := by
            ext ⟨r, k⟩; split_ifs with hr; subst hr; rfl; rfl
          simpa [heq, ucol] using h1
        have hu1 : ucol c (s₀ (1, c)) ≠ 0 := by
          fin_cases c
          · change ucol 0 (s₀ (1, 0)) ≠ 0; intro h0; exact hs₀ (by rw [hs0_1, h0]; ring)
          · change ucol 1 (s₀ (1, 1)) ≠ 0; intro h0; exact hs₀ (by rw [hs0_1, h0]; ring)
          · change ucol 2 (s₀ (1, 2)) ≠ 0; intro h0; exact hs₀ (by rw [hs0_1, h0]; ring)
        have hsliceV : sliceQ Ψ (0, c) (1, c) s₀ =
            (Ψ s₀ / (ucol c (s₀ (0, c)) * ucol c (s₀ (1, c)))) • tensorVecQ (ucol c) (ucol c) := by
          ext ⟨a, b⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
          obtain ⟨β, hβ⟩ := hrow 1 (Function.update s₀ (0, c) a)
          have hbase : Ψ (Function.update s₀ (0, c) a) =
              β * (ucol 0 (s₀ (1, 0)) * ucol 1 (s₀ (1, 1)) * ucol 2 (s₀ (1, 2))) := by
            have h1 := hβ (fun k => s₀ (1, k))
            have heq : (fun p : Fin 3 × Fin 3 => if p.1 = 1 then s₀ (1, p.2) else Function.update s₀ (0, c) a p) =
                Function.update s₀ (0, c) a := by
              ext ⟨r, k⟩; simp only [Function.update]
              by_cases hr : r = 1
              · subst hr; simp
              · simp [hr]
            simpa [heq, ucol] using h1
          let t : Fin 3 → Fin d := Function.update (fun k => s₀ (1, k)) c b
          have hset : (fun p : Fin 3 × Fin 3 => if p.1 = 1 then t p.2 else Function.update s₀ (0, c) a p) =
              setTwoQ s₀ (0, c) (1, c) a b := by
            ext ⟨r, k⟩; simp only [t, setTwoQ, Function.update]
            by_cases hr1 : r = 1
            · subst hr1
              have hne01 : ((1 : Fin 3), k) ≠ (0, c) := by intro e; exact (by decide : (1 : Fin 3) ≠ 0) (congr_arg Prod.fst e)
              by_cases hk : k = c
              · subst hk; simp [hne01]
              · simp [hne01, hk]
            · by_cases hr0 : r = 0
              · subst hr0
                have hne10 : ((0 : Fin 3), k) ≠ (1, c) := by intro e; exact (by decide : (0 : Fin 3) ≠ 1) (congr_arg Prod.fst e)
                by_cases hk : k = c
                · subst hk; simp
                · simp [hne10, hk]
              · have h1 : (r, k) ≠ (0, c) := fun e => hr0 (congr_arg Prod.fst e)
                have h2 : (r, k) ≠ (1, c) := fun e => hr1 (congr_arg Prod.fst e)
                simp [hr1, h1, h2]
          have h1 := hβ t; rw [hset] at h1
          apply mul_left_cancel₀ hu1
          have h2 : ucol c (s₀ (1, c)) * Ψ (setTwoQ s₀ (0, c) (1, c) a b) =
              ucol c b * Ψ (Function.update s₀ (0, c) a) := by
            rw [h1, hbase]
            fin_cases c <;> (dsimp only [t, ucol]; simp; ring)
          rw [h2, hupd0 a]; field_simp [hu0, hu1]
        have hmemV := ((applyTwoSiteQ_eq_zero_iff hV (by intro e; exact (by decide : (0 : Fin 3) ≠ 1) (congr_arg Prod.fst e)) Ψ).mp (hVsat 0 c (by decide))) s₀
        change sliceQ Ψ (0, c) (1, c) s₀ ∈ opKerQ hV at hmemV
        rw [hsliceV] at hmemV
        have hc_ne : Ψ s₀ / (ucol c (s₀ (0, c)) * ucol c (s₀ (1, c))) ≠ 0 := div_ne_zero hs₀ (mul_ne_zero hu0 hu1)
        have hsm := (opKerQ hV).smul_mem (Ψ s₀ / (ucol c (s₀ (0, c)) * ucol c (s₀ (1, c))))⁻¹ hmemV
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsm
      obtain ⟨fx, fv, fw, hfx_x, hfx_v, hfx_w, hfv_x, hfv_v, hfv_w, hfw_x, hfw_v, hfw_w⟩ :=
        exists_dual_triple' hli
      let fcol : Fin 3 → (Qudit d →ₗ[ℂ] ℂ) := ![fx, fv, fw]
      have hf_kron : ∀ i j : Fin 3, fcol i (ucol j) = if i = j then 1 else 0 := fun i j => by
        fin_cases i <;> fin_cases j <;> simp [fcol, ucol, hfx_x, hfx_v, hfx_w, hfv_x, hfv_v, hfv_w, hfw_x, hfw_v, hfw_w]
      have hli3 : LinearIndependent ℂ (fun c : Fin 3 => (⟨tensorVecQ (ucol c) (ucol c), hcol_mem c⟩ : opKerQ hV)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg j
        have hval := congr_arg Subtype.val hg
        have hinner : ∀ a : Fin d, (fcol j) (fun b => (∑ c : Fin 3, g c • tensorVecQ (ucol c) (ucol c)) (a, b)) =
            g j * ucol j a := fun a => by
          have hf : (fun b => (∑ c : Fin 3, g c • tensorVecQ (ucol c) (ucol c)) (a, b)) =
              ∑ c : Fin 3, (g c * ucol c a) • ucol c := by
            ext b; simp [Finset.sum_apply, tensorVecQ]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [hf, map_sum]; simp_rw [map_smul, smul_eq_mul, hf_kron]
          rw [Finset.sum_eq_single j]
          · simp
          · intro c _ hcj; simp [Ne.symm hcj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        have h0 : (fcol j) (fun a => (fcol j) (fun b => (∑ c : Fin 3, g c • tensorVecQ (ucol c) (ucol c)) (a, b))) = 0 := by
          have hzero : (∑ c : Fin 3, g c • tensorVecQ (ucol c) (ucol c)) = 0 := by
            simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
          rw [hzero]
          change (fcol j) (fun _ => (fcol j) 0) = 0
          rw [map_zero]
          change (fcol j) 0 = 0
          exact map_zero _
        simp_rw [hinner] at h0
        have hf : (fun a => g j * ucol j a) = g j • ucol j := by ext a; simp
        rw [hf, map_smul, smul_eq_mul, hf_kron j j] at h0
        simpa using h0
      have hcard := hli3.fintype_card_le_finrank
      rw [Fintype.card_fin, hdimV] at hcard; omega

/-- **Universal Arbitrary-`d` 2D Open Cutoff Collapse for `dim K_H ≤ 2, dim K_V ≤ 2` (`= 3`, ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY pair `(hH, hV)` with `finrank ℂ (opKerQ hH) ≤ 2` and
    `finrank ℂ (opKerQ hV) ≤ 2`, 2D open frustration-freeness on `3 × 3` (`IsFF2DOpenQ hH hV 3`)
    implies 2D open frustration-freeness on EVERY `L × L` square! -/
theorem cutoff_2d_open_dimK_le_two {d : ℕ} (hH hV : TwoQuditOp d)
    (hdimH : Module.finrank ℂ (opKerQ hH) ≤ 2)
    (hdimV : Module.finrank ℂ (opKerQ hV) ≤ 2)
    (h3 : IsFF2DOpenQ hH hV 3) :
    ∀ L : ℕ, IsFF2DOpenQ hH hV L := by
  by_cases hH1 : Module.finrank ℂ (opKerQ hH) ≤ 1
  · exact (cutoff_2d_open_dimKH_le_one_arbV hH hV hH1 h3).2.1
  · by_cases hV1 : Module.finrank ℂ (opKerQ hV) ≤ 1
    · intro L
      exact isFF2DOpenQ_swap ((cutoff_2d_open_dimKH_le_one_arbV hV hH hV1 (isFF2DOpenQ_swap h3)).2.1 L)
    · have hdimH2 : Module.finrank ℂ (opKerQ hH) = 2 := by omega
      have hdimV2 : Module.finrank ℂ (opKerQ hV) = 2 := by omega
      rcases dim2_row_dichotomy hH hV hdimH2 hdimV2 h3 with ⟨u, hu_ne, huH, huV⟩ | ⟨SH, hSH_dim, hSH_le⟩
      · exact (common_prodState_ff_2d hu_ne huH huV).1
      · rcases dim2_row_dichotomy hV hH hdimV2 hdimH2 (isFF2DOpenQ_swap h3) with
          ⟨u, hu_ne, huV, huH⟩ | ⟨SV, hSV_dim, hSV_le⟩
        · exact (common_prodState_ff_2d hu_ne huH huV).1
        · -- Both `K_H ≤ S_H ⊗ S_H` and `K_V ≤ S_V ⊗ S_V`: intersect `I := S_H ⊓ S_V`!
          let I : Submodule ℂ (Qudit d) := SH ⊓ SV
          rcases h3 with ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
          have hfibI : ∀ (p : Fin 3 × Fin 3) (s : Fin 3 × Fin 3 → Fin d),
              (fun a => Ψ (Function.update s p a)) ∈ I := fun ⟨r, c⟩ s => by
            refine ⟨?_, ?_⟩
            · -- Membership in `SH` from an incident horizontal bond
              by_cases hc1 : c.val + 1 < 3
              · have hne : (r, c) ≠ (r, ⟨c.val + 1, hc1⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
                have hm := hSH_le (((applyTwoSiteQ_eq_zero_iff hH hne Ψ).mp (hHsat r c hc1)) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun a => Ψ (Function.update s (r, c) a)) =
                    fun a => sliceQ Ψ (r, c) (r, ⟨c.val + 1, hc1⟩) s (a, s (r, ⟨c.val + 1, hc1⟩)) := by
                  ext a; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (r, c)
                  · subst h1; simp
                  · by_cases h2 : q = (r, ⟨c.val + 1, hc1⟩)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.1 (s (r, ⟨c.val + 1, hc1⟩))
              · have hc2 : c = 2 := Fin.ext (by have := c.isLt; omega)
                subst hc2
                have hne12 : (r, (1 : Fin 3)) ≠ (r, ⟨2, by decide⟩) := fun e =>
                  (by decide : (1 : Fin 3) ≠ 2) (congr_arg Prod.snd e)
                have hm := hSH_le (((applyTwoSiteQ_eq_zero_iff hH hne12 Ψ).mp (hHsat r 1 (by decide))) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun b => Ψ (Function.update s (r, 2) b)) =
                    fun b => sliceQ Ψ (r, 1) (r, ⟨2, by decide⟩) s (s (r, 1), b) := by
                  ext b; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (r, 1)
                  · subst h1; simp
                  · by_cases h2 : q = (r, 2)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.2 (s (r, 1))
            · -- Membership in `SV` from an incident vertical bond
              by_cases hr1 : r.val + 1 < 3
              · have hne : (r, c) ≠ (⟨r.val + 1, hr1⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
                have hm := hSV_le (((applyTwoSiteQ_eq_zero_iff hV hne Ψ).mp (hVsat r c hr1)) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun a => Ψ (Function.update s (r, c) a)) =
                    fun a => sliceQ Ψ (r, c) (⟨r.val + 1, hr1⟩, c) s (a, s (⟨r.val + 1, hr1⟩, c)) := by
                  ext a; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (r, c)
                  · subst h1; simp
                  · by_cases h2 : q = (⟨r.val + 1, hr1⟩, c)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.1 (s (⟨r.val + 1, hr1⟩, c))
              · have hr2 : r = 2 := Fin.ext (by have := r.isLt; omega)
                subst hr2
                have hne12 : ((1 : Fin 3), c) ≠ (⟨2, by decide⟩, c) := fun e =>
                  (by decide : (1 : Fin 3) ≠ 2) (congr_arg Prod.fst e)
                have hm := hSV_le (((applyTwoSiteQ_eq_zero_iff hV hne12 Ψ).mp (hVsat 1 c (by decide))) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun b => Ψ (Function.update s (2, c) b)) =
                    fun b => sliceQ Ψ (1, c) (⟨2, by decide⟩, c) s (s (1, c), b) := by
                  ext b; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (1, c)
                  · subst h1; simp
                  · by_cases h2 : q = (2, c)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.2 (s (1, c))
          have hex : ∃ s₀ : (Fin 3 × Fin 3) → Fin d, Ψ s₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
          rcases hex with ⟨s₀, hs₀⟩
          have hI_pos : 0 < Module.finrank ℂ I := by
            rw [Module.finrank_pos_iff]
            refine ⟨⟨⟨fun a => Ψ (Function.update s₀ (0, 0) a), hfibI (0, 0) s₀⟩, 0, fun e => hs₀ ?_⟩⟩
            have h1 := congr_fun (congr_arg Subtype.val e) (s₀ (0, 0))
            simpa [Function.update_eq_self] using h1
          have hI_le2 : Module.finrank ℂ I ≤ 2 := (Submodule.finrank_mono inf_le_left).trans (by omega)
          by_cases hI1 : Module.finrank ℂ I = 1
          · -- `dim I = 1`: every site fiber is `∝ u`, so `u ⊗ u ∈ K_H ∩ K_V`!
            let bI := Module.finBasisOfFinrankEq ℂ I hI1
            let u : Qudit d := (bI 0).val
            have hu_ne : u ≠ 0 := fun h0 => bI.ne_zero 0 (Subtype.ext h0)
            have hspanI : ∀ w ∈ I, ∃ α : ℂ, w = α • u := fun w hw => by
              refine ⟨bI.repr ⟨w, hw⟩ 0, ?_⟩
              have h1 := (bI.sum_repr ⟨w, hw⟩).symm; rw [Fin.sum_univ_one] at h1
              exact congr_arg Subtype.val h1
            have hfib_u : ∀ (p : Fin 3 × Fin 3) (s : Fin 3 × Fin 3 → Fin d),
                ∃ α : ℂ, ∀ a : Fin d, Ψ (Function.update s p a) = α * u a := fun p s => by
              obtain ⟨α, hα⟩ := hspanI _ (hfibI p s)
              exact ⟨α, fun a => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hα a⟩
            have hedge_uu : ∀ {p q : Fin 3 × Fin 3}, p ≠ q →
                ∃ c : ℂ, c ≠ 0 ∧ sliceQ Ψ p q s₀ = c • tensorVecQ u u := fun {p q} hpq => by
              obtain ⟨αp, hαp⟩ := hfib_u p s₀
              have hp0 : Ψ s₀ = αp * u (s₀ p) := by simpa [Function.update_eq_self] using hαp (s₀ p)
              have hup : u (s₀ p) ≠ 0 := fun h0 => hs₀ (by rw [hp0, h0, mul_zero])
              obtain ⟨αq, hαq⟩ := hfib_u q s₀
              have hq0 : Ψ s₀ = αq * u (s₀ q) := by simpa [Function.update_eq_self] using hαq (s₀ q)
              have huq : u (s₀ q) ≠ 0 := fun h0 => hs₀ (by rw [hq0, h0, mul_zero])
              refine ⟨Ψ s₀ / (u (s₀ p) * u (s₀ q)), div_ne_zero hs₀ (mul_ne_zero hup huq), ?_⟩
              ext ⟨a, b⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
              obtain ⟨β, hβ⟩ := hfib_u q (Function.update s₀ p a)
              have hbase : Ψ (Function.update s₀ p a) = β * u (s₀ q) := by
                have h1 := hβ (s₀ q)
                have hupd_q : Function.update s₀ p a q = s₀ q := Function.update_of_ne hpq.symm a s₀
                rw [← hupd_q] at h1; rw [Function.update_eq_self] at h1; rwa [hupd_q] at h1
              have hset : Function.update (Function.update s₀ p a) q b = setTwoQ s₀ p q a b := by
                ext x; simp only [Function.update, setTwoQ]
                by_cases h1 : x = q
                · subst h1; simp [hpq.symm]
                · by_cases h2 : x = p
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              rw [← hset, hβ b]
              apply mul_left_cancel₀ huq
              have h2 : u (s₀ q) * (β * u b) = u b * Ψ (Function.update s₀ p a) := by rw [hbase]; ring
              rw [h2, hαp a]; apply mul_left_cancel₀ hup
              have h3 : u (s₀ p) * (u b * (αp * u a)) = u a * u b * Ψ s₀ := by rw [hp0]; ring
              rw [h3]; field_simp [hup, huq]
            obtain ⟨cH, hcH, hslH⟩ := hedge_uu (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (0, ⟨1, by decide⟩))
            obtain ⟨cV, hcV, hslV⟩ := hedge_uu (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (⟨1, by decide⟩, 0))
            have hmH := ((applyTwoSiteQ_eq_zero_iff hH (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (0, ⟨1, by decide⟩)) Ψ).mp (hHsat 0 0 (by decide))) s₀
            have hmV := ((applyTwoSiteQ_eq_zero_iff hV (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (⟨1, by decide⟩, 0)) Ψ).mp (hVsat 0 0 (by decide))) s₀
            rw [hslH] at hmH; rw [hslV] at hmV
            have huH : tensorVecQ u u ∈ opKerQ hH := by
              have hsm := (opKerQ hH).smul_mem cH⁻¹ hmH; rwa [smul_smul, inv_mul_cancel₀ hcH, one_smul] at hsm
            have huV : tensorVecQ u u ∈ opKerQ hV := by
              have hsm := (opKerQ hV).smul_mem cV⁻¹ hmV; rwa [smul_smul, inv_mul_cancel₀ hcV, one_smul] at hsm
            exact (common_prodState_ff_2d hu_ne huH huV).1
          · -- `dim I = 2`: `I = SH = SV`, reduce simultaneously to qubits (`d = 2`) and apply `qubit_2d_open_dimK_le_two_cutoff3`!
            have hI2 : Module.finrank ℂ I = 2 := by omega
            have hI_SH : I = SH := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            have hI_SV : I = SV := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
            obtain ⟨hHS, hVS, hdHS, hdVS, hlift, hiffO, _⟩ :=
              restrict_2d_to_subspace hH hV I hI2 (hI_SH ▸ hSH_le) (hI_SV ▸ hSV_le)
            have hHS_ff3 : IsFF2DOpen hHS hVS 3 := (hiffO 3 (by decide)).mpr ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
            have hall := qubit_2d_open_dimK_le_two_cutoff3 hHS hVS
              (by change Module.finrank ℂ (opKerQ hHS) ≤ 2; omega)
              (by change Module.finrank ℂ (opKerQ hVS) ≤ 2; omega) hHS_ff3
            intro L; exact hlift L (hall L)

/-- Helper: general (non-constant) product state `prodStateQ v` satisfies edge `(x, y)` whenever `v x ⊗ v y ∈ opKerQ h`. -/
private lemma prodStateQ_gen_satisfies_edge {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {h : TwoQuditOp d} {v : V → Qudit d} {x y : V}
    (hker : tensorVecQ (v x) (v y) ∈ opKerQ h) (hxy : x ≠ y) :
    applyTwoSiteQ h x y (prodStateQ v) = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h hxy]
  intro t
  let rest : ℂ := ∏ z ∈ (Finset.univ.erase x).erase y, v z (t z)
  have hslice : sliceQ (prodStateQ v) x y t = rest • tensorVecQ (v x) (v y) := by
    ext ⟨a, b⟩
    simp only [sliceQ, prodStateQ, Pi.smul_apply, smul_eq_mul, tensorVecQ, rest]
    have hx : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
    have hy : y ∈ (Finset.univ : Finset V).erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [← Finset.mul_prod_erase _ _ hx, ← Finset.mul_prod_erase _ _ hy]
    have hrest : (∏ z ∈ (Finset.univ.erase x).erase y, v z (setTwoQ t x y a b z)) =
        ∏ z ∈ (Finset.univ.erase x).erase y, v z (t z) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [setTwoQ, hzx, hzy]
    rw [setTwoQ_first, setTwoQ_second _ hxy, hrest]
    ring
  rw [hslice]
  exact (opKerQ h).smul_mem rest hker

/-- **Complete Exact Arbitrary-`d` 2D Open Cutoff for `dim K_H, dim K_V ≤ 2` (`= 3`, ALL `d ≥ 2`)**:
    1. Upper bound: `dim K_H ≤ 2 ∧ dim K_V ≤ 2 → IsFF2DOpenQ hH hV 3 → ∀ L, IsFF2DOpenQ hH hV L`.
    2. Sharpness: explicit PSD pair `(hH, hV)` with BOTH `dim K_H = 2` AND `dim K_V = 2`,
       2D open FF at `2 × 2` and frustrated at `3 × 3`! -/
theorem cutoff_2d_open_dimK_two_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ hH hV : TwoQuditOp d, Module.finrank ℂ (opKerQ hH) ≤ 2 → Module.finrank ℂ (opKerQ hV) ≤ 2 →
      IsFF2DOpenQ hH hV 3 → ∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      Module.finrank ℂ (opKerQ hH) = 2 ∧ Module.finrank ℂ (opKerQ hV) = 2 ∧
      IsFF2DOpenQ hH hV 2 ∧ ¬ IsFF2DOpenQ hH hV 3) := by
  refine ⟨fun hH hV => cutoff_2d_open_dimK_le_two hH hV, ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  let e00 : TwoQudit d := Pi.single (i0, i0) 1
  let e11 : TwoQudit d := Pi.single (i1, i1) 1
  let e01 : TwoQudit d := Pi.single (i0, i1) 1
  let e1p : TwoQudit d := Pi.single (i1, i0) 1 + Pi.single (i1, i1) 1
  let KH : Submodule ℂ (TwoQudit d) := Submodule.span ℂ {e00, e11}
  let KV : Submodule ℂ (TwoQudit d) := Submodule.span ℂ {e01, e1p}
  obtain ⟨hH, hH_psd, hkerH⟩ : ∃ h : TwoQuditOp d, h.PosSemidef ∧ opKerQ h = KH :=
    ⟨opOfSubspace KH, opOfSubspace_posSemidef KH, opKerQ_opOfSubspace KH⟩
  obtain ⟨hV, hV_psd, hkerV⟩ : ∃ h : TwoQuditOp d, h.PosSemidef ∧ opKerQ h = KV :=
    ⟨opOfSubspace KV, opOfSubspace_posSemidef KV, opKerQ_opOfSubspace KV⟩
  have hdimH : Module.finrank ℂ (opKerQ hH) = 2 := by
    rw [hkerH]
    have hli : LinearIndependent ℂ ![e00, e11] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h0 := congr_fun hg (i0, i0); have h1 := congr_fun hg (i1, i1)
      simp [e00, e11, hi01, hi01.symm] at h0 h1
      intro k; fin_cases k; exact h0; exact h1
    have hrg : Set.range ![e00, e11] = {e00, e11} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩; fin_cases k; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [show KH = Submodule.span ℂ (Set.range ![e00, e11]) by rw [hrg], finrank_span_eq_card hli, Fintype.card_fin]
  have hdimV : Module.finrank ℂ (opKerQ hV) = 2 := by
    rw [hkerV]
    have hli : LinearIndependent ℂ ![e01, e1p] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h0 := congr_fun hg (i0, i1); have h1 := congr_fun hg (i1, i0)
      simp [e01, e1p, hi01, hi01.symm] at h0 h1
      intro k; fin_cases k; exact h0; exact h1
    have hrg : Set.range ![e01, e1p] = {e01, e1p} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩; fin_cases k; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [show KV = Submodule.span ℂ (Set.range ![e01, e1p]) by rw [hrg], finrank_span_eq_card hli, Fintype.card_fin]
  have hff2 : IsFF2DOpenQ hH hV 2 := by
    let v : Fin 2 × Fin 2 → Qudit d := fun p => if p.1 = 0 then Pi.single i0 1 else Pi.single i1 1
    have hv_ne : ∀ p, v p ≠ 0 := fun ⟨r, _⟩ => by
      fin_cases r <;> intro h0
      · have := congr_fun h0 i0; simp [v] at this
      · have := congr_fun h0 i1; simp [v] at this
    refine ⟨prodStateQ v, prodStateQ_ne_zero hv_ne, fun r c hc => ?_, fun r c hr => ?_⟩
    · have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
      refine prodStateQ_gen_satisfies_edge ?_ hne
      rw [hkerH]
      fin_cases r
      · change tensorVecQ (v (0, c)) (v (0, ⟨c.val + 1, hc⟩)) ∈ KH
        have htv : tensorVecQ (v (0, c)) (v (0, ⟨c.val + 1, hc⟩)) = e00 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e00, Pi.single_apply, Prod.mk.injEq, ↓reduceIte]
          by_cases ha : a = i0 <;> by_cases hb : b = i0 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inl rfl)
      · change tensorVecQ (v (1, c)) (v (1, ⟨c.val + 1, hc⟩)) ∈ KH
        have htv : tensorVecQ (v (1, c)) (v (1, ⟨c.val + 1, hc⟩)) = e11 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e11, Pi.single_apply, Prod.mk.injEq,
            (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
          by_cases ha : a = i1 <;> by_cases hb : b = i1 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inr rfl)
    · have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
      have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
      subst hr0
      refine prodStateQ_gen_satisfies_edge ?_ hne
      rw [hkerV]
      have h10 : (⟨(0 : Fin 2).val + 1, hr⟩ : Fin 2) ≠ 0 := fun e =>
        (by decide : (1 : ℕ) ≠ 0) (congr_arg Fin.val e)
      have htv : tensorVecQ (v (0, c)) (v (⟨(0 : Fin 2).val + 1, hr⟩, c)) = e01 := by
        ext ⟨a, b⟩; simp only [v, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq, h10, ↓reduceIte]
        by_cases ha : a = i0 <;> by_cases hb : b = i1 <;> simp [ha, hb]
      rw [htv]; exact Submodule.subset_span (Or.inl rfl)
  have hnot3 : ¬ IsFF2DOpenQ hH hV 3 := by
    rintro ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
    have hKH_eq : ∀ v ∈ KH, ∀ a b : Fin d, ¬ ((a = i0 ∧ b = i0) ∨ (a = i1 ∧ b = i1)) → v (a, b) = 0 := by
      intro v hv a b hnot
      rw [Submodule.mem_span_pair] at hv; rcases hv with ⟨α, β, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e00, e11, Pi.single_apply, Prod.mk.injEq]
      have h1 : ¬ (a = i0 ∧ b = i0) := fun h => hnot (Or.inl h)
      have h2 : ¬ (a = i1 ∧ b = i1) := fun h => hnot (Or.inr h)
      simp [h1, h2]
    have hKV_cond : ∀ v ∈ KV, v (i0, i0) = 0 ∧ v (i1, i0) = v (i1, i1) := by
      intro v hv
      rw [Submodule.mem_span_pair] at hv; rcases hv with ⟨α, β, rfl⟩
      simp [e01, e1p, hi01, hi01.symm]
    -- Every nonzero configuration `s` of `Ψ` must have constant rows in `{i0, i1}`!
    have hrow_const : ∀ s : Fin 3 × Fin 3 → Fin d, Ψ s ≠ 0 →
        ∀ r : Fin 3, (s (r, 0) = i0 ∧ s (r, 1) = i0 ∧ s (r, 2) = i0) ∨
                     (s (r, 0) = i1 ∧ s (r, 1) = i1 ∧ s (r, 2) = i1) := by
      intro s hs r
      have hne01 : (r, (0 : Fin 3)) ≠ (r, ⟨1, by decide⟩) := fun e =>
        (by decide : (0 : Fin 3) ≠ 1) (congr_arg Prod.snd e)
      have hne12 : (r, (1 : Fin 3)) ≠ (r, ⟨2, by decide⟩) := fun e =>
        (by decide : (1 : Fin 3) ≠ 2) (congr_arg Prod.snd e)
      have h01 := ((applyTwoSiteQ_eq_zero_iff hH hne01 Ψ).mp (hHsat r 0 (by decide))) s
      have h12 := ((applyTwoSiteQ_eq_zero_iff hH hne12 Ψ).mp (hHsat r 1 (by decide))) s
      rw [hkerH] at h01 h12
      have hp01 : (s (r, 0) = i0 ∧ s (r, 1) = i0) ∨ (s (r, 0) = i1 ∧ s (r, 1) = i1) := by
        by_contra hnot
        have h0 := hKH_eq _ h01 (s (r, 0)) (s (r, 1)) hnot
        exact hs (by simpa [sliceQ, setTwoQ_self] using h0)
      have hp12 : (s (r, 1) = i0 ∧ s (r, 2) = i0) ∨ (s (r, 1) = i1 ∧ s (r, 2) = i1) := by
        by_contra hnot
        have h0 := hKH_eq _ h12 (s (r, 1)) (s (r, 2)) hnot
        exact hs (by simpa [sliceQ, setTwoQ_self] using h0)
      rcases hp01 with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hp12 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨a0, a1, b2⟩
      · exact absurd (a1.symm.trans b1) hi01
      · exact absurd (b1.symm.trans a1) hi01
      · exact Or.inr ⟨a0, a1, b2⟩
    -- Vertical bond `(r, 0)-(r+1, 0)` forbids `(i0, i0)`, `(i1, i0)`, AND `(i1, i1)` on adjacent rows!
    have hrow_forbid : ∀ (s : Fin 3 × Fin 3 → Fin d) (r : Fin 3) (hr : r.val + 1 < 3),
        Ψ s ≠ 0 → s (r, 0) = i0 ∧ s (⟨r.val + 1, hr⟩, 0) = i1 := by
      intro s r hr hs
      have hne : (r, (0 : Fin 3)) ≠ (⟨r.val + 1, hr⟩, 0) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
      have hmV := ((applyTwoSiteQ_eq_zero_iff hV hne Ψ).mp (hVsat r 0 hr)) s
      rw [hkerV] at hmV
      obtain ⟨h00, h10_11⟩ := hKV_cond _ hmV
      rcases hrow_const s hs r with ⟨hr0, hr1, _⟩ | ⟨hr0, hr1, _⟩ <;>
        rcases hrow_const s hs ⟨r.val + 1, hr⟩ with ⟨hn0, hn1, _⟩ | ⟨hn0, hn1, _⟩
      · exfalso; apply hs
        have h1 : sliceQ Ψ (r, 0) (⟨r.val + 1, hr⟩, 0) s (i0, i0) = 0 := h00
        have hp : (i0, i0) = (s (r, 0), s (⟨r.val + 1, hr⟩, 0)) := Prod.ext hr0.symm hn0.symm
        rw [hp] at h1; simpa [sliceQ, setTwoQ_self] using h1
      · exact ⟨hr0, hn0⟩
      · exfalso; apply hs
        -- `Ψ s = sliceQ (i1, i0) = sliceQ (i1, i1)`: in `setTwoQ s (r,0) (r+1,0) i1 i1`, row `r+1` has `(i1, i0, i0)`!
        have hs' : Ψ (setTwoQ s (r, 0) (⟨r.val + 1, hr⟩, 0) i1 i1) = 0 := by
          by_contra hnz
          rcases hrow_const _ hnz ⟨r.val + 1, hr⟩ with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · simp [setTwoQ_second _ hne] at h1; exact hi01 h1.symm
          · have hne2 : ((⟨r.val + 1, hr⟩ : Fin 3), (1 : Fin 3)) ≠ (r, 0) := by intro e; exact (by decide : (1 : Fin 3) ≠ 0) (congr_arg Prod.snd e)
            have hne3 : ((⟨r.val + 1, hr⟩ : Fin 3), (1 : Fin 3)) ≠ ((⟨r.val + 1, hr⟩ : Fin 3), 0) := by intro e; exact (by decide : (1 : Fin 3) ≠ 0) (congr_arg Prod.snd e)
            simp [setTwoQ, hne2, hne3, hn1] at h2; exact hi01 h2
        have h1 : Ψ s = Ψ (setTwoQ s (r, 0) (⟨r.val + 1, hr⟩, 0) i1 i1) := by
          have hL : sliceQ Ψ (r, 0) (⟨r.val + 1, hr⟩, 0) s (i1, i0) = Ψ s := by
            have hp : (i1, i0) = (s (r, 0), s (⟨r.val + 1, hr⟩, 0)) := Prod.ext hr0.symm hn0.symm
            rw [hp]; exact congr_arg Ψ (setTwoQ_self s _ _)
          exact hL.symm.trans h10_11
        rw [h1, hs']
      · exfalso; apply hs
        have hs' : Ψ (setTwoQ s (r, 0) (⟨r.val + 1, hr⟩, 0) i1 i0) = 0 := by
          by_contra hnz
          rcases hrow_const _ hnz ⟨r.val + 1, hr⟩ with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · have hne2 : ((⟨r.val + 1, hr⟩ : Fin 3), (1 : Fin 3)) ≠ (r, 0) := by intro e; exact (by decide : (1 : Fin 3) ≠ 0) (congr_arg Prod.snd e)
            have hne3 : ((⟨r.val + 1, hr⟩ : Fin 3), (1 : Fin 3)) ≠ ((⟨r.val + 1, hr⟩ : Fin 3), 0) := by intro e; exact (by decide : (1 : Fin 3) ≠ 0) (congr_arg Prod.snd e)
            simp [setTwoQ, hne2, hne3, hn1] at h2; exact hi01 h2.symm
          · simp [setTwoQ_second _ hne] at h1; exact hi01 h1
        have h1 : Ψ s = Ψ (setTwoQ s (r, 0) (⟨r.val + 1, hr⟩, 0) i1 i0) := by
          have hR : sliceQ Ψ (r, 0) (⟨r.val + 1, hr⟩, 0) s (i1, i1) = Ψ s := by
            have hp : (i1, i1) = (s (r, 0), s (⟨r.val + 1, hr⟩, 0)) := Prod.ext hr0.symm hn0.symm
            rw [hp]; exact congr_arg Ψ (setTwoQ_self s _ _)
          exact hR.symm.trans h10_11.symm
        rw [h1, hs']
    apply hΨ_ne; ext s; by_contra hs
    have h01 := (hrow_forbid s 0 (by decide) hs).2
    have h12 := (hrow_forbid s 1 (by decide) hs).1
    exact hi01 (h12.symm.trans h01)
  exact ⟨hH, hV, hH_psd, hV_psd, hdimH, hdimV, hff2, hnot3⟩

/-- **Universal Arbitrary-`d` 2D Periodic Cutoff for `dim K_H ≤ 2, dim K_V ≤ 2` (`= 3`, ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY pair `(hH, hV)` with `finrank ℂ (opKerQ hH) ≤ 2` and
    `finrank ℂ (opKerQ hV) ≤ 2`, 2D periodic frustration-freeness on `3 × 3` (`IsFF2DPeriodicQ hH hV 3`)
    implies 2D periodic frustration-freeness on EVERY `L × L` torus (`L ≥ 2`)! -/
theorem cutoff_2d_periodic_dimK_le_two {d : ℕ} (hH hV : TwoQuditOp d)
    (hdimH : Module.finrank ℂ (opKerQ hH) ≤ 2)
    (hdimV : Module.finrank ℂ (opKerQ hV) ≤ 2)
    (hper3 : IsFF2DPeriodicQ hH hV 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L := by
  by_cases hH1 : Module.finrank ℂ (opKerQ hH) ≤ 1
  · exact cutoff_2d_periodic_dimKH_le_one_arbV hH hV hH1 hper3
  · by_cases hV1 : Module.finrank ℂ (opKerQ hV) ≤ 1
    · intro L hL
      exact isFF2DPeriodicQ_swap hL
        (cutoff_2d_periodic_dimKH_le_one_arbV hV hH hV1 (isFF2DPeriodicQ_swap (by decide) hper3) L hL)
    · have hdimH2 : Module.finrank ℂ (opKerQ hH) = 2 := by omega
      have hdimV2 : Module.finrank ℂ (opKerQ hV) = 2 := by omega
      have h3 : IsFF2DOpenQ hH hV 3 := isFF2DOpenQ_of_isFF2DPeriodicQ' hper3
      rcases dim2_row_dichotomy hH hV hdimH2 hdimV2 h3 with ⟨u, hu_ne, huH, huV⟩ | ⟨SH, hSH_dim, hSH_le⟩
      · exact (common_prodState_ff_2d hu_ne huH huV).2
      · rcases dim2_row_dichotomy hV hH hdimV2 hdimH2 (isFF2DOpenQ_swap h3) with
          ⟨u, hu_ne, huV, huH⟩ | ⟨SV, hSV_dim, hSV_le⟩
        · exact (common_prodState_ff_2d hu_ne huH huV).2
        · let I : Submodule ℂ (Qudit d) := SH ⊓ SV
          rcases h3 with ⟨Ψ, hΨ_ne, hHsat, hVsat⟩
          have hfibI : ∀ (p : Fin 3 × Fin 3) (s : Fin 3 × Fin 3 → Fin d),
              (fun a => Ψ (Function.update s p a)) ∈ I := fun ⟨r, c⟩ s => by
            refine ⟨?_, ?_⟩
            · by_cases hc1 : c.val + 1 < 3
              · have hne : (r, c) ≠ (r, ⟨c.val + 1, hc1⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
                have hm := hSH_le (((applyTwoSiteQ_eq_zero_iff hH hne Ψ).mp (hHsat r c hc1)) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun a => Ψ (Function.update s (r, c) a)) =
                    fun a => sliceQ Ψ (r, c) (r, ⟨c.val + 1, hc1⟩) s (a, s (r, ⟨c.val + 1, hc1⟩)) := by
                  ext a; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (r, c)
                  · subst h1; simp
                  · by_cases h2 : q = (r, ⟨c.val + 1, hc1⟩)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.1 (s (r, ⟨c.val + 1, hc1⟩))
              · have hc2 : c = 2 := Fin.ext (by have := c.isLt; omega)
                subst hc2
                have hne12 : (r, (1 : Fin 3)) ≠ (r, ⟨2, by decide⟩) := fun e =>
                  (by decide : (1 : Fin 3) ≠ 2) (congr_arg Prod.snd e)
                have hm := hSH_le (((applyTwoSiteQ_eq_zero_iff hH hne12 Ψ).mp (hHsat r 1 (by decide))) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun b => Ψ (Function.update s (r, 2) b)) =
                    fun b => sliceQ Ψ (r, 1) (r, ⟨2, by decide⟩) s (s (r, 1), b) := by
                  ext b; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (r, 1)
                  · subst h1; simp
                  · by_cases h2 : q = (r, 2)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.2 (s (r, 1))
            · by_cases hr1 : r.val + 1 < 3
              · have hne : (r, c) ≠ (⟨r.val + 1, hr1⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
                have hm := hSV_le (((applyTwoSiteQ_eq_zero_iff hV hne Ψ).mp (hVsat r c hr1)) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun a => Ψ (Function.update s (r, c) a)) =
                    fun a => sliceQ Ψ (r, c) (⟨r.val + 1, hr1⟩, c) s (a, s (⟨r.val + 1, hr1⟩, c)) := by
                  ext a; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (r, c)
                  · subst h1; simp
                  · by_cases h2 : q = (⟨r.val + 1, hr1⟩, c)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.1 (s (⟨r.val + 1, hr1⟩, c))
              · have hr2 : r = 2 := Fin.ext (by have := r.isLt; omega)
                subst hr2
                have hne12 : ((1 : Fin 3), c) ≠ (⟨2, by decide⟩, c) := fun e =>
                  (by decide : (1 : Fin 3) ≠ 2) (congr_arg Prod.fst e)
                have hm := hSV_le (((applyTwoSiteQ_eq_zero_iff hV hne12 Ψ).mp (hVsat 1 c (by decide))) s)
                rw [mem_tensorSubspace_iff_slices] at hm
                have heq : (fun b => Ψ (Function.update s (2, c) b)) =
                    fun b => sliceQ Ψ (1, c) (⟨2, by decide⟩, c) s (s (1, c), b) := by
                  ext b; simp only [sliceQ]; congr 1; funext q; simp only [setTwoQ, Function.update]
                  by_cases h1 : q = (1, c)
                  · subst h1; simp
                  · by_cases h2 : q = (2, c)
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [heq]; exact hm.2 (s (1, c))
          have hex : ∃ s₀ : (Fin 3 × Fin 3) → Fin d, Ψ s₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
          rcases hex with ⟨s₀, hs₀⟩
          have hI_pos : 0 < Module.finrank ℂ I := by
            rw [Module.finrank_pos_iff]
            refine ⟨⟨⟨fun a => Ψ (Function.update s₀ (0, 0) a), hfibI (0, 0) s₀⟩, 0, fun e => hs₀ ?_⟩⟩
            have h1 := congr_fun (congr_arg Subtype.val e) (s₀ (0, 0))
            simpa [Function.update_eq_self] using h1
          have hI_le2 : Module.finrank ℂ I ≤ 2 := (Submodule.finrank_mono inf_le_left).trans (by omega)
          by_cases hI1 : Module.finrank ℂ I = 1
          · let bI := Module.finBasisOfFinrankEq ℂ I hI1
            let u : Qudit d := (bI 0).val
            have hu_ne : u ≠ 0 := fun h0 => bI.ne_zero 0 (Subtype.ext h0)
            have hspanI : ∀ w ∈ I, ∃ α : ℂ, w = α • u := fun w hw => by
              refine ⟨bI.repr ⟨w, hw⟩ 0, ?_⟩
              have h1 := (bI.sum_repr ⟨w, hw⟩).symm; rw [Fin.sum_univ_one] at h1
              exact congr_arg Subtype.val h1
            have hfib_u : ∀ (p : Fin 3 × Fin 3) (s : Fin 3 × Fin 3 → Fin d),
                ∃ α : ℂ, ∀ a : Fin d, Ψ (Function.update s p a) = α * u a := fun p s => by
              obtain ⟨α, hα⟩ := hspanI _ (hfibI p s)
              exact ⟨α, fun a => by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hα a⟩
            have hedge_uu : ∀ {p q : Fin 3 × Fin 3}, p ≠ q →
                ∃ c : ℂ, c ≠ 0 ∧ sliceQ Ψ p q s₀ = c • tensorVecQ u u := fun {p q} hpq => by
              obtain ⟨αp, hαp⟩ := hfib_u p s₀
              have hp0 : Ψ s₀ = αp * u (s₀ p) := by simpa [Function.update_eq_self] using hαp (s₀ p)
              have hup : u (s₀ p) ≠ 0 := fun h0 => hs₀ (by rw [hp0, h0, mul_zero])
              obtain ⟨αq, hαq⟩ := hfib_u q s₀
              have hq0 : Ψ s₀ = αq * u (s₀ q) := by simpa [Function.update_eq_self] using hαq (s₀ q)
              have huq : u (s₀ q) ≠ 0 := fun h0 => hs₀ (by rw [hq0, h0, mul_zero])
              refine ⟨Ψ s₀ / (u (s₀ p) * u (s₀ q)), div_ne_zero hs₀ (mul_ne_zero hup huq), ?_⟩
              ext ⟨a, b⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
              obtain ⟨β, hβ⟩ := hfib_u q (Function.update s₀ p a)
              have hbase : Ψ (Function.update s₀ p a) = β * u (s₀ q) := by
                have h1 := hβ (s₀ q)
                have hupd_q : Function.update s₀ p a q = s₀ q := Function.update_of_ne hpq.symm a s₀
                rw [← hupd_q] at h1; rw [Function.update_eq_self] at h1; rwa [hupd_q] at h1
              have hset : Function.update (Function.update s₀ p a) q b = setTwoQ s₀ p q a b := by
                ext x; simp only [Function.update, setTwoQ]
                by_cases h1 : x = q; subst h1; simp [hpq.symm]
                by_cases h2 : x = p; subst h2; simp [h1]; simp [h1, h2]
              rw [← hset, hβ b]
              apply mul_left_cancel₀ huq
              have h2 : u (s₀ q) * (β * u b) = u b * Ψ (Function.update s₀ p a) := by rw [hbase]; ring
              rw [h2, hαp a]; apply mul_left_cancel₀ hup
              have h3 : u (s₀ p) * (u b * (αp * u a)) = u a * u b * Ψ s₀ := by rw [hp0]; ring
              rw [h3]; field_simp [hup, huq]
            obtain ⟨cH, hcH, hslH⟩ := hedge_uu (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (0, ⟨1, by decide⟩))
            obtain ⟨cV, hcV, hslV⟩ := hedge_uu (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (⟨1, by decide⟩, 0))
            have hmH := ((applyTwoSiteQ_eq_zero_iff hH (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (0, ⟨1, by decide⟩)) Ψ).mp (hHsat 0 0 (by decide))) s₀
            have hmV := ((applyTwoSiteQ_eq_zero_iff hV (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (⟨1, by decide⟩, 0)) Ψ).mp (hVsat 0 0 (by decide))) s₀
            rw [hslH] at hmH; rw [hslV] at hmV
            have huH : tensorVecQ u u ∈ opKerQ hH := by
              have hsm := (opKerQ hH).smul_mem cH⁻¹ hmH; rwa [smul_smul, inv_mul_cancel₀ hcH, one_smul] at hsm
            have huV : tensorVecQ u u ∈ opKerQ hV := by
              have hsm := (opKerQ hV).smul_mem cV⁻¹ hmV; rwa [smul_smul, inv_mul_cancel₀ hcV, one_smul] at hsm
            exact (common_prodState_ff_2d hu_ne huH huV).2
          · have hI2 : Module.finrank ℂ I = 2 := by omega
            have hI_SH : I = SH := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            have hI_SV : I = SV := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
            obtain ⟨hHS, hVS, _, _, _, _, hiffP⟩ :=
              restrict_2d_to_subspace hH hV I hI2 (hI_SH ▸ hSH_le) (hI_SV ▸ hSV_le)
            have hHS_per3 : IsFF2DPeriodic hHS hVS 3 := (hiffP 3 (by decide)).mpr hper3
            have hall := cutoff_2d_periodic_upper hHS hVS hHS_per3
            intro L hL; exact (hiffP L hL).mp (hall L hL)

/-- **Complete Exact Arbitrary-`d` 2D Periodic Cutoff for `dim K_H, dim K_V ≤ 2` (`= 3`, ALL `d ≥ 2`)**. -/
theorem cutoff_2d_periodic_dimK_two_exact {d : ℕ} (hd : 2 ≤ d) :
    (∀ hH hV : TwoQuditOp d, Module.finrank ℂ (opKerQ hH) ≤ 2 → Module.finrank ℂ (opKerQ hV) ≤ 2 →
      IsFF2DPeriodicQ hH hV 3 → ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 2 ∧
      IsFF2DPeriodicQ h h 2 ∧ ¬ IsFF2DPeriodicQ h h 3) := by
  refine ⟨fun hH hV => cutoff_2d_periodic_dimK_le_two hH hV, ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  let e01 : TwoQudit d := Pi.single (i0, i1) 1
  let e10 : TwoQudit d := Pi.single (i1, i0) 1
  let K : Submodule ℂ (TwoQudit d) := Submodule.span ℂ {e01, e10}
  obtain ⟨h, h_psd, hker⟩ : ∃ h : TwoQuditOp d, h.PosSemidef ∧ opKerQ h = K :=
    ⟨opOfSubspace K, opOfSubspace_posSemidef K, opKerQ_opOfSubspace K⟩
  have hdim2 : Module.finrank ℂ (opKerQ h) = 2 := by
    rw [hker]
    have hli : LinearIndependent ℂ ![e01, e10] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h0 := congr_fun hg (i0, i1); have h1 := congr_fun hg (i1, i0)
      simp [e01, e10, hi01, hi01.symm] at h0 h1
      intro k; fin_cases k; exact h0; exact h1
    have hrg : Set.range ![e01, e10] = {e01, e10} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩; fin_cases k; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [show K = Submodule.span ℂ (Set.range ![e01, e10]) by rw [hrg], finrank_span_eq_card hli, Fintype.card_fin]
  have hper2 : IsFF2DPeriodicQ h h 2 := by
    let v : Fin 2 × Fin 2 → Qudit d := fun p =>
      if (p.1.val + p.2.val) % 2 = 0 then Pi.single i0 1 else Pi.single i1 1
    have hv_ne : ∀ p, v p ≠ 0 := fun ⟨r, c⟩ => by
      fin_cases r <;> fin_cases c <;> intro h0
      · have := congr_fun h0 i0; simp [v] at this
      · have := congr_fun h0 i1; simp [v] at this
      · have := congr_fun h0 i1; simp [v] at this
      · have := congr_fun h0 i0; simp [v] at this
    refine ⟨prodStateQ v, prodStateQ_ne_zero hv_ne, fun r c => ?_, fun r c => ?_⟩
    · have hne : (r, c) ≠ (r, ⟨(c.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
        intro e; have := congr_arg Prod.snd e; fin_cases c <;> simp at this
      refine prodStateQ_gen_satisfies_edge ?_ hne
      rw [hker]
      fin_cases r <;> fin_cases c
      · change tensorVecQ (v (0, 0)) (v (0, 1)) ∈ K
        have htv : tensorVecQ (v (0, 0)) (v (0, 1)) = e01 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i0 <;> by_cases hb : b = i1 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inl rfl)
      · change tensorVecQ (v (0, 1)) (v (0, 0)) ∈ K
        have htv : tensorVecQ (v (0, 1)) (v (0, 0)) = e10 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e10, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i1 <;> by_cases hb : b = i0 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inr rfl)
      · change tensorVecQ (v (1, 0)) (v (1, 1)) ∈ K
        have htv : tensorVecQ (v (1, 0)) (v (1, 1)) = e10 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e10, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i1 <;> by_cases hb : b = i0 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inr rfl)
      · change tensorVecQ (v (1, 1)) (v (1, 0)) ∈ K
        have htv : tensorVecQ (v (1, 1)) (v (1, 0)) = e01 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i0 <;> by_cases hb : b = i1 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inl rfl)
    · have hne : (r, c) ≠ (⟨(r.val + 1) % 2, Nat.mod_lt _ (by decide)⟩, c) := by
        intro e; have := congr_arg Prod.fst e; fin_cases r <;> simp at this
      refine prodStateQ_gen_satisfies_edge ?_ hne
      rw [hker]
      fin_cases r <;> fin_cases c
      · change tensorVecQ (v (0, 0)) (v (1, 0)) ∈ K
        have htv : tensorVecQ (v (0, 0)) (v (1, 0)) = e01 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i0 <;> by_cases hb : b = i1 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inl rfl)
      · change tensorVecQ (v (0, 1)) (v (1, 1)) ∈ K
        have htv : tensorVecQ (v (0, 1)) (v (1, 1)) = e10 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e10, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i1 <;> by_cases hb : b = i0 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inr rfl)
      · change tensorVecQ (v (1, 0)) (v (0, 0)) ∈ K
        have htv : tensorVecQ (v (1, 0)) (v (0, 0)) = e10 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e10, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i1 <;> by_cases hb : b = i0 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inr rfl)
      · change tensorVecQ (v (1, 1)) (v (0, 1)) ∈ K
        have htv : tensorVecQ (v (1, 1)) (v (0, 1)) = e01 := by
          ext ⟨a, b⟩; simp only [v, tensorVecQ, e01, Pi.single_apply, Prod.mk.injEq]; norm_num
          by_cases ha : a = i0 <;> by_cases hb : b = i1 <;> simp [ha, hb]
        rw [htv]; exact Submodule.subset_span (Or.inl rfl)
  have hnot3 : ¬ IsFF2DPeriodicQ h h 3 := by
    rintro ⟨Ψ, hΨ_ne, hHsat, _⟩
    have hK_eq : ∀ v ∈ K, ∀ a b : Fin d, ¬ ((a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i0)) → v (a, b) = 0 := by
      intro v hv a b hnot
      rw [Submodule.mem_span_pair] at hv; rcases hv with ⟨α, β, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e01, e10, Pi.single_apply, Prod.mk.injEq]
      have h1 : ¬ (a = i0 ∧ b = i1) := fun h => hnot (Or.inl h)
      have h2 : ¬ (a = i1 ∧ b = i0) := fun h => hnot (Or.inr h)
      simp [h1, h2]
    apply hΨ_ne; ext s; by_contra hs
    have hedge : ∀ c : Fin 3, (s (0, c) = i0 ∧ s (0, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) = i1) ∨
        (s (0, c) = i1 ∧ s (0, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) = i0) := fun c => by
      have hne : ((0 : Fin 3), c) ≠ (0, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
        intro e; have := congr_arg Prod.snd e; fin_cases c <;> simp at this
      have hm := ((applyTwoSiteQ_eq_zero_iff h hne Ψ).mp (hHsat 0 c)) s
      rw [hker] at hm
      by_contra hnot
      have h0 := hK_eq _ hm (s (0, c)) (s (0, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩)) hnot
      exact hs (by simpa [sliceQ, setTwoQ_self] using h0)
    rcases hedge 0 with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hedge 1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases hedge 2 with ⟨c2, c0⟩ | ⟨c2, c0⟩
    · exact hi01 (b1.symm.trans a1)
    · exact hi01 (b1.symm.trans a1)
    · exact hi01 (a0.symm.trans c0)
    · exact hi01 (b2.symm.trans c2)
    · exact hi01 (c2.symm.trans b2)
    · exact hi01 (c0.symm.trans a0)
    · exact hi01 (a1.symm.trans b1)
    · exact hi01 (a1.symm.trans b1)
  exact ⟨h, h_psd, hdim2, hper2, hnot3⟩


/-! ### Part 4: Exact Arbitrary-`d` Hardcore Anyonic / `q`-Fermionic Cutoffs & `q`-Bosonic Separation -/

/-- A two-qudit interaction `h : TwoQuditOp d` is `q`-symmetric if every `v ∈ opKerQ h` satisfies
    the braided exchange relation `v (b, a) = q a b * v (a, b)`. -/
def IsQSymOpQ {d : ℕ} (q : Fin d → Fin d → ℂ) (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (b, a) = q a b * v (a, b)

/-- Universal bubbling lemma: any state `φ : QState d (Fin N)` with `d < N` such that adjacent swaps
    preserve vanishing and adjacent duplicates vanish MUST be identically zero! -/
private lemma qstate_eq_zero_of_adj_swap_and_diag {d N : ℕ} (hgt : d < N) (φ : QState d (Fin N))
    (hswap : ∀ (i : Fin N) (hi : i.val + 1 < N) (s : Fin N → Fin d),
      φ s = 0 ↔ φ (s ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = 0)
    (hdiag : ∀ (i : Fin N) (hi : i.val + 1 < N) (s : Fin N → Fin d),
      s i = s ⟨i.val + 1, hi⟩ → φ s = 0) :
    φ = 0 := by
  have hgap : ∀ (k : ℕ) (s : Fin N → Fin d) (i j : Fin N),
      i.val < j.val → j.val - i.val - 1 = k → s i = s j → φ s = 0 := by
    intro k
    induction k with
    | zero =>
      intro s i j hij hk heq
      have hi1 : i.val + 1 < N := by have := j.isLt; omega
      have hjeq : j = ⟨i.val + 1, hi1⟩ := Fin.ext (by dsimp; omega)
      exact hdiag i hi1 s (hjeq ▸ heq)
    | succ k ih =>
      intro s i j hij hk heq
      have hi1 : i.val + 1 < N := by have := j.isLt; omega
      let i1 : Fin N := ⟨i.val + 1, hi1⟩
      have hne_i1_j : i1 ≠ j := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
      have hne_i_j : i ≠ j := by intro e; have := congr_arg Fin.val e; omega
      rw [hswap i hi1 s]
      refine ih (s ∘ Equiv.swap i i1) i1 j (by dsimp [i1]; omega) (by dsimp [i1]; omega) ?_
      simp only [Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_i_j.symm hne_i1_j.symm]
      exact heq
  ext s
  have hlt : Fintype.card (Fin d) < Fintype.card (Fin N) := by simpa using hgt
  obtain ⟨u, w, huw, hsuw⟩ := Fintype.exists_ne_map_eq_of_card_lt s hlt
  rcases lt_or_gt_of_ne (fun e => huw (Fin.ext e)) with h1 | h2
  · exact hgap (w.val - u.val - 1) s u w h1 rfl hsuw
  · exact hgap (u.val - w.val - 1) s w u h2 rfl hsuw.symm

/-- **Arbitrary-`d` Hardcore Anyonic (`q`-Fermionic) 1D Open Upper Bound (`≤ d + 1`, ALL `d ≥ 1`)**:
    For ANY nonzero exchange matrix `q : Fin d → Fin d → ℂ` with `∀ a, q a a ≠ 1`, EVERY `q`-symmetric
    interaction `h` is frustrated on EVERY open chain of length `L ≥ d + 1`! -/
theorem anyonic_1d_open_cutoff_upper {d L : ℕ} (q : Fin d → Fin d → ℂ)
    (hq_ne : ∀ a b : Fin d, q a b ≠ 0) (hq_diag : ∀ a : Fin d, q a a ≠ 1)
    (h : TwoQuditOp d) (hq : IsQSymOpQ q h) (hL : d + 1 ≤ L) :
    ¬ IsFF1DOpenQ h L := by
  rintro ⟨ψ, hψ_ne, hsat⟩
  apply hψ_ne
  refine qstate_eq_zero_of_adj_swap_and_diag (by omega) ψ (fun i hi s => ?_) (fun i hi s hsame => ?_)
  · let i1 : Fin L := ⟨i.val + 1, hi⟩
    have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat i hi)) s
    have hrel := hq _ hker (s i) (s i1)
    have hset1 : setTwoQ s i i1 (s i) (s i1) = s := setTwoQ_self s i i1
    have hset2 : setTwoQ s i i1 (s i1) (s i) = s ∘ Equiv.swap i i1 := by
      ext k; simp only [Function.comp_apply, setTwoQ]
      by_cases h1 : k = i
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : k = i1
        · subst h2; simp [h1, Equiv.swap_apply_right]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    change ψ (setTwoQ s i i1 (s i1) (s i)) = q (s i) (s i1) * ψ (setTwoQ s i i1 (s i) (s i1)) at hrel
    rw [hset1, hset2] at hrel
    constructor
    · intro h0; rw [hrel, h0, mul_zero]
    · intro h0; rw [h0] at hrel; exact (mul_eq_zero.mp hrel.symm).resolve_left (hq_ne (s i) (s i1))
  · let i1 : Fin L := ⟨i.val + 1, hi⟩
    have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat i hi)) s
    have hrel := hq _ hker (s i) (s i1)
    change ψ (setTwoQ s i i1 (s i1) (s i)) = q (s i) (s i1) * ψ (setTwoQ s i i1 (s i) (s i1)) at hrel
    have hset : setTwoQ s i i1 (s i1) (s i) = s := by
      funext k; simp only [setTwoQ]; split_ifs with h1 h2
      · rw [h1, hsame]
      · rw [h2, ← hsame]
      · rfl
    rw [hset, setTwoQ_self, ← hsame] at hrel
    have hsub : (1 - q (s i) (s i)) * ψ s = 0 := by linear_combination hrel
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hq_diag (s i)).symm)

/-- **Arbitrary-`d` Hardcore Anyonic 1D Periodic Upper Bound (`≤ d + 1`, ALL `d ≥ 1`)**. -/
theorem anyonic_1d_periodic_cutoff_upper {d L : ℕ} (q : Fin d → Fin d → ℂ)
    (hq_ne : ∀ a b : Fin d, q a b ≠ 0) (hq_diag : ∀ a : Fin d, q a a ≠ 1)
    (h : TwoQuditOp d) (hq : IsQSymOpQ q h) (hL : d + 1 ≤ L) :
    ¬ IsFF1DPeriodicQ h L := by
  intro hper
  apply anyonic_1d_open_cutoff_upper q hq_ne hq_diag h hq hL
  rcases hper with ⟨ψ, hψ_ne, hsat⟩
  refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
  have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  rw [← hmod]; exact hsat i

/-- **Arbitrary-`d` Anisotropic Hardcore Anyonic 2D Open Upper Bound (`L² ≥ d + 1`, ALL `d ≥ 1`)**:
    For ANY nonzero exchange matrix `q` with `∀ a, q a a ≠ 1` and ANY pair `(hH, hV)` of `q`-symmetric
    interactions, `(hH, hV)` is frustrated on EVERY `L × L` open square with `L * L ≥ d + 1`! -/
theorem anyonic_2d_open_cutoff_upper {d L : ℕ} (q : Fin d → Fin d → ℂ)
    (hq_ne : ∀ a b : Fin d, q a b ≠ 0) (hq_diag : ∀ a : Fin d, q a a ≠ 1)
    (hH hV : TwoQuditOp d) (hqH : IsQSymOpQ q hH) (hqV : IsQSymOpQ q hV)
    (hL : d + 1 ≤ L * L) :
    ¬ IsFF2DOpenQ hH hV L := by
  rintro ⟨ψ, hψ_ne, hHsat, hVsat⟩
  have hLpos : 0 < L := by
    by_contra h0; push Not at h0
    have : L = 0 := by omega
    subst this; simp at hL
  let e := snakeEquiv L hLpos
  let φ : QState d (Fin (L * L)) := fun s => ψ (s ∘ e.symm)
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hψ_ne; ext t
    have hv := congr_fun h0 (t ∘ e)
    have hcomp : (t ∘ e) ∘ e.symm = t := by ext p; simp
    simpa [φ, hcomp] using hv
  -- Along every snake step `(i, i+1)`, swapping `(i, i+1)` multiplies `φ` by either `q (s i) (s i1)` or `q (s i1) (s i)`!
  have hstep_rel : ∀ (i : Fin (L * L)) (hi : i.val + 1 < L * L) (s : Fin (L * L) → Fin d),
      let i1 : Fin (L * L) := ⟨i.val + 1, hi⟩
      φ (s ∘ Equiv.swap i i1) = q (s i) (s i1) * φ s ∨
      φ (s ∘ Equiv.swap i i1) = q (s i1) (s i) * φ s := by
    intro i hi s
    let i1 : Fin (L * L) := ⟨i.val + 1, hi⟩
    have hne : i ≠ i1 := by intro eq; have := congr_arg Fin.val eq; dsimp [i1] at this; omega
    have hne_e : e i ≠ e i1 := fun eq => hne (e.injective eq)
    have hcomp_swap : setTwoQ (s ∘ e.symm) (e i) (e i1) (s i1) (s i) = (s ∘ Equiv.swap i i1) ∘ e.symm := by
      ext p; simp only [Function.comp_apply, setTwoQ]
      by_cases h1 : p = e i
      · subst h1; simp [Equiv.symm_apply_apply, Equiv.swap_apply_left]
      · by_cases h2 : p = e i1
        · subst h2; simp [h1, Equiv.symm_apply_apply, Equiv.swap_apply_right]
        · have h1' : e.symm p ≠ i := fun eq => h1 (by rw [← eq, Equiv.apply_symm_apply])
          have h2' : e.symm p ≠ i1 := fun eq => h2 (by rw [← eq, Equiv.apply_symm_apply])
          simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    have hcomp_swap_rev : setTwoQ (s ∘ e.symm) (e i1) (e i) (s i) (s i1) = (s ∘ Equiv.swap i i1) ∘ e.symm := by
      ext p; simp only [Function.comp_apply, setTwoQ]
      by_cases h1 : p = e i1
      · subst h1; simp [Equiv.symm_apply_apply, Equiv.swap_apply_right]
      · by_cases h2 : p = e i
        · subst h2; simp [h1, Equiv.symm_apply_apply, Equiv.swap_apply_left]
        · have h1' : e.symm p ≠ i1 := fun eq => h1 (by rw [← eq, Equiv.apply_symm_apply])
          have h2' : e.symm p ≠ i := fun eq => h2 (by rw [← eq, Equiv.apply_symm_apply])
          simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h2' h1']
    have hs_ei : (s ∘ e.symm) (e i) = s i := by simp
    have hs_ei1 : (s ∘ e.symm) (e i1) = s i1 := by simp
    by_cases hlast : i.val % L + 1 < L
    · have hdiv : (i.val + 1) / L = i.val / L := by
        have h1 : i.val + 1 = L * (i.val / L) + (i.val % L + 1) := by have := Nat.div_add_mod i.val L; omega
        rw [h1, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hlast, add_zero]
      have hmod : (i.val + 1) % L = i.val % L + 1 := by
        have h1 : i.val + 1 = (i.val / L) * L + (i.val % L + 1) := by
          have := Nat.div_add_mod i.val L; rw [mul_comm] at this; omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlast]
      by_cases heven : (i.val / L) % 2 = 0
      · left
        have he1 : e i1 = ((e i).1, ⟨(e i).2.val + 1, by simp [e, snakeEquiv, heven, hlast]⟩) := by
          ext <;> simp [e, snakeEquiv, i1, hdiv, hmod, heven]
        have hker := ((applyTwoSiteQ_eq_zero_iff hH hne_e ψ).mp
          (by rw [he1]; exact hHsat (e i).1 (e i).2 (by simp [e, snakeEquiv, heven, hlast]))) (s ∘ e.symm)
        have hrel := hqH _ hker (s i) (s i1)
        change ψ (setTwoQ (s ∘ e.symm) (e i) (e i1) (s i1) (s i)) =
          q (s i) (s i1) * ψ (setTwoQ (s ∘ e.symm) (e i) (e i1) (s i) (s i1)) at hrel
        have hself : setTwoQ (s ∘ e.symm) (e i) (e i1) (s i) (s i1) = s ∘ e.symm := by
          rw [← hs_ei, ← hs_ei1, setTwoQ_self]
        rw [hcomp_swap, hself] at hrel
        exact hrel
      · right
        have hc : (e i1).2.val + 1 < L := by
          simp only [e, snakeEquiv, i1, Equiv.coe_fn_mk, hdiv, hmod, heven, ↓reduceIte]; omega
        have he0 : e i = ((e i1).1, ⟨(e i1).2.val + 1, hc⟩) := by
          ext <;> simp [e, snakeEquiv, i1, hdiv, hmod, heven]; omega
        have hker := ((applyTwoSiteQ_eq_zero_iff hH hne_e.symm ψ).mp
          (by rw [he0]; exact hHsat (e i1).1 (e i1).2 hc)) (s ∘ e.symm)
        have hrel := hqH _ hker (s i1) (s i)
        change ψ (setTwoQ (s ∘ e.symm) (e i1) (e i) (s i) (s i1)) =
          q (s i1) (s i) * ψ (setTwoQ (s ∘ e.symm) (e i1) (e i) (s i1) (s i)) at hrel
        have hself : setTwoQ (s ∘ e.symm) (e i1) (e i) (s i1) (s i) = s ∘ e.symm := by
          rw [← hs_ei1, ← hs_ei, setTwoQ_self]
        rw [hcomp_swap_rev, hself] at hrel
        exact hrel
    · left
      have hmod_i : i.val % L = L - 1 := by have := Nat.mod_lt i.val hLpos; omega
      have hLsub : L - 1 + 1 = L := Nat.sub_add_cancel hLpos
      have hdiv : (i.val + 1) / L = i.val / L + 1 := by
        have h1 : i.val + 1 = L * (i.val / L + 1) + 0 := by
          calc i.val + 1 = L * (i.val / L) + i.val % L + 1 := by rw [Nat.div_add_mod]
            _ = L * (i.val / L) + (L - 1 + 1) := by rw [hmod_i, add_assoc]
            _ = L * (i.val / L + 1) + 0 := by rw [hLsub]; ring
        rw [h1, Nat.mul_add_div hLpos, Nat.zero_div, add_zero]
      have hmod : (i.val + 1) % L = 0 := by
        have h1 : i.val + 1 = (i.val / L + 1) * L + 0 := by
          calc i.val + 1 = L * (i.val / L) + i.val % L + 1 := by rw [Nat.div_add_mod]
            _ = L * (i.val / L) + (L - 1 + 1) := by rw [hmod_i, add_assoc]
            _ = (i.val / L + 1) * L + 0 := by rw [hLsub]; ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.zero_mod]
      have hr : (e i).1.val + 1 < L := by
        have hlt := (e i1).1.isLt; simpa [e, snakeEquiv, i1, hdiv] using hlt
      have he1 : e i1 = (⟨(e i).1.val + 1, hr⟩, (e i).2) := by
        ext
        · simp [e, snakeEquiv, i1, hdiv]
        · simp only [e, snakeEquiv, i1, Equiv.coe_fn_mk, hdiv, hmod, hmod_i]
          by_cases heven : (i.val / L) % 2 = 0
          · have hodd : (i.val / L + 1) % 2 ≠ 0 := by omega
            simp [heven, hodd]
          · have heven' : (i.val / L + 1) % 2 = 0 := by omega
            simp [heven, heven']
      have hker := ((applyTwoSiteQ_eq_zero_iff hV hne_e ψ).mp
        (by rw [he1]; exact hVsat (e i).1 (e i).2 hr)) (s ∘ e.symm)
      have hrel := hqV _ hker (s i) (s i1)
      change ψ (setTwoQ (s ∘ e.symm) (e i) (e i1) (s i1) (s i)) =
        q (s i) (s i1) * ψ (setTwoQ (s ∘ e.symm) (e i) (e i1) (s i) (s i1)) at hrel
      have hself : setTwoQ (s ∘ e.symm) (e i) (e i1) (s i) (s i1) = s ∘ e.symm := by
        rw [← hs_ei, ← hs_ei1, setTwoQ_self]
      rw [hcomp_swap, hself] at hrel
      exact hrel
  apply hφ_ne
  refine qstate_eq_zero_of_adj_swap_and_diag (by omega) φ (fun i hi s => ?_) (fun i hi s hsame => ?_)
  · rcases hstep_rel i hi s with hrel | hrel
    · constructor
      · intro h0; rw [hrel, h0, mul_zero]
      · intro h0; rw [h0] at hrel; exact (mul_eq_zero.mp hrel.symm).resolve_left (hq_ne _ _)
    · constructor
      · intro h0; rw [hrel, h0, mul_zero]
      · intro h0; rw [h0] at hrel; exact (mul_eq_zero.mp hrel.symm).resolve_left (hq_ne _ _)
  · let i1 : Fin (L * L) := ⟨i.val + 1, hi⟩
    have hsw : s ∘ Equiv.swap i i1 = s := by
      funext k; simp only [Function.comp_apply]
      by_cases h1 : k = i
      · rw [h1, Equiv.swap_apply_left]; exact hsame.symm
      · by_cases h2 : k = i1
        · rw [h2, Equiv.swap_apply_right]; exact hsame
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rcases hstep_rel i hi s with hrel | hrel
    · rw [hsw, ← hsame] at hrel
      have hsub : (1 - q (s i) (s i)) * φ s = 0 := by linear_combination hrel
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hq_diag (s i)).symm)
    · rw [hsw, ← hsame] at hrel
      have hsub : (1 - q (s i) (s i)) * φ s = 0 := by linear_combination hrel
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hq_diag (s i)).symm)

/-- **Arbitrary-`d` Anisotropic Hardcore Anyonic 2D Periodic Upper Bound (`L² ≥ d + 1`, ALL `d ≥ 1`)**. -/
theorem anyonic_2d_periodic_cutoff_upper {d L : ℕ} (q : Fin d → Fin d → ℂ)
    (hq_ne : ∀ a b : Fin d, q a b ≠ 0) (hq_diag : ∀ a : Fin d, q a a ≠ 1)
    (hH hV : TwoQuditOp d) (hqH : IsQSymOpQ q hH) (hqV : IsQSymOpQ q hV)
    (hL : d + 1 ≤ L * L) :
    ¬ IsFF2DPeriodicQ hH hV L := fun hper =>
  anyonic_2d_open_cutoff_upper q hq_ne hq_diag hH hV hqH hqV hL (isFF2DOpenQ_of_isFF2DPeriodicQ' hper)

/-- Explicit PSD canonical braided / `q`-symmetric Hamiltonian `∑_{a,b} |r_{a,b}⟩⟨r_{a,b}|` whose
    exact kernel is `{ v | ∀ a b, v (b, a) = q a b * v (a, b) }`. -/
noncomputable def anyonicOp {d : ℕ} (q : Fin d → Fin d → ℂ) : TwoQuditOp d :=
  sumRankOneOpQ (fun k : Fin (d * d) =>
    let p := finProdFinEquiv.symm k
    Pi.single (p.2, p.1) (1 : ℂ) - star (q p.1 p.2) • Pi.single p (1 : ℂ))

lemma anyonicOp_posSemidef {d : ℕ} (q : Fin d → Fin d → ℂ) : (anyonicOp q).PosSemidef :=
  posSemidef_sumRankOneOpQ _

lemma mem_opKerQ_anyonicOp_iff {d : ℕ} (q : Fin d → Fin d → ℂ) (v : TwoQudit d) :
    v ∈ opKerQ (anyonicOp q) ↔ ∀ a b : Fin d, v (b, a) = q a b * v (a, b) := by
  rw [anyonicOp, mem_opKerQ_sumRankOneOpQ_iff]
  constructor
  · intro hall a b
    have hk := hall (finProdFinEquiv (a, b))
    simp only [Equiv.symm_apply_apply, dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, star_sub, star_mul', star_star] at hk
    have hsum : (∑ x : Fin d × Fin d,
        (star ((Pi.single (b, a) (1 : ℂ) : TwoQudit d) x) - q a b * star ((Pi.single (a, b) (1 : ℂ) : TwoQudit d) x)) * v x) =
        v (b, a) - q a b * v (a, b) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ x : Fin d × Fin d, star ((Pi.single (b, a) (1 : ℂ) : TwoQudit d) x) * v x) = v (b, a) := by
        rw [Finset.sum_eq_single (b, a)]
        · simp
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : (∑ x : Fin d × Fin d, q a b * star ((Pi.single (a, b) (1 : ℂ) : TwoQudit d) x) * v x) = q a b * v (a, b) := by
        rw [Finset.sum_eq_single (a, b)]
        · simp
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1, h2]
    rw [hsum] at hk
    exact sub_eq_zero.mp hk
  · intro hrel k
    let p := finProdFinEquiv.symm k
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub,
      star_mul', star_star]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    change (∑ x : Fin d × Fin d, star ((Pi.single (p.2, p.1) (1 : ℂ) : TwoQudit d) x) * v x) -
        (∑ x : Fin d × Fin d, q p.1 p.2 * star ((Pi.single p (1 : ℂ) : TwoQudit d) x) * v x) = 0
    have h1 : (∑ x : Fin d × Fin d, star ((Pi.single (p.2, p.1) (1 : ℂ) : TwoQudit d) x) * v x) = v (p.2, p.1) := by
      rw [Finset.sum_eq_single (p.2, p.1)]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : (∑ x : Fin d × Fin d, q p.1 p.2 * star ((Pi.single p (1 : ℂ) : TwoQudit d) x) * v x) = q p.1 p.2 * v p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2, hrel p.1 p.2, sub_self]

/-- Braided Slater determinant state for ANY braided exchange matrix `q` (`q a b * q b a = 1`),
    supported on injective length-`L` configurations taking values `< L`. -/
noncomputable def anyonicSlaterState {d L : ℕ} (q : Fin d → Fin d → ℂ) : QState d (Fin L) :=
  fun s =>
    if Function.Injective s ∧ ∀ i : Fin L, (s i).val < L then
      ∏ p ∈ (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2 ∧ s p.2 < s p.1),
        q (s p.2) (s p.1)
    else 0

/-- **Complete Exact Arbitrary-`d` Hardcore Anyonic 1D Open Cutoff (`= d + 1`, ALL `d ≥ 1`)**:
    For EVERY braided exchange matrix `q : Fin d → Fin d → ℂ` (`∀ a b, q a b * q b a = 1`, `∀ a, q a a ≠ 1`):
    1. Upper bound: EVERY `q`-symmetric interaction `h` is frustrated for ALL `L ≥ d + 1`.
    2. Sharpness: `anyonicOp q ⪰ 0` is `q`-symmetric and open FF for EVERY `L ≤ d` (via `anyonicSlaterState q`)! -/
theorem anyonic_1d_open_cutoff_exact {d : ℕ} (q : Fin d → Fin d → ℂ)
    (hq_inv : ∀ a b : Fin d, q a b * q b a = 1)
    (hq_diag : ∀ a : Fin d, q a a ≠ 1) :
    (∀ h : TwoQuditOp d, IsQSymOpQ q h → ∀ L : ℕ, d + 1 ≤ L → ¬ IsFF1DOpenQ h L) ∧
    ((anyonicOp q).PosSemidef ∧ IsQSymOpQ q (anyonicOp q) ∧
      (∀ L : ℕ, L ≤ d → IsFF1DOpenQ (anyonicOp q) L)) := by
  classical
  have hq_ne : ∀ a b : Fin d, q a b ≠ 0 := fun a b h0 => by
    have h1 := hq_inv a b; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  refine ⟨fun h hq L hL => anyonic_1d_open_cutoff_upper q hq_ne hq_diag h hq hL,
    anyonicOp_posSemidef q, fun v hv => (mem_opKerQ_anyonicOp_iff q v).mp hv, fun L hLd => ?_⟩
  let ψ : QState d (Fin L) := anyonicSlaterState q
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    let s₀ : Fin L → Fin d := fun i => ⟨i.val, by have := i.isLt; omega⟩
    have hinj : Function.Injective s₀ := fun i j hij => Fin.ext (by simpa [s₀] using congr_arg Fin.val hij)
    have hlt : ∀ i : Fin L, (s₀ i).val < L := fun i => i.isLt
    have hempty : (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2 ∧ s₀ p.2 < s₀ p.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _; rintro ⟨h1, h2⟩
      have h1' : p.1.val < p.2.val := h1
      have h2' : p.2.val < p.1.val := h2
      omega
    have hgood0 : Function.Injective s₀ ∧ ∀ i : Fin L, (s₀ i).val < L := ⟨hinj, hlt⟩
    have hv := congr_fun h0 s₀
    change (if Function.Injective s₀ ∧ ∀ i : Fin L, (s₀ i).val < L then
        ∏ p ∈ (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2 ∧ s₀ p.2 < s₀ p.1),
          q (s₀ p.2) (s₀ p.1)
      else 0) = 0 at hv
    simp only [eq_true hgood0, ↓reduceIte, hempty, Finset.prod_empty] at hv
    exact one_ne_zero hv
  refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  have hilt : i < i1 := by change i.val < i.val + 1; omega
  rw [applyTwoSiteQ_eq_zero_iff (anyonicOp q) hne]
  intro t
  rw [mem_opKerQ_anyonicOp_iff]
  intro a b
  let s : Fin L → Fin d := setTwoQ t i i1 a b
  let s' : Fin L → Fin d := setTwoQ t i i1 b a
  change ψ s' = q a b * ψ s
  have hs_i : s i = a := setTwoQ_first t i i1 a b
  have hs_i1 : s i1 = b := setTwoQ_second t hne a b
  have hs'_eq : s' = s ∘ Equiv.swap i i1 := by
    ext k; simp only [s', s, Function.comp_apply, setTwoQ]
    by_cases h1 : k = i
    · subst h1; simp [Equiv.swap_apply_left, hne.symm]
    · by_cases h2 : k = i1
      · subst h2; simp [h1, Equiv.swap_apply_right]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcond_iff : (Function.Injective s' ∧ ∀ k : Fin L, (s' k).val < L) ↔
      (Function.Injective s ∧ ∀ k : Fin L, (s k).val < L) := by
    rw [hs'_eq]
    constructor
    · rintro ⟨hinj, hlt⟩
      refine ⟨fun x y hxy => ?_, fun k => by simpa using hlt (Equiv.swap i i1 k)⟩
      have h1 := hinj (show (s ∘ Equiv.swap i i1) (Equiv.swap i i1 x) =
          (s ∘ Equiv.swap i i1) (Equiv.swap i i1 y) by simpa using hxy)
      exact (Equiv.swap i i1).injective h1
    · rintro ⟨hinj, hlt⟩
      exact ⟨hinj.comp (Equiv.swap i i1).injective, fun k => hlt (Equiv.swap i i1 k)⟩
  by_cases hgood : Function.Injective s ∧ ∀ k : Fin L, (s k).val < L
  · have hgood' : Function.Injective s' ∧ ∀ k : Fin L, (s' k).val < L := hcond_iff.mpr hgood
    have hab : a ≠ b := fun e => hne (hgood.1 (by rw [hs_i, hs_i1, e]))
    let S : Finset (Fin L × Fin L) :=
      (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2 ∧ s p.2 < s p.1)
    let S' : Finset (Fin L × Fin L) :=
      (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2 ∧ s' p.2 < s' p.1)
    let σ : Equiv.Perm (Fin L) := Equiv.swap i i1
    -- For every pair `p ≠ (i, i1)` with `p.1 < p.2`, `σ` preserves strict order `σ p.1 < σ p.2`!
    have hσ_mono : ∀ p : Fin L × Fin L, p ≠ (i, i1) → p.1 < p.2 → σ p.1 < σ p.2 := by
      intro ⟨x, y⟩ hp hxy
      have hxyv : x.val < y.val := hxy
      change (σ x).val < (σ y).val
      by_cases hx1 : x = i
      · have hy2 : y ≠ i1 := fun e => hp (Prod.ext hx1 e)
        have hy1 : y ≠ i := fun e => by rw [hx1, e] at hxyv; omega
        have hygt : i.val + 1 < y.val := by
          rw [hx1] at hxyv
          have : y.val ≠ i.val + 1 := fun e => hy2 (Fin.ext e)
          omega
        rw [hx1]; simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy1 hy2, i1]; omega
      · by_cases hx2 : x = i1
        · subst hx2
          have hy1 : y ≠ i := fun e => by subst e; dsimp [i1] at hxyv; omega
          have hy2 : y ≠ i1 := fun e => by subst e; omega
          simp [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy1 hy2]; dsimp [i1] at hxyv; omega
        · by_cases hy1 : y = i
          · subst hy1
            simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx1 hx2, i1]; omega
          · by_cases hy2 : y = i1
            · subst hy2
              have hxlt : x.val < i.val := by
                have : x.val ≠ i.val := fun e => hx1 (Fin.ext e)
                dsimp [i1] at hxyv; omega
              simp [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact hxlt
            · simp [σ, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxyv
    have hrest_eq : (∏ p ∈ S'.erase (i, i1), q (s' p.2) (s' p.1)) =
        ∏ p ∈ S.erase (i, i1), q (s p.2) (s p.1) := by
      refine Finset.prod_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_erase, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨hpne, _, hlt1, hlt2⟩
        have hne' : (σ p.1, σ p.2) ≠ (i, i1) := by
          intro e; rcases Prod.mk.inj e with ⟨h1, h2⟩
          have hp1 : p.1 = i1 := by
            have := congr_arg σ h1; simp [σ, Equiv.swap_apply_left] at this; exact this
          have hp2 : p.2 = i := by
            have := congr_arg σ h2; simp [σ, Equiv.swap_apply_right] at this; exact this
          rw [hp1, hp2] at hlt1; exact absurd hlt1 (not_lt.mpr (le_of_lt hilt))
        refine ⟨hne', Finset.mem_univ _, hσ_mono p hpne hlt1, ?_⟩
        rw [hs'_eq] at hlt2; simpa [σ] using hlt2
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (σ.injective h1) (σ.injective h2)
      · intro r hr
        rw [Finset.mem_erase, Finset.mem_filter] at hr
        rcases hr with ⟨hrne, _, hlt1, hlt2⟩
        refine ⟨(σ r.1, σ r.2), ?_, by simp [σ]⟩
        rw [Finset.mem_erase, Finset.mem_filter]
        have hne' : (σ r.1, σ r.2) ≠ (i, i1) := by
          intro e; rcases Prod.mk.inj e with ⟨h1, h2⟩
          have hr1 : r.1 = i1 := by
            have := congr_arg σ h1; simp [σ, Equiv.swap_apply_left] at this; exact this
          have hr2 : r.2 = i := by
            have := congr_arg σ h2; simp [σ, Equiv.swap_apply_right] at this; exact this
          rw [hr1, hr2] at hlt1; exact absurd hlt1 (not_lt.mpr (le_of_lt hilt))
        refine ⟨hne', Finset.mem_univ _, hσ_mono r hrne hlt1, ?_⟩
        rw [hs'_eq]; simpa [σ] using hlt2
      · intro p _; rw [hs'_eq]; simp [σ]
    have hs'_i : s' i = b := setTwoQ_first t i i1 b a
    have hs'_i1 : s' i1 = a := setTwoQ_second t hne b a
    change (if Function.Injective s' ∧ ∀ k : Fin L, (s' k).val < L then ∏ p ∈ S', q (s' p.2) (s' p.1) else 0) =
      q a b * (if Function.Injective s ∧ ∀ k : Fin L, (s k).val < L then ∏ p ∈ S, q (s p.2) (s p.1) else 0)
    simp only [eq_true hgood', eq_true hgood, ↓reduceIte]
    rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
    · have hmem' : (i, i1) ∈ S' := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hilt, by rw [hs'_i, hs'_i1]; exact hlt_ab⟩
      have hnmem : (i, i1) ∉ S := by
        rw [Finset.mem_filter]; rintro ⟨_, _, hbad⟩
        rw [hs_i, hs_i1] at hbad; exact not_lt.mpr (le_of_lt hlt_ab) hbad
      rw [← Finset.mul_prod_erase S' _ hmem', hrest_eq, Finset.erase_eq_of_notMem hnmem, hs'_i, hs'_i1]
    · have hmem : (i, i1) ∈ S := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hilt, by rw [hs_i, hs_i1]; exact hgt_ab⟩
      have hnmem' : (i, i1) ∉ S' := by
        rw [Finset.mem_filter]; rintro ⟨_, _, hbad⟩
        rw [hs'_i, hs'_i1] at hbad; exact not_lt.mpr (le_of_lt hgt_ab) hbad
      rw [← Finset.mul_prod_erase S _ hmem, ← Finset.erase_eq_of_notMem hnmem', hrest_eq, hs_i, hs_i1,
        ← mul_assoc, hq_inv a b, one_mul]
  · have hbad' : ¬ (Function.Injective s' ∧ ∀ k : Fin L, (s' k).val < L) := fun h => hgood (hcond_iff.mp h)
    simp [ψ, anyonicSlaterState, hgood, hbad']

/-- **Exact `q`-Bosonic vs. Bosonic Separation at `d = 2` (`L = 4 > d + 1 = 3`)**:
    There exists an explicit PSD `q`-bosonic qubit Hamiltonian (`q 0 0 = q 1 1 = 1`, `q 0 1 = 2`,
    `q 1 0 = 2⁻¹`, `q a b * q b a = 1`) that is 1D open frustration-free at `L = 3` and frustrated
    at `L = 4` — proving that deforming bosonic exchange `q = 1` to `q ≠ 1` strictly breaks the
    bosonic `d + 1` cutoff law already for qubits (`d = 2`)! -/
theorem qbosonic_beats_bosonic_d2 :
    ∃ (q : Fin 2 → Fin 2 → ℂ) (h : TwoQuditOp 2),
      (∀ a : Fin 2, q a a = 1) ∧
      (∀ a b : Fin 2, q a b * q b a = 1) ∧
      h.PosSemidef ∧
      IsQSymOpQ q h ∧
      IsFF1DOpenQ h 3 ∧
      ¬ IsFF1DOpenQ h 4 := by
  let q : Fin 2 → Fin 2 → ℂ := fun a b =>
    if a = 0 ∧ b = 1 then 2 else if a = 1 ∧ b = 0 then (2 : ℂ)⁻¹ else 1
  let r₁ : TwoQudit 2 := fun p => if p = (0, 1) then 2 else if p = (1, 0) then -1 else 0
  let r₂ : TwoQudit 2 := fun p => if p = (0, 0) then 1 else if p = (0, 1) then -3 else if p = (1, 1) then 1 else 0
  let h : TwoQuditOp 2 := sumRankOneOpQ ![r₁, r₂]
  have hker_iff : ∀ v : TwoQudit 2, v ∈ opKerQ h ↔
      v (1, 0) = 2 * v (0, 1) ∧ v (0, 0) + v (1, 1) = 3 * v (0, 1) := fun v => by
    rw [mem_opKerQ_sumRankOneOpQ_iff]
    constructor
    · intro hall
      have h1 := hall 0
      have h2 := hall 1
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, r₁, r₂] at h1 h2
      norm_num at h1 h2
      exact ⟨by linear_combination -h1, by linear_combination h2⟩
    · rintro ⟨e1, e2⟩ k
      fin_cases k
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, r₁]
        norm_num; linear_combination -e1
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, r₂]
        norm_num; linear_combination e2
  let ψ3 : QState 2 (Fin 3) := fun s =>
    match s 0, s 1, s 2 with
    | 0, 0, 0 => 2
    | 0, 0, 1 => 1
    | 0, 1, 0 => 2
    | 1, 0, 0 => 4
    | 0, 1, 1 => 1
    | 1, 0, 1 => 2
    | 1, 1, 0 => 4
    | 1, 1, 1 => 2
  have hψ3_unique : ∀ φ : QState 2 (Fin 3),
      (∀ (i : Fin 3) (hi : i.val + 1 < 3), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ φ = 0) →
      ∀ s : Fin 3 → Fin 2, φ s = φ ![0, 0, 1] * ψ3 s := by
    intro φ hsat
    have h01 := fun c : Fin 2 => (hker_iff _).mp
      (((applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) φ).mp (hsat 0 (by decide))) ![0, 0, c])
    have h12 := fun a : Fin 2 => (hker_iff _).mp
      (((applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) φ).mp (hsat 1 (by decide))) ![a, 0, 0])
    have hs01 : ∀ a b c : Fin 2, sliceQ φ 0 ⟨1, by decide⟩ ![0, 0, c] (a, b) = φ ![a, b, c] := fun a b c => by
      simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    have hs12 : ∀ a b c : Fin 2, sliceQ φ 1 ⟨2, by decide⟩ ![a, 0, 0] (b, c) = φ ![a, b, c] := fun a b c => by
      simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    have e01_0 := h01 0; have e01_1 := h01 1; have e12_0 := h12 0; have e12_1 := h12 1
    simp only [hs01] at e01_0 e01_1
    simp only [hs12] at e12_0 e12_1
    set x := φ ![0, 0, 1]
    have f010 : φ ![0, 1, 0] = 2 * x := e12_0.1
    have f100 : φ ![1, 0, 0] = 4 * x := by linear_combination e01_0.1 + 2 * f010
    have f110_eq : φ ![1, 1, 0] = 4 * φ ![0, 1, 1] := by linear_combination e12_1.1 + 2 * e01_1.1
    have f011 : φ ![0, 1, 1] = x := by
      have h3 : (3 : ℂ) * φ ![0, 1, 1] = 3 * x := by
        linear_combination e01_0.2 - e12_0.2 + 3 * f010 - f110_eq
      exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3)
    have f000 : φ ![0, 0, 0] = 2 * x := by linear_combination e12_0.2 - f011
    have f101 : φ ![1, 0, 1] = 2 * x := by linear_combination e01_1.1 + 2 * f011
    have f110 : φ ![1, 1, 0] = 4 * x := by linear_combination f110_eq + 4 * f011
    have f111 : φ ![1, 1, 1] = 2 * x := by linear_combination e01_1.2 + 3 * f011
    intro s
    have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [ψ3, f000, f010, f100, f011, f101, f110, f111, x] <;> ring
  refine ⟨q, h, fun a => by fin_cases a <;> simp [q], fun a b => by fin_cases a <;> fin_cases b <;> simp [q],
    posSemidef_sumRankOneOpQ _, ?_, ?_, ?_⟩
  · intro v hv a b
    obtain ⟨e1, _⟩ := (hker_iff v).mp hv
    fin_cases a <;> fin_cases b <;> simp [q]
    · exact e1
    · linear_combination (2 : ℂ)⁻¹ * e1.symm
  · refine ⟨ψ3, fun h0 => by have := congr_fun h0 ![0, 0, 1]; simp [ψ3] at this, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; rw [hker_iff]
    fin_cases i
    · have h0 : t 2 = 0 ∨ t 2 = 1 := by generalize t 2 = x; fin_cases x <;> simp
      rcases h0 with ht | ht <;>
        (simp only [sliceQ, setTwoQ, ψ3]; simp [ht]; norm_num)
    · have h0 : t 0 = 0 ∨ t 0 = 1 := by generalize t 0 = x; fin_cases x <;> simp
      rcases h0 with ht | ht <;>
        (simp only [sliceQ, setTwoQ, ψ3]; simp [ht]; norm_num)
    · simp at hi
  · rintro ⟨ψ4, hψ4_ne, hsat⟩
    have hpref : ∀ (d0 : Fin 2) (s : Fin 3 → Fin 2),
        ψ4 ![s 0, s 1, s 2, d0] = ψ4 ![0, 0, 1, d0] * ψ3 s := fun d0 => by
      let φ : QState 2 (Fin 3) := fun s => ψ4 ![s 0, s 1, s 2, d0]
      have hφ : ∀ (i : Fin 3) (hi : i.val + 1 < 3), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ φ = 0 := fun i hi => by
        have hne1 : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hne2 : (⟨i.val, by omega⟩ : Fin 4) ≠ ⟨i.val + 1, by omega⟩ := by
          intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff h hne1]; intro t
        have hm := ((applyTwoSiteQ_eq_zero_iff h hne2 ψ4).mp (hsat ⟨i.val, by omega⟩ (by dsimp; omega))) ![t 0, t 1, t 2, d0]
        convert hm using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext k
        fin_cases i
        · fin_cases k <;> simp [setTwoQ]
        · fin_cases k <;> simp [setTwoQ]
        · simp at hi
      exact hψ3_unique φ hφ
    have hsuff : ∀ (a0 : Fin 2) (s : Fin 3 → Fin 2),
        ψ4 ![a0, s 0, s 1, s 2] = ψ4 ![a0, 0, 0, 1] * ψ3 s := fun a0 => by
      let φ : QState 2 (Fin 3) := fun s => ψ4 ![a0, s 0, s 1, s 2]
      have hφ : ∀ (i : Fin 3) (hi : i.val + 1 < 3), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ φ = 0 := fun i hi => by
        have hne1 : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hne2 : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ ⟨i.val + 2, by omega⟩ := by
          intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff h hne1]; intro t
        have hm := ((applyTwoSiteQ_eq_zero_iff h hne2 ψ4).mp (hsat ⟨i.val + 1, by omega⟩ (by dsimp; omega))) ![a0, t 0, t 1, t 2]
        convert hm using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext k
        fin_cases i
        · fin_cases k <;> simp [setTwoQ]
        · fin_cases k <;> simp [setTwoQ]
        · simp at hi
      exact hψ3_unique φ hφ
    have e0000 : ψ4 ![0, 0, 1, 0] * 2 = ψ4 ![0, 0, 0, 1] * 2 := by
      have h1 : ψ4 ![0, 0, 0, 0] = ψ4 ![0, 0, 1, 0] * 2 := by simpa [ψ3] using hpref 0 ![0, 0, 0]
      have h2 : ψ4 ![0, 0, 0, 0] = ψ4 ![0, 0, 0, 1] * 2 := by simpa [ψ3] using hsuff 0 ![0, 0, 0]
      rw [← h1, h2]
    have e0001 : ψ4 ![0, 0, 1, 1] * 2 = ψ4 ![0, 0, 0, 1] * 1 := by
      have h1 : ψ4 ![0, 0, 0, 1] = ψ4 ![0, 0, 1, 1] * 2 := by simpa [ψ3] using hpref 1 ![0, 0, 0]
      exact h1.symm.trans (mul_one _).symm
    have e0010 : ψ4 ![0, 0, 1, 0] * 1 = ψ4 ![0, 0, 0, 1] * 2 := by
      have h2 : ψ4 ![0, 0, 1, 0] = ψ4 ![0, 0, 0, 1] * 2 := by simpa [ψ3] using hsuff 0 ![0, 1, 0]
      exact (mul_one _).trans h2
    have hα0 : ψ4 ![0, 0, 1, 0] = 0 := by linear_combination e0000 - e0010
    have hβ0 : ψ4 ![0, 0, 0, 1] = 0 := by
      have h2 : (2 : ℂ) * ψ4 ![0, 0, 0, 1] = 0 := by linear_combination -e0010 + hα0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hα1 : ψ4 ![0, 0, 1, 1] = 0 := by
      have h2 : (2 : ℂ) * ψ4 ![0, 0, 1, 1] = 0 := by linear_combination e0001 + hβ0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    apply hψ4_ne; ext s
    have hs : s = ![s 0, s 1, s 2, s 3] := by funext i; fin_cases i <;> rfl
    have h1 := hpref (s 3) ![s 0, s 1, s 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h1
    rw [hs, h1]
    have hd : s 3 = 0 ∨ s 3 = 1 := by generalize s 3 = x; fin_cases x <;> simp
    rcases hd with h0 | h1
    · rw [h0, hα0, zero_mul]; rfl
    · rw [h1, hα1, zero_mul]; rfl

/-! ### Part 5: Universal All-`d` Classical Diagonal 1D Periodic Upper Bound (Sub-Quadratic & `d² - d - 1`) -/

/-- Sum of all primes strictly less than `s`. -/
def primeSumLt (s : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range s).filter Nat.Prime, p

/-- By Bertrand's postulate, for every `d ≥ 3`, the sum of all primes `≤ d` strictly exceeds `d`! -/
theorem sum_primes_le_gt (d : ℕ) (hd : 3 ≤ d) : d < primeSumLt (d + 1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h6 : d < 6
    · interval_cases d <;> decide
    · let m := d / 2
      have hm3 : 3 ≤ m := by omega
      have hmd : m < d := by omega
      have hih : m < primeSumLt (m + 1) := ih m hmd hm3
      obtain ⟨q, hqp, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hq_mem : q ∈ (Finset.range (d + 1)).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hqp⟩
      have hsub : (Finset.range (m + 1)).filter Nat.Prime ⊆
          ((Finset.range (d + 1)).filter Nat.Prime).erase q := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, hp.2⟩
      have hle : q + primeSumLt (m + 1) ≤ primeSumLt (d + 1) := by
        unfold primeSumLt
        rw [← Finset.add_sum_erase _ _ hq_mem]
        exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) q
      omega

/-- Directed path of length `k` from `u` to `v` in `adj`. -/
private def HasPath {d : ℕ} (adj : Fin d → Fin d → Bool) (k : ℕ) (u v : Fin d) : Prop :=
  ∃ p : Fin (k + 1) → Fin d, p 0 = u ∧ p ⟨k, by omega⟩ = v ∧
    ∀ i : Fin k, adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true

private lemma hasPath_zero {d : ℕ} (adj : Fin d → Fin d → Bool) (u : Fin d) : HasPath adj 0 u u :=
  ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩

private lemma hasPath_one {d : ℕ} {adj : Fin d → Fin d → Bool} {u v : Fin d}
    (h : adj u v = true) : HasPath adj 1 u v :=
  ⟨![u, v], rfl, rfl, fun i => by fin_cases i; exact h⟩

private lemma hasPath_add {d k₁ k₂ : ℕ} {adj : Fin d → Fin d → Bool} {u v w : Fin d}
    (h1 : HasPath adj k₁ u v) (h2 : HasPath adj k₂ v w) : HasPath adj (k₁ + k₂) u w := by
  rcases h1 with ⟨p1, hp10, hp1k, he1⟩
  rcases h2 with ⟨p2, hp20, hp2k, he2⟩
  let p : Fin (k₁ + k₂ + 1) → Fin d := fun i =>
    if hi : i.val ≤ k₁ then p1 ⟨i.val, by omega⟩ else p2 ⟨i.val - k₁, by omega⟩
  refine ⟨p, ?_, ?_, fun i => ?_⟩
  · simp [p, hp10]
  · dsimp only [p]
    by_cases hk2 : k₂ = 0
    · subst hk2; simp only [add_zero, le_refl, ↓reduceDIte]; rw [hp1k, ← hp20]; exact hp2k
    · have hnot : ¬ (k₁ + k₂ ≤ k₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have : (⟨k₁ + k₂ - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hp2k
  · dsimp only [p]
    by_cases hlt : i.val < k₁
    · have hle1 : i.val ≤ k₁ := by omega
      have hle2 : i.val + 1 ≤ k₁ := by omega
      simp only [hle1, hle2, ↓reduceDIte]
      exact he1 ⟨i.val, hlt⟩
    · by_cases heq : i.val = k₁
      · have hle1 : i.val ≤ k₁ := by omega
        have hnot2 : ¬ (i.val + 1 ≤ k₁) := by omega
        simp only [hle1, hnot2, ↓reduceDIte]
        have h1' : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, by omega⟩ := Fin.ext heq
        have h2' : (⟨i.val + 1 - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1', hp1k, ← hp20, h2']
        exact he2 ⟨0, by omega⟩
      · have hnot1 : ¬ (i.val ≤ k₁) := by omega
        have hnot2 : ¬ (i.val + 1 ≤ k₁) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        have h2' : (⟨i.val + 1 - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨(i.val - k₁) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2']
        exact he2 ⟨i.val - k₁, by omega⟩

private lemma hasPath_mul {d L : ℕ} {adj : Fin d → Fin d → Bool} {u : Fin d}
    (h : HasPath adj L u u) : ∀ k : ℕ, HasPath adj (k * L) u u
  | 0 => by simpa using hasPath_zero adj u
  | k + 1 => by
    have heq : (k + 1) * L = k * L + L := by ring
    rw [heq]; exact hasPath_add (hasPath_mul h k) h

private lemma hasPath_iff_hasWalkAt {d L : ℕ} {adj : Fin d → Fin d → Bool} {u : Fin d} (hL : 0 < L) :
    HasPath adj L u u ↔ HasWalkAt adj L u := by
  constructor
  · rintro ⟨p, hp0, hpL, he⟩
    refine ⟨hL, fun i => p ⟨i.val, by omega⟩, fun i => ?_, hp0⟩
    by_cases hlt : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using he i
    · have hkeq : i.val + 1 = L := by have := i.isLt; omega
      have hmod : (i.val + 1) % L = 0 := by rw [hkeq, Nat.mod_self]
      have hstep := he i
      have hlast : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext hkeq
      rw [hlast, hpL, ← hp0] at hstep
      simpa [hmod] using hstep
  · rintro ⟨_, w, hw, hw0⟩
    let p : Fin (L + 1) → Fin d := fun i => if hi : i.val < L then w ⟨i.val, hi⟩ else u
    refine ⟨p, by simp [p, hL, hw0], by simp [p], fun i => ?_⟩
    dsimp only [p]; simp only [i.isLt, ↓reduceDIte]
    by_cases hlt : i.val + 1 < L
    · simp only [hlt, ↓reduceDIte]
      have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using hw i
    · simp only [hlt, ↓reduceDIte]
      have hkeq : i.val + 1 = L := by have := i.isLt; omega
      have hmod : (i.val + 1) % L = 0 := by rw [hkeq, Nat.mod_self]
      have hstep := hw i
      have h0 : (⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext hmod
      rw [h0, hw0] at hstep; exact hstep

private lemma hasPath_subpath {d L : ℕ} {adj : Fin d → Fin d → Bool}
    {p : Fin (L + 1) → Fin d} (he : ∀ i : Fin L, adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true)
    {i j : Fin (L + 1)} (hij : i.val ≤ j.val) :
    HasPath adj (j.val - i.val) (p i) (p j) := by
  refine ⟨fun t => p ⟨i.val + t.val, by omega⟩, ?_, ?_, fun t => ?_⟩
  · rfl
  · dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
  · have hstep := he ⟨i.val + t.val, by omega⟩
    have h1 : (⟨i.val + t.val + 1, by omega⟩ : Fin (L + 1)) = ⟨i.val + (t.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [h1] using hstep

private def SameSCC {d : ℕ} (adj : Fin d → Fin d → Bool) (u v : Fin d) : Prop :=
  (∃ k, HasPath adj k u v) ∧ (∃ k, HasPath adj k v u)

private lemma sameSCC_symm {d : ℕ} {adj : Fin d → Fin d → Bool} {u v : Fin d}
    (h : SameSCC adj u v) : SameSCC adj v u := ⟨h.2, h.1⟩

private def HasReturn {d : ℕ} (adj : Fin d → Fin d → Bool) (u : Fin d) : Prop :=
  ∃ L : ℕ, 0 < L ∧ HasPath adj L u u

private def HasDiff {d : ℕ} (adj : Fin d → Fin d → Bool) (u : Fin d) (g : ℕ) : Prop :=
  0 < g ∧ ∃ a : ℕ, (a = 0 ∨ HasPath adj a u u) ∧ HasPath adj (a + g) u u

/-- Fundamental SCC period lemma: whenever `u` has a positive-length closed walk, there exists a
    positive `g = sccPeriod` dividing every return length at `u`, divided by every common divisor
    of return lengths at `u`, and realized as a difference of return lengths! -/
private lemma exists_sccPeriod {d : ℕ} (adj : Fin d → Fin d → Bool) {u : Fin d}
    (hret : HasReturn adj u) :
    ∃ g : ℕ, 0 < g ∧
      (∀ L : ℕ, 0 < L → HasPath adj L u u → g ∣ L) ∧
      (∀ k : ℕ, (∀ L : ℕ, 0 < L → HasPath adj L u u → k ∣ L) → k ∣ g) ∧
      HasDiff adj u g := by
  classical
  have hex : ∃ g : ℕ, HasDiff adj u g := by
    rcases hret with ⟨L, hL, hp⟩
    exact ⟨L, hL, 0, Or.inl rfl, by simpa using hp⟩
  let g := Nat.find hex
  have hg_diff : HasDiff adj u g := Nat.find_spec hex
  have hg_min : ∀ g', HasDiff adj u g' → g ≤ g' := fun g' h' => Nat.find_min' hex h'
  rcases hg_diff with ⟨hg_pos, a, ha, hag⟩
  have hdvd : ∀ L : ℕ, 0 < L → HasPath adj L u u → g ∣ L := by
    intro L hL hpL
    by_contra hndvd
    let r := L % g
    let q := L / g
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hr_lt : r < g := Nat.mod_lt L hg_pos
    have hL_eq : q * g + r = L := by have := Nat.div_add_mod L g; rw [mul_comm] at this; exact this
    have hr_diff : HasDiff adj u r := by
      by_cases hq0 : q = 0
      · have hLr : L = r := by rw [← hL_eq, hq0, zero_mul, zero_add]
        exact ⟨hr_pos, 0, Or.inl rfl, by simpa [hLr] using hpL⟩
      · have ha_path : HasPath adj (q * a) u u := by
          rcases ha with rfl | hap
          · simpa using hasPath_zero adj u
          · exact hasPath_mul hap q
        have hag_path : HasPath adj (q * a + q * g) u u := by
          have heq : q * a + q * g = q * (a + g) := by ring
          rw [heq]; exact hasPath_mul hag q
        have hsum_path : HasPath adj ((q * a + q * g) + r) u u := by
          have heq : (q * a + q * g) + r = q * a + L := by rw [← hL_eq]; ring
          rw [heq]; exact hasPath_add ha_path hpL
        exact ⟨hr_pos, q * a + q * g, Or.inr hag_path, hsum_path⟩
    have := hg_min r hr_diff; omega
  have hmax : ∀ k : ℕ, (∀ L : ℕ, 0 < L → HasPath adj L u u → k ∣ L) → k ∣ g := by
    intro k hk
    have h1 : k ∣ a + g := hk (a + g) (by omega) hag
    rcases ha with rfl | hap
    · simpa using h1
    · by_cases ha0 : a = 0
      · subst ha0; simpa using h1
      · have h2 : k ∣ a := hk a (by omega) hap
        exact (Nat.dvd_add_right h2).mp h1
  exact ⟨g, hg_pos, hdvd, hmax, ⟨hg_pos, a, ha, hag⟩⟩

private noncomputable def sccPeriod {d : ℕ} (adj : Fin d → Fin d → Bool) (u : Fin d) : ℕ :=
  open Classical in
  if h : HasReturn adj u then (exists_sccPeriod adj h).choose else 0

private lemma sccPeriod_spec {d : ℕ} (adj : Fin d → Fin d → Bool) {u : Fin d}
    (hret : HasReturn adj u) :
    0 < sccPeriod adj u ∧
    (∀ L : ℕ, 0 < L → HasPath adj L u u → sccPeriod adj u ∣ L) ∧
    (∀ k : ℕ, (∀ L : ℕ, 0 < L → HasPath adj L u u → k ∣ L) → k ∣ sccPeriod adj u) ∧
    HasDiff adj u (sccPeriod adj u) := by
  unfold sccPeriod; simp only [hret, ↓reduceDIte]; exact (exists_sccPeriod adj hret).choose_spec

private lemma sameSCC_hasReturn_and_period {d : ℕ} (adj : Fin d → Fin d → Bool) {u v : Fin d}
    (hscc : SameSCC adj u v) (hret : HasReturn adj u) :
    HasReturn adj v ∧ sccPeriod adj v = sccPeriod adj u := by
  rcases hscc with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hret with ⟨L0, hL0, hp0⟩
  have hret_v : HasReturn adj v := ⟨b + L0 + a, by omega, hasPath_add (hasPath_add hb hp0) ha⟩
  have hdvd_uv : sccPeriod adj v ∣ sccPeriod adj u := by
    apply (sccPeriod_spec adj ⟨L0, hL0, hp0⟩).2.2.1
    intro L hL hpL
    have h1 : sccPeriod adj v ∣ b + L + a := (sccPeriod_spec adj hret_v).2.1 _ (by omega) (hasPath_add (hasPath_add hb hpL) ha)
    by_cases hab0 : b + a = 0
    · have : b + L + a = L := by omega
      rwa [this] at h1
    · have h2 : sccPeriod adj v ∣ b + a := (sccPeriod_spec adj hret_v).2.1 _ (by omega) (hasPath_add hb ha)
      have heq : b + L + a = (b + a) + L := by omega
      rw [heq] at h1
      exact (Nat.dvd_add_right h2).mp h1
  have hdvd_vu : sccPeriod adj u ∣ sccPeriod adj v := by
    apply (sccPeriod_spec adj hret_v).2.2.1
    intro L hL hpL
    have h1 : sccPeriod adj u ∣ a + L + b := (sccPeriod_spec adj ⟨L0, hL0, hp0⟩).2.1 _ (by omega) (hasPath_add (hasPath_add ha hpL) hb)
    by_cases hab0 : a + b = 0
    · have : a + L + b = L := by omega
      rwa [this] at h1
    · have h2 : sccPeriod adj u ∣ a + b := (sccPeriod_spec adj ⟨L0, hL0, hp0⟩).2.1 _ (by omega) (hasPath_add ha hb)
      have heq : a + L + b = (a + b) + L := by omega
      rw [heq] at h1
      exact (Nat.dvd_add_right h2).mp h1
  exact ⟨hret_v, Nat.dvd_antisymm hdvd_uv hdvd_vu⟩

/-- **Universal Sub-Quadratic Classical Diagonal 1D Periodic Upper Bound (ALL `d ≥ 3`)**:
    For EVERY `d ≥ 3`, EVERY threshold `B : ℕ` satisfying:
    1. `d ≤ B`, and
    2. `∀ s ≥ 2, primeSumLt s + s + 1 ≤ d → s * (d - primeSumLt s) - 1 ≤ B`,
    and EVERY classical diagonal interaction `h = diagOpQ adj`, periodic frustration-freeness
    at all primes `p ≤ B` implies periodic frustration-freeness on **EVERY** ring `L ≥ 2`!
    (Asymptotically `B(d) = O(d^{3/2} √(log d))`, strictly sub-quadratic for all `d`!) -/
theorem diag_1d_periodic_cutoff_subquad_upper {d B : ℕ} (hd : 3 ≤ d)
    (hdB : d ≤ B)
    (hB : ∀ s : ℕ, 2 ≤ s → primeSumLt s + s + 1 ≤ d → s * (d - primeSumLt s) - 1 ≤ B)
    (adj : Fin d → Fin d → Bool)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ≤ B → IsFF1DPeriodicQ (diagOpQ adj) p) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  classical
  have hscc_card_ge : ∀ (p : ℕ) (v : Fin d), 0 < p → HasPath adj p v v → sccPeriod adj v = p →
      p ≤ (Finset.univ.filter (fun x : Fin d => SameSCC adj x v)).card := by
    intro p v hp hpath hper
    rcases hpath with ⟨w, hw0, hwp, hwe⟩
    have hmem : ∀ i : Fin p, w ⟨i.val, by omega⟩ ∈ Finset.univ.filter (fun x : Fin d => SameSCC adj x v) := fun i => by
      have hi := i.isLt
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact ⟨p - i.val, by simpa [hwp] using hasPath_subpath hwe (i := ⟨i.val, by omega⟩) (j := ⟨p, by omega⟩) (by dsimp; omega)⟩
      · exact ⟨i.val, by simpa [hw0] using hasPath_subpath hwe (i := 0) (j := ⟨i.val, by omega⟩) (by dsimp; omega)⟩
    have hinj : Function.Injective (fun i : Fin p => w ⟨i.val, by omega⟩) := by
      have hlt_contra : ∀ i j : Fin p, i.val < j.val → w ⟨i.val, by omega⟩ = w ⟨j.val, by omega⟩ → False := by
        intro i j hlt hij
        have hi := i.isLt; have hj := j.isLt
        have hsub := hasPath_subpath hwe (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) (by dsimp; omega)
        rw [hij] at hsub
        have hscc_j : SameSCC adj (w ⟨j.val, by omega⟩) v := (Finset.mem_filter.mp (hmem j)).2
        have hper_j := sameSCC_hasReturn_and_period adj (sameSCC_symm hscc_j) ⟨p, hp, w, hw0, hwp, hwe⟩
        have hdvd := (sccPeriod_spec adj hper_j.1).2.1 (j.val - i.val) (by omega) hsub
        rw [hper_j.2, hper] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
      · exact hlt_contra i j hlt hij
      · exact hlt_contra j i hgt hij.symm
    calc p = (Finset.univ : Finset (Fin p)).card := by simp
      _ = (Finset.univ.image (fun i : Fin p => w ⟨i.val, by omega⟩)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter (fun x : Fin d => SameSCC adj x v)).card :=
          Finset.card_le_card (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hmem i)
  by_cases hper1 : ∃ u : Fin d, HasReturn adj u ∧ sccPeriod adj u = 1
  · -- **Case B**: Some vertex has period `1`.
    have hex_s : ∃ s : ℕ, 0 < s ∧ ∃ u : Fin d, sccPeriod adj u = 1 ∧ HasPath adj s u u := by
      rcases hper1 with ⟨u, ⟨L, hL, hp⟩, hp1⟩
      exact ⟨L, hL, u, hp1, hp⟩
    let s := Nat.find hex_s
    have hs_spec : 0 < s ∧ ∃ u : Fin d, sccPeriod adj u = 1 ∧ HasPath adj s u u := Nat.find_spec hex_s
    have hs_min : ∀ s' : ℕ, 0 < s' → (∃ u : Fin d, sccPeriod adj u = 1 ∧ HasPath adj s' u u) → s ≤ s' :=
      fun s' hs' hu' => Nat.find_min' hex_s ⟨hs', hu'⟩
    rcases hs_spec with ⟨hs_pos, u₀, hu₀_per1, hu₀_path⟩
    by_cases hs1 : s = 1
    · rw [hs1] at hu₀_path
      rcases hu₀_path with ⟨p, hp0, hp1, hpe⟩
      have hloop : adj u₀ u₀ = true := by
        have h := hpe ⟨0, by omega⟩
        change adj (p 0) (p ⟨1, by omega⟩) = true at h
        rwa [hp0, hp1] at h
      exact diag_periodic_all_of_selfLoop adj hloop
    · have hs2 : 2 ≤ s := by omega
      let C : Finset (Fin d) := Finset.univ.filter (fun x : Fin d => SameSCC adj x u₀)
      let n := C.card
      have hs_lt_n : s + 1 ≤ n := by
        rcases hu₀_path with ⟨p, hp0, hps, hpe⟩
        have hmemC : ∀ i : Fin s, p ⟨i.val, by omega⟩ ∈ C := fun i => by
          have hi := i.isLt
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact ⟨s - i.val, by simpa [hps] using hasPath_subpath hpe (i := ⟨i.val, by omega⟩) (j := ⟨s, by omega⟩) (by dsimp; omega)⟩
          · exact ⟨i.val, by simpa [hp0] using hasPath_subpath hpe (i := 0) (j := ⟨i.val, by omega⟩) (by dsimp; omega)⟩
        have hinj : Function.Injective (fun i : Fin s => p ⟨i.val, by omega⟩) := by
          have hlt_contra : ∀ i j : Fin s, i.val < j.val → p ⟨i.val, by omega⟩ = p ⟨j.val, by omega⟩ → False := by
            intro i j hlt hij
            have hi := i.isLt; have hj := j.isLt
            have hsub := hasPath_subpath hpe (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) (by dsimp; omega)
            rw [hij] at hsub
            have hscc_j : SameSCC adj (p ⟨j.val, by omega⟩) u₀ := (Finset.mem_filter.mp (hmemC j)).2
            have hper_j := sameSCC_hasReturn_and_period adj (sameSCC_symm hscc_j) ⟨s, hs_pos, p, hp0, hps, hpe⟩
            have hle := hs_min (j.val - i.val) (by omega) ⟨p ⟨j.val, by omega⟩, by rw [hper_j.2, hu₀_per1], hsub⟩
            omega
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
          · exact hlt_contra i j hlt hij
          · exact hlt_contra j i hgt hij.symm
        have hs_le_n : s ≤ n := by
          calc s = (Finset.univ : Finset (Fin s)).card := by simp
            _ = (Finset.univ.image (fun i : Fin s => p ⟨i.val, by omega⟩)).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ C.card := Finset.card_le_card (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hmemC i)
        by_contra hnot
        have hsn : n = s := by omega
        have hsurj : ∀ x ∈ C, ∃ i : Fin s, p ⟨i.val, by omega⟩ = x := by
          have himg_eq : Finset.univ.image (fun i : Fin s => p ⟨i.val, by omega⟩) = C :=
            Finset.eq_of_subset_of_card_le
              (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hmemC i)
              (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]; exact hsn.le)
          intro x hx; rw [← himg_eq] at hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        have hcycle_path : ∀ i j : Fin s, HasPath adj ((j.val + s - i.val) % s) (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩) := by
          intro i j
          by_cases hij : i.val ≤ j.val
          · have hmod : (j.val + s - i.val) % s = j.val - i.val := by
              have : j.val + s - i.val = (j.val - i.val) + s := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            exact hasPath_subpath hpe (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) hij
          · have hmod : (j.val + s - i.val) % s = (s - i.val) + j.val := by
              have : j.val + s - i.val = (s - i.val) + j.val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have hi := i.isLt; have hj := j.isLt
            have h1 := hasPath_subpath hpe (i := ⟨i.val, by omega⟩) (j := ⟨s, by omega⟩) (by dsimp; omega)
            have h2 := hasPath_subpath hpe (i := 0) (j := ⟨j.val, by omega⟩) (by dsimp; omega)
            have h1' : HasPath adj (s - i.val) (p ⟨i.val, by omega⟩) (p 0) := by
              have hp_eq : p ⟨s, by omega⟩ = p 0 := hps.trans hp0.symm
              simpa [hp_eq] using h1
            exact hasPath_add h1' (by simpa using h2)
        have hedge_succ : ∀ i j : Fin s, adj (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩) = true →
            j.val = (i.val + 1) % s := by
          intro i j hadj
          let k := (i.val + s - j.val) % s
          have hk_lt : k < s := Nat.mod_lt _ hs_pos
          have hret_i : HasPath adj (1 + k) (p ⟨i.val, by omega⟩) (p ⟨i.val, by omega⟩) :=
            hasPath_add (hasPath_one hadj) (hcycle_path j i)
          have hper_i := sameSCC_hasReturn_and_period adj (sameSCC_symm (Finset.mem_filter.mp (hmemC i)).2)
            ⟨s, hs_pos, p, hp0, hps, hpe⟩
          have hle := hs_min (1 + k) (by omega) ⟨p ⟨i.val, by omega⟩, by rw [hper_i.2, hu₀_per1], hret_i⟩
          have hkeq : k = s - 1 := by omega
          have hi := i.isLt; have hj := j.isLt
          by_cases hji : j.val ≤ i.val
          · have h1 : (i.val + s - j.val) % s = i.val - j.val := by
              have : i.val + s - j.val = (i.val - j.val) + s := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have : i.val - j.val = s - 1 := by rw [← h1]; exact hkeq
            have hi_last : i.val = s - 1 := by omega
            have hj0 : j.val = 0 := by omega
            rw [hj0, hi_last, Nat.sub_add_cancel hs_pos, Nat.mod_self]
          · have h1 : (i.val + s - j.val) % s = i.val + s - j.val := Nat.mod_eq_of_lt (by omega)
            have : i.val + s - j.val = s - 1 := by rw [← h1]; exact hkeq
            have hjeq : j.val = i.val + 1 := by omega
            rw [hjeq, Nat.mod_eq_of_lt (by omega)]
        have hdvd_s : ∀ L : ℕ, 0 < L → HasPath adj L u₀ u₀ → s ∣ L := by
          intro L hL ⟨q, hq0, hqL, hqe⟩
          have hq_C : ∀ t : Fin (L + 1), q t ∈ C := fun t => by
            have ht := t.isLt
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · exact ⟨L - t.val, by simpa [hqL] using hasPath_subpath hqe (i := t) (j := ⟨L, by omega⟩) (by dsimp; omega)⟩
            · exact ⟨t.val, by simpa [hq0] using hasPath_subpath hqe (i := 0) (j := t) (by dsimp; omega)⟩
          have hpos : ∀ t : ℕ, (ht : t ≤ L) → q ⟨t, by omega⟩ = p ⟨t % s, by have := Nat.mod_lt t hs_pos; omega⟩ := by
            intro t
            induction t with
            | zero => intro _; exact hq0.trans hp0.symm
            | succ t ih =>
              intro ht
              have hprev := ih (by omega)
              obtain ⟨j, hj⟩ := hsurj (q ⟨t + 1, by omega⟩) (hq_C ⟨t + 1, by omega⟩)
              have hadj : adj (p ⟨t % s, by have := Nat.mod_lt t hs_pos; omega⟩) (p ⟨j.val, by omega⟩) = true := by
                rw [← hprev, hj]; exact hqe ⟨t, by omega⟩
              have hjval := hedge_succ ⟨t % s, Nat.mod_lt t hs_pos⟩ j hadj
              have hmod : (t % s + 1) % s = (t + 1) % s := by
                have h1 : t % s + 1 ≡ t + 1 [MOD s] := (Nat.mod_modEq t s).add_right 1
                exact h1
              rw [← hj]; congr 1; apply Fin.ext; dsimp; rw [hjval, hmod]
          have hLpos := hpos L le_rfl
          have hLpos' : p 0 = p ⟨L % s, by have := Nat.mod_lt L hs_pos; omega⟩ :=
            hp0.trans (hqL.symm.trans hLpos)
          have h0_eq : (⟨0, hs_pos⟩ : Fin s) = ⟨L % s, Nat.mod_lt L hs_pos⟩ :=
            hinj (by simpa using hLpos')
          exact Nat.dvd_of_mod_eq_zero (congr_arg Fin.val h0_eq).symm
        have hsdvd1 := (sccPeriod_spec adj ⟨s, hs_pos, p, hp0, hps, hpe⟩).2.2.1 s hdvd_s
        rw [hu₀_per1] at hsdvd1
        have := Nat.le_of_dvd (by omega) hsdvd1; omega
      have hn_le_d : n ≤ d := by
        calc n = C.card := rfl
          _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ C
          _ = d := by simp
      have hcard_disj : n + primeSumLt s ≤ d := by
        let Pset : Finset ℕ := (Finset.range s).filter Nat.Prime
        have hex_vp : ∀ q ∈ Pset, ∃ v : Fin d, HasPath adj q v v ∧ sccPeriod adj v = q := fun q hq => by
          rw [Finset.mem_filter, Finset.mem_range] at hq
          rcases hq with ⟨hqs, hqp⟩
          have hqpos : 0 < q := hqp.pos
          have hff := hprimes q hqp (by omega)
          obtain ⟨w, hw⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj hqp.two_le).mp hff
          have hret_w : HasPath adj q (w ⟨0, hqpos⟩) (w ⟨0, hqpos⟩) :=
            (hasPath_iff_hasWalkAt hqpos).mpr ⟨hqpos, w, hw, rfl⟩
          have hper_dvd : sccPeriod adj (w ⟨0, hqpos⟩) ∣ q :=
            (sccPeriod_spec adj ⟨q, hqpos, hret_w⟩).2.1 q hqpos hret_w
          rcases (Nat.dvd_prime hqp).mp hper_dvd with h1 | hqeq
          · exfalso
            have hle := hs_min q hqpos ⟨w ⟨0, hqpos⟩, h1, hret_w⟩
            omega
          · exact ⟨w ⟨0, hqpos⟩, hret_w, hqeq⟩
        let Sq (q : ℕ) : Finset (Fin d) :=
          Finset.univ.filter (fun x : Fin d => HasReturn adj x ∧ sccPeriod adj x = q)
        have hSq_card : ∀ q ∈ Pset, q ≤ (Sq q).card := fun q hq => by
          obtain ⟨v, hv_path, hv_per⟩ := hex_vp q hq
          have hqpos : 0 < q := (Finset.mem_filter.mp hq).2.pos
          calc q ≤ (Finset.univ.filter (fun x : Fin d => SameSCC adj x v)).card :=
                hscc_card_ge q v hqpos hv_path hv_per
            _ ≤ (Sq q).card := Finset.card_le_card fun x hx => by
                rw [Finset.mem_filter] at hx ⊢
                have hpx := sameSCC_hasReturn_and_period adj (sameSCC_symm hx.2) ⟨q, hqpos, hv_path⟩
                exact ⟨Finset.mem_univ _, hpx.1, by rw [hpx.2, hv_per]⟩
        have hSq_disj : Set.PairwiseDisjoint (Pset : Set ℕ) Sq := by
          intro q₁ _ q₂ _ hne
          change Disjoint (Sq q₁) (Sq q₂)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_filter] at hx1 hx2
          exact hne (hx1.2.2.symm.trans hx2.2.2)
        have hC_disj : Disjoint C (Pset.biUnion Sq) := by
          rw [Finset.disjoint_left]
          intro x hxC hxU
          rw [Finset.mem_filter] at hxC
          rw [Finset.mem_biUnion] at hxU
          rcases hxU with ⟨q, hqP, hxq⟩
          rw [Finset.mem_filter] at hxq
          have hpx := sameSCC_hasReturn_and_period adj (sameSCC_symm hxC.2) ⟨s, hs_pos, hu₀_path⟩
          have hq1 : q = 1 := by rw [← hxq.2.2, hpx.2, hu₀_per1]
          have hq2 := (Finset.mem_filter.mp hqP).2.two_le
          omega
        have hle_univ : (C ∪ Pset.biUnion Sq).card ≤ d := by
          calc (C ∪ Pset.biUnion Sq).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
            _ = d := by simp
        rw [Finset.card_union_of_disjoint hC_disj, Finset.card_biUnion hSq_disj] at hle_univ
        have hsum_le : primeSumLt s ≤ ∑ q ∈ Pset, (Sq q).card := Finset.sum_le_sum hSq_card
        change C.card + primeSumLt s ≤ d; omega
      have hge_ff : ∀ L : ℕ, n * s - 1 ≤ L → HasPath adj L u₀ u₀ := by
        intro L hL
        have hns_pos : 5 ≤ n * s := by nlinarith
        by_cases hmod0 : L % s = 0
        · have hdiv : L = (L / s) * s := by
            have := Nat.div_add_mod L s; rw [hmod0, add_zero, mul_comm] at this; exact this.symm
          rw [hdiv]; exact hasPath_mul hu₀_path (L / s)
        · let r := L % s
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod0
          have hr_lt : r < s := Nat.mod_lt L hs_pos
          have hex_r : ∃ M : ℕ, 0 < M ∧ HasPath adj M u₀ u₀ ∧ M % s = r := by
            have hdiff1 := (sccPeriod_spec adj ⟨s, hs_pos, hu₀_path⟩).2.2.2
            rw [hu₀_per1] at hdiff1
            rcases hdiff1 with ⟨_, a, ha, ha1⟩
            rcases ha with rfl | hap
            · have h1 : HasPath adj 1 u₀ u₀ := by simpa using ha1
              have h2 := hasPath_mul h1 r
              rw [mul_one] at h2
              exact ⟨r, hr_pos, h2, Nat.mod_eq_of_lt hr_lt⟩
            · refine ⟨r * (a + 1) + ((s - 1) * r) * a,
                by have : 0 < r * (a + 1) := Nat.mul_pos hr_pos (by omega); omega,
                hasPath_add (hasPath_mul ha1 r) (hasPath_mul hap ((s - 1) * r)), ?_⟩
              have heq : r * (a + 1) + (s - 1) * r * a = (r * a) * s + r := by
                have hs1' : s - 1 + 1 = s := by omega
                calc r * (a + 1) + (s - 1) * r * a
                    = (r * a) * ((s - 1) + 1) + r := by ring
                  _ = (r * a) * s + r := by rw [hs1']
              rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          let Lr := Nat.find hex_r
          have hLr_spec : 0 < Lr ∧ HasPath adj Lr u₀ u₀ ∧ Lr % s = r := Nat.find_spec hex_r
          have hLr_min : ∀ M, 0 < M → HasPath adj M u₀ u₀ → M % s = r → Lr ≤ M :=
            fun M h1 h2 h3 => Nat.find_min' hex_r ⟨h1, h2, h3⟩
          have hLr_le : Lr ≤ n * s - 1 := by
            by_contra hgt
            have hns_le : n * s ≤ Lr := by omega
            rcases hLr_spec with ⟨hLr_pos, ⟨p, hp0, hpL, hpe⟩, hLr_mod⟩
            have hp_C : ∀ t : Fin (Lr + 1), p t ∈ C := fun t => by
              have ht := t.isLt
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · exact ⟨Lr - t.val, by simpa [hpL] using hasPath_subpath hpe (i := t) (j := ⟨Lr, by omega⟩) (by dsimp; omega)⟩
              · exact ⟨t.val, by simpa [hp0] using hasPath_subpath hpe (i := 0) (j := t) (by dsimp; omega)⟩
            let f : Fin (Lr + 1) → { x : Fin d // x ∈ C } × Fin s :=
              fun t => (⟨p t, hp_C t⟩, ⟨t.val % s, Nat.mod_lt t.val hs_pos⟩)
            have hcard_lt : Fintype.card ({ x : Fin d // x ∈ C } × Fin s) < Fintype.card (Fin (Lr + 1)) := by
              rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
              change n * s < Lr + 1; omega
            obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
            have hne' : t₁.val ≠ t₂.val := fun e => hne (Fin.ext e)
            wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
            · exact this t₂ t₁ hne.symm hfeq.symm (Ne.symm hne') (by omega)
            have hp_eq : p t₁ = p t₂ := congr_arg (fun z => z.1.val) hfeq
            have hmod_eq : t₁.val % s = t₂.val % s := congr_arg (fun z => z.2.val) hfeq
            have hnot_full : ¬ (t₁.val = 0 ∧ t₂.val = Lr) := by
              rintro ⟨h0, hL'⟩; rw [h0, hL', Nat.zero_mod, hLr_mod] at hmod_eq; omega
            have hshort_pos : 0 < t₁.val + (Lr - t₂.val) := by have := t₂.isLt; omega
            have hshort_lt : t₁.val + (Lr - t₂.val) < Lr := by have := t₂.isLt; omega
            have ht1 := t₁.isLt; have ht2 := t₂.isLt
            have hpath1 := hasPath_subpath hpe (i := 0) (j := t₁) (by dsimp; omega)
            have hpath2 := hasPath_subpath hpe (i := t₂) (j := ⟨Lr, by omega⟩) (by dsimp; omega)
            rw [hp0] at hpath1; rw [hpL, ← hp_eq] at hpath2
            have hshort_path : HasPath adj (t₁.val + (Lr - t₂.val)) u₀ u₀ :=
              hasPath_add (by simpa using hpath1) hpath2
            have hshort_mod : (t₁.val + (Lr - t₂.val)) % s = r := by
              have hdvd_diff : s ∣ (t₂.val - t₁.val) := by
                have h1 : t₁.val ≡ t₂.val [MOD s] := hmod_eq
                exact (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp h1
              rcases hdvd_diff with ⟨k, hk⟩
              have heqL : Lr = (t₁.val + (Lr - t₂.val)) + s * k := by omega
              have h1 : ((t₁.val + (Lr - t₂.val)) + s * k) % s = r := by rw [← heqL]; exact hLr_mod
              rwa [Nat.add_mul_mod_self_left] at h1
            have := hLr_min _ hshort_pos hshort_path hshort_mod; omega
          have hdvd_diff : s ∣ (L - Lr) := by
            have h1 : Lr ≡ L [MOD s] := by change Lr % s = L % s; exact hLr_spec.2.2
            exact (Nat.modEq_iff_dvd' (by omega)).mp h1
          rcases hdvd_diff with ⟨k, hk⟩
          have hLeq : L = Lr + k * s := by rw [mul_comm]; omega
          rw [hLeq]
          exact hasPath_add hLr_spec.2.1 (hasPath_mul hu₀_path k)
      intro L hL2
      by_cases hbig : n * s - 1 ≤ L
      · exact hasWalkAt_imp_ff hL2 ((hasPath_iff_hasWalkAt (by omega)).mp (hge_ff L hbig))
      · have hprime_le : L.minFac ≤ B := by
          have hmf_le : L.minFac ≤ L := Nat.minFac_le (by omega)
          have hB_s := hB s hs2 (by omega)
          have hmul : n * s ≤ s * (d - primeSumLt s) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left s (by omega)
          omega
        exact diag_1d_periodic_dvd_mono adj (Nat.minFac_prime (by omega)).two_le (by omega)
          (Nat.minFac_dvd L) (hprimes L.minFac (Nat.minFac_prime (by omega)) hprime_le)
  · -- **Case A**: No vertex has period `1` → disjoint prime SCCs for ALL primes `p ≤ d` contradict `sum_primes_le_gt`!
    exfalso
    push Not at hper1
    let Pset : Finset ℕ := (Finset.range (d + 1)).filter Nat.Prime
    let Sq (q : ℕ) : Finset (Fin d) :=
      Finset.univ.filter (fun x : Fin d => HasReturn adj x ∧ sccPeriod adj x = q)
    have hSq_card : ∀ q ∈ Pset, q ≤ (Sq q).card := fun q hq => by
      rw [Finset.mem_filter, Finset.mem_range] at hq
      rcases hq with ⟨hqd, hqp⟩
      have hqpos : 0 < q := hqp.pos
      have hff := hprimes q hqp (by omega)
      obtain ⟨w, hw⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj hqp.two_le).mp hff
      have hret_w : HasPath adj q (w ⟨0, hqpos⟩) (w ⟨0, hqpos⟩) :=
        (hasPath_iff_hasWalkAt hqpos).mpr ⟨hqpos, w, hw, rfl⟩
      have hper_dvd : sccPeriod adj (w ⟨0, hqpos⟩) ∣ q :=
        (sccPeriod_spec adj ⟨q, hqpos, hret_w⟩).2.1 q hqpos hret_w
      rcases (Nat.dvd_prime hqp).mp hper_dvd with h1 | hqeq
      · exact absurd h1 (hper1 (w ⟨0, hqpos⟩) ⟨q, hqpos, hret_w⟩)
      · calc q ≤ (Finset.univ.filter (fun x : Fin d => SameSCC adj x (w ⟨0, hqpos⟩))).card :=
              hscc_card_ge q (w ⟨0, hqpos⟩) hqpos hret_w hqeq
          _ ≤ (Sq q).card := Finset.card_le_card fun x hx => by
              rw [Finset.mem_filter] at hx ⊢
              have hpx := sameSCC_hasReturn_and_period adj (sameSCC_symm hx.2) ⟨q, hqpos, hret_w⟩
              exact ⟨Finset.mem_univ _, hpx.1, by rw [hpx.2, hqeq]⟩
    have hSq_disj : Set.PairwiseDisjoint (Pset : Set ℕ) Sq := by
      intro q₁ _ q₂ _ hne
      change Disjoint (Sq q₁) (Sq q₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.2.symm.trans hx2.2.2)
    have hle_d : primeSumLt (d + 1) ≤ d := by
      calc primeSumLt (d + 1) ≤ ∑ q ∈ Pset, (Sq q).card := Finset.sum_le_sum hSq_card
        _ = (Pset.biUnion Sq).card := (Finset.card_biUnion hSq_disj).symm
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
        _ = d := by simp
    have hgt := sum_primes_le_gt d hd
    omega

/-- **Universal Closed-Form Classical Diagonal 1D Periodic Upper Bound (`≤ max 3 (d² - d - 1)`, ALL `d ≥ 2`)**:
    For EVERY local dimension `d ≥ 2` and EVERY classical diagonal interaction `h = diagOpQ adj`,
    periodic frustration-freeness at all primes `p ≤ max 3 (d * d - d - 1)` implies periodic
    frustration-freeness on **EVERY** ring `L ≥ 2`! -/
theorem diag_1d_periodic_cutoff_quad_upper {d : ℕ} (hd : 2 ≤ d)
    (adj : Fin d → Fin d → Bool)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ≤ max 3 (d * d - d - 1) → IsFF1DPeriodicQ (diagOpQ adj) p) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  by_cases hd2 : d = 2
  · subst hd2
    have h3 : IsFF1DPeriodicQ (diagOpQ adj) 3 := hprimes 3 (by decide) (by decide)
    obtain ⟨w, hw⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by decide)).mp h3
    have hloop : ∃ x : Fin 2, adj x x = true := by
      have h01 : adj (w 0) (w 1) = true := by simpa using hw 0
      have h12 : adj (w 1) (w 2) = true := by simpa using hw 1
      have h20 : adj (w 2) (w 0) = true := by simpa using hw 2
      by_cases e01 : w 0 = w 1
      · exact ⟨w 1, by rwa [e01] at h01⟩
      · by_cases e12 : w 1 = w 2
        · exact ⟨w 2, by rwa [e12] at h12⟩
        · have e20 : w 2 = w 0 := by
            have : (w 0).val < 2 := (w 0).isLt
            have : (w 1).val < 2 := (w 1).isLt
            have : (w 2).val < 2 := (w 2).isLt
            have : (w 0).val ≠ (w 1).val := fun e => e01 (Fin.ext e)
            have : (w 1).val ≠ (w 2).val := fun e => e12 (Fin.ext e)
            exact Fin.ext (by omega)
          exact ⟨w 0, by rwa [e20] at h20⟩
    rcases hloop with ⟨x, hx⟩
    exact diag_periodic_all_of_selfLoop adj hx
  · refine diag_1d_periodic_cutoff_subquad_upper (by omega) ?_ ?_ adj hprimes
    · have hd3 : 3 ≤ d := by omega
      have h1 : d ≤ d * d - d - 1 := by
        have : 2 * d + 1 ≤ d * d := by nlinarith
        omega
      exact le_trans h1 (le_max_right _ _)
    · intro s hs2 hsum
      have hs_le : s ≤ d - 1 := by omega
      have hdiff_le : d - primeSumLt s ≤ d := Nat.sub_le d _
      have hmul : s * (d - primeSumLt s) ≤ (d - 1) * d := Nat.mul_le_mul hs_le hdiff_le
      have hmul_eq : (d - 1) * d = d * d - d := by rw [Nat.sub_mul, one_mul]
      have hle : s * (d - primeSumLt s) - 1 ≤ d * d - d - 1 := by omega
      exact le_trans hle (le_max_right _ _)

end PU2
