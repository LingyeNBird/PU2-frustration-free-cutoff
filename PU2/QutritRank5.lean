module

public import PU2.UniversalDim2
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


/-!
# PU2.QutritRank5: Decoupled Zariski Plateau, Universal Common-Kernel Reductions & Rank-5 Branch Closures

Advances the theory of frustration-freeness cutoffs for arbitrary `d ≥ 1` and qutrit rank `r = 5`
(`dim K = 4`), formalizing five universal (all-`d`) theorems and a unified qutrit rank-5 Branch-3
closure (zero `sorry`, zero `native_decide`, standard Lean logic only):

1. **Decoupled Zariski-Open Two-Step Plateau (`zariski_two_step_plateau`, `zariski_two_step_plateau_right`)**
   (ALL `d ≥ 1`, ALL `L ≥ 2`):
   Over the infinite field `ℂ`, existence of `z₁` with `algMulL (L - 1) z₁` surjective and
   existence of `z₂` with `algMulL L z₂` injective automatically imply existence of a SINGLE
   common `z = (1 - t) • z₁ + t • z₂` that is simultaneously surjective at `L - 1` and injective
   at `L`, yielding a globally nonzero TI-MPS and `∀ M, IsFF1DOpenQ h M`!
   *(Exhaustively over all `[9, 5]_2 = 3,309,747` qutrit rank-5 subspaces over `𝔽₂`, this single
   theorem already covers `52,752 / 52,752 = 100%` of Branch 3 `g_3 = 3, g_4 ≥ 3`!)*
2. **Universal Asymmetric Common-Kernel Sub-Kernel Reduction (`ckL3_and_injR3_imp_ff`,
   `injL3_and_ckR3_imp_ff`)** (ALL `d ≥ 1`):
   Under `IsFF1DOpenQ h 5`, if left 1-site contractions of `G_4` land in a `≤ 2`-dimensional
   subspace `W_L ≤ G_3` AND some `algMulR 3 z` is injective (or symmetrically on the right),
   then contracting `W_L` by `z` cuts out a `≤ 2`-dimensional sub-kernel `S_z ≤ opKerQ h` that is
   still FF at `L = 4`, giving `∀ M, IsFF1DOpenQ h M` via `cutoff_1d_open_dimK_le_two`!
3. **Universal Two-Sided Dim-2 Intersection Product-State Theorem
   (`two_sided_dim2_intersection_imp_prodState`)** (ALL `d ≥ 1`, ALL `L ≥ 3`):
   If `dim G_L = 3`, `3 ≤ dim G_{L+1}`, and BOTH left and right 1-site contractions of `G_{L+1}`
   land in `≤ 2`-dimensional subspaces `W_L, W_R ≤ G_L`, then `∃ u ≠ 0, u ⊗ u ∈ opKerQ h` (hence
   `∀ M, IsFF1DOpenQ h M`)!
4. **Universal Period-2 Product-State & Qubit-Subspace Theorems** (`period2_prodState_imp_ff`,
   `qubit_subspace_dimK_ge_three_imp_prodState`, ALL `d ≥ 1` / `d ≥ 2`).
5. **Unified Qutrit Rank-5 (`dim K = 4`), `g_3 = 3, g_4 = 3` Non-`so₃` Closure
   (`qutrit_dimK_four_g3_three_non_so3_ff`)**:
   Closes ALL four `(inj/ck) × (inj/ck)` branches of `(dim K = 4, g_3 = 3, g_4 = 3)` in a single
   theorem!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Decoupled Zariski-Open Two-Step Plateau (ALL `d ≥ 1`, ALL `L ≥ 2`) -/

/-- Right-multiplication operator viewed as a linear family `Qudit d →ₗ[ℂ] (A_L →ₗ[ℂ] A_{L+1})`. -/
def algMulRLin {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) :
    Qudit d →ₗ[ℂ] (QuadAlg R L →ₗ[ℂ] QuadAlg R (L + 1)) where
  toFun y := algMulR R L y
  map_add' y₁ y₂ := by
    apply LinearMap.ext; intro u
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    change Submodule.mkQ (QuadIdeal R (L + 1)) (mulRQ (y₁ + y₂) φ) =
      Submodule.mkQ (QuadIdeal R (L + 1)) (mulRQ y₁ φ) +
      Submodule.mkQ (QuadIdeal R (L + 1)) (mulRQ y₂ φ)
    rw [← map_add]
    congr 1; ext s; simp [mulRQ, mul_add]
  map_smul' c y := by
    apply LinearMap.ext; intro u
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    change Submodule.mkQ (QuadIdeal R (L + 1)) (mulRQ (c • y) φ) =
      c • Submodule.mkQ (QuadIdeal R (L + 1)) (mulRQ y φ)
    rw [← map_smul]
    congr 1; ext s; simp [mulRQ]; ring

/-- Over the infinite field `ℂ`, two non-empty Zariski-open conditions (surjectivity of `F z`
    and injectivity of `G z`) for linear families `F : Qudit d →ₗ[ℂ] (U →ₗ[ℂ] V)` and
    `G : Qudit d →ₗ[ℂ] (V →ₗ[ℂ] W)` ALWAYS share a common witness `z : Qudit d`! -/
theorem exists_common_surj_inj {d : ℕ} {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (F : Qudit d →ₗ[ℂ] (U →ₗ[ℂ] V))
    (G : Qudit d →ₗ[ℂ] (V →ₗ[ℂ] W))
    {z₁ z₂ : Qudit d}
    (hz₁ : Function.Surjective (F z₁))
    (hz₂ : Function.Injective (G z₂)) :
    ∃ z : Qudit d, Function.Surjective (F z) ∧ Function.Injective (G z) := by
  classical
  let q := Module.finrank ℂ V
  let bV : Module.Basis (Fin q) ℂ V := Module.finBasis ℂ V
  -- Construct a right inverse `S : V →ₗ[ℂ] U` of `F z₁`.
  let preU : Fin q → U := fun i => Classical.choose (hz₁ (bV i))
  have hpreU : ∀ i : Fin q, F z₁ (preU i) = bV i := fun i => Classical.choose_spec (hz₁ (bV i))
  let S : V →ₗ[ℂ] U := bV.constr ℂ preU
  have hFS : (F z₁).comp S = LinearMap.id := by
    apply bV.ext; intro i
    simp [S, hpreU]
  -- Construct a left inverse `R : W →ₗ[ℂ] V` of `G z₂`.
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (LinearMap.range (G z₂))
  let eG : V ≃ₗ[ℂ] LinearMap.range (G z₂) := LinearEquiv.ofInjective (G z₂) hz₂
  let R : W →ₗ[ℂ] V :=
    eG.symm.toLinearMap ∘ₗ LinearMap.fst ℂ (LinearMap.range (G z₂)) W' ∘ₗ
      (Submodule.prodEquivOfIsCompl (LinearMap.range (G z₂)) W' hW').symm.toLinearMap
  have hRG : R.comp (G z₂) = LinearMap.id := by
    apply LinearMap.ext; intro v
    have hmem : G z₂ v ∈ LinearMap.range (G z₂) := ⟨v, rfl⟩
    have hprod : (Submodule.prodEquivOfIsCompl (LinearMap.range (G z₂)) W' hW').symm (G z₂ v) =
        (⟨G z₂ v, hmem⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl (LinearMap.range (G z₂)) W' hW').injective
      rw [LinearEquiv.apply_symm_apply]
      symm; change G z₂ v + (0 : W) = G z₂ v; exact add_zero _
    change eG.symm ((LinearMap.fst ℂ _ W') ((Submodule.prodEquivOfIsCompl _ W' hW').symm (G z₂ v))) = v
    rw [hprod, LinearMap.fst_apply]
    exact eG.symm_apply_apply v
  -- Represent endomorphisms along the affine line `z(t) = (1 - t) • z₁ + t • z₂` as matrices over `ℂ[X]`.
  let A₁ : Matrix (Fin q) (Fin q) ℂ := LinearMap.toMatrix bV bV ((F z₁).comp S)
  let B₁ : Matrix (Fin q) (Fin q) ℂ := LinearMap.toMatrix bV bV ((F z₂).comp S)
  let A₂ : Matrix (Fin q) (Fin q) ℂ := LinearMap.toMatrix bV bV (R.comp (G z₁))
  let B₂ : Matrix (Fin q) (Fin q) ℂ := LinearMap.toMatrix bV bV (R.comp (G z₂))
  let M₁ : Matrix (Fin q) (Fin q) (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C (A₁ i j) + Polynomial.X * Polynomial.C (B₁ i j - A₁ i j)
  let M₂ : Matrix (Fin q) (Fin q) (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C (A₂ i j) + Polynomial.X * Polynomial.C (B₂ i j - A₂ i j)
  let P₁ : Polynomial ℂ := M₁.det
  let P₂ : Polynomial ℂ := M₂.det
  have hM₁_eval : ∀ t : ℂ,
      M₁.map (Polynomial.evalRingHom t) =
        LinearMap.toMatrix bV bV ((F ((1 - t) • z₁ + t • z₂)).comp S) := by
    intro t
    have hlin : (F ((1 - t) • z₁ + t • z₂)).comp S =
        (1 - t) • ((F z₁).comp S) + t • ((F z₂).comp S) := by
      apply LinearMap.ext; intro v
      simp [map_add, map_smul]
    rw [hlin, map_add, map_smul, map_smul]
    ext i j
    simp only [M₁, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A₁, B₁]
    ring
  have hM₂_eval : ∀ t : ℂ,
      M₂.map (Polynomial.evalRingHom t) =
        LinearMap.toMatrix bV bV (R.comp (G ((1 - t) • z₁ + t • z₂))) := by
    intro t
    have hlin : R.comp (G ((1 - t) • z₁ + t • z₂)) =
        (1 - t) • (R.comp (G z₁)) + t • (R.comp (G z₂)) := by
      apply LinearMap.ext; intro v
      simp [map_add, map_smul]
    rw [hlin, map_add, map_smul, map_smul]
    ext i j
    simp only [M₂, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A₂, B₂]
    ring
  have hP₁_eval : ∀ t : ℂ,
      P₁.eval t = (LinearMap.toMatrix bV bV ((F ((1 - t) • z₁ + t • z₂)).comp S)).det := by
    intro t
    change (Polynomial.evalRingHom t) M₁.det = _
    rw [RingHom.map_det]
    change (M₁.map (Polynomial.evalRingHom t)).det = _
    rw [hM₁_eval t]
  have hP₂_eval : ∀ t : ℂ,
      P₂.eval t = (LinearMap.toMatrix bV bV (R.comp (G ((1 - t) • z₁ + t • z₂)))).det := by
    intro t
    change (Polynomial.evalRingHom t) M₂.det = _
    rw [RingHom.map_det]
    change (M₂.map (Polynomial.evalRingHom t)).det = _
    rw [hM₂_eval t]
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have h1 := hP₁_eval 0
    rw [h0, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero, hFS,
      LinearMap.toMatrix_id, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    have h1 := hP₂_eval 1
    rw [h0, Polynomial.eval_zero, sub_self, zero_smul, one_smul, zero_add, hRG,
      LinearMap.toMatrix_id, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hP_ne : P₁ * P₂ ≠ 0 := mul_ne_zero hP₁_ne hP₂_ne
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (P₁ * P₂).roots.toFinset
  have heval_ne : (P₁ * P₂).eval t₀ ≠ 0 := by
    intro h0
    apply ht₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact h0
  rw [Polynomial.eval_mul] at heval_ne
  have hdet1 : (LinearMap.toMatrix bV bV ((F ((1 - t₀) • z₁ + t₀ • z₂)).comp S)).det ≠ 0 := by
    rw [← hP₁_eval t₀]; exact left_ne_zero_of_mul heval_ne
  have hdet2 : (LinearMap.toMatrix bV bV (R.comp (G ((1 - t₀) • z₁ + t₀ • z₂)))).det ≠ 0 := by
    rw [← hP₂_eval t₀]; exact right_ne_zero_of_mul heval_ne
  refine ⟨(1 - t₀) • z₁ + t₀ • z₂, ?_, ?_⟩
  · -- Nonzero determinant of `(F z) ∘ S` implies `(F z) ∘ S` is surjective, hence `F z` is surjective!
    have hunit : IsUnit (LinearMap.toMatrix bV bV ((F ((1 - t₀) • z₁ + t₀ • z₂)).comp S)).det :=
      isUnit_iff_ne_zero.mpr hdet1
    let Minv := (LinearMap.toMatrix bV bV ((F ((1 - t₀) • z₁ + t₀ • z₂)).comp S))⁻¹
    have hmul : LinearMap.toMatrix bV bV ((F ((1 - t₀) • z₁ + t₀ • z₂)).comp S) * Minv = 1 :=
      Matrix.mul_nonsing_inv _ hunit
    let Tinv : V →ₗ[ℂ] V := Matrix.toLin bV bV Minv
    intro v
    refine ⟨S (Tinv v), ?_⟩
    have hcomp : ((F ((1 - t₀) • z₁ + t₀ • z₂)).comp S).comp Tinv = LinearMap.id := by
      apply (LinearMap.toMatrix bV bV).injective
      rw [LinearMap.toMatrix_comp bV bV bV, LinearMap.toMatrix_id]
      simpa [Tinv] using hmul
    have h1 := LinearMap.congr_fun hcomp v
    simpa [LinearMap.comp_apply] using h1
  · -- Nonzero determinant of `R ∘ (G z)` implies `R ∘ (G z)` is injective, hence `G z` is injective!
    have hunit : IsUnit (LinearMap.toMatrix bV bV (R.comp (G ((1 - t₀) • z₁ + t₀ • z₂)))).det :=
      isUnit_iff_ne_zero.mpr hdet2
    let Minv := (LinearMap.toMatrix bV bV (R.comp (G ((1 - t₀) • z₁ + t₀ • z₂))))⁻¹
    have hmul : Minv * LinearMap.toMatrix bV bV (R.comp (G ((1 - t₀) • z₁ + t₀ • z₂))) = 1 :=
      Matrix.nonsing_inv_mul _ hunit
    let Tinv : V →ₗ[ℂ] V := Matrix.toLin bV bV Minv
    have hcomp : Tinv.comp (R.comp (G ((1 - t₀) • z₁ + t₀ • z₂))) = LinearMap.id := by
      apply (LinearMap.toMatrix bV bV).injective
      rw [LinearMap.toMatrix_comp bV bV bV, LinearMap.toMatrix_id]
      simpa [Tinv] using hmul
    intro v₁ v₂ heq
    have h1 := LinearMap.congr_fun hcomp v₁
    have h2 := LinearMap.congr_fun hcomp v₂
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, heq]

/-- **Decoupled Zariski-Open Two-Step Plateau (Left, ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    If `0 < dim G_L(h)`, SOME `z₁` makes `algMulL (L - 1) z₁` surjective, and SOME `z₂` makes
    `algMulL L z₂` injective (automatically implying `dim G_L ≤ dim G_{L+1}`), then `h` admits a
    globally nonzero TI-MPS ground state and `∀ M, IsFF1DOpenQ h M`! -/
theorem zariski_two_step_plateau {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L))
    (hsurj : ∃ z₁ : Qudit d, Function.Surjective (algMulL (rowSpaceQ h) (L - 1) z₁))
    (hinj : ∃ z₂ : Qudit d, Function.Injective (algMulL (rowSpaceQ h) L z₂)) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  rcases hsurj with ⟨z₁, hz₁⟩
  rcases hinj with ⟨z₂, hz₂⟩
  have hplat : Module.finrank ℂ (GroundSpace1DOpenQ h (k + 2)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) := by
    rw [finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact LinearMap.finrank_le_finrank_of_injective hz₂
  obtain ⟨z, hz_surj, _⟩ := exists_common_surj_inj
    (algMulLLin (rowSpaceQ h) (k + 1)) (algMulLLin (rowSpaceQ h) (k + 2)) hz₁ hz₂
  exact two_step_twisted_assoc_plateau (L := k + 2) (by omega) h hpos z hz_surj hplat

/-- **Decoupled Zariski-Open Two-Step Plateau (Right, ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    Right-handed mirror of `zariski_two_step_plateau`. -/
theorem zariski_two_step_plateau_right {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L))
    (hsurj : ∃ z₁ : Qudit d, Function.Surjective (algMulR (rowSpaceQ h) (L - 1) z₁))
    (hinj : ∃ z₂ : Qudit d, Function.Injective (algMulR (rowSpaceQ h) L z₂)) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  rcases hsurj with ⟨z₁, hz₁⟩
  rcases hinj with ⟨z₂, hz₂⟩
  have hplat : Module.finrank ℂ (GroundSpace1DOpenQ h (k + 2)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) := by
    rw [finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact LinearMap.finrank_le_finrank_of_injective hz₂
  obtain ⟨z, hz_surj, _⟩ := exists_common_surj_inj
    (algMulRLin (rowSpaceQ h) (k + 1)) (algMulRLin (rowSpaceQ h) (k + 2)) hz₁ hz₂
  exact two_step_twisted_assoc_plateau_right (L := k + 2) (by omega) h hpos z hz_surj hplat

/-! ### Part 2: Universal Asymmetric Common-Kernel Reduction (ALL `d ≥ 1`) -/

private lemma contractLast_mem_gs {d L : ℕ} {h : TwoQuditOp d}
    {Ψ : QState d (Fin (L + 1))} (hΨ : Ψ ∈ GroundSpace1DOpenQ h (L + 1)) (z : Qudit d) :
    (fun s : Fin L → Fin d => ∑ c : Fin d, z c * Ψ (Fin.snoc s c)) ∈ GroundSpace1DOpenQ h L := by
  have heq : (fun s : Fin L → Fin d => ∑ c : Fin d, z c * Ψ (Fin.snoc s c)) =
      ∑ c : Fin d, z c • (fun s : Fin L → Fin d => Ψ (Fin.snoc s c)) := by
    ext s; simp [Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (snoc_mem_groundSpace1DOpenQ hΨ c)

private lemma contractFirst_mem_gs {d L : ℕ} {h : TwoQuditOp d}
    {Ψ : QState d (Fin (L + 1))} (hΨ : Ψ ∈ GroundSpace1DOpenQ h (L + 1)) (z : Qudit d) :
    (fun s : Fin L → Fin d => ∑ a : Fin d, z a * Ψ (Fin.cons a s)) ∈ GroundSpace1DOpenQ h L := by
  have heq : (fun s : Fin L → Fin d => ∑ a : Fin d, z a * Ψ (Fin.cons a s)) =
      ∑ a : Fin d, z a • (fun s : Fin L → Fin d => Ψ (Fin.cons a s)) := by
    ext s; simp [Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (cons_mem_groundSpace1DOpenQ hΨ a)

/-- Duality: injectivity of `algMulR R L z : A_L → A_{L+1}` implies surjectivity of last-site
    contraction `Ψ ↦ ∑ c, z c * Ψ (snoc - c)` from `G_{L+1}(h)` onto `G_L(h)`! -/
lemma contractLast_surjective_of_algMulR_inj {d L : ℕ} (h : TwoQuditOp d) {z : Qudit d}
    (hinj : Function.Injective (algMulR (rowSpaceQ h) L z)) :
    ∀ Φ ∈ GroundSpace1DOpenQ h L, ∃ Ψ ∈ GroundSpace1DOpenQ h (L + 1),
      ∀ s : Fin L → Fin d, ∑ c : Fin d, z c * Ψ (Fin.snoc s c) = Φ s := by
  classical
  let R := rowSpaceQ h
  let cLast : GroundSpace1DOpenQ h (L + 1) →ₗ[ℂ] QState d (Fin L) :=
    { toFun := fun Ψ s => ∑ c : Fin d, z c * Ψ.val (Fin.snoc s c)
      map_add' := fun Ψ₁ Ψ₂ => by
        ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun α Ψ => by
        ext s; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring }
  have hRange_le : LinearMap.range cLast ≤ GroundSpace1DOpenQ h L := by
    rintro _ ⟨Ψ, rfl⟩; exact contractLast_mem_gs Ψ.2 z
  -- Show `LinearMap.range cLast = GroundSpace1DOpenQ h L`; otherwise finrank pigeonhole yields a
  -- nonzero `u ∈ QuadAlg R L` annihilated by `algMulR R L z`!
  have hsurj : LinearMap.range cLast = GroundSpace1DOpenQ h L := by
    by_contra hne
    have hlt : Module.finrank ℂ (LinearMap.range cLast) <
        Module.finrank ℂ (GroundSpace1DOpenQ h L) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hRange_le hne)
    let r := Module.finrank ℂ (LinearMap.range cLast)
    let bS : Module.Basis (Fin r) ℂ (LinearMap.range cLast) :=
      Module.finBasisOfFinrankEq ℂ (LinearMap.range cLast) rfl
    let evalDual : QuadAlg R L →ₗ[ℂ] (Fin r → ℂ) :=
      Submodule.liftQ (QuadIdeal R L)
        { toFun := fun v i => v ⬝ᵥ (bS i).val
          map_add' := fun v₁ v₂ => by ext i; simp [add_dotProduct]
          map_smul' := fun α v => by ext i; simp [smul_dotProduct] }
        (by
          intro v hv; ext i
          exact dotProduct_eq_zero_of_mem_quadIdeal h hv (hRange_le (bS i).2))
    have hdimA : Module.finrank ℂ (QuadAlg R L) = Module.finrank ℂ (GroundSpace1DOpenQ h L) :=
      (finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h L).symm
    have hdimDual : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalDual) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalDual
      have hle : Module.finrank ℂ (LinearMap.range evalDual) ≤ r :=
        (Submodule.finrank_le (LinearMap.range evalDual)).trans_eq hdimDual
      omega
    have hker_ne : LinearMap.ker evalDual ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hker_pos; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    have hv_zero_bS : ∀ i : Fin r, v ⬝ᵥ (bS i).val = 0 := fun i => by
      have hm : evalDual (Submodule.mkQ (QuadIdeal R L) v) = 0 := hu_mem
      exact congr_fun hm i
    have hmul_mem : mulRQ z v ∈ QuadIdeal R (L + 1) := by
      by_contra hnm
      obtain ⟨Ψ, hΨ, hdot_ne⟩ := exists_groundState_dot_ne_zero h hnm
      apply hdot_ne
      have hpair : mulRQ z v ⬝ᵥ Ψ = v ⬝ᵥ cLast ⟨Ψ, hΨ⟩ := by
        simp only [dotProduct, mulRQ, cLast, LinearMap.coe_mk, AddHom.coe_mk]
        let e : (Fin (L + 1) → Fin d) ≃ (Fin L → Fin d) × Fin d :=
          { toFun := fun s => (Fin.init s, s (Fin.last L))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun s => Fin.snoc_init_self s
            right_inv := fun p => by ext <;> simp }
        rw [Fintype.sum_equiv e _ (fun p => v p.1 * z p.2 * Ψ (Fin.snoc p.1 p.2)) (fun s => by
          simp [e, Fin.snoc_init_self])]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hpair]
      let y : LinearMap.range cLast := ⟨cLast ⟨Ψ, hΨ⟩, ⟨⟨Ψ, hΨ⟩, rfl⟩⟩
      have hrep := (bS.sum_repr y).symm
      have hcoe : cLast ⟨Ψ, hΨ⟩ = ∑ i : Fin r, bS.repr y i • (bS i).val := by
        have h1 : y.val = (∑ i : Fin r, bS.repr y i • bS i : LinearMap.range cLast).val :=
          congr_arg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        exact h1
      rw [hcoe, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, smul_eq_mul, hv_zero_bS i, mul_zero]
    have halg0 : algMulR R L z (Submodule.mkQ (QuadIdeal R L) v) = 0 := by
      rw [algMulR_mkQ]; exact (Submodule.Quotient.mk_eq_zero _).mpr hmul_mem
    exact hu_ne (hinj (by rw [halg0, map_zero]))
  intro Φ hΦ
  have hmem : Φ ∈ LinearMap.range cLast := by rw [hsurj]; exact hΦ
  rcases hmem with ⟨⟨Ψ, hΨ⟩, hEq⟩
  exact ⟨Ψ, hΨ, fun s => congr_fun hEq s⟩

/-- Duality: injectivity of `algMulL R L z : A_L → A_{L+1}` implies surjectivity of first-site
    contraction `Ψ ↦ ∑ a, z a * Ψ (cons a -)` from `G_{L+1}(h)` onto `G_L(h)`! -/
lemma contractFirst_surjective_of_algMulL_inj {d L : ℕ} (h : TwoQuditOp d) {z : Qudit d}
    (hinj : Function.Injective (algMulL (rowSpaceQ h) L z)) :
    ∀ Φ ∈ GroundSpace1DOpenQ h L, ∃ Ψ ∈ GroundSpace1DOpenQ h (L + 1),
      ∀ s : Fin L → Fin d, ∑ a : Fin d, z a * Ψ (Fin.cons a s) = Φ s := by
  classical
  let R := rowSpaceQ h
  let cFirst : GroundSpace1DOpenQ h (L + 1) →ₗ[ℂ] QState d (Fin L) :=
    { toFun := fun Ψ s => ∑ a : Fin d, z a * Ψ.val (Fin.cons a s)
      map_add' := fun Ψ₁ Ψ₂ => by
        ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun α Ψ => by
        ext s; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
  have hRange_le : LinearMap.range cFirst ≤ GroundSpace1DOpenQ h L := by
    rintro _ ⟨Ψ, rfl⟩; exact contractFirst_mem_gs Ψ.2 z
  have hsurj : LinearMap.range cFirst = GroundSpace1DOpenQ h L := by
    by_contra hne
    have hlt : Module.finrank ℂ (LinearMap.range cFirst) <
        Module.finrank ℂ (GroundSpace1DOpenQ h L) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hRange_le hne)
    let r := Module.finrank ℂ (LinearMap.range cFirst)
    let bS : Module.Basis (Fin r) ℂ (LinearMap.range cFirst) :=
      Module.finBasisOfFinrankEq ℂ (LinearMap.range cFirst) rfl
    let evalDual : QuadAlg R L →ₗ[ℂ] (Fin r → ℂ) :=
      Submodule.liftQ (QuadIdeal R L)
        { toFun := fun v i => v ⬝ᵥ (bS i).val
          map_add' := fun v₁ v₂ => by ext i; simp [add_dotProduct]
          map_smul' := fun α v => by ext i; simp [smul_dotProduct] }
        (by
          intro v hv; ext i
          exact dotProduct_eq_zero_of_mem_quadIdeal h hv (hRange_le (bS i).2))
    have hdimA : Module.finrank ℂ (QuadAlg R L) = Module.finrank ℂ (GroundSpace1DOpenQ h L) :=
      (finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h L).symm
    have hdimDual : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalDual) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalDual
      have hle : Module.finrank ℂ (LinearMap.range evalDual) ≤ r :=
        (Submodule.finrank_le (LinearMap.range evalDual)).trans_eq hdimDual
      omega
    have hker_ne : LinearMap.ker evalDual ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hker_pos; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    have hv_zero_bS : ∀ i : Fin r, v ⬝ᵥ (bS i).val = 0 := fun i => by
      have hm : evalDual (Submodule.mkQ (QuadIdeal R L) v) = 0 := hu_mem
      exact congr_fun hm i
    have hmul_mem : mulLQ z v ∈ QuadIdeal R (L + 1) := by
      by_contra hnm
      obtain ⟨Ψ, hΨ, hdot_ne⟩ := exists_groundState_dot_ne_zero h hnm
      apply hdot_ne
      have hpair : mulLQ z v ⬝ᵥ Ψ = v ⬝ᵥ cFirst ⟨Ψ, hΨ⟩ := by
        simp only [dotProduct, mulLQ, cFirst, LinearMap.coe_mk, AddHom.coe_mk]
        let e : (Fin (L + 1) → Fin d) ≃ Fin d × (Fin L → Fin d) :=
          { toFun := fun s => (s 0, Fin.tail s)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun s => Fin.cons_self_tail s
            right_inv := fun p => by ext <;> simp }
        rw [Fintype.sum_equiv e _ (fun p => z p.1 * v p.2 * Ψ (Fin.cons p.1 p.2)) (fun s => by
          simp [e, Fin.cons_self_tail])]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpair]
      let y : LinearMap.range cFirst := ⟨cFirst ⟨Ψ, hΨ⟩, ⟨⟨Ψ, hΨ⟩, rfl⟩⟩
      have hrep := (bS.sum_repr y).symm
      have hcoe : cFirst ⟨Ψ, hΨ⟩ = ∑ i : Fin r, bS.repr y i • (bS i).val := by
        have h1 : y.val = (∑ i : Fin r, bS.repr y i • bS i : LinearMap.range cFirst).val :=
          congr_arg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        exact h1
      rw [hcoe, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, smul_eq_mul, hv_zero_bS i, mul_zero]
    have halg0 : algMulL R L z (Submodule.mkQ (QuadIdeal R L) v) = 0 := by
      rw [algMulL_mkQ]; exact (Submodule.Quotient.mk_eq_zero _).mpr hmul_mem
    exact hu_ne (hinj (by rw [halg0, map_zero]))
  intro Φ hΦ
  have hmem : Φ ∈ LinearMap.range cFirst := by rw [hsurj]; exact hΦ
  rcases hmem with ⟨⟨Ψ, hΨ⟩, hEq⟩
  exact ⟨Ψ, hΨ, fun s => congr_fun hEq s⟩

/-- **Universal Asymmetric Common-Kernel Reduction (Left CK + Right Inj, ALL `d ≥ 1`)**:
    Suppose `IsFF1DOpenQ h 5`, every left 1-site slice `cons a` of `G_4(h)` lies in a subspace
    `W_L ≤ G_3(h)` with `finrank W_L ≤ 2`, AND some `algMulR 3 z` is injective.
    Then contracting `W_L` by `z` cuts out a `≤ 2`-dimensional sub-kernel `S_z ≤ opKerQ h`
    that is FF at `L = 4`, yielding `∀ M, IsFF1DOpenQ h M`! -/
theorem ckL3_and_injR3_imp_ff {d : ℕ} (h : TwoQuditOp d)
    (h5 : IsFF1DOpenQ h 5)
    (W_L : Submodule ℂ (QState d (Fin 3)))
    (hWL_le : W_L ≤ GroundSpace1DOpenQ h 3)
    (hWL_dim : Module.finrank ℂ W_L ≤ 2)
    (hWL_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ a : Fin d,
      (fun t : Fin 3 → Fin d => Ψ (Fin.cons a t)) ∈ W_L)
    (hR_inj : ∃ z : Qudit d, Function.Injective (algMulR (rowSpaceQ h) 3 z)) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  classical
  rcases hR_inj with ⟨z, hz_inj⟩
  have hsurj := contractLast_surjective_of_algMulR_inj h hz_inj
  -- Define `T : W_L →ₗ[ℂ] TwoQudit d` sending `Φ ↦ fun (a, b) => ∑ c, z c * Φ ![a, b, c]`.
  let T : W_L →ₗ[ℂ] TwoQudit d :=
    { toFun := fun Φ p => ∑ c : Fin d, z c * Φ.val ![p.1, p.2, c]
      map_add' := fun Φ₁ Φ₂ => by ext ⟨a, b⟩; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun α Φ => by
        ext ⟨a, b⟩; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring }
  let S_z : Submodule ℂ (TwoQudit d) := LinearMap.range T
  have hSz_le : S_z ≤ opKerQ h := by
    rintro _ ⟨Φ, rfl⟩
    have hsum : T Φ = ∑ c : Fin d, z c • sliceQ Φ.val 0 ⟨1, by decide⟩ ![c, c, c] := by
      ext ⟨a, b⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sliceQ]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; apply congr_arg Φ.val; funext k; fin_cases k <;> simp [setTwoQ]
    rw [hsum]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ.val).mp
      ((hWL_le Φ.2) 0 (by decide))
    exact hsat ![c, c, c]
  have hSz_dim : Module.finrank ℂ S_z ≤ 2 :=
    (LinearMap.finrank_range_le T).trans hWL_dim
  -- Every `(1, 2)`-slice of every `Φ ∈ G_3(h)` lies in `S_z`!
  have hG3_slices : ∀ Φ ∈ GroundSpace1DOpenQ h 3, ∀ a : Fin d,
      (fun p : Fin d × Fin d => Φ ![a, p.1, p.2]) ∈ S_z := by
    intro Φ hΦ a
    obtain ⟨Ψ, hΨ, hΨ_eq⟩ := hsurj Φ hΦ
    refine ⟨⟨fun t => Ψ (Fin.cons a t), hWL_mem Ψ hΨ a⟩, ?_⟩
    ext ⟨b, c⟩
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := hΨ_eq ![a, b, c]
    rw [← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 2; funext k; fin_cases k <;> rfl
  -- Restrict a nonzero `Ψ₅ ∈ G_5(h)` by fixing site `0` to `a₀`, yielding `IsFF1DOpenQ hS 4`!
  rcases h5 with ⟨Ψ₅, hΨ₅_ne, hΨ₅_sat⟩
  have hΨ₅_mem : Ψ₅ ∈ GroundSpace1DOpenQ h 5 := hΨ₅_sat
  have hex : ∃ s₀ : Fin 5 → Fin d, Ψ₅ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ₅_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let a₀ : Fin d := s₀ 0
  let φ : QState d (Fin 4) := fun t => Ψ₅ ![a₀, t 0, t 1, t 2, t 3]
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 ![s₀ 1, s₀ 2, s₀ 3, s₀ 4]
    have heq : ![a₀, s₀ 1, s₀ 2, s₀ 3, s₀ 4] = s₀ := by
      funext k; fin_cases k <;> rfl
    simpa [φ, heq] using h1
  let hS : TwoQuditOp d := opOfSubspace S_z
  have hkerS : opKerQ hS = S_z := opKerQ_opOfSubspace S_z
  have hwin0 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ₅ ![w 0, w 1, w 2, x, y]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ₅_mem y) x
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hwin1 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ₅ ![x, w 0, w 1, w 2, y]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := cons_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ₅_mem y) x
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hwin2 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ₅ ![x, y, w 0, w 1, w 2]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ₅_mem x) y
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hS_ff4 : IsFF1DOpenQ hS 4 := by
    refine ⟨φ, hφ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hS hne]; intro t; rw [hkerS]
    fin_cases i
    · have h1 := hG3_slices _ (hwin0 (t 2) (t 3)) a₀
      convert h1 using 1; ext ⟨u, v⟩; simp only [sliceQ, φ]; congr 1
    · have h1 := hG3_slices _ (hwin1 a₀ (t 3)) (t 0)
      convert h1 using 1; ext ⟨u, v⟩; simp only [sliceQ, φ]; congr 1
    · have h1 := hG3_slices _ (hwin2 a₀ (t 0)) (t 1)
      convert h1 using 1; ext ⟨u, v⟩; simp only [sliceQ, φ]; congr 1
    · simp at hi
  have hS_all := cutoff_1d_open_dimK_le_two hS (by rw [hkerS]; exact hSz_dim) hS_ff4
  intro M
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hkerS]; exact hSz_le) (hS_all M)

/-- **Universal Asymmetric Common-Kernel Reduction (Left Inj + Right CK, ALL `d ≥ 1`)**:
    Right-handed mirror of `ckL3_and_injR3_imp_ff`. -/
theorem injL3_and_ckR3_imp_ff {d : ℕ} (h : TwoQuditOp d)
    (h5 : IsFF1DOpenQ h 5)
    (W_R : Submodule ℂ (QState d (Fin 3)))
    (hWR_le : W_R ≤ GroundSpace1DOpenQ h 3)
    (hWR_dim : Module.finrank ℂ W_R ≤ 2)
    (hWR_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ c : Fin d,
      (fun t : Fin 3 → Fin d => Ψ (Fin.snoc t c)) ∈ W_R)
    (hL_inj : ∃ z : Qudit d, Function.Injective (algMulL (rowSpaceQ h) 3 z)) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  classical
  rcases hL_inj with ⟨z, hz_inj⟩
  have hsurj := contractFirst_surjective_of_algMulL_inj h hz_inj
  let T : W_R →ₗ[ℂ] TwoQudit d :=
    { toFun := fun Φ p => ∑ a : Fin d, z a * Φ.val ![a, p.1, p.2]
      map_add' := fun Φ₁ Φ₂ => by ext ⟨b, c⟩; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun α Φ => by
        ext ⟨b, c⟩; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
  let S_z : Submodule ℂ (TwoQudit d) := LinearMap.range T
  have hSz_le : S_z ≤ opKerQ h := by
    rintro _ ⟨Φ, rfl⟩
    have hsum : T Φ = ∑ a : Fin d, z a • sliceQ Φ.val 1 ⟨2, by decide⟩ ![a, a, a] := by
      ext ⟨b, c⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sliceQ]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; apply congr_arg Φ.val; funext k; fin_cases k <;> simp [setTwoQ]
    rw [hsum]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ.val).mp
      ((hWR_le Φ.2) 1 (by decide))
    exact hsat ![a, a, a]
  have hSz_dim : Module.finrank ℂ S_z ≤ 2 :=
    (LinearMap.finrank_range_le T).trans hWR_dim
  have hG3_slices : ∀ Φ ∈ GroundSpace1DOpenQ h 3, ∀ c : Fin d,
      (fun p : Fin d × Fin d => Φ ![p.1, p.2, c]) ∈ S_z := by
    intro Φ hΦ c
    obtain ⟨Ψ, hΨ, hΨ_eq⟩ := hsurj Φ hΦ
    refine ⟨⟨fun t => Ψ (Fin.snoc t c), hWR_mem Ψ hΨ c⟩, ?_⟩
    ext ⟨a, b⟩
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := hΨ_eq ![a, b, c]
    rw [← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 2; funext k; fin_cases k <;> rfl
  rcases h5 with ⟨Ψ₅, hΨ₅_ne, hΨ₅_sat⟩
  have hΨ₅_mem : Ψ₅ ∈ GroundSpace1DOpenQ h 5 := hΨ₅_sat
  have hex : ∃ s₀ : Fin 5 → Fin d, Ψ₅ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ₅_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let c₀ : Fin d := s₀ 4
  let φ : QState d (Fin 4) := fun t => Ψ₅ ![t 0, t 1, t 2, t 3, c₀]
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 ![s₀ 0, s₀ 1, s₀ 2, s₀ 3]
    have heq : ![s₀ 0, s₀ 1, s₀ 2, s₀ 3, c₀] = s₀ := by
      funext k; fin_cases k <;> rfl
    simpa [φ, heq] using h1
  let hS : TwoQuditOp d := opOfSubspace S_z
  have hkerS : opKerQ hS = S_z := opKerQ_opOfSubspace S_z
  have hwin0 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ₅ ![w 0, w 1, w 2, x, y]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ₅_mem y) x
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hwin1 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ₅ ![x, w 0, w 1, w 2, y]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := cons_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ₅_mem y) x
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hwin2 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ₅ ![x, y, w 0, w 1, w 2]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ₅_mem x) y
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hS_ff4 : IsFF1DOpenQ hS 4 := by
    refine ⟨φ, hφ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hS hne]; intro t; rw [hkerS]
    fin_cases i
    · have h1 := hG3_slices _ (hwin0 (t 3) c₀) (t 2)
      convert h1 using 1; ext ⟨u, v⟩; simp only [sliceQ, φ]; congr 1
    · have h1 := hG3_slices _ (hwin1 (t 0) c₀) (t 3)
      convert h1 using 1; ext ⟨u, v⟩; simp only [sliceQ, φ]; congr 1
    · have h1 := hG3_slices _ (hwin2 (t 0) (t 1)) c₀
      convert h1 using 1; ext ⟨u, v⟩; simp only [sliceQ, φ]; congr 1
    · simp at hi
  have hS_all := cutoff_1d_open_dimK_le_two hS (by rw [hkerS]; exact hSz_dim) hS_ff4
  intro M
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hkerS]; exact hSz_le) (hS_all M)

/-! ### Part 3: Universal Two-Sided Dim-2 Intersection Product-State Theorem (ALL `d ≥ 1`, `L ≥ 3`) -/

private lemma common_ker_fin2_r5 {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (F : Qudit d →ₗ[ℂ] ((Fin 2 → ℂ) →ₗ[ℂ] W))
    (hnot_inj : ∀ f : Qudit d, ¬ Function.Injective (F f))
    (hrange : 2 ≤ Module.finrank ℂ (↥(⨆ f : Qudit d, LinearMap.range (F f)))) :
    ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∀ f : Qudit d, F f c = 0 := by
  classical
  have hker_ne : ∀ f : Qudit d, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ F f u = 0 := by
    intro f; by_contra hall; push Not at hall
    apply hnot_inj f; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; by_contra hne; exact hall u hne hu
  have hex1 : ∃ f₁ : Qudit d, F f₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ f : Qudit d, LinearMap.range (F f)) = ⊥ := by
      rw [eq_bot_iff]; exact iSup_le fun f => by rw [hall f, LinearMap.range_zero]
    rw [hbot, finrank_bot] at hrange; omega
  rcases hex1 with ⟨f₁, hf₁⟩
  have hdim_r1 : Module.finrank ℂ (LinearMap.range (F f₁)) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (F f₁)
    have hU : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
    rw [hU] at hrn
    obtain ⟨u₁, hu₁_ne, hu₁_0⟩ := hker_ne f₁
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (F f₁)) := by
      rw [Module.finrank_pos_iff]; exact ⟨⟨⟨u₁, hu₁_0⟩, 0, fun e => hu₁_ne (congr_arg Subtype.val e)⟩⟩
    have hr_pos : 0 < Module.finrank ℂ (LinearMap.range (F f₁)) := by
      rw [Module.finrank_pos_iff]
      have hne : ∃ u, F f₁ u ≠ 0 := by by_contra hall; push Not at hall; exact hf₁ (LinearMap.ext hall)
      rcases hne with ⟨u, hu⟩
      exact ⟨⟨⟨F f₁ u, u, rfl⟩, 0, fun e => hu (congr_arg Subtype.val e)⟩⟩
    omega
  obtain ⟨u₀, hu₀_ne, hu₀_0⟩ := hker_ne f₁
  have hkill_indep : ∀ f : Qudit d, ¬ (LinearMap.range (F f) ≤ LinearMap.range (F f₁)) → F f u₀ = 0 := by
    intro f hnotle; by_contra hne0
    have hexv : ∃ v : Fin 2 → ℂ, F f₁ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hf₁ (LinearMap.ext hall)
    rcases hexv with ⟨v, hv⟩
    have hli_uv : LinearIndependent ℂ ![u₀, v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h1 := congr_arg (F f₁) hg
      simp only [map_add, map_smul, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu₀_0, smul_zero, zero_add] at h1
      have hg1 : g 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv
      rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu₀_ne
      intro i; fin_cases i; exact hg0; exact hg1
    have hspan_uv : ∀ x : Fin 2 → ℂ, ∃ α β : ℂ, x = α • u₀ + β • v := by
      intro x
      let B := basisOfLinearIndependentOfCardEqFinrank hli_uv (by simp)
      refine ⟨B.repr x 0, B.repr x 1, ?_⟩
      have h := (B.sum_repr x).symm; rw [Fin.sum_univ_two] at h; simpa [B] using h
    have hnotmem : F f u₀ ∉ LinearMap.range (F f₁) := by
      intro hmem
      have hex_w : ∃ x, F f x ∉ LinearMap.range (F f₁) := by
        by_contra hall; push Not at hall; apply hnotle; rintro _ ⟨x, rfl⟩; exact hall x
      rcases hex_w with ⟨x, hx⟩
      obtain ⟨α, β, rfl⟩ := hspan_uv x
      have hfv_nmem : F f v ∉ LinearMap.range (F f₁) := by
        intro hv_mem; apply hx; rw [map_add, map_smul, map_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ hv_mem)
      apply hnot_inj f; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
      obtain ⟨a, b, rfl⟩ := hspan_uv y
      rw [LinearMap.mem_ker, map_add, map_smul, map_smul] at hy
      have hb0 : b = 0 := by
        by_contra hb
        have heq : F f v = (-(b⁻¹ * a)) • F f u₀ := by
          have h1 : b • F f v = (-a) • F f u₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hy
          have h2 := congr_arg (fun t : W => b⁻¹ • t) h1
          simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2; rw [h2]; congr 1; ring
        apply hfv_nmem; rw [heq]; exact Submodule.smul_mem _ _ hmem
      subst hb0; simp only [zero_smul, add_zero] at hy ⊢
      have ha0 : a = 0 := (smul_eq_zero.mp hy).resolve_right hne0; rw [ha0, zero_smul]
    obtain ⟨u₂, hu₂_ne, hu₂_0⟩ := hker_ne f
    obtain ⟨α₂, β₂, hu₂_eq⟩ := hspan_uv u₂
    have hβ₂ : β₂ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul, add_zero] at hu₂_eq
      rw [hu₂_eq, map_smul] at hu₂_0
      have hα₂ : α₂ = 0 := (smul_eq_zero.mp hu₂_0).resolve_right hne0
      exact hu₂_ne (by rw [hu₂_eq, hα₂, zero_smul])
    have hffv : F f v = (-(β₂⁻¹ * α₂)) • F f u₀ := by
      rw [hu₂_eq, map_add, map_smul, map_smul] at hu₂_0
      have h1 : β₂ • F f v = (-α₂) • F f u₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hu₂_0
      have h2 := congr_arg (fun t : W => β₂⁻¹ • t) h1
      simp only [smul_smul, inv_mul_cancel₀ hβ₂, one_smul] at h2; rw [h2]; congr 1; ring
    apply hnot_inj (f₁ + f); rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
    obtain ⟨a, b, rfl⟩ := hspan_uv y
    simp only [LinearMap.mem_ker, map_add, map_smul, LinearMap.add_apply, hu₀_0, zero_add,
      hffv, smul_add, smul_smul] at hy
    have hcoeff_u : a + b * (-(β₂⁻¹ * α₂)) = 0 := by
      by_contra hc
      have hmem : F f u₀ ∈ LinearMap.range (F f₁) := by
        have h1 : (a + b * -(β₂⁻¹ * α₂)) • F f u₀ = (-b) • F f₁ v := by
          have : b • F f₁ v + (a + b * -(β₂⁻¹ * α₂)) • F f u₀ = 0 := by rw [← hy]; module
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
        have h2 := congr_arg (fun t : W => (a + b * -(β₂⁻¹ * α₂))⁻¹ • t) h1
        simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
        rw [h2]; exact ⟨((a + b * -(β₂⁻¹ * α₂))⁻¹ * -b) • v, by rw [map_smul]⟩
      exact hnotmem hmem
    have hb0 : b = 0 := by
      have h1 : b • F f₁ v = 0 := by
        have h2 : b • F f₁ v + (a + b * -(β₂⁻¹ * α₂)) • F f u₀ = 0 := by rw [← hy]; module
        rwa [hcoeff_u, zero_smul, add_zero] at h2
      exact (smul_eq_zero.mp h1).resolve_right hv
    have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero] at hcoeff_u; exact hcoeff_u
    rw [ha0, hb0, zero_smul, zero_smul, add_zero]
  have hex2 : ∃ f₂ : Qudit d, ¬ (LinearMap.range (F f₂) ≤ LinearMap.range (F f₁)) := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono (iSup_le hall)
    omega
  rcases hex2 with ⟨f₂, hf₂⟩
  have hu₀_f₂ : F f₂ u₀ = 0 := hkill_indep f₂ hf₂
  refine ⟨u₀, hu₀_ne, fun f => ?_⟩
  by_cases hle : LinearMap.range (F f) ≤ LinearMap.range (F f₁)
  · have hnotle2 : ¬ (LinearMap.range (F (f + f₂)) ≤ LinearMap.range (F f₁)) := by
      intro hsub; apply hf₂; rintro _ ⟨x, rfl⟩
      have h3 := Submodule.sub_mem _ (hsub ⟨x, rfl⟩) (hle ⟨x, rfl⟩)
      simpa [map_add] using h3
    have h0 := hkill_indep (f + f₂) hnotle2
    rw [map_add, LinearMap.add_apply, hu₀_f₂, add_zero] at h0; exact h0
  · exact hkill_indep f hle

private lemma snoc_zero_eq_r5 {d n : ℕ} (s : Fin (n + 1) → Fin d) (c : Fin d) :
    Fin.snoc (α := fun _ => Fin d) s c 0 = s 0 :=
  Fin.snoc_castSucc (α := fun _ => Fin d) c s 0

private lemma tail_snoc_eq_r5 {d n : ℕ} (s : Fin (n + 1) → Fin d) (c : Fin d) :
    Fin.tail (Fin.snoc (α := fun _ => Fin d) s c) = Fin.snoc (α := fun _ => Fin d) (Fin.tail s) c := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.tail, Fin.succ_last, Fin.snoc_last]
  · intro j
    simp only [Fin.tail, Fin.snoc_castSucc]
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]

/-- Factoring helper: if `W_L ≤ G_{k+2}` has `finrank W_L = 2`, `W_R ≤ G_{k+2}` has `finrank W_R ≤ 2`,
    and `G_{k+3}` has `finrank ≥ 3` with left slices in `W_L` and right slices in `W_R`, then
    `W_L` factors on the right: `∃ M₀ ≠ 0` in `G_{k+1}` such that `∀ Φ ∈ W_L, ∃ y, Φ = M₀ ⊗ y`! -/
private lemma factor_right_of_two_sided_dim2 {d k : ℕ} (h : TwoQuditOp d)
    (W_L W_R : Submodule ℂ (QState d (Fin (k + 2))))
    (hWL_le : W_L ≤ GroundSpace1DOpenQ h (k + 2))
    (_hWR_le : W_R ≤ GroundSpace1DOpenQ h (k + 2))
    (hWL_dim : Module.finrank ℂ W_L = 2)
    (hWR_dim : Module.finrank ℂ W_R ≤ 2)
    (hge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)))
    (hWL_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h (k + 3), ∀ a : Fin d,
      (fun t : Fin (k + 2) → Fin d => Ψ (Fin.cons a t)) ∈ W_L)
    (hWR_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h (k + 3), ∀ c : Fin d,
      (fun t : Fin (k + 2) → Fin d => Ψ (Fin.snoc t c)) ∈ W_R) :
    ∃ M₀ : QState d (Fin (k + 1)), M₀ ≠ 0 ∧ M₀ ∈ GroundSpace1DOpenQ h (k + 1) ∧
      ∀ Φ ∈ W_L, ∃ y : Qudit d, ∀ s : Fin (k + 2) → Fin d, Φ s = M₀ (Fin.init s) * y (s (Fin.last (k + 1))) := by
  classical
  let bL : Module.Basis (Fin 2) ℂ W_L := Module.finBasisOfFinrankEq ℂ W_L hWL_dim
  let Φ₀ : QState d (Fin (k + 2)) := (bL 0).val
  let Φ₁ : QState d (Fin (k + 2)) := (bL 1).val
  let bG := Module.finBasis ℂ (GroundSpace1DOpenQ h (k + 3))
  let Ψ : Fin 3 → GroundSpace1DOpenQ h (k + 3) := fun r => bG ⟨r.val, by omega⟩
  let x0 (r : Fin 3) : Qudit d := fun a =>
    bL.repr ⟨fun t => (Ψ r).val (Fin.cons a t), hWL_mem (Ψ r).val (Ψ r).2 a⟩ 0
  let x1 (r : Fin 3) : Qudit d := fun a =>
    bL.repr ⟨fun t => (Ψ r).val (Fin.cons a t), hWL_mem (Ψ r).val (Ψ r).2 a⟩ 1
  have hΨ_eq : ∀ (r : Fin 3) (s : Fin (k + 3) → Fin d),
      (Ψ r).val s = x0 r (s 0) * Φ₀ (Fin.tail s) + x1 r (s 0) * Φ₁ (Fin.tail s) := by
    intro r s
    have h1 := (bL.sum_repr ⟨fun t => (Ψ r).val (Fin.cons (s 0) t),
      hWL_mem (Ψ r).val (Ψ r).2 (s 0)⟩).symm
    rw [Fin.sum_univ_two] at h1
    have h2 := congr_fun (congr_arg Subtype.val h1) (Fin.tail s)
    simpa [x0, x1, Φ₀, Φ₁, Fin.cons_self_tail] using h2
  have hp_li : LinearIndependent ℂ (fun r : Fin 3 => (x0 r, x1 r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : ∑ r : Fin 3, g r • x0 r = 0 := by simpa [Prod.fst_sum] using congr_arg Prod.fst hg
    have hg1 : ∑ r : Fin 3, g r • x1 r = 0 := by simpa [Prod.snd_sum] using congr_arg Prod.snd hg
    have hΨ_lin : ∑ r : Fin 3, g r • Ψ r = 0 := by
      apply Subtype.ext; ext s
      have h0a := congr_fun hg0 (s 0)
      have h1a := congr_fun hg1 (s 0)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0a h1a
      have hlhs : (∑ r : Fin 3, g r • Ψ r).val s =
          (∑ r : Fin 3, g r * x0 r (s 0)) * Φ₀ (Fin.tail s) +
          (∑ r : Fin 3, g r * x1 r (s 0)) * Φ₁ (Fin.tail s) := by
        rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hΨ_eq]; ring
      rw [hlhs, h0a, h1a]; simp
    have hsum : ∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))),
        (if hi : i.val < 3 then g ⟨i.val, hi⟩ else 0) • bG i = 0 := by
      have hsub : (∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))),
          (if hi : i.val < 3 then g ⟨i.val, hi⟩ else 0) • bG i) = ∑ r : Fin 3, g r • Ψ r := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun r : Fin 3 => (⟨r.val, by omega⟩ : Fin _)) Finset.univ))]
        · rw [Finset.sum_image (fun _ _ _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))]
          refine Finset.sum_congr rfl fun r _ => by simp [Ψ]
        · intro i _ hni
          have hge : ¬ (i.val < 3) := fun hlt => hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hge]
      rw [hsub, hΨ_lin]
    have hzero := Fintype.linearIndependent_iff.mp bG.linearIndependent _ hsum
    intro r; simpa [r.isLt] using hzero ⟨r.val, by omega⟩
  let m0 (f : Qudit d) : QState d (Fin (k + 1)) := fun r => ∑ c : Fin d, f c * Φ₀ (Fin.snoc r c)
  let m1 (f : Qudit d) : QState d (Fin (k + 1)) := fun r => ∑ c : Fin d, f c * Φ₁ (Fin.snoc r c)
  let F : Qudit d →ₗ[ℂ] ((Fin 2 → ℂ) →ₗ[ℂ] QState d (Fin (k + 1))) :=
    { toFun := fun f =>
        { toFun := fun c => c 0 • m0 f + c 1 • m1 f
          map_add' := fun c₁ c₂ => by ext r; simp [m0, m1]; ring
          map_smul' := fun α c => by ext r; simp [m0, m1]; ring }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro c; ext r
        simp [m0, m1, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun α f => by
        apply LinearMap.ext; intro c; ext r
        simp [m0, m1, mul_assoc, ← Finset.mul_sum]; ring }
  have hnot_inj : ∀ f : Qudit d, ¬ Function.Injective (F f) := by
    intro f hinj
    have hv_mem : ∀ r : Fin 3, (fun s : Fin (k + 2) → Fin d => ∑ c : Fin d, f c * (Ψ r).val (Fin.snoc s c)) ∈ W_R := by
      intro r
      have heq : (fun s : Fin (k + 2) → Fin d => ∑ c : Fin d, f c * (Ψ r).val (Fin.snoc s c)) =
          ∑ c : Fin d, f c • (fun s : Fin (k + 2) → Fin d => (Ψ r).val (Fin.snoc s c)) := by
        ext s; simp [Finset.sum_apply]
      rw [heq]
      exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hWR_mem (Ψ r).val (Ψ r).2 c)
    let v (r : Fin 3) : W_R := ⟨_, hv_mem r⟩
    have hv_dep : ¬ LinearIndependent ℂ v := fun hli => by
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard; omega
    rw [Fintype.linearIndependent_iff] at hv_dep; push Not at hv_dep
    rcases hv_dep with ⟨g, hg_sum, r₀, hr₀_ne⟩
    have hval := congr_arg Subtype.val hg_sum
    let u0 : Qudit d := ∑ r : Fin 3, g r • x0 r
    let u1 : Qudit d := ∑ r : Fin 3, g r • x1 r
    have hu_eq : ∀ a : Fin d, F f ![u0 a, u1 a] = 0 := by
      intro a; ext t
      have h1 := congr_fun hval (Fin.cons a t)
      rw [Submodule.coe_sum, Finset.sum_apply] at h1
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
        Pi.zero_apply, v] at h1
      have hterm : ∀ r : Fin 3,
          (∑ c : Fin d, f c * (Ψ r).val (Fin.snoc (Fin.cons a t) c)) =
            x0 r a * m0 f t + x1 r a * m1 f t := by
        intro r; simp only [m0, m1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hΨ_eq r (Fin.snoc (Fin.cons a t) c), snoc_zero_eq_r5, tail_snoc_eq_r5,
          Fin.cons_zero, Fin.tail_cons]; ring
      simp_rw [hterm] at h1
      have h2 : ∑ r : Fin 3, g r * (x0 r a * m0 f t + x1 r a * m1 f t) =
          u0 a * m0 f t + u1 a * m1 f t := by
        simp only [u0, u1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h2] at h1
      simpa [F] using h1
    have hu01 : (u0, u1) = 0 := by
      ext a
      · have h0 : ![u0 a, u1 a] = 0 := hinj (by rw [hu_eq a, map_zero])
        exact congr_fun h0 0
      · have h0 : ![u0 a, u1 a] = 0 := hinj (by rw [hu_eq a, map_zero])
        exact congr_fun h0 1
    have hg0 : ∑ r : Fin 3, g r • (x0 r, x1 r) = 0 := by
      ext a
      · simpa [u0, Prod.fst_sum] using congr_fun (congr_arg Prod.fst hu01) a
      · simpa [u1, Prod.snd_sum] using congr_fun (congr_arg Prod.snd hu01) a
    exact hr₀_ne (Fintype.linearIndependent_iff.mp hp_li g hg0 r₀)
  -- `⨆ f, range (F f)` has `finrank ≤ 1` (since `Φ₀, Φ₁` are independent, `F` has no common kernel!).
  let Rng : Submodule ℂ (QState d (Fin (k + 1))) := ⨆ f : Qudit d, LinearMap.range (F f)
  have hRng_le1 : Module.finrank ℂ Rng ≤ 1 := by
    by_contra hgt1
    have hge2 : 2 ≤ Module.finrank ℂ Rng := by omega
    obtain ⟨c, hc_ne, hc_zero⟩ := common_ker_fin2_r5 F hnot_inj hge2
    have hcomb : c 0 • bL 0 + c 1 • bL 1 = 0 := by
      apply Subtype.ext; ext s
      have h1 := congr_fun (hc_zero (Pi.single (s (Fin.last (k + 1))) 1)) (Fin.init s)
      have hm0 : m0 (Pi.single (s (Fin.last (k + 1))) 1) (Fin.init s) = Φ₀ s := by
        simp only [m0, Pi.single_apply]
        rw [Finset.sum_eq_single (s (Fin.last (k + 1)))]
        · simp [Fin.snoc_init_self]
        · intro b _ hb; simp [hb]
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      have hm1 : m1 (Pi.single (s (Fin.last (k + 1))) 1) (Fin.init s) = Φ₁ s := by
        simp only [m1, Pi.single_apply]
        rw [Finset.sum_eq_single (s (Fin.last (k + 1)))]
        · simp [Fin.snoc_init_self]
        · intro b _ hb; simp [hb]
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, hm0, hm1] at h1
      simpa [Φ₀, Φ₁] using h1
    have hc0 := Fintype.linearIndependent_iff.mp bL.linearIndependent c (by rw [Fin.sum_univ_two]; exact hcomb)
    exact hc_ne (funext hc0)
  have hex_M₀ : ∃ M₀ : QState d (Fin (k + 1)), M₀ ≠ 0 ∧ M₀ ∈ GroundSpace1DOpenQ h (k + 1) ∧
      ∀ f : Qudit d, ∀ c : Fin 2 → ℂ, F f c ∈ Submodule.span ℂ ({M₀} : Set _) := by
    have hex_ne : ∃ c₀ : Fin d, (fun r => Φ₀ (Fin.snoc r c₀)) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : bL 0 = 0 := by
        apply Subtype.ext; ext s
        have := congr_fun (hall (s (Fin.last (k + 1)))) (Fin.init s)
        simpa [Φ₀, Fin.snoc_init_self] using this
      exact bL.ne_zero 0 h0
    rcases hex_ne with ⟨c₀, hc₀⟩
    let M₀ : QState d (Fin (k + 1)) := fun r => Φ₀ (Fin.snoc r c₀)
    have hM₀_mem : M₀ ∈ Rng := by
      refine Submodule.mem_iSup_of_mem (Pi.single c₀ 1) ⟨![1, 0], ?_⟩
      ext r; simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, zero_smul, add_zero, m0, Pi.single_apply]
      rw [Finset.sum_eq_single c₀]
      · simp [M₀]
      · intro b _ hb; simp [hb]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    have hspan_eq : Submodule.span ℂ ({M₀} : Set _) = Rng := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₀_mem)
      · have h1 : Module.finrank ℂ (Submodule.span ℂ ({M₀} : Set _)) = 1 :=
          finrank_span_singleton hc₀
        have h2 : Module.finrank ℂ (Submodule.span ℂ ({M₀} : Set _)) ≤ Module.finrank ℂ Rng :=
          Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₀_mem))
        omega
    refine ⟨M₀, hc₀, snoc_mem_groundSpace1DOpenQ (hWL_le (bL 0).2) c₀, fun f c => ?_⟩
    rw [hspan_eq]
    exact Submodule.mem_iSup_of_mem f ⟨c, rfl⟩
  rcases hex_M₀ with ⟨M₀, hM₀_ne, hM₀_gs, hM₀_span⟩
  have hΦ₀_fac : ∃ y₀ : Qudit d, ∀ s : Fin (k + 2) → Fin d,
      Φ₀ s = M₀ (Fin.init s) * y₀ (s (Fin.last (k + 1))) := by
    have hget : ∀ c : Fin d, ∃ α : ℂ, (fun r => Φ₀ (Fin.snoc r c)) = α • M₀ := by
      intro c
      have hm := hM₀_span (Pi.single c 1) ![1, 0]
      rw [Submodule.mem_span_singleton] at hm
      rcases hm with ⟨α, hα⟩
      refine ⟨α, ?_⟩; ext r
      have h1 := congr_fun hα r
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, zero_smul, add_zero, m0, Pi.single_apply] at h1
      rw [Finset.sum_eq_single c] at h1
      · simpa using h1.symm
      · intro b _ hb; simp [hb]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    refine ⟨fun c => Classical.choose (hget c), fun s => ?_⟩
    have h1 := congr_fun (Classical.choose_spec (hget (s (Fin.last (k + 1))))) (Fin.init s)
    simp only [Fin.snoc_init_self, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, mul_comm]
  have hΦ₁_fac : ∃ y₁ : Qudit d, ∀ s : Fin (k + 2) → Fin d,
      Φ₁ s = M₀ (Fin.init s) * y₁ (s (Fin.last (k + 1))) := by
    have hget : ∀ c : Fin d, ∃ α : ℂ, (fun r => Φ₁ (Fin.snoc r c)) = α • M₀ := by
      intro c
      have hm := hM₀_span (Pi.single c 1) ![0, 1]
      rw [Submodule.mem_span_singleton] at hm
      rcases hm with ⟨α, hα⟩
      refine ⟨α, ?_⟩; ext r
      have h1 := congr_fun hα r
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_smul, one_smul, zero_add, m1, Pi.single_apply] at h1
      rw [Finset.sum_eq_single c] at h1
      · simpa using h1.symm
      · intro b _ hb; simp [hb]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    refine ⟨fun c => Classical.choose (hget c), fun s => ?_⟩
    have h1 := congr_fun (Classical.choose_spec (hget (s (Fin.last (k + 1))))) (Fin.init s)
    simp only [Fin.snoc_init_self, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, mul_comm]
  rcases hΦ₀_fac with ⟨y₀, hy₀⟩
  rcases hΦ₁_fac with ⟨y₁, hy₁⟩
  refine ⟨M₀, hM₀_ne, hM₀_gs, fun Φ hΦ => ?_⟩
  have hrep := (bL.sum_repr ⟨Φ, hΦ⟩).symm
  rw [Fin.sum_univ_two] at hrep
  let c0 := bL.repr ⟨Φ, hΦ⟩ 0
  let c1 := bL.repr ⟨Φ, hΦ⟩ 1
  refine ⟨c0 • y₀ + c1 • y₁, fun s => ?_⟩
  have h1 := congr_fun (congr_arg Subtype.val hrep) s
  change Φ s = c0 * Φ₀ s + c1 * Φ₁ s at h1
  rw [h1, hy₀ s, hy₁ s]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Reversing a `Fin n → Fin d` word preserves `GroundSpace1DOpenQ` up to `revOp h`. -/
private lemma rev_mem_groundSpace1DOpenQ {d n : ℕ} {h : TwoQuditOp d}
    {Φ : QState d (Fin n)} (hΦ : Φ ∈ GroundSpace1DOpenQ h n) :
    (fun s : Fin n → Fin d => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) n := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t
  rw [mem_opKerQ_revOp_iff]
  let j : Fin n := ⟨n - 2 - i.val, by omega⟩
  have hj : j.val + 1 < n := by dsimp [j]; omega
  have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hsat := (applyTwoSiteQ_eq_zero_iff h hnej Φ).mp (hΦ j hj) (fun k => t k.rev)
  have heq : (fun p : Fin d × Fin d => sliceQ (fun s => Φ (fun k => s k.rev)) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
      sliceQ Φ j ⟨j.val + 1, hj⟩ (fun k => t k.rev) := by
    ext ⟨a, b⟩
    simp only [sliceQ]
    congr 1; funext k
    simp only [setTwoQ]
    have hrev_j : j.rev = ⟨i.val + 1, hi⟩ := by apply Fin.ext; simp [Fin.rev, j]; omega
    have hrev_j1 : (⟨j.val + 1, hj⟩ : Fin n).rev = i := by apply Fin.ext; simp [Fin.rev, j]; omega
    by_cases hkj : k = j
    · subst hkj; rw [hrev_j]; simp [hne.symm]
    · by_cases hkj1 : k = ⟨j.val + 1, hj⟩
      · subst hkj1; rw [hrev_j1]; simp [hkj]
      · have hk1 : k.rev ≠ i := fun e => hkj1 (by rw [← Fin.rev_rev k, e, ← hrev_j1, Fin.rev_rev])
        have hk2 : k.rev ≠ ⟨i.val + 1, hi⟩ := fun e => hkj (by rw [← Fin.rev_rev k, e, ← hrev_j, Fin.rev_rev])
        simp [hkj, hkj1, hk1, hk2]
  rw [heq]; exact hsat

/-- **Universal Two-Sided Dim-2 Intersection Product-State Theorem (ALL `d ≥ 1`, ALL `L ≥ 3`)**:
    Suppose `dim G_L(h) = 3`, `3 ≤ dim G_{L+1}(h)`, and BOTH left 1-site slices and right 1-site
    slices of `G_{L+1}(h)` land inside subspaces `W_L, W_R ≤ G_L(h)` of dimension `≤ 2`.
    Then `h` admits a product state `u ⊗ u ∈ opKerQ h` (`u ≠ 0`), hence `∀ M, IsFF1DOpenQ h M`! -/
theorem two_sided_dim2_intersection_imp_prodState {d L : ℕ} (hL : 3 ≤ L) (h : TwoQuditOp d)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 3)
    (hge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)))
    (W_L W_R : Submodule ℂ (QState d (Fin L)))
    (hWL_le : W_L ≤ GroundSpace1DOpenQ h L)
    (hWR_le : W_R ≤ GroundSpace1DOpenQ h L)
    (hWL_dim : Module.finrank ℂ W_L ≤ 2)
    (hWR_dim : Module.finrank ℂ W_R ≤ 2)
    (hWL_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h (L + 1), ∀ a : Fin d,
      (fun t : Fin L → Fin d => Ψ (Fin.cons a t)) ∈ W_L)
    (hWR_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h (L + 1), ∀ c : Fin d,
      (fun t : Fin L → Fin d => Ψ (Fin.snoc t c)) ∈ W_R) :
    (∃ u : Qudit d, u ≠ 0 ∧ (fun p : Fin d × Fin d => u p.1 * u p.2) ∈ opKerQ h) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 3 := ⟨L - 3, by omega⟩
  change 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 4)) at hge3
  -- Step 1: Neither `W_L` nor `W_R` can have `finrank ≤ 1` (otherwise `dim G_{k+4} ≤ 2`, contradiction).
  have hWL_eq2 : Module.finrank ℂ W_L = 2 := by
    by_contra hne2
    have hle1 : Module.finrank ℂ W_L ≤ 1 := by omega
    by_cases h0 : Module.finrank ℂ W_L = 0
    · have hbot : W_L = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hGbot : GroundSpace1DOpenQ h (k + 4) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro Ψ hΨ; ext s
        have hm := hWL_mem Ψ hΨ (s 0); rw [hbot] at hm
        simpa [Fin.cons_self_tail] using congr_fun hm (Fin.tail s)
      rw [hGbot, finrank_bot] at hge3; omega
    · have heq1 : Module.finrank ℂ W_L = 1 := by omega
      let b1 : Module.Basis (Fin 1) ℂ W_L := Module.finBasisOfFinrankEq ℂ W_L heq1
      let Φ₀ : QState d (Fin (k + 3)) := (b1 0).val
      have hex_c : ∃ c₀ : Fin d, (fun r : Fin (k + 2) → Fin d => Φ₀ (Fin.snoc r c₀)) ≠ 0 := by
        by_contra hall; push Not at hall
        apply b1.ne_zero 0; apply Subtype.ext; ext s
        have := congr_fun (hall (s (Fin.last (k + 2)))) (Fin.init s)
        simpa [Φ₀, Fin.snoc_init_self] using this
      rcases hex_c with ⟨c₀, hc₀⟩
      let evalC : GroundSpace1DOpenQ h (k + 4) →ₗ[ℂ] W_R :=
        { toFun := fun Ψ => ⟨fun t => Ψ.val (Fin.snoc t c₀), hWR_mem Ψ.val Ψ.2 c₀⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have heval_inj : Function.Injective evalC := by
        rw [injective_iff_map_eq_zero]; intro Ψ hΨ0
        apply Subtype.ext; ext s
        have hrep := (b1.sum_repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), hWL_mem Ψ.val Ψ.2 (s 0)⟩).symm
        rw [Fin.sum_univ_one] at hrep
        let α := b1.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), hWL_mem Ψ.val Ψ.2 (s 0)⟩ 0
        have hΨa : ∀ t : Fin (k + 3) → Fin d, Ψ.val (Fin.cons (s 0) t) = α * Φ₀ t := fun t => by
          simpa [α, Φ₀] using congr_fun (congr_arg Subtype.val hrep) t
        have hα0 : α = 0 := by
          by_contra hne; apply hc₀; ext r
          have h1 := congr_fun (congr_arg Subtype.val hΨ0) (Fin.cons (s 0) r)
          have h2 : Ψ.val (Fin.snoc (Fin.cons (s 0) r) c₀) = 0 := h1
          have h3 : Fin.snoc (α := fun _ => Fin d) (Fin.cons (s 0) r) c₀ =
              Fin.cons (s 0) (Fin.snoc r c₀) := by
            funext i; refine Fin.cases ?_ ?_ i
            · rw [snoc_zero_eq_r5, Fin.cons_zero, Fin.cons_zero]
            · intro j; simp [Fin.cons_succ]
              refine Fin.lastCases ?_ ?_ j
              · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
              · intro j'; rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
          rw [h3, hΨa] at h2
          exact (mul_eq_zero.mp h2).resolve_left hne
        have hfinal := hΨa (Fin.tail s)
        rw [Fin.cons_self_tail, hα0, zero_mul] at hfinal; exact hfinal
      have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
      omega
  have hWR_eq2 : Module.finrank ℂ W_R = 2 := by
    by_contra hne2
    have hle1 : Module.finrank ℂ W_R ≤ 1 := by omega
    by_cases h0 : Module.finrank ℂ W_R = 0
    · have hbot : W_R = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hGbot : GroundSpace1DOpenQ h (k + 4) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro Ψ hΨ; ext s
        have hm := hWR_mem Ψ hΨ (s (Fin.last (k + 3))); rw [hbot] at hm
        simpa [Fin.snoc_init_self] using congr_fun hm (Fin.init s)
      rw [hGbot, finrank_bot] at hge3; omega
    · have heq1 : Module.finrank ℂ W_R = 1 := by omega
      let b1 : Module.Basis (Fin 1) ℂ W_R := Module.finBasisOfFinrankEq ℂ W_R heq1
      let Θ₀ : QState d (Fin (k + 3)) := (b1 0).val
      have hex_a : ∃ a₀ : Fin d, (fun r : Fin (k + 2) → Fin d => Θ₀ (Fin.cons a₀ r)) ≠ 0 := by
        by_contra hall; push Not at hall
        apply b1.ne_zero 0; apply Subtype.ext; ext s
        have := congr_fun (hall (s 0)) (Fin.tail s)
        simpa [Θ₀, Fin.cons_self_tail] using this
      rcases hex_a with ⟨a₀, ha₀⟩
      let evalA : GroundSpace1DOpenQ h (k + 4) →ₗ[ℂ] W_L :=
        { toFun := fun Ψ => ⟨fun t => Ψ.val (Fin.cons a₀ t), hWL_mem Ψ.val Ψ.2 a₀⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have heval_inj : Function.Injective evalA := by
        rw [injective_iff_map_eq_zero]; intro Ψ hΨ0
        apply Subtype.ext; ext s
        have hrep := (b1.sum_repr ⟨fun t => Ψ.val (Fin.snoc t (s (Fin.last (k + 3)))),
          hWR_mem Ψ.val Ψ.2 (s (Fin.last (k + 3)))⟩).symm
        rw [Fin.sum_univ_one] at hrep
        let α := b1.repr ⟨fun t => Ψ.val (Fin.snoc t (s (Fin.last (k + 3)))),
          hWR_mem Ψ.val Ψ.2 (s (Fin.last (k + 3)))⟩ 0
        have hΨc : ∀ t : Fin (k + 3) → Fin d, Ψ.val (Fin.snoc t (s (Fin.last (k + 3)))) = α * Θ₀ t := fun t => by
          simpa [α, Θ₀] using congr_fun (congr_arg Subtype.val hrep) t
        have hα0 : α = 0 := by
          by_contra hne; apply ha₀; ext r
          have h1 := congr_fun (congr_arg Subtype.val hΨ0) (Fin.snoc r (s (Fin.last (k + 3))))
          have h2 : Ψ.val (Fin.cons a₀ (Fin.snoc r (s (Fin.last (k + 3))))) = 0 := h1
          have h3 : Fin.cons (α := fun _ => Fin d) a₀ (Fin.snoc r (s (Fin.last (k + 3)))) =
              Fin.snoc (Fin.cons a₀ r) (s (Fin.last (k + 3))) := by
            funext i; refine Fin.cases ?_ ?_ i
            · rw [snoc_zero_eq_r5, Fin.cons_zero, Fin.cons_zero]
            · intro j; simp [Fin.cons_succ]
              refine Fin.lastCases ?_ ?_ j
              · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
              · intro j'; rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
          rw [h3, hΨc] at h2
          exact (mul_eq_zero.mp h2).resolve_left hne
        have hfinal := hΨc (Fin.init s)
        rw [Fin.snoc_init_self, hα0, zero_mul] at hfinal; exact hfinal
      have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
      omega
  -- Step 2: Factor `W_L` on the right (`Φ = M₀ ⊗ y`)!
  obtain ⟨M₀, hM₀_ne, hM₀_gs, hWL_fac⟩ :=
    factor_right_of_two_sided_dim2 (k := k + 1) h W_L W_R hWL_le hWR_le hWL_eq2 hWR_dim hge3 hWL_mem hWR_mem
  -- Step 3: Factor `W_R` on the left (`Θ = x ⊗ M₁`) by applying Step 2 to `revOp h`!
  let revEquiv (n : ℕ) : QState d (Fin n) ≃ₗ[ℂ] QState d (Fin n) :=
    { toFun := fun Φ s => Φ (fun i => s i.rev)
      invFun := fun Φ s => Φ (fun i => s i.rev)
      left_inv := fun Φ => by ext s; simp
      right_inv := fun Φ => by ext s; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrev_G : ∀ n, Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) =
      Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
    intro n
    let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
      { toFun := fun Φ => ⟨revEquiv n Φ.val, rev_mem_groundSpace1DOpenQ Φ.2⟩
        invFun := fun Φ => ⟨revEquiv n Φ.val, by
          have h1 := rev_mem_groundSpace1DOpenQ Φ.2
          have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
          rwa [hrr] at h1⟩
        left_inv := fun Φ => by apply Subtype.ext; ext s; simp [revEquiv]
        right_inv := fun Φ => by apply Subtype.ext; ext s; simp [revEquiv]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eG.symm.finrank_eq
  let W_R_rev : Submodule ℂ (QState d (Fin (k + 3))) := W_R.map (revEquiv (k + 3)).toLinearMap
  let W_L_rev : Submodule ℂ (QState d (Fin (k + 3))) := W_L.map (revEquiv (k + 3)).toLinearMap
  have hWRr_le : W_R_rev ≤ GroundSpace1DOpenQ (revOp h) (k + 3) := by
    rintro _ ⟨Φ, hΦ, rfl⟩; exact rev_mem_groundSpace1DOpenQ (hWR_le hΦ)
  have hWLr_le : W_L_rev ≤ GroundSpace1DOpenQ (revOp h) (k + 3) := by
    rintro _ ⟨Φ, hΦ, rfl⟩; exact rev_mem_groundSpace1DOpenQ (hWL_le hΦ)
  have hWRr_dim : Module.finrank ℂ W_R_rev = 2 := by
    rw [LinearEquiv.finrank_map_eq]; exact hWR_eq2
  have hWLr_dim : Module.finrank ℂ W_L_rev ≤ 2 := by
    rw [LinearEquiv.finrank_map_eq]; exact hWL_dim
  have hge3_rev : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) (k + 4)) := by
    rw [hrev_G]; exact hge3
  have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
  have hWRr_mem : ∀ Ψ ∈ GroundSpace1DOpenQ (revOp h) (k + 4), ∀ a : Fin d,
      (fun t : Fin (k + 3) → Fin d => Ψ (Fin.cons a t)) ∈ W_R_rev := by
    intro Ψ hΨ a
    have hΨ' : revEquiv (k + 4) Ψ ∈ GroundSpace1DOpenQ h (k + 4) := by
      have := rev_mem_groundSpace1DOpenQ hΨ; rwa [hrr] at this
    refine ⟨fun t => (revEquiv (k + 4) Ψ) (Fin.snoc t a), hWR_mem _ hΨ' a, ?_⟩
    ext t; simp only [revEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; funext i
    refine Fin.cases ?_ ?_ i
    · have h0 : (0 : Fin (k + 4)).rev = Fin.last (k + 3) := by apply Fin.ext; simp [Fin.rev]
      rw [h0, Fin.snoc_last, Fin.cons_zero]
    · intro j
      have hj : j.succ.rev = j.rev.castSucc := by apply Fin.ext; simp [Fin.rev]
      rw [hj, Fin.snoc_castSucc, Fin.cons_succ, Fin.rev_rev]
  have hWLr_mem : ∀ Ψ ∈ GroundSpace1DOpenQ (revOp h) (k + 4), ∀ c : Fin d,
      (fun t : Fin (k + 3) → Fin d => Ψ (Fin.snoc t c)) ∈ W_L_rev := by
    intro Ψ hΨ c
    have hΨ' : revEquiv (k + 4) Ψ ∈ GroundSpace1DOpenQ h (k + 4) := by
      have := rev_mem_groundSpace1DOpenQ hΨ; rwa [hrr] at this
    refine ⟨fun t => (revEquiv (k + 4) Ψ) (Fin.cons c t), hWL_mem _ hΨ' c, ?_⟩
    ext t; simp only [revEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; funext i
    refine Fin.lastCases ?_ ?_ i
    · have hlast : (Fin.last (k + 3)).rev = 0 := by apply Fin.ext; simp [Fin.rev]
      rw [hlast, Fin.cons_zero, Fin.snoc_last]
    · intro j
      have hj : j.castSucc.rev = j.rev.succ := by apply Fin.ext; simp [Fin.rev]; omega
      rw [hj, Fin.cons_succ, Fin.snoc_castSucc, Fin.rev_rev]
  obtain ⟨M₁_rev, hM₁r_ne, _, hWRr_fac⟩ :=
    factor_right_of_two_sided_dim2 (k := k + 1) (revOp h) W_R_rev W_L_rev hWRr_le hWLr_le
      hWRr_dim hWLr_dim hge3_rev hWRr_mem hWLr_mem
  let M₁ : QState d (Fin (k + 2)) := revEquiv (k + 2) M₁_rev
  have hM₁_ne : M₁ ≠ 0 := fun h0 => hM₁r_ne ((revEquiv (k + 2)).injective (by simpa [M₁] using h0))
  have hWR_fac : ∀ Θ ∈ W_R, ∃ x : Qudit d, ∀ s : Fin (k + 3) → Fin d,
      Θ s = x (s 0) * M₁ (Fin.tail s) := by
    intro Θ hΘ
    obtain ⟨x, hx⟩ := hWRr_fac (revEquiv (k + 3) Θ) ⟨Θ, hΘ, rfl⟩
    refine ⟨x, fun s => ?_⟩
    have h1 := hx (fun i => s i.rev)
    have hlhs : revEquiv (k + 3) Θ (fun i => s i.rev) = Θ s := by simp [revEquiv]
    have hlast : s (Fin.last (k + 2)).rev = s 0 := by congr 1; apply Fin.ext; simp [Fin.rev]
    have hinit : M₁_rev (Fin.init fun i : Fin (k + 3) => s i.rev) = M₁ (Fin.tail s) := by
      simp only [M₁, revEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; funext j
      simp only [Fin.init, Fin.tail]
      congr 1; apply Fin.ext; simp [Fin.rev]; omega
    rw [hlhs, hlast, hinit] at h1
    rw [h1, mul_comm]
  -- Step 4: Any nonzero `Ψ ∈ G_{k+4}` proves `M₁` is a nonzero scalar multiple of `M₀`!
  have hex_Ψ : ∃ Ψ ∈ GroundSpace1DOpenQ h (k + 4), Ψ ≠ 0 := by
    have hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h (k + 4)) := by omega
    rw [Module.finrank_pos_iff] at hpos
    obtain ⟨⟨Ψ, hΨ⟩, hne⟩ := exists_ne (0 : GroundSpace1DOpenQ h (k + 4))
    exact ⟨Ψ, hΨ, fun h0 => hne (Subtype.ext h0)⟩
  rcases hex_Ψ with ⟨Ψ, hΨ, hΨ_ne⟩
  have hex_s : ∃ s₀ : Fin (k + 4) → Fin d, Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex_s with ⟨s₀, hs₀⟩
  obtain ⟨y_Ψ, hy_Ψ⟩ := hWL_fac _ (hWL_mem Ψ hΨ (s₀ 0))
  obtain ⟨x_Ψ, hx_Ψ⟩ := hWR_fac _ (hWR_mem Ψ hΨ (s₀ (Fin.last (k + 3))))
  have hmid_eq : ∀ r : Fin (k + 2) → Fin d,
      M₀ r * y_Ψ (s₀ (Fin.last (k + 3))) = x_Ψ (s₀ 0) * M₁ r := by
    intro r
    have hL := hy_Ψ (Fin.snoc r (s₀ (Fin.last (k + 3))))
    have hR := hx_Ψ (Fin.cons (s₀ 0) r)
    have hidx : Fin.cons (α := fun _ => Fin d) (s₀ 0) (Fin.snoc r (s₀ (Fin.last (k + 3)))) =
        Fin.snoc (Fin.cons (s₀ 0) r) (s₀ (Fin.last (k + 3))) := by
      funext i; refine Fin.cases ?_ ?_ i
      · rw [snoc_zero_eq_r5, Fin.cons_zero, Fin.cons_zero]
      · intro j; simp [Fin.cons_succ]
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
        · intro j'; rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
    have hL' : Ψ (Fin.cons (s₀ 0) (Fin.snoc r (s₀ (Fin.last (k + 3))))) =
        M₀ r * y_Ψ (s₀ (Fin.last (k + 3))) := by
      simpa [Fin.init_snoc, Fin.snoc_last] using hL
    have hR' : Ψ (Fin.snoc (Fin.cons (s₀ 0) r) (s₀ (Fin.last (k + 3)))) =
        x_Ψ (s₀ 0) * M₁ r := by
      simpa [Fin.cons_zero, Fin.tail_cons] using hR
    rw [← hL', hidx, hR']
  have hx_ne : x_Ψ (s₀ 0) ≠ 0 := by
    intro h0; apply hs₀
    have h1 := hx_Ψ (Fin.init s₀)
    rw [Fin.snoc_init_self] at h1
    have h2 : Fin.init s₀ 0 = s₀ 0 := rfl
    rw [h2, h0, zero_mul] at h1; exact h1
  let α : ℂ := y_Ψ (s₀ (Fin.last (k + 3))) / x_Ψ (s₀ 0)
  have hM₁_eq : ∀ r : Fin (k + 2) → Fin d, M₁ r = α * M₀ r := by
    intro r
    have h1 := hmid_eq r
    dsimp only [α]; field_simp [hx_ne]; linear_combination -h1
  -- Step 5: `dim (W_L ⊓ W_R) ≥ 2 + 2 - 3 = 1`, giving nonzero `Φ ∈ W_L ⊓ W_R`, so `M₀ ⊗ y = (α • x) ⊗ M₀`!
  have hinf_pos : 0 < Module.finrank ℂ ↥(W_L ⊓ W_R) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W_L W_R
    have hsup_le : Module.finrank ℂ ↥(W_L ⊔ W_R) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) :=
      Submodule.finrank_mono (sup_le hWL_le hWR_le)
    omega
  have hinf_ne : W_L ⊓ W_R ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
  obtain ⟨Φ, ⟨hΦ_L, hΦ_R⟩, hΦ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨y, hy⟩ := hWL_fac Φ hΦ_L
  obtain ⟨x, hx⟩ := hWR_fac Φ hΦ_R
  have hy_ne : y ≠ 0 := fun h0 => hΦ_ne (by ext s; rw [hy s, h0]; simp)
  have hshift : ∀ s : Fin (k + 3) → Fin d,
      M₀ (Fin.init s) * y (s (Fin.last (k + 2))) = (α • x) (s 0) * M₀ (Fin.tail s) := by
    intro s
    have h1 := hy s; have h2 := hx s
    rw [hM₁_eq (Fin.tail s)] at h2
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -h1 + h2
  obtain ⟨c, hc_ne, hu_ne, hM₀_pow⟩ :=
    tensor_shift_eq_imp_pow (k + 2) (by omega) M₀ (α • x) y hM₀_ne hy_ne hshift
  let u : Qudit d := α • x
  have hex_u : ∃ a₀ : Fin d, u a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  rcases hex_u with ⟨a₀, ha₀⟩
  have huu_mem : (fun p : Fin d × Fin d => u p.1 * u p.2) ∈ opKerQ h := by
    have hne01 : (0 : Fin (k + 2)) ≠ ⟨1, by omega⟩ := fun e => by
      have := congr_arg Fin.val e; simp at this
    have hsat := (applyTwoSiteQ_eq_zero_iff h hne01 M₀).mp
      (hM₀_gs 0 (by simp)) (fun _ => a₀)
    have hcoeff_ne : c * (u a₀) ^ k ≠ 0 := mul_ne_zero hc_ne (pow_ne_zero k ha₀)
    have hslice_eq : sliceQ M₀ 0 ⟨1, by omega⟩ (fun _ => a₀) =
        (c * (u a₀) ^ k) • (fun p : Fin d × Fin d => u p.1 * u p.2) := by
      ext ⟨a, b⟩
      simp only [sliceQ, hM₀_pow, Pi.smul_apply, smul_eq_mul]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : setTwoQ (fun _ : Fin (k + 2) => a₀) 0 ⟨1, by omega⟩ a b 0 = a := by simp [setTwoQ]
      have h1 : setTwoQ (fun _ : Fin (k + 2) => a₀) 0 ⟨1, by omega⟩ a b (Fin.succ 0) = b := by
        have hsucc : Fin.succ (0 : Fin (k + 1)) = (⟨1, by omega⟩ : Fin (k + 2)) := Fin.ext rfl
        rw [hsucc]; exact setTwoQ_second _ hne01 a b
      have hrest : ∀ i : Fin k, setTwoQ (fun _ : Fin (k + 2) => a₀) 0 ⟨1, by omega⟩ a b i.succ.succ = a₀ := by
        intro i
        have hne0 : i.succ.succ ≠ (0 : Fin (k + 2)) := by intro e; have := congr_arg Fin.val e; simp at this
        have hne1 : i.succ.succ ≠ (⟨1, by omega⟩ : Fin (k + 2)) := by intro e; have := congr_arg Fin.val e; simp at this
        simp only [setTwoQ, hne0, hne1, ↓reduceIte]
      rw [h0, h1]
      have hprod : ∏ i : Fin k, u (setTwoQ (fun _ : Fin (k + 2) => a₀) 0 ⟨1, by omega⟩ a b i.succ.succ) =
          (u a₀) ^ k := by
        calc ∏ i : Fin k, u (setTwoQ (fun _ : Fin (k + 2) => a₀) 0 ⟨1, by omega⟩ a b i.succ.succ)
            = ∏ _i : Fin k, u a₀ := Finset.prod_congr rfl fun i _ => congr_arg u (hrest i)
          _ = (u a₀) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [u, Pi.smul_apply, smul_eq_mul] at hprod ⊢
      rw [hprod]; ring
    rw [hslice_eq] at hsat
    have hinv := (opKerQ h).smul_mem (c * (u a₀) ^ k)⁻¹ hsat
    rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hinv
  exact ⟨⟨u, hu_ne, huu_mem⟩, fun M => isFF1DOpenQ_of_tensorSelf_mem hu_ne huu_mem M⟩

/-! ### Part 4: Period-2 Product States & Qubit-Subspace Rank-≤1 Theorem (ALL `d`) -/

/-- **Universal Period-2 Product-State Theorem (ALL `d ≥ 1`)**:
    If `u ≠ 0`, `v ≠ 0`, `u ⊗ v ∈ opKerQ h`, and `v ⊗ u ∈ opKerQ h`, then the alternating
    product state `|u v u v …⟩` witnesses `IsFF1DOpenQ h L` for EVERY `L : ℕ`! -/
theorem period2_prodState_imp_ff {d : ℕ} {h : TwoQuditOp d} {u v : Qudit d}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (fun p : Fin d × Fin d => u p.1 * v p.2) ∈ opKerQ h)
    (hvu : (fun p : Fin d × Fin d => v p.1 * u p.2) ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  intro L
  let vec : Fin L → Qudit d := fun i => if i.val % 2 = 0 then u else v
  refine ⟨prodStateQ vec, prodStateQ_ne_zero (fun i => by dsimp [vec]; split_ifs <;> assumption),
    fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
  rw [sliceQ_prodStateQ vec hne t]
  refine (opKerQ h).smul_mem _ ?_
  by_cases he : i.val % 2 = 0
  · have ho : (i.val + 1) % 2 ≠ 0 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => u p.1 * v p.2) := by ext ⟨a, b⟩; simp [vec, he, ho]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact huv
  · have he1 : (i.val + 1) % 2 = 0 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => v p.1 * u p.2) := by ext ⟨a, b⟩; simp [vec, he, he1]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact hvu

/-- **Universal Qubit-Subspace Rank-≤1 Product-State Theorem (ALL `d ≥ 2`)**:
    If there exists a 2-dimensional subspace `S ≤ Qudit d` such that
    `3 ≤ finrank (opKerQ h ⊓ tensorSubspace S S)` (i.e., `h` restricted to `S ⊗ S` has rank `≤ 1`),
    then `h` admits a product state `u ⊗ u ∈ opKerQ h` (`u ≠ 0`, `u ∈ S`), hence
    `∀ L, IsFF1DOpenQ h L`! -/
theorem qubit_subspace_dimK_ge_three_imp_prodState {d : ℕ} (h : TwoQuditOp d)
    (S : Submodule ℂ (Qudit d)) (hdimS : Module.finrank ℂ S = 2)
    (hdimK : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S)) :
    (∃ u : Qudit d, u ≠ 0 ∧ (fun p : Fin d × Fin d => u p.1 * u p.2) ∈ opKerQ h) ∧
    (∀ L : ℕ, IsFF1DOpenQ h L) := by
  classical
  let bS : Module.Basis (Fin 2) ℂ S := Module.finBasisOfFinrankEq ℂ S hdimS
  let e0 : Qudit d := (bS 0).val
  let e1 : Qudit d := (bS 1).val
  -- Embed `ℂ^2 ⊗ ℂ^2 → tensorSubspace S S` via `Φ(M) = ∑ i j, M (i, j) • (e_i ⊗ e_j)`.
  let emb : TwoQudit 2 →ₗ[ℂ] TwoQudit d :=
    { toFun := fun M p =>
        M (0, 0) * (e0 p.1 * e0 p.2) + M (0, 1) * (e0 p.1 * e1 p.2) +
        M (1, 0) * (e1 p.1 * e0 p.2) + M (1, 1) * (e1 p.1 * e1 p.2)
      map_add' := fun M₁ M₂ => by ext ⟨a, b⟩; simp; ring
      map_smul' := fun c M => by ext ⟨a, b⟩; simp; ring }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]; intro M hM0
    -- Obtain dual functionals `f0, f1` on `S` via `exists_isCompl`!
    obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
    let proj : Qudit d →ₗ[ℂ] S :=
      LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
    have hproj_id : ∀ u ∈ S, (proj u : Qudit d) = u := fun u hu => by
      have h1 : (Submodule.prodEquivOfIsCompl S S' hS').symm u = (⟨u, hu⟩, 0) :=
        (Submodule.prodEquivOfIsCompl S S' hS').injective (by
          rw [LinearEquiv.apply_symm_apply]; symm; change u + (0 : Qudit d) = u; exact add_zero u)
      change ((LinearMap.fst ℂ S S') ((Submodule.prodEquivOfIsCompl S S' hS').symm u) : Qudit d) = u
      rw [h1, LinearMap.fst_apply]
    let f (i : Fin 2) : Qudit d := fun a => bS.coord i (proj (Pi.single a 1))
    have hdot : ∀ i j : Fin 2, ∑ a : Fin d, f i a * (bS j : Qudit d) a = if i = j then 1 else 0 := by
      intro i j
      have hexp : (bS j : Qudit d) = ∑ a : Fin d, (bS j : Qudit d) a • Pi.single a (1 : ℂ) := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      have hlin : ∑ a : Fin d, f i a * (bS j : Qudit d) a = bS.coord i (proj (bS j : Qudit d)) := by
        conv_rhs => rw [hexp, map_sum, map_sum]
        simp only [f, map_smul, smul_eq_mul, mul_comm]
      rw [hlin]
      have hpj : proj (bS j : Qudit d) = bS j := Subtype.ext (hproj_id _ (bS j).2)
      rw [hpj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    ext ⟨i, j⟩
    have hsum : ∑ a : Fin d, ∑ b : Fin d, f i a * f j b * emb M (a, b) = 0 := by
      simp [hM0]
    have hcalc : ∑ a : Fin d, ∑ b : Fin d, f i a * f j b * emb M (a, b) = M (i, j) := by
      have hpair : ∀ (x y : Fin 2),
          ∑ a : Fin d, ∑ b : Fin d, f i a * f j b * ((bS x : Qudit d) a * (bS y : Qudit d) b) =
            (if i = x then (1 : ℂ) else 0) * (if j = y then 1 else 0) := by
        intro x y
        rw [← hdot i x, ← hdot j y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hsplit : ∑ a : Fin d, ∑ b : Fin d, f i a * f j b * emb M (a, b) =
          M (0, 0) * (∑ a : Fin d, ∑ b : Fin d, f i a * f j b * (e0 a * e0 b)) +
          M (0, 1) * (∑ a : Fin d, ∑ b : Fin d, f i a * f j b * (e0 a * e1 b)) +
          M (1, 0) * (∑ a : Fin d, ∑ b : Fin d, f i a * f j b * (e1 a * e0 b)) +
          M (1, 1) * (∑ a : Fin d, ∑ b : Fin d, f i a * f j b * (e1 a * e1 b)) := by
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsplit]
      change M (0, 0) * (∑ a, ∑ b, f i a * f j b * ((bS 0 : Qudit d) a * (bS 0 : Qudit d) b)) +
        M (0, 1) * (∑ a, ∑ b, f i a * f j b * ((bS 0 : Qudit d) a * (bS 1 : Qudit d) b)) +
        M (1, 0) * (∑ a, ∑ b, f i a * f j b * ((bS 1 : Qudit d) a * (bS 0 : Qudit d) b)) +
        M (1, 1) * (∑ a, ∑ b, f i a * f j b * ((bS 1 : Qudit d) a * (bS 1 : Qudit d) b)) = M (i, j)
      rw [hpair 0 0, hpair 0 1, hpair 1 0, hpair 1 1]
      fin_cases i <;> fin_cases j <;> simp
    rw [hcalc] at hsum; exact hsum
  have hrange_emb : LinearMap.range emb = tensorSubspace S S := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨M, rfl⟩
      rw [mem_tensorSubspace_iff_slices]; constructor
      · intro b
        have heq : (fun a => emb M (a, b)) =
            (M (0, 0) * e0 b + M (0, 1) * e1 b) • e0 + (M (1, 0) * e0 b + M (1, 1) * e1 b) • e1 := by
          ext a; simp [emb]; ring
        rw [heq]; exact S.add_mem (S.smul_mem _ (bS 0).2) (S.smul_mem _ (bS 1).2)
      · intro a
        have heq : (fun b => emb M (a, b)) =
            (M (0, 0) * e0 a + M (1, 0) * e1 a) • e0 + (M (0, 1) * e0 a + M (1, 1) * e1 a) • e1 := by
          ext b; simp [emb]; ring
        rw [heq]; exact S.add_mem (S.smul_mem _ (bS 0).2) (S.smul_mem _ (bS 1).2)
    · have h1 : Module.finrank ℂ (LinearMap.range emb) = 4 := by
        rw [LinearMap.finrank_range_of_inj hemb_inj]
        simp [TwoQudit]
      have h2 : Module.finrank ℂ (tensorSubspace S S) ≤ 4 := by
        -- `tensorSubspace S S` is spanned by the 4 tensors `e_i ⊗ e_j` (`i, j ∈ Fin 2`)!
        have hle : tensorSubspace S S ≤ LinearMap.range emb := by
          intro v hv
          rw [mem_tensorSubspace_iff_slices] at hv
          let g (b : Fin d) : S := ⟨fun a => v (a, b), hv.1 b⟩
          let r0 : S := ⟨fun b => bS.repr (g b) 0, by
            obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
            let proj : Qudit d →ₗ[ℂ] S :=
              LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
            have hproj_id : ∀ u ∈ S, (proj u : Qudit d) = u := fun u hu => by
              have h1 : (Submodule.prodEquivOfIsCompl S S' hS').symm u = (⟨u, hu⟩, 0) :=
                (Submodule.prodEquivOfIsCompl S S' hS').injective (by
                  rw [LinearEquiv.apply_symm_apply]; symm; change u + (0 : Qudit d) = u; exact add_zero u)
              change ((LinearMap.fst ℂ S S') ((Submodule.prodEquivOfIsCompl S S' hS').symm u) : Qudit d) = u
              rw [h1, LinearMap.fst_apply]
            let f0 : Qudit d := fun a => bS.coord 0 (proj (Pi.single a 1))
            have heq : (fun b => bS.repr (g b) 0) = ∑ a : Fin d, f0 a • (fun b => v (a, b)) := by
              ext b
              have hlin : ∑ a : Fin d, f0 a * v (a, b) = bS.coord 0 (proj (g b : Qudit d)) := by
                have hexp : (g b : Qudit d) = ∑ a : Fin d, v (a, b) • Pi.single a (1 : ℂ) := by
                  ext a'; simp [g, Finset.sum_apply, Pi.single_apply]
                conv_rhs => rw [hexp, map_sum, map_sum]
                simp only [f0, map_smul, smul_eq_mul, mul_comm]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [hlin]
              have hpg : proj (g b : Qudit d) = g b := Subtype.ext (hproj_id _ (g b).2)
              rw [hpg, Module.Basis.coord_apply]
            rw [heq]; exact Submodule.sum_mem _ fun a _ => S.smul_mem _ (hv.2 a)⟩
          let r1 : S := ⟨fun b => bS.repr (g b) 1, by
            obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
            let proj : Qudit d →ₗ[ℂ] S :=
              LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
            have hproj_id : ∀ u ∈ S, (proj u : Qudit d) = u := fun u hu => by
              have h1 : (Submodule.prodEquivOfIsCompl S S' hS').symm u = (⟨u, hu⟩, 0) :=
                (Submodule.prodEquivOfIsCompl S S' hS').injective (by
                  rw [LinearEquiv.apply_symm_apply]; symm; change u + (0 : Qudit d) = u; exact add_zero u)
              change ((LinearMap.fst ℂ S S') ((Submodule.prodEquivOfIsCompl S S' hS').symm u) : Qudit d) = u
              rw [h1, LinearMap.fst_apply]
            let f1 : Qudit d := fun a => bS.coord 1 (proj (Pi.single a 1))
            have heq : (fun b => bS.repr (g b) 1) = ∑ a : Fin d, f1 a • (fun b => v (a, b)) := by
              ext b
              have hlin : ∑ a : Fin d, f1 a * v (a, b) = bS.coord 1 (proj (g b : Qudit d)) := by
                have hexp : (g b : Qudit d) = ∑ a : Fin d, v (a, b) • Pi.single a (1 : ℂ) := by
                  ext a'; simp [g, Finset.sum_apply, Pi.single_apply]
                conv_rhs => rw [hexp, map_sum, map_sum]
                simp only [f1, map_smul, smul_eq_mul, mul_comm]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [hlin]
              have hpg : proj (g b : Qudit d) = g b := Subtype.ext (hproj_id _ (g b).2)
              rw [hpg, Module.Basis.coord_apply]
            rw [heq]; exact Submodule.sum_mem _ fun a _ => S.smul_mem _ (hv.2 a)⟩
          let M : TwoQudit 2 := fun p =>
            if p.1 = 0 then bS.repr r0 p.2 else bS.repr r1 p.2
          refine ⟨M, ?_⟩
          ext ⟨a, b⟩
          have hg := (bS.sum_repr (g b)).symm; rw [Fin.sum_univ_two] at hg
          have hga := congr_fun (congr_arg Subtype.val hg) a
          have hr0 := (bS.sum_repr r0).symm; rw [Fin.sum_univ_two] at hr0
          have hr1 := (bS.sum_repr r1).symm; rw [Fin.sum_univ_two] at hr1
          have hr0b := congr_fun (congr_arg Subtype.val hr0) b
          have hr1b := congr_fun (congr_arg Subtype.val hr1) b
          change v (a, b) = (r0 : Qudit d) b * e0 a + (r1 : Qudit d) b * e1 a at hga
          change (r0 : Qudit d) b = bS.repr r0 0 * e0 b + bS.repr r0 1 * e1 b at hr0b
          change (r1 : Qudit d) b = bS.repr r1 0 * e0 b + bS.repr r1 1 * e1 b at hr1b
          rw [hga, hr0b, hr1b]; simp [emb, M]; ring
        exact (Submodule.finrank_mono hle).trans h1.le
      have hge := Submodule.finrank_mono (show LinearMap.range emb ≤ tensorSubspace S S from by
        rintro _ ⟨M, rfl⟩; rw [mem_tensorSubspace_iff_slices]; constructor
        · intro b
          have heq : (fun a => emb M (a, b)) =
              (M (0, 0) * e0 b + M (0, 1) * e1 b) • e0 + (M (1, 0) * e0 b + M (1, 1) * e1 b) • e1 := by
            ext a; simp [emb]; ring
          rw [heq]; exact S.add_mem (S.smul_mem _ (bS 0).2) (S.smul_mem _ (bS 1).2)
        · intro a
          have heq : (fun b => emb M (a, b)) =
              (M (0, 0) * e0 a + M (1, 0) * e1 a) • e0 + (M (0, 1) * e0 a + M (1, 1) * e1 a) • e1 := by
            ext b; simp [emb]; ring
          rw [heq]; exact S.add_mem (S.smul_mem _ (bS 0).2) (S.smul_mem _ (bS 1).2))
      omega
  -- Pull back `opKerQ h ⊓ tensorSubspace S S` to a `≥ 3`-dimensional subspace `K2 ≤ TwoQudit 2`.
  let K2 : Submodule ℂ (TwoQudit 2) := (opKerQ h).comap emb
  have hK2_dim : 3 ≤ Module.finrank ℂ K2 := by
    have hmap : K2.map emb = opKerQ h ⊓ tensorSubspace S S := by
      rw [Submodule.map_comap_eq, hrange_emb, inf_comm]
    have heq := (Submodule.equivMapOfInjective emb hemb_inj K2).finrank_eq
    rw [hmap] at heq; rw [heq]; exact hdimK
  -- Any `≥ 3`-dimensional subspace `K2 ≤ TwoQudit 2` contains a nonzero `w ⊗ w` over algebraically closed `ℂ`!
  have hex_w : ∃ w : Qudit 2, w ≠ 0 ∧ (fun p : Fin 2 × Fin 2 => w p.1 * w p.2) ∈ K2 := by
    by_cases htop : K2 = ⊤
    · refine ⟨(![1, 0] : Qudit 2), fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (0 : Fin 2)), by rw [htop]; trivial⟩
    · have hdimK2_le3 : Module.finrank ℂ K2 ≤ 3 := by
        have hlt : Module.finrank ℂ K2 < Module.finrank ℂ (TwoQudit 2) := by
          have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
          rwa [finrank_top] at h1
        have h4 : Module.finrank ℂ (TwoQudit 2) = 4 := by simp [TwoQudit]
        omega
      have hdimK2_eq3 : Module.finrank ℂ K2 = 3 := by omega
      -- Find a single nonzero functional `φ : TwoQudit 2 →ₗ[ℂ] ℂ` vanishing on `K2` (so `M ∈ K2 ↔ φ M = 0`).
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl K2
      have hdimC : Module.finrank ℂ C = 1 := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hC
        have h4 : Module.finrank ℂ (TwoQudit 2) = 4 := by simp [TwoQudit]
        omega
      let bC : Module.Basis (Fin 1) ℂ C := Module.finBasisOfFinrankEq ℂ C hdimC
      let φ : TwoQudit 2 →ₗ[ℂ] ℂ :=
        bC.coord 0 ∘ₗ LinearMap.snd ℂ K2 C ∘ₗ (Submodule.prodEquivOfIsCompl K2 C hC).symm.toLinearMap
      have hker_φ : LinearMap.ker φ = K2 := by
        apply Submodule.eq_of_le_of_finrank_eq
        · intro M hM
          rw [LinearMap.mem_ker] at hM
          set pr := (Submodule.prodEquivOfIsCompl K2 C hC).symm M
          have hsum : (pr.1 : TwoQudit 2) + (pr.2 : TwoQudit 2) = M := by
            have := (Submodule.prodEquivOfIsCompl K2 C hC).apply_symm_apply M
            simpa [pr] using this
          have hpr2 : pr.2 = 0 := by
            have hr := (bC.sum_repr pr.2).symm; rw [Fin.sum_univ_one] at hr
            have h0 : bC.repr pr.2 0 = 0 := hM
            rw [h0, zero_smul] at hr; exact hr
          rw [hpr2, Submodule.coe_zero, add_zero] at hsum
          rw [← hsum]; exact pr.1.2
        · have hle_ker : K2 ≤ LinearMap.ker φ := by
            intro M hM
            have hpr : (Submodule.prodEquivOfIsCompl K2 C hC).symm M = (⟨M, hM⟩, 0) :=
              (Submodule.prodEquivOfIsCompl K2 C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
            change bC.coord 0 ((LinearMap.snd ℂ K2 C) ((Submodule.prodEquivOfIsCompl K2 C hC).symm M)) = 0
            rw [hpr, LinearMap.snd_apply, map_zero]
          have hne_φ : φ ≠ 0 := by
            intro h0
            have h1 := LinearMap.congr_fun h0 (bC 0).val
            have hpr : (Submodule.prodEquivOfIsCompl K2 C hC).symm (bC 0).val = (0, bC 0) :=
              (Submodule.prodEquivOfIsCompl K2 C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
            change bC.coord 0 ((LinearMap.snd ℂ K2 C) ((Submodule.prodEquivOfIsCompl K2 C hC).symm (bC 0).val)) = 0 at h1
            rw [hpr, LinearMap.snd_apply] at h1
            simp at h1
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have h4 : Module.finrank ℂ (TwoQudit 2) = 4 := by simp [TwoQudit]
          have hr_pos : 0 < Module.finrank ℂ (LinearMap.range φ) := by
            rw [Module.finrank_pos_iff]
            have hex : ∃ x, φ x ≠ 0 := by by_contra hall; push Not at hall; exact hne_φ (LinearMap.ext hall)
            rcases hex with ⟨x, hx⟩; exact ⟨⟨⟨φ x, x, rfl⟩, 0, fun e => hx (congr_arg Subtype.val e)⟩⟩
          have hr_le : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
            simpa using Submodule.finrank_le (LinearMap.range φ)
          omega
      -- Solve the single quadratic equation `φ (w ⊗ w) = a * w₀² + b * w₀ w₁ + c * w₁² = 0` over `ℂ`!
      let a := φ (Pi.single (0, 0) 1)
      let b := φ (Pi.single (0, 1) 1) + φ (Pi.single (1, 0) 1)
      let c := φ (Pi.single (1, 1) 1)
      have hφ_tens : ∀ w : Qudit 2,
          φ (fun p : Fin 2 × Fin 2 => w p.1 * w p.2) = a * (w 0 * w 0) + b * (w 0 * w 1) + c * (w 1 * w 1) := by
        intro w
        have hexp : (fun p : Fin 2 × Fin 2 => w p.1 * w p.2) =
            (w 0 * w 0) • Pi.single (0, 0) (1 : ℂ) +
            (w 0 * w 1) • Pi.single (0, 1) (1 : ℂ) +
            (w 1 * w 0) • Pi.single (1, 0) (1 : ℂ) +
            (w 1 * w 1) • Pi.single (1, 1) (1 : ℂ) := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
        rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul, a, b, c]; ring
      by_cases ha0 : a = 0
      · refine ⟨(![1, 0] : Qudit 2), fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (0 : Fin 2)), ?_⟩
        rw [← hker_φ, LinearMap.mem_ker, hφ_tens]; simp [ha0]
      · let Q : Polynomial ℂ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
        have hdeg : Q.degree ≠ 0 := by
          have h2 : Q.natDegree = 2 := by
            have hd2 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := by
              rw [Polynomial.natDegree_C_mul_X_pow 2 a ha0]
            have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree < 2 := by
              have h1 : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
                (Polynomial.natDegree_mul_le).trans (by simp)
              have h0 : (Polynomial.C c).natDegree ≤ 1 := by simp
              exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
            have hne_deg : (Polynomial.C a * Polynomial.X ^ 2).natDegree ≠
                (Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree := by omega
            have hassoc : Q = Polynomial.C a * Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c) := by
              simp [Q, add_assoc]
            rw [hassoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd2]
          intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
        obtain ⟨t, ht⟩ := IsAlgClosed.exists_root Q hdeg
        refine ⟨(![t, 1] : Qudit 2), fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (1 : Fin 2)), ?_⟩
        rw [← hker_φ, LinearMap.mem_ker, hφ_tens]
        have hq : a * t ^ 2 + b * t + c = 0 := by
          simpa [Q, Polynomial.IsRoot.def] using ht
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hq
  rcases hex_w with ⟨w, hw_ne, hw_mem⟩
  let u : Qudit d := w 0 • e0 + w 1 • e1
  have hu_ne : u ≠ 0 := by
    intro h0
    have hdep : w 0 • bS 0 + w 1 • bS 1 = 0 := Subtype.ext h0
    have hz := Fintype.linearIndependent_iff.mp bS.linearIndependent w (by rw [Fin.sum_univ_two]; exact hdep)
    exact hw_ne (funext hz)
  have huu_mem : (fun p : Fin d × Fin d => u p.1 * u p.2) ∈ opKerQ h := by
    have heq : emb (fun p : Fin 2 × Fin 2 => w p.1 * w p.2) = (fun p : Fin d × Fin d => u p.1 * u p.2) := by
      ext ⟨a, b⟩; simp [emb, u]; ring
    rw [← heq]; exact hw_mem
  exact ⟨⟨u, hu_ne, huu_mem⟩, fun L => isFF1DOpenQ_of_tensorSelf_mem hu_ne huu_mem L⟩

/-! ### Part 5: Unified Qutrit Rank-5 (`dim K = 4`), `g_3 = 3, g_4 = 3` Non-`so₃` Closure -/

/-- **Unified Qutrit Rank-5 (`dim K = 4`), Branch `g_3 = 3, g_4 = 3` Non-`so₃` Closure**:
    For ANY qutrit interaction `h` with `dim opKerQ h = 4`, `dim G_3(h) = 3`, `dim G_4(h) = 3`,
    and `IsFF1DOpenQ h 6`, if neither `algMulL 3` nor `algMulR 3` is a non-common-kernel singular
    matrix space (i.e., each side either admits an injective element OR has a common kernel
    `V · u_0 = 0` / `v_0 · V = 0`), then `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_dimK_four_g3_three_non_so3_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (h6 : IsFF1DOpenQ h 6)
    (hL_dich : (∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h) 3 z)) ∨
      (∃ W_L : Submodule ℂ (QState 3 (Fin 3)), W_L ≤ GroundSpace1DOpenQ h 3 ∧
        Module.finrank ℂ W_L ≤ 2 ∧
        ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ a : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.cons a t)) ∈ W_L))
    (hR_dich : (∃ z : Qudit 3, Function.Injective (algMulR (rowSpaceQ h) 3 z)) ∨
      (∃ W_R : Submodule ℂ (QState 3 (Fin 3)), W_R ≤ GroundSpace1DOpenQ h 3 ∧
        Module.finrank ℂ W_R ≤ 2 ∧
        ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ c : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.snoc t c)) ∈ W_R)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have h5 : IsFF1DOpenQ h 5 := isFF1DOpenQ_mono (by omega) h6
  rcases hL_dich with hL_inj | ⟨W_L, hWL_le, hWL_dim, hWL_mem⟩
  · rcases hR_dich with hR_inj | ⟨W_R, hWR_le, hWR_dim, hWR_mem⟩
    · -- Case 1: Both left and right admit injective elements → `qutrit_dimK_four_g3_three_inj_ff`!
      -- Translate `algMulR (rowSpaceQ h) 3 z` injectivity to `algMulL (rowSpaceQ (revOp h)) 3 z`!
      rcases hR_inj with ⟨z, hz_inj⟩
      have hR_rev : ∃ z' : Qudit 3, Function.Injective (algMulL (rowSpaceQ (revOp h)) 3 z') := by
        refine ⟨z, ?_⟩
        -- Use `rev_mem_groundSpace1DOpenQ` + `contractLast_surjective_of_algMulR_inj`!
        have hsurj := contractLast_surjective_of_algMulR_inj h hz_inj
        rw [injective_iff_map_eq_zero]; intro u hu
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal (rowSpaceQ (revOp h)) 3) u
        rw [algMulL_mkQ] at hu
        change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ (revOp h)) 4) (mulLQ z v) = 0 at hu
        rw [Submodule.Quotient.mk_eq_zero] at hu
        change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ (revOp h)) 3) v = 0
        rw [Submodule.Quotient.mk_eq_zero]
        by_contra hnm
        obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero (revOp h) hnm
        have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
        have hΦ_rev : (fun s : Fin 3 → Fin 3 => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ h 3 := by
          have := rev_mem_groundSpace1DOpenQ hΦ; rwa [hrr] at this
        obtain ⟨Ψ, hΨ, hΨ_eq⟩ := hsurj _ hΦ_rev
        have hΨ_rev : (fun s : Fin 4 → Fin 3 => Ψ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) 4 :=
          rev_mem_groundSpace1DOpenQ hΨ
        have hzero := dotProduct_eq_zero_of_mem_quadIdeal (revOp h) hu hΨ_rev
        apply hdot
        rw [← hzero]
        simp only [dotProduct, mulLQ]
        let e : (Fin 4 → Fin 3) ≃ Fin 3 × (Fin 3 → Fin 3) :=
          { toFun := fun s => (s 0, Fin.tail s)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun s => Fin.cons_self_tail s
            right_inv := fun p => by ext <;> simp }
        rw [Fintype.sum_equiv e _ (fun p => z p.1 * v p.2 * Ψ (fun i => Fin.cons (α := fun _ => Fin 3) p.1 p.2 i.rev))
          (fun s => by simp [e])]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 := hΨ_eq (fun i => s i.rev)
        have hrev_s : (fun i : Fin 3 => (fun j : Fin 3 => s j.rev) i.rev) = s := by funext i; simp
        rw [hrev_s] at h1
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hidx : (fun i : Fin 4 => Fin.cons (α := fun _ => Fin 3) a s i.rev) =
            Fin.snoc (α := fun _ => Fin 3) (fun i : Fin 3 => s i.rev) a := by
          funext i; fin_cases i <;> rfl
        rw [hidx]; ring
      exact qutrit_dimK_four_g3_three_inj_ff h hdimK hdim3 h6 hL_inj hR_rev
    · -- Case 2: Left injective, right common kernel → `injL3_and_ckR3_imp_ff`!
      exact injL3_and_ckR3_imp_ff h h5 W_R hWR_le hWR_dim hWR_mem hL_inj
  · rcases hR_dich with hR_inj | ⟨W_R, hWR_le, hWR_dim, hWR_mem⟩
    · -- Case 3: Left common kernel, right injective → `ckL3_and_injR3_imp_ff`!
      exact ckL3_and_injR3_imp_ff h h5 W_L hWL_le hWL_dim hWL_mem hR_inj
    · -- Case 4: Both sides common kernel → `two_sided_dim2_intersection_imp_prodState`!
      exact (two_sided_dim2_intersection_imp_prodState (L := 3) (by decide) h hdim3 (by rw [hdim4])
        W_L W_R hWL_le hWR_le hWL_dim hWR_dim hWL_mem hWR_mem).2

end PU2
