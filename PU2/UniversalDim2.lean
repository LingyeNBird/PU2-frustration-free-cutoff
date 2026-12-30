module

public import PU2.PlateauAndPeriodic

@[expose] public section


/-!
# PU2.UniversalDim2: Noncommutative Macaulay Growth Theorem at Dim 2 & Universal 2-Step Plateaus

This module establishes four flagship universal theorems valid for **ALL** local dimensions `d ≥ 1`,
**ALL** degrees `L ≥ 2`, and **ALL** two-qudit interactions `h : TwoQuditOp d` (zero `sorry`,
zero `native_decide`, zero custom axioms):

1. **Two-Step Twisted-Associative Plateau Theorem** (`two_step_twisted_assoc_plateau`,
   `two_step_twisted_assoc_plateau_right`, ALL `d ≥ 1`, ALL `L ≥ 2`):
   If `0 < dim G_L(h)`, some `z : Qudit d` makes `L_z : A_{L-1} → A_L` surjective (or `R_z`),
   and `dim G_L(h) ≤ dim G_{L+1}(h)`, then `h` admits a **globally nonzero finite-bond-dimension
   TI-MPS** ground state and `∀ M, IsFF1DOpenQ h M`!
   (Strictly strengthens `higher_twisted_assoc_plateau` from a 3-step condition `dim G_L ≤ dim G_{L+2}`
   down to a 2-step condition `dim G_L ≤ dim G_{L+1}`!)

2. **Universal Right-Factorization Product-State Lemma** (`right_factor_imp_prodState`,
   ALL `d ≥ 1`, ALL `L ≥ 2`):
   If every `Φ ∈ G_L(h)` factors as `Φ_0 ⊗ y` for a fixed `Φ_0 ∈ G_{L-1}(h)` and
   `IsFF1DOpenQ h (L + 1)`, then `∃ u ≠ 0` with `u ⊗ u ∈ opKerQ h` (hence FF across ALL 4 geometries!).

3. **Noncommutative Macaulay Theorem at Dimension 2** (`dim_groundSpace_eq_two_succ_le_two`,
   `dim_groundSpace_le_two_mono`, ALL `d ≥ 1`, ALL `L ≥ 2`):
   For EVERY `h : TwoQuditOp d` and EVERY `L ≥ 2`:
   - `dim G_L(h) = 2 → dim G_{L+1}(h) ≤ 2`
   - `dim G_L(h) ≤ 2 → ∀ M ≥ L, dim G_M(h) ≤ 2`!

4. **Universal 2-Step Dimension-2 Plateau Theorem** (`dim_groundSpace_eq_two_two_step_plateau`,
   ALL `d ≥ 1`, ALL `L ≥ 2`):
   If `dim G_L(h) = 2` and `2 ≤ dim G_{L+1}(h)`, then `h` admits a **globally nonzero
   finite-bond-dimension TI-MPS** ground state and `∀ M, IsFF1DOpenQ h M`!
   (Strictly strengthens `dim_groundSpace_eq_two_plateau` from 3 consecutive dim-2 steps down to 2,
   and simultaneously reproves & upgrades `dimK_eq_two_g3_ge_two_ff` with an explicit TI-MPS!)

5. **Immediate Qutrit Rank-5 (`dim K = 4`) Structural Closures**:
   - `dim_two_branch_closed`: any `h : TwoQuditOp d` with `IsFF1DOpenQ h 6` and `dim G_3 = 2` or
     `dim G_4 = 2` (or `dim G_5 = 2 ∧ 2 ≤ dim G_6`) is globally open FF with a TI-MPS!
   - `qutrit_dimK_four_g3_three_inj_ff`: for qutrit `dim K = 4`, `dim G_3 = 3`, `3 ≤ dim G_4`,
     `IsFF1DOpenQ h 6`, if both left and right `algMulL (·) 3 z` have an injective element, then
     `∀ L, IsFF1DOpenQ h L`!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Two-Step Twisted-Associative Plateau Theorem (`ALL d ≥ 1, ALL L ≥ 2`) -/

/-- Helper: `algMul_assoc_deg` holds for ALL `m : ℕ` (including `m = 0`), here exposed cleanly for `m ≥ 1`. -/
lemma algMul_assoc_all {d m : ℕ} (R : Submodule ℂ (TwoQudit d)) (x y : Qudit d) (u : QuadAlg R m) :
    algMulL R (m + 1) x (algMulR R m y u) = algMulR R (m + 1) y (algMulL R m x u) := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R m) u
  change (QuadIdeal R (m + 2)).mkQ (mulLQ x (mulRQ y φ)) =
    (QuadIdeal R (m + 2)).mkQ (mulRQ y (mulLQ x φ))
  congr 1; ext s
  simp only [mulLQ, mulRQ, LinearMap.coe_mk, AddHom.coe_mk]
  have hmid : Fin.init (Fin.tail s) = Fin.tail (Fin.init s) := by funext i; rfl
  have h0 : s (0 : Fin (m + 2)) = Fin.init s (0 : Fin (m + 1)) := by simp [Fin.init]
  have hlast : Fin.tail s (Fin.last m) = s (Fin.last (m + 1)) := by simp [Fin.tail]
  rw [hmid, h0, hlast]; ring

/-- **Two-Step Twisted-Associative Plateau Theorem (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    If `2 ≤ L`, `0 < dim G_L(h)`, some `z : Qudit d` makes `L_z : A_{L-1} → A_L` surjective,
    and `dim G_L(h) ≤ dim G_{L+1}(h)`, then `h` admits a globally nonzero finite-bond-dimension
    TI-MPS ground state and `∀ M, IsFF1DOpenQ h M`! -/
theorem two_step_twisted_assoc_plateau {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L))
    (z : Qudit d) (hsurj_prev : Function.Surjective (algMulL (rowSpaceQ h) (L - 1) z))
    (hdim1 : Module.finrank ℂ (GroundSpace1DOpenQ h L) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let R := rowSpaceQ h
  have hposA : 0 < Module.finrank ℂ (QuadAlg R (m + 1)) := by
    rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  have hdim1A : Module.finrank ℂ (QuadAlg R (m + 1)) ≤ Module.finrank ℂ (QuadAlg R (m + 2)) := by
    change Module.finrank ℂ (QuadAlg (rowSpaceQ h) (m + 1)) ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) (m + 2))
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, ← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact hdim1
  have hsurj : Function.Surjective (algMulL R (m + 1) z) :=
    algMulL_surjective_succ hm R z hsurj_prev
  have hle1 : Module.finrank ℂ (QuadAlg R (m + 2)) ≤ Module.finrank ℂ (QuadAlg R (m + 1)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL R (m + 1) z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    exact Nat.le_of_add_right_le hrn.le
  have heq1 : Module.finrank ℂ (QuadAlg R (m + 1)) = Module.finrank ℂ (QuadAlg R (m + 2)) := by omega
  have hinj : Function.Injective (algMulL R (m + 1) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq1).mpr hsurj
  let eL : QuadAlg R (m + 1) ≃ₗ[ℂ] QuadAlg R (m + 2) :=
    LinearEquiv.ofBijective (algMulL R (m + 1) z) ⟨hinj, hsurj⟩
  let ρ_raw (a : Fin d) : Module.End ℂ (QuadAlg R (m + 1)) :=
    eL.symm.toLinearMap.comp (algMulR R (m + 1) (Pi.single a 1))
  -- Key identity: `ρ_raw a (z · v) = v · e_a` for every `v ∈ A_m`!
  have hρ_on_zv : ∀ (a : Fin d) (v : QuadAlg R m),
      ρ_raw a (algMulL R m z v) = algMulR R m (Pi.single a 1) v := by
    intro a v
    apply hinj
    change eL (eL.symm (algMulR R (m + 1) (Pi.single a 1) (algMulL R m z v))) =
      algMulL R (m + 1) z (algMulR R m (Pi.single a 1) v)
    rw [eL.apply_symm_apply]
    exact (algMul_assoc_all R z (Pi.single a 1) v).symm
  -- Reversed quadratic relations `∑ r(a,b) (ρ_raw b * ρ_raw a) = 0` hold directly in `A_{m+2}` (NO `A_{m+3}` needed)!
  have hrel_raw : ∀ r ∈ R, ∑ p : Fin d × Fin d, r p • (ρ_raw p.2 * ρ_raw p.1) = 0 := by
    intro r hr
    apply LinearMap.ext; intro u
    obtain ⟨v, rfl⟩ := hsurj_prev u
    apply hinj
    rw [LinearMap.zero_apply, map_zero, LinearMap.sum_apply, map_sum]
    have hterm : ∀ p : Fin d × Fin d,
        algMulL R (m + 1) z ((r p • (ρ_raw p.2 * ρ_raw p.1)) (algMulL R m z v)) =
          r p • algMulR R (m + 1) (Pi.single p.2 1) (algMulR R m (Pi.single p.1 1) v) := by
      intro p
      rw [LinearMap.smul_apply, map_smul]; congr 1
      change algMulL R (m + 1) z (ρ_raw p.2 (ρ_raw p.1 (algMulL R m z v))) = _
      rw [hρ_on_zv p.1 v]
      change eL (eL.symm (algMulR R (m + 1) (Pi.single p.2 1) (algMulR R m (Pi.single p.1 1) v))) = _
      rw [eL.apply_symm_apply]
    have hsum_eq : (∑ p : Fin d × Fin d,
        algMulL R (m + 1) z ((r p • (ρ_raw p.2 * ρ_raw p.1)) (algMulL R m z v))) =
        ∑ p : Fin d × Fin d, r p • algMulR R (m + 1) (Pi.single p.2 1) (algMulR R m (Pi.single p.1 1) v) :=
      Finset.sum_congr rfl fun p _ => hterm p
    exact hsum_eq.trans (sum_algMulR_quadRel_eq_zero R hr v)
  -- `⨆ a, range (ρ_raw a) = ⊤`!
  have hspan_raw : (⨆ a : Fin d, LinearMap.range (ρ_raw a)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_mem : eL v ∈ (⨆ a : Fin d, LinearMap.range (algMulR R (m + 1) (Pi.single a 1))) := by
      rw [algMulR_iSup_range_eq_top]; trivial
    have hmap := Submodule.mem_map_of_mem (f := eL.symm.toLinearMap) hv_mem
    rw [Submodule.map_iSup] at hmap
    have heq_v : eL.symm.toLinearMap (eL v) = v := eL.symm_apply_apply v
    have hrange_eq : ∀ a : Fin d,
        (LinearMap.range (algMulR R (m + 1) (Pi.single a 1))).map eL.symm.toLinearMap =
          LinearMap.range (ρ_raw a) := fun a => (LinearMap.range_comp _ _).symm
    simp_rw [hrange_eq] at hmap
    rwa [heq_v] at hmap
  have hspan_word : ∀ n : ℕ,
      (⨆ (w : List (Fin d)) (_ : w.length = n), LinearMap.range (wordEnd ρ_raw w)) = ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [eq_top_iff]; intro v _
      exact Submodule.mem_iSup_of_mem [] (Submodule.mem_iSup_of_mem rfl ⟨v, rfl⟩)
    | succ n ih =>
      rw [eq_top_iff]; intro v _
      have hv1 : v ∈ (⨆ a : Fin d, LinearMap.range (ρ_raw a)) := by rw [hspan_raw]; trivial
      have hle_top : (⨆ a : Fin d, LinearMap.range (ρ_raw a)) ≤
          ⨆ (w : List (Fin d)) (_ : w.length = n + 1), LinearMap.range (wordEnd ρ_raw w) := by
        refine iSup_le fun a => ?_
        rintro _ ⟨u, rfl⟩
        have hu : u ∈ ⨆ (w : List (Fin d)) (_ : w.length = n), LinearMap.range (wordEnd ρ_raw w) := by
          rw [ih]; trivial
        have hmap := Submodule.mem_map_of_mem (f := ρ_raw a) hu
        rw [Submodule.map_iSup] at hmap
        have hle : (⨆ w : List (Fin d),
            (⨆ (_ : w.length = n), LinearMap.range (wordEnd ρ_raw w)).map (ρ_raw a)) ≤
            ⨆ (w : List (Fin d)) (_ : w.length = n + 1), LinearMap.range (wordEnd ρ_raw w) := by
          refine iSup_le fun w => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hw => ?_
          rw [← LinearMap.range_comp]
          have hlen : (a :: w).length = n + 1 := by simp [hw]
          exact le_iSup_of_le (a :: w) (le_iSup_of_le hlen le_rfl)
        exact hle hmap
      exact hle_top hv1
  let D := Module.finrank ℂ (QuadAlg R (m + 1))
  let bL : Module.Basis (Fin D) ℂ (QuadAlg R (m + 1)) :=
    Module.finBasisOfFinrankEq ℂ (QuadAlg R (m + 1)) rfl
  let M (a : Fin d) : Matrix (Fin D) (Fin D) ℂ := (LinearMap.toMatrix bL bL (ρ_raw a))ᵀ
  let ρ (a : Fin d) : Module.End ℂ (Fin D → ℂ) := Matrix.mulVecLin (M a)
  have hρ_rep : IsQuadRep h ρ := by
    intro r hr
    have hmat_raw : ∑ p : Fin d × Fin d,
        r p • (LinearMap.toMatrix bL bL (ρ_raw p.2) * LinearMap.toMatrix bL bL (ρ_raw p.1)) = 0 := by
      have h1 := congr_arg (LinearMap.toMatrix bL bL) (hrel_raw r hr)
      rw [map_sum, map_zero] at h1
      simpa only [map_smul, LinearMap.toMatrix_mul] using h1
    have hmat_T : ∑ p : Fin d × Fin d, r p • (M p.1 * M p.2) = 0 := by
      have hT := congr_arg Matrix.transpose hmat_raw
      rw [Matrix.transpose_sum, Matrix.transpose_zero] at hT
      simpa only [Matrix.transpose_smul, Matrix.transpose_mul, M] using hT
    apply LinearMap.ext; intro v
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have hlhs : (∑ p : Fin d × Fin d, (r p • (ρ p.1 * ρ p.2)) v) =
        (∑ p : Fin d × Fin d, r p • (M p.1 * M p.2)) *ᵥ v := by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [ρ, mul_apply_eq_comp, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    rw [hlhs, hmat_T, Matrix.zero_mulVec]
  have hword_mat : ∀ w : List (Fin d),
      LinearMap.toMatrix' (wordEnd ρ w.reverse) = (LinearMap.toMatrix bL bL (wordEnd ρ_raw w))ᵀ := by
    intro w
    induction w with
    | nil => simp [wordEnd]
    | cons a ws ih =>
      rw [List.reverse_cons, wordEnd_append]
      simp only [wordEnd, mul_one, LinearMap.toMatrix'_mul, LinearMap.toMatrix_mul,
        Matrix.transpose_mul, ih]
      congr 1
      ext i j; simp [ρ, M, LinearMap.toMatrix'_apply]
  have hex_nz_raw : ∃ w : List (Fin d), w.length = D ∧ wordEnd ρ_raw w ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ (w : List (Fin d)) (_ : w.length = D), LinearMap.range (wordEnd ρ_raw w)) = ⊥ := by
      rw [eq_bot_iff]; refine iSup_le fun w => iSup_le fun hw => by rw [hall w hw, LinearMap.range_zero]
    have hdim0 : Module.finrank ℂ (QuadAlg R (m + 1)) = 0 := by
      rw [← finrank_top, (hspan_word D).symm.trans hbot, finrank_bot]
    omega
  rcases hex_nz_raw with ⟨w, hwlen, hwnz⟩
  have hwnz_ρ : wordEnd ρ w.reverse ≠ 0 := by
    intro h0
    have hm0 := congr_arg LinearMap.toMatrix' h0
    rw [hword_mat w, map_zero] at hm0
    have hm1 : LinearMap.toMatrix bL bL (wordEnd ρ_raw w) = 0 := by
      have := congr_arg Matrix.transpose hm0; simpa using this
    exact hwnz ((LinearMap.toMatrix bL bL).injective (by rwa [map_zero]))
  have hex_simple : ∃ (D' : ℕ) (ρ' : Fin d → Module.End ℂ (Fin D' → ℂ)),
      IsQuadRep h ρ' ∧ IsSimpleQuadRep ρ' ∧ IsNontrivialQuadRep ρ' := by
    by_contra hno; push Not at hno
    exact hwnz_ρ (quadRep_jointly_nilpotent_of_no_simple h (fun n ρ' hr hs => hno n ρ' hr hs) D
      (V := Fin D → ℂ) (by simp) ρ hρ_rep w.reverse (by simp [hwlen]))
  rcases hex_simple with ⟨D', ρ', hrep', hsimp', hnt'⟩
  obtain ⟨A, l, r, hmem, hne⟩ := exists_ti_mps_of_nontrivial_simple_rep h ρ' hrep' hsimp' hnt'
  exact ⟨⟨D', A, l, r, hmem, hne⟩, fun M => ⟨mpsState A l r M, hne M, hmem M⟩⟩

/-- **Right-Handed Two-Step Twisted-Associative Plateau Theorem (ALL `d ≥ 1`, ALL `L ≥ 2`)**. -/
theorem two_step_twisted_assoc_plateau_right {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L))
    (z : Qudit d) (hsurj_prev : Function.Surjective (algMulR (rowSpaceQ h) (L - 1) z))
    (hdim1 : Module.finrank ℂ (GroundSpace1DOpenQ h L) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let R := rowSpaceQ h
  have hposA : 0 < Module.finrank ℂ (QuadAlg R (m + 1)) := by
    rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  have hdim1A : Module.finrank ℂ (QuadAlg R (m + 1)) ≤ Module.finrank ℂ (QuadAlg R (m + 2)) := by
    change Module.finrank ℂ (QuadAlg (rowSpaceQ h) (m + 1)) ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) (m + 2))
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, ← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact hdim1
  have hsurj : Function.Surjective (algMulR R (m + 1) z) :=
    algMulR_surjective_succ hm R z hsurj_prev
  have hle1 : Module.finrank ℂ (QuadAlg R (m + 2)) ≤ Module.finrank ℂ (QuadAlg R (m + 1)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulR R (m + 1) z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    exact Nat.le_of_add_right_le hrn.le
  have heq1 : Module.finrank ℂ (QuadAlg R (m + 1)) = Module.finrank ℂ (QuadAlg R (m + 2)) := by omega
  have hinj : Function.Injective (algMulR R (m + 1) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq1).mpr hsurj
  let eR : QuadAlg R (m + 1) ≃ₗ[ℂ] QuadAlg R (m + 2) :=
    LinearEquiv.ofBijective (algMulR R (m + 1) z) ⟨hinj, hsurj⟩
  let ρ (a : Fin d) : Module.End ℂ (QuadAlg R (m + 1)) :=
    eR.symm.toLinearMap.comp (algMulL R (m + 1) (Pi.single a 1))
  have hρ_on_vz : ∀ (a : Fin d) (v : QuadAlg R m),
      ρ a (algMulR R m z v) = algMulL R m (Pi.single a 1) v := by
    intro a v
    apply hinj
    change eR (eR.symm (algMulL R (m + 1) (Pi.single a 1) (algMulR R m z v))) =
      algMulR R (m + 1) z (algMulL R m (Pi.single a 1) v)
    rw [eR.apply_symm_apply]
    exact algMul_assoc_all R (Pi.single a 1) z v
  have hρ_rep : IsQuadRep h ρ := by
    intro r hr
    apply LinearMap.ext; intro u
    obtain ⟨v, rfl⟩ := hsurj_prev u
    apply hinj
    rw [LinearMap.zero_apply, map_zero, LinearMap.sum_apply, map_sum]
    have hterm : ∀ p : Fin d × Fin d,
        algMulR R (m + 1) z ((r p • (ρ p.1 * ρ p.2)) (algMulR R m z v)) =
          r p • algMulL R (m + 1) (Pi.single p.1 1) (algMulL R m (Pi.single p.2 1) v) := by
      intro p
      rw [LinearMap.smul_apply, map_smul]; congr 1
      change algMulR R (m + 1) z (ρ p.1 (ρ p.2 (algMulR R m z v))) = _
      rw [hρ_on_vz p.2 v]
      change eR (eR.symm (algMulL R (m + 1) (Pi.single p.1 1) (algMulL R m (Pi.single p.2 1) v))) = _
      rw [eR.apply_symm_apply]
    have hsum_eq : (∑ p : Fin d × Fin d,
        algMulR R (m + 1) z ((r p • (ρ p.1 * ρ p.2)) (algMulR R m z v))) =
        ∑ p : Fin d × Fin d, r p • algMulL R (m + 1) (Pi.single p.1 1) (algMulL R m (Pi.single p.2 1) v) :=
      Finset.sum_congr rfl fun p _ => hterm p
    exact hsum_eq.trans (sum_algMulL_quadRel_eq_zero R hr v)
  have hspan : (⨆ a : Fin d, LinearMap.range (ρ a)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_mem : eR v ∈ (⨆ a : Fin d, LinearMap.range (algMulL R (m + 1) (Pi.single a 1))) := by
      rw [algMulL_iSup_range_eq_top]; trivial
    have hmap := Submodule.mem_map_of_mem (f := eR.symm.toLinearMap) hv_mem
    rw [Submodule.map_iSup] at hmap
    have heq_v : eR.symm.toLinearMap (eR v) = v := eR.symm_apply_apply v
    have hrange_eq : ∀ a : Fin d,
        (LinearMap.range (algMulL R (m + 1) (Pi.single a 1))).map eR.symm.toLinearMap =
          LinearMap.range (ρ a) := fun a => (LinearMap.range_comp _ _).symm
    simp_rw [hrange_eq] at hmap
    rwa [heq_v] at hmap
  have hspan_word : ∀ n : ℕ,
      (⨆ (w : List (Fin d)) (_ : w.length = n), LinearMap.range (wordEnd ρ w)) = ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [eq_top_iff]; intro v _
      exact Submodule.mem_iSup_of_mem [] (Submodule.mem_iSup_of_mem rfl ⟨v, rfl⟩)
    | succ n ih =>
      rw [eq_top_iff]; intro v _
      have hv1 : v ∈ (⨆ a : Fin d, LinearMap.range (ρ a)) := by rw [hspan]; trivial
      have hle_top : (⨆ a : Fin d, LinearMap.range (ρ a)) ≤
          ⨆ (w : List (Fin d)) (_ : w.length = n + 1), LinearMap.range (wordEnd ρ w) := by
        refine iSup_le fun a => ?_
        rintro _ ⟨u, rfl⟩
        have hu : u ∈ ⨆ (w : List (Fin d)) (_ : w.length = n), LinearMap.range (wordEnd ρ w) := by
          rw [ih]; trivial
        have hmap := Submodule.mem_map_of_mem (f := ρ a) hu
        rw [Submodule.map_iSup] at hmap
        have hle : (⨆ w : List (Fin d),
            (⨆ (_ : w.length = n), LinearMap.range (wordEnd ρ w)).map (ρ a)) ≤
            ⨆ (w : List (Fin d)) (_ : w.length = n + 1), LinearMap.range (wordEnd ρ w) := by
          refine iSup_le fun w => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hw => ?_
          rw [← LinearMap.range_comp]
          have hlen : (a :: w).length = n + 1 := by simp [hw]
          exact le_iSup_of_le (a :: w) (le_iSup_of_le hlen le_rfl)
        exact hle hmap
      exact hle_top hv1
  let D := Module.finrank ℂ (QuadAlg R (m + 1))
  have hex_nz : ∃ w : List (Fin d), w.length = D ∧ wordEnd ρ w ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ (w : List (Fin d)) (_ : w.length = D), LinearMap.range (wordEnd ρ w)) = ⊥ := by
      rw [eq_bot_iff]; refine iSup_le fun w => iSup_le fun hw => by rw [hall w hw, LinearMap.range_zero]
    have hdim0 : Module.finrank ℂ (QuadAlg R (m + 1)) = 0 := by
      rw [← finrank_top, (hspan_word D).symm.trans hbot, finrank_bot]
    omega
  rcases hex_nz with ⟨w, hwlen, hwnz⟩
  have hex_simple : ∃ (D' : ℕ) (ρ' : Fin d → Module.End ℂ (Fin D' → ℂ)),
      IsQuadRep h ρ' ∧ IsSimpleQuadRep ρ' ∧ IsNontrivialQuadRep ρ' := by
    by_contra hno; push Not at hno
    exact hwnz (quadRep_jointly_nilpotent_of_no_simple h (fun n ρ' hr hs => hno n ρ' hr hs) D
      rfl ρ hρ_rep w hwlen)
  rcases hex_simple with ⟨D', ρ', hrep', hsimp', hnt'⟩
  obtain ⟨A, l, r, hmem, hne⟩ := exists_ti_mps_of_nontrivial_simple_rep h ρ' hrep' hsimp' hnt'
  exact ⟨⟨D', A, l, r, hmem, hne⟩, fun M => ⟨mpsState A l r M, hne M, hmem M⟩⟩

/-! ### Part 2: Universal Right-Factorization Product-State Lemma (`ALL d ≥ 1, ALL L ≥ 2`) -/

/-- Helper: `Fin.snoc (Fin.tail t) c = Fin.tail (Fin.snoc t c)` for any `t : Fin (m + 1) → α`. -/
private lemma tail_snoc_eq {α : Type*} {m : ℕ} (t : Fin (m + 1) → α) (c : α) :
    Fin.tail (Fin.snoc (α := fun _ => α) t c) = Fin.snoc (α := fun _ => α) (Fin.tail t) c := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.tail, Fin.succ_last]
  · intro j
    rw [Fin.snoc_castSucc]
    change Fin.snoc (α := fun _ => α) t c (Fin.castSucc j.succ) = t j.succ
    rw [Fin.snoc_castSucc]

/-- Helper: `Fin.init (Fin.cons a t) = Fin.cons a (Fin.init t)` for any `t : Fin (m + 1) → α`. -/
private lemma init_cons_eq {α : Type*} {m : ℕ} (a : α) (t : Fin (m + 1) → α) :
    Fin.init (Fin.cons (α := fun _ => α) a t) = Fin.cons (α := fun _ => α) a (Fin.init t) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.init]
  · intro j; simp [Fin.init]

/-- Helper: `Fin.snoc t c 0 = t 0` for any `t : Fin (m + 1) → α`. -/
private lemma snoc_zero_eq {α : Type*} {m : ℕ} (t : Fin (m + 1) → α) (c : α) :
    Fin.snoc (α := fun _ => α) t c 0 = t 0 :=
  Fin.snoc_castSucc (α := fun _ => α) c t (0 : Fin (m + 1))

/-- Helper: `Fin.cons a t (Fin.last (m + 1)) = t (Fin.last m)`. -/
private lemma cons_last_eq {α : Type*} {m : ℕ} (a : α) (t : Fin (m + 1) → α) :
    Fin.cons (α := fun _ => α) a t (Fin.last (m + 1)) = t (Fin.last m) := rfl

/-- **Universal Right-Factorization Product-State Lemma (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    If `2 ≤ L`, `IsFF1DOpenQ h (L + 1)`, and there exists `Φ₀ : QState d (Fin (L - 1))` such that
    every `Φ ∈ G_L(h)` factors as `Φ(s) = Φ₀(init s) * y(s (last (L - 1)))` for some `y : Qudit d`,
    then there exists a nonzero `u : Qudit d` with `u ⊗ u ∈ opKerQ h` (hence FF across ALL 4 geometries!). -/
theorem right_factor_imp_prodState {d k : ℕ} (h : TwoQuditOp d)
    (Φ₀ : QState d (Fin (k + 1)))
    (hfac : ∀ Φ ∈ GroundSpace1DOpenQ h (k + 2), ∃ y : Qudit d,
      ∀ s : Fin (k + 2) → Fin d, Φ s = Φ₀ (Fin.init s) * y (s (Fin.last (k + 1))))
    (hL1 : IsFF1DOpenQ h (k + 3)) :
    ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  classical
  rcases hL1 with ⟨Ψ, hΨ_ne, hΨ_mem⟩
  -- For every `c`, left `(k+2)`-window `Ψ (snoc · c) ∈ G_{k+2}` factors as `Φ₀ ⊗ B(·, c)`.
  choose B hB using fun c : Fin d => hfac (fun t => Ψ (Fin.snoc t c)) (snoc_mem_groundSpace1DOpenQ hΨ_mem c)
  -- For every `a`, right `(k+2)`-window `Ψ (cons a ·) ∈ G_{k+2}` factors as `Φ₀ ⊗ C(a, ·)`.
  choose C hC using fun a : Fin d => hfac (fun t => Ψ (Fin.cons a t)) (cons_mem_groundSpace1DOpenQ hΨ_mem a)
  -- Pick `s₀ : Fin (k + 3) → Fin d` with `Ψ s₀ ≠ 0`.
  have hex_s₀ : ∃ s₀ : Fin (k + 3) → Fin d, Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex_s₀ with ⟨s₀, hs₀_nz⟩
  let a₀ : Fin d := s₀ 0
  let c₀ : Fin d := s₀ (Fin.last (k + 2))
  let t₀ : Fin (k + 2) → Fin d := Fin.tail s₀
  let r₀ : Fin (k + 1) → Fin d := Fin.init (Fin.init s₀)
  -- Check both factorizations on `s₀`:
  have hs₀_B : Ψ s₀ = Φ₀ r₀ * B c₀ (Fin.init s₀ (Fin.last (k + 1))) := by
    have h1 := hB c₀ (Fin.init s₀)
    simpa [c₀, r₀, Fin.snoc_init_self] using h1
  have hs₀_C : Ψ s₀ = Φ₀ (Fin.init t₀) * C a₀ c₀ := by
    have h1 := hC a₀ t₀
    have htl : t₀ (Fin.last (k + 1)) = c₀ := rfl
    rw [htl] at h1
    simpa [a₀, t₀, Fin.cons_self_tail] using h1
  have hΦ₀_r₀_ne : Φ₀ r₀ ≠ 0 := fun h0 => hs₀_nz (by rw [hs₀_B, h0, zero_mul])
  have hB_ne : B c₀ (Fin.init s₀ (Fin.last (k + 1))) ≠ 0 := fun h0 => hs₀_nz (by rw [hs₀_B, h0, mul_zero])
  have hC_ne : C a₀ c₀ ≠ 0 := fun h0 => hs₀_nz (by rw [hs₀_C, h0, mul_zero])
  -- Define `u : Qudit d := (C a₀ c₀)⁻¹ • B c₀`; then `u ≠ 0` and `Φ₀(t) = Φ₀(cons a₀ (init t)) * u(t last)`!
  let u : Qudit d := (C a₀ c₀)⁻¹ • B c₀
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (Fin.init s₀ (Fin.last (k + 1)))
    simp only [u, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    exact mul_ne_zero (inv_ne_zero hC_ne) hB_ne h1
  have hΦ₀_rec : ∀ t : Fin (k + 1) → Fin d,
      Φ₀ t = Φ₀ (Fin.cons a₀ (Fin.init t)) * u (t (Fin.last k)) := by
    intro t
    let s : Fin (k + 3) → Fin d := Fin.cons a₀ (Fin.snoc t c₀)
    have h1 := hB c₀ (Fin.cons a₀ t)
    have h2 := hC a₀ (Fin.snoc t c₀)
    have hs_eq1 : Fin.snoc (Fin.cons a₀ t) c₀ = s := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [s]
      · intro j
        refine Fin.cases ?_ ?_ j
        · rw [Fin.snoc_castSucc]; simp [s]
        · intro j'; rw [Fin.snoc_castSucc]; simp [s, Fin.snoc_castSucc]
    rw [hs_eq1] at h1
    have hinit1 : Fin.init (Fin.cons (α := fun _ => Fin d) a₀ t) =
        Fin.cons (α := fun _ => Fin d) a₀ (Fin.init t) := by
      funext i; refine Fin.cases (by simp [Fin.init]) (fun j => by simp [Fin.init]) i
    have hlast1 : Fin.cons (α := fun _ => Fin d) a₀ t (Fin.last (k + 1)) = t (Fin.last k) := rfl
    rw [hinit1, hlast1] at h1
    have hinit2 : Fin.init (Fin.snoc (α := fun _ => Fin d) t c₀) = t := by simp
    have hlast2 : Fin.snoc (α := fun _ => Fin d) t c₀ (Fin.last (k + 1)) = c₀ := by simp
    rw [hinit2, hlast2] at h2
    have heq : Φ₀ t * C a₀ c₀ = Φ₀ (Fin.cons a₀ (Fin.init t)) * B c₀ (t (Fin.last k)) :=
      h2.symm.trans h1
    simp only [u, Pi.smul_apply, smul_eq_mul]
    field_simp [hC_ne]
    linear_combination heq
  -- Now look at `Φ := fun t => Ψ (Fin.snoc t c₀) ∈ G_{k+2}(h)` (which equals `Φ₀ ⊗ B c₀`),
  -- and take its LAST bond `(k, k+1)` at background `w := Fin.snoc (Fin.snoc (Fin.tail r₀) a₀) a₀`!
  -- Wait: use background `w` whose first `k` entries are `Fin.tail r₀`!
  -- Check: `Fin.cons a₀ (Fin.tail r₀)`? Wait: `r₀ = Fin.init (Fin.init s₀)` ALREADY has `r₀ 0 = s₀ 0 = a₀`!
  have hr₀_0 : r₀ 0 = a₀ := rfl
  have hr₀_eq : Fin.cons a₀ (Fin.tail r₀) = r₀ := by
    rw [← hr₀_0]; exact Fin.cons_self_tail r₀
  let Φ : QState d (Fin (k + 2)) := fun t => Ψ (Fin.snoc t c₀)
  have hΦ_mem : Φ ∈ GroundSpace1DOpenQ h (k + 2) := snoc_mem_groundSpace1DOpenQ hΨ_mem c₀
  let ik : Fin (k + 2) := ⟨k, by omega⟩
  let ik1 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hne_k : ik ≠ ik1 := by intro e; have := congr_arg Fin.val e; dsimp [ik, ik1] at this; omega
  let w : Fin (k + 2) → Fin d := Fin.snoc (Fin.snoc (Fin.tail r₀) a₀) a₀
  have hsat := ((applyTwoSiteQ_eq_zero_iff h hne_k Φ).mp (hΦ_mem ik (by dsimp [ik]; omega))) w
  have hslice : sliceQ Φ ik ik1 w = (Φ₀ r₀ * C a₀ c₀) • tensorVecQ u u := by
    ext ⟨x, y⟩
    simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
    have hset : setTwoQ w ik ik1 x y = Fin.snoc (Fin.snoc (Fin.tail r₀) x) y := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]
        have h1 : Fin.last (k + 1) = ik1 := Fin.ext rfl
        rw [h1]; simp [setTwoQ, hne_k.symm]
      · intro j'
        refine Fin.lastCases ?_ ?_ j'
        · rw [Fin.snoc_castSucc, Fin.snoc_last]
          have h1 : Fin.castSucc (Fin.last k) = ik := Fin.ext rfl
          rw [h1]; simp [setTwoQ]
        · intro j''
          have h1 : Fin.castSucc (Fin.castSucc j'') ≠ ik := by
            intro e; have := congr_arg Fin.val e; dsimp [ik] at this; omega
          have h2 : Fin.castSucc (Fin.castSucc j'') ≠ ik1 := by
            intro e; have := congr_arg Fin.val e; dsimp [ik1] at this; omega
          simp [setTwoQ, h1, h2, w, Fin.snoc_castSucc]
    rw [hset]
    have hΦ_val := hB c₀ (Fin.snoc (Fin.snoc (Fin.tail r₀) x) y)
    change Φ (Fin.snoc (Fin.snoc (Fin.tail r₀) x) y) = _ at hΦ_val
    rw [hΦ_val, Fin.init_snoc, Fin.snoc_last]
    rw [hΦ₀_rec (Fin.snoc (Fin.tail r₀) x), Fin.init_snoc, Fin.snoc_last, hr₀_eq]
    simp only [u, Pi.smul_apply, smul_eq_mul]
    field_simp [hC_ne]
  rw [hslice] at hsat
  have hcoeff : Φ₀ r₀ * C a₀ c₀ ≠ 0 := mul_ne_zero hΦ₀_r₀_ne hC_ne
  refine ⟨u, hu_ne, ?_⟩
  have hsm := (opKerQ h).smul_mem (Φ₀ r₀ * C a₀ c₀)⁻¹ hsat
  rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm

/-! ### Part 3: Noncommutative Macaulay Growth Theorem at Dimension 2 (`ALL d ≥ 1, ALL L ≥ 2`) -/

/-- Helper: contracting the last site of `Φ ∈ G_{L+1}` against a vector `f : Qudit d` preserves `G_L`. -/
private lemma contractLast_mem_groundSpace {d L : ℕ} {h : TwoQuditOp d}
    {Φ : QState d (Fin (L + 1))} (hΦ : Φ ∈ GroundSpace1DOpenQ h (L + 1)) (f : Qudit d) :
    (fun r : Fin L → Fin d => ∑ c : Fin d, f c * Φ (Fin.snoc r c)) ∈ GroundSpace1DOpenQ h L := by
  have heq : (fun r : Fin L → Fin d => ∑ c : Fin d, f c * Φ (Fin.snoc r c)) =
      ∑ c : Fin d, f c • (fun r : Fin L → Fin d => Φ (Fin.snoc r c)) := by
    ext r; simp [Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (snoc_mem_groundSpace1DOpenQ hΦ c)

/-- Helper: given two linearly independent vectors `y₀, y₁ : Qudit d`, there exist dual vectors
    `f₀, f₁ : Qudit d` with `f₀ ⬝ᵥ y₀ = 1`, `f₀ ⬝ᵥ y₁ = 0`, `f₁ ⬝ᵥ y₀ = 0`, `f₁ ⬝ᵥ y₁ = 1`. -/
private lemma exists_dual_dot_pair {d : ℕ} {y₀ y₁ : Qudit d} (hli : LinearIndependent ℂ ![y₀, y₁]) :
    ∃ f₀ f₁ : Qudit d,
      (∑ c : Fin d, f₀ c * y₀ c = 1) ∧ (∑ c : Fin d, f₀ c * y₁ c = 0) ∧
      (∑ c : Fin d, f₁ c * y₀ c = 0) ∧ (∑ c : Fin d, f₁ c * y₁ c = 1) := by
  classical
  let S : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![y₀, y₁])
  let b : Module.Basis (Fin 2) ℂ S := Module.Basis.span hli
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  let proj : Qudit d →ₗ[ℂ] S :=
    LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
  let φ₀ : Qudit d →ₗ[ℂ] ℂ := b.coord 0 ∘ₗ proj
  let φ₁ : Qudit d →ₗ[ℂ] ℂ := b.coord 1 ∘ₗ proj
  have hproj_y : ∀ i : Fin 2, proj (![y₀, y₁] i) = b i := by
    intro i
    have hiS : ![y₀, y₁] i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have heq : (Submodule.prodEquivOfIsCompl S S' hS').symm (![y₀, y₁] i) = (⟨![y₀, y₁] i, hiS⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl S S' hS').injective
      rw [LinearEquiv.apply_symm_apply]
      symm; change ![y₀, y₁] i + (0 : Qudit d) = ![y₀, y₁] i; exact add_zero _
    change (LinearMap.fst ℂ S S') ((Submodule.prodEquivOfIsCompl S S' hS').symm (![y₀, y₁] i)) = b i
    rw [heq, LinearMap.fst_apply]
    apply Subtype.ext
    change ![y₀, y₁] i = ((Module.Basis.span hli) i : Qudit d)
    rw [Module.Basis.span_apply]
  have hsum_eval : ∀ (φ : Qudit d →ₗ[ℂ] ℂ) (v : Qudit d),
      ∑ c : Fin d, φ (Pi.single c 1) * v c = φ v := by
    intro φ v
    have hv : v = ∑ c : Fin d, v c • Pi.single c (1 : ℂ) := by
      ext c'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun c => φ₀ (Pi.single c 1), fun c => φ₁ (Pi.single c 1), ?_, ?_, ?_, ?_⟩
  · rw [hsum_eval]; change b.coord 0 (proj (![y₀, y₁] 0)) = 1; rw [hproj_y 0]; simp
  · rw [hsum_eval]; change b.coord 0 (proj (![y₀, y₁] 1)) = 0; rw [hproj_y 1]; simp
  · rw [hsum_eval]; change b.coord 1 (proj (![y₀, y₁] 0)) = 0; rw [hproj_y 0]; simp
  · rw [hsum_eval]; change b.coord 1 (proj (![y₀, y₁] 1)) = 1; rw [hproj_y 1]; simp

/-- Helper: same common-kernel lemma as `common_ker_dim2_general`, generalized cleanly to `U = Fin 2 → ℂ`. -/
private lemma common_ker_fin2 {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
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

/-- **Noncommutative Macaulay Theorem at Dimension 2 (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    For EVERY two-qudit operator `h : TwoQuditOp d` and EVERY chain length `L ≥ 2`,
    `dim G_L(h) = 2 → dim G_{L+1}(h) ≤ 2`! -/
theorem dim_groundSpace_eq_two_succ_le_two {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 2) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  change ¬ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) ≤ 2 at hgt
  have hge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) := by omega
  let bL : Module.Basis (Fin 2) ℂ (GroundSpace1DOpenQ h (k + 2)) :=
    Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h (k + 2)) hdimL
  let Φ₀ : QState d (Fin (k + 2)) := (bL 0).val
  let Φ₁ : QState d (Fin (k + 2)) := (bL 1).val
  let bL1 := Module.finBasis ℂ (GroundSpace1DOpenQ h (k + 3))
  let Ψ : Fin 3 → GroundSpace1DOpenQ h (k + 3) := fun r => bL1 ⟨r.val, by omega⟩
  -- Decompose each `Ψ r (cons a t) = x0 r a * Φ₀ t + x1 r a * Φ₁ t`.
  let x0 (r : Fin 3) : Qudit d := fun a =>
    bL.repr ⟨fun t => (Ψ r).val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (Ψ r).2 a⟩ 0
  let x1 (r : Fin 3) : Qudit d := fun a =>
    bL.repr ⟨fun t => (Ψ r).val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (Ψ r).2 a⟩ 1
  have hΨ_eq : ∀ (r : Fin 3) (s : Fin (k + 3) → Fin d),
      (Ψ r).val s = x0 r (s 0) * Φ₀ (Fin.tail s) + x1 r (s 0) * Φ₁ (Fin.tail s) := by
    intro r s
    have h1 := (bL.sum_repr ⟨fun t => (Ψ r).val (Fin.cons (s 0) t),
      cons_mem_groundSpace1DOpenQ (Ψ r).2 (s 0)⟩).symm
    rw [Fin.sum_univ_two] at h1
    have h2 := congr_fun (congr_arg Subtype.val h1) (Fin.tail s)
    simpa [x0, x1, Φ₀, Φ₁, Fin.cons_self_tail] using h2
  -- The 3 pairs `(x0 r, x1 r) ∈ Qudit d × Qudit d` are linearly independent!
  have hp_li : LinearIndependent ℂ (fun r : Fin 3 => (x0 r, x1 r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : ∑ r : Fin 3, g r • x0 r = 0 := by
      simpa [Prod.fst_sum] using congr_arg Prod.fst hg
    have hg1 : ∑ r : Fin 3, g r • x1 r = 0 := by
      simpa [Prod.snd_sum] using congr_arg Prod.snd hg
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
    -- Express `∑ r : Fin 3, g r • bL1 ⟨r.val, _⟩ = 0` in terms of `bL1`!
    have hsum : ∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))),
        (if hi : i.val < 3 then g ⟨i.val, hi⟩ else 0) • bL1 i = 0 := by
      have hsub : (∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))),
          (if hi : i.val < 3 then g ⟨i.val, hi⟩ else 0) • bL1 i) = ∑ r : Fin 3, g r • Ψ r := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun r : Fin 3 => (⟨r.val, by omega⟩ : Fin _)) Finset.univ))]
        · rw [Finset.sum_image (fun _ _ _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))]
          refine Finset.sum_congr rfl fun r _ => by simp [Ψ]
        · intro i _ hni
          have hge : ¬ (i.val < 3) := fun hlt => hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hge]
      rw [hsub, hΨ_lin]
    have hzero := Fintype.linearIndependent_iff.mp bL1.linearIndependent _ hsum
    intro r
    have hr := hzero ⟨r.val, by omega⟩
    simpa [r.isLt] using hr
  -- Define last-site contraction maps `m0(f), m1(f) : QState d (Fin (k + 1))`.
  let m0 (f : Qudit d) : QState d (Fin (k + 1)) := fun r => ∑ c : Fin d, f c * Φ₀ (Fin.snoc r c)
  let m1 (f : Qudit d) : QState d (Fin (k + 1)) := fun r => ∑ c : Fin d, f c * Φ₁ (Fin.snoc r c)
  -- Define `F : Qudit d →ₗ[ℂ] ((Fin 2 → ℂ) →ₗ[ℂ] QState d (Fin (k + 1)))` by `F f c = c 0 • m0 f + c 1 • m1 f`.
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
  -- Step 4: For EVERY `f : Qudit d`, `F f` is NOT injective (since contracting `Ψ 0, Ψ 1, Ψ 2` lands in dim-2 `G_{k+2}`)!
  have hnot_inj : ∀ f : Qudit d, ¬ Function.Injective (F f) := by
    intro f hinj
    let v (r : Fin 3) : GroundSpace1DOpenQ h (k + 2) :=
      ⟨fun s => ∑ c : Fin d, f c * (Ψ r).val (Fin.snoc s c),
        contractLast_mem_groundSpace (Ψ r).2 f⟩
    have hv_dep : ¬ LinearIndependent ℂ v := fun hli => by
      have hcard := hli.fintype_card_le_finrank
      rw [hdimL, Fintype.card_fin] at hcard; omega
    rw [Fintype.linearIndependent_iff] at hv_dep; push Not at hv_dep
    rcases hv_dep with ⟨g, hg_sum, r₀, hr₀_ne⟩
    have hval := congr_arg Subtype.val hg_sum
    let u0 : Qudit d := ∑ r : Fin 3, g r • x0 r
    let u1 : Qudit d := ∑ r : Fin 3, g r • x1 r
    have hu_nz : (u0, u1) ≠ (0, 0) := by
      intro h0
      have hlin : ∑ r : Fin 3, g r • (x0 r, x1 r) = 0 := by
        apply Prod.ext
        · rw [Prod.fst_sum]; simpa [u0] using congr_arg Prod.fst h0
        · rw [Prod.snd_sum]; simpa [u1] using congr_arg Prod.snd h0
      exact hr₀_ne (Fintype.linearIndependent_iff.mp hp_li g hlin r₀)
    have hten0 : ∀ (a : Fin d) (t : Fin (k + 1) → Fin d), u0 a * m0 f t + u1 a * m1 f t = 0 := by
      intro a t
      have h1 := congr_fun hval (Fin.cons a t)
      rw [Submodule.coe_sum, Finset.sum_apply] at h1
      have hterm : ∀ r : Fin 3,
          (g r • v r).val (Fin.cons a t) =
          g r * (x0 r a * m0 f t + x1 r a * m1 f t) := by
        intro r
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, v]
        congr 1
        have hsub : ∀ c : Fin d,
            (Ψ r).val (Fin.snoc (Fin.cons a t) c) =
            x0 r a * Φ₀ (Fin.snoc t c) + x1 r a * Φ₁ (Fin.snoc t c) := by
          intro c
          rw [hΨ_eq r (Fin.snoc (Fin.cons a t) c), snoc_zero_eq, tail_snoc_eq, Fin.cons_zero, Fin.tail_cons]
        simp_rw [hsub]
        simp only [m0, m1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hterm] at h1
      simp only [u0, u1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      convert h1 using 1
      refine Finset.sum_congr rfl fun r _ => by ring
    -- Pick `a : Fin d` where `u0 a ≠ 0` or `u1 a ≠ 0`: then `![u0 a, u1 a] ≠ 0` is in `ker (F f)`!
    have hex_a : ∃ a : Fin d, (u0 a ≠ 0 ∨ u1 a ≠ 0) := by
      by_contra hall; push Not at hall
      apply hu_nz; apply Prod.ext <;> ext a
      · exact (hall a).1
      · exact (hall a).2
    rcases hex_a with ⟨a, ha⟩
    have hker : F f ![u0 a, u1 a] = 0 := by
      ext t; simpa [F] using hten0 a t
    have h0 := hinj (hker.trans (map_zero (F f)).symm)
    rcases ha with h0' | h1'
    · exact h0' (congr_fun h0 0)
    · exact h1' (congr_fun h0 1)
  -- Step 5: `dim (⨆ f, range (F f)) ≤ 1` (otherwise `common_ker_fin2` gives `c 0 • Φ₀ + c 1 • Φ₁ = 0`)!
  have hrange_le1 : Module.finrank ℂ (↥(⨆ f : Qudit d, LinearMap.range (F f))) ≤ 1 := by
    by_contra hgt1
    obtain ⟨c, hc_ne, hc_kill⟩ := common_ker_fin2 F hnot_inj (by omega)
    have hΦ_dep : c 0 • bL 0 + c 1 • bL 1 = 0 := by
      apply Subtype.ext; ext s
      have h1 := congr_fun (hc_kill (Pi.single (s (Fin.last (k + 1))) 1)) (Fin.init s)
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, m0, m1] at h1
      have hsum0 : ∑ a : Fin d, (Pi.single (s (Fin.last (k + 1))) (1 : ℂ) : Qudit d) a * Φ₀ (Fin.snoc (Fin.init s) a) = Φ₀ s := by
        rw [Finset.sum_eq_single (s (Fin.last (k + 1)))]
        · simp [Fin.snoc_init_self]
        · intro a _ ha; simp [ha]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum1 : ∑ a : Fin d, (Pi.single (s (Fin.last (k + 1))) (1 : ℂ) : Qudit d) a * Φ₁ (Fin.snoc (Fin.init s) a) = Φ₁ s := by
        rw [Finset.sum_eq_single (s (Fin.last (k + 1)))]
        · simp [Fin.snoc_init_self]
        · intro a _ ha; simp [ha]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum0, hsum1] at h1
      simpa [Φ₀, Φ₁] using h1
    have hzero := Fintype.linearIndependent_iff.mp bL.linearIndependent c (by rw [Fin.sum_univ_two]; exact hΦ_dep)
    exact hc_ne (funext hzero)
  -- Since `Φ₀ ≠ 0`, `⨆ f, range (F f)` is 1-dimensional, spanned by a single nonzero `M₀ : QState d (Fin (k + 1))`!
  let Wsup : Submodule ℂ (QState d (Fin (k + 1))) := ⨆ f : Qudit d, LinearMap.range (F f)
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 => bL.ne_zero 0 (Subtype.ext h0)
  have hW_ne : Wsup ≠ ⊥ := by
    intro hbot
    apply hΦ₀_ne; ext s
    have hmem : m0 (Pi.single (s (Fin.last (k + 1))) 1) ∈ Wsup :=
      Submodule.mem_iSup_of_mem (Pi.single (s (Fin.last (k + 1))) 1) ⟨![1, 0], by ext r; simp [F]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congr_fun hmem (Fin.init s)
    simp only [m0, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single (s (Fin.last (k + 1)))] at h1
    · simpa [Fin.snoc_init_self] using h1
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  obtain ⟨M₀, hM₀_mem, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have hW_dim1 : Module.finrank ℂ Wsup = 1 := by
    change Module.finrank ℂ Wsup ≤ 1 at hrange_le1
    have hpos : 0 < Module.finrank ℂ Wsup := by
      rw [Module.finrank_pos_iff]; exact ⟨⟨⟨M₀, hM₀_mem⟩, 0, fun e => hM₀_ne (congr_arg Subtype.val e)⟩⟩
    omega
  have hW_eq : Submodule.span ℂ ({M₀} : Set (QState d (Fin (k + 1)))) = Wsup := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₀_mem)) ?_
    rw [hW_dim1, finrank_span_singleton hM₀_ne]
  have hM₀_span : ∀ w ∈ Wsup, ∃ c : ℂ, w = c • M₀ := by
    intro w hw; rw [← hW_eq, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  -- Express `Φ₀ = M₀ ⊗ y₀` and `Φ₁ = M₀ ⊗ y₁`!
  have hm0_single : ∀ c : Fin d, (fun r => Φ₀ (Fin.snoc r c)) ∈ Wsup := fun c => by
    have hmem : m0 (Pi.single c 1) ∈ Wsup :=
      Submodule.mem_iSup_of_mem (Pi.single c 1) ⟨![1, 0], by ext r; simp [F]⟩
    convert hmem using 1; ext r; simp only [m0]
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hm1_single : ∀ c : Fin d, (fun r => Φ₁ (Fin.snoc r c)) ∈ Wsup := fun c => by
    have hmem : m1 (Pi.single c 1) ∈ Wsup :=
      Submodule.mem_iSup_of_mem (Pi.single c 1) ⟨![0, 1], by ext r; simp [F]⟩
    convert hmem using 1; ext r; simp only [m1]
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  choose y₀ hy₀ using fun c => hM₀_span _ (hm0_single c)
  choose y₁ hy₁ using fun c => hM₀_span _ (hm1_single c)
  have hΦ₀_fac : ∀ s : Fin (k + 2) → Fin d, Φ₀ s = M₀ (Fin.init s) * y₀ (s (Fin.last (k + 1))) := fun s => by
    have h1 := congr_fun (hy₀ (s (Fin.last (k + 1)))) (Fin.init s)
    simp only [Fin.snoc_init_self, Pi.smul_apply, smul_eq_mul] at h1; rw [h1]; ring
  have hΦ₁_fac : ∀ s : Fin (k + 2) → Fin d, Φ₁ s = M₀ (Fin.init s) * y₁ (s (Fin.last (k + 1))) := fun s => by
    have h1 := congr_fun (hy₁ (s (Fin.last (k + 1)))) (Fin.init s)
    simp only [Fin.snoc_init_self, Pi.smul_apply, smul_eq_mul] at h1; rw [h1]; ring
  have hy_li : LinearIndependent ℂ ![y₀, y₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hdep : g 0 • bL 0 + g 1 • bL 1 = 0 := by
      apply Subtype.ext; ext s
      have hc := congr_fun hg (s (Fin.last (k + 1)))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      change g 0 * Φ₀ s + g 1 * Φ₁ s = 0
      rw [hΦ₀_fac s, hΦ₁_fac s]; linear_combination M₀ (Fin.init s) * hc
    exact Fintype.linearIndependent_iff.mp bL.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdep)
  -- Step 6: Contract `Ψ r` with dual functionals `f₀, f₁` of `{y₀, y₁}` to get `x0 r ⊗ M₀, x1 r ⊗ M₀ ∈ G_{k+2}`!
  obtain ⟨f₀, f₁, hf₀₀, hf₀₁, hf₁₀, hf₁₁⟩ := exists_dual_dot_pair hy_li
  have hx0_mem : ∀ r : Fin 3, (fun s : Fin (k + 2) → Fin d => x0 r (s 0) * M₀ (Fin.tail s)) ∈
      GroundSpace1DOpenQ h (k + 2) := by
    intro r
    have heq : (fun s : Fin (k + 2) → Fin d => x0 r (s 0) * M₀ (Fin.tail s)) =
        fun s => ∑ c : Fin d, f₀ c * (Ψ r).val (Fin.snoc s c) := by
      ext s
      have hterm : ∀ c : Fin d, f₀ c * (Ψ r).val (Fin.snoc s c) =
          (f₀ c * y₀ c) * (x0 r (s 0) * M₀ (Fin.tail s)) +
          (f₀ c * y₁ c) * (x1 r (s 0) * M₀ (Fin.tail s)) := by
        intro c
        rw [hΨ_eq r (Fin.snoc s c), snoc_zero_eq, tail_snoc_eq,
          hΦ₀_fac (Fin.snoc (Fin.tail s) c), hΦ₁_fac (Fin.snoc (Fin.tail s) c),
          Fin.init_snoc, Fin.snoc_last]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hf₀₀, hf₀₁]; ring
    rw [heq]; exact contractLast_mem_groundSpace (Ψ r).2 f₀
  have hx1_mem : ∀ r : Fin 3, (fun s : Fin (k + 2) → Fin d => x1 r (s 0) * M₀ (Fin.tail s)) ∈
      GroundSpace1DOpenQ h (k + 2) := by
    intro r
    have heq : (fun s : Fin (k + 2) → Fin d => x1 r (s 0) * M₀ (Fin.tail s)) =
        fun s => ∑ c : Fin d, f₁ c * (Ψ r).val (Fin.snoc s c) := by
      ext s
      have hterm : ∀ c : Fin d, f₁ c * (Ψ r).val (Fin.snoc s c) =
          (f₁ c * y₀ c) * (x0 r (s 0) * M₀ (Fin.tail s)) +
          (f₁ c * y₁ c) * (x1 r (s 0) * M₀ (Fin.tail s)) := by
        intro c
        rw [hΨ_eq r (Fin.snoc s c), snoc_zero_eq, tail_snoc_eq,
          hΦ₀_fac (Fin.snoc (Fin.tail s) c), hΦ₁_fac (Fin.snoc (Fin.tail s) c),
          Fin.init_snoc, Fin.snoc_last]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hf₁₀, hf₁₁]; ring
    rw [heq]; exact contractLast_mem_groundSpace (Ψ r).2 f₁
  -- Let `S := span {x0 r, x1 r : r : Fin 3} ≤ Qudit d`.
  -- The injective map `x ↦ x ⊗ M₀` maps `S` into `G_{k+2}` (`dim = 2`), so `dim S ≤ 2`;
  -- yet `(x0 r, x1 r) ∈ S × S` are 3 linearly independent vectors, so `dim S ≥ 2`, hence `dim S = 2`!
  let S : Submodule ℂ (Qudit d) :=
    Submodule.span ℂ (Set.range x0 ∪ Set.range x1)
  let tenL : S →ₗ[ℂ] GroundSpace1DOpenQ h (k + 2) :=
    { toFun := fun x => ⟨fun s => x.val (s 0) * M₀ (Fin.tail s), by
        let hsub : Submodule ℂ (Qudit d) :=
          { carrier := {v | (fun s : Fin (k + 2) → Fin d => v (s 0) * M₀ (Fin.tail s)) ∈ GroundSpace1DOpenQ h (k + 2)}
            add_mem' := fun {u v} hu hv => by
              change (fun s : Fin (k + 2) → Fin d => (u + v) (s 0) * M₀ (Fin.tail s)) ∈ GroundSpace1DOpenQ h (k + 2)
              have heq : (fun s : Fin (k + 2) → Fin d => (u + v) (s 0) * M₀ (Fin.tail s)) =
                  (fun s => u (s 0) * M₀ (Fin.tail s)) + (fun s => v (s 0) * M₀ (Fin.tail s)) := by
                ext s; simp [add_mul]
              rw [heq]; exact Submodule.add_mem _ hu hv
            zero_mem' := by
              change (fun s : Fin (k + 2) → Fin d => (0 : Qudit d) (s 0) * M₀ (Fin.tail s)) ∈ GroundSpace1DOpenQ h (k + 2)
              have heq : (fun s : Fin (k + 2) → Fin d => (0 : Qudit d) (s 0) * M₀ (Fin.tail s)) = 0 := by
                ext s; simp
              rw [heq]; exact Submodule.zero_mem _
            smul_mem' := fun c {v} hv => by
              change (fun s : Fin (k + 2) → Fin d => (c • v) (s 0) * M₀ (Fin.tail s)) ∈ GroundSpace1DOpenQ h (k + 2)
              have heq : (fun s : Fin (k + 2) → Fin d => (c • v) (s 0) * M₀ (Fin.tail s)) =
                  c • (fun s => v (s 0) * M₀ (Fin.tail s)) := by
                ext s; simp [mul_assoc]
              rw [heq]; exact Submodule.smul_mem _ c hv }
        have hle : S ≤ hsub := Submodule.span_le.mpr (Set.union_subset
          (by rintro _ ⟨r, rfl⟩; exact hx0_mem r)
          (by rintro _ ⟨r, rfl⟩; exact hx1_mem r))
        exact hle x.2⟩
      map_add' := fun u v => by apply Subtype.ext; ext s; simp [add_mul]
      map_smul' := fun c u => by apply Subtype.ext; ext s; simp [mul_assoc] }
  have hex_r₀ : ∃ r₀ : Fin (k + 1) → Fin d, M₀ r₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hM₀_ne (funext hall)
  rcases hex_r₀ with ⟨r₀, hr₀_nz⟩
  have htenL_inj : Function.Injective tenL := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    apply Subtype.ext; ext a
    have h1 := congr_fun (congr_arg Subtype.val hx) (Fin.cons a r₀)
    simp only [tenL, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.tail_cons,
      Submodule.coe_zero, Pi.zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_right hr₀_nz
  have hdimS_le2 : Module.finrank ℂ S ≤ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective htenL_inj
    omega
  have hdimS_ge2 : 2 ≤ Module.finrank ℂ S := by
    let pS : Fin 3 → S × S := fun r =>
      (⟨x0 r, Submodule.subset_span (Or.inl ⟨r, rfl⟩)⟩,
       ⟨x1 r, Submodule.subset_span (Or.inr ⟨r, rfl⟩)⟩)
    have hpS_li : LinearIndependent ℂ pS := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg' : ∑ r : Fin 3, g r • (x0 r, x1 r) = 0 := by
        apply Prod.ext
        · rw [Prod.fst_sum]
          have h1 := congr_arg (fun z : S × S => z.1.val) hg
          rw [Prod.fst_sum, Submodule.coe_sum] at h1
          simpa [pS] using h1
        · rw [Prod.snd_sum]
          have h1 := congr_arg (fun z : S × S => z.2.val) hg
          rw [Prod.snd_sum, Submodule.coe_sum] at h1
          simpa [pS] using h1
      exact Fintype.linearIndependent_iff.mp hp_li g hg'
    have hcard := hpS_li.fintype_card_le_finrank
    rw [Module.finrank_prod, Fintype.card_fin] at hcard; omega
  have hdimS : Module.finrank ℂ S = 2 := by omega
  -- Hence `tenL` is SURJECTIVE onto `G_{k+2}`!
  have htenL_surj : Function.Surjective tenL :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdimS, hdimL])).mp htenL_inj
  -- Step 7: Therefore `Φ₀ = s₀' ⊗ M₀` and `Φ₁ = s₁' ⊗ M₀` with `s₀', s₁' ∈ S` linearly independent!
  obtain ⟨s₀', hs₀'⟩ := htenL_surj (bL 0)
  obtain ⟨s₁', hs₁'⟩ := htenL_surj (bL 1)
  have hs'_li : LinearIndependent ℂ ![s₀'.val, s₁'.val] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hdep : g 0 • bL 0 + g 1 • bL 1 = 0 := by
      apply Subtype.ext; ext s
      have ha := congr_fun hg (s 0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have h0 := congr_fun (congr_arg Subtype.val hs₀') s
      have h1 := congr_fun (congr_arg Subtype.val hs₁') s
      simp only [tenL, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, ← h0, ← h1]
      linear_combination M₀ (Fin.tail s) * ha
    exact Fintype.linearIndependent_iff.mp bL.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdep)
  -- Step 8: Pick `g : Qudit d` dual to `s₀'` (`g ⬝ᵥ s₀' = 1`, `g ⬝ᵥ s₁' = 0`) and contract site `0`!
  obtain ⟨g, _, hgs0, hgs1, _, _⟩ := exists_dual_dot_pair hs'_li
  -- From `M₀ ⊗ y₁ = s₁' ⊗ M₀`: contracting site `0` with `g` forces `∑ a, g a * M₀ (cons a t) = 0` for all `t`!
  have hy₁_ne : y₁ ≠ 0 := fun h0 => by
    have h1 : bL 1 = 0 := by apply Subtype.ext; ext s; change Φ₁ s = 0; rw [hΦ₁_fac s, h0]; simp
    exact bL.ne_zero 1 h1
  have hex_c1 : ∃ c₁ : Fin d, y₁ c₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hy₁_ne (funext hall)
  rcases hex_c1 with ⟨c₁, hc₁⟩
  have hM₀_g0 : ∀ t : Fin k → Fin d, ∑ a : Fin d, g a * M₀ (Fin.cons a t) = 0 := by
    intro t
    have hsum : ∑ a : Fin d, g a * Φ₁ (Fin.snoc (Fin.cons a t) c₁) =
        ∑ a : Fin d, g a * (s₁'.val a * M₀ (Fin.snoc t c₁)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := congr_fun (congr_arg Subtype.val hs₁') (Fin.snoc (Fin.cons a t) c₁)
      simp only [tenL, LinearMap.coe_mk, AddHom.coe_mk, snoc_zero_eq, tail_snoc_eq,
        Fin.cons_zero, Fin.tail_cons] at h1
      change g a * (bL 1).val (Fin.snoc (Fin.cons a t) c₁) = _
      rw [← h1]
    have hlhs : ∑ a : Fin d, g a * Φ₁ (Fin.snoc (Fin.cons a t) c₁) =
        (∑ a : Fin d, g a * M₀ (Fin.cons a t)) * y₁ c₁ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hΦ₁_fac (Fin.snoc (Fin.cons a t) c₁), Fin.init_snoc, Fin.snoc_last]; ring
    have hrhs : ∑ a : Fin d, g a * (s₁'.val a * M₀ (Fin.snoc t c₁)) = 0 := by
      have hs : ∑ a : Fin d, g a * (s₁'.val a * M₀ (Fin.snoc t c₁)) =
          (∑ a : Fin d, g a * s₁'.val a) * M₀ (Fin.snoc t c₁) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hs, hgs1, zero_mul]
    rw [hlhs, hrhs] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hc₁
  -- Now contract site `0` of `M₀ ⊗ y₀ = s₀' ⊗ M₀` with `g` to deduce `M₀ = 0`, contradiction!
  apply hM₀_ne; ext r
  have hsum : ∑ a : Fin d, g a * Φ₀ (Fin.snoc (Fin.cons a (Fin.init r)) (r (Fin.last k))) =
      ∑ a : Fin d, g a * (s₀'.val a * M₀ r) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := congr_fun (congr_arg Subtype.val hs₀') (Fin.snoc (Fin.cons a (Fin.init r)) (r (Fin.last k)))
    simp only [tenL, LinearMap.coe_mk, AddHom.coe_mk, snoc_zero_eq, tail_snoc_eq,
      Fin.cons_zero, Fin.tail_cons, Fin.snoc_init_self] at h1
    change g a * (bL 0).val (Fin.snoc (Fin.cons a (Fin.init r)) (r (Fin.last k))) = _
    rw [← h1]
  have hlhs : ∑ a : Fin d, g a * Φ₀ (Fin.snoc (Fin.cons a (Fin.init r)) (r (Fin.last k))) = 0 := by
    have hs : ∑ a : Fin d, g a * Φ₀ (Fin.snoc (Fin.cons a (Fin.init r)) (r (Fin.last k))) =
        (∑ a : Fin d, g a * M₀ (Fin.cons a (Fin.init r))) * y₀ (r (Fin.last k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hΦ₀_fac, Fin.init_snoc, Fin.snoc_last]; ring
    rw [hs, hM₀_g0 (Fin.init r), zero_mul]
  have hrhs : ∑ a : Fin d, g a * (s₀'.val a * M₀ r) = M₀ r := by
    have hs : ∑ a : Fin d, g a * (s₀'.val a * M₀ r) = (∑ a : Fin d, g a * s₀'.val a) * M₀ r := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hs, hgs0, one_mul]
  rw [hlhs, hrhs] at hsum
  exact hsum.symm

/-- Helper: Noncommutative Macaulay at dimension 1 (`dim G_L = 1 → dim G_{L+1} ≤ 1`, ALL `L ≥ 2`). -/
lemma dim_groundSpace_eq_one_succ_le_one {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 1) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) ≤ 1 := by
  classical
  by_contra hgt
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  change ¬ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) ≤ 1 at hgt
  have hge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) := by omega
  let bL : Module.Basis (Fin 1) ℂ (GroundSpace1DOpenQ h (k + 2)) :=
    Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h (k + 2)) hdimL
  let Φ₀ : QState d (Fin (k + 2)) := (bL 0).val
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 => bL.ne_zero 0 (Subtype.ext h0)
  have hex_s₀ : ∃ s₀ : Fin (k + 2) → Fin d, Φ₀ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΦ₀_ne (funext hall)
  rcases hex_s₀ with ⟨s₀, hs₀_nz⟩
  let c₀ : Fin d := s₀ (Fin.last (k + 1))
  let M₀ : QState d (Fin (k + 1)) := fun r => Φ₀ (Fin.snoc r c₀)
  have hM₀_nz : M₀ (Fin.init s₀) ≠ 0 := by simpa [M₀, c₀, Fin.snoc_init_self] using hs₀_nz
  let bL1 := Module.finBasis ℂ (GroundSpace1DOpenQ h (k + 3))
  let Ψ₁ := bL1 ⟨0, by omega⟩
  let Ψ₂ := bL1 ⟨1, by omega⟩
  let x₁ : Qudit d := fun a => bL.repr ⟨fun t => Ψ₁.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₁.2 a⟩ 0
  let x₂ : Qudit d := fun a => bL.repr ⟨fun t => Ψ₂.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₂.2 a⟩ 0
  have hΨ₁_eq : ∀ s : Fin (k + 3) → Fin d, Ψ₁.val s = x₁ (s 0) * Φ₀ (Fin.tail s) := fun s => by
    have h1 := (bL.sum_repr ⟨fun t => Ψ₁.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ₁.2 (s 0)⟩).symm
    rw [Fin.sum_univ_one] at h1
    simpa [x₁, Φ₀, Fin.cons_self_tail] using congr_fun (congr_arg Subtype.val h1) (Fin.tail s)
  have hΨ₂_eq : ∀ s : Fin (k + 3) → Fin d, Ψ₂.val s = x₂ (s 0) * Φ₀ (Fin.tail s) := fun s => by
    have h1 := (bL.sum_repr ⟨fun t => Ψ₂.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ₂.2 (s 0)⟩).symm
    rw [Fin.sum_univ_one] at h1
    simpa [x₂, Φ₀, Fin.cons_self_tail] using congr_fun (congr_arg Subtype.val h1) (Fin.tail s)
  -- `G₁ = x₁ ⊗ M₀` and `G₂ = x₂ ⊗ M₀` lie in `G_{k+2}` and are linearly independent, contradicting `dim = 1`!
  let G₁ : GroundSpace1DOpenQ h (k + 2) := ⟨fun t => Ψ₁.val (Fin.snoc t c₀), snoc_mem_groundSpace1DOpenQ Ψ₁.2 c₀⟩
  let G₂ : GroundSpace1DOpenQ h (k + 2) := ⟨fun t => Ψ₂.val (Fin.snoc t c₀), snoc_mem_groundSpace1DOpenQ Ψ₂.2 c₀⟩
  have hG_li : LinearIndependent ℂ ![G₁, G₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hx0 : ∀ a : Fin d, g 0 * x₁ a + g 1 * x₂ a = 0 := fun a => by
      have h1 := congr_fun (congr_arg Subtype.val hg) (Fin.cons a (Fin.init s₀))
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        G₁, G₂, hΨ₁_eq, hΨ₂_eq] at h1
      rw [snoc_zero_eq, tail_snoc_eq, Fin.cons_zero, Fin.tail_cons] at h1
      change g 0 * (x₁ a * M₀ (Fin.init s₀)) + g 1 * (x₂ a * M₀ (Fin.init s₀)) = 0 at h1
      exact mul_right_cancel₀ hM₀_nz (by linear_combination h1)
    have hΨ_lin : g 0 • Ψ₁ + g 1 • Ψ₂ = 0 := by
      apply Subtype.ext; ext s
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hΨ₁_eq, hΨ₂_eq]
      linear_combination Φ₀ (Fin.tail s) * hx0 (s 0)
    have hsum : ∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))),
        (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bL1 i = 0 := by
      let i0 : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))) := ⟨0, by omega⟩
      let i1 : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3))) := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
          (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bL1 i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
          have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
          simp [h1, h2]
      rw [hrest, add_zero]; simpa [i0, i1, Ψ₁, Ψ₂] using hΨ_lin
    have hzero := Fintype.linearIndependent_iff.mp bL1.linearIndependent _ hsum
    intro j; fin_cases j
    · simpa using hzero ⟨0, by omega⟩
    · simpa using hzero ⟨1, by omega⟩
  have hcard := hG_li.fintype_card_le_finrank
  rw [hdimL, Fintype.card_fin] at hcard; omega

/-- **Monotonicity Corollary of Noncommutative Macaulay at Dimension 2 (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    If `dim G_L(h) ≤ 2`, then `dim G_M(h) ≤ 2` for ALL `M ≥ L`! -/
theorem dim_groundSpace_le_two_mono {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hle : Module.finrank ℂ (GroundSpace1DOpenQ h L) ≤ 2) :
    ∀ M : ℕ, L ≤ M → Module.finrank ℂ (GroundSpace1DOpenQ h M) ≤ 2 := by
  intro M hLM
  obtain ⟨k, rfl⟩ : ∃ k, M = L + k := ⟨M - L, by omega⟩
  induction k with
  | zero => simpa using hle
  | succ k ih =>
    have hk := ih (by omega)
    have h2 : 2 ≤ L + k := by omega
    have hadd : L + (k + 1) = (L + k) + 1 := by omega
    rw [hadd]
    by_cases h0 : Module.finrank ℂ (GroundSpace1DOpenQ h (L + k)) = 0
    · have h0' : ¬ IsFF1DOpenQ h (L + k) := by
        rw [isFF1DOpenQ_iff_finrank_pos]; omega
      have h0'' : ¬ IsFF1DOpenQ h ((L + k) + 1) := fun hff => h0' (isFF1DOpenQ_mono (by omega) hff)
      rw [isFF1DOpenQ_iff_finrank_pos] at h0''
      omega
    · by_cases h1 : Module.finrank ℂ (GroundSpace1DOpenQ h (L + k)) = 1
      · exact (dim_groundSpace_eq_one_succ_le_one h2 h h1).trans (by decide)
      · have heq2 : Module.finrank ℂ (GroundSpace1DOpenQ h (L + k)) = 2 := by omega
        exact dim_groundSpace_eq_two_succ_le_two h2 h heq2

/-! ### Part 4: Universal 2-Step Dimension-2 Plateau Theorem (`ALL d ≥ 1, ALL L ≥ 2`) -/

/-- Helper: a product state `u ⊗ u ∈ opKerQ h` (`u ≠ 0`) gives a bond-dimension-1 TI-MPS
    and `∀ M, IsFF1DOpenQ h M`. -/
private lemma prodState_imp_ti_mps {d : ℕ} (h : TwoQuditOp d) {u : Qudit d}
    (hu_ne : u ≠ 0) (huu : tensorVecQ u u ∈ opKerQ h) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  let A (a : Fin d) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => u a
  let l : Fin 1 → ℂ := fun _ => 1
  let r : Fin 1 → ℂ := fun _ => 1
  have hmps_eq : ∀ M : ℕ, mpsState A l r M = prodStateQ (fun _ : Fin M => u) := by
    intro M; ext s
    have hprod : ∀ w : List (Fin d), (mpsWordProd A w) 0 0 = (w.map u).prod := by
      intro w
      induction w with
      | nil => simp [mpsWordProd]
      | cons a ws ih =>
        simp only [mpsWordProd, Matrix.mul_apply, Fin.sum_univ_one, A, Matrix.of_apply, ih,
          List.map_cons, List.prod_cons]
    have hlist : ((List.ofFn s).map u).prod = ∏ i : Fin M, u (s i) := by
      rw [List.map_ofFn]
      induction M with
      | zero => simp
      | succ m ih =>
        rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
        congr 1; exact ih (fun i => s i.succ)
    change (∑ i : Fin 1, l i * ∑ j : Fin 1, mpsWordProd A (List.ofFn s) i j * r j) = ∏ i : Fin M, u (s i)
    simp only [Fin.sum_univ_one, l, r, one_mul, mul_one, hprod, hlist]
  refine ⟨⟨1, A, l, r, fun M => ?_, fun M => ?_⟩, (prodStateQ_ff_all_geometries h ⟨u, hu_ne, huu⟩).1⟩
  · rw [hmps_eq M]; intro i hi
    exact prodStateQ_satisfies_edge huu (by intro e; have := congr_arg Fin.val e; simp at this)
  · rw [hmps_eq M]; exact prodStateQ_const_ne_zero hu_ne

/-- **Universal 2-Step Dimension-2 Plateau Theorem (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    For EVERY `h : TwoQuditOp d` and EVERY `L ≥ 2`:
    if `dim G_L(h) = 2` and `2 ≤ dim G_{L+1}(h)` (equivalently `dim G_{L+1}(h) = 2`), then:
    1. `h` admits a **globally nonzero finite-bond-dimension TI-MPS** ground state, and
    2. `∀ M : ℕ, IsFF1DOpenQ h M`! -/
theorem dim_groundSpace_eq_two_two_step_plateau {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 2)
    (hdimL1 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  classical
  have hle2 : Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) ≤ 2 :=
    dim_groundSpace_eq_two_succ_le_two hL h hdimL
  have hdimL1_eq : Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) = 2 := by omega
  by_cases hinj : ∃ z : Qudit d, Function.Injective (algMulL (rowSpaceQ h) L z)
  · rcases hinj with ⟨z, hz_inj⟩
    let R := rowSpaceQ h
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    -- Check whether `L_z : A_m → A_{m+1}` is surjective!
    by_cases hsurj : Function.Surjective (algMulL R m z)
    · exact two_step_twisted_assoc_plateau hL h (by omega) z (by simpa using hsurj) (by omega)
    · -- `dim range (L_z : A_m → A_{m+1}) ≤ 1` (since `dim A_{m+1} = 2` and not surjective)!
      -- Every `u ∈ ker (L_z : A_m → A_{m+1})` kills all right multiplications `u · y = 0` in `A_{m+1}`
      -- (since `L_z : A_{m+1} → A_{m+2}` is injective!), so EVERY `Φ ∈ G_{m+1}` has ALL its
      -- right-contractions `Φ(snoc · c)` in `(ker L_z)^⊥ ≤ G_m`, whose dimension is `≤ 1`!
      have hdimAm1 : Module.finrank ℂ (QuadAlg R (m + 1)) = 2 := by
        rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdimL
      have hrng_le1 : Module.finrank ℂ (LinearMap.range (algMulL R m z)) ≤ 1 := by
        by_contra hgt1
        have hrng_le2 : Module.finrank ℂ (LinearMap.range (algMulL R m z)) ≤ 2 :=
          (Submodule.finrank_le _).trans hdimAm1.le
        have htop : LinearMap.range (algMulL R m z) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by omega)
        exact hsurj (LinearMap.range_eq_top.mp htop)
      -- Let `U : Submodule ℂ (GroundSpace1DOpenQ h m)` be the space of states orthogonal to `ker (L_z : A_m → A_{m+1})`.
      -- Construct `evalKer : GroundSpace1DOpenQ h m →ₗ[ℂ] (LinearMap.ker (algMulL R m z) →ₗ[ℂ] ℂ)`?
      -- Even simpler: pick a basis `bK` of `ker (L_z : A_m → A_{m+1})`, lift to `QState d (Fin m)`,
      -- and show `W_snoc := span {Φ(snoc · c) : Φ ∈ G_{m+1}, c}` has `dim ≤ 1`!
      let Kz : Submodule ℂ (QuadAlg R m) := LinearMap.ker (algMulL R m z)
      have hdim_Kz : Module.finrank ℂ Kz + Module.finrank ℂ (LinearMap.range (algMulL R m z)) =
          Module.finrank ℂ (QuadAlg R m) := by
        rw [add_comm]; exact LinearMap.finrank_range_add_finrank_ker (algMulL R m z)
      -- Every `v ∈ QState d (Fin m)` with `mkQ v ∈ Kz` is orthogonal to every `Φ(snoc · c)` (`Φ ∈ G_{m+1}`)!
      have horth : ∀ (v : QState d (Fin m)), (QuadIdeal R m).mkQ v ∈ Kz →
          ∀ Φ ∈ GroundSpace1DOpenQ h (m + 1), ∀ c : Fin d,
            v ⬝ᵥ (fun r => Φ (Fin.snoc r c)) = 0 := by
        intro v hv Φ hΦ c
        have hmul0 : algMulR R m (Pi.single c 1) ((QuadIdeal R m).mkQ v) = 0 := by
          apply hz_inj
          rw [map_zero, algMul_assoc_all R z (Pi.single c 1)]
          have hzv : algMulL R m z ((QuadIdeal R m).mkQ v) = 0 := hv
          rw [hzv, map_zero]
        have hmul_ideal : mulRQ (Pi.single c 1) v ∈ QuadIdeal R (m + 1) :=
          (Submodule.Quotient.mk_eq_zero _).mp hmul0
        have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hmul_ideal hΦ
        have heq : mulRQ (Pi.single c 1) v ⬝ᵥ Φ = v ⬝ᵥ (fun r => Φ (Fin.snoc r c)) := by
          let eSnoc : (Fin m → Fin d) × Fin d ≃ (Fin (m + 1) → Fin d) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun s => (Fin.init s, s (Fin.last m))
              left_inv := fun ⟨r, c'⟩ => by ext <;> simp
              right_inv := fun s => Fin.snoc_init_self s }
          rw [dotProduct, dotProduct, ← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type]
          rw [Finset.sum_comm, Finset.sum_eq_single c]
          · refine Finset.sum_congr rfl fun r _ => ?_
            simp [eSnoc, mulRQ, Fin.init_snoc, Fin.snoc_last]
          · intro c' _ hc'
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [eSnoc, mulRQ, Pi.single_apply, hc']
          · intro hm'; exact absurd (Finset.mem_univ c) hm'
        rwa [← heq]
      let pair : GroundSpace1DOpenQ h m →ₗ[ℂ] (QuadAlg R m →ₗ[ℂ] ℂ) :=
        { toFun := fun ψ => (QuadIdeal R m).liftQ
            { toFun := fun v => v ⬝ᵥ ψ.val
              map_add' := fun v₁ v₂ => by simp [add_dotProduct]
              map_smul' := fun α v => by simp [smul_dotProduct] }
            (fun v hv => dotProduct_eq_zero_of_mem_quadIdeal h hv ψ.2)
          map_add' := fun ψ₁ ψ₂ => by
            apply LinearMap.ext; intro u
            obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R m) u
            change v ⬝ᵥ (ψ₁.val + ψ₂.val) = v ⬝ᵥ ψ₁.val + v ⬝ᵥ ψ₂.val
            simp [dotProduct_add]
          map_smul' := fun α ψ => by
            apply LinearMap.ext; intro u
            obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R m) u
            change v ⬝ᵥ (α • ψ.val) = α * (v ⬝ᵥ ψ.val)
            simp [dotProduct_smul] }
      have hpair_inj : Function.Injective pair := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ψ hψ
        apply Subtype.ext; ext r
        have h1 := congr_arg (fun φ : QuadAlg R m →ₗ[ℂ] ℂ => φ ((QuadIdeal R m).mkQ (Pi.single r 1))) hψ
        simpa [pair, dotProduct, Pi.single_apply] using h1
      let resKz : GroundSpace1DOpenQ h m →ₗ[ℂ] (Kz →ₗ[ℂ] ℂ) :=
        { toFun := fun ψ => (pair ψ).comp Kz.subtype
          map_add' := fun ψ₁ ψ₂ => by apply LinearMap.ext; intro u; simp
          map_smul' := fun α ψ => by apply LinearMap.ext; intro u; simp }
      let liftQuot : LinearMap.ker resKz →ₗ[ℂ] ((QuadAlg R m ⧸ Kz) →ₗ[ℂ] ℂ) :=
        { toFun := fun ψ => Kz.liftQ (pair ψ.val) (fun u hu => by
            have h0 := congr_arg (fun φ : Kz →ₗ[ℂ] ℂ => φ ⟨u, hu⟩) ψ.2
            exact h0)
          map_add' := fun ψ₁ ψ₂ => by
            apply LinearMap.ext; intro q
            obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective Kz q
            change pair (ψ₁.val + ψ₂.val) u = pair ψ₁.val u + pair ψ₂.val u
            simp
          map_smul' := fun α ψ => by
            apply LinearMap.ext; intro q
            obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective Kz q
            change pair (α • ψ.val) u = α * pair ψ.val u
            simp }
      have hlift_inj : Function.Injective liftQuot := by
        intro ψ₁ ψ₂ hψ
        apply Subtype.ext; apply hpair_inj
        apply LinearMap.ext; intro u
        exact congr_arg (fun φ : (QuadAlg R m ⧸ Kz) →ₗ[ℂ] ℂ => φ (Kz.mkQ u)) hψ
      have hdim_ker_le1 : Module.finrank ℂ (LinearMap.ker resKz) ≤ 1 := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hlift_inj
        have h2 : Module.finrank ℂ ((QuadAlg R m ⧸ Kz) →ₗ[ℂ] ℂ) = Module.finrank ℂ (QuadAlg R m ⧸ Kz) := by
          rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
        have h3 : Module.finrank ℂ (QuadAlg R m ⧸ Kz) = Module.finrank ℂ (LinearMap.range (algMulL R m z)) :=
          (LinearMap.quotKerEquivRange (algMulL R m z)).finrank_eq
        omega
      -- Every `Φ ∈ G_{m+1}` has ALL `Φ(snoc · c)` in `ker resKz`!
      have hsnoc_mem_ker : ∀ (Φ : QState d (Fin (m + 1))) (hΦ : Φ ∈ GroundSpace1DOpenQ h (m + 1)) (c : Fin d),
          (⟨fun r => Φ (Fin.snoc r c), snoc_mem_groundSpace1DOpenQ hΦ c⟩ :
            GroundSpace1DOpenQ h m) ∈ LinearMap.ker resKz := by
        intro Φ hΦ c
        rw [LinearMap.mem_ker]
        apply LinearMap.ext; intro u
        obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (QuadIdeal R m) u.val
        have hv_mem : (QuadIdeal R m).mkQ v ∈ Kz := by rw [hv]; exact u.2
        change pair ⟨fun r => Φ (Fin.snoc r c), snoc_mem_groundSpace1DOpenQ hΦ c⟩ u.val = 0
        rw [← hv]
        exact horth v hv_mem Φ hΦ c
      have hker_ne : LinearMap.ker resKz ≠ ⊥ := by
        intro hbot
        have hposG : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h (m + 1)) := by omega
        obtain ⟨Φ, hΦ_ne, hΦ_mem⟩ := (isFF1DOpenQ_iff_finrank_pos h (m + 1)).mpr hposG
        apply hΦ_ne; ext s
        have hmem := hsnoc_mem_ker Φ hΦ_mem (s (Fin.last m))
        rw [hbot, Submodule.mem_bot] at hmem
        have h1 := congr_fun (congr_arg Subtype.val hmem) (Fin.init s)
        simpa [Fin.snoc_init_self] using h1
      obtain ⟨Φ₀_sub, hΦ₀_ker, hΦ₀_sub_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hker_dim1 : Module.finrank ℂ (LinearMap.ker resKz) = 1 := by
        have hsp_le : Submodule.span ℂ ({Φ₀_sub} : Set (GroundSpace1DOpenQ h m)) ≤ LinearMap.ker resKz :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΦ₀_ker)
        have hsp_dim : Module.finrank ℂ (Submodule.span ℂ ({Φ₀_sub} : Set (GroundSpace1DOpenQ h m))) = 1 :=
          finrank_span_singleton hΦ₀_sub_ne
        have hge1 : 1 ≤ Module.finrank ℂ (LinearMap.ker resKz) := hsp_dim ▸ Submodule.finrank_mono hsp_le
        omega
      have hker_eq : Submodule.span ℂ ({Φ₀_sub} : Set (GroundSpace1DOpenQ h m)) = LinearMap.ker resKz := by
        refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΦ₀_ker)) ?_
        rw [hker_dim1, finrank_span_singleton hΦ₀_sub_ne]
      have hfac : ∀ Φ ∈ GroundSpace1DOpenQ h (m + 1), ∃ y : Qudit d,
          ∀ s : Fin (m + 1) → Fin d, Φ s = Φ₀_sub.val (Fin.init s) * y (s (Fin.last m)) := by
        intro Φ hΦ
        have hspan_c : ∀ c : Fin d, ∃ α : ℂ, (fun r => Φ (Fin.snoc r c)) = α • Φ₀_sub.val := fun c => by
          have hm' := hsnoc_mem_ker Φ hΦ c
          rw [← hker_eq, Submodule.mem_span_singleton] at hm'
          rcases hm' with ⟨α, hα⟩
          exact ⟨α, (congr_arg Subtype.val hα).symm⟩
        choose y hy using hspan_c
        refine ⟨y, fun s => ?_⟩
        have h1 := congr_fun (hy (s (Fin.last m))) (Fin.init s)
        simp only [Fin.snoc_init_self, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]; ring
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hdimL1_k : Module.finrank ℂ (GroundSpace1DOpenQ h (k + 3)) = 2 := hdimL1_eq
      have hffL1 : IsFF1DOpenQ h (k + 3) := (isFF1DOpenQ_iff_finrank_pos h (k + 3)).mpr (by omega)
      obtain ⟨u, hu_ne, huu⟩ := right_factor_imp_prodState h Φ₀_sub.val hfac hffL1
      exact prodState_imp_ti_mps h hu_ne huu
  · push Not at hinj
    obtain ⟨u, hu_ne, huu⟩ := no_inj_algMulL_dim2_imp_prodState hL h hdimL hdimL1 hinj
    exact prodState_imp_ti_mps h hu_ne huu

/-! ### Part 5: Immediate Applications to Qutrit Rank-5 (`dim K = 4`) Structural Closures -/

/-- **Universal Dim-2 Branch Closure (ALL `d ≥ 1`)**:
    For ANY two-qudit interaction `h : TwoQuditOp d` with `IsFF1DOpenQ h 6`, if
    `dim G_3(h) ≤ 2` OR `dim G_4(h) ≤ 2` OR `(dim G_5(h) ≤ 2 ∧ 2 ≤ dim G_6(h))`, then
    `∀ M, IsFF1DOpenQ h M`! -/
theorem ff6_dim_le_two_branch_ff {d : ℕ} (h : TwoQuditOp d) (h6 : IsFF1DOpenQ h 6)
    (hbr : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 2 ∨
           Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 2 ∨
           (Module.finrank ℂ (GroundSpace1DOpenQ h 5) ≤ 2 ∧ 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 6))) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  have hpos3 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
    (isFF1DOpenQ_iff_finrank_pos h 3).mp (isFF1DOpenQ_mono (by decide : 3 ≤ 6) h6)
  have hpos4 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
    (isFF1DOpenQ_iff_finrank_pos h 4).mp (isFF1DOpenQ_mono (by decide : 4 ≤ 6) h6)
  have hpos5 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 5) :=
    (isFF1DOpenQ_iff_finrank_pos h 5).mp (isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6)
  by_cases h3_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 1
  · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h3_1 (isFF1DOpenQ_mono (by decide : 4 ≤ 6) h6)).1
  · by_cases h4_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h4_1 (isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6)).1
    · by_cases h5_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 1
      · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h5_1 h6).1
      · have h4ge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4) := by omega
        have h5ge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 5) := by omega
        rcases hbr with h3 | h4 | ⟨h5, h6_2⟩
        · exact (dim_groundSpace_eq_two_two_step_plateau (L := 3) (by decide) h (by omega) h4ge2).2
        · exact (dim_groundSpace_eq_two_two_step_plateau (L := 4) (by decide) h (by omega) h5ge2).2
        · exact (dim_groundSpace_eq_two_two_step_plateau (L := 5) (by decide) h (by omega) h6_2).2

/-- **Qutrit Rank-5 (`dim K = 4`), Branch `g_3 = 3, g_4 ≥ 3` (Injective Left & Right)**:
    If `dim opKerQ h = 4`, `dim G_3(h) = 3`, `IsFF1DOpenQ h 6`, and BOTH `algMulL (rowSpaceQ h) 3`
    and `algMulL (rowSpaceQ (revOp h)) 3` admit an injective element, then `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_dimK_four_g3_three_inj_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (h6 : IsFF1DOpenQ h 6)
    (hL_inj : ∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h) 3 z))
    (hR_inj : ∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ (revOp h)) 3 z)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- Step 1: Kernel reduction at `A_2 → A_3` (`dim A_2 = 4 > 3 = dim A_3`) extracts a 3D subspace `K' ≤ K`
  -- containing all `(0, 1)`-slices of every `Φ ∈ G_3(h)`.
  have hleft_sub : ∀ (h' : TwoQuditOp 3),
      Module.finrank ℂ (opKerQ h') = 4 →
      Module.finrank ℂ (GroundSpace1DOpenQ h' 3) = 3 →
      (∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h') 3 z)) →
      ∃ K' : Submodule ℂ (TwoQudit 3), K' ≤ opKerQ h' ∧ Module.finrank ℂ K' = 3 ∧
        ∀ Φ ∈ GroundSpace1DOpenQ h' 3, ∀ t : Fin 3 → Fin 3, sliceQ Φ 0 ⟨1, by decide⟩ t ∈ K' := by
    intro h' hK' h3' ⟨z, hz_inj⟩
    let R' := rowSpaceQ h'
    have hdimA2 : Module.finrank ℂ (QuadAlg R' 2) = 4 := by
      rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
      exact hK'
    have hdimA3 : Module.finrank ℂ (QuadAlg R' (2 + 1)) = 3 := by
      rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact h3'
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (algMulL R' 2 z)) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL R' 2 z)
      have hle : Module.finrank ℂ (LinearMap.range (algMulL R' 2 z)) ≤ 3 :=
        (Submodule.finrank_le _).trans hdimA3.le
      omega
    have hker_ne : LinearMap.ker (algMulL R' 2 z) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hu_right : ∀ y : Qudit 3, algMulR R' 2 y u = 0 := by
      intro y; apply hz_inj
      rw [map_zero, algMul_assoc_all R' z y u]
      have hzu : algMulL R' 2 z u = 0 := hu_mem
      rw [hzu, map_zero]
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R' 2) u
    have hv_nmem : v ∉ QuadIdeal R' 2 := fun hm => hu_ne ((Submodule.Quotient.mk_eq_zero _).mpr hm)
    let v2 : TwoQudit 3 := fun p => v ![p.1, p.2]
    let evalV : opKerQ h' →ₗ[ℂ] ℂ :=
      { toFun := fun M => v2 ⬝ᵥ M.val
        map_add' := fun M₁ M₂ => by simp [dotProduct_add]
        map_smul' := fun c M => by simp [dotProduct_smul] }
    have heval_ne : evalV ≠ 0 := by
      obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h' hv_nmem
      let M : TwoQudit 3 := fun p => Φ ![p.1, p.2]
      have hM_mem : M ∈ opKerQ h' := by
        have hsat := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 2) ≠ ⟨1, by decide⟩) Φ).mp
          (hΦ 0 (by decide))) (fun _ => 0)
        convert hsat using 1
        ext ⟨a, b⟩; simp only [sliceQ, M]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
      have hdot_eq : v2 ⬝ᵥ M = v ⬝ᵥ Φ := by
        let e2 : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
          { toFun := fun p => ![p.1, p.2], invFun := fun s => (s 0, s 1),
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun s => by funext i; fin_cases i <;> rfl }
        exact Fintype.sum_equiv e2 _ _ fun _ => rfl
      intro h0
      exact hdot (by rw [← hdot_eq]; exact congr_arg (fun g : opKerQ h' →ₗ[ℂ] ℂ => g ⟨M, hM_mem⟩) h0)
    have hdim_kerV : Module.finrank ℂ (LinearMap.ker evalV) = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalV
      rw [hK'] at hrn
      have hpos : 0 < Module.finrank ℂ (LinearMap.range evalV) := by
        rw [Module.finrank_pos_iff]
        have hex : ∃ M, evalV M ≠ 0 := by by_contra hall; push Not at hall; exact heval_ne (LinearMap.ext hall)
        rcases hex with ⟨M, hM⟩
        exact ⟨⟨⟨evalV M, M, rfl⟩, 0, fun e => hM (congr_arg Subtype.val e)⟩⟩
      have hle1 : Module.finrank ℂ (LinearMap.range evalV) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
      omega
    let K' : Submodule ℂ (TwoQudit 3) := (LinearMap.ker evalV).map (opKerQ h').subtype
    refine ⟨K', by rintro _ ⟨M, _, rfl⟩; exact M.2,
      (Submodule.equivMapOfInjective (opKerQ h').subtype Subtype.val_injective _).finrank_eq.symm.trans hdim_kerV,
      fun Φ hΦ t => ?_⟩
    have hmemK : sliceQ Φ 0 ⟨1, by decide⟩ t ∈ opKerQ h' :=
      ((applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp (hΦ 0 (by decide))) t
    refine ⟨⟨sliceQ Φ 0 ⟨1, by decide⟩ t, hmemK⟩, ?_, rfl⟩
    change v2 ⬝ᵥ sliceQ Φ 0 ⟨1, by decide⟩ t = 0
    have hmul_ideal : mulRQ (Pi.single (t 2) 1) v ∈ QuadIdeal R' 3 :=
      (Submodule.Quotient.mk_eq_zero _).mp (hu_right (Pi.single (t 2) 1))
    have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h' hmul_ideal hΦ
    have heq : mulRQ (Pi.single (t 2) 1) v ⬝ᵥ Φ = v2 ⬝ᵥ sliceQ Φ 0 ⟨1, by decide⟩ t := by
      let e3 : ((Fin 3 × Fin 3) × Fin 3) ≃ (Fin 3 → Fin 3) :=
        { toFun := fun ⟨⟨a, b⟩, c⟩ => ![a, b, c], invFun := fun s => ((s 0, s 1), s 2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun s => by funext i; fin_cases i <;> rfl }
      rw [dotProduct, dotProduct, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single (t 2)]
      · refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
        have hinit : Fin.init ![a, b, t 2] = ![a, b] := by funext i; fin_cases i <;> rfl
        have hset : setTwoQ t 0 ⟨1, by decide⟩ a b = ![a, b, t 2] := by
          funext i; fin_cases i <;> simp [setTwoQ]
        simp only [e3, Equiv.coe_fn_mk, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, v2, sliceQ]
        rw [hinit, hset]; simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
        simp [e3, mulRQ, Pi.single_apply, hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rwa [← heq]
  obtain ⟨K', hK'_le, hK'_dim, hK'_slices⟩ := hleft_sub h hdimK hdim3 hL_inj
  have hrev_dimK : Module.finrank ℂ (opKerQ (revOp h)) = 4 := by
    let eSwapK : opKerQ h ≃ₗ[ℂ] opKerQ (revOp h) :=
      { toFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mpr M.2⟩
        invFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mp M.2⟩
        left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [← eSwapK.finrank_eq, hdimK]
  have hrev_dim3 : Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) = 3 := by
    let eG3 : GroundSpace1DOpenQ h 3 ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) 3 :=
      { toFun := fun ψ => ⟨fun s => ψ.val (fun k => s (Fin.rev k)), fun i hi => by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t; rw [mem_opKerQ_revOp_iff]
          let j : Fin 3 := ⟨1 - i.val, by omega⟩
          have hj : j.val + 1 < 3 := by dsimp [j]; omega
          have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ.val).mp (ψ.2 j hj)) (fun k => t (Fin.rev k))
          have hslice : (fun p : Fin 3 × Fin 3 =>
              sliceQ (fun s => ψ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
              sliceQ ψ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) := by
            ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg ψ.val; funext k
            fin_cases i <;> fin_cases k <;> simp [j, setTwoQ] at hi ⊢
          rwa [hslice]⟩
        invFun := fun φ => ⟨fun s => φ.val (fun k => s (Fin.rev k)), fun i hi => by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
          let j : Fin 3 := ⟨1 - i.val, by omega⟩
          have hj : j.val + 1 < 3 := by dsimp [j]; omega
          have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsatj := ((applyTwoSiteQ_eq_zero_iff (revOp h) hnej φ.val).mp (φ.2 j hj)) (fun k => t (Fin.rev k))
          rw [mem_opKerQ_revOp_iff] at hsatj
          have hslice : sliceQ (fun s => φ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t =
              (fun p : Fin 3 × Fin 3 => sliceQ φ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) (p.2, p.1)) := by
            ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg φ.val; funext k
            fin_cases i <;> fin_cases k <;> simp [j, setTwoQ] at hi ⊢
          rwa [hslice]⟩
        left_inv := fun _ => Subtype.ext (by ext s; simp [Fin.rev_rev])
        right_inv := fun _ => Subtype.ext (by ext s; simp [Fin.rev_rev])
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [← eG3.finrank_eq, hdim3]
  obtain ⟨K''_rev, _, hK''_rev_dim, hK''_rev_slices⟩ := hleft_sub (revOp h) hrev_dimK hrev_dim3 hR_inj
  let swapMap : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
    { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let K'' : Submodule ℂ (TwoQudit 3) := K''_rev.map swapMap.toLinearMap
  have hK''_dim : Module.finrank ℂ K'' = 3 := by rw [LinearEquiv.finrank_map_eq, hK''_rev_dim]
  have hK''_slices : ∀ Φ ∈ GroundSpace1DOpenQ h 3, ∀ t : Fin 3 → Fin 3, sliceQ Φ 1 ⟨2, by decide⟩ t ∈ K'' := by
    intro Φ hΦ t
    let Φrev : QState 3 (Fin 3) := fun s => Φ (fun k => s (Fin.rev k))
    have hΦrev : Φrev ∈ GroundSpace1DOpenQ (revOp h) 3 := by
      intro i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t'; rw [mem_opKerQ_revOp_iff]
      let j : Fin 3 := ⟨1 - i.val, by omega⟩
      have hj : j.val + 1 < 3 := by dsimp [j]; omega
      have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej Φ).mp (hΦ j hj)) (fun k => t' (Fin.rev k))
      have hslice : (fun p : Fin 3 × Fin 3 => sliceQ Φrev i ⟨i.val + 1, hi⟩ t' (p.2, p.1)) =
          sliceQ Φ j ⟨j.val + 1, hj⟩ (fun k => t' (Fin.rev k)) := by
        ext ⟨a, b⟩; simp only [sliceQ, Φrev]; congr 1; funext k
        fin_cases i <;> fin_cases k <;> simp [j, setTwoQ] at hi ⊢
      rwa [hslice]
    refine ⟨sliceQ Φrev 0 ⟨1, by decide⟩ (fun k => t (Fin.rev k)), hK''_rev_slices Φrev hΦrev _, ?_⟩
    ext ⟨a, b⟩; simp only [swapMap, LinearMap.coe_mk, AddHom.coe_mk, sliceQ, Φrev]
    congr 1; funext k; fin_cases k <;> simp [setTwoQ]
  by_cases hKK : K' = K''
  · -- `K' = K''`: `dim K' = 3` and `G_3(h) ≤ G_3(K')`, so `dim G_3(K') ≥ 3` → `qutrit_dimK_three_g3_ge_three_ff`!
    let h' := opOfSubspace K'
    have hker' : opKerQ h' = K' := opKerQ_opOfSubspace K'
    have hG3_le : GroundSpace1DOpenQ h 3 ≤ GroundSpace1DOpenQ h' 3 := by
      intro Φ hΦ i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h' hne]; intro t; rw [hker']
      fin_cases i
      · exact hK'_slices Φ hΦ t
      · rw [hKK]; exact hK''_slices Φ hΦ t
      · simp at hi
    have hdim3' : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3) :=
      hdim3.symm.le.trans (Submodule.finrank_mono hG3_le)
    have hff' := qutrit_dimK_three_g3_ge_three_ff h' (by rw [hker', hK'_dim]) hdim3'
    intro L; exact isFF1DOpenQ_of_opKerQ_le (by rw [hker']; exact hK'_le) (hff' L)
  · -- `K' ≠ K''`: `dim (K' ⊓ K'') ≤ 2`, and the interior 4 sites `(1, 2, 3, 4)` of any nonzero
    -- `Ψ ∈ G_6(h)` give a nonzero state in `G_4(K' ⊓ K'')`, closed in 1 line by `cutoff_1d_open_dimK_le_two`!
    let Kmid : Submodule ℂ (TwoQudit 3) := K' ⊓ K''
    have hmid_le2 : Module.finrank ℂ Kmid ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hle3 : Module.finrank ℂ Kmid ≤ 3 :=
        (Submodule.finrank_mono (inf_le_left : Kmid ≤ K')).trans hK'_dim.le
      have heq1 : Kmid = K' := Submodule.eq_of_le_of_finrank_le (inf_le_left : Kmid ≤ K') (by omega)
      have heq2 : Kmid = K'' := Submodule.eq_of_le_of_finrank_le (inf_le_right : Kmid ≤ K'') (by omega)
      exact hKK (heq1.symm.trans heq2)
    let hmid := opOfSubspace Kmid
    have hker_mid : opKerQ hmid = Kmid := opKerQ_opOfSubspace Kmid
    rcases h6 with ⟨Ψ, hΨ_ne, hΨ_mem⟩
    have hex_s₀ : ∃ s₀ : Fin 6 → Fin 3, Ψ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
    rcases hex_s₀ with ⟨s₀, hs₀_nz⟩
    let a₀ : Fin 3 := s₀ 0
    let c₀ : Fin 3 := s₀ 5
    -- Interior 4-site slice `φ(u) := Ψ ![a₀, u 0, u 1, u 2, u 3, c₀]` is nonzero and lies in `G_4(hmid)`!
    let φ : QState 3 (Fin 4) := fun u => Ψ ![a₀, u 0, u 1, u 2, u 3, c₀]
    have hφ_ne : φ ≠ 0 := by
      intro h0; apply hs₀_nz
      have h1 := congr_fun h0 ![s₀ 1, s₀ 2, s₀ 3, s₀ 4]
      convert h1 using 1; congr 1; funext k; fin_cases k <;> rfl
    -- Four contiguous 3-site windows of `Ψ ∈ G_6(h)` via `cons`/`snoc`:
    have hwin3_0 : ∀ (c3 c4 c5 : Fin 3),
        (fun w : Fin 3 → Fin 3 => Ψ ![w 0, w 1, w 2, c3, c4, c5]) ∈ GroundSpace1DOpenQ h 3 := fun c3 c4 c5 => by
      have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ_mem c5) c4) c3
      convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
    have hwin3_1 : ∀ (a0 c4 c5 : Fin 3),
        (fun w : Fin 3 → Fin 3 => Ψ ![a0, w 0, w 1, w 2, c4, c5]) ∈ GroundSpace1DOpenQ h 3 := fun a0 c4 c5 => by
      have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem a0) c5) c4
      convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
    have hwin3_2 : ∀ (a0 a1 c5 : Fin 3),
        (fun w : Fin 3 → Fin 3 => Ψ ![a0, a1, w 0, w 1, w 2, c5]) ∈ GroundSpace1DOpenQ h 3 := fun a0 a1 c5 => by
      have h3 := snoc_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem a0) a1) c5
      convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
    have hwin3_3 : ∀ (a0 a1 a2 : Fin 3),
        (fun w : Fin 3 → Fin 3 => Ψ ![a0, a1, a2, w 0, w 1, w 2]) ∈ GroundSpace1DOpenQ h 3 := fun a0 a1 a2 => by
      have h3 := cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem a0) a1) a2
      convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
    have hmid_ff4 : IsFF1DOpenQ hmid 4 := by
      refine ⟨φ, hφ_ne, fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff hmid hne]; intro t; rw [hker_mid]
      fin_cases i
      · dsimp only; constructor
        · have h1 := hK'_slices _ (hwin3_1 a₀ (t 3) c₀) ![t 0, t 1, t 2]
          have heq : sliceQ φ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t =
              sliceQ (fun w => Ψ ![a₀, w 0, w 1, w 2, t 3, c₀]) 0 ⟨1, by decide⟩ ![t 0, t 1, t 2] := by
            ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1
          change sliceQ φ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t ∈ K'; rw [heq]; exact h1
        · have h2 := hK''_slices _ (hwin3_0 (t 2) (t 3) c₀) ![a₀, t 0, t 1]
          have heq : sliceQ φ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t =
              sliceQ (fun w => Ψ ![w 0, w 1, w 2, t 2, t 3, c₀]) 1 ⟨2, by decide⟩ ![a₀, t 0, t 1] := by
            ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1
          change sliceQ φ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t ∈ K''; rw [heq]; exact h2
      · dsimp only; constructor
        · have h1 := hK'_slices _ (hwin3_2 a₀ (t 0) c₀) ![t 1, t 2, t 3]
          have heq : sliceQ φ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t =
              sliceQ (fun w => Ψ ![a₀, t 0, w 0, w 1, w 2, c₀]) 0 ⟨1, by decide⟩ ![t 1, t 2, t 3] := by
            ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1
          change sliceQ φ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t ∈ K'; rw [heq]; exact h1
        · have h2 := hK''_slices _ (hwin3_1 a₀ (t 3) c₀) ![t 0, t 1, t 2]
          have heq : sliceQ φ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t =
              sliceQ (fun w => Ψ ![a₀, w 0, w 1, w 2, t 3, c₀]) 1 ⟨2, by decide⟩ ![t 0, t 1, t 2] := by
            ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1
          change sliceQ φ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t ∈ K''; rw [heq]; exact h2
      · dsimp only; constructor
        · have h1 := hK'_slices _ (hwin3_3 a₀ (t 0) (t 1)) ![t 2, t 3, c₀]
          have heq : sliceQ φ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t =
              sliceQ (fun w => Ψ ![a₀, t 0, t 1, w 0, w 1, w 2]) 0 ⟨1, by decide⟩ ![t 2, t 3, c₀] := by
            ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1
          change sliceQ φ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t ∈ K'; rw [heq]; exact h1
        · have h2 := hK''_slices _ (hwin3_2 a₀ (t 0) c₀) ![t 1, t 2, t 3]
          have heq : sliceQ φ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t =
              sliceQ (fun w => Ψ ![a₀, t 0, w 0, w 1, w 2, c₀]) 1 ⟨2, by decide⟩ ![t 1, t 2, t 3] := by
            ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1
          change sliceQ φ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t ∈ K''; rw [heq]; exact h2
      · simp at hi
    have hff_mid := cutoff_1d_open_dimK_le_two hmid (by rw [hker_mid]; exact hmid_le2) hmid_ff4
    intro L
    exact isFF1DOpenQ_of_opKerQ_le (by rw [hker_mid]; exact inf_le_left.trans hK'_le) (hff_mid L)

end PU2
