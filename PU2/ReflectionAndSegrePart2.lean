module

public import PU2.ReflectionAndSegre

@[expose] public section


/-!
# PU2.ReflectionAndSegrePart2: Reflection-Symmetric Dim-2 Collapse, Complete Qutrit Cutoffs, Witnesses & Spin-1 SU(2) / AKLT

Companion module to `PU2.ReflectionAndSegre` establishing (zero `sorry`, zero `native_decide`,
standard Lean axioms `[propext, Classical.choice, Quot.sound]`):

1. **Universal Spatial-Reflection-Symmetric Dim-2 One-Step Collapse (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
   - `exists_rankOne_of_subspace2_dim_ge_two`: Applies Theorem 1A (`exists_rankOne_of_finrank_le`)
     at `m = n = 2` to extract a rank-1 tensor from any `dim ≥ 2` subspace of `opKerQ h ⊓ (S ⊗ S)`.
   - `refSym_dim_groundSpace_eq_two_one_step`: `IsRefSymOpQ h → dim G_L = 2 → IsFF1DOpenQ h (L + 1) → ∀ M, IsFF1DOpenQ h M`.
   - `refSym_dimK_le_two_1d_open_cutoff_upper` & `refSym_dimK_le_two_1d_open_cutoff_exact`:
     Exact 1D open cutoff **`= 3`** for ALL `d ≥ 1` (sharp for all `d ≥ 2`).
2. **Reflection-Symmetric Qutrit (`d = 3`, ALL ranks `r = 0..9`) Cutoffs & Sharp PSD Witnesses**:
   - `refSym_qutrit_rank_ge_six_1d_open_cutoff_upper` & `refSym_qutrit_rank_ge_six_1d_open_cutoff_exact`:
     Exact 1D open cutoff **`= 4`** for `rank ≥ 6` (`dim K ≤ 3`).
   - `refSym_qutrit_all_ranks_solution`: Complete solution for ALL ranks `r = 0..9`.
   - `refSym_subkernel_trap_dim3_ff`: Sharpens `subkernel_trap_dim3_ff` from `L = 6` to `L = 5` under `IsRefSymOpQ`.
   - `refSym_qutrit_r5_witness_lower_5`: Explicit PSD, `IsRefSymOpQ`, `U(1)`-conserving rank-5 witness (`L = 4` FF, `L = 5` frustrated).
   - `refSym_qutrit_r4_periodic_witness_lower_5`: Explicit PSD, `IsRefSymOpQ` rank-4 witness FF on all open `L`, all even rings, and `L = 3`, frustrated at `L = 5`.
3. **Complete Exact `SU(2)`-Invariant Spin-1 (`d = 3`) Classification (`= 4`) & Spin-1 AKLT Pauli TI-MPS**:
   - `aklt_pauli_ti_mps_ff` & `akltOp3_properties`: Explicit bond-dim-2 Pauli-matrix `(σ_x, σ_y, σ_z)`
     TI-MPS proving Spin-1 AKLT is 1D open FF for ALL `L` AND 1D periodic FF for ALL `L ≥ 2`.
   - `su2_spin1_1d_open_cutoff_exact`: Complete 8-case Clebsch–Gordan classification proving exact
     1D open cutoff **`= 4`** for all `SU(2)`-invariant spin-1 interactions!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 4: Universal Reflection-Symmetric Dim-2 One-Step Collapse (ALL `d ≥ 1`),
    Complete Reflection-Symmetric Qutrit Solution, Sharp Witnesses & Spin-1 `SU(2)` / AKLT Classification -/

section RefSymCollapseAndQutrit

/-- Under spatial-reflection symmetry, spatial reversal preserves `GroundSpace1DOpenQ h L`. -/
lemma revState_mem_groundSpace1DOpenQ_of_refSym {d L : ℕ} {h : TwoQuditOp d}
    (href : IsRefSymOpQ h) {Φ : QState d (Fin L)} (hΦ : Φ ∈ GroundSpace1DOpenQ h L) :
    (fun s : Fin L → Fin d => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ h L := by
  have hrev := rev_mem_gs_b4 hΦ
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  have hsat := (applyTwoSiteQ_eq_zero_iff (revOp h) hne _).mp (hrev i hi)
  intro t
  rw [← (isRefSymOpQ_iff_opKerQ_revOp h).mp href]
  exact hsat t

/-- Under spatial-reflection symmetry, ANY single nonzero rank-1 tensor `u ⊗ v ∈ opKerQ h`
    immediately gives checkerboard ground states across ALL 4 bipartite geometries! -/
theorem exists_rankOne_imp_refSym_ff {d : ℕ} {h : TwoQuditOp d} (href : IsRefSymOpQ h)
    (hrk1 : ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ h h L) := by
  rcases hrk1 with ⟨u, v, hu, hv, huv⟩
  have hvu : tensorVecQ v u ∈ opKerQ h := by
    convert href _ huv using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  have h1d := checkerboard_1d_ff hu hv huv hvu
  have h2d := checkerboard_2d_ff hu hv huv hvu huv hvu
  exact ⟨h1d.1, h1d.2, h2d.1, h2d.2⟩

/-- **Segre `(2, 2)` Subspace Lemma (ALL `d ≥ 1`)**:
    If `S ≤ ℂ^d` has `dim S ≤ 2` and `dim (opKerQ h ⊓ (S ⊗ S)) ≥ 2`, then `opKerQ h` contains
    a nonzero rank-1 tensor `u ⊗ v` (immediate application of Theorem 1A `exists_rankOne_of_finrank_le`
    at `m = n = 2`)! -/
theorem exists_rankOne_of_subspace2_dim_ge_two {d : ℕ} (h : TwoQuditOp d)
    (S : Submodule ℂ (Qudit d)) (hS : Module.finrank ℂ S ≤ 2)
    (hdim : 2 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S)) :
    ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  classical
  -- First rule out `finrank S ≤ 1` (since then `dim (S ⊗ S) ≤ 1 < 2`)!
  have hS2 : Module.finrank ℂ S = 2 := by
    by_contra hne
    have hSle1 : Module.finrank ℂ S ≤ 1 := by omega
    by_cases hS0 : Module.finrank ℂ S = 0
    · have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS0
      have hKbot : opKerQ h ⊓ tensorSubspace S S = ⊥ := by
        rw [eq_bot_iff]; intro M hM
        rw [Submodule.mem_bot]; ext ⟨a, b⟩
        have h1 := ((mem_tensorSubspace_iff_slices S S M).mp hM.2).1 b
        rw [hSbot, Submodule.mem_bot] at h1
        exact congr_fun h1 a
      rw [hKbot, finrank_bot] at hdim; omega
    · have hS1 : Module.finrank ℂ S = 1 := by omega
      let b1 := Module.finBasisOfFinrankEq ℂ S hS1
      let emb1 : ℂ →ₗ[ℂ] TwoQudit d :=
        { toFun := fun c p => c * (b1 0).val p.1 * (b1 0).val p.2
          map_add' := fun _ _ => by ext ⟨a, b⟩; simp; ring
          map_smul' := fun _ _ => by ext ⟨a, b⟩; simp; ring }
      have hle_rng : tensorSubspace S S ≤ LinearMap.range emb1 := by
        intro M hM
        have hcol : ∀ b : Fin d, (fun a => M (a, b)) ∈ S := ((mem_tensorSubspace_iff_slices S S M).mp hM).1
        have hrow : ∀ a : Fin d, (fun b => M (a, b)) ∈ S := ((mem_tensorSubspace_iff_slices S S M).mp hM).2
        have hneq0 : (b1 0).val ≠ 0 := fun h0 => b1.ne_zero 0 (Subtype.ext h0)
        have hex_a : ∃ a₀ : Fin d, (b1 0).val a₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hneq0 (funext hall)
        rcases hex_a with ⟨a₀, ha₀⟩
        let f : Fin d → ℂ := fun b => b1.repr ⟨fun a => M (a, b), hcol b⟩ 0
        have hMf : ∀ a b, M (a, b) = f b * (b1 0).val a := fun a b => by
          have h1 := congr_fun (congr_arg Subtype.val (b1.sum_repr ⟨fun a' => M (a', b), hcol b⟩)) a
          rw [Fin.sum_univ_one] at h1
          simpa [f, mul_comm] using h1.symm
        let c : ℂ := ((b1 0).val a₀)⁻¹ * b1.repr ⟨fun b => M (a₀, b), hrow a₀⟩ 0
        refine ⟨c, ?_⟩
        ext ⟨a, b⟩
        have h1 := congr_fun (congr_arg Subtype.val (b1.sum_repr ⟨fun b' => M (a₀, b'), hrow a₀⟩)) b
        rw [Fin.sum_univ_one] at h1
        have hfb : f b = c * (b1 0).val b := by
          have h2 : f b * (b1 0).val a₀ = b1.repr ⟨fun b' => M (a₀, b'), hrow a₀⟩ 0 * (b1 0).val b := by
            rw [← hMf a₀ b]; simpa using h1.symm
          dsimp [c]; field_simp [ha₀] at h2 ⊢; linear_combination h2
        simp only [emb1, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hMf a b, hfb]; ring
      have hdim_le1 : Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) ≤ 1 := by
        have h1 : opKerQ h ⊓ tensorSubspace S S ≤ LinearMap.range emb1 := inf_le_right.trans hle_rng
        exact (Submodule.finrank_mono h1).trans ((LinearMap.finrank_range_le emb1).trans (by simp))
      omega
  let bS : Module.Basis (Fin 2) ℂ S := Module.finBasisOfFinrankEq ℂ S hS2
  let emb : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] TwoQudit d :=
    { toFun := fun M p => ∑ i : Fin 2, ∑ j : Fin 2, M (i, j) * (bS i).val p.1 * (bS j).val p.2
      map_add' := fun M₁ M₂ => by
        ext ⟨a, b⟩; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext ⟨a, b⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    have hinner : ∀ (a : Fin d) (j : Fin 2), ∑ i : Fin 2, M (i, j) * (bS i).val a = 0 := by
      intro a j
      have h0 : ∑ j' : Fin 2, (∑ i : Fin 2, M (i, j') * (bS i).val a) • bS j' = 0 := by
        apply Subtype.ext; ext b
        have hMb := congr_fun hM (a, b)
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hMb
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        rw [← hMb, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => by rw [Finset.sum_mul]
      exact Fintype.linearIndependent_iff.mp bS.linearIndependent _ h0 j
    ext ⟨i, j⟩
    have h0 : ∑ i' : Fin 2, M (i', j) • bS i' = 0 := by
      apply Subtype.ext; ext a
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      exact hinner a j
    exact Fintype.linearIndependent_iff.mp bS.linearIndependent _ h0 i
  -- Show `tensorSubspace S S ≤ range emb`!
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  let projS : Qudit d →ₗ[ℂ] S :=
    LinearMap.fst ℂ S S' ∘ₗ (Submodule.prodEquivOfIsCompl S S' hS').symm.toLinearMap
  have hprojS_eq : ∀ s : S, projS s.val = s := fun s => by
    have hp : (Submodule.prodEquivOfIsCompl S S' hS').symm s.val = (s, 0) :=
      (Submodule.prodEquivOfIsCompl S S' hS').injective (by rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _)
    change LinearMap.fst ℂ S S' ((Submodule.prodEquivOfIsCompl S S' hS').symm s.val) = s
    rw [hp, LinearMap.fst_apply]
  have hle_rng : tensorSubspace S S ≤ LinearMap.range emb := by
    intro M hM
    have hcol : ∀ b : Fin d, (fun a => M (a, b)) ∈ S := ((mem_tensorSubspace_iff_slices S S M).mp hM).1
    have hrow : ∀ a : Fin d, (fun b => M (a, b)) ∈ S := ((mem_tensorSubspace_iff_slices S S M).mp hM).2
    let c (j : Fin 2) : Qudit d := fun a => bS.repr ⟨fun b => M (a, b), hrow a⟩ j
    have hc_mem : ∀ j : Fin 2, c j ∈ S := fun j => by
      let f : Qudit d →ₗ[ℂ] ℂ := bS.coord j ∘ₗ projS
      have hceq : c j = ∑ b : Fin d, f (Pi.single b 1) • (fun a => M (a, b)) := by
        ext a
        have hdec : (fun b => M (a, b)) = ∑ b : Fin d, M (a, b) • Pi.single b (1 : ℂ) := by
          ext b'; simp [Finset.sum_apply, Pi.single_apply]
        have hf_eq : c j a = f (fun b => M (a, b)) := by
          change bS.repr ⟨fun b => M (a, b), hrow a⟩ j = bS.coord j (projS (⟨fun b => M (a, b), hrow a⟩ : S).val)
          rw [hprojS_eq, Module.Basis.coord_apply]
        rw [hf_eq]
        conv_lhs => rw [hdec, map_sum]
        simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hceq]
      exact Submodule.sum_mem _ fun b _ => S.smul_mem _ (hcol b)
    let M0 : Fin 2 × Fin 2 → ℂ := fun p => bS.repr ⟨c p.2, hc_mem p.2⟩ p.1
    refine ⟨M0, ?_⟩
    ext ⟨a, b⟩
    have h1 := congr_fun (congr_arg Subtype.val (bS.sum_repr ⟨fun b' => M (a, b'), hrow a⟩)) b
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∀ j : Fin 2, c j a = ∑ i : Fin 2, M0 (i, j) * (bS i).val a := fun j => by
      have hj := congr_fun (congr_arg Subtype.val (bS.sum_repr ⟨c j, hc_mem j⟩)) a
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      exact hj.symm
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ i : Fin 2, M0 (i, j) * (bS i).val a * (bS j).val b) = c j a * (bS j).val b
    rw [h2 j, Finset.sum_mul]
  -- Pull back `K' := opKerQ h ⊓ tensorSubspace S S` to `K0 ≤ (Fin 2 × Fin 2 → ℂ)` (`dim K0 ≥ 2`)!
  let K' := opKerQ h ⊓ tensorSubspace S S
  let K0 : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := K'.comap emb
  have hK0_dim : 2 ≤ Module.finrank ℂ K0 := by
    let eqv : K0 ≃ₗ[ℂ] K' :=
      { toFun := fun x => ⟨emb x.val, x.property⟩
        invFun := fun y =>
          ⟨Classical.choose (hle_rng y.property.2), by
            have hspec := Classical.choose_spec (hle_rng y.property.2)
            change emb (Classical.choose _) ∈ K'; rw [hspec]; exact y.property⟩
        left_inv := fun x => Subtype.ext (hemb_inj (Classical.choose_spec (hle_rng (x.property.2))))
        right_inv := fun y => Subtype.ext (Classical.choose_spec (hle_rng y.property.2))
        map_add' := fun _ _ => Subtype.ext (map_add emb _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul emb _ _) }
    rw [eqv.finrank_eq]; exact hdim
  -- Orthogonal complement `R0 := { r | ∀ x ∈ K0, r ⬝ᵥ x = 0 }` has `dim R0 ≤ 4 - 2 = 2`!
  let bK0 := Module.finBasis ℂ K0
  let evK0 : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ K0) → ℂ) :=
    { toFun := fun r k => r ⬝ᵥ (bK0 k).val
      map_add' := fun _ _ => by ext k; exact add_dotProduct _ _ _
      map_smul' := fun _ _ => by ext k; exact smul_dotProduct _ _ _ }
  have hev_surj : Function.Surjective evK0 := by
    obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl K0
    let projK0 : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] K0 :=
      LinearMap.fst ℂ K0 C0 ∘ₗ (Submodule.prodEquivOfIsCompl K0 C0 hC0).symm.toLinearMap
    intro f
    let g : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ := (bK0.constr ℂ f) ∘ₗ projK0
    refine ⟨fun p => g (Pi.single p 1), ?_⟩
    ext k
    change ∑ p : Fin 2 × Fin 2, g (Pi.single p 1) * (bK0 k).val p = f k
    have hdec : (bK0 k).val = ∑ p : Fin 2 × Fin 2, (bK0 k).val p • Pi.single p (1 : ℂ) := by
      ext p'; simp [Finset.sum_apply, Pi.single_apply]
    have hgk : g (bK0 k).val = f k := by
      have hp : (Submodule.prodEquivOfIsCompl K0 C0 hC0).symm (bK0 k).val = (bK0 k, 0) :=
        (Submodule.prodEquivOfIsCompl K0 C0 hC0).injective (by rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _)
      change (bK0.constr ℂ f) (LinearMap.fst ℂ K0 C0 ((Submodule.prodEquivOfIsCompl K0 C0 hC0).symm (bK0 k).val)) = f k
      rw [hp, LinearMap.fst_apply, Module.Basis.constr_basis]
    rw [← hgk]; conv_rhs => rw [hdec, map_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let R0 : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := LinearMap.ker evK0
  have hdimR0 : Module.finrank ℂ R0 + 2 ≤ 2 + 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evK0
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top] at hrn
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrn
    dsimp only [R0]; omega
  -- Apply Theorem 1A (`exists_rankOne_of_finrank_le`) at `m = n = 2`!
  obtain ⟨u₀, v₀, hu₀, hv₀, hR0_zero⟩ :=
    exists_rankOne_of_finrank_le (m := 2) (n := 2) (by decide) (by decide) R0 hdimR0
  have huv0_K0 : tensorVecQ u₀ v₀ ∈ K0 := by
    by_contra hnot
    obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl K0
    let projC0 : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] C0 :=
      LinearMap.snd ℂ K0 C0 ∘ₗ (Submodule.prodEquivOfIsCompl K0 C0 hC0).symm.toLinearMap
    have hproj_ne : projC0 (tensorVecQ u₀ v₀) ≠ 0 := by
      intro h0
      have hpair := (Submodule.prodEquivOfIsCompl K0 C0 hC0).apply_symm_apply (tensorVecQ u₀ v₀)
      set y := (Submodule.prodEquivOfIsCompl K0 C0 hC0).symm (tensorVecQ u₀ v₀)
      have hy2 : y.2 = 0 := h0
      have hsum : y.1.val + y.2.val = tensorVecQ u₀ v₀ := hpair
      rw [hy2, ZeroMemClass.coe_zero, add_zero] at hsum
      exact hnot (hsum ▸ y.1.property)
    let bC0 := Module.finBasis ℂ C0
    have hex_i : ∃ i, bC0.repr (projC0 (tensorVecQ u₀ v₀)) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hproj_ne (bC0.repr.injective (by ext i; simpa using hall i))
    rcases hex_i with ⟨i0, hi0⟩
    let g : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ := bC0.coord i0 ∘ₗ projC0
    let r : Fin 2 × Fin 2 → ℂ := fun p => g (Pi.single p 1)
    have hr_eval : ∀ x : Fin 2 × Fin 2 → ℂ, r ⬝ᵥ x = g x := fun x => by
      have hdec : x = ∑ p : Fin 2 × Fin 2, x p • Pi.single p (1 : ℂ) := by
        ext p'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdec, map_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hr_R0 : r ∈ R0 := by
      rw [LinearMap.mem_ker]; ext k
      change r ⬝ᵥ (bK0 k).val = 0
      rw [hr_eval]
      have hp : (Submodule.prodEquivOfIsCompl K0 C0 hC0).symm (bK0 k).val = (bK0 k, 0) :=
        (Submodule.prodEquivOfIsCompl K0 C0 hC0).injective (by rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _)
      change bC0.coord i0 (LinearMap.snd ℂ K0 C0 ((Submodule.prodEquivOfIsCompl K0 C0 hC0).symm (bK0 k).val)) = 0
      rw [hp, LinearMap.snd_apply, map_zero]
    have h0 := hR0_zero r hr_R0
    have hne : g (tensorVecQ u₀ v₀) ≠ 0 := hi0
    apply hne
    rw [← hr_eval]
    simpa [dotProduct, tensorVecQ] using h0
  let u : Qudit d := ∑ i : Fin 2, u₀ i • (bS i).val
  let v : Qudit d := ∑ j : Fin 2, v₀ j • (bS j).val
  have hu : u ≠ 0 := by
    intro h0; apply hu₀; ext i
    dsimp only [u] at h0
    have hsum : ∑ i' : Fin 2, u₀ i' • bS i' = 0 := Subtype.ext (by
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h0)
    exact Fintype.linearIndependent_iff.mp bS.linearIndependent u₀ hsum i
  have hv : v ≠ 0 := by
    intro h0; apply hv₀; ext j
    dsimp only [v] at h0
    have hsum : ∑ j' : Fin 2, v₀ j' • bS j' = 0 := Subtype.ext (by
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h0)
    exact Fintype.linearIndependent_iff.mp bS.linearIndependent v₀ hsum j
  have huv_eq : tensorVecQ u v = emb (tensorVecQ u₀ v₀) := by
    ext ⟨a, b⟩
    simp only [tensorVecQ, emb, LinearMap.coe_mk, AddHom.coe_mk, u, v, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨u, v, hu, hv, ?_⟩
  rw [huv_eq]
  exact huv0_K0.1

/-- **Theorem 4A (Universal Spatial-Reflection-Symmetric Dim-2 One-Step Collapse, ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    For EVERY spatial-reflection-symmetric interaction `h : TwoQuditOp d` (`IsRefSymOpQ h`) and
    EVERY `L ≥ 2`, if `dim G_L(h) = 2` and `IsFF1DOpenQ h (L + 1)`, then `∀ M, IsFF1DOpenQ h M`!
    *(Strictly sharpens the general 2-step `dim G_L = 2` plateau to a SINGLE step under spatial
    reflection symmetry, combining `dim_groundSpace_eq_two_two_step_plateau` with our Segre `(2, 2)`
    rank-1 existence theorem!)* -/
theorem refSym_dim_groundSpace_eq_two_one_step {d L : ℕ} (hL : 2 ≤ L) {h : TwoQuditOp d}
    (href : IsRefSymOpQ h)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 2)
    (hff : IsFF1DOpenQ h (L + 1)) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  classical
  by_cases hge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))
  · exact (dim_groundSpace_eq_two_two_step_plateau hL h hdimL hge2).2
  have hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) :=
    (isFF1DOpenQ_iff_finrank_pos h (L + 1)).mp hff
  have hdimL1 : Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) = 1 := by omega
  let b1 := Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h (L + 1)) hdimL1
  let Ξ : QState d (Fin (L + 1)) := (b1 0).val
  have hΞ_mem : Ξ ∈ GroundSpace1DOpenQ h (L + 1) := (b1 0).property
  have hΞ_ne : Ξ ≠ 0 := fun h0 => b1.ne_zero 0 (Subtype.ext h0)
  have hspanΞ : ∀ φ ∈ GroundSpace1DOpenQ h (L + 1), ∃ c : ℂ, φ = c • Ξ := fun φ hφ => by
    refine ⟨b1.repr ⟨φ, hφ⟩ 0, ?_⟩
    have h1 := congr_arg Subtype.val (b1.sum_repr ⟨φ, hφ⟩).symm
    rw [Fin.sum_univ_one] at h1; exact h1
  -- Spatial reversal sends `Ξ` to `ε • Ξ` (`ε^2 = 1`, so `ε ≠ 0`)!
  let RΞ : QState d (Fin (L + 1)) := fun s => Ξ (fun i => s i.rev)
  obtain ⟨ε, hRΞ⟩ := hspanΞ RΞ (revState_mem_groundSpace1DOpenQ_of_refSym href hΞ_mem)
  have hε_ne : ε ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hRΞ
    apply hΞ_ne; ext s
    have := congr_fun hRΞ (fun i => s i.rev)
    simpa [RΞ] using this
  -- Define left 1-site contraction span `W_L ≤ GroundSpace1DOpenQ h L`!
  let W_L : Submodule ℂ (QState d (Fin L)) :=
    Submodule.span ℂ { φ | ∃ a : Fin d, φ = fun t => Ξ (Fin.cons a t) }
  have hWL_le : W_L ≤ GroundSpace1DOpenQ h L := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact cons_mem_groundSpace1DOpenQ hΞ_mem a
  have hWL_ne : W_L ≠ ⊥ := by
    intro hbot; apply hΞ_ne; ext s
    have hmem : (fun t => Ξ (Fin.cons (s 0) t)) ∈ W_L := Submodule.subset_span ⟨s 0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congr_fun hmem (Fin.tail s)
    rwa [Fin.cons_self_tail] at h1
  have hWL_pos : 0 < Module.finrank ℂ W_L := by
    rw [Module.finrank_pos_iff]
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWL_ne
    exact ⟨⟨⟨v, hv_mem⟩, 0, fun e => hv_ne (congr_arg Subtype.val e)⟩⟩
  have hWL_le2 : Module.finrank ℂ W_L ≤ 2 := (Submodule.finrank_mono hWL_le).trans hdimL.le
  by_cases hWL1 : Module.finrank ℂ W_L = 1
  · -- `Ξ` factors as `u ⊗ Φ` (`u ≠ 0, Φ ≠ 0`) → nonzero rank-1 `(0, 1)` slice in `opKerQ h`!
    let bW := Module.finBasisOfFinrankEq ℂ W_L hWL1
    let Φ : QState d (Fin L) := (bW 0).val
    have hΦ_ne : Φ ≠ 0 := fun h0 => bW.ne_zero 0 (Subtype.ext h0)
    let u : Qudit d := fun a => bW.repr ⟨fun t => Ξ (Fin.cons a t), Submodule.subset_span ⟨a, rfl⟩⟩ 0
    have hΞ_fac : ∀ a t, Ξ (Fin.cons a t) = u a * Φ t := fun a t => by
      have h1 := congr_fun (congr_arg Subtype.val (bW.sum_repr ⟨fun t' => Ξ (Fin.cons a t'),
        Submodule.subset_span ⟨a, rfl⟩⟩)) t
      rw [Fin.sum_univ_one] at h1; simpa [u, Φ] using h1.symm
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hΞ_ne; ext s
      rw [← Fin.cons_self_tail s, hΞ_fac, hu0]; simp
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin L → Fin d, Φ t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hΦ_ne (funext hall)
    let v : Qudit d := fun b => Φ (Function.update t₀ ⟨0, by omega⟩ b)
    have hv_ne : v ≠ 0 := by
      intro hv0; apply ht₀
      have h1 := congr_fun hv0 (t₀ ⟨0, by omega⟩)
      simpa [v, Function.update_eq_self] using h1
    let i0 : Fin (L + 1) := ⟨0, by omega⟩
    let i1 : Fin (L + 1) := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
    have hsat0 := ((applyTwoSiteQ_eq_zero_iff h hne01 Ξ).mp (hΞ_mem i0 (by dsimp [i0]; omega)))
      (Fin.cons (t₀ ⟨0, by omega⟩) t₀)
    have hslice : sliceQ Ξ i0 i1 (Fin.cons (t₀ ⟨0, by omega⟩) t₀) = tensorVecQ u v := by
      ext ⟨a, b⟩
      simp only [sliceQ, tensorVecQ, v]
      have hcfg : setTwoQ (Fin.cons (t₀ ⟨0, by omega⟩) t₀) i0 i1 a b =
          Fin.cons a (Function.update t₀ ⟨0, by omega⟩ b) := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · change setTwoQ _ i0 i1 a b i0 = a; exact setTwoQ_first _ _ _ _ _
        · by_cases hj0 : j = ⟨0, by omega⟩
          · subst hj0
            rw [Fin.cons_succ, Function.update_self, show (⟨0, by omega⟩ : Fin L).succ = i1 from Fin.ext rfl]
            exact setTwoQ_second _ hne01 a b
          · have h1 : j.succ ≠ i0 := Fin.succ_ne_zero j
            have h2 : j.succ ≠ i1 := fun e => hj0 (Fin.ext (by have := congr_arg Fin.val e; simp [i1] at this; exact this))
            simp [setTwoQ, h1, h2, hj0]
      rw [hcfg, hΞ_fac]
    rw [hslice] at hsat0
    exact (exists_rankOne_imp_refSym_ff href ⟨u, v, hu_ne, hv_ne, hsat0⟩).1
  · -- `finrank W_L = 2`, so `W_L = GroundSpace1DOpenQ h L`!
    have hWL_eq : W_L = GroundSpace1DOpenQ h L := Submodule.eq_of_le_of_finrank_eq hWL_le (by omega)
    -- Site-0 support `S ≤ ℂ^d` of `Ξ` has `finrank S ≤ 2`, and EVERY `φ ∈ G_L` has all site-0 vectors in `S`!
    let S : Submodule ℂ (Qudit d) :=
      Submodule.span ℂ { x : Qudit d | ∃ t : Fin L → Fin d, x = fun a => Ξ (Fin.cons a t) }
    have hS_dim : Module.finrank ℂ S ≤ 2 := by
      let bL := Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h L) hdimL
      let c0 : Qudit d := fun a => bL.repr ⟨fun t => Ξ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΞ_mem a⟩ 0
      let c1 : Qudit d := fun a => bL.repr ⟨fun t => Ξ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΞ_mem a⟩ 1
      have hS_le : S ≤ Submodule.span ℂ ({c0, c1} : Set (Qudit d)) := by
        rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
        have heq : (fun a => Ξ (Fin.cons a t)) = (bL 0).val t • c0 + (bL 1).val t • c1 := by
          ext a
          have h1 := congr_fun (congr_arg Subtype.val (bL.sum_repr
            ⟨fun t' => Ξ (Fin.cons a t'), cons_mem_groundSpace1DOpenQ hΞ_mem a⟩)) t
          rw [Fin.sum_univ_two] at h1
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, c0, c1] at h1 ⊢
          linear_combination -h1
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hle2 : Module.finrank ℂ (Submodule.span ℂ ({c0, c1} : Set (Qudit d))) ≤ 2 := by
        have hrg : ({c0, c1} : Set (Qudit d)) = Set.range ![c0, c1] := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
          constructor <;> rintro (rfl | rfl) <;> simp
        rw [hrg]; exact (finrank_span_le_card (R := ℂ) _).trans (by
          have : (Set.range (![c0, c1] : Fin 2 → Qudit d)).toFinset = Finset.univ.image ![c0, c1] := by
            ext x; simp only [Set.mem_toFinset, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
          rw [this]; exact Finset.card_image_le.trans (by simp))
      exact (Submodule.finrank_mono hS_le).trans hle2
    -- Right 1-site span `W_R` ALSO equals `G_L` (by `RΞ = ε • Ξ` and `IsRefSymOpQ h`)!
    let W_R : Submodule ℂ (QState d (Fin L)) :=
      Submodule.span ℂ { φ | ∃ c : Fin d, φ = fun t => Ξ (Fin.snoc t c) }
    have hWR_eq : W_R = GroundSpace1DOpenQ h L := by
      have hWR_le : W_R ≤ GroundSpace1DOpenQ h L := by
        rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; exact snoc_mem_groundSpace1DOpenQ hΞ_mem c
      let revL : QState d (Fin L) ≃ₗ[ℂ] QState d (Fin L) :=
        { toFun := fun φ s => φ (fun i => s i.rev), invFun := fun φ s => φ (fun i => s i.rev),
          left_inv := fun _ => by ext s; simp, right_inv := fun _ => by ext s; simp,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hrev_WL : W_L.map revL.toLinearMap ≤ W_R := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
        have heq : revL (fun t => Ξ (Fin.cons c t)) = ε • (fun t => Ξ (Fin.snoc t c)) := by
          ext t
          have h1 := congr_fun hRΞ (Fin.snoc t c)
          have hrev_snoc : (fun i : Fin (L + 1) => Fin.snoc (α := fun _ => Fin d) t c i.rev) =
              Fin.cons c (fun j : Fin L => t j.rev) := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · have h0rev : (0 : Fin (L + 1)).rev = Fin.last L := Fin.ext (by simp [Fin.rev])
              rw [h0rev, Fin.snoc_last]; rfl
            · have hrevj : j.succ.rev = (j.rev).castSucc := by apply Fin.ext; simp [Fin.rev]
              rw [hrevj, Fin.snoc_castSucc]; rfl
          simpa [revL, RΞ, hrev_snoc] using h1
        change revL (fun t => Ξ (Fin.cons c t)) ∈ W_R
        rw [heq]; exact W_R.smul_mem ε (Submodule.subset_span ⟨c, rfl⟩)
      have hdim_WR : 2 ≤ Module.finrank ℂ W_R := by
        have h1 : Module.finrank ℂ (W_L.map revL.toLinearMap) = 2 := by
          rw [LinearEquiv.finrank_map_eq, hWL_eq, hdimL]
        exact h1 ▸ Submodule.finrank_mono hrev_WL
      exact Submodule.eq_of_le_of_finrank_eq hWR_le (by have := (Submodule.finrank_mono hWR_le).trans hdimL.le; omega)
    -- Every `φ ∈ GroundSpace1DOpenQ h L = W_R` has all site-0 vectors in `S`!
    have hGL_site0 : ∀ φ ∈ GroundSpace1DOpenQ h L, ∀ r : Fin (L - 1) → Fin d,
        (fun b : Fin d => φ (Fin.cons b (fun j : Fin (L - 1) => r j) ∘
          (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv)) ∈ S := by
      intro φ hφ r
      rw [← hWR_eq] at hφ
      refine Submodule.span_induction (p := fun ψ _ =>
        (fun b : Fin d => ψ (Fin.cons b (fun j : Fin (L - 1) => r j) ∘
          (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv)) ∈ S) ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨c, rfl⟩
        -- `Fin.snoc (Fin.cons b r') c = Fin.cons b (Fin.snoc r' c)`!
        let r' : Fin L → Fin d := fun k =>
          if hk : k.val < L - 1 then r ⟨k.val, hk⟩ else c
        refine Submodule.subset_span ⟨r', ?_⟩
        ext b; dsimp only; congr 1; funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · have h0cast : (0 : Fin (L + 1)) = (⟨0, by omega⟩ : Fin L).castSucc := Fin.ext rfl
          have h0eq : (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv ⟨0, by omega⟩ = 0 := Fin.ext rfl
          rw [Fin.cons_zero, h0cast, Fin.snoc_castSucc]
          simp only [Function.comp_apply, h0eq, Fin.cons_zero]
        · by_cases hj : j.val < L - 1
          · have hlt : j.succ.val < L := by simp; omega
            have hcast : j.succ = (⟨j.succ.val, hlt⟩ : Fin L).castSucc := Fin.ext rfl
            have hidx : (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv ⟨j.succ.val, hlt⟩ =
                (⟨j.val, hj⟩ : Fin (L - 1)).succ := Fin.ext (by simp)
            rw [Fin.cons_succ, hcast, Fin.snoc_castSucc]
            simp only [Function.comp_apply, hidx, Fin.cons_succ, r', hj, ↓reduceDIte]
          · have hjL : j.succ = Fin.last L := Fin.ext (by have := j.isLt; simp; omega)
            rw [Fin.cons_succ, hjL, Fin.snoc_last]
            simp only [r', hj, ↓reduceDIte]
      · exact S.zero_mem
      · intro ψ₁ ψ₂ _ _ h1 h2; exact S.add_mem h1 h2
      · intro α ψ _ h1; exact S.smul_mem α h1
    -- All `(0, 1)`-slices `M_r(a, b) = Ξ (a, b, r)` lie in `opKerQ h ⊓ tensorSubspace S S`!
    let mkCfg (a b : Fin d) (r : Fin (L - 1) → Fin d) : Fin (L + 1) → Fin d :=
      Fin.cons a (Fin.cons b r ∘ (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv)
    let K' : Submodule ℂ (TwoQudit d) :=
      Submodule.span ℂ { M : TwoQudit d | ∃ r : Fin (L - 1) → Fin d, M = fun p => Ξ (mkCfg p.1 p.2 r) }
    have hK'_le : K' ≤ opKerQ h ⊓ tensorSubspace S S := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      refine ⟨?_, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun b => ?_, fun a => ?_⟩⟩
      · let i0 : Fin (L + 1) := ⟨0, by omega⟩
        let i1 : Fin (L + 1) := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
        have h0 : Fin d := ⟨0, by
          by_contra hd0; push Not at hd0
          have hd0' : d = 0 := by omega
          subst hd0'; apply hΞ_ne; ext s; exact Fin.elim0 (s ⟨0, by omega⟩)⟩
        have hsat := ((applyTwoSiteQ_eq_zero_iff h hne01 Ξ).mp (hΞ_mem i0 (by dsimp [i0]; omega)))
          (mkCfg h0 h0 r)
        have hslice_eq : (fun p : Fin d × Fin d => Ξ (mkCfg p.1 p.2 r)) = sliceQ Ξ i0 i1 (mkCfg h0 h0 r) := by
          ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k
          refine Fin.cases ?_ (fun j => ?_) k
          · change mkCfg a b r i0 = setTwoQ _ i0 i1 a b i0; rw [setTwoQ_first]; rfl
          · by_cases hj0 : j.val = 0
            · have hj : j.succ = i1 := Fin.ext (by simp [i1, hj0])
              rw [hj, setTwoQ_second _ hne01]
              have h0eq : (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv ⟨0, by omega⟩ = 0 := Fin.ext rfl
              rw [← hj]; dsimp only [mkCfg]; rw [Fin.cons_succ]; simp only [Function.comp_apply]
              rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, h0eq, Fin.cons_zero]
            · have h1 : j.succ ≠ i0 := Fin.succ_ne_zero j
              have h2 : j.succ ≠ i1 := fun e => hj0 (by have := congr_arg Fin.val e; simp [i1] at this; exact this)
              simp only [setTwoQ, h1, h2, ↓reduceIte, mkCfg, Fin.cons_succ, Function.comp_apply]
              have hpos : 0 < ((Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv j).val := by simp; omega
              obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero
                (i := (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv j)
                (fun e => hpos.ne' (congr_arg Fin.val e))
              rw [hj', Fin.cons_succ, Fin.cons_succ]
        rw [hslice_eq]; exact hsat
      · exact Submodule.subset_span ⟨Fin.cons b r ∘ (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv, rfl⟩
      · exact hGL_site0 (fun t => Ξ (Fin.cons a t)) (cons_mem_groundSpace1DOpenQ hΞ_mem a) r
    have hK'_ne : K' ≠ ⊥ := by
      intro hbot; apply hΞ_ne; ext s
      let t := Fin.tail s
      let t' := t ∘ (Fin.castOrderIso (by omega : L = (L - 1) + 1)).symm.toEquiv
      let r : Fin (L - 1) → Fin d := Fin.tail t'
      have hmem : (fun p : Fin d × Fin d => Ξ (mkCfg p.1 p.2 r)) ∈ K' := Submodule.subset_span ⟨r, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hcfg : mkCfg (s 0) (t' 0) r = s := by
        funext k; refine Fin.cases ?_ (fun j => ?_) k
        · rfl
        · simp only [mkCfg, Fin.cons_succ, Function.comp_apply, r]
          have h1 := congr_fun (Fin.cons_self_tail t') ((Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv j)
          rw [h1]; simp [t', t]; rfl
      rw [← hcfg]; exact congr_fun hmem (s 0, t' 0)
    by_cases hK'2 : 2 ≤ Module.finrank ℂ K'
    · have hdim_inf : 2 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) :=
        hK'2.trans (Submodule.finrank_mono hK'_le)
      exact (exists_rankOne_imp_refSym_ff href (exists_rankOne_of_subspace2_dim_ge_two h S hS_dim hdim_inf)).1
    · -- `finrank K' = 1`: `Ξ(a, b, r) = M₀(a, b) * Ψ(r)`!
      have hK'1 : Module.finrank ℂ K' = 1 := by
        have hposK : 0 < Module.finrank ℂ K' := by
          rw [Module.finrank_pos_iff]
          obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK'_ne
          exact ⟨⟨⟨v, hv⟩, 0, fun e => hne (congr_arg Subtype.val e)⟩⟩
        omega
      let bK := Module.finBasisOfFinrankEq ℂ K' hK'1
      let M₀ : TwoQudit d := (bK 0).val
      have hM₀_mem : M₀ ∈ opKerQ h := (hK'_le (bK 0).property).1
      have hM₀_ne : M₀ ≠ 0 := fun h0 => bK.ne_zero 0 (Subtype.ext h0)
      let Ψ : (Fin (L - 1) → Fin d) → ℂ := fun r =>
        bK.repr ⟨fun p => Ξ (mkCfg p.1 p.2 r), Submodule.subset_span ⟨r, rfl⟩⟩ 0
      have hΞ_split : ∀ a b r, Ξ (mkCfg a b r) = M₀ (a, b) * Ψ r := fun a b r => by
        have h1 := congr_fun (congr_arg Subtype.val (bK.sum_repr
          ⟨fun p => Ξ (mkCfg p.1 p.2 r), Submodule.subset_span ⟨r, rfl⟩⟩)) (a, b)
        rw [Fin.sum_univ_one] at h1
        simpa [M₀, Ψ, mul_comm] using h1.symm
      have hΨ_ne : Ψ ≠ 0 := by
        intro h0; apply hΞ_ne; ext s
        let t' := Fin.tail s ∘ (Fin.castOrderIso (by omega : L = (L - 1) + 1)).symm.toEquiv
        let r : Fin (L - 1) → Fin d := Fin.tail t'
        have hcfg : mkCfg (s 0) (t' 0) r = s := by
          funext k; refine Fin.cases ?_ (fun j => ?_) k
          · rfl
          · simp only [mkCfg, Fin.cons_succ, Function.comp_apply, r]
            have h1 := congr_fun (Fin.cons_self_tail t') ((Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv j)
            rw [h1]; simp [t']; rfl
        rw [← hcfg, hΞ_split, h0]; simp
      by_cases hL3 : 3 ≤ L
      · -- `L ≥ 3`: `(1, 2)`-slice of `Ξ` is nonzero rank-1 `M₀(a₀, ·) ⊗ Ψ(·, r₀_tail) ∈ opKerQ h`!
        obtain ⟨⟨a₀, b₀⟩, hM0_ab⟩ : ∃ p : Fin d × Fin d, M₀ p ≠ 0 := by
          by_contra hall; push Not at hall; exact hM₀_ne (funext hall)
        let u : Qudit d := fun b => M₀ (a₀, b)
        have hu_ne : u ≠ 0 := fun h0 => hM0_ab (congr_fun h0 b₀)
        obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (L - 1) → Fin d, Ψ r₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
        let v : Qudit d := fun c => Ψ (Function.update r₀ ⟨0, by omega⟩ c)
        have hv_ne : v ≠ 0 := fun h0 => hr₀ (by simpa [v, Function.update_eq_self] using congr_fun h0 (r₀ ⟨0, by omega⟩))
        let i1 : Fin (L + 1) := ⟨1, by omega⟩
        let i2 : Fin (L + 1) := ⟨2, by omega⟩
        have hne12 : i1 ≠ i2 := by intro e; have := congr_arg Fin.val e; simp [i1, i2] at this
        have hsat := ((applyTwoSiteQ_eq_zero_iff h hne12 Ξ).mp (hΞ_mem i1 (by dsimp [i1]; omega)))
          (mkCfg a₀ b₀ r₀)
        have hslice : sliceQ Ξ i1 i2 (mkCfg a₀ b₀ r₀) = tensorVecQ u v := by
          ext ⟨b, c⟩; simp only [sliceQ, tensorVecQ, u, v]
          have hcfg : setTwoQ (mkCfg a₀ b₀ r₀) i1 i2 b c =
              mkCfg a₀ b (Function.update r₀ ⟨0, by omega⟩ c) := by
            funext k
            refine Fin.cases ?_ (fun j => ?_) k
            · have h01 : (0 : Fin (L + 1)) ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i1] at this
              have h02 : (0 : Fin (L + 1)) ≠ i2 := by intro e; have := congr_arg Fin.val e; simp [i2] at this
              simp [setTwoQ, h01, h02, mkCfg]
            · by_cases hj0 : j.val = 0
              · have hj1 : j.succ = i1 := Fin.ext (by simp [i1, hj0])
                rw [hj1, setTwoQ_first, ← hj1]; dsimp only [mkCfg]; rw [Fin.cons_succ]
                simp only [Function.comp_apply]
                have h0eq : (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv ⟨0, by omega⟩ = 0 := Fin.ext rfl
                rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, h0eq, Fin.cons_zero]
              · by_cases hj1 : j.val = 1
                · have hj2 : j.succ = i2 := Fin.ext (by simp [i2, hj1])
                  rw [hj2, setTwoQ_second _ hne12, ← hj2]; dsimp only [mkCfg]; rw [Fin.cons_succ]
                  simp only [Function.comp_apply]
                  have h1eq : (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv ⟨1, by omega⟩ =
                      (⟨0, by omega⟩ : Fin (L - 1)).succ := Fin.ext (by simp)
                  rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, h1eq, Fin.cons_succ, Function.update_self]
                · have h1 : j.succ ≠ i1 := fun e => hj0 (by have := congr_arg Fin.val e; simp [i1] at this; exact this)
                  have h2 : j.succ ≠ i2 := fun e => hj1 (by have := congr_arg Fin.val e; simp [i2] at this; exact this)
                  simp only [setTwoQ, h1, h2, ↓reduceIte, mkCfg, Fin.cons_succ, Function.comp_apply]
                  have hpos : 0 < ((Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv j).val := by simp; omega
                  obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero
                    (i := (Fin.castOrderIso (by omega : L = (L - 1) + 1)).toEquiv j)
                    (fun e => hpos.ne' (congr_arg Fin.val e))
                  have hj'_ne : j' ≠ ⟨0, by omega⟩ := by
                    intro e; apply hj1
                    have hval := congr_arg Fin.val hj'
                    rw [e] at hval; simp at hval; omega
                  rw [hj', Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hj'_ne]
          rw [hcfg, hΞ_split]
        rw [hslice] at hsat
        exact (exists_rankOne_imp_refSym_ff href ⟨u, v, hu_ne, hv_ne, hsat⟩).1
      · -- `L = 2`: `Ξ(a, b, c) = M₀(a, b) * v c` and `RΞ = ε • Ξ` forces `M₀ = v ⊗ w` (rank-1)!
        have hL2 : L = 2 := by omega
        subst hL2
        let v : Qudit d := fun c => Ψ (fun _ => c)
        have hv_ne : v ≠ 0 := by
          intro h0; apply hΨ_ne; ext r
          have hr : r = fun _ => r ⟨0, by decide⟩ := by funext i; fin_cases i; rfl
          rw [hr]; exact congr_fun h0 (r ⟨0, by decide⟩)
        obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin d, v c₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hv_ne (funext hall)
        let w : Qudit d := fun b => (ε * v c₀)⁻¹ * M₀ (c₀, b)
        have hM₀_rk1 : M₀ = tensorVecQ v w := by
          ext ⟨a, b⟩
          have hrev := congr_fun hRΞ (mkCfg a b (fun _ => c₀))
          have hcfg_rev : (fun i : Fin 3 => mkCfg a b (fun _ => c₀) i.rev) = mkCfg c₀ b (fun _ => a) := by
            funext i; fin_cases i <;> rfl
          simp only [RΞ, hcfg_rev, Pi.smul_apply, smul_eq_mul, hΞ_split] at hrev
          have hvc : ε * Ψ (fun _ => c₀) ≠ 0 := mul_ne_zero hε_ne hc₀
          apply mul_left_cancel₀ hvc
          change ε * Ψ (fun _ => c₀) * M₀ (a, b) =
            ε * Ψ (fun _ => c₀) * (Ψ (fun _ => a) * ((ε * Ψ (fun _ => c₀))⁻¹ * M₀ (c₀, b)))
          rw [show ε * Ψ (fun _ => c₀) * (Ψ (fun _ => a) * ((ε * Ψ (fun _ => c₀))⁻¹ * M₀ (c₀, b))) =
              (ε * Ψ (fun _ => c₀) * (ε * Ψ (fun _ => c₀))⁻¹) * (M₀ (c₀, b) * Ψ (fun _ => a)) by ring,
            mul_inv_cancel₀ hvc, one_mul, hrev]
          ring
        have hw_ne : w ≠ 0 := by
          intro hw0; apply hM₀_ne; rw [hM₀_rk1, hw0]; ext ⟨a, b⟩; simp [tensorVecQ]
        rw [hM₀_rk1] at hM₀_mem
        exact (exists_rankOne_imp_refSym_ff href ⟨v, w, hv_ne, hw_ne, hM₀_mem⟩).1

/-- **Theorem 4B (Universal All-`d` Reflection-Symmetric `dim K ≤ 2` 1D Open Cutoff `= 3`)**:
    For EVERY `d ≥ 1` and EVERY spatial-reflection-symmetric `h : TwoQuditOp d` with
    `dim (opKerQ h) ≤ 2`, `IsFF1DOpenQ h 3 → ∀ M, IsFF1DOpenQ h M`!
    *(Strictly drops from the general all-`d` cutoff `= 4` to exact `= 3`!)* -/
theorem refSym_dimK_le_two_1d_open_cutoff_upper {d : ℕ} (h : TwoQuditOp d)
    (href : IsRefSymOpQ h) (hdim : Module.finrank ℂ (opKerQ h) ≤ 2)
    (h3 : IsFF1DOpenQ h 3) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  have h2 : IsFF1DOpenQ h 2 := isFF1DOpenQ_mono (by decide : 2 ≤ 3) h3
  have hdimG2 : Module.finrank ℂ (GroundSpace1DOpenQ h 2) = Module.finrank ℂ (opKerQ h) :=
    finrank_groundSpace1DOpenQ_two_eq_opKerQ h
  by_cases h0 : Module.finrank ℂ (opKerQ h) = 0
  · exact cutoff_1d_open_dimK_zero h h0 h2
  · by_cases h1 : Module.finrank ℂ (opKerQ h) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (L := 2) le_rfl h (by omega) h3).1
    · exact refSym_dim_groundSpace_eq_two_one_step (L := 2) le_rfl href (by omega) h3

/-- **Spatial-Reflection-Symmetric Qubit (`d = 2`) Threshold**:
    For `d = 2`, EVERY spatial-reflection-symmetric interaction with `dim (opKerQ h) ≥ 2`
    (equivalently `rank(h) ≤ 2 = 2d - 2`) is ALWAYS frustration-free on ALL 1D/2D open and
    even periodic lattices (immediate from Segre `(2, 2)` via `refSym_low_rank_ff`). -/
theorem refSym_qubit_dimK_ge_two_ff (h : TwoQuditOp 2) (href : IsRefSymOpQ h)
    (hdim : 2 ≤ Module.finrank ℂ (opKerQ h)) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧ (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ h h L) := by
  have hsum := finrank_opKerQ_add_rowSpaceQ h
  have h1 := refSym_low_rank_ff (d := 2) (by decide) h href (by omega)
  exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩

/-- **Exact Sharpness of `refSym_dimK_le_two_1d_open_cutoff_upper` for ALL `d ≥ 2`**:
    For EVERY `d ≥ 2`, the exact 1D open cutoff for spatial-reflection-symmetric interactions
    with `dim (opKerQ h) ≤ 2` is **`3`**, attained by the PSD reflection-symmetric operator with
    `ker = span {|01⟩ - |10⟩}` (`dim K = 1 ≤ 2`, FF at `L = 2`, frustrated at `L = 3`).
    *(At `d = 2`, `dim K = 2` is always FF by `refSym_qubit_dimK_ge_two_ff`; for all `d ≥ 3`,
    exact `dim K = 2` sharpness is proved in `refSym_dimK_eq_two_1d_open_cutoff_sharp` below!)* -/
theorem refSym_dimK_le_two_1d_open_cutoff_exact (d : ℕ) (hd : 2 ≤ d) :
    (∀ h : TwoQuditOp d, IsRefSymOpQ h → Module.finrank ℂ (opKerQ h) ≤ 2 →
      IsFF1DOpenQ h 3 → ∀ M : ℕ, IsFF1DOpenQ h M) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsRefSymOpQ h ∧ Module.finrank ℂ (opKerQ h) ≤ 2 ∧
      IsFF1DOpenQ h 2 ∧ ¬ IsFF1DOpenQ h 3) := by
  classical
  refine ⟨fun h href hdim h3 => refSym_dimK_le_two_1d_open_cutoff_upper h href hdim h3, ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  let vB : TwoQudit d := fun p => if p = (i0, i1) then 1 else if p = (i1, i0) then -1 else 0
  let r1 : TwoQudit d := fun p => if p = (i0, i1) ∨ p = (i1, i0) then 1 else 0
  let relsOpt : Option (Fin d × Fin d) → TwoQudit d
    | none => r1
    | some p => if p = (i0, i1) ∨ p = (i1, i0) then r1 else Pi.single p 1
  let eOpt := Fintype.equivFin (Option (Fin d × Fin d))
  let rels : Fin (Fintype.card (Option (Fin d × Fin d))) → TwoQudit d := fun k => relsOpt (eOpt.symm k)
  let h : TwoQuditOp d := sumRankOneOpQ rels
  have hsum2 : ∀ (p q : Fin d × Fin d), p ≠ q → ∀ (f : Fin d × Fin d → ℂ),
      (∀ x, x ≠ p → x ≠ q → f x = 0) → ∑ x : Fin d × Fin d, f x = f p + f q := by
    intro p q hpq f hf
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset _))]
    · exact Finset.sum_pair hpq
    · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hf x hx.1 hx.2
  have hker_iff : ∀ w : TwoQudit d, w ∈ opKerQ h ↔
      w (i0, i1) = - w (i1, i0) ∧
      ∀ p : Fin d × Fin d, p ≠ (i0, i1) → p ≠ (i1, i0) → w p = 0 := by
    intro w
    rw [show h = sumRankOneOpQ rels from rfl, mem_opKerQ_sumRankOneOpQ_iff]
    have hiff_opt : (∀ k, star (rels k) ⬝ᵥ w = 0) ↔ ∀ x : Option (Fin d × Fin d), star (relsOpt x) ⬝ᵥ w = 0 :=
      ⟨fun hall x => by simpa [rels] using hall (eOpt x), fun hall k => hall (eOpt.symm k)⟩
    rw [hiff_opt]
    have hr1 : star r1 ⬝ᵥ w = w (i0, i1) + w (i1, i0) := by
      simp only [dotProduct, Pi.star_apply, r1]
      rw [hsum2 (i0, i1) (i1, i0) (fun e => h01 (congr_arg Prod.fst e))]
      · simp
      · intro x h1 h2; simp [h1, h2]
    constructor
    · intro hall
      have h1 := hall none; dsimp [relsOpt] at h1; rw [hr1] at h1
      refine ⟨eq_neg_of_add_eq_zero_left h1, fun p hp1 hp2 => ?_⟩
      have hp := hall (some p)
      have hp' : relsOpt (some p) = Pi.single p (1 : ℂ) := by simp [relsOpt, hp1, hp2]
      rw [hp'] at hp; simpa [dotProduct, Pi.single_apply] using hp
    · rintro ⟨h01w, hout⟩ x
      cases x with
      | none => dsimp [relsOpt]; rw [hr1, h01w]; ring
      | some p =>
        dsimp [relsOpt]; split_ifs with ha
        · rw [hr1, h01w]; ring
        · push Not at ha; simp [dotProduct, Pi.single_apply, hout p ha.1 ha.2]
  have href : IsRefSymOpQ h := by
    intro w hw; rw [hker_iff] at hw ⊢
    refine ⟨by linear_combination hw.1, fun ⟨a, b⟩ h1 h2 => ?_⟩
    exact hw.2 (b, a) (fun e => h2 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
      (fun e => h1 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
  have hKeq : opKerQ h = Submodule.span ℂ ({vB} : Set (TwoQudit d)) := by
    ext w; rw [hker_iff, Submodule.mem_span_singleton]; constructor
    · rintro ⟨h01w, hout⟩; refine ⟨w (i0, i1), ?_⟩
      ext p; by_cases h1 : p = (i0, i1)
      · subst h1; simp [vB]
      · by_cases h2 : p = (i1, i0)
        · subst h2; simp [vB, h1, h01w]
        · simp [vB, h1, h2, hout p h1 h2]
    · rintro ⟨c, rfl⟩
      have hne : (i1, i0) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.fst e).symm
      exact ⟨by simp [vB, hne], fun p h1 h2 => by simp [vB, h1, h2]⟩
  have hvB_ne : vB ≠ 0 := fun h0 => by have := congr_fun h0 (i0, i1); simp [vB] at this
  have hdim1 : Module.finrank ℂ (opKerQ h) = 1 := by rw [hKeq, finrank_span_singleton hvB_ne]
  have hff2 : IsFF1DOpenQ h 2 := by
    rw [isFF1DOpenQ_iff_finrank_pos, finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdim1]; omega
  have hnot3 : ¬ IsFF1DOpenQ h 3 := by
    rintro ⟨ψ, hψ_ne, hψ⟩
    have h01_sl : ∀ c : Fin d, (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) ∈ opKerQ h := fun c => by
      have hsat := ((applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp
        (hψ 0 (by decide))) ![i0, i0, c]
      convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    have h12_sl : ∀ a : Fin d, (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) ∈ opKerQ h := fun a => by
      have hsat := ((applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp
        (hψ 1 (by decide))) ![a, i0, i0]
      convert hsat using 1; ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    have h01k : ∀ c, _ := fun c => (hker_iff _).mp (h01_sl c)
    have h12k : ∀ a, _ := fun a => (hker_iff _).mp (h12_sl a)
    apply hψ_ne; ext s; simp only [Pi.zero_apply]
    have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
    rw [hs]
    by_cases h01_in : (s 0, s 1) = (i0, i1) ∨ (s 0, s 1) = (i1, i0)
    · by_cases h12_in : (s 1, s 2) = (i0, i1) ∨ (s 1, s 2) = (i1, i0)
      · rcases h01_in with h1 | h1 <;> rcases h12_in with h2 | h2
        · exfalso; exact h01 ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).1).symm
        · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).2]
          have e1 : ψ ![i0, i1, i0] = - ψ ![i1, i0, i0] := (h01k i0).1
          have e2 : ψ ![i1, i0, i0] = 0 := (h12k i1).2 (i0, i0)
            (fun e => h01 (Prod.mk.inj e).2) (fun e => h01 (Prod.mk.inj e).1)
          linear_combination e1 - e2
        · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).2]
          have e1 : ψ ![i0, i1, i1] = - ψ ![i1, i0, i1] := (h01k i1).1
          have e2 : ψ ![i0, i1, i1] = 0 := (h12k i0).2 (i1, i1)
            (fun e => h01 (Prod.mk.inj e).1.symm) (fun e => h01 (Prod.mk.inj e).2.symm)
          linear_combination e1 - e2
        · exfalso; exact h01 ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).1)
      · push Not at h12_in; exact (h12k (s 0)).2 (s 1, s 2) h12_in.1 h12_in.2
    · push Not at h01_in; exact (h01k (s 2)).2 (s 0, s 1) h01_in.1 h01_in.2
  exact ⟨h, posSemidef_sumRankOneOpQ rels, href, by omega, hff2, hnot3⟩

/-- **Exact `dim K = 2` Sharpness of `refSym_dimK_le_two_1d_open_cutoff_upper` for ALL `d ≥ 3`**:
    For EVERY `d ≥ 3`, the PSD spatial-reflection-symmetric operator with
    `ker = span {|00⟩ + |11⟩ + |22⟩, |01⟩ - |10⟩}` has EXACT `dim (opKerQ h) = 2`,
    is FF at `L = 2`, and frustrated at `L = 3`! -/
theorem refSym_dimK_eq_two_1d_open_cutoff_sharp (d : ℕ) (hd : 3 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ IsRefSymOpQ h ∧ Module.finrank ℂ (opKerQ h) = 2 ∧
      IsFF1DOpenQ h 2 ∧ ¬ IsFF1DOpenQ h 3 := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro e; have := congr_arg Fin.val e; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro e; have := congr_arg Fin.val e; simp [i1, i2] at this
  let vA : TwoQudit d := fun p => if p = (i0, i0) ∨ p = (i1, i1) ∨ p = (i2, i2) then 1 else 0
  let vB : TwoQudit d := fun p => if p = (i0, i1) then 1 else if p = (i1, i0) then -1 else 0
  let r0 : TwoQudit d := fun p => if p = (i0, i0) then 1 else if p = (i1, i1) then -1 else 0
  let r1 : TwoQudit d := fun p => if p = (i1, i1) then 1 else if p = (i2, i2) then -1 else 0
  let r2 : TwoQudit d := fun p => if p = (i0, i1) ∨ p = (i1, i0) then 1 else 0
  let relsOpt : Option (Fin d × Fin d) → TwoQudit d
    | none => r0
    | some p =>
      if p = (i0, i0) then r0
      else if p = (i1, i1) ∨ p = (i2, i2) then r1
      else if p = (i0, i1) ∨ p = (i1, i0) then r2
      else Pi.single p 1
  let eOpt := Fintype.equivFin (Option (Fin d × Fin d))
  let rels : Fin (Fintype.card (Option (Fin d × Fin d))) → TwoQudit d := fun k => relsOpt (eOpt.symm k)
  let h : TwoQuditOp d := sumRankOneOpQ rels
  have hsum2 : ∀ (p q : Fin d × Fin d), p ≠ q → ∀ (f : Fin d × Fin d → ℂ),
      (∀ x, x ≠ p → x ≠ q → f x = 0) → ∑ x : Fin d × Fin d, f x = f p + f q := by
    intro p q hpq f hf
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset _))]
    · exact Finset.sum_pair hpq
    · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hf x hx.1 hx.2
  have hker_iff : ∀ w : TwoQudit d, w ∈ opKerQ h ↔
      w (i0, i0) = w (i1, i1) ∧ w (i1, i1) = w (i2, i2) ∧ w (i0, i1) = - w (i1, i0) ∧
      ∀ p : Fin d × Fin d, p ≠ (i0, i0) → p ≠ (i1, i1) → p ≠ (i2, i2) →
        p ≠ (i0, i1) → p ≠ (i1, i0) → w p = 0 := by
    intro w
    rw [show h = sumRankOneOpQ rels from rfl, mem_opKerQ_sumRankOneOpQ_iff]
    have hiff_opt : (∀ k, star (rels k) ⬝ᵥ w = 0) ↔ ∀ x : Option (Fin d × Fin d), star (relsOpt x) ⬝ᵥ w = 0 :=
      ⟨fun hall x => by simpa [rels] using hall (eOpt x), fun hall k => hall (eOpt.symm k)⟩
    rw [hiff_opt]
    have hr0 : star r0 ⬝ᵥ w = w (i0, i0) - w (i1, i1) := by
      simp only [dotProduct, Pi.star_apply, r0]
      rw [hsum2 (i0, i0) (i1, i1) (fun e => h01 (congr_arg Prod.fst e))]
      · have hne : (i1, i1) ≠ (i0, i0) := fun e => h01 (congr_arg Prod.fst e).symm
        simp [hne]; ring
      · intro x h1 h2; simp [h1, h2]
    have hr1 : star r1 ⬝ᵥ w = w (i1, i1) - w (i2, i2) := by
      simp only [dotProduct, Pi.star_apply, r1]
      rw [hsum2 (i1, i1) (i2, i2) (fun e => h12 (congr_arg Prod.fst e))]
      · have hne : (i2, i2) ≠ (i1, i1) := fun e => h12 (congr_arg Prod.fst e).symm
        simp [hne]; ring
      · intro x h1 h2; simp [h1, h2]
    have hr2 : star r2 ⬝ᵥ w = w (i0, i1) + w (i1, i0) := by
      simp only [dotProduct, Pi.star_apply, r2]
      rw [hsum2 (i0, i1) (i1, i0) (fun e => h01 (congr_arg Prod.fst e))]
      · simp
      · intro x h1 h2; simp [h1, h2]
    constructor
    · intro hall
      have h0 := hall none; dsimp [relsOpt] at h0; rw [hr0] at h0
      have h1 := hall (some (i1, i1))
      have h1' : relsOpt (some (i1, i1)) = r1 := by
        have hne : (i1, i1) ≠ (i0, i0) := fun e => h01 (congr_arg Prod.fst e).symm
        simp [relsOpt, hne]
      rw [h1', hr1] at h1
      have h2 := hall (some (i0, i1))
      have h2' : relsOpt (some (i0, i1)) = r2 := by
        have ha : (i0, i1) ≠ (i0, i0) := fun e => h01 (congr_arg Prod.snd e).symm
        have hb : (i0, i1) ≠ (i1, i1) := fun e => h01 (congr_arg Prod.fst e)
        have hc : (i0, i1) ≠ (i2, i2) := fun e => h02 (congr_arg Prod.fst e)
        simp [relsOpt, ha, hb, hc]
      rw [h2', hr2] at h2
      refine ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, eq_neg_of_add_eq_zero_left h2,
        fun p hp1 hp2 hp3 hp4 hp5 => ?_⟩
      have hp := hall (some p)
      have hp' : relsOpt (some p) = Pi.single p (1 : ℂ) := by simp [relsOpt, hp1, hp2, hp3, hp4, hp5]
      rw [hp'] at hp; simpa [dotProduct, Pi.single_apply] using hp
    · rintro ⟨h00, h11, h01w, hout⟩ x
      cases x with
      | none => dsimp [relsOpt]; rw [hr0, h00, sub_self]
      | some p =>
        dsimp [relsOpt]; split_ifs with ha hb hc
        · rw [hr0, h00, sub_self]
        · rw [hr1, h11, sub_self]
        · rw [hr2, h01w]; ring
        · push Not at ha hb hc; simp [dotProduct, Pi.single_apply, hout p ha hb.1 hb.2 hc.1 hc.2]
  have href : IsRefSymOpQ h := by
    intro w hw; rw [hker_iff] at hw ⊢
    refine ⟨hw.1, hw.2.1, by linear_combination hw.2.2.1, fun ⟨a, b⟩ h1 h2 h3 h4 h5 => ?_⟩
    exact hw.2.2.2 (b, a)
      (fun e => h1 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
      (fun e => h2 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
      (fun e => h3 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
      (fun e => h5 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
      (fun e => h4 (Prod.ext (congr_arg Prod.snd e) (congr_arg Prod.fst e)))
  have hKeq : opKerQ h = Submodule.span ℂ ({vA, vB} : Set (TwoQudit d)) := by
    ext w; rw [hker_iff]; constructor
    · rintro ⟨h00, h11, h01w, hout⟩
      have heq : w = w (i0, i0) • vA + w (i0, i1) • vB := by
        ext p
        by_cases h1 : p = (i0, i0)
        · subst h1
          have ha : (i0, i0) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.snd e)
          have hb : (i0, i0) ≠ (i1, i0) := fun e => h01 (congr_arg Prod.fst e)
          simp [vA, vB, ha, hb]
        · by_cases h2 : p = (i1, i1)
          · subst h2
            have ha : (i1, i1) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.fst e).symm
            have hb : (i1, i1) ≠ (i1, i0) := fun e => h01 (congr_arg Prod.snd e).symm
            simp [vA, vB, ha, hb, h00]
          · by_cases h3 : p = (i2, i2)
            · subst h3
              have ha : (i2, i2) ≠ (i0, i1) := fun e => h02 (congr_arg Prod.fst e).symm
              have hb : (i2, i2) ≠ (i1, i0) := fun e => h12 (congr_arg Prod.fst e).symm
              simp [vA, vB, ha, hb, h00, h11]
            · by_cases h4 : p = (i0, i1)
              · subst h4; simp [vA, vB, h1, h2, h3]
              · by_cases h5 : p = (i1, i0)
                · subst h5; simp [vA, vB, h1, h2, h3, h4, h01w]
                · simp [vA, vB, h1, h2, h3, h4, h5, hout p h1 h2 h3 h4 h5]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · intro hw; rw [Submodule.mem_span_pair] at hw; rcases hw with ⟨α, β, rfl⟩
      have h00_01 : (i0, i0) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.snd e)
      have h00_10 : (i0, i0) ≠ (i1, i0) := fun e => h01 (congr_arg Prod.fst e)
      have h11_01 : (i1, i1) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.fst e).symm
      have h11_10 : (i1, i1) ≠ (i1, i0) := fun e => h01 (congr_arg Prod.snd e).symm
      have h22_01 : (i2, i2) ≠ (i0, i1) := fun e => h02 (congr_arg Prod.fst e).symm
      have h22_10 : (i2, i2) ≠ (i1, i0) := fun e => h12 (congr_arg Prod.fst e).symm
      have h10_01 : (i1, i0) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.fst e).symm
      refine ⟨by simp [vA, vB, h00_01, h00_10, h11_01, h11_10],
        by simp [vA, vB, h11_01, h11_10, h22_01, h22_10],
        by simp [vA, vB, h00_01.symm, h11_01.symm, h22_01.symm, h00_10.symm, h11_10.symm, h22_10.symm, h10_01],
        fun p h1 h2 h3 h4 h5 => by simp [vA, vB, h1, h2, h3, h4, h5]⟩
  have hli : LinearIndependent ℂ ![vA, vB] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h00_01 : (i0, i0) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.snd e)
    have h00_10 : (i0, i0) ≠ (i1, i0) := fun e => h01 (congr_arg Prod.fst e)
    have h11_01 : (i1, i1) ≠ (i0, i1) := fun e => h01 (congr_arg Prod.fst e).symm
    have h22_01 : (i2, i2) ≠ (i0, i1) := fun e => h02 (congr_arg Prod.fst e).symm
    fin_cases i
    · simpa [Fin.sum_univ_two, vA, vB, h00_01, h00_10] using congr_fun hg (i0, i0)
    · simpa [Fin.sum_univ_two, vA, vB, h00_01.symm, h11_01.symm, h22_01.symm] using congr_fun hg (i0, i1)
  have hdim2 : Module.finrank ℂ (opKerQ h) = 2 := by
    rw [hKeq]
    have hrg : ({vA, vB} : Set (TwoQudit d)) = Set.range ![vA, vB] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
      constructor <;> rintro (rfl | rfl) <;> simp
    rw [hrg, finrank_span_eq_card hli, Fintype.card_fin]
  have hff2 : IsFF1DOpenQ h 2 := by
    rw [isFF1DOpenQ_iff_finrank_pos, finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdim2]; omega
  have hnot3 : ¬ IsFF1DOpenQ h 3 := by
    rintro ⟨ψ, hψ_ne, hψ⟩
    have h01_sl : ∀ c : Fin d, (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) ∈ opKerQ h := fun c => by
      have hsat := ((applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp
        (hψ 0 (by decide))) ![i0, i0, c]
      convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    have h12_sl : ∀ a : Fin d, (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) ∈ opKerQ h := fun a => by
      have hsat := ((applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp
        (hψ 1 (by decide))) ![a, i0, i0]
      convert hsat using 1; ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    have h01k : ∀ c, _ := fun c => (hker_iff _).mp (h01_sl c)
    have h12k : ∀ a, _ := fun a => (hker_iff _).mp (h12_sl a)
    have h_i2_right : ∀ a b : Fin d, b ≠ i2 → ψ ![a, b, i2] = 0 := fun a b hb =>
      (h12k a).2.2.2 (b, i2) (fun e => h02 (Prod.mk.inj e).2.symm)
        (fun e => h12 (Prod.mk.inj e).2.symm) (fun e => hb (Prod.mk.inj e).1)
        (fun e => h12 (Prod.mk.inj e).2.symm) (fun e => h02 (Prod.mk.inj e).2.symm)
    have h_i2_mid : ∀ a c : Fin d, c ≠ i2 → ψ ![a, i2, c] = 0 := fun a c hc =>
      (h12k a).2.2.2 (i2, c) (fun e => h02 (Prod.mk.inj e).1.symm)
        (fun e => h12 (Prod.mk.inj e).1.symm) (fun e => hc (Prod.mk.inj e).2)
        (fun e => h02 (Prod.mk.inj e).1.symm) (fun e => h12 (Prod.mk.inj e).1.symm)
    have h_i2_midL : ∀ a c : Fin d, a ≠ i2 → ψ ![a, i2, c] = 0 := fun a c ha =>
      (h01k c).2.2.2 (a, i2) (fun e => h02 (Prod.mk.inj e).2.symm)
        (fun e => h12 (Prod.mk.inj e).2.symm) (fun e => ha (Prod.mk.inj e).1)
        (fun e => h12 (Prod.mk.inj e).2.symm) (fun e => h02 (Prod.mk.inj e).2.symm)
    apply hψ_ne; ext s; simp only [Pi.zero_apply]
    have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
    rw [hs]
    by_cases h01_in : (s 0, s 1) = (i0, i0) ∨ (s 0, s 1) = (i1, i1) ∨ (s 0, s 1) = (i2, i2) ∨
        (s 0, s 1) = (i0, i1) ∨ (s 0, s 1) = (i1, i0)
    · by_cases h12_in : (s 1, s 2) = (i0, i0) ∨ (s 1, s 2) = (i1, i1) ∨ (s 1, s 2) = (i2, i2) ∨
          (s 1, s 2) = (i0, i1) ∨ (s 1, s 2) = (i1, i0)
      · rcases h01_in with h1 | h1 | h1 | h1 | h1
        · have hs0 : s 0 = i0 := (Prod.mk.inj h1).1
          have hs1 : s 1 = i0 := (Prod.mk.inj h1).2
          have hs2 : s 2 ≠ i2 := by
            rcases h12_in with h2 | h2 | h2 | h2 | h2
            · rw [(Prod.mk.inj h2).2]; exact h02
            · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1)
            · exfalso; exact h02 (hs1.symm.trans (Prod.mk.inj h2).1)
            · rw [(Prod.mk.inj h2).2]; exact h12
            · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1)
          rw [hs0, hs1, (h01k (s 2)).1, (h01k (s 2)).2.1]; exact h_i2_mid i2 (s 2) hs2
        · have hs0 : s 0 = i1 := (Prod.mk.inj h1).1
          have hs1 : s 1 = i1 := (Prod.mk.inj h1).2
          have hs2 : s 2 ≠ i2 := by
            rcases h12_in with h2 | h2 | h2 | h2 | h2
            · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1).symm
            · rw [(Prod.mk.inj h2).2]; exact h12
            · exfalso; exact h12 (hs1.symm.trans (Prod.mk.inj h2).1)
            · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1).symm
            · rw [(Prod.mk.inj h2).2]; exact h02
          rw [hs0, hs1, (h01k (s 2)).2.1]; exact h_i2_mid i2 (s 2) hs2
        · have hs0 : s 0 = i2 := (Prod.mk.inj h1).1
          have hs1 : s 1 = i2 := (Prod.mk.inj h1).2
          have hs2 : s 2 = i2 := by
            rcases h12_in with h2 | h2 | h2 | h2 | h2
            · exfalso; exact h02 (hs1.symm.trans (Prod.mk.inj h2).1).symm
            · exfalso; exact h12 (hs1.symm.trans (Prod.mk.inj h2).1).symm
            · exact (Prod.mk.inj h2).2
            · exfalso; exact h02 (hs1.symm.trans (Prod.mk.inj h2).1).symm
            · exfalso; exact h12 (hs1.symm.trans (Prod.mk.inj h2).1).symm
          rw [hs0, hs1, hs2, ← (h01k i2).2.1, ← (h01k i2).1]; exact h_i2_right i0 i0 h02
        · have hs0 : s 0 = i0 := (Prod.mk.inj h1).1
          have hs1 : s 1 = i1 := (Prod.mk.inj h1).2
          rcases h12_in with h2 | h2 | h2 | h2 | h2
          · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1).symm
          · rw [hs0, hs1, (Prod.mk.inj h2).2, (h12k i0).2.1]; exact h_i2_midL i0 i2 h02
          · exfalso; exact h12 (hs1.symm.trans (Prod.mk.inj h2).1)
          · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1).symm
          · rw [hs0, hs1, (Prod.mk.inj h2).2, (h01k i0).2.2.1, (h12k i1).1, (h12k i1).2.1,
              h_i2_midL i1 i2 h12, neg_zero]
        · have hs0 : s 0 = i1 := (Prod.mk.inj h1).1
          have hs1 : s 1 = i0 := (Prod.mk.inj h1).2
          rcases h12_in with h2 | h2 | h2 | h2 | h2
          · rw [hs0, hs1, (Prod.mk.inj h2).2, (h12k i1).1, (h12k i1).2.1]; exact h_i2_midL i1 i2 h12
          · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1)
          · exfalso; exact h02 (hs1.symm.trans (Prod.mk.inj h2).1)
          · rw [hs0, hs1, (Prod.mk.inj h2).2]
            have e1 : ψ ![i0, i1, i1] = - ψ ![i1, i0, i1] := (h01k i1).2.2.1
            have e2 : ψ ![i0, i1, i1] = ψ ![i0, i2, i2] := (h12k i0).2.1
            have e3 : ψ ![i0, i2, i2] = 0 := h_i2_midL i0 i2 h02
            linear_combination e1 - e2 - e3
          · exfalso; exact h01 (hs1.symm.trans (Prod.mk.inj h2).1)
      · push Not at h12_in
        exact (h12k (s 0)).2.2.2 (s 1, s 2) h12_in.1 h12_in.2.1 h12_in.2.2.1 h12_in.2.2.2.1 h12_in.2.2.2.2
    · push Not at h01_in
      exact (h01k (s 2)).2.2.2 (s 0, s 1) h01_in.1 h01_in.2.1 h01_in.2.2.1 h01_in.2.2.2.1 h01_in.2.2.2.2
  exact ⟨h, posSemidef_sumRankOneOpQ rels, href, hdim2, hff2, hnot3⟩

/-- **Exact Reflection-Symmetric Qutrit `rank ≥ 6` (`dim K ≤ 3`) 1D Open Cutoff `= 4`**:
    For EVERY spatial-reflection-symmetric qutrit interaction `h` with `6 ≤ rank(h)` (i.e. `dim K ≤ 3`),
    `IsFF1DOpenQ h 4 → ∀ M, IsFF1DOpenQ h M`!
    *(Strictly drops from the general qutrit rank-6 cutoff `= 5` to exact `= 4`!)* -/
theorem refSym_qutrit_rank_ge_six_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (href : IsRefSymOpQ h) (hrank : 6 ≤ Module.finrank ℂ (rowSpaceQ h))
    (h4 : IsFF1DOpenQ h 4) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  have hsum := finrank_opKerQ_add_rowSpaceQ h
  have hdimK_le3 : Module.finrank ℂ (opKerQ h) ≤ 3 := by omega
  by_cases hle2 : Module.finrank ℂ (opKerQ h) ≤ 2
  · exact refSym_dimK_le_two_1d_open_cutoff_upper h href hle2 (isFF1DOpenQ_mono (by decide : 3 ≤ 4) h4)
  · have hdimK3 : Module.finrank ℂ (opKerQ h) = 3 := by omega
    by_cases hg3_ge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)
    · exact qutrit_dimK_three_g3_ge_three_ff h hdimK3 hg3_ge3
    · by_cases hg3_2 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2
      · exact refSym_dim_groundSpace_eq_two_one_step (L := 3) (by decide) href hg3_2 h4
      · have hg3_pos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
          (isFF1DOpenQ_iff_finrank_pos h 3).mp (isFF1DOpenQ_mono (by decide : 3 ≤ 4) h4)
        exact (dim_groundSpace_eq_one_plateau_ff (L := 3) (by decide) h (by omega) h4).1

/-- Exact sharpness of `refSym_qutrit_rank_ge_six_1d_open_cutoff_upper` via `fermionOp 3` (`Λ²(ℂ³)`). -/
theorem refSym_qutrit_rank_ge_six_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, IsRefSymOpQ h → 6 ≤ Module.finrank ℂ (rowSpaceQ h) →
      IsFF1DOpenQ h 4 → ∀ M : ℕ, IsFF1DOpenQ h M) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ IsRefSymOpQ h ∧ Module.finrank ℂ (rowSpaceQ h) = 6 ∧
      IsFF1DOpenQ h 3 ∧ ¬ IsFF1DOpenQ h 4) := by
  refine ⟨refSym_qutrit_rank_ge_six_1d_open_cutoff_upper, ?_⟩
  obtain ⟨h, hpsd, hanti, hff3, hnot4⟩ := antisym_1d_open_cutoff_sharp 3
  -- Wait: `fermionOp 3` specifically has `dim K = 3`, `rank = 6`!
  refine ⟨fermionOp 3, posSemidef_fermionOp 3, isRefSymOpQ_of_isAntisymOpQ (isAntisymOpQ_fermionOp 3), ?_, ?_,
    antisym_1d_open_cutoff_upper (fermionOp 3) (isAntisymOpQ_fermionOp 3)⟩
  · have hdimK : Module.finrank ℂ (opKerQ (fermionOp 3)) = 3 := by
      let b0 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
      let b1 : TwoQudit 3 := fun p => if p = (0, 2) then 1 else if p = (2, 0) then -1 else 0
      let b2 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else if p = (2, 1) then -1 else 0
      have hli : LinearIndependent ℂ ![b0, b1, b2] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
        · simpa [Fin.sum_univ_three, b0, b1, b2] using congr_fun hg (0, 1)
        · simpa [Fin.sum_univ_three, b0, b1, b2] using congr_fun hg (0, 2)
        · simpa [Fin.sum_univ_three, b0, b1, b2] using congr_fun hg (1, 2)
      have heq : opKerQ (fermionOp 3) = Submodule.span ℂ (Set.range ![b0, b1, b2]) := by
        ext w; rw [mem_opKerQ_fermionOp_iff]; constructor
        · intro hw
          have hdec : w = w (0, 1) • b0 + w (0, 2) • b1 + w (1, 2) • b2 := by
            ext ⟨a, b⟩
            have h00 : w (0, 0) = 0 := by have := hw 0 0; linear_combination this / 2
            have h11 : w (1, 1) = 0 := by have := hw 1 1; linear_combination this / 2
            have h22 : w (2, 2) = 0 := by have := hw 2 2; linear_combination this / 2
            fin_cases a <;> fin_cases b <;>
              simp [b0, b1, b2, h00, h11, h22, hw 1 0, hw 2 0, hw 2 1]
          rw [hdec]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
        · intro hw
          refine Submodule.span_induction (p := fun v _ => ∀ a b : Fin 3, v (a, b) = - v (b, a)) ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨i, rfl⟩ a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [b0, b1, b2]
          · intro a b; simp
          · intro x y _ _ hx hy a b; simp [hx a b, hy a b]; ring
          · intro c x _ hx a b; simp [hx a b]
      rw [heq, finrank_span_eq_card hli, Fintype.card_fin]
    have hsum := finrank_opKerQ_add_rowSpaceQ (fermionOp 3)
    omega
  · -- Slater determinant on `Fin 3 → Fin 3`!
    let slater : QState 3 (Fin 3) := fun s =>
      if hbij : Function.Bijective s then ((Equiv.Perm.sign (Equiv.ofBijective s hbij) : ℤ) : ℂ) else 0
    refine ⟨slater, fun h0 => ?_, fun i hi => ?_⟩
    · have hid := congr_fun h0 id
      have hbij : Function.Bijective (id : Fin 3 → Fin 3) := Function.bijective_id
      have heq : Equiv.ofBijective (id : Fin 3 → Fin 3) hbij = Equiv.refl (Fin 3) := by ext x; rfl
      simp only [slater, hbij, ↓reduceDIte, heq, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one,
        Pi.zero_apply] at hid
      exact one_ne_zero hid
    · have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff (fermionOp 3) hne]; intro t
      rw [mem_opKerQ_fermionOp_iff]; intro a b
      simp only [sliceQ, slater]
      let τ := Equiv.swap i ⟨i.val + 1, hi⟩
      have hcomp : setTwoQ t i ⟨i.val + 1, hi⟩ b a = setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ := by
        funext x; simp only [Function.comp_apply, τ, setTwoQ]
        by_cases h1 : x = i
        · subst h1; simp [hne.symm, Equiv.swap_apply_left]
        · by_cases h2 : x = ⟨i.val + 1, hi⟩
          · subst h2; simp [h1, Equiv.swap_apply_right]
          · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hcomp]
      by_cases hbij : Function.Bijective (setTwoQ t i ⟨i.val + 1, hi⟩ a b)
      · have hbij' : Function.Bijective (setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ) := hbij.comp τ.bijective
        simp only [hbij, hbij', ↓reduceDIte]
        have hperm : Equiv.ofBijective _ hbij' = Equiv.ofBijective _ hbij * τ := by ext x; rfl
        rw [hperm, map_mul, Equiv.Perm.sign_swap hne]
        simp
      · have hbij' : ¬ Function.Bijective (setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ) := fun h' => by
          apply hbij
          have : setTwoQ t i ⟨i.val + 1, hi⟩ a b = (setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ) ∘ τ := by
            ext x; simp [τ]
          rw [this]; exact h'.comp τ.bijective
        simp only [hbij, hbij', ↓reduceDIte, neg_zero]

/-- **Complete Solution for ALL Spatial-Reflection-Symmetric Qutrits (ALL ranks `r = 0..9`)**:
    Combines `refSym_low_rank_ff` (`r ≤ 4` ⇒ ALWAYS 1D & 2D open FF + all even periodic!),
    `qutrit_rank_ge_five_1d_open_cutoff_upper` (`r = 5` ⇒ 1D open cutoff `≤ 6`),
    and `refSym_qutrit_rank_ge_six_1d_open_cutoff_upper` (`r ≥ 6` ⇒ exact 1D open cutoff `≤ 4`)! -/
theorem refSym_qutrit_all_ranks_solution (h : TwoQuditOp 3) (href : IsRefSymOpQ h) :
    (Module.finrank ℂ (rowSpaceQ h) ≤ 4 →
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, IsFF2DOpenQ h h L) ∧ (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ h h L)) ∧
    (IsFF1DOpenQ h 6 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (6 ≤ Module.finrank ℂ (rowSpaceQ h) → IsFF1DOpenQ h 4 → ∀ L : ℕ, IsFF1DOpenQ h L) := by
  refine ⟨fun hr => ?_, fun h6 => ?_, fun hr h4 => refSym_qutrit_rank_ge_six_1d_open_cutoff_upper h href hr h4⟩
  · have h1 := refSym_low_rank_ff (d := 3) (by decide) h href (by omega)
    exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · by_cases hr5 : 5 ≤ Module.finrank ℂ (rowSpaceQ h)
    · exact qutrit_rank_ge_five_1d_open_cutoff_upper h hr5 h6
    · exact (refSym_low_rank_ff (d := 3) (by decide) h href (by omega)).2.1

/-- **Reflection-Symmetric Subkernel Trap (`L = 5`)**:
    Under spatial-reflection symmetry, if `dim (sliceSpanL3 h) ≤ 3` and `IsFF1DOpenQ h 5`,
    then `∀ L, IsFF1DOpenQ h L`!
    *(Strictly sharpens `QutritRank5Complete`'s `subkernel_trap_dim3_ff` from `L = 6` to `L = 5`!)* -/
theorem refSym_subkernel_trap_dim3_ff (h : TwoQuditOp 3) (href : IsRefSymOpQ h)
    (hKL : Module.finrank ℂ (sliceSpanL3 h) ≤ 3) (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- Construct a reflection-symmetric sub-operator `hS` with `opKerQ hS = S` for any `S = Sᵀ ≤ opKerQ h`!
  have hmkOp : ∀ S : Submodule ℂ (TwoQudit 3), S ≤ opKerQ h →
      (∀ M ∈ S, (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) ∈ S) →
      ∃ hS : TwoQuditOp 3, opKerQ hS = S ∧ IsRefSymOpQ hS := by
    intro S _ hSref
    -- Define `hS` as projection onto a complement `C` of `S` (so `ker hS = S`)!
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
    let projC : TwoQudit 3 →ₗ[ℂ] TwoQudit 3 :=
      C.subtype ∘ₗ LinearMap.snd ℂ S C ∘ₗ (Submodule.prodEquivOfIsCompl S C hC).symm.toLinearMap
    let hS : TwoQuditOp 3 := Matrix.of fun p q => projC (Pi.single q 1) p
    have hmul : ∀ v : TwoQudit 3, hS *ᵥ v = projC v := fun v => by
      ext p
      have hdec : v = ∑ q : Fin 3 × Fin 3, v q • Pi.single q (1 : ℂ) := by
        ext q'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdec, map_sum]
      simp only [Matrix.mulVec, dotProduct, hS, Matrix.of_apply, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    have hker : opKerQ hS = S := by
      ext v
      change hS *ᵥ v = 0 ↔ v ∈ S
      rw [hmul]
      constructor
      · intro h0
        have hpair := (Submodule.prodEquivOfIsCompl S C hC).apply_symm_apply v
        set y := (Submodule.prodEquivOfIsCompl S C hC).symm v
        have hy2 : y.2.val = 0 := h0
        have hsum : y.1.val + y.2.val = v := hpair
        rw [hy2, add_zero] at hsum
        exact hsum ▸ y.1.property
      · intro hv
        have hp : (Submodule.prodEquivOfIsCompl S C hC).symm v = (⟨v, hv⟩, 0) :=
          (Submodule.prodEquivOfIsCompl S C hC).injective (by rw [LinearEquiv.apply_symm_apply]; symm; exact add_zero _)
        change (LinearMap.snd ℂ S C ((Submodule.prodEquivOfIsCompl S C hC).symm v)).val = 0
        rw [hp, LinearMap.snd_apply]; rfl
    refine ⟨hS, hker, fun v hv => by rw [hker] at hv ⊢; exact hSref v hv⟩
  -- Swap maps `sliceSpanL3 h` bijectively onto `sliceSpanR3 h`!
  let L3 := sliceSpanL3 h
  let R3 := sliceSpanR3 h
  have hL3_swap : ∀ M ∈ L3, (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) ∈ R3 := by
    intro M hM
    refine Submodule.span_induction (p := fun v _ => (fun p : Fin 3 × Fin 3 => v (p.2, p.1)) ∈ R3) ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨Φ, hΦ, c, rfl⟩
      refine Submodule.subset_span ⟨_, revState_mem_groundSpace1DOpenQ_of_refSym href hΦ, c, ?_⟩
      ext ⟨a, b⟩; change Φ ![b, a, c] = Φ (fun i => ![c, a, b] i.rev)
      congr 1; funext k; fin_cases k <;> rfl
    · exact R3.zero_mem
    · intro x y _ _ hx hy; exact R3.add_mem hx hy
    · intro α x _ hx; exact R3.smul_mem α hx
  have hR3_swap : ∀ M ∈ R3, (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) ∈ L3 := by
    intro M hM
    refine Submodule.span_induction (p := fun v _ => (fun p : Fin 3 × Fin 3 => v (p.2, p.1)) ∈ L3) ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨Φ, hΦ, a, rfl⟩
      refine Submodule.subset_span ⟨_, revState_mem_groundSpace1DOpenQ_of_refSym href hΦ, a, ?_⟩
      ext ⟨b, c⟩; change Φ ![a, c, b] = Φ (fun i => ![b, c, a] i.rev)
      congr 1; funext k; fin_cases k <;> rfl
    · exact L3.zero_mem
    · intro x y _ _ hx hy; exact L3.add_mem hx hy
    · intro α x _ hx; exact L3.smul_mem α hx
  -- Helper: any `Ψ ∈ G_5(h)` has its `(0, 1), (1, 2), (2, 3)` slices in `L3` and `(1, 2), (2, 3), (3, 4)` in `R3`!
  have hslice_L3 : ∀ (Ψ : QState 3 (Fin 5)), Ψ ∈ GroundSpace1DOpenQ h 5 →
      ∀ (i : Fin 5) (hi : i.val + 2 < 5) (t : Fin 5 → Fin 3),
        sliceQ Ψ i ⟨i.val + 1, by omega⟩ t ∈ L3 := by
    intro Ψ hΨ i hi t
    let Φ : QState 3 (Fin 3) := fun s =>
      Ψ (fun k : Fin 5 =>
        if k.val = i.val then s 0
        else if k.val = i.val + 1 then s 1
        else if k.val = i.val + 2 then s 2
        else t k)
    have hΦ_mem : Φ ∈ GroundSpace1DOpenQ h 3 := by
      intro j hj
      have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h hnej]; intro u
      let idx : Fin 5 := ⟨i.val + j.val, by omega⟩
      have hidx : idx.val + 1 < 5 := by dsimp [idx]; omega
      have hne_idx : idx ≠ ⟨idx.val + 1, hidx⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hsat := ((applyTwoSiteQ_eq_zero_iff h hne_idx Ψ).mp (hΨ idx hidx))
        (fun k : Fin 5 =>
          if k.val = i.val then u 0
          else if k.val = i.val + 1 then u 1
          else if k.val = i.val + 2 then u 2
          else t k)
      convert hsat using 1
      ext ⟨a, b⟩; simp only [sliceQ, Φ]; congr 1; funext k
      fin_cases j
      · have hki : k = idx ↔ k.val = i.val := by simp [Fin.ext_iff, idx]
        have hki1 : k = ⟨idx.val + 1, hidx⟩ ↔ k.val = i.val + 1 := by simp [Fin.ext_iff, idx]
        simp only [setTwoQ, hki, hki1]
        by_cases h1 : k.val = i.val
        · simp [h1]
        · by_cases h2 : k.val = i.val + 1 <;> simp [h1, h2]
      · have hki : k = idx ↔ k.val = i.val + 1 := by simp [Fin.ext_iff, idx]
        have hki1 : k = ⟨idx.val + 1, hidx⟩ ↔ k.val = i.val + 2 := by simp [Fin.ext_iff, idx]
        simp only [setTwoQ, hki, hki1]
        by_cases h1 : k.val = i.val
        · simp [h1]
        · by_cases h2 : k.val = i.val + 1
          · simp [h2]
          · by_cases h3 : k.val = i.val + 2 <;> simp [h1, h2, h3]
      · exfalso; dsimp at hj; omega
    refine Submodule.subset_span ⟨Φ, hΦ_mem, t ⟨i.val + 2, hi⟩, ?_⟩
    ext ⟨a, b⟩; simp only [sliceQ, Φ]; congr 1; funext k
    have hki : k = i ↔ k.val = i.val := Fin.ext_iff
    have hki1 : k = ⟨i.val + 1, by omega⟩ ↔ k.val = i.val + 1 := Fin.ext_iff
    simp only [setTwoQ, hki, hki1]
    by_cases h1 : k.val = i.val
    · simp [h1]
    · by_cases h2 : k.val = i.val + 1
      · simp [h2]
      · by_cases h3 : k.val = i.val + 2
        · have hk3 : k = ⟨i.val + 2, hi⟩ := Fin.ext h3
          rw [hk3]; simp
        · simp [h1, h2, h3]
  have hslice_R3 : ∀ (Ψ : QState 3 (Fin 5)), Ψ ∈ GroundSpace1DOpenQ h 5 →
      ∀ (i : Fin 5) (hpos : 1 ≤ i.val) (hi : i.val + 1 < 5) (t : Fin 5 → Fin 3),
        sliceQ Ψ i ⟨i.val + 1, hi⟩ t ∈ R3 := by
    intro Ψ hΨ i hpos hi t
    let Ψrev : QState 3 (Fin 5) := fun s => Ψ (fun k => s k.rev)
    have hΨrev : Ψrev ∈ GroundSpace1DOpenQ h 5 := revState_mem_groundSpace1DOpenQ_of_refSym href hΨ
    let j : Fin 5 := ⟨3 - i.val, by omega⟩
    have hj : j.val + 2 < 5 := by dsimp [j]; omega
    have hsl := hslice_L3 Ψrev hΨrev j hj (fun k => t k.rev)
    have hsw := hL3_swap _ hsl
    convert hsw using 1
    ext ⟨a, b⟩; simp only [sliceQ, Ψrev]; congr 1; funext k
    simp only [setTwoQ]
    have hrev_j : j.rev = ⟨i.val + 1, hi⟩ := by apply Fin.ext; simp [Fin.rev, j]; omega
    have hrev_j1 : (⟨j.val + 1, by omega⟩ : Fin 5).rev = i := by apply Fin.ext; simp [Fin.rev, j]; omega
    by_cases hki : k = i
    · rw [hki]
      have h1 : i.rev = ⟨j.val + 1, by omega⟩ := by apply Fin.ext; simp [Fin.rev, j]; omega
      have hne : (⟨j.val + 1, by omega⟩ : Fin 5) ≠ j := by intro e; have := congr_arg Fin.val e; simp at this
      simp [h1, hne]
    · by_cases hki1 : k = ⟨i.val + 1, hi⟩
      · rw [hki1]
        have h1 : (⟨i.val + 1, hi⟩ : Fin 5).rev = j := by rw [← hrev_j, Fin.rev_rev]
        simp [hki1 ▸ hki, h1]
      · have h1 : k.rev ≠ j := fun e => hki1 (by rw [← Fin.rev_rev k, e, hrev_j])
        have h2 : k.rev ≠ ⟨j.val + 1, by omega⟩ := fun e => hki (by rw [← Fin.rev_rev k, e, hrev_j1])
        simp [hki, hki1, h1, h2]
  by_cases hLR : L3 = R3
  · -- Case A: `L3 = R3` (`dim ≤ 3`) contains ALL 4 adjacent slices of `Ψ ∈ G_5(h)` → `qutrit_rank_ge_six_cutoff_upper`!
    obtain ⟨hS, hSker, hSref⟩ := hmkOp L3 (sliceSpanL3_le_opKerQ h) (fun M hM => hLR ▸ hL3_swap M hM)
    have hS5 : IsFF1DOpenQ hS 5 := by
      rcases h5 with ⟨Ψ, hΨ_ne, hΨ⟩
      refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff hS hne]; intro t; rw [hSker]
      by_cases hi2 : i.val + 2 < 5
      · exact hslice_L3 Ψ hΨ i hi2 t
      · rw [hLR]; exact hslice_R3 Ψ hΨ i (by omega) hi t
    have hSrank : 6 ≤ Module.finrank ℂ (rowSpaceQ hS) := by
      have hsum := finrank_opKerQ_add_rowSpaceQ hS; rw [hSker] at hsum; dsimp only [L3] at hsum; omega
    have hSff := qutrit_rank_ge_six_cutoff_upper hS hSrank hS5
    intro L
    rcases hSff L with ⟨ψ, hψ_ne, hψ⟩
    refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
    have hs := ((applyTwoSiteQ_eq_zero_iff hS hne ψ).mp (hψ i hi)) t
    rw [hSker] at hs; exact sliceSpanL3_le_opKerQ h hs
  · -- Case B: `L3 ≠ R3` ⇒ `S := L3 ⊓ R3` is reflection-symmetric with `dim S ≤ 2` and `IsFF1DOpenQ hS 3`!
    let S := L3 ⊓ R3
    have hS_dim : Module.finrank ℂ S ≤ 2 := by
      have hlt : S < L3 := lt_of_le_of_ne inf_le_left fun heq => by
        have hLleR : L3 ≤ R3 := heq ▸ inf_le_right
        -- Also `finrank R3 = finrank L3` by `swap`!
        let sw : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
          { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
            left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hmap : L3.map sw.toLinearMap ≤ R3 := by rintro _ ⟨M, hM, rfl⟩; exact hL3_swap M hM
        have hmap' : R3.map sw.toLinearMap ≤ L3 := by rintro _ ⟨M, hM, rfl⟩; exact hR3_swap M hM
        have h1 : Module.finrank ℂ L3 ≤ Module.finrank ℂ R3 := by
          rw [← LinearEquiv.finrank_map_eq sw L3]; exact Submodule.finrank_mono hmap
        have h2 : Module.finrank ℂ R3 ≤ Module.finrank ℂ L3 := by
          rw [← LinearEquiv.finrank_map_eq sw R3]; exact Submodule.finrank_mono hmap'
        exact hLR (Submodule.eq_of_le_of_finrank_eq hLleR (le_antisymm h1 h2))
      have hfl := Submodule.finrank_lt_finrank_of_lt hlt; dsimp only [L3] at hfl; omega
    obtain ⟨hS, hSker, hSref⟩ := hmkOp S (inf_le_left.trans (sliceSpanL3_le_opKerQ h))
      (fun M hM => ⟨hR3_swap M hM.2, hL3_swap M hM.1⟩)
    -- Middle 3 sites `(1, 2, 3)` of nonzero `Ψ ∈ G_5(h)` give a nonzero state in `G_3(hS)`!
    have hS3 : IsFF1DOpenQ hS 3 := by
      rcases h5 with ⟨Ψ, hΨ_ne, hΨ⟩
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin 5 → Fin 3, Ψ s₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
      let Φ : QState 3 (Fin 3) := fun t => Ψ ![s₀ 0, t 0, t 1, t 2, s₀ 4]
      have hΦ_ne : Φ ≠ 0 := by
        intro h0; apply hs₀
        have hv := congr_fun h0 ![s₀ 1, s₀ 2, s₀ 3]
        have heq : (![s₀ 0, s₀ 1, s₀ 2, s₀ 3, s₀ 4] : Fin 5 → Fin 3) = s₀ := by
          funext k; fin_cases k <;> rfl
        simpa [Φ, heq] using hv
      refine ⟨Φ, hΦ_ne, fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff hS hne]; intro t; rw [hSker]
      let i5 : Fin 5 := ⟨i.val + 1, by omega⟩
      have h1 := hslice_L3 Ψ hΨ i5 (by dsimp [i5]; omega) ![s₀ 0, t 0, t 1, t 2, s₀ 4]
      have h2 := hslice_R3 Ψ hΨ i5 (by dsimp [i5]; omega) (by dsimp [i5]; omega) ![s₀ 0, t 0, t 1, t 2, s₀ 4]
      have hseq : sliceQ Φ i ⟨i.val + 1, hi⟩ t = sliceQ Ψ i5 ⟨i5.val + 1, by dsimp [i5]; omega⟩
          ![s₀ 0, t 0, t 1, t 2, s₀ 4] := by
        ext ⟨a, b⟩; simp only [sliceQ, Φ]; congr 1; funext k
        fin_cases i
        · fin_cases k <;> simp [setTwoQ, i5]
        · fin_cases k <;> simp [setTwoQ, i5]
        · exfalso; dsimp at hi; omega
      rw [hseq]; exact ⟨h1, h2⟩
    have hSff := refSym_dimK_le_two_1d_open_cutoff_upper hS hSref (by rw [hSker]; exact hS_dim) hS3
    intro L
    rcases hSff L with ⟨ψ, hψ_ne, hψ⟩
    refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
    have hs := ((applyTwoSiteQ_eq_zero_iff hS hne ψ).mp (hψ i hi)) t
    rw [hSker] at hs; exact sliceSpanL3_le_opKerQ h hs.1

/-! #### Explicit PSD Reflection-Symmetric Witnesses:
    1. `hRefSymR5`: PSD, `IsRefSymOpQ`, `U(1)`-conserving, rank 5, 1D open FF at `L = 4`, frustrated at `L = 5`!
    2. `hRefSymR4Per5`: PSD, `IsRefSymOpQ`, rank 4, FF on ALL open `L` / ALL even rings / `L = 3`, frustrated at `L = 5`! -/

/-- The 5 charge-definite relations of `hRefSymR5` (`|00⟩, |22⟩, |01⟩+|10⟩, |12⟩-|21⟩, |02⟩+|20⟩-2|11⟩`). -/
def relRefSymR5 : Fin 5 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else 0
  | 1 => fun p => if p = (2, 2) then 1 else 0
  | 2 => fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0
  | 3 => fun p => if p = (1, 2) then 1 else if p = (2, 1) then -1 else 0
  | 4 => fun p => if p = (0, 2) ∨ p = (2, 0) then 1 else if p = (1, 1) then -2 else 0

/-- Explicit PSD spatial-reflection-symmetric & `U(1)`-conserving rank-5 qutrit operator. -/
def hRefSymR5 : TwoQuditOp 3 := sumRankOneOpQ relRefSymR5

/-- Integer coefficients of the 14-term 4-site ground state of `hRefSymR5` (total `U(1)` charge `4`). -/
def psi4RefSymR5Int (a b c d : Fin 3) : ℤ :=
  match a, b, c, d with
  | 0, 1, 1, 2 => -1 | 0, 1, 2, 1 => -1 | 0, 2, 0, 2 => -2 | 0, 2, 1, 1 => -1
  | 1, 0, 1, 2 => 1  | 1, 0, 2, 1 => 1  | 1, 1, 0, 2 => -1 | 1, 1, 2, 0 => 1
  | 1, 2, 0, 1 => -1 | 1, 2, 1, 0 => 1  | 2, 0, 1, 1 => 1  | 2, 0, 2, 0 => 2
  | 2, 1, 0, 1 => -1 | 2, 1, 1, 0 => 1  | _, _, _, _ => 0

/-- Explicit 14-term 4-site ground state of `hRefSymR5` (total `U(1)` charge `4`). -/
def psi4RefSymR5 : QState 3 (Fin 4) := fun s => (psi4RefSymR5Int (s 0) (s 1) (s 2) (s 3) : ℂ)

/-- **Sharp PSD Reflection-Symmetric Rank-5 Witness (`L = 5` lower bound, also `U(1)`-conserving!)**:
    `hRefSymR5` is PSD, spatial-reflection-symmetric, `U(1)`-conserving (every relation has definite
    charge `a + b`), has exact `rank = 5`, is 1D open FF at `L = 4`, and frustrated at `L = 5`! -/
theorem refSym_qutrit_r5_witness_lower_5 :
    hRefSymR5.PosSemidef ∧
    IsRefSymOpQ hRefSymR5 ∧
    Module.finrank ℂ (rowSpaceQ hRefSymR5) = 5 ∧
    IsFF1DOpenQ hRefSymR5 4 ∧
    ¬ IsFF1DOpenQ hRefSymR5 5 := by
  have hker_iff : ∀ w : TwoQudit 3, w ∈ opKerQ hRefSymR5 ↔
      w (0, 0) = 0 ∧ w (2, 2) = 0 ∧ w (0, 1) + w (1, 0) = 0 ∧
      w (1, 2) - w (2, 1) = 0 ∧ w (0, 2) + w (2, 0) - 2 * w (1, 1) = 0 := by
    intro w
    rw [hRefSymR5, mem_opKerQ_sumRankOneOpQ_iff]
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5] using hall 0
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5] using hall 1
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5] using hall 2
      · have h3 := hall 3
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5, Pi.star_apply] at h3
        norm_num at h3; linear_combination h3
      · have h4 := hall 4
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5, Pi.star_apply] at h4
        norm_num at h4; linear_combination h4
    · rintro ⟨h0, h1, h2, h3, h4⟩ k; fin_cases k
      · simp [dotProduct, relRefSymR5, h0]
      · simp [dotProduct, relRefSymR5, h1]
      · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5]; linear_combination h2
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5, Pi.star_apply]
        norm_num; linear_combination h3
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR5, Pi.star_apply]
        norm_num; linear_combination h4
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by intro x; fin_cases x <;> simp
  have href : IsRefSymOpQ hRefSymR5 := by
    intro w hw; rw [hker_iff] at hw ⊢
    exact ⟨hw.1, hw.2.1, by linear_combination hw.2.2.1, by linear_combination -hw.2.2.2.1,
      by linear_combination hw.2.2.2.2⟩
  have hrank : Module.finrank ℂ (rowSpaceQ hRefSymR5) = 5 := by
    have hdimK : Module.finrank ℂ (opKerQ hRefSymR5) = 4 := by
      let b0 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
      let b1 : TwoQudit 3 := fun p => if p = (1, 2) ∨ p = (2, 1) then 1 else 0
      let b2 : TwoQudit 3 := fun p => if p = (0, 2) then 1 else if p = (2, 0) then -1 else 0
      let b3 : TwoQudit 3 := fun p => if p = (0, 2) ∨ p = (2, 0) ∨ p = (1, 1) then 1 else 0
      have hli : LinearIndependent ℂ ![b0, b1, b2, b3] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have e01 := congr_fun hg (0, 1); have e12 := congr_fun hg (1, 2)
        have e11 := congr_fun hg (1, 1); have e02 := congr_fun hg (0, 2)
        simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          b0, b1, b2, b3] at e01 e12 e11 e02
        norm_num at e01 e12 e11 e02
        rcases hfin4 i with rfl | rfl | rfl | rfl
        · exact e01
        · exact e12
        · linear_combination e02 - e11
        · exact e11
      have heq : opKerQ hRefSymR5 = Submodule.span ℂ (Set.range ![b0, b1, b2, b3]) := by
        ext w; rw [hker_iff]; constructor
        · rintro ⟨h0, h1, h2, h3, h4⟩
          have hdec : w = w (0, 1) • b0 + w (1, 2) • b1 + (w (0, 2) - w (1, 1)) • b2 + w (1, 1) • b3 := by
            ext ⟨a, b⟩
            rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
              simp [b0, b1, b2, b3, h0, h1] <;>
              first | linear_combination h2 | linear_combination -h3 | linear_combination h4
          rw [hdec]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
        · intro hw
          refine Submodule.span_induction (p := fun v _ =>
            v (0, 0) = 0 ∧ v (2, 2) = 0 ∧ v (0, 1) + v (1, 0) = 0 ∧
            v (1, 2) - v (2, 1) = 0 ∧ v (0, 2) + v (2, 0) - 2 * v (1, 1) = 0) ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨i, rfl⟩
            fin_cases i <;> simp [b0, b1, b2, b3]
            norm_num
          · simp
          · rintro x y _ _ ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩
            refine ⟨by simp [x0, y0], by simp [x1, y1], by simp; linear_combination x2 + y2,
              by simp; linear_combination x3 + y3, by simp; linear_combination x4 + y4⟩
          · rintro c x _ ⟨x0, x1, x2, x3, x4⟩
            refine ⟨by simp [x0], by simp [x1], by simp; linear_combination c * x2,
              by simp; linear_combination c * x3, by simp; linear_combination c * x4⟩
      rw [heq, finrank_span_eq_card hli, Fintype.card_fin]
    have hsum := finrank_opKerQ_add_rowSpaceQ hRefSymR5; omega
  have hff4 : IsFF1DOpenQ hRefSymR5 4 := by
    refine ⟨psi4RefSymR5, fun h0 => ?_, fun i hi => ?_⟩
    · have hv := congr_fun h0 ![0, 1, 1, 2]; simp [psi4RefSymR5, psi4RefSymR5Int] at hv
    · have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff hRefSymR5 hne]; intro t; rw [hker_iff]
      rcases hfin4 i with rfl | rfl | rfl | rfl
      · have hs : ∀ a b : Fin 3, sliceQ psi4RefSymR5 0 ⟨(0 : Fin 4).val + 1, hi⟩ t (a, b) =
            (psi4RefSymR5Int a b (t 2) (t 3) : ℂ) := fun a b => by
          simp only [sliceQ, psi4RefSymR5]
          have hcfg : setTwoQ t 0 ⟨(0 : Fin 4).val + 1, hi⟩ a b = ![a, b, t 2, t 3] := by
            funext k; fin_cases k <;> simp [setTwoQ]
          rw [hcfg]; rfl
        simp_rw [hs]
        have hint : ∀ c d : Fin 3,
            psi4RefSymR5Int 0 0 c d = 0 ∧ psi4RefSymR5Int 2 2 c d = 0 ∧
            psi4RefSymR5Int 0 1 c d + psi4RefSymR5Int 1 0 c d = 0 ∧
            psi4RefSymR5Int 1 2 c d - psi4RefSymR5Int 2 1 c d = 0 ∧
            psi4RefSymR5Int 0 2 c d + psi4RefSymR5Int 2 0 c d - 2 * psi4RefSymR5Int 1 1 c d = 0 := by decide
        obtain ⟨h0, h1, h2, h3, h4⟩ := hint (t 2) (t 3)
        exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
          by exact_mod_cast h3, by exact_mod_cast h4⟩
      · have hs : ∀ a b : Fin 3, sliceQ psi4RefSymR5 1 ⟨(1 : Fin 4).val + 1, hi⟩ t (a, b) =
            (psi4RefSymR5Int (t 0) a b (t 3) : ℂ) := fun a b => by
          simp only [sliceQ, psi4RefSymR5]
          have hcfg : setTwoQ t 1 ⟨(1 : Fin 4).val + 1, hi⟩ a b = ![t 0, a, b, t 3] := by
            funext k; fin_cases k <;> simp [setTwoQ]
          rw [hcfg]; rfl
        simp_rw [hs]
        have hint : ∀ a d : Fin 3,
            psi4RefSymR5Int a 0 0 d = 0 ∧ psi4RefSymR5Int a 2 2 d = 0 ∧
            psi4RefSymR5Int a 0 1 d + psi4RefSymR5Int a 1 0 d = 0 ∧
            psi4RefSymR5Int a 1 2 d - psi4RefSymR5Int a 2 1 d = 0 ∧
            psi4RefSymR5Int a 0 2 d + psi4RefSymR5Int a 2 0 d - 2 * psi4RefSymR5Int a 1 1 d = 0 := by decide
        obtain ⟨h0, h1, h2, h3, h4⟩ := hint (t 0) (t 3)
        exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
          by exact_mod_cast h3, by exact_mod_cast h4⟩
      · have hs : ∀ a b : Fin 3, sliceQ psi4RefSymR5 2 ⟨(2 : Fin 4).val + 1, hi⟩ t (a, b) =
            (psi4RefSymR5Int (t 0) (t 1) a b : ℂ) := fun a b => by
          simp only [sliceQ, psi4RefSymR5]
          have hcfg : setTwoQ t 2 ⟨(2 : Fin 4).val + 1, hi⟩ a b = ![t 0, t 1, a, b] := by
            funext k; fin_cases k <;> simp [setTwoQ]
          rw [hcfg]; rfl
        simp_rw [hs]
        have hint : ∀ a b : Fin 3,
            psi4RefSymR5Int a b 0 0 = 0 ∧ psi4RefSymR5Int a b 2 2 = 0 ∧
            psi4RefSymR5Int a b 0 1 + psi4RefSymR5Int a b 1 0 = 0 ∧
            psi4RefSymR5Int a b 1 2 - psi4RefSymR5Int a b 2 1 = 0 ∧
            psi4RefSymR5Int a b 0 2 + psi4RefSymR5Int a b 2 0 - 2 * psi4RefSymR5Int a b 1 1 = 0 := by decide
        obtain ⟨h0, h1, h2, h3, h4⟩ := hint (t 0) (t 1)
        exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
          by exact_mod_cast h3, by exact_mod_cast h4⟩
      · exfalso; simp at hi
  have hnot5 : ¬ IsFF1DOpenQ hRefSymR5 5 := by
    rintro ⟨ψ, hψ_ne, hψ⟩
    have hG3 : ∀ Φ ∈ GroundSpace1DOpenQ hRefSymR5 3,
        Φ ![0, 0, 0] = 0 ∧ Φ ![0, 0, 1] = 0 ∧ Φ ![0, 1, 0] = 0 ∧ Φ ![1, 0, 0] = 0 ∧
        Φ ![0, 0, 2] = 0 ∧ Φ ![2, 0, 0] = 0 ∧ Φ ![1, 1, 1] = 0 ∧
        Φ ![0, 2, 2] = 0 ∧ Φ ![2, 2, 0] = 0 ∧ Φ ![1, 2, 2] = 0 ∧ Φ ![2, 1, 2] = 0 ∧
        Φ ![2, 2, 1] = 0 ∧ Φ ![2, 2, 2] = 0 := by
      intro Φ hΦ
      have r01 : ∀ c : Fin 3, Φ ![0, 0, c] = 0 ∧ Φ ![2, 2, c] = 0 ∧ Φ ![0, 1, c] + Φ ![1, 0, c] = 0 ∧
          Φ ![1, 2, c] - Φ ![2, 1, c] = 0 ∧ Φ ![0, 2, c] + Φ ![2, 0, c] - 2 * Φ ![1, 1, c] = 0 := fun c => by
        have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp
          (hΦ 0 (by decide))) ![0, 0, c])
        have heq : ∀ a b : Fin 3, sliceQ Φ 0 ⟨1, by decide⟩ ![0, 0, c] (a, b) = Φ ![a, b, c] := fun a b => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simpa only [heq] using hs
      have r12 : ∀ a : Fin 3, Φ ![a, 0, 0] = 0 ∧ Φ ![a, 2, 2] = 0 ∧ Φ ![a, 0, 1] + Φ ![a, 1, 0] = 0 ∧
          Φ ![a, 1, 2] - Φ ![a, 2, 1] = 0 ∧ Φ ![a, 0, 2] + Φ ![a, 2, 0] - 2 * Φ ![a, 1, 1] = 0 := fun a => by
        have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ).mp
          (hΦ 1 (by decide))) ![a, 0, 0])
        have heq : ∀ b c : Fin 3, sliceQ Φ 1 ⟨2, by decide⟩ ![a, 0, 0] (b, c) = Φ ![a, b, c] := fun b c => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simpa only [heq] using hs
      have h111 : Φ ![1, 1, 1] = 0 := by
        have e1 := (r01 1).2.2.2.2; have e2 := (r12 1).2.2.2.2
        have e3 := (r12 0).2.2.2.1; have e4 := (r01 2).2.2.1
        have e5 := (r01 0).2.2.2.1; have e6 := (r12 2).2.2.1
        linear_combination (-e1 - e2 - e3 + e4 + e5 + e6) / 4
      refine ⟨(r01 0).1, (r01 1).1, by linear_combination (r01 0).2.2.1 - (r12 1).1, (r12 1).1,
        (r01 2).1, (r12 2).1, h111, (r12 0).2.1, (r01 0).2.1, (r12 1).2.1,
        by linear_combination -(r01 2).2.2.2.1 + (r12 1).2.1, (r01 1).2.1, (r01 2).2.1⟩
    -- Every `Ψ ∈ G_4` is supported PURELY on charge `s 0 + s 1 + s 2 + s 3 = 4`!
    have hG4_chg4 : ∀ Ψ ∈ GroundSpace1DOpenQ hRefSymR5 4, ∀ s : Fin 4 → Fin 3,
        (s 0).val + (s 1).val + (s 2).val + (s 3).val ≠ 4 → Ψ s = 0 := by
      intro Ψ hΨ
      have hL : ∀ d : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ ![t 0, t 1, t 2, d]) ∈ GroundSpace1DOpenQ hRefSymR5 3 := fun d => by
        convert snoc_mem_groundSpace1DOpenQ hΨ d using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      have hR : ∀ a : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ ![a, t 0, t 1, t 2]) ∈ GroundSpace1DOpenQ hRefSymR5 3 := fun a => by
        convert cons_mem_groundSpace1DOpenQ hΨ a using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      have r01 : ∀ c d : Fin 3, Ψ ![0, 0, c, d] = 0 ∧ Ψ ![2, 2, c, d] = 0 ∧ Ψ ![0, 1, c, d] + Ψ ![1, 0, c, d] = 0 ∧
          Ψ ![1, 2, c, d] - Ψ ![2, 1, c, d] = 0 ∧ Ψ ![0, 2, c, d] + Ψ ![2, 0, c, d] - 2 * Ψ ![1, 1, c, d] = 0 := fun c d => by
        have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) Ψ).mp
          (hΨ 0 (by decide))) ![0, 0, c, d])
        have heq : ∀ a b : Fin 3, sliceQ Ψ 0 ⟨1, by decide⟩ ![0, 0, c, d] (a, b) = Ψ ![a, b, c, d] := fun a b => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simpa only [heq] using hs
      have r12 : ∀ a d : Fin 3, Ψ ![a, 0, 0, d] = 0 ∧ Ψ ![a, 2, 2, d] = 0 ∧ Ψ ![a, 0, 1, d] + Ψ ![a, 1, 0, d] = 0 ∧
          Ψ ![a, 1, 2, d] - Ψ ![a, 2, 1, d] = 0 ∧ Ψ ![a, 0, 2, d] + Ψ ![a, 2, 0, d] - 2 * Ψ ![a, 1, 1, d] = 0 := fun a d => by
        have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (1 : Fin 4) ≠ ⟨2, by decide⟩) Ψ).mp
          (hΨ 1 (by decide))) ![a, 0, 0, d])
        have heq : ∀ b c : Fin 3, sliceQ Ψ 1 ⟨2, by decide⟩ ![a, 0, 0, d] (b, c) = Ψ ![a, b, c, d] := fun b c => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simpa only [heq] using hs
      have r23 : ∀ a b : Fin 3, Ψ ![a, b, 0, 0] = 0 ∧ Ψ ![a, b, 2, 2] = 0 ∧ Ψ ![a, b, 0, 1] + Ψ ![a, b, 1, 0] = 0 ∧
          Ψ ![a, b, 1, 2] - Ψ ![a, b, 2, 1] = 0 ∧ Ψ ![a, b, 0, 2] + Ψ ![a, b, 2, 0] - 2 * Ψ ![a, b, 1, 1] = 0 := fun a b => by
        have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (2 : Fin 4) ≠ ⟨3, by decide⟩) Ψ).mp
          (hΨ 2 (by decide))) ![a, b, 0, 0])
        have heq : ∀ c d : Fin 3, sliceQ Ψ 2 ⟨3, by decide⟩ ![a, b, 0, 0] (c, d) = Ψ ![a, b, c, d] := fun c d => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simpa only [heq] using hs
      have h010L : ∀ d : Fin 3, Ψ ![0, 1, 0, d] = 0 := fun d => by simpa using (hG3 _ (hL d)).2.2.1
      have h010R : ∀ a : Fin 3, Ψ ![a, 0, 1, 0] = 0 := fun a => by simpa using (hG3 _ (hR a)).2.2.1
      have h111L : ∀ d : Fin 3, Ψ ![1, 1, 1, d] = 0 := fun d => by simpa using (hG3 _ (hL d)).2.2.2.2.2.2.1
      have h111R : ∀ a : Fin 3, Ψ ![a, 1, 1, 1] = 0 := fun a => by simpa using (hG3 _ (hR a)).2.2.2.2.2.2.1
      have h212L : ∀ d : Fin 3, Ψ ![2, 1, 2, d] = 0 := fun d => by simpa using (hG3 _ (hL d)).2.2.2.2.2.2.2.2.2.2.1
      have h212R : ∀ a : Fin 3, Ψ ![a, 2, 1, 2] = 0 := fun a => by simpa using (hG3 _ (hR a)).2.2.2.2.2.2.2.2.2.2.1
      -- The 14 derived zeros on charges 2, 3, 5, 6 avoiding `{00, 22, 010, 111, 212}`:
      have z0110 : Ψ ![0, 1, 1, 0] = 0 := by linear_combination (r01 1 0).2.2.1 - h010R 1
      have z1101 : Ψ ![1, 1, 0, 1] = 0 := by linear_combination (r23 1 1).2.2.1 - h111L 0
      have z1011 : Ψ ![1, 0, 1, 1] = 0 := by linear_combination (r12 1 1).2.2.1 - z1101
      have z0201 : Ψ ![0, 2, 0, 1] = 0 := by
        linear_combination (r01 0 1).2.2.2.2 - (r12 2 1).1 + 2 * z1101
      have z1020 : Ψ ![1, 0, 2, 0] = 0 := by
        linear_combination (r23 1 0).2.2.2.2 - (r12 1 2).1 + 2 * z1011
      have z0210 : Ψ ![0, 2, 1, 0] = 0 := by linear_combination (r23 0 2).2.2.1 - z0201
      have z0120 : Ψ ![0, 1, 2, 0] = 0 := by linear_combination (r12 0 0).2.2.2.1 + z0210
      have z1121 : Ψ ![1, 1, 2, 1] = 0 := by
        linear_combination (r12 1 1).2.2.2.1 + (r01 1 1).2.2.2.1 + h111R 2
      have z1211 : Ψ ![1, 2, 1, 1] = 0 := by linear_combination -(r12 1 1).2.2.2.1 + z1121
      have z2021 : Ψ ![2, 0, 2, 1] = 0 := by
        linear_combination (r01 2 1).2.2.2.2 - (r12 0 1).2.1 + 2 * z1121
      have z1202 : Ψ ![1, 2, 0, 2] = 0 := by
        linear_combination (r23 1 2).2.2.2.2 - (r12 1 0).2.1 + 2 * z1211
      have z2012 : Ψ ![2, 0, 1, 2] = 0 := by linear_combination (r23 2 0).2.2.2.1 + z2021
      have z2102 : Ψ ![2, 1, 0, 2] = 0 := by linear_combination -(r01 0 2).2.2.2.1 + z1202
      have z2112 : Ψ ![2, 1, 1, 2] = 0 := by linear_combination -(r01 1 2).2.2.2.1 + h212R 1
      intro s hne4
      have hs : s = ![s 0, s 1, s 2, s 3] := by funext k; fin_cases k <;> rfl
      rw [hs]
      generalize ha : s 0 = a; generalize hb : s 1 = b; generalize hc : s 2 = c; generalize hd : s 3 = d
      rw [ha, hb, hc, hd] at hne4
      -- Eliminate adjacent `00`/`22` and triples `010`/`111`/`212` first so only 14 tuples remain!
      by_cases h00a : a = 0 ∧ b = 0
      · rw [h00a.1, h00a.2]; exact (r01 c d).1
      by_cases h00b : b = 0 ∧ c = 0
      · rw [h00b.1, h00b.2]; exact (r12 a d).1
      by_cases h00c : c = 0 ∧ d = 0
      · rw [h00c.1, h00c.2]; exact (r23 a b).1
      by_cases h22a : a = 2 ∧ b = 2
      · rw [h22a.1, h22a.2]; exact (r01 c d).2.1
      by_cases h22b : b = 2 ∧ c = 2
      · rw [h22b.1, h22b.2]; exact (r12 a d).2.1
      by_cases h22c : c = 2 ∧ d = 2
      · rw [h22c.1, h22c.2]; exact (r23 a b).2.1
      by_cases ht1 : a = 0 ∧ b = 1 ∧ c = 0
      · rw [ht1.1, ht1.2.1, ht1.2.2]; exact h010L d
      by_cases ht2 : b = 0 ∧ c = 1 ∧ d = 0
      · rw [ht2.1, ht2.2.1, ht2.2.2]; exact h010R a
      by_cases ht3 : a = 1 ∧ b = 1 ∧ c = 1
      · rw [ht3.1, ht3.2.1, ht3.2.2]; exact h111L d
      by_cases ht4 : b = 1 ∧ c = 1 ∧ d = 1
      · rw [ht4.1, ht4.2.1, ht4.2.2]; exact h111R a
      by_cases ht5 : a = 2 ∧ b = 1 ∧ c = 2
      · rw [ht5.1, ht5.2.1, ht5.2.2]; exact h212L d
      by_cases ht6 : b = 2 ∧ c = 1 ∧ d = 2
      · rw [ht6.1, ht6.2.1, ht6.2.2]; exact h212R a
      rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
        rcases hfin3 c with rfl | rfl | rfl <;> rcases hfin3 d with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne4
        | exact absurd ⟨rfl, rfl⟩ h00a | exact absurd ⟨rfl, rfl⟩ h00b | exact absurd ⟨rfl, rfl⟩ h00c
        | exact absurd ⟨rfl, rfl⟩ h22a | exact absurd ⟨rfl, rfl⟩ h22b | exact absurd ⟨rfl, rfl⟩ h22c
        | exact absurd ⟨rfl, rfl, rfl⟩ ht1 | exact absurd ⟨rfl, rfl, rfl⟩ ht2
        | exact absurd ⟨rfl, rfl, rfl⟩ ht3 | exact absurd ⟨rfl, rfl, rfl⟩ ht4
        | exact absurd ⟨rfl, rfl, rfl⟩ ht5 | exact absurd ⟨rfl, rfl, rfl⟩ ht6
        | exact z0110 | exact z1101 | exact z1011 | exact z0201 | exact z1020 | exact z0210 | exact z0120
        | exact z1121 | exact z1211 | exact z2021 | exact z1202 | exact z2012 | exact z2102 | exact z2112
    -- Now on `L = 5`, both 4-subwords have charge `4`, forcing `s 0 = s 4`!
    have hL4 : ∀ e : Fin 3, (fun t : Fin 4 → Fin 3 => ψ ![t 0, t 1, t 2, t 3, e]) ∈ GroundSpace1DOpenQ hRefSymR5 4 := fun e => by
      convert snoc_mem_groundSpace1DOpenQ hψ e using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    have hR4 : ∀ a : Fin 3, (fun t : Fin 4 → Fin 3 => ψ ![a, t 0, t 1, t 2, t 3]) ∈ GroundSpace1DOpenQ hRefSymR5 4 := fun a => by
      convert cons_mem_groundSpace1DOpenQ hψ a using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    have hchgL : ∀ s : Fin 5 → Fin 3, (s 0).val + (s 1).val + (s 2).val + (s 3).val ≠ 4 → ψ s = 0 := fun s hne => by
      have h1 := hG4_chg4 _ (hL4 (s 4)) ![s 0, s 1, s 2, s 3] (by simpa using hne)
      have hs : (![s 0, s 1, s 2, s 3, s 4] : Fin 5 → Fin 3) = s := by funext k; fin_cases k <;> rfl
      simpa [hs] using h1
    have hchgR : ∀ s : Fin 5 → Fin 3, (s 1).val + (s 2).val + (s 3).val + (s 4).val ≠ 4 → ψ s = 0 := fun s hne => by
      have h1 := hG4_chg4 _ (hR4 (s 0)) ![s 1, s 2, s 3, s 4] (by simpa using hne)
      have hs : (![s 0, s 1, s 2, s 3, s 4] : Fin 5 → Fin 3) = s := by funext k; fin_cases k <;> rfl
      simpa [hs] using h1
    have h01 : ∀ c d e : Fin 3, ψ ![0, 1, c, d, e] + ψ ![1, 0, c, d, e] = 0 ∧
        ψ ![1, 2, c, d, e] - ψ ![2, 1, c, d, e] = 0 ∧ ψ ![0, 2, c, d, e] + ψ ![2, 0, c, d, e] - 2 * ψ ![1, 1, c, d, e] = 0 :=
      fun c d e => by
        have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (0 : Fin 5) ≠ ⟨1, by decide⟩) ψ).mp
          (hψ 0 (by decide))) ![0, 0, c, d, e])
        have heq : ∀ a b : Fin 3, sliceQ ψ 0 ⟨1, by decide⟩ ![0, 0, c, d, e] (a, b) = ψ ![a, b, c, d, e] := fun a b => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simp only [heq] at hs; exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    have h12 : ∀ a d e : Fin 3, ψ ![a, 0, 1, d, e] + ψ ![a, 1, 0, d, e] = 0 ∧
        ψ ![a, 1, 2, d, e] - ψ ![a, 2, 1, d, e] = 0 := fun a d e => by
      have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (1 : Fin 5) ≠ ⟨2, by decide⟩) ψ).mp
        (hψ 1 (by decide))) ![a, 0, 0, d, e])
      have heq : ∀ b c : Fin 3, sliceQ ψ 1 ⟨2, by decide⟩ ![a, 0, 0, d, e] (b, c) = ψ ![a, b, c, d, e] := fun b c => by
        simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      simp only [heq] at hs; exact ⟨hs.2.2.1, hs.2.2.2.1⟩
    have h23 : ∀ a b e : Fin 3, ψ ![a, b, 0, 0, e] = 0 ∧ ψ ![a, b, 2, 2, e] = 0 := fun a b e => by
      have hs := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR5 (by decide : (2 : Fin 5) ≠ ⟨3, by decide⟩) ψ).mp
        (hψ 2 (by decide))) ![a, b, 0, 0, e])
      have heq : ∀ c d : Fin 3, sliceQ ψ 2 ⟨3, by decide⟩ ![a, b, 0, 0, e] (c, d) = ψ ![a, b, c, d, e] := fun c d => by
        simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      simp only [heq] at hs; exact ⟨hs.1, hs.2.1⟩
    have hM3 : ∀ a e : Fin 3, (fun t : Fin 3 → Fin 3 => ψ ![a, t 0, t 1, t 2, e]) ∈ GroundSpace1DOpenQ hRefSymR5 3 := fun a e => by
      convert snoc_mem_groundSpace1DOpenQ (hR4 a) e using 1; ext t; rfl
    apply hψ_ne; ext s; simp only [Pi.zero_apply]
    by_cases hcL : (s 0).val + (s 1).val + (s 2).val + (s 3).val ≠ 4
    · exact hchgL s hcL
    by_cases hcR : (s 1).val + (s 2).val + (s 3).val + (s 4).val ≠ 4
    · exact hchgR s hcR
    push Not at hcL hcR
    have hs04 : s 0 = s 4 := Fin.ext (by omega)
    have hs : s = ![s 0, s 1, s 2, s 3, s 0] := by funext k; fin_cases k <;> simp [hs04]
    rw [hs]
    generalize ha : s 0 = a; generalize hb : s 1 = b; generalize hc : s 2 = c; generalize hd : s 3 = d
    rw [ha, hb, hc, hd] at hcL
    -- Kill all 19 charge-balanced tuples `s 0 = s 4` directly!
    rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
      rcases hfin3 c with rfl | rfl | rfl <;> rcases hfin3 d with rfl | rfl | rfl <;>
      (try exact absurd hcL (by decide))
    · -- `0 0 2 2 0`
      exact (h23 0 0 0).2
    · -- `0 1 1 2 0`
      have e1 := (h01 1 2 0).1; have e2 := hchgR ![1, 0, 1, 2, 0] (by decide); linear_combination e1 - e2
    · -- `0 1 2 1 0`
      have e1 := (h01 2 1 0).1; have e2 := hchgR ![1, 0, 2, 1, 0] (by decide); linear_combination e1 - e2
    · -- `0 2 0 2 0`
      have e1 := (h01 0 2 0).2.2; have e2 := hchgR ![2, 0, 0, 2, 0] (by decide)
      have e3 := hchgR ![1, 1, 0, 2, 0] (by decide); linear_combination e1 - e2 + 2 * e3
    · -- `0 2 1 1 0`
      have e1 := (h12 0 1 0).2; have e2 := (h01 2 1 0).1; have e3 := hchgR ![1, 0, 2, 1, 0] (by decide)
      linear_combination -e1 + e2 - e3
    · -- `0 2 2 0 0`
      simpa using (hG3 _ (hM3 0 0)).2.2.2.2.2.2.2.2.1
    · -- `1 0 1 2 1`
      have e1 := (h01 1 2 1).1; have e2 := hchgR ![0, 1, 1, 2, 1] (by decide); linear_combination e1 - e2
    · -- `1 0 2 1 1`
      have e1 := (h01 2 1 1).1; have e2 := hchgR ![0, 1, 2, 1, 1] (by decide); linear_combination e1 - e2
    · -- `1 1 0 2 1`
      have e1 := (h12 1 2 1).1; have e2 := (h01 1 2 1).1; have e3 := hchgR ![0, 1, 1, 2, 1] (by decide)
      linear_combination e1 - e2 + e3
    · -- `1 1 1 1 1`
      simpa using (hG3 _ (hM3 1 1)).2.2.2.2.2.2.1
    · -- `1 1 2 0 1`
      have e1 := (h12 1 0 1).2; have e2 := (h01 1 0 1).2.1; have e3 := hchgR ![2, 1, 1, 0, 1] (by decide)
      linear_combination e1 + e2 + e3
    · -- `1 2 0 1 1`
      have e1 := (h01 0 1 1).2.1; have e2 := hchgR ![2, 1, 0, 1, 1] (by decide); linear_combination e1 + e2
    · -- `1 2 1 0 1`
      have e1 := (h01 1 0 1).2.1; have e2 := hchgR ![2, 1, 1, 0, 1] (by decide); linear_combination e1 + e2
    · -- `2 0 0 2 2`
      simpa using (hG3 _ (hM3 2 2)).2.2.2.2.1
    · -- `2 0 1 1 2`
      have e1 := (h12 2 1 2).1; have e2 := (h01 0 1 2).2.1; have e3 := hchgR ![1, 2, 0, 1, 2] (by decide)
      linear_combination e1 + e2 - e3
    · -- `2 0 2 0 2`
      have e1 := (h01 2 0 2).2.2; have e2 := hchgR ![0, 2, 2, 0, 2] (by decide)
      have e3 := hchgR ![1, 1, 2, 0, 2] (by decide); linear_combination e1 - e2 + 2 * e3
    · -- `2 1 0 1 2`
      have e1 := (h01 0 1 2).2.1; have e2 := hchgR ![1, 2, 0, 1, 2] (by decide); linear_combination -e1 + e2
    · -- `2 1 1 0 2`
      have e1 := (h01 1 0 2).2.1; have e2 := hchgR ![1, 2, 1, 0, 2] (by decide); linear_combination -e1 + e2
    · -- `2 2 0 0 2`
      exact (h23 2 2 2).1
  exact ⟨posSemidef_sumRankOneOpQ relRefSymR5, href, hrank, hff4, hnot5⟩

/-- The 4 relations of `hRefSymR4Per5` (`|00⟩, |12⟩, |21⟩, |01⟩+|10⟩-|11⟩-|22⟩`). -/
def relRefSymR4Per5 : Fin 4 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else 0
  | 1 => fun p => if p = (1, 2) then 1 else 0
  | 2 => fun p => if p = (2, 1) then 1 else 0
  | 3 => fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else if p = (1, 1) ∨ p = (2, 2) then -1 else 0

/-- Explicit PSD spatial-reflection-symmetric rank-4 qutrit operator frustrated at 1D periodic `L = 5`! -/
def hRefSymR4Per5 : TwoQuditOp 3 := sumRankOneOpQ relRefSymR4Per5

/-- Explicit 7-term cyclically symmetric 3-site periodic ground state of `hRefSymR4Per5`. -/
def psi3RefSymR4Per5 : QState 3 (Fin 3) := fun s =>
  match (s 0, s 1, s 2) with
  | (1, 1, 1) => 2
  | (0, 1, 1) | (1, 0, 1) | (1, 1, 0) => 1
  | (0, 2, 2) | (2, 0, 2) | (2, 2, 0) => -1
  | _ => 0

/-- **Sharp PSD Reflection-Symmetric Rank-4 Periodic Witness (`L = 5` frustration despite ALL open & even periodic FF!)**:
    `hRefSymR4Per5` is PSD, spatial-reflection-symmetric, has exact `rank = 4`, is FF on ALL 1D/2D
    open lattices, ALL even 1D/2D periodic lattices, AND odd ring `L = 3`, yet FRUSTRATED at `L = 5`! -/
theorem refSym_qutrit_r4_periodic_witness_lower_5 :
    hRefSymR4Per5.PosSemidef ∧
    IsRefSymOpQ hRefSymR4Per5 ∧
    Module.finrank ℂ (rowSpaceQ hRefSymR4Per5) = 4 ∧
    (∀ L : ℕ, IsFF1DOpenQ hRefSymR4Per5 L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ hRefSymR4Per5 L) ∧
    IsFF1DPeriodicQ hRefSymR4Per5 3 ∧
    ¬ IsFF1DPeriodicQ hRefSymR4Per5 5 := by
  have hker_iff : ∀ w : TwoQudit 3, w ∈ opKerQ hRefSymR4Per5 ↔
      w (0, 0) = 0 ∧ w (1, 2) = 0 ∧ w (2, 1) = 0 ∧
      w (0, 1) + w (1, 0) - w (1, 1) - w (2, 2) = 0 := by
    intro w
    rw [hRefSymR4Per5, mem_opKerQ_sumRankOneOpQ_iff]
    constructor
    · intro hall; refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR4Per5] using hall 0
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR4Per5] using hall 1
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR4Per5] using hall 2
      · have h3 := hall 3
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR4Per5, Pi.star_apply] at h3
        norm_num at h3; linear_combination h3
    · rintro ⟨h0, h1, h2, h3⟩ k; fin_cases k
      · simp [dotProduct, relRefSymR4Per5, h0]
      · simp [dotProduct, relRefSymR4Per5, h1]
      · simp [dotProduct, relRefSymR4Per5, h2]
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, relRefSymR4Per5, Pi.star_apply]
        norm_num; linear_combination h3
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
  have hfin5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by intro x; fin_cases x <;> simp
  have href : IsRefSymOpQ hRefSymR4Per5 := by
    intro w hw; rw [hker_iff] at hw ⊢
    exact ⟨hw.1, hw.2.2.1, hw.2.1, by linear_combination hw.2.2.2⟩
  have hrank : Module.finrank ℂ (rowSpaceQ hRefSymR4Per5) = 4 := by
    have hdimK : Module.finrank ℂ (opKerQ hRefSymR4Per5) = 5 := by
      let b0 : TwoQudit 3 := fun p => if p = (0, 2) then 1 else 0
      let b1 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
      let b2 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
      let b3 : TwoQudit 3 := fun p => if p = (0, 1) ∨ p = (1, 1) then 1 else 0
      let b4 : TwoQudit 3 := fun p => if p = (0, 1) ∨ p = (2, 2) then 1 else 0
      have hli : LinearIndependent ℂ ![b0, b1, b2, b3, b4] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have e02 := congr_fun hg (0, 2); have e20 := congr_fun hg (2, 0)
        have e10 := congr_fun hg (1, 0); have e11 := congr_fun hg (1, 1); have e22 := congr_fun hg (2, 2)
        simp only [Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          b0, b1, b2, b3, b4] at e02 e20 e10 e11 e22
        norm_num at e02 e20 e10 e11 e22
        rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exact e02
        · exact e20
        · exact e10
        · exact e11
        · exact e22
      have heq : opKerQ hRefSymR4Per5 = Submodule.span ℂ (Set.range ![b0, b1, b2, b3, b4]) := by
        ext w; rw [hker_iff]; constructor
        · rintro ⟨h0, h1, h2, h3⟩
          have hdec : w = w (0, 2) • b0 + w (2, 0) • b1 + (-w (1, 0)) • b2 + w (1, 1) • b3 + w (2, 2) • b4 := by
            ext ⟨a, b⟩
            rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
              simp [b0, b1, b2, b3, b4, h0, h1, h2]
            linear_combination h3
          rw [hdec]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩))
        · intro hw
          refine Submodule.span_induction (p := fun v _ =>
            v (0, 0) = 0 ∧ v (1, 2) = 0 ∧ v (2, 1) = 0 ∧ v (0, 1) + v (1, 0) - v (1, 1) - v (2, 2) = 0)
            ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [b0, b1, b2, b3, b4]
          · simp
          · rintro x y _ _ ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
            exact ⟨by simp [x0, y0], by simp [x1, y1], by simp [x2, y2], by simp; linear_combination x3 + y3⟩
          · rintro c x _ ⟨x0, x1, x2, x3⟩
            exact ⟨by simp [x0], by simp [x1], by simp [x2], by simp; linear_combination c * x3⟩
      rw [heq, finrank_span_eq_card hli, Fintype.card_fin]
    have hsum := finrank_opKerQ_add_rowSpaceQ hRefSymR4Per5; omega
  have hlow := refSym_low_rank_ff (d := 3) (by decide) hRefSymR4Per5 href (by omega)
  have hper3 : IsFF1DPeriodicQ hRefSymR4Per5 3 := by
    refine ⟨psi3RefSymR4Per5, fun h0 => ?_, fun i => ?_⟩
    · have hv := congr_fun h0 ![1, 1, 1]; simp [psi3RefSymR4Per5] at hv
    · rcases hfin3 i with rfl | rfl | rfl
      · have hne : (0 : Fin 3) ≠ ⟨((0 : Fin 3).val + 1) % 3, by decide⟩ := by decide
        rw [applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne]; intro t; rw [hker_iff]
        have hs : ∀ a b : Fin 3, sliceQ psi3RefSymR4Per5 0 ⟨((0 : Fin 3).val + 1) % 3, by decide⟩ t (a, b) =
            psi3RefSymR4Per5 ![a, b, t 2] := fun a b => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simp_rw [hs]; generalize t 2 = c
        rcases hfin3 c with rfl | rfl | rfl <;> simp [psi3RefSymR4Per5]
        norm_num
      · have hne : (1 : Fin 3) ≠ ⟨((1 : Fin 3).val + 1) % 3, by decide⟩ := by decide
        rw [applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne]; intro t; rw [hker_iff]
        have hs : ∀ a b : Fin 3, sliceQ psi3RefSymR4Per5 1 ⟨((1 : Fin 3).val + 1) % 3, by decide⟩ t (a, b) =
            psi3RefSymR4Per5 ![t 0, a, b] := fun a b => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simp_rw [hs]; generalize t 0 = c
        rcases hfin3 c with rfl | rfl | rfl <;> simp [psi3RefSymR4Per5]
        norm_num
      · have hne : (2 : Fin 3) ≠ ⟨((2 : Fin 3).val + 1) % 3, by decide⟩ := by decide
        rw [applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne]; intro t; rw [hker_iff]
        have hs : ∀ a b : Fin 3, sliceQ psi3RefSymR4Per5 2 ⟨((2 : Fin 3).val + 1) % 3, by decide⟩ t (a, b) =
            psi3RefSymR4Per5 ![b, t 1, a] := fun a b => by
          simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
        simp_rw [hs]; generalize t 1 = c
        rcases hfin3 c with rfl | rfl | rfl <;> simp [psi3RefSymR4Per5]
        norm_num
  have hnot5 : ¬ IsFF1DPeriodicQ hRefSymR4Per5 5 := by
    rintro ⟨ψ, hψ_ne, hψ⟩
    let next5 : Fin 5 → Fin 5 := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let Valid5 : QState 3 (Fin 5) → Prop :=
      fun φ => ∀ i : Fin 5, applyTwoSiteQ hRefSymR4Per5 i (next5 i) φ = 0
    let shift5 : QState 3 (Fin 5) → QState 3 (Fin 5) := fun φ s => φ (fun k => s (next5 k))
    have hshift : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → Valid5 (shift5 φ) := by
      intro φ hφ i
      have hne : i ≠ next5 i := by fin_cases i <;> decide
      rw [applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne]; intro t
      let j : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hnej : j ≠ next5 j := by fin_cases i <;> decide
      have hsat := ((applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hnej φ).mp (hφ j)) (fun k => t (next5 k))
      convert hsat using 1
      ext ⟨a, b⟩; simp only [sliceQ, shift5]; congr 1; funext k
      fin_cases i <;> fin_cases k <;> simp [setTwoQ, next5, j]
    have hforb : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → ∀ (s : Fin 5 → Fin 3) (i : Fin 5),
        ((s i = 0 ∧ s (next5 i) = 0) ∨ (s i = 1 ∧ s (next5 i) = 2) ∨ (s i = 2 ∧ s (next5 i) = 1)) →
        φ s = 0 := by
      intro φ hφ s i hor
      have hne : i ≠ next5 i := by fin_cases i <;> decide
      have hk := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne φ).mp (hφ i)) s)
      have hself : ∀ a b, s i = a → s (next5 i) = b → sliceQ φ i (next5 i) s (a, b) = φ s :=
        fun a b ha hb => by simp only [sliceQ]; rw [← ha, ← hb, setTwoQ_self]
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hself 0 0 h1 h2]; exact hk.1
      · rw [← hself 1 2 h1 h2]; exact hk.2.1
      · rw [← hself 2 1 h1 h2]; exact hk.2.2.1
    -- For ANY valid periodic state `φ`, the 7 canonical representatives vanish directly!
    have hcanon7 : ∀ (φ : QState 3 (Fin 5)), Valid5 φ →
        φ ![2, 2, 2, 2, 2] = 0 ∧ φ ![0, 2, 2, 2, 2] = 0 ∧ φ ![0, 1, 0, 2, 2] = 0 ∧
        φ ![0, 1, 0, 1, 1] = 0 ∧ φ ![1, 1, 0, 1, 1] = 0 ∧ φ ![0, 2, 0, 1, 1] = 0 ∧
        φ ![0, 2, 0, 2, 2] = 0 := by
      intro φ hφ
      have hrule : ∀ (i : Fin 5) (t : Fin 5 → Fin 3),
          φ (setTwoQ t i (next5 i) 0 0) = 0 ∧ φ (setTwoQ t i (next5 i) 1 2) = 0 ∧
          φ (setTwoQ t i (next5 i) 2 1) = 0 ∧
          φ (setTwoQ t i (next5 i) 0 1) + φ (setTwoQ t i (next5 i) 1 0) -
            φ (setTwoQ t i (next5 i) 1 1) - φ (setTwoQ t i (next5 i) 2 2) = 0 := fun i t => by
        have hne : i ≠ next5 i := by fin_cases i <;> decide
        exact (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne φ).mp (hφ i)) t)
      have hb0 : ∀ c d e : Fin 3, φ ![0, 0, c, d, e] = 0 ∧ φ ![1, 2, c, d, e] = 0 ∧ φ ![2, 1, c, d, e] = 0 ∧
          φ ![0, 1, c, d, e] + φ ![1, 0, c, d, e] - φ ![1, 1, c, d, e] - φ ![2, 2, c, d, e] = 0 := fun c d e => by
        have hr := hrule 0 ![0, 0, c, d, e]
        have hs : ∀ a b : Fin 3, setTwoQ ![0, 0, c, d, e] 0 (next5 0) a b = ![a, b, c, d, e] := fun a b => by
          funext k; fin_cases k <;> simp [setTwoQ, next5]
        simpa only [hs] using hr
      have hb1 : ∀ a d e : Fin 3, φ ![a, 0, 0, d, e] = 0 ∧ φ ![a, 1, 2, d, e] = 0 ∧ φ ![a, 2, 1, d, e] = 0 ∧
          φ ![a, 0, 1, d, e] + φ ![a, 1, 0, d, e] - φ ![a, 1, 1, d, e] - φ ![a, 2, 2, d, e] = 0 := fun a d e => by
        have hr := hrule 1 ![a, 0, 0, d, e]
        have hs : ∀ b c : Fin 3, setTwoQ ![a, 0, 0, d, e] 1 (next5 1) b c = ![a, b, c, d, e] := fun b c => by
          funext k; fin_cases k <;> simp [setTwoQ, next5]
        simpa only [hs] using hr
      have hb2 : ∀ a b e : Fin 3, φ ![a, b, 0, 0, e] = 0 ∧ φ ![a, b, 1, 2, e] = 0 ∧ φ ![a, b, 2, 1, e] = 0 ∧
          φ ![a, b, 0, 1, e] + φ ![a, b, 1, 0, e] - φ ![a, b, 1, 1, e] - φ ![a, b, 2, 2, e] = 0 := fun a b e => by
        have hr := hrule 2 ![a, b, 0, 0, e]
        have hs : ∀ c d : Fin 3, setTwoQ ![a, b, 0, 0, e] 2 (next5 2) c d = ![a, b, c, d, e] := fun c d => by
          funext k; fin_cases k <;> simp [setTwoQ, next5]
        simpa only [hs] using hr
      have hb3 : ∀ a b c : Fin 3, φ ![a, b, c, 0, 0] = 0 ∧ φ ![a, b, c, 1, 2] = 0 ∧ φ ![a, b, c, 2, 1] = 0 ∧
          φ ![a, b, c, 0, 1] + φ ![a, b, c, 1, 0] - φ ![a, b, c, 1, 1] - φ ![a, b, c, 2, 2] = 0 := fun a b c => by
        have hr := hrule 3 ![a, b, c, 0, 0]
        have hs : ∀ d e : Fin 3, setTwoQ ![a, b, c, 0, 0] 3 (next5 3) d e = ![a, b, c, d, e] := fun d e => by
          funext k; fin_cases k <;> simp [setTwoQ, next5]
        simpa only [hs] using hr
      have hb4 : ∀ b c d : Fin 3, φ ![0, b, c, d, 0] = 0 ∧ φ ![2, b, c, d, 1] = 0 ∧ φ ![1, b, c, d, 2] = 0 := fun b c d => by
        have hr := hrule 4 ![0, b, c, d, 0]
        have hs : ∀ e a : Fin 3, setTwoQ ![0, b, c, d, 0] 4 (next5 4) e a = ![a, b, c, d, e] := fun e a => by
          funext k; fin_cases k <;> simp [setTwoQ, next5]
        simp only [hs] at hr; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
      have z22222 : φ ![2, 2, 2, 2, 2] = 0 := by
        have e := (hb0 2 2 2).2.2.2
        rw [(hb1 0 2 2).2.1, (hb4 0 2 2).2.2, (hb1 1 2 2).2.1] at e; linear_combination -e
      have z02222 : φ ![0, 2, 2, 2, 2] = 0 := by
        have e := (hb2 0 2 2).2.2.2
        rw [(hb3 0 2 0).2.1, (hb1 0 0 2).2.2.1, (hb1 0 1 2).2.2.1] at e; linear_combination -e
      have z01022 : φ ![0, 1, 0, 2, 2] = 0 := by
        have e := (hb1 0 2 2).2.2.2
        rw [(hb0 1 2 2).1, (hb2 0 1 2).2.1, z02222] at e; linear_combination e
      have z01011 : φ ![0, 1, 0, 1, 1] = 0 := by
        have e := (hb3 0 1 0).2.2.2
        rw [(hb2 0 1 1).1, (hb4 1 0 1).1, z01022] at e; linear_combination -e
      have z11011 : φ ![1, 1, 0, 1, 1] = 0 := by
        have e := (hb0 0 1 1).2.2.2
        rw [z01011, (hb1 1 1 1).1, (hb4 2 0 1).2.1] at e; linear_combination -e
      have z02011 : φ ![0, 2, 0, 1, 1] = 0 := by
        have e := (hb2 0 2 1).2.2.2
        rw [(hb1 0 0 1).2.2.1, (hb1 0 1 1).2.2.1, (hb3 0 2 2).2.2.1] at e; linear_combination e
      have z02022 : φ ![0, 2, 0, 2, 2] = 0 := by
        have e := (hb3 0 2 0).2.2.2
        rw [(hb2 0 2 1).1, (hb4 2 0 1).1, z02011] at e; linear_combination -e
      exact ⟨z22222, z02222, z01022, z01011, z11011, z02011, z02022⟩
    -- Obtain `z01111`, `z10111`, and `z11111` in 6 lines via `hshift` + `hcanon7`!
    have h01111 : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → φ ![0, 1, 1, 1, 1] = 0 := fun φ hφ => by
      have hz := (hcanon7 (shift5 (shift5 φ)) (hshift _ (hshift φ hφ))).2.2.2.2.1
      convert hz using 1; simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5]
    have h10111 : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → φ ![1, 0, 1, 1, 1] = 0 := fun φ hφ => by
      have hz := (hcanon7 (shift5 φ) (hshift φ hφ)).2.2.2.2.1
      convert hz using 1; simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5]
    have h11111 : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → φ ![1, 1, 1, 1, 1] = 0 := fun φ hφ => by
      have hne : (0 : Fin 5) ≠ next5 0 := by decide
      have hr := (hker_iff _).mp (((applyTwoSiteQ_eq_zero_iff hRefSymR4Per5 hne φ).mp (hφ 0)) ![0, 0, 1, 1, 1])
      have hs : ∀ a b : Fin 3, sliceQ φ 0 (next5 0) ![0, 0, 1, 1, 1] (a, b) = φ ![a, b, 1, 1, 1] := fun a b => by
        simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ, next5]
      have e := hr.2.2.2; simp only [hs] at e
      have h22111 : φ ![2, 2, 1, 1, 1] = 0 := hforb φ hφ ![2, 2, 1, 1, 1] 1 (by decide)
      rw [h01111 φ hφ, h10111 φ hφ, h22111] at e; linear_combination -e
    -- Helper: if two adjacent entries are nonzero and unequal, they form `(1, 2)` or `(2, 1)` (forbidden)!
    have hne_forb : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → ∀ (s : Fin 5 → Fin 3) (i : Fin 5),
        s i ≠ 0 → s (next5 i) ≠ 0 → s i ≠ s (next5 i) → φ s = 0 := fun φ hφ s i ha hb hab => by
      apply hforb φ hφ s i
      rcases hfin3 (s i) with h1 | h1 | h1 <;> rcases hfin3 (s (next5 i)) with h2 | h2 | h2
      · exact absurd h1 ha
      · exact absurd h1 ha
      · exact absurd h1 ha
      · exact absurd h2 hb
      · exact absurd (h1.trans h2.symm) hab
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact absurd h2 hb
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact absurd (h1.trans h2.symm) hab
    have h02 : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → φ ![0, a, 0, b, b] = 0 := by
      intro φ hφ a b ha hb
      have hc := hcanon7 φ hφ
      rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl ha
      · exact absurd rfl hb
      · exact hc.2.2.2.1
      · exact hc.2.2.1
      · exact absurd rfl hb
      · exact hc.2.2.2.2.2.1
      · exact hc.2.2.2.2.2.2
    -- Every valid state `φ` vanishes on EVERY tuple `s` with `s 0 = 0`!
    have hzero_at0 : ∀ (φ : QState 3 (Fin 5)), Valid5 φ → ∀ (s : Fin 5 → Fin 3), s 0 = 0 → φ s = 0 := by
      intro φ hφ s hs0
      by_cases hs1 : s 1 = 0
      · exact hforb φ hφ s 0 (Or.inl ⟨hs0, hs1⟩)
      by_cases hs4 : s 4 = 0
      · exact hforb φ hφ s 4 (Or.inl ⟨hs4, hs0⟩)
      by_cases hs2 : s 2 = 0
      · by_cases hs3 : s 3 = 0
        · exact hforb φ hφ s 2 (Or.inl ⟨hs2, hs3⟩)
        by_cases h34 : s 3 ≠ s 4
        · exact hne_forb φ hφ s 3 hs3 hs4 h34
        push Not at h34
        have hs_eq : s = ![0, s 1, 0, s 3, s 3] := by funext k; fin_cases k <;> simp [hs0, hs2, h34]
        rw [hs_eq]; exact h02 φ hφ (s 1) (s 3) hs1 hs3
      by_cases hs3 : s 3 = 0
      · by_cases h12 : s 1 ≠ s 2
        · exact hne_forb φ hφ s 1 hs1 hs2 h12
        push Not at h12
        have hshift_eq : φ s = (shift5 (shift5 φ)) ![0, s 4, 0, s 1, s 1] := by
          simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5, hs0, hs3, h12]
        rw [hshift_eq]
        exact h02 (shift5 (shift5 φ)) (hshift _ (hshift φ hφ)) (s 4) (s 1) hs4 hs1
      -- All of `s 1, s 2, s 3, s 4` are nonzero ⇒ all equal!
      by_cases h12 : s 1 ≠ s 2
      · exact hne_forb φ hφ s 1 hs1 hs2 h12
      by_cases h23 : s 2 ≠ s 3
      · exact hne_forb φ hφ s 2 hs2 hs3 h23
      by_cases h34 : s 3 ≠ s 4
      · exact hne_forb φ hφ s 3 hs3 hs4 h34
      push Not at h12 h23 h34
      have hs_eq : s = ![0, s 1, s 1, s 1, s 1] := by funext k; fin_cases k <;> simp [hs0, ← h12, ← h23, ← h34]
      rw [hs_eq]
      rcases hfin3 (s 1) with h1 | h1 | h1
      · exact absurd h1 hs1
      · rw [h1]; exact h01111 φ hφ
      · rw [h1]; exact (hcanon7 φ hφ).2.1
    -- Finally, dispatch on whether any `s k = 0` (rotate that `0` to site 0) or all `s k ≠ 0`!
    have hψ_val : Valid5 ψ := hψ
    apply hψ_ne; ext s; simp only [Pi.zero_apply]
    by_cases hs0 : s 0 = 0
    · exact hzero_at0 ψ hψ_val s hs0
    by_cases hs1 : s 1 = 0
    · have hrot : ψ s = (shift5 (shift5 (shift5 (shift5 ψ)))) ![s 1, s 2, s 3, s 4, s 0] := by
        simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5]
      rw [hrot]; exact hzero_at0 _ (hshift _ (hshift _ (hshift _ (hshift ψ hψ_val)))) _ hs1
    by_cases hs2 : s 2 = 0
    · have hrot : ψ s = (shift5 (shift5 (shift5 ψ))) ![s 2, s 3, s 4, s 0, s 1] := by
        simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5]
      rw [hrot]; exact hzero_at0 _ (hshift _ (hshift _ (hshift ψ hψ_val))) _ hs2
    by_cases hs3 : s 3 = 0
    · have hrot : ψ s = (shift5 (shift5 ψ)) ![s 3, s 4, s 0, s 1, s 2] := by
        simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5]
      rw [hrot]; exact hzero_at0 _ (hshift _ (hshift ψ hψ_val)) _ hs3
    by_cases hs4 : s 4 = 0
    · have hrot : ψ s = (shift5 ψ) ![s 4, s 0, s 1, s 2, s 3] := by
        simp only [shift5]; congr 1; funext k; fin_cases k <;> simp [next5]
      rw [hrot]; exact hzero_at0 _ (hshift ψ hψ_val) _ hs4
    by_cases h01 : s 0 ≠ s 1
    · exact hne_forb ψ hψ_val s 0 hs0 hs1 h01
    by_cases h12 : s 1 ≠ s 2
    · exact hne_forb ψ hψ_val s 1 hs1 hs2 h12
    by_cases h23 : s 2 ≠ s 3
    · exact hne_forb ψ hψ_val s 2 hs2 hs3 h23
    by_cases h34 : s 3 ≠ s 4
    · exact hne_forb ψ hψ_val s 3 hs3 hs4 h34
    push Not at h01 h12 h23 h34
    have hs_eq : s = ![s 0, s 0, s 0, s 0, s 0] := by funext k; fin_cases k <;> simp [← h01, ← h12, ← h23, ← h34]
    rw [hs_eq]
    rcases hfin3 (s 0) with h0 | h0 | h0
    · exact absurd h0 hs0
    · rw [h0]; exact h11111 ψ hψ_val
    · rw [h0]; exact (hcanon7 ψ hψ_val).1
  exact ⟨posSemidef_sumRankOneOpQ relRefSymR4Per5, href, hrank, hlow.2.1, hlow.2.2.1, hper3, hnot5⟩

end RefSymCollapseAndQutrit

/-! ### Part 5: Complete Exact `SU(2)`-Invariant Spin-1 (`d = 3`) Classification (`= 4`)
    & Explicit Bond-Dim-2 Pauli-Matrix TI-MPS for the Spin-1 AKLT Chain (ALL `L` Open & ALL `L ≥ 2` Periodic) -/

section SU2Spin1AndAKLT

/-- Spin-1 `SU(2)` Clebsch–Gordan singlet `V_0 = ℂ · (|00⟩ + |11⟩ + |22⟩)` (Cartesian spin-1 basis). -/
def su2V0 : Submodule ℂ (TwoQudit 3) :=
  Submodule.span ℂ {fun p : Fin 3 × Fin 3 => if p.1 = p.2 then (1 : ℂ) else 0}

/-- Spin-1 `SU(2)` Clebsch–Gordan triplet `V_1 = Λ²(ℂ³)` (antisymmetric subspace). -/
def su2V1 : Submodule ℂ (TwoQudit 3) where
  carrier := { w | ∀ a b : Fin 3, w (a, b) = - w (b, a) }
  add_mem' {x y} hx hy a b := by simp [hx a b, hy a b]; ring
  zero_mem' a b := by simp
  smul_mem' c {x} hx a b := by simp [hx a b]

/-- Spin-1 `SU(2)` Clebsch–Gordan quintet `V_2 = Sym²₀(ℂ³)` (traceless symmetric subspace). -/
def su2V2 : Submodule ℂ (TwoQudit 3) where
  carrier := { w | (∀ a b : Fin 3, w (b, a) = w (a, b)) ∧ w (0, 0) + w (1, 1) + w (2, 2) = 0 }
  add_mem' {x y} hx hy := ⟨fun a b => by simp [hx.1 a b, hy.1 a b],
    by simp only [Pi.add_apply]; linear_combination hx.2 + hy.2⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' c {x} hx := ⟨fun a b => by simp [hx.1 a b],
    by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx.2⟩

/-- A spin-1 (`d = 3`) interaction `h` is `SU(2)`-invariant iff `opKerQ h` is a direct sum of a
    subset of the three irreducible Clebsch–Gordan sectors `{V_0, V_1, V_2}` (in the standard
    Cartesian spin-1 basis, unitarily equivalent to the `S_z` basis). -/
def IsSU2Spin1Op (h : TwoQuditOp 3) : Prop :=
  ∃ b0 b1 b2 : Bool,
    opKerQ h = (if b0 then su2V0 else ⊥) ⊔ (if b1 then su2V1 else ⊥) ⊔ (if b2 then su2V2 else ⊥)

/-- The 5 relations spanning `V_2 = Sym²₀(ℂ³)`, defining the Spin-1 AKLT projector (`P_{J=2}`). -/
def akltRel3 : Fin 5 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  | 1 => fun p => if p = (1, 1) then 1 else if p = (2, 2) then -1 else 0
  | 2 => fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0
  | 3 => fun p => if p = (0, 2) ∨ p = (2, 0) then 1 else 0
  | 4 => fun p => if p = (1, 2) ∨ p = (2, 1) then 1 else 0

/-- The Spin-1 AKLT two-qutrit interaction `h_AKLT` (PSD, `SU(2)`-invariant, `opKerQ = V_0 ⊕ V_1`, rank 5). -/
def akltOp3 : TwoQuditOp 3 := sumRankOneOpQ akltRel3

/-- The three `2 × 2` Pauli matrices `(σ_x, σ_y, σ_z)` defining the bond-dimension-2 AKLT TI-MPS! -/
def pauliMat3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of ![![0, 1], ![1, 0]]
  | 1 => Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
  | 2 => Matrix.of ![![1, 0], ![0, -1]]

/-- Fundamental Clifford anticommutation `σ_a σ_b + σ_b σ_a = 2 δ_{a,b} I_2`. -/
lemma pauliMat3_anticomm (a b : Fin 3) :
    pauliMat3 a * pauliMat3 b + pauliMat3 b * pauliMat3 a =
      if a = b then (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat3, Complex.I_mul_I] <;> ring

/-- **Explicit Bond-Dim-2 Pauli-Matrix Periodic & Open TI-MPS for Spin-1 AKLT (ALL `L ≥ 2`)**:
    For ANY `h : TwoQuditOp 3` with `su2V0 ⊔ su2V1 ≤ opKerQ h` (in particular `akltOp3`),
    the periodic trace MPS `Ψ_L(s) = Tr(∏_{i=0}^{L-1} σ_{s_i})` is a globally nonzero ground state
    on EVERY periodic ring `L ≥ 2` and hence EVERY open chain `L : ℕ`! -/
theorem aklt_pauli_ti_mps_ff {h : TwoQuditOp 3} (hsub : su2V0 ⊔ su2V1 ≤ opKerQ h) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) := by
  -- Helper: for ANY matrices `X, Y : Matrix (Fin 2) (Fin 2) ℂ`, `(a, b) ↦ Tr(X * σ_a * σ_b * Y)` lies in `V_0 ⊔ V_1`!
  have htrace_mem : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      (fun p : Fin 3 × Fin 3 => Matrix.trace (X * pauliMat3 p.1 * pauliMat3 p.2 * Y)) ∈ su2V0 ⊔ su2V1 := by
    intro X Y
    let f : TwoQudit 3 := fun p => Matrix.trace (X * pauliMat3 p.1 * pauliMat3 p.2 * Y)
    let c : ℂ := Matrix.trace (X * Y)
    let f0 : TwoQudit 3 := c • (fun p : Fin 3 × Fin 3 => if p.1 = p.2 then (1 : ℂ) else 0)
    let f1 : TwoQudit 3 := f - f0
    have hf0_mem : f0 ∈ su2V0 := su2V0.smul_mem c (Submodule.subset_span rfl)
    have hf1_mem : f1 ∈ su2V1 := by
      intro a b
      have hanti := pauliMat3_anticomm a b
      have hsum : f (a, b) + f (b, a) = if a = b then 2 * c else 0 := by
        have hm : X * pauliMat3 a * pauliMat3 b * Y + X * pauliMat3 b * pauliMat3 a * Y =
            X * (pauliMat3 a * pauliMat3 b + pauliMat3 b * pauliMat3 a) * Y := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        change Matrix.trace (X * pauliMat3 a * pauliMat3 b * Y) +
          Matrix.trace (X * pauliMat3 b * pauliMat3 a * Y) = _
        rw [← Matrix.trace_add, hm, hanti]
        split_ifs with hab
        · simp [Matrix.trace_smul, c]
        · simp
      simp only [f1, Pi.sub_apply, f0, Pi.smul_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one] at hsum ⊢; linear_combination hsum
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte, mul_zero, sub_zero] at hsum ⊢; linear_combination hsum
    have hsum_eq : f = f0 + f1 := by ext p; simp [f1]
    change f ∈ su2V0 ⊔ su2V1
    rw [hsum_eq]; exact Submodule.add_mem_sup hf0_mem hf1_mem
  -- Define list matrix product `matProd : List (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ`!
  let matProd : List (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun l => (l.map pauliMat3).prod
  have hper : ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L := by
    intro L hL2
    let ψ : QState 3 (Fin L) := fun s => Matrix.trace (matProd (List.ofFn s))
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      have hpow0 : ∀ k : ℕ, matProd (List.replicate (2 * k) (0 : Fin 3)) = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hrep : List.replicate (2 * (k + 1)) (0 : Fin 3) = (0 : Fin 3) :: (0 : Fin 3) :: List.replicate (2 * k) 0 := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega]; rfl
          dsimp only [matProd] at ih ⊢
          rw [hrep, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, ih, Matrix.mul_one]
          ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [pauliMat3]
      by_cases heven : L % 2 = 0
      · have hv := congr_fun h0 (fun _ : Fin L => (0 : Fin 3))
        have hlist : List.ofFn (fun _ : Fin L => (0 : Fin 3)) = List.replicate (2 * (L / 2)) (0 : Fin 3) := by
          rw [List.ofFn_const, show 2 * (L / 2) = L by omega]
        simp only [ψ, hlist, hpow0, Pi.zero_apply] at hv
        have htr : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
          simp [Matrix.trace_one]
        rw [htr] at hv; norm_num at hv
      · have hL3 : 3 ≤ L := by omega
        let sOdd : Fin L → Fin 3 := fun i =>
          if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 0
        have hv := congr_fun h0 sOdd
        have hlist : List.ofFn sOdd = (0 : Fin 3) :: 1 :: 2 :: List.replicate (2 * ((L - 3) / 2)) 0 := by
          apply List.ext_getElem
          · simp; omega
          · intro n hn1 hn2
            simp only [List.getElem_ofFn, sOdd]
            rcases n with _ | _ | _ | n'
            · rfl
            · rfl
            · rfl
            · simp
        have hprod3 : pauliMat3 0 * (pauliMat3 1 * pauliMat3 2) = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [pauliMat3]
        simp only [ψ, hlist, matProd, List.map_cons, List.prod_cons, Pi.zero_apply] at hv
        have htail : (List.map pauliMat3 (List.replicate (2 * ((L - 3) / 2)) (0 : Fin 3))).prod = 1 :=
          hpow0 ((L - 3) / 2)
        rw [htail, Matrix.mul_one, hprod3, Matrix.trace_smul] at hv
        have htr : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
          simp [Matrix.trace_one]
        rw [htr, smul_eq_mul] at hv
        exact mul_ne_zero Complex.I_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hv
    refine ⟨ψ, hψ_ne, fun i => ?_⟩
    let j : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne : i ≠ j := by
      intro e; have hv := congr_arg Fin.val e; dsimp [j] at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
    -- Split `List.ofFn (setTwoQ t i j a b)` around the adjacent pair `(i, j)` and use cyclicity of trace!
    by_cases hlt : i.val + 1 < L
    · have hj_eq : j = ⟨i.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      let pref : List (Fin 3) := (List.ofFn t).take i.val
      let suff : List (Fin 3) := (List.ofFn t).drop (i.val + 2)
      have hlen_pref : pref.length = i.val := by
        simp only [pref, List.length_take, List.length_ofFn]; omega
      have hlen_ab : ∀ a b : Fin 3, (pref ++ [a, b]).length = i.val + 2 := fun a b => by
        simp only [List.length_append, List.length_cons, List.length_nil, hlen_pref]
      have hslice_eq : sliceQ ψ i j t =
          fun p : Fin 3 × Fin 3 => Matrix.trace (matProd pref * pauliMat3 p.1 * pauliMat3 p.2 * matProd suff) := by
        ext ⟨a, b⟩
        have hlist : List.ofFn (setTwoQ t i j a b) = pref ++ [a, b] ++ suff := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, List.length_append, hlen_ab, suff, List.length_drop]; omega
          · intro n hn1 hn2
            rw [List.length_ofFn] at hn1
            simp only [List.getElem_ofFn, setTwoQ]
            by_cases h1 : n < i.val
            · have hne1 : (⟨n, hn1⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
              have hne2 : (⟨n, hn1⟩ : Fin L) ≠ j := fun e => by
                rw [hj_eq] at e; have := congr_arg Fin.val e; dsimp at this; omega
              rw [List.getElem_append_left (by rw [hlen_ab]; omega : n < (pref ++ [a, b]).length),
                  List.getElem_append_left (by omega : n < pref.length)]
              simp only [hne1, hne2, ↓reduceIte, pref, List.getElem_take, List.getElem_ofFn]
            · by_cases h2 : n = i.val
              · have hi_eq : (⟨n, hn1⟩ : Fin L) = i := Fin.ext h2
                rw [List.getElem_append_left (by rw [hlen_ab]; omega : n < (pref ++ [a, b]).length),
                    List.getElem_append_right (by omega : pref.length ≤ n)]
                simp only [hi_eq, ↓reduceIte, hlen_pref, show n - i.val = 0 by omega, List.getElem_cons_zero]
              · by_cases h3 : n = i.val + 1
                · have hj_eq' : (⟨n, hn1⟩ : Fin L) = j := Fin.ext (by rw [hj_eq]; exact h3)
                  rw [List.getElem_append_left (by rw [hlen_ab]; omega : n < (pref ++ [a, b]).length),
                      List.getElem_append_right (by omega : pref.length ≤ n)]
                  simp only [hj_eq', hne.symm, ↓reduceIte, hlen_pref, show n - i.val = 1 by omega,
                    List.getElem_cons_succ, List.getElem_cons_zero]
                · have hne1 : (⟨n, hn1⟩ : Fin L) ≠ i := fun e => h2 (congr_arg Fin.val e)
                  have hne2 : (⟨n, hn1⟩ : Fin L) ≠ j := fun e => h3 (by rw [hj_eq] at e; exact congr_arg Fin.val e)
                  rw [List.getElem_append_right (by rw [hlen_ab]; omega : (pref ++ [a, b]).length ≤ n)]
                  simp only [hne1, hne2, ↓reduceIte, hlen_ab, suff, List.getElem_drop, List.getElem_ofFn]
                  congr 1; apply Fin.ext; dsimp; omega
        simp only [sliceQ, ψ, hlist, matProd, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
      rw [hslice_eq]; exact hsub (htrace_mem (matProd pref) (matProd suff))
    · -- Wrap-around bond: `i = L - 1, j = 0`, use `trace (σ_b * M * σ_a) = trace (M * σ_a * σ_b)`!
      have hi_eq : i = ⟨L - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp [j]; rw [show i.val + 1 = L by have := i.isLt; omega, Nat.mod_self])
      let mid : List (Fin 3) := ((List.ofFn t).drop 1).take (L - 2)
      have hlen_mid : mid.length = L - 2 := by
        simp only [mid, List.length_take, List.length_drop, List.length_ofFn]; omega
      have hlen_bmid : ∀ b : Fin 3, ([b] ++ mid).length = L - 1 := fun b => by
        simp only [List.length_append, List.length_cons, List.length_nil, hlen_mid]; omega
      have hslice_eq : sliceQ ψ i j t =
          fun p : Fin 3 × Fin 3 => Matrix.trace (matProd mid * pauliMat3 p.1 * pauliMat3 p.2 * 1) := by
        ext ⟨a, b⟩
        have hlist : List.ofFn (setTwoQ t i j a b) = [b] ++ mid ++ [a] := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, List.length_append, hlen_bmid, List.length_cons, List.length_nil]; omega
          · intro n hn1 hn2
            rw [List.length_ofFn] at hn1
            simp only [List.getElem_ofFn, setTwoQ]
            by_cases h0 : n = 0
            · have hj' : (⟨n, hn1⟩ : Fin L) = j := Fin.ext (by rw [hj_eq]; exact h0)
              rw [List.getElem_append_left (by rw [hlen_bmid]; omega : n < ([b] ++ mid).length),
                  List.getElem_append_left (by simp; omega : n < ([b] : List (Fin 3)).length)]
              simp only [hj', hne.symm, ↓reduceIte]
              simp only [h0, List.getElem_cons_zero]
            · by_cases hlast : n = L - 1
              · have hi' : (⟨n, hn1⟩ : Fin L) = i := Fin.ext (by rw [hi_eq]; exact hlast)
                rw [List.getElem_append_right (by rw [hlen_bmid]; omega : ([b] ++ mid).length ≤ n)]
                simp only [hi', ↓reduceIte, hlen_bmid, show n - (L - 1) = 0 by omega, List.getElem_cons_zero]
              · have hne1 : (⟨n, hn1⟩ : Fin L) ≠ i := fun e => hlast (by rw [hi_eq] at e; exact congr_arg Fin.val e)
                have hne2 : (⟨n, hn1⟩ : Fin L) ≠ j := fun e => h0 (by rw [hj_eq] at e; exact congr_arg Fin.val e)
                rw [List.getElem_append_left (by rw [hlen_bmid]; omega : n < ([b] ++ mid).length),
                    List.getElem_append_right (by simp; omega : ([b] : List (Fin 3)).length ≤ n)]
                simp only [hne1, hne2, ↓reduceIte, List.length_cons, List.length_nil, zero_add,
                  mid, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
                congr 1; apply Fin.ext; dsimp; omega
        simp only [sliceQ, ψ, hlist, matProd, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
        rw [Matrix.mul_assoc (pauliMat3 b), Matrix.trace_mul_comm]
      rw [hslice_eq]; exact hsub (htrace_mem (matProd mid) 1)
  refine ⟨fun L => ?_, hper⟩
  by_cases hL2 : 2 ≤ L
  · rcases hper L hL2 with ⟨ψ, hψ_ne, hψ⟩
    refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
    have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    simpa [hmod] using hψ i
  · refine ⟨fun _ => 1, fun h0 => by have := congr_fun h0 (fun _ => 0); simp at this, fun i hi => by omega⟩

/-- **Exact Characterization of `akltOp3`**: PSD, `SU(2)`-invariant (`opKerQ = V_0 ⊕ V_1`),
    spatial-reflection-symmetric, `rank = 5`, `dim K = 4`, and FF on ALL open & periodic 1D chains! -/
theorem akltOp3_properties :
    akltOp3.PosSemidef ∧
    IsRefSymOpQ akltOp3 ∧
    opKerQ akltOp3 = su2V0 ⊔ su2V1 ∧
    IsSU2Spin1Op akltOp3 ∧
    (∀ L : ℕ, IsFF1DOpenQ akltOp3 L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ akltOp3 L) := by
  have hker_iff : ∀ w : TwoQudit 3, w ∈ opKerQ akltOp3 ↔
      w (0, 0) = w (1, 1) ∧ w (1, 1) = w (2, 2) ∧
      w (0, 1) + w (1, 0) = 0 ∧ w (0, 2) + w (2, 0) = 0 ∧ w (1, 2) + w (2, 1) = 0 := by
    intro w; rw [akltOp3, mem_opKerQ_sumRankOneOpQ_iff]; constructor
    · intro hall; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h0 := hall 0; simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3, Pi.star_apply] at h0
        norm_num at h0; linear_combination h0
      · have h1 := hall 1; simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3, Pi.star_apply] at h1
        norm_num at h1; linear_combination h1
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3] using hall 2
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3] using hall 3
      · simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3] using hall 4
    · rintro ⟨h0, h1, h2, h3, h4⟩ k; fin_cases k
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3, Pi.star_apply]
        norm_num; linear_combination h0
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3, Pi.star_apply]
        norm_num; linear_combination h1
      · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3]; linear_combination h2
      · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3]; linear_combination h3
      · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, akltRel3]; linear_combination h4
  have hker_eq : opKerQ akltOp3 = su2V0 ⊔ su2V1 := by
    ext w; rw [hker_iff]; constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      let w0 : TwoQudit 3 := w (0, 0) • (fun p : Fin 3 × Fin 3 => if p.1 = p.2 then (1 : ℂ) else 0)
      let w1 : TwoQudit 3 := w - w0
      have hw0 : w0 ∈ su2V0 := su2V0.smul_mem _ (Submodule.subset_span rfl)
      have hw1 : w1 ∈ su2V1 := fun a b => by
        fin_cases a <;> fin_cases b <;> simp [w1, w0, h0, h1] <;>
          first | linear_combination h2 | linear_combination h3 | linear_combination h4
      have heq : w = w0 + w1 := by ext p; simp [w1]
      rw [heq]; exact Submodule.add_mem_sup hw0 hw1
    · intro hw
      rcases Submodule.mem_sup.mp hw with ⟨w0, hw0, w1, hw1, rfl⟩
      rw [su2V0, Submodule.mem_span_singleton] at hw0; rcases hw0 with ⟨c, rfl⟩
      have h00 : w1 (0, 0) = 0 := by have := hw1 0 0; linear_combination this / 2
      have h11 : w1 (1, 1) = 0 := by have := hw1 1 1; linear_combination this / 2
      have h22 : w1 (2, 2) = 0 := by have := hw1 2 2; linear_combination this / 2
      refine ⟨by simp [h00, h11], by simp [h11, h22], by simp [hw1 0 1], by simp [hw1 0 2], by simp [hw1 1 2]⟩
  have hff := aklt_pauli_ti_mps_ff (h := akltOp3) hker_eq.symm.le
  refine ⟨posSemidef_sumRankOneOpQ akltRel3, ?_, hker_eq, ⟨true, true, false, by simp [hker_eq]⟩, hff.1, hff.2⟩
  intro w hw; rw [hker_iff] at hw ⊢
  exact ⟨hw.1, hw.2.1, by linear_combination hw.2.2.1, by linear_combination hw.2.2.2.1,
    by linear_combination hw.2.2.2.2⟩

/-- **Complete Exact `SU(2)`-Invariant Spin-1 (`d = 3`) 1D Open Cutoff `= 4`**:
    Across ALL `2³ = 8` Clebsch–Gordan combinations of `{V_0, V_1, V_2}`:
    - If `V_2 ⊆ ker h`: exact product ground state `|u⟩^{⊗ L}` with `u = (1, i, 0)` (all `L`)!
    - If `ker h = V_0 ⊕ V_1` (Spin-1 AKLT): exact bond-dim-2 Pauli TI-MPS (all `L` open & periodic)!
    - If `ker h = V_1 = Λ²(ℂ³)`: fermionic Slater state at `L = 3`, frustrated at `L = 4`!
    - If `ker h = V_0` or `⊥`: frustrated at `L ≤ 3`!
    Hence the exact `SU(2)`-invariant spin-1 1D open cutoff is **`4`**! -/
theorem su2_spin1_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, IsSU2Spin1Op h → IsFF1DOpenQ h 4 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ IsSU2Spin1Op h ∧ IsFF1DOpenQ h 3 ∧ ¬ IsFF1DOpenQ h 4) := by
  constructor
  · intro h ⟨b0, b1, b2, hker⟩ h4
    cases b2
    · -- `b2 = false`: dispatch on `(b0, b1)`!
      cases b0 <;> cases b1
      · -- `opKerQ h = ⊥`
        exfalso
        have hbot : opKerQ h = ⊥ := by simpa using hker
        have h2 : IsFF1DOpenQ h 2 := isFF1DOpenQ_mono (by decide : 2 ≤ 4) h4
        rw [isFF1DOpenQ_iff_finrank_pos, finrank_groundSpace1DOpenQ_two_eq_opKerQ, hbot, finrank_bot] at h2
        omega
      · -- `opKerQ h = su2V1` (`IsAntisymOpQ h`) → frustrated at `L = 4`!
        exfalso
        have hanti : IsAntisymOpQ h := fun v hv => by simp only [hker, Bool.false_eq_true, ↓reduceIte, bot_sup_eq, sup_bot_eq] at hv; exact hv
        exact antisym_1d_open_cutoff_upper h hanti h4
      · -- `opKerQ h = su2V0` (`dim K = 1`, `I_3` is not rank-1) → frustrated at `L = 3`!
        exfalso
        have h3 : IsFF1DOpenQ h 3 := isFF1DOpenQ_mono (by decide : 3 ≤ 4) h4
        have hker0 : opKerQ h = su2V0 := by simpa using hker
        have hdim1 : Module.finrank ℂ (GroundSpace1DOpenQ h 2) = 1 := by
          rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ, hker0, su2V0]
          exact finrank_span_singleton (fun h0 => by have := congr_fun h0 (0, 0); simp at this)
        obtain ⟨x, hx_ne, hxx⟩ := dim_groundSpace_eq_one_plateau (L := 2) le_rfl h hdim1 h3
        rw [hker0, su2V0, Submodule.mem_span_singleton] at hxx
        rcases hxx with ⟨c, hc⟩
        have h00 : c = x 0 * x 0 := by simpa [tensorVecQ] using congr_fun hc (0, 0)
        have h11 : c = x 1 * x 1 := by simpa [tensorVecQ] using congr_fun hc (1, 1)
        have h22 : c = x 2 * x 2 := by simpa [tensorVecQ] using congr_fun hc (2, 2)
        have h01 : 0 = x 0 * x 1 := by simpa [tensorVecQ] using congr_fun hc (0, 1)
        have h02 : 0 = x 0 * x 2 := by simpa [tensorVecQ] using congr_fun hc (0, 2)
        have h12 : 0 = x 1 * x 2 := by simpa [tensorVecQ] using congr_fun hc (1, 2)
        have hx0 : x 0 = 0 := by
          by_contra hne
          have hx1 : x 1 = 0 := (mul_eq_zero.mp h01.symm).resolve_left hne
          rw [hx1, mul_zero] at h11; rw [h11] at h00; exact hne (mul_self_eq_zero.mp h00.symm)
        have hx1 : x 1 = 0 := by rw [hx0, mul_zero] at h00; rw [h00] at h11; exact mul_self_eq_zero.mp h11.symm
        have hx2 : x 2 = 0 := by rw [hx0, mul_zero] at h00; rw [h00] at h22; exact mul_self_eq_zero.mp h22.symm
        exact hx_ne (by ext i; fin_cases i <;> assumption)
      · -- `opKerQ h = su2V0 ⊔ su2V1` (Spin-1 AKLT) → Pauli TI-MPS!
        have hsub : su2V0 ⊔ su2V1 ≤ opKerQ h := by simp [hker]
        exact (aklt_pauli_ti_mps_ff hsub).1
    · -- `b2 = true`: `su2V2 ≤ opKerQ h`, and `u = ![1, I, 0]` has `u ⊗ u ∈ su2V2`!
      let u : Qudit 3 := ![1, Complex.I, 0]
      have hu_ne : u ≠ 0 := fun h0 => by have := congr_fun h0 0; simp [u] at this
      have huu : tensorVecQ u u ∈ opKerQ h := by
        have hmem2 : tensorVecQ u u ∈ su2V2 :=
          ⟨fun a b => by simp [tensorVecQ, mul_comm], by simp [tensorVecQ, u]⟩
        rw [hker]; simp only [↓reduceIte]; exact (le_sup_right : su2V2 ≤ _) hmem2
      exact isFF1DOpenQ_of_tensorSelf_mem hu_ne huu
  · -- Sharpness witness: `fermionOp 3` (`opKerQ = su2V1`, PSD, `IsSU2Spin1Op`, FF at `3`, frustrated at `4`)!
    have hkerV1 : opKerQ (fermionOp 3) = su2V1 := by
      ext w; exact mem_opKerQ_fermionOp_iff 3 w
    have hsu2 : IsSU2Spin1Op (fermionOp 3) := ⟨false, true, false, by simp [hkerV1]⟩
    refine ⟨fermionOp 3, posSemidef_fermionOp 3, hsu2, ?_,
      antisym_1d_open_cutoff_upper (fermionOp 3) (isAntisymOpQ_fermionOp 3)⟩
    let slater : QState 3 (Fin 3) := fun s =>
      if hbij : Function.Bijective s then ((Equiv.Perm.sign (Equiv.ofBijective s hbij) : ℤ) : ℂ) else 0
    refine ⟨slater, fun h0 => ?_, fun i hi => ?_⟩
    · have hid := congr_fun h0 id
      have hbij : Function.Bijective (id : Fin 3 → Fin 3) := Function.bijective_id
      have heq : Equiv.ofBijective (id : Fin 3 → Fin 3) hbij = Equiv.refl (Fin 3) := by ext x; rfl
      simp only [slater, hbij, ↓reduceDIte, heq, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one,
        Pi.zero_apply] at hid
      exact one_ne_zero hid
    · have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff (fermionOp 3) hne]; intro t
      rw [mem_opKerQ_fermionOp_iff]; intro a b
      simp only [sliceQ, slater]
      let τ := Equiv.swap i ⟨i.val + 1, hi⟩
      have hcomp : setTwoQ t i ⟨i.val + 1, hi⟩ b a = setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ := by
        funext x; simp only [Function.comp_apply, τ, setTwoQ]
        by_cases h1 : x = i
        · subst h1; simp [hne.symm, Equiv.swap_apply_left]
        · by_cases h2 : x = ⟨i.val + 1, hi⟩
          · subst h2; simp [h1, Equiv.swap_apply_right]
          · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hcomp]
      by_cases hbij : Function.Bijective (setTwoQ t i ⟨i.val + 1, hi⟩ a b)
      · have hbij' : Function.Bijective (setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ) := hbij.comp τ.bijective
        simp only [hbij, hbij', ↓reduceDIte]
        have hperm : Equiv.ofBijective _ hbij' = Equiv.ofBijective _ hbij * τ := by ext x; rfl
        rw [hperm, map_mul, Equiv.Perm.sign_swap hne]; simp
      · have hbij' : ¬ Function.Bijective (setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ) := fun h' => by
          apply hbij
          have : setTwoQ t i ⟨i.val + 1, hi⟩ a b = (setTwoQ t i ⟨i.val + 1, hi⟩ a b ∘ τ) ∘ τ := by
            ext x; simp [τ]
          rw [this]; exact h'.comp τ.bijective
        simp only [hbij, hbij', ↓reduceDIte, neg_zero]

end SU2Spin1AndAKLT

end PU2
