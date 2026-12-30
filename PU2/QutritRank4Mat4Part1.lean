module

public import PU2.QutritRank4TheoryPart2

@[expose] public section


/-!
# General Two-Qutrit Rank-4 Theory — `M_4(ℂ)` Trichotomy Engine (Part 1: Base, Case I, Case IIa)

Pure complex linear algebra engine establishing Case I (rank-1 member present) and Case IIa
(rank-2 pair with `Xv * Xu = 0` and `im Xu ∩ ker Xu = ⊥`) for `3`-dimensional subspaces
`V ≤ M_4(ℂ)` with `dim (V · V) ≤ 4`. Imported by `PU2.QutritRank4TheoryPart3`.
-/

namespace PU2

open scoped BigOperators Matrix
open Matrix

/-!
## Part 3 (P2-C): Complete `g_3 = 7, g_4(h^!) = 4` `M_4(ℂ)` Trichotomy & Duality Bridge

Every general two-qutrit `rank = 4` (`dim K = 5`) interaction `h` with
`dim G_3(h) = 7`, `¬ LeftSing3 (koszulDualOp h)`, and `dim G_4(koszulDualOp h) = 4`
maps via the direct `G_4(h^!)` transfer-operator duality bridge to a `3`-dimensional
subspace `V ≤ M_4(ℂ)` with `dim(V · V) ≤ 4` containing nonzero `Xu, Xv ∈ V` with `Xv * Xu = 0`.
Our complete `M_4(ℂ)` classification (`mat4_dim3_vv_le4_trichotomy`) proves that EITHER:
1. `∃ A B ∈ V, A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0` (yielding a period-2 product state
   for `h`, hence universal 1D open and even 1D periodic FF), OR
2. `V` lies in the exact conjugation-invariant `ω`-Koszul orbit (`opKerQ (localBasisOp3 h E) =
   opKerQ hOmegaKoszul`), which is 1D open FF for ALL `L` and 1D periodic FF for ALL `L ≥ 2`
   via the bond-dim-2 `ω`-TI-MPS from Part 1!
-/

section BranchKoszulG4Four

/-- Product span `V · V := span { A * B | A, B ∈ V } ≤ M_n(ℂ)`. -/
def prodSubspace {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ { M | ∃ A ∈ V, ∃ B ∈ V, M = A * B }

lemma mul_mem_prodSubspace {n : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ V) (hB : B ∈ V) :
    A * B ∈ prodSubspace V :=
  Submodule.subset_span ⟨A, hA, B, hB, rfl⟩

/-- The `ω`-Koszul orbit predicate on a `3`-dimensional subspace `V ≤ M_4(ℂ)` (conjugation-invariant!). -/
def IsOmegaKoszulSpace (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) : Prop :=
  ∃ U₀ U₁ U₂ : Matrix (Fin 4) (Fin 4) ℂ,
    U₀ ∈ V ∧ U₁ ∈ V ∧ U₂ ∈ V ∧
    LinearIndependent ℂ ![U₀, U₁, U₂] ∧
    LinearIndependent ℂ ![U₀ * U₀, U₀ * U₁, U₂ * U₀, U₁ * U₂] ∧
    U₁ * U₀ = 0 ∧ U₀ * U₂ = 0 ∧
    U₁ * U₁ = U₀ * U₁ ∧
    U₂ * U₁ = U₀ * U₁ + U₂ * U₀ ∧
    U₂ * U₂ = U₂ * U₀

/-- Period-2 or `ω`-Koszul target conclusion for `V ≤ M_4(ℂ)`. -/
def Mat4Goal (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) : Prop :=
  (∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0) ∨
  IsOmegaKoszulSpace V

/-- Conjugation `M ↦ P * M * P⁻¹` as a linear equivalence on `M_n(ℂ)`. -/
noncomputable def conjEquiv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun M := P * M * P⁻¹
  invFun M := P⁻¹ * M * P
  left_inv M := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  right_inv M := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma conjEquiv_mul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjEquiv P hP (A * B) = conjEquiv P hP A * conjEquiv P hP B := by
  simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  calc P * (A * B) * P⁻¹
      = P * A * (1 * B) * P⁻¹ := by simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = P * A * ((P⁻¹ * P) * B) * P⁻¹ := by rw [Matrix.nonsing_inv_mul _ hP]
    _ = (P * A * P⁻¹) * (P * B * P⁻¹) := by simp only [Matrix.mul_assoc]

lemma mat_mul_left_injective {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) (h : P * A = P * B) : A = B := by
  have h1 := congr_arg (P⁻¹ * ·) h
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul] using h1

lemma mat_mul_right_injective {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) (h : A * P = B * P) : A = B := by
  have h1 := congr_arg (· * P⁻¹) h
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one] using h1

lemma mat_inv_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

lemma mat_mulVec_injective {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det) :
    Function.Injective P.mulVecLin := fun x y h => by
  have h1 : P⁻¹ *ᵥ (P *ᵥ x) = P⁻¹ *ᵥ (P *ᵥ y) := congr_arg (P⁻¹ *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec] using h1

lemma finrank_range_conjEquiv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.range (conjEquiv P hP X).mulVecLin) =
      Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  have heq : LinearMap.range (conjEquiv P hP X).mulVecLin =
      (LinearMap.range X.mulVecLin).map P.mulVecLin := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨X *ᵥ (P⁻¹ *ᵥ x), ⟨P⁻¹ *ᵥ x, rfl⟩, ?_⟩
      change P *ᵥ (X *ᵥ (P⁻¹ *ᵥ x)) = (P * X * P⁻¹) *ᵥ x
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨P *ᵥ x, ?_⟩
      change (P * X * P⁻¹) *ᵥ (P *ᵥ x) = P *ᵥ (X *ᵥ x)
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
  rw [heq, (Submodule.equivMapOfInjective P.mulVecLin (mat_mulVec_injective hP) (LinearMap.range X.mulVecLin)).finrank_eq]

lemma mat_smul_mulVec {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma prodSubspace_map_conjEquiv {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det) :
    prodSubspace (V.map (conjEquiv P hP).toLinearMap) =
      (prodSubspace V).map (conjEquiv P hP).toLinearMap := by
  apply le_antisymm
  · rw [prodSubspace, Submodule.span_le]
    rintro M ⟨A', ⟨A, hA, rfl⟩, B', ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨A * B, mul_mem_prodSubspace hA hB, conjEquiv_mul P hP A B⟩
  · rintro _ ⟨M, hM, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      change conjEquiv P hP (A * B) ∈ prodSubspace _
      rw [conjEquiv_mul P hP A B]
      exact mul_mem_prodSubspace ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact (prodSubspace _).add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact (prodSubspace _).smul_mem c hx

lemma mat4Goal_of_conj (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : IsUnit P.det)
    (hG : Mat4Goal (V.map (conjEquiv P hP).toLinearMap)) : Mat4Goal V := by
  rcases hG with ⟨A', B', ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, hAne, hBne, hAB, hBA⟩ |
      ⟨U0', U1', U2', ⟨U0, hU0, rfl⟩, ⟨U1, hU1, rfl⟩, ⟨U2, hU2, rfl⟩, hli3, hli4,
        h10, h02, h11, h21, h22⟩
  · left
    have hmul : ∀ X Y : Matrix (Fin 4) (Fin 4) ℂ,
        conjEquiv P hP X * conjEquiv P hP Y = 0 → X * Y = 0 := fun X Y h =>
      (conjEquiv P hP).injective (by rw [conjEquiv_mul, map_zero]; exact h)
    exact ⟨A, B, hA, hB, fun h => hAne (by simp [h]), fun h => hBne (by simp [h]),
      hmul A B hAB, hmul B A hBA⟩
  · right
    have hinj := (conjEquiv P hP).injective
    have hmul := conjEquiv_mul P hP
    refine ⟨U0, U1, U2, hU0, hU1, hU2, ?_, ?_,
      hinj (by rw [hmul, map_zero]; exact h10),
      hinj (by rw [hmul, map_zero]; exact h02),
      hinj (by rw [hmul, hmul]; exact h11),
      hinj (by rw [hmul, map_add, hmul, hmul]; exact h21),
      hinj (by rw [hmul, hmul]; exact h22)⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.mp hli3 c (by
        have h1 := congr_arg (conjEquiv P hP) hc
        simpa [Fin.sum_univ_three, map_add, map_smul] using h1)
    · rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.mp hli4 c (by
        have h1 := congr_arg (conjEquiv P hP) hc
        simpa [Fin.sum_univ_four, map_add, map_smul, hmul] using h1)

/-- Transpose as a linear equivalence on `M_n(ℂ)`. -/
def transposeEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv _ := Matrix.transpose_transpose _
  right_inv _ := Matrix.transpose_transpose _
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

lemma prodSubspace_map_transpose {n : ℕ}
    (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    prodSubspace (V.map (transposeEquiv n).toLinearMap) =
      (prodSubspace V).map (transposeEquiv n).toLinearMap := by
  apply le_antisymm
  · rw [prodSubspace, Submodule.span_le]
    rintro M ⟨A', ⟨A, hA, rfl⟩, B', ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨B * A, mul_mem_prodSubspace hB hA, Matrix.transpose_mul B A⟩
  · rintro _ ⟨M, hM, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      change (A * B)ᵀ ∈ prodSubspace _
      rw [Matrix.transpose_mul]
      exact mul_mem_prodSubspace ⟨B, hB, rfl⟩ ⟨A, hA, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact (prodSubspace _).add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact (prodSubspace _).smul_mem c hx

/-- Rank-1 outer product `u ⊗ vᵀ` as an `n × n` matrix `(i, j) ↦ u i * v j`. -/
def outerMat {n : ℕ} (u v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => u i * v j

private lemma outerMat_mul_outerMat {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ℂ) :
    outerMat u₁ v₁ * outerMat u₂ v₂ = (v₁ ⬝ᵥ u₂) • outerMat u₁ v₂ := by
  ext i j; simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma mat_mul_outerMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    M * outerMat u v = outerMat (M *ᵥ u) v := by
  ext i j; simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma outerMat_mul_mat {n : ℕ} (u v : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    outerMat u v * M = outerMat u (Mᵀ *ᵥ v) := by
  ext i j; simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma outerMat_eq_zero_iff {n : ℕ} (u v : Fin n → ℂ) :
    outerMat u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h; by_contra hne; push Not at hne
    have hu : ∃ i, u i ≠ 0 := by by_contra h0; push Not at h0; exact hne.1 (funext h0)
    have hv : ∃ j, v j ≠ 0 := by by_contra h0; push Not at h0; exact hne.2 (funext h0)
    rcases hu with ⟨i, hi⟩; rcases hv with ⟨j, hj⟩
    have hij : u i * v j = 0 := congr_fun (congr_fun h i) j
    exact mul_ne_zero hi hj hij
  · rintro (rfl | rfl) <;> ext i j <;> simp [outerMat]

/-- Every `n × n` matrix `M` with `dim range M.mulVecLin = 1` is an outer product `outerMat u v` (`u, v ≠ 0`). -/
private lemma exists_outerMat_of_rank_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (h1 : Module.finrank ℂ (LinearMap.range M.mulVecLin) = 1) :
    ∃ u v : Fin n → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ M = outerMat u v := by
  have hpos : 0 < Module.finrank ℂ (LinearMap.range M.mulVecLin) := by omega
  have hne_bot : LinearMap.range M.mulVecLin ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; omega
  obtain ⟨u, hu_rg, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hrg_eq : LinearMap.range M.mulVecLin = Submodule.span ℂ {u} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_rg)) ?_).symm
    rw [finrank_span_singleton hu_ne, h1]
  have hcol : ∀ j : Fin n, ∃ c : ℂ, (fun i => M i j) = c • u := fun j => by
    have hm : (fun i => M i j) ∈ Submodule.span ℂ {u} := by
      rw [← hrg_eq]; refine ⟨Pi.single j 1, ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  choose v hv using hcol
  have hM : M = outerMat u v := by
    ext i j; have hij := congr_fun (hv j) i
    simp only [outerMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hij ⊢
    rw [hij, mul_comm]
  have hv_ne : v ≠ 0 := fun hv0 => by
    have hM0 : M = 0 := by rw [hM, hv0]; exact (outerMat_eq_zero_iff u 0).mpr (Or.inr rfl)
    rcases hu_rg with ⟨x, hx⟩; rw [hM0] at hx; simp at hx; exact hu_ne hx.symm
  exact ⟨u, v, hu_ne, hv_ne, hM⟩

/-- Every `2 × 2` matrix with `det M = 0` and `M ≠ 0` has rank 1 (`∃ u v ≠ 0, M = outerMat u v`). -/
lemma exists_outerMat_of_det_zero_mat2 (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M ≠ 0) (hdet : M.det = 0) :
    ∃ u v : Fin 2 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ M = outerMat u v := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : M 0 0 ≠ 0
  · refine ⟨![M 0 0, M 1 0], ![1, M 0 1 / M 0 0],
      fun h => h00 (by simpa using congr_fun h 0),
      fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [outerMat]
    · field_simp [h00]
    · field_simp [h00]; linear_combination hdet
  · push Not at h00
    by_cases h10 : M 1 0 ≠ 0
    · have h01 : M 0 1 = 0 := (mul_eq_zero.mp (by rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet)).resolve_right h10
      refine ⟨![0, 1], ![M 1 0, M 1 1],
        fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 1),
        fun h => h10 (by simpa using congr_fun h 0), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [outerMat, h00, h01]
    · push Not at h10
      refine ⟨![M 0 1, M 1 1], ![0, 1], fun h => hM (by
          ext i j; fin_cases i <;> fin_cases j
          · exact h00
          · exact congr_fun h 0
          · exact h10
          · exact congr_fun h 1),
        fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [outerMat, h00, h10]

/-- Every 2-dimensional subspace `U ≤ M_2(ℂ)` contains a nonzero singular matrix (`det = 0`). -/
lemma exists_det_zero_of_finrank_two_mat2 (U : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hdim : Module.finrank ℂ U = 2) :
    ∃ M ∈ U, M ≠ 0 ∧ M.det = 0 := by
  let b : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hdim
  let A := (b 0).val; let B := (b 1).val
  obtain ⟨s, t, hst, hq⟩ := exists_quad_root_c2
    (A 0 0 * A 1 1 - A 0 1 * A 1 0)
    (A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0)
    (B 0 0 * B 1 1 - B 0 1 * B 1 0)
  refine ⟨s • A + t • B, U.add_mem (U.smul_mem _ (b 0).2) (U.smul_mem _ (b 1).2), ?_, ?_⟩
  · intro h0
    have hdep : s • b 0 + t • b 1 = 0 := Subtype.ext h0
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent ![s, t] (by simpa [Fin.sum_univ_two] using hdep)
    rcases hst with hs | ht
    · exact hs (hli 0)
    · exact ht (hli 1)
  · rw [Matrix.det_fin_two]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hq

/-- Key `M_2(ℂ)` Lemma: Every 2-dimensional subspace `U ≤ M_2(ℂ)` satisfies `2 ≤ dim (U · U)`. -/
lemma mat2_dim2_vv_ge2 (U : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hdim : Module.finrank ℂ U = 2) :
    2 ≤ Module.finrank ℂ (prodSubspace U) := by
  by_contra hlt; push Not at hlt
  have hle1 : Module.finrank ℂ (prodSubspace U) ≤ 1 := by omega
  obtain ⟨D1, hD1, hD1_ne, hD1_det⟩ := exists_det_zero_of_finrank_two_mat2 U hdim
  obtain ⟨u, v, hu, hv, hD1_eq⟩ := exists_outerMat_of_det_zero_mat2 D1 hD1_ne hD1_det
  -- Pick `D2 ∈ U \ span{D1}`!
  obtain ⟨D2, hD2, hD2_not⟩ : ∃ D2 ∈ U, D2 ∉ Submodule.span ℂ {D1} := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show U ≤ Submodule.span ℂ {D1} from hall)
    rw [finrank_span_singleton hD1_ne, hdim] at this; omega
  -- Conjugate `D1 = outerMat u v` to either `![![0, 1], ![0, 0]]` (if `v ⬝ᵥ u = 0`) or `![![1, 0], ![0, 0]]`!
  -- Actually even simpler: work directly with `D1 = outerMat u v`!
  -- Pick `w` linearly independent from `u` (if `v ⬝ᵥ u = 0`, pick `w` with `v ⬝ᵥ w = 1`; else pick `w` with `v ⬝ᵥ w = 0`, `w ≠ 0`)!
  by_cases htr : v ⬝ᵥ u = 0
  · -- `D1^2 = 0`: pick `w` with `v ⬝ᵥ w = 1`!
    obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℂ, v ⬝ᵥ w = 1 := by
      by_cases hv0 : v 0 ≠ 0
      · exact ⟨![(v 0)⁻¹, 0], by simp [dotProduct, Fin.sum_univ_two, mul_inv_cancel₀ hv0]⟩
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext k; fin_cases k; exact hv0; exact h1)
        exact ⟨![0, (v 1)⁻¹], by simp [dotProduct, Fin.sum_univ_two, hv0, mul_inv_cancel₀ hv1]⟩
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (![u, w] j) i
    have hP : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      -- `v ⬝ᵥ u = 0, v ⬝ᵥ w = 1` implies `u, w` are linearly independent, so `P.det ≠ 0`!
      have hdet : u 0 * w 1 - u 1 * w 0 = 0 := by
        simp only [P, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linear_combination h0
      have hv1 : v 0 * w 0 + v 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hw
      have hvu : v 0 * u 0 + v 1 * u 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using htr
      have hu0 : u 0 = 0 := by linear_combination -u 0 * hv1 + w 0 * hvu + v 1 * hdet
      have hu1 : u 1 = 0 := by linear_combination -u 1 * hv1 + w 1 * hvu - v 0 * hdet
      exact hu (by ext k; fin_cases k; exact hu0; exact hu1)
    have hPinv : IsUnit P⁻¹.det := by
      rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
    let e := conjEquiv P⁻¹ hPinv
    let U' := U.map e.toLinearMap
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
    have hD1' : e D1 = A0 := by
      apply mat_mul_left_injective hP
      change P * (P⁻¹ * D1 * P⁻¹⁻¹) = P * A0
      rw [Matrix.nonsing_inv_nonsing_inv P hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv P hP, Matrix.one_mul, hD1_eq, outerMat_mul_mat]
      have htr' : v 0 * u 0 + v 1 * u 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using htr
      have hw' : v 0 * w 0 + v 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hw
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [outerMat, P, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · exact Or.inr (by linear_combination htr')
      · linear_combination u 0 * hw'
      · exact Or.inr (by linear_combination htr')
      · linear_combination u 1 * hw'
    have hdim_p : Module.finrank ℂ (prodSubspace U') ≤ 1 := by
      rw [show U' = U.map e.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]
      exact hle1
    have hA0 : A0 ∈ U' := ⟨D1, hD1, hD1'⟩
    let B0 : Matrix (Fin 2) (Fin 2) ℂ := e D2 - (e D2 0 1) • A0
    have hB0 : B0 ∈ U' := U'.sub_mem ⟨D2, hD2, rfl⟩ (U'.smul_mem _ hA0)
    have hB0_ne : B0 ≠ 0 := fun h0 => hD2_not (by
      rw [Submodule.mem_span_singleton]
      refine ⟨e D2 0 1, e.injective ?_⟩
      rw [map_smul, hD1']; exact (sub_eq_zero.mp h0).symm)
    let a := B0 0 0; let c := B0 1 0; let d := B0 1 1
    have hB0_eq : B0 = ![![a, 0], ![c, d]] := by
      ext i j; fin_cases i <;> fin_cases j
      · rfl
      · change e D2 0 1 - e D2 0 1 * 1 = 0; ring
      · rfl
      · rfl
    have hAB : A0 * B0 ∈ prodSubspace U' := mul_mem_prodSubspace hA0 hB0
    have hBA : B0 * A0 ∈ prodSubspace U' := mul_mem_prodSubspace hB0 hA0
    have hBB : B0 * B0 ∈ prodSubspace U' := mul_mem_prodSubspace hB0 hB0
    have hAB_eq : A0 * B0 = ![![c, d], ![0, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hB0_eq]; fin_cases i <;> fin_cases j <;> simp [A0]
    have hBA_eq : B0 * A0 = ![![0, a], ![0, c]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hB0_eq]; fin_cases i <;> fin_cases j <;> simp [A0]
    have hBB_eq : B0 * B0 = ![![a * a, 0], ![c * a + d * c, d * d]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hB0_eq]; fin_cases i <;> fin_cases j <;> simp
    have hdep2 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X ∈ prodSubspace U' → Y ∈ prodSubspace U' →
        ∀ i₁ j₁ i₂ j₂ : Fin 2, X i₁ j₁ * Y i₂ j₂ - X i₂ j₂ * Y i₁ j₁ = 0 := by
      intro X Y hX hY i₁ j₁ i₂ j₂
      by_cases hX0 : X = 0
      · simp [hX0]
      · have hsp : prodSubspace U' = Submodule.span ℂ {X} :=
          (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hX))
            (by rw [finrank_span_singleton hX0]; have := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hX)); rw [finrank_span_singleton hX0] at this; omega)).symm
        rw [hsp, Submodule.mem_span_singleton] at hY; rcases hY with ⟨α, rfl⟩
        simp; ring
    have hc : c = 0 := by
      have h1 := hdep2 (A0 * B0) (B0 * A0) hAB hBA 0 0 1 1
      rw [hAB_eq, hBA_eq] at h1; simp at h1; exact h1
    have ha : a = 0 := by
      have h1 := hdep2 (B0 * A0) (B0 * B0) hBA hBB 0 1 0 0
      rw [hBA_eq, hBB_eq] at h1; simp at h1; exact h1
    have hd : d = 0 := by
      have h1 := hdep2 (A0 * B0) (B0 * B0) hAB hBB 0 1 1 1
      rw [hAB_eq, hBB_eq] at h1; simp at h1; exact h1
    exact hB0_ne (by rw [hB0_eq, ha, hc, hd]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
  · -- `v ⬝ᵥ u ≠ 0`: pick `w ≠ 0` with `v ⬝ᵥ w = 0`, conjugate `D1` to `![![1, 0], ![0, 0]]`!
    let w : Fin 2 → ℂ := ![v 1, -v 0]
    have hw_ne : w ≠ 0 := fun h0 => hv (by
      ext k; fin_cases k
      · have := congr_fun h0 1; simpa [w] using this
      · have := congr_fun h0 0; simpa [w] using this)
    have hvw : v ⬝ᵥ w = 0 := by simp [w, dotProduct, Fin.sum_univ_two]; ring
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (![u, w] j) i
    have hP : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      have hdet : u 0 * w 1 - u 1 * w 0 = 0 := by
        simp only [P, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linear_combination h0
      have hvu : v 0 * u 0 + v 1 * u 1 ≠ 0 := by simpa [dotProduct, Fin.sum_univ_two] using htr
      apply hvu; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet; linear_combination -hdet
    have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
    let e := conjEquiv P⁻¹ hPinv
    let U' := U.map e.toLinearMap
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
    have hD1' : e ((v ⬝ᵥ u)⁻¹ • D1) = A0 := by
      apply mat_mul_left_injective hP
      change P * (P⁻¹ * ((v ⬝ᵥ u)⁻¹ • D1) * P⁻¹⁻¹) = P * A0
      rw [Matrix.nonsing_inv_nonsing_inv P hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv P hP, Matrix.one_mul, Matrix.smul_mul, hD1_eq, outerMat_mul_mat]
      have hPv0 : (Pᵀ *ᵥ v) 0 = v ⬝ᵥ u := by simp [Matrix.mulVec, dotProduct, P, Fin.sum_univ_two, mul_comm]
      have hPv1 : (Pᵀ *ᵥ v) 1 = 0 := by simp [Matrix.mulVec, dotProduct, P, w, Fin.sum_univ_two]; ring
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j
      · change (v ⬝ᵥ u)⁻¹ * (u i * (Pᵀ *ᵥ v) 0) = P i 0 * A0 0 0 + P i 1 * A0 1 0
        rw [hPv0]; simp only [P, A0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
        rw [← mul_assoc, mul_comm (v ⬝ᵥ u)⁻¹, mul_assoc, inv_mul_cancel₀ htr, mul_one]
      · simp [Matrix.smul_apply, outerMat, A0, hPv1]
    have hA0 : A0 ∈ U' := ⟨(v ⬝ᵥ u)⁻¹ • D1, U.smul_mem _ hD1, hD1'⟩
    have hdim_p : Module.finrank ℂ (prodSubspace U') ≤ 1 := by
      rw [show U' = U.map e.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]
      exact hle1
    let B0 : Matrix (Fin 2) (Fin 2) ℂ := e D2 - (e D2 0 0) • A0
    have hB0 : B0 ∈ U' := U'.sub_mem ⟨D2, hD2, rfl⟩ (U'.smul_mem _ hA0)
    have hB0_ne : B0 ≠ 0 := fun h0 => hD2_not (by
      rw [Submodule.mem_span_singleton]
      refine ⟨e D2 0 0 * (v ⬝ᵥ u)⁻¹, e.injective ?_⟩
      rw [mul_smul, map_smul, hD1']; exact (sub_eq_zero.mp h0).symm)
    let b := B0 0 1; let c := B0 1 0; let d := B0 1 1
    have hB0_eq : B0 = ![![0, b], ![c, d]] := by
      ext i j; fin_cases i <;> fin_cases j
      · change e D2 0 0 - e D2 0 0 * 1 = 0; ring
      · rfl
      · rfl
      · rfl
    have hAA : A0 * A0 ∈ prodSubspace U' := mul_mem_prodSubspace hA0 hA0
    have hsp : prodSubspace U' = Submodule.span ℂ {A0} := by
      have hA0sq : A0 * A0 = A0 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [A0]
      rw [hA0sq] at hAA
      have hA0_ne : A0 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [A0] using congr_fun (congr_fun h0 0) 0)
      have hle := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hAA)
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have h1 := Submodule.finrank_mono hle; rw [finrank_span_singleton hA0_ne] at h1 ⊢; omega
    have hAB : A0 * B0 ∈ Submodule.span ℂ {A0} := hsp ▸ mul_mem_prodSubspace hA0 hB0
    have hBA : B0 * A0 ∈ Submodule.span ℂ {A0} := hsp ▸ mul_mem_prodSubspace hB0 hA0
    have hBB : B0 * B0 ∈ Submodule.span ℂ {A0} := hsp ▸ mul_mem_prodSubspace hB0 hB0
    have hAB_eq : A0 * B0 = ![![0, b], ![0, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hB0_eq]; fin_cases i <;> fin_cases j <;> simp [A0]
    have hBA_eq : B0 * A0 = ![![0, 0], ![c, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hB0_eq]; fin_cases i <;> fin_cases j <;> simp [A0]
    have hBB_eq : B0 * B0 = ![![b * c, b * d], ![d * c, c * b + d * d]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hB0_eq]; fin_cases i <;> fin_cases j <;> simp
    rw [Submodule.mem_span_singleton] at hAB hBA hBB
    rcases hAB with ⟨α1, h1⟩; rcases hBA with ⟨α2, h2⟩; rcases hBB with ⟨α3, h3⟩
    have hb : b = 0 := by
      have := congr_fun (congr_fun h1 0) 1; rw [hAB_eq, Matrix.smul_apply] at this; simpa [A0] using this.symm
    have hc : c = 0 := by
      have := congr_fun (congr_fun h2 1) 0; rw [hBA_eq, Matrix.smul_apply] at this; simpa [A0] using this.symm
    have hd : d = 0 := by
      have := congr_fun (congr_fun h3 1) 1; rw [hBB_eq, Matrix.smul_apply] at this; simpa [A0, hb, hc] using this.symm
    exact hB0_ne (by rw [hB0_eq, hb, hc, hd]; ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-! #### `1 + 3` and `2 + 2` Block Constructors for `M_4(ℂ)` -/

/-- `1 + 3` block matrix `[[α, rᵀ], [c, B]]` on `Fin 4`. -/
private def blk13 (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    Fin.cases α (fun i' => c i') i |> fun ci =>
    Fin.cases ci (fun j' => Fin.cases (r j') (fun i' => B i' j') i) j

private lemma blk13_zero_zero (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    blk13 α r c B 0 0 = α := rfl

private lemma blk13_zero_succ (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    blk13 α r c B 0 j.succ = r j := rfl

private lemma blk13_succ_zero (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    blk13 α r c B i.succ 0 = c i := rfl

private lemma blk13_succ_succ (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    blk13 α r c B i.succ j.succ = B i j := rfl

private lemma eq_blk13 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M = blk13 (M 0 0) (fun j => M 0 j.succ) (fun i => M i.succ 0) (Matrix.of fun i j => M i.succ j.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl

private lemma blk13_ext {α₁ α₂ : ℂ} {r₁ r₂ c₁ c₂ : Fin 3 → ℂ} {B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hα : α₁ = α₂) (hr : r₁ = r₂) (hc : c₁ = c₂) (hB : B₁ = B₂) :
    blk13 α₁ r₁ c₁ B₁ = blk13 α₂ r₂ c₂ B₂ := by
  subst hα; subst hr; subst hc; subst hB; rfl

private lemma blk13_add (α₁ α₂ : ℂ) (r₁ r₂ c₁ c₂ : Fin 3 → ℂ) (B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    blk13 α₁ r₁ c₁ B₁ + blk13 α₂ r₂ c₂ B₂ = blk13 (α₁ + α₂) (r₁ + r₂) (c₁ + c₂) (B₁ + B₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl

private lemma blk13_smul (t α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    t • blk13 α r c B = blk13 (t * α) (t • r) (t • c) (t • B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl

private lemma blk13_zero : blk13 0 0 0 0 = (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl

private lemma blk13_mul (α₁ α₂ : ℂ) (r₁ r₂ c₁ c₂ : Fin 3 → ℂ) (B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    blk13 α₁ r₁ c₁ B₁ * blk13 α₂ r₂ c₂ B₂ =
      blk13 (α₁ * α₂ + r₁ ⬝ᵥ c₂) (α₁ • r₂ + B₂ᵀ *ᵥ r₁) (α₂ • c₁ + B₁ *ᵥ c₂)
        (outerMat c₁ r₂ + B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blk13_zero_zero, blk13_zero_succ, blk13_succ_zero, dotProduct]
  · simp [blk13_zero_zero, blk13_zero_succ, blk13_succ_succ, Matrix.mulVec, dotProduct, mul_comm]
  · simp [blk13_zero_zero, blk13_succ_zero, blk13_succ_succ, Matrix.mulVec, dotProduct, mul_comm]
  · simp [blk13_zero_succ, blk13_succ_zero, blk13_succ_succ, outerMat, Matrix.mul_apply]

/-- `2 + 2` block matrix `[[A, B], [C, D]]` on `Fin 4`. -/
def blk22 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then C ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩ else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

lemma blk22_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blk22 A₁ B₁ C₁ D₁ * blk22 A₂ B₂ C₂ D₂ =
      blk22 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk22, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma blk22_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blk22 A₁ B₁ C₁ D₁ + blk22 A₂ B₂ C₂ D₂ = blk22 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk22]

private lemma blk22_smul (t : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    t • blk22 A B C D = blk22 (t • A) (t • B) (t • C) (t • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk22]

lemma blk22_zero : blk22 0 0 0 0 = (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk22]

private lemma blk22_tl (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun i j : Fin 2 => blk22 A B C D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma blk22_br (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun i j : Fin 2 => blk22 A B C D ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma eq_blk22 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M = blk22
      (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
      (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩)
      (Matrix.of fun i j : Fin 2 => M ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩)
      (Matrix.of fun i j : Fin 2 => M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk22]

lemma blk22_eq_iff {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ} :
    blk22 A₁ B₁ C₁ D₁ = blk22 A₂ B₂ C₂ D₂ ↔ A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j)
    · simpa [blk22] using congr_fun (congr_fun h 0) 0
    · simpa [blk22] using congr_fun (congr_fun h 0) 1
    · simpa [blk22] using congr_fun (congr_fun h 1) 0
    · simpa [blk22] using congr_fun (congr_fun h 1) 1
    · simpa [blk22] using congr_fun (congr_fun h 0) 2
    · simpa [blk22] using congr_fun (congr_fun h 0) 3
    · simpa [blk22] using congr_fun (congr_fun h 1) 2
    · simpa [blk22] using congr_fun (congr_fun h 1) 3
    · simpa [blk22] using congr_fun (congr_fun h 2) 0
    · simpa [blk22] using congr_fun (congr_fun h 2) 1
    · simpa [blk22] using congr_fun (congr_fun h 3) 0
    · simpa [blk22] using congr_fun (congr_fun h 3) 1
    · simpa [blk22] using congr_fun (congr_fun h 2) 2
    · simpa [blk22] using congr_fun (congr_fun h 2) 3
    · simpa [blk22] using congr_fun (congr_fun h 3) 2
    · simpa [blk22] using congr_fun (congr_fun h 3) 3
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-! #### Case I: `V` Contains a Nonzero Rank-1 Matrix (`∃ 0 ≠ X ∈ V, rank X = 1`) -/

private lemma blk13_E00_mul (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    blk13 1 0 0 0 * blk13 α r c B = blk13 α r 0 0 := by
  rw [blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]

private lemma blk13_mul_E00 (α : ℂ) (r c : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    blk13 α r c B * blk13 1 0 0 0 = blk13 α 0 c 0 := by
  rw [blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]

/-- Helper: `blk13 1 0 0 0, blk13 0 r 0 BY, blk13 0 0 c BZ` (`r, c ≠ 0`) with `dim(V · V) ≤ 4`
    always yields a nonzero `A ∈ V` with `A * A = 0`. -/
private lemma mat4_case1_11 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (r c : Fin 3 → ℂ) (hr : r ≠ 0) (hc : c ≠ 0)
    (BY BZ : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : blk13 1 0 0 0 ∈ V) (hY : blk13 0 r 0 BY ∈ V) (hZ : blk13 0 0 c BZ ∈ V) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
  let X := blk13 1 0 0 0; let Y := blk13 0 r 0 BY; let Z := blk13 0 0 c BZ
  have hY_ne : Y ≠ 0 := fun h0 => hr (by ext j; simpa [Y, blk13_zero_succ] using congr_fun (congr_fun h0 0) j.succ)
  have hZ_ne : Z ≠ 0 := fun h0 => hc (by ext i; simpa [Z, blk13_succ_zero] using congr_fun (congr_fun h0 i.succ) 0)
  have hXX : X * X = X := blk13_E00_mul 1 0 0 0
  have hXY : X * Y = blk13 0 r 0 0 := blk13_E00_mul 0 r 0 BY
  have hZX : Z * X = blk13 0 0 c 0 := blk13_mul_E00 0 0 c BZ
  have hli3 : LinearIndependent ℂ ![X, blk13 0 r 0 0, blk13 0 0 c 0] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_three, X, blk13_zero_zero] using congr_fun (congr_fun ha 0) 0
    have ha1 : a 1 = 0 := by
      by_contra h1; apply hr; ext j
      have := congr_fun (congr_fun ha 0) j.succ
      simp [Fin.sum_univ_three, ha0, X, blk13_zero_succ] at this
      exact this.resolve_left h1
    have ha2 : a 2 = 0 := by
      by_contra h2; apply hc; ext i
      have := congr_fun (congr_fun ha i.succ) 0
      simp [Fin.sum_univ_three, ha0, ha1, X, blk13_succ_zero] at this
      exact this.resolve_left h2
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2
  let S3 := Submodule.span ℂ ({X, blk13 0 r 0 0, blk13 0 0 c 0} : Set (Matrix (Fin 4) (Fin 4) ℂ))
  have hS3_le : S3 ≤ prodSubspace V := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
    · rw [← hXX]; exact mul_mem_prodSubspace hX hX
    · rw [← hXY]; exact mul_mem_prodSubspace hX hY
    · rw [← hZX]; exact mul_mem_prodSubspace hZ hX
  have hS3_set : S3 = Submodule.span ℂ (Set.range ![X, blk13 0 r 0 0, blk13 0 0 c 0]) := by
    dsimp only [S3]; congr 1; ext M
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  have hdimS3 : Module.finrank ℂ S3 = 3 := by
    rw [hS3_set, finrank_span_eq_card hli3]; simp
  have hmemS3 : ∀ α : ℂ, ∀ r' c' : Fin 3 → ℂ, blk13 α r' c' 0 ∈ S3 →
      (∃ μ : ℂ, r' = μ • r) ∧ (∃ ν : ℂ, c' = ν • c) := by
    intro α r' c' hM
    rw [hS3_set, Submodule.mem_span_range_iff_exists_fun] at hM; rcases hM with ⟨a, ha⟩
    refine ⟨⟨a 1, ?_⟩, ⟨a 2, ?_⟩⟩
    · ext j; have := congr_fun (congr_fun ha 0) j.succ
      simpa [Fin.sum_univ_three, X, blk13_zero_succ] using this.symm
    · ext i; have := congr_fun (congr_fun ha i.succ) 0
      simpa [Fin.sum_univ_three, X, blk13_succ_zero] using this.symm
  -- Helper: if `Y^2 = blk13 0 (BYᵀ *ᵥ r) 0 (BY * BY)` and `BY * BY = 0` and `BYᵀ *ᵥ r ∈ span{r}`, then `Y * Y = 0`!
  have hYY_eq : Y * Y = blk13 0 (BYᵀ *ᵥ r) 0 (BY * BY) := by
    rw [blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
  have hZZ_eq : Z * Z = blk13 0 0 (BZ *ᵥ c) (BZ * BZ) := by
    rw [blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
  have hYZ_eq : Y * Z = blk13 (r ⬝ᵥ c) (BZᵀ *ᵥ r) (BY *ᵥ c) (BY * BZ) := by
    rw [blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
  have hZY_eq : Z * Y = blk13 0 0 0 (outerMat c r + BZ * BY) := by
    rw [blk13_mul]; apply blk13_ext <;> simp
  have hkillY : BY * BY = 0 → (∃ μ : ℂ, BYᵀ *ᵥ r = μ • r) → Y * Y = 0 := by
    rintro hBY2 ⟨μ, hμ⟩
    have hμ2 : (μ * μ) • r = 0 := by
      calc (μ * μ) • r = μ • (μ • r) := by rw [mul_smul]
        _ = μ • (BYᵀ *ᵥ r) := by rw [← hμ]
        _ = BYᵀ *ᵥ (μ • r) := by rw [Matrix.mulVec_smul]
        _ = BYᵀ *ᵥ (BYᵀ *ᵥ r) := by rw [← hμ]
        _ = (BY * BY)ᵀ *ᵥ r := by rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
        _ = 0 := by rw [hBY2, Matrix.transpose_zero, Matrix.zero_mulVec]
    have hμ0 : μ = 0 := by
      have hsq : μ * μ = 0 := (smul_eq_zero.mp hμ2).resolve_right hr
      exact mul_self_eq_zero.mp hsq
    rw [hYY_eq, hBY2, hμ, hμ0, zero_smul, blk13_zero]
  have hkillZ : BZ * BZ = 0 → (∃ ν : ℂ, BZ *ᵥ c = ν • c) → Z * Z = 0 := by
    rintro hBZ2 ⟨ν, hν⟩
    have hν2 : (ν * ν) • c = 0 := by
      calc (ν * ν) • c = ν • (ν • c) := by rw [mul_smul]
        _ = ν • (BZ *ᵥ c) := by rw [← hν]
        _ = BZ *ᵥ (ν • c) := by rw [Matrix.mulVec_smul]
        _ = BZ *ᵥ (BZ *ᵥ c) := by rw [← hν]
        _ = (BZ * BZ) *ᵥ c := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hBZ2, Matrix.zero_mulVec]
    have hν0 : ν = 0 := mul_self_eq_zero.mp ((smul_eq_zero.mp hν2).resolve_right hc)
    rw [hZZ_eq, hBZ2, hν, hν0, zero_smul, blk13_zero]
  -- Projection `br : prodSubspace V →ₗ[ℂ] M_3(ℂ)` onto the bottom-right `3 × 3` block!
  let br : prodSubspace V →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun M => Matrix.of fun i j => M.val i.succ j.succ
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hS3_ker : S3.comap (prodSubspace V).subtype ≤ LinearMap.ker br := by
    intro M hM; rw [LinearMap.mem_ker]; ext i j
    change M.val i.succ j.succ = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (show M.val ∈ S3 from hM)
    · rintro _ (rfl | rfl | rfl) <;> rfl
    · rfl
    · intro _ _ _ _ ha hb; simp [ha, hb]
    · intro t _ _ ha; simp [ha]
  have hdim_S3c : Module.finrank ℂ (S3.comap (prodSubspace V).subtype) = 3 := by
    have hmap : (S3.comap (prodSubspace V).subtype).map (prodSubspace V).subtype = S3 :=
      Submodule.map_comap_eq_self (by simpa using hS3_le)
    have h1 := (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (S3.comap (prodSubspace V).subtype)).finrank_eq
    rw [hmap, hdimS3] at h1; exact h1
  have hbr_le1 : Module.finrank ℂ (LinearMap.range br) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker br
    have hk := Submodule.finrank_mono hS3_ker
    rw [hdim_S3c] at hk; omega
  -- Split on `dim (range br) = 0` vs `dim (range br) = 1`!
  by_cases hbr0 : Module.finrank ℂ (LinearMap.range br) = 0
  · have hbot := Submodule.finrank_eq_zero.mp hbr0
    have hBY2 : BY * BY = 0 := by
      have hm : br ⟨Y * Y, mul_mem_prodSubspace hY hY⟩ ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨_, rfl⟩
      rw [Submodule.mem_bot] at hm; ext i j
      have hmij : (Y * Y) i.succ j.succ = 0 := congr_fun (congr_fun hm i) j
      simpa [hYY_eq, blk13_succ_succ] using hmij
    have hBZ2 : BZ * BZ = 0 := by
      have hm : br ⟨Z * Z, mul_mem_prodSubspace hZ hZ⟩ ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨_, rfl⟩
      rw [Submodule.mem_bot] at hm; ext i j
      have hmij : (Z * Z) i.succ j.succ = 0 := congr_fun (congr_fun hm i) j
      simpa [hZZ_eq, blk13_succ_succ] using hmij
    by_cases hrY : ∃ μ : ℂ, BYᵀ *ᵥ r = μ • r
    · exact ⟨Y, Y, hY, hY, hY_ne, hY_ne, hkillY hBY2 hrY, hkillY hBY2 hrY⟩
    · by_cases hcZ : ∃ ν : ℂ, BZ *ᵥ c = ν • c
      · exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hkillZ hBZ2 hcZ, hkillZ hBZ2 hcZ⟩
      · -- Both `Y^2` and `Z^2` are linearly independent of `S3` and each other ⇒ `dim(V·V) ≥ 5`!
        exfalso
        have hli5 : LinearIndependent ℂ ![X, blk13 0 r 0 0, blk13 0 0 c 0, Y * Y, Z * Z] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha3 : a 3 = 0 := by
            by_contra h3; apply hrY; refine ⟨-(a 3)⁻¹ * a 1, ?_⟩; ext j
            have hj := congr_fun (congr_fun ha 0) j.succ
            simp [Fin.sum_univ_five, X, hYY_eq, hZZ_eq, blk13_zero_succ] at hj
            simp only [Pi.smul_apply, smul_eq_mul]
            apply mul_left_cancel₀ h3; field_simp [h3]; linear_combination hj
          have ha4 : a 4 = 0 := by
            by_contra h4; apply hcZ; refine ⟨-(a 4)⁻¹ * a 2, ?_⟩; ext i
            have hi := congr_fun (congr_fun ha i.succ) 0
            simp [Fin.sum_univ_five, X, hYY_eq, hZZ_eq, blk13_succ_zero] at hi
            simp only [Pi.smul_apply, smul_eq_mul]
            apply mul_left_cancel₀ h4; field_simp [h4]; linear_combination hi
          have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by
            simpa [Fin.sum_univ_five, Fin.sum_univ_three, ha3, ha4] using ha)
          intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3; exact ha4
        have hle : Submodule.span ℂ (Set.range ![X, blk13 0 r 0 0, blk13 0 0 c 0, Y * Y, Z * Z]) ≤ prodSubspace V := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
          · rw [← hXX]; exact mul_mem_prodSubspace hX hX
          · rw [← hXY]; exact mul_mem_prodSubspace hX hY
          · rw [← hZX]; exact mul_mem_prodSubspace hZ hX
          · exact mul_mem_prodSubspace hY hY
          · exact mul_mem_prodSubspace hZ hZ
        have := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli5] at this; simp at this; omega
  · -- `dim (range br) = 1`, hence `ker br = S3`!
    have hbr1 : Module.finrank ℂ (LinearMap.range br) = 1 := by omega
    have hker_eq : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M ∈ prodSubspace V →
        (∀ i j : Fin 3, M i.succ j.succ = 0) → M ∈ S3 := by
      intro M hM h0
      have hdim_ker : Module.finrank ℂ (LinearMap.ker br) = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker br
        have hk := Submodule.finrank_mono hS3_ker; rw [hdim_S3c] at hk; omega
      have heq_sub : S3.comap (prodSubspace V).subtype = LinearMap.ker br :=
        Submodule.eq_of_le_of_finrank_eq hS3_ker (by rw [hdim_S3c, hdim_ker])
      have hM_ker : (⟨M, hM⟩ : prodSubspace V) ∈ LinearMap.ker br := by
        rw [LinearMap.mem_ker]; ext i j; exact h0 i j
      rw [← heq_sub] at hM_ker; exact hM_ker
    by_cases hBY2 : BY * BY = 0
    · have hYY_S3 : Y * Y ∈ S3 := hker_eq _ (mul_mem_prodSubspace hY hY) (fun i j => by simp [hYY_eq, hBY2, blk13_succ_succ])
      rw [hYY_eq, hBY2] at hYY_S3
      exact ⟨Y, Y, hY, hY, hY_ne, hY_ne, hkillY hBY2 (hmemS3 _ _ _ hYY_S3).1, hkillY hBY2 (hmemS3 _ _ _ hYY_S3).1⟩
    · by_cases hBZ2 : BZ * BZ = 0
      · have hZZ_S3 : Z * Z ∈ S3 := hker_eq _ (mul_mem_prodSubspace hZ hZ) (fun i j => by simp [hZZ_eq, hBZ2, blk13_succ_succ])
        rw [hZZ_eq, hBZ2] at hZZ_S3
        exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hkillZ hBZ2 (hmemS3 _ _ _ hZZ_S3).2, hkillZ hBZ2 (hmemS3 _ _ _ hZZ_S3).2⟩
      · -- Both `BY * BY ≠ 0` and `BZ * BZ ≠ 0` lie in the 1-dim `range br = span{M0}`!
        let M0 := BY * BY
        have hrg_eq : LinearMap.range br = Submodule.span ℂ {M0} := by
          have hM0_rg : M0 ∈ LinearMap.range br := ⟨⟨Y * Y, mul_mem_prodSubspace hY hY⟩, by
            ext i j; change (Y * Y) i.succ j.succ = M0 i j; simp [hYY_eq, M0, blk13_succ_succ]⟩
          refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM0_rg)) ?_).symm
          rw [finrank_span_singleton hBY2, hbr1]
        have hex_scl : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V → B ∈ V →
            ∃ s : ℂ, (Matrix.of fun i j : Fin 3 => (A * B) i.succ j.succ) = s • M0 := by
          intro A B hA hB
          have hm : br ⟨A * B, mul_mem_prodSubspace hA hB⟩ ∈ Submodule.span ℂ {M0} := hrg_eq ▸ ⟨_, rfl⟩
          rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨s, hs⟩; exact ⟨s, hs.symm⟩
        obtain ⟨d, hd⟩ := hex_scl Z Z hZ hZ
        have hd_eq : BZ * BZ = d • M0 := by
          ext i j; simpa [hZZ_eq, blk13_succ_succ] using congr_fun (congr_fun hd i) j
        have hd_ne : d ≠ 0 := fun h0 => hBZ2 (by rw [hd_eq, h0, zero_smul])
        -- Take a square root `δ` of `d` over `ℂ` (`δ^2 = d, δ ≠ 0`) and rescale `Z' = δ⁻¹ • Z` so `(BZ')^2 = M0`!
        obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = d := by
          obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C d) (by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt]
            · simp
            · exact (Polynomial.degree_C_le).trans_lt (by simp))
          exact ⟨x, by simp at hx; linear_combination hx⟩
        have hδ_ne : δ ≠ 0 := fun h0 => hd_ne (by rw [← hδ, h0]; ring)
        let Z' := δ⁻¹ • Z; let c' := δ⁻¹ • c; let BZ' := δ⁻¹ • BZ
        have hZ'_mem : Z' ∈ V := V.smul_mem _ hZ
        have hZ'_eq : Z' = blk13 0 0 c' BZ' := by simp [Z', Z, c', BZ', blk13_smul]
        have hc'_ne : c' ≠ 0 := fun h0 => hc (by
          have := congr_arg (δ • ·) h0; simpa [c', smul_smul, mul_inv_cancel₀ hδ_ne] using this)
        have hBZ'2 : BZ' * BZ' = M0 := by
          simp only [BZ', Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd_eq]
          rw [show δ⁻¹ * (δ⁻¹ * d) = 1 by rw [← hδ]; field_simp [hδ_ne], one_smul]
        have hZZ'_eq : Z' * Z' = blk13 0 0 (BZ' *ᵥ c') M0 := by
          rw [hZ'_eq, blk13_mul, hBZ'2]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
        have hYZ'_eq : Y * Z' = blk13 (r ⬝ᵥ c') (BZ'ᵀ *ᵥ r) (BY *ᵥ c') (BY * BZ') := by
          rw [hZ'_eq, blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
        have hZY'_eq : Z' * Y = blk13 0 0 0 (outerMat c' r + BZ' * BY) := by
          rw [hZ'_eq, blk13_mul]; apply blk13_ext <;> simp
        obtain ⟨b, hb_raw⟩ := hex_scl Y Z' hY hZ'_mem
        have hb : BY * BZ' = b • M0 := by ext i j; simpa [hYZ'_eq, blk13_succ_succ] using congr_fun (congr_fun hb_raw i) j
        obtain ⟨e, he_raw⟩ := hex_scl Z' Y hZ'_mem hY
        have he : outerMat c' r + BZ' * BY = e • M0 := by ext i j; simpa [hZY'_eq, blk13_succ_succ] using congr_fun (congr_fun he_raw i) j
        -- `Y^2 - Z'^2` has bottom-right block `0` ⇒ lies in `S3` ⇒ `BYᵀ *ᵥ r = μ • r` and `BZ' *ᵥ c' = ν • c'`!
        have hdiff_S3 : Y * Y - Z' * Z' ∈ S3 := hker_eq _
          ((prodSubspace V).sub_mem (mul_mem_prodSubspace hY hY) (mul_mem_prodSubspace hZ'_mem hZ'_mem))
          (fun i j => by simp [hYY_eq, hZZ'_eq, M0, blk13_succ_succ])
        have hdiff_blk : Y * Y - Z' * Z' = blk13 0 (BYᵀ *ᵥ r) (-(BZ' *ᵥ c')) 0 := by
          rw [hYY_eq, hZZ'_eq, sub_eq_add_neg, show -(blk13 0 0 (BZ' *ᵥ c') M0) = (-1 : ℂ) • blk13 0 0 (BZ' *ᵥ c') M0 by simp,
            blk13_smul, blk13_add]; apply blk13_ext <;> simp [M0]
        rw [hdiff_blk] at hdiff_S3
        obtain ⟨⟨μ, hμ⟩, ⟨ν_neg, hν_neg⟩⟩ := hmemS3 _ _ _ hdiff_S3
        let ν := -ν_neg * δ
        have hν : BZ' *ᵥ c' = ν • c' := by
          have h1 : -(BZ' *ᵥ c') = ν_neg • c := hν_neg
          ext i; have hi := congr_fun h1 i
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, c', ν] at hi ⊢
          have hmul : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_ne; linear_combination -hi + ν_neg * c i * hmul
        -- Actually `Mfull := blk13 0 0 0 M0 = Y^2 - μ • (X * Y) ∈ prodSubspace V`!
        have hMfull_mem : blk13 0 0 0 M0 ∈ prodSubspace V := by
          have h1 : Y * Y - μ • (X * Y) = blk13 0 0 0 M0 := by
            rw [hYY_eq, hXY, sub_eq_add_neg, show -(μ • blk13 0 r 0 0) = (-μ) • blk13 0 r 0 0 by simp,
              blk13_smul, blk13_add, hμ]; apply blk13_ext <;> simp [M0, neg_smul]
          rw [← h1]
          exact (prodSubspace V).sub_mem (mul_mem_prodSubspace hY hY) ((prodSubspace V).smul_mem _ (mul_mem_prodSubspace hX hY))
        -- `Y * Z' - b • Mfull ∈ S3` ⇒ `BZ'ᵀ *ᵥ r = σ • r` and `BY *ᵥ c' = τ • c'`!
        have hYZ_S3 : Y * Z' - b • blk13 0 0 0 M0 ∈ S3 := hker_eq _
          ((prodSubspace V).sub_mem (mul_mem_prodSubspace hY hZ'_mem) ((prodSubspace V).smul_mem _ hMfull_mem))
          (fun i j => by simp [hYZ'_eq, hb, blk13_succ_succ])
        have hYZ_blk : Y * Z' - b • blk13 0 0 0 M0 = blk13 (r ⬝ᵥ c') (BZ'ᵀ *ᵥ r) (BY *ᵥ c') 0 := by
          rw [hYZ'_eq, hb, sub_eq_add_neg, show -(b • blk13 0 0 0 M0) = (-b) • blk13 0 0 0 M0 by simp,
            blk13_smul, blk13_add]; apply blk13_ext <;> simp [neg_smul]
        rw [hYZ_blk] at hYZ_S3
        obtain ⟨⟨σ, hσ⟩, ⟨τ_raw, hτ_raw⟩⟩ := hmemS3 _ _ _ hYZ_S3
        let τ := τ_raw * δ
        have hτ : BY *ᵥ c' = τ • c' := by
          ext i; have hi := congr_fun hτ_raw i
          simp only [Pi.smul_apply, smul_eq_mul, c', τ] at hi ⊢
          have hmul : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_ne; linear_combination hi - τ_raw * c i * hmul
        -- Extract the 6 scalar associativity identities on `(μ, σ, τ, ν, b, e, rc = r ⬝ᵥ c')`!
        let rc := r ⬝ᵥ c'
        have hM0r : M0ᵀ *ᵥ r = (μ * μ) • r := by
          calc M0ᵀ *ᵥ r = (BY * BY)ᵀ *ᵥ r := rfl
            _ = BYᵀ *ᵥ (BYᵀ *ᵥ r) := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
            _ = (μ * μ) • r := by rw [hμ, Matrix.mulVec_smul, hμ, smul_smul]
        have hM0c : M0 *ᵥ c' = (ν * ν) • c' := by
          calc M0 *ᵥ c' = (BZ' * BZ') *ᵥ c' := by rw [hBZ'2]
            _ = BZ' *ᵥ (BZ' *ᵥ c') := by rw [Matrix.mulVec_mulVec]
            _ = (ν * ν) • c' := by rw [hν, Matrix.mulVec_smul, hν, ← mul_smul]
        have hEq1 : σ ^ 2 = μ ^ 2 := by
          have h1 : (σ * σ) • r = (μ * μ) • r := by
            calc (σ * σ) • r = BZ'ᵀ *ᵥ (BZ'ᵀ *ᵥ r) := by rw [hσ, Matrix.mulVec_smul, hσ, smul_smul]
              _ = (BZ' * BZ')ᵀ *ᵥ r := by rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
              _ = (μ * μ) • r := by rw [hBZ'2, hM0r]
          have h2 : (σ * σ - μ * μ) • r = 0 := by rw [sub_smul, h1, sub_self]
          have h3 := (smul_eq_zero.mp h2).resolve_right hr
          linear_combination h3
        have hEq2 : μ * σ = b * μ ^ 2 := by
          have h1 : (μ * σ) • r = (b * (μ * μ)) • r := by
            calc (μ * σ) • r = BZ'ᵀ *ᵥ (BYᵀ *ᵥ r) := by rw [hμ, Matrix.mulVec_smul, hσ, smul_smul]
              _ = (BY * BZ')ᵀ *ᵥ r := by rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
              _ = (b * (μ * μ)) • r := by rw [hb, Matrix.transpose_smul, mat_smul_mulVec, hM0r, smul_smul]
          have h2 := (smul_eq_zero.mp (show (μ * σ - b * (μ * μ)) • r = 0 by rw [sub_smul, h1, sub_self])).resolve_right hr
          linear_combination h2
        have hEq3 : σ * μ + rc = e * μ ^ 2 := by
          have h1 : (outerMat c' r)ᵀ *ᵥ r = rc • r := by
            ext j; simp only [outerMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
              Pi.smul_apply, smul_eq_mul, rc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          have h2 : (σ * μ + rc) • r = (e * (μ * μ)) • r := by
            calc (σ * μ + rc) • r = (σ * μ) • r + rc • r := add_smul _ _ _
              _ = BYᵀ *ᵥ (BZ'ᵀ *ᵥ r) + (outerMat c' r)ᵀ *ᵥ r := by rw [hσ, Matrix.mulVec_smul, hμ, smul_smul, h1]
              _ = (outerMat c' r + BZ' * BY)ᵀ *ᵥ r := by
                  rw [Matrix.transpose_add, Matrix.add_mulVec, Matrix.transpose_mul, Matrix.mulVec_mulVec, add_comm]
              _ = (e * (μ * μ)) • r := by rw [he, Matrix.transpose_smul, mat_smul_mulVec, hM0r, smul_smul]
          have h3 := (smul_eq_zero.mp (show (σ * μ + rc - e * (μ * μ)) • r = 0 by rw [sub_smul, h2, sub_self])).resolve_right hr
          linear_combination h3
        have hEq4 : τ ^ 2 = ν ^ 2 := by
          have h1 : (τ * τ) • c' = (ν * ν) • c' := by
            calc (τ * τ) • c' = BY *ᵥ (BY *ᵥ c') := by symm; rw [hτ, Matrix.mulVec_smul, hτ]; exact smul_smul τ τ c'
              _ = M0 *ᵥ c' := by rw [Matrix.mulVec_mulVec]
              _ = (ν * ν) • c' := hM0c
          have h2 := (smul_eq_zero.mp (show (τ * τ - ν * ν) • c' = 0 by rw [sub_smul, h1, sub_self])).resolve_right hc'_ne
          linear_combination h2
        have hEq5 : τ * ν = b * ν ^ 2 := by
          have h1 : (ν * τ) • c' = (b * (ν * ν)) • c' := by
            calc (ν * τ) • c' = BY *ᵥ (BZ' *ᵥ c') := by symm; rw [hν, Matrix.mulVec_smul, hτ]; exact smul_smul ν τ c'
              _ = (BY * BZ') *ᵥ c' := by rw [Matrix.mulVec_mulVec]
              _ = (b * (ν * ν)) • c' := by rw [hb, mat_smul_mulVec, hM0c]; exact smul_smul b (ν * ν) c'
          have h2 := (smul_eq_zero.mp (show (ν * τ - b * (ν * ν)) • c' = 0 by rw [sub_smul, h1, sub_self])).resolve_right hc'_ne
          linear_combination h2
        have hEq6 : ν * τ + rc = e * ν ^ 2 := by
          have h1 : outerMat c' r *ᵥ c' = rc • c' := by
            ext i; simp only [outerMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Pi.smul_apply, smul_eq_mul, rc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          have h2 : (τ * ν + rc) • c' = (e * (ν * ν)) • c' := by
            calc (τ * ν + rc) • c' = (τ * ν) • c' + rc • c' := add_smul _ _ _
              _ = BZ' *ᵥ (BY *ᵥ c') + outerMat c' r *ᵥ c' := by
                  congr 1; symm; rw [hτ, Matrix.mulVec_smul, hν]; exact smul_smul τ ν c'; exact h1.symm
              _ = (outerMat c' r + BZ' * BY) *ᵥ c' := by rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, add_comm]
              _ = (e * (ν * ν)) • c' := by rw [he, mat_smul_mulVec, hM0c]; exact smul_smul e (ν * ν) c'
          have h3 := (smul_eq_zero.mp (show (τ * ν + rc - e * (ν * ν)) • c' = 0 by rw [sub_smul, h2, sub_self])).resolve_right hc'_ne
          linear_combination h3
        -- Helper: compute `(x • X + y • Y + Z') ^ 2` cleanly!
        have hW_sq : ∀ x y : ℂ,
            let W := x • X + y • Y + Z'
            W * W = blk13 (x ^ 2 + y * rc)
              ((y * (x + y * μ + σ)) • r)
              ((x + y * τ + ν) • c')
              ((y ^ 2 + y * (b + e) + 1) • M0) := fun x y => by
          dsimp only
          have hW_blk : x • X + y • Y + Z' = blk13 x (y • r) c' (y • BY + BZ') := by
            rw [hZ'_eq, blk13_smul, blk13_smul, blk13_add, blk13_add]
            apply blk13_ext <;> simp
          rw [hW_blk, blk13_mul]
          apply blk13_ext
          · simp [rc, dotProduct, Finset.mul_sum]; ring
          · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, mat_smul_mulVec,
              Matrix.mulVec_smul, Matrix.mulVec_smul, hμ, hσ]
            ext j; simp; ring
          · rw [Matrix.add_mulVec, mat_smul_mulVec, hτ, hν]
            ext i; simp; ring
          · have ho : outerMat c' (y • r) = y • outerMat c' r := by ext i j; simp [outerMat]; ring
            have hmul4 : (y • BY + BZ') * (y • BY + BZ') = (y * y) • M0 + (y * b) • M0 + y • (BZ' * BY) + M0 := by
              have t1 : (y • BY) * (y • BY) = (y * y) • M0 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              have t2 : (y • BY) * BZ' = (y * b) • M0 := by rw [Matrix.smul_mul, hb, smul_smul]
              have t3 : BZ' * (y • BY) = y • (BZ' * BY) := Matrix.mul_smul BZ' y BY
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, t1, t2, t3, hBZ'2]
              ext i j; simp; ring
            rw [ho, hmul4]
            have hhe : outerMat c' r + BZ' * BY = e • M0 := he
            calc y • outerMat c' r + ((y * y) • M0 + (y * b) • M0 + y • (BZ' * BY) + M0)
                = y • (outerMat c' r + BZ' * BY) + (y * y + y * b + 1) • M0 := by
                    ext i j; simp; ring
              _ = (y ^ 2 + y * (b + e) + 1) • M0 := by
                    rw [hhe]; ext i j; simp; ring
        have hW_ne : ∀ x y : ℂ, x • X + y • Y + Z' ≠ 0 := fun x y h0 => hc'_ne (by
          ext i; have := congr_fun (congr_fun h0 i.succ) 0
          simpa [X, Y, hZ'_eq, blk13_succ_zero] using this)
        -- Obtain a root `y` of `y^2 + (b + e) * y + 1 = 0`!
        obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 + y * (b + e) + 1 = 0 := by
          obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (b + e) * Polynomial.X + 1) (by
            have hdeg : (Polynomial.X ^ 2 + Polynomial.C (b + e) * Polynomial.X + (1 : Polynomial ℂ)).natDegree = 2 := by
              compute_degree!
            rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg; simp at hdeg), hdeg]; decide)
          exact ⟨r0, by simp at hr0; linear_combination hr0⟩
        by_cases hrc : rc = 0
        · -- `rc = 0`: split on `μ = 0 ∧ ν = 0` vs `μ ≠ 0 ∨ ν ≠ 0`!
          by_cases hμν : μ = 0 ∧ ν = 0
          · have hσ0 : σ = 0 := sq_eq_zero_iff.mp (by rw [hEq1, hμν.1]; ring)
            have hτ0 : τ = 0 := sq_eq_zero_iff.mp (by rw [hEq4, hμν.2]; ring)
            let W := (0 : ℂ) • X + y • Y + Z'
            have hW_mem : W ∈ V := V.add_mem (V.add_mem (V.smul_mem _ hX) (V.smul_mem _ hY)) hZ'_mem
            have hW0 : W * W = 0 := by
              rw [hW_sq, hrc, hμν.1, hμν.2, hσ0, hτ0, hy]; simp [blk13_zero]
            exact ⟨W, W, hW_mem, hW_mem, hW_ne 0 y, hW_ne 0 y, hW0, hW0⟩
          · -- Either `μ ≠ 0` or `ν ≠ 0`: forces `b^2 = 1`, `e = b`, `σ = b μ`, `τ = b ν`, so `(-b • Y + Z')^2 = 0`!
            have hbe : b ^ 2 = 1 ∧ e = b ∧ σ = b * μ ∧ τ = b * ν := by
              have hμ_imp : μ ≠ 0 → b ^ 2 = 1 ∧ e = b ∧ σ = b * μ := fun hμne => by
                have hσb : σ = b * μ := mul_left_cancel₀ hμne (by linear_combination hEq2)
                have hb2 : b ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hμne) (by
                  rw [hσb] at hEq1; linear_combination hEq1)
                have heb : e = b := mul_left_cancel₀ (pow_ne_zero 2 hμne) (by
                  rw [hrc, hσb] at hEq3; linear_combination -hEq3)
                exact ⟨hb2, heb, hσb⟩
              have hν_imp : ν ≠ 0 → b ^ 2 = 1 ∧ e = b ∧ τ = b * ν := fun hνne => by
                have hτb : τ = b * ν := mul_left_cancel₀ hνne (by linear_combination hEq5)
                have hb2 : b ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hνne) (by
                  rw [hτb] at hEq4; linear_combination hEq4)
                have heb : e = b := mul_left_cancel₀ (pow_ne_zero 2 hνne) (by
                  rw [hrc, hτb] at hEq6; linear_combination -hEq6)
                exact ⟨hb2, heb, hτb⟩
              by_cases hμ0 : μ = 0
              · have hνne : ν ≠ 0 := fun h0 => hμν ⟨hμ0, h0⟩
                obtain ⟨hb2, heb, hτb⟩ := hν_imp hνne
                have hσ0 : σ = 0 := sq_eq_zero_iff.mp (by rw [hEq1, hμ0]; ring)
                exact ⟨hb2, heb, by simp [hμ0, hσ0], hτb⟩
              · obtain ⟨hb2, heb, hσb⟩ := hμ_imp hμ0
                by_cases hν0 : ν = 0
                · have hτ0 : τ = 0 := sq_eq_zero_iff.mp (by rw [hEq4, hν0]; ring)
                  exact ⟨hb2, heb, hσb, by simp [hν0, hτ0]⟩
                · exact ⟨hb2, heb, hσb, (hν_imp hν0).2.2⟩
            let W := (0 : ℂ) • X + (-b) • Y + Z'
            have hW_mem : W ∈ V := V.add_mem (V.add_mem (V.smul_mem _ hX) (V.smul_mem _ hY)) hZ'_mem
            have hW0 : W * W = 0 := by
              rw [hW_sq, hrc, hbe.2.1, hbe.2.2.1, hbe.2.2.2]
              have h1 : (0 : ℂ) ^ 2 + -b * 0 = 0 := by ring
              have h2 : -b * (0 + -b * μ + b * μ) = 0 := by ring
              have h3 : 0 + -b * (b * ν) + ν = 0 := by linear_combination -ν * hbe.1
              have h4 : (-b) ^ 2 + -b * (b + b) + 1 = 0 := by linear_combination -hbe.1
              rw [h1, h2, h3, h4]; simp [blk13_zero]
            exact ⟨W, W, hW_mem, hW_mem, hW_ne 0 (-b), hW_ne 0 (-b), hW0, hW0⟩
        · -- `rc ≠ 0`: associativity `(rᵀ BY) c' = rᵀ (BY c')` gives `τ = μ, σ = ν`, `ν = b μ, b^2 = 1`, `rc = (e - b) μ^2`!
          have hτμ : τ = μ := by
            have h1 : (BYᵀ *ᵥ r) ⬝ᵥ c' = r ⬝ᵥ (BY *ᵥ c') := by
              simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            have hrc_eq : δ⁻¹ * (r ⬝ᵥ c) = rc := by simp [rc, c', dotProduct_smul]
            rw [hμ, hτ, smul_dotProduct, dotProduct_smul] at h1
            simp only [dotProduct_smul, smul_eq_mul] at h1
            rw [hrc_eq] at h1
            exact mul_right_cancel₀ hrc h1.symm
          have hσν : σ = ν := by
            have h1 : (BZ'ᵀ *ᵥ r) ⬝ᵥ c' = r ⬝ᵥ (BZ' *ᵥ c') := by
              simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            have hrc_eq : δ⁻¹ * (r ⬝ᵥ c) = rc := by simp [rc, c', dotProduct_smul]
            rw [hσ, hν, smul_dotProduct, dotProduct_smul] at h1
            simp only [dotProduct_smul, smul_eq_mul] at h1
            rw [hrc_eq] at h1
            exact mul_right_cancel₀ hrc h1
          have hμne : μ ≠ 0 := fun h0 => hrc (by
            have hσ0 : σ = 0 := sq_eq_zero_iff.mp (by rw [hEq1, h0]; ring)
            rw [h0, hσ0] at hEq3; linear_combination hEq3)
          have hσb : σ = b * μ := mul_left_cancel₀ hμne (by linear_combination hEq2)
          have hb2 : b ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hμne) (by
            rw [hσb] at hEq1; linear_combination hEq1)
          have hrc_eq : rc = (e - b) * μ ^ 2 := by rw [hσb] at hEq3; linear_combination hEq3
          let x := -(y + b) * μ
          let W := x • X + y • Y + Z'
          have hW_mem : W ∈ V := V.add_mem (V.add_mem (V.smul_mem _ hX) (V.smul_mem _ hY)) hZ'_mem
          have hW0 : W * W = 0 := by
            rw [hW_sq, hτμ, ← hσν, hσb, hrc_eq, hy]
            have h1 : x ^ 2 + y * ((e - b) * μ ^ 2) = 0 := by
              dsimp only [x]; linear_combination μ ^ 2 * (hy + hb2)
            have h2 : y * (x + y * μ + b * μ) = 0 := by dsimp only [x]; ring
            have h3 : x + y * μ + b * μ = 0 := by dsimp only [x]; ring
            rw [h1, h2, h3]; simp [blk13_zero]
          exact ⟨W, W, hW_mem, hW_mem, hW_ne x y, hW_ne x y, hW0, hW0⟩

/-- Case I `(1, 2)`: `X = blk13 1 0 0 0`, `Y = blk13 0 0 cY BY`, `Z = blk13 0 rZ cZ BZ`
    (`rZ ≠ 0`, `cY, cZ` linearly independent) ⇒ `Y * Y = 0` in 12 lines! -/
private lemma mat4_case1_12 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (rZ cY cZ : Fin 3 → ℂ) (hrZ : rZ ≠ 0) (hli_c : LinearIndependent ℂ ![cY, cZ])
    (BY BZ : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : blk13 1 0 0 0 ∈ V) (hY : blk13 0 0 cY BY ∈ V) (hZ : blk13 0 rZ cZ BZ ∈ V) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
  let X := blk13 1 0 0 0; let Y := blk13 0 0 cY BY; let Z := blk13 0 rZ cZ BZ
  have hcY_ne : cY ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.mp hli_c ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0; simp at this
  have hY_ne : Y ≠ 0 := fun h0 => hcY_ne (by ext i; simpa [Y, blk13_succ_zero] using congr_fun (congr_fun h0 i.succ) 0)
  have hli4 : LinearIndependent ℂ ![X, blk13 0 rZ 0 0, blk13 0 0 cY 0, blk13 0 0 cZ 0] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_four, X, blk13_zero_zero] using congr_fun (congr_fun ha 0) 0
    have ha1 : a 1 = 0 := by
      by_contra h1; apply hrZ; ext j
      have := congr_fun (congr_fun ha 0) j.succ
      simp [Fin.sum_univ_four, ha0, X, blk13_zero_succ] at this
      exact this.resolve_left h1
    have h23 := Fintype.linearIndependent_iff.mp hli_c ![a 2, a 3] (by
      ext i; have := congr_fun (congr_fun ha i.succ) 0
      simpa [Fin.sum_univ_four, Fin.sum_univ_two, ha0, ha1, X, blk13_succ_zero] using this)
    intro i; fin_cases i; exact ha0; exact ha1; exact h23 0; exact h23 1
  let S4 := Submodule.span ℂ (Set.range ![X, blk13 0 rZ 0 0, blk13 0 0 cY 0, blk13 0 0 cZ 0])
  have hS4_le : S4 ≤ prodSubspace V := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · dsimp only [Matrix.cons_val_zero]; change blk13 1 0 0 0 ∈ _; rw [← blk13_E00_mul 1 0 0 0]; exact mul_mem_prodSubspace hX hX
    · dsimp only [Matrix.cons_val_one]; rw [← blk13_E00_mul 0 rZ cZ BZ]; exact mul_mem_prodSubspace hX hZ
    · dsimp only [Matrix.cons_val_two]; rw [← blk13_mul_E00 0 0 cY BY]; exact mul_mem_prodSubspace hY hX
    · dsimp only [Matrix.cons_val_three]; rw [← blk13_mul_E00 0 rZ cZ BZ]; exact mul_mem_prodSubspace hZ hX
  have hS4_eq : prodSubspace V = S4 := (Submodule.eq_of_le_of_finrank_eq hS4_le (by
    have h4 : Module.finrank ℂ S4 = 4 := by rw [finrank_span_eq_card hli4]; simp
    have := Submodule.finrank_mono hS4_le; omega)).symm
  -- Every matrix in `S4` has bottom-right `3 × 3` block `0`!
  have hbr0 : ∀ M ∈ prodSubspace V, ∀ i j : Fin 3, M i.succ j.succ = 0 := by
    intro M hM i j; rw [hS4_eq] at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨k, rfl⟩; fin_cases k <;> rfl
    · rfl
    · intro _ _ _ _ ha hb; simp [ha, hb]
    · intro t _ _ ha; simp [ha]
  have hBY2 : BY * BY = 0 := by
    ext i j; have h1 := hbr0 (Y * Y) (mul_mem_prodSubspace hY hY) i j
    simpa [Y, blk13_mul, outerMat, blk13_succ_succ] using h1
  have hYZ_br : outerMat cY rZ + BY * BZ = 0 := by
    ext i j; have h1 := hbr0 (Y * Z) (mul_mem_prodSubspace hY hZ) i j
    simpa [Y, Z, blk13_mul, blk13_succ_succ] using h1
  -- Pick `j₀` with `rZ j₀ ≠ 0`; then `cY = -(rZ j₀)⁻¹ • (BY *ᵥ col_{j₀}(BZ))`, so `BY *ᵥ cY = -(rZ j₀)⁻¹ • (BY^2 *ᵥ col_{j₀}(BZ)) = 0`!
  have hex_j : ∃ j₀ : Fin 3, rZ j₀ ≠ 0 := by by_contra h0; push Not at h0; exact hrZ (funext h0)
  rcases hex_j with ⟨j₀, hj₀⟩
  have hcY_in_im : cY = -(rZ j₀)⁻¹ • (BY *ᵥ fun k => BZ k j₀) := by
    ext i; have h1 := congr_fun (congr_fun hYZ_br i) j₀
    simp only [Matrix.add_apply, outerMat, Matrix.of_apply, Matrix.mul_apply, Matrix.zero_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    apply mul_left_cancel₀ hj₀; field_simp [hj₀]; linear_combination h1
  have hBYcY : BY *ᵥ cY = 0 := by
    rw [hcY_in_im, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBY2, Matrix.zero_mulVec, smul_zero]
  have hYY0 : Y * Y = 0 := by
    rw [← blk13_zero, blk13_mul, hBY2, hBYcY]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
  exact ⟨Y, Y, hY, hY, hY_ne, hY_ne, hYY0, hYY0⟩

/-- Helper for Case I `(0, 2)`: if `W_B ≤ M_3(ℂ)` has `dim W_B = 2` and `dim (W_B · W_B) = 0`,
    and `W1 = blk13 0 0 c1 B1, W2 = blk13 0 0 c2 B2` span a 2-dim subspace of `V`,
    then `∃ 0 ≠ W ∈ V, W * W = 0`! -/
private lemma mat4_case1_02_wb_zero (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (c1 c2 : Fin 3 → ℂ) (B1 B2 : Matrix (Fin 3) (Fin 3) ℂ)
    (hli_B : LinearIndependent ℂ ![B1, B2])
    (hW1 : blk13 0 0 c1 B1 ∈ V) (hW2 : blk13 0 0 c2 B2 ∈ V)
    (h11 : B1 * B1 = 0) (h12 : B1 * B2 = 0) (h21 : B2 * B1 = 0) (h22 : B2 * B2 = 0) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
  -- Every nonzero `M ∈ span{B1, B2}` has `M * M = 0`, hence `rank M = 1` (`M = outerMat u v` with `v ⬝ᵥ u = 0`)!
  have hB1_ne : B1 ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.mp hli_B ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0; simp at this
  have hB2_ne : B2 ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.mp hli_B ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1; simp at this
  have hsq_rk1 : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M ≠ 0 → M * M = 0 →
      ∃ u v : Fin 3 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ M = outerMat u v := by
    intro M hM hM2
    have hrg_le_ker : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
      rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
      change M *ᵥ (M *ᵥ x) = 0; rw [Matrix.mulVec_mulVec, hM2, Matrix.zero_mulVec]
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
    have hle := Submodule.finrank_mono hrg_le_ker
    have hpos : 0 < Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
      by_contra h0; push Not at h0
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      apply hM; ext i j
      have hm : (M *ᵥ Pi.single j 1) ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hm
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hm i
    exact exists_outerMat_of_rank_one M (by omega)
  obtain ⟨u1, v1, hu1, hv1, hB1_eq⟩ := hsq_rk1 B1 hB1_ne h11
  obtain ⟨u2, v2, hu2, hv2, hB2_eq⟩ := hsq_rk1 B2 hB2_ne h22
  have hv1u1 : v1 ⬝ᵥ u1 = 0 := by
    rw [hB1_eq, outerMat_mul_outerMat] at h11
    by_contra hne; have := (smul_eq_zero.mp h11).resolve_left hne
    rw [outerMat_eq_zero_iff] at this; exact this.elim hu1 hv1
  have hv1u2 : v1 ⬝ᵥ u2 = 0 := by
    rw [hB1_eq, hB2_eq, outerMat_mul_outerMat] at h12
    by_contra hne; have := (smul_eq_zero.mp h12).resolve_left hne
    rw [outerMat_eq_zero_iff] at this; exact this.elim hu1 hv2
  have hv2u1 : v2 ⬝ᵥ u1 = 0 := by
    rw [hB2_eq, hB1_eq, outerMat_mul_outerMat] at h21
    by_contra hne; have := (smul_eq_zero.mp h21).resolve_left hne
    rw [outerMat_eq_zero_iff] at this; exact this.elim hu2 hv1
  have hv2u2 : v2 ⬝ᵥ u2 = 0 := by
    rw [hB2_eq, outerMat_mul_outerMat] at h22
    by_contra hne; have := (smul_eq_zero.mp h22).resolve_left hne
    rw [outerMat_eq_zero_iff] at this; exact this.elim hu2 hv2
  have hW_ne : ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
      s • blk13 0 0 c1 B1 + t • blk13 0 0 c2 B2 ≠ 0 := fun s t hst h0 => by
    have hB0 : s • B1 + t • B2 = 0 := by
      ext i j; simpa [blk13_succ_succ] using congr_fun (congr_fun h0 i.succ) j.succ
    have hdep := Fintype.linearIndependent_iff.mp hli_B ![s, t] (by simpa [Fin.sum_univ_two] using hB0)
    exact hst.elim (fun h => h (hdep 0)) (fun h => h (hdep 1))
  -- Split on whether `v1, v2` are linearly dependent (common row `v1`) vs independent (common column `u1`)!
  by_cases hv_dep : ∃ α : ℂ, v2 = α • v1
  · rcases hv_dep with ⟨α, hα⟩
    -- Pick `(s, t) ≠ (0, 0)` with `v1 ⬝ᵥ (s • c1 + t • c2) = 0`!
    let p := v1 ⬝ᵥ c1; let q := v1 ⬝ᵥ c2
    obtain ⟨s, t, hst, hlin⟩ : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s * p + t * q = 0 := by
      by_cases h : p ≠ 0 ∨ q ≠ 0
      · exact ⟨q, -p, h.elim (fun h' => Or.inr (neg_ne_zero.mpr h')) Or.inl, by ring⟩
      · push Not at h; exact ⟨1, 0, Or.inl (one_ne_zero : (1 : ℂ) ≠ 0), by simp [h.1]⟩
    let W := s • blk13 0 0 c1 B1 + t • blk13 0 0 c2 B2
    have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hW1) (V.smul_mem _ hW2)
    have hW2_eq : W * W = 0 := by
      have hW_blk : W = blk13 0 0 (s • c1 + t • c2) (s • B1 + t • B2) := by
        simp only [W, blk13_smul, blk13_add, smul_zero, add_zero, mul_zero]
      rw [hW_blk, blk13_mul]
      have hBsq : (s • B1 + t • B2) * (s • B1 + t • B2) = 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          h11, h12, h21, h22]; simp
      have hBc : (s • B1 + t • B2) *ᵥ (s • c1 + t • c2) = 0 := by
        ext i
        have hdot : v1 ⬝ᵥ (s • c1 + t • c2) = 0 := by rw [dotProduct_add, dotProduct_smul, dotProduct_smul]; exact hlin
        have h1 : outerMat u1 v1 *ᵥ (s • c1 + t • c2) = (v1 ⬝ᵥ (s • c1 + t • c2)) • u1 := by
          ext k; simp [outerMat, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
        have h2 : outerMat u2 v2 *ᵥ (s • c1 + t • c2) = (α * (v1 ⬝ᵥ (s • c1 + t • c2))) • u2 := by
          ext k; simp only [outerMat, hα, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        have := congr_fun (by
          rw [Matrix.add_mulVec, mat_smul_mulVec, mat_smul_mulVec, hB1_eq, hB2_eq, h1, h2, hdot]
          simp : (s • B1 + t • B2) *ᵥ (s • c1 + t • c2) = 0) i
        exact this
      rw [← blk13_zero, hBsq, hBc]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
    exact ⟨W, W, hW_mem, hW_mem, hW_ne s t hst, hW_ne s t hst, hW2_eq, hW2_eq⟩
  · -- `v1, v2` linearly independent ⇒ `ker(v1ᵀ) ∩ ker(v2ᵀ)` has dim 1, so `u2 = β • u1`!
    have hli_v : LinearIndependent ℂ ![v1, v2] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have ha1 : a 1 = 0 := by
        by_contra h1; apply hv_dep; refine ⟨-(a 1)⁻¹ * a 0, ?_⟩; ext i
        have hi := congr_fun ha i; simp [Fin.sum_univ_two] at hi ⊢
        apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination hi
      have ha0 : a 0 = 0 := by
        simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hv1
      intro i; fin_cases i; exact ha0; exact ha1
    let vMap : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x => ![v1 ⬝ᵥ x, v2 ⬝ᵥ x]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp [dotProduct_add]
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [dotProduct_smul] }
    have hdim_ker : Module.finrank ℂ (LinearMap.ker vMap) ≤ 1 := by
      -- `vMap` is surjective because `v1, v2` are linearly independent!
      have hsurj : Function.Surjective vMap := by
        by_contra hns
        have hlt : Module.finrank ℂ (LinearMap.range vMap) < 2 := by
          by_contra hge; push Not at hge
          have htop : LinearMap.range vMap = ⊤ := Submodule.eq_top_of_finrank_eq (by
            have := Submodule.finrank_le (LinearMap.range vMap); simp at this ⊢; omega)
          exact hns (LinearMap.range_eq_top.mp htop)
        -- Pick nonzero `a : Fin 2 → ℂ` orthogonal to `range vMap` ⇒ `a 0 • v1 + a 1 • v2 = 0`!
        let ev : (Fin 2 → ℂ) →ₗ[ℂ] (LinearMap.range vMap →ₗ[ℂ] ℂ) :=
          { toFun := fun a =>
              { toFun := fun w => a ⬝ᵥ w.val
                map_add' := fun _ _ => dotProduct_add _ _ _
                map_smul' := fun _ _ => dotProduct_smul _ _ _ }
            map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
        have hpos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ev
          have hrg : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ (LinearMap.range vMap) := by
            have := Submodule.finrank_le (LinearMap.range ev)
            rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at this; exact this
          simp at hrn; omega
        have hne_bot : LinearMap.ker ev ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; omega
        obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hcomb : a 0 • v1 + a 1 • v2 = 0 := by
          ext j
          have h0 := LinearMap.congr_fun ha_ker ⟨vMap (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
          change a ⬝ᵥ (vMap (Pi.single j 1)) = 0 at h0
          simpa [vMap, dotProduct, Fin.sum_univ_two, Pi.single_apply] using h0
        have hli := Fintype.linearIndependent_iff.mp hli_v a (by simpa [Fin.sum_univ_two] using hcomb)
        exact ha_ne (funext hli)
      have hrn := LinearMap.finrank_range_add_finrank_ker vMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; omega
    have hu1_ker : u1 ∈ LinearMap.ker vMap := by rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [vMap, hv1u1, hv2u1]
    have hu2_ker : u2 ∈ LinearMap.ker vMap := by rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [vMap, hv1u2, hv2u2]
    have hker_eq : LinearMap.ker vMap = Submodule.span ℂ {u1} := by
      have hle := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu1_ker)
      have hge := Submodule.finrank_mono hle
      rw [finrank_span_singleton hu1] at hge
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hu1]; omega)).symm
    rw [hker_eq, Submodule.mem_span_singleton] at hu2_ker
    rcases hu2_ker with ⟨β, hβ⟩
    -- Now `(s B1 + t B2) *ᵥ (s c1 + t c2) = ((s v1 + t β v2) ⬝ᵥ (s c1 + t c2)) • u1`!
    obtain ⟨s, t, hst, hq⟩ := exists_quad_root_c2
      (v1 ⬝ᵥ c1) (v1 ⬝ᵥ c2 + β * (v2 ⬝ᵥ c1)) (β * (v2 ⬝ᵥ c2))
    let W := s • blk13 0 0 c1 B1 + t • blk13 0 0 c2 B2
    have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hW1) (V.smul_mem _ hW2)
    have hW2_eq : W * W = 0 := by
      have hW_blk : W = blk13 0 0 (s • c1 + t • c2) (s • B1 + t • B2) := by
        simp only [W, blk13_smul, blk13_add, smul_zero, add_zero, mul_zero]
      rw [hW_blk, blk13_mul]
      have hBsq : (s • B1 + t • B2) * (s • B1 + t • B2) = 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          h11, h12, h21, h22]; simp
      have hBc : (s • B1 + t • B2) *ᵥ (s • c1 + t • c2) = 0 := by
        have h1 : outerMat u1 v1 *ᵥ (s • c1 + t • c2) = (s * (v1 ⬝ᵥ c1) + t * (v1 ⬝ᵥ c2)) • u1 := by
          ext k; simp [outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        have h2 : outerMat u2 v2 *ᵥ (s • c1 + t • c2) = (β * (s * (v2 ⬝ᵥ c1) + t * (v2 ⬝ᵥ c2))) • u1 := by
          ext k; simp [outerMat, ← hβ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        rw [Matrix.add_mulVec, mat_smul_mulVec, mat_smul_mulVec, hB1_eq, hB2_eq, h1, h2,
          smul_smul, smul_smul, ← add_smul]
        have hcoef : s * (s * (v1 ⬝ᵥ c1) + t * (v1 ⬝ᵥ c2)) + t * (β * (s * (v2 ⬝ᵥ c1) + t * (v2 ⬝ᵥ c2))) = 0 := by
          linear_combination hq
        rw [hcoef, zero_smul]
      rw [← blk13_zero, hBsq, hBc]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
    exact ⟨W, W, hW_mem, hW_mem, hW_ne s t hst, hW_ne s t hst, hW2_eq, hW2_eq⟩

/-- Helper for Case I `(0, 2)`: when `dim W_B = 2` and `dim (W_B · W_B) = 1`, conjugate `A = E01`
    inside `M_3(ℂ)` and close all 4 subcases (`2a`, `2b`, `2c`, `2d`) cleanly! -/
private lemma mat4_case1_02_wb_one (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (c1 c2 : Fin 3 → ℂ) (hli_c : LinearIndependent ℂ ![c1, c2])
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB_01 : B 0 1 = 0)
    (hX : blk13 1 0 0 0 ∈ V)
    (hW1 : blk13 0 0 c1 ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] ∈ V)
    (hW2 : blk13 0 0 c2 B ∈ V) :
    ∃ A' B' : Matrix (Fin 4) (Fin 4) ℂ, A' ∈ V ∧ B' ∈ V ∧ A' ≠ 0 ∧ B' ≠ 0 ∧ A' * B' = 0 ∧ B' * A' = 0 := by
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  let X := blk13 1 0 0 0; let W1 := blk13 0 0 c1 A3; let W2 := blk13 0 0 c2 B
  have hW1_ne : W1 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
    have h12 : W1 (0 : Fin 3).succ (1 : Fin 3).succ = 0 := congr_fun (congr_fun h0 (0 : Fin 3).succ) (1 : Fin 3).succ
    change (1 : ℂ) = 0 at h12; exact h12)
  have hc1_ne : c1 ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.mp hli_c ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0; simp at this
  have hW2_ne : W2 ≠ 0 := fun h0 => by
    have hc2 : c2 = 0 := by ext i; simpa [W2, blk13_succ_zero] using congr_fun (congr_fun h0 i.succ) 0
    have := Fintype.linearIndependent_iff.mp hli_c ![0, 1] (by simp [Fin.sum_univ_two, hc2]) 1; simp at this
  have hli3 : LinearIndependent ℂ ![X, blk13 0 0 c1 0, blk13 0 0 c2 0] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_three, X, blk13_zero_zero] using congr_fun (congr_fun ha 0) 0
    have h12 := Fintype.linearIndependent_iff.mp hli_c ![a 1, a 2] (by
      ext i; simpa [Fin.sum_univ_three, Fin.sum_univ_two, ha0, X, blk13_succ_zero] using congr_fun (congr_fun ha i.succ) 0)
    intro i; fin_cases i; exact ha0; exact h12 0; exact h12 1
  let S3 := Submodule.span ℂ (Set.range ![X, blk13 0 0 c1 0, blk13 0 0 c2 0])
  have hS3_le : S3 ≤ prodSubspace V := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · dsimp only [Matrix.cons_val_zero]; change blk13 1 0 0 0 ∈ _; rw [← blk13_E00_mul 1 0 0 0]; exact mul_mem_prodSubspace hX hX
    · dsimp only [Matrix.cons_val_one]; rw [← blk13_mul_E00 0 0 c1 A3]; exact mul_mem_prodSubspace hW1 hX
    · dsimp only [Matrix.cons_val_two]; rw [← blk13_mul_E00 0 0 c2 B]; exact mul_mem_prodSubspace hW2 hX
  have hdimS3 : Module.finrank ℂ S3 = 3 := by rw [finrank_span_eq_card hli3]; simp
  let br : prodSubspace V →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun M => Matrix.of fun i j => M.val i.succ j.succ
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hS3_ker : S3.comap (prodSubspace V).subtype ≤ LinearMap.ker br := by
    intro M hM; rw [LinearMap.mem_ker]; ext i j
    change M.val i.succ j.succ = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (show M.val ∈ S3 from hM)
    · rintro _ ⟨k, rfl⟩; fin_cases k <;> rfl
    · rfl
    · intro _ _ _ _ ha hb; simp [ha, hb]
    · intro t _ _ ha; simp [ha]
  have hdim_S3c : Module.finrank ℂ (S3.comap (prodSubspace V).subtype) = 3 := by
    have hmap : (S3.comap (prodSubspace V).subtype).map (prodSubspace V).subtype = S3 :=
      Submodule.map_comap_eq_self (by simpa using hS3_le)
    have h1 := (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (S3.comap (prodSubspace V).subtype)).finrank_eq
    rw [hmap, hdimS3] at h1; exact h1
  have hbr_le1 : Module.finrank ℂ (LinearMap.range br) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker br
    have hk := Submodule.finrank_mono hS3_ker; rw [hdim_S3c] at hk; omega
  -- If `c1 1 = 0`, then `W1 * W1 = 0` immediately!
  by_cases hc11 : c1 1 = 0
  · have hW1sq : W1 * W1 = 0 := by
      rw [← blk13_zero, blk13_mul]; apply blk13_ext
      · simp
      · simp
      · ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc11]
      · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [A3, outerMat]
    exact ⟨W1, W1, hW1, hW1, hW1_ne, hW1_ne, hW1sq, hW1sq⟩
  · -- `c1 1 ≠ 0`: check if `dim (range br) = 0` (impossible if `A3*B, B*A3, B^2` not all 0; if all 0, `mat4_case1_02_wb_zero`!).
    by_cases hbr0 : Module.finrank ℂ (LinearMap.range br) = 0
    · have hbot := Submodule.finrank_eq_zero.mp hbr0
      have hAB0 : A3 * B = 0 := by
        have hm : br ⟨W1 * W2, mul_mem_prodSubspace hW1 hW2⟩ ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨_, rfl⟩
        rw [Submodule.mem_bot] at hm; ext i j
        have hmij : (W1 * W2) i.succ j.succ = 0 := congr_fun (congr_fun hm i) j
        simpa [W1, W2, blk13_mul, outerMat, blk13_succ_succ] using hmij
      have hBA0 : B * A3 = 0 := by
        have hm : br ⟨W2 * W1, mul_mem_prodSubspace hW2 hW1⟩ ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨_, rfl⟩
        rw [Submodule.mem_bot] at hm; ext i j
        have hmij : (W2 * W1) i.succ j.succ = 0 := congr_fun (congr_fun hm i) j
        simpa [W1, W2, blk13_mul, outerMat, blk13_succ_succ] using hmij
      have hBB0 : B * B = 0 := by
        have hm : br ⟨W2 * W2, mul_mem_prodSubspace hW2 hW2⟩ ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨_, rfl⟩
        rw [Submodule.mem_bot] at hm; ext i j
        have hmij : (W2 * W2) i.succ j.succ = 0 := congr_fun (congr_fun hm i) j
        simpa [W2, blk13_mul, outerMat, blk13_succ_succ] using hmij
      by_cases hB0 : B = 0
      · have hW2sq : W2 * W2 = 0 := by rw [← blk13_zero, blk13_mul, hB0]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
        exact ⟨W2, W2, hW2, hW2, hW2_ne, hW2_ne, hW2sq, hW2sq⟩
      · have hli_B : LinearIndependent ℂ ![A3, B] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, A3, hB_01] using congr_fun (congr_fun ha 0) 1
          have ha1 : a 1 = 0 := by
            simp [Fin.sum_univ_two, ha0] at ha; exact ha.resolve_right hB0
          intro i; fin_cases i; exact ha0; exact ha1
        have hAA0 : A3 * A3 = 0 := by
          ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A3]
        exact mat4_case1_02_wb_zero V c1 c2 A3 B hli_B hW1 hW2 hAA0 hAB0 hBA0 hBB0
    · -- `dim (range br) = 1`, so `ker br = S3` AND any two elements of `range br` are proportional!
      have hbr1 : Module.finrank ℂ (LinearMap.range br) = 1 := by omega
      have hker_eq : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M ∈ prodSubspace V →
          (∀ i j : Fin 3, M i.succ j.succ = 0) → M ∈ S3 := by
        intro M hM h0
        have hdim_ker : Module.finrank ℂ (LinearMap.ker br) = 3 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker br
          have hk := Submodule.finrank_mono hS3_ker; rw [hdim_S3c] at hk; omega
        have heq_sub : S3.comap (prodSubspace V).subtype = LinearMap.ker br :=
          Submodule.eq_of_le_of_finrank_eq hS3_ker (by rw [hdim_S3c, hdim_ker])
        have hM_ker : (⟨M, hM⟩ : prodSubspace V) ∈ LinearMap.ker br := by rw [LinearMap.mem_ker]; ext i j; exact h0 i j
        rw [← heq_sub] at hM_ker; exact hM_ker
      have hcol_in_span : ∀ v : Fin 3 → ℂ, blk13 0 0 v 0 ∈ prodSubspace V →
          v ∈ Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) := by
        intro v hv
        have hvS : blk13 0 0 v 0 ∈ S3 := hker_eq _ hv (fun i j => rfl)
        rw [Submodule.mem_span_range_iff_exists_fun] at hvS; rcases hvS with ⟨a, ha⟩
        rw [Submodule.mem_span_pair]; refine ⟨a 1, a 2, ?_⟩
        ext i; simpa [Fin.sum_univ_three, X, blk13_succ_zero] using congr_fun (congr_fun ha i.succ) 0
      -- Since `W1^2 = blk13 0 0 (c1 1 • e0) 0 ∈ prodSubspace V` and `c1 1 ≠ 0`, `e0 ∈ span{c1, c2}`!
      have he0_in : (Pi.single 0 1 : Fin 3 → ℂ) ∈ Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) := by
        have hW1sq : W1 * W1 = blk13 0 0 (c1 1 • Pi.single 0 1) 0 := by
          rw [blk13_mul]; apply blk13_ext
          · simp
          · simp
          · ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;> simp [A3, outerMat]
        have hmem := hcol_in_span (c1 1 • Pi.single 0 1) (hW1sq ▸ mul_mem_prodSubspace hW1 hW1)
        have := (Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ))).smul_mem (c1 1)⁻¹ hmem
        simpa [smul_smul, inv_mul_cancel₀ hc11] using this
      -- Key observation: ANY vector `u = ![u0, 0, u2]` with `u2 ≠ 0` CANNOT lie in `span{c1, c2}`,
      -- because `e0 ∈ span{c1, c2}` and `u ∈ span{c1, c2}` would make `span{c1, c2} = span{e0, e2}`, forcing `c1 1 = 0`!
      have hno_e2 : ∀ u : Fin 3 → ℂ, u 1 = 0 → u 2 ≠ 0 →
          u ∉ Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) := by
        intro u hu1 hu2 hu_in
        have hli_eu : LinearIndependent ℂ ![(Pi.single 0 1 : Fin 3 → ℂ), u] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha1 : a 1 = 0 := (mul_eq_zero.mp (by simpa [Fin.sum_univ_two] using congr_fun ha 2)).resolve_right hu2
          have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, ha1] using congr_fun ha 0
          intro i; fin_cases i; exact ha0; exact ha1
        have hdim_c : Module.finrank ℂ (Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ))) = 2 := by
          have hset : Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) = Submodule.span ℂ (Set.range ![c1, c2]) := by
            congr 1; exact range_vec2_p2 _ _
          rw [hset, finrank_span_eq_card hli_c]; simp
        have hle : Submodule.span ℂ (Set.range ![(Pi.single 0 1 : Fin 3 → ℂ), u]) ≤
            Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact he0_in; exact hu_in
        have heq : Submodule.span ℂ (Set.range ![(Pi.single 0 1 : Fin 3 → ℂ), u]) =
            Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) :=
          Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli_eu, hdim_c]; simp)
        have hc1_in : c1 ∈ Submodule.span ℂ (Set.range ![(Pi.single 0 1 : Fin 3 → ℂ), u]) :=
          heq ▸ Submodule.subset_span (Or.inl rfl)
        rw [Submodule.mem_span_range_iff_exists_fun] at hc1_in; rcases hc1_in with ⟨a, ha⟩
        exact hc11 (by simpa [Fin.sum_univ_two, hu1] using (congr_fun ha 1).symm)
      -- Helper: any two of `{A3*B, B*A3, B*B}` have all `2 × 2` entry minors `= 0`!
      have hminor : ∀ M1 M2 : Matrix (Fin 3) (Fin 3) ℂ,
          M1 ∈ LinearMap.range br → M2 ∈ LinearMap.range br →
          ∀ i₁ j₁ i₂ j₂ : Fin 3, M1 i₁ j₁ * M2 i₂ j₂ - M1 i₂ j₂ * M2 i₁ j₁ = 0 := by
        intro M1 M2 hM1 hM2 i₁ j₁ i₂ j₂
        by_cases h1 : M1 = 0; · simp [h1]
        · have hsp : LinearMap.range br = Submodule.span ℂ {M1} :=
            (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1))
              (by rw [finrank_span_singleton h1, hbr1])).symm
          rw [hsp, Submodule.mem_span_singleton] at hM2; rcases hM2 with ⟨α, rfl⟩; simp; ring
      have hAB_rg : A3 * B ∈ LinearMap.range br := ⟨⟨W1 * W2, mul_mem_prodSubspace hW1 hW2⟩, by
        ext i j; change (W1 * W2) i.succ j.succ = (A3 * B) i j
        simp [W1, W2, blk13_mul, outerMat, blk13_succ_succ]⟩
      have hBA_rg : B * A3 ∈ LinearMap.range br := ⟨⟨W2 * W1, mul_mem_prodSubspace hW2 hW1⟩, by
        ext i j; change (W2 * W1) i.succ j.succ = (B * A3) i j
        simp [W1, W2, blk13_mul, outerMat, blk13_succ_succ]⟩
      have hBB_rg : B * B ∈ LinearMap.range br := ⟨⟨W2 * W2, mul_mem_prodSubspace hW2 hW2⟩, by
        ext i j; change (W2 * W2) i.succ j.succ = (B * B) i j
        simp [W2, blk13_mul, outerMat, blk13_succ_succ]⟩
      -- Note `A3*B` has only row 0 (`[B 1 0, B 1 1, B 1 2]`), `B*A3` has only col 1 (`[B 0 0, B 1 0, B 2 0]ᵀ`)!
      -- Check Case 2a (`A3*B ≠ 0 ∧ B*A3 ≠ 0`): impossible because diagonal of `B^2` forces `B 0 0 = B 1 1 = 0`!
      by_cases hAB : A3 * B = 0
      · -- `A3 * B = 0` ⇒ row 1 of `B` is `0`: `B 1 0 = B 1 1 = B 1 2 = 0`!
        have hB10 : B 1 0 = 0 := by have h := congr_fun (congr_fun hAB 0) 0; rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [A3] using h
        have hB11 : B 1 1 = 0 := by have h := congr_fun (congr_fun hAB 0) 1; rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [A3] using h
        have hB12 : B 1 2 = 0 := by have h := congr_fun (congr_fun hAB 0) 2; rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [A3] using h
        by_cases hBA : B * A3 = 0
        · -- Case 2d (`A3*B = 0 ∧ B*A3 = 0`): also `B 0 0 = B 2 0 = 0`, so `B = ![![0, 0, b02], ![0, 0, 0], ![0, b21, b22]]`!
          have hB00 : B 0 0 = 0 := by have h := congr_fun (congr_fun hBA 0) 1; rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [A3] using h
          have hB20 : B 2 0 = 0 := by have h := congr_fun (congr_fun hBA 2) 1; rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [A3] using h
          let b02 := B 0 2; let b21 := B 2 1; let b22 := B 2 2
          have hB_eq : B = ![![0, 0, b02], ![0, 0, 0], ![0, b21, b22]] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hB00, hB_01, hB10, hB11, hB12, hB20, b02, b21, b22]
          by_cases hb22 : b22 = 0
          · -- Subcase 2d-0 (`b22 = 0`): `B^2 = b02*b21*E01`, and `W2*W1 = blk13 0 0 ![b02*c1 2, 0, b21*c1 1] 0`!
            have hW21 : W2 * W1 = blk13 0 0 ![b02 * c1 2, 0, b21 * c1 1] 0 := by
              rw [blk13_mul, hBA]; apply blk13_ext
              · simp
              · simp
              · ext i; fin_cases i <;> simp [hB_eq, hb22, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              · simp [outerMat_eq_zero_iff]
            have hmem := hcol_in_span _ (hW21 ▸ mul_mem_prodSubspace hW2 hW1)
            have hb21 : b21 = 0 := by
              by_contra hne
              exact hno_e2 ![b02 * c1 2, 0, b21 * c1 1] rfl (mul_ne_zero hne hc11) hmem
            -- Now `B = b02 E02`, so `A3*A3 = A3*B = B*A3 = B*B = 0`!
            have hBB0 : B * B = 0 := by
              ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, hB_eq]; fin_cases i <;> fin_cases j <;> simp [hb22, hb21]
            by_cases hB0 : B = 0
            · have hW2sq : W2 * W2 = 0 := by rw [← blk13_zero, blk13_mul, hB0]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
              exact ⟨W2, W2, hW2, hW2, hW2_ne, hW2_ne, hW2sq, hW2sq⟩
            · have hli_B : LinearIndependent ℂ ![A3, B] := by
                rw [Fintype.linearIndependent_iff]; intro a ha
                have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, A3, hB_01] using congr_fun (congr_fun ha 0) 1
                have ha1 : a 1 = 0 := by
                  simp [Fin.sum_univ_two, ha0] at ha; exact ha.resolve_right hB0
                intro i; fin_cases i; exact ha0; exact ha1
              have hAA0 : A3 * A3 = 0 := by
                ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A3]
              exact mat4_case1_02_wb_zero V c1 c2 A3 B hli_B hW1 hW2 hAA0 hAB hBA hBB0
          · -- Subcase 2d-1 (`b22 ≠ 0`): rescale `W2' := b22⁻¹ • W2 + (b22⁻¹ * b02 * b21) • W1` so `B' = [p, 0, 1]ᵀ [0, q, 1]`!
            let p := b02 / b22; let q := b21 / b22
            let W2' := b22⁻¹ • W2 + (p * q) • W1
            have hW2'_mem : W2' ∈ V := V.add_mem (V.smul_mem _ hW2) (V.smul_mem _ hW1)
            let c2' := b22⁻¹ • c2 + (p * q) • c1
            let B' : Matrix (Fin 3) (Fin 3) ℂ := ![![0, p * q, p], ![0, 0, 0], ![0, q, 1]]
            have hW2'_eq : W2' = blk13 0 0 c2' B' := by
              rw [show W2' = b22⁻¹ • blk13 0 0 c2 B + (p * q) • blk13 0 0 c1 A3 from rfl,
                blk13_smul, blk13_smul, blk13_add]
              apply blk13_ext
              · simp
              · simp
              · rfl
              · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                fin_cases i <;> fin_cases j <;> simp [hB_eq, A3, B', p, q] <;> field_simp [hb22]
            have hW21' : W2' * W1 = blk13 0 0 ((q * c1 1 + c1 2) • ![p, 0, 1]) 0 := by
              rw [hW2'_eq, blk13_mul]; apply blk13_ext
              · simp
              · simp
              · ext i; fin_cases i
                · simp [B', Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
                · simp [B', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
                · simp [B', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
                fin_cases i <;> fin_cases j <;> simp [B', A3, outerMat]
            have hqc1 : q * c1 1 + c1 2 = 0 := by
              by_contra hne
              have hmem := hcol_in_span _ (hW21' ▸ mul_mem_prodSubspace hW2'_mem hW1)
              have hmem' := (Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ))).smul_mem (q * c1 1 + c1 2)⁻¹ hmem
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem'
              exact hno_e2 ![p, 0, 1] rfl (one_ne_zero : (1 : ℂ) ≠ 0) hmem'
            have hW21_0 : W2' * W1 = 0 := by rw [hW21', hqc1, zero_smul, blk13_zero]
            have hW12_0 : W1 * W2' = blk13 0 0 (c2' 1 • Pi.single 0 1) 0 := by
              rw [hW2'_eq, blk13_mul]; apply blk13_ext
              · simp
              · simp
              · ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
                fin_cases i <;> fin_cases j <;> simp [A3, B', outerMat]
            -- Express `e0 ∈ span{c1, c2}` ⇒ `c1 1 • c2' - c2' 1 • c1 = lam • e0` with `lam ≠ 0`!
            have he0_in' : (Pi.single 0 1 : Fin 3 → ℂ) ∈ Submodule.span ℂ ({c1, c2'} : Set (Fin 3 → ℂ)) := by
              rw [Submodule.mem_span_pair] at he0_in ⊢
              rcases he0_in with ⟨α, β, hαβ⟩
              refine ⟨α - β * b22 * (p * q), β * b22, ?_⟩
              ext i; have hi := congr_fun hαβ i
              simp only [c2', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
              have hmul : b22 * b22⁻¹ = 1 := mul_inv_cancel₀ hb22; linear_combination hi + β * c2 i * hmul
            rw [Submodule.mem_span_pair] at he0_in'; rcases he0_in' with ⟨α, β, hαβ⟩
            have hβ_ne : β ≠ 0 := fun h0 => hc11 (by
              have h1 := congr_fun hαβ 1; simp [h0] at h1
              have hα_ne : α ≠ 0 := fun hα0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [h0, hα0] using congr_fun hαβ 0)
              exact h1.resolve_left hα_ne)
            -- Let `lam := β⁻¹ * c1 1 ≠ 0`, `K' := c1 1 • W2' - c2' 1 • W1`, `A' := lam • W1 + (c2' 1 * c1 1) • X`!
            -- Notice `c1 1 • c2' - c2' 1 • c1 = (β⁻¹ * c1 1) • e0`!
            have hcomb_c : c1 1 • c2' - c2' 1 • c1 = (β⁻¹ * c1 1) • Pi.single 0 1 := by
              have h1 : α * c1 1 + β * c2' 1 = 0 := by simpa using congr_fun hαβ 1
              ext i; have hi := congr_fun hαβ i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              apply mul_left_cancel₀ hβ_ne; field_simp [hβ_ne]
              linear_combination c1 1 * hi - c1 i * h1
            let lam := β⁻¹ * c1 1
            have hlam_ne : lam ≠ 0 := mul_ne_zero (inv_ne_zero hβ_ne) hc11
            let A' := lam • W1 + (c2' 1 * c1 1) • X
            let K' := c1 1 • W2' - c2' 1 • W1
            have hA'_mem : A' ∈ V := V.add_mem (V.smul_mem _ hW1) (V.smul_mem _ hX)
            have hK'_mem : K' ∈ V := V.sub_mem (V.smul_mem _ hW2'_mem) (V.smul_mem _ hW1)
            have hA'_ne : A' ≠ 0 := fun h0 => hlam_ne (by
              have h12 := congr_fun (congr_fun h0 (0 : Fin 3).succ) (1 : Fin 3).succ
              change lam * 1 + c2' 1 * c1 1 * 0 = 0 at h12; simpa using h12)
            have hK'_ne : K' ≠ 0 := fun h0 => hc11 (by
              have h33 := congr_fun (congr_fun h0 (2 : Fin 3).succ) (2 : Fin 3).succ
              rw [show K' = c1 1 • blk13 0 0 c2' B' - c2' 1 • blk13 0 0 c1 A3 from by rw [← hW2'_eq]] at h33
              change c1 1 * 1 - c2' 1 * 0 = 0 at h33; simpa using h33)
            have hW1sq : W1 * W1 = blk13 0 0 (c1 1 • Pi.single 0 1) 0 := by
              rw [blk13_mul]; apply blk13_ext
              · simp
              · simp
              · ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              · ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
                fin_cases i <;> fin_cases j <;> simp [A3, outerMat]
            have hAB' : A' * K' = 0 := by
              have hXW2' : X * W2' = 0 := by rw [hW2'_eq, blk13_E00_mul, blk13_zero]
              have hXW1 : X * W1 = 0 := by rw [blk13_E00_mul, blk13_zero]
              have hXK' : X * K' = 0 := by
                simp only [K', Matrix.mul_sub, Matrix.mul_smul, hXW2', hXW1, smul_zero, sub_self]
              have hW1K' : W1 * K' = 0 := by
                simp only [K', Matrix.mul_sub, Matrix.mul_smul, hW12_0, hW1sq, blk13_smul]
                rw [sub_eq_zero]; apply blk13_ext <;> simp [smul_smul, mul_comm]
              simp only [A', Matrix.add_mul, Matrix.smul_mul, hW1K', hXK', smul_zero, add_zero]
            have hBA' : K' * A' = 0 := by
              have hK'W1 : K' * W1 = -(c2' 1 * c1 1) • blk13 0 0 (Pi.single 0 1) 0 := by
                simp only [K', Matrix.sub_mul, Matrix.smul_mul, hW21_0, hW1sq, smul_zero, zero_sub]
                ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
                · simp [blk13_zero_zero]
                · simp [blk13_zero_succ]
                · simp [blk13_succ_zero]; ring
                · simp [blk13_succ_succ]
              have hK'X : K' * X = lam • blk13 0 0 (Pi.single 0 1) 0 := by
                have hW2'X : W2' * X = blk13 0 0 c2' 0 := by rw [hW2'_eq, blk13_mul_E00]
                have hW1X : W1 * X = blk13 0 0 c1 0 := blk13_mul_E00 0 0 c1 A3
                rw [show K' * X = c1 1 • (W2' * X) - c2' 1 • (W1 * X) by simp only [K', Matrix.sub_mul, Matrix.smul_mul]]
                rw [hW2'X, hW1X, sub_eq_add_neg, ← neg_smul, blk13_smul, blk13_smul, blk13_smul, blk13_add]
                apply blk13_ext <;> simp
                simpa [sub_eq_add_neg, neg_smul] using hcomb_c
              simp only [A', Matrix.mul_add, Matrix.mul_smul, hK'W1, hK'X, smul_smul, ← add_smul]
              rw [show lam * -(c2' 1 * c1 1) + c2' 1 * c1 1 * lam = 0 by ring, zero_smul]
            exact ⟨A', K', hA'_mem, hK'_mem, hA'_ne, hK'_ne, hAB', hBA'⟩
        · -- Case 2b (`A3*B = 0, B*A3 ≠ 0`): `B 2 0 ≠ 0`, scale `B 2 0 = 1`, shift `W2' = W2 + (p*b21) • W1` ⇒ `(W2')^2 = 0`!
          have hBA_cols : ∀ i j : Fin 3, (B * A3) i j = if j = 1 then B i 0 else 0 := fun i j => by
            rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A3]
          have hB00_20 : B 0 0 ≠ 0 ∨ B 2 0 ≠ 0 := by
            by_contra h0; push Not at h0; apply hBA; ext i j
            rw [hBA_cols]; fin_cases i <;> fin_cases j <;> simp [h0.1, hB10, h0.2]
          -- Every entry of `B*B` outside col 1 must vanish (since `B*A3` has only col 1 nonzero and `dim range br = 1`)!
          have hBB_off1 : ∀ i j : Fin 3, j ≠ 1 → (B * B) i j = 0 := by
            intro i j hj
            rcases hB00_20 with h00 | h20
            · have hm := hminor (B * A3) (B * B) hBA_rg hBB_rg 0 1 i j
              rw [hBA_cols 0 1, hBA_cols i j] at hm; simp [hj] at hm
              exact hm.resolve_left h00
            · have hm := hminor (B * A3) (B * B) hBA_rg hBB_rg 2 1 i j
              rw [hBA_cols 2 1, hBA_cols i j] at hm; simp [hj] at hm
              exact hm.resolve_left h20
          have h00_sq : B 0 0 ^ 2 + B 0 2 * B 2 0 = 0 := by
            have := hBB_off1 0 0 (by decide)
            simp [Matrix.mul_apply, Fin.sum_univ_three, hB_01, hB10] at this; linear_combination this
          have h20_ne : B 2 0 ≠ 0 := fun h20 => by
            rw [h20, mul_zero, add_zero] at h00_sq
            exact hB00_20.elim (fun h00 => h00 (sq_eq_zero_iff.mp h00_sq)) (fun h => h h20)
          have htr0 : B 0 0 + B 2 2 = 0 := by
            have := hBB_off1 2 0 (by decide)
            simp [Matrix.mul_apply, Fin.sum_univ_three, hB10] at this
            exact (mul_eq_zero.mp (by linear_combination this)).resolve_left h20_ne
          -- Rescale `W2' := (B 2 0)⁻¹ • W2 + ((B 2 0)⁻¹ * B 0 0 * ((B 2 0)⁻¹ * B 2 1)) • W1`!
          let p := B 0 0 / B 2 0; let q := B 2 1 / B 2 0
          have hB02_eq : B 0 2 / B 2 0 = -(p ^ 2) := by
            dsimp only [p]; field_simp [h20_ne]; linear_combination h00_sq
          have hB22_eq : B 2 2 / B 2 0 = -p := by
            dsimp only [p]; field_simp [h20_ne]; linear_combination htr0
          let W2' := (B 2 0)⁻¹ • W2 + (p * q) • W1
          have hW2'_mem : W2' ∈ V := V.add_mem (V.smul_mem _ hW2) (V.smul_mem _ hW1)
          have hW2'_ne : W2' ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
            have h31 := congr_fun (congr_fun h0 (2 : Fin 3).succ) (0 : Fin 3).succ
            change (B 2 0)⁻¹ * B 2 0 + p * q * 0 = 0 at h31
            simp [inv_mul_cancel₀ h20_ne] at h31)
          let c2' := (B 2 0)⁻¹ • c2 + (p * q) • c1
          let B' : Matrix (Fin 3) (Fin 3) ℂ := ![![p, p * q, -(p ^ 2)], ![0, 0, 0], ![1, q, -p]]
          have hW2'_eq : W2' = blk13 0 0 c2' B' := by
            rw [show W2' = (B 2 0)⁻¹ • blk13 0 0 c2 B + (p * q) • blk13 0 0 c1 A3 from rfl,
              blk13_smul, blk13_smul, blk13_add]
            apply blk13_ext
            · simp
            · simp
            · rfl
            · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              fin_cases i <;> fin_cases j <;>
                simp [A3, B', hB_01, hB10, hB11, hB12, p, q, ← hB02_eq, ← hB22_eq, inv_mul_cancel₀ h20_ne] <;> ring
          have hB'sq : B' * B' = 0 := by
            ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [B'] <;> ring
          have hW2'sq : W2' * W2' = blk13 0 0 ((c2' 0 + q * c2' 1 - p * c2' 2) • ![p, 0, 1]) 0 := by
            rw [hW2'_eq, blk13_mul, hB'sq]; apply blk13_ext
            · simp
            · simp
            · ext i; fin_cases i <;> simp [B', Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
            · simp [outerMat_eq_zero_iff]
          have hcoef0 : c2' 0 + q * c2' 1 - p * c2' 2 = 0 := by
            by_contra hne
            have hmem := hcol_in_span _ (hW2'sq ▸ mul_mem_prodSubspace hW2'_mem hW2'_mem)
            have hmem' := (Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ))).smul_mem (c2' 0 + q * c2' 1 - p * c2' 2)⁻¹ hmem
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem'
            exact hno_e2 ![p, 0, 1] rfl (one_ne_zero : (1 : ℂ) ≠ 0) hmem'
          have hW2'0 : W2' * W2' = 0 := by rw [hW2'sq, hcoef0, zero_smul, blk13_zero]
          exact ⟨W2', W2', hW2'_mem, hW2'_mem, hW2'_ne, hW2'_ne, hW2'0, hW2'0⟩
      · -- `A3 * B ≠ 0`! Check `B * A3 = 0` (Case 2c) vs `B * A3 ≠ 0` (Case 2a, impossible!).
        have hAB_rows : ∀ i j : Fin 3, (A3 * B) i j = if i = 0 then B 1 j else 0 := fun i j => by
          rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A3]
        have hBA_cols : ∀ i j : Fin 3, (B * A3) i j = if j = 1 then B i 0 else 0 := fun i j => by
          rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A3]
        by_cases hBA : B * A3 = 0
        · -- Case 2c (`B*A3 = 0, A3*B ≠ 0`): `B 0 0 = B 1 0 = B 2 0 = 0`, `B 1 2 ≠ 0`, shift `W2' ⇒ (W2')^2 = 0`!
          have hB00 : B 0 0 = 0 := by simpa [hBA_cols 0 1] using congr_fun (congr_fun hBA 0) 1
          have hB10 : B 1 0 = 0 := by simpa [hBA_cols 1 1] using congr_fun (congr_fun hBA 1) 1
          have hB20 : B 2 0 = 0 := by simpa [hBA_cols 2 1] using congr_fun (congr_fun hBA 2) 1
          have hB11_12 : B 1 1 ≠ 0 ∨ B 1 2 ≠ 0 := by
            by_contra h0; push Not at h0; apply hAB; ext i j
            rw [hAB_rows]; fin_cases i <;> fin_cases j <;> simp [hB10, h0.1, h0.2]
          have hBB_off0 : ∀ i j : Fin 3, i ≠ 0 → (B * B) i j = 0 := by
            intro i j hi
            rcases hB11_12 with h11 | h12
            · have hm := hminor (A3 * B) (B * B) hAB_rg hBB_rg 0 1 i j
              rw [hAB_rows 0 1, hAB_rows i j] at hm; simp [hi] at hm; exact hm.resolve_left h11
            · have hm := hminor (A3 * B) (B * B) hAB_rg hBB_rg 0 2 i j
              rw [hAB_rows 0 2, hAB_rows i j] at hm; simp [hi] at hm; exact hm.resolve_left h12
          have h11_sq : B 1 1 ^ 2 + B 1 2 * B 2 1 = 0 := by
            have := hBB_off0 1 1 (by decide)
            simp [Matrix.mul_apply, Fin.sum_univ_three, hB10] at this; linear_combination this
          have h12_ne : B 1 2 ≠ 0 := fun h12 => by
            rw [h12, zero_mul, add_zero] at h11_sq
            exact hB11_12.elim (fun h11 => h11 (sq_eq_zero_iff.mp h11_sq)) (fun h => h h12)
          have htr0 : B 1 1 + B 2 2 = 0 := by
            have := hBB_off0 1 2 (by decide)
            simp [Matrix.mul_apply, Fin.sum_univ_three, hB10] at this
            exact (mul_eq_zero.mp (by linear_combination this)).resolve_left h12_ne
          let q := B 1 1 / B 1 2; let r0 := B 0 2 / B 1 2
          have hB21_eq : B 2 1 / B 1 2 = -(q ^ 2) := by
            dsimp only [q]; field_simp [h12_ne]; linear_combination h11_sq
          have hB22_eq : B 2 2 / B 1 2 = -q := by
            dsimp only [q]; field_simp [h12_ne]; linear_combination htr0
          let W2' := (B 1 2)⁻¹ • W2 + (r0 * q) • W1
          have hW2'_mem : W2' ∈ V := V.add_mem (V.smul_mem _ hW2) (V.smul_mem _ hW1)
          have hW2'_ne : W2' ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by
            have h23 := congr_fun (congr_fun h0 (1 : Fin 3).succ) (2 : Fin 3).succ
            change (B 1 2)⁻¹ * B 1 2 + r0 * q * 0 = 0 at h23
            simp [inv_mul_cancel₀ h12_ne] at h23)
          let c2' := (B 1 2)⁻¹ • c2 + (r0 * q) • c1
          let B' : Matrix (Fin 3) (Fin 3) ℂ := ![![0, r0 * q, r0], ![0, q, 1], ![0, -(q ^ 2), -q]]
          have hW2'_eq : W2' = blk13 0 0 c2' B' := by
            rw [show W2' = (B 1 2)⁻¹ • blk13 0 0 c2 B + (r0 * q) • blk13 0 0 c1 A3 from rfl,
              blk13_smul, blk13_smul, blk13_add]
            apply blk13_ext
            · simp
            · simp
            · rfl
            · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              fin_cases i <;> fin_cases j <;>
                simp [A3, B', hB00, hB_01, hB10, hB20, q, r0, ← hB21_eq, ← hB22_eq, inv_mul_cancel₀ h12_ne] <;> ring
          have hB'sq : B' * B' = 0 := by
            ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [B'] <;> ring
          have hW2'sq : W2' * W2' = blk13 0 0 ((q * c2' 1 + c2' 2) • ![r0, 1, -q]) 0 := by
            rw [hW2'_eq, blk13_mul, hB'sq]; apply blk13_ext
            · simp
            · simp
            · ext i; fin_cases i <;> simp [B', Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
            · simp [outerMat_eq_zero_iff]
          by_cases hqc2 : q * c2' 1 + c2' 2 = 0
          · have hW2'0 : W2' * W2' = 0 := by rw [hW2'sq, hqc2, zero_smul, blk13_zero]
            exact ⟨W2', W2', hW2'_mem, hW2'_mem, hW2'_ne, hW2'_ne, hW2'0, hW2'0⟩
          · -- `![r0, 1, -q]` AND `e0` both lie in `span{c1, c2}` ⇒ `q * v 1 + v 2 = 0` for all `v ∈ span{c1, c2}` ⇒ contradiction!
            exfalso
            have hmem := hcol_in_span _ (hW2'sq ▸ mul_mem_prodSubspace hW2'_mem hW2'_mem)
            have hu_in : (![r0, 1, -q] : Fin 3 → ℂ) ∈ Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) := by
              have hmem' := (Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ))).smul_mem (q * c2' 1 + c2' 2)⁻¹ hmem
              rw [smul_smul, inv_mul_cancel₀ hqc2, one_smul] at hmem'
              exact hmem'
            have hli_eu : LinearIndependent ℂ ![(Pi.single 0 1 : Fin 3 → ℂ), ![r0, 1, -q]] := by
              rw [Fintype.linearIndependent_iff]; intro a ha
              have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun ha 1
              have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, ha1] using congr_fun ha 0
              intro i; fin_cases i; exact ha0; exact ha1
            have hdim_c : Module.finrank ℂ (Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ))) = 2 := by
              have hset : Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) = Submodule.span ℂ (Set.range ![c1, c2]) := by
                congr 1; exact range_vec2_p2 _ _
              rw [hset, finrank_span_eq_card hli_c]; simp
            have hle : Submodule.span ℂ (Set.range ![(Pi.single 0 1 : Fin 3 → ℂ), ![r0, 1, -q]]) ≤
                Submodule.span ℂ ({c1, c2} : Set (Fin 3 → ℂ)) := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact he0_in; exact hu_in
            have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli_eu, hdim_c]; simp)
            have hc2'_in : c2' ∈ Submodule.span ℂ (Set.range ![(Pi.single 0 1 : Fin 3 → ℂ), ![r0, 1, -q]]) := by
              rw [heq]; exact (Submodule.span ℂ _).add_mem ((Submodule.span ℂ _).smul_mem _ (Submodule.subset_span (Or.inr rfl)))
                ((Submodule.span ℂ _).smul_mem _ (Submodule.subset_span (Or.inl rfl)))
            rw [Submodule.mem_span_range_iff_exists_fun] at hc2'_in; rcases hc2'_in with ⟨a, ha⟩
            have h1 := congr_fun ha 1; have h2 := congr_fun ha 2
            simp [Fin.sum_univ_two] at h1 h2
            exact hqc2 (by linear_combination -q * h1 - h2)
        · -- Case 2a (`A3*B ≠ 0 ∧ B*A3 ≠ 0`): impossible!
          exfalso
          have hB10 : B 1 0 = 0 := by
            have hm := hminor (A3 * B) (B * A3) hAB_rg hBA_rg 0 0 1 1
            rw [hAB_rows 0 0, hAB_rows 1 1, hBA_cols 0 0, hBA_cols 1 1] at hm
            simp at hm; exact hm
          have hB12 : B 1 2 = 0 := by
            have hB00_20 : B 0 0 ≠ 0 ∨ B 2 0 ≠ 0 := by
              by_contra h0; push Not at h0; apply hBA; ext i j
              rw [hBA_cols]; fin_cases i <;> fin_cases j <;> simp [h0.1, hB10, h0.2]
            rcases hB00_20 with h00 | h20
            · have hm := hminor (A3 * B) (B * A3) hAB_rg hBA_rg 0 2 0 1
              rw [hAB_rows 0 2, hAB_rows 0 1, hBA_cols 0 2, hBA_cols 0 1] at hm; simp at hm
              exact hm.resolve_right h00
            · have hm := hminor (A3 * B) (B * A3) hAB_rg hBA_rg 0 2 2 1
              rw [hAB_rows 0 2, hAB_rows 2 1, hBA_cols 0 2, hBA_cols 2 1] at hm; simp at hm
              exact hm.resolve_right h20
          have hB11 : B 1 1 ≠ 0 := fun h11 => hAB (by
            ext i j; rw [hAB_rows]; fin_cases i <;> fin_cases j <;> simp [hB10, h11, hB12])
          have hB20 : B 2 0 = 0 := by
            have hm := hminor (A3 * B) (B * A3) hAB_rg hBA_rg 0 1 2 1
            rw [hAB_rows 0 1, hAB_rows 2 1, hBA_cols 0 1, hBA_cols 2 1] at hm; simp at hm
            exact hm.resolve_left hB11
          have hB00 : B 0 0 ≠ 0 := fun h00 => hBA (by
            ext i j; rw [hBA_cols]; fin_cases i <;> fin_cases j <;> simp [h00, hB10, hB20])
          -- Now `A3*B = B 1 1 • E01`, so `(B * B) 0 0 = 0` ⇒ `(B 0 0)^2 = 0`!
          have hm := hminor (A3 * B) (B * B) hAB_rg hBB_rg 0 1 0 0
          rw [hAB_rows 0 1, hAB_rows 0 0] at hm; simp [hB10] at hm
          have hBB00 : (B * B) 0 0 = 0 := hm.resolve_left hB11
          simp [Matrix.mul_apply, Fin.sum_univ_three, hB_01, hB10, hB20] at hBB00
          exact hB00 hBB00

/-- Helper: Conjugate any nonzero rank-1 nilpotent `A ∈ M_3(ℂ)` (`A = outerMat u v, v ⬝ᵥ u = 0`)
    to `E01 = ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]` via an invertible `Q ∈ GL_3(ℂ)` (`Q⁻¹ * A * Q = E01`). -/
private lemma exists_conj_E01_mat3 (u v : Fin 3 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hvu : v ⬝ᵥ u = 0) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ, IsUnit Q.det ∧
      Q⁻¹ * outerMat u v * Q = ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] := by
  let vFun : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => v ⬝ᵥ x, map_add' := fun _ _ => dotProduct_add _ _ _,
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hsurj : Function.Surjective vFun := by
    have hex : ∃ a : Fin 3, v a ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
    rcases hex with ⟨a, ha⟩; intro c
    refine ⟨(c * (v a)⁻¹) • Pi.single a 1, ?_⟩
    simp only [vFun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp [Pi.single_eq_same]; field_simp [ha]
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdim_k : Module.finrank ℂ (LinearMap.ker vFun) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker vFun
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; omega
  obtain ⟨w, hw_ker, hw_not⟩ : ∃ w ∈ LinearMap.ker vFun, w ∉ Submodule.span ℂ {u} := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show LinearMap.ker vFun ≤ Submodule.span ℂ {u} from hall)
    rw [finrank_span_singleton hu, hdim_k] at this; omega
  obtain ⟨z, hz1⟩ := hsurj 1
  have hli : LinearIndependent ℂ ![u, z, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc1 : c 1 = 0 := by
      have h1 := congr_arg vFun hc
      rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, map_zero] at h1
      have h0' : vFun (![u, z, w] 0) = 0 := hvu
      have h1' : vFun (![u, z, w] 1) = 1 := hz1
      have h2' : vFun (![u, z, w] 2) = 0 := hw_ker
      rw [h0', h1', h2'] at h1; simpa using h1
    have hc2 : c 2 = 0 := by
      by_contra h2; apply hw_not; rw [Submodule.mem_span_singleton]
      refine ⟨-(c 2)⁻¹ * c 0, ?_⟩; ext i; have hi := congr_fun hc i
      simp [Fin.sum_univ_three, hc1] at hi ⊢
      apply mul_left_cancel₀ h2; field_simp [h2]; linear_combination -hi
    have hc0 : c 0 = 0 := by
      simp [Fin.sum_univ_three, hc1, hc2] at hc; exact hc.resolve_right hu
    intro i; fin_cases i; exact hc0; exact hc1; exact hc2
  let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![u, z, w] j) i
  have hQ : IsUnit Q.det := isUnit_det_of_cols_li _ _ _ hli
  let E01_3 : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  refine ⟨Q, hQ, ?_⟩
  change Q⁻¹ * outerMat u v * Q = E01_3
  apply mat_mul_left_injective hQ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, outerMat_mul_mat]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [outerMat, Q, E01_3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  all_goals first
    | exact Or.inr (by simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hvu)
    | (have h1 : v 0 * z 0 + v 1 * z 1 + v 2 * z 2 = 1 := by simpa [vFun, dotProduct, Fin.sum_univ_three] using hz1;
       linear_combination u _ * h1)
    | exact Or.inr (by simpa [vFun, dotProduct, Fin.sum_univ_three, mul_comm] using hw_ker)

/-- Case I `(0, 2)`: `X = blk13 1 0 0 0`, `W1 = blk13 0 0 c1 B1`, `W2 = blk13 0 0 c2 B2`
    (`c1, c2` linearly independent) with `dim(V · V) ≤ 4` ⇒ `∃ A B ∈ V, A, B ≠ 0 ∧ A*B = B*A = 0`. -/
private lemma mat4_case1_02 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (c1 c2 : Fin 3 → ℂ) (hli_c : LinearIndependent ℂ ![c1, c2])
    (B1 B2 : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : blk13 1 0 0 0 ∈ V) (hW1 : blk13 0 0 c1 B1 ∈ V) (hW2 : blk13 0 0 c2 B2 ∈ V) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
  let X := blk13 1 0 0 0; let W1 := blk13 0 0 c1 B1; let W2 := blk13 0 0 c2 B2
  -- If `B1, B2` are linearly dependent, pick nonzero `W = s W1 + t W2` with B-block `0` ⇒ `W^2 = 0`!
  by_cases hli_B : LinearIndependent ℂ ![B1, B2]
  · -- `B1, B2` linearly independent. Check `dim (range br)` (at most `1` since `X, W1*X, W2*X` give 3 dims in `ker br`)!
    have hli3 : LinearIndependent ℂ ![X, blk13 0 0 c1 0, blk13 0 0 c2 0] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_three, X, blk13_zero_zero] using congr_fun (congr_fun ha 0) 0
      have h12 := Fintype.linearIndependent_iff.mp hli_c ![a 1, a 2] (by
        ext i; simpa [Fin.sum_univ_three, Fin.sum_univ_two, ha0, X, blk13_succ_zero] using congr_fun (congr_fun ha i.succ) 0)
      intro i; fin_cases i; exact ha0; exact h12 0; exact h12 1
    let S3 := Submodule.span ℂ (Set.range ![X, blk13 0 0 c1 0, blk13 0 0 c2 0])
    have hS3_le : S3 ≤ prodSubspace V := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · dsimp only [Matrix.cons_val_zero]; change blk13 1 0 0 0 ∈ _; rw [← blk13_E00_mul 1 0 0 0]; exact mul_mem_prodSubspace hX hX
      · dsimp only [Matrix.cons_val_one]; rw [← blk13_mul_E00 0 0 c1 B1]; exact mul_mem_prodSubspace hW1 hX
      · dsimp only [Matrix.cons_val_two]; rw [← blk13_mul_E00 0 0 c2 B2]; exact mul_mem_prodSubspace hW2 hX
    let br : prodSubspace V →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M => Matrix.of fun i j => M.val i.succ j.succ
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hS3_ker : S3.comap (prodSubspace V).subtype ≤ LinearMap.ker br := by
      intro M hM; rw [LinearMap.mem_ker]; ext i j
      change M.val i.succ j.succ = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (show M.val ∈ S3 from hM)
      · rintro _ ⟨k, rfl⟩; fin_cases k <;> rfl
      · rfl
      · intro _ _ _ _ ha hb; simp [ha, hb]
      · intro t _ _ ha; simp [ha]
    have hdim_S3c : Module.finrank ℂ (S3.comap (prodSubspace V).subtype) = 3 := by
      have hmap : (S3.comap (prodSubspace V).subtype).map (prodSubspace V).subtype = S3 :=
        Submodule.map_comap_eq_self (by simpa using hS3_le)
      have h1 := (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (S3.comap (prodSubspace V).subtype)).finrank_eq
      rw [hmap, finrank_span_eq_card hli3] at h1; simpa using h1
    have hbr_le1 : Module.finrank ℂ (LinearMap.range br) ≤ 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker br
      have hk := Submodule.finrank_mono hS3_ker; rw [hdim_S3c] at hk; omega
    by_cases hbr0 : Module.finrank ℂ (LinearMap.range br) = 0
    · have hbot := Submodule.finrank_eq_zero.mp hbr0
      have hBmul0 : ∀ P Q : Matrix (Fin 3) (Fin 3) ℂ, ∀ cp cq : Fin 3 → ℂ,
          blk13 0 0 cp P ∈ V → blk13 0 0 cq Q ∈ V → P * Q = 0 := by
        intro P Q cp cq hP hQ
        have hm : br ⟨blk13 0 0 cp P * blk13 0 0 cq Q, mul_mem_prodSubspace hP hQ⟩ ∈ (⊥ : Submodule ℂ _) :=
          hbot ▸ ⟨_, rfl⟩
        rw [Submodule.mem_bot] at hm; ext i j
        have hmij : (blk13 0 0 cp P * blk13 0 0 cq Q) i.succ j.succ = 0 := congr_fun (congr_fun hm i) j
        simpa [blk13_mul, outerMat, blk13_succ_succ] using hmij
      exact mat4_case1_02_wb_zero V c1 c2 B1 B2 hli_B hW1 hW2
        (hBmul0 B1 B1 c1 c1 hW1 hW1) (hBmul0 B1 B2 c1 c2 hW1 hW2)
        (hBmul0 B2 B1 c2 c1 hW2 hW1) (hBmul0 B2 B2 c2 c2 hW2 hW2)
    · -- `dim (range br) = 1`: pick `M0 ≠ 0` spanning `range br`, solve quadratic `(s B1 + t B2)^2 = 0` for `(s, t) ≠ (0, 0)`!
      have hbr1 : Module.finrank ℂ (LinearMap.range br) = 1 := by omega
      have hrg_ne : LinearMap.range br ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hbr1; omega
      obtain ⟨M0, hM0_rg, hM0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrg_ne
      have hrg_eq : LinearMap.range br = Submodule.span ℂ {M0} := by
        refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM0_rg)) ?_).symm
        rw [finrank_span_singleton hM0_ne, hbr1]
      have hex_s : ∀ P Q : Matrix (Fin 3) (Fin 3) ℂ, ∀ cp cq : Fin 3 → ℂ,
          blk13 0 0 cp P ∈ V → blk13 0 0 cq Q ∈ V → ∃ α : ℂ, P * Q = α • M0 := by
        intro P Q cp cq hP hQ
        have hm : br ⟨blk13 0 0 cp P * blk13 0 0 cq Q, mul_mem_prodSubspace hP hQ⟩ ∈ Submodule.span ℂ {M0} :=
          hrg_eq ▸ ⟨_, rfl⟩
        rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
        refine ⟨α, ?_⟩; ext i j
        have hmij : α * M0 i j = (blk13 0 0 cp P * blk13 0 0 cq Q) i.succ j.succ := congr_fun (congr_fun hα i) j
        simpa [blk13_mul, outerMat, blk13_succ_succ] using hmij.symm
      obtain ⟨a11, h11⟩ := hex_s B1 B1 c1 c1 hW1 hW1
      obtain ⟨a12, h12⟩ := hex_s B1 B2 c1 c2 hW1 hW2
      obtain ⟨a21, h21⟩ := hex_s B2 B1 c2 c1 hW2 hW1
      obtain ⟨a22, h22⟩ := hex_s B2 B2 c2 c2 hW2 hW2
      obtain ⟨s, t, hst, hq⟩ := exists_quad_root_c2 a11 (a12 + a21) a22
      let A := s • B1 + t • B2
      have hA_ne : A ≠ 0 := fun h0 => by
        have hdep := Fintype.linearIndependent_iff.mp hli_B ![s, t] (by simpa [Fin.sum_univ_two] using h0)
        exact hst.elim (fun h => h (hdep 0)) (fun h => h (hdep 1))
      have hA2 : A * A = 0 := by
        rw [show A = s • B1 + t • B2 from rfl, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          h11, h12, h21, h22]
        calc s • (s • (a11 • M0)) + t • (s • (a21 • M0)) + (s • (t • (a12 • M0)) + t • (t • (a22 • M0)))
            = (a11 * s ^ 2 + (a12 + a21) * s * t + a22 * t ^ 2) • M0 := by ext i j; simp; ring
          _ = 0 := by rw [hq, zero_smul]
      -- Since `A ≠ 0` and `A^2 = 0` in `M_3(ℂ)`, `rank A = 1`, so `A = outerMat u v` with `v ⬝ᵥ u = 0`!
      have hA_rk1 : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 1 := by
        have hrg_le_ker : LinearMap.range A.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
          rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
          change A *ᵥ (A *ᵥ x) = 0; rw [Matrix.mulVec_mulVec, hA2, Matrix.zero_mulVec]
        have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
        have hle := Submodule.finrank_mono hrg_le_ker
        have hposA : 0 < Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
          by_contra h0; push Not at h0
          have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          apply hA_ne; ext i j
          have hm : (A *ᵥ Pi.single j 1) ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨Pi.single j 1, rfl⟩
          rw [Submodule.mem_bot] at hm; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hm i
        omega
      obtain ⟨u, v, hu, hv, hA_eq⟩ := exists_outerMat_of_rank_one A hA_rk1
      have hvu : v ⬝ᵥ u = 0 := by
        rw [hA_eq, outerMat_mul_outerMat] at hA2
        by_contra hne; have := (smul_eq_zero.mp hA2).resolve_left hne
        rw [outerMat_eq_zero_iff] at this; exact this.elim hu hv
      obtain ⟨Q, hQ, hQ_A⟩ := exists_conj_E01_mat3 u v hu hv hvu
      -- Conjugate `V` by `P := blk13 1 0 0 Q⁻¹` (fixes `X = blk13 1 0 0 0`, sends `A ↦ E01`)!
      let P : Matrix (Fin 4) (Fin 4) ℂ := blk13 1 0 0 Q⁻¹
      let Pinv : Matrix (Fin 4) (Fin 4) ℂ := blk13 1 0 0 Q
      have hPPinv : P * Pinv = 1 := by
        rw [blk13_mul, Matrix.nonsing_inv_mul _ hQ]
        ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [blk13_zero_zero]
        · simp [blk13_zero_succ, (Fin.succ_ne_zero j').symm]
        · simp [blk13_succ_zero, Fin.succ_ne_zero i']
        · simp [blk13_succ_succ, outerMat, Matrix.one_apply, Fin.succ_inj]
      have hP : IsUnit P.det := by
        have h1 := congr_arg Matrix.det hPPinv
        rw [Matrix.det_mul, Matrix.det_one] at h1
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
      have hP_inv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
      let eP := conjEquiv P hP
      have hconj_blk : ∀ α : ℂ, ∀ c : Fin 3 → ℂ, ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
          eP (blk13 α 0 c M) = blk13 α 0 (Q⁻¹ *ᵥ c) (Q⁻¹ * M * Q) := fun α c M => by
        change P * blk13 α 0 c M * P⁻¹ = _
        have ho0 : ∀ v : Fin 3 → ℂ, outerMat v 0 = 0 := fun v => (outerMat_eq_zero_iff v 0).mpr (Or.inr rfl)
        rw [hP_inv_eq, blk13_mul, blk13_mul]; apply blk13_ext <;> simp [ho0, Matrix.mul_assoc]
      let V' := V.map eP.toLinearMap
      have hvv' : Module.finrank ℂ (prodSubspace V') ≤ 4 := by
        rw [show V' = V.map eP.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]
        exact hvv
      have hX' : blk13 1 0 0 0 ∈ V' := ⟨X, hX, by change eP (blk13 1 0 0 0) = _; rw [hconj_blk]; simp⟩
      -- Pick complementary basis `(W_A, W_B)` of `span{W1, W2}` with `W_A = s W1 + t W2`!
      let cA := s • c1 + t • c2
      let WA := s • W1 + t • W2
      have hWA_mem : WA ∈ V := V.add_mem (V.smul_mem _ hW1) (V.smul_mem _ hW2)
      have hWA_blk : WA = blk13 0 0 cA A := by simp [WA, W1, W2, cA, A, blk13_smul, blk13_add]
      let WB := if s ≠ 0 then W2 else W1
      let cB := if s ≠ 0 then c2 else c1
      let BB := if s ≠ 0 then B2 else B1
      have hWB_mem : WB ∈ V := by dsimp only [WB]; split_ifs; exact hW2; exact hW1
      have hWB_blk : WB = blk13 0 0 cB BB := by dsimp only [WB, cB, BB]; split_ifs <;> rfl
      have hli_cAB : LinearIndependent ℂ ![cA, cB] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        by_cases hs : s ≠ 0
        · have hcB : cB = c2 := by simp [cB, hs]
          rw [hcB] at ha
          have hdep := Fintype.linearIndependent_iff.mp hli_c ![a 0 * s, a 0 * t + a 1] (by
            ext i; have hi := congr_fun ha i; simp [Fin.sum_univ_two, cA] at hi ⊢; linear_combination hi)
          have ha0 : a 0 = 0 := (mul_eq_zero.mp (hdep 0)).resolve_right hs
          have ha1 : a 1 = 0 := by have h1 := hdep 1; simp [ha0] at h1; exact h1
          intro i; fin_cases i; exact ha0; exact ha1
        · have hs0 : s = 0 := not_not.mp hs
          have ht : t ≠ 0 := hst.resolve_left hs
          have hcB : cB = c1 := by simp [cB, hs]
          rw [hcB] at ha
          have hdep := Fintype.linearIndependent_iff.mp hli_c ![a 1, a 0 * t] (by
            ext i; have hi := congr_fun ha i; simp [Fin.sum_univ_two, cA, hs0] at hi ⊢; linear_combination hi)
          have ha0 : a 0 = 0 := (mul_eq_zero.mp (hdep 1)).resolve_right ht
          have ha1 : a 1 = 0 := hdep 0
          intro i; fin_cases i; exact ha0; exact ha1
      -- Map `(WA, WB)` by `eP` and shift `WB'` by `(eP WB) 1 2 • (eP WA)` so its `(0, 1)` entry in `B'` is `0`!
      let E01_3 : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
      have hWA' : blk13 0 0 (Q⁻¹ *ᵥ cA) E01_3 ∈ V' :=
        ⟨WA, hWA_mem, by change eP WA = _; rw [hWA_blk, hconj_blk, hA_eq, hQ_A]⟩
      let B0' := Q⁻¹ * BB * Q
      have hWB0' : blk13 0 0 (Q⁻¹ *ᵥ cB) B0' ∈ V' := ⟨WB, hWB_mem, by change eP WB = _; rw [hWB_blk, hconj_blk]⟩
      let B' := B0' - B0' 0 1 • E01_3
      let cB' := Q⁻¹ *ᵥ cB - B0' 0 1 • (Q⁻¹ *ᵥ cA)
      have hWB' : blk13 0 0 cB' B' ∈ V' := by
        have heq : blk13 0 0 cB' B' = blk13 0 0 (Q⁻¹ *ᵥ cB) B0' - B0' 0 1 • blk13 0 0 (Q⁻¹ *ᵥ cA) E01_3 := by
          rw [sub_eq_add_neg, ← neg_smul, blk13_smul, blk13_add]
          apply blk13_ext <;> simp [cB', B', sub_eq_add_neg, neg_smul]
        rw [heq]; exact V'.sub_mem hWB0' (V'.smul_mem _ hWA')
      have hli_c' : LinearIndependent ℂ ![Q⁻¹ *ᵥ cA, cB'] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have h1 := congr_arg (Q *ᵥ ·) ha
        have hQinv : ∀ v : Fin 3 → ℂ, Q *ᵥ (Q⁻¹ *ᵥ v) = v := fun v => by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cB',
          Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, hQinv] at h1
        have hdep := Fintype.linearIndependent_iff.mp hli_cAB ![a 0 - a 1 * B0' 0 1, a 1] (by
          ext i; have hi := congr_fun h1 i; simp [Fin.sum_univ_two] at hi ⊢; linear_combination hi)
        have ha1 : a 1 = 0 := hdep 1
        have ha0 : a 0 = 0 := by have h0 := hdep 0; simp [ha1] at h0; exact h0
        intro i; fin_cases i; exact ha0; exact ha1
      obtain ⟨A', B'', hA'm, hB''m, hA'ne, hB''ne, hAB', hBA'⟩ :=
        mat4_case1_02_wb_one V' hvv' (Q⁻¹ *ᵥ cA) cB' hli_c' B' (by change B0' 0 1 - B0' 0 1 * 1 = 0; ring) hX' hWA' hWB'
      rcases hA'm with ⟨A0, hA0, rfl⟩; rcases hB''m with ⟨B0, hB0, rfl⟩
      exact ⟨A0, B0, hA0, hB0, fun h => hA'ne (by simp [h]), fun h => hB''ne (by simp [h]),
        eP.injective (by rw [conjEquiv_mul, map_zero]; exact hAB'),
        eP.injective (by rw [conjEquiv_mul, map_zero]; exact hBA')⟩
  · -- `B1, B2` are linearly dependent ⇒ `∃ (s, t) ≠ (0, 0)` with `s • B1 + t • B2 = 0` ⇒ `(s W1 + t W2)^2 = 0`!
    rw [Fintype.linearIndependent_iff] at hli_B; push Not at hli_B
    rcases hli_B with ⟨a, ha_sum, i₀, hi₀⟩
    have hst : a 0 ≠ 0 ∨ a 1 ≠ 0 := by fin_cases i₀; exact Or.inl hi₀; exact Or.inr hi₀
    have hB0 : a 0 • B1 + a 1 • B2 = 0 := by simpa [Fin.sum_univ_two] using ha_sum
    let W := a 0 • W1 + a 1 • W2
    have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hW1) (V.smul_mem _ hW2)
    have hW_ne : W ≠ 0 := fun h0 => by
      have hc0 : a 0 • c1 + a 1 • c2 = 0 := by
        ext i; simpa [W, W1, W2, blk13_succ_zero] using congr_fun (congr_fun h0 i.succ) 0
      have hdep := Fintype.linearIndependent_iff.mp hli_c a (by simpa [Fin.sum_univ_two] using hc0)
      exact hi₀ (hdep i₀)
    have hW2_0 : W * W = 0 := by
      have hW_blk : W = blk13 0 0 (a 0 • c1 + a 1 • c2) 0 := by
        rw [show W = a 0 • blk13 0 0 c1 B1 + a 1 • blk13 0 0 c2 B2 from rfl,
          blk13_smul, blk13_smul, blk13_add, hB0]; apply blk13_ext <;> simp
      rw [← blk13_zero, hW_blk, blk13_mul]; apply blk13_ext <;> simp [outerMat_eq_zero_iff]
    exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2_0, hW2_0⟩

/-- Top-level `(0, 0)`-entry linear functional on `M_4(ℂ)` (avoids double-nested subtypes). -/
private def ev00Mat4 : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun M => M 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Canonical Case I with `d_r ≤ d_c` (after conjugating rank-1 non-nilpotent `X` to `blk13 1 0 0 0`). -/
private lemma mat4_case1_canon_le (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hX : blk13 1 0 0 0 ∈ V)
    (hle_rc :
      let V0 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := V ⊓ LinearMap.ker ev00Mat4
      let rowMap : V0 →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun M j => M.val 0 j.succ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let colMap : V0 →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun M i => M.val i.succ 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      Module.finrank ℂ (LinearMap.range rowMap) ≤ Module.finrank ℂ (LinearMap.range colMap)) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
  let X0 := blk13 1 0 0 0
  have hX0_ne : X0 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [X0, blk13_zero_zero] using congr_fun (congr_fun h0 0) 0)
  let V0 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := V ⊓ LinearMap.ker ev00Mat4
  let ev00V : V →ₗ[ℂ] ℂ := ev00Mat4.comp V.subtype
  have hsurj00 : Function.Surjective ev00V := fun α => ⟨α • ⟨X0, hX⟩, by
    change (α • X0) 0 0 = α; simp [X0, blk13_zero_zero]⟩
  have hdim_kerV : Module.finrank ℂ (LinearMap.ker ev00V) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev00V
    rw [LinearMap.range_eq_top.mpr hsurj00, finrank_top, hdimV] at hrn; simp at hrn; omega
  have hdimV0 : Module.finrank ℂ V0 = 2 := by
    have hmap : (LinearMap.ker ev00V).map V.subtype = V0 := by
      ext M; constructor
      · rintro ⟨⟨M', hM'⟩, hker, rfl⟩; exact ⟨hM', hker⟩
      · rintro ⟨hM, hker⟩; exact ⟨⟨M, hM⟩, hker, rfl⟩
    have h1 := (Submodule.equivMapOfInjective V.subtype Subtype.val_injective (LinearMap.ker ev00V)).finrank_eq
    rw [hmap] at h1; rw [← h1, hdim_kerV]
  let rowMap : V0 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun M j => M.val 0 j.succ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let colMap : V0 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun M i => M.val i.succ 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hrc : Module.finrank ℂ (LinearMap.range rowMap) ≤ Module.finrank ℂ (LinearMap.range colMap) := hle_rc
  have hdr_le2 : Module.finrank ℂ (LinearMap.range rowMap) ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker rowMap; rw [hdimV0] at hrn; omega
  have hdc_le2 : Module.finrank ℂ (LinearMap.range colMap) ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker colMap; rw [hdimV0] at hrn; omega
  -- Helper: any nonzero `W ∈ V0` with `rowMap W = 0` and `colMap W = 0` annihilates `X0` on both sides!
  have hboth_zero : ∀ W : V0, W ≠ 0 → rowMap W = 0 → colMap W = 0 →
      ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
    intro W hW_ne hr0 hc0
    have hW_blk : W.val = blk13 0 0 0 (Matrix.of fun i j => W.val i.succ j.succ) := by
      conv_lhs => rw [eq_blk13 W.val]
      apply blk13_ext
      · exact W.2.2
      · ext j; exact congr_fun hr0 j
      · ext i; exact congr_fun hc0 i
      · rfl
    refine ⟨X0, W.val, hX, W.2.1, hX0_ne, fun h0 => hW_ne (Subtype.ext h0), ?_, ?_⟩
    · rw [hW_blk, blk13_E00_mul, blk13_zero]
    · rw [hW_blk, blk13_mul_E00, blk13_zero]
  by_cases hdr0 : Module.finrank ℂ (LinearMap.range rowMap) = 0
  · have hrow_all0 : ∀ W : V0, rowMap W = 0 := fun W => by
      have hbot := Submodule.finrank_eq_zero.mp hdr0
      have hm : rowMap W ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨W, rfl⟩
      simpa using hm
    by_cases hdc2 : Module.finrank ℂ (LinearMap.range colMap) = 2
    · -- `(0, 2)`: call `mat4_case1_02`!
      let b0 : Module.Basis (Fin 2) ℂ V0 := Module.finBasisOfFinrankEq ℂ V0 hdimV0
      have hcol_inj : Function.Injective colMap := by
        have hrn := LinearMap.finrank_range_add_finrank_ker colMap
        rw [hdc2, hdimV0] at hrn
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      have hli_c : LinearIndependent ℂ ![colMap (b0 0), colMap (b0 1)] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have h0 : colMap (a 0 • b0 0 + a 1 • b0 1) = 0 := by
          simpa [Fin.sum_univ_two, map_add, map_smul] using ha
        have hker : a 0 • b0 0 + a 1 • b0 1 = 0 := hcol_inj (h0.trans colMap.map_zero.symm)
        exact Fintype.linearIndependent_iff.mp b0.linearIndependent a (by simpa [Fin.sum_univ_two] using hker)
      have hW_blk : ∀ k : Fin 2, (b0 k).val =
          blk13 0 0 (colMap (b0 k)) (Matrix.of fun i j => (b0 k).val i.succ j.succ) := fun k => by
        conv_lhs => rw [eq_blk13 (b0 k).val]
        apply blk13_ext
        · exact (b0 k).2.2
        · ext j; exact congr_fun (hrow_all0 (b0 k)) j
        · rfl
        · rfl
      exact mat4_case1_02 V hvv (colMap (b0 0)) (colMap (b0 1)) hli_c
        (Matrix.of fun i j => (b0 0).val i.succ j.succ)
        (Matrix.of fun i j => (b0 1).val i.succ j.succ)
        hX (hW_blk 0 ▸ (b0 0).2.1) (hW_blk 1 ▸ (b0 1).2.1)
    · -- `(0, 0)` or `(0, 1)`: `dim ker colMap ≥ 1`!
      have hk_pos : 0 < Module.finrank ℂ (LinearMap.ker colMap) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker colMap; rw [hdimV0] at hrn; omega
      have hk_ne : LinearMap.ker colMap ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hk_pos; exact lt_irrefl 0 hk_pos
      obtain ⟨W, hW_ker, hW_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_ne
      exact hboth_zero W hW_ne (hrow_all0 W) hW_ker
  · by_cases hdr1 : Module.finrank ℂ (LinearMap.range rowMap) = 1
    · have hk_row : Module.finrank ℂ (LinearMap.ker rowMap) = 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker rowMap; rw [hdr1, hdimV0] at hrn; omega
      have hk_row_ne : LinearMap.ker rowMap ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hk_row; omega
      obtain ⟨Y, hY_ker, hY_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_row_ne
      by_cases hdc1 : Module.finrank ℂ (LinearMap.range colMap) = 1
      · -- `(1, 1)`: check if `colMap Y = 0`!
        by_cases hYc0 : colMap Y = 0
        · exact hboth_zero Y hY_ne hY_ker hYc0
        · -- Pick `0 ≠ Z ∈ ker colMap`: if `rowMap Z = 0`, done; else call `mat4_case1_11`!
          have hk_col : Module.finrank ℂ (LinearMap.ker colMap) = 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker colMap; rw [hdc1, hdimV0] at hrn; omega
          have hk_col_ne : LinearMap.ker colMap ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hk_col; omega
          obtain ⟨Z, hZ_ker, hZ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_col_ne
          by_cases hZr0 : rowMap Z = 0
          · exact hboth_zero Z hZ_ne hZr0 hZ_ker
          · have hZ_blk : Z.val = blk13 0 (rowMap Z) 0 (Matrix.of fun i j => Z.val i.succ j.succ) := by
              conv_lhs => rw [eq_blk13 Z.val]
              apply blk13_ext; exact Z.2.2; rfl; exact hZ_ker; rfl
            have hY_blk : Y.val = blk13 0 0 (colMap Y) (Matrix.of fun i j => Y.val i.succ j.succ) := by
              conv_lhs => rw [eq_blk13 Y.val]
              apply blk13_ext; exact Y.2.2; exact hY_ker; rfl; rfl
            exact mat4_case1_11 V hvv (rowMap Z) (colMap Y) hZr0 hYc0
              (Matrix.of fun i j => Z.val i.succ j.succ)
              (Matrix.of fun i j => Y.val i.succ j.succ)
              hX (hZ_blk ▸ Z.2.1) (hY_blk ▸ Y.2.1)
      · -- `(1, 2)`: `colMap` is injective; pick `Z ∈ V0 \ ker rowMap`, call `mat4_case1_12`!
        have hdc2 : Module.finrank ℂ (LinearMap.range colMap) = 2 := by omega
        have hcol_inj : Function.Injective colMap := by
          have hrn := LinearMap.finrank_range_add_finrank_ker colMap
          rw [hdc2, hdimV0] at hrn
          exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
        obtain ⟨Z, hZ_not⟩ : ∃ Z : V0, Z ∉ LinearMap.ker rowMap := by
          by_contra hall; push Not at hall
          have htop : LinearMap.ker rowMap = ⊤ := eq_top_iff.mpr fun w _ => hall w
          rw [htop, finrank_top, hdimV0] at hk_row; omega
        have hZr_ne : rowMap Z ≠ 0 := hZ_not
        have hli_YZ : LinearIndependent ℂ ![Y, Z] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha1 : a 1 = 0 := by
            have h1 := congr_arg rowMap ha
            simp only [Fin.sum_univ_two, map_add, map_smul, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
            rw [show rowMap Y = 0 from hY_ker, smul_zero, zero_add] at h1
            exact (smul_eq_zero.mp h1).resolve_right hZr_ne
          have ha0 : a 0 = 0 := by
            simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hY_ne
          intro i; fin_cases i; exact ha0; exact ha1
        have hli_c : LinearIndependent ℂ ![colMap Y, colMap Z] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have h0 : colMap (a 0 • Y + a 1 • Z) = 0 := by simpa [Fin.sum_univ_two, map_add, map_smul] using ha
          have hker : a 0 • Y + a 1 • Z = 0 := hcol_inj (h0.trans colMap.map_zero.symm)
          exact Fintype.linearIndependent_iff.mp hli_YZ a (by simpa [Fin.sum_univ_two] using hker)
        have hY_blk : Y.val = blk13 0 0 (colMap Y) (Matrix.of fun i j => Y.val i.succ j.succ) := by
          conv_lhs => rw [eq_blk13 Y.val]
          apply blk13_ext; exact Y.2.2; exact hY_ker; rfl; rfl
        have hZ_blk : Z.val = blk13 0 (rowMap Z) (colMap Z) (Matrix.of fun i j => Z.val i.succ j.succ) := by
          conv_lhs => rw [eq_blk13 Z.val]
          apply blk13_ext; exact Z.2.2; rfl; rfl; rfl
        exact mat4_case1_12 V hvv (rowMap Z) (colMap Y) (colMap Z) hZr_ne hli_c
          (Matrix.of fun i j => Y.val i.succ j.succ)
          (Matrix.of fun i j => Z.val i.succ j.succ)
          hX (hY_blk ▸ Y.2.1) (hZ_blk ▸ Z.2.1)
    · -- `(2, 2)`: impossible because `X0, X0*W1, X0*W2, W1*X0, W2*X0` are 5 lin indep elements in `prodSubspace V`!
      exfalso
      have hdr2 : Module.finrank ℂ (LinearMap.range rowMap) = 2 := by omega
      have hdc2 : Module.finrank ℂ (LinearMap.range colMap) = 2 := by omega
      have hrow_inj : Function.Injective rowMap := by
        have hrn := LinearMap.finrank_range_add_finrank_ker rowMap
        rw [hdr2, hdimV0] at hrn
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      have hcol_inj : Function.Injective colMap := by
        have hrn := LinearMap.finrank_range_add_finrank_ker colMap
        rw [hdc2, hdimV0] at hrn
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      let b0 : Module.Basis (Fin 2) ℂ V0 := Module.finBasisOfFinrankEq ℂ V0 hdimV0
      have hli_r : LinearIndependent ℂ ![rowMap (b0 0), rowMap (b0 1)] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have h0 : rowMap (a 0 • b0 0 + a 1 • b0 1) = 0 := by simpa [Fin.sum_univ_two, map_add, map_smul] using ha
        exact Fintype.linearIndependent_iff.mp b0.linearIndependent a (by simpa [Fin.sum_univ_two] using hrow_inj (h0.trans rowMap.map_zero.symm))
      have hli_c : LinearIndependent ℂ ![colMap (b0 0), colMap (b0 1)] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have h0 : colMap (a 0 • b0 0 + a 1 • b0 1) = 0 := by simpa [Fin.sum_univ_two, map_add, map_smul] using ha
        exact Fintype.linearIndependent_iff.mp b0.linearIndependent a (by simpa [Fin.sum_univ_two] using hcol_inj (h0.trans colMap.map_zero.symm))
      let f5 : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
        ![X0, blk13 0 (rowMap (b0 0)) 0 0, blk13 0 (rowMap (b0 1)) 0 0,
          blk13 0 0 (colMap (b0 0)) 0, blk13 0 0 (colMap (b0 1)) 0]
      have hli5 : LinearIndependent ℂ f5 := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_five, f5, X0, blk13_zero_zero] using congr_fun (congr_fun ha 0) 0
        have h12 := Fintype.linearIndependent_iff.mp hli_r ![a 1, a 2] (by
          ext j; simpa [Fin.sum_univ_five, Fin.sum_univ_two, f5, X0, ha0, blk13_zero_succ] using congr_fun (congr_fun ha 0) j.succ)
        have h34 := Fintype.linearIndependent_iff.mp hli_c ![a 3, a 4] (by
          ext i; simpa [Fin.sum_univ_five, Fin.sum_univ_two, f5, X0, ha0, blk13_succ_zero] using congr_fun (congr_fun ha i.succ) 0)
        intro i; fin_cases i; exact ha0; exact h12 0; exact h12 1; exact h34 0; exact h34 1
      have hle5 : Submodule.span ℂ (Set.range f5) ≤ prodSubspace V := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have hW : ∀ k : Fin 2, (b0 k).val =
            blk13 0 (rowMap (b0 k)) (colMap (b0 k)) (Matrix.of fun r c => (b0 k).val r.succ c.succ) := fun k => by
          conv_lhs => rw [eq_blk13 (b0 k).val]
          apply blk13_ext; exact (b0 k).2.2; rfl; rfl; rfl
        fin_cases i
        · change blk13 1 0 0 0 ∈ prodSubspace V; rw [← blk13_E00_mul 1 0 0 0]; exact mul_mem_prodSubspace hX hX
        · change blk13 0 (rowMap (b0 0)) 0 0 ∈ prodSubspace V
          rw [← blk13_E00_mul 0 (rowMap (b0 0)) (colMap (b0 0)) (Matrix.of fun r c => (b0 0).val r.succ c.succ), ← hW 0]
          exact mul_mem_prodSubspace hX (b0 0).2.1
        · change blk13 0 (rowMap (b0 1)) 0 0 ∈ prodSubspace V
          rw [← blk13_E00_mul 0 (rowMap (b0 1)) (colMap (b0 1)) (Matrix.of fun r c => (b0 1).val r.succ c.succ), ← hW 1]
          exact mul_mem_prodSubspace hX (b0 1).2.1
        · change blk13 0 0 (colMap (b0 0)) 0 ∈ prodSubspace V
          rw [← blk13_mul_E00 0 (rowMap (b0 0)) (colMap (b0 0)) (Matrix.of fun r c => (b0 0).val r.succ c.succ), ← hW 0]
          exact mul_mem_prodSubspace (b0 0).2.1 hX
        · change blk13 0 0 (colMap (b0 1)) 0 ∈ prodSubspace V
          rw [← blk13_mul_E00 0 (rowMap (b0 1)) (colMap (b0 1)) (Matrix.of fun r c => (b0 1).val r.succ c.succ), ← hW 1]
          exact mul_mem_prodSubspace (b0 1).2.1 hX
      have := Submodule.finrank_mono hle5
      rw [finrank_span_eq_card hli5] at this; simp at this; omega

/-- Complete Case I: if a 3-dim `V ≤ M_4(ℂ)` with `dim(V · V) ≤ 4` contains ANY rank-1 matrix,
    then `∃ A B ∈ V, A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0`. -/
lemma mat4_case1_main (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hRk1 : ∃ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) = 1) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V ∧ B ∈ V ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
  rcases hRk1 with ⟨X, hX, hX_rk1⟩
  obtain ⟨u, v, hu, hv, hX_eq⟩ := exists_outerMat_of_rank_one X hX_rk1
  have hX_ne : X ≠ 0 := by rw [hX_eq]; intro h0; exact ((outerMat_eq_zero_iff u v).mp h0).elim hu hv
  by_cases hvu : v ⬝ᵥ u = 0
  · have hXX : X * X = 0 := by rw [hX_eq, outerMat_mul_outerMat, hvu, zero_smul]
    exact ⟨X, X, hX, hX, hX_ne, hX_ne, hXX, hXX⟩
  · -- Conjugate `(v ⬝ᵥ u)⁻¹ • X` to `blk13 1 0 0 0`!
    let vFun : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x => v ⬝ᵥ x, map_add' := fun _ _ => dotProduct_add _ _ _,
        map_smul' := fun _ _ => dotProduct_smul _ _ _ }
    have hsurj : Function.Surjective vFun := by
      have hex : ∃ a : Fin 4, v a ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
      rcases hex with ⟨a, ha⟩; intro c
      refine ⟨(c * (v a)⁻¹) • Pi.single a 1, ?_⟩
      simp only [vFun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_eq_same]; field_simp [ha]
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hdim_k : Module.finrank ℂ (LinearMap.ker vFun) = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker vFun
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; omega
    let bK : Module.Basis (Fin 3) ℂ (LinearMap.ker vFun) := Module.finBasisOfFinrankEq ℂ _ hdim_k
    let cols : Fin 4 → (Fin 4 → ℂ) := Fin.cases u (fun j => (bK j).val)
    let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => cols j i
    have hP_inj : Function.Injective P.mulVecLin := by
      rw [injective_iff_map_eq_zero]; intro c hc
      have hc0 : c 0 = 0 := by
        have h1 : vFun (P *ᵥ c) = 0 := by change vFun (P.mulVecLin c) = 0; rw [hc, map_zero]
        have h2 : vFun (P *ᵥ c) = ∑ j : Fin 4, c j * (v ⬝ᵥ cols j) := by
          simp only [vFun, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, P, Matrix.of_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [h2, Fin.sum_univ_succ] at h1
        have hrest : ∑ j : Fin 3, c j.succ * (v ⬝ᵥ cols j.succ) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hj : v ⬝ᵥ (bK j).val = 0 := (bK j).2
            simp [cols, hj]
        rw [hrest, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right (by simpa [cols] using hvu)
      have hrest : ∑ j : Fin 3, c j.succ • bK j = 0 := by
        apply Subtype.ext; ext i
        have hi := congr_fun hc i
        change (P *ᵥ c) i = 0 at hi
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
        simp [P, cols, hc0] at hi
        simpa [Finset.sum_apply, mul_comm] using hi
      have h123 := Fintype.linearIndependent_iff.mp bK.linearIndependent (fun j => c j.succ) hrest
      ext j; refine Fin.cases hc0 (fun j' => h123 j') j
    have hP_det : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      have hker := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      rcases hker with ⟨x, hx_ne, hx0⟩
      exact hx_ne (hP_inj (by change P *ᵥ x = P *ᵥ 0; rw [hx0, Matrix.mulVec_zero]))
    have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP_det.ringInverse
    let e := conjEquiv P⁻¹ hPinv
    let V' := V.map e.toLinearMap
    have hdimV' : Module.finrank ℂ V' = 3 := by rw [show V' = V.map e.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV]
    have hvv' : Module.finrank ℂ (prodSubspace V') ≤ 4 := by
      rw [show V' = V.map e.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv
    have hX' : blk13 1 0 0 0 ∈ V' := by
      refine ⟨(v ⬝ᵥ u)⁻¹ • X, V.smul_mem _ hX, ?_⟩
      apply mat_mul_left_injective hP_det
      change P * (P⁻¹ * ((v ⬝ᵥ u)⁻¹ • X) * P⁻¹⁻¹) = P * blk13 1 0 0 0
      rw [Matrix.nonsing_inv_nonsing_inv P hP_det, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv P hP_det, Matrix.one_mul, Matrix.smul_mul, hX_eq, outerMat_mul_mat]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun j' => ?_) j
      · have hdot : (Pᵀ *ᵥ v) 0 = v ⬝ᵥ u := by simp [Matrix.mulVec, dotProduct, P, cols, mul_comm]
        rw [Matrix.smul_apply, smul_eq_mul, outerMat, Matrix.of_apply, hdot]
        simp [blk13_zero_zero, blk13_succ_zero, P, cols]
        rw [← mul_assoc, mul_comm (v ⬝ᵥ u)⁻¹, mul_assoc, inv_mul_cancel₀ hvu, mul_one]
      · have hdot : (Pᵀ *ᵥ v) j'.succ = 0 := by
          have hj : v ⬝ᵥ (bK j').val = 0 := (bK j').2
          simpa [Matrix.mulVec, dotProduct, P, cols, mul_comm] using hj
        simp [outerMat, blk13_zero_succ, blk13_succ_succ, hdot]
    -- Dispatch `d_r ≤ d_c` directly or via transpose!
    let V0 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := V' ⊓ LinearMap.ker ev00Mat4
    let rowMap : V0 →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun M j => M.val 0 j.succ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let colMap : V0 →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun M i => M.val i.succ 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hV'_goal : ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A ∈ V' ∧ B ∈ V' ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 ∧ B * A = 0 := by
      by_cases hle : Module.finrank ℂ (LinearMap.range rowMap) ≤ Module.finrank ℂ (LinearMap.range colMap)
      · exact mat4_case1_canon_le V' hdimV' hvv' hX' hle
      · -- Transpose `V'` swaps `rowMap` and `colMap`!
        let et := transposeEquiv 4
        let Vt := V'.map et.toLinearMap
        have hdimVt : Module.finrank ℂ Vt = 3 := by rw [show Vt = V'.map et.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV']
        have hvvt : Module.finrank ℂ (prodSubspace Vt) ≤ 4 := by
          rw [show Vt = V'.map et.toLinearMap from rfl, prodSubspace_map_transpose, LinearEquiv.finrank_map_eq]; exact hvv'
        have hXt : blk13 1 0 0 0 ∈ Vt := ⟨blk13 1 0 0 0, hX', by
          ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl⟩
        have hle_t :
            let V0t : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := Vt ⊓ LinearMap.ker ev00Mat4
            let rowMapt : V0t →ₗ[ℂ] (Fin 3 → ℂ) :=
              { toFun := fun M j => M.val 0 j.succ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            let colMapt : V0t →ₗ[ℂ] (Fin 3 → ℂ) :=
              { toFun := fun M i => M.val i.succ 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            Module.finrank ℂ (LinearMap.range rowMapt) ≤ Module.finrank ℂ (LinearMap.range colMapt) := by
          intro V0t rowMapt colMapt
          have hrg_r : LinearMap.range rowMapt = LinearMap.range colMap := by
            ext w; constructor
            · rintro ⟨⟨_, ⟨M, hM, rfl⟩, h00⟩, rfl⟩
              exact ⟨⟨M, hM, h00⟩, rfl⟩
            · rintro ⟨⟨M, hM, h00⟩, rfl⟩
              exact ⟨⟨Mᵀ, ⟨M, hM, rfl⟩, h00⟩, rfl⟩
          have hrg_c : LinearMap.range colMapt = LinearMap.range rowMap := by
            ext w; constructor
            · rintro ⟨⟨_, ⟨M, hM, rfl⟩, h00⟩, rfl⟩
              exact ⟨⟨M, hM, h00⟩, rfl⟩
            · rintro ⟨⟨M, hM, h00⟩, rfl⟩
              exact ⟨⟨Mᵀ, ⟨M, hM, rfl⟩, h00⟩, rfl⟩
          rw [hrg_r, hrg_c]; omega
        obtain ⟨At, Bt, ⟨A', hA', rfl⟩, ⟨B', hB', rfl⟩, hAne, hBne, hAB, hBA⟩ :=
          mat4_case1_canon_le Vt hdimVt hvvt hXt hle_t
        refine ⟨A', B', hA', hB', fun h => hAne (by simp [h]), fun h => hBne (by simp [h]), ?_, ?_⟩
        · have h1 := congr_arg Matrix.transpose hBA
          change (B'ᵀ * A'ᵀ)ᵀ = 0ᵀ at h1; simpa [Matrix.transpose_mul] using h1
        · have h1 := congr_arg Matrix.transpose hAB
          change (A'ᵀ * B'ᵀ)ᵀ = 0ᵀ at h1; simpa [Matrix.transpose_mul] using h1
    rcases hV'_goal with ⟨A', B', ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, hAne, hBne, hAB, hBA⟩
    exact ⟨A, B, hA, hB, fun h => hAne (by simp [h]), fun h => hBne (by simp [h]),
      e.injective (by rw [conjEquiv_mul, map_zero]; exact hAB),
      e.injective (by rw [conjEquiv_mul, map_zero]; exact hBA)⟩

/-! #### Case IIa: No Rank-1 Matrix, `Xv * Xu = 0`, `rank Xu = rank Xv = 2`, and `im Xu ∩ ker Xu = ⊥` -/

/-- Helper: a `4 × 4` matrix with only row `r₀` nonzero (and nonzero entry `(r₀, c₀)`) has rank `1`. -/
lemma rank_one_of_only_row (M : Matrix (Fin 4) (Fin 4) ℂ) (r₀ c₀ : Fin 4)
    (hrow : ∀ i j : Fin 4, i ≠ r₀ → M i j = 0) (hne : M r₀ c₀ ≠ 0) :
    Module.finrank ℂ (LinearMap.range M.mulVecLin) = 1 := by
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ {Pi.single r₀ (1 : ℂ)} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(M *ᵥ x) r₀, ?_⟩
    ext i
    by_cases hi : i = r₀
    · subst hi; simp [Pi.single_eq_same]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi, mul_zero]
      symm; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hrow i j hi, zero_mul]
  have hge : Submodule.span ℂ {Pi.single r₀ (1 : ℂ)} ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨(M r₀ c₀)⁻¹ • Pi.single c₀ 1, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c₀]
    · by_cases hi : i = r₀
      · subst hi; simp [Pi.single_eq_same, mul_inv_cancel₀ hne]
      · simp [Pi.single_eq_of_ne hi, hrow i c₀ hi]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [le_antisymm hle hge, finrank_span_singleton (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 r₀))]

/-- Helper: a `4 × 4` matrix with only column `c₀` nonzero (and nonzero entry `(r₀, c₀)`) has rank `1`. -/
lemma rank_one_of_only_col (M : Matrix (Fin 4) (Fin 4) ℂ) (r₀ c₀ : Fin 4)
    (hcol : ∀ i j : Fin 4, j ≠ c₀ → M i j = 0) (hne : M r₀ c₀ ≠ 0) :
    Module.finrank ℂ (LinearMap.range M.mulVecLin) = 1 := by
  let u : Fin 4 → ℂ := fun i => M i c₀
  have hu_ne : u ≠ 0 := fun h0 => hne (congr_fun h0 r₀)
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨x c₀, ?_⟩
    ext i; simp only [Pi.smul_apply, smul_eq_mul, u, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single c₀]
    · ring
    · intro j _ hj; rw [hcol i j hj, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hge : Submodule.span ℂ {u} ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨Pi.single c₀ 1, ?_⟩
    ext i; simp only [u, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [le_antisymm hle hge, finrank_span_singleton hu_ne]

/-- Helper: conjugate any `2 × 2` nonzero singular matrix `M = outerMat u v` to either
    `E00` (when `v ⬝ᵥ u ≠ 0`, after scaling) or `E01` (when `v ⬝ᵥ u = 0`). -/
private lemma exists_conj_mat2_rk1 (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ≠ 0) (hdet : M.det = 0) :
    (∃ Q : Matrix (Fin 2) (Fin 2) ℂ, ∃ s : ℂ, IsUnit Q.det ∧ s ≠ 0 ∧
      Q⁻¹ * (s • M) * Q = ![![1, 0], ![0, 0]]) ∨
    (∃ Q : Matrix (Fin 2) (Fin 2) ℂ, IsUnit Q.det ∧
      Q⁻¹ * M * Q = ![![0, 1], ![0, 0]]) := by
  obtain ⟨u, v, hu, hv, hM_eq⟩ := exists_outerMat_of_det_zero_mat2 M hM hdet
  by_cases hvu : v ⬝ᵥ u = 0
  · right
    obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℂ, v ⬝ᵥ w = 1 := by
      by_cases hv0 : v 0 ≠ 0
      · exact ⟨![(v 0)⁻¹, 0], by simp [dotProduct, Fin.sum_univ_two, mul_inv_cancel₀ hv0]⟩
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext k; fin_cases k; exact hv0; exact h1)
        exact ⟨![0, (v 1)⁻¹], by simp [dotProduct, Fin.sum_univ_two, hv0, mul_inv_cancel₀ hv1]⟩
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (![u, w] j) i
    have hQ : IsUnit Q.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      have hdetQ : u 0 * w 1 - u 1 * w 0 = 0 := by
        simp only [Q, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linear_combination h0
      have hv1 : v 0 * w 0 + v 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hw
      have hvu' : v 0 * u 0 + v 1 * u 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hvu
      exact hu (by ext k; fin_cases k
                   · simp; linear_combination -u 0 * hv1 + w 0 * hvu' + v 1 * hdetQ
                   · simp; linear_combination -u 1 * hv1 + w 1 * hvu' - v 0 * hdetQ)
    let E01 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
    refine ⟨Q, hQ, ?_⟩
    change Q⁻¹ * M * Q = E01
    apply mat_mul_left_injective hQ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul,
      hM_eq, outerMat_mul_mat]
    have hvu' : v 0 * u 0 + v 1 * u 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hvu
    have hw' : v 0 * w 0 + v 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hw
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [outerMat, Q, E01, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · exact Or.inr (by linear_combination hvu')
    · linear_combination u 0 * hw'
    · exact Or.inr (by linear_combination hvu')
    · linear_combination u 1 * hw'
  · left
    let w : Fin 2 → ℂ := ![v 1, -v 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (![u, w] j) i
    have hQ : IsUnit Q.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      have hdetQ : u 0 * w 1 - u 1 * w 0 = 0 := by
        simp only [Q, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linear_combination h0
      have hvu' : v 0 * u 0 + v 1 * u 1 ≠ 0 := by simpa [dotProduct, Fin.sum_univ_two] using hvu
      apply hvu'; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hdetQ; linear_combination -hdetQ
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
    refine ⟨Q, (v ⬝ᵥ u)⁻¹, hQ, inv_ne_zero hvu, ?_⟩
    change Q⁻¹ * ((v ⬝ᵥ u)⁻¹ • M) * Q = E00
    apply mat_mul_left_injective hQ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul,
      Matrix.smul_mul, hM_eq, outerMat_mul_mat]
    have hQv0 : (Qᵀ *ᵥ v) 0 = v ⬝ᵥ u := by simp [Matrix.mulVec, dotProduct, Q, Fin.sum_univ_two, mul_comm]
    have hQv1 : (Qᵀ *ᵥ v) 1 = 0 := by simp [Matrix.mulVec, dotProduct, Q, w, Fin.sum_univ_two]; ring
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j
    · change (v ⬝ᵥ u)⁻¹ * (u i * (Qᵀ *ᵥ v) 0) = Q i 0 * E00 0 0 + Q i 1 * E00 1 0
      rw [hQv0]; simp only [Q, E00, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      rw [← mul_assoc, mul_comm (v ⬝ᵥ u)⁻¹, mul_assoc, inv_mul_cancel₀ hvu, mul_one]
    · simp [Matrix.smul_apply, outerMat, E00, hQv1]

/-- Helper: block-diagonal conjugation `P = blk22 Q1 0 0 Q2` (`IsUnit Q1.det, IsUnit Q2.det`). -/
private lemma blk22_conj_unit (Q1 Q2 : Matrix (Fin 2) (Fin 2) ℂ)
    (hQ1 : IsUnit Q1.det) (hQ2 : IsUnit Q2.det) :
    IsUnit (blk22 Q1 0 0 Q2).det ∧
    (blk22 Q1 0 0 Q2)⁻¹ = blk22 Q1⁻¹ 0 0 Q2⁻¹ := by
  have hmul : blk22 Q1 0 0 Q2 * blk22 Q1⁻¹ 0 0 Q2⁻¹ = 1 := by
    rw [blk22_mul, Matrix.mul_nonsing_inv _ hQ1, Matrix.mul_nonsing_inv _ hQ2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [blk22, Matrix.one_apply]
  have hu : IsUnit (blk22 Q1 0 0 Q2).det := by
    have h1 := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  exact ⟨hu, Matrix.inv_eq_right_inv hmul⟩

/-- Helper for Case IIa `Z10 = 0`, Subcase 3a (`Q⁻¹ * (sc • P1) * Q = E00`). -/
private lemma mat4_case2a_z10_zero_sub3a (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (A Bv Bz Pz : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A.det)
    (hXu : blk22 A 0 0 0 ∈ V)
    (hXv : blk22 0 Bv 0 ![![0, 1], ![0, 0]] ∈ V)
    (hZ : blk22 Pz Bz 0 0 ∈ V)
    (hliP : LinearIndependent ℂ ![A, Pz])
    (hWP2 : Module.finrank ℂ (prodSubspace (Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ)))) = 2)
    (hker_eq : ∀ M ∈ prodSubspace V,
      (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 →
      ∃ s t : ℂ, M = (s • blk22 A 0 0 0 + t • blk22 Pz Bz 0 0) * blk22 0 Bv 0 ![![0, 1], ![0, 0]])
    (P1 Q : Matrix (Fin 2) (Fin 2) ℂ) (sc : ℂ)
    (hP1_mem : P1 ∈ Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ)))
    (hQ : IsUnit Q.det)
    (hQ_P1 : Q⁻¹ * (sc • P1) * Q = ![![1, 0], ![0, 0]]) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Dv : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
  let Xu := blk22 A 0 0 0
  let Xv := blk22 0 Bv 0 Dv
  let Z := blk22 Pz Bz 0 0
  have hXv_ne : Xv ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [Xv, Dv, blk22] using congr_fun (congr_fun h0 2) 3)
  let WP := Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  have hdimWP : Module.finrank ℂ WP = 2 := by
    have hset : WP = Submodule.span ℂ (Set.range ![A, Pz]) := by
      dsimp only [WP]; congr 1; exact range_vec2_p2 _ _
    rw [hset, finrank_span_eq_card hliP]; simp
  have hQinv : IsUnit Q⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hQ.ringInverse
  have hI2 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by simp
  obtain ⟨hP, hPinv⟩ := blk22_conj_unit Q⁻¹ 1 hQinv hI2
  let e := conjEquiv (blk22 Q⁻¹ 0 0 1) hP
  have he_blk : ∀ X00 X01 : Matrix (Fin 2) (Fin 2) ℂ,
      e (blk22 X00 X01 0 0) = blk22 (Q⁻¹ * X00 * Q) (Q⁻¹ * X01) 0 0 := fun X00 X01 => by
    change blk22 Q⁻¹ 0 0 1 * blk22 X00 X01 0 0 * (blk22 Q⁻¹ 0 0 1)⁻¹ = _
    rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q hQ, mat_inv_one, blk22_mul, blk22_mul]
    simp [Matrix.mul_assoc]
  let Bv' : Matrix (Fin 2) (Fin 2) ℂ := Q⁻¹ * Bv
  have he_Xv : e Xv = blk22 0 Bv' 0 Dv := by
    change blk22 Q⁻¹ 0 0 1 * blk22 0 Bv 0 Dv * (blk22 Q⁻¹ 0 0 1)⁻¹ = _
    rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q hQ, mat_inv_one, blk22_mul, blk22_mul]
    simp [Bv']
  -- Extract `U1 ∈ span{Xu, Z}` with `TL(e U1) = E00`!
  have hP1_sp : sc • P1 ∈ Submodule.span ℂ (Set.range ![A, Pz]) := by
    have hset : WP = Submodule.span ℂ (Set.range ![A, Pz]) := by
      dsimp only [WP]; congr 1; exact range_vec2_p2 _ _
    exact hset ▸ WP.smul_mem sc hP1_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hP1_sp
  rcases hP1_sp with ⟨c1, hc1⟩
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
  let B1 : Matrix (Fin 2) (Fin 2) ℂ := Q⁻¹ * (c1 1 • Bz)
  let U1 : Matrix (Fin 4) (Fin 4) ℂ := c1 0 • Xu + c1 1 • Z
  have hU1_mem : U1 ∈ V := V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hZ)
  have heU1 : e U1 = blk22 E00 B1 0 0 := by
    have hU1_blk : U1 = blk22 (sc • P1) (c1 1 • Bz) 0 0 := by
      simp only [U1, Xu, Z, blk22_smul, blk22_add, smul_zero, add_zero, zero_add]
      rw [blk22_eq_iff]; refine ⟨?_, rfl, rfl, rfl⟩
      simpa [Fin.sum_univ_two] using hc1
    rw [hU1_blk, he_blk, hQ_P1]
  -- Let `A' := Q⁻¹ * A * Q` (invertible!). Shift `A'` by `A' 0 0 • E00` to get `P2 = ![![0, p01], ![p10, p11]]`!
  let A' := Q⁻¹ * A * Q
  have hA'_det : A'.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact mul_ne_zero (mul_ne_zero (isUnit_iff_ne_zero.mp hQ.ringInverse) (isUnit_iff_ne_zero.mp hA)) (isUnit_iff_ne_zero.mp hQ)
  let P2 : Matrix (Fin 2) (Fin 2) ℂ := A' - (A' 0 0) • E00
  -- Show `P2 0 1 = 0 ∧ P2 1 0 = 0 ∧ P2 1 1 ≠ 0` from `dim (prodSubspace WP') = 2`!
  let WP' := WP.map (conjEquiv Q⁻¹ hQinv).toLinearMap
  have hWP'2 : Module.finrank ℂ (prodSubspace WP') = 2 := by
    rw [show WP' = WP.map (conjEquiv Q⁻¹ hQinv).toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]
    exact hWP2
  have hE00_in : E00 ∈ WP' := ⟨sc • P1, WP.smul_mem sc hP1_mem, by
    change Q⁻¹ * (sc • P1) * Q⁻¹⁻¹ = E00; rw [Matrix.nonsing_inv_nonsing_inv Q hQ]; exact hQ_P1⟩
  have hA'_in : A' ∈ WP' := ⟨A, Submodule.subset_span (Or.inl rfl), by
    change Q⁻¹ * A * Q⁻¹⁻¹ = A'; rw [Matrix.nonsing_inv_nonsing_inv Q hQ]⟩
  have hP2_in : P2 ∈ WP' := WP'.sub_mem hA'_in (WP'.smul_mem _ hE00_in)
  have hP2_entry : ∀ i j : Fin 2, P2 i j = A' i j - A' 0 0 * E00 i j := fun i j => rfl
  have hP2_00 : P2 0 0 = 0 := by simp [hP2_entry, E00]
  have hE00_sq : E00 * E00 ∈ prodSubspace WP' := mul_mem_prodSubspace hE00_in hE00_in
  have hE00P2 : E00 * P2 ∈ prodSubspace WP' := mul_mem_prodSubspace hE00_in hP2_in
  have hP2E00 : P2 * E00 ∈ prodSubspace WP' := mul_mem_prodSubspace hP2_in hE00_in
  have hP2sq : P2 * P2 ∈ prodSubspace WP' := mul_mem_prodSubspace hP2_in hP2_in
  have hno3 : ∀ M1 M2 M3 : Matrix (Fin 2) (Fin 2) ℂ, M1 ∈ prodSubspace WP' → M2 ∈ prodSubspace WP' → M3 ∈ prodSubspace WP' →
      ¬ LinearIndependent ℂ ![M1, M2, M3] := by
    intro M1 M2 M3 h1 h2 h3 hli
    have hle : Submodule.span ℂ (Set.range ![M1, M2, M3]) ≤ prodSubspace WP' := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact h1; exact h2; exact h3
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, hWP'2] at this; simp at this
  have hp01_p10 : P2 0 1 = 0 ∨ P2 1 0 = 0 := by
    by_contra h; push Not at h
    apply hno3 (E00 * E00) (E00 * P2) (P2 * E00) hE00_sq hE00P2 hP2E00
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by have hmul := congr_fun (congr_fun ha 0) 0; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E00, hP2_00] using hmul
    have ha1 : a 1 = 0 := by
      have h1 := congr_fun (congr_fun ha 0) 1
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h1; simp [E00, hP2_00, ha0] at h1
      simpa [h.1] using h1
    have ha2 : a 2 = 0 := by
      have h1 := congr_fun (congr_fun ha 1) 0
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h1; simp [E00, hP2_00, ha0, ha1] at h1
      simpa [h.2] using h1
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2
  have hp11_ne : P2 1 1 ≠ 0 := by
    intro hp11
    apply hA'_det
    rw [Matrix.det_fin_two]
    have h01 : A' 0 1 = P2 0 1 := by simp [hP2_entry, E00]
    have h10 : A' 1 0 = P2 1 0 := by simp [hP2_entry, E00]
    have h11 : A' 1 1 = 0 := by simpa [hP2_entry, E00] using hp11
    rw [h01, h10, h11]; rcases hp01_p10 with h | h <;> simp [h]
  have hp01_0 : P2 0 1 = 0 := by
    by_contra hp01
    have hp10 : P2 1 0 = 0 := hp01_p10.resolve_left hp01
    apply hno3 (E00 * E00) (E00 * P2) (P2 * P2) hE00_sq hE00P2 hP2sq
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by have hmul := congr_fun (congr_fun ha 0) 0; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E00, hP2_00, hp10] using hmul
    have ha2 : a 2 = 0 := by
      have h1 := congr_fun (congr_fun ha 1) 1
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h1; simp [E00, hp10, ha0] at h1
      simpa [hp11_ne] using h1
    have ha1 : a 1 = 0 := by
      have h1 := congr_fun (congr_fun ha 0) 1
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h1; simp [E00, hP2_00, ha0, ha2] at h1
      simpa [hp01] using h1
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2
  have hp10_0 : P2 1 0 = 0 := by
    by_contra hp10
    apply hno3 (E00 * E00) (P2 * E00) (P2 * P2) hE00_sq hP2E00 hP2sq
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by have hmul := congr_fun (congr_fun ha 0) 0; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E00, hP2_00, hp01_0] using hmul
    have ha2 : a 2 = 0 := by
      have h1 := congr_fun (congr_fun ha 1) 1
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h1; simp [E00, hp01_0, ha0] at h1
      simpa [hp11_ne] using h1
    have ha1 : a 1 = 0 := by
      have h1 := congr_fun (congr_fun ha 1) 0
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h1; simp [E00, hP2_00, ha0, ha2] at h1
      simpa [hp10] using h1
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2
  -- Therefore `P2 = P2 1 1 • E11`! Define `U2 := (P2 1 1)⁻¹ • (Xu - A' 0 0 • U1) ∈ V`!
  -- Notice `e U2 = blk22 E11 (c • B1) 0 0` where `c := -(P2 1 1)⁻¹ * A' 0 0 ≠ 0` (since `A' 0 0 ≠ 0` as `det A' = A' 0 0 * P2 1 1 ≠ 0`!)
  have hA'00_ne : A' 0 0 ≠ 0 := by
    intro h0; apply hA'_det; rw [Matrix.det_fin_two]
    have h01 : A' 0 1 = 0 := by simpa [hP2_entry, E00] using hp01_0
    have h10 : A' 1 0 = 0 := by simpa [hP2_entry, E00] using hp10_0
    simp [h0, h01, h10]
  let E11 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![0, 1]]
  let c := -(P2 1 1)⁻¹ * A' 0 0
  have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hp11_ne)) hA'00_ne
  let U2 : Matrix (Fin 4) (Fin 4) ℂ := (P2 1 1)⁻¹ • (Xu - A' 0 0 • U1)
  have hU2_mem : U2 ∈ V := V.smul_mem _ (V.sub_mem hXu (V.smul_mem _ hU1_mem))
  have heU2 : e U2 = blk22 E11 (c • B1) 0 0 := by
    have h1 : e U2 = (P2 1 1)⁻¹ • (e Xu - A' 0 0 • e U1) := by simp [U2, map_smul, map_sub]
    rw [h1, he_blk A 0, heU1]
    have hP2_eq : P2 = P2 1 1 • E11 := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [E11, hP2_00, hp01_0, hp10_0]
    have hsub : A' - A' 0 0 • E00 = P2 := rfl
    rw [show A' = Q⁻¹ * A * Q from rfl] at hsub
    rw [sub_eq_add_neg, show -(A' 0 0 • blk22 E00 B1 0 0) = (-A' 0 0) • blk22 E00 B1 0 0 by simp,
      blk22_smul, blk22_add, blk22_smul, blk22_eq_iff]
    refine ⟨?_, ?_, by simp, by simp⟩
    · have h2 : Q⁻¹ * A * Q + (-A' 0 0) • E00 = P2 1 1 • E11 := by
        rw [← hP2_eq, ← hsub, sub_eq_add_neg, neg_smul]
      rw [h2, smul_smul, inv_mul_cancel₀ hp11_ne, one_smul]
    · simp [c, mul_smul]
  -- Every `M ∈ prodSubspace V` with `TL(e M) = 0` has `e M = (s • e U1 + t • e U2) * e Xv`!
  have hker_e : ∀ M ∈ prodSubspace V,
      (Matrix.of fun i j : Fin 2 => (e M) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 →
      ∃ s t : ℂ, e M = (s • blk22 E00 B1 0 0 + t • blk22 E11 (c • B1) 0 0) * blk22 0 Bv' 0 Dv := by
    intro M hM hTL0
    have hTL_orig : (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      -- `TL(e M) = Q⁻¹ * TL(M) * Q = 0 ⇒ TL(M) = 0`!
      let M00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      let M01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
      let M10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩
      let M11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      have heM_TL : Q⁻¹ * M00 * Q = 0 := by
        have h1 : e M = blk22 (Q⁻¹ * M00 * Q) (Q⁻¹ * M01) (M10 * Q) M11 := by
          conv_lhs => rw [eq_blk22 M]
          change blk22 Q⁻¹ 0 0 1 * blk22 M00 M01 M10 M11 * (blk22 Q⁻¹ 0 0 1)⁻¹ = _
          rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q hQ, mat_inv_one, blk22_mul, blk22_mul]
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        rw [← blk22_tl (Q⁻¹ * M00 * Q) (Q⁻¹ * M01) (M10 * Q) M11, ← h1]; exact hTL0
      have hM00_0 : M00 = 0 := by
        have := congr_arg (fun X => Q * X * Q⁻¹) heM_TL
        simp only [Matrix.mul_zero, Matrix.zero_mul] at this
        calc M00 = (Q * Q⁻¹) * M00 * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
          _ = Q * (Q⁻¹ * M00 * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 0 := this
      exact hM00_0
    obtain ⟨s0, t0, hst⟩ := hker_eq M hM hTL_orig
    -- Express `s0 • Xu + t0 • Z` in the basis `U1, U2`!
    -- Since `U1, U2 ∈ span{Xu, Z}` and `TL(e U1) = E00, TL(e U2) = E11`,
    -- `s0 • e Xu + t0 • e Z` has `TL = p00 • E00 + p11 • E11` (since `WP' = span{E00, E11}`!)
    -- Actually `TL(s0 • e Xu + t0 • e Z) ∈ WP' = span{E00, E11}`!
    let W := s0 • Xu + t0 • Z
    have hW_e : ∃ s t : ℂ, e W = s • blk22 E00 B1 0 0 + t • blk22 E11 (c • B1) 0 0 := by
      have hTL_in : Q⁻¹ * (s0 • A + t0 • Pz) * Q ∈ WP' :=
        ⟨s0 • A + t0 • Pz, WP.add_mem (WP.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
          (WP.smul_mem _ (Submodule.subset_span (Or.inr rfl))), by
          change Q⁻¹ * _ * Q⁻¹⁻¹ = _; rw [Matrix.nonsing_inv_nonsing_inv Q hQ]⟩
      have hWP'_eq : WP' = Submodule.span ℂ (Set.range ![E00, E11]) := by
        have hE11_in : E11 ∈ WP' := by
          have : E11 = (P2 1 1)⁻¹ • P2 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [E11, hP2_00, hp01_0, hp10_0, inv_mul_cancel₀ hp11_ne]
          rw [this]; exact WP'.smul_mem _ hP2_in
        have hle : Submodule.span ℂ (Set.range ![E00, E11]) ≤ WP' := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hE00_in; exact hE11_in
        have hli01 : LinearIndependent ℂ ![E00, E11] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, E00, E11] using congr_fun (congr_fun ha 0) 0
          have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_two, E00, E11] using congr_fun (congr_fun ha 1) 1
          intro i; fin_cases i; exact ha0; exact ha1
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        rw [finrank_span_eq_card hli01, show Module.finrank ℂ WP' = 2 by
          rw [show WP' = WP.map (conjEquiv Q⁻¹ hQinv).toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimWP]]
        simp
      rw [hWP'_eq, Submodule.mem_span_range_iff_exists_fun] at hTL_in
      rcases hTL_in with ⟨a, ha⟩
      -- Since `U1, U2 ∈ span{Xu, Z}` and `TL` is injective on `span{Xu, Z}` (by `hliP`), `W = a 0 • U1 + a 1 • U2`!
      have hW_eq : W = a 0 • U1 + a 1 • U2 := by
        -- Both sides lie in `span{Xu, Z}`, and `e` maps their `TL` blocks to the same matrix!
        have h1 : U1 = c1 0 • Xu + c1 1 • Z := rfl
        have h2 : U2 = (P2 1 1)⁻¹ • (Xu - A' 0 0 • U1) := rfl
        -- Let `D := W - (a 0 • U1 + a 1 • U2)`: express `D = α • Xu + β • Z`!
        let α := s0 - a 0 * c1 0 - a 1 * (P2 1 1)⁻¹ * (1 - A' 0 0 * c1 0)
        let β := t0 - a 0 * c1 1 - a 1 * (P2 1 1)⁻¹ * (-A' 0 0 * c1 1)
        have hD_eq : W - (a 0 • U1 + a 1 • U2) = α • Xu + β • Z := by
          dsimp only [W, U2, U1, α, β]; ext i j; simp; ring
        have hTL_D : Q⁻¹ * (α • A + β • Pz) * Q = 0 := by
          have hD_e : e (W - (a 0 • U1 + a 1 • U2)) = e W - (a 0 • e U1 + a 1 • e U2) := by
            simp [map_sub, map_add, map_smul]
          have hD_lhs : e (α • Xu + β • Z) = blk22 (Q⁻¹ * (α • A + β • Pz) * Q) (Q⁻¹ * (β • Bz)) 0 0 := by
            have : α • Xu + β • Z = blk22 (α • A + β • Pz) (β • Bz) 0 0 := by
              simp [Xu, Z, blk22_smul, blk22_add]
            rw [this, he_blk]
          have hW_e' : e W = blk22 (Q⁻¹ * (s0 • A + t0 • Pz) * Q) (Q⁻¹ * (t0 • Bz)) 0 0 := by
            have : W = blk22 (s0 • A + t0 • Pz) (t0 • Bz) 0 0 := by simp [W, Xu, Z, blk22_smul, blk22_add]
            rw [this, he_blk]
          rw [hD_eq, hD_lhs, hW_e', heU1, heU2, sub_eq_add_neg, neg_add, ← neg_smul, ← neg_smul,
            blk22_smul, blk22_smul, blk22_add, blk22_add, blk22_eq_iff] at hD_e
          have h1 := hD_e.1
          rw [Fin.sum_univ_two] at ha; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          rw [h1, ← ha, neg_smul, neg_smul]; abel
        have hAB0 : α • A + β • Pz = 0 := by
          have := congr_arg (fun X => Q * X * Q⁻¹) hTL_D
          simp only [Matrix.mul_zero, Matrix.zero_mul] at this
          calc α • A + β • Pz = (Q * Q⁻¹) * (α • A + β • Pz) * (Q * Q⁻¹) := by
                  rw [Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
            _ = Q * (Q⁻¹ * (α • A + β • Pz) * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
            _ = 0 := this
        have hdep := Fintype.linearIndependent_iff.mp hliP ![α, β] (by simpa [Fin.sum_univ_two] using hAB0)
        have hα0 : α = 0 := hdep 0
        have hβ0 : β = 0 := hdep 1
        have hD0 : W - (a 0 • U1 + a 1 • U2) = 0 := by rw [hD_eq, hα0, hβ0]; simp
        exact sub_eq_zero.mp hD0
      exact ⟨a 0, a 1, by rw [hW_eq, map_add, map_smul, map_smul, heU1, heU2]⟩
    rcases hW_e with ⟨s, t, hst_e⟩
    refine ⟨s, t, ?_⟩
    rw [hst, conjEquiv_mul, hst_e, he_Xv]
  -- Now apply `hker_e` to `Xv * Xv`, `U1 * U2`, and `U2 * U1`!
  -- Show `Bv' 0 0 = 0 ∧ Bv' 1 0 = 0`, which gives `Xv * Xv = 0`!
  have hTR_mem : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, blk22 0 X 0 0 ∈ (prodSubspace V).map e.toLinearMap →
      ∃ s t : ℂ, X = s • (E00 * Bv' + B1 * Dv) + t • (E11 * Bv' + (c • B1) * Dv) := by
    rintro X ⟨M, hM, hMe⟩
    change e M = blk22 0 X 0 0 at hMe
    obtain ⟨s, t, hst⟩ := hker_e M hM (by ext i j; rw [hMe]; fin_cases i <;> fin_cases j <;> simp [blk22])
    rw [hMe, blk22_smul, blk22_smul, blk22_add, blk22_mul] at hst
    refine ⟨s, t, ?_⟩
    have htr := ((blk22_eq_iff.mp hst).2.1)
    rw [htr]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul, Matrix.smul_mul, smul_eq_mul]; ring
  obtain ⟨sx, tx, hXv2_eq⟩ := hTR_mem (Bv' * Dv) ⟨Xv * Xv, mul_mem_prodSubspace hXv hXv, by
    change e (Xv * Xv) = _
    rw [conjEquiv_mul, he_Xv, blk22_mul]
    have hDv2 : Dv * Dv = 0 := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv]
    simp [hDv2]⟩
  obtain ⟨s12, t12, h12_eq⟩ := hTR_mem (E00 * (c • B1)) ⟨U1 * U2, mul_mem_prodSubspace hU1_mem hU2_mem, by
    change e (U1 * U2) = _
    rw [conjEquiv_mul, heU1, heU2, blk22_mul]
    have h0 : E00 * E11 = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E00, E11]
    simp [h0]⟩
  obtain ⟨s21, t21, h21_eq⟩ := hTR_mem (E11 * B1) ⟨U2 * U1, mul_mem_prodSubspace hU2_mem hU1_mem, by
    change e (U2 * U1) = _
    rw [conjEquiv_mul, heU2, heU1, blk22_mul]
    have h0 : E11 * E00 = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E00, E11]
    simp [h0]⟩
  have hb00 : Bv' 0 0 = 0 := by
    by_contra hb00
    have hsx0 : sx = 0 := by
      have h := congr_fun (congr_fun hXv2_eq 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv] at h
      simpa [hb00] using h
    have htx_ne : tx ≠ 0 := by
      intro h0; have h := congr_fun (congr_fun hXv2_eq 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, hsx0, h0] at h
      exact hb00 h
    have hb10 : Bv' 1 0 = 0 := by
      have h := congr_fun (congr_fun hXv2_eq 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, hsx0] at h
      simpa [htx_ne] using h
    have hrow1_T2 : Bv' 1 1 + c * B1 1 0 = 0 := by
      have h := congr_fun (congr_fun hXv2_eq 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, hsx0, hb10] at h
      exact (mul_eq_zero.mp (show tx * (Bv' 1 1 + c * B1 1 0) = 0 by linear_combination -h)).resolve_left htx_ne
    have hs21_0 : s21 = 0 := by
      have h := congr_fun (congr_fun h21_eq 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv] at h
      simpa [hb00] using h
    have hz10 : B1 1 0 = 0 := by
      have h := congr_fun (congr_fun h21_eq 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, hs21_0, hb10] at h
      exact h
    have hz11 : B1 1 1 = 0 := by
      have h := congr_fun (congr_fun h21_eq 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, hs21_0] at h
      linear_combination h + t21 * hrow1_T2
    -- Now `e U1` has ONLY ROW 0 NONZERO ⇒ `rank U1 = rank (e U1) = 1`, contradicting `hNoRk1`!
    have hrk1_e : Module.finrank ℂ (LinearMap.range (e U1).mulVecLin) = 1 :=
      rank_one_of_only_row (e U1) 0 0 (fun i j hi => by
        rw [heU1]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | simp [E00, blk22, hz10, hz11])
        (by rw [heU1]; simp [E00, blk22])
    have hrk1 : Module.finrank ℂ (LinearMap.range U1.mulVecLin) = 1 := by
      rwa [finrank_range_conjEquiv] at hrk1_e
    exact hNoRk1 U1 hU1_mem hrk1
  have hb10 : Bv' 1 0 = 0 := by
    by_contra hb10
    have htx0 : tx = 0 := by
      have h := congr_fun (congr_fun hXv2_eq 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv] at h
      simpa [hb10] using h
    have hsx_ne : sx ≠ 0 := by
      intro h0; have h := congr_fun (congr_fun hXv2_eq 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, htx0, h0] at h
      exact hb10 h
    have hrow0_T1 : Bv' 0 1 + B1 0 0 = 0 := by
      have h := congr_fun (congr_fun hXv2_eq 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, htx0, hb00] at h
      exact (mul_eq_zero.mp (show sx * (Bv' 0 1 + B1 0 0) = 0 by linear_combination -h)).resolve_left hsx_ne
    have ht12_0 : t12 = 0 := by
      have h := congr_fun (congr_fun h12_eq 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv] at h
      simpa [hb10] using h
    have hz00 : B1 0 0 = 0 := by
      have h := congr_fun (congr_fun h12_eq 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, ht12_0, hb00] at h
      simpa [hc_ne] using h
    have hz01 : B1 0 1 = 0 := by
      have h := congr_fun (congr_fun h12_eq 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, E11, Dv, ht12_0] at h
      exact (mul_eq_zero.mp (show c * B1 0 1 = 0 by linear_combination h + s12 * hrow0_T1)).resolve_left hc_ne
    -- Now `e U2` has ONLY ROW 1 NONZERO ⇒ `rank U2 = 1`, contradicting `hNoRk1`!
    have hrk1_e : Module.finrank ℂ (LinearMap.range (e U2).mulVecLin) = 1 :=
      rank_one_of_only_row (e U2) 1 1 (fun i j hi => by
        rw [heU2]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | simp [E11, blk22, hz00, hz01])
        (by rw [heU2]; simp [E11, blk22])
    have hrk1 : Module.finrank ℂ (LinearMap.range U2.mulVecLin) = 1 := by
      rwa [finrank_range_conjEquiv] at hrk1_e
    exact hNoRk1 U2 hU2_mem hrk1
  -- Both `Bv' 0 0 = 0` and `Bv' 1 0 = 0` ⇒ `Bv' * Dv = 0` ⇒ `e (Xv * Xv) = 0` ⇒ `Xv * Xv = 0`!
  have hXv2 : Xv * Xv = 0 := e.injective (by
    rw [conjEquiv_mul, map_zero, he_Xv, blk22_mul]
    have h1 : Bv' * Dv = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv, hb00, hb10]
    have h2 : Dv * Dv = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv]
    simp [h1, h2, blk22_zero])
  exact ⟨Xv, Xv, hXv, hXv, hXv_ne, hXv_ne, hXv2, hXv2⟩

/-- Helper for Case IIa `Z10 = 0`, Subcases 3b & 3c (`Q⁻¹ * P1 * Q = E01`). -/
private lemma mat4_case2a_z10_zero_sub3bc (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (A Bv Bz Pz : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A.det)
    (hXu : blk22 A 0 0 0 ∈ V)
    (hXv : blk22 0 Bv 0 ![![0, 1], ![0, 0]] ∈ V)
    (hZ : blk22 Pz Bz 0 0 ∈ V)
    (hWP2 : Module.finrank ℂ (prodSubspace (Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ)))) = 2)
    (hker_eq : ∀ M ∈ prodSubspace V,
      (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 →
      ∃ s t : ℂ, M = (s • blk22 A 0 0 0 + t • blk22 Pz Bz 0 0) * blk22 0 Bv 0 ![![0, 1], ![0, 0]])
    (P1 Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hP1_mem : P1 ∈ Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ)))
    (hP1_ne : P1 ≠ 0) (hP1_det : P1.det = 0)
    (hQ : IsUnit Q.det)
    (hQ_P1 : Q⁻¹ * P1 * Q = ![![0, 1], ![0, 0]]) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Dv : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
  let Xu := blk22 A 0 0 0
  let Xv := blk22 0 Bv 0 Dv
  let Z := blk22 Pz Bz 0 0
  have hXv_ne : Xv ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [Xv, Dv, blk22] using congr_fun (congr_fun h0 2) 3)
  let WP := Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  have hQinv : IsUnit Q⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hQ.ringInverse
  have hI2 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by simp
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
  let A' := Q⁻¹ * A * Q
  have hA'_det : A'.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact mul_ne_zero (mul_ne_zero (isUnit_iff_ne_zero.mp hQ.ringInverse) (isUnit_iff_ne_zero.mp hA)) (isUnit_iff_ne_zero.mp hQ)
  let WP' := WP.map (conjEquiv Q⁻¹ hQinv).toLinearMap
  have hWP'2 : Module.finrank ℂ (prodSubspace WP') = 2 := by
    rw [show WP' = WP.map (conjEquiv Q⁻¹ hQinv).toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]
    exact hWP2
  have hE01_in : E01 ∈ WP' := ⟨P1, hP1_mem, by
    change Q⁻¹ * P1 * Q⁻¹⁻¹ = E01; rw [Matrix.nonsing_inv_nonsing_inv Q hQ]; exact hQ_P1⟩
  have hA'_in : A' ∈ WP' := ⟨A, Submodule.subset_span (Or.inl rfl), by
    change Q⁻¹ * A * Q⁻¹⁻¹ = A'; rw [Matrix.nonsing_inv_nonsing_inv Q hQ]⟩
  -- Extract `U1 ∈ span{Xu, Z}` with `TL(Q⁻¹ * U1 * Q) = E01`!
  have hP1_sp : P1 ∈ Submodule.span ℂ (Set.range ![A, Pz]) := by
    have hset : WP = Submodule.span ℂ (Set.range ![A, Pz]) := by
      dsimp only [WP]; congr 1; exact range_vec2_p2 _ _
    exact hset ▸ hP1_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hP1_sp
  rcases hP1_sp with ⟨c1, hc1⟩
  let U1 : Matrix (Fin 4) (Fin 4) ℂ := c1 0 • Xu + c1 1 • Z
  have hU1_mem : U1 ∈ V := V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hZ)
  have hU1_blk : U1 = blk22 P1 (c1 1 • Bz) 0 0 := by
    simp only [U1, Xu, Z, blk22_smul, blk22_add, smul_zero, add_zero, zero_add]
    rw [blk22_eq_iff]; refine ⟨?_, rfl, rfl, rfl⟩
    simpa [Fin.sum_univ_two] using hc1
  -- Split on `A' 1 0 = 0` (Subcase 3b) vs `A' 1 0 ≠ 0` (Subcase 3c)!
  by_cases ha10 : A' 1 0 = 0
  · -- **Subcase 3b**: `A'` is upper triangular with `A' 0 0 ≠ 0, A' 1 1 ≠ 0`!
    -- Replace `Q` by `Q` (no extra conj needed!), shift `A'' = A' - A' 0 1 • E01`?
    -- Even simpler: keep `A' = ![![a1, a12], ![0, a2]]`, `a1 ≠ 0, a2 ≠ 0`! No shift needed!
    have ha1 : A' 0 0 ≠ 0 := fun h0 => hA'_det (by rw [Matrix.det_fin_two, h0, ha10]; ring)
    have ha2 : A' 1 1 ≠ 0 := fun h0 => hA'_det (by rw [Matrix.det_fin_two, h0, ha10]; ring)
    obtain ⟨hP, hPinv⟩ := blk22_conj_unit Q⁻¹ 1 hQinv hI2
    let e := conjEquiv (blk22 Q⁻¹ 0 0 1) hP
    let B1 := Q⁻¹ * (c1 1 • Bz)
    let Bv' := Q⁻¹ * Bv
    have heXu : e Xu = blk22 A' 0 0 0 := by
      change blk22 Q⁻¹ 0 0 1 * blk22 A 0 0 0 * (blk22 Q⁻¹ 0 0 1)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q hQ, mat_inv_one, blk22_mul, blk22_mul]; simp [A']
    have heU1 : e U1 = blk22 E01 B1 0 0 := by
      rw [hU1_blk]; change blk22 Q⁻¹ 0 0 1 * blk22 P1 (c1 1 • Bz) 0 0 * (blk22 Q⁻¹ 0 0 1)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q hQ, mat_inv_one, blk22_mul, blk22_mul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
      rw [hQ_P1]
    have heXv : e Xv = blk22 0 Bv' 0 Dv := by
      change blk22 Q⁻¹ 0 0 1 * blk22 0 Bv 0 Dv * (blk22 Q⁻¹ 0 0 1)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q hQ, mat_inv_one, blk22_mul, blk22_mul]; simp [Bv']
    -- `Xv * Xv ∈ ker TL`, so `e (Xv * Xv) = (s • e Xu + t • e U1) * e Xv`!
    have hXv2_eq : ∃ s t : ℂ, Bv' * Dv = s • (A' * Bv') + t • (E01 * Bv' + B1 * Dv) := by
      obtain ⟨s0, t0, hst⟩ := hker_eq (Xv * Xv) (mul_mem_prodSubspace hXv hXv) (by
        rw [show Xv * Xv = blk22 0 (Bv * Dv) 0 (Dv * Dv) by rw [blk22_mul]; simp]
        exact blk22_tl _ _ _ _)
      -- Since `A, P1` span `WP` (because `det A ≠ 0, det P1 = 0, P1 ≠ 0`), write `s0 • Xu + t0 • Z = s • Xu + t • U1`!
      have hc1_1 : c1 1 ≠ 0 := fun h0 => by
        have h1 : P1 = c1 0 • A := by simpa [Fin.sum_univ_two, h0] using hc1.symm
        have hc0 : c1 0 ≠ 0 := fun h0' => hP1_ne (by rw [h1, h0', zero_smul])
        have hne : P1.det ≠ 0 := by
          rw [h1, Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero 2 hc0) (isUnit_iff_ne_zero.mp hA)
        exact hne hP1_det
      let t := t0 * (c1 1)⁻¹
      let s := s0 - t * c1 0
      have hW_eq : s0 • Xu + t0 • Z = s • Xu + t • U1 := by
        dsimp only [U1, s, t]; ext i j; simp; field_simp [hc1_1]; ring
      rw [hW_eq] at hst
      have h1 := congr_arg e hst
      rw [conjEquiv_mul, conjEquiv_mul, map_add, map_smul, map_smul, heXu, heU1, heXv,
        blk22_smul, blk22_smul, blk22_add, blk22_mul, blk22_mul] at h1
      refine ⟨s, t, ?_⟩
      have htr := (blk22_eq_iff.mp h1).2.1
      simp only [Matrix.zero_mul, smul_zero, zero_add, Matrix.add_mul, Matrix.smul_mul, smul_add, add_assoc] at htr ⊢
      exact htr
    rcases hXv2_eq with ⟨s, t, hst⟩
    -- Look at `(1, 0)` of `hst`: `0 = s * (A' 1 1 * Bv' 1 0)`!
    -- Look at `(0, 0)` of `hst`: `0 = s * (A' 0 0 * Bv' 0 0 + A' 0 1 * Bv' 1 0) + t * Bv' 1 0`!
    -- Look at `(1, 1)` of `hst`: `Bv' 1 0 = s * (A' 1 1 * Bv' 1 1) + t * B1 1 0`!
    -- Look at `(0, 1)` of `hst`: `Bv' 0 0 = s * (A' 0 0 * Bv' 0 1 + A' 0 1 * Bv' 1 1) + t * (Bv' 1 1 + B1 0 0)`!
    have hb10 : Bv' 1 0 = 0 := by
      by_contra hb10
      have hs0 : s = 0 := by
        have h := congr_fun (congr_fun hst 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, Dv, ha10] at h
        simpa [ha2, hb10] using h
      have ht0 : t = 0 := by
        have h := congr_fun (congr_fun hst 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, Dv, hs0] at h
        simpa [hb10] using h
      have h := congr_fun (congr_fun hst 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, Dv, hs0, ht0] at h
      exact hb10 h
    by_cases hb00 : Bv' 0 0 = 0
    · have hXv2 : Xv * Xv = 0 := e.injective (by
        rw [conjEquiv_mul, map_zero, heXv, blk22_mul]
        have h1 : Bv' * Dv = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv, hb00, hb10]
        have h2 : Dv * Dv = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv]
        simp [h1, h2, blk22_zero])
      exact ⟨Xv, Xv, hXv, hXv, hXv_ne, hXv_ne, hXv2, hXv2⟩
    · -- `Bv' 0 0 ≠ 0 ∧ Bv' 1 0 = 0`: `(0,0)` gives `s = 0`, `(1,1)` gives `t * B1 1 0 = 0`, `(0,1)` gives `t ≠ 0` ⇒ `B1 1 0 = 0`!
      have hs0 : s = 0 := by
        have h := congr_fun (congr_fun hst 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, Dv, hb10] at h
        simpa [ha1, hb00] using h
      have ht_ne : t ≠ 0 := by
        intro h0; have h := congr_fun (congr_fun hst 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, Dv, hs0, h0] at h
        exact hb00 h
      have hz10 : B1 1 0 = 0 := by
        have h := congr_fun (congr_fun hst 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, Dv, hs0, hb10] at h
        simpa [ht_ne] using h
      -- Now `(α • U1 + β • Xv)^2` has ONLY entry `(0, 3)` nonzero! Pick quad root `(α, β) ≠ (0, 0)`!
      obtain ⟨α, β, hαβ, hq⟩ := exists_quad_root_c2 (B1 1 1) (B1 0 0 + Bv' 1 1) (Bv' 0 0)
      let W := α • U1 + β • Xv
      have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hU1_mem) (V.smul_mem _ hXv)
      have hW_ne : W ≠ 0 := fun h0 => by
        have h0' : e W = 0 := by rw [h0, map_zero]
        rw [map_add, map_smul, map_smul, heU1, heXv] at h0'
        have hα0 : α = 0 := by simpa [E01, Dv, blk22] using congr_fun (congr_fun h0' 0) 1
        have hβ0 : β = 0 := by simpa [E01, Dv, blk22] using congr_fun (congr_fun h0' 2) 3
        exact hαβ.elim (fun h => h hα0) (fun h => h hβ0)
      have hW2 : W * W = 0 := e.injective (by
        rw [conjEquiv_mul, map_zero, map_add, map_smul, map_smul, heU1, heXv,
          blk22_smul, blk22_smul, blk22_add, blk22_mul]
        rw [← blk22_zero, blk22_eq_iff]
        refine ⟨?_, ?_, by simp, ?_⟩
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E01]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
            simp [E01, Dv, hb10, hz10]
          linear_combination hq
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv])
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
  · -- **Subcase 3c**: `A' 1 0 ≠ 0`!
    -- Rescale `A1 := (A' 1 0)⁻¹ • A'` so `A1 1 0 = 1`. From `dim (WP' * WP') = 2`, `A1 0 0 + A1 1 1 = 0`!
    let A1 := (A' 1 0)⁻¹ • A'
    have hA1_in : A1 ∈ WP' := WP'.smul_mem _ hA'_in
    have hA1_10 : A1 1 0 = 1 := by simp [A1, inv_mul_cancel₀ ha10]
    have htrA1 : A1 0 0 + A1 1 1 = 0 := by
      by_contra htr
      have hli3 : LinearIndependent ℂ ![E01 * A1, A1 * E01, A1 * A1] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha2 : a 2 = 0 := by
          have h := congr_fun (congr_fun ha 1) 0
          simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, hA1_10] at h
          have htr' : A1 0 0 + A1 1 1 ≠ 0 := htr
          simpa [htr', add_comm] using h
        have ha0 : a 0 = 0 := by
          have h := congr_fun (congr_fun ha 0) 0
          simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, hA1_10, ha2] at h
          exact h
        have ha1 : a 1 = 0 := by
          have h := congr_fun (congr_fun ha 1) 1
          simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E01, hA1_10, ha2, ha0] at h
          exact h
        intro i; fin_cases i; exact ha0; exact ha1; exact ha2
      have hle : Submodule.span ℂ (Set.range ![E01 * A1, A1 * E01, A1 * A1]) ≤ prodSubspace WP' := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact mul_mem_prodSubspace hE01_in hA1_in
        · exact mul_mem_prodSubspace hA1_in hE01_in
        · exact mul_mem_prodSubspace hA1_in hA1_in
      have := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hli3, hWP'2] at this; simp at this
    -- Conjugate further by `S := ![![1, -A1 0 0], ![0, 1]]` (fixes `E01`!) so `S * A1 * S⁻¹ = ![![0, a], ![1, 0]]`!
    let S : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -A1 0 0], ![0, 1]]
    have hS : IsUnit S.det := by rw [Matrix.det_fin_two]; simp [S]
    have hSinv : S⁻¹ = ![![1, A1 0 0], ![0, 1]] := Matrix.inv_eq_right_inv (by
      ext i j; change (∑ k : Fin 2, S i k * (![![1, A1 0 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℂ) k j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [S])
    let Q' := Q * S⁻¹
    have hQ' : IsUnit Q'.det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hQ.mul hS.ringInverse
    have hQ'inv : IsUnit Q'⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hQ'.ringInverse
    have hQ'inv_eq : Q'⁻¹ = S * Q⁻¹ := Matrix.inv_eq_right_inv (by
      simp only [Q', Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul _ hS, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hQ])
    obtain ⟨hP, hPinv⟩ := blk22_conj_unit Q'⁻¹ 1 hQ'inv hI2
    let e := conjEquiv (blk22 Q'⁻¹ 0 0 1) hP
    let a := A1 0 0 ^ 2 + A1 0 1
    have ha_ne : a ≠ 0 := by
      intro ha0; apply hA'_det
      have h1 : A1.det = 0 := by
        rw [Matrix.det_fin_two, hA1_10]; linear_combination -ha0 + A1 0 0 * htrA1
      have h2 : A1.det = ((A' 1 0)⁻¹) ^ 2 * A'.det := by simp [A1]
      rw [h1] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero 2 (inv_ne_zero ha10))
    let Ac : Matrix (Fin 2) (Fin 2) ℂ := ![![0, a], ![1, 0]]
    let Xu' := (A' 1 0)⁻¹ • Xu
    have hXu'_mem : Xu' ∈ V := V.smul_mem _ hXu
    have heXu' : e Xu' = blk22 Ac 0 0 0 := by
      have hblk : Xu' = blk22 ((A' 1 0)⁻¹ • A) 0 0 0 := by simp [Xu', Xu, blk22_smul]
      rw [hblk]; change blk22 Q'⁻¹ 0 0 1 * blk22 _ 0 0 0 * (blk22 Q'⁻¹ 0 0 1)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q' hQ', mat_inv_one, blk22_mul, blk22_mul, blk22_eq_iff]
      refine ⟨?_, by simp, by simp, by simp⟩
      have hconj : Q'⁻¹ * ((A' 1 0)⁻¹ • A) * Q' = S * A1 * S⁻¹ := by
        rw [hQ'inv_eq]; simp only [Q', A1, A', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      simp only [Matrix.mul_zero, add_zero]
      rw [hconj]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [hSinv]; fin_cases i <;> fin_cases j <;>
        simp [S, Ac, a, hA1_10]
      · linear_combination -A1 0 0 * htrA1
      · linear_combination htrA1
    let B1 := Q'⁻¹ * (c1 1 • Bz)
    let Bv' := Q'⁻¹ * Bv
    have heU1 : e U1 = blk22 E01 B1 0 0 := by
      rw [hU1_blk]; change blk22 Q'⁻¹ 0 0 1 * blk22 P1 (c1 1 • Bz) 0 0 * (blk22 Q'⁻¹ 0 0 1)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q' hQ', mat_inv_one, blk22_mul, blk22_mul, blk22_eq_iff]
      refine ⟨?_, by simp [B1], by simp, by simp⟩
      have hconj : Q'⁻¹ * P1 * Q' = S * E01 * S⁻¹ := by
        rw [hQ'inv_eq, show Q' = Q * S⁻¹ from rfl]
        calc S * Q⁻¹ * P1 * (Q * S⁻¹) = S * (Q⁻¹ * P1 * Q) * S⁻¹ := by simp only [Matrix.mul_assoc]
          _ = S * E01 * S⁻¹ := by rw [hQ_P1]
      simp only [Matrix.mul_zero, add_zero]
      rw [hconj]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [hSinv]; fin_cases i <;> fin_cases j <;>
        simp [S, E01]
    have heXv : e Xv = blk22 0 Bv' 0 Dv := by
      change blk22 Q'⁻¹ 0 0 1 * blk22 0 Bv 0 Dv * (blk22 Q'⁻¹ 0 0 1)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q' hQ', mat_inv_one, blk22_mul, blk22_mul]; simp [Bv']
    -- Helper: any `M ∈ prodSubspace V` with `TL(e M) = 0` has `TR(e M) ∈ span{Ac * Bv', E01 * Bv' + B1 * Dv}`!
    have hc1_1 : c1 1 ≠ 0 := fun h0 => by
      have h1 : P1 = c1 0 • A := by simpa [Fin.sum_univ_two, h0] using hc1.symm
      have hc0 : c1 0 ≠ 0 := fun h0' => hP1_ne (by rw [h1, h0', zero_smul])
      have hne : P1.det ≠ 0 := by
        rw [h1, Matrix.det_smul, Fintype.card_fin]
        exact mul_ne_zero (pow_ne_zero 2 hc0) (isUnit_iff_ne_zero.mp hA)
      exact hne hP1_det
    have hTR_in : ∀ M ∈ prodSubspace V, ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        e M = blk22 0 X 0 0 → ∃ s t : ℂ, X = s • (Ac * Bv') + t • (E01 * Bv' + B1 * Dv) := by
      intro M hM X hMe
      have hTL0 : (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
        let M00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        let M01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
        let M10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩
        let M11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
        have h1 : Q'⁻¹ * M00 * Q' = 0 := by
          have h2 : e M = blk22 (Q'⁻¹ * M00 * Q') (Q'⁻¹ * M01) (M10 * Q') M11 := by
            conv_lhs => rw [eq_blk22 M]
            change blk22 Q'⁻¹ 0 0 1 * blk22 M00 M01 M10 M11 * (blk22 Q'⁻¹ 0 0 1)⁻¹ = _
            rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q' hQ', mat_inv_one, blk22_mul, blk22_mul]
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          rw [hMe] at h2
          exact (blk22_eq_iff.mp h2).1.symm
        have := congr_arg (fun Y => Q' * Y * Q'⁻¹) h1
        simp only [Matrix.mul_zero, Matrix.zero_mul] at this
        calc M00 = (Q' * Q'⁻¹) * M00 * (Q' * Q'⁻¹) := by rw [Matrix.mul_nonsing_inv _ hQ', Matrix.one_mul, Matrix.mul_one]
          _ = Q' * (Q'⁻¹ * M00 * Q') * Q'⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 0 := this
      obtain ⟨s0, t0, hst⟩ := hker_eq M hM hTL0
      let t := t0 * (c1 1)⁻¹
      let s := (s0 - t * c1 0) * A' 1 0
      have hW_eq : s0 • Xu + t0 • Z = s • Xu' + t • U1 := by
        dsimp only [Xu', U1, s, t]; ext i j; simp; field_simp [hc1_1, ha10]; ring
      rw [hW_eq] at hst
      have heW : e (s • Xu' + t • U1) = s • blk22 Ac 0 0 0 + t • blk22 E01 B1 0 0 := by
        rw [map_add, e.map_smul s Xu', e.map_smul t U1, heXu', heU1]
      have h1 := congr_arg e hst
      rw [hMe, conjEquiv_mul, heW, heXv, blk22_smul, blk22_smul, blk22_add, blk22_mul] at h1
      refine ⟨s, t, ?_⟩
      have htr := (blk22_eq_iff.mp h1).2.1
      simp only [smul_zero, zero_add, Matrix.add_mul, Matrix.smul_mul, smul_add, add_assoc] at htr ⊢
      exact htr
    -- Apply `hTR_in` to `Xv * Xv` and `Xu' * Xu' - a • (Xu' * U1) - a • (U1 * Xu')`!
    obtain ⟨sx, tx, hXv2_eq⟩ := hTR_in (Xv * Xv) (mul_mem_prodSubspace hXv hXv) (Bv' * Dv) (by
      rw [conjEquiv_mul, heXv, blk22_mul]
      have h2 : Dv * Dv = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv]
      simp [h2])
    by_cases hb00 : Bv' 0 0 ≠ 0
    · -- `b00 ≠ 0`: `(1, 0)` of `hXv2_eq` forces `sx = 0`, then `(0, 1)` forces `tx ≠ 0`, `(0, 0)` forces `b10 = 0`, `(1, 1)` forces `z10 = 0`!
      have hsx0 : sx = 0 := by
        have h := congr_fun (congr_fun hXv2_eq 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [Ac, E01, Dv] at h
        simpa [hb00] using h
      have htx_ne : tx ≠ 0 := by
        intro h0; have h := congr_fun (congr_fun hXv2_eq 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [Ac, E01, Dv, hsx0, h0] at h
        exact hb00 h
      have hb10 : Bv' 1 0 = 0 := by
        have h := congr_fun (congr_fun hXv2_eq 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [Ac, E01, Dv, hsx0] at h
        simpa [htx_ne] using h
      have hz10 : B1 1 0 = 0 := by
        have h := congr_fun (congr_fun hXv2_eq 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [Ac, E01, Dv, hsx0, hb10] at h
        simpa [htx_ne] using h
      obtain ⟨α, β, hαβ, hq⟩ := exists_quad_root_c2 (B1 1 1) (B1 0 0 + Bv' 1 1) (Bv' 0 0)
      let W := α • U1 + β • Xv
      have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hU1_mem) (V.smul_mem _ hXv)
      have hW_ne : W ≠ 0 := fun h0 => by
        have h0' : e W = 0 := by rw [h0, map_zero]
        rw [map_add, map_smul, map_smul, heU1, heXv] at h0'
        exact hαβ.elim (fun h => h (by simpa [E01, Dv, blk22] using congr_fun (congr_fun h0' 0) 1))
          (fun h => h (by simpa [E01, Dv, blk22] using congr_fun (congr_fun h0' 2) 3))
      have hW2 : W * W = 0 := e.injective (by
        rw [conjEquiv_mul, map_zero, map_add, map_smul, map_smul, heU1, heXv,
          blk22_smul, blk22_smul, blk22_add, blk22_mul, ← blk22_zero, blk22_eq_iff]
        refine ⟨?_, ?_, by simp, ?_⟩
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E01]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E01, Dv, hb10, hz10]
          linear_combination hq
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv])
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
    · -- `b00 = 0`: `M2 = Xu'*Xu' - a • (Xu'*U1) - a • (U1*Xu')` gives `z00 = 0`, then `(α • (Xu' - a • U1) + β • Xv)^2` only has `(1,3)` nonzero!
      push Not at hb00
      have hM2_mem : Xu' * Xu' - a • (Xu' * U1) - a • (U1 * Xu') ∈ prodSubspace V :=
        (prodSubspace V).sub_mem
          ((prodSubspace V).sub_mem (mul_mem_prodSubspace hXu'_mem hXu'_mem)
            ((prodSubspace V).smul_mem _ (mul_mem_prodSubspace hXu'_mem hU1_mem)))
          ((prodSubspace V).smul_mem _ (mul_mem_prodSubspace hU1_mem hXu'_mem))
      obtain ⟨r1, r2, hM2_eq⟩ := hTR_in _ hM2_mem ((-a) • (Ac * B1)) (by
        rw [map_sub, map_sub, e.map_smul a (Xu' * U1), e.map_smul a (U1 * Xu'),
          conjEquiv_mul, conjEquiv_mul, conjEquiv_mul, heXu', heU1, blk22_mul, blk22_mul, blk22_mul]
        have hTL : Ac * Ac - a • (Ac * E01) - a • (E01 * Ac) = 0 := by
          ext i j; rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
            Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [Ac, E01]
        have hsub : ∀ X1 Y1 X2 Y2 X3 Y3 : Matrix (Fin 2) (Fin 2) ℂ,
            blk22 X1 Y1 0 0 - a • blk22 X2 Y2 0 0 - a • blk22 X3 Y3 0 0 =
            blk22 (X1 - a • X2 - a • X3) (Y1 - a • Y2 - a • Y3) 0 0 := fun _ _ _ _ _ _ => by
          ext i j; fin_cases i <;> fin_cases j <;> simp [blk22]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
        rw [hsub, hTL, blk22_eq_iff]; simp [neg_smul])
      have hz00 : B1 0 0 = 0 := by
        have h := congr_fun (congr_fun hM2_eq 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [Ac, E01, Dv, hb00] at h
        simpa [ha_ne] using h
      let W0 := Xu' - a • U1
      have hW0_mem : W0 ∈ V := V.sub_mem hXu'_mem (V.smul_mem _ hU1_mem)
      let M0 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![1, 0]]
      have heW0 : e W0 = blk22 M0 ((-a) • B1) 0 0 := by
        rw [show W0 = Xu' - a • U1 from rfl, map_sub, e.map_smul a U1, heXu', heU1]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ac, E01, M0, blk22]
      obtain ⟨α, β, hαβ, hq⟩ := exists_quad_root_c2 (-a * B1 0 1) (Bv' 0 1 - a * B1 1 0) (Bv' 1 0)
      let W := α • W0 + β • Xv
      have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hW0_mem) (V.smul_mem _ hXv)
      have hW_ne : W ≠ 0 := fun h0 => by
        have h0' : e W = 0 := by rw [h0, map_zero]
        rw [map_add, e.map_smul α W0, e.map_smul β Xv, heW0, heXv] at h0'
        exact hαβ.elim (fun h => h (by simpa [M0, Dv, blk22] using congr_fun (congr_fun h0' 1) 0))
          (fun h => h (by simpa [M0, Dv, blk22] using congr_fun (congr_fun h0' 2) 3))
      have hW2 : W * W = 0 := e.injective (by
        rw [conjEquiv_mul, map_zero, map_add, e.map_smul α W0, e.map_smul β Xv, heW0, heXv]
        simp only [blk22_smul, blk22_add, blk22_mul]
        rw [← blk22_zero, blk22_eq_iff]
        refine ⟨?_, ?_, by simp, ?_⟩
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [M0]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [M0, Dv, hb00, hz00]
          linear_combination hq
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Dv])
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩

/-- Helper for Case IIa `Z10 = 0`, Case C (`dim WP = 2, dim WS = 1, Dv = E01`, `ker TL = W' * Xv`). -/
private lemma mat4_case2a_z10_zero_sub3 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (A Bv Bz Pz : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A.det)
    (hXu : blk22 A 0 0 0 ∈ V)
    (hXv : blk22 0 Bv 0 ![![0, 1], ![0, 0]] ∈ V)
    (hZ : blk22 Pz Bz 0 0 ∈ V)
    (hliP : LinearIndependent ℂ ![A, Pz])
    (hWP2 : Module.finrank ℂ (prodSubspace (Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ)))) = 2)
    (hker_eq : ∀ M ∈ prodSubspace V,
      (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 →
      ∃ s t : ℂ, M = (s • blk22 A 0 0 0 + t • blk22 Pz Bz 0 0) * blk22 0 Bv 0 ![![0, 1], ![0, 0]]) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let WP := Submodule.span ℂ ({A, Pz} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  have hdimWP : Module.finrank ℂ WP = 2 := by
    have hset : WP = Submodule.span ℂ (Set.range ![A, Pz]) := by
      dsimp only [WP]; congr 1; exact range_vec2_p2 _ _
    rw [hset, finrank_span_eq_card hliP]; simp
  obtain ⟨P1, hP1_mem, hP1_ne, hP1_det⟩ := exists_det_zero_of_finrank_two_mat2 WP hdimWP
  rcases exists_conj_mat2_rk1 P1 hP1_ne hP1_det with ⟨Q, sc, hQ, _, hQ_P1⟩ | ⟨Q, hQ, hQ_P1⟩
  · exact mat4_case2a_z10_zero_sub3a V hNoRk1 A Bv Bz Pz hA hXu hXv hZ hliP hWP2 hker_eq P1 Q sc hP1_mem hQ hQ_P1
  · exact mat4_case2a_z10_zero_sub3bc V A Bv Bz Pz hA hXu hXv hZ hWP2 hker_eq P1 Q hP1_mem hP1_ne hP1_det hQ hQ_P1

/-- Case IIa with `Z10 = 0`: `Xu = blk22 A 0 0 0` (`IsUnit A.det`), `Xv = blk22 0 Bv 0 Dv`
    (`Bv ≠ 0, Dv ≠ 0`), `Z = blk22 Z00 Z01 0 Z11`. -/
private lemma mat4_case2a_z10_zero (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (A Bv Dv Z00 Z01 Z11 : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A.det) (hBv : Bv ≠ 0) (hDv : Dv ≠ 0)
    (hXu : blk22 A 0 0 0 ∈ V) (hXv : blk22 0 Bv 0 Dv ∈ V) (hZ : blk22 Z00 Z01 0 Z11 ∈ V)
    (hli : LinearIndependent ℂ ![blk22 A 0 0 0, blk22 0 Bv 0 Dv, blk22 Z00 Z01 0 Z11]) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xu := blk22 A 0 0 0; let Xv := blk22 0 Bv 0 Dv; let Z := blk22 Z00 Z01 0 Z11
  have hA_ne : A ≠ 0 := fun h0 => (isUnit_iff_ne_zero.mp hA) (by rw [h0, Matrix.det_zero])
  have hXu_ne : Xu ≠ 0 := fun h0 => hA_ne ((blk22_eq_iff.mp (h0.trans blk22_zero.symm)).1)
  have hXv_ne : Xv ≠ 0 := fun h0 => hDv ((blk22_eq_iff.mp (h0.trans blk22_zero.symm)).2.2.2)
  let WP := Submodule.span ℂ ({A, Z00} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  let WS := Submodule.span ℂ ({Dv, Z11} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  by_cases hZ00_in : Z00 ∈ Submodule.span ℂ {A}
  · -- **Case B (`dim WP = 1`)**: shift `Z' = Z - α • Xu = blk22 0 Z01' 0 Z11`!
    rw [Submodule.mem_span_singleton] at hZ00_in; rcases hZ00_in with ⟨α, hα⟩
    let Z' := Z - α • Xu
    have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXu)
    have hZ'_blk : Z' = blk22 0 Z01 0 Z11 := by
      dsimp only [Z', Z, Xu]; rw [sub_eq_add_neg, show -(α • blk22 A 0 0 0) = (-α) • blk22 A 0 0 0 by simp,
        blk22_smul, blk22_add, blk22_eq_iff]
      exact ⟨by rw [← hα, neg_smul, add_neg_cancel], by simp, by simp, by simp⟩
    have hli_XvZ' : LinearIndependent ℂ ![Xv, Z'] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have hdep := Fintype.linearIndependent_iff.mp hli ![-a 1 * α, a 0, a 1] (by
        dsimp only [Z'] at ha; simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, smul_sub, smul_smul] at ha ⊢
        ext i j; have := congr_fun (congr_fun ha i) j; simp at this ⊢; linear_combination this)
      intro i; fin_cases i; exact hdep 1; exact hdep 2
    by_cases hTR_dep : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s • Bv + t • Z01 = 0
    · rcases hTR_dep with ⟨s, t, hst, hTR0⟩
      let W := s • Xv + t • Z'
      have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ'_mem)
      have hW_ne : W ≠ 0 := fun h0 => by
        have hdep := Fintype.linearIndependent_iff.mp hli_XvZ' ![s, t] (by simpa [Fin.sum_univ_two] using h0)
        exact hst.elim (fun h => h (hdep 0)) (fun h => h (hdep 1))
      have hW_blk : W = blk22 0 0 0 (s • Dv + t • Z11) := by
        dsimp only [W, Xv]; rw [hZ'_blk, blk22_smul, blk22_smul, blk22_add, hTR0]; simp
      refine ⟨Xu, W, hXu, hW_mem, hXu_ne, hW_ne, ?_, ?_⟩
      · rw [hW_blk, blk22_mul]; simp [blk22_zero]
      · rw [hW_blk, blk22_mul]; simp [blk22_zero]
    · -- `Bv, Z01` are linearly independent ⇒ `Xu*Xu, Xu*Xv, Xu*Z'` give 3 dims in `ker BR` ⇒ `dim (range BR) ≤ 1` ⇒ `dim WS = 1`!
      push Not at hTR_dep
      have hli_TR : LinearIndependent ℂ ![Bv, Z01] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        by_contra hne; push Not at hne; rcases hne with ⟨i₀, hi₀⟩
        have hst : a 0 ≠ 0 ∨ a 1 ≠ 0 := by fin_cases i₀; exact Or.inl hi₀; exact Or.inr hi₀
        exact hTR_dep (a 0) (a 1) hst (by simpa [Fin.sum_univ_two] using ha)
      let br : prodSubspace V →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
        { toFun := fun M => Matrix.of fun i j => M.val ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hli3 : LinearIndependent ℂ ![Xu * Xu, Xu * Xv, Xu * Z'] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have hmul0 : Xu * Xu = blk22 (A * A) 0 0 0 := by rw [blk22_mul]; simp
        have hmul1 : Xu * Xv = blk22 0 (A * Bv) 0 0 := by rw [blk22_mul]; simp
        have hmul2 : Xu * Z' = blk22 0 (A * Z01) 0 0 := by rw [hZ'_blk, blk22_mul]; simp
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hmul0, hmul1, hmul2, blk22_smul, blk22_add] at ha
        rw [← blk22_zero, blk22_eq_iff] at ha
        have ha0 : a 0 = 0 := by
          have h1 : a 0 • (A * A) = 0 := by simpa using ha.1
          have hAA_ne : A * A ≠ 0 := fun h0 => (isUnit_iff_ne_zero.mp hA) (by
            have := congr_arg Matrix.det h0; rw [Matrix.det_mul, Matrix.det_zero] at this
            exact mul_self_eq_zero.mp this)
          exact (smul_eq_zero.mp h1).resolve_right hAA_ne
        have h12 : A * (a 1 • Bv + a 2 • Z01) = 0 := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]; simpa using ha.2.1
        have h12' : a 1 • Bv + a 2 • Z01 = 0 :=
          mat_mul_left_injective hA (by rw [h12, Matrix.mul_zero])
        have hdep := Fintype.linearIndependent_iff.mp hli_TR ![a 1, a 2] (by simpa [Fin.sum_univ_two] using h12')
        intro i; fin_cases i; exact ha0; exact hdep 0; exact hdep 1
      have hS3_ker : Submodule.span ℂ (Set.range ![Xu * Xu, Xu * Xv, Xu * Z']) ≤ (LinearMap.ker br).map (prodSubspace V).subtype := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
        · exact ⟨⟨Xu * Xu, mul_mem_prodSubspace hXu hXu⟩, by
            change (Matrix.of fun i j : Fin 2 => (Xu * Xu) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
            rw [show Xu * Xu = blk22 (A * A) 0 0 0 by rw [blk22_mul]; simp]; exact blk22_br _ _ _ _, rfl⟩
        · exact ⟨⟨Xu * Xv, mul_mem_prodSubspace hXu hXv⟩, by
            change (Matrix.of fun i j : Fin 2 => (Xu * Xv) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
            rw [show Xu * Xv = blk22 0 (A * Bv) 0 0 by rw [blk22_mul]; simp]; exact blk22_br _ _ _ _, rfl⟩
        · exact ⟨⟨Xu * Z', mul_mem_prodSubspace hXu hZ'_mem⟩, by
            change (Matrix.of fun i j : Fin 2 => (Xu * Z') ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
            rw [show Xu * Z' = blk22 0 (A * Z01) 0 0 by rw [hZ'_blk, blk22_mul]; simp]; exact blk22_br _ _ _ _, rfl⟩
      have hdim_ker : 3 ≤ Module.finrank ℂ (LinearMap.ker br) := by
        have h1 := Submodule.finrank_mono hS3_ker
        rw [finrank_span_eq_card hli3, ← (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (LinearMap.ker br)).finrank_eq] at h1
        simpa using h1
      have hrg_le1 : Module.finrank ℂ (LinearMap.range br) ≤ 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker br; omega
      have hWS_le : prodSubspace WS ≤ LinearMap.range br := by
        rw [prodSubspace, Submodule.span_le]
        rintro _ ⟨M1, hM1, M2, hM2, rfl⟩
        have hset : WS = Submodule.span ℂ (Set.range ![Dv, Z11]) := by
          dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
        rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
        rcases hM1 with ⟨c1, rfl⟩; rcases hM2 with ⟨c2, rfl⟩
        let W1 := c1 0 • Xv + c1 1 • Z'
        let W2 := c2 0 • Xv + c2 1 • Z'
        refine ⟨⟨W1 * W2, mul_mem_prodSubspace (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ'_mem))
          (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ'_mem))⟩, ?_⟩
        have hW1 : W1 = blk22 0 (c1 0 • Bv + c1 1 • Z01) 0 (c1 0 • Dv + c1 1 • Z11) := by
          simp [W1, Xv, hZ'_blk, blk22_smul, blk22_add]
        have hW2 : W2 = blk22 0 (c2 0 • Bv + c2 1 • Z01) 0 (c2 0 • Dv + c2 1 • Z11) := by
          simp [W2, Xv, hZ'_blk, blk22_smul, blk22_add]
        change (Matrix.of fun i j : Fin 2 => (W1 * W2) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = _
        rw [hW1, hW2, blk22_mul, blk22_br]; simp [Fin.sum_univ_two]
      have hdimWS_ne2 : Module.finrank ℂ WS ≠ 2 := fun h2 => by
        have := (mat2_dim2_vv_ge2 WS h2).trans ((Submodule.finrank_mono hWS_le).trans hrg_le1); omega
      have hZ11_in : Z11 ∈ Submodule.span ℂ {Dv} := by
        by_contra hnot
        have hli_S : LinearIndependent ℂ ![Dv, Z11] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha1 : a 1 = 0 := by
            by_contra h1; apply hnot; rw [Submodule.mem_span_singleton]
            refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
            have h2 : a 0 • Dv + a 1 • Z11 = 0 := by simpa [Fin.sum_univ_two] using ha
            ext i j; have := congr_fun (congr_fun h2 i) j; simp at this ⊢
            apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination -this
          have ha0 : a 0 = 0 := by simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hDv
          intro i; fin_cases i; exact ha0; exact ha1
        apply hdimWS_ne2
        have hset : WS = Submodule.span ℂ (Set.range ![Dv, Z11]) := by
          dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
        rw [hset, finrank_span_eq_card hli_S]; simp
      rw [Submodule.mem_span_singleton] at hZ11_in; rcases hZ11_in with ⟨β, hβ⟩
      let W := Z' - β • Xv
      have hW_mem : W ∈ V := V.sub_mem hZ'_mem (V.smul_mem _ hXv)
      have hW_ne : W ≠ 0 := fun h0 => by
        have hdep := Fintype.linearIndependent_iff.mp hli_XvZ' ![-β, 1] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
          rw [add_comm, ← sub_eq_add_neg]; exact h0)
        exact (one_ne_zero : (1 : ℂ) ≠ 0) (hdep 1)
      have hW_blk : W = blk22 0 (Z01 - β • Bv) 0 0 := by
        dsimp only [W, Xv]; rw [hZ'_blk, sub_eq_add_neg, show -(β • blk22 0 Bv 0 Dv) = (-β) • blk22 0 Bv 0 Dv by simp,
          blk22_smul, blk22_add, blk22_eq_iff]
        exact ⟨by simp, by simp [sub_eq_add_neg, neg_smul], by simp, by rw [← hβ, neg_smul, add_neg_cancel]⟩
      have hW2 : W * W = 0 := by rw [hW_blk, blk22_mul]; simp [blk22_zero]
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
  · -- `Z00 ∉ span{A}` ⇒ `A, Z00` linearly independent (`dim WP = 2`)!
    have hliP : LinearIndependent ℂ ![A, Z00] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have ha1 : a 1 = 0 := by
        by_contra h1; apply hZ00_in; rw [Submodule.mem_span_singleton]
        refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
        have h2 : a 0 • A + a 1 • Z00 = 0 := by simpa [Fin.sum_univ_two] using ha
        ext i j; have := congr_fun (congr_fun h2 i) j; simp at this ⊢
        apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination -this
      have ha0 : a 0 = 0 := by simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hA_ne
      intro i; fin_cases i; exact ha0; exact ha1
    have hdimWP : Module.finrank ℂ WP = 2 := by
      have hset : WP = Submodule.span ℂ (Set.range ![A, Z00]) := by
        dsimp only [WP]; congr 1; exact range_vec2_p2 _ _
      rw [hset, finrank_span_eq_card hliP]; simp
    by_cases hZ11_in : Z11 ∈ Submodule.span ℂ {Dv}
    · -- **Case C (`dim WP = 2, dim WS = 1`)**: shift `Z' = Z - β • Xv = blk22 Z00 Z01' 0 0`!
      rw [Submodule.mem_span_singleton] at hZ11_in; rcases hZ11_in with ⟨β, hβ⟩
      let Z01' := Z01 - β • Bv
      let Z' := Z - β • Xv
      have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
      have hZ'_blk : Z' = blk22 Z00 Z01' 0 0 := by
        dsimp only [Z', Z, Xv, Z01']; rw [sub_eq_add_neg, show -(β • blk22 0 Bv 0 Dv) = (-β) • blk22 0 Bv 0 Dv by simp,
          blk22_smul, blk22_add, blk22_eq_iff]
        exact ⟨by simp, by simp [sub_eq_add_neg, neg_smul], by simp, by rw [← hβ, neg_smul, add_neg_cancel]⟩
      by_cases hmulXv_dep : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ (s • Xu + t • Z') * Xv = 0
      · rcases hmulXv_dep with ⟨s, t, hst, hWXv⟩
        let W := s • Xu + t • Z'
        have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hZ'_mem)
        have hW_ne : W ≠ 0 := fun h0 => by
          have hTL : s • A + t • Z00 = 0 := by
            have hW_blk : W = blk22 (s • A + t • Z00) (t • Z01') 0 0 := by
              simp [W, Xu, hZ'_blk, blk22_smul, blk22_add]
            rw [hW_blk, ← blk22_zero, blk22_eq_iff] at h0; exact h0.1
          have hdep := Fintype.linearIndependent_iff.mp hliP ![s, t] (by simpa [Fin.sum_univ_two] using hTL)
          exact hst.elim (fun h => h (hdep 0)) (fun h => h (hdep 1))
        have hXvW : Xv * W = 0 := by
          have hW_blk : W = blk22 (s • A + t • Z00) (t • Z01') 0 0 := by
            simp [W, Xu, hZ'_blk, blk22_smul, blk22_add]
          rw [hW_blk, blk22_mul]; simp [blk22_zero]
        exact ⟨W, Xv, hW_mem, hXv, hW_ne, hXv_ne, hWXv, hXvW⟩
      · -- `Xu * Xv, Z' * Xv` are linearly independent inside `ker TL`!
        push Not at hmulXv_dep
        have hli_ker : LinearIndependent ℂ ![Xu * Xv, Z' * Xv] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          by_contra hne; push Not at hne; rcases hne with ⟨i₀, hi₀⟩
          have hst : a 0 ≠ 0 ∨ a 1 ≠ 0 := by fin_cases i₀; exact Or.inl hi₀; exact Or.inr hi₀
          apply hmulXv_dep (a 0) (a 1) hst
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
          simpa [Fin.sum_univ_two] using ha
        -- Define `tl : prodSubspace V →ₗ[ℂ] M_2(ℂ)` and `pPS : prodSubspace V →ₗ[ℂ] M_2(ℂ) × M_2(ℂ)`!
        let tl : prodSubspace V →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
          { toFun := fun M => Matrix.of fun i j => M.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hWP_le_tl : prodSubspace WP ≤ LinearMap.range tl := by
          rw [prodSubspace, Submodule.span_le]
          rintro _ ⟨M1, hM1, M2, hM2, rfl⟩
          have hset : WP = Submodule.span ℂ (Set.range ![A, Z00]) := by
            dsimp only [WP]; congr 1; exact range_vec2_p2 _ _
          rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
          rcases hM1 with ⟨c1, rfl⟩; rcases hM2 with ⟨c2, rfl⟩
          let W1 := c1 0 • Xu + c1 1 • Z'; let W2 := c2 0 • Xu + c2 1 • Z'
          refine ⟨⟨W1 * W2, mul_mem_prodSubspace (V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hZ'_mem))
            (V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hZ'_mem))⟩, ?_⟩
          have hW1 : W1 = blk22 (c1 0 • A + c1 1 • Z00) (c1 1 • Z01') 0 0 := by simp [W1, Xu, hZ'_blk, blk22_smul, blk22_add]
          have hW2 : W2 = blk22 (c2 0 • A + c2 1 • Z00) (c2 1 • Z01') 0 0 := by simp [W2, Xu, hZ'_blk, blk22_smul, blk22_add]
          change (Matrix.of fun i j : Fin 2 => (W1 * W2) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = _
          rw [hW1, hW2, blk22_mul, blk22_tl]; simp [Fin.sum_univ_two]
        have hS2_le_ker : Submodule.span ℂ (Set.range ![Xu * Xv, Z' * Xv]) ≤ (LinearMap.ker tl).map (prodSubspace V).subtype := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
          · exact ⟨⟨Xu * Xv, mul_mem_prodSubspace hXu hXv⟩, by
              change (Matrix.of fun i j : Fin 2 => (Xu * Xv) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0
              rw [show Xu * Xv = blk22 0 (A * Bv) 0 0 by rw [blk22_mul]; simp]; exact blk22_tl _ _ _ _, rfl⟩
          · exact ⟨⟨Z' * Xv, mul_mem_prodSubspace hZ'_mem hXv⟩, by
              change (Matrix.of fun i j : Fin 2 => (Z' * Xv) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0
              rw [show Z' * Xv = blk22 0 (Z00 * Bv + Z01' * Dv) 0 0 by rw [hZ'_blk, blk22_mul]; simp]; exact blk22_tl _ _ _ _, rfl⟩
        have hWP_ge2 := mat2_dim2_vv_ge2 WP hdimWP
        have htl_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range tl) := hWP_ge2.trans (Submodule.finrank_mono hWP_le_tl)
        have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker tl) := by
          have h1 := Submodule.finrank_mono hS2_le_ker
          rw [finrank_span_eq_card hli_ker, ← (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (LinearMap.ker tl)).finrank_eq] at h1
          simpa using h1
        have hrn_tl := LinearMap.finrank_range_add_finrank_ker tl
        have hker_eq2 : Module.finrank ℂ (LinearMap.ker tl) = 2 := by omega
        have hWP2 : Module.finrank ℂ (prodSubspace WP) = 2 := by
          have := Submodule.finrank_mono hWP_le_tl; omega
        have hker_span : (LinearMap.ker tl).map (prodSubspace V).subtype =
            Submodule.span ℂ (Set.range ![Xu * Xv, Z' * Xv]) := by
          refine (Submodule.eq_of_le_of_finrank_eq hS2_le_ker ?_).symm
          rw [finrank_span_eq_card hli_ker, ← (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (LinearMap.ker tl)).finrank_eq, hker_eq2]
          simp
        have hker_all : ∀ M ∈ prodSubspace V,
            (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 →
            ∃ s t : ℂ, M = (s • Xu + t • Z') * Xv := by
          intro M hM hTL0
          have hm : M ∈ Submodule.span ℂ (Set.range ![Xu * Xv, Z' * Xv]) := by
            rw [← hker_span]; exact ⟨⟨M, hM⟩, hTL0, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun] at hm; rcases hm with ⟨a, ha⟩
          exact ⟨a 0, a 1, by rw [← ha, Fin.sum_univ_two, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]; rfl⟩
        -- Apply `hker_all` to `Xv * Xv`: `BR(Xv * Xv) = Dv * Dv` MUST be `0` because `(s Xu + t Z') * Xv` has `BR = 0`!
        obtain ⟨sx, tx, hXv2_ker⟩ := hker_all (Xv * Xv) (mul_mem_prodSubspace hXv hXv) (by
          rw [show Xv * Xv = blk22 0 (Bv * Dv) 0 (Dv * Dv) by rw [blk22_mul]; simp]; exact blk22_tl _ _ _ _)
        have hDv2 : Dv * Dv = 0 := by
          have h1 : Xv * Xv = blk22 0 (Bv * Dv) 0 (Dv * Dv) := by rw [blk22_mul]; simp
          have h2 : (sx • Xu + tx • Z') * Xv = blk22 0 ((sx • A + tx • Z00) * Bv + (tx • Z01') * Dv) 0 0 := by
            have : sx • Xu + tx • Z' = blk22 (sx • A + tx • Z00) (tx • Z01') 0 0 := by
              simp [Xu, hZ'_blk, blk22_smul, blk22_add]
            rw [this, blk22_mul]; simp
          rw [h1, h2, blk22_eq_iff] at hXv2_ker; exact hXv2_ker.2.2.2
        -- Since `Dv ≠ 0` and `Dv * Dv = 0`, `det Dv = 0` and `Dv` conjugates to `E01`!
        have hDv_det : Dv.det = 0 := by
          have := congr_arg Matrix.det hDv2; rw [Matrix.det_mul, Matrix.det_zero] at this
          exact mul_self_eq_zero.mp this
        obtain ⟨Q2, hQ2, hQ2_Dv⟩ : ∃ Q2 : Matrix (Fin 2) (Fin 2) ℂ, IsUnit Q2.det ∧
            Q2⁻¹ * Dv * Q2 = ![![0, 1], ![0, 0]] := by
          rcases exists_conj_mat2_rk1 Dv hDv hDv_det with ⟨Q2, sc, hQ2, hsc, hQ2_E00⟩ | hok
          · exfalso
            have h0 : (Q2⁻¹ * (sc • Dv) * Q2) * (Q2⁻¹ * (sc • Dv) * Q2) = 0 := by
              calc (Q2⁻¹ * (sc • Dv) * Q2) * (Q2⁻¹ * (sc • Dv) * Q2)
                  = (sc * sc) • (Q2⁻¹ * Dv * (Q2 * Q2⁻¹) * Dv * Q2) := by
                      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
                _ = (sc * sc) • (Q2⁻¹ * (Dv * Dv) * Q2) := by
                      rw [Matrix.mul_nonsing_inv _ hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hDv2, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
            let E00 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
            rw [show Q2⁻¹ * (sc • Dv) * Q2 = E00 from hQ2_E00] at h0
            have h00 := congr_fun (congr_fun h0 0) 0
            rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
            simp [E00] at h00
          · exact hok
        -- Conjugate `V` by `blk22 1 0 0 Q2⁻¹` (fixes `TL` blocks, sends `Dv ↦ E01`) and call `mat4_case2a_z10_zero_sub3`!
        have hQ2inv : IsUnit Q2⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hQ2.ringInverse
        have hI2 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by simp
        obtain ⟨hP, hPinv⟩ := blk22_conj_unit 1 Q2⁻¹ hI2 hQ2inv
        let e2 := conjEquiv (blk22 1 0 0 Q2⁻¹) hP
        let V2 := V.map e2.toLinearMap
        have hNoRk1_2 : ∀ X ∈ V2, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1 := by
          rintro _ ⟨X, hX, rfl⟩ hrk1
          apply hNoRk1 X hX
          change Module.finrank ℂ (LinearMap.range (e2 X).mulVecLin) = 1 at hrk1
          rwa [finrank_range_conjEquiv] at hrk1
        have he2_Xu : e2 Xu = blk22 A 0 0 0 := by
          change blk22 1 0 0 Q2⁻¹ * blk22 A 0 0 0 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
          rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]; simp
        have he2_Xv : e2 Xv = blk22 0 (Bv * Q2) 0 ![![0, 1], ![0, 0]] := by
          change blk22 1 0 0 Q2⁻¹ * blk22 0 Bv 0 Dv * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
          rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          rw [hQ2_Dv]
        have he2_Z' : e2 Z' = blk22 Z00 (Z01' * Q2) 0 0 := by
          rw [hZ'_blk]; change blk22 1 0 0 Q2⁻¹ * blk22 Z00 Z01' 0 0 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
          rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]; simp
        have hker2 : ∀ M' ∈ prodSubspace V2,
            (Matrix.of fun i j : Fin 2 => M' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 →
            ∃ s t : ℂ, M' = (s • blk22 A 0 0 0 + t • blk22 Z00 (Z01' * Q2) 0 0) * blk22 0 (Bv * Q2) 0 ![![0, 1], ![0, 0]] := by
          intro M' hM' hTL0
          rw [show V2 = V.map e2.toLinearMap from rfl, prodSubspace_map_conjEquiv] at hM'
          rcases hM' with ⟨M, hM, rfl⟩
          have hTL_orig : (Matrix.of fun i j : Fin 2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
            let M00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => M ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
            let M01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => M ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩
            let M10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => M ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩
            let M11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => M ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩
            have h1 : e2 M = blk22 M00 (M01 * Q2) (Q2⁻¹ * M10) (Q2⁻¹ * M11 * Q2) := by
              conv_lhs => rw [eq_blk22 M]
              change blk22 1 0 0 Q2⁻¹ * blk22 M00 M01 M10 M11 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
              rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
            change M00 = 0
            rw [← blk22_tl M00 (M01 * Q2) (Q2⁻¹ * M10) (Q2⁻¹ * M11 * Q2), ← h1]
            exact hTL0
          obtain ⟨s, t, hst⟩ := hker_all M hM hTL_orig
          refine ⟨s, t, ?_⟩
          change e2 M = _
          rw [hst, conjEquiv_mul, map_add, map_smul, map_smul, he2_Xu, he2_Z', he2_Xv]
        obtain ⟨M', N', ⟨M, hM, rfl⟩, ⟨N, hN, rfl⟩, hMne, hNne, hMN, hNM⟩ :=
          mat4_case2a_z10_zero_sub3 V2 hNoRk1_2 A (Bv * Q2) (Z01' * Q2) Z00 hA
            ⟨Xu, hXu, he2_Xu⟩ ⟨Xv, hXv, he2_Xv⟩ ⟨Z', hZ'_mem, he2_Z'⟩ hliP hWP2 hker2
        exact ⟨M, N, hM, hN, fun h => hMne (by simp [h]), fun h => hNne (by simp [h]),
          e2.injective (by rw [conjEquiv_mul, map_zero]; exact hMN),
          e2.injective (by rw [conjEquiv_mul, map_zero]; exact hNM)⟩
    · -- **Case A (`dim WP = 2 ∧ dim WS = 2`)**: IMPOSSIBLE (`dim(prodSubspace V) ≥ 5`)!
      exfalso
      have hliS : LinearIndependent ℂ ![Dv, Z11] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha1 : a 1 = 0 := by
          by_contra h1; apply hZ11_in; rw [Submodule.mem_span_singleton]
          refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
          have h2 : a 0 • Dv + a 1 • Z11 = 0 := by simpa [Fin.sum_univ_two] using ha
          ext i j; have := congr_fun (congr_fun h2 i) j; simp at this ⊢
          apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination -this
        have ha0 : a 0 = 0 := by simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hDv
        intro i; fin_cases i; exact ha0; exact ha1
      have hdimWS : Module.finrank ℂ WS = 2 := by
        have hset : WS = Submodule.span ℂ (Set.range ![Dv, Z11]) := by
          dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
        rw [hset, finrank_span_eq_card hliS]; simp
      let pPS : prodSubspace V →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
        { toFun := fun M =>
            (Matrix.of fun i j => M.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩,
             Matrix.of fun i j => M.val ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hker_ge1 : 1 ≤ Module.finrank ℂ (LinearMap.ker pPS) := by
        have hABv : A * Bv ≠ 0 := fun h0 => hBv (mat_mul_left_injective hA (by rw [h0, Matrix.mul_zero]))
        have hne : (⟨Xu * Xv, mul_mem_prodSubspace hXu hXv⟩ : prodSubspace V) ≠ 0 := fun h0 => hABv (by
          have h1 : Xu * Xv = 0 := congr_arg Subtype.val h0
          rw [show Xu * Xv = blk22 0 (A * Bv) 0 0 by rw [blk22_mul]; simp, ← blk22_zero, blk22_eq_iff] at h1
          exact h1.2.1)
        have hmem : (⟨Xu * Xv, mul_mem_prodSubspace hXu hXv⟩ : prodSubspace V) ∈ LinearMap.ker pPS := by
          change ((Matrix.of fun i j : Fin 2 => (Xu * Xv) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩),
                  (Matrix.of fun i j : Fin 2 => (Xu * Xv) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)) = (0, 0)
          rw [show Xu * Xv = blk22 0 (A * Bv) 0 0 by rw [blk22_mul]; simp]
          exact Prod.ext (blk22_tl _ _ _ _) (blk22_br _ _ _ _)
        have hle := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        rw [finrank_span_singleton hne] at hle; exact hle
      let projS : LinearMap.range pPS →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
        { toFun := fun p => p.val.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hWS_le : prodSubspace WS ≤ LinearMap.range projS := by
        rw [prodSubspace, Submodule.span_le]
        rintro _ ⟨M1, hM1, M2, hM2, rfl⟩
        have hset : WS = Submodule.span ℂ (Set.range ![Dv, Z11]) := by
          dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
        rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
        rcases hM1 with ⟨c1, rfl⟩; rcases hM2 with ⟨c2, rfl⟩
        let W1 := c1 0 • Xv + c1 1 • Z; let W2 := c2 0 • Xv + c2 1 • Z
        refine ⟨⟨pPS ⟨W1 * W2, mul_mem_prodSubspace (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ))
          (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ))⟩, ⟨_, rfl⟩⟩, ?_⟩
        have hW1 : W1 = blk22 (c1 1 • Z00) (c1 0 • Bv + c1 1 • Z01) 0 (c1 0 • Dv + c1 1 • Z11) := by simp [W1, Xv, Z, blk22_smul, blk22_add]
        have hW2 : W2 = blk22 (c2 1 • Z00) (c2 0 • Bv + c2 1 • Z01) 0 (c2 0 • Dv + c2 1 • Z11) := by simp [W2, Xv, Z, blk22_smul, blk22_add]
        change (Matrix.of fun i j : Fin 2 => (W1 * W2) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = _
        rw [hW1, hW2, blk22_mul, blk22_br]; simp [Fin.sum_univ_two]
      have hrgS_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range projS) :=
        (mat2_dim2_vv_ge2 WS hdimWS).trans (Submodule.finrank_mono hWS_le)
      have hkerS_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker projS) := by
        have hli2 : LinearIndependent ℂ ![(A * A, (0 : Matrix (Fin 2) (Fin 2) ℂ)), (A * Z00, 0)] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have h1 : A * (a 0 • A + a 1 • Z00) = 0 := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
            simpa [Fin.sum_univ_two] using congr_arg Prod.fst ha
          have h2 : a 0 • A + a 1 • Z00 = 0 := mat_mul_left_injective hA (by rw [h1, Matrix.mul_zero])
          exact Fintype.linearIndependent_iff.mp hliP a (by simpa [Fin.sum_univ_two] using h2)
        have hle : Submodule.span ℂ (Set.range ![(A * A, (0 : Matrix (Fin 2) (Fin 2) ℂ)), (A * Z00, 0)]) ≤
            (LinearMap.ker projS).map (LinearMap.range pPS).subtype := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
          · have hp : pPS ⟨Xu * Xu, mul_mem_prodSubspace hXu hXu⟩ = (A * A, 0) := by
              change ((Matrix.of fun i j : Fin 2 => (Xu * Xu) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩),
                      (Matrix.of fun i j : Fin 2 => (Xu * Xu) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)) = (A * A, 0)
              rw [show Xu * Xu = blk22 (A * A) 0 0 0 by rw [blk22_mul]; simp]
              exact Prod.ext (blk22_tl _ _ _ _) (blk22_br _ _ _ _)
            exact ⟨⟨(A * A, 0), ⟨⟨Xu * Xu, mul_mem_prodSubspace hXu hXu⟩, hp⟩⟩, rfl, rfl⟩
          · have hp : pPS ⟨Xu * Z, mul_mem_prodSubspace hXu hZ⟩ = (A * Z00, 0) := by
              change ((Matrix.of fun i j : Fin 2 => (Xu * Z) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩),
                      (Matrix.of fun i j : Fin 2 => (Xu * Z) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)) = (A * Z00, 0)
              rw [show Xu * Z = blk22 (A * Z00) (A * Z01) 0 0 by rw [blk22_mul]; simp]
              exact Prod.ext (blk22_tl _ _ _ _) (blk22_br _ _ _ _)
            exact ⟨⟨(A * Z00, 0), ⟨⟨Xu * Z, mul_mem_prodSubspace hXu hZ⟩, hp⟩⟩, rfl, rfl⟩
        have h1 := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli2, ← (Submodule.equivMapOfInjective (LinearMap.range pPS).subtype Subtype.val_injective (LinearMap.ker projS)).finrank_eq] at h1
        simpa using h1
      have hrn1 := LinearMap.finrank_range_add_finrank_ker projS
      have hrn2 := LinearMap.finrank_range_add_finrank_ker pPS
      omega

/-- Case IIa with `Z10 ≠ 0` and `IsUnit Dv.det`: coordinate-free proof! -/
private lemma mat4_case2a_z10_ne_rk2 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (A Bv Dv Z00 Z01 Z10 Z11 : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A.det) (hBv : Bv ≠ 0) (hDv : IsUnit Dv.det) (hZ10 : Z10 ≠ 0)
    (hXu : blk22 A 0 0 0 ∈ V) (hXv : blk22 0 Bv 0 Dv ∈ V) (hZ : blk22 Z00 Z01 Z10 Z11 ∈ V) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xu := blk22 A 0 0 0; let Xv := blk22 0 Bv 0 Dv; let Z := blk22 Z00 Z01 Z10 Z11
  have hAA : A * A ≠ 0 := fun h0 => (isUnit_iff_ne_zero.mp hA) (mul_self_eq_zero.mp (by rw [← Matrix.det_mul, h0, Matrix.det_zero]))
  have hABv : A * Bv ≠ 0 := fun h0 => hBv (mat_mul_left_injective hA (by rw [h0, Matrix.mul_zero]))
  have hZ10A : Z10 * A ≠ 0 := fun h0 => hZ10 (mat_mul_right_injective hA (by rw [h0, Matrix.zero_mul]))
  have hDv2 : Dv * Dv ≠ 0 := fun h0 => (isUnit_iff_ne_zero.mp hDv) (mul_self_eq_zero.mp (by rw [← Matrix.det_mul, h0, Matrix.det_zero]))
  have hli4 : LinearIndependent ℂ ![Xu * Xu, Xu * Xv, Z * Xu, Xv * Xv] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 : Xu * Xu = blk22 (A * A) 0 0 0 := by rw [blk22_mul]; simp
    have h1 : Xu * Xv = blk22 0 (A * Bv) 0 0 := by rw [blk22_mul]; simp
    have h2 : Z * Xu = blk22 (Z00 * A) 0 (Z10 * A) 0 := by rw [blk22_mul]; simp
    have h3 : Xv * Xv = blk22 0 (Bv * Dv) 0 (Dv * Dv) := by rw [blk22_mul]; simp
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, h3, blk22_smul, blk22_add, smul_zero, add_zero, zero_add] at ha
    rw [← blk22_zero, blk22_eq_iff] at ha
    have ha2 : a 2 = 0 := by simpa [hZ10A] using ha.2.2.1
    have ha3 : a 3 = 0 := by simpa [hDv2] using ha.2.2.2
    have ha0 : a 0 = 0 := by simpa [ha2, hAA] using ha.1
    have ha1 : a 1 = 0 := by simpa [ha3, hABv] using ha.2.1
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2; exact ha3
  have hsp : prodSubspace V = Submodule.span ℂ (Set.range ![Xu * Xu, Xu * Xv, Z * Xu, Xv * Xv]) := by
    have hle : Submodule.span ℂ (Set.range ![Xu * Xu, Xu * Xv, Z * Xu, Xv * Xv]) ≤ prodSubspace V := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · exact mul_mem_prodSubspace hXu hXu
      · exact mul_mem_prodSubspace hXu hXv
      · exact mul_mem_prodSubspace hZ hXu
      · exact mul_mem_prodSubspace hXv hXv
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli4] at this ⊢; simp at this ⊢; omega
  -- `Xu * Z ∈ prodSubspace V` gives `Z00 = α • A` and `Z01 = β • Bv`!
  have hXuZ : Xu * Z ∈ Submodule.span ℂ (Set.range ![Xu * Xu, Xu * Xv, Z * Xu, Xv * Xv]) :=
    hsp ▸ mul_mem_prodSubspace hXu hZ
  rw [Submodule.mem_span_range_iff_exists_fun] at hXuZ; rcases hXuZ with ⟨c, hc⟩
  have hc_blk : blk22 (A * Z00) (A * Z01) 0 0 =
      blk22 (c 0 • (A * A) + c 2 • (Z00 * A)) (c 1 • (A * Bv) + c 3 • (Bv * Dv)) (c 2 • (Z10 * A)) (c 3 • (Dv * Dv)) := by
    rw [show blk22 (A * Z00) (A * Z01) 0 0 = Xu * Z by rw [blk22_mul]; simp, ← hc]
    simp [Fin.sum_univ_four, Xu, Xv, Z, blk22_mul, blk22_smul, blk22_add]
  have hc2 : c 2 = 0 := (smul_eq_zero.mp (blk22_eq_iff.mp hc_blk).2.2.1.symm).resolve_right hZ10A
  have hc3 : c 3 = 0 := (smul_eq_zero.mp (blk22_eq_iff.mp hc_blk).2.2.2.symm).resolve_right hDv2
  have hZ00_eq : Z00 = c 0 • A := mat_mul_left_injective hA (by
    have h1 := (blk22_eq_iff.mp hc_blk).1; simp [hc2] at h1 ⊢; exact h1)
  have hZ01_eq : Z01 = c 1 • Bv := mat_mul_left_injective hA (by
    have h1 := (blk22_eq_iff.mp hc_blk).2.1; simp [hc3] at h1 ⊢; exact h1)
  -- Shift `Z' := Z - c 0 • Xu - c 1 • Xv = blk22 0 0 Z10 Z11'`!
  let Z11' := Z11 - c 1 • Dv
  let Z' := Z - c 0 • Xu - c 1 • Xv
  have hZ'_mem : Z' ∈ V := V.sub_mem (V.sub_mem hZ (V.smul_mem _ hXu)) (V.smul_mem _ hXv)
  have hZ'_blk : Z' = blk22 0 0 Z10 Z11' := by
    dsimp only [Z', Z, Xu, Xv, Z11']; rw [hZ00_eq, hZ01_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [blk22]
  have hZ'_ne : Z' ≠ 0 := fun h0 => hZ10 ((blk22_eq_iff.mp (hZ'_blk.symm.trans (h0.trans blk22_zero.symm))).2.2.1)
  -- Express any `M ∈ prodSubspace V` in basis `![Xu*Xu, Xu*Xv, Z'*Xu, Xv*Xv]`!
  have hbasis' : ∀ M ∈ prodSubspace V, ∃ a : Fin 4 → ℂ,
      M = blk22 (a 0 • (A * A)) (a 1 • (A * Bv) + a 3 • (Bv * Dv)) (a 2 • (Z10 * A)) (a 3 • (Dv * Dv)) := by
    intro M hM; rw [hsp, Submodule.mem_span_range_iff_exists_fun] at hM; rcases hM with ⟨a, rfl⟩
    refine ⟨![a 0 + a 2 * c 0, a 1, a 2, a 3], ?_⟩
    simp [Fin.sum_univ_four, Xu, Xv, Z, hZ00_eq, blk22_mul, blk22_smul, blk22_add, add_smul, mul_smul]
  obtain ⟨e, he⟩ := hbasis' (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
  rw [show Xv * Z' = blk22 (Bv * Z10) (Bv * Z11') (Dv * Z10) (Dv * Z11') by rw [hZ'_blk, blk22_mul]; simp] at he
  have he_blk := blk22_eq_iff.mp he
  have hZ11'_eq : Z11' = e 3 • Dv := mat_mul_left_injective hDv (by
    rw [Matrix.mul_smul]; exact he_blk.2.2.2)
  by_cases he3 : e 3 = 0
  · have hZ'2 : Z' * Z' = 0 := by
      rw [hZ'_blk, hZ11'_eq, he3, zero_smul, blk22_mul]; simp [blk22_zero]
    exact ⟨Z', Z', hZ'_mem, hZ'_mem, hZ'_ne, hZ'_ne, hZ'2, hZ'2⟩
  · -- Rescale `Z'' := (-e 3)⁻¹ • Z' = blk22 0 0 Z10'' (-Dv)`!
    let Z10'' := (-e 3)⁻¹ • Z10
    let Z'' := (-e 3)⁻¹ • Z'
    have hZ''_mem : Z'' ∈ V := V.smul_mem _ hZ'_mem
    have hZ10''_ne : Z10'' ≠ 0 := fun h0 => hZ10 (by
      have h1 := congr_arg ((-e 3) • ·) h0
      rw [smul_zero, show Z10'' = (-e 3)⁻¹ • Z10 from rfl, smul_smul,
        mul_inv_cancel₀ (neg_ne_zero.mpr he3), one_smul] at h1
      exact h1)
    have hZ''_blk : Z'' = blk22 0 0 Z10'' (-Dv) := by
      rw [show Z'' = (-e 3)⁻¹ • Z' from rfl, hZ'_blk, hZ11'_eq, blk22_smul, blk22_eq_iff]
      refine ⟨by simp, by simp, rfl, ?_⟩
      rw [smul_smul, show (-e 3)⁻¹ * e 3 = -1 by field_simp [he3], neg_one_smul]
    -- Extract the 4 scalar constants `e1', μ, λ, g` from `Xv * Z''`, `Z'' * Z''`, `Z'' * Xv`!
    obtain ⟨f, hf⟩ := hbasis' (Xv * Z'') (mul_mem_prodSubspace hXv hZ''_mem)
    rw [show Xv * Z'' = blk22 (Bv * Z10'') (Bv * (-Dv)) (Dv * Z10'') (Dv * (-Dv)) by rw [hZ''_blk, blk22_mul]; simp] at hf
    have hf_blk := blk22_eq_iff.mp hf
    let e1 := f 0
    have he1 : Bv * Z10'' = e1 • (A * A) := hf_blk.1
    let μ := f 2 * (-e 3)
    have hμ : Dv * Z10'' = μ • (Z10'' * A) := by
      have h1 : Dv * Z10'' = f 2 • (Z10 * A) := hf_blk.2.2.1
      rw [h1]; dsimp only [μ, Z10'']; rw [Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr he3), mul_one]
    obtain ⟨d, hd⟩ := hbasis' (Z'' * Z'') (mul_mem_prodSubspace hZ''_mem hZ''_mem)
    rw [show Z'' * Z'' = blk22 0 0 ((-Dv) * Z10'') (Dv * Dv) by rw [hZ''_blk, blk22_mul]; simp] at hd
    have hd_blk := blk22_eq_iff.mp hd
    have hd3 : d 3 = 1 := by
      have h1 : (1 - d 3) • (Dv * Dv) = 0 := by
        calc (1 - d 3) • (Dv * Dv) = Dv * Dv - d 3 • (Dv * Dv) := by rw [sub_smul, one_smul]
          _ = 0 := sub_eq_zero.mpr hd_blk.2.2.2
      have h2 := (smul_eq_zero.mp h1).resolve_right hDv2; linear_combination -h2
    let lam := -d 1
    have hlam : Bv * Dv = lam • (A * Bv) := by
      have h1 := hd_blk.2.1; rw [hd3, one_smul] at h1
      dsimp only [lam]; rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1.symm
    have hlam_ne : lam ≠ 0 := fun h0 => hBv (mat_mul_right_injective hDv (by rw [hlam, h0, zero_smul, Matrix.zero_mul]))
    obtain ⟨q, hq⟩ := hbasis' (Z'' * Xv) (mul_mem_prodSubspace hZ''_mem hXv)
    rw [show Z'' * Xv = blk22 0 0 0 (Z10'' * Bv + (-Dv) * Dv) by rw [hZ''_blk, blk22_mul]; simp] at hq
    have hq_blk := blk22_eq_iff.mp hq
    let g := q 3 + 1
    have hg : Z10'' * Bv = g • (Dv * Dv) := by
      have h1 := hq_blk.2.2.2; rw [Matrix.neg_mul, ← sub_eq_add_neg] at h1
      dsimp only [g]; rw [add_smul, one_smul]; exact eq_add_of_sub_eq h1
    -- Associativity identities: `e1 = g * lam^2` and `e1 * (lam - μ) = 0`!
    have hAABv : A * A * Bv ≠ 0 := fun h0 => hABv (mat_mul_left_injective hA (by
      rw [← Matrix.mul_assoc, h0, Matrix.mul_zero]))
    have he1_eq : e1 = g * lam ^ 2 := by
      have h1 : (e1 - g * lam ^ 2) • (A * A * Bv) = 0 := by
        have hL : Bv * (Z10'' * Bv) = (g * lam ^ 2) • (A * A * Bv) := by
          rw [hg, Matrix.mul_smul, ← Matrix.mul_assoc, hlam, Matrix.smul_mul, Matrix.mul_assoc, hlam,
            Matrix.mul_smul, smul_smul, smul_smul, ← Matrix.mul_assoc]; congr 1; ring
        have hR : (Bv * Z10'') * Bv = e1 • (A * A * Bv) := by rw [he1, Matrix.smul_mul]
        rw [sub_smul, ← hR, ← hL, Matrix.mul_assoc, sub_self]
      have h2 := (smul_eq_zero.mp h1).resolve_right hAABv; linear_combination h2
    have he1_mul : e1 * (lam - μ) = 0 := by
      have hA3 : A * A * A ≠ 0 := fun h0 => hAA (mat_mul_right_injective hA (by rw [h0, Matrix.zero_mul]))
      have h1 : (e1 * (lam - μ)) • (A * A * A) = 0 := by
        have hL : (Bv * Dv) * Z10'' = (lam * e1) • (A * A * A) := by
          rw [hlam, Matrix.smul_mul, Matrix.mul_assoc, he1, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
        have hR : Bv * (Dv * Z10'') = (μ * e1) • (A * A * A) := by
          rw [hμ, Matrix.mul_smul, ← Matrix.mul_assoc, he1, Matrix.smul_mul, smul_smul]
        have h2 : (lam * e1) • (A * A * A) = (μ * e1) • (A * A * A) := by rw [← hL, ← hR, Matrix.mul_assoc]
        calc (e1 * (lam - μ)) • (A * A * A) = (lam * e1) • (A * A * A) - (μ * e1) • (A * A * A) := by rw [← sub_smul]; congr 1; ring
          _ = 0 := sub_eq_zero.mpr h2
      exact (smul_eq_zero.mp h1).resolve_right hA3
    -- Square formula for `W(x, y) := x • Xu + y • Xv + Z''`!
    have hW_sq : ∀ x y : ℂ,
        let W := x • Xu + y • Xv + Z''
        W * W = blk22 ((x ^ 2 + y * e1) • (A * A))
          ((y * (x + (y - 1) * lam)) • (A * Bv))
          ((x + (y - 1) * μ) • (Z10'' * A))
          ((y ^ 2 + (g - 2) * y + 1) • (Dv * Dv)) := fun x y => by
      intro W; dsimp only [W]
      have hW_blk : x • Xu + y • Xv + Z'' = blk22 (x • A) (y • Bv) Z10'' ((y - 1) • Dv) := by
        rw [hZ''_blk, blk22_smul, blk22_smul, blk22_add, blk22_add, blk22_eq_iff]
        exact ⟨by simp, by simp, by simp, by rw [sub_smul, one_smul]; simp [sub_eq_add_neg]⟩
      rw [hW_blk, blk22_mul, blk22_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, he1, smul_smul, smul_smul, ← add_smul]; congr 1; ring
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hlam,
          smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1; ring
      · rw [Matrix.mul_smul Z10'' x A, Matrix.smul_mul (y - 1) Dv Z10'', hμ, smul_smul, ← add_smul]
      · rw [Matrix.mul_smul, hg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← add_smul]; congr 1; ring
    have hW_ne : ∀ x y : ℂ, x • Xu + y • Xv + Z'' ≠ 0 := fun x y h0 => hZ10''_ne (by
      have hW_blk : x • Xu + y • Xv + Z'' = blk22 (x • A) (y • Bv) Z10'' ((y - 1) • Dv) := by
        rw [hZ''_blk, blk22_smul, blk22_smul, blk22_add, blk22_add, blk22_eq_iff]
        exact ⟨by simp, by simp, by simp, by rw [sub_smul, one_smul]; simp [sub_eq_add_neg]⟩
      rw [hW_blk, ← blk22_zero, blk22_eq_iff] at h0; exact h0.2.2.1)
    by_cases he1_0 : e1 = 0
    · have hg0 : g = 0 := by
        rw [he1_0] at he1_eq; exact (mul_eq_zero.mp he1_eq.symm).resolve_right (pow_ne_zero 2 hlam_ne)
      let W := (0 : ℂ) • Xu + (1 : ℂ) • Xv + Z''
      have hW_mem : W ∈ V := V.add_mem (V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hXv)) hZ''_mem
      have hW2 : W * W = 0 := by rw [hW_sq, he1_0, hg0]; norm_num; exact blk22_zero
      exact ⟨W, W, hW_mem, hW_mem, hW_ne 0 1, hW_ne 0 1, hW2, hW2⟩
    · have hμlam : μ = lam := by
        have := (mul_eq_zero.mp he1_mul).resolve_left he1_0; linear_combination -this
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 + (g - 2) * y + 1 = 0 := by
        obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (g - 2) * Polynomial.X + 1) (by
          have hdeg : (Polynomial.X ^ 2 + Polynomial.C (g - 2) * Polynomial.X + (1 : Polynomial ℂ)).natDegree = 2 := by compute_degree!
          rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg; simp at hdeg), hdeg]; decide)
        exact ⟨r0, by simp at hr0; linear_combination hr0⟩
      let x := -(y - 1) * lam
      let W := x • Xu + y • Xv + Z''
      have hW_mem : W ∈ V := V.add_mem (V.add_mem (V.smul_mem _ hXu) (V.smul_mem _ hXv)) hZ''_mem
      have hW2 : W * W = 0 := by
        rw [hW_sq, hμlam, he1_eq, hy]
        have h1 : x ^ 2 + y * (g * lam ^ 2) = 0 := by dsimp only [x]; linear_combination lam ^ 2 * hy
        have h2 : y * (x + (y - 1) * lam) = 0 := by dsimp only [x]; ring
        have h3 : x + (y - 1) * lam = 0 := by dsimp only [x]; ring
        rw [h1, h2, h3]; simp [blk22_zero]
      exact ⟨W, W, hW_mem, hW_mem, hW_ne x y, hW_ne x y, hW2, hW2⟩

/-- Case IIa with `Z10 ≠ 0` and `rank Dv = 1` (`Dv ≠ 0, Dv.det = 0`). -/
private lemma mat4_case2a_z10_ne_rk1 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (A Bv Dv Z00 Z01 Z10 Z11 : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A.det) (hBv : Bv ≠ 0) (hDv : Dv ≠ 0) (hDv_det : Dv.det = 0) (hZ10 : Z10 ≠ 0)
    (hXu : blk22 A 0 0 0 ∈ V) (hXv : blk22 0 Bv 0 Dv ∈ V) (hZ : blk22 Z00 Z01 Z10 Z11 ∈ V) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xu := blk22 A 0 0 0; let Xv := blk22 0 Bv 0 Dv; let Z := blk22 Z00 Z01 Z10 Z11
  have hI2 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by simp
  have hAA : A * A ≠ 0 := fun h0 => (isUnit_iff_ne_zero.mp hA) (mul_self_eq_zero.mp (by rw [← Matrix.det_mul, h0, Matrix.det_zero]))
  rcases exists_conj_mat2_rk1 Dv hDv hDv_det with ⟨Q2, sc, hQ2, hsc, hQ2_E00⟩ | ⟨Q2, hQ2, hQ2_E01⟩
  · -- **Subcase A (`Dv` non-nilpotent)**: conjugate bottom-right block so `sc • Dv ↦ E00`!
    have hQ2inv : IsUnit Q2⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hQ2.ringInverse
    obtain ⟨hP, hPinv⟩ := blk22_conj_unit 1 Q2⁻¹ hI2 hQ2inv
    let e := conjEquiv (blk22 1 0 0 Q2⁻¹) hP
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
    let Bv' := sc • (Bv * Q2); let Z01' := Z01 * Q2; let Z10' := Q2⁻¹ * Z10; let Z11' := Q2⁻¹ * Z11 * Q2
    have hBv'_ne : Bv' ≠ 0 := fun h0 => hBv (mat_mul_right_injective hQ2 (by
      rw [Matrix.zero_mul]; exact (smul_eq_zero.mp h0).resolve_left hsc))
    have hZ10'_ne : Z10' ≠ 0 := fun h0 => hZ10 (mat_mul_left_injective hQ2inv (by rw [Matrix.mul_zero]; exact h0))
    have hABv' : A * Bv' ≠ 0 := fun h0 => hBv'_ne (mat_mul_left_injective hA (by rw [h0, Matrix.mul_zero]))
    have hZ10'A : Z10' * A ≠ 0 := fun h0 => hZ10'_ne (mat_mul_right_injective hA (by rw [h0, Matrix.zero_mul]))
    have hE00_sq : E00 * E00 = E00 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E00]
    have hE00_ne : E00 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [E00] using congr_fun (congr_fun h0 0) 0)
    let Xv' := sc • Xv
    have hXv'_mem : Xv' ∈ V := V.smul_mem _ hXv
    have heXu : e Xu = blk22 A 0 0 0 := by
      change blk22 1 0 0 Q2⁻¹ * blk22 A 0 0 0 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]; simp
    have he_mul : ∀ X Y : Matrix (Fin 4) (Fin 4) ℂ, e (X * Y) = e X * e Y := conjEquiv_mul _ hP
    have heXv' : e Xv' = blk22 0 Bv' 0 E00 := by
      have h1 : Xv' = blk22 0 (sc • Bv) 0 (sc • Dv) := by simp [Xv', Xv, blk22_smul]
      rw [h1]; change blk22 1 0 0 Q2⁻¹ * blk22 _ _ _ _ * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.smul_mul, hQ2_E00]
    have heZ : e Z = blk22 Z00 Z01' Z10' Z11' := by
      change blk22 1 0 0 Q2⁻¹ * blk22 Z00 Z01 Z10 Z11 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]
      simp [Z01', Z10', Z11']
    have hli4 : LinearIndependent ℂ ![e (Xu * Xu), e (Xu * Xv'), e (Z * Xu), e (Xv' * Xv')] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, he_mul, heXu, heXv', heZ, blk22_mul, blk22_smul, blk22_add, hE00_sq,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero] at ha
      rw [← blk22_zero, blk22_eq_iff] at ha
      have ha2 : a 2 = 0 := (smul_eq_zero.mp ha.2.2.1).resolve_right hZ10'A
      have ha3 : a 3 = 0 := (smul_eq_zero.mp ha.2.2.2).resolve_right hE00_ne
      have ha0 : a 0 = 0 := by simpa [ha2, hAA] using ha.1
      have ha1 : a 1 = 0 := by simpa [ha3, hABv'] using ha.2.1
      intro i; fin_cases i; exact ha0; exact ha1; exact ha2; exact ha3
    have hsp : (prodSubspace V).map e.toLinearMap =
        Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv'), e (Z * Xu), e (Xv' * Xv')]) := by
      have hle : Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv'), e (Z * Xu), e (Xv' * Xv')]) ≤
          (prodSubspace V).map e.toLinearMap := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact ⟨_, mul_mem_prodSubspace hXu hXu, rfl⟩
        · exact ⟨_, mul_mem_prodSubspace hXu hXv'_mem, rfl⟩
        · exact ⟨_, mul_mem_prodSubspace hZ hXu, rfl⟩
        · exact ⟨_, mul_mem_prodSubspace hXv'_mem hXv'_mem, rfl⟩
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hli4, LinearEquiv.finrank_map_eq] at h1 ⊢; simp at h1 ⊢; omega
    -- `Xu * Z` gives `Z00 = α • A, Z01' = β • Bv'`!
    have hXuZ : e (Xu * Z) ∈ Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv'), e (Z * Xu), e (Xv' * Xv')]) :=
      hsp ▸ ⟨_, mul_mem_prodSubspace hXu hZ, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hXuZ; rcases hXuZ with ⟨c, hc⟩
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, he_mul, heXu, heXv', heZ, blk22_mul, blk22_smul, blk22_add, hE00_sq,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero] at hc
    have hc_blk := blk22_eq_iff.mp hc
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hc_blk.2.2.1).resolve_right hZ10'A
    have hc3 : c 3 = 0 := (smul_eq_zero.mp hc_blk.2.2.2).resolve_right hE00_ne
    have hZ00_eq : Z00 = c 0 • A := mat_mul_left_injective hA (by
      have h1 := hc_blk.1; simp [hc2] at h1 ⊢; exact h1.symm)
    have hZ01'_eq : Z01' = c 1 • Bv' := mat_mul_left_injective hA (by
      have h1 := hc_blk.2.1; simp [hc3] at h1 ⊢; exact h1.symm)
    let Z11'' := Z11' - c 1 • E00
    let Z' := Z - c 0 • Xu - c 1 • Xv'
    have hZ'_mem : Z' ∈ V := V.sub_mem (V.sub_mem hZ (V.smul_mem _ hXu)) (V.smul_mem _ hXv'_mem)
    have heZ' : e Z' = blk22 0 0 Z10' Z11'' := by
      rw [show Z' = Z - c 0 • Xu - c 1 • Xv' from rfl, map_sub, map_sub, e.map_smul (c 0) Xu,
        e.map_smul (c 1) Xv', heZ, heXu, heXv', hZ00_eq, hZ01'_eq]
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, blk22_smul, blk22_smul, blk22_add, blk22_add, blk22_eq_iff]
      exact ⟨by simp [neg_smul], by simp [neg_smul], by simp, by simp [Z11'', sub_eq_add_neg, neg_smul]⟩
    have hbasis : ∀ M ∈ prodSubspace V, ∃ a : Fin 4 → ℂ,
        e M = blk22 (a 0 • (A * A)) (a 1 • (A * Bv') + a 3 • (Bv' * E00)) (a 2 • (Z10' * A)) (a 3 • E00) := by
      intro M hM
      have hm : e M ∈ Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv'), e (Z * Xu), e (Xv' * Xv')]) :=
        hsp ▸ ⟨M, hM, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hm; rcases hm with ⟨a, ha⟩
      refine ⟨![a 0 + a 2 * c 0, a 1, a 2, a 3], ?_⟩
      rw [← ha]; simp [Fin.sum_univ_four, he_mul, heXu, heXv', heZ, hZ00_eq, hE00_sq,
        blk22_mul, blk22_smul, blk22_add, add_smul, mul_smul]
    obtain ⟨f, hf⟩ := hbasis (Xv' * Z') (mul_mem_prodSubspace hXv'_mem hZ'_mem)
    rw [conjEquiv_mul, heXv', heZ', blk22_mul, blk22_eq_iff] at hf
    simp only [Matrix.mul_zero, zero_add] at hf
    obtain ⟨d, hd⟩ := hbasis (Z' * Z') (mul_mem_prodSubspace hZ'_mem hZ'_mem)
    rw [conjEquiv_mul, heZ', blk22_mul, blk22_eq_iff] at hd
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hd
    -- `E00 * Z11'' = f 3 • E00` and `Z11'' * Z11'' = d 3 • E00` ⇒ `Z11'' 0 0 = f 3, Z11'' 0 1 = 0, Z11'' 1 1 = 0, Z11'' 1 0 * f 3 = 0`!
    have hZ11_00 : Z11'' 0 0 = f 3 := by have hmul := congr_fun (congr_fun hf.2.2.2 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E00] using hmul
    have hZ11_01 : Z11'' 0 1 = 0 := by have hmul := congr_fun (congr_fun hf.2.2.2 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E00] using hmul
    have hZ11_11 : Z11'' 1 1 = 0 := by
      have h := congr_fun (congr_fun hd.2.2.2 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; simp [E00, hZ11_01] at h; exact h
    -- Helper: `rank (e M) = rank M`!
    have hrk_e : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
        Module.finrank ℂ (LinearMap.range (e M).mulVecLin) = Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
      fun M => finrank_range_conjEquiv _ hP M
    by_cases hf2 : f 2 = 0
    · -- `E00 * Z10' = 0 ⇒ row 0(Z10') = 0`!
      have hZ10_r0 : ∀ j : Fin 2, Z10' 0 j = 0 := fun j => by
        have h := congr_fun (congr_fun hf.2.2.1 0) j
        have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E00, hf2] using hmul
      by_cases hf3 : f 3 = 0
      · -- `(Z')^2 = 0`!
        have hZ'_ne : Z' ≠ 0 := fun h0 => hZ10'_ne (by
          have h := heZ'; rw [h0, map_zero, ← blk22_zero, blk22_eq_iff] at h; exact h.2.2.1.symm)
        have hZ'2 : Z' * Z' = 0 := e.injective (by
          rw [conjEquiv_mul, map_zero, heZ', blk22_mul, ← blk22_zero, blk22_eq_iff]
          refine ⟨by simp, by simp, ?_, ?_⟩
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [hZ11_00, hZ11_01, hZ11_11, hf3, hZ10_r0, Matrix.mul_apply, Fin.sum_univ_two]
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [hZ11_00, hZ11_01, hZ11_11, hf3, Matrix.mul_apply, Fin.sum_univ_two])
        exact ⟨Z', Z', hZ'_mem, hZ'_mem, hZ'_ne, hZ'_ne, hZ'2, hZ'2⟩
      · -- `f 3 ≠ 0`: `Bv' * Z10' = f 0 • (A * A)` forces `f 0 = 0` (det = 0), so `col 1(Bv') = 0` ⇒ `rank Xv' = 1`, contradiction!
        exfalso
        have hdet0 : (Bv' * Z10').det = 0 := by
          have hZ : Z10'.det = 0 := by rw [Matrix.det_fin_two, hZ10_r0 0, hZ10_r0 1]; ring
          rw [Matrix.det_mul, hZ, mul_zero]
        have hf0 : f 0 = 0 := by
          have h1 := congr_arg Matrix.det hf.1
          rw [hdet0, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul] at h1
          have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1.symm).resolve_right (mul_ne_zero hdetA hdetA))
        have hBvZ10 : Bv' * Z10' = 0 := by simpa [hf0] using hf.1
        have hex_j : ∃ j : Fin 2, Z10' 1 j ≠ 0 := by
          by_contra hall; push Not at hall; apply hZ10'_ne
          ext i j; fin_cases i; exact hZ10_r0 j; exact hall j
        rcases hex_j with ⟨j0, hj0⟩
        have hBv_c1 : ∀ i : Fin 2, Bv' i 1 = 0 := fun i => by
          have h := congr_fun (congr_fun hBvZ10 i) j0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hZ10_r0 j0] at h
          simpa [hj0] using h
        have hrk1_e : Module.finrank ℂ (LinearMap.range (e Xv').mulVecLin) = 1 :=
          rank_one_of_only_col (e Xv') 2 2 (fun i j hj => by
            rw [heXv']; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | simp [E00, blk22, hBv_c1])
            (by rw [heXv']; simp [E00, blk22])
        rw [hrk_e] at hrk1_e
        exact hNoRk1 Xv' hXv'_mem hrk1_e
    · -- `f 2 ≠ 0`: `row 1(Z10' * A) = 0 ⇒ row 1(Z10') = 0`, then `row 1(Z11'' * Z10') = 0 ⇒ Z11'' 1 0 = 0` ⇒ `rank Z' = 1`, contradiction!
      exfalso
      have hZ10A_r1 : ∀ j : Fin 2, (Z10' * A) 1 j = 0 := fun j => by
        have h := congr_fun (congr_fun hf.2.2.1 1) j
        have hL : (E00 * Z10') 1 j = 0 := by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [E00]
        simp [hL] at h; exact h.resolve_left hf2
      have hZ10_r1 : ∀ j : Fin 2, Z10' 1 j = 0 := fun j => by
        have h := congr_fun (congr_fun (show Z10' = (Z10' * A) * A⁻¹ by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]) 1) j
        rw [h]; simp [Matrix.mul_apply, hZ10A_r1]
      have hex_j : ∃ j : Fin 2, Z10' 0 j ≠ 0 := by
        by_contra hall; push Not at hall; apply hZ10'_ne
        ext i j; fin_cases i; exact hall j; exact hZ10_r1 j
      rcases hex_j with ⟨j0, hj0⟩
      have hZ11_10 : Z11'' 1 0 = 0 := by
        have h := congr_fun (congr_fun hd.2.2.1 1) j0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hZ11_11, hZ10A_r1 j0] at h
        simpa [hj0] using h
      have hrk1_e : Module.finrank ℂ (LinearMap.range (e Z').mulVecLin) = 1 :=
        rank_one_of_only_row (e Z') 2 ⟨j0.val, by omega⟩ (fun i j hi => by
          rw [heZ']; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | simp [blk22, hZ10_r1, hZ11_10, hZ11_11])
          (by rw [heZ']; fin_cases j0 <;> simpa [blk22] using hj0)
      rw [hrk_e] at hrk1_e
      exact hNoRk1 Z' hZ'_mem hrk1_e
  · -- **Subcase B (`Dv` nilpotent)**: conjugate bottom-right block so `Dv ↦ E01`!
    have hQ2inv : IsUnit Q2⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hQ2.ringInverse
    obtain ⟨hP, hPinv⟩ := blk22_conj_unit 1 Q2⁻¹ hI2 hQ2inv
    let e := conjEquiv (blk22 1 0 0 Q2⁻¹) hP
    let E01 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
    let Bv' := Bv * Q2; let Z01' := Z01 * Q2; let Z10' := Q2⁻¹ * Z10; let Z11' := Q2⁻¹ * Z11 * Q2
    have hBv'_ne : Bv' ≠ 0 := fun h0 => hBv (mat_mul_right_injective hQ2 (by rw [Matrix.zero_mul]; exact h0))
    have hZ10'_ne : Z10' ≠ 0 := fun h0 => hZ10 (mat_mul_left_injective hQ2inv (by rw [Matrix.mul_zero]; exact h0))
    have hABv' : A * Bv' ≠ 0 := fun h0 => hBv'_ne (mat_mul_left_injective hA (by rw [h0, Matrix.mul_zero]))
    have hZ10'A : Z10' * A ≠ 0 := fun h0 => hZ10'_ne (mat_mul_right_injective hA (by rw [h0, Matrix.zero_mul]))
    have hE01_sq : E01 * E01 = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E01]
    have heXu : e Xu = blk22 A 0 0 0 := by
      change blk22 1 0 0 Q2⁻¹ * blk22 A 0 0 0 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]; simp
    have he_mul : ∀ X Y : Matrix (Fin 4) (Fin 4) ℂ, e (X * Y) = e X * e Y := conjEquiv_mul _ hP
    have heXv : e Xv = blk22 0 Bv' 0 E01 := by
      change blk22 1 0 0 Q2⁻¹ * blk22 0 Bv 0 Dv * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [hQ2_E01]
    have heZ : e Z = blk22 Z00 Z01' Z10' Z11' := by
      change blk22 1 0 0 Q2⁻¹ * blk22 Z00 Z01 Z10 Z11 * (blk22 1 0 0 Q2⁻¹)⁻¹ = _
      rw [hPinv, Matrix.nonsing_inv_nonsing_inv Q2 hQ2, mat_inv_one, blk22_mul, blk22_mul]
      simp [Z01', Z10', Z11']
    by_cases hBvE01 : Bv' * E01 = 0
    · have hXv_ne : Xv ≠ 0 := fun h0 => hDv ((blk22_eq_iff.mp (h0.trans blk22_zero.symm)).2.2.2)
      have hXv2 : Xv * Xv = 0 := e.injective (by rw [conjEquiv_mul, map_zero, heXv, blk22_mul, hBvE01, hE01_sq]; simp [blk22_zero])
      exact ⟨Xv, Xv, hXv, hXv, hXv_ne, hXv_ne, hXv2, hXv2⟩
    · -- `Bv' * E01 ≠ 0` and `A * Bv'` are linearly independent!
      have hli_TR : LinearIndependent ℂ ![A * Bv', Bv' * E01] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha0 : a 0 = 0 := by
          by_contra h0
          have hcol0_ABv : ∀ i : Fin 2, (A * Bv') i 0 = 0 := fun i => by
            have h := congr_fun (congr_fun ha i) 0
            have hE : (Bv' * E01) i 0 = 0 := by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [E01]
            simp [Fin.sum_univ_two, hE] at h
            exact h.resolve_left h0
          have hcol0_Bv : ∀ i : Fin 2, Bv' i 0 = 0 := fun i => by
            have h := congr_fun (congr_fun (show Bv' = A⁻¹ * (A * Bv') by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]) i) 0
            rw [h]; simp [Matrix.mul_apply, hcol0_ABv]
          exact hBvE01 (by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E01, hcol0_Bv])
        have ha1 : a 1 = 0 := by
          simp [Fin.sum_univ_two, ha0] at ha; exact ha.resolve_right hBvE01
        intro i; fin_cases i; exact ha0; exact ha1
      have hli4 : LinearIndependent ℂ ![e (Xu * Xu), e (Xu * Xv), e (Z * Xu), e (Xv * Xv)] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, he_mul, heXu, heXv, heZ, blk22_mul, blk22_smul, blk22_add, hE01_sq,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero] at ha
        rw [← blk22_zero, blk22_eq_iff] at ha
        have ha2 : a 2 = 0 := (smul_eq_zero.mp ha.2.2.1).resolve_right hZ10'A
        have ha0 : a 0 = 0 := by simpa [ha2, hAA] using ha.1
        have h13 := Fintype.linearIndependent_iff.mp hli_TR ![a 1, a 3] (by simpa [Fin.sum_univ_two] using ha.2.1)
        intro i; fin_cases i; exact ha0; exact h13 0; exact ha2; exact h13 1
      have hsp : (prodSubspace V).map e.toLinearMap =
          Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv), e (Z * Xu), e (Xv * Xv)]) := by
        have hle : Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv), e (Z * Xu), e (Xv * Xv)]) ≤
            (prodSubspace V).map e.toLinearMap := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
          · exact ⟨_, mul_mem_prodSubspace hXu hXu, rfl⟩
          · exact ⟨_, mul_mem_prodSubspace hXu hXv, rfl⟩
          · exact ⟨_, mul_mem_prodSubspace hZ hXu, rfl⟩
          · exact ⟨_, mul_mem_prodSubspace hXv hXv, rfl⟩
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        have h1 := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli4, LinearEquiv.finrank_map_eq] at h1 ⊢; simp at h1 ⊢; omega
      -- Every matrix in `(prodSubspace V).map e` has `BR = 0`!
      have hbasis : ∀ M ∈ prodSubspace V, ∃ a : Fin 4 → ℂ,
          e M = blk22 (a 0 • (A * A) + a 2 • (Z00 * A)) (a 1 • (A * Bv') + a 3 • (Bv' * E01)) (a 2 • (Z10' * A)) 0 := by
        intro M hM
        have hm : e M ∈ Submodule.span ℂ (Set.range ![e (Xu * Xu), e (Xu * Xv), e (Z * Xu), e (Xv * Xv)]) :=
          hsp ▸ ⟨M, hM, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hm; rcases hm with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rw [← ha]; simp [Fin.sum_univ_four, he_mul, heXu, heXv, heZ, hE01_sq,
          blk22_mul, blk22_smul, blk22_add]
      obtain ⟨c, hc⟩ := hbasis (Xu * Z) (mul_mem_prodSubspace hXu hZ)
      rw [conjEquiv_mul, heXu, heZ, blk22_mul, blk22_eq_iff] at hc
      simp only [Matrix.zero_mul, add_zero] at hc
      have hc2 : c 2 = 0 := (smul_eq_zero.mp hc.2.2.1.symm).resolve_right hZ10'A
      have hZ00_eq : Z00 = c 0 • A := mat_mul_left_injective hA (by
        have h1 := hc.1; simp [hc2] at h1 ⊢; exact h1)
      let Z01'' := Z01' - c 1 • Bv'
      let Z11'' := Z11' - c 1 • E01
      let Z' := Z - c 0 • Xu - c 1 • Xv
      have hZ'_mem : Z' ∈ V := V.sub_mem (V.sub_mem hZ (V.smul_mem _ hXu)) (V.smul_mem _ hXv)
      have heZ' : e Z' = blk22 0 Z01'' Z10' Z11'' := by
        rw [show Z' = Z - c 0 • Xu - c 1 • Xv from rfl, map_sub, map_sub, e.map_smul (c 0) Xu,
          e.map_smul (c 1) Xv, heZ, heXu, heXv, hZ00_eq]
        rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, blk22_smul, blk22_smul, blk22_add, blk22_add, blk22_eq_iff]
        exact ⟨by simp [neg_smul], by simp [Z01'', sub_eq_add_neg, neg_smul], by simp, by simp [Z11'', sub_eq_add_neg, neg_smul]⟩
      have hAZ01'' : A * Z01'' = c 3 • (Bv' * E01) := by
        have h1 := hc.2.1; dsimp only [Z01'']
        rw [Matrix.mul_sub, Matrix.mul_smul, h1, add_sub_cancel_left]
      have hZ01_c0 : ∀ i : Fin 2, Z01'' i 0 = 0 := fun i => by
        have h := congr_fun (congr_fun (show Z01'' = A⁻¹ * (A * Z01'') by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]) i) 0
        rw [h, hAZ01'', Matrix.mul_smul]
        simp [Matrix.mul_apply, Fin.sum_univ_two]; simp [E01]
      obtain ⟨f, hf⟩ := hbasis (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
      rw [conjEquiv_mul, heXv, heZ', blk22_mul, blk22_eq_iff] at hf
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add] at hf
      have hZ11_r1 : ∀ j : Fin 2, Z11'' 1 j = 0 := fun j => by
        have h := congr_fun (congr_fun hf.2.2.2 0) j
        have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E01] using hmul
      obtain ⟨d, hd⟩ := hbasis (Z' * Z') (mul_mem_prodSubspace hZ'_mem hZ'_mem)
      rw [conjEquiv_mul, heZ', blk22_mul, blk22_eq_iff] at hd
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add] at hd
      have hZ11_00 : Z11'' 0 0 = 0 := by
        have h := congr_fun (congr_fun hd.2.2.2 0) 0
        simp [hZ01_c0, hZ11_r1, Matrix.mul_apply, Fin.sum_univ_two] at h; exact h
      have hf2 : f 2 = 0 := by
        by_contra hf2
        have hZ10A_r1 : ∀ j : Fin 2, (Z10' * A) 1 j = 0 := fun j => by
          have h := congr_fun (congr_fun hf.2.2.1 1) j
          have hL : (E01 * Z10') 1 j = 0 := by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [E01]
          simp [hL] at h; exact h.resolve_left hf2
        have hZ10_r1 : ∀ j : Fin 2, Z10' 1 j = 0 := fun j => by
          have h := congr_fun (congr_fun (show Z10' = (Z10' * A) * A⁻¹ by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]) 1) j
          rw [h]; simp [Matrix.mul_apply, hZ10A_r1]
        have h0 : E01 * Z10' = 0 := by
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [E01, hZ10_r1]
        rw [h0] at hf
        exact hZ10'A ((smul_eq_zero.mp hf.2.2.1.symm).resolve_left hf2)
      have hZ10_r1 : ∀ j : Fin 2, Z10' 1 j = 0 := fun j => by
        have h := congr_fun (congr_fun hf.2.2.1 0) j
        have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul; simpa [E01, hf2] using hmul
      have hZ'_ne : Z' ≠ 0 := fun h0 => hZ10'_ne (by
        have h := heZ'; rw [h0, map_zero, ← blk22_zero, blk22_eq_iff] at h; exact h.2.2.1.symm)
      have hZ'2 : Z' * Z' = 0 := e.injective (by
        rw [conjEquiv_mul, map_zero, heZ', blk22_mul, ← blk22_zero, blk22_eq_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hZ01_c0, hZ10_r1, Matrix.mul_apply, Fin.sum_univ_two]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hZ01_c0, hZ11_r1, Matrix.mul_apply, Fin.sum_univ_two]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hZ11_00, hZ11_r1, hZ10_r1, Matrix.mul_apply, Fin.sum_univ_two]
        · simpa using hd.2.2.2)
      exact ⟨Z', Z', hZ'_mem, hZ'_mem, hZ'_ne, hZ'_ne, hZ'2, hZ'2⟩

/-- Complete Case IIa: `¬ Case I`, `Xv * Xu = 0`, `rank Xu = rank Xv = 2`, and `im Xu ∩ ker Xu = ⊥`. -/
lemma mat4_case2a_main (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (Xu Xv : Matrix (Fin 4) (Fin 4) ℂ) (hXu : Xu ∈ V) (hXv : Xv ∈ V)
    (hXvXu : Xv * Xu = 0)
    (hrk_u : Module.finrank ℂ (LinearMap.range Xu.mulVecLin) = 2)
    (hXv_ne : Xv ≠ 0)
    (hdisj : LinearMap.range Xu.mulVecLin ⊓ LinearMap.ker Xu.mulVecLin = ⊥) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  -- Build basis `(u0, u1)` of `im Xu` and `(k0, k1)` of `ker Xu` ⇒ `P⁻¹ * Xu * P = blk22 A 0 0 0` (`IsUnit A.det`)!
  have hker_u : Module.finrank ℂ (LinearMap.ker Xu.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Xu.mulVecLin
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
    rw [hrk_u, h4] at hrn; omega
  let bIm : Module.Basis (Fin 2) ℂ (LinearMap.range Xu.mulVecLin) := Module.finBasisOfFinrankEq ℂ _ hrk_u
  let bKer : Module.Basis (Fin 2) ℂ (LinearMap.ker Xu.mulVecLin) := Module.finBasisOfFinrankEq ℂ _ hker_u
  let cols : Fin 4 → (Fin 4 → ℂ) := ![(bIm 0).val, (bIm 1).val, (bKer 0).val, (bKer 1).val]
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => cols j i
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro c hc
    let vIm : Fin 4 → ℂ := c 0 • (bIm 0).val + c 1 • (bIm 1).val
    let vKer : Fin 4 → ℂ := c 2 • (bKer 0).val + c 3 • (bKer 1).val
    have hsum : vIm + vKer = 0 := by
      ext i; have hi := congr_fun hc i
      change (∑ j : Fin 4, P i j * c j) = 0 at hi
      simp [vIm, vKer, P, cols, Fin.sum_univ_four] at hi ⊢; linear_combination hi
    have hvIm_mem : vIm ∈ LinearMap.range Xu.mulVecLin :=
      (LinearMap.range Xu.mulVecLin).add_mem ((LinearMap.range Xu.mulVecLin).smul_mem _ (bIm 0).2)
        ((LinearMap.range Xu.mulVecLin).smul_mem _ (bIm 1).2)
    have hvKer_mem : vKer ∈ LinearMap.ker Xu.mulVecLin :=
      (LinearMap.ker Xu.mulVecLin).add_mem ((LinearMap.ker Xu.mulVecLin).smul_mem _ (bKer 0).2)
        ((LinearMap.ker Xu.mulVecLin).smul_mem _ (bKer 1).2)
    have hvIm_ker : vIm ∈ LinearMap.ker Xu.mulVecLin := by
      rw [show vIm = -vKer from eq_neg_of_add_eq_zero_left hsum]
      exact (LinearMap.ker Xu.mulVecLin).neg_mem hvKer_mem
    have hvIm0 : vIm = 0 := by
      have hm : vIm ∈ LinearMap.range Xu.mulVecLin ⊓ LinearMap.ker Xu.mulVecLin := ⟨hvIm_mem, hvIm_ker⟩
      rw [hdisj, Submodule.mem_bot] at hm; exact hm
    have hvKer0 : vKer = 0 := by rw [hvIm0, zero_add] at hsum; exact hsum
    have h01 := Fintype.linearIndependent_iff.mp bIm.linearIndependent ![c 0, c 1]
      (Subtype.ext (by simpa [vIm, Fin.sum_univ_two] using hvIm0))
    have h23 := Fintype.linearIndependent_iff.mp bKer.linearIndependent ![c 2, c 3]
      (Subtype.ext (by simpa [vKer, Fin.sum_univ_two] using hvKer0))
    ext j; fin_cases j; exact h01 0; exact h01 1; exact h23 0; exact h23 1
  have hP_det : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨x, hx_ne, hx0⟩
    exact hx_ne (hP_inj (by change P *ᵥ x = P *ᵥ 0; rw [hx0, Matrix.mulVec_zero]))
  have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP_det.ringInverse
  let e := conjEquiv P⁻¹ hPinv
  let V' := V.map e.toLinearMap
  have hdimV' : Module.finrank ℂ V' = 3 := by rw [show V' = V.map e.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV]
  have hvv' : Module.finrank ℂ (prodSubspace V') ≤ 4 := by
    rw [show V' = V.map e.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv
  have hNoRk1' : ∀ X ∈ V', Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1 := by
    rintro _ ⟨X, hX, rfl⟩ hrk1
    apply hNoRk1 X hX
    change Module.finrank ℂ (LinearMap.range (e X).mulVecLin) = 1 at hrk1
    rwa [finrank_range_conjEquiv] at hrk1
  -- Check `e Xu = blk22 A 0 0 0` (`IsUnit A.det`) and `e Xv = blk22 0 Bv 0 Dv`!
  let Xu' := e Xu; let Xv' := e Xv
  have hP_col : ∀ j : Fin 4, P *ᵥ Pi.single j 1 = cols j := fun j => by
    ext i; simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hXu'_col : ∀ j : Fin 4, P *ᵥ (Xu' *ᵥ Pi.single j 1) = Xu *ᵥ cols j := fun j => by
    rw [Matrix.mulVec_mulVec, show P * Xu' = Xu * P by
      change P * (P⁻¹ * Xu * P⁻¹⁻¹) = Xu * P
      rw [Matrix.nonsing_inv_nonsing_inv P hP_det, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mul], ← Matrix.mulVec_mulVec, hP_col]
  have hXu'_c23 : ∀ i : Fin 4, ∀ j : Fin 2, Xu' i ⟨j.val + 2, by omega⟩ = 0 := fun i j => by
    have h1 : P *ᵥ (Xu' *ᵥ Pi.single ⟨j.val + 2, by omega⟩ 1) = 0 := by
      rw [hXu'_col]; fin_cases j
      · exact (bKer 0).2
      · exact (bKer 1).2
    have h2 : Xu' *ᵥ Pi.single ⟨j.val + 2, by omega⟩ 1 = 0 :=
      hP_inj (by change P *ᵥ _ = P *ᵥ 0; rw [h1, Matrix.mulVec_zero])
    have h3 := congr_fun h2 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h3
    rw [Finset.sum_eq_single ⟨j.val + 2, by omega⟩] at h3
    · simpa [Pi.single_eq_same] using h3
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hXu'_r23 : ∀ i j : Fin 2, Xu' ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ = 0 := fun i j => by
    have hmem : Xu *ᵥ cols ⟨j.val, by omega⟩ ∈ LinearMap.range Xu.mulVecLin := ⟨_, rfl⟩
    let c := bIm.repr ⟨Xu *ᵥ cols ⟨j.val, by omega⟩, hmem⟩
    have hsum : Xu *ᵥ cols ⟨j.val, by omega⟩ = P *ᵥ ![c 0, c 1, 0, 0] := by
      have hrepr := bIm.sum_repr ⟨Xu *ᵥ cols ⟨j.val, by omega⟩, hmem⟩
      rw [Fin.sum_univ_two] at hrepr
      ext r; have hr := congr_arg (fun v => v.val r) hrepr
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
      conv_rhs =>
        simp only [Matrix.mulVec, dotProduct, P, cols, Matrix.of_apply, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      dsimp only [c]; rw [← hr]; ring
    have h2 : Xu' *ᵥ Pi.single ⟨j.val, by omega⟩ 1 = ![c 0, c 1, 0, 0] :=
      hP_inj (by change P *ᵥ _ = P *ᵥ _; rw [hXu'_col, hsum])
    have h3 := congr_fun h2 ⟨i.val + 2, by omega⟩
    simp only [Matrix.mulVec, dotProduct] at h3
    rw [Finset.sum_eq_single ⟨j.val, by omega⟩] at h3
    · simp only [Pi.single_eq_same, mul_one] at h3
      fin_cases i <;> exact h3
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xu' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hXu'_blk : Xu' = blk22 A 0 0 0 := by
    rw [eq_blk22 Xu', blk22_eq_iff]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · ext i j; exact hXu'_c23 ⟨i.val, by omega⟩ j
    · ext i j; exact hXu'_r23 i j
    · ext i j; exact hXu'_c23 ⟨i.val + 2, by omega⟩ j
  have hA_det : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨x, hx_ne, hx0⟩
    let v : Fin 4 → ℂ := x 0 • (bIm 0).val + x 1 • (bIm 1).val
    have hv_ne : v ≠ 0 := fun hv0 => by
      have hdep := Fintype.linearIndependent_iff.mp bIm.linearIndependent x (Subtype.ext (by simpa [v, Fin.sum_univ_two] using hv0))
      exact hx_ne (funext hdep)
    have hv_im : v ∈ LinearMap.range Xu.mulVecLin :=
      (LinearMap.range Xu.mulVecLin).add_mem ((LinearMap.range Xu.mulVecLin).smul_mem _ (bIm 0).2)
        ((LinearMap.range Xu.mulVecLin).smul_mem _ (bIm 1).2)
    have hv_ker : v ∈ LinearMap.ker Xu.mulVecLin := by
      change Xu *ᵥ v = 0
      have hv_P : v = P *ᵥ ![x 0, x 1, 0, 0] := by
        ext i; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, P, cols,
          Matrix.of_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]; ring
      have hPXu' : Xu * P = P * Xu' := by
        change Xu * P = P * (P⁻¹ * Xu * P⁻¹⁻¹)
        rw [Matrix.nonsing_inv_nonsing_inv P hP_det, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mul]
      have h1 : Xu *ᵥ v = P *ᵥ (Xu' *ᵥ ![x 0, x 1, 0, 0]) := by
        rw [hv_P, Matrix.mulVec_mulVec, hPXu', ← Matrix.mulVec_mulVec]
      have h2 : Xu' *ᵥ ![x 0, x 1, 0, 0] = 0 := by
        rw [hXu'_blk]; ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, blk22, Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun hx0 0
        · simpa [Matrix.mulVec, dotProduct, blk22, Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun hx0 1
        · simp [Matrix.mulVec, dotProduct, blk22]
        · simp [Matrix.mulVec, dotProduct, blk22]
      rw [h1, h2, Matrix.mulVec_zero]
    have hm : v ∈ LinearMap.range Xu.mulVecLin ⊓ LinearMap.ker Xu.mulVecLin := ⟨hv_im, hv_ker⟩
    rw [hdisj, Submodule.mem_bot] at hm; exact hv_ne hm
  -- From `Xv' * Xu' = 0` and `IsUnit A.det`, `Xv' = blk22 0 Bv 0 Dv`!
  let Bv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xv' ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
  let Dv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xv' ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  have hXv'_blk : Xv' = blk22 0 Bv 0 Dv := by
    have hmul : Xv' * Xu' = 0 := by rw [show Xv' = e Xv from rfl, show Xu' = e Xu from rfl, ← conjEquiv_mul, hXvXu, map_zero]
    conv_lhs at hmul => rw [eq_blk22 Xv', hXu'_blk, blk22_mul]
    rw [← blk22_zero, blk22_eq_iff] at hmul
    have h00 : (Matrix.of fun i j : Fin 2 => Xv' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 :=
      mat_mul_right_injective hA_det (by simpa using hmul.1)
    have h10 : (Matrix.of fun i j : Fin 2 => Xv' ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩) = 0 :=
      mat_mul_right_injective hA_det (by simpa using hmul.2.2.1)
    rw [eq_blk22 Xv', h00, h10]
  have hXu'_mem : blk22 A 0 0 0 ∈ V' := ⟨Xu, hXu, hXu'_blk⟩
  have hXv'_mem : blk22 0 Bv 0 Dv ∈ V' := ⟨Xv, hXv, hXv'_blk⟩
  have hXv'_ne : blk22 0 Bv 0 Dv ≠ 0 := fun h0 => hXv_ne (e.injective (by
    rw [map_zero]; change Xv' = 0; rw [hXv'_blk]; exact h0))
  have hXu'_ne : blk22 A 0 0 0 ≠ 0 := fun h0 => (isUnit_iff_ne_zero.mp hA_det) (by
    rw [(blk22_eq_iff.mp (h0.trans blk22_zero.symm)).1, Matrix.det_zero])
  have hV'_goal : ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V' ∧ N ∈ V' ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
    by_cases hBv : Bv = 0
    · refine ⟨blk22 A 0 0 0, blk22 0 Bv 0 Dv, hXu'_mem, hXv'_mem, hXu'_ne, hXv'_ne, ?_, ?_⟩
      · rw [hBv, blk22_mul]; simp [blk22_zero]
      · rw [blk22_mul]; simp [blk22_zero]
    · by_cases hDv : Dv = 0
      · refine ⟨blk22 0 Bv 0 Dv, blk22 0 Bv 0 Dv, hXv'_mem, hXv'_mem, hXv'_ne, hXv'_ne, ?_, ?_⟩
        all_goals (rw [hDv, blk22_mul]; simp [blk22_zero])
      · -- Pick `Z ∈ V' \ span{Xu', Xv'}`!
        have hli_uv : LinearIndependent ℂ ![blk22 A 0 0 0, blk22 0 Bv 0 Dv] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            blk22_smul, blk22_add] at ha
          rw [← blk22_zero, blk22_eq_iff] at ha
          have hA_ne : A ≠ 0 := fun h0 =>
            (isUnit_iff_ne_zero.mp hA_det) (by rw [h0, Matrix.det_zero])
          have ha0 : a 0 = 0 := by simpa [hA_ne] using ha.1
          have ha1 : a 1 = 0 := by simpa [hDv] using ha.2.2.2
          intro i; fin_cases i; exact ha0; exact ha1
        obtain ⟨Z, hZ_mem, hZ_not⟩ : ∃ Z ∈ V', Z ∉ Submodule.span ℂ (Set.range ![blk22 A 0 0 0, blk22 0 Bv 0 Dv]) := by
          by_contra hall; push Not at hall
          have := Submodule.finrank_mono (show V' ≤ Submodule.span ℂ (Set.range ![blk22 A 0 0 0, blk22 0 Bv 0 Dv]) from hall)
          rw [finrank_span_eq_card hli_uv, hdimV'] at this; simp at this
        let Z00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Z ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        let Z01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Z ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
        let Z10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Z ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩
        let Z11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Z ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
        have hZ_blk : blk22 Z00 Z01 Z10 Z11 ∈ V' := eq_blk22 Z ▸ hZ_mem
        have hli3 : LinearIndependent ℂ ![blk22 A 0 0 0, blk22 0 Bv 0 Dv, blk22 Z00 Z01 Z10 Z11] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha2 : a 2 = 0 := by
            by_contra h2; apply hZ_not; rw [Submodule.mem_span_range_iff_exists_fun]
            refine ⟨![-(a 2)⁻¹ * a 0, -(a 2)⁻¹ * a 1], ?_⟩
            have hZ_eq : blk22 Z00 Z01 Z10 Z11 = Z := (eq_blk22 Z).symm
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, hZ_eq] at ha
            ext i j; have := congr_fun (congr_fun ha i) j; simp [Fin.sum_univ_two] at this ⊢
            apply mul_left_cancel₀ h2; field_simp [h2]; linear_combination -this
          have h01 := Fintype.linearIndependent_iff.mp hli_uv ![a 0, a 1] (by
            simpa [Fin.sum_univ_three, Fin.sum_univ_two, ha2] using ha)
          intro i; fin_cases i; exact h01 0; exact h01 1; exact ha2
        by_cases hZ10 : Z10 = 0
        · rw [hZ10] at hZ_blk hli3
          exact mat4_case2a_z10_zero V' hvv' hNoRk1' A Bv Dv Z00 Z01 Z11 hA_det hBv hDv
            hXu'_mem hXv'_mem hZ_blk hli3
        · by_cases hDv_u : IsUnit Dv.det
          · exact mat4_case2a_z10_ne_rk2 V' hvv' A Bv Dv Z00 Z01 Z10 Z11 hA_det hBv hDv_u hZ10
              hXu'_mem hXv'_mem hZ_blk
          · exact mat4_case2a_z10_ne_rk1 V' hvv' hNoRk1' A Bv Dv Z00 Z01 Z10 Z11 hA_det hBv hDv
              (not_ne_iff.mp (fun h => hDv_u (isUnit_iff_ne_zero.mpr h))) hZ10
              hXu'_mem hXv'_mem hZ_blk
  rcases hV'_goal with ⟨M', N', ⟨M, hM, rfl⟩, ⟨N, hN, rfl⟩, hMne, hNne, hMN, hNM⟩
  exact ⟨M, N, hM, hN, fun h => hMne (by simp [h]), fun h => hNne (by simp [h]),
    e.injective (by rw [conjEquiv_mul, map_zero]; exact hMN),
    e.injective (by rw [conjEquiv_mul, map_zero]; exact hNM)⟩

end BranchKoszulG4Four

end PU2
