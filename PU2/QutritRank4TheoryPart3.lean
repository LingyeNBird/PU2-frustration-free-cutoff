module

public import PU2.QutritRank4Mat4Part1

@[expose] public section


/-!
# General Two-Qutrit Rank-4 Theory — Part 3:
# Complete `g_3 = 7, g_4(h^!) = 4` `M_4(ℂ)` Trichotomy, Unconditional Low-Slice Closure,
# and Combined General Qutrit Rank-4 Cutoff Reduction

1. **Part 1 (P2-C — Complete `M_4(ℂ)` Trichotomy & `G_4(h^!)` Duality Bridge)**:
   - `qutrit_dimK_five_g3_seven_koszul_g4_four_classify`: Every general two-qutrit `rank = 4`
     interaction with `dim G_3(h) = 7` and `dim G_4(h^!) = 4` EITHER admits a nonzero period-2
     product state (`u ⊗ v, v ⊗ u ∈ opKerQ h`) OR is locally `GL_3(ℂ)`-equivalent to
     `hOmegaKoszul` (`opKerQ (localBasisOp3 h E) = opKerQ hOmegaKoszul`)!
   - `qutrit_dimK_five_g3_seven_koszul_g4_four_1d_open_ff`: Universal 1D open FF for ALL `L`
     and 1D periodic FF for ALL even `L ≥ 2`!
2. **Part 2 (P2-D — Unconditional Low-Slice Closure)**:
   - `qutrit_dimK_five_g3_ge_seven_minrc_le_one_period2`: Every general two-qutrit `rank = 4`
     interaction with `dim G_3(h) ≥ 7` and `∃ v ≠ 0, dim(R *ᵥ v) ≤ 1 ∨ dim(vᵀ * R) ≤ 1`
     unconditionally admits a nonzero period-2 product state!
3. **Part 3 (P2-E — Combined General Qutrit Rank-4 Cutoff Reduction)**:
   - `qutrit_rank_four_cutoff_reduction`: Unites Part 1 (`g_3 = 3` exact cutoff `6` + singular
     relations), Part 2 (`g_3 ≥ 7` one-sided singular + `g_3 ≥ 8` all-bipartite FF), and Part 3
     (`g_3 = 7, g_4(h^!) = 4` trichotomy + unconditional low-slice closure) into a single
     combined reduction theorem narrowing any potential non-FF general qutrit `rank = 4`
     interaction!
-/

namespace PU2

open scoped BigOperators Matrix
open Matrix

section BranchKoszulG4Four

/-! #### Case IIb: No Rank-1 Matrix, Both `Xu, Xv` Rank-2 with `im ∩ ker ≠ ⊥` and `Xu^2 ≠ 0, Xv^2 ≠ 0` -/

/-- `Mat4Goal` is invariant under matrix transpose (`(U₀, U₁, U₂) ↦ (U₀ᵀ, U₂ᵀ, U₁ᵀ)` preserves `IsOmegaKoszulSpace`!). -/
private lemma mat4Goal_of_transpose (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hG : Mat4Goal (V.map (transposeEquiv 4).toLinearMap)) : Mat4Goal V := by
  rcases hG with ⟨A', B', ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, hAne, hBne, hAB, hBA⟩ |
      ⟨U0', U1', U2', ⟨U0, hU0, rfl⟩, ⟨U1, hU1, rfl⟩, ⟨U2, hU2, rfl⟩, hli3, hli4,
        h10, h02, h11, h21, h22⟩
  · simp only [transposeEquiv, LinearMap.coe_mk, AddHom.coe_mk] at hAne hBne hAB hBA
    left
    refine ⟨A, B, hA, hB, fun h => hAne (by simp [h]), fun h => hBne (by simp [h]), ?_, ?_⟩
    · have := congr_arg Matrix.transpose hBA; simpa [Matrix.transpose_mul] using this
    · have := congr_arg Matrix.transpose hAB; simpa [Matrix.transpose_mul] using this
  · simp only [transposeEquiv, LinearMap.coe_mk, AddHom.coe_mk] at hli3 hli4 h10 h02 h11 h21 h22
    right
    -- Swap `(U1, U2)`! `T0 = U0, T1 = U2, T2 = U1`!
    have hT10 : U2 * U0 = 0 := by have := congr_arg Matrix.transpose h02; simpa [Matrix.transpose_mul] using this
    have hT02 : U0 * U1 = 0 := by have := congr_arg Matrix.transpose h10; simpa [Matrix.transpose_mul] using this
    have hT11 : U2 * U2 = U0 * U2 := by have := congr_arg Matrix.transpose h22; simpa [Matrix.transpose_mul] using this
    have hT21 : U1 * U2 = U0 * U2 + U1 * U0 := by
      have := congr_arg Matrix.transpose h21
      simpa [Matrix.transpose_mul, Matrix.transpose_add, add_comm] using this
    have hT22 : U1 * U1 = U1 * U0 := by have := congr_arg Matrix.transpose h11; simpa [Matrix.transpose_mul] using this
    refine ⟨U0, U2, U1, hU0, hU2, hU1, ?_, ?_, hT10, hT02, hT11, hT21, hT22⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      have hdep := Fintype.linearIndependent_iff.mp hli3 ![c 0, c 2, c 1] (by
        have h1 := congr_arg Matrix.transpose hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_zero] at h1 ⊢
        ext i j; have := congr_fun (congr_fun h1 i) j; simp at this ⊢; linear_combination this)
      intro i; fin_cases i; exact hdep 0; exact hdep 2; exact hdep 1
    · rw [Fintype.linearIndependent_iff]; intro c hc
      have hdep := Fintype.linearIndependent_iff.mp hli4 ![c 0, c 2, c 1, c 3] (by
        have h1 := congr_arg Matrix.transpose hc
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.transpose_zero] at h1 ⊢
        ext i j; have := congr_fun (congr_fun h1 i) j; simp at this ⊢; linear_combination this)
      intro i; fin_cases i; exact hdep 0; exact hdep 2; exact hdep 1; exact hdep 3

/-- Helper: given `S_3 = span{M0, M1, M2} ≤ prodSubspace V` of dim 3 (`dim prodSubspace V ≤ 4`),
    any two elements `P, Q ∈ prodSubspace V` satisfy a nontrivial relation `∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧ s•P + t•Q ∈ S_3`. -/
private lemma exists_dep_mod_S3 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (M0 M1 M2 : Matrix (Fin 4) (Fin 4) ℂ)
    (hM0 : M0 ∈ prodSubspace V) (hM1 : M1 ∈ prodSubspace V) (hM2 : M2 ∈ prodSubspace V)
    (hli3 : LinearIndependent ℂ ![M0, M1, M2])
    (P Q : Matrix (Fin 4) (Fin 4) ℂ) (hP : P ∈ prodSubspace V) (hQ : Q ∈ prodSubspace V) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∃ c0 c1 c2 : ℂ, a • P + b • Q = c0 • M0 + c1 • M1 + c2 • M2 := by
  have hnot5 : ¬ LinearIndependent ℂ ![M0, M1, M2, P, Q] := by
    intro hli5
    have hle : Submodule.span ℂ (Set.range ![M0, M1, M2, P, Q]) ≤ prodSubspace V := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i; exact hM0; exact hM1; exact hM2; exact hP; exact hQ
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli5] at this; simp at this; omega
  rw [Fintype.linearIndependent_iff] at hnot5; push Not at hnot5
  rcases hnot5 with ⟨d, hd_sum, i₀, hi₀⟩
  have h34 : d 3 ≠ 0 ∨ d 4 ≠ 0 := by
    by_contra h0; push Not at h0
    have h012 := Fintype.linearIndependent_iff.mp hli3 ![d 0, d 1, d 2] (by
      simpa [Fin.sum_univ_five, Fin.sum_univ_three, h0.1, h0.2] using hd_sum)
    fin_cases i₀; exact hi₀ (h012 0); exact hi₀ (h012 1); exact hi₀ (h012 2); exact hi₀ h0.1; exact hi₀ h0.2
  refine ⟨d 3, d 4, h34, -d 0, -d 1, -d 2, ?_⟩
  ext i j; have hij := congr_fun (congr_fun hd_sum i) j
  simp [Fin.sum_univ_five] at hij ⊢; linear_combination hij

/-- Helper: if `M0, M1, M2, W ∈ prodSubspace V` are linearly independent and `dim(prodSubspace V) ≤ 4`,
    then every `P ∈ prodSubspace V` is a linear combination of `M0, M1, M2, W`. -/
private lemma mem_span4_of_li4 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (M0 M1 M2 M3 : Matrix (Fin 4) (Fin 4) ℂ)
    (hM0 : M0 ∈ prodSubspace V) (hM1 : M1 ∈ prodSubspace V) (hM2 : M2 ∈ prodSubspace V) (hM3 : M3 ∈ prodSubspace V)
    (hli4 : LinearIndependent ℂ ![M0, M1, M2, M3])
    (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : P ∈ prodSubspace V) :
    ∃ c0 c1 c2 c3 : ℂ, P = c0 • M0 + c1 • M1 + c2 • M2 + c3 • M3 := by
  have hle : Submodule.span ℂ (Set.range ![M0, M1, M2, M3]) ≤ prodSubspace V := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i; exact hM0; exact hM1; exact hM2; exact hM3
  have heq : prodSubspace V = Submodule.span ℂ (Set.range ![M0, M1, M2, M3]) :=
    (Submodule.eq_of_le_of_finrank_eq hle (by
      have := Submodule.finrank_mono hle; rw [finrank_span_eq_card hli4] at this ⊢; simp at this ⊢; omega)).symm
  rw [heq, Submodule.mem_span_range_iff_exists_fun] at hP
  rcases hP with ⟨c, hc⟩
  exact ⟨c 0, c 1, c 2, c 3, by rw [← hc, Fin.sum_univ_four]; simp [add_assoc]⟩

/-- **Case IIb Jordan type B, Subcase B1**:
    `Xu = E01 + E12`, `Xv = lam*E12 + E13 + E32`, `Z` with `Z 0 1 = 0, Z 3 2 = 0` ⇒ `Z * Z = 0`! -/
private lemma mat4_case2b_jordanB_b1 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (lam : ℂ) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ_ne : Z ≠ 0) (hz01 : Z 0 1 = 0) (hz32 : Z 3 2 = 0)
    (hXu : (![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) ℂ) ∈ V)
    (hXv : (![![0, 0, 0, 0], ![0, 0, lam, 1], ![0, 0, 0, 0], ![0, 0, 1, 0]] : Matrix (Fin 4) (Fin 4) ℂ) ∈ V)
    (hZ : Z ∈ V) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xu : Matrix (Fin 4) (Fin 4) ℂ := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let Xv : Matrix (Fin 4) (Fin 4) ℂ := ![![0, 0, 0, 0], ![0, 0, lam, 1], ![0, 0, 0, 0], ![0, 0, 1, 0]]
  have hli3 : LinearIndependent ℂ ![Xu * Xu, Xu * Xv, Xv * Xv] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc1 : c 1 = 0 := by have hmul := congr_fun (congr_fun hc 0) 3; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [Xu, Xv] using hmul
    have hc2 : c 2 = 0 := by have hmul := congr_fun (congr_fun hc 1) 2; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [Xu, Xv, hc1] using hmul
    have hc0 : c 0 = 0 := by have hmul := congr_fun (congr_fun hc 0) 2; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [Xu, Xv, hc1, hc2] using hmul
    intro i; fin_cases i; exact hc0; exact hc1; exact hc2
  -- Helper: any matrix in `S_3 = span{Xu^2, Xu*Xv, Xv^2}` vanishes off `{(0,2), (0,3), (1,2)}`!
  have hkill_pair : ∀ P Q : Matrix (Fin 4) (Fin 4) ℂ, P ∈ prodSubspace V → Q ∈ prodSubspace V →
      ∀ i₁ j₁ i₂ j₂ : Fin 4,
      (i₁, j₁) ≠ (0, 2) → (i₁, j₁) ≠ (0, 3) → (i₁, j₁) ≠ (1, 2) →
      (i₂, j₂) ≠ (0, 2) → (i₂, j₂) ≠ (0, 3) → (i₂, j₂) ≠ (1, 2) →
      P i₁ j₁ * Q i₂ j₂ - P i₂ j₂ * Q i₁ j₁ = 0 := by
    intro P Q hP hQ i₁ j₁ i₂ j₂ h1a h1b h1c h2a h2b h2c
    obtain ⟨a, b, hab, c0, c1, c2, hcomb⟩ := exists_dep_mod_S3 V hvv (Xu * Xu) (Xu * Xv) (Xv * Xv)
      (mul_mem_prodSubspace hXu hXu) (mul_mem_prodSubspace hXu hXv) (mul_mem_prodSubspace hXv hXv) hli3 P Q hP hQ
    have hS0 : ∀ i j : Fin 4, (i, j) ≠ (0, 2) → (i, j) ≠ (0, 3) → (i, j) ≠ (1, 2) →
        a * P i j + b * Q i j = 0 := fun i j ha hb hc => by
      have hij := congr_fun (congr_fun hcomb i) j
      have h0 : (c0 • (Xu * Xu) + c1 • (Xu * Xv) + c2 • (Xv * Xv)) i j = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp_all [Xu, Xv]
      rw [h0] at hij; simpa using hij
    have e1 := hS0 i₁ j₁ h1a h1b h1c
    have e2 := hS0 i₂ j₂ h2a h2b h2c
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha; linear_combination Q i₂ j₂ * e1 - Q i₁ j₁ * e2
    · apply mul_left_cancel₀ hb; linear_combination P i₁ j₁ * e2 - P i₂ j₂ * e1
  have hXuZ := mul_mem_prodSubspace hXu hZ
  have hXvZ := mul_mem_prodSubspace hXv hZ
  have hZXu := mul_mem_prodSubspace hZ hXu
  have hZXv := mul_mem_prodSubspace hZ hXv
  have hZZ := mul_mem_prodSubspace hZ hZ
  have hz20 : Z 2 0 = 0 := by
    have h := hkill_pair (Xv * Z) (Z * Xu) hXvZ hZXu 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv] using h
  have hz10 : Z 1 0 = 0 := by
    have h := hkill_pair (Xu * Z) (Z * Xu) hXuZ hZXu 0 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu] using h
  have hz30 : Z 3 0 = 0 := by
    have h := hkill_pair (Xv * Z) (Z * Xu) hXvZ hZXu 1 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv, hz20] using h
  have hz21 : Z 2 1 = 0 := by
    have h := hkill_pair (Z * Xv) (Z * Xu) hZXv hZXu 2 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv] using h
  have hz31 : Z 3 1 = 0 := by
    have h := hkill_pair (Z * Xv) (Z * Xu) hZXv hZXu 3 3 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv] using h
  have hz11 : Z 1 1 = 0 := by
    have h := hkill_pair (Xu * Z) (Z * Xv) hXuZ hZXv 0 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv, hz01] using h
  have hz00 : Z 0 0 = 0 := by
    have h := hkill_pair (Z * Z) (Z * Xu) hZZ hZXu 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, hz01, hz10, hz20, hz30] using h
  have hz23 : Z 2 3 = 0 := by
    have h := hkill_pair (Xv * Z) (Xu * Z) hXvZ hXuZ 3 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv] using h
  have hz33 : Z 3 3 = 0 := by
    have h := hkill_pair (Z * Z) (Z * Xv) hZZ hZXv 3 3 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xv, hz30, hz31, hz32, hz23] using h
  have hz22 : Z 2 2 = 0 := by
    have h := hkill_pair (Z * Z) (Xv * Z) hZZ hXvZ 2 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xv, hz20, hz21, hz23, hz32] using h
  have hZ2 : Z * Z = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hz00, hz01, hz10, hz11, hz20, hz21, hz22, hz23, hz30, hz31, hz32, hz33,
        Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hZ2, hZ2⟩

/-- **Case IIb Jordan type B, Subcase B2**:
    `Xu = E01 + E12`, `Xv = al*E02 + be*E12 + E23` (`al ≠ 0`), `Z` with `Z 0 1 = 0, Z 2 3 = 0` ⇒ `Z * Z = 0`! -/
private lemma mat4_case2b_jordanB_b2 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (al be : ℂ) (hal : al ≠ 0) (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ_ne : Z ≠ 0) (hz01 : Z 0 1 = 0) (hz23 : Z 2 3 = 0)
    (hXu : (![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) ℂ) ∈ V)
    (hXv : (![![0, 0, al, 0], ![0, 0, be, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) ℂ) ∈ V)
    (hZ : Z ∈ V) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xu : Matrix (Fin 4) (Fin 4) ℂ := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let Xv : Matrix (Fin 4) (Fin 4) ℂ := ![![0, 0, al, 0], ![0, 0, be, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
  have hli3 : LinearIndependent ℂ ![Xu * Xu, Xu * Xv, Xv * Xv] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc2 : c 2 = 0 := by
      have h := congr_fun (congr_fun hc 0) 3
      simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at h; simp [Xu, Xv] at h
      simpa [hal] using h
    have hc1 : c 1 = 0 := by
      have hmul := congr_fun (congr_fun hc 1) 3; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [Xu, Xv, hc2] using hmul
    have hc0 : c 0 = 0 := by
      have hmul := congr_fun (congr_fun hc 0) 2; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [Xu, Xv, hc1, hc2] using hmul
    intro i; fin_cases i; exact hc0; exact hc1; exact hc2
  have hkill_pair : ∀ P Q : Matrix (Fin 4) (Fin 4) ℂ, P ∈ prodSubspace V → Q ∈ prodSubspace V →
      ∀ i₁ j₁ i₂ j₂ : Fin 4,
      (i₁, j₁) ≠ (0, 2) → (i₁, j₁) ≠ (0, 3) → (i₁, j₁) ≠ (1, 3) →
      (i₂, j₂) ≠ (0, 2) → (i₂, j₂) ≠ (0, 3) → (i₂, j₂) ≠ (1, 3) →
      P i₁ j₁ * Q i₂ j₂ - P i₂ j₂ * Q i₁ j₁ = 0 := by
    intro P Q hP hQ i₁ j₁ i₂ j₂ h1a h1b h1c h2a h2b h2c
    obtain ⟨a, b, hab, c0, c1, c2, hcomb⟩ := exists_dep_mod_S3 V hvv (Xu * Xu) (Xu * Xv) (Xv * Xv)
      (mul_mem_prodSubspace hXu hXu) (mul_mem_prodSubspace hXu hXv) (mul_mem_prodSubspace hXv hXv) hli3 P Q hP hQ
    have hS0 : ∀ i j : Fin 4, (i, j) ≠ (0, 2) → (i, j) ≠ (0, 3) → (i, j) ≠ (1, 3) →
        a * P i j + b * Q i j = 0 := fun i j ha hb hc => by
      have hij := congr_fun (congr_fun hcomb i) j
      have h0 : (c0 • (Xu * Xu) + c1 • (Xu * Xv) + c2 • (Xv * Xv)) i j = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp_all [Xu, Xv]
      rw [h0] at hij; simpa using hij
    have e1 := hS0 i₁ j₁ h1a h1b h1c
    have e2 := hS0 i₂ j₂ h2a h2b h2c
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha; linear_combination Q i₂ j₂ * e1 - Q i₁ j₁ * e2
    · apply mul_left_cancel₀ hb; linear_combination P i₁ j₁ * e2 - P i₂ j₂ * e1
  have hXuZ := mul_mem_prodSubspace hXu hZ
  have hXvZ := mul_mem_prodSubspace hXv hZ
  have hZXu := mul_mem_prodSubspace hZ hXu
  have hZXv := mul_mem_prodSubspace hZ hXv
  have hZZ := mul_mem_prodSubspace hZ hZ
  have hz10 : Z 1 0 = 0 := by
    have h := hkill_pair (Xu * Z) (Z * Xu) hXuZ hZXu 0 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu] using h
  have hz20 : Z 2 0 = 0 := by
    have h := hkill_pair (Xu * Z) (Z * Xu) hXuZ hZXu 1 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu] using h
  have hz30 : Z 3 0 = 0 := by
    have h := hkill_pair (Xv * Z) (Z * Xu) hXvZ hZXu 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv] using h
  have hz31 : Z 3 1 = 0 := by
    have h := hkill_pair (Xv * Z) (Z * Xu) hXvZ hZXu 2 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv, hz20] using h
  have hz00 : Z 0 0 = 0 := by
    have h := hkill_pair (Z * Z) (Z * Xu) hZZ hZXu 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, hz01, hz10, hz20, hz30] using h
  have hz32 : Z 3 2 = 0 := by
    have h := hkill_pair (Z * Xv) (Xv * Z) hZXv hXvZ 3 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xv, hz30, hz31] using h
  have hz33 : Z 3 3 = 0 := by
    have h := hkill_pair (Z * Z) (Xv * Z) hZZ hXvZ 3 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xv, hz30, hz31, hz32] using h
  have hz22 : Z 2 2 = 0 := by
    have h := hkill_pair (Z * Xv) (Xu * Z) hZXv hXuZ 2 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, Xv] using h
  have hz21 : Z 2 1 = 0 := by
    have h := hkill_pair (Z * Xu) (Xu * Z) hZXu hXuZ 2 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu] using h
  have hz11 : Z 1 1 = 0 := by
    have h := hkill_pair (Z * Xu) (Xu * Z) hZXu hXuZ 1 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [Xu, hz22] using h
  have hZ2 : Z * Z = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hz00, hz01, hz10, hz11, hz20, hz21, hz22, hz23, hz30, hz31, hz32, hz33,
        Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hZ2, hZ2⟩

/-- Centralizer matrix for `Xu = E01 + E12` in Jordan type B. -/
private def centGB (b c d p q : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![1, b, c, p], ![0, 1, b, 0], ![0, 0, 1, 0], ![0, 0, d, q]]

/-- Canonical Jordan-B matrix `XuB0 = E01 + E12`. -/
private def XuB0 : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Helper for `mat4_case2b_jordanB_main`: `Dv 0 1 ≠ 0` (`O5_E23`) branch. -/
private lemma mat4_case2b_jordanB_o5 (V' : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV' : Module.finrank ℂ V' = 3)
    (hvv' : Module.finrank ℂ (prodSubspace V') ≤ 4)
    (hXu0_mem : XuB0 ∈ V')
    (Xv' : Matrix (Fin 4) (Fin 4) ℂ) (hXv'_mem : Xv' ∈ V')
    (Bv Dv : Matrix (Fin 2) (Fin 2) ℂ)
    (hXv'_blk : Xv' = blk22 0 Bv 0 Dv)
    (hDv2 : Dv * Dv = 0)
    (hd01 : Dv 0 1 ≠ 0)
    (hG_cent : ∀ b c d p q : ℂ, q ≠ 0 →
      IsUnit (centGB b c d p q).det ∧ (centGB b c d p q)⁻¹ * XuB0 * centGB b c d p q = XuB0) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V' ∧ N ∈ V' ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  have htrDv : Dv 0 0 + Dv 1 1 = 0 := by
    have h := congr_fun (congr_fun hDv2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact (mul_eq_zero.mp (show Dv 0 1 * (Dv 0 0 + Dv 1 1) = 0 by linear_combination h)).resolve_left hd01
  have hdetDv : Dv 0 0 ^ 2 + Dv 0 1 * Dv 1 0 = 0 := by
    have h := congr_fun (congr_fun hDv2 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  let d0 := -Dv 0 0 / Dv 0 1
  let G0 := centGB 0 0 d0 0 1
  obtain ⟨hG0, hG0_Xu⟩ := hG_cent 0 0 d0 0 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  have hG0inv : IsUnit G0⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hG0.ringInverse
  let e0 := conjEquiv G0⁻¹ hG0inv
  let Xv_tmp := (Dv 0 1)⁻¹ • e0 Xv'
  let Xv_rhs : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![0, 0, (Dv 0 1)⁻¹ * (Bv 0 0 + d0 * Bv 0 1), (Dv 0 1)⁻¹ * Bv 0 1],
      ![0, 0, (Dv 0 1)⁻¹ * (Bv 1 0 + d0 * Bv 1 1), (Dv 0 1)⁻¹ * Bv 1 1],
      ![0, 0, 0, 1], ![0, 0, 0, 0]]
  have hXv_tmp_eq : Xv_tmp = Xv_rhs := by
    apply mat_mul_left_injective hG0
    change G0 * ((Dv 0 1)⁻¹ • (G0⁻¹ * Xv' * G0⁻¹⁻¹)) = G0 * Xv_rhs
    rw [Matrix.nonsing_inv_nonsing_inv G0 hG0, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hG0, Matrix.one_mul]
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_mul_left_iff, G0, centGB, Xv_rhs, hXv'_blk, blk22, d0, hd01] <;>
      field_simp [hd01] <;>
      first | ring1 | linear_combination hdetDv - Dv 0 0 * htrDv | linear_combination htrDv
  let b02' := (Dv 0 1)⁻¹ * (Bv 0 0 + d0 * Bv 0 1); let b03' := (Dv 0 1)⁻¹ * Bv 0 1
  let b12' := (Dv 0 1)⁻¹ * (Bv 1 0 + d0 * Bv 1 1); let b13' := (Dv 0 1)⁻¹ * Bv 1 1
  let G1 := centGB b13' b03' 0 0 1
  obtain ⟨hG1, hG1_Xu⟩ := hG_cent b13' b03' 0 0 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  have hG1inv : IsUnit G1⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hG1.ringInverse
  let Gtot := G0 * G1
  have hGtot : IsUnit Gtot.det := by rw [Matrix.det_mul]; exact hG0.mul hG1
  have hGtot_inv : IsUnit Gtot⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hGtot.ringInverse
  let eG := conjEquiv Gtot⁻¹ hGtot_inv
  let V2 := V'.map eG.toLinearMap
  have hdimV2 : Module.finrank ℂ V2 = 3 := by rw [show V2 = V'.map eG.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV']
  have hvv2 : Module.finrank ℂ (prodSubspace V2) ≤ 4 := by
    rw [show V2 = V'.map eG.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv'
  have hGtot_inv_eq : Gtot⁻¹ = G1⁻¹ * G0⁻¹ := Matrix.inv_eq_right_inv (by
    simp only [Gtot, Matrix.mul_assoc]; rw [← Matrix.mul_assoc G1, Matrix.mul_nonsing_inv _ hG1, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hG0])
  have hXu2_mem : XuB0 ∈ V2 := ⟨XuB0, hXu0_mem, by
    change Gtot⁻¹ * XuB0 * Gtot⁻¹⁻¹ = XuB0
    rw [Matrix.nonsing_inv_nonsing_inv Gtot hGtot, hGtot_inv_eq]
    calc G1⁻¹ * G0⁻¹ * XuB0 * (G0 * G1) = G1⁻¹ * (G0⁻¹ * XuB0 * G0) * G1 := by simp only [Matrix.mul_assoc]
      _ = G1⁻¹ * XuB0 * G1 := by rw [hG0_Xu]
      _ = XuB0 := hG1_Xu⟩
  let al := b02' - b13' * b12'; let be := b12'
  let Xv2 : Matrix (Fin 4) (Fin 4) ℂ := ![![0, 0, al, 0], ![0, 0, be, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
  have hXv2_mem : Xv2 ∈ V2 := ⟨(Dv 0 1)⁻¹ • Xv', V'.smul_mem _ hXv'_mem, by
    change Gtot⁻¹ * ((Dv 0 1)⁻¹ • Xv') * Gtot⁻¹⁻¹ = Xv2
    rw [Matrix.nonsing_inv_nonsing_inv Gtot hGtot, hGtot_inv_eq]
    have hstep : G1⁻¹ * G0⁻¹ * ((Dv 0 1)⁻¹ • Xv') * (G0 * G1) = G1⁻¹ * Xv_tmp * G1 := by
      simp only [Xv_tmp, e0, conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.nonsing_inv_nonsing_inv G0 hG0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hstep]
    apply mat_mul_left_injective hG1
    change G1 * (G1⁻¹ * Xv_tmp * G1) = G1 * Xv2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG1, Matrix.one_mul]
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [G1, centGB, Xv2, hXv_tmp_eq, Xv_rhs, al, be, b02', b03', b12', b13']⟩
  suffices hV2_goal : ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V2 ∧ N ∈ V2 ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 by
    rcases hV2_goal with ⟨M', N', ⟨M, hM, rfl⟩, ⟨N, hN, rfl⟩, hMne, hNne, hMN, hNM⟩
    exact ⟨M, N, hM, hN, fun h => hMne (by simp [h]), fun h => hNne (by simp [h]),
      eG.injective (by rw [conjEquiv_mul, map_zero]; exact hMN),
      eG.injective (by rw [conjEquiv_mul, map_zero]; exact hNM)⟩
  by_cases hal : al = 0
  · let W := be • XuB0 - Xv2
    have hW_mem : W ∈ V2 := V2.sub_mem (V2.smul_mem _ hXu2_mem) hXv2_mem
    have hW_ne : W ≠ 0 := fun h0 => by
      have h := congr_fun (congr_fun h0 2) 3
      simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
      simp [XuB0, Xv2] at h
    have hW2 : W * W = 0 := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> simp [XuB0, Xv2, hal]
    exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
  · have hli_2 : LinearIndependent ℂ ![XuB0, Xv2] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, XuB0, Xv2] using congr_fun (congr_fun ha 0) 1
      have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_two, XuB0, Xv2, ha0] using congr_fun (congr_fun ha 2) 3
      intro i; fin_cases i; exact ha0; exact ha1
    obtain ⟨Z0, hZ0_mem, hZ0_not⟩ : ∃ Z0 ∈ V2, Z0 ∉ Submodule.span ℂ (Set.range ![XuB0, Xv2]) := by
      by_contra hall; push Not at hall
      have := Submodule.finrank_mono (show V2 ≤ Submodule.span ℂ (Set.range ![XuB0, Xv2]) from hall)
      rw [finrank_span_eq_card hli_2, hdimV2] at this; simp at this
    let Z := Z0 - Z0 0 1 • XuB0 - Z0 2 3 • Xv2
    have hZ_mem : Z ∈ V2 := V2.sub_mem (V2.sub_mem hZ0_mem (V2.smul_mem _ hXu2_mem)) (V2.smul_mem _ hXv2_mem)
    have hZ_ne : Z ≠ 0 := fun h0 => hZ0_not (by
      rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨![Z0 0 1, Z0 2 3], ?_⟩
      ext i j; have hij := congr_fun (congr_fun h0 i) j; simp [Z, Fin.sum_univ_two] at hij ⊢; linear_combination -hij)
    exact mat4_case2b_jordanB_b2 V2 hvv2 al be hal Z hZ_ne
      (by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuB0, Xv2])
      (by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuB0, Xv2])
      hXu2_mem hXv2_mem hZ_mem

/-- **Case IIb Jordan type B (Complete)**: `Xu^3 = 0`, `Xu^2 ≠ 0`, `rank Xu = 2`, `Xv * Xu = 0`, `Xv^3 = 0`, `Xv^2 ≠ 0`
    always yields a nonzero nilpotent or mutually annihilating pair in `V`! -/
private lemma mat4_case2b_jordanB_main (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (Xu Xv : Matrix (Fin 4) (Fin 4) ℂ) (hXu : Xu ∈ V) (hXv : Xv ∈ V)
    (hXvXu : Xv * Xu = 0)
    (hrk_u : Module.finrank ℂ (LinearMap.range Xu.mulVecLin) = 2)
    (hXu2 : Xu * Xu ≠ 0) (hXu3 : Xu * Xu * Xu = 0)
    (hXv2 : Xv * Xv ≠ 0) (hXv3 : Xv * Xv * Xv = 0) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  -- Pick `e2` with `Xu^2 *ᵥ e2 ≠ 0`; set `e1 := Xu *ᵥ e2`, `e0 := Xu *ᵥ e1`; pick `e3 ∈ ker Xu \ span{e0}`!
  have hex_e2 : ∃ e2 : Fin 4 → ℂ, (Xu * Xu) *ᵥ e2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hXu2; ext i j
    have := congr_fun (h0 (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  rcases hex_e2 with ⟨e2, he2⟩
  let e1 : Fin 4 → ℂ := Xu *ᵥ e2
  let e0 : Fin 4 → ℂ := Xu *ᵥ e1
  have he0_ne : e0 ≠ 0 := by simpa [e0, e1, Matrix.mulVec_mulVec] using he2
  have he0_ker : e0 ∈ LinearMap.ker Xu.mulVecLin := by
    rw [LinearMap.mem_ker]; change Xu *ᵥ (Xu *ᵥ (Xu *ᵥ e2)) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXu3, Matrix.zero_mulVec]
  have hker_dim : Module.finrank ℂ (LinearMap.ker Xu.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Xu.mulVecLin
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
    rw [hrk_u, h4] at hrn; omega
  obtain ⟨e3, he3_ker, he3_not⟩ : ∃ e3 ∈ LinearMap.ker Xu.mulVecLin, e3 ∉ Submodule.span ℂ {e0} := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show LinearMap.ker Xu.mulVecLin ≤ Submodule.span ℂ {e0} from hall)
    rw [finrank_span_singleton he0_ne, hker_dim] at this; omega
  let cols : Fin 4 → (Fin 4 → ℂ) := ![e0, e1, e2, e3]
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => cols j i
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hsum : c 0 • e0 + c 1 • e1 + c 2 • e2 + c 3 • e3 = 0 := by
      ext i; have hi := congr_fun hc i
      change (∑ j : Fin 4, P i j * c j) = 0 at hi
      simp [P, cols, Fin.sum_univ_four] at hi ⊢; linear_combination hi
    have hc2 : c 2 = 0 := by
      have h1 := congr_arg ((Xu * Xu) *ᵥ ·) hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1
      have h_e0 : (Xu * Xu) *ᵥ e0 = 0 := by
        rw [← Matrix.mulVec_mulVec, show Xu *ᵥ e0 = 0 from he0_ker, Matrix.mulVec_zero]
      have h_e1 : (Xu * Xu) *ᵥ e1 = 0 := by
        rw [← Matrix.mulVec_mulVec]; change Xu *ᵥ (Xu *ᵥ e1) = 0; exact he0_ker
      have h_e3 : (Xu * Xu) *ᵥ e3 = 0 := by
        rw [← Matrix.mulVec_mulVec, show Xu *ᵥ e3 = 0 from he3_ker, Matrix.mulVec_zero]
      rw [h_e0, h_e1, h_e3] at h1; simp at h1
      exact h1.resolve_right he2
    have hc1 : c 1 = 0 := by
      have h1 := congr_arg (Xu *ᵥ ·) hsum
      simp only [hc2, zero_smul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1
      rw [show Xu *ᵥ e0 = 0 from he0_ker, show Xu *ᵥ e3 = 0 from he3_ker] at h1
      simp only [smul_zero, zero_add, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right he0_ne
    have hc3 : c 3 = 0 := by
      by_contra h3; apply he3_not; rw [Submodule.mem_span_singleton]
      refine ⟨-(c 3)⁻¹ * c 0, ?_⟩; ext i; have hi := congr_fun hsum i
      simp [hc1, hc2] at hi ⊢; apply mul_left_cancel₀ h3; field_simp [h3]; linear_combination -hi
    have hc0 : c 0 = 0 := by
      simp [hc1, hc2, hc3] at hsum; exact hsum.resolve_right he0_ne
    ext j; fin_cases j; exact hc0; exact hc1; exact hc2; exact hc3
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
  have heXu : e Xu = XuB0 := by
    apply mat_mul_left_injective hP_det
    change P * (P⁻¹ * Xu * P⁻¹⁻¹) = P * XuB0
    rw [Matrix.nonsing_inv_nonsing_inv P hP_det, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mul]
    ext i j
    have hL : (Xu * P) i j = (Xu *ᵥ cols j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
    rw [hL]
    fin_cases j
    · have : Xu *ᵥ e0 = 0 := he0_ker
      simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, this, XuB0]
    · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, show Xu *ᵥ e1 = e0 from rfl, XuB0, P]
    · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, show Xu *ᵥ e2 = e1 from rfl, XuB0, P]
    · have : Xu *ᵥ e3 = 0 := he3_ker
      simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, this, XuB0]
  have hXu0_mem : XuB0 ∈ V' := ⟨Xu, hXu, heXu⟩
  let Xv' := e Xv
  have hXv'_mem : Xv' ∈ V' := ⟨Xv, hXv, rfl⟩
  have hXv'Xu0 : Xv' * XuB0 = 0 := by rw [← heXu, ← conjEquiv_mul, hXvXu, map_zero]
  have hXv'2 : Xv' * Xv' ≠ 0 := fun h0 => hXv2 (e.injective (by rw [conjEquiv_mul, map_zero]; exact h0))
  have hXv'3 : Xv' * Xv' * Xv' = 0 := by rw [← conjEquiv_mul, ← conjEquiv_mul, hXv3, map_zero]
  -- From `Xv' * XuB0 = 0`, cols 0 and 1 of `Xv'` are 0, so `Xv' = blk22 0 Bv 0 Dv` with `Dv^3 = 0` ⇒ `Dv^2 = 0` (in `M_2(ℂ)`)!
  have hXv'_c01 : ∀ i : Fin 4, Xv' i 0 = 0 ∧ Xv' i 1 = 0 := fun i => ⟨by
    have hmul := congr_fun (congr_fun hXv'Xu0 i) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuB0] using hmul, by
    have hmul := congr_fun (congr_fun hXv'Xu0 i) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuB0] using hmul⟩
  let Bv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xv' ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
  let Dv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xv' ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  have hXv'_blk : Xv' = blk22 0 Bv 0 Dv := by
    rw [eq_blk22 Xv', blk22_eq_iff]
    refine ⟨?_, rfl, ?_, rfl⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [(hXv'_c01 _).1, (hXv'_c01 _).2])
  have hDv3 : Dv * Dv * Dv = 0 := by
    rw [hXv'_blk, blk22_mul, blk22_mul, ← blk22_zero, blk22_eq_iff] at hXv'3; simpa using hXv'3.2.2.2
  -- Cayley-Hamilton in `M_2(ℂ)`: `Dv^3 = 0 ⇒ Dv^2 = 0`!
  have hDv2 : Dv * Dv = 0 := by
    have hdet : Dv.det = 0 := by
      have := congr_arg Matrix.det hDv3; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).elim (fun h => (mul_eq_zero.mp h).elim id id) id
    have hCH : Dv * Dv = (Dv 0 0 + Dv 1 1) • Dv := by
      rw [Matrix.det_fin_two] at hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hdet
      · ring
      · ring
      · linear_combination -hdet
    have htr : Dv 0 0 + Dv 1 1 = 0 := by
      by_contra htr
      have hDv0 : Dv = 0 := by
        have h1 : (Dv 0 0 + Dv 1 1) ^ 2 • Dv = 0 := by
          calc (Dv 0 0 + Dv 1 1) ^ 2 • Dv = (Dv 0 0 + Dv 1 1) • ((Dv 0 0 + Dv 1 1) • Dv) := by rw [smul_smul, sq]
            _ = (Dv 0 0 + Dv 1 1) • (Dv * Dv) := by rw [hCH]
            _ = Dv * ((Dv 0 0 + Dv 1 1) • Dv) := by rw [Matrix.mul_smul]
            _ = Dv * (Dv * Dv) := by rw [hCH]
            _ = 0 := by rw [← Matrix.mul_assoc]; exact hDv3
        exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 htr)
      apply htr; simp [hDv0]
    rw [hCH, htr, zero_smul]
  have hDv_ne : Dv ≠ 0 := fun h0 => hXv'2 (by rw [hXv'_blk, h0, blk22_mul]; simp [blk22_zero])
  -- Helper: centralizer `centGB b c d p q` (`q ≠ 0`) is invertible and fixes `XuB0`!
  have hG_cent : ∀ b c d p q : ℂ, q ≠ 0 →
      IsUnit (centGB b c d p q).det ∧ (centGB b c d p q)⁻¹ * XuB0 * centGB b c d p q = XuB0 := fun b c d p q hq => by
    let Ginv : Matrix (Fin 4) (Fin 4) ℂ :=
      ![![1, -b, b ^ 2 - c + p * d * q⁻¹, -p * q⁻¹], ![0, 1, -b, 0], ![0, 0, 1, 0], ![0, 0, -d * q⁻¹, q⁻¹]]
    have hGG : centGB b c d p q * Ginv = 1 := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [centGB, Ginv] <;> field_simp [hq] <;> ring
    have hGu : IsUnit (centGB b c d p q).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by
      have := congr_arg Matrix.det hGG; rwa [Matrix.det_mul, Matrix.det_one] at this))
    refine ⟨hGu, ?_⟩
    apply mat_mul_left_injective hGu
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul]
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [centGB, XuB0]
  -- Helper to pull back a period-2 pair from `V'` to `V`!
  suffices hgoal : ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V' ∧ N ∈ V' ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 by
    rcases hgoal with ⟨M', N', ⟨M, hM, rfl⟩, ⟨N, hN, rfl⟩, hMne, hNne, hMN, hNM⟩
    exact ⟨M, N, hM, hN, fun h => hMne (by simp [h]), fun h => hNne (by simp [h]),
      e.injective (by rw [conjEquiv_mul, map_zero]; exact hMN),
      e.injective (by rw [conjEquiv_mul, map_zero]; exact hNM)⟩
  -- Split on `Dv 0 1 = 0` (`O4_E32`) vs `Dv 0 1 ≠ 0` (`O5_E23`)!
  by_cases hd01 : Dv 0 1 = 0
  · -- `Dv^2 = 0, Dv 0 1 = 0, Dv ≠ 0 ⇒ Dv = ![![0, 0], ![d10, 0]]` (`d10 ≠ 0`)!
    have hd00 : Dv 0 0 = 0 := by
      have h := congr_fun (congr_fun hDv2 0) 0; simpa [hd01, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hd11 : Dv 1 1 = 0 := by
      have h := congr_fun (congr_fun hDv2 1) 1; simpa [hd01, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hd10 : Dv 1 0 ≠ 0 := fun h0 => hDv_ne (by ext i j; fin_cases i <;> fin_cases j <;> simp [hd00, hd01, hd11, h0])
    let Xv1 := (Dv 1 0)⁻¹ • Xv'
    have hXv1_mem : Xv1 ∈ V' := V'.smul_mem _ hXv'_mem
    let b02 := (Dv 1 0)⁻¹ * Bv 0 0; let b03 := (Dv 1 0)⁻¹ * Bv 0 1
    let b12 := (Dv 1 0)⁻¹ * Bv 1 0; let b13 := (Dv 1 0)⁻¹ * Bv 1 1
    have hXv1_eq : Xv1 = ![![0, 0, b02, b03], ![0, 0, b12, b13], ![0, 0, 0, 0], ![0, 0, 1, 0]] := by
      dsimp only [Xv1]; rw [hXv'_blk]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [blk22, b02, b03, b12, b13, hd00, hd01, hd11, inv_mul_cancel₀ hd10]
    by_cases hb13 : b13 = 0
    · -- `b13 = 0`: `XuB0^2, XuB0*Xv1, Xv1^2` are ALL multiples of `E02` ⇒ quadratic root gives `(s•XuB0 + t•Xv1)^2 = 0`!
      obtain ⟨s, t, hst, hq⟩ := exists_quad_root_c2 1 b12 b03
      let W := s • XuB0 + t • Xv1
      have hW_mem : W ∈ V' := V'.add_mem (V'.smul_mem _ hXu0_mem) (V'.smul_mem _ hXv1_mem)
      have hW_ne : W ≠ 0 := fun h0 => hst.elim
        (fun hs => hs (by
          have h := congr_fun (congr_fun h0 0) 1
          simp only [W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
          simpa [XuB0, hXv1_eq] using h))
        (fun ht => ht (by
          have h := congr_fun (congr_fun h0 3) 2
          simp only [W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
          simpa [XuB0, hXv1_eq] using h))
      have hW2 : W * W = 0 := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        fin_cases i <;> fin_cases j <;> simp [XuB0, hXv1_eq, hb13]
        linear_combination hq
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
    · -- `b13 ≠ 0`: pick `q` with `q^2 = b13⁻¹`, conjugate by `centGB (b03/b13) 0 0 (q*(b02 - b03*b12/b13)) q` and call `mat4_case2b_jordanB_b1`!
      obtain ⟨q, hq_sq⟩ : ∃ q : ℂ, q ^ 2 = b13⁻¹ := by
        obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C b13⁻¹) (by
          have hdeg : (Polynomial.X ^ 2 - Polynomial.C b13⁻¹ : Polynomial ℂ).natDegree = 2 := by compute_degree!
          rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg; simp at hdeg), hdeg]; decide)
        exact ⟨r0, by simp at hr0; linear_combination hr0⟩
      have hq_ne : q ≠ 0 := fun h0 => inv_ne_zero hb13 (by rw [← hq_sq, h0]; ring)
      let b := b03 / b13; let p := q * (b02 - b * b12)
      let G := centGB b 0 0 p q
      obtain ⟨hG, hG_Xu⟩ := hG_cent b 0 0 p q hq_ne
      have hGinv : IsUnit G⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hG.ringInverse
      let eG := conjEquiv G⁻¹ hGinv
      let V2 := V'.map eG.toLinearMap
      have hdimV2 : Module.finrank ℂ V2 = 3 := by rw [show V2 = V'.map eG.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV']
      have hvv2 : Module.finrank ℂ (prodSubspace V2) ≤ 4 := by
        rw [show V2 = V'.map eG.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv'
      have hXu2_mem : XuB0 ∈ V2 := ⟨XuB0, hXu0_mem, by
        change G⁻¹ * XuB0 * G⁻¹⁻¹ = XuB0; rw [Matrix.nonsing_inv_nonsing_inv G hG]; exact hG_Xu⟩
      let Xv2 : Matrix (Fin 4) (Fin 4) ℂ := ![![0, 0, 0, 0], ![0, 0, b12 * q, 1], ![0, 0, 0, 0], ![0, 0, 1, 0]]
      have hXv2_mem : Xv2 ∈ V2 := ⟨q • Xv1, V'.smul_mem _ hXv1_mem, by
        apply mat_mul_left_injective hG
        change G * (G⁻¹ * (q • Xv1) * G⁻¹⁻¹) = G * Xv2
        rw [Matrix.nonsing_inv_nonsing_inv G hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hG, Matrix.one_mul, Matrix.smul_mul]
        have h03 : q * (b03 * q) = b03 / b13 := by
          rw [show q * (b03 * q) = b03 * q ^ 2 by ring, hq_sq, div_eq_mul_inv]
        have h13 : q * (b13 * q) = 1 := by
          rw [show q * (b13 * q) = b13 * q ^ 2 by ring, hq_sq, mul_inv_cancel₀ hb13]
        ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp [G, centGB, Xv2, hXv1_eq, b, p, h03, h13] <;> ring⟩
      -- Pick `Z0 ∈ V2 \ span{XuB0, Xv2}` and shift `Z := Z0 - Z0 0 1 • XuB0 - Z0 3 2 • Xv2`!
      have hli_2 : LinearIndependent ℂ ![XuB0, Xv2] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, XuB0, Xv2] using congr_fun (congr_fun ha 0) 1
        have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_two, XuB0, Xv2, ha0] using congr_fun (congr_fun ha 3) 2
        intro i; fin_cases i; exact ha0; exact ha1
      obtain ⟨Z0, hZ0_mem, hZ0_not⟩ : ∃ Z0 ∈ V2, Z0 ∉ Submodule.span ℂ (Set.range ![XuB0, Xv2]) := by
        by_contra hall; push Not at hall
        have := Submodule.finrank_mono (show V2 ≤ Submodule.span ℂ (Set.range ![XuB0, Xv2]) from hall)
        rw [finrank_span_eq_card hli_2, hdimV2] at this; simp at this
      let Z := Z0 - Z0 0 1 • XuB0 - Z0 3 2 • Xv2
      have hZ_mem : Z ∈ V2 := V2.sub_mem (V2.sub_mem hZ0_mem (V2.smul_mem _ hXu2_mem)) (V2.smul_mem _ hXv2_mem)
      have hZ_ne : Z ≠ 0 := fun h0 => hZ0_not (by
        rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨![Z0 0 1, Z0 3 2], ?_⟩
        ext i j; have hij := congr_fun (congr_fun h0 i) j; simp [Z, Fin.sum_univ_two] at hij ⊢; linear_combination -hij)
      obtain ⟨M', N', ⟨M, hM, rfl⟩, ⟨N, hN, rfl⟩, hMne, hNne, hMN, hNM⟩ :=
        mat4_case2b_jordanB_b1 V2 hvv2 (b12 * q) Z hZ_ne
          (by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuB0, Xv2])
          (by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuB0, Xv2])
          hXu2_mem hXv2_mem hZ_mem
      exact ⟨M, N, hM, hN, fun h => hMne (by simp [h]), fun h => hNne (by simp [h]),
        eG.injective (by rw [conjEquiv_mul, map_zero]; exact hMN),
        eG.injective (by rw [conjEquiv_mul, map_zero]; exact hNM)⟩
  · exact mat4_case2b_jordanB_o5 V' hdimV' hvv' hXu0_mem Xv' hXv'_mem Bv Dv hXv'_blk hDv2 hd01 hG_cent

/-- Canonical Jordan-A matrix `XuJ0 = E11 + E03`. -/
private def XuJ0 : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Canonical Jordan-A `dim S_3 = 2` partner matrix `XvJ0 = E03 + E32`. -/
private def XvJ0 : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]]

/-- Centralizer matrix for `XuJ0 = E11 + E03` in Jordan type A. -/
private def centG (c d p q : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![1, 0, p, q], ![0, 1, 0, 0], ![0, 0, c, d], ![0, 0, 0, 1]]

/-- Case A (`XuJ0 * Z = 0`) of `mat4_case2b_jordanA_dimS3_two`: produces either a period-2 pair OR `IsOmegaKoszulSpace V`! -/
private lemma mat4_case2b_jordanA_dimS3_two_A (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ_ne : Z ≠ 0) (hz11 : Z 1 1 = 0) (hz32 : Z 3 2 = 0)
    (hXu : XuJ0 ∈ V) (hXv : XvJ0 ∈ V) (hZ : Z ∈ V) (hXuZ0 : XuJ0 * Z = 0) :
    Mat4Goal V := by
  have hXu_ne : XuJ0 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [XuJ0] using congr_fun (congr_fun h0 1) 1)
  have hXu2_eq : XuJ0 * XuJ0 = ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0]
  have hXuXv_eq : XuJ0 * XvJ0 = ![![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0]
  have hXu2_mem : XuJ0 * XuJ0 ∈ prodSubspace V := mul_mem_prodSubspace hXu hXu
  have hXuXv_mem : XuJ0 * XvJ0 ∈ prodSubspace V := mul_mem_prodSubspace hXu hXv
  have hXvZ_mem : XvJ0 * Z ∈ prodSubspace V := mul_mem_prodSubspace hXv hZ
  have hZXu_mem : Z * XuJ0 ∈ prodSubspace V := mul_mem_prodSubspace hZ hXu
  have hZXv_mem : Z * XvJ0 ∈ prodSubspace V := mul_mem_prodSubspace hZ hXv
  have hZZ_mem : Z * Z ∈ prodSubspace V := mul_mem_prodSubspace hZ hZ
  have hli3_of : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M 1 1 = 0 → M 0 2 = 0 → M ≠ 0 →
      LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, M] := fun M h11 h02 hMne => by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_three, hXu2_eq, hXuXv_eq, h11] using congr_fun (congr_fun ha 1) 1
    have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_three, hXu2_eq, hXuXv_eq, h02, ha0] using congr_fun (congr_fun ha 0) 2
    have ha2 : a 2 = 0 := by simp [Fin.sum_univ_three, ha0, ha1] at ha; exact ha.resolve_right hMne
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2
  have hr1 : ∀ j : Fin 4, Z 1 j = 0 := fun j => by
    have hmul := congr_fun (congr_fun hXuZ0 1) j; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul
  have hr3 : ∀ j : Fin 4, Z 3 j = 0 := fun j => by
    have hmul := congr_fun (congr_fun hXuZ0 0) j; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul
  have hr2_ne : ∃ j : Fin 4, Z 2 j ≠ 0 := by
    by_contra h0; push Not at h0
    have hex0 : ∃ j : Fin 4, Z 0 j ≠ 0 := by
      by_contra h0'; push Not at h0'; apply hZ_ne
      ext i j; fin_cases i; exact h0' j; exact hr1 j; exact h0 j; exact hr3 j
    rcases hex0 with ⟨j0, hj0⟩
    exact hNoRk1 Z hZ (rank_one_of_only_row Z 0 j0 (fun i j hi => by
      fin_cases i; exact absurd rfl hi; exact hr1 j; exact h0 j; exact hr3 j) hj0)
  have hXvZ_ne : XvJ0 * Z ≠ 0 := by
    rcases hr2_ne with ⟨j0, hj0⟩
    intro h0; apply hj0; have hmul := congr_fun (congr_fun h0 3) j0; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
  have hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XvJ0 * Z] :=
    hli3_of (XvJ0 * Z) (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XvJ0])
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XvJ0, hr3]) hXvZ_ne
  have hkillA : ∀ P Q : Matrix (Fin 4) (Fin 4) ℂ, P ∈ prodSubspace V → Q ∈ prodSubspace V →
      ∀ i₁ j₁ i₂ j₂ : Fin 4,
      i₁ ≠ 3 → (i₁, j₁) ≠ (0, 2) → (i₁, j₁) ≠ (1, 1) →
      i₂ ≠ 3 → (i₂, j₂) ≠ (0, 2) → (i₂, j₂) ≠ (1, 1) →
      P i₁ j₁ * Q i₂ j₂ - P i₂ j₂ * Q i₁ j₁ = 0 := by
    intro P Q hP hQ i₁ j₁ i₂ j₂ h1r h1a h1b h2r h2a h2b
    obtain ⟨a, b, hab, c0, c1, c2, hcomb⟩ := exists_dep_mod_S3 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XvJ0 * Z) hXu2_mem hXuXv_mem hXvZ_mem hli3 P Q hP hQ
    have hS0 : ∀ i j : Fin 4, i ≠ 3 → (i, j) ≠ (0, 2) → (i, j) ≠ (1, 1) → a * P i j + b * Q i j = 0 := fun i j hr ha hb => by
      have hij := congr_fun (congr_fun hcomb i) j
      have h0 : (c0 • (XuJ0 * XuJ0) + c1 • (XuJ0 * XvJ0) + c2 • (XvJ0 * Z)) i j = 0 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hr | exact absurd rfl ha | exact absurd rfl hb | simp [XuJ0, XvJ0, hr3]
      rw [h0] at hij; simpa using hij
    have e1 := hS0 i₁ j₁ h1r h1a h1b; have e2 := hS0 i₂ j₂ h2r h2a h2b
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha; linear_combination Q i₂ j₂ * e1 - Q i₁ j₁ * e2
    · apply mul_left_cancel₀ hb; linear_combination P i₁ j₁ * e2 - P i₂ j₂ * e1
  by_cases h01_21 : Z 0 1 ≠ 0 ∨ Z 2 1 ≠ 0
  · -- **Case A1 (`(z01, z21) ≠ (0, 0)`)**: `Z * Z = 0`!
    left
    have hZXv_zero : ∀ i j : Fin 4, i ≠ 3 → (i, j) ≠ (0, 2) → (i, j) ≠ (1, 1) → (Z * XvJ0) i j = 0 := fun i j hr ha hb => by
      rcases h01_21 with h01 | h21
      · have h := hkillA (Z * XuJ0) (Z * XvJ0) hZXu_mem hZXv_mem 0 1 i j (by decide) (by decide) (by decide) hr ha hb
        have h1 : (Z * XuJ0) 0 1 = Z 0 1 := by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0]
        have h2 : (Z * XvJ0) 0 1 = 0 := by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [XvJ0]
        rw [h1, h2] at h; simpa [h01] using h
      · have h := hkillA (Z * XuJ0) (Z * XvJ0) hZXu_mem hZXv_mem 2 1 i j (by decide) (by decide) (by decide) hr ha hb
        have h1 : (Z * XuJ0) 2 1 = Z 2 1 := by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0]
        have h2 : (Z * XvJ0) 2 1 = 0 := by simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [XvJ0]
        rw [h1, h2] at h; simpa [h21] using h
    have hz00 : Z 0 0 = 0 := by have hmul := hZXv_zero 0 3 (by decide) (by decide) (by decide); simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
    have hz20 : Z 2 0 = 0 := by have hmul := hZXv_zero 2 3 (by decide) (by decide) (by decide); simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
    have hz23 : Z 2 3 = 0 := by have hmul := hZXv_zero 2 2 (by decide) (by decide) (by decide); simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
    have hz22 : Z 2 2 = 0 := by
      rcases h01_21 with h01 | h21
      · have h := hkillA (Z * XuJ0) (Z * Z) hZXu_mem hZZ_mem 0 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, hr1, hr3, hz20, hz23] at h
        exact h.resolve_left h01
      · have h := hkillA (Z * XuJ0) (Z * Z) hZXu_mem hZZ_mem 2 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, hr1, hr3, hz20, hz23] at h
        exact h.resolve_left h21
    have h02_21 : Z 0 2 * Z 2 1 = 0 := by
      by_cases h21 : Z 2 1 = 0
      · simp [h21]
      · have h := hkillA (Z * Z) (Z * XuJ0) hZZ_mem hZXu_mem 0 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, hr1, hr3, hz00, hz20, hz22, hz23] at h
        simpa [h21] using h
    have hZ2 : Z * Z = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hr1, hr3, hz00, hz20, hz22, hz23, h02_21, Matrix.mul_apply, Fin.sum_univ_four]
    exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hZ2, hZ2⟩
  · push Not at h01_21; rcases h01_21 with ⟨hz01, hz21⟩
    by_cases h00_20 : Z 0 0 = 0 ∧ Z 2 0 = 0
    · -- **Case A2**: `Z * XuJ0 = 0` AND `XuJ0 * Z = 0`!
      left
      have hZXu0 : Z * XuJ0 = 0 := by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
          simp [XuJ0, hr1, hr3, hz01, hz21, h00_20.1, h00_20.2]
      exact ⟨XuJ0, Z, hXu, hZ, hXu_ne, hZ_ne, hXuZ0, hZXu0⟩
    · -- **Case A3**: `(z00, z20) ≠ (0, 0)` ⇒ either `z03 = 0` (`Z^2 = 0`) OR **`IsOmegaKoszulSpace V`**!
      have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XvJ0 * Z, Z * XuJ0] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha3 : a 3 = 0 := by
          by_contra h3; apply h00_20; refine ⟨?_, ?_⟩
          · have h := congr_fun (congr_fun ha 0) 3
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr3] at h
            simpa [h3] using h
          · have h := congr_fun (congr_fun ha 2) 3
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr3] at h
            simpa [h3] using h
        have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by
          simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
        intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
      obtain ⟨c0, c1, c2, c3, hZXv_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XvJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXvZ_mem hZXu_mem hli4 (Z * XvJ0) hZXv_mem
      have hz23 : Z 2 3 = 0 := by
        have h := congr_fun (congr_fun hZXv_eq 2) 2
        have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0, hr3] using hmul
      obtain ⟨d0, d1, d2, d3, hZZ_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XvJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXvZ_mem hZXu_mem hli4 (Z * Z) hZZ_mem
      have he00 : Z 0 0 ^ 2 + Z 0 2 * Z 2 0 = 0 := by
        have h := congr_fun (congr_fun hZZ_eq 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr1, hr3] at h; linear_combination h
      have he20 : Z 2 0 * (Z 0 0 + Z 2 2) = 0 := by
        have h := congr_fun (congr_fun hZZ_eq 2) 0
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr1, hr3] at h; linear_combination h
      have he22 : Z 2 0 * Z 0 2 + Z 2 2 ^ 2 = 0 := by
        have h := congr_fun (congr_fun hZZ_eq 2) 2
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr1, hr3, hz23] at h; linear_combination h
      have hz20 : Z 2 0 ≠ 0 := fun h0 => h00_20 ⟨sq_eq_zero_iff.mp (by rw [h0] at he00; linear_combination he00), h0⟩
      have hz00_eq : Z 0 0 = -Z 2 2 := by
        have h := (mul_eq_zero.mp he20).resolve_left hz20; linear_combination h
      have hz02_eq : Z 0 2 = -(Z 2 2 ^ 2) / Z 2 0 := by
        field_simp [hz20]; linear_combination he22
      by_cases hz03 : Z 0 3 = 0
      · left
        have hZ2 : Z * Z = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [hr1, hr3, hz01, hz21, hz23, hz03, hz00_eq, hz02_eq, Matrix.mul_apply, Fin.sum_univ_four] <;>
            field_simp [hz20] <;> ring
        exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hZ2, hZ2⟩
      · -- **EXACT `IsOmegaKoszulSpace V`** witness: `U₀ = XuJ0, U₁ = XvJ0, U₂ = (Z 0 3)⁻¹ • Z`!!
        right
        let U2 := (Z 0 3)⁻¹ • Z
        have hU2_mem : U2 ∈ V := V.smul_mem _ hZ
        refine ⟨XuJ0, XvJ0, U2, hXu, hXv, hU2_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]; intro a ha
          have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_three, XuJ0, XvJ0, U2, hz11] using congr_fun (congr_fun ha 1) 1
          have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_three, XuJ0, XvJ0, U2, ha0, hz32] using congr_fun (congr_fun ha 3) 2
          have ha2 : a 2 = 0 := by
            have h := congr_fun (congr_fun ha 2) 0
            simp [Fin.sum_univ_three, XuJ0, XvJ0, U2, ha0, ha1] at h
            simpa [hz03, hz20] using h
          intro i; fin_cases i; exact ha0; exact ha1; exact ha2
        · rw [Fintype.linearIndependent_iff]; intro a ha
          have ha0 : a 0 = 0 := by
            have hmul := congr_fun (congr_fun ha 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0, U2, hr1, hr3, hz11] using hmul
          have ha1 : a 1 = 0 := by
            have hmul := congr_fun (congr_fun ha 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0, U2, hr1, hr3, hz32, ha0] using hmul
          have ha2 : a 2 = 0 := by
            have h := congr_fun (congr_fun ha 2) 3
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, U2, hr1, hr3, ha0, ha1] at h
            simpa [hz03, hz20] using h
          have ha3 : a 3 = 0 := by
            have h := congr_fun (congr_fun ha 3) 0
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, U2, hr1, hr3, ha0, ha1, ha2] at h
            simpa [hz03, hz20] using h
          intro i; fin_cases i; exact ha0; exact ha1; exact ha2; exact ha3
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, U2, hr1, hr3]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
            simp [XuJ0, XvJ0, U2, hr1, hr3, hz01, hz21, hz23, inv_mul_cancel₀ hz03]
        · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
            simp [XuJ0, U2, hr1, hr3, hz01, hz21, hz23, hz00_eq, hz02_eq] <;>
            field_simp [hz03, hz20] <;> ring

/-- Case B (`XuJ0 * Z ≠ 0`) of `mat4_case2b_jordanA_dimS3_two`: always yields a period-2 pair! -/
private lemma mat4_case2b_jordanA_dimS3_two_B (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ_ne : Z ≠ 0) (hz11 : Z 1 1 = 0) (hz32 : Z 3 2 = 0)
    (hXu : XuJ0 ∈ V) (hXv : XvJ0 ∈ V) (hZ : Z ∈ V) (hXuZ0 : XuJ0 * Z ≠ 0) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  have hXv_ne : XvJ0 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [XvJ0] using congr_fun (congr_fun h0 3) 2)
  have hXu2_eq : XuJ0 * XuJ0 = ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0]
  have hXuXv_eq : XuJ0 * XvJ0 = ![![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0]
  have hXu2_mem : XuJ0 * XuJ0 ∈ prodSubspace V := mul_mem_prodSubspace hXu hXu
  have hXuXv_mem : XuJ0 * XvJ0 ∈ prodSubspace V := mul_mem_prodSubspace hXu hXv
  have hXuZ_mem : XuJ0 * Z ∈ prodSubspace V := mul_mem_prodSubspace hXu hZ
  have hXvZ_mem : XvJ0 * Z ∈ prodSubspace V := mul_mem_prodSubspace hXv hZ
  have hZXu_mem : Z * XuJ0 ∈ prodSubspace V := mul_mem_prodSubspace hZ hXu
  have hZXv_mem : Z * XvJ0 ∈ prodSubspace V := mul_mem_prodSubspace hZ hXv
  have hZZ_mem : Z * Z ∈ prodSubspace V := mul_mem_prodSubspace hZ hZ
  have hli3_XuZ : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XuJ0 * Z] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h11 : (XuJ0 * Z) 1 1 = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, hz11]
    have h02 : (XuJ0 * Z) 0 2 = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, hz32]
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_three, hXu2_eq, hXuXv_eq, h11] using congr_fun (congr_fun ha 1) 1
    have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_three, hXu2_eq, hXuXv_eq, h02, ha0] using congr_fun (congr_fun ha 0) 2
    have ha2 : a 2 = 0 := by simp [Fin.sum_univ_three, ha0, ha1] at ha; exact ha.resolve_right hXuZ0
    intro i; fin_cases i; exact ha0; exact ha1; exact ha2
  by_cases hXvZ0 : XvJ0 * Z = 0
  · -- **Subcase B1 (`XvJ0 * Z = 0`, i.e., `row 2(Z) = 0 ∧ row 3(Z) = 0`)**!
    have hr2 : ∀ j : Fin 4, Z 2 j = 0 := fun j => by
      have hmul := congr_fun (congr_fun hXvZ0 3) j; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
    have hr3 : ∀ j : Fin 4, Z 3 j = 0 := fun j => by
      have hmul := congr_fun (congr_fun hXvZ0 0) j; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
    by_cases hz10 : Z 1 0 = 0
    · -- **Subcase B1b (`z10 = 0`)**: `z00 = 0`; if `z01 = 0` then `Z^2 = 0`, else `z13 = 0` and `(XvJ0, Z - z03•XuJ0)` annihilate!
      have hz00 : Z 0 0 = 0 := by
        by_contra h00
        obtain ⟨a, b, hab, c0, c1, c2, hcomb⟩ := exists_dep_mod_S3 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) hXu2_mem hXuXv_mem hXuZ_mem hli3_XuZ (Z * XuJ0) (Z * Z) hZXu_mem hZZ_mem
        have h00_eq := congr_fun (congr_fun hcomb 0) 0
        have h03_eq := congr_fun (congr_fun hcomb 0) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h00_eq h03_eq; simp [XuJ0, XvJ0, hr2, hr3, hz10] at h00_eq h03_eq
        have hb0 : b = 0 := h00_eq.resolve_right h00
        have ha0 : a = 0 := by simpa [hb0, h00] using h03_eq
        exact hab.elim (fun h => h ha0) (fun h => h hb0)
      by_cases hz01 : Z 0 1 = 0
      · have hZ2 : Z * Z = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [hr2, hr3, hz10, hz11, hz00, hz01, Matrix.mul_apply, Fin.sum_univ_four]
        exact ⟨Z, Z, hZ, hZ, hZ_ne, hZ_ne, hZ2, hZ2⟩
      · have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XuJ0 * Z, Z * XuJ0] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha3 : a 3 = 0 := by
            have h := congr_fun (congr_fun ha 0) 1
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr3] at h
            simpa [hz01] using h
          have h012 := Fintype.linearIndependent_iff.mp hli3_XuZ ![a 0, a 1, a 2] (by
            simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
          intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
        obtain ⟨c0, c1, c2, c3, hZZ_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXuZ_mem hZXu_mem hli4 (Z * Z) hZZ_mem
        have hz13 : Z 1 3 = 0 := by
          have h := congr_fun (congr_fun hZZ_eq 0) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr2, hr3, hz00] at h
          simpa [hz01] using h
        let W := Z - Z 0 3 • XuJ0
        have hW_mem : W ∈ V := V.sub_mem hZ (V.smul_mem _ hXu)
        have hW_ne : W ≠ 0 := fun h0 => hz01 (by
          have h := congr_fun (congr_fun h0 0) 1
          simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
          simpa [XuJ0] using h)
        refine ⟨XvJ0, W, hXv, hW_mem, hXv_ne, hW_ne, ?_, ?_⟩
        · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0, hr2, hr3]
        · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0, hr2, hr3, hz00, hz10, hz11, hz13]
    · -- **Subcase B1a (`z10 ≠ 0`)**: `Z - Z 0 3 • XuJ0` has only row 1 nonzero ⇒ `rank = 1`, contradicting `hNoRk1`!
      exfalso
      have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XuJ0 * Z, Z * XuJ0] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha2 : a 2 = 0 := by
          have h := congr_fun (congr_fun ha 1) 0
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
          simpa [hz10] using h
        have ha3 : a 3 = 0 := by
          have h := congr_fun (congr_fun ha 1) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, ha2] at h
          simpa [hz10] using h
        have h012 := Fintype.linearIndependent_iff.mp hli3_XuZ ![a 0, a 1, a 2] (by
          simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
        intro i; fin_cases i; exact h012 0; exact h012 1; exact ha2; exact ha3
      obtain ⟨c0, c1, c2, c3, hZXv_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXuZ_mem hZXu_mem hli4 (Z * XvJ0) hZXv_mem
      have hc2 : c2 = 0 := by
        have h := congr_fun (congr_fun hZXv_eq 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
        simpa [hz10] using h
      have hc3 : c3 = 1 := by
        have h := congr_fun (congr_fun hZXv_eq 1) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hc2] at h
        exact mul_right_cancel₀ hz10 (by linear_combination -h)
      have hz01 : Z 0 1 = 0 := by
        have h := congr_fun (congr_fun hZXv_eq 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr3, hc2, hc3] at h; exact h.symm
      obtain ⟨d0, d1, d2, d3, hZZ_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXuZ_mem hZXu_mem hli4 (Z * Z) hZZ_mem
      have hd2 : d2 = Z 0 0 := by
        have h := congr_fun (congr_fun hZZ_eq 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr2, hr3, hz11] at h
        exact mul_right_cancel₀ hz10 (by linear_combination -h)
      have hz00 : Z 0 0 = 0 := by
        have h := congr_fun (congr_fun hZZ_eq 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, XvJ0, hr2, hr3, hz01] using h
      have hz02 : Z 0 2 = 0 := by
        have h := congr_fun (congr_fun hZZ_eq 1) 2
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr2, hr3, hz11, hd2, hz00] at h
        simpa [hz10] using h
      let W := Z - Z 0 3 • XuJ0
      exact hNoRk1 W (V.sub_mem hZ (V.smul_mem _ hXu)) (rank_one_of_only_row W 1 0 (fun i j hi => by
        rw [show W i j = Z i j - Z 0 3 * XuJ0 i j from rfl]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | simp [XuJ0, hr2, hr3, hz00, hz01, hz02])
        (by change Z 1 0 - Z 0 3 * XuJ0 1 0 ≠ 0; simp [XuJ0, hz10]))
  · by_cases hEq : XuJ0 * Z = XvJ0 * Z
    · -- **Subcase B2 (`XuJ0 * Z = XvJ0 * Z ≠ 0`, i.e., `row 1(Z) = 0 ∧ row 2(Z) = 0`)**!
      have hr1 : ∀ j : Fin 4, Z 1 j = 0 := fun j => by
        have hmul := congr_fun (congr_fun hEq 1) j; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0] using hmul
      have hr2 : ∀ j : Fin 4, Z 2 j = 0 := fun j => by
        have hmul := (congr_fun (congr_fun hEq 3) j).symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0] using hmul
      by_cases hz30 : Z 3 0 = 0
      · -- **Subcase B2b (`z30 = 0`)**: `z33 = 0, z31 ≠ 0, z00 = 0 ⇒ (Z - z03 • XvJ0)^2 = 0`!
        have hz33 : Z 3 3 = 0 := by
          by_contra h33
          obtain ⟨a, b, hab, c0, c1, c2, hcomb⟩ := exists_dep_mod_S3 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) hXu2_mem hXuXv_mem hXuZ_mem hli3_XuZ (Z * XvJ0) (Z * Z) hZXv_mem hZZ_mem
          have h32 := congr_fun (congr_fun hcomb 3) 2
          have h33' := congr_fun (congr_fun hcomb 3) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h32 h33'; simp [XuJ0, XvJ0, hr1, hr2, hz30, hz32] at h32 h33'
          have ha0 : a = 0 := h32.resolve_right h33
          have hb0 : b = 0 := by simpa [ha0, h33] using h33'
          exact hab.elim (fun h => h ha0) (fun h => h hb0)
        have hz31 : Z 3 1 ≠ 0 := fun h31 => hXuZ0 (by
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
            simp [XuJ0, hr1, hz30, h31, hz32, hz33])
        have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XuJ0 * Z, Z * XuJ0] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha3 : a 3 = 0 := by
            have h := congr_fun (congr_fun ha 3) 1
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
            simpa [hz31] using h
          have h012 := Fintype.linearIndependent_iff.mp hli3_XuZ ![a 0, a 1, a 2] (by
            simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
          intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
        obtain ⟨c0, c1, c2, c3, hZXv_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXuZ_mem hZXu_mem hli4 (Z * XvJ0) hZXv_mem
        have hc3 : c3 = 0 := by
          have h := congr_fun (congr_fun hZXv_eq 3) 1
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
          simpa [hz31] using h
        have hz00 : Z 0 0 = 0 := by
          have h := congr_fun (congr_fun hZXv_eq 0) 3
          have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0, hc3, hz33] using hmul
        let W := Z - Z 0 3 • XvJ0
        have hW_mem : W ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
        have hW_ne : W ≠ 0 := fun h0 => hz31 (by
          have h := congr_fun (congr_fun h0 3) 1
          simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
          simpa [XvJ0] using h)
        have hW2 : W * W = 0 := by
          ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          fin_cases i <;> fin_cases j <;> simp [XvJ0, hr1, hr2, hz00, hz30, hz32, hz33]
        exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
      · -- **Subcase B2a (`z30 ≠ 0`)**: `Z - Z 0 3 • XvJ0` has only row 3 nonzero ⇒ `rank = 1`, contradicting `hNoRk1`!
        exfalso
        have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XuJ0 * Z, Z * XuJ0] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha3 : a 3 = 0 := by
            have h := congr_fun (congr_fun ha 3) 3
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
            simpa [hz30] using h
          have h012 := Fintype.linearIndependent_iff.mp hli3_XuZ ![a 0, a 1, a 2] (by
            simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
          intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
        obtain ⟨c0, c1, c2, c3, hZXv_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXuZ_mem hZXu_mem hli4 (Z * XvJ0) hZXv_mem
        have hc3 : c3 = 1 := by
          have h := congr_fun (congr_fun hZXv_eq 3) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
          exact mul_right_cancel₀ hz30 (by linear_combination -h)
        have hz31 : Z 3 1 = 0 := by
          have h := congr_fun (congr_fun hZXv_eq 3) 1
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hc3] at h; exact h.symm
        have hz33 : Z 3 3 = 0 := by
          have h := congr_fun (congr_fun hZXv_eq 3) 2
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hc3] at h; exact h
        have hz01 : Z 0 1 = 0 := by
          have h := congr_fun (congr_fun hZXv_eq 0) 1
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hc3, hz31] at h; exact h.symm
        obtain ⟨d0, d1, d2, d3, hZZ_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (Z * XuJ0) hXu2_mem hXuXv_mem hXuZ_mem hZXu_mem hli4 (Z * Z) hZZ_mem
        have hz00 : Z 0 0 = 0 := by
          have h := congr_fun (congr_fun hZZ_eq 3) 0
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr1, hr2, hz31, hz32, hz33] at h
          simpa [hz30] using h
        have hz02 : Z 0 2 = 0 := by
          have h := congr_fun (congr_fun hZZ_eq 3) 2
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0, hr1, hr2, hz31, hz32, hz33] at h
          simpa [hz30] using h
        let W := Z - Z 0 3 • XvJ0
        exact hNoRk1 W (V.sub_mem hZ (V.smul_mem _ hXv)) (rank_one_of_only_row W 3 0 (fun i j hi => by
          rw [show W i j = Z i j - Z 0 3 * XvJ0 i j from rfl]
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | simp [XvJ0, hr1, hr2, hz00, hz01, hz02])
          (by change Z 3 0 - Z 0 3 * XvJ0 3 0 ≠ 0; simp [XvJ0, hz30]))
    · -- **Subcase B3 (`XuJ0 * Z, XvJ0 * Z` lin indep mod `S_3`)**: impossible because `row 2 = 0` kills `row 2(Z)` and `row 3(Z)`!
      exfalso
      have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * XvJ0, XuJ0 * Z, XvJ0 * Z] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha0 : a 0 = 0 := by
          have hmul := congr_fun (congr_fun ha 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0, hz11] using hmul
        have ha1 : a 1 = 0 := by
          have hmul := congr_fun (congr_fun ha 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, XvJ0, hz32, ha0] using hmul
        have h23 : a 2 • (XuJ0 * Z) + a 3 • (XvJ0 * Z) = 0 := by simpa [Fin.sum_univ_four, ha0, ha1] using ha
        have ha2 : a 2 = 0 := by
          by_contra h2
          have hr1_0 : ∀ j : Fin 4, Z 1 j = 0 := fun j => by
            have h := congr_fun (congr_fun h23 1) j
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
            simpa [h2] using h
          by_cases h3 : a 3 = 0
          · apply hXuZ0; rw [h3, zero_smul, add_zero] at h23; exact (smul_eq_zero.mp h23).resolve_left h2
          · have hr2_0 : ∀ j : Fin 4, Z 2 j = 0 := fun j => by
              have h := congr_fun (congr_fun h23 3) j
              simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, XvJ0] at h
              simpa [h3] using h
            exact hEq (by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, XvJ0, hr1_0, hr2_0])
        have ha3 : a 3 = 0 := by
          simp [ha2] at h23; exact h23.resolve_right hXvZ0
        intro i; fin_cases i; exact ha0; exact ha1; exact ha2; exact ha3
      have hrow2_0 : ∀ P ∈ prodSubspace V, ∀ j : Fin 4, P 2 j = 0 := fun P hP j => by
        obtain ⟨c0, c1, c2, c3, rfl⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (XvJ0 * Z) hXu2_mem hXuXv_mem hXuZ_mem hXvZ_mem hli4 P hP
        simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, XvJ0]
      have hz20 : Z 2 0 = 0 := by have hmul := hrow2_0 (Z * XuJ0) hZXu_mem 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul
      have hz21 : Z 2 1 = 0 := by have hmul := hrow2_0 (Z * XuJ0) hZXu_mem 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul
      have hz23 : Z 2 3 = 0 := by have hmul := hrow2_0 (Z * XvJ0) hZXv_mem 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XvJ0] using hmul
      have hz22 : Z 2 2 = 0 := by
        have h := hrow2_0 (Z * Z) hZZ_mem 2
        simpa [hz20, hz21, hz23, Matrix.mul_apply, Fin.sum_univ_four] using h
      have hrow3_0 : ∀ P ∈ prodSubspace V, ∀ j : Fin 4, P 3 j = 0 := fun P hP j => by
        obtain ⟨c0, c1, c2, c3, rfl⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * XvJ0) (XuJ0 * Z) (XvJ0 * Z) hXu2_mem hXuXv_mem hXuZ_mem hXvZ_mem hli4 P hP
        simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        fin_cases j <;> simp [XuJ0, XvJ0, hz20, hz21, hz22, hz23]
      have hz30 : Z 3 0 = 0 := by have hmul := hrow3_0 (Z * XuJ0) hZXu_mem 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul
      have hz31 : Z 3 1 = 0 := by have hmul := hrow3_0 (Z * XuJ0) hZXu_mem 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul
      have hz33 : Z 3 3 = 0 := by
        have h := hrow3_0 (Z * Z) hZZ_mem 3
        simpa [hz30, hz31, hz32, Matrix.mul_apply, Fin.sum_univ_four] using h
      exact hXvZ0 (by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
        simp [XvJ0, hz20, hz21, hz22, hz23, hz30, hz31, hz32, hz33])

/-- **Case IIb Jordan type A, `dim S_3 = 2`**: `Xu = E11 + E03`, `Xv = E03 + E32`, `Z` with `Z 1 1 = Z 3 2 = 0`.
    THIS IS THE UNIQUE BRANCH PRODUCING THE `ω`-KOSZUL ORBIT `IsOmegaKoszulSpace V`! -/
private lemma mat4_case2b_jordanA_dimS3_two (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ_ne : Z ≠ 0) (hz11 : Z 1 1 = 0) (hz32 : Z 3 2 = 0)
    (hXu : XuJ0 ∈ V) (hXv : XvJ0 ∈ V) (hZ : Z ∈ V) :
    Mat4Goal V := by
  by_cases hXuZ0 : XuJ0 * Z = 0
  · exact mat4_case2b_jordanA_dimS3_two_A V hvv hNoRk1 Z hZ_ne hz11 hz32 hXu hXv hZ hXuZ0
  · exact Or.inl (mat4_case2b_jordanA_dimS3_two_B V hvv hNoRk1 Z hZ_ne hz11 hz32 hXu hXv hZ hXuZ0)

/-- Orbit index for `Dv` in Case IIb Jordan type A (`Xu = E11 + E03`):
    `0 ↦ E22`, `1 ↦ E33`, `2 ↦ E33 + E32`, `3 ↦ E23`, `4 ↦ E32`. -/
private def orbitDv (o : Fin 5) : Matrix (Fin 2) (Fin 2) ℂ :=
  match o with
  | 0 => ![![1, 0], ![0, 0]]
  | 1 => ![![0, 0], ![0, 1]]
  | 2 => ![![0, 0], ![1, 1]]
  | 3 => ![![0, 1], ![0, 0]]
  | 4 => ![![0, 0], ![1, 0]]

private def orbitXv (o : Fin 5) (b02 b03 b12 b13 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  blk22 0 ![![b02, b03], ![b12, b13]] 0 (orbitDv o)

/-- Canonical zero entry in row 0 of `Bv` for each orbit `o : Fin 5` (`b02 = 0` for `0, 2, 4`; `b03 = 0` for `1, 3`). -/
private def OrbitB0Zero (o : Fin 5) (b02 b03 : ℂ) : Prop :=
  match o with
  | 0 => b02 = 0
  | 1 => b03 = 0
  | 2 => b02 = 0
  | 3 => b03 = 0
  | 4 => b02 = 0

/-- Helper: every matrix in `S_3 = span{XuJ0^2, XuJ0*Xv, Xv^2}` (for `XuJ0 = E11 + E03, Xv = orbitXv o ...`)
    has `col 0 = 0`, `(0,1) = (2,1) = (3,1) = 0`, and `(2,3) = 0`! -/
private lemma orbitS3_zeros (o : Fin 5) (b02 b03 b12 b13 α β γ : ℂ) :
    let Xv := orbitXv o b02 b03 b12 b13
    let M := α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv)
    (∀ i : Fin 4, M i 0 = 0) ∧ M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧ M 2 3 = 0 := by
  intro Xv M
  fin_cases o <;>
    refine ⟨fun i => by simp [M, Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> simp [XuJ0, Xv, orbitXv, orbitDv, blk22],
      by simp [M, Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, Xv, orbitXv, orbitDv, blk22],
      by simp [M, Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, Xv, orbitXv, orbitDv, blk22],
      by simp [M, Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, Xv, orbitXv, orbitDv, blk22],
      by simp [M, Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, Xv, orbitXv, orbitDv, blk22]⟩

/-- Helper for `mat4_case2b_dimS3_3_case1`, **Orbit 3 (`E23`, `b03 = 0`)**. -/
private lemma mat4_case2b_dimS3_3_case1_o3 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (b02 b03 b12 b13 : ℂ) (hb0 : b03 = 0)
    (hXu : XuJ0 ∈ V) (hXv : orbitXv 3 b02 b03 b12 b13 ∈ V)
    (hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * orbitXv 3 b02 b03 b12 b13,
      orbitXv 3 b02 b03 b12 b13 * orbitXv 3 b02 b03 b12 b13])
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V)
    (hz01 : Z 0 1 = 0) (hz11 : Z 1 1 = 0) (hz20 : Z 2 0 = 0) (hz21 : Z 2 1 = 0) (hz31 : Z 3 1 = 0)
    (h10_30 : Z 1 0 ≠ 0 ∨ Z 3 0 ≠ 0)
    (hcol0_in_S3 : ∀ P ∈ prodSubspace V, P 0 0 = 0 → P 1 0 = 0 →
      ∃ α β γ : ℂ, P = α • (XuJ0 * XuJ0) + β • (XuJ0 * orbitXv 3 b02 b03 b12 b13) +
        γ • (orbitXv 3 b02 b03 b12 b13 * orbitXv 3 b02 b03 b12 b13))
    (αu βu γu : ℂ)
    (hZXu : Z * XuJ0 = αu • (XuJ0 * XuJ0) + βu • (XuJ0 * orbitXv 3 b02 b03 b12 b13) +
      γu • (orbitXv 3 b02 b03 b12 b13 * orbitXv 3 b02 b03 b12 b13)) : False := by
  let Xv := orbitXv 3 b02 b03 b12 b13
  have hz30 : Z 3 0 = 0 := by
    have h := congr_fun (congr_fun hZXu 3) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  have hz10 : Z 1 0 ≠ 0 := h10_30.resolve_right (not_not.mpr hz30)
  let Z' := Z - Z 2 3 • Xv
  have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
  have hZ'_00 : Z' 0 0 = Z 0 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
  have hZ'_01 : Z' 0 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz01]
  have hZ'_10 : Z' 1 0 = Z 1 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
  have hZ'_11 : Z' 1 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz11]
  have hZ'_20 : Z' 2 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz20]
  have hZ'_21 : Z' 2 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz21]
  have hZ'_23 : Z' 2 3 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
  have hZ'_30 : Z' 3 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz30]
  have hZ'_31 : Z' 3 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz31]
  obtain ⟨α1, β1, γ1, hXvZ'⟩ := hcol0_in_S3 (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22, hZ'_20, hZ'_30])
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22, hZ'_20, hZ'_30])
  have hz'32 : Z' 3 2 = 0 := by
    have h := congr_fun (congr_fun hXvZ' 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  have hz'33 : Z' 3 3 = 0 := by
    have h := congr_fun (congr_fun hXvZ' 2) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  obtain ⟨α2, β2, γ2, hZ'Xv⟩ := hcol0_in_S3 (Z' * Xv) (mul_mem_prodSubspace hZ'_mem hXv)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
  have hz'22 : Z' 2 2 = 0 := by
    have h := congr_fun (congr_fun hZ'Xv 2) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hZ'_21, blk22] using h
  have hb02_z00 : Z 0 0 * b02 = 0 := by
    have h := congr_fun (congr_fun hZ'Xv 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hZ'_00, hZ'_01, blk22] using h
  by_cases hb12 : b12 = 0
  · have hb02_ne : b02 ≠ 0 := fun h0 => by
      have hXv2_0 : orbitXv 3 b02 b03 b12 b13 * orbitXv 3 b02 b03 b12 b13 = 0 := by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
          simp [orbitXv, orbitDv, hb0, hb12, h0, blk22]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (Fintype.linearIndependent_iff.mp hli3 ![0, 0, 1] (by simp [Fin.sum_univ_three, hXv2_0]) 2)
    have h := congr_fun (congr_fun hZ'Xv 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, hZ'_10, hZ'_11, blk22] at h
    exact h.elim hz10 hb02_ne
  · have hβu : βu = 0 := by
      have h := congr_fun (congr_fun hZXu 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, blk22] at h
      simpa [hb12] using h
    have hγu : γu ≠ 0 := by
      have h := congr_fun (congr_fun hZXu 1) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hβu, blk22] at h
      exact fun h0 => hz10 (by rw [h, h0, zero_mul])
    have hz00_eq : Z 0 0 = γu * b02 := by
      have h := congr_fun (congr_fun hZXu 0) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hβu, blk22] using h
    have hb02 : b02 = 0 := by
      rw [hz00_eq] at hb02_z00; simpa [hγu] using hb02_z00
    have hz00 : Z 0 0 = 0 := by rw [hz00_eq, hb02, mul_zero]
    have hz'02 : Z' 0 2 = 0 := by
      have h := congr_fun (congr_fun hZ'Xv 0) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb02, hZ'_01, blk22] using h
    let W := Z' - Z' 0 3 • XuJ0
    exact hNoRk1 W (V.sub_mem hZ'_mem (V.smul_mem _ hXu)) (rank_one_of_only_row W 1 0 (fun i j hi => by
      rw [show W i j = Z' i j - Z' 0 3 * XuJ0 i j from rfl]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hi | simp [XuJ0, hZ'_00, hz00, hZ'_01, hz'02, hZ'_20, hZ'_21, hz'22, hZ'_23, hZ'_30, hZ'_31, hz'32, hz'33])
      (by change Z' 1 0 - Z' 0 3 * XuJ0 1 0 ≠ 0; simp [XuJ0, hZ'_10, hz10]))

/-- Helper for `mat4_case2b_dimS3_3_case1`, **Orbit 4 (`E32`, `b02 = 0`)**. -/
private lemma mat4_case2b_dimS3_3_case1_o4 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (b02 b03 b12 b13 : ℂ) (hb0 : b02 = 0)
    (hXu : XuJ0 ∈ V) (hXv : orbitXv 4 b02 b03 b12 b13 ∈ V)
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V)
    (hz01 : Z 0 1 = 0) (hz11 : Z 1 1 = 0) (hz20 : Z 2 0 = 0) (hz21 : Z 2 1 = 0) (hz31 : Z 3 1 = 0)
    (h10_30 : Z 1 0 ≠ 0 ∨ Z 3 0 ≠ 0)
    (hcol0_in_S3 : ∀ P ∈ prodSubspace V, P 0 0 = 0 → P 1 0 = 0 →
      ∃ α β γ : ℂ, P = α • (XuJ0 * XuJ0) + β • (XuJ0 * orbitXv 4 b02 b03 b12 b13) +
        γ • (orbitXv 4 b02 b03 b12 b13 * orbitXv 4 b02 b03 b12 b13))
    (αu βu γu : ℂ)
    (hZXu : Z * XuJ0 = αu • (XuJ0 * XuJ0) + βu • (XuJ0 * orbitXv 4 b02 b03 b12 b13) +
      γu • (orbitXv 4 b02 b03 b12 b13 * orbitXv 4 b02 b03 b12 b13)) : False := by
  let Xv := orbitXv 4 b02 b03 b12 b13
  have hz30 : Z 3 0 = 0 := by
    have h := congr_fun (congr_fun hZXu 3) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  have hz00 : Z 0 0 = 0 := by
    have h := congr_fun (congr_fun hZXu 0) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  have hz10 : Z 1 0 ≠ 0 := h10_30.resolve_right (not_not.mpr hz30)
  have h13_eq : Z 1 0 = βu * b13 := by
    have h := congr_fun (congr_fun hZXu 1) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  have hβu : βu ≠ 0 := fun h0 => hz10 (by rw [h13_eq, h0, zero_mul])
  have hb13_rel : b13 = b03 * b12 := by
    have e02 := congr_fun (congr_fun hZXu 0) 2
    have e12 := congr_fun (congr_fun hZXu 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at e02 e12; simp [XuJ0, orbitXv, orbitDv, hb0, blk22] at e02 e12
    have h1 : βu * (b13 - b03 * b12) = 0 := by linear_combination -b13 * e02 + b03 * e12
    have h2 := (mul_eq_zero.mp h1).resolve_left hβu
    linear_combination h2
  let Z' := Z - Z 3 2 • Xv
  have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
  have hZ'_00 : Z' 0 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz00]
  have hZ'_01 : Z' 0 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz01]
  have hZ'_10 : Z' 1 0 = Z 1 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
  have hZ'_11 : Z' 1 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz11]
  have hZ'_20 : Z' 2 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz20]
  have hZ'_21 : Z' 2 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz21]
  have hZ'_30 : Z' 3 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz30]
  have hZ'_31 : Z' 3 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz31]
  have hZ'_32 : Z' 3 2 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
  obtain ⟨α1, β1, γ1, hXvZ'⟩ := hcol0_in_S3 (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22, hZ'_20, hZ'_30])
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22, hZ'_20, hZ'_30])
  have hz'22 : Z' 2 2 = 0 := by
    have h := congr_fun (congr_fun hXvZ' 3) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  have hz'23 : Z' 2 3 = 0 := by
    have h := congr_fun (congr_fun hXvZ' 3) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using h
  obtain ⟨α2, β2, γ2, hZ'Xv⟩ := hcol0_in_S3 (Z' * Xv) (mul_mem_prodSubspace hZ'_mem hXv)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
  have hz'33 : Z' 3 3 = 0 := by
    have h := congr_fun (congr_fun hZ'Xv 3) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hZ'_31, blk22] using h
  obtain ⟨α3, β3, γ3, hZ'2⟩ := hcol0_in_S3 (Z' * Z') (mul_mem_prodSubspace hZ'_mem hZ'_mem)
    (by simp [hZ'_00, hZ'_01, hZ'_20, hZ'_30, Matrix.mul_apply, Fin.sum_univ_four])
    (by simp [hZ'_00, hZ'_11, hZ'_20, hZ'_30, Matrix.mul_apply, Fin.sum_univ_four])
  have hz'02 : Z' 0 2 = 0 := by
    have e02 := congr_fun (congr_fun hZ'2 0) 2
    have e12 := congr_fun (congr_fun hZ'2 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at e02 e12
    simp [XuJ0, orbitXv, orbitDv, hb0, hZ'_00, hZ'_01, hZ'_10, hZ'_11, hz'22, hZ'_32, blk22] at e02 e12
    rw [hb13_rel] at e12
    have h1 : Z 1 0 * Z' 0 2 = 0 := by linear_combination e12 - b12 * e02
    exact (mul_eq_zero.mp h1).resolve_left hz10
  let W := Z' - Z' 0 3 • XuJ0
  exact hNoRk1 W (V.sub_mem hZ'_mem (V.smul_mem _ hXu)) (rank_one_of_only_row W 1 0 (fun i j hi => by
    rw [show W i j = Z' i j - Z' 0 3 * XuJ0 i j from rfl]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hi | simp [XuJ0, hZ'_00, hZ'_01, hz'02, hZ'_20, hZ'_21, hz'22, hz'23, hZ'_30, hZ'_31, hZ'_32, hz'33])
    (by change Z' 1 0 - Z' 0 3 * XuJ0 1 0 ≠ 0; simp [XuJ0, hZ'_10, hz10]))

/-- Helper for Case IIb Jordan type A, `dim S_3 = 3`, **Case 1** (`Z 1 0 ≠ 0 ∨ Z 3 0 ≠ 0`): impossible under `hNoRk1`! -/
private lemma mat4_case2b_dimS3_3_case1 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (o : Fin 5) (b02 b03 b12 b13 : ℂ) (hb0 : OrbitB0Zero o b02 b03)
    (hXu : XuJ0 ∈ V)
    (hXv : orbitXv o b02 b03 b12 b13 ∈ V)
    (hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * orbitXv o b02 b03 b12 b13,
      orbitXv o b02 b03 b12 b13 * orbitXv o b02 b03 b12 b13])
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V) (hz11 : Z 1 1 = 0)
    (h10_30 : Z 1 0 ≠ 0 ∨ Z 3 0 ≠ 0) : False := by
  let Xv := orbitXv o b02 b03 b12 b13
  have hXu2_m := mul_mem_prodSubspace hXu hXu
  have hXuXv_m := mul_mem_prodSubspace hXu hXv
  have hXv2_m := mul_mem_prodSubspace hXv hXv
  have hXuZ_m := mul_mem_prodSubspace hXu hZ
  have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, Xv * Xv, XuJ0 * Z] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha3 : a 3 = 0 := by
      by_contra h3
      have h00 := congr_fun (congr_fun ha 0) 0
      have h10 := congr_fun (congr_fun ha 1) 0
      have hS := orbitS3_zeros o b02 b03 b12 b13 (a 0) (a 1) (a 2)
      have hS0 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 0 0 = 0 := hS.1 0
      have hS1 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 1 0 = 0 := hS.1 1
      have hz30' : a 3 * Z 3 0 = 0 := by
        have h1 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 0 0 + a 3 * (XuJ0 * Z) 0 0 = 0 := by
          simpa [Fin.sum_univ_four, add_assoc] using h00
        rw [hS0, zero_add] at h1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h1; simpa [XuJ0] using h1
      have hz10' : a 3 * Z 1 0 = 0 := by
        have h1 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 1 0 + a 3 * (XuJ0 * Z) 1 0 = 0 := by
          simpa [Fin.sum_univ_four, add_assoc] using h10
        rw [hS1, zero_add] at h1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h1; simpa [XuJ0] using h1
      exact h10_30.elim (fun h => h ((mul_eq_zero.mp hz10').resolve_left h3))
        (fun h => h ((mul_eq_zero.mp hz30').resolve_left h3))
    have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by
      simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
    intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
  -- Helper: any `P ∈ prodSubspace V` with `P 0 0 = 0 ∧ P 1 0 = 0` actually lies in `S_3`!
  have hcol0_in_S3 : ∀ P ∈ prodSubspace V, P 0 0 = 0 → P 1 0 = 0 →
      ∃ α β γ : ℂ, P = α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv) := by
    intro P hP h00 h10
    obtain ⟨α, β, γ, δ, hPeq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (XuJ0 * Z) hXu2_m hXuXv_m hXv2_m hXuZ_m hli4 P hP
    have hδ : δ = 0 := by
      by_contra hδ
      have hS := orbitS3_zeros o b02 b03 b12 b13 α β γ
      have e0 := congr_fun (congr_fun hPeq 0) 0
      have e1 := congr_fun (congr_fun hPeq 1) 0
      rw [h00] at e0; rw [h10] at e1
      have e0' : (α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv)) 0 0 + δ * (XuJ0 * Z) 0 0 = 0 := by
        simpa [add_assoc] using e0.symm
      have e1' : (α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv)) 1 0 + δ * (XuJ0 * Z) 1 0 = 0 := by
        simpa [add_assoc] using e1.symm
      rw [hS.1 0, zero_add] at e0'; rw [hS.1 1, zero_add] at e1'
      simp [Matrix.mul_apply, Fin.sum_univ_four] at e0' e1'; simp [XuJ0] at e0' e1'
      exact h10_30.elim (fun h => h (e1'.resolve_left hδ))
        (fun h => h (e0'.resolve_left hδ))
    exact ⟨α, β, γ, by simpa [hδ] using hPeq⟩
  -- `Z * XuJ0` has `col 0 = 0` ⇒ `Z * XuJ0 ∈ S_3` ⇒ `z01 = z21 = z31 = z20 = 0`!
  obtain ⟨αu, βu, γu, hZXu⟩ := hcol0_in_S3 (Z * XuJ0) (mul_mem_prodSubspace hZ hXu)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0]) (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0])
  have hSu := orbitS3_zeros o b02 b03 b12 b13 αu βu γu
  have hz01 : Z 0 1 = 0 := by
    have h := congr_fun (congr_fun hZXu 0) 1; rw [hSu.2.1] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0] using h
  have hz21 : Z 2 1 = 0 := by
    have h := congr_fun (congr_fun hZXu 2) 1; rw [hSu.2.2.1] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0] using h
  have hz31 : Z 3 1 = 0 := by
    have h := congr_fun (congr_fun hZXu 3) 1; rw [hSu.2.2.2.1] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0] using h
  have hz20 : Z 2 0 = 0 := by
    have h := congr_fun (congr_fun hZXu 2) 3; rw [hSu.2.2.2.2] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0] using h
  -- Now dispatch across the 5 orbits `o : Fin 5`!
  fin_cases o
  · -- **Orbit 0 (`E22`, `b02 = 0`)**:
    change b02 = 0 at hb0
    have hγu : γu = 0 := by
      have h := congr_fun (congr_fun hZXu 2) 2
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
    have hz00 : Z 0 0 = 0 := by
      have h := congr_fun (congr_fun hZXu 0) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
    have hz30 : Z 3 0 = 0 := by
      have h := congr_fun (congr_fun hZXu 3) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
    have hz10 : Z 1 0 ≠ 0 := h10_30.resolve_right (not_not.mpr hz30)
    have h13_eq : Z 1 0 = βu * b13 := by
      have h := congr_fun (congr_fun hZXu 1) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
    have hβu : βu ≠ 0 := fun h0 => hz10 (by rw [h13_eq, h0, zero_mul])
    have hb13 : b13 ≠ 0 := fun h0 => hz10 (by rw [h13_eq, h0, mul_zero])
    have hb12 : b12 = 0 := by
      have h := congr_fun (congr_fun hZXu 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] at h
      simpa [hβu] using h
    -- Shift `Z' := Z - Z 2 2 • Xv` so `Z' 2 2 = 0`!
    let Z' := Z - Z 2 2 • Xv
    have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
    have hZ'_00 : Z' 0 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz00]
    have hZ'_01 : Z' 0 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz01]
    have hZ'_10 : Z' 1 0 = Z 1 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
    have hZ'_11 : Z' 1 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz11]
    have hZ'_20 : Z' 2 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz20]
    have hZ'_21 : Z' 2 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz21]
    have hZ'_22 : Z' 2 2 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
    have hZ'_30 : Z' 3 0 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz30]
    have hZ'_31 : Z' 3 1 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22, hz31]
    obtain ⟨α1, β1, γ1, hXvZ'⟩ := hcol0_in_S3 (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22, hZ'_20, hZ'_30])
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, hb12, blk22, hZ'_20, hZ'_30])
    have hz'32 : Z' 3 2 = 0 := by
      have h := congr_fun (congr_fun hXvZ' 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, blk22] at h
      simpa [hb13] using h
    have hz'23 : Z' 2 3 = 0 := by
      have h := congr_fun (congr_fun hXvZ' 2) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, blk22] using hmul
    obtain ⟨α2, β2, γ2, hZ'Xv⟩ := hcol0_in_S3 (Z' * Xv) (mul_mem_prodSubspace hZ'_mem hXv)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
    have hz'02 : Z' 0 2 = 0 := by
      have h := congr_fun (congr_fun hZ'Xv 0) 2
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, hZ'_01, blk22] using hmul
    have hz'12 : Z' 1 2 = 0 := by
      have h := congr_fun (congr_fun hZ'Xv 1) 2
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, hZ'_11, blk22] using hmul
    obtain ⟨α3, β3, γ3, δ3, hZ'2⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (XuJ0 * Z) hXu2_m hXuXv_m hXv2_m hXuZ_m hli4 (Z' * Z') (mul_mem_prodSubspace hZ'_mem hZ'_mem)
    have hz'33 : Z' 3 3 = 0 := by
      have h := congr_fun (congr_fun hZ'2 3) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, blk22, hZ'_30, hZ'_31, hz'32] using h
    let W := Z' - Z' 0 3 • XuJ0
    exact hNoRk1 W (V.sub_mem hZ'_mem (V.smul_mem _ hXu)) (rank_one_of_only_row W 1 0 (fun i j hi => by
      rw [show W i j = Z' i j - Z' 0 3 * XuJ0 i j from rfl]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hi | simp [XuJ0, hZ'_00, hZ'_01, hz'02, hZ'_20, hZ'_21, hZ'_22, hz'23, hZ'_30, hZ'_31, hz'32, hz'33])
      (by change Z' 1 0 - Z' 0 3 * XuJ0 1 0 ≠ 0; simp [XuJ0, hZ'_10, hz10]))
  · -- **Orbit 1 (`E33`, `b03 = 0`)**:
    change b03 = 0 at hb0
    obtain ⟨α1, β1, γ1, δ1, hXvZ⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (XuJ0 * Z) hXu2_m hXuXv_m hXv2_m hXuZ_m hli4 (Xv * Z) (mul_mem_prodSubspace hXv hZ)
    have hz30 : Z 3 0 = 0 := by
      have h := congr_fun (congr_fun hXvZ 3) 0
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
    have hz10 : Z 1 0 ≠ 0 := h10_30.resolve_right (not_not.mpr hz30)
    have hγu : γu = 0 := by
      have h := congr_fun (congr_fun hZXu 3) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hz30, blk22] using hmul
    have h13_eq : Z 1 0 = βu * b13 := by
      have h := congr_fun (congr_fun hZXu 1) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
    have hβu : βu ≠ 0 := fun h0 => hz10 (by rw [h13_eq, h0, zero_mul])
    have hb12 : b12 = 0 := by
      have h := congr_fun (congr_fun hZXu 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] at h
      simpa [hβu] using h
    obtain ⟨α2, β2, γ2, hZXv⟩ := hcol0_in_S3 (Z * Xv) (mul_mem_prodSubspace hZ hXv)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
    have hb02 : b02 = 0 := by
      have h := congr_fun (congr_fun hZXv 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, hz11, blk22] at h
      simpa [hz10] using h
    exact hNoRk1 Xv hXv (rank_one_of_only_col Xv 3 3 (fun i j hj => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | simp [Xv, orbitXv, orbitDv, hb0, hb12, hb02, blk22])
      (by simp [Xv, orbitXv, orbitDv, blk22]))
  · -- **Orbit 2 (`E33 + E32`, `b02 = 0`)**: `γu = 0, βu = 0 ⇒ z10 = z30 = 0`, immediate contradiction!
    change b02 = 0 at hb0
    have hγu : γu = 0 := by
      have h := congr_fun (congr_fun hZXu 3) 2
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
    have hβu : βu = 0 := by
      have h := congr_fun (congr_fun hZXu 0) 2
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
    have hz10 : Z 1 0 = 0 := by
      have h := congr_fun (congr_fun hZXu 1) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, hβu, blk22] using hmul
    have hz30 : Z 3 0 = 0 := by
      have h := congr_fun (congr_fun hZXu 3) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, hβu, blk22] using hmul
    exact h10_30.elim (fun h => h hz10) (fun h => h hz30)
  · exact mat4_case2b_dimS3_3_case1_o3 V hNoRk1 b02 b03 b12 b13 hb0 hXu hXv hli3 Z hZ hz01 hz11 hz20 hz21 hz31 h10_30 hcol0_in_S3 αu βu γu hZXu
  · exact mat4_case2b_dimS3_3_case1_o4 V hNoRk1 b02 b03 b12 b13 hb0 hXu hXv Z hZ hz01 hz11 hz20 hz21 hz31 h10_30 hcol0_in_S3 αu βu γu hZXu

/-- Orbit dispatch helper for `mat4_case2b_dimS3_3_2Aiia` when `Z' 0 1 ≠ 0`. -/
private lemma mat4_case2b_dimS3_3_2Aiia_orbits (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (o : Fin 5) (b02 b03 b12 b13 lam : ℂ) (hb0 : OrbitB0Zero o b02 b03)
    (hXv : orbitXv o b02 b03 b12 b13 ∈ V)
    (Z Z' : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V)
    (hZ'_eq : Z' = Z - lam • orbitXv o b02 b03 b12 b13)
    (hliV : LinearIndependent ℂ ![XuJ0, orbitXv o b02 b03 b12 b13, Z])
    (hZ'_c0 : ∀ i : Fin 4, Z' i 0 = 0)
    (hZ'_11 : Z' 1 1 = 0)
    (hZ'_r2 : ∀ j : Fin 4, Z' 2 j = 0)
    (hZ'_r3 : ∀ j : Fin 4, Z' 3 j = 0)
    (hz01 : Z' 0 1 ≠ 0)
    (α1 β1 γ1 δ1 α2 β2 γ2 δ2 : ℂ)
    (hXuZ' : XuJ0 * Z' =
      α1 • (XuJ0 * XuJ0) + β1 • (XuJ0 * orbitXv o b02 b03 b12 b13) +
      γ1 • (orbitXv o b02 b03 b12 b13 * orbitXv o b02 b03 b12 b13) +
      δ1 • (Z' * XuJ0))
    (hZ'2_eq : Z' * Z' =
      α2 • (XuJ0 * XuJ0) + β2 • (XuJ0 * orbitXv o b02 b03 b12 b13) +
      γ2 • (orbitXv o b02 b03 b12 b13 * orbitXv o b02 b03 b12 b13) +
      δ2 • (Z' * XuJ0)) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xv := orbitXv o b02 b03 b12 b13
  have hZ'_mem : Z' ∈ V := hZ'_eq ▸ V.sub_mem hZ (V.smul_mem _ hXv)
  have hZ'_ne : Z' ≠ 0 := fun h0 => hz01 (by rw [h0]; rfl)
  have hZ'sq_of : Z' 1 2 = 0 → Z' 1 3 = 0 →
      ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := fun h12 h13 =>
    ⟨Z', Z', hZ'_mem, hZ'_mem, hZ'_ne, hZ'_ne,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [hZ'_c0, hZ'_11, h12, h13, hZ'_r2, hZ'_r3, Matrix.mul_apply, Fin.sum_univ_four],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [hZ'_c0, hZ'_11, h12, h13, hZ'_r2, hZ'_r3, Matrix.mul_apply, Fin.sum_univ_four]⟩
  fin_cases o
  · -- Orbit 0 (`E22`, `b02 = 0`): `γ2 = 0 ⇒ row 0(Z'^2) = 0 ⇒ z12 = z13 = 0`!
    change b02 = 0 at hb0
    have hγ2 : γ2 = 0 := by
      have h := congr_fun (congr_fun hZ'2_eq 2) 2
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_r2, hZ'_r3] using hmul
    have hz12 : Z' 1 2 = 0 := by
      have h := congr_fun (congr_fun hZ'2_eq 0) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hγ2, blk22, hZ'_c0, hZ'_r2, hZ'_r3] at h
      simpa [hz01] using h
    have hz13 : Z' 1 3 = 0 := by
      have h := congr_fun (congr_fun hZ'2_eq 0) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hγ2, blk22, hZ'_c0, hZ'_r2, hZ'_r3] at h
      simpa [hz01] using h
    exact hZ'sq_of hz12 hz13
  · -- Orbit 1 (`E33`, `b03 = 0`): `γ1 = 0, β1 = 0 ⇒ z12 = z13 = 0`!
    change b03 = 0 at hb0
    have hγ1 : γ1 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 3) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_r2, hZ'_r3] using hmul
    have hβ1 : β1 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 0) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, hγ1, blk22, hZ'_c0, hZ'_r3] using hmul
    have hz12 : Z' 1 2 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 1) 2
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, hγ1, hβ1, blk22] using hmul
    have hz13 : Z' 1 3 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 1) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, hγ1, hβ1, blk22, hZ'_c0] using hmul
    exact hZ'sq_of hz12 hz13
  · -- Orbit 2 (`E33+E32`, `b02 = 0`): `γ1 = 0, β1 = 0 ⇒ z12 = z13 = 0`!
    change b02 = 0 at hb0
    have hγ1 : γ1 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 3) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_r2, hZ'_r3] using hmul
    have hβ1 : β1 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 0) 2
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, hγ1, blk22, hZ'_r3] using hmul
    have hz12 : Z' 1 2 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 1) 2
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, hγ1, hβ1, blk22] using hmul
    have hz13 : Z' 1 3 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 1) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, orbitXv, orbitDv, hb0, hγ1, hβ1, blk22, hZ'_c0] using hmul
    exact hZ'sq_of hz12 hz13
  · -- Orbit 3 (`E23`, `b03 = 0`): `z12 = 0`; if `b12 ≠ 0` then `z13 = 0`, else quad root gives `(y•Xv + z•Z')^2 = 0`!
    change b03 = 0 at hb0
    have hz12 : Z' 1 2 = 0 := by
      have h := congr_fun (congr_fun hZ'2_eq 0) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_c0, hZ'_r2, hZ'_r3] at h
      simpa [hz01] using h
    by_cases hb12 : b12 = 0
    · obtain ⟨y, z, hyz, hq⟩ := exists_quad_root_c2 b02 (Z' 0 1 * b13 + Z' 0 2) (Z' 0 1 * Z' 1 3)
      let W := y • Xv + z • Z'
      have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ'_mem)
      have hW_ne : W ≠ 0 := fun h0 => by
        have hW_eq : (y - z * lam) • Xv + z • Z = W := by
          dsimp only [W, Xv]; rw [hZ'_eq]; ext i j; simp; ring
        rw [← hW_eq] at h0
        have hd := Fintype.linearIndependent_iff.mp hliV ![0, y - z * lam, z] (by simpa [Fin.sum_univ_three, Xv] using h0)
        have hz0 : z = 0 := by simpa using hd 2
        have hy0 : y = 0 := by have h1 := hd 1; simp [hz0] at h1; exact h1
        exact hyz.elim (fun h => h hy0) (fun h => h hz0)
      have hW2 : W * W = 0 := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        fin_cases i <;> fin_cases j <;>
          simp [Xv, orbitXv, orbitDv, hb0, hb12, blk22, hZ'_c0, hZ'_11, hz12, hZ'_r2, hZ'_r3]
        linear_combination hq
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
    · have hβ2 : β2 = 0 := by
        have h := congr_fun (congr_fun hZ'2_eq 1) 2
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_c0, hZ'_11, hz12, hZ'_r2, hZ'_r3] at h
        simpa [hb12] using h
      have hγ2 : γ2 = 0 := by
        have h := congr_fun (congr_fun hZ'2_eq 1) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hβ2, blk22, hZ'_c0, hZ'_11, hz12, hZ'_r2, hZ'_r3] at h
        simpa [hb12] using h
      have hz13 : Z' 1 3 = 0 := by
        have h := congr_fun (congr_fun hZ'2_eq 0) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hβ2, hγ2, blk22, hZ'_c0, hZ'_r2, hZ'_r3] at h
        simpa [hz01] using h
      exact hZ'sq_of hz12 hz13
  · -- Orbit 4 (`E32`, `b02 = 0`): `z13 = 0`; if `b13 ≠ 0` then `z12 = 0`, else quad root gives `(y•Xv + z•Z')^2 = 0`!
    change b02 = 0 at hb0
    have hz13 : Z' 1 3 = 0 := by
      have h := congr_fun (congr_fun hZ'2_eq 0) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_c0, hZ'_r2, hZ'_r3] at h
      simpa [hz01] using h
    by_cases hb13 : b13 = 0
    · obtain ⟨y, z, hyz, hq⟩ := exists_quad_root_c2 b03 (Z' 0 1 * b12 + Z' 0 3) (Z' 0 1 * Z' 1 2)
      let W := y • Xv + z • Z'
      have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ'_mem)
      have hW_ne : W ≠ 0 := fun h0 => by
        have hW_eq : (y - z * lam) • Xv + z • Z = W := by
          dsimp only [W, Xv]; rw [hZ'_eq]; ext i j; simp; ring
        rw [← hW_eq] at h0
        have hd := Fintype.linearIndependent_iff.mp hliV ![0, y - z * lam, z] (by simpa [Fin.sum_univ_three, Xv] using h0)
        have hz0 : z = 0 := by simpa using hd 2
        have hy0 : y = 0 := by have h1 := hd 1; simp [hz0] at h1; exact h1
        exact hyz.elim (fun h => h hy0) (fun h => h hz0)
      have hW2 : W * W = 0 := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        fin_cases i <;> fin_cases j <;>
          simp [Xv, orbitXv, orbitDv, hb0, hb13, blk22, hZ'_c0, hZ'_11, hz13, hZ'_r2, hZ'_r3]
        linear_combination hq
      exact ⟨W, W, hW_mem, hW_mem, hW_ne, hW_ne, hW2, hW2⟩
    · have hβ2 : β2 = 0 := by
        have h := congr_fun (congr_fun hZ'2_eq 1) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_c0, hZ'_11, hz13, hZ'_r2, hZ'_r3] at h
        simpa [hb13] using h
      have hγ2 : γ2 = 0 := by
        have h := congr_fun (congr_fun hZ'2_eq 1) 2
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hβ2, blk22, hZ'_c0, hZ'_11, hz13, hZ'_r2, hZ'_r3] at h
        simpa [hb13] using h
      have hz12 : Z' 1 2 = 0 := by
        have h := congr_fun (congr_fun hZ'2_eq 0) 2
        simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, orbitXv, orbitDv, hb0, hβ2, hγ2, blk22, hZ'_c0, hZ'_r2, hZ'_r3] at h
        simpa [hz01] using h
      exact hZ'sq_of hz12 hz13

/-- Helper for Case IIb Jordan type A, `dim S_3 = 3`, **Subcase 2A-ii-a** (`col 0(Z) = 0, Z 1 1 = Z 2 1 = Z 3 1 = 0`). -/
private lemma mat4_case2b_dimS3_3_2Aiia (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (o : Fin 5) (b02 b03 b12 b13 : ℂ) (hb0 : OrbitB0Zero o b02 b03)
    (hXu : XuJ0 ∈ V)
    (hXv : orbitXv o b02 b03 b12 b13 ∈ V)
    (hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * orbitXv o b02 b03 b12 b13,
      orbitXv o b02 b03 b12 b13 * orbitXv o b02 b03 b12 b13])
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V)
    (hliV : LinearIndependent ℂ ![XuJ0, orbitXv o b02 b03 b12 b13, Z])
    (hcol0 : ∀ i : Fin 4, Z i 0 = 0) (hz11 : Z 1 1 = 0) (hz21 : Z 2 1 = 0) (hz31 : Z 3 1 = 0) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xv := orbitXv o b02 b03 b12 b13
  let Dv := orbitDv o
  let Dz : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Z ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  have hXu_ne : XuJ0 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [XuJ0] using congr_fun (congr_fun h0 1) 1)
  have hDv_ne : Dv ≠ 0 := by fin_cases o <;> intro h0 <;> exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
    first | simpa [Dv, orbitDv] using congr_fun (congr_fun h0 0) 0
          | simpa [Dv, orbitDv] using congr_fun (congr_fun h0 1) 1
          | simpa [Dv, orbitDv] using congr_fun (congr_fun h0 0) 1
          | simpa [Dv, orbitDv] using congr_fun (congr_fun h0 1) 0)
  have hXuXv_ne : XuJ0 * Xv ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0)
    (Fintype.linearIndependent_iff.mp hli3 ![0, 1, 0] (by dsimp only [Xv] at h0; simp [Fin.sum_univ_three, h0]) 1)
  let br : prodSubspace V →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun M => Matrix.of fun i j => M.val ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- Show `Dz ∈ span{Dv}` unless we already find `XuJ0 * W = W * XuJ0 = 0`!
  have hDz_or_win : (∃ lam : ℂ, Dz = lam • Dv) ∨
      (∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0) := by
    by_cases hz01 : Z 0 1 = 0
    · -- `Z * XuJ0 = 0`! Check if `XuJ0 * (s•Xv + t•Z) = 0` for some `(s, t) ≠ (0, 0)`!
      by_cases hdep : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ XuJ0 * (s • Xv + t • Z) = 0
      · right; rcases hdep with ⟨s, t, hst, hXuW⟩
        let W := s • Xv + t • Z
        have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ)
        have hW_ne : W ≠ 0 := fun h0 => by
          have hd := Fintype.linearIndependent_iff.mp hliV ![0, s, t] (by simpa [Fin.sum_univ_three, W, Xv] using h0)
          exact hst.elim (fun h => h (hd 1)) (fun h => h (hd 2))
        have hWXu : W * XuJ0 = 0 := by
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
            simp [W, XuJ0, Xv, orbitXv, orbitDv, blk22, hcol0, hz01, hz11, hz21, hz31]
        exact ⟨XuJ0, W, hXu, hW_mem, hXu_ne, hW_ne, hXuW, hWXu⟩
      · left; push Not at hdep
        have hli3_ker : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, XuJ0 * Z] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha0 : a 0 = 0 := by
            have hmul := congr_fun (congr_fun ha 1) 1; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, blk22, hz11] using hmul
          by_contra hne; push Not at hne; rcases hne with ⟨i₀, hi₀⟩
          have hst : a 1 ≠ 0 ∨ a 2 ≠ 0 := by fin_cases i₀; exact absurd ha0 hi₀; exact Or.inl hi₀; exact Or.inr hi₀
          apply hdep (a 1) (a 2) hst
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
          simpa [Fin.sum_univ_three, ha0] using ha
        have hdim_ker : 3 ≤ Module.finrank ℂ (LinearMap.ker br) := by
          have hle : Submodule.span ℂ (Set.range ![XuJ0 * XuJ0, XuJ0 * Xv, XuJ0 * Z]) ≤ (LinearMap.ker br).map (prodSubspace V).subtype := by
            rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
            · exact ⟨⟨XuJ0 * XuJ0, mul_mem_prodSubspace hXu hXu⟩, by
                change (Matrix.of fun i j : Fin 2 => (XuJ0 * XuJ0) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
                ext i j; simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four]
                fin_cases i <;> fin_cases j <;> simp [XuJ0], rfl⟩
            · exact ⟨⟨XuJ0 * Xv, mul_mem_prodSubspace hXu hXv⟩, by
                change (Matrix.of fun i j : Fin 2 => (XuJ0 * Xv) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
                ext i j; simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four]
                fin_cases i <;> fin_cases j <;> simp [XuJ0], rfl⟩
            · exact ⟨⟨XuJ0 * Z, mul_mem_prodSubspace hXu hZ⟩, by
                change (Matrix.of fun i j : Fin 2 => (XuJ0 * Z) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
                ext i j; simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four]
                fin_cases i <;> fin_cases j <;> simp [XuJ0], rfl⟩
          have h1 := Submodule.finrank_mono hle
          rw [finrank_span_eq_card hli3_ker, ← (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (LinearMap.ker br)).finrank_eq] at h1
          simpa using h1
        have hrg_le1 : Module.finrank ℂ (LinearMap.range br) ≤ 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker br; omega
        let WS := Submodule.span ℂ ({Dv, Dz} : Set (Matrix (Fin 2) (Fin 2) ℂ))
        have hWS_le : prodSubspace WS ≤ LinearMap.range br := by
          rw [prodSubspace, Submodule.span_le]; rintro _ ⟨M1, hM1, M2, hM2, rfl⟩
          have hset : WS = Submodule.span ℂ (Set.range ![Dv, Dz]) := by
            dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
          rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
          rcases hM1 with ⟨c1, rfl⟩; rcases hM2 with ⟨c2, rfl⟩
          let W1 := c1 0 • Xv + c1 1 • Z; let W2 := c2 0 • Xv + c2 1 • Z
          refine ⟨⟨W1 * W2, mul_mem_prodSubspace (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ))
            (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ))⟩, ?_⟩
          change (Matrix.of fun i j : Fin 2 => (W1 * W2) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = _
          ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;>
            simp [W1, W2, Xv, orbitXv, Dv, Dz, blk22, hcol0, hz21, hz31]
        by_contra hnot; push Not at hnot
        have hliS : LinearIndependent ℂ ![Dv, Dz] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha1 : a 1 = 0 := by
            by_contra h1; apply hnot (-(a 1)⁻¹ * a 0)
            have h2 : a 0 • Dv + a 1 • Dz = 0 := by simpa [Fin.sum_univ_two] using ha
            ext i j; have := congr_fun (congr_fun h2 i) j; simp at this ⊢
            apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination this
          have ha0 : a 0 = 0 := by simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hDv_ne
          intro i; fin_cases i; exact ha0; exact ha1
        have hdimWS : Module.finrank ℂ WS = 2 := by
          have hset : WS = Submodule.span ℂ (Set.range ![Dv, Dz]) := by
            dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
          rw [hset, finrank_span_eq_card hliS]; simp
        have := (mat2_dim2_vv_ge2 WS hdimWS).trans ((Submodule.finrank_mono hWS_le).trans hrg_le1); omega
    · -- `Z 0 1 ≠ 0`: `XuJ0^2, XuJ0*Xv, Z*XuJ0` are 3 lin indep elements of `ker br` ⇒ `dim (range br) ≤ 1` ⇒ `Dz = lam • Dv`!
      left
      have hli3_ker : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, Z * XuJ0] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha2 : a 2 = 0 := by
          have h := congr_fun (congr_fun ha 0) 1
          simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, blk22] at h
          simpa [hz01] using h
        have ha0 : a 0 = 0 := by
          have hmul := congr_fun (congr_fun ha 1) 1; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, blk22, ha2] using hmul
        have ha1 : a 1 = 0 := by
          simp [Fin.sum_univ_three, ha0, ha2] at ha; exact ha.resolve_right hXuXv_ne
        intro i; fin_cases i; exact ha0; exact ha1; exact ha2
      have hdim_ker : 3 ≤ Module.finrank ℂ (LinearMap.ker br) := by
        have hle : Submodule.span ℂ (Set.range ![XuJ0 * XuJ0, XuJ0 * Xv, Z * XuJ0]) ≤ (LinearMap.ker br).map (prodSubspace V).subtype := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
          · exact ⟨⟨XuJ0 * XuJ0, mul_mem_prodSubspace hXu hXu⟩, by
              change (Matrix.of fun i j : Fin 2 => (XuJ0 * XuJ0) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
              ext i j; simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four]
              fin_cases i <;> fin_cases j <;> simp [XuJ0], rfl⟩
          · exact ⟨⟨XuJ0 * Xv, mul_mem_prodSubspace hXu hXv⟩, by
              change (Matrix.of fun i j : Fin 2 => (XuJ0 * Xv) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
              ext i j; simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four]
              fin_cases i <;> fin_cases j <;> simp [XuJ0], rfl⟩
          · exact ⟨⟨Z * XuJ0, mul_mem_prodSubspace hZ hXu⟩, by
              change (Matrix.of fun i j : Fin 2 => (Z * XuJ0) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = 0
              ext i j; simp only [Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four]
              fin_cases i <;> fin_cases j <;> simp [XuJ0, hcol0, hz21, hz31], rfl⟩
        have h1 := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli3_ker, ← (Submodule.equivMapOfInjective (prodSubspace V).subtype Subtype.val_injective (LinearMap.ker br)).finrank_eq] at h1
        simpa using h1
      have hrg_le1 : Module.finrank ℂ (LinearMap.range br) ≤ 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker br; omega
      let WS := Submodule.span ℂ ({Dv, Dz} : Set (Matrix (Fin 2) (Fin 2) ℂ))
      have hWS_le : prodSubspace WS ≤ LinearMap.range br := by
        rw [prodSubspace, Submodule.span_le]; rintro _ ⟨M1, hM1, M2, hM2, rfl⟩
        have hset : WS = Submodule.span ℂ (Set.range ![Dv, Dz]) := by
          dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
        rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
        rcases hM1 with ⟨c1, rfl⟩; rcases hM2 with ⟨c2, rfl⟩
        let W1 := c1 0 • Xv + c1 1 • Z; let W2 := c2 0 • Xv + c2 1 • Z
        refine ⟨⟨W1 * W2, mul_mem_prodSubspace (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ))
          (V.add_mem (V.smul_mem _ hXv) (V.smul_mem _ hZ))⟩, ?_⟩
        change (Matrix.of fun i j : Fin 2 => (W1 * W2) ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) = _
        ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [W1, W2, Xv, orbitXv, Dv, Dz, blk22, hcol0, hz21, hz31]
      by_contra hnot; push Not at hnot
      have hliS : LinearIndependent ℂ ![Dv, Dz] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha1 : a 1 = 0 := by
          by_contra h1; apply hnot (-(a 1)⁻¹ * a 0)
          have h2 : a 0 • Dv + a 1 • Dz = 0 := by simpa [Fin.sum_univ_two] using ha
          ext i j; have := congr_fun (congr_fun h2 i) j; simp at this ⊢
          apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination this
        have ha0 : a 0 = 0 := by simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right hDv_ne
        intro i; fin_cases i; exact ha0; exact ha1
      have hdimWS : Module.finrank ℂ WS = 2 := by
        have hset : WS = Submodule.span ℂ (Set.range ![Dv, Dz]) := by
          dsimp only [WS]; congr 1; exact range_vec2_p2 _ _
        rw [hset, finrank_span_eq_card hliS]; simp
      have := (mat2_dim2_vv_ge2 WS hdimWS).trans ((Submodule.finrank_mono hWS_le).trans hrg_le1); omega
  rcases hDz_or_win with ⟨lam, hDz⟩ | hwin
  · -- Shift `Z' := Z - lam • Xv` so `row 2(Z') = row 3(Z') = 0`!
    let Z' := Z - lam • Xv
    have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
    have hZ'_ne : Z' ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (Fintype.linearIndependent_iff.mp hliV ![0, -lam, 1] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_smul, zero_add, neg_smul, one_smul]
      rw [add_comm, ← sub_eq_add_neg]; exact h0) 2)
    have hZ'_c0 : ∀ i : Fin 4, Z' i 0 = 0 := fun i => by fin_cases i <;> simp [Z', Xv, orbitXv, blk22, hcol0]
    have hZ'_11 : Z' 1 1 = 0 := by simp [Z', Xv, orbitXv, blk22, hz11]
    have hZ'_r2 : ∀ j : Fin 4, Z' 2 j = 0 := fun j => by
      fin_cases j
      · exact hZ'_c0 2
      · simp [Z', Xv, orbitXv, blk22, hz21]
      · have h := congr_fun (congr_fun hDz 0) 0; simp [Z', Xv, orbitXv, Dz, Dv, blk22] at h ⊢; exact sub_eq_zero.mpr h
      · have h := congr_fun (congr_fun hDz 0) 1; simp [Z', Xv, orbitXv, Dz, Dv, blk22] at h ⊢; exact sub_eq_zero.mpr h
    have hZ'_r3 : ∀ j : Fin 4, Z' 3 j = 0 := fun j => by
      fin_cases j
      · exact hZ'_c0 3
      · simp [Z', Xv, orbitXv, blk22, hz31]
      · have h := congr_fun (congr_fun hDz 1) 0; simp [Z', Xv, orbitXv, Dz, Dv, blk22] at h ⊢; exact sub_eq_zero.mpr h
      · have h := congr_fun (congr_fun hDz 1) 1; simp [Z', Xv, orbitXv, Dz, Dv, blk22] at h ⊢; exact sub_eq_zero.mpr h
    by_cases hz01 : Z' 0 1 = 0
    · have hZ'2 : Z' * Z' = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hZ'_c0, hz01, hZ'_11, hZ'_r2, hZ'_r3, Matrix.mul_apply, Fin.sum_univ_four]
      exact ⟨Z', Z', hZ'_mem, hZ'_mem, hZ'_ne, hZ'_ne, hZ'2, hZ'2⟩
    · -- `Z' 0 1 ≠ 0`: `prodSubspace V = S_3 ⊕ span{Z' * XuJ0}` (`Z' * XuJ0 = Z' 0 1 • E01`), check `XuJ0 * Z'` and `(Z')^2`!
      have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, Xv * Xv, Z' * XuJ0] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha3 : a 3 = 0 := by
          have h := congr_fun (congr_fun ha 0) 1
          have hS := (orbitS3_zeros o b02 b03 b12 b13 (a 0) (a 1) (a 2)).2.1
          have h1 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 0 1 + a 3 * (Z' * XuJ0) 0 1 = 0 := by
            simpa [Fin.sum_univ_four, add_assoc] using h
          rw [hS, zero_add] at h1
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h1; simp [XuJ0] at h1
          simpa [hz01] using h1
        have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by
          simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
        intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
      obtain ⟨α1, β1, γ1, δ1, hXuZ'⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z' * XuJ0)
        (mul_mem_prodSubspace hXu hXu) (mul_mem_prodSubspace hXu hXv) (mul_mem_prodSubspace hXv hXv)
        (mul_mem_prodSubspace hZ'_mem hXu) hli4 (XuJ0 * Z') (mul_mem_prodSubspace hXu hZ'_mem)
      obtain ⟨α2, β2, γ2, δ2, hZ'2_eq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z' * XuJ0)
        (mul_mem_prodSubspace hXu hXu) (mul_mem_prodSubspace hXu hXv) (mul_mem_prodSubspace hXv hXv)
        (mul_mem_prodSubspace hZ'_mem hXu) hli4 (Z' * Z') (mul_mem_prodSubspace hZ'_mem hZ'_mem)
      exact mat4_case2b_dimS3_3_2Aiia_orbits V o b02 b03 b12 b13 lam hb0 hXv Z Z' hZ rfl hliV
        hZ'_c0 hZ'_11 hZ'_r2 hZ'_r3 hz01 α1 β1 γ1 δ1 α2 β2 γ2 δ2 hXuZ' hZ'2_eq
  · exact hwin

/-- Orbit 0 (`E22`, `b02 = 0`) helper for `mat4_case2b_dimS3_3_2Aiib`. -/
private lemma mat4_case2b_dimS3_3_2Aiib_o0 (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (b02 b03 b12 b13 : ℂ) (hb0 : b02 = 0)
    (hXu : XuJ0 ∈ V)
    (hXv : orbitXv 0 b02 b03 b12 b13 ∈ V)
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V)
    (hcol0 : ∀ i : Fin 4, Z i 0 = 0) (hz11 : Z 1 1 = 0) (hz31 : Z 3 1 = 0) (hz21 : Z 2 1 ≠ 0)
    (h21_in_S3 : ∀ P ∈ prodSubspace V, P 2 1 = 0 →
      ∃ α β γ : ℂ, P = α • (XuJ0 * XuJ0) + β • (XuJ0 * orbitXv 0 b02 b03 b12 b13) +
        γ • (orbitXv 0 b02 b03 b12 b13 * orbitXv 0 b02 b03 b12 b13)) : False := by
  let Xv := orbitXv 0 b02 b03 b12 b13
  let Z' := Z - Z 2 2 • Xv
  have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
  have hZ'_c0 : ∀ i : Fin 4, Z' i 0 = 0 := fun i => by fin_cases i <;> simp [Z', Xv, orbitXv, blk22, hcol0]
  have hZ'_11 : Z' 1 1 = 0 := by simp [Z', Xv, orbitXv, blk22, hz11]
  have hZ'_21 : Z' 2 1 = Z 2 1 := by simp [Z', Xv, orbitXv, blk22]
  have hZ'_22 : Z' 2 2 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
  have hZ'_31 : Z' 3 1 = 0 := by simp [Z', Xv, orbitXv, blk22, hz31]
  obtain ⟨αa, βa, γa, hXuZ'⟩ := h21_in_S3 (XuJ0 * Z') (mul_mem_prodSubspace hXu hZ'_mem)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0])
  have hz'32 : Z' 3 2 = 0 := by
    have h := congr_fun (congr_fun hXuZ' 0) 2
    have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
  have hz'33 : Z' 3 3 = 0 := by
    have h := congr_fun (congr_fun hXuZ' 0) 3
    have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
  obtain ⟨αb, βb, γb, hDiff⟩ := h21_in_S3 (Xv * Z' - Z' * XuJ0)
    ((prodSubspace V).sub_mem (mul_mem_prodSubspace hXv hZ'_mem) (mul_mem_prodSubspace hZ'_mem hXu))
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22, hZ'_31])
  have hz'01 : Z' 0 1 = 0 := by
    have h := congr_fun (congr_fun hDiff 0) 1
    have hS := (orbitS3_zeros 0 b02 b03 b12 b13 αb βb γb).2.1
    dsimp only [Xv] at h; rw [hS] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h
    simpa [XuJ0, orbitXv, orbitDv, hb0, blk22, hZ'_31] using h
  have hz'23 : Z' 2 3 = 0 := by
    have h := congr_fun (congr_fun hDiff 2) 3
    have hS := (orbitS3_zeros 0 b02 b03 b12 b13 αb βb γb).2.2.2.2
    dsimp only [Xv] at h; rw [hS] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h
    simpa [XuJ0, orbitXv, orbitDv, blk22, hZ'_c0] using h
  obtain ⟨αc, βc, γc, hZ'Xv⟩ := h21_in_S3 (Z' * Xv) (mul_mem_prodSubspace hZ'_mem hXv)
    (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
  have hz'02 : Z' 0 2 = 0 := by
    have h := congr_fun (congr_fun hZ'Xv 0) 2
    have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hz'01, blk22] using hmul
  have hb13 : b13 = 0 := by
    have h := congr_fun (congr_fun hZ'Xv 2) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hZ'_c0, hZ'_21, hZ'_22, blk22] at h
    simpa [hz21] using h
  have hz'13 : Z' 1 3 = 0 := by
    have h := congr_fun (congr_fun hXuZ' 1) 3
    have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb13, blk22] using hmul
  let M1 := Xv - b03 • XuJ0; let M2 := Z' - Z' 0 3 • XuJ0
  have hM1_mem : M1 ∈ V := V.sub_mem hXv (V.smul_mem _ hXu)
  have hM2_mem : M2 ∈ V := V.sub_mem hZ'_mem (V.smul_mem _ hXu)
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := ![![-b03, b12], ![0, 1]]
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := ![![-Z' 0 3, Z' 1 2], ![Z 2 1, 0]]
  have hliA : LinearIndependent ℂ ![A1, A2] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, A1, A2] using congr_fun (congr_fun ha 1) 1
    have ha1 : a 1 = 0 := by
      have h := congr_fun (congr_fun ha 1) 0; simp [Fin.sum_univ_two, A1, A2, ha0] at h
      simpa [hz21] using h
    intro i; fin_cases i; exact ha0; exact ha1
  let U2 := Submodule.span ℂ (Set.range ![A1, A2])
  have hdimU2 : Module.finrank ℂ U2 = 2 := by rw [finrank_span_eq_card hliA]; simp
  obtain ⟨B, hB_mem, hB_ne, hB_det⟩ := exists_det_zero_of_finrank_two_mat2 U2 hdimU2
  rw [Submodule.mem_span_range_iff_exists_fun] at hB_mem; rcases hB_mem with ⟨c, hc⟩
  obtain ⟨u, v, hu, hv, hB_eq⟩ := exists_outerMat_of_det_zero_mat2 B hB_ne hB_det
  let W := c 0 • M1 + c 1 • M2
  have hW_mem : W ∈ V := V.add_mem (V.smul_mem _ hM1_mem) (V.smul_mem _ hM2_mem)
  let u4 : Fin 4 → ℂ := ![0, u 0, u 1, 0]; let v4 : Fin 4 → ℂ := ![0, v 0, v 1, 0]
  have hu4 : u4 ≠ 0 := fun h0 => hu (by ext k; fin_cases k; exact congr_fun h0 1; exact congr_fun h0 2)
  have hv4 : v4 ≠ 0 := fun h0 => hv (by ext k; fin_cases k; exact congr_fun h0 1; exact congr_fun h0 2)
  have hW_eq : W = outerMat u4 v4 := by
    ext i j
    simp only [W, M1, M2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb13, blk22, hZ'_c0, hz'01, hz'02, hZ'_11, hz'13,
        hZ'_21, hZ'_22, hz'23, hZ'_31, hz'32, hz'33, outerMat, u4, v4]
    · have h := congr_fun (congr_fun hc 0) 0; rw [hB_eq] at h; simp [Fin.sum_univ_two, A1, A2, outerMat] at h; linear_combination h
    · have h := congr_fun (congr_fun hc 0) 1; rw [hB_eq] at h; simp [Fin.sum_univ_two, A1, A2, outerMat] at h; linear_combination h
    · have h := congr_fun (congr_fun hc 1) 0; rw [hB_eq] at h; simp [Fin.sum_univ_two, A1, A2, outerMat] at h; linear_combination h
    · have h := congr_fun (congr_fun hc 1) 1; rw [hB_eq] at h; simp [Fin.sum_univ_two, A1, A2, outerMat] at h; linear_combination h
  have hrk1 : Module.finrank ℂ (LinearMap.range W.mulVecLin) = 1 := by
    rw [hW_eq]
    have hle : LinearMap.range (outerMat u4 v4).mulVecLin ≤ Submodule.span ℂ {u4} := by
      rintro _ ⟨x, rfl⟩; rw [Submodule.mem_span_singleton]; refine ⟨v4 ⬝ᵥ x, ?_⟩
      ext i; simp [outerMat, Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hge : Submodule.span ℂ {u4} ≤ LinearMap.range (outerMat u4 v4).mulVecLin := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hex : ∃ a : Fin 4, v4 a ≠ 0 := by by_contra h0; push Not at h0; exact hv4 (funext h0)
      rcases hex with ⟨a, ha⟩; refine ⟨(v4 a)⁻¹ • Pi.single a 1, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, outerMat, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_eq_same]; field_simp [ha]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [le_antisymm hle hge, finrank_span_singleton hu4]
  exact hNoRk1 W hW_mem hrk1

/-- Helper for Case IIb Jordan type A, `dim S_3 = 3`, **Subcase 2A-ii-b** (`col 0(Z) = 0, Z 1 1 = 0, (Z 2 1, Z 3 1) ≠ (0, 0)`). -/
private lemma mat4_case2b_dimS3_3_2Aiib (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (o : Fin 5) (b02 b03 b12 b13 : ℂ) (hb0 : OrbitB0Zero o b02 b03)
    (hXu : XuJ0 ∈ V)
    (hXv : orbitXv o b02 b03 b12 b13 ∈ V)
    (hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * orbitXv o b02 b03 b12 b13,
      orbitXv o b02 b03 b12 b13 * orbitXv o b02 b03 b12 b13])
    (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : Z ∈ V)
    (hcol0 : ∀ i : Fin 4, Z i 0 = 0) (hz11 : Z 1 1 = 0) (h21_31 : Z 2 1 ≠ 0 ∨ Z 3 1 ≠ 0) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xv := orbitXv o b02 b03 b12 b13
  have hXu2_m := mul_mem_prodSubspace hXu hXu
  have hXuXv_m := mul_mem_prodSubspace hXu hXv
  have hXv2_m := mul_mem_prodSubspace hXv hXv
  have hZXu_m := mul_mem_prodSubspace hZ hXu
  have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, Xv * Xv, Z * XuJ0] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha3 : a 3 = 0 := by
      by_contra h3
      have hS := orbitS3_zeros o b02 b03 b12 b13 (a 0) (a 1) (a 2)
      have e2 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 2 1 + a 3 * (Z * XuJ0) 2 1 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using congr_fun (congr_fun ha 2) 1
      have e3 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 3 1 + a 3 * (Z * XuJ0) 3 1 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using congr_fun (congr_fun ha 3) 1
      rw [hS.2.2.1, zero_add] at e2; rw [hS.2.2.2.1, zero_add] at e3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at e2 e3; simp [XuJ0] at e2 e3
      exact h21_31.elim (fun h => h (e2.resolve_left h3))
        (fun h => h (e3.resolve_left h3))
    have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by
      simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
    intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
  -- `XuJ0 * Z` has `(2, 1) = (3, 1) = 0`, so `XuJ0 * Z ∈ S_3`, hence `z31 = 0` and `z21 ≠ 0`!
  obtain ⟨α0, β0, γ0, δ0, hXuZ⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z * XuJ0) hXu2_m hXuXv_m hXv2_m hZXu_m hli4 (XuJ0 * Z) (mul_mem_prodSubspace hXu hZ)
  have hδ0 : δ0 = 0 := by
    by_contra hδ
    have hS := orbitS3_zeros o b02 b03 b12 b13 α0 β0 γ0
    have e2 := congr_fun (congr_fun hXuZ 2) 1; have e3 := congr_fun (congr_fun hXuZ 3) 1
    have e2' : (α0 • (XuJ0 * XuJ0) + β0 • (XuJ0 * Xv) + γ0 • (Xv * Xv)) 2 1 + δ0 * (Z * XuJ0) 2 1 = (XuJ0 * Z) 2 1 := by
      simpa [add_assoc] using e2.symm
    have e3' : (α0 • (XuJ0 * XuJ0) + β0 • (XuJ0 * Xv) + γ0 • (Xv * Xv)) 3 1 + δ0 * (Z * XuJ0) 3 1 = (XuJ0 * Z) 3 1 := by
      simpa [add_assoc] using e3.symm
    rw [hS.2.2.1, zero_add] at e2'; rw [hS.2.2.2.1, zero_add] at e3'
    simp [Matrix.mul_apply, Fin.sum_univ_four] at e2' e3'; simp [XuJ0] at e2' e3'
    exact h21_31.elim (fun h => h (e2'.resolve_left hδ))
      (fun h => h (e3'.resolve_left hδ))
  have hz31 : Z 3 1 = 0 := by
    have h := congr_fun (congr_fun hXuZ 0) 1
    have hS := (orbitS3_zeros o b02 b03 b12 b13 α0 β0 γ0).2.1
    simp only [hδ0, zero_smul, add_zero] at h
    rw [hS] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0] using h
  have hz21 : Z 2 1 ≠ 0 := h21_31.resolve_right (not_not.mpr hz31)
  -- Helper: any `P ∈ prodSubspace V` with `P 2 1 = 0` lies in `S_3`!
  have h21_in_S3 : ∀ P ∈ prodSubspace V, P 2 1 = 0 →
      ∃ α β γ : ℂ, P = α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv) := by
    intro P hP h21
    obtain ⟨α, β, γ, δ, hPeq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z * XuJ0) hXu2_m hXuXv_m hXv2_m hZXu_m hli4 P hP
    have hδ : δ = 0 := by
      have h := congr_fun (congr_fun hPeq 2) 1
      have hS := (orbitS3_zeros o b02 b03 b12 b13 α β γ).2.2.1
      have h1 : (α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv)) 2 1 + δ * (Z * XuJ0) 2 1 = 0 := by
        simpa [h21, add_assoc] using h.symm
      rw [hS, zero_add] at h1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h1; simp [XuJ0] at h1
      exact h1.resolve_right hz21
    exact ⟨α, β, γ, by simpa [hδ] using hPeq⟩
  -- Every matrix in `prodSubspace V` has `(3, 1) = 0` (since `hz31 = 0`)!
  obtain ⟨α1, β1, γ1, δ1, hXvZ⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z * XuJ0) hXu2_m hXuXv_m hXv2_m hZXu_m hli4 (Xv * Z) (mul_mem_prodSubspace hXv hZ)
  fin_cases o
  · exact False.elim (mat4_case2b_dimS3_3_2Aiib_o0 V hNoRk1 b02 b03 b12 b13 hb0 hXu hXv Z hZ hcol0 hz11 hz31 hz21 h21_in_S3)
  · -- **Orbit 1 (`E33`, `b03 = 0`)**: shift `Z' := Z - Z 3 3 • Xv` ⇒ `(Z')^2 = 0`!
    change b03 = 0 at hb0
    let Z' := Z - Z 3 3 • Xv
    have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
    have hZ'_c0 : ∀ i : Fin 4, Z' i 0 = 0 := fun i => by fin_cases i <;> simp [Z', Xv, orbitXv, blk22, hcol0]
    have hZ'_11 : Z' 1 1 = 0 := by simp [Z', Xv, orbitXv, blk22, hz11]
    have hZ'_21 : Z' 2 1 = Z 2 1 := by simp [Z', Xv, orbitXv, blk22]
    have hZ'_31 : Z' 3 1 = 0 := by simp [Z', Xv, orbitXv, blk22, hz31]
    have hZ'_33 : Z' 3 3 = 0 := by simp [Z', Xv, orbitXv, orbitDv, blk22]
    have hZ'_ne : Z' ≠ 0 := fun h0 => hz21 (by rw [← hZ'_21, h0]; rfl)
    obtain ⟨αa, βa, γa, hXvZ'⟩ := h21_in_S3 (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22])
    have hb02 : b02 = 0 := by
      have h := congr_fun (congr_fun hXvZ' 0) 1
      have hS := (orbitS3_zeros ⟨1, by decide⟩ b02 b03 b12 b13 αa βa γa).2.1
      dsimp only [Xv] at h; rw [hS] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h
      simp [orbitXv, orbitDv, hb0, blk22, hZ'_21, hZ'_31] at h
      exact h.resolve_right hz21
    have hb12 : b12 ≠ 0 := fun h0 => hNoRk1 Xv hXv (rank_one_of_only_col Xv 3 3 (fun i j hj => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | simp [Xv, orbitXv, orbitDv, hb0, hb02, h0, blk22])
      (by simp [Xv, orbitXv, orbitDv, blk22]))
    obtain ⟨αb, βb, γb, hXuZ'⟩ := h21_in_S3 (XuJ0 * Z') (mul_mem_prodSubspace hXu hZ'_mem)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0])
    have hz'32 : Z' 3 2 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 0) 2
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
    have hγb : γb = 0 := by
      have h := congr_fun (congr_fun hXuZ' 3) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
    have hβb : βb = 0 := by
      have h := congr_fun (congr_fun hXuZ' 0) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγb, hZ'_33, blk22] using hmul
    have hz'12 : Z' 1 2 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 1) 2
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγb, hβb, blk22] using hmul
    have hz'13 : Z' 1 3 = 0 := by
      have h := congr_fun (congr_fun hXuZ' 1) 3
      have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγb, hβb, blk22] using hmul
    have hγa : γa = 0 := by
      have h := congr_fun (congr_fun hXvZ' 3) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hZ'_33, blk22] using hmul
    have hβa : βa = 0 := by
      have h := congr_fun (congr_fun hXvZ' 0) 3
      have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hb02, hγa, blk22] using hmul
    have hz'22 : Z' 2 2 = 0 := by
      have h := congr_fun (congr_fun hXvZ' 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hγa, hβa, hz'32, blk22] at h
      simpa [hb12] using h
    have hz'23 : Z' 2 3 = 0 := by
      have h := congr_fun (congr_fun hXvZ' 1) 3
      simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hγa, hβa, hZ'_33, blk22] at h
      simpa [hb12] using h
    obtain ⟨αc, βc, γc, hZ'2⟩ := h21_in_S3 (Z' * Z') (mul_mem_prodSubspace hZ'_mem hZ'_mem)
      (by simp [hZ'_c0, hZ'_11, hz'22, hz'23, Matrix.mul_apply, Fin.sum_univ_four])
    have hz'02 : Z' 0 2 = 0 := by
      have h := congr_fun (congr_fun hZ'2 0) 1
      have hS := (orbitS3_zeros ⟨1, by decide⟩ b02 b03 b12 b13 αc βc γc).2.1
      dsimp only [Xv] at h; rw [hS] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h
      simp [hZ'_c0, hZ'_11, hZ'_21, hZ'_31] at h
      exact h.resolve_right hz21
    have hZ'2_0 : Z' * Z' = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hZ'_c0, hZ'_11, hz'02, hz'12, hz'13, hz'22, hz'23, hZ'_31, hz'32, hZ'_33, Matrix.mul_apply, Fin.sum_univ_four]
    exact ⟨Z', Z', hZ'_mem, hZ'_mem, hZ'_ne, hZ'_ne, hZ'2_0, hZ'2_0⟩
  · -- **Orbit 2 (`E33+E32`)**: `(Xv * Z) 3 1 = Z 2 1 = 0`, immediate contradiction!
    exfalso
    have h := congr_fun (congr_fun hXvZ 3) 1
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, blk22, hz31] at h
    exact hz21 h
  · -- **Orbit 3 (`E23`, `b03 = 0`)**: impossible!
    exfalso; change b03 = 0 at hb0
    let Z' := Z - Z 2 3 • Xv
    have hZ'_mem : Z' ∈ V := V.sub_mem hZ (V.smul_mem _ hXv)
    have hZ'_21 : Z' 2 1 = Z 2 1 := by simp [Z', Xv, orbitXv, blk22]
    have hZ'_31 : Z' 3 1 = 0 := by simp [Z', Xv, orbitXv, blk22, hz31]
    obtain ⟨αa, βa, γa, hXvZ'⟩ := h21_in_S3 (Xv * Z') (mul_mem_prodSubspace hXv hZ'_mem)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, hb0, blk22, hZ'_31])
    have hb02 : b02 = 0 := by
      have h := congr_fun (congr_fun hXvZ' 0) 1
      have hS := (orbitS3_zeros ⟨3, by decide⟩ b02 b03 b12 b13 αa βa γa).2.1
      dsimp only [Xv] at h; rw [hS] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h
      simp [orbitXv, orbitDv, hb0, blk22, hZ'_21] at h
      exact h.resolve_right hz21
    have hb12 : b12 ≠ 0 := fun h0 => by
      have hXv2_0 : Xv * Xv = 0 := by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
          simp [Xv, orbitXv, orbitDv, hb0, hb02, h0, blk22]
      have hsum0 : ∑ i : Fin 3, (![(0 : ℂ), 0, 1] i) • ![XuJ0 * XuJ0, XuJ0 * Xv, Xv * Xv] i = 0 := by
        simp [Fin.sum_univ_three, hXv2_0]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (Fintype.linearIndependent_iff.mp hli3 ![0, 0, 1] hsum0 2)
    obtain ⟨αb, βb, γb, hZ'Xv⟩ := h21_in_S3 (Z' * Xv) (mul_mem_prodSubspace hZ'_mem hXv)
      (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, orbitDv, blk22])
    have h := congr_fun (congr_fun hZ'Xv 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb02, blk22, hZ'_21] at h
    exact h.elim hz21 hb12
  · -- **Orbit 4 (`E32`)**: `(Xv * Z) 3 1 = Z 2 1 = 0`, immediate contradiction!
    exfalso
    have h := congr_fun (congr_fun hXvZ 3) 1
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, blk22, hz31] at h
    exact hz21 h

/-- **Case IIb Jordan type A, `dim S_3 = 3`**: dispatches all 5 subcases (`Case 1`, `2B`, `2A-i`, `2A-ii-a`, `2A-ii-b`)! -/
private lemma mat4_case2b_jordanA_dimS3_three (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (o : Fin 5) (b02 b03 b12 b13 : ℂ) (hb0 : OrbitB0Zero o b02 b03)
    (hXu : XuJ0 ∈ V)
    (hXv : orbitXv o b02 b03 b12 b13 ∈ V)
    (hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * orbitXv o b02 b03 b12 b13,
      orbitXv o b02 b03 b12 b13 * orbitXv o b02 b03 b12 b13]) :
    ∃ M N : Matrix (Fin 4) (Fin 4) ℂ, M ∈ V ∧ N ∈ V ∧ M ≠ 0 ∧ N ≠ 0 ∧ M * N = 0 ∧ N * M = 0 := by
  let Xv := orbitXv o b02 b03 b12 b13
  have hXv_ne : Xv ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0)
    (Fintype.linearIndependent_iff.mp hli3 ![0, 0, 1] (by dsimp only [Xv] at h0; simp [Fin.sum_univ_three, h0]) 2)
  have hli_uv : LinearIndependent ℂ ![XuJ0, Xv] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, XuJ0, Xv, orbitXv, blk22] using congr_fun (congr_fun ha 1) 1
    have ha1 : a 1 = 0 := by simp [Fin.sum_univ_two, ha0] at ha; exact ha.resolve_right hXv_ne
    intro i; fin_cases i; exact ha0; exact ha1
  obtain ⟨Z0, hZ0_mem, hZ0_not⟩ : ∃ Z0 ∈ V, Z0 ∉ Submodule.span ℂ (Set.range ![XuJ0, Xv]) := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show V ≤ Submodule.span ℂ (Set.range ![XuJ0, Xv]) from hall)
    rw [finrank_span_eq_card hli_uv, hdimV] at this; simp at this
  let Z := Z0 - Z0 1 1 • XuJ0
  have hZ_mem : Z ∈ V := V.sub_mem hZ0_mem (V.smul_mem _ hXu)
  have hz11 : Z 1 1 = 0 := by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuJ0]
  have hliV : LinearIndependent ℂ ![XuJ0, Xv, Z] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha2 : a 2 = 0 := by
      by_contra h2; apply hZ0_not; rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![-(a 2)⁻¹ * (a 0 - a 2 * Z0 1 1), -(a 2)⁻¹ * a 1], ?_⟩
      ext i j; have hij := congr_fun (congr_fun ha i) j
      simp [Fin.sum_univ_three, Fin.sum_univ_two, Z] at hij ⊢
      apply mul_left_cancel₀ h2; field_simp [h2]; linear_combination -hij
    have h01 := Fintype.linearIndependent_iff.mp hli_uv ![a 0, a 1] (by simpa [Fin.sum_univ_three, Fin.sum_univ_two, ha2] using ha)
    intro i; fin_cases i; exact h01 0; exact h01 1; exact ha2
  by_cases h10_30 : Z 1 0 ≠ 0 ∨ Z 3 0 ≠ 0
  · exact absurd (mat4_case2b_dimS3_3_case1 V hvv hNoRk1 o b02 b03 b12 b13 hb0 hXu hXv hli3 Z hZ_mem hz11 h10_30) id
  · push Not at h10_30; rcases h10_30 with ⟨hz10, hz30⟩
    by_cases hz20 : Z 2 0 ≠ 0
    · -- **Subcase 2B (`z20 ≠ 0`)**: `prodSubspace V = S_3 ⊕ span{Z * XuJ0}` has `col 0 = 0` ⇒ `col 2(Xv) = 0` ⇒ `rank Xv = 1`!
      exfalso
      have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, Xv * Xv, Z * XuJ0] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have ha3 : a 3 = 0 := by
          have hS := (orbitS3_zeros o b02 b03 b12 b13 (a 0) (a 1) (a 2)).2.2.2.2
          have h1 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 2 3 + a 3 * (Z * XuJ0) 2 3 = 0 := by
            simpa [Fin.sum_univ_four, add_assoc] using congr_fun (congr_fun ha 2) 3
          rw [hS, zero_add] at h1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h1; simp [XuJ0] at h1
          simpa [hz20] using h1
        have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
        intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
      obtain ⟨α, β, γ, δ, hXvZ⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z * XuJ0)
        (mul_mem_prodSubspace hXu hXu) (mul_mem_prodSubspace hXu hXv) (mul_mem_prodSubspace hXv hXv)
        (mul_mem_prodSubspace hZ_mem hXu) hli4 (Xv * Z) (mul_mem_prodSubspace hXv hZ_mem)
      have hcol2_Xv : ∀ i : Fin 4, Xv i 2 = 0 := fun i => by
        have h := congr_fun (congr_fun hXvZ i) 0
        have hS := (orbitS3_zeros o b02 b03 b12 b13 α β γ).1 i
        have h1 : (Xv * Z) i 0 = 0 := by
          have h2 : (α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv)) i 0 + δ * (Z * XuJ0) i 0 = 0 := by
            rw [hS]; simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0]
          rw [h, ← h2]; simp [add_assoc]
        have hc01 : Xv i 0 = 0 ∧ Xv i 1 = 0 := by fin_cases i <;> simp [Xv, orbitXv, blk22]
        simp [Matrix.mul_apply, Fin.sum_univ_four, hc01.1, hc01.2, hz30] at h1
        exact h1.resolve_right hz20
      have hex3 : ∃ i : Fin 4, Xv i 3 ≠ 0 := by
        by_contra h0; push Not at h0; apply hXv_ne
        ext i j; fin_cases j
        · fin_cases i <;> simp [Xv, orbitXv, blk22]
        · fin_cases i <;> simp [Xv, orbitXv, blk22]
        · exact hcol2_Xv i
        · exact h0 i
      rcases hex3 with ⟨i0, hi0⟩
      exact hNoRk1 Xv hXv (rank_one_of_only_col Xv i0 3 (fun i j hj => by
        fin_cases j
        · fin_cases i <;> simp [Xv, orbitXv, blk22]
        · fin_cases i <;> simp [Xv, orbitXv, blk22]
        · exact hcol2_Xv i
        · exact absurd rfl hj) hi0)
    · push Not at hz20
      by_cases hz00 : Z 0 0 ≠ 0
      · -- **Subcase 2A-i (`z00 ≠ 0`)**: `prodSubspace V = S_3 ⊕ span{Z^2}` ⇒ `Z*XuJ0, Z*Xv ∈ S_3` ⇒ contradiction across all 5 orbits!
        exfalso
        have hli4 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv, Xv * Xv, Z * Z] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha3 : a 3 = 0 := by
            have hS := (orbitS3_zeros o b02 b03 b12 b13 (a 0) (a 1) (a 2)).1 0
            have h1 : (a 0 • (XuJ0 * XuJ0) + a 1 • (XuJ0 * Xv) + a 2 • (Xv * Xv)) 0 0 + a 3 * (Z * Z) 0 0 = 0 := by
              simpa [Fin.sum_univ_four, add_assoc] using congr_fun (congr_fun ha 0) 0
            rw [hS, zero_add] at h1
            simp [hz10, hz20, hz30, Matrix.mul_apply, Fin.sum_univ_four] at h1
            simpa [hz00] using h1
          have h012 := Fintype.linearIndependent_iff.mp hli3 ![a 0, a 1, a 2] (by simpa [Fin.sum_univ_four, Fin.sum_univ_three, ha3] using ha)
          intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact ha3
        have h00_in_S3 : ∀ P ∈ prodSubspace V, P 0 0 = 0 →
            ∃ α β γ : ℂ, P = α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv) := by
          intro P hP h00
          obtain ⟨α, β, γ, δ, hPeq⟩ := mem_span4_of_li4 V hvv (XuJ0 * XuJ0) (XuJ0 * Xv) (Xv * Xv) (Z * Z)
            (mul_mem_prodSubspace hXu hXu) (mul_mem_prodSubspace hXu hXv) (mul_mem_prodSubspace hXv hXv)
            (mul_mem_prodSubspace hZ_mem hZ_mem) hli4 P hP
          have hδ : δ = 0 := by
            have hS := (orbitS3_zeros o b02 b03 b12 b13 α β γ).1 0
            have h1 : (α • (XuJ0 * XuJ0) + β • (XuJ0 * Xv) + γ • (Xv * Xv)) 0 0 + δ * (Z * Z) 0 0 = 0 := by
              simpa [h00, add_assoc] using (congr_fun (congr_fun hPeq 0) 0).symm
            rw [hS, zero_add] at h1; simp [hz10, hz20, hz30, Matrix.mul_apply, Fin.sum_univ_four] at h1
            simpa [hz00] using h1
          exact ⟨α, β, γ, by simpa [hδ] using hPeq⟩
        obtain ⟨αu, βu, γu, hZXu⟩ := h00_in_S3 (Z * XuJ0) (mul_mem_prodSubspace hZ_mem hXu)
          (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [XuJ0])
        have hSu := orbitS3_zeros o b02 b03 b12 b13 αu βu γu
        have hz01 : Z 0 1 = 0 := by
          have h := congr_fun (congr_fun hZXu 0) 1; rw [hSu.2.1] at h; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simpa [XuJ0] using h
        obtain ⟨αv, βv, γv, hZXv⟩ := h00_in_S3 (Z * Xv) (mul_mem_prodSubspace hZ_mem hXv)
          (by simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [Xv, orbitXv, blk22])
        fin_cases o
        · -- Orbit 0: `(Z * XuJ0) 0 3 = z00 = 0`!
          change b02 = 0 at hb0
          have h := congr_fun (congr_fun hZXu 0) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] at h; exact hz00 h
        · -- Orbit 1 (`E33`, `b03 = 0`): `γu = 0, βu = z00 ≠ 0 ⇒ b12 = 0`, then `(Z*Xv) 0 2 = z00*b02 = 0 ⇒ b02 = 0 ⇒ rank Xv = 1`!
          change b03 = 0 at hb0
          have hγu : γu = 0 := by
            have h := congr_fun (congr_fun hZXu 3) 3
            have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hz30, blk22] using hmul
          have hβu : βu = Z 0 0 := by
            have h := congr_fun (congr_fun hZXu 0) 3
            have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
          have hb12 : b12 = 0 := by
            have h := congr_fun (congr_fun hZXu 1) 2
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, hβu, blk22] at h
            simpa [hz00] using h
          have hb02 : b02 = 0 := by
            have h := congr_fun (congr_fun hZXv 0) 2
            simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, hz01, blk22] at h
            simpa [hz00] using h
          exact hNoRk1 Xv hXv (rank_one_of_only_col Xv 3 3 (fun i j hj => by
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | simp [Xv, orbitXv, orbitDv, hb0, hb12, hb02, blk22])
            (by simp [Xv, orbitXv, orbitDv, blk22]))
        · -- Orbit 2 (`E33+E32`, `b02 = 0`): `γu = 0, βu = 0 ⇒ z00 = 0`!
          change b02 = 0 at hb0
          have hγu : γu = 0 := by
            have h := congr_fun (congr_fun hZXu 3) 2
            have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
          have hβu : βu = 0 := by
            have h := congr_fun (congr_fun hZXu 0) 2
            have hmul := h.symm; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, blk22] using hmul
          have h := congr_fun (congr_fun hZXu 0) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hγu, hβu, blk22] at h; exact hz00 h
        · -- Orbit 3 (`E23`, `b03 = 0`): `γu * b02 = z00 ≠ 0`, `b12 = 0`, `(Z*Xv) 0 2 = z00 * b02 = 0` contra!
          change b03 = 0 at hb0
          have h03 : Z 0 0 = γu * b02 := by
            have h := congr_fun (congr_fun hZXu 0) 3
            have hmul := h; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] using hmul
          have hb02 : b02 ≠ 0 := fun h0 => hz00 (by rw [h03, h0, mul_zero])
          have hγu : γu ≠ 0 := fun h0 => hz00 (by rw [h03, h0, zero_mul])
          have hb12 : b12 = 0 := by
            have e12 := congr_fun (congr_fun hZXu 1) 2
            simp [Matrix.mul_apply, Fin.sum_univ_four] at e12; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] at e12
            rcases e12 with hβ | h12
            · have e13 := congr_fun (congr_fun hZXu 1) 3
              simp [Matrix.mul_apply, Fin.sum_univ_four] at e13; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hz10, hβ, blk22] at e13
              exact e13.resolve_left hγu
            · exact h12
          have h := congr_fun (congr_fun hZXv 0) 2
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, hb12, hz01, blk22] at h
          exact h.elim hz00 hb02
        · -- Orbit 4 (`E32`, `b02 = 0`): `(Z * XuJ0) 0 3 = z00 = 0`!
          change b02 = 0 at hb0
          have h := congr_fun (congr_fun hZXu 0) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at h; simp [XuJ0, Xv, orbitXv, orbitDv, hb0, blk22] at h; exact hz00 h
      · push Not at hz00
        have hcol0 : ∀ i : Fin 4, Z i 0 = 0 := fun i => by fin_cases i; exact hz00; exact hz10; exact hz20; exact hz30
        by_cases h21_31 : Z 2 1 ≠ 0 ∨ Z 3 1 ≠ 0
        · exact mat4_case2b_dimS3_3_2Aiib V hvv hNoRk1 o b02 b03 b12 b13 hb0 hXu hXv hli3 Z hZ_mem hcol0 hz11 h21_31
        · push Not at h21_31
          exact mat4_case2b_dimS3_3_2Aiia V hvv o b02 b03 b12 b13 hb0 hXu hXv hli3 Z hZ_mem hliV hcol0 hz11 h21_31.1 h21_31.2

/-- Helper: classify `(Dv ≠ 0, Dv.det = 0)` into one of the 5 upper-triangular centralizer orbits `o : Fin 5`
    with `OrbitB0Zero o b02 b03` and `centG c d p q * orbitXv o ... = (sc • blk22 0 Bv 0 Dv) * centG c d p q`. -/
private lemma mat4_case2b_jordanA_hex_orbit (Bv Dv : Matrix (Fin 2) (Fin 2) ℂ)
    (hDv_ne : Dv ≠ 0) (hDv_det : Dv.det = 0) :
    ∃ (o : Fin 5) (sc c d p q b02 b03 b12 b13 : ℂ),
      sc ≠ 0 ∧ c ≠ 0 ∧ OrbitB0Zero o b02 b03 ∧
      centG c d p q * orbitXv o b02 b03 b12 b13 = (sc • blk22 0 Bv 0 Dv) * centG c d p q := by
  rw [Matrix.det_fin_two] at hDv_det
  by_cases hd10 : Dv 1 0 = 0
  · have h00_11 : Dv 0 0 = 0 ∨ Dv 1 1 = 0 := mul_eq_zero.mp (by rw [hd10] at hDv_det; linear_combination hDv_det)
    by_cases hd00 : Dv 0 0 ≠ 0
    · have hd11 : Dv 1 1 = 0 := h00_11.resolve_left hd00
      let sc := (Dv 0 0)⁻¹; let d := -Dv 0 1 / Dv 0 0; let p := sc * Bv 0 0
      refine ⟨0, sc, 1, d, p, 0, 0, sc * (Bv 0 0 * d + Bv 0 1), sc * Bv 1 0, sc * (Bv 1 0 * d + Bv 1 1),
        inv_ne_zero hd00, (one_ne_zero : (1 : ℂ) ≠ 0), rfl, ?_⟩
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;>
        simp [-mul_eq_mul_left_iff, centG, orbitXv, orbitDv, blk22, sc, d, p, hd10, hd11] <;>
        field_simp [hd00]
      ring
    · push Not at hd00
      by_cases hd11 : Dv 1 1 ≠ 0
      · let sc := (Dv 1 1)⁻¹; let d := Dv 0 1 / Dv 1 1; let q := sc * (Bv 0 0 * d + Bv 0 1)
        refine ⟨1, sc, 1, d, 0, q, sc * Bv 0 0, 0, sc * Bv 1 0, sc * (Bv 1 0 * d + Bv 1 1),
          inv_ne_zero hd11, (one_ne_zero : (1 : ℂ) ≠ 0), rfl, ?_⟩
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;>
          simp [-mul_eq_mul_left_iff, centG, orbitXv, orbitDv, blk22, sc, d, q, hd00, hd10] <;>
          field_simp [hd11]
      · push Not at hd11
        have hd01 : Dv 0 1 ≠ 0 := fun h0 => hDv_ne (by ext i j; fin_cases i <;> fin_cases j <;> simp [hd00, hd10, hd11, h0])
        let sc := (Dv 0 1)⁻¹; let p := sc * Bv 0 1
        refine ⟨3, sc, 1, 0, p, 0, sc * Bv 0 0, 0, sc * Bv 1 0, sc * Bv 1 1,
          inv_ne_zero hd01, (one_ne_zero : (1 : ℂ) ≠ 0), rfl, ?_⟩
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;>
          simp [-mul_eq_mul_left_iff, centG, orbitXv, orbitDv, blk22, sc, p, hd00, hd10, hd11]
        field_simp [hd01]
  · by_cases htr : Dv 0 0 + Dv 1 1 = 0
    · let sc := (Dv 1 0)⁻¹; let d := Dv 0 0 / Dv 1 0; let q := sc * Bv 0 0
      refine ⟨4, sc, 1, d, 0, q, 0, sc * (Bv 0 0 * d + Bv 0 1), sc * Bv 1 0, sc * (Bv 1 0 * d + Bv 1 1),
        inv_ne_zero hd10, (one_ne_zero : (1 : ℂ) ≠ 0), rfl, ?_⟩
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;>
        simp [-mul_eq_mul_left_iff, centG, orbitXv, orbitDv, blk22, sc, d, q, hd10] <;>
        field_simp [hd10] <;>
        first | linear_combination hDv_det - Dv 0 0 * htr | linear_combination -htr
    · let tr := Dv 0 0 + Dv 1 1
      let sc := tr⁻¹; let c := tr / Dv 1 0; let d := Dv 0 0 / Dv 1 0; let q := sc * c * Bv 0 0
      refine ⟨2, sc, c, d, 0, q, 0, sc * (Bv 0 0 * d + Bv 0 1) - q, sc * c * Bv 1 0, sc * (Bv 1 0 * d + Bv 1 1),
        inv_ne_zero htr, div_ne_zero htr hd10, rfl, ?_⟩
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;>
        simp [-mul_eq_mul_left_iff, centG, orbitXv, orbitDv, blk22, sc, c, d, q, tr] <;>
        field_simp [htr, hd10]
      linear_combination hDv_det

/-- Helper for `mat4_case2b_jordanA_main`: `Xv1 = blk22 0 Bv 0 Dv` with nonzero `y ∈ im Xv1 ∩ ker Xv1` forces `Dv.det = 0`. -/
private lemma mat4_case2b_jordanA_dv_det_zero (Xv1 : Matrix (Fin 4) (Fin 4) ℂ)
    (Bv Dv : Matrix (Fin 2) (Fin 2) ℂ)
    (hXv1_c01 : ∀ i : Fin 4, Xv1 i 0 = 0 ∧ Xv1 i 1 = 0)
    (hXv1_blk : Xv1 = blk22 0 Bv 0 Dv)
    (y z : Fin 4 → ℂ) (hy_ne : y ≠ 0) (hy_im : y = Xv1 *ᵥ z) (hy_ker : Xv1 *ᵥ y = 0) :
    Dv.det = 0 := by
  by_contra hdet
  have hDv_u : IsUnit Dv.det := isUnit_iff_ne_zero.mpr hdet
  have hy23 : ![y 2, y 3] = 0 := mat_mulVec_injective hDv_u (by
    change Dv *ᵥ ![y 2, y 3] = Dv *ᵥ 0
    rw [Matrix.mulVec_zero]; ext i; fin_cases i
    · have h := congr_fun hy_ker 2
      simp only [hXv1_blk, blk22, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Pi.zero_apply] at h ⊢
      simpa using h
    · have h := congr_fun hy_ker 3
      simp only [hXv1_blk, blk22, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Pi.zero_apply] at h ⊢
      simpa using h)
  have hy2 : y 2 = 0 := congr_fun hy23 0
  have hy3 : y 3 = 0 := congr_fun hy23 1
  have hz23 : ![z 2, z 3] = 0 := mat_mulVec_injective hDv_u (by
    change Dv *ᵥ ![z 2, z 3] = Dv *ᵥ 0
    rw [Matrix.mulVec_zero]; ext i; fin_cases i
    · have h := congr_fun hy_im 2; rw [hy2] at h
      simp only [hXv1_blk, blk22, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Pi.zero_apply] at h ⊢
      simpa using h.symm
    · have h := congr_fun hy_im 3; rw [hy3] at h
      simp only [hXv1_blk, blk22, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Pi.zero_apply] at h ⊢
      simpa using h.symm)
  have hz2 : z 2 = 0 := congr_fun hz23 0
  have hz3 : z 3 = 0 := congr_fun hz23 1
  exact hy_ne (by
    rw [hy_im]; ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hz2, hz3, mul_zero, add_zero, Pi.zero_apply]
    simp [(hXv1_c01 i).1, (hXv1_c01 i).2])

/-- Steps 3 & 4 of `mat4_case2b_jordanA_main` after conjugating `Xu` to `XuJ0` and `Xv` to `blk22 0 Bv 0 Dv`. -/
private lemma mat4_case2b_jordanA_after_blk (V1 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV1 : Module.finrank ℂ V1 = 3)
    (hvv1 : Module.finrank ℂ (prodSubspace V1) ≤ 4)
    (hNoRk1_1 : ∀ X ∈ V1, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (hXu0_mem : XuJ0 ∈ V1)
    (Xv1 : Matrix (Fin 4) (Fin 4) ℂ) (hXv1_mem : Xv1 ∈ V1)
    (Bv Dv : Matrix (Fin 2) (Fin 2) ℂ)
    (hXv1_blk : Xv1 = blk22 0 Bv 0 Dv)
    (hXv1_sq : Xv1 * Xv1 ≠ 0) (hDv_ne : Dv ≠ 0) (hDv_det : Dv.det = 0) :
    Mat4Goal V1 := by
  have hG_cent : ∀ c d p q : ℂ, c ≠ 0 →
      IsUnit (centG c d p q).det ∧ (centG c d p q)⁻¹ * XuJ0 * centG c d p q = XuJ0 := fun c d p q hc => by
    let Ginv : Matrix (Fin 4) (Fin 4) ℂ := ![![1, 0, -p * c⁻¹, p * d * c⁻¹ - q], ![0, 1, 0, 0], ![0, 0, c⁻¹, -d * c⁻¹], ![0, 0, 0, 1]]
    have hGG : centG c d p q * Ginv = 1 := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [centG, Ginv] <;> field_simp [hc] <;> ring
    have hGu : IsUnit (centG c d p q).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by
      have := congr_arg Matrix.det hGG; rwa [Matrix.det_mul, Matrix.det_one] at this))
    refine ⟨hGu, ?_⟩
    apply mat_mul_left_injective hGu
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul]
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [centG, XuJ0]
  obtain ⟨o, sc, c, d, p, q, b02, b03, b12, b13, hsc, hc, hb0, hG_Xv_blk⟩ :=
    mat4_case2b_jordanA_hex_orbit Bv Dv hDv_ne hDv_det
  have hG_Xv : centG c d p q * orbitXv o b02 b03 b12 b13 = (sc • Xv1) * centG c d p q := by
    rw [hXv1_blk]; exact hG_Xv_blk
  let G := centG c d p q
  obtain ⟨hG, hG_Xu⟩ := hG_cent c d p q hc
  have hGinv : IsUnit G⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hG.ringInverse
  let eG := conjEquiv G⁻¹ hGinv
  let V2 := V1.map eG.toLinearMap
  apply mat4Goal_of_conj V1 G⁻¹ hGinv
  have hdimV2 : Module.finrank ℂ V2 = 3 := by rw [show V2 = V1.map eG.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV1]
  have hvv2 : Module.finrank ℂ (prodSubspace V2) ≤ 4 := by
    rw [show V2 = V1.map eG.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv1
  have hNoRk1_2 : ∀ X ∈ V2, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1 := by
    rintro _ ⟨X, hX, rfl⟩ hrk1; apply hNoRk1_1 X hX
    change Module.finrank ℂ (LinearMap.range (eG X).mulVecLin) = 1 at hrk1
    rwa [finrank_range_conjEquiv] at hrk1
  have hXu2_mem : XuJ0 ∈ V2 := ⟨XuJ0, hXu0_mem, by
    change G⁻¹ * XuJ0 * G⁻¹⁻¹ = XuJ0; rw [Matrix.nonsing_inv_nonsing_inv G hG]; exact hG_Xu⟩
  let Xv2 := orbitXv o b02 b03 b12 b13
  have hXv2_mem : Xv2 ∈ V2 := ⟨sc • Xv1, V1.smul_mem _ hXv1_mem, by
    apply mat_mul_left_injective hG
    change G * (G⁻¹ * (sc • Xv1) * G⁻¹⁻¹) = G * Xv2
    rw [Matrix.nonsing_inv_nonsing_inv G hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
    exact hG_Xv.symm⟩
  have hXv2_sq : Xv2 * Xv2 ≠ 0 := fun h0 => hXv1_sq (by
    have h1 : eG (sc • Xv1) * eG (sc • Xv1) = 0 := by
      have hm : eG (sc • Xv1) = Xv2 := by
        apply mat_mul_left_injective hG
        change G * (G⁻¹ * (sc • Xv1) * G⁻¹⁻¹) = G * Xv2
        rw [Matrix.nonsing_inv_nonsing_inv G hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]; exact hG_Xv.symm
      rw [hm]; exact h0
    have h2 : (sc * sc) • (Xv1 * Xv1) = 0 := by
      have h1' : (sc • Xv1) * (sc • Xv1) = 0 := eG.injective (by rw [conjEquiv_mul, map_zero]; exact h1)
      simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using h1'
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero hsc hsc))
  by_cases hXuXv0 : XuJ0 * Xv2 = 0
  · left
    have hXu0_ne : XuJ0 ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [XuJ0] using congr_fun (congr_fun h0 1) 1)
    have hXv2_ne : Xv2 ≠ 0 := fun h0 => hXv2_sq (by simp [h0])
    have hXvXu0 : Xv2 * XuJ0 = 0 := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [XuJ0, Xv2, orbitXv, blk22]
    exact ⟨XuJ0, Xv2, hXu2_mem, hXv2_mem, hXu0_ne, hXv2_ne, hXuXv0, hXvXu0⟩
  · by_cases hli3 : LinearIndependent ℂ ![XuJ0 * XuJ0, XuJ0 * Xv2, Xv2 * Xv2]
    · left
      exact mat4_case2b_jordanA_dimS3_three V2 hdimV2 hvv2 hNoRk1_2 o b02 b03 b12 b13 hb0 hXu2_mem hXv2_mem hli3
    · have hdep2 : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • (XuJ0 * Xv2) + β • (Xv2 * Xv2) = 0 := by
        rw [Fintype.linearIndependent_iff] at hli3; push Not at hli3; rcases hli3 with ⟨a, ha, i₀, hi₀⟩
        have ha0 : a 0 = 0 := by
          have hmul := congr_fun (congr_fun ha 1) 1; simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0, Xv2, orbitXv, blk22] using hmul
        have h12 : a 1 ≠ 0 ∨ a 2 ≠ 0 := by fin_cases i₀; exact absurd ha0 hi₀; exact Or.inl hi₀; exact Or.inr hi₀
        exact ⟨a 1, a 2, h12, by simpa [Fin.sum_univ_three, ha0] using ha⟩
      rcases hdep2 with ⟨α, β, hαβ, hdep_eq⟩
      have hβ_ne : β ≠ 0 := fun h0 => hXuXv0 (by
        have hα := hαβ.resolve_right (not_not.mpr h0)
        simpa [h0, hα] using hdep_eq)
      have hα_ne : α ≠ 0 := fun h0 => hXv2_sq (by simpa [h0, hβ_ne] using hdep_eq)
      fin_cases o
      · exfalso; have := congr_fun (congr_fun hdep_eq 2) 2
        simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, blk22] at this; exact hβ_ne this
      · exfalso; have := congr_fun (congr_fun hdep_eq 3) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, blk22] at this; exact hβ_ne this
      · exfalso; have := congr_fun (congr_fun hdep_eq 3) 3
        simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, blk22] at this; exact hβ_ne this
      · exfalso; change b03 = 0 at hb0
        have hb02 : b02 = 0 := by
          have := congr_fun (congr_fun hdep_eq 0) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, hb0, blk22] at this
          simpa [hβ_ne] using this
        have hb12 : b12 = 0 := by
          have := congr_fun (congr_fun hdep_eq 1) 2
          simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, hb0, blk22] at this
          simpa [hα_ne] using this
        exact hXv2_sq (by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
          simp [Xv2, orbitXv, orbitDv, hb0, hb02, hb12, blk22])
      · change b02 = 0 at hb0
        have hb13 : b13 = 0 := by
          have := congr_fun (congr_fun hdep_eq 1) 3
          simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, hb0, blk22] at this
          simpa [hα_ne] using this
        have hb12 : b12 = 0 := by
          have := congr_fun (congr_fun hdep_eq 1) 2
          simp [Matrix.mul_apply, Fin.sum_univ_four] at this; simp [XuJ0, Xv2, orbitXv, orbitDv, hb0, hb13, blk22] at this
          simpa [hα_ne] using this
        have hb03 : b03 ≠ 0 := fun h0 => hXv2_sq (by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
          simp [Xv2, orbitXv, orbitDv, hb0, h0, hb12, hb13, blk22])
        let D := centG b03 0 0 0
        obtain ⟨hD, hD_Xu⟩ := hG_cent b03 0 0 0 hb03
        have hDinv : IsUnit D⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hD.ringInverse
        let eD := conjEquiv D⁻¹ hDinv
        let V3 := V2.map eD.toLinearMap
        apply mat4Goal_of_conj V2 D⁻¹ hDinv
        have hdimV3 : Module.finrank ℂ V3 = 3 := by rw [show V3 = V2.map eD.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV2]
        have hvv3 : Module.finrank ℂ (prodSubspace V3) ≤ 4 := by
          rw [show V3 = V2.map eD.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv2
        have hNoRk1_3 : ∀ X ∈ V3, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1 := by
          rintro _ ⟨X, hX, rfl⟩ hrk1; apply hNoRk1_2 X hX
          change Module.finrank ℂ (LinearMap.range (eD X).mulVecLin) = 1 at hrk1
          rwa [finrank_range_conjEquiv] at hrk1
        have hXu3_mem : XuJ0 ∈ V3 := ⟨XuJ0, hXu2_mem, by
          change D⁻¹ * XuJ0 * D⁻¹⁻¹ = XuJ0; rw [Matrix.nonsing_inv_nonsing_inv D hD]; exact hD_Xu⟩
        have hXv3_mem : XvJ0 ∈ V3 := ⟨b03⁻¹ • Xv2, V2.smul_mem _ hXv2_mem, by
          apply mat_mul_left_injective hD
          change D * (D⁻¹ * (b03⁻¹ • Xv2) * D⁻¹⁻¹) = D * XvJ0
          rw [Matrix.nonsing_inv_nonsing_inv D hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hD, Matrix.one_mul, Matrix.smul_mul]
          ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]
          fin_cases i <;> fin_cases j <;>
            simp [D, centG, XvJ0, Xv2, orbitXv, orbitDv, hb0, hb12, hb13, blk22] <;>
            field_simp [hb03]⟩
        have hli_uv3 : LinearIndependent ℂ ![XuJ0, XvJ0] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          have ha0 : a 0 = 0 := by simpa [Fin.sum_univ_two, XuJ0, XvJ0] using congr_fun (congr_fun ha 1) 1
          have ha1 : a 1 = 0 := by simpa [Fin.sum_univ_two, XuJ0, XvJ0, ha0] using congr_fun (congr_fun ha 3) 2
          intro i; fin_cases i; exact ha0; exact ha1
        obtain ⟨Z0, hZ0_mem, hZ0_not⟩ : ∃ Z0 ∈ V3, Z0 ∉ Submodule.span ℂ (Set.range ![XuJ0, XvJ0]) := by
          by_contra hall; push Not at hall
          have := Submodule.finrank_mono (show V3 ≤ Submodule.span ℂ (Set.range ![XuJ0, XvJ0]) from hall)
          rw [finrank_span_eq_card hli_uv3, hdimV3] at this; simp at this
        let Z := Z0 - Z0 1 1 • XuJ0 - Z0 3 2 • XvJ0
        have hZ_mem : Z ∈ V3 := V3.sub_mem (V3.sub_mem hZ0_mem (V3.smul_mem _ hXu3_mem)) (V3.smul_mem _ hXv3_mem)
        have hZ_ne : Z ≠ 0 := fun h0 => hZ0_not (by
          rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨![Z0 1 1, Z0 3 2], ?_⟩
          ext i j; have hij := congr_fun (congr_fun h0 i) j; simp [Z, Fin.sum_univ_two] at hij ⊢; linear_combination -hij)
        exact mat4_case2b_jordanA_dimS3_two V3 hvv3 hNoRk1_3 Z hZ_ne
          (by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuJ0, XvJ0])
          (by simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; simp [XuJ0, XvJ0])
          hXu3_mem hXv3_mem hZ_mem

/-- **Case IIb Jordan type A (Complete)**: `Xu` has rank 2, `Xu^2 ≠ 0`, `Xu^3 ≠ 0`, `im Xu ⊓ ker Xu ≠ ⊥`,
    `Xv * Xu = 0`, `Xv^2 ≠ 0`, `im Xv ⊓ ker Xv ≠ ⊥`, and `¬ Case I` ⇒ `Mat4Goal V`! -/
private lemma mat4_case2b_jordanA_main (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hNoRk1 : ∀ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1)
    (Xu Xv : Matrix (Fin 4) (Fin 4) ℂ) (hXu : Xu ∈ V) (hXv : Xv ∈ V)
    (hXvXu : Xv * Xu = 0)
    (hrk_u : Module.finrank ℂ (LinearMap.range Xu.mulVecLin) = 2)
    (_hXu2 : Xu * Xu ≠ 0) (hXu3 : Xu * Xu * Xu ≠ 0)
    (hXv2 : Xv * Xv ≠ 0)
    (hmeet_u : LinearMap.range Xu.mulVecLin ⊓ LinearMap.ker Xu.mulVecLin ≠ ⊥)
    (hmeet_v : LinearMap.range Xv.mulVecLin ⊓ LinearMap.ker Xv.mulVecLin ≠ ⊥) :
    Mat4Goal V := by
  -- Step 1: Conjugate `lam⁻¹ • Xu` to `Xu0 = E11 + E03`!
  obtain ⟨e0, ⟨he0_im, he0_ker⟩, he0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet_u
  rcases he0_im with ⟨e3_raw, he3_raw⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker Xu.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Xu.mulVecLin
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
    rw [hrk_u, h4] at hrn; omega
  obtain ⟨e2, he2_ker, he2_not⟩ : ∃ e2 ∈ LinearMap.ker Xu.mulVecLin, e2 ∉ Submodule.span ℂ {e0} := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show LinearMap.ker Xu.mulVecLin ≤ Submodule.span ℂ {e0} from hall)
    rw [finrank_span_singleton he0_ne, hker_dim] at this; omega
  obtain ⟨w, hw_im, hw_not⟩ : ∃ w ∈ LinearMap.range Xu.mulVecLin, w ∉ Submodule.span ℂ {e0} := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show LinearMap.range Xu.mulVecLin ≤ Submodule.span ℂ {e0} from hall)
    rw [finrank_span_singleton he0_ne, hrk_u] at this; omega
  have hli_im : LinearIndependent ℂ ![e0, w] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha1 : a 1 = 0 := by
      by_contra h1; apply hw_not; rw [Submodule.mem_span_singleton]; refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
      ext i; have hi := congr_fun ha i; simp [Fin.sum_univ_two] at hi ⊢; apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination -hi
    have ha0 : a 0 = 0 := by simp [Fin.sum_univ_two, ha1] at ha; exact ha.resolve_right he0_ne
    intro i; fin_cases i; exact ha0; exact ha1
  have him_eq : LinearMap.range Xu.mulVecLin = Submodule.span ℂ (Set.range ![e0, w]) := by
    have hle : Submodule.span ℂ (Set.range ![e0, w]) ≤ LinearMap.range Xu.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exact ⟨e3_raw, he3_raw⟩; exact hw_im
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [finrank_span_eq_card hli_im, hrk_u]; simp
  have hXuw_mem : Xu *ᵥ w ∈ Submodule.span ℂ (Set.range ![e0, w]) := him_eq ▸ ⟨w, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hXuw_mem; rcases hXuw_mem with ⟨cw, hcw⟩
  let α := cw 0; let lam := cw 1
  have hXuw : Xu *ᵥ w = α • e0 + lam • w := by simpa [Fin.sum_univ_two, α, lam] using hcw.symm
  have hlam : lam ≠ 0 := by
    intro h0; apply hXu3; ext i j
    have hy_im : Xu *ᵥ Pi.single j 1 ∈ Submodule.span ℂ (Set.range ![e0, w]) := him_eq ▸ ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hy_im; rcases hy_im with ⟨cy, hcy⟩
    have h3 : (Xu * Xu * Xu) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hcy, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec_add, Matrix.mulVec_smul,
        show Xu *ᵥ e0 = 0 from he0_ker, hXuw, h0, zero_smul, add_zero, smul_zero, zero_add]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun h3 i
  let e1 : Fin 4 → ℂ := w + (α / lam) • e0
  have hXue1 : Xu *ᵥ e1 = lam • e1 := by
    dsimp only [e1]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, show Xu *ᵥ e0 = 0 from he0_ker, hXuw]
    ext i; simp; field_simp [hlam]; ring
  have he1_ne : e1 ≠ 0 := fun h0 => hw_not (by
    rw [Submodule.mem_span_singleton]; refine ⟨-(α / lam), ?_⟩
    ext i; have := congr_fun h0 i; simp [e1] at this ⊢; linear_combination -this)
  let e3 : Fin 4 → ℂ := lam • e3_raw
  have hXue3 : Xu *ᵥ e3 = lam • e0 := by
    dsimp only [e3]; rw [Matrix.mulVec_smul, show Xu *ᵥ e3_raw = e0 from he3_raw]
  let cols : Fin 4 → (Fin 4 → ℂ) := ![e0, e1, e2, e3]
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => cols j i
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hsum : c 0 • e0 + c 1 • e1 + c 2 • e2 + c 3 • e3 = 0 := by
      ext i; have hi := congr_fun hc i
      change (∑ j : Fin 4, P i j * c j) = 0 at hi
      simp [P, cols, Fin.sum_univ_four] at hi ⊢; linear_combination hi
    have hc1 : c 1 = 0 := by
      have h1 := congr_arg (fun v => Xu *ᵥ (Xu *ᵥ v)) hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
        show Xu *ᵥ e0 = 0 from he0_ker, show Xu *ᵥ e2 = 0 from he2_ker, hXue1, hXue3, smul_zero, zero_add, add_zero] at h1
      rw [smul_smul, smul_smul, mul_assoc] at h1
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right he1_ne)).resolve_right (mul_ne_zero hlam hlam)
    have hc3 : c 3 = 0 := by
      have h1 := congr_arg (Xu *ᵥ ·) hsum
      simp only [hc1, zero_smul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
        show Xu *ᵥ e0 = 0 from he0_ker, show Xu *ᵥ e2 = 0 from he2_ker, hXue3, smul_zero, zero_add] at h1
      rw [smul_smul] at h1
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right he0_ne)).resolve_right hlam
    have hc2 : c 2 = 0 := by
      by_contra h2; apply he2_not; rw [Submodule.mem_span_singleton]; refine ⟨-(c 2)⁻¹ * c 0, ?_⟩
      ext i; have hi := congr_fun hsum i; simp [hc1, hc3] at hi ⊢; apply mul_left_cancel₀ h2; field_simp [h2]; linear_combination -hi
    have hc0 : c 0 = 0 := by
      simp [hc1, hc2, hc3] at hsum; exact hsum.resolve_right he0_ne
    ext j; fin_cases j; exact hc0; exact hc1; exact hc2; exact hc3
  have hP_det : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨x, hx_ne, hx0⟩
    exact hx_ne (hP_inj (by change P *ᵥ x = P *ᵥ 0; rw [hx0, Matrix.mulVec_zero]))
  have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP_det.ringInverse
  let e := conjEquiv P⁻¹ hPinv
  let V1 := V.map e.toLinearMap
  apply mat4Goal_of_conj V P⁻¹ hPinv
  have hdimV1 : Module.finrank ℂ V1 = 3 := by rw [show V1 = V.map e.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV]
  have hvv1 : Module.finrank ℂ (prodSubspace V1) ≤ 4 := by
    rw [show V1 = V.map e.toLinearMap from rfl, prodSubspace_map_conjEquiv, LinearEquiv.finrank_map_eq]; exact hvv
  have hNoRk1_1 : ∀ X ∈ V1, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1 := by
    rintro _ ⟨X, hX, rfl⟩ hrk1; apply hNoRk1 X hX
    change Module.finrank ℂ (LinearMap.range (e X).mulVecLin) = 1 at hrk1
    rwa [finrank_range_conjEquiv] at hrk1
  have hXu0_mem : XuJ0 ∈ V1 := ⟨lam⁻¹ • Xu, V.smul_mem _ hXu, by
    apply mat_mul_left_injective hP_det
    change P * (P⁻¹ * (lam⁻¹ • Xu) * P⁻¹⁻¹) = P * XuJ0
    rw [Matrix.nonsing_inv_nonsing_inv P hP_det, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mul, Matrix.smul_mul]
    ext i j
    have hL : (lam⁻¹ • (Xu * P)) i j = lam⁻¹ * (Xu *ᵥ cols j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
    rw [hL]
    fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, show Xu *ᵥ e0 = 0 from he0_ker, XuJ0]
    · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, hXue1, XuJ0, P]; field_simp [hlam]
    · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, show Xu *ᵥ e2 = 0 from he2_ker, XuJ0]
    · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, hXue3, XuJ0, P]; field_simp [hlam]⟩
  -- Step 2: `Xv1 := e Xv = blk22 0 Bv 0 Dv` with `Dv ≠ 0` and `Dv.det = 0`!
  let Xv1 := e Xv
  have hXv1_mem : Xv1 ∈ V1 := ⟨Xv, hXv, rfl⟩
  have hXv1Xu0 : Xv1 * XuJ0 = 0 := by
    have h1 : e (Xv * (lam⁻¹ • Xu)) = 0 := by rw [Matrix.mul_smul, hXvXu, smul_zero, map_zero]
    rw [conjEquiv_mul] at h1
    have h2 : e (lam⁻¹ • Xu) = XuJ0 := by
      apply mat_mul_left_injective hP_det
      change P * (P⁻¹ * (lam⁻¹ • Xu) * P⁻¹⁻¹) = P * XuJ0
      rw [Matrix.nonsing_inv_nonsing_inv P hP_det, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mul, Matrix.smul_mul]
      ext i j
      have hL : (lam⁻¹ • (Xu * P)) i j = lam⁻¹ * (Xu *ᵥ cols j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
      rw [hL]; fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, show Xu *ᵥ e0 = 0 from he0_ker, XuJ0]
      · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, hXue1, XuJ0, P]; field_simp [hlam]
      · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, show Xu *ᵥ e2 = 0 from he2_ker, XuJ0]
      · simp [Matrix.mul_apply, Fin.sum_univ_four]; simp [cols, hXue3, XuJ0, P]; field_simp [hlam]
    rwa [h2] at h1
  have hXv1_c01 : ∀ i : Fin 4, Xv1 i 0 = 0 ∧ Xv1 i 1 = 0 := fun i => ⟨by
    have hmul := congr_fun (congr_fun hXv1Xu0 i) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul, by
    have hmul := congr_fun (congr_fun hXv1Xu0 i) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at hmul; simpa [XuJ0] using hmul⟩
  let Bv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xv1 ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
  let Dv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => Xv1 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  have hXv1_blk : Xv1 = blk22 0 Bv 0 Dv := by
    rw [eq_blk22 Xv1, blk22_eq_iff]
    refine ⟨?_, rfl, ?_, rfl⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [(hXv1_c01 _).1, (hXv1_c01 _).2])
  have hXv1_sq : Xv1 * Xv1 ≠ 0 := fun h0 => hXv2 (e.injective (by rw [conjEquiv_mul, map_zero]; exact h0))
  have hDv_ne : Dv ≠ 0 := fun h0 => hXv1_sq (by rw [hXv1_blk, h0, blk22_mul]; simp [blk22_zero])
  have hDv_det : Dv.det = 0 := by
    obtain ⟨w0, ⟨⟨x0, hx0⟩, hw0_ker⟩, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet_v
    let y := P⁻¹ *ᵥ w0
    have hy_ne : y ≠ 0 := fun h0 => hw0_ne (by
      have := congr_arg (P *ᵥ ·) h0; simpa [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_det] using this)
    have hy_im : y = Xv1 *ᵥ (P⁻¹ *ᵥ x0) := by
      dsimp only [y]; rw [← hx0]; change P⁻¹ *ᵥ (Xv *ᵥ x0) = (P⁻¹ * Xv * P⁻¹⁻¹) *ᵥ (P⁻¹ *ᵥ x0)
      rw [Matrix.nonsing_inv_nonsing_inv P hP_det, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_det, Matrix.mul_one]
    have hy_ker : Xv1 *ᵥ y = 0 := by
      change (P⁻¹ * Xv * P⁻¹⁻¹) *ᵥ (P⁻¹ *ᵥ w0) = 0
      rw [Matrix.nonsing_inv_nonsing_inv P hP_det, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hP_det, Matrix.mul_one, ← Matrix.mulVec_mulVec, show Xv *ᵥ w0 = 0 from hw0_ker, Matrix.mulVec_zero]
    exact mat4_case2b_jordanA_dv_det_zero Xv1 Bv Dv hXv1_c01 hXv1_blk y (P⁻¹ *ᵥ x0) hy_ne hy_im hy_ker
  exact mat4_case2b_jordanA_after_blk V1 hdimV1 hvv1 hNoRk1_1 hXu0_mem Xv1 hXv1_mem Bv Dv hXv1_blk hXv1_sq hDv_ne hDv_det

/-- Helper: `dim range Mᵀ.mulVecLin ≤ dim range M.mulVecLin` for any `4 × 4` complex matrix `M`. -/
private lemma finrank_range_transpose_le_mat4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin) ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  let ev : (Fin 4 → ℂ) →ₗ[ℂ] (LinearMap.range M.mulVecLin →ₗ[ℂ] ℂ) :=
    { toFun := fun v =>
        { toFun := fun w => v ⬝ᵥ w.val, map_add' := fun _ _ => dotProduct_add _ _ _,
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
  have hker_eq : LinearMap.ker Mᵀ.mulVecLin = LinearMap.ker ev := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff]
    constructor
    · intro h0 ⟨_, ⟨x, rfl⟩⟩
      change v ⬝ᵥ (M *ᵥ x) = 0
      have hdot : v ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ v) ⬝ᵥ x := by
        simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot, show Mᵀ *ᵥ v = 0 from h0, zero_dotProduct]
    · intro h0; ext j
      have h1 := h0 ⟨M *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
      change v ⬝ᵥ (M *ᵥ Pi.single j 1) = 0 at h1
      have hdot : v ⬝ᵥ (M *ᵥ Pi.single j 1) = (Mᵀ *ᵥ v) j := by
        simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      change (Mᵀ *ᵥ v) j = 0; rw [← hdot]; exact h1
  have hrn1 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker ev
  have hle_ev : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
    have h1 := Submodule.finrank_le (LinearMap.range ev)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1; exact h1
  rw [hker_eq] at hrn1; omega

private lemma finrank_range_transpose_mat4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin) = Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
  le_antisymm (finrank_range_transpose_le_mat4 M)
    (by have h := finrank_range_transpose_le_mat4 Mᵀ; rwa [Matrix.transpose_transpose] at h)

private lemma inf_ker_eq_bot_iff_finrank_sq (M : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.range M.mulVecLin ⊓ LinearMap.ker M.mulVecLin = ⊥ ↔
      Module.finrank ℂ (LinearMap.range (M * M).mulVecLin) = Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  let f : LinearMap.range M.mulVecLin →ₗ[ℂ] (Fin 4 → ℂ) := M.mulVecLin.domRestrict (LinearMap.range M.mulVecLin)
  have hrg : LinearMap.range f = LinearMap.range (M * M).mulVecLin := by
    ext y; constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨x, by change (M * M) *ᵥ x = M *ᵥ (M *ᵥ x); rw [Matrix.mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨M *ᵥ x, ⟨x, rfl⟩⟩, by change M *ᵥ (M *ᵥ x) = (M * M) *ᵥ x; rw [Matrix.mulVec_mulVec]⟩
  have hker : (LinearMap.ker f).map (LinearMap.range M.mulVecLin).subtype =
      LinearMap.range M.mulVecLin ⊓ LinearMap.ker M.mulVecLin := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨w, hw⟩, hw0, rfl⟩; exact ⟨hw, hw0⟩
    · rintro ⟨hw1, hw2⟩; exact ⟨⟨y, hw1⟩, hw2, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hfin_k := (Submodule.equivMapOfInjective (LinearMap.range M.mulVecLin).subtype Subtype.val_injective (LinearMap.ker f)).finrank_eq
  rw [hrg] at hrn; rw [hker] at hfin_k
  constructor
  · intro hbot; rw [hbot, finrank_bot] at hfin_k; omega
  · intro heq; exact Submodule.finrank_eq_zero.mp (by omega)

/-- **Master `M_4(ℂ)` Trichotomy (`mat4_dim3_vv_le4_trichotomy`)**:
    Every `3`-dimensional subspace `V ≤ M_4(ℂ)` with `dim (V · V) ≤ 4` containing nonzero
    `Xu, Xv ∈ V` with `Xv * Xu = 0` EITHER contains nonzero `A, B ∈ V` with `A * B = 0 ∧ B * A = 0`
    OR lies in the exact conjugation-invariant `ω`-Koszul orbit `IsOmegaKoszulSpace V`! -/
private lemma mat4_dim3_vv_le4_trichotomy (V : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hdimV : Module.finrank ℂ V = 3)
    (hvv : Module.finrank ℂ (prodSubspace V) ≤ 4)
    (hZero : ∃ Xu Xv : Matrix (Fin 4) (Fin 4) ℂ, Xu ∈ V ∧ Xv ∈ V ∧ Xu ≠ 0 ∧ Xv ≠ 0 ∧ Xv * Xu = 0) :
    Mat4Goal V := by
  by_cases hRk1 : ∃ X ∈ V, Module.finrank ℂ (LinearMap.range X.mulVecLin) = 1
  · exact Or.inl (mat4_case1_main V hdimV hvv hRk1)
  · push Not at hRk1
    rcases hZero with ⟨Xu, Xv, hXu, hXv, hXu_ne, hXv_ne, hXvXu⟩
    -- Prove `rank Xu = 2` and `rank Xv = 2`!
    have hpos_of_ne : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M ≠ 0 → 0 < Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
      intro M hM; by_contra h0; push Not at h0
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      apply hM; ext i j
      have hm : (M *ᵥ Pi.single j 1) ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hm; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hm i
    have him_le_ker : LinearMap.range Xu.mulVecLin ≤ LinearMap.ker Xv.mulVecLin := by
      rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
      change Xv *ᵥ (Xu *ᵥ x) = 0; rw [Matrix.mulVec_mulVec, hXvXu, Matrix.zero_mulVec]
    have hsum_rk : Module.finrank ℂ (LinearMap.range Xu.mulVecLin) + Module.finrank ℂ (LinearMap.range Xv.mulVecLin) ≤ 4 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Xv.mulVecLin
      have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
      have hle := Submodule.finrank_mono him_le_ker; omega
    have hpos_u := hpos_of_ne Xu hXu_ne
    have hpos_v := hpos_of_ne Xv hXv_ne
    have hrk_u : Module.finrank ℂ (LinearMap.range Xu.mulVecLin) = 2 := by
      have := hRk1 Xu hXu; have := hRk1 Xv hXv; omega
    have hrk_v : Module.finrank ℂ (LinearMap.range Xv.mulVecLin) = 2 := by
      have := hRk1 Xu hXu; have := hRk1 Xv hXv; omega
    by_cases hXu2 : Xu * Xu = 0
    · exact Or.inl ⟨Xu, Xu, hXu, hXu, hXu_ne, hXu_ne, hXu2, hXu2⟩
    · by_cases hXv2 : Xv * Xv = 0
      · exact Or.inl ⟨Xv, Xv, hXv, hXv, hXv_ne, hXv_ne, hXv2, hXv2⟩
      · by_cases hdisj_u : LinearMap.range Xu.mulVecLin ⊓ LinearMap.ker Xu.mulVecLin = ⊥
        · exact Or.inl (mat4_case2a_main V hdimV hvv hRk1 Xu Xv hXu hXv hXvXu hrk_u hXv_ne hdisj_u)
        · -- Prepare transpose `Vt = V.map (transposeEquiv 4)` for `Xvᵀ` symmetry!
          let et := transposeEquiv 4
          let Vt := V.map et.toLinearMap
          have hdimVt : Module.finrank ℂ Vt = 3 := by rw [show Vt = V.map et.toLinearMap from rfl, LinearEquiv.finrank_map_eq, hdimV]
          have hvvt : Module.finrank ℂ (prodSubspace Vt) ≤ 4 := by
            rw [show Vt = V.map et.toLinearMap from rfl, prodSubspace_map_transpose, LinearEquiv.finrank_map_eq]; exact hvv
          have hRk1_t : ∀ X ∈ Vt, Module.finrank ℂ (LinearMap.range X.mulVecLin) ≠ 1 := by
            rintro _ ⟨X, hX, rfl⟩; rw [show et.toLinearMap X = Xᵀ from rfl, finrank_range_transpose_mat4]; exact hRk1 X hX
          have hXvT_mem : Xvᵀ ∈ Vt := ⟨Xv, hXv, rfl⟩
          have hXuT_mem : Xuᵀ ∈ Vt := ⟨Xu, hXu, rfl⟩
          have hXuTXvT : Xuᵀ * Xvᵀ = 0 := by rw [← Matrix.transpose_mul, hXvXu, Matrix.transpose_zero]
          have hrk_vT : Module.finrank ℂ (LinearMap.range Xvᵀ.mulVecLin) = 2 := by rw [finrank_range_transpose_mat4, hrk_v]
          have hXuT_ne : Xuᵀ ≠ 0 := fun h0 => hXu_ne (by simpa using congr_arg Matrix.transpose h0)
          have hdisj_v_iff : LinearMap.range Xvᵀ.mulVecLin ⊓ LinearMap.ker Xvᵀ.mulVecLin = ⊥ ↔
              LinearMap.range Xv.mulVecLin ⊓ LinearMap.ker Xv.mulVecLin = ⊥ := by
            rw [inf_ker_eq_bot_iff_finrank_sq, inf_ker_eq_bot_iff_finrank_sq, ← Matrix.transpose_mul,
              finrank_range_transpose_mat4, finrank_range_transpose_mat4]
          by_cases hdisj_v : LinearMap.range Xv.mulVecLin ⊓ LinearMap.ker Xv.mulVecLin = ⊥
          · exact mat4Goal_of_transpose V (Or.inl (mat4_case2a_main Vt hdimVt hvvt hRk1_t Xvᵀ Xuᵀ
              hXvT_mem hXuT_mem hXuTXvT hrk_vT hXuT_ne (hdisj_v_iff.mpr hdisj_v)))
          · by_cases hXu3 : Xu * Xu * Xu ≠ 0
            · exact mat4_case2b_jordanA_main V hdimV hvv hRk1 Xu Xv hXu hXv hXvXu hrk_u hXu2 hXu3 hXv2 hdisj_u hdisj_v
            · push Not at hXu3
              by_cases hXv3 : Xv * Xv * Xv ≠ 0
              · have hXvT2 : Xvᵀ * Xvᵀ ≠ 0 := fun h0 => hXv2 (by have := congr_arg Matrix.transpose h0; simpa [Matrix.transpose_mul] using this)
                have hXvT3 : Xvᵀ * Xvᵀ * Xvᵀ ≠ 0 := fun h0 => hXv3 (by
                  have := congr_arg Matrix.transpose h0; simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this)
                have hXuT2 : Xuᵀ * Xuᵀ ≠ 0 := fun h0 => hXu2 (by have := congr_arg Matrix.transpose h0; simpa [Matrix.transpose_mul] using this)
                have hdisj_u_t : LinearMap.range Xuᵀ.mulVecLin ⊓ LinearMap.ker Xuᵀ.mulVecLin ≠ ⊥ := by
                  intro h0; apply hdisj_u
                  rw [inf_ker_eq_bot_iff_finrank_sq] at h0 ⊢
                  rw [← Matrix.transpose_mul, finrank_range_transpose_mat4, finrank_range_transpose_mat4] at h0; exact h0
                exact mat4Goal_of_transpose V (mat4_case2b_jordanA_main Vt hdimVt hvvt hRk1_t Xvᵀ Xuᵀ
                  hXvT_mem hXuT_mem hXuTXvT hrk_vT hXvT2 hXvT3 hXuT2 (mt hdisj_v_iff.mp hdisj_v) hdisj_u_t)
              · push Not at hXv3
                exact Or.inl (mat4_case2b_jordanB_main V hdimV hvv Xu Xv hXu hXv hXvXu hrk_u hXu2 hXu3 hXv2 hXv3)

/-! #### Direct `G_4(h^!)` Transfer-Operator Duality Bridge & Flagship Theorems P2-C -/

/-- Helper: contracting the first site of `Ψ ∈ G_4(g)` with `z : Qudit 3` lands in `G_3(g)`. -/
private lemma contractFirst4_mem_gs3 (g : TwoQuditOp 3) (z : Qudit 3)
    (Ψ : QState 3 (Fin 4)) (hΨ : Ψ ∈ GroundSpace1DOpenQ g 4) :
    (fun s : Fin 3 → Fin 3 => ∑ a : Fin 3, z a * Ψ ![a, s 0, s 1, s 2]) ∈ GroundSpace1DOpenQ g 3 := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff g hne]; intro t
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hcomb : sliceQ (fun s : Fin 3 → Fin 3 => ∑ a : Fin 3, z a * Ψ ![a, s 0, s 1, s 2]) 0 1 t =
        ∑ a : Fin 3, z a • sliceQ Ψ (1 : Fin 4) 2 ![a, 0, 0, t 2] := by
      ext ⟨p, q⟩; simp only [sliceQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_; congr 1
      apply congr_arg Ψ; ext k; fin_cases k <;> rfl
    rw [show (⟨↑(0 : Fin 3) + 1, hi⟩ : Fin 3) = 1 from rfl, hcomb]
    exact Submodule.sum_mem _ fun a _ => (opKerQ g).smul_mem _
      ((applyTwoSiteQ_eq_zero_iff g (by decide : (1 : Fin 4) ≠ 2) Ψ).mp (hΨ 1 (by omega)) ![a, 0, 0, t 2])
  · have hcomb : sliceQ (fun s : Fin 3 → Fin 3 => ∑ a : Fin 3, z a * Ψ ![a, s 0, s 1, s 2]) 1 2 t =
        ∑ a : Fin 3, z a • sliceQ Ψ (2 : Fin 4) 3 ![a, t 0, 0, 0] := by
      ext ⟨p, q⟩; simp only [sliceQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_; congr 1
      apply congr_arg Ψ; ext k; fin_cases k <;> rfl
    rw [show (⟨↑(1 : Fin 3) + 1, hi⟩ : Fin 3) = 2 from rfl, hcomb]
    exact Submodule.sum_mem _ fun a _ => (opKerQ g).smul_mem _
      ((applyTwoSiteQ_eq_zero_iff g (by decide : (2 : Fin 4) ≠ 3) Ψ).mp (hΨ 2 (by omega)) ![a, t 0, 0, 0])

/-- Helper: contracting the last site of `Ψ ∈ G_4(g)` with `v : Qudit 3` lands in `G_3(g)`. -/
private lemma contractLast4_mem_gs3 (g : TwoQuditOp 3) (v : Qudit 3)
    (Ψ : QState 3 (Fin 4)) (hΨ : Ψ ∈ GroundSpace1DOpenQ g 4) :
    (fun s : Fin 3 → Fin 3 => ∑ d : Fin 3, v d * Ψ ![s 0, s 1, s 2, d]) ∈ GroundSpace1DOpenQ g 3 := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff g hne]; intro t
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hcomb : sliceQ (fun s : Fin 3 → Fin 3 => ∑ d : Fin 3, v d * Ψ ![s 0, s 1, s 2, d]) 0 1 t =
        ∑ d : Fin 3, v d • sliceQ Ψ (0 : Fin 4) 1 ![0, 0, t 2, d] := by
      ext ⟨p, q⟩; simp only [sliceQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun d _ => ?_; congr 1
      apply congr_arg Ψ; ext k; fin_cases k <;> rfl
    rw [show (⟨↑(0 : Fin 3) + 1, hi⟩ : Fin 3) = 1 from rfl, hcomb]
    exact Submodule.sum_mem _ fun d _ => (opKerQ g).smul_mem _
      ((applyTwoSiteQ_eq_zero_iff g (by decide : (0 : Fin 4) ≠ 1) Ψ).mp (hΨ 0 (by omega)) ![0, 0, t 2, d])
  · have hcomb : sliceQ (fun s : Fin 3 → Fin 3 => ∑ d : Fin 3, v d * Ψ ![s 0, s 1, s 2, d]) 1 2 t =
        ∑ d : Fin 3, v d • sliceQ Ψ (1 : Fin 4) 2 ![t 0, 0, 0, d] := by
      ext ⟨p, q⟩; simp only [sliceQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun d _ => ?_; congr 1
      apply congr_arg Ψ; ext k; fin_cases k <;> rfl
    rw [show (⟨↑(1 : Fin 3) + 1, hi⟩ : Fin 3) = 2 from rfl, hcomb]
    exact Submodule.sum_mem _ fun d _ => (opKerQ g).smul_mem _
      ((applyTwoSiteQ_eq_zero_iff g (by decide : (1 : Fin 4) ≠ 2) Ψ).mp (hΨ 1 (by omega)) ![t 0, 0, 0, d])

/-- Helper: fixing the last site of `Ψ ∈ G_4(g)` to `d : Fin 3` lands in `G_3(g)`. -/
private lemma fixLast4_mem_gs3 (g : TwoQuditOp 3) (d : Fin 3)
    (Ψ : QState 3 (Fin 4)) (hΨ : Ψ ∈ GroundSpace1DOpenQ g 4) :
    (fun s : Fin 3 → Fin 3 => Ψ ![s 0, s 1, s 2, d]) ∈ GroundSpace1DOpenQ g 3 := by
  convert contractLast4_mem_gs3 g (Pi.single d 1) Ψ hΨ using 1
  ext s; rw [Finset.sum_eq_single d]
  · simp [Pi.single_eq_same]
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Helper: fixing the first two sites of `Ψ ∈ G_4(g)` to `(p, q)` lands in `opKerQ g`. -/
private lemma fixFirstTwo4_mem_opKerQ (g : TwoQuditOp 3) (p q : Fin 3)
    (Ψ : QState 3 (Fin 4)) (hΨ : Ψ ∈ GroundSpace1DOpenQ g 4) :
    (fun ab : Fin 3 × Fin 3 => Ψ ![p, q, ab.1, ab.2]) ∈ opKerQ g := by
  have h1 := (applyTwoSiteQ_eq_zero_iff g (by decide : (2 : Fin 4) ≠ 3) Ψ).mp (hΨ 2 (by omega)) ![p, q, 0, 0]
  convert h1 using 1
  ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg Ψ; ext k; fin_cases k <;> rfl

/-- **Core Bridge for P2-C**: When `dim opKerQ h = 5`, `dim G_3(h) = 7`, `¬ LeftSing3 (koszulDualOp h)`,
    and `dim G_4(koszulDualOp h) = 4`, the transfer-operator duality bridge plus `mat4_dim3_vv_le4_trichotomy`
    classifies `h` into EITHER a period-2 product state OR the exact `GL_3(ℂ)`-orbit of `hOmegaKoszul`! -/
private lemma qutrit_dimK_five_g3_seven_noLeftSing_g4_four_classify (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 7)
    (hNoL : ¬ LeftSing3 (koszulDualOp h))
    (hg4D : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) = 4) :
    (∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h) ∨
    (∃ E : Matrix (Fin 3) (Fin 3) ℂ, IsUnit E.det ∧ opKerQ (localBasisOp3 h E) = opKerQ hOmegaKoszul) := by
  let g := koszulDualOp h
  have hdimR : Module.finrank ℂ (opKerQ g) = 4 := by
    rw [opKerQ_koszulDualOp]; have := finrank_opKerQ_add_rowSpaceQ h; omega
  have hdim3D : Module.finrank ℂ (GroundSpace1DOpenQ g 3) = 4 := by
    dsimp only [g]; have := finrank_g3_eq_three_add_dual h hdimK; omega
  -- Extract `z₀ : Qudit 3` with `cF : G_3(g) →ₗ[ℂ] opKerQ g` injective (hence bijective)!
  simp only [LeftSing3, not_forall, not_exists, not_and] at hNoL
  rcases hNoL with ⟨z₀, hz₀_inj⟩
  let cF : GroundSpace1DOpenQ g 3 →ₗ[ℂ] opKerQ g :=
    { toFun := fun Φ => ⟨fun ab => ∑ a : Fin 3, z₀ a * Φ.val ![a, ab.1, ab.2], by
        have hcomb : (fun ab : Fin 3 × Fin 3 => ∑ a : Fin 3, z₀ a * Φ.val ![a, ab.1, ab.2]) =
            ∑ a : Fin 3, z₀ a • (fun ab : Fin 3 × Fin 3 => Φ.val ![a, ab.1, ab.2]) := by
          ext ab; simp [Finset.sum_apply]
        rw [hcomb]; exact Submodule.sum_mem _ fun a _ => (opKerQ g).smul_mem _
          (sliceSpanR3_le_opKerQ g (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩))⟩
      map_add' := fun _ _ => Subtype.ext (by ext ab; simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun α _ => Subtype.ext (by
        ext ab; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring) }
  have hcF_inj : Function.Injective cF := by
    rw [injective_iff_map_eq_zero]; intro Φ h0; by_contra hne
    exact hz₀_inj Φ.val Φ.2 (fun h => hne (Subtype.ext h)) (congr_arg Subtype.val h0)
  have hcF_surj : Function.Surjective cF := by
    have hrn := LinearMap.finrank_range_add_finrank_ker cF
    rw [LinearMap.ker_eq_bot.mpr hcF_inj, finrank_bot, add_zero, hdim3D] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  -- Define `cF4 : G_4(g) →ₗ[ℂ] G_3(g)` and show it is bijective (`e4 : G_4(g) ≃ₗ[ℂ] G_3(g)`)!
  let cF4 : GroundSpace1DOpenQ g 4 →ₗ[ℂ] GroundSpace1DOpenQ g 3 :=
    { toFun := fun Ψ => ⟨fun s => ∑ a : Fin 3, z₀ a * Ψ.val ![a, s 0, s 1, s 2],
        contractFirst4_mem_gs3 g z₀ Ψ.val Ψ.2⟩
      map_add' := fun _ _ => Subtype.ext (by ext s; simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun α _ => Subtype.ext (by
        ext s; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring) }
  have hcF4_inj : Function.Injective cF4 := by
    rw [injective_iff_map_eq_zero]; intro Ψ h0
    apply Subtype.ext; ext s
    have hsd : (⟨fun t => Ψ.val ![t 0, t 1, t 2, s 3], fixLast4_mem_gs3 g (s 3) Ψ.val Ψ.2⟩ : GroundSpace1DOpenQ g 3) = 0 :=
      hcF_inj (Subtype.ext (by
        ext ⟨b, c⟩; have h1 := congr_fun (congr_arg Subtype.val h0) ![b, c, s 3]
        simpa [cF, cF4] using h1))
    have hval := congr_fun (congr_arg Subtype.val hsd) ![s 0, s 1, s 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hval
    have hseq : ![s 0, s 1, s 2, s 3] = s := by ext k; fin_cases k <;> rfl
    simpa [hseq] using hval
  have hcF4_surj : Function.Surjective cF4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker cF4
    rw [LinearMap.ker_eq_bot.mpr hcF4_inj, finrank_bot, add_zero, hg4D] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let e4 : GroundSpace1DOpenQ g 4 ≃ₗ[ℂ] GroundSpace1DOpenQ g 3 :=
    LinearEquiv.ofBijective cF4 ⟨hcF4_inj, hcF4_surj⟩
  -- Define transfer operators `T : Qudit 3 →ₗ[ℂ] (G_3(g) →ₗ[ℂ] G_3(g))` and matrices `X v := (toMatrix b3 b3 (T v))ᵀ`!
  let cR4 : Qudit 3 →ₗ[ℂ] (GroundSpace1DOpenQ g 4 →ₗ[ℂ] GroundSpace1DOpenQ g 3) :=
    { toFun := fun v =>
        { toFun := fun Ψ => ⟨fun s => ∑ d : Fin 3, v d * Ψ.val ![s 0, s 1, s 2, d],
            contractLast4_mem_gs3 g v Ψ.val Ψ.2⟩
          map_add' := fun _ _ => Subtype.ext (by ext s; simp [mul_add, Finset.sum_add_distrib])
          map_smul' := fun α _ => Subtype.ext (by
            ext s; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by ext s; simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun α _ => LinearMap.ext fun _ => Subtype.ext (by
        ext s; simp only [LinearMap.smul_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring) }
  let T : Qudit 3 →ₗ[ℂ] (GroundSpace1DOpenQ g 3 →ₗ[ℂ] GroundSpace1DOpenQ g 3) :=
    { toFun := fun v => (cR4 v).comp e4.symm.toLinearMap
      map_add' := fun u v => LinearMap.ext fun Φ => by simp [map_add]
      map_smul' := fun α v => LinearMap.ext fun Φ => by simp [map_smul] }
  let b3 : Module.Basis (Fin 4) ℂ (GroundSpace1DOpenQ g 3) := Module.finBasisOfFinrankEq ℂ _ hdim3D
  let toMat : (GroundSpace1DOpenQ g 3 →ₗ[ℂ] GroundSpace1DOpenQ g 3) ≃ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
    LinearMap.toMatrix b3 b3
  let X : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun v => (toMat (T v))ᵀ
      map_add' := fun u v => by simp [map_add, Matrix.transpose_add]
      map_smul' := fun α v => by simp [map_smul, Matrix.transpose_smul] }
  have hcF_apply : ∀ (Φ : GroundSpace1DOpenQ g 3) (ab : Fin 3 × Fin 3),
      (cF Φ).val ab = ∑ x : Fin 3, z₀ x * Φ.val ![x, ab.1, ab.2] := fun _ _ => rfl
  have hcF4_apply : ∀ (Ψ : GroundSpace1DOpenQ g 4) (s : Fin 3 → Fin 3),
      (cF4 Ψ).val s = ∑ x : Fin 3, z₀ x * Ψ.val ![x, s 0, s 1, s 2] := fun _ _ => rfl
  have hT_apply : ∀ (v : Qudit 3) (Φ : GroundSpace1DOpenQ g 3) (s : Fin 3 → Fin 3),
      (T v Φ).val s = ∑ d : Fin 3, v d * (e4.symm Φ).val ![s 0, s 1, s 2, d] := fun _ _ _ => rfl
  -- Key two-step identity: `cF (T (Pi.single a 1) (T (Pi.single b 1) Φ)) (p, q) = (e4.symm Φ) ![p, q, a, b]`!
  have htwo_step : ∀ (a b p q : Fin 3) (Φ : GroundSpace1DOpenQ g 3),
      (cF (T (Pi.single a 1) (T (Pi.single b 1) Φ))).val (p, q) = (e4.symm Φ).val ![p, q, a, b] := by
    intro a b p q Φ
    let Φ₁ := T (Pi.single b 1) Φ
    have hΦ₁_val : ∀ r s t : Fin 3, Φ₁.val ![r, s, t] = (e4.symm Φ).val ![r, s, t, b] := fun r s t => by
      dsimp only [Φ₁]; rw [hT_apply]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.sum_eq_single b]
      · simp [Pi.single_eq_same]
      · intro d _ hd; simp [Pi.single_eq_of_ne hd]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hT2_val : ∀ x r s : Fin 3, (T (Pi.single a 1) Φ₁).val ![x, r, s] = (e4.symm Φ₁).val ![x, r, s, a] := fun x r s => by
      rw [hT_apply]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_eq_same]
      · intro d _ hd; simp [Pi.single_eq_of_ne hd]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hcF4_Ψ₂ : ∀ r s t : Fin 3, ∑ x : Fin 3, z₀ x * (e4.symm Φ₁).val ![x, r, s, t] = Φ₁.val ![r, s, t] := fun r s t => by
      have h1 : cF4 (e4.symm Φ₁) = Φ₁ := e4.apply_symm_apply Φ₁
      simpa [hcF4_apply] using congr_fun (congr_arg Subtype.val h1) ![r, s, t]
    change (cF (T (Pi.single a 1) Φ₁)).val (p, q) = (e4.symm Φ).val ![p, q, a, b]
    rw [hcF_apply]
    simp_rw [hT2_val, hcF4_Ψ₂, hΦ₁_val]
  -- Define `Λ : TwoQudit 3 →ₗ[ℂ] M_4(ℂ)` sending `P ↦ ∑ a b, P (a, b) • (X e_b * X e_a)`!
  let Λ : TwoQudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun P => ∑ p : Fin 3 × Fin 3, P p • (X (Pi.single p.2 1) * X (Pi.single p.1 1))
      map_add' := fun P Q => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun α P => by simp [Finset.smul_sum, smul_smul] }
  have hΛ_tensor : ∀ u v : Qudit 3, Λ (tensorVecQ u v) = X v * X u := fun u v => by
    have hu : u = ∑ a : Fin 3, u a • Pi.single a 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ b : Fin 3, v b • Pi.single b 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, hv, map_sum, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, tensorVecQ]
  -- Prove `LinearMap.ker Λ = opKerQ h`!
  have hker_Λ : LinearMap.ker Λ = opKerQ h := by
    ext P; rw [LinearMap.mem_ker, mem_opKerQ_iff_forall_rowSpaceQ]
    have hΛ_eq : Λ P = (toMat (∑ p : Fin 3 × Fin 3, P p • ((T (Pi.single p.1 1)).comp (T (Pi.single p.2 1)))))ᵀ := by
      simp only [Λ, X, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Matrix.transpose_sum, Matrix.transpose_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [LinearMap.toMatrix_comp b3 b3 b3, Matrix.transpose_mul]
    have hΛ_iff : Λ P = 0 ↔ ∀ (Φ : GroundSpace1DOpenQ g 3) (p q : Fin 3),
        ∑ ab : Fin 3 × Fin 3, P ab * (e4.symm Φ).val ![p, q, ab.1, ab.2] = 0 := by
      rw [hΛ_eq]
      constructor
      · intro h0 Φ p q
        have hT0 : ∑ ab : Fin 3 × Fin 3, P ab • ((T (Pi.single ab.1 1)).comp (T (Pi.single ab.2 1))) = 0 :=
          toMat.injective (by rw [map_zero]; exact Matrix.transpose_eq_zero.mp h0)
        have hΦ0 : (cF ((∑ ab : Fin 3 × Fin 3, P ab • ((T (Pi.single ab.1 1)).comp (T (Pi.single ab.2 1)))) Φ)).val (p, q) = 0 := by
          rw [hT0]; simp
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul,
          Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hΦ0
        simpa [htwo_step] using hΦ0
      · intro hall
        have hT0 : ∑ ab : Fin 3 × Fin 3, P ab • ((T (Pi.single ab.1 1)).comp (T (Pi.single ab.2 1))) = 0 := by
          apply LinearMap.ext; intro Φ; apply hcF_inj; apply Subtype.ext; ext ⟨p, q⟩
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply,
            map_sum, map_smul, map_zero, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
            Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          simpa [htwo_step] using hall Φ p q
        rw [hT0, map_zero, Matrix.transpose_zero]
    rw [hΛ_iff]
    constructor
    · intro hall M hM
      have hM_g : M ∈ opKerQ g := opKerQ_koszulDualOp h ▸ hM
      obtain ⟨Φ, hΦ⟩ := hcF_surj ⟨M, hM_g⟩
      -- Contract `p` and `q` with `z₀` on `e4.symm Φ`!
      -- Step 1: for any `Φ0 ∈ G_3(g)` and `q : Fin 3`, `∑ ab, P ab * Φ0 ![q, ab.1, ab.2] = 0`!
      have hstep1 : ∀ (Φ0 : GroundSpace1DOpenQ g 3) (q : Fin 3),
          ∑ ab : Fin 3 × Fin 3, P ab * Φ0.val ![q, ab.1, ab.2] = 0 := fun Φ0 q => by
        have hsum : ∑ p : Fin 3, z₀ p * (∑ ab : Fin 3 × Fin 3, P ab * (e4.symm Φ0).val ![p, q, ab.1, ab.2]) = 0 :=
          Finset.sum_eq_zero fun p _ => by rw [hall Φ0 p q, mul_zero]
        have hswap : ∑ p : Fin 3, z₀ p * (∑ ab : Fin 3 × Fin 3, P ab * (e4.symm Φ0).val ![p, q, ab.1, ab.2]) =
            ∑ ab : Fin 3 × Fin 3, P ab * (∑ p : Fin 3, z₀ p * (e4.symm Φ0).val ![p, q, ab.1, ab.2]) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun p _ => by ring
        rw [hswap] at hsum
        have hc4 : ∀ ab : Fin 3 × Fin 3, ∑ p : Fin 3, z₀ p * (e4.symm Φ0).val ![p, q, ab.1, ab.2] = Φ0.val ![q, ab.1, ab.2] := fun ab => by
          have h1 : cF4 (e4.symm Φ0) = Φ0 := e4.apply_symm_apply Φ0
          have h2 := congr_fun (congr_arg Subtype.val h1) ![q, ab.1, ab.2]
          rw [hcF4_apply] at h2; simpa using h2
        simp_rw [hc4] at hsum; exact hsum
      -- Step 2: contract `q` with `z₀` on `Φ` (where `cF Φ = M`)!
      have hsum2 : ∑ q : Fin 3, z₀ q * (∑ ab : Fin 3 × Fin 3, P ab * Φ.val ![q, ab.1, ab.2]) = 0 :=
        Finset.sum_eq_zero fun q _ => by rw [hstep1 Φ q, mul_zero]
      have hswap2 : ∑ q : Fin 3, z₀ q * (∑ ab : Fin 3 × Fin 3, P ab * Φ.val ![q, ab.1, ab.2]) =
          ∑ ab : Fin 3 × Fin 3, P ab * (∑ q : Fin 3, z₀ q * Φ.val ![q, ab.1, ab.2]) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hswap2] at hsum2
      have hM_eq : ∀ ab : Fin 3 × Fin 3, ∑ q : Fin 3, z₀ q * Φ.val ![q, ab.1, ab.2] = M ab := fun ab => by
        simpa [hcF_apply] using congr_fun (congr_arg Subtype.val hΦ) ab
      simp_rw [hM_eq] at hsum2
      simpa [dotProduct, mul_comm] using hsum2
    · intro horth Φ p q
      have hM : (fun ab : Fin 3 × Fin 3 => (e4.symm Φ).val ![p, q, ab.1, ab.2]) ∈ rowSpaceQ h :=
        opKerQ_koszulDualOp h ▸ fixFirstTwo4_mem_opKerQ g p q (e4.symm Φ).val (e4.symm Φ).2
      simpa [dotProduct, mul_comm] using horth _ hM
  -- Now check if `X` has a nontrivial kernel (`∃ v ≠ 0, X v = 0` ⇒ period-1 product state `v ⊗ v ∈ opKerQ h`!)!
  by_cases hX_inj : Function.Injective X
  · -- `V := LinearMap.range X` has `dim V = 3`, `dim (prodSubspace V) = 4`, and contains `Xv * Xu = 0` by Wave 4 Segre!
    let V := LinearMap.range X
    have hdimV : Module.finrank ℂ V = 3 := by
      dsimp only [V]
      have hrn := LinearMap.finrank_range_add_finrank_ker X
      rw [LinearMap.ker_eq_bot.mpr hX_inj, finrank_bot, add_zero] at hrn
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
      omega
    have hprod_le : prodSubspace V ≤ LinearMap.range Λ := by
      rw [prodSubspace, Submodule.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
      exact ⟨tensorVecQ u v, hΛ_tensor u v⟩
    have hvv : Module.finrank ℂ (prodSubspace V) ≤ 4 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Λ
      rw [hker_Λ, hdimK] at hrn
      have h9 : Module.finrank ℂ (TwoQudit 3) = 9 := by unfold TwoQudit; simp
      have hle := Submodule.finrank_mono hprod_le; omega
    obtain ⟨u0, v0, hu0, hv0, huv0⟩ := exists_rankOne_of_dimKer_gt (by omega : 1 ≤ 3) h (by omega)
    have hXv0Xu0 : X v0 * X u0 = 0 := by
      rw [← hΛ_tensor u0 v0]; exact (LinearMap.mem_ker.mp (hker_Λ.symm ▸ huv0))
    have hZero : ∃ Xu Xv : Matrix (Fin 4) (Fin 4) ℂ, Xu ∈ V ∧ Xv ∈ V ∧ Xu ≠ 0 ∧ Xv ≠ 0 ∧ Xv * Xu = 0 :=
      ⟨X u0, X v0, ⟨u0, rfl⟩, ⟨v0, rfl⟩,
        fun h0 => hu0 (hX_inj (by rw [h0, map_zero])),
        fun h0 => hv0 (hX_inj (by rw [h0, map_zero])), hXv0Xu0⟩
    rcases mat4_dim3_vv_le4_trichotomy V hdimV hvv hZero with
        ⟨A, B, ⟨u, rfl⟩, ⟨v, rfl⟩, hAne, hBne, hAB, hBA⟩ |
        ⟨U0, U1, U2, ⟨u0, rfl⟩, ⟨u1, rfl⟩, ⟨u2, rfl⟩, hli3, hli4, h10, h02, h11, h21, h22⟩
    · left
      refine ⟨u, v, fun h0 => hAne (by simp [h0]), fun h0 => hBne (by simp [h0]), ?_, ?_⟩
      · rw [← hker_Λ, LinearMap.mem_ker, hΛ_tensor]; exact hBA
      · rw [← hker_Λ, LinearMap.mem_ker, hΛ_tensor]; exact hAB
    · right
      -- `E` has columns `u0, u1, u2` (`IsUnit E.det`), and `opKerQ (localBasisOp3 h E) = opKerQ hOmegaKoszul`!
      have hli_u : LinearIndependent ℂ ![u0, u1, u2] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        exact Fintype.linearIndependent_iff.mp hli3 c (by
          have h1 := congr_arg X hc; simpa [Fin.sum_univ_three, map_add, map_smul] using h1)
      let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![u0, u1, u2] j) i
      have hE : IsUnit E.det := isUnit_det_of_cols_li _ _ _ hli_u
      refine ⟨E, hE, ?_⟩
      ext P
      rw [mem_opKerQ_localBasisOp3_iff, ← hker_Λ, LinearMap.mem_ker, mem_opKerQ_hOmegaKoszul_iff]
      -- Compute `Λ (localBasisE2 E *ᵥ P) = ∑ a b, P (a, b) • (X u_b * X u_a)`!
      have hE2P : localBasisE2 E *ᵥ P = ∑ a : Fin 3, ∑ b : Fin 3, P (a, b) • tensorVecQ (![u0, u1, u2] a) (![u0, u1, u2] b) := by
        ext ⟨i, j⟩
        simp only [Matrix.mulVec, dotProduct, localBasisE2, E, Matrix.of_apply, Fintype.sum_prod_type,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hΛ_E2P : Λ (localBasisE2 E *ᵥ P) =
          P (0, 0) • (X u0 * X u0) +
          (P (1, 0) + P (1, 1) + P (1, 2)) • (X u0 * X u1) +
          (P (0, 2) + P (1, 2) + P (2, 2)) • (X u2 * X u0) +
          P (2, 1) • (X u1 * X u2) := by
        rw [hE2P, map_sum]; simp_rw [map_sum, map_smul, hΛ_tensor]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, h10, h02, h11, h21, h22, smul_zero, add_zero, zero_add]
        ext i j; simp; ring
      rw [hΛ_E2P]
      constructor
      · intro h0
        have hc := Fintype.linearIndependent_iff.mp hli4
          ![P (0, 0), P (1, 0) + P (1, 1) + P (1, 2), P (0, 2) + P (1, 2) + P (2, 2), P (2, 1)]
          (by simpa [Fin.sum_univ_four, add_assoc] using h0)
        exact ⟨hc 0, hc 1, hc 2, hc 3⟩
      · rintro ⟨h0, h1, h2, h3⟩; rw [h0, h1, h2, h3]; simp
  · -- `X` is not injective ⇒ `∃ v ≠ 0, X v = 0` ⇒ `tensorVecQ v v ∈ ker Λ = opKerQ h`!
    left
    rw [injective_iff_map_eq_zero] at hX_inj; push Not at hX_inj
    rcases hX_inj with ⟨v, hv0, hv_ne⟩
    have hvv_in : tensorVecQ v v ∈ opKerQ h := by
      rw [← hker_Λ, LinearMap.mem_ker, hΛ_tensor, hv0, Matrix.mul_zero]
    exact ⟨v, v, hv_ne, hv_ne, hvv_in, hvv_in⟩

/-- **Flagship Theorem P2-C (Unconditional Classification of `dim K = 5, g_3 = 7, g_4(h^!) = 4`)**:
    Every general two-qutrit `rank = 4` interaction `h` with `dim G_3(h) = 7` and `dim G_4(h^!) = 4`
    EITHER admits a nonzero period-2 product state `(u ⊗ v, v ⊗ u ∈ opKerQ h)`
    OR is locally `GL_3(ℂ)`-equivalent to `hOmegaKoszul`! -/
theorem qutrit_dimK_five_g3_seven_koszul_g4_four_classify (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 7)
    (hg4D : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) = 4) :
    (∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h) ∨
    (∃ E : Matrix (Fin 3) (Fin 3) ℂ, IsUnit E.det ∧ opKerQ (localBasisOp3 h E) = opKerQ hOmegaKoszul) := by
  by_cases hL : LeftSing3 (koszulDualOp h)
  · exact Or.inl (qutrit_dimK_five_g3_ge_seven_oneSing_period2 h hdimK (by omega) (Or.inl hL))
  · exact qutrit_dimK_five_g3_seven_noLeftSing_g4_four_classify h hdimK hg3 hL hg4D

/-- **Flagship Theorem P2-C (Universal 1D Open & Even-Periodic Frustration-Freeness for `g_3 = 7, g_4(h^!) = 4`)**:
    Every general two-qutrit `rank = 4` interaction `h` with `dim G_3(h) = 7` and `dim G_4(h^!) = 4`
    is 1D open frustration-free for ALL `L` AND 1D periodic frustration-free for ALL even `L ≥ 2`! -/
theorem qutrit_dimK_five_g3_seven_koszul_g4_four_1d_open_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 7)
    (hg4D : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) = 4) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) := by
  rcases qutrit_dimK_five_g3_seven_koszul_g4_four_classify h hdimK hg3 hg4D with
      ⟨u, v, hu, hv, huv, hvu⟩ | ⟨E, hE, heq⟩
  · exact checkerboard_1d_ff hu hv huv hvu
  · refine ⟨fun L => ?_, fun L hL _ => ?_⟩
    · have hff_om : IsFF1DOpenQ (localBasisOp3 h E) L :=
        (isFF1DOpenQ_of_opKerQ_eq heq.symm L).mp (isFF1DOpenQ_hOmegaKoszul L)
      rcases hff_om with ⟨ψ, hψ_ne, hψ_gs⟩
      have hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h E) L) := by
        have hle := Submodule.finrank_mono (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (show ψ ∈ GroundSpace1DOpenQ (localBasisOp3 h E) L from hψ_gs)))
        rw [finrank_span_singleton hψ_ne] at hle; omega
      rw [finrank_gs_localBasisOp3 h E hE L] at hpos
      have hne_bot : GroundSpace1DOpenQ h L ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨φ, hφ_gs, hφ_ne⟩
      exact ⟨φ, hφ_ne, hφ_gs⟩
    · rw [← isFF1DPeriodicQ_localBasisOp3_iff h E hE L hL]
      exact (isFF1DPeriodicQ_of_opKerQ_eq heq.symm hL).mp (isFF1DPeriodicQ_hOmegaKoszul L hL)

end BranchKoszulG4Four

/-!
## Part 4 (P2-D & P2-E): Unconditional Low-Slice Closure & Combined Rank-4 Cutoff Reduction
-/

section BothBijLowSliceAndCutoffReduction

/-- Right-slice image `{ a ↦ ∑ b, M(a, b) * v b | M ∈ R }` for a relation subspace `R ≤ TwoQudit 3`. -/
def rightSliceSubspace (R : Submodule ℂ (TwoQudit 3)) (v : Qudit 3) : Submodule ℂ (Qudit 3) :=
  LinearMap.range
    ({ toFun := fun M : R => fun a => ∑ b : Fin 3, M.val (a, b) * v b
       map_add' := fun _ _ => by ext a; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun α _ => by
         ext a; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         refine Finset.sum_congr rfl fun b _ => by ring } : R →ₗ[ℂ] Qudit 3)

/-- Left-slice image `{ b ↦ ∑ a, v a * M(a, b) | M ∈ R }` for a relation subspace `R ≤ TwoQudit 3`. -/
def leftSliceSubspace (R : Submodule ℂ (TwoQudit 3)) (v : Qudit 3) : Submodule ℂ (Qudit 3) :=
  LinearMap.range
    ({ toFun := fun M : R => fun b => ∑ a : Fin 3, v a * M.val (a, b)
       map_add' := fun _ _ => by ext b; simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun α _ => by
         ext b; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         refine Finset.sum_congr rfl fun a _ => by ring } : R →ₗ[ℂ] Qudit 3)

/-- Core canonical step for P2-D: if `dim opKerQ g' = 4`, `4 ≤ dim G_3(g')`, and
    `∀ M ∈ opKerQ g', M (1, 0) = 0 ∧ M (2, 0) = 0`, then either `LeftSing3 g' ∨ RightSing3 g'`
    OR `∃ u v ≠ 0, u ⊗ v, v ⊗ u ⊥ opKerQ g'`. -/
private lemma minrc_le_one_canon_step (g' : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (opKerQ g') = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3))
    (hcol0 : ∀ M ∈ opKerQ g', M (1, 0) = 0 ∧ M (2, 0) = 0) :
    (LeftSing3 g' ∨ RightSing3 g') ∨
    (∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      (∀ M ∈ opKerQ g', M ⬝ᵥ tensorVecQ u v = 0) ∧
      (∀ M ∈ opKerQ g', M ⬝ᵥ tensorVecQ v u = 0)) := by
  classical
  let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
  -- For EVERY `Φ ∈ G_3(g')`, `Φ(a, b, 0)` vanishes on all `(a, b) ≠ (0, 0)`!
  have hPhi_c0 : ∀ Φ ∈ GroundSpace1DOpenQ g' 3,
      (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, 0]) = Φ ![0, 0, 0] • E00 := by
    intro Φ hΦ
    have hL0 := hcol0 _ (sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, 0, rfl⟩))
    have hR : ∀ a : Fin 3, _ := fun a => hcol0 _ (sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, a, rfl⟩))
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b
    · simp [E00]
    · simpa [E00] using (hR 0).1
    · simpa [E00] using (hR 0).2
    · simpa [E00] using hL0.1
    · simpa [E00] using (hR 1).1
    · simpa [E00] using (hR 1).2
    · simpa [E00] using hL0.2
    · simpa [E00] using (hR 2).1
    · simpa [E00] using (hR 2).2
  by_cases hE00_in : E00 ∈ opKerQ g'
  · -- Case 2: `E00 ∈ opKerQ g'`. Check `row0` functional `r0 : opKerQ g' →ₗ[ℂ] (Fin 2 → ℂ)` sending `M ↦ ![M(0,1), M(0,2)]`!
    let r0 : opKerQ g' →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun M => ![M.val (0, 1), M.val (0, 2)]
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    by_cases hr0_le1 : Module.finrank ℂ (LinearMap.range r0) ≤ 1
    · -- Pick `(y, z) ≠ (0, 0)` orthogonal to `range r0` → `u = ![0, y, z], v = ![1, 0, 0]`!
      right
      let ev2 : (Fin 2 → ℂ) →ₗ[ℂ] (LinearMap.range r0 →ₗ[ℂ] ℂ) :=
        { toFun := fun q =>
            { toFun := fun w => q ⬝ᵥ w.val, map_add' := fun _ _ => dotProduct_add _ _ _,
              map_smul' := fun _ _ => dotProduct_smul _ _ _ }
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ev2) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ev2
        have hrg : Module.finrank ℂ (LinearMap.range ev2) ≤ Module.finrank ℂ (LinearMap.range r0) := by
          have h1 := Submodule.finrank_le (LinearMap.range ev2)
          rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1; exact h1
        simp at hrn; omega
      have hker_ne : LinearMap.ker ev2 ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
      obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let u : Qudit 3 := ![0, q 0, q 1]
      have hu_ne : u ≠ 0 := fun h0 => hq_ne (by
        ext i; fin_cases i
        · simpa [u] using congr_fun h0 1
        · simpa [u] using congr_fun h0 2)
      refine ⟨u, Pi.single 0 1, hu_ne, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0), ?_, ?_⟩
      · intro M hM
        have hc := hcol0 M hM
        simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, u, hc.1, hc.2]
      · intro M hM
        have h0 := LinearMap.congr_fun hq_ker ⟨r0 ⟨M, hM⟩, ⟨⟨M, hM⟩, rfl⟩⟩
        simp only [ev2, r0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, u, Pi.single_apply]
        linear_combination h0
    · -- `dim range r0 = 2`, so `R_{row0=0}` has `dim = 1`, say `span{B}`!
      -- If `RightSing3 g'`, we're done; else `∃ z` with `cLast3(z)` surjective ⇒ `![0, p1, p2] ⊗ ![0, p1, p2] ⊥ opKerQ g'`!
      by_cases hRsing : RightSing3 g'
      · exact Or.inl (Or.inr hRsing)
      · right
        -- Define `row0Map : opKerQ g' →ₗ[ℂ] Qudit 3` sending `M ↦ row 0(M)`: it is surjective!
        let row0Map : opKerQ g' →ₗ[ℂ] Qudit 3 :=
          { toFun := fun M b => M.val (0, b), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hrow0_dim : Module.finrank ℂ (LinearMap.range row0Map) = 3 := by
          have hr0_eq2 : Module.finrank ℂ (LinearMap.range r0) = 2 := by
            have := Submodule.finrank_le (LinearMap.range r0); simp at this; omega
          have hsurj_r0 : Function.Surjective r0 :=
            LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simp [hr0_eq2]))
          obtain ⟨M1, hM1⟩ := hsurj_r0 ![1, 0]
          obtain ⟨M2, hM2⟩ := hsurj_r0 ![0, 1]
          have hsurj_row0 : Function.Surjective row0Map := by
            intro w
            refine ⟨(w 0 - w 1 * M1.val (0, 0) - w 2 * M2.val (0, 0)) • ⟨E00, hE00_in⟩ +
              w 1 • M1 + w 2 • M2, ?_⟩
            ext b; fin_cases b
            · simp [row0Map, E00]; ring
            · have h1 := congr_fun hM1 0; have h2 := congr_fun hM2 0
              simp [r0] at h1 h2; simp [row0Map, E00, h1, h2]
            · have h1 := congr_fun hM1 1; have h2 := congr_fun hM2 1
              simp [r0] at h1 h2; simp [row0Map, E00, h1, h2]
          rw [LinearMap.range_eq_top.mpr hsurj_row0, finrank_top]; unfold Qudit; exact Module.finrank_fin_fun ℂ
        have hker_row0_dim : Module.finrank ℂ (LinearMap.ker row0Map) = 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker row0Map
          rw [hrow0_dim, hdimR] at hrn; omega
        have hk_ne : LinearMap.ker row0Map ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_row0_dim; omega
        obtain ⟨B, hB_ker, hB_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_ne
        -- Extract `z` with `cLast3(z) : G_3(g') →ₗ[ℂ] opKerQ g'` injective ⇒ surjective!
        simp only [RightSing3, not_forall, not_exists, not_and] at hRsing
        rcases hRsing with ⟨z, hz_inj⟩
        let cLast : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] opKerQ g' :=
          { toFun := fun Φ => ⟨fun p => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c], by
              have hcomb : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) =
                  ∑ c : Fin 3, z c • (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) := by
                ext p; simp [Finset.sum_apply]
              rw [hcomb]; exact Submodule.sum_mem _ fun c _ => (opKerQ g').smul_mem _
                (sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩))⟩
            map_add' := fun _ _ => Subtype.ext (by ext p; simp [mul_add, Finset.sum_add_distrib])
            map_smul' := fun α _ => Subtype.ext (by
              ext p; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring) }
        have hcLast_inj : Function.Injective cLast := by
          rw [injective_iff_map_eq_zero]; intro Φ h0
          by_contra hne
          exact hz_inj Φ.val Φ.2 (fun h => hne (Subtype.ext h)) (congr_arg Subtype.val h0)
        have hcLast_surj : Function.Surjective cLast := by
          have hrn := LinearMap.finrank_range_add_finrank_ker cLast
          rw [LinearMap.ker_eq_bot.mpr hcLast_inj, finrank_bot, add_zero] at hrn
          have hle := Submodule.finrank_le (LinearMap.range cLast)
          exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
        -- For every `Φ ∈ G_3(g')` and `a ∈ {1, 2}`, `Φ(a, ·, ·) ∈ ker row0Map = span{B}`!
        have hslice_B : ∀ Φ ∈ GroundSpace1DOpenQ g' 3, ∀ a : Fin 3, a ≠ 0 →
            ∃ lam : ℂ, ∀ b c : Fin 3, Φ ![a, b, c] = lam * B.val (b, c) := by
          intro Φ hΦ a ha
          have hmem_R : (fun p : Fin 3 × Fin 3 => Φ ![a, p.1, p.2]) ∈ opKerQ g' :=
            sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, a, rfl⟩)
          have hmem_ker : (⟨fun p => Φ ![a, p.1, p.2], hmem_R⟩ : opKerQ g') ∈ LinearMap.ker row0Map := by
            rw [LinearMap.mem_ker]; ext c
            have hLc := hcol0 _ (sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩))
            rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
            · exact hLc.1
            · exact hLc.2
          have hsp' : (⟨fun p => Φ ![a, p.1, p.2], hmem_R⟩ : opKerQ g') ∈ Submodule.span ℂ {B} := by
            have h1 : (⟨fun p => Φ ![a, p.1, p.2], hmem_R⟩ : opKerQ g') ∈ LinearMap.ker row0Map := hmem_ker
            have heq_sp : LinearMap.ker row0Map = Submodule.span ℂ {B} := by
              refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hB_ker)) ?_).symm
              rw [finrank_span_singleton hB_ne, hker_row0_dim]
            rwa [heq_sp] at h1
          rw [Submodule.mem_span_singleton] at hsp'; rcases hsp' with ⟨lam, hlam⟩
          exact ⟨lam, fun b c => by simpa using (congr_fun (congr_arg Subtype.val hlam) (b, c)).symm⟩
        -- Define `v1 := ∑ c, z c * B(1, c)` and `v2 := ∑ c, z c * B(2, c)`, pick `(p1, p2) ≠ (0, 0)` with `v1*p1 + v2*p2 = 0`!
        let v1 := ∑ c : Fin 3, z c * B.val (1, c)
        let v2 := ∑ c : Fin 3, z c * B.val (2, c)
        obtain ⟨p1, p2, hp_ne, hp_eq⟩ : ∃ p1 p2 : ℂ, (p1 ≠ 0 ∨ p2 ≠ 0) ∧ v1 * p1 + v2 * p2 = 0 := by
          by_cases h1 : v1 ≠ 0 ∨ v2 ≠ 0
          · exact ⟨v2, -v1, h1.elim (fun h => Or.inr (neg_ne_zero.mpr h)) Or.inl, by ring⟩
          · push Not at h1; exact ⟨1, 0, Or.inl (one_ne_zero : (1 : ℂ) ≠ 0), by simp [h1.1]⟩
        let u : Qudit 3 := ![0, p1, p2]
        have hu_ne : u ≠ 0 := fun h0 => by
          rcases hp_ne with h | h
          · exact h (by simpa [u] using congr_fun h0 1)
          · exact h (by simpa [u] using congr_fun h0 2)
        have hu_orth : ∀ M ∈ opKerQ g', M ⬝ᵥ tensorVecQ u u = 0 := by
          intro M hM
          obtain ⟨Φ, hΦ_eq⟩ := hcLast_surj ⟨M, hM⟩
          have hM_val : ∀ a b : Fin 3, M (a, b) = ∑ c : Fin 3, z c * Φ.val ![a, b, c] := fun a b =>
            (congr_fun (congr_arg Subtype.val hΦ_eq) (a, b)).symm
          obtain ⟨lam1, hlam1⟩ := hslice_B Φ.val Φ.2 1 (by decide)
          obtain ⟨lam2, hlam2⟩ := hslice_B Φ.val Φ.2 2 (by decide)
          have hrow1 : M (1, 1) * p1 + M (1, 2) * p2 = 0 := by
            rw [hM_val 1 1, hM_val 1 2]
            simp_rw [hlam1]
            have : (∑ c : Fin 3, z c * (lam1 * B.val (1, c))) * p1 +
                (∑ c : Fin 3, z c * (lam1 * B.val (2, c))) * p2 = lam1 * (v1 * p1 + v2 * p2) := by
              simp only [v1, v2, Fin.sum_univ_three]; ring
            rw [this, hp_eq, mul_zero]
          have hrow2 : M (2, 1) * p1 + M (2, 2) * p2 = 0 := by
            rw [hM_val 2 1, hM_val 2 2]
            simp_rw [hlam2]
            have : (∑ c : Fin 3, z c * (lam2 * B.val (1, c))) * p1 +
                (∑ c : Fin 3, z c * (lam2 * B.val (2, c))) * p2 = lam2 * (v1 * p1 + v2 * p2) := by
              simp only [v1, v2, Fin.sum_univ_three]; ring
            rw [this, hp_eq, mul_zero]
          simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, u]
          linear_combination p1 * hrow1 + p2 * hrow2
        exact ⟨u, u, hu_ne, hu_ne, hu_orth, hu_orth⟩
  · -- Case 1: `E00 ∉ opKerQ g'`. Then `Φ(a, b, 0) = 0` for ALL `Φ ∈ G_3(g')`!
    have hPhi_zero0 : ∀ Φ ∈ GroundSpace1DOpenQ g' 3, ∀ a b : Fin 3, Φ ![a, b, 0] = 0 := by
      intro Φ hΦ a b
      have h0 := hPhi_c0 Φ hΦ
      have hmem : Φ ![0, 0, 0] • E00 ∈ opKerQ g' := by
        rw [← h0]; exact sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, 0, rfl⟩)
      have h000 : Φ ![0, 0, 0] = 0 := by
        by_contra hne; apply hE00_in
        have := (opKerQ g').smul_mem (Φ ![0, 0, 0])⁻¹ hmem
        simpa [smul_smul, inv_mul_cancel₀ hne] using this
      have hab := congr_fun h0 (a, b)
      simpa [h000] using hab
    by_cases hM00_all : ∀ M ∈ opKerQ g', M (0, 0) = 0
    · -- `e₀ ⊗ e₀ ⊥ opKerQ g'`!
      right
      refine ⟨Pi.single 0 1, Pi.single 0 1,
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0), ?_, ?_⟩
      all_goals
        intro M hM
        simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, hM00_all M hM]
    · -- `∃ M₀ ∈ opKerQ g', M₀ (0, 0) ≠ 0`, so `ker(M ↦ M(0, 0))` has dim `3 < 4 ≤ dim G_3(g')` ⇒ `LeftSing3 g'`!
      left; left
      push Not at hM00_all; rcases hM00_all with ⟨M₀, hM₀, hM₀_00⟩
      intro z
      let ev00Full : TwoQudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun M => M (0, 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let ev00 : opKerQ g' →ₗ[ℂ] ℂ := ev00Full.domRestrict (opKerQ g')
      let K00 : Submodule ℂ (TwoQudit 3) := opKerQ g' ⊓ LinearMap.ker ev00Full
      have hdim_k00 : Module.finrank ℂ K00 = 3 := by
        have hsurj : Function.Surjective ev00 := fun α =>
          ⟨(α * (M₀ (0, 0))⁻¹) • ⟨M₀, hM₀⟩, by simp [ev00, ev00Full]; field_simp [hM₀_00]⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker ev00
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdimR] at hrn; simp at hrn
        have hmap : (LinearMap.ker ev00).map (opKerQ g').subtype = K00 := by
          ext M
          simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, K00, ev00, ev00Full,
            LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · rintro ⟨⟨x, hx⟩, hx0, rfl⟩; exact ⟨hx, hx0⟩
          · rintro ⟨hx, hx0⟩; exact ⟨⟨M, hx⟩, hx0, rfl⟩
        have hfeq := (Submodule.equivMapOfInjective (opKerQ g').subtype Subtype.val_injective (LinearMap.ker ev00)).finrank_eq
        rw [hmap] at hfeq; omega
      let cF : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] K00 :=
        { toFun := fun Φ => ⟨fun p => ∑ a : Fin 3, z a * Φ.val ![a, p.1, p.2], ⟨by
            have hcomb : (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ.val ![a, p.1, p.2]) =
                ∑ a : Fin 3, z a • (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) := by
              ext p; simp [Finset.sum_apply]
            rw [hcomb]; exact Submodule.sum_mem _ fun a _ => (opKerQ g').smul_mem _
              (sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩)), by
            change (∑ a : Fin 3, z a * Φ.val ![a, 0, 0]) = 0
            exact Finset.sum_eq_zero fun a _ => by rw [hPhi_zero0 Φ.val Φ.2 a 0, mul_zero]⟩⟩
          map_add' := fun _ _ => Subtype.ext (by ext p; simp [mul_add, Finset.sum_add_distrib])
          map_smul' := fun α _ => Subtype.ext (by
            ext p; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring) }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker cF) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker cF
        have hrg := (Submodule.finrank_le (LinearMap.range cF)).trans hdim_k00.le; omega
      have hker_ne : LinearMap.ker cF ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
      obtain ⟨⟨Φ, hΦ⟩, hΦ0, hΦne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      exact ⟨Φ, hΦ, fun h => hΦne (Subtype.ext h), congr_arg Subtype.val hΦ0⟩

/-- **Flagship Theorem P2-D (Unconditional `g_3 ≥ 7`, Low-Slice `min_{r, c} ≤ 1` Period-2 Theorem)**:
    For EVERY general two-qutrit interaction `h` with `dim opKerQ h = 5`, `7 ≤ dim G_3(h)`,
    and `∃ v ≠ 0` such that `dim(R *ᵥ v) ≤ 1 ∨ dim(vᵀ * R) ≤ 1` (where `R = rowSpaceQ h`),
    `h` admits a nonzero period-2 product state `u ⊗ v', v' ⊗ u ∈ opKerQ h`! -/
theorem qutrit_dimK_five_g3_ge_seven_minrc_le_one_period2 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : 7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (hlow : ∃ v : Qudit 3, v ≠ 0 ∧
      (Module.finrank ℂ (rightSliceSubspace (rowSpaceQ h) v) ≤ 1 ∨
       Module.finrank ℂ (leftSliceSubspace (rowSpaceQ h) v) ≤ 1)) :
    ∃ u w : Qudit 3, u ≠ 0 ∧ w ≠ 0 ∧
      tensorVecQ u w ∈ opKerQ h ∧ tensorVecQ w u ∈ opKerQ h := by
  have haux : ∀ h' : TwoQuditOp 3,
      Module.finrank ℂ (opKerQ h') = 5 →
      7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3) →
      (∃ v : Qudit 3, v ≠ 0 ∧ Module.finrank ℂ (rightSliceSubspace (rowSpaceQ h') v) ≤ 1) →
      ∃ u w : Qudit 3, u ≠ 0 ∧ w ≠ 0 ∧
        tensorVecQ u w ∈ opKerQ h' ∧ tensorVecQ w u ∈ opKerQ h' := by
    intro h' hK' h3' ⟨v, hv, hdim_r⟩
    have hdimR' : Module.finrank ℂ (rowSpaceQ h') = 4 := by
      have hsum := finrank_opKerQ_add_rowSpaceQ h'; omega
    have hdim3D' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h') 3) := by
      have hd := finrank_g3_eq_three_add_dual h' hK'; omega
    -- Extract a single spanning vector `y : Qudit 3` such that `∀ M ∈ rowSpaceQ h', ∃ α, M *ᵥ v = α • y`!
    have hex_y : ∃ y : Qudit 3, ∀ M ∈ rowSpaceQ h', ∃ α : ℂ, (fun a => ∑ b : Fin 3, M (a, b) * v b) = α • y := by
      by_cases h0 : Module.finrank ℂ (rightSliceSubspace (rowSpaceQ h') v) = 0
      · refine ⟨0, fun M hM => ⟨0, ?_⟩⟩
        have hbot := Submodule.finrank_eq_zero.mp h0
        have hm : (fun a => ∑ b : Fin 3, M (a, b) * v b) ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨⟨M, hM⟩, rfl⟩
        simpa using hm
      · have h1 : Module.finrank ℂ (rightSliceSubspace (rowSpaceQ h') v) = 1 := by omega
        have hne_bot : rightSliceSubspace (rowSpaceQ h') v ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at h1; omega
        obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hsp : rightSliceSubspace (rowSpaceQ h') v = Submodule.span ℂ {y} := by
          refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)) ?_).symm
          rw [finrank_span_singleton hy_ne, h1]
        refine ⟨y, fun M hM => ?_⟩
        have hm : (fun a => ∑ b : Fin 3, M (a, b) * v b) ∈ Submodule.span ℂ {y} := hsp ▸ ⟨⟨M, hM⟩, rfl⟩
        rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    rcases hex_y with ⟨y, hy⟩
    by_cases hvy : v ⬝ᵥ y = 0
    · -- `v ⊗ v ∈ opKerQ h'` immediately!
      have hvv : tensorVecQ v v ∈ opKerQ h' := by
        rw [mem_opKerQ_iff_forall_rowSpaceQ]; intro M hM
        rcases hy M hM with ⟨α, hα⟩
        have hdot : M ⬝ᵥ tensorVecQ v v = v ⬝ᵥ (fun a => ∑ b : Fin 3, M (a, b) * v b) := by
          simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
        rw [hdot, hα, dotProduct_smul, hvy, smul_zero]
      exact ⟨v, v, hv, hv, hvv, hvv⟩
    · -- `v ⬝ᵥ y ≠ 0`: build invertible `E` with `E *ᵥ e₀ = v` and `Eᵀ *ᵥ y = (v ⬝ᵥ y) • e₀`!
      -- Columns 1, 2 of `E` form a basis of `y^⊥ = ker(u ↦ y ⬝ᵥ u)`!
      let yFun : Qudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun u => y ⬝ᵥ u, map_add' := fun _ _ => dotProduct_add _ _ _,
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      have hy_ne : y ≠ 0 := fun h0 => hvy (by simp [h0])
      have hsurj_y : Function.Surjective yFun := by
        have hex_a : ∃ a : Fin 3, y a ≠ 0 := by by_contra h0; push Not at h0; exact hy_ne (funext h0)
        rcases hex_a with ⟨a, ha⟩; intro c
        refine ⟨(c * (y a)⁻¹) • Pi.single a 1, ?_⟩
        simp only [yFun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · simp [Pi.single_eq_same]; field_simp [ha]
        · intro i _ hi; simp [hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hker_y_dim : Module.finrank ℂ (LinearMap.ker yFun) = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker yFun
        rw [LinearMap.range_eq_top.mpr hsurj_y, finrank_top] at hrn
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
        rw [h3] at hrn; simp at hrn; omega
      let bK : Module.Basis (Fin 2) ℂ (LinearMap.ker yFun) := Module.finBasisOfFinrankEq ℂ _ hker_y_dim
      have hliE : LinearIndependent ℂ ![v, (bK 0).val, (bK 1).val] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc0 : c 0 = 0 := by
          have h1 := congr_arg yFun hc
          simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.map_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] at h1
          have h0' : yFun v = v ⬝ᵥ y := by simp [yFun, dotProduct, Fin.sum_univ_three]; ring
          have h1' : yFun (bK 0).val = 0 := (bK 0).2
          have h2' : yFun (bK 1).val = 0 := (bK 1).2
          rw [h0', h1', h2'] at h1; simp only [smul_eq_mul, mul_zero, add_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right hvy
        have h12 := Fintype.linearIndependent_iff.mp bK.linearIndependent ![c 1, c 2] (Subtype.ext (by
          simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] at hc
          simpa [Fin.sum_univ_two] using hc))
        intro i; fin_cases i; exact hc0; exact h12 0; exact h12 1
      let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v, (bK 0).val, (bK 1).val] j) i
      have hE : IsUnit E.det := isUnit_det_of_cols_li _ _ _ hliE
      -- Use `g' := localBasisOp3 (koszulDualOp h') E⁻¹ᵀ`! Wait: check `localBasisE2 E⁻¹ᵀ *ᵥ M` vs `localBasisE2 Eᵀ *ᵥ M`!
      -- We want `(M')(a, 0) = ∑ i j, E_{i a} * E_{j 0} * M(i, j) = (col_a(E)) ⬝ᵥ (M *ᵥ v) = α * (col_a(E) ⬝ᵥ y) = 0` for `a = 1, 2`!
      -- Since `M' ∈ opKerQ (localBasisOp3 (koszulDualOp h') E⁻¹ᵀ) ↔ localBasisE2 E⁻¹ᵀ *ᵥ M' ∈ rowSpaceQ h'`,
      -- we have `M' = localBasisE2 Eᵀ *ᵥ M` (with `M ∈ rowSpaceQ h'`)!
      -- Check: `(localBasisE2 Eᵀ *ᵥ M) (a, 0) = ∑ i j, Eᵀ a i * Eᵀ 0 j * M (i, j) = ∑ i j, E i a * E j 0 * M (i, j)`!
      -- YES!! With `F := E⁻¹ᵀ`, `M' ∈ opKerQ (localBasisOp3 (koszulDualOp h') F)` has `M' (1, 0) = M' (2, 0) = 0`!!
      let F : Matrix (Fin 3) (Fin 3) ℂ := E⁻¹ᵀ
      have hF : IsUnit F.det := by
        dsimp only [F]; rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hE.ringInverse
      let g' := localBasisOp3 (koszulDualOp h') F
      have hdimR_g' : Module.finrank ℂ (opKerQ g') = 4 := by
        rw [finrank_opKerQ_localBasisOp3 _ F hF, opKerQ_koszulDualOp, hdimR']
      have hdim3_g' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3) := by
        rw [finrank_gs_localBasisOp3 _ F hF 3]; exact hdim3D'
      have hcol0_g' : ∀ M' ∈ opKerQ g', M' (1, 0) = 0 ∧ M' (2, 0) = 0 := by
        intro M' hM'
        let M : TwoQudit 3 := localBasisE2 F *ᵥ M'
        have hM_in : M ∈ rowSpaceQ h' := opKerQ_koszulDualOp h' ▸ (mem_opKerQ_localBasisOp3_iff _ F M').mp hM'
        have hM'_eq : M' = localBasisE2 Eᵀ *ᵥ M := by
          have hEF : Eᵀ * F = 1 := by
            dsimp only [F]; rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hE, Matrix.transpose_one]
          dsimp only [M]; rw [Matrix.mulVec_mulVec, localBasisE2_mul_p2, hEF, localBasisE2_one_p2, Matrix.one_mulVec]
        rcases hy M hM_in with ⟨α, hα⟩
        have heval : ∀ a : Fin 3, M' (a, 0) = α * ((![v, (bK 0).val, (bK 1).val] a) ⬝ᵥ y) := fun a => by
          rw [hM'_eq]
          have h1 : (localBasisE2 Eᵀ *ᵥ M) (a, 0) =
              ∑ i : Fin 3, (![v, (bK 0).val, (bK 1).val] a) i * (∑ j : Fin 3, M (i, j) * v j) := by
            simp [Matrix.mulVec, dotProduct, localBasisE2, E, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
          rw [h1]
          have h2 : ∀ i : Fin 3, (∑ j : Fin 3, M (i, j) * v j) = α * y i := fun i => congr_fun hα i
          simp_rw [h2]; simp [dotProduct, Fin.sum_univ_three]; ring
        have hk0 : (bK 0).val ⬝ᵥ y = 0 := by
          have := (bK 0).2; simp [yFun, dotProduct, Fin.sum_univ_three] at this ⊢; linear_combination this
        have hk1 : (bK 1).val ⬝ᵥ y = 0 := by
          have := (bK 1).2; simp [yFun, dotProduct, Fin.sum_univ_three] at this ⊢; linear_combination this
        exact ⟨by rw [heval 1]; simp [hk0], by rw [heval 2]; simp [hk1]⟩
      rcases minrc_le_one_canon_step g' hdimR_g' hdim3_g' hcol0_g' with (hLs | hRs) | ⟨u, w, hu, hw, huw, hwu⟩
      · have hL_orig : LeftSing3 (koszulDualOp h') := by
          have hinv := leftSing3_localBasisOp3 g' F⁻¹ (by rw [Matrix.det_nonsing_inv]; exact hF.ringInverse) hLs
          -- Pull `LeftSing3` back via `localBasisOp3_comp`? Simpler: `LeftSing3` is invariant under `F⁻¹`!
          have heq_op : opKerQ (localBasisOp3 g' F⁻¹) = opKerQ (koszulDualOp h') := by
            ext M; rw [mem_opKerQ_localBasisOp3_iff, mem_opKerQ_localBasisOp3_iff,
              Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 F hF, Matrix.one_mulVec]
          intro z; obtain ⟨Φ, hΦ, hΦne, h0⟩ := hinv z
          refine ⟨Φ, ?_, hΦne, h0⟩
          intro i hi; have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff _ hne, ← heq_op]
          exact (applyTwoSiteQ_eq_zero_iff _ hne Φ).mp (hΦ i hi)
        exact qutrit_dimK_five_g3_ge_seven_oneSing_period2 h' hK' h3' (Or.inl hL_orig)
      · have hR_orig : RightSing3 (koszulDualOp h') := by
          -- `RightSing3 g' ↔ LeftSing3 (revOp g')`!
          have hLrev : LeftSing3 (revOp g') := (leftSing3_revOp_iff g').mpr hRs
          have hinv := leftSing3_localBasisOp3 (revOp g') F⁻¹ (by rw [Matrix.det_nonsing_inv]; exact hF.ringInverse) hLrev
          have heq_op : opKerQ (localBasisOp3 (revOp g') F⁻¹) = opKerQ (revOp (koszulDualOp h')) := by
            ext M
            rw [mem_opKerQ_localBasisOp3_iff, mem_opKerQ_revOp_iff, mem_opKerQ_revOp_iff,
              mem_opKerQ_localBasisOp3_iff]
            have hsw : localBasisE2 F *ᵥ (fun p : Fin 3 × Fin 3 => (localBasisE2 F⁻¹ *ᵥ M) (p.2, p.1)) =
                fun p : Fin 3 × Fin 3 => M (p.2, p.1) := by
              have hcomm : (fun p : Fin 3 × Fin 3 => (localBasisE2 F⁻¹ *ᵥ M) (p.2, p.1)) =
                  localBasisE2 F⁻¹ *ᵥ (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) := by
                ext ⟨a, b⟩; simp [Matrix.mulVec, dotProduct, localBasisE2, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
              rw [hcomm, Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 F hF, Matrix.one_mulVec]
            rw [hsw]
          rw [← leftSing3_revOp_iff]
          intro z; obtain ⟨Φ, hΦ, hΦne, h0⟩ := hinv z
          refine ⟨Φ, ?_, hΦne, h0⟩
          intro i hi; have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff _ hne, ← heq_op]
          exact (applyTwoSiteQ_eq_zero_iff _ hne Φ).mp (hΦ i hi)
        exact qutrit_dimK_five_g3_ge_seven_oneSing_period2 h' hK' h3' (Or.inr hR_orig)
      · exact period2_of_dual_localBasis h' F hF u w hu hw huw hwu
  rcases hlow with ⟨v, hv, hright | hleft⟩
  · exact haux h hdimK hg3 ⟨v, hv, hright⟩
  · have hK_rev : Module.finrank ℂ (opKerQ (revOp h)) = 5 := by rw [finrank_opKerQ_revOp_b4]; exact hdimK
    have h3_rev : 7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) := by rw [finrank_gs_revOp_b4]; exact hg3
    have hright_rev : Module.finrank ℂ (rightSliceSubspace (rowSpaceQ (revOp h)) v) ≤ 1 := by
      have heq : rightSliceSubspace (rowSpaceQ (revOp h)) v = leftSliceSubspace (rowSpaceQ h) v := by
        ext w; simp only [rightSliceSubspace, leftSliceSubspace, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · rintro ⟨⟨M, hM⟩, rfl⟩
          rw [← opKerQ_koszulDualOp, opKerQ_koszulDualOp_revOp, mem_opKerQ_revOp_iff, opKerQ_koszulDualOp] at hM
          exact ⟨⟨fun p => M (p.2, p.1), hM⟩, by ext a; simp [mul_comm]⟩
        · rintro ⟨⟨M, hM⟩, rfl⟩
          have hM' : (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) ∈ rowSpaceQ (revOp h) := by
            rw [← opKerQ_koszulDualOp, opKerQ_koszulDualOp_revOp, mem_opKerQ_revOp_iff, opKerQ_koszulDualOp]
            exact hM
          exact ⟨⟨fun p => M (p.2, p.1), hM'⟩, by ext a; simp [mul_comm]⟩
      rw [heq]; exact hleft
    obtain ⟨u, w, hu, hw, huw, hwu⟩ := haux (revOp h) hK_rev h3_rev ⟨v, hv, hright_rev⟩
    rw [mem_opKerQ_revOp_iff] at huw hwu
    exact ⟨u, w, hu, hw,
      by convert hwu using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm],
      by convert huw using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]⟩

end BothBijLowSliceAndCutoffReduction

/-! ### Flagship Theorem P2-E: Combined General Qutrit Rank-4 Cutoff Reduction -/

section CombinedCutoffReduction

/-- Helper: if `¬ LeftSing3 g`, then `dim G_4(g) ≤ dim G_3(g)` (via injectivity of `cF4`). -/
private lemma finrank_g4_le_g3_of_not_leftSing3 (g : TwoQuditOp 3) (hNoL : ¬ LeftSing3 g) :
    Module.finrank ℂ (GroundSpace1DOpenQ g 4) ≤ Module.finrank ℂ (GroundSpace1DOpenQ g 3) := by
  simp only [LeftSing3, not_forall, not_exists, not_and] at hNoL
  rcases hNoL with ⟨z₀, hz₀_inj⟩
  let cF4 : GroundSpace1DOpenQ g 4 →ₗ[ℂ] GroundSpace1DOpenQ g 3 :=
    { toFun := fun Ψ => ⟨fun s => ∑ a : Fin 3, z₀ a * Ψ.val ![a, s 0, s 1, s 2],
        contractFirst4_mem_gs3 g z₀ Ψ.val Ψ.2⟩
      map_add' := fun _ _ => Subtype.ext (by ext s; simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun α _ => Subtype.ext (by
        ext s; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring) }
  have hinj : Function.Injective cF4 := by
    rw [injective_iff_map_eq_zero]; intro Ψ h0
    apply Subtype.ext; ext s
    have hΦ : (fun t : Fin 3 → Fin 3 => Ψ.val ![t 0, t 1, t 2, s 3]) ∈ GroundSpace1DOpenQ g 3 :=
      fixLast4_mem_gs3 g (s 3) Ψ.val Ψ.2
    have hzero : (fun t : Fin 3 → Fin 3 => Ψ.val ![t 0, t 1, t 2, s 3]) = 0 := by
      by_contra hne
      exact hz₀_inj _ hΦ hne (by
        ext ⟨b, c⟩; have h1 := congr_fun (congr_arg Subtype.val h0) ![b, c, s 3]
        simpa [cF4] using h1)
    have hval := congr_fun hzero ![s 0, s 1, s 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hval
    have hseq : ![s 0, s 1, s 2, s 3] = s := by ext k; fin_cases k <;> rfl
    simpa [hseq] using hval
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **Flagship Theorem P2-E (Combined General Qutrit Rank-4 Cutoff Reduction)**:
    For EVERY general two-qutrit `rank = 4` (`dim opKerQ h = 5`) interaction `h : TwoQuditOp 3`
    that is 1D open FF at `L = 6` yet NOT 1D open FF at all lengths `L`:
    1. `4 ≤ dim G_3(h) ≤ 7` (Part 1 kills `g_3 = 3`, Part 2 P2-B kills `g_3 ≥ 8`!),
    2. `rowSpaceQ h` is non-singular (`∃ M ∈ rowSpaceQ h, det M ≠ 0`, Part 1!),
    3. If `dim G_3(h) = 7`, then `h` MUST satisfy ALL THREE non-degeneracy conditions:
       - `¬ LeftSing3 (koszulDualOp h) ∧ ¬ RightSing3 (koszulDualOp h)` (Part 2 P2-B!),
       - `dim G_4(koszulDualOp h) ≤ 3` (Part 2 P2-C + injectivity of `cF4`!), AND
       - `∀ v ≠ 0, 2 ≤ dim(R *ᵥ v) ∧ 2 ≤ dim(vᵀ * R)` (Part 2 P2-D!). -/
theorem qutrit_rank_four_cutoff_reduction (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hff6 : IsFF1DOpenQ h 6)
    (hnot_all : ¬ ∀ L : ℕ, IsFF1DOpenQ h L) :
    (4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 7) ∧
    (∃ M ∈ rowSpaceQ h, (toMat3 M).det ≠ 0) ∧
    (Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 7 →
      ¬ LeftSing3 (koszulDualOp h) ∧
      ¬ RightSing3 (koszulDualOp h) ∧
      Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) ≤ 3 ∧
      ∀ v : Qudit 3, v ≠ 0 →
        2 ≤ Module.finrank ℂ (rightSliceSubspace (rowSpaceQ h) v) ∧
        2 ≤ Module.finrank ℂ (leftSliceSubspace (rowSpaceQ h) v)) := by
  have hge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
    have := finrank_g3_eq_three_add_dual h hdimK; omega
  have hne3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≠ 3 := fun h3 =>
    hnot_all (qutrit_dimK_five_g3_three_1d_open_cutoff_upper h hdimK h3 hff6)
  have hle7 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 7 := by
    by_contra hgt; push Not at hgt
    obtain ⟨u, v, hu, hv, huv, hvu⟩ := qutrit_dimK_five_g3_ge_eight_period2 h hdimK (by omega)
    exact hnot_all (checkerboard_1d_ff hu hv huv hvu).1
  have hnonsing : ∃ M ∈ rowSpaceQ h, (toMat3 M).det ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnot_all (qutrit_singular_rowSpace_ff_all_geometries h hall).1
  refine ⟨⟨by omega, hle7⟩, hnonsing, fun h7 => ?_⟩
  have hNoL : ¬ LeftSing3 (koszulDualOp h) := fun hL => by
    obtain ⟨u, v, hu, hv, huv, hvu⟩ := qutrit_dimK_five_g3_ge_seven_oneSing_period2 h hdimK (by omega) (Or.inl hL)
    exact hnot_all (checkerboard_1d_ff hu hv huv hvu).1
  have hNoR : ¬ RightSing3 (koszulDualOp h) := fun hR => by
    obtain ⟨u, v, hu, hv, huv, hvu⟩ := qutrit_dimK_five_g3_ge_seven_oneSing_period2 h hdimK (by omega) (Or.inr hR)
    exact hnot_all (checkerboard_1d_ff hu hv huv hvu).1
  have hg4_le3 : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) ≤ 3 := by
    have hdim3D : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) = 4 := by
      have := finrank_g3_eq_three_add_dual h hdimK; omega
    have hle4 : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) ≤ 4 :=
      (finrank_g4_le_g3_of_not_leftSing3 (koszulDualOp h) hNoL).trans hdim3D.le
    have hne4 : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 4) ≠ 4 := fun h4 =>
      hnot_all (qutrit_dimK_five_g3_seven_koszul_g4_four_1d_open_ff h hdimK h7 h4).1
    omega
  refine ⟨hNoL, hNoR, hg4_le3, fun v hv => ⟨?_, ?_⟩⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨u, w, hu, hw, huw, hwu⟩ :=
      qutrit_dimK_five_g3_ge_seven_minrc_le_one_period2 h hdimK (by omega) ⟨v, hv, Or.inl (by omega)⟩
    exact hnot_all (checkerboard_1d_ff hu hw huw hwu).1
  · by_contra hlt; push Not at hlt
    obtain ⟨u, w, hu, hw, huw, hwu⟩ :=
      qutrit_dimK_five_g3_ge_seven_minrc_le_one_period2 h hdimK (by omega) ⟨v, hv, Or.inr (by omega)⟩
    exact hnot_all (checkerboard_1d_ff hu hw huw hwu).1

end CombinedCutoffReduction

end PU2
