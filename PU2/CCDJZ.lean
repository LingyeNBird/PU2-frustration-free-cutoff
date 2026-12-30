module

public import PU2.ProductCutoffs

@[expose] public section


/-!
# PU2.CCDJZ: Self-Contained Formalization of CCDJZ Theorems 1 & 2 and Dimer Elimination

Proves from first principles (zero black-box axioms):
1. **CCDJZ Theorem 1** (`ccdjz_thm1`): Every nonzero genuinely entangled (`IsIrreducible`) state
   `ψ` on `n ≥ 3` qubits admits a nonzero product state `v : V → NzQubit` such that
   `v u ⊗ v w ∈ pairSupport ψ u w` for all `u ≠ w`.
   - `n = 3`: explicit GHZ/W normal form.
   - `n ≥ 4`, some pair has `dim(pairSupport) = 2`: contraction of the pair into a single effective
     qubit and induction on `n - 1`.
   - `n ≥ 4`, all pairs have `dim(pairSupport) ∈ {3, 4}` (Bravyi 2006 Lemma 2): algebraic completion
     identity `A * ε * B ∈ pairAnn ψ i k` and greedy sequential assignment.
2. **CCDJZ Theorem 2** (`exists_monomerDimerSupport`): Every nonzero `n`-qubit state admits a
   monomer-dimer support certificate (`MonomerDimerSupport ψ`).
3. **1D & 2D Dimer Elimination**: On 1D open chains (`L ≥ 3`), 1D periodic rings (`L = 3`),
   2D open squares (`L ≥ 2`), and 2D periodic tori (`L = 3`) with nontrivial local constraints
   (`K ≠ ⊤`), frustration-freeness ALWAYS implies a valid product-state coloring!
-/

namespace PU2

open scoped BigOperators Matrix

/-! ### Section 1: Elementary `ℂ²` and `TwoQubit` Algebra Helpers -/

/-- Every homogeneous quadratic `c₀ x² + c₁ x y + c₂ y² = 0` over `ℂ` has a nontrivial root. -/
lemma exists_root_homog_quad (c₀ c₁ c₂ : ℂ) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ c₀ * x ^ 2 + c₁ * x * y + c₂ * y ^ 2 = 0 := by
  by_cases hc0 : c₀ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc0]⟩
  · let p : Polynomial ℂ :=
      Polynomial.C c₀ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂
    have hp_deg : p.degree ≠ 0 := by
      have h1 : (Polynomial.C c₀ * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X_pow]
      have h2 : (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).natDegree ≤ 1 := by
        calc (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).natDegree
            ≤ max (Polynomial.C c₁ * Polynomial.X).natDegree (Polynomial.C c₂).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by
            simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
            calc (Polynomial.C c₁ * Polynomial.X).natDegree
                ≤ (Polynomial.C c₁).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
              _ = 1 := by simp
      have hp_eq : p = Polynomial.C c₀ * Polynomial.X ^ 2 + (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂) := by
        simp [p, add_assoc]
      have hnat : p.natDegree = 2 := by
        rw [hp_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      have hp_ne : p ≠ 0 := fun h0 => by rw [h0] at hnat; simp at hnat
      rw [Polynomial.degree_eq_natDegree hp_ne, hnat]
      decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
    refine ⟨r, 1, Or.inr one_ne_zero, ?_⟩
    simp only [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hr
    linear_combination hr

/-- Any nonzero `TwoQubit` vector of determinant 0 factors as a tensor product `u ⊗ v`. -/
lemma factor_rank_one_twoQubit {x : TwoQubit} (hx : x ≠ 0)
    (hdet : x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0) = 0) :
    ∃ u v : NzQubit, x = tensorVec u.1 v.1 := by
  have hne : x (0, 0) ≠ 0 ∨ x (0, 1) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (1, 1) ≠ 0 := by
    by_contra h0; push Not at h0
    apply hx; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [h0]
  rcases hne with h00 | h01 | h10 | h11
  · refine ⟨⟨![x (0, 0), x (1, 0)], fun h => h00 (by simpa using congr_fun h (0 : Fin 2))⟩,
            ⟨![1, x (0, 1) / x (0, 0)], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩, ?_⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j
    · simp [tensorVec]
    · simp [tensorVec, mul_div_cancel₀ _ h00]
    · simp [tensorVec]
    · simp only [tensorVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_right_cancel₀ h00
      calc x (1, 1) * x (0, 0) = x (0, 1) * x (1, 0) := by linear_combination hdet
        _ = x (1, 0) * (x (0, 1) / x (0, 0)) * x (0, 0) := by field_simp [h00]
  · refine ⟨⟨![x (0, 1), x (1, 1)], fun h => h01 (by simpa using congr_fun h (0 : Fin 2))⟩,
            ⟨![x (0, 0) / x (0, 1), 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))⟩, ?_⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j
    · simp [tensorVec, mul_div_cancel₀ _ h01]
    · simp [tensorVec]
    · simp only [tensorVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_right_cancel₀ h01
      calc x (1, 0) * x (0, 1) = x (0, 0) * x (1, 1) := by linear_combination -hdet
        _ = x (1, 1) * (x (0, 0) / x (0, 1)) * x (0, 1) := by field_simp [h01]
    · simp [tensorVec]
  · refine ⟨⟨![x (0, 0), x (1, 0)], fun h => h10 (by simpa using congr_fun h (1 : Fin 2))⟩,
            ⟨![1, x (1, 1) / x (1, 0)], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩, ?_⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j
    · simp [tensorVec]
    · simp only [tensorVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_right_cancel₀ h10
      calc x (0, 1) * x (1, 0) = x (0, 0) * x (1, 1) := by linear_combination -hdet
        _ = x (0, 0) * (x (1, 1) / x (1, 0)) * x (1, 0) := by field_simp [h10]
    · simp [tensorVec]
    · simp [tensorVec, mul_div_cancel₀ _ h10]
  · refine ⟨⟨![x (0, 1), x (1, 1)], fun h => h11 (by simpa using congr_fun h (1 : Fin 2))⟩,
            ⟨![x (1, 0) / x (1, 1), 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))⟩, ?_⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j
    · simp only [tensorVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_right_cancel₀ h11
      calc x (0, 0) * x (1, 1) = x (0, 1) * x (1, 0) := by linear_combination hdet
        _ = x (0, 1) * (x (1, 0) / x (1, 1)) * x (1, 1) := by field_simp [h11]
    · simp [tensorVec]
    · simp [tensorVec, mul_div_cancel₀ _ h11]
    · simp [tensorVec]

/-- Every 2-dimensional subspace of `TwoQubit` contains a nonzero product vector! -/
lemma exists_prod_in_span_two {E₀ E₁ : TwoQubit}
    (hind : ∀ c₀ c₁ : ℂ, c₀ • E₀ + c₁ • E₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    ∃ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∃ u v : NzQubit, c₀ • E₀ + c₁ • E₁ = tensorVec u.1 v.1 := by
  set q₀ := E₀ (0, 0) * E₀ (1, 1) - E₀ (0, 1) * E₀ (1, 0)
  set q₁ := E₀ (0, 0) * E₁ (1, 1) + E₁ (0, 0) * E₀ (1, 1) - E₀ (0, 1) * E₁ (1, 0) - E₁ (0, 1) * E₀ (1, 0)
  set q₂ := E₁ (0, 0) * E₁ (1, 1) - E₁ (0, 1) * E₁ (1, 0)
  obtain ⟨c₀, c₁, hne, hroot⟩ := exists_root_homog_quad q₀ q₁ q₂
  have hvec_ne : c₀ • E₀ + c₁ • E₁ ≠ 0 := by
    intro h0
    have := hind c₀ c₁ h0
    rcases hne with h | h <;> [exact h this.1; exact h this.2]
  have hdet : (c₀ • E₀ + c₁ • E₁) (0, 0) * (c₀ • E₀ + c₁ • E₁) (1, 1) -
      (c₀ • E₀ + c₁ • E₁) (0, 1) * (c₀ • E₀ + c₁ • E₁) (1, 0) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hroot
  obtain ⟨u, v, huv⟩ := factor_rank_one_twoQubit hvec_ne hdet
  exact ⟨c₀, c₁, hne, u, v, huv⟩

/-- Complete any nonzero qubit vector `v` to a unimodular basis `(v, w)` with `det [v, w] = 1`. -/
lemma complete_basis2 (v : NzQubit) :
    ∃ w : NzQubit, v.1 0 * w.1 1 - v.1 1 * w.1 0 = 1 := by
  rcases nzQubit_cases v with hv0 | hv1
  · refine ⟨⟨![0, (v.1 0)⁻¹], fun h => inv_ne_zero hv0 (by simpa using congr_fun h (1 : Fin 2))⟩, ?_⟩
    simp [mul_inv_cancel₀ hv0]
  · refine ⟨⟨![-(v.1 1)⁻¹, 0], fun h => neg_ne_zero.mpr (inv_ne_zero hv1) (by simpa using congr_fun h (0 : Fin 2))⟩, ?_⟩
    simp [mul_inv_cancel₀ hv1]

/-- Expand any `TwoQubit` vector in a product basis `{v₁, w₁} ⊗ {v₂, w₂}` with `det = 1`. -/
lemma expand_twoQubit_basis {v₁ w₁ v₂ w₂ : Qubit}
    (h1 : v₁ 0 * w₁ 1 - v₁ 1 * w₁ 0 = 1) (h2 : v₂ 0 * w₂ 1 - v₂ 1 * w₂ 0 = 1)
    (X : TwoQubit) :
    ∃ c₀₀ c₀₁ c₁₀ c₁₁ : ℂ,
      X = c₀₀ • tensorVec v₁ v₂ + c₀₁ • tensorVec v₁ w₂ +
          c₁₀ • tensorVec w₁ v₂ + c₁₁ • tensorVec w₁ w₂ := by
  -- Dual functionals: α₁(x) = w₁ 1 * x 0 - w₁ 0 * x 1, β₁(x) = -v₁ 1 * x 0 + v₁ 0 * x 1
  let d10 : Qubit := ![w₁ 1, -w₁ 0]
  let d11 : Qubit := ![-v₁ 1, v₁ 0]
  let d20 : Qubit := ![w₂ 1, -w₂ 0]
  let d21 : Qubit := ![-v₂ 1, v₂ 0]
  let coeff (a b : Qubit) : ℂ :=
    a 0 * b 0 * X (0, 0) + a 0 * b 1 * X (0, 1) + a 1 * b 0 * X (1, 0) + a 1 * b 1 * X (1, 1)
  refine ⟨coeff d10 d20, coeff d10 d21, coeff d11 d20, coeff d11 d21, ?_⟩
  have h12 : (v₁ 0 * w₁ 1 - v₁ 1 * w₁ 0) * (v₂ 0 * w₂ 1 - v₂ 1 * w₂ 0) = 1 := by
    rw [h1, h2, mul_one]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVec, coeff, d10, d11, d20, d21,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination -X (0, 0) * h12
  · linear_combination -X (0, 1) * h12
  · linear_combination -X (1, 0) * h12
  · linear_combination -X (1, 1) * h12

/-! ### Section 2: Factorization, Irreducibility, and Support Subspaces -/

/-- A state `ψ : State V` factors across a predicate `P : V → Prop`. -/
def FactorsAcross {V : Type*} (ψ : State V) (P : V → Prop) : Prop :=
  ∃ (ψ₁ : ({x // P x} → Fin 2) → ℂ) (ψ₂ : ({x // ¬ P x} → Fin 2) → ℂ),
    ∀ s : V → Fin 2, ψ s = ψ₁ (fun x => s x.1) * ψ₂ (fun x => s x.1)

/-- A state `ψ : State V` is genuinely entangled (irreducible) if it does not factor across any
    nontrivial bipartition of `V`. -/
def IsIrreducible {V : Type*} (ψ : State V) : Prop :=
  ∀ (P : V → Prop), (∃ x, P x) → (∃ y, ¬ P y) → ¬ FactorsAcross ψ P

/-- Pairwise annihilator subspace of `ψ` on ordered pair `(u, w)`. -/
def pairAnn {V : Type*} [DecidableEq V] (ψ : State V) (u w : V) : Submodule ℂ Mat2 :=
  matAnn (pairSupport ψ u w)

lemma mem_pairAnn_iff {V : Type*} [DecidableEq V] {ψ : State V} {u w : V} {A : Mat2} :
    A ∈ pairAnn ψ u w ↔ ∀ t : V → Fin 2, matPairing A (slice ψ u w t) = 0 := by
  constructor
  · intro hA t
    exact hA _ (Submodule.subset_span ⟨t, rfl⟩)
  · intro hall x hx
    refine Submodule.span_induction (p := fun y _ => matPairing A y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨t, rfl⟩; exact hall t
    · simp [matPairing]
    · intro y z _ _ hy hz; simp [matPairing] at hy hz ⊢; linear_combination hy + hz
    · intro c y _ hy; simp [matPairing] at hy ⊢; linear_combination c * hy

lemma transpose_mem_pairAnn {V : Type*} [DecidableEq V] {ψ : State V} {u w : V} (huw : u ≠ w)
    {A : Mat2} (hA : A ∈ pairAnn ψ u w) : Aᵀ ∈ pairAnn ψ w u := by
  rw [mem_pairAnn_iff] at hA ⊢
  intro t
  have hswap : ∀ a b : Fin 2, setTwo t w u a b = setTwo t u w b a := by
    intro a b; ext x; simp only [setTwo]
    by_cases hxu : x = u
    · subst hxu; simp [huw]
    · by_cases hxw : x = w
      · subst hxw; simp [hxu]
      · simp [hxu, hxw]
  have h := hA t
  simp only [matPairing, Matrix.transpose_apply, slice, hswap] at h ⊢
  linear_combination h

/-- If `v₁ ⊗ v₂ ∈ pairSupport ψ u w` (`u ≠ w`, `v₂ ≠ 0`), then `v₁ ∈ singleSupport ψ u`. -/
lemma mem_singleSupport_of_tensor_mem_pairSupport {V : Type*} [DecidableEq V]
    {ψ : State V} {u w : V} (huw : u ≠ w) {v₁ v₂ : Qubit} (hv₂ : v₂ ≠ 0)
    (hmem : tensorVec v₁ v₂ ∈ pairSupport ψ u w) :
    v₁ ∈ singleSupport ψ u := by
  have hex : ∃ b : Fin 2, v₂ b ≠ 0 := by
    by_contra h; push Not at h; exact hv₂ (funext h)
  rcases hex with ⟨b, hb⟩
  let L : TwoQubit →ₗ[ℂ] Qubit :=
    { toFun := fun x a => x (a, b)
      map_add' := fun x y => by ext a; rfl
      map_smul' := fun c x => by ext a; rfl }
  have hL_le : Submodule.map L (pairSupport ψ u w) ≤ singleSupport ψ u := by
    rw [pairSupport, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have heq : L (slice ψ u w t) = sliceOne ψ u (setOne t w b) := rfl
    rw [heq]
    exact Submodule.subset_span ⟨setOne t w b, rfl⟩
  have hLv : L (tensorVec v₁ v₂) ∈ singleSupport ψ u := hL_le ⟨_, hmem, rfl⟩
  have hLval : L (tensorVec v₁ v₂) = v₂ b • v₁ := by
    ext a; simp [L, tensorVec]; ring
  rw [hLval] at hLv
  have := (singleSupport ψ u).smul_mem (v₂ b)⁻¹ hLv
  rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at this

/-- Every site of an irreducible state on `≥ 2` qubits has full single-qubit support `⊤`. -/
lemma singleSupport_eq_top_of_irreducible {V : Type*} [Fintype V] [DecidableEq V]
    {ψ : State V} (hψ : ψ ≠ 0) (hirr : IsIrreducible ψ) (hcard : 2 ≤ Fintype.card V) (u : V) :
    singleSupport ψ u = ⊤ := by
  by_contra hne
  have hnot_all : ∃ x : Qubit, x ∉ singleSupport ψ u := by
    by_contra hall; push Not at hall
    exact hne (eq_top_iff.mpr fun x _ => hall x)
  rcases hnot_all with ⟨x, hx⟩
  obtain ⟨f, hfx, hfK⟩ := Submodule.exists_le_ker_of_notMem hx
  let α : Qubit := ![f (Pi.single 0 1), f (Pi.single 1 1)]
  have hf_eq : ∀ y : Qubit, f y = α 0 * y 0 + α 1 * y 1 := by
    intro y
    have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, smul_eq_mul, α, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hα_ne : α ≠ 0 := by
    intro h0; apply hfx; rw [hf_eq, h0]; simp
  let v : Qubit := perp2 α
  have hv_ne : v ≠ 0 := perp2_ne_zero hα_ne
  have hv_coord : ∃ a₀ : Fin 2, v a₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hv_ne (funext h0)
  rcases hv_coord with ⟨a₀, ha₀⟩
  -- For every configuration `s`, `α 0 * ψ (setOne s u 0) + α 1 * ψ (setOne s u 1) = 0`,
  -- hence `ψ s = v (s u) * (ψ (setOne s u a₀) / v a₀)`!
  have hrel : ∀ s : V → Fin 2, α 0 * ψ (setOne s u 0) + α 1 * ψ (setOne s u 1) = 0 := by
    intro s
    have hmem : sliceOne ψ u s ∈ singleSupport ψ u := Submodule.subset_span ⟨s, rfl⟩
    have h0 : f (sliceOne ψ u s) = 0 := hfK hmem
    simpa [hf_eq, sliceOne] using h0
  have hother : ∃ y : V, y ≠ u := by
    by_contra hall; push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      have : ∀ x y : V, x = y := fun x y => (hall x).trans (hall y).symm
      exact Fintype.card_le_one_iff.mpr this
    omega
  rcases hother with ⟨y₀, hy₀⟩
  apply hirr (fun x => x = u) ⟨u, rfl⟩ ⟨y₀, hy₀⟩
  refine ⟨fun s₁ => v (s₁ ⟨u, rfl⟩),
          fun s₂ => ψ (fun x => if hx : x = u then a₀ else s₂ ⟨x, hx⟩) / v a₀, ?_⟩
  intro s
  dsimp only
  have hs_eq : (fun x => if hx : x = u then a₀ else s x) = setOne s u a₀ := by
    ext x; simp only [setOne]; split_ifs <;> rfl
  rw [hs_eq]
  have h01 := hrel s
  have hset_self : setOne s u (s u) = s := by
    ext x; simp only [setOne]; split_ifs with h; exact h.symm ▸ rfl; rfl
  have hprod : v a₀ * ψ s = v (s u) * ψ (setOne s u a₀) := by
    conv_lhs => rw [← hset_self]
    fin_cases a₀ <;> generalize hsu : s u = b <;> fin_cases b
    · simp [v]
    · simp only [Fin.zero_eta, Fin.mk_one, v, perp2, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h01
    · simp only [Fin.zero_eta, Fin.mk_one, v, perp2, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -h01
    · simp [v]
  rw [mul_div_assoc', eq_div_iff ha₀]
  linear_combination hprod

/-- An irreducible state on `≥ 3` qubits cannot have all `(u, w)` slices proportional to a single vector. -/
lemma pairSupport_not_dim_one_of_irreducible {V : Type*} [Fintype V] [DecidableEq V]
    {ψ : State V} (hψ : ψ ≠ 0) (hirr : IsIrreducible ψ) (hcard : 3 ≤ Fintype.card V)
    {u w : V} (huw : u ≠ w) (E₀ : TwoQubit) :
    ¬ ∀ t : V → Fin 2, ∃ c : ℂ, slice ψ u w t = c • E₀ := by
  intro hall
  -- E₀ must be nonzero since ψ ≠ 0
  have hE₀_ne : E₀ ≠ 0 := by
    intro h0
    apply hψ; ext s
    rcases hall s with ⟨c, hc⟩
    have := congr_fun hc (s u, s w)
    simpa [slice, setTwo_self, h0] using this
  have hcoord : ∃ p₀ : Fin 2 × Fin 2, E₀ p₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hE₀_ne (funext h0)
  rcases hcoord with ⟨⟨a₀, b₀⟩, hp₀⟩
  -- Find a third site z ∉ {u, w} since |V| ≥ 3
  have hthird : ∃ z : V, ¬ (z = u ∨ z = w) := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset V) ⊆ {u, w} := by
      intro x _; simp [hno x]
    have hle : Fintype.card V ≤ 2 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ ({u, w} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    omega
  rcases hthird with ⟨z₀, hz₀⟩
  apply hirr (fun x => x = u ∨ x = w) ⟨u, Or.inl rfl⟩ ⟨z₀, hz₀⟩
  refine ⟨fun s₁ => E₀ (s₁ ⟨u, Or.inl rfl⟩, s₁ ⟨w, Or.inr rfl⟩),
          fun s₂ => ψ (fun x => if hx : x = u then a₀ else if hxw : x = w then b₀ else s₂ ⟨x, by tauto⟩) / E₀ (a₀, b₀), ?_⟩
  intro s
  dsimp only
  have hset_eq : (fun x => if hx : x = u then a₀ else if hxw : x = w then b₀ else s x) =
      setTwo s u w a₀ b₀ := by
    ext x; simp only [setTwo]; split_ifs <;> rfl
  rw [hset_eq]
  rcases hall s with ⟨c, hc⟩
  have hval := congr_fun hc (s u, s w)
  have href := congr_fun hc (a₀, b₀)
  simp only [slice, setTwo_self, Pi.smul_apply, smul_eq_mul] at hval href
  rw [hval, href]
  field_simp [hp₀]

/-- Two linearly independent annihilators + two linearly independent vectors in `K ≤ TwoQubit`
    implies those two vectors span `K`! -/
lemma two_indep_ann_basis {K : Submodule ℂ TwoQubit} {A₁ A₂ : Mat2}
    (hA₁ : A₁ ∈ matAnn K) (hA₂ : A₂ ∈ matAnn K)
    (hA_ind : ∀ c₁ c₂ : ℂ, c₁ • A₁ + c₂ • A₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {E₀ E₁ : TwoQubit} (hE₀ : E₀ ∈ K) (hE₁ : E₁ ∈ K)
    (hE_ind : ∀ c₀ c₁ : ℂ, c₀ • E₀ + c₁ • E₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    ∀ x ∈ K, ∃ c₀ c₁ : ℂ, x = c₀ • E₀ + c₁ • E₁ := by
  let Φ : TwoQubit →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x => ![matPairing A₁ x, matPairing A₂ x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [matPairing] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [matPairing] <;> ring }
  have hK_le : K ≤ LinearMap.ker Φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext i; fin_cases i
    · simpa [Φ] using hA₁ x hx
    · simpa [Φ] using hA₂ x hx
  have hΦ_surj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    have hnot : ∃ y : Fin 2 → ℂ, y ∉ LinearMap.range Φ := by
      by_contra hall; push Not at hall
      exact hne (eq_top_iff.mpr fun y _ => hall y)
    rcases hnot with ⟨y, hy⟩
    obtain ⟨f, hfy, hfR⟩ := Submodule.exists_le_ker_of_notMem hy
    let c₁ := f (Pi.single 0 1)
    let c₂ := f (Pi.single 1 1)
    have hf_eq : ∀ z : Fin 2 → ℂ, f z = c₁ * z 0 + c₂ * z 1 := by
      intro z
      have hz : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
      conv_lhs => rw [hz]
      simp only [map_add, map_smul, smul_eq_mul, c₁, c₂]; ring
    have hlin : c₁ • A₁ + c₂ • A₂ = 0 := by
      ext i j
      have h0 : f (Φ (Pi.single (i, j) 1)) = 0 := hfR ⟨Pi.single (i, j) 1, rfl⟩
      rw [hf_eq] at h0
      have hpair : ∀ A : Mat2, matPairing A (Pi.single (i, j) 1) = A i j := by
        intro A; fin_cases i <;> fin_cases j <;> simp [matPairing]
      simpa [Φ, hpair] using h0
    have hc := hA_ind c₁ c₂ hlin
    exact hfy (by rw [hf_eq, hc.1, hc.2]; simp)
  have hker_rank : Module.finrank ℂ (LinearMap.ker Φ) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hΦ_surj, finrank_top] at hrn
    have h4 : Module.finrank ℂ TwoQubit = 4 := by
      simp [TwoQubit, Module.finrank_pi]
    have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by
      simp [Module.finrank_pi]
    omega
  let Ψ : (Fin 2 → ℂ) →ₗ[ℂ] TwoQubit :=
    { toFun := fun c => c 0 • E₀ + c 1 • E₁
      map_add' := fun c d => by simp [add_smul]; abel
      map_smul' := fun r c => by simp [smul_add, smul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 := hE_ind (c 0) (c 1) hc
    ext i; fin_cases i <;> [exact h0.1; exact h0.2]
  have hΨ_le : LinearMap.range Ψ ≤ K := by
    rintro _ ⟨c, rfl⟩
    exact K.add_mem (K.smul_mem _ hE₀) (K.smul_mem _ hE₁)
  have hΨ_rank : Module.finrank ℂ (LinearMap.range Ψ) = 2 := by
    rw [LinearMap.finrank_range_of_inj hΨ_inj]
    simp [Module.finrank_pi]
  have hK_rank : Module.finrank ℂ K = 2 := by
    have hle1 : Module.finrank ℂ (LinearMap.range Ψ) ≤ Module.finrank ℂ K :=
      Submodule.finrank_mono hΨ_le
    have hle2 : Module.finrank ℂ K ≤ Module.finrank ℂ (LinearMap.ker Φ) :=
      Submodule.finrank_mono hK_le
    omega
  have heq : LinearMap.range Ψ = K :=
    Submodule.eq_of_le_of_finrank_eq hΨ_le (by omega)
  intro x hx
  rw [← heq] at hx
  rcases hx with ⟨c, rfl⟩
  exact ⟨c 0, c 1, rfl⟩

/-! ### Section 3: Base Case `n = 3` (`ccdjz_fin3`) -/

/-- Contracting one qubit of a 3-qubit state `ψ : State (Fin 3)` stays inside `pairSupport`. -/
lemma fin3_contract_pairSupport (ψ : State (Fin 3)) :
    (∀ c : Qubit, (fun p : Fin 2 × Fin 2 => c 0 * ψ ![0, p.1, p.2] + c 1 * ψ ![1, p.1, p.2]) ∈ pairSupport ψ 1 2) ∧
    (∀ c : Qubit, (fun p : Fin 2 × Fin 2 => c 0 * ψ ![p.1, p.2, 0] + c 1 * ψ ![p.1, p.2, 1]) ∈ pairSupport ψ 0 1) ∧
    (∀ c : Qubit, (fun p : Fin 2 × Fin 2 => c 0 * ψ ![p.1, 0, p.2] + c 1 * ψ ![p.1, 1, p.2]) ∈ pairSupport ψ 0 2) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have h0 : (fun p : Fin 2 × Fin 2 => ψ ![0, p.1, p.2]) = slice ψ 1 2 ![0, 0, 0] := by
      ext ⟨a, b⟩; simp only [slice]; congr 1; ext i; fin_cases i <;> simp [setTwo]
    have h1 : (fun p : Fin 2 × Fin 2 => ψ ![1, p.1, p.2]) = slice ψ 1 2 ![1, 0, 0] := by
      ext ⟨a, b⟩; simp only [slice]; congr 1; ext i; fin_cases i <;> simp [setTwo]
    have hcomb : (fun p : Fin 2 × Fin 2 => c 0 * ψ ![0, p.1, p.2] + c 1 * ψ ![1, p.1, p.2]) =
        c 0 • slice ψ 1 2 ![0, 0, 0] + c 1 • slice ψ 1 2 ![1, 0, 0] := by
      ext p; simp [← h0, ← h1]
    rw [hcomb]
    exact (pairSupport ψ 1 2).add_mem
      ((pairSupport ψ 1 2).smul_mem _ (Submodule.subset_span ⟨![0, 0, 0], rfl⟩))
      ((pairSupport ψ 1 2).smul_mem _ (Submodule.subset_span ⟨![1, 0, 0], rfl⟩))
  · have h0 : (fun p : Fin 2 × Fin 2 => ψ ![p.1, p.2, 0]) = slice ψ 0 1 ![0, 0, 0] := by
      ext ⟨a, b⟩; simp only [slice]; congr 1; ext i; fin_cases i <;> simp [setTwo]
    have h1 : (fun p : Fin 2 × Fin 2 => ψ ![p.1, p.2, 1]) = slice ψ 0 1 ![0, 0, 1] := by
      ext ⟨a, b⟩; simp only [slice]; congr 1; ext i; fin_cases i <;> simp [setTwo]
    have hcomb : (fun p : Fin 2 × Fin 2 => c 0 * ψ ![p.1, p.2, 0] + c 1 * ψ ![p.1, p.2, 1]) =
        c 0 • slice ψ 0 1 ![0, 0, 0] + c 1 • slice ψ 0 1 ![0, 0, 1] := by
      ext p; simp [← h0, ← h1]
    rw [hcomb]
    exact (pairSupport ψ 0 1).add_mem
      ((pairSupport ψ 0 1).smul_mem _ (Submodule.subset_span ⟨![0, 0, 0], rfl⟩))
      ((pairSupport ψ 0 1).smul_mem _ (Submodule.subset_span ⟨![0, 0, 1], rfl⟩))
  · have h0 : (fun p : Fin 2 × Fin 2 => ψ ![p.1, 0, p.2]) = slice ψ 0 2 ![0, 0, 0] := by
      ext ⟨a, b⟩; simp only [slice]; congr 1; ext i; fin_cases i <;> simp [setTwo]
    have h1 : (fun p : Fin 2 × Fin 2 => ψ ![p.1, 1, p.2]) = slice ψ 0 2 ![0, 1, 0] := by
      ext ⟨a, b⟩; simp only [slice]; congr 1; ext i; fin_cases i <;> simp [setTwo]
    have hcomb : (fun p : Fin 2 × Fin 2 => c 0 * ψ ![p.1, 0, p.2] + c 1 * ψ ![p.1, 1, p.2]) =
        c 0 • slice ψ 0 2 ![0, 0, 0] + c 1 • slice ψ 0 2 ![0, 1, 0] := by
      ext p; simp [← h0, ← h1]
    rw [hcomb]
    exact (pairSupport ψ 0 2).add_mem
      ((pairSupport ψ 0 2).smul_mem _ (Submodule.subset_span ⟨![0, 0, 0], rfl⟩))
      ((pairSupport ψ 0 2).smul_mem _ (Submodule.subset_span ⟨![0, 1, 0], rfl⟩))

/-- Symmetry of `pairSupport`: `u ⊗ v ∈ pairSupport ψ i j ↔ v ⊗ u ∈ pairSupport ψ j i`. -/
lemma tensorVec_swap_mem_pairSupport {V : Type*} [DecidableEq V] {ψ : State V}
    {i j : V} (hij : i ≠ j) {u v : Qubit}
    (h : tensorVec u v ∈ pairSupport ψ i j) :
    tensorVec v u ∈ pairSupport ψ j i := by
  rw [matPairing_mem_iff_forall_ann] at h ⊢
  intro A hA
  have hAt : Aᵀ ∈ pairAnn ψ i j := transpose_mem_pairAnn hij.symm hA
  have h0 := h Aᵀ hAt
  simp only [matPairing, Matrix.transpose_apply, tensorVec] at h0 ⊢
  linear_combination h0

/-- **CCDJZ Theorem 1 for `n = 3` qubits** (explicit GHZ / W normal form). -/
lemma ccdjz_fin3 {ψ : State (Fin 3)} (hψ : ψ ≠ 0) (hirr : IsIrreducible ψ) :
    ∃ v : Fin 3 → NzQubit, ∀ i j : Fin 3, i ≠ j →
      tensorVec (v i).1 (v j).1 ∈ pairSupport ψ i j := by
  let A : TwoQubit := fun p => ψ ![0, p.1, p.2]
  let B : TwoQubit := fun p => ψ ![1, p.1, p.2]
  -- A and B are linearly independent (otherwise site 0 factors off!)
  have hAB_ind : ∀ c₀ c₁ : ℂ, c₀ • A + c₁ • B = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hc
    by_contra hne
    have hnot : c₀ ≠ 0 ∨ c₁ ≠ 0 := by tauto
    -- Then ψ factors across {0} and {1, 2}!
    have h0_ann : ∀ j k : Fin 2, c₀ * ψ ![0, j, k] + c₁ * ψ ![1, j, k] = 0 := by
      intro j k
      have := congr_fun hc (j, k)
      simpa [A, B] using this
    apply hirr (fun x : Fin 3 => x = 0) ⟨0, rfl⟩ ⟨1, by decide⟩
    rcases hnot with hc0 | hc1
    · refine ⟨fun s₁ => if s₁ ⟨0, rfl⟩ = 0 then -c₁ / c₀ else 1,
              fun s₂ => ψ ![1, s₂ ⟨1, by decide⟩, s₂ ⟨2, by decide⟩], ?_⟩
      intro s
      dsimp only
      have hs : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hs]
      have h02 : s 0 = 0 ∨ s 0 = 1 := by generalize hb : s 0 = b; fin_cases b <;> simp
      rcases h02 with h0 | h0
      · simp only [h0, ↓reduceIte]
        have := h0_ann (s 1) (s 2)
        apply mul_left_cancel₀ hc0
        field_simp [hc0]; linear_combination this
      · simp only [h0, Fin.reduceEq, ↓reduceIte, one_mul]
    · refine ⟨fun s₁ => if s₁ ⟨0, rfl⟩ = 0 then 1 else -c₀ / c₁,
              fun s₂ => ψ ![0, s₂ ⟨1, by decide⟩, s₂ ⟨2, by decide⟩], ?_⟩
      intro s
      dsimp only
      have hs : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hs]
      have h02 : s 0 = 0 ∨ s 0 = 1 := by generalize hb : s 0 = b; fin_cases b <;> simp
      rcases h02 with h0 | h0
      · simp only [h0, ↓reduceIte, one_mul]
      · simp only [h0, Fin.reduceEq, ↓reduceIte]
        have := h0_ann (s 1) (s 2)
        apply mul_left_cancel₀ hc1
        field_simp [hc1]; linear_combination this
  obtain ⟨lam₀, lam₁, hlam_ne, v₁, v₂, hA'⟩ := exists_prod_in_span_two hAB_ind
  let u₀ : NzQubit := ⟨![lam₀, lam₁], fun h => by
    rcases hlam_ne with h0 | h1
    · exact h0 (by simpa using congr_fun h (0 : Fin 2))
    · exact h1 (by simpa using congr_fun h (1 : Fin 2))⟩
  obtain ⟨w₀, hw₀_det⟩ := complete_basis2 u₀
  obtain ⟨w₁, hw₁_det⟩ := complete_basis2 v₁
  obtain ⟨w₂, hw₂_det⟩ := complete_basis2 v₂
  let e₀ : Qubit := ![w₀.1 1, -w₀.1 0]
  let e₁ : Qubit := ![-lam₁, lam₀]
  let B' : TwoQubit := w₀.1 0 • A + w₀.1 1 • B
  -- Exact decomposition: `ψ ![i, j, k] = e₀ i * (v₁ j * v₂ k) + e₁ i * B' (j, k)`
  have hdecomp : ∀ i j k : Fin 2,
      ψ ![i, j, k] = e₀ i * tensorVec v₁.1 v₂.1 (j, k) + e₁ i * B' (j, k) := by
    intro i j k
    have hA'jk := congr_fun hA' (j, k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, B] at hA'jk
    have hd : lam₀ * w₀.1 1 - lam₁ * w₀.1 0 = 1 := by simpa [u₀] using hw₀_det
    fin_cases i
    · simp only [Fin.zero_eta, Fin.mk_one, e₀, e₁, B', Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, B,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hA'jk]
      linear_combination -ψ ![0, j, k] * hd
    · simp only [Fin.zero_eta, Fin.mk_one, e₀, e₁, B', Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, B,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hA'jk]
      linear_combination -ψ ![1, j, k] * hd
  obtain ⟨c₀₀, c₀₁, c₁₀, c₁₁, hB'_exp⟩ := expand_twoQubit_basis hw₁_det hw₂_det B'
  have hcontr := fin3_contract_pairSupport ψ
  -- Helper: reducing `∀ i j, i ≠ j → ...` to just the 3 pairs `(0,1), (0,2), (1,2)`
  have hmk : ∀ (q₀ q₁ q₂ : NzQubit),
      tensorVec q₀.1 q₁.1 ∈ pairSupport ψ 0 1 →
      tensorVec q₀.1 q₂.1 ∈ pairSupport ψ 0 2 →
      tensorVec q₁.1 q₂.1 ∈ pairSupport ψ 1 2 →
      ∃ v : Fin 3 → NzQubit, ∀ i j : Fin 3, i ≠ j →
        tensorVec (v i).1 (v j).1 ∈ pairSupport ψ i j := by
    intro q₀ q₁ q₂ h01 h02 h12
    refine ⟨![q₀, q₁, q₂], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact h01
    · exact h02
    · exact tensorVec_swap_mem_pairSupport (by decide) h01
    · exact h12
    · exact tensorVec_swap_mem_pairSupport (by decide) h02
    · exact tensorVec_swap_mem_pairSupport (by decide) h12
  by_cases hc11 : c₁₁ ≠ 0
  · -- GHZ-like branch: shift `e₀' = e₀ + t • e₁` with `t = c₀₀ - c₀₁ * c₁₀ / c₁₁`
    set t := c₀₀ - c₀₁ * c₁₀ / c₁₁
    let e₀' : Qubit := e₀ + t • e₁
    have he0'_ne : e₀' ≠ 0 := by
      intro h0
      have hd : lam₀ * w₀.1 1 - lam₁ * w₀.1 0 = 1 := by simpa [u₀] using hw₀_det
      have h00 := congr_fun h0 0; have h01 := congr_fun h0 1
      simp only [e₀', e₀, e₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
      have : (1 : ℂ) = 0 := by linear_combination -hd + lam₀ * h00 + lam₁ * h01
      exact one_ne_zero this
    let a₁ : Qubit := c₀₁ • v₁.1 + c₁₁ • w₁.1
    let a₂ : Qubit := (c₁₀ / c₁₁) • v₂.1 + w₂.1
    have hpsi_ghz : ∀ i j k : Fin 2,
        ψ ![i, j, k] = e₀' i * (v₁.1 j * v₂.1 k) + e₁ i * (a₁ j * a₂ k) := by
      intro i j k
      rw [hdecomp i j k, hB'_exp]
      simp only [e₀', a₁, a₂, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVec]
      field_simp [hc11]; ring
    apply hmk ⟨e₀', he0'_ne⟩ v₁ v₂
    · -- Pair (0, 1): contract site 2 with `perp2 a₂` (annihilates `a₂`, nonzero on `v₂`)!
      have hval := hcontr.2.1 (perp2 a₂)
      have hdot : v₂.1 0 * a₂ 1 - v₂.1 1 * a₂ 0 = 1 := by
        simp only [a₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination hw₂_det
      have heq : (fun p : Fin 2 × Fin 2 =>
          perp2 a₂ 0 * ψ ![p.1, p.2, 0] + perp2 a₂ 1 * ψ ![p.1, p.2, 1]) = tensorVec e₀' v₁.1 := by
        ext ⟨i, j⟩
        simp only [hpsi_ghz, tensorVec, perp2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e₀' i * v₁.1 j * hdot
      simpa [heq] using hval
    · -- Pair (0, 2): contract site 1 with `perp2 a₁` (annihilates `a₁`, nonzero on `v₁` with value `c₁₁`)!
      have hval := hcontr.2.2 (perp2 a₁)
      have hdot : v₁.1 0 * a₁ 1 - v₁.1 1 * a₁ 0 = c₁₁ := by
        simp only [a₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination c₁₁ * hw₁_det
      have heq : (fun p : Fin 2 × Fin 2 =>
          perp2 a₁ 0 * ψ ![p.1, 0, p.2] + perp2 a₁ 1 * ψ ![p.1, 1, p.2]) = c₁₁ • tensorVec e₀' v₂.1 := by
        ext ⟨i, k⟩
        simp only [hpsi_ghz, Pi.smul_apply, smul_eq_mul, tensorVec, perp2,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e₀' i * v₂.1 k * hdot
      rw [heq] at hval
      have := (pairSupport ψ 0 2).smul_mem c₁₁⁻¹ hval
      rwa [smul_smul, inv_mul_cancel₀ hc11, one_smul] at this
    · -- Pair (1, 2): contract site 0 with `u₀` (annihilates `e₁`, gives `v₁ ⊗ v₂`)!
      have hval := hcontr.1 u₀.1
      have heq : (fun p : Fin 2 × Fin 2 =>
          u₀.1 0 * ψ ![0, p.1, p.2] + u₀.1 1 * ψ ![1, p.1, p.2]) = tensorVec v₁.1 v₂.1 := by
        ext ⟨j, k⟩
        simpa [u₀, A, B] using congr_fun hA' (j, k)
      simpa [heq] using hval
  · -- W-like branch (`c₁₁ = 0`): shift `e₀' = e₀ + c₀₀ • e₁`, pick `(e₁, v₁, v₂)`!
    push Not at hc11
    let e₀' : Qubit := e₀ + c₀₀ • e₁
    have he1_ne : e₁ ≠ 0 := by
      intro h0
      rcases hlam_ne with h | h
      · exact h (by simpa [e₁] using congr_fun h0 (1 : Fin 2))
      · exact h (neg_eq_zero.mp (by simpa [e₁] using congr_fun h0 (0 : Fin 2)))
    have hpsi_w : ∀ i j k : Fin 2,
        ψ ![i, j, k] = e₀' i * (v₁.1 j * v₂.1 k) +
          e₁ i * (c₀₁ * (v₁.1 j * w₂.1 k) + c₁₀ * (w₁.1 j * v₂.1 k)) := by
      intro i j k
      rw [hdecomp i j k, hB'_exp, hc11]
      simp only [e₀', Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVec, zero_smul, Pi.zero_apply]
      ring
    -- Both `c₀₁ ≠ 0` and `c₁₀ ≠ 0` by irreducibility of `ψ`!
    have hc01 : c₀₁ ≠ 0 := by
      intro h0
      apply hirr (fun x : Fin 3 => x = 2) ⟨2, rfl⟩ ⟨0, by decide⟩
      refine ⟨fun s₁ => v₂.1 (s₁ ⟨2, rfl⟩),
              fun s₂ => e₀' (s₂ ⟨0, by decide⟩) * v₁.1 (s₂ ⟨1, by decide⟩) +
                        c₁₀ * e₁ (s₂ ⟨0, by decide⟩) * w₁.1 (s₂ ⟨1, by decide⟩), ?_⟩
      intro s
      have hs : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hs]
      rw [hpsi_w, h0]; ring
    have hc10 : c₁₀ ≠ 0 := by
      intro h0
      apply hirr (fun x : Fin 3 => x = 1) ⟨1, rfl⟩ ⟨0, by decide⟩
      refine ⟨fun s₁ => v₁.1 (s₁ ⟨1, rfl⟩),
              fun s₂ => e₀' (s₂ ⟨0, by decide⟩) * v₂.1 (s₂ ⟨2, by decide⟩) +
                        c₀₁ * e₁ (s₂ ⟨0, by decide⟩) * w₂.1 (s₂ ⟨2, by decide⟩), ?_⟩
      intro s
      have hs : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hs]
      rw [hpsi_w, h0]; ring
    apply hmk ⟨e₁, he1_ne⟩ v₁ v₂
    · -- Pair (0, 1): contract site 2 with `perp2 v₂` (annihilates `v₂`, gives `c₀₁ • (e₁ ⊗ v₁)`)!
      have hval := hcontr.2.1 (perp2 v₂.1)
      have heq : (fun p : Fin 2 × Fin 2 =>
          perp2 v₂.1 0 * ψ ![p.1, p.2, 0] + perp2 v₂.1 1 * ψ ![p.1, p.2, 1]) =
          (-c₀₁) • tensorVec e₁ v₁.1 := by
        ext ⟨i, j⟩
        simp only [hpsi_w, Pi.smul_apply, smul_eq_mul, tensorVec, perp2,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -c₀₁ * e₁ i * v₁.1 j * hw₂_det
      rw [heq] at hval
      have := (pairSupport ψ 0 1).smul_mem (-c₀₁)⁻¹ hval
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc01), one_smul] at this
    · -- Pair (0, 2): contract site 1 with `perp2 v₁` (annihilates `v₁`, gives `-c₁₀ • (e₁ ⊗ v₂)`)!
      have hval := hcontr.2.2 (perp2 v₁.1)
      have heq : (fun p : Fin 2 × Fin 2 =>
          perp2 v₁.1 0 * ψ ![p.1, 0, p.2] + perp2 v₁.1 1 * ψ ![p.1, 1, p.2]) =
          (-c₁₀) • tensorVec e₁ v₂.1 := by
        ext ⟨i, k⟩
        simp only [hpsi_w, Pi.smul_apply, smul_eq_mul, tensorVec, perp2,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -c₁₀ * e₁ i * v₂.1 k * hw₁_det
      rw [heq] at hval
      have := (pairSupport ψ 0 2).smul_mem (-c₁₀)⁻¹ hval
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc10), one_smul] at this
    · -- Pair (1, 2): contract site 0 with `u₀` (gives `v₁ ⊗ v₂`)!
      have hval := hcontr.1 u₀.1
      have heq : (fun p : Fin 2 × Fin 2 =>
          u₀.1 0 * ψ ![0, p.1, p.2] + u₀.1 1 * ψ ![1, p.1, p.2]) = tensorVec v₁.1 v₂.1 := by
        ext ⟨j, k⟩
        simpa [u₀, A, B] using congr_fun hA' (j, k)
      simpa [heq] using hval

/-! ### Section 4: Bravyi (2006) Lemma 2 — Completion Identity & Greedy Assignment -/

/-- The symplectic `2 × 2` matrix `ε = [[0, 1], [-1, 0]]`. -/
def epsMat : Mat2 := ![![0, 1], ![-1, 0]]

/-- Completion matrix `A * ε * B`. -/
def compMat (A B : Mat2) : Mat2 := A * epsMat * B

lemma compMat_apply (A B : Mat2) (a c : Fin 2) :
    compMat A B a c = A a 0 * B 1 c - A a 1 * B 0 c := by
  rw [compMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [epsMat]
  ring

/-- Replace entries at three sites `i, j, k`. -/
def setThree {V : Type*} [DecidableEq V] (s : V → Fin 2) (i j k : V) (a b c : Fin 2) : V → Fin 2 :=
  fun x => if x = i then a else if x = j then b else if x = k then c else s x

/-- **The Algebraic Completion Identity** (Bravyi 2006):
    if `A ∈ pairAnn ψ i j` and `B ∈ pairAnn ψ j k` for distinct `i, j, k`,
    then `A * ε * B ∈ pairAnn ψ i k`! -/
lemma compMat_mem_pairAnn {V : Type*} [DecidableEq V] {ψ : State V}
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {A B : Mat2} (hA : A ∈ pairAnn ψ i j) (hB : B ∈ pairAnn ψ j k) :
    compMat A B ∈ pairAnn ψ i k := by
  rw [mem_pairAnn_iff] at hA hB ⊢
  intro t
  let x (a b c : Fin 2) : ℂ := ψ (setThree t i j k a b c)
  have hset_ij : ∀ (c : Fin 2) (a b : Fin 2),
      setTwo (setOne t k c) i j a b = setThree t i j k a b c := fun _ _ _ => rfl
  have hset_jk : ∀ (a : Fin 2) (b c : Fin 2),
      setTwo (setOne t i a) j k b c = setThree t i j k a b c := by
    intro a b c; ext v; simp only [setTwo, setOne, setThree]
    by_cases hvi : v = i
    · subst hvi; simp [hij, hik]
    · by_cases hvj : v = j
      · subst hvj; simp [hvi]
      · by_cases hvk : v = k
        · subst hvk; simp [hvi, hvj]
        · simp [hvi, hvj, hvk]
  have hset_ik : ∀ (a c : Fin 2),
      setTwo t i k a c = setThree t i j k a (t j) c := by
    intro a c; ext v; simp only [setTwo, setThree]
    by_cases hvi : v = i
    · subst hvi; simp
    · by_cases hvj : v = j
      · subst hvj; simp [hvi, hjk]
      · by_cases hvk : v = k
        · subst hvk; simp [hvi, hvj]
        · simp [hvi, hvj, hvk]
  have hA0 : A 0 0 * x 0 0 0 + A 0 1 * x 0 1 0 + A 1 0 * x 1 0 0 + A 1 1 * x 1 1 0 = 0 := by
    simpa [matPairing, slice, hset_ij, x] using hA (setOne t k 0)
  have hA1 : A 0 0 * x 0 0 1 + A 0 1 * x 0 1 1 + A 1 0 * x 1 0 1 + A 1 1 * x 1 1 1 = 0 := by
    simpa [matPairing, slice, hset_ij, x] using hA (setOne t k 1)
  have hB0 : B 0 0 * x 0 0 0 + B 0 1 * x 0 0 1 + B 1 0 * x 0 1 0 + B 1 1 * x 0 1 1 = 0 := by
    simpa [matPairing, slice, hset_jk, x] using hB (setOne t i 0)
  have hB1 : B 0 0 * x 1 0 0 + B 0 1 * x 1 0 1 + B 1 0 * x 1 1 0 + B 1 1 * x 1 1 1 = 0 := by
    simpa [matPairing, slice, hset_jk, x] using hB (setOne t i 1)
  simp only [matPairing, compMat_apply, slice, hset_ik]
  have htj : t j = 0 ∨ t j = 1 := by generalize hb : t j = b; fin_cases b <;> simp
  rcases htj with h | h
  · rw [h]
    change (A 0 0 * B 1 0 - A 0 1 * B 0 0) * x 0 0 0 +
           (A 0 0 * B 1 1 - A 0 1 * B 0 1) * x 0 0 1 +
           (A 1 0 * B 1 0 - A 1 1 * B 0 0) * x 1 0 0 +
           (A 1 0 * B 1 1 - A 1 1 * B 0 1) * x 1 0 1 = 0
    linear_combination B 1 0 * hA0 + B 1 1 * hA1 - A 0 1 * hB0 - A 1 1 * hB1
  · rw [h]
    change (A 0 0 * B 1 0 - A 0 1 * B 0 0) * x 0 1 0 +
           (A 0 0 * B 1 1 - A 0 1 * B 0 1) * x 0 1 1 +
           (A 1 0 * B 1 0 - A 1 1 * B 0 0) * x 1 1 0 +
           (A 1 0 * B 1 1 - A 1 1 * B 0 1) * x 1 1 1 = 0
    linear_combination -B 0 0 * hA0 - B 0 1 * hA1 + A 0 0 * hB0 + A 1 0 * hB1

/-- Unconditional polynomial identity tying completion to `perp2 (Aᵀ *ᵥ u)`! -/
lemma bilinForm_perp2_transpose_eq_neg_compMat (A B : Mat2) (u v : Qubit) :
    bilinForm B v (perp2 (Aᵀ *ᵥ u)) = -bilinForm (compMat A Bᵀ) u v := by
  simp only [bilinForm, perp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply, compMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Bravyi (2006) Lemma 2** via greedy sequential assignment:
    if every pair `u ≠ w` has `dim(pairAnn ψ u w) ≤ 1`, then there is a nonzero product state
    `v : V → NzQubit` satisfying EVERY pair support `pairSupport ψ u w`! -/
lemma ccdjz_case_dim1 {V : Type*} [Fintype V] [DecidableEq V] {ψ : State V}
    (hdim1 : ∀ u w : V, u ≠ w → ∀ A B : Mat2, A ∈ pairAnn ψ u w → B ∈ pairAnn ψ u w →
      A ≠ 0 → ∃ c : ℂ, B = c • A) :
    ∃ v : V → NzQubit, ∀ u w : V, u ≠ w →
      tensorVec (v u).1 (v w).1 ∈ pairSupport ψ u w := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  -- Strong induction on `k ≤ card V`: assign `v : Fin k → NzQubit` satisfying all pairs `< k`.
  have hgreedy : ∀ k : ℕ, (hk : k ≤ Fintype.card V) →
      ∃ v : Fin k → NzQubit, ∀ i j : Fin k, i ≠ j →
        ∀ A ∈ pairAnn ψ (e ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
                        (e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩),
          bilinForm A (v i).1 (v j).1 = 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hk)
      let xk : V := e ⟨k, hk⟩
      let xi (i : Fin k) : V := e ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩
      -- Choose `vk : NzQubit` satisfying all constraints from `i < k` to `k`!
      have hpick : ∃ vk : NzQubit, ∀ i : Fin k, ∀ B ∈ pairAnn ψ (xi i) xk,
          bilinForm B (v i).1 vk.1 = 0 := by
        by_cases hdem : ∃ (i₀ : Fin k) (A₀ : Mat2), A₀ ∈ pairAnn ψ (xi i₀) xk ∧
            ¬ IsLeftKer A₀ (v i₀).1
        · rcases hdem with ⟨i₀, A₀, hA₀_mem, hnotL⟩
          have hrow_ne : A₀ᵀ *ᵥ (v i₀).1 ≠ 0 := by
            intro h0; apply hnotL
            constructor
            · have := congr_fun h0 0
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
                Pi.zero_apply] at this
              linear_combination this
            · have := congr_fun h0 1
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
                Pi.zero_apply] at this
              linear_combination this
          refine ⟨⟨perp2 (A₀ᵀ *ᵥ (v i₀).1), perp2_ne_zero hrow_ne⟩, fun j B hB_mem => ?_⟩
          by_cases hji : j = i₀
          · subst hji
            have hA₀_ne : A₀ ≠ 0 := fun h0 => hnotL (by simp [IsLeftKer, h0])
            have hne_ik : xi j ≠ xk := by
              intro h; have := e.injective h
              have := congr_arg Fin.val this; simp at this; omega
            rcases hdim1 _ _ hne_ik A₀ B hA₀_mem hB_mem hA₀_ne with ⟨c, rfl⟩
            have hzero : bilinForm A₀ (v j).1 (perp2 (A₀ᵀ *ᵥ (v j).1)) = 0 := by
              simp only [bilinForm, perp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
              ring
            simp only [bilinForm, Matrix.smul_apply, smul_eq_mul] at hzero ⊢
            linear_combination c * hzero
          · -- `j ≠ i₀`: apply Completion Identity to `A₀ ∈ pairAnn(x_{i₀}, x_k)` and `Bᵀ ∈ pairAnn(x_k, x_j)`!
            have hne_ik : xi i₀ ≠ xk := by
              intro h; have := congr_arg Fin.val (e.injective h); simp at this; omega
            have hne_jk : xi j ≠ xk := by
              intro h; have := congr_arg Fin.val (e.injective h); simp at this; omega
            have hne_ij : xi i₀ ≠ xi j := by
              intro h; apply hji; apply Fin.ext
              have := congr_arg Fin.val (e.injective h); simpa using this.symm
            have hBt : Bᵀ ∈ pairAnn ψ xk (xi j) := transpose_mem_pairAnn hne_jk hB_mem
            have hC : compMat A₀ Bᵀ ∈ pairAnn ψ (xi i₀) (xi j) :=
              compMat_mem_pairAnn hne_ik hne_ij hne_jk.symm hA₀_mem hBt
            have hC0 : bilinForm (compMat A₀ Bᵀ) (v i₀).1 (v j).1 = 0 :=
              hv i₀ j (Ne.symm hji) _ hC
            rw [bilinForm_perp2_transpose_eq_neg_compMat, hC0, neg_zero]
        · push Not at hdem
          refine ⟨⟨![1, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩, ?_⟩
          intro i B hB
          exact bilinForm_eq_zero_of_leftKer (hdem i B hB) _
      rcases hpick with ⟨vk, hvk⟩
      let v' : Fin (k + 1) → NzQubit := fun i =>
        if hi : i.val < k then v ⟨i.val, hi⟩ else vk
      refine ⟨v', fun i j hij A hA => ?_⟩
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [v', hi, hj, ↓reduceDIte]
        have hij' : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := by
          intro h; apply hij; exact Fin.ext (congr_arg (Fin.val : Fin k → ℕ) h)
        exact hv ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij' A hA
      · have hjk : j.val = k := by omega
        simp only [v', hi, hj, ↓reduceDIte]
        have hA' : A ∈ pairAnn ψ (xi ⟨i.val, hi⟩) xk := by
          convert hA using 2; simp [xk, hjk]
        exact hvk ⟨i.val, hi⟩ A hA'
      · have hik : i.val = k := by omega
        simp only [v', hi, hj, ↓reduceDIte]
        have hne_ij : e ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≠ e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
          intro h; apply hij; exact Fin.ext (congr_arg (Fin.val : Fin (Fintype.card V) → ℕ) (e.injective h))
        have hAt : Aᵀ ∈ pairAnn ψ (xi ⟨j.val, hj⟩) xk := by
          have := transpose_mem_pairAnn hne_ij hA
          convert this using 2; simp [xk, hik]
        have h0 := hvk ⟨j.val, hj⟩ Aᵀ hAt
        simp only [bilinForm, Matrix.transpose_apply] at h0 ⊢
        linear_combination h0
      · exfalso; apply hij; exact Fin.ext (by omega)
  obtain ⟨v, hv⟩ := hgreedy (Fintype.card V) (le_refl _)
  refine ⟨fun x => v (e.symm x), fun u w huw => ?_⟩
  rw [matPairing_mem_iff_forall_ann]
  intro A hA
  rw [matPairing_eq_zero_iff_bilinForm]
  have hne : e.symm u ≠ e.symm w := fun h => huw (e.symm.injective h)
  have hA' : A ∈ pairAnn ψ (e ⟨(e.symm u).val, (e.symm u).isLt⟩)
                           (e ⟨(e.symm w).val, (e.symm w).isLt⟩) := by
    simpa [pairAnn, e.apply_symm_apply] using hA
  exact hv (e.symm u) (e.symm w) hne A hA'

/-! ### Section 5: Rank-2 Contraction Step (`n ≥ 4`) and Full CCDJZ Theorem 1 -/

/-- Helper to glue `(a, b)` on `{u, w}` with `v'` on `V' = {x // x ≠ w}`! -/
private lemma assemble_pairSupport_ext {V : Type*} [DecidableEq V] {ψ : State V}
    {u w : V} (huw : u ≠ w) (a b : NzQubit) (v' : {x : V // x ≠ w} → NzQubit)
    (hab_mem : tensorVec a.1 b.1 ∈ pairSupport ψ u w)
    (hxu_mem : ∀ z : {x : V // x ≠ w}, z ≠ ⟨u, huw⟩ → tensorVec (v' z).1 a.1 ∈ pairSupport ψ z.1 u)
    (hxw_mem : ∀ z : {x : V // x ≠ w}, z ≠ ⟨u, huw⟩ → tensorVec (v' z).1 b.1 ∈ pairSupport ψ z.1 w)
    (hoff : ∀ x y : {x : V // x ≠ w}, x ≠ y → x ≠ ⟨u, huw⟩ → y ≠ ⟨u, huw⟩ →
      tensorVec (v' x).1 (v' y).1 ∈ pairSupport ψ x.1 y.1) :
    ∃ v : V → NzQubit, ∀ x y : V, x ≠ y →
      tensorVec (v x).1 (v y).1 ∈ pairSupport ψ x y := by
  let v : V → NzQubit := fun x =>
    if hx : x = w then b else if x = u then a else v' ⟨x, hx⟩
  refine ⟨v, fun x y hxy => ?_⟩
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · exact absurd (hxw.trans hyw.symm) hxy
  · rw [hxw]
    by_cases hyu : y = u
    · rw [hyu]; simp only [v, ↓reduceDIte, huw, ↓reduceIte]
      exact tensorVec_swap_mem_pairSupport huw hab_mem
    · simp only [v, ↓reduceDIte, hyw, hyu, ↓reduceIte]
      exact tensorVec_swap_mem_pairSupport hyw
        (hxw_mem ⟨y, hyw⟩ (fun h => hyu (congr_arg Subtype.val h)))
  · rw [hyw]
    by_cases hxu : x = u
    · rw [hxu]; simp only [v, ↓reduceDIte, huw, ↓reduceIte]; exact hab_mem
    · simp only [v, ↓reduceDIte, hxw, hxu, ↓reduceIte]
      exact hxw_mem ⟨x, hxw⟩ (fun h => hxu (congr_arg Subtype.val h))
  · by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact absurd (hxu.trans hyu.symm) hxy
    · rw [hxu]; simp only [v, huw, ↓reduceDIte, ↓reduceIte, hyw, hyu]
      exact tensorVec_swap_mem_pairSupport hyu
        (hxu_mem ⟨y, hyw⟩ (fun h => hyu (congr_arg Subtype.val h)))
    · rw [hyu]; simp only [v, huw, ↓reduceDIte, ↓reduceIte, hxw, hxu]
      exact hxu_mem ⟨x, hxw⟩ (fun h => hxu (congr_arg Subtype.val h))
    · simp only [v, hxw, hyw, hxu, hyu, ↓reduceDIte, ↓reduceIte]
      have h1 : (⟨x, hxw⟩ : {z : V // z ≠ w}) ≠ ⟨y, hyw⟩ := fun h => hxy (congr_arg Subtype.val h)
      have h2 : (⟨x, hxw⟩ : {z : V // z ≠ w}) ≠ ⟨u, huw⟩ := fun h => hxu (congr_arg Subtype.val h)
      have h3 : (⟨y, hyw⟩ : {z : V // z ≠ w}) ≠ ⟨u, huw⟩ := fun h => hyu (congr_arg Subtype.val h)
      exact hoff ⟨x, hxw⟩ ⟨y, hyw⟩ h1 h2 h3

/-- **CCDJZ Theorem 1** (`ccdjz_thm1`):
    Every nonzero irreducible state `ψ` on `n ≥ 3` qubits admits a nonzero product state
    `v : V → NzQubit` such that `tensorVec (v u) (v w) ∈ pairSupport ψ u w` for all `u ≠ w`! -/
theorem ccdjz_thm1 : ∀ (n : ℕ), 3 ≤ n →
    ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {ψ : State V}, ψ ≠ 0 → IsIrreducible ψ →
        ∃ v : V → NzQubit, ∀ u w : V, u ≠ w →
          tensorVec (v u).1 (v w).1 ∈ pairSupport ψ u w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn3 V _ _ hcard ψ hψ hirr
    by_cases h3 : n = 3
    · -- Base case `n = 3`: transport `ψ` to `Fin 3` and apply `ccdjz_fin3`!
      let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq (hcard.trans h3)).symm
      let ψ3 : State (Fin 3) := fun s => ψ (fun x => s (e.symm x))
      have hψ3_ne : ψ3 ≠ 0 := by
        intro h0; apply hψ; ext s
        have := congr_fun h0 (fun i => s (e i))
        simpa [ψ3, e.apply_symm_apply] using this
      have hψ3_irr : IsIrreducible ψ3 := by
        intro P ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨φ₁, φ₂, hfac⟩
        apply hirr (fun x => P (e.symm x))
          ⟨e i₁, by simpa [e.symm_apply_apply] using hi₁⟩
          ⟨e i₂, by simpa [e.symm_apply_apply] using hi₂⟩
        refine ⟨fun s₁ => φ₁ (fun i => s₁ ⟨e i.1, by simpa [e.symm_apply_apply] using i.2⟩),
                fun s₂ => φ₂ (fun i => s₂ ⟨e i.1, by simpa [e.symm_apply_apply] using i.2⟩), ?_⟩
        intro s
        have := hfac (fun i => s (e i))
        simpa [ψ3, e.apply_symm_apply] using this
      obtain ⟨v3, hv3⟩ := ccdjz_fin3 hψ3_ne hψ3_irr
      refine ⟨fun x => v3 (e.symm x), fun u w huw => ?_⟩
      have hne : e.symm u ≠ e.symm w := fun h => huw (e.symm.injective h)
      have hmem := hv3 (e.symm u) (e.symm w) hne
      -- `pairSupport ψ3 (e.symm u) (e.symm w) ≤ pairSupport ψ u w`
      have hle : pairSupport ψ3 (e.symm u) (e.symm w) ≤ pairSupport ψ u w := by
        rw [pairSupport, Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        have heq : slice ψ3 (e.symm u) (e.symm w) t = slice ψ u w (fun x => t (e.symm x)) := by
          ext ⟨a, b⟩
          simp only [slice, ψ3]
          congr 1; ext x; simp only [setTwo]
          by_cases hxu : x = u
          · subst hxu; simp
          · by_cases hxw : x = w
            · subst hxw; simp [hxu, hne.symm]
            · have h1 : e.symm x ≠ e.symm u := fun h => hxu (e.symm.injective h)
              have h2 : e.symm x ≠ e.symm w := fun h => hxw (e.symm.injective h)
              simp [hxu, hxw, h1, h2]
        rw [heq]
        exact Submodule.subset_span ⟨_, rfl⟩
      exact hle hmem
    · -- `n ≥ 4`: split on whether EVERY pair has `dim(pairAnn) ≤ 1` or SOME pair has `dim(pairAnn) ≥ 2`!
      have hn4 : 4 ≤ n := by omega
      by_cases hdim1 : ∀ u w : V, u ≠ w → ∀ A B : Mat2,
          A ∈ pairAnn ψ u w → B ∈ pairAnn ψ u w → A ≠ 0 → ∃ c : ℂ, B = c • A
      · exact ccdjz_case_dim1 hdim1
      · -- Some pair `(u, w)` (`u ≠ w`) has 2 linearly independent annihilators `A₁, A₂`!
        push Not at hdim1
        rcases hdim1 with ⟨u, w, huw, A₁, A₂, hA₁, hA₂, hA₁_ne, hA₂_notsmul⟩
        have hA_ind : ∀ c₁ c₂ : ℂ, c₁ • A₁ + c₂ • A₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
          intro c₁ c₂ hc
          by_cases hc2 : c₂ = 0
          · rw [hc2, zero_smul, add_zero] at hc
            exact ⟨(smul_eq_zero.mp hc).resolve_right hA₁_ne, hc2⟩
          · exfalso
            apply hA₂_notsmul (-c₁ / c₂)
            have h1 : c₂ • A₂ = (-c₁) • A₁ := by
              ext i j; have := congr_fun (congr_fun hc i) j
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
              linear_combination this
            have h2 := congr_arg (c₂⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_smul] at h2
            simpa [div_eq_inv_mul] using h2
        -- Pick two linearly independent slices `E₀, E₁` in `pairSupport ψ u w`!
        have hex0 : ∃ t₀ : V → Fin 2, slice ψ u w t₀ ≠ 0 := by
          by_contra hall; push Not at hall
          apply hψ; ext s
          have := congr_fun (hall s) (s u, s w)
          simpa [slice, setTwo_self] using this
        rcases hex0 with ⟨t₀, hE₀_ne⟩
        let E₀ := slice ψ u w t₀
        have hex1 : ∃ t₁ : V → Fin 2, ∀ c : ℂ, slice ψ u w t₁ ≠ c • E₀ := by
          have := pairSupport_not_dim_one_of_irreducible hψ hirr (by omega) huw E₀
          push Not at this; exact this
        rcases hex1 with ⟨t₁, hE₁_not⟩
        let E₁ := slice ψ u w t₁
        have hE_ind : ∀ c₀ c₁ : ℂ, c₀ • E₀ + c₁ • E₁ = 0 → c₀ = 0 ∧ c₁ = 0 := by
          intro c₀ c₁ hc
          by_cases hc1 : c₁ = 0
          · rw [hc1, zero_smul, add_zero] at hc
            exact ⟨(smul_eq_zero.mp hc).resolve_right hE₀_ne, hc1⟩
          · exfalso
            apply hE₁_not (-c₀ / c₁)
            have h1 : c₁ • E₁ = (-c₀) • E₀ := by
              ext p; have := congr_fun hc p
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
              linear_combination this
            have h2 := congr_arg (c₁⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul] at h2
            simpa [div_eq_inv_mul] using h2
        -- By `two_indep_ann_basis`, `{E₀, E₁}` spans `pairSupport ψ u w`!
        have hspan := two_indep_ann_basis hA₁ hA₂ hA_ind
          (Submodule.subset_span ⟨t₀, rfl⟩) (Submodule.subset_span ⟨t₁, rfl⟩) hE_ind
        -- Pick two coordinates `p₀, p₁ : Fin 2 × Fin 2` where `det [[E₀ p₀, E₁ p₀], [E₀ p₁, E₁ p₁]] ≠ 0`!
        have hpairs : ∃ p₀ p₁ : Fin 2 × Fin 2, E₀ p₀ * E₁ p₁ - E₀ p₁ * E₁ p₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have hexp : ∃ p₀ : Fin 2 × Fin 2, E₀ p₀ ≠ 0 := by
            by_contra h0; push Not at h0; exact hE₀_ne (funext h0)
          rcases hexp with ⟨p₀, hp₀⟩
          apply hE₁_not (E₁ p₀ / E₀ p₀)
          ext p₁
          simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_right_cancel₀ hp₀
          have h0 := hall p₀ p₁
          dsimp only [E₁] at h0 ⊢
          field_simp [hp₀]; linear_combination h0
        rcases hpairs with ⟨p₀, p₁, hD⟩
        set D := E₀ p₀ * E₁ p₁ - E₀ p₁ * E₁ p₀
        -- Dual linear functionals `ℓ₀, ℓ₁` on `TwoQubit` with `ℓ₀ E₀ = 1, ℓ₀ E₁ = 0, ℓ₁ E₀ = 0, ℓ₁ E₁ = 1`!
        let ℓ₀ (x : TwoQubit) : ℂ := (E₁ p₁ * x p₀ - E₁ p₀ * x p₁) / D
        let ℓ₁ (x : TwoQubit) : ℂ := (-E₀ p₁ * x p₀ + E₀ p₀ * x p₁) / D
        have hcoeff : ∀ x ∈ pairSupport ψ u w, x = ℓ₀ x • E₀ + ℓ₁ x • E₁ := by
          intro x hx
          rcases hspan x hx with ⟨c₀, c₁, rfl⟩
          have hl0 : ℓ₀ (c₀ • E₀ + c₁ • E₁) = c₀ := by
            simp only [ℓ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [div_eq_iff hD]; simp only [D]; ring
          have hl1 : ℓ₁ (c₀ • E₀ + c₁ • E₁) = c₁ := by
            simp only [ℓ₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [div_eq_iff hD]; simp only [D]; ring
          rw [hl0, hl1]
        -- Define the contracted `(n - 1)`-qubit state `φ` on `V' := {x : V // x ≠ w}`!
        let V' := {x : V // x ≠ w}
        let u' : V' := ⟨u, huw⟩
        let liftS (s' : V' → Fin 2) (a b : Fin 2) : V → Fin 2 :=
          fun x => if hx : x = w then b else if x = u then a else s' ⟨x, hx⟩
        let φ : State V' := fun s' =>
          if s' u' = 0 then ℓ₀ (fun p => ψ (liftS s' p.1 p.2))
          else ℓ₁ (fun p => ψ (liftS s' p.1 p.2))
        have hlift_slice : ∀ (s' : V' → Fin 2),
            (fun p : Fin 2 × Fin 2 => ψ (liftS s' p.1 p.2)) =
              slice ψ u w (liftS s' 0 0) := by
          intro s'; ext ⟨a, b⟩; simp only [slice]; congr 1; ext x
          simp only [liftS, setTwo]
          by_cases hxw : x = w
          · subst hxw; simp [huw.symm]
          · by_cases hxu : x = u
            · subst hxu; simp [hxw]
            · simp [hxw, hxu]
        have hpsi_from_phi : ∀ s : V → Fin 2,
            ψ s = φ (fun x => if x = u' then 0 else s x.1) * E₀ (s u, s w) +
                  φ (fun x => if x = u' then 1 else s x.1) * E₁ (s u, s w) := by
          intro s
          have hmem : slice ψ u w s ∈ pairSupport ψ u w := Submodule.subset_span ⟨s, rfl⟩
          have hrec := congr_fun (hcoeff _ hmem) (s u, s w)
          simp only [slice, setTwo_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrec
          have h0_eq : φ (fun x => if x = u' then 0 else s x.1) = ℓ₀ (slice ψ u w s) := by
            simp only [φ, ↓reduceIte]
            congr 1; ext ⟨a, b⟩; simp only [slice]
            congr 1; ext x; simp only [liftS, setTwo]
            by_cases hxw : x = w
            · subst hxw; simp [huw.symm]
            · by_cases hxu : x = u
              · subst hxu; simp [hxw]
              · have hne' : (⟨x, hxw⟩ : V') ≠ u' := fun h => hxu (congr_arg Subtype.val h)
                simp [hxw, hxu, hne']
          have h1_eq : φ (fun x => if x = u' then 1 else s x.1) = ℓ₁ (slice ψ u w s) := by
            simp only [φ, Fin.reduceEq, ↓reduceIte]
            congr 1; ext ⟨a, b⟩; simp only [slice]
            congr 1; ext x; simp only [liftS, setTwo]
            by_cases hxw : x = w
            · subst hxw; simp [huw.symm]
            · by_cases hxu : x = u
              · subst hxu; simp [hxw]
              · have hne' : (⟨x, hxw⟩ : V') ≠ u' := fun h => hxu (congr_arg Subtype.val h)
                simp [hxw, hxu, hne']
          rw [h0_eq, h1_eq]
          exact hrec
        have hφ_ne : φ ≠ 0 := by
          intro h0; apply hψ; ext s
          rw [hpsi_from_phi s, h0]; simp
        have hφ_irr : IsIrreducible φ := by
          intro P' ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨φ₁, φ₂, hfac⟩
          -- Put `w` on the SAME side of the partition as `u'`!
          let P : V → Prop := fun x => if hx : x = w then P' u' else P' ⟨x, hx⟩
          have hP_pos : ∃ x, P x := ⟨x₁.1, by simp [P, x₁.2, hx₁]⟩
          have hP_neg : ∃ y, ¬ P y := ⟨x₂.1, by simp [P, x₂.2, hx₂]⟩
          apply hirr P hP_pos hP_neg
          by_cases hPu : P' u'
          · -- `{u, w} ⊆ P`: factor `φ₂` out on `¬ P`!
            refine ⟨fun s₁ =>
              φ₁ (fun y => if y.1 = u' then 0 else s₁ ⟨y.1.1, by simp [P, y.1.2, y.2]⟩) *
                E₀ (s₁ ⟨u, by simp [P, huw]; exact hPu⟩, s₁ ⟨w, by simp [P, hPu]⟩) +
              φ₁ (fun y => if y.1 = u' then 1 else s₁ ⟨y.1.1, by simp [P, y.1.2, y.2]⟩) *
                E₁ (s₁ ⟨u, by simp [P, huw]; exact hPu⟩, s₁ ⟨w, by simp [P, hPu]⟩),
              fun s₂ => φ₂ (fun y => s₂ ⟨y.1.1, by simp [P, y.1.2, y.2]⟩), ?_⟩
            intro s
            dsimp only
            rw [hpsi_from_phi s,
              hfac (fun x => if x = u' then 0 else s x.1),
              hfac (fun x => if x = u' then 1 else s x.1)]
            have h20 : (fun y : {x : V' // ¬ P' x} => if y.1 = u' then (0 : Fin 2) else s y.1.1) =
                       (fun y : {x : V' // ¬ P' x} => s y.1.1) := by
              ext y; have : y.1 ≠ u' := fun h => y.2 (h ▸ hPu); simp [this]
            have h21 : (fun y : {x : V' // ¬ P' x} => if y.1 = u' then (1 : Fin 2) else s y.1.1) =
                       (fun y : {x : V' // ¬ P' x} => s y.1.1) := by
              ext y; have : y.1 ≠ u' := fun h => y.2 (h ▸ hPu); simp [this]
            rw [h20, h21]; ring
          · -- `{u, w} ⊆ ¬ P`: factor `φ₁` out on `P`!
            refine ⟨fun s₁ => φ₁ (fun y => s₁ ⟨y.1.1, by simp [P, y.1.2, y.2]⟩),
              fun s₂ =>
              φ₂ (fun y => if y.1 = u' then 0 else s₂ ⟨y.1.1, by simp [P, y.1.2, y.2]⟩) *
                E₀ (s₂ ⟨u, by simp [P, huw]; exact hPu⟩, s₂ ⟨w, by simp [P, hPu]⟩) +
              φ₂ (fun y => if y.1 = u' then 1 else s₂ ⟨y.1.1, by simp [P, y.1.2, y.2]⟩) *
                E₁ (s₂ ⟨u, by simp [P, huw]; exact hPu⟩, s₂ ⟨w, by simp [P, hPu]⟩), ?_⟩
            intro s
            dsimp only
            rw [hpsi_from_phi s,
              hfac (fun x => if x = u' then 0 else s x.1),
              hfac (fun x => if x = u' then 1 else s x.1)]
            have h10 : (fun y : {x : V' // P' x} => if y.1 = u' then (0 : Fin 2) else s y.1.1) =
                       (fun y : {x : V' // P' x} => s y.1.1) := by
              ext y; have : y.1 ≠ u' := fun h => hPu (h ▸ y.2); simp [this]
            have h11 : (fun y : {x : V' // P' x} => if y.1 = u' then (1 : Fin 2) else s y.1.1) =
                       (fun y : {x : V' // P' x} => s y.1.1) := by
              ext y; have : y.1 ≠ u' := fun h => hPu (h ▸ y.2); simp [this]
            rw [h10, h11]; ring
        -- Apply induction hypothesis to `φ` on `V'` (`card V' = n - 1 ≥ 3`)!
        have hcard' : Fintype.card V' = n - 1 := by
          have h1 : Fintype.card V' = Fintype.card V - Fintype.card {x : V // x = w} :=
            Fintype.card_subtype_compl (fun x => x = w)
          have h2 : Fintype.card {x : V // x = w} = 1 := Fintype.card_unique
          rw [h1, h2, hcard]
        obtain ⟨v', hv'⟩ := ih (n - 1) (by omega) (by omega) hcard' hφ_ne hφ_irr
        -- Helper 1: for `x, y : V'` distinct from `u'`, `pairSupport φ x y ≤ pairSupport ψ x.1 y.1`!
        have hsupp_off : ∀ (x y : V'), x ≠ y → x ≠ u' → y ≠ u' →
            pairSupport φ x y ≤ pairSupport ψ x.1 y.1 := by
          intro x y hxy hxu hyu
          rw [pairSupport, Submodule.span_le]
          rintro _ ⟨t', rfl⟩
          have h0 : slice φ x y t' =
              if t' u' = 0 then
                (E₁ p₁ / D) • slice ψ x.1 y.1 (liftS t' p₀.1 p₀.2) +
                (-E₁ p₀ / D) • slice ψ x.1 y.1 (liftS t' p₁.1 p₁.2)
              else
                (-E₀ p₁ / D) • slice ψ x.1 y.1 (liftS t' p₀.1 p₀.2) +
                (E₀ p₀ / D) • slice ψ x.1 y.1 (liftS t' p₁.1 p₁.2) := by
            have hset_u : setTwo t' x y 0 0 u' = t' u' := by
              simp [setTwo, hxu.symm, hyu.symm]
            have hset_lift : ∀ a b p1 p2,
                liftS (setTwo t' x y a b) p1 p2 = setTwo (liftS t' p1 p2) x.1 y.1 a b := by
              intro a b p1 p2; ext z; simp only [liftS, setTwo]
              by_cases hzw : z = w
              · rw [hzw]; simp [x.2.symm, y.2.symm]
              · by_cases hzu : z = u
                · rw [hzu]
                  have h1 : u ≠ x.1 := fun h => hxu (Subtype.ext h.symm)
                  have h2 : u ≠ y.1 := fun h => hyu (Subtype.ext h.symm)
                  simp [huw, h1, h2]
                · by_cases hzx : z = x.1
                  · have hxne : x.1 ≠ u := fun h => hxu (Subtype.ext h)
                    rw [hzx]; simp [x.2, hxne]
                  · by_cases hzy : z = y.1
                    · have hyne : y.1 ≠ u := fun h => hyu (Subtype.ext h)
                      have hyx : y.1 ≠ x.1 := fun h => hxy (Subtype.ext h.symm)
                      rw [hzy]; simp [y.2, hyne, hyx, hxy.symm]
                    · have h1 : (⟨z, hzw⟩ : V') ≠ x := fun h => hzx (congr_arg Subtype.val h)
                      have h2 : (⟨z, hzw⟩ : V') ≠ y := fun h => hzy (congr_arg Subtype.val h)
                      simp [hzw, hzu, hzx, hzy, h1, h2]
            ext ⟨a, b⟩
            have htu' : setTwo t' x y a b u' = t' u' := by simp [setTwo, hxu.symm, hyu.symm]
            by_cases htu : t' u' = 0
            · simp only [slice, φ, htu', htu, ↓reduceIte, ℓ₀, hset_lift, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              ring
            · simp only [slice, φ, htu', htu, ↓reduceIte, ℓ₁, hset_lift, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              ring
          rw [h0]
          split_ifs
          · exact (pairSupport ψ x.1 y.1).add_mem
              ((pairSupport ψ x.1 y.1).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
              ((pairSupport ψ x.1 y.1).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
          · exact (pairSupport ψ x.1 y.1).add_mem
              ((pairSupport ψ x.1 y.1).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
              ((pairSupport ψ x.1 y.1).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
        -- Helper 2: for `x : V'` (`x ≠ u'`), contracting `β := (v' u') 0 • E₀ + (v' u') 1 • E₁`
        -- on site `w` (resp. `u`) stays in `pairSupport ψ x.1 u` (resp. `pairSupport ψ x.1 w`)!
        let β : TwoQubit := (v' u').1 0 • E₀ + (v' u').1 1 • E₁
        have hβ_ne : β ≠ 0 := by
          intro h0
          have hc := hE_ind _ _ h0
          exact (v' u').2 (by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> [exact hc.1; exact hc.2])
        have hβ_mem : β ∈ pairSupport ψ u w :=
          (pairSupport ψ u w).add_mem
            ((pairSupport ψ u w).smul_mem _ (Submodule.subset_span ⟨t₀, rfl⟩))
            ((pairSupport ψ u w).smul_mem _ (Submodule.subset_span ⟨t₁, rfl⟩))
        have hcross_u : ∀ (x : V') (hxu : x ≠ u') (b : Fin 2),
            tensorVec (v' x).1 (fun a => β (a, b)) ∈ pairSupport ψ x.1 u := by
          intro x hxu b
          let Lu : TwoQubit →ₗ[ℂ] TwoQubit :=
            { toFun := fun z p => z (p.1, 0) * E₀ (p.2, b) + z (p.1, 1) * E₁ (p.2, b)
              map_add' := fun z₁ z₂ => by ext p; simp; ring
              map_smul' := fun c z => by ext p; simp; ring }
          have hLu_le : Submodule.map Lu (pairSupport φ x u') ≤ pairSupport ψ x.1 u := by
            rw [pairSupport, Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨t', rfl⟩, rfl⟩
            have heq : Lu (slice φ x u' t') = slice ψ x.1 u (liftS t' 0 b) := by
              ext ⟨a, c⟩
              simp only [Lu, LinearMap.coe_mk, AddHom.coe_mk, slice]
              rw [hpsi_from_phi (setTwo (liftS t' 0 b) x.1 u a c)]
              have hu_val : setTwo (liftS t' 0 b) x.1 u a c u = c := by
                have hne : x.1 ≠ u := fun h => hxu (Subtype.ext h)
                simp [setTwo, hne.symm]
              have hw_val : setTwo (liftS t' 0 b) x.1 u a c w = b := by
                simp [setTwo, x.2.symm, huw.symm, liftS]
              rw [hu_val, hw_val]
              have h0_arg : (fun z : V' => if z = u' then (0 : Fin 2) else setTwo (liftS t' 0 b) x.1 u a c z.1) =
                  setTwo t' x u' a 0 := by
                ext z; simp only [setTwo, liftS]
                by_cases hzu : z = u'
                · subst hzu; simp [hxu.symm]
                · by_cases hzx : z = x
                  · subst hzx; simp [hxu]
                  · have h1 : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
                    have h2 : z.1 ≠ u := fun h => hzu (Subtype.ext h)
                    simp [hzu, hzx, h1, h2, z.2]
              have h1_arg : (fun z : V' => if z = u' then (1 : Fin 2) else setTwo (liftS t' 0 b) x.1 u a c z.1) =
                  setTwo t' x u' a 1 := by
                ext z; simp only [setTwo, liftS]
                by_cases hzu : z = u'
                · subst hzu; simp [hxu.symm]
                · by_cases hzx : z = x
                  · subst hzx; simp [hxu]
                  · have h1 : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
                    have h2 : z.1 ≠ u := fun h => hzu (Subtype.ext h)
                    simp [hzu, hzx, h1, h2, z.2]
              rw [h0_arg, h1_arg]
            rw [heq]
            exact Submodule.subset_span ⟨_, rfl⟩
          have hmem := hLu_le ⟨_, hv' x u' hxu, rfl⟩
          have hval : Lu (tensorVec (v' x).1 (v' u').1) = tensorVec (v' x).1 (fun a => β (a, b)) := by
            ext ⟨a, c⟩; simp [Lu, tensorVec, β]; ring
          rwa [hval] at hmem
        have hcross_w : ∀ (x : V') (hxu : x ≠ u') (a : Fin 2),
            tensorVec (v' x).1 (fun b => β (a, b)) ∈ pairSupport ψ x.1 w := by
          intro x hxu a
          let Lw : TwoQubit →ₗ[ℂ] TwoQubit :=
            { toFun := fun z p => z (p.1, 0) * E₀ (a, p.2) + z (p.1, 1) * E₁ (a, p.2)
              map_add' := fun z₁ z₂ => by ext p; simp; ring
              map_smul' := fun c z => by ext p; simp; ring }
          have hLw_le : Submodule.map Lw (pairSupport φ x u') ≤ pairSupport ψ x.1 w := by
            rw [pairSupport, Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨t', rfl⟩, rfl⟩
            have heq : Lw (slice φ x u' t') = slice ψ x.1 w (liftS t' a 0) := by
              ext ⟨c, b⟩
              simp only [Lw, LinearMap.coe_mk, AddHom.coe_mk, slice]
              rw [hpsi_from_phi (setTwo (liftS t' a 0) x.1 w c b)]
              have hu_val : setTwo (liftS t' a 0) x.1 w c b u = a := by
                have hne : u ≠ x.1 := fun h => hxu (Subtype.ext h.symm)
                simp [setTwo, hne, huw, liftS]
              have hw_val : setTwo (liftS t' a 0) x.1 w c b w = b := by
                simp [setTwo, x.2.symm]
              rw [hu_val, hw_val]
              have h0_arg : (fun z : V' => if z = u' then (0 : Fin 2) else setTwo (liftS t' a 0) x.1 w c b z.1) =
                  setTwo t' x u' c 0 := by
                ext z; simp only [setTwo, liftS]
                by_cases hzu : z = u'
                · subst hzu; simp [hxu.symm]
                · by_cases hzx : z = x
                  · subst hzx; simp [hxu]
                  · have h1 : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
                    have h2 : z.1 ≠ u := fun h => hzu (Subtype.ext h)
                    simp [hzu, hzx, h1, h2, z.2]
              have h1_arg : (fun z : V' => if z = u' then (1 : Fin 2) else setTwo (liftS t' a 0) x.1 w c b z.1) =
                  setTwo t' x u' c 1 := by
                ext z; simp only [setTwo, liftS]
                by_cases hzu : z = u'
                · subst hzu; simp [hxu.symm]
                · by_cases hzx : z = x
                  · subst hzx; simp [hxu]
                  · have h1 : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
                    have h2 : z.1 ≠ u := fun h => hzu (Subtype.ext h)
                    simp [hzu, hzx, h1, h2, z.2]
              rw [h0_arg, h1_arg]
            rw [heq]
            exact Submodule.subset_span ⟨_, rfl⟩
          have hmem := hLw_le ⟨_, hv' x u' hxu, rfl⟩
          have hval : Lw (tensorVec (v' x).1 (v' u').1) = tensorVec (v' x).1 (fun b => β (a, b)) := by
            ext ⟨c, b⟩; simp [Lw, tensorVec, β]; ring
          rwa [hval] at hmem
        -- Clear large local hypotheses before case splitting on `β` for fast elaboration
        clear hspan hcoeff hpsi_from_phi hφ_irr hlift_slice
        -- Now split on whether `β` is separable (`det β = 0`) or entangled (`det β ≠ 0`)!
        by_cases hdetβ : β (0, 0) * β (1, 1) - β (0, 1) * β (1, 0) = 0
        · -- Subcase A1: `β = tensorVec a b`!
          obtain ⟨a, b, hβ_eq⟩ := factor_rank_one_twoQubit hβ_ne hdetβ
          have hab_mem : tensorVec a.1 b.1 ∈ pairSupport ψ u w := by rw [← hβ_eq]; exact hβ_mem
          have hxu_mem : ∀ (z : V') (hzu : z ≠ u'), tensorVec (v' z).1 a.1 ∈ pairSupport ψ z.1 u := by
            intro z hzu
            rcases nzQubit_cases b with hb0 | hb1
            · have hm := hcross_u z hzu 0
              have heq : (fun c => β (c, 0)) = b.1 0 • a.1 := by ext c; simp [hβ_eq, tensorVec]; ring
              rw [heq] at hm
              have : tensorVec (v' z).1 (b.1 0 • a.1) = b.1 0 • tensorVec (v' z).1 a.1 := by
                ext ⟨i, j⟩; simp [tensorVec]; ring
              rw [this] at hm
              have := (pairSupport ψ z.1 u).smul_mem (b.1 0)⁻¹ hm
              rwa [smul_smul, inv_mul_cancel₀ hb0, one_smul] at this
            · have hm := hcross_u z hzu 1
              have heq : (fun c => β (c, 1)) = b.1 1 • a.1 := by ext c; simp [hβ_eq, tensorVec]; ring
              rw [heq] at hm
              have : tensorVec (v' z).1 (b.1 1 • a.1) = b.1 1 • tensorVec (v' z).1 a.1 := by
                ext ⟨i, j⟩; simp [tensorVec]; ring
              rw [this] at hm
              have := (pairSupport ψ z.1 u).smul_mem (b.1 1)⁻¹ hm
              rwa [smul_smul, inv_mul_cancel₀ hb1, one_smul] at this
          have hxw_mem : ∀ (z : V') (hzu : z ≠ u'), tensorVec (v' z).1 b.1 ∈ pairSupport ψ z.1 w := by
            intro z hzu
            rcases nzQubit_cases a with ha0 | ha1
            · have hm := hcross_w z hzu 0
              have heq : (fun c => β (0, c)) = a.1 0 • b.1 := by ext c; simp [hβ_eq, tensorVec]
              rw [heq] at hm
              have : tensorVec (v' z).1 (a.1 0 • b.1) = a.1 0 • tensorVec (v' z).1 b.1 := by
                ext ⟨i, j⟩; simp [tensorVec]; ring
              rw [this] at hm
              have := (pairSupport ψ z.1 w).smul_mem (a.1 0)⁻¹ hm
              rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
            · have hm := hcross_w z hzu 1
              have heq : (fun c => β (1, c)) = a.1 1 • b.1 := by ext c; simp [hβ_eq, tensorVec]
              rw [heq] at hm
              have : tensorVec (v' z).1 (a.1 1 • b.1) = a.1 1 • tensorVec (v' z).1 b.1 := by
                ext ⟨i, j⟩; simp [tensorVec]; ring
              rw [this] at hm
              have := (pairSupport ψ z.1 w).smul_mem (a.1 1)⁻¹ hm
              rwa [smul_smul, inv_mul_cancel₀ ha1, one_smul] at this
          exact assemble_pairSupport_ext huw a b v' hab_mem hxu_mem hxw_mem
            (fun x y h1 h2 h3 => hsupp_off x y h1 h2 h3 (hv' x y h1))
        · -- Subcase A2: `β` is entangled (`det β ≠ 0`), so `v' z ⊗ ℂ² ≤ pairSupport ψ z u` and `pairSupport ψ z w`!
          -- Pick ANY nonzero product vector `a ⊗ b ∈ span{E₀, E₁} ≤ pairSupport ψ u w`!
          obtain ⟨c₀, c₁, _, a, b, hab⟩ := exists_prod_in_span_two hE_ind
          have hab_mem : tensorVec a.1 b.1 ∈ pairSupport ψ u w := by
            rw [← hab]
            exact (pairSupport ψ u w).add_mem
              ((pairSupport ψ u w).smul_mem _ (Submodule.subset_span ⟨t₀, rfl⟩))
              ((pairSupport ψ u w).smul_mem _ (Submodule.subset_span ⟨t₁, rfl⟩))
          set Dβ := β (0, 0) * β (1, 1) - β (0, 1) * β (1, 0)
          have hxu_all : ∀ (z : V') (hzu : z ≠ u') (q : Qubit),
              tensorVec (v' z).1 q ∈ pairSupport ψ z.1 u := by
            intro z hzu q
            have h0 := hcross_u z hzu 0
            have h1 := hcross_u z hzu 1
            have hcomb : tensorVec (v' z).1 q =
                ((q 0 * β (1, 1) - q 1 * β (0, 1)) / Dβ) • tensorVec (v' z).1 (fun c => β (c, 0)) +
                ((-q 0 * β (1, 0) + q 1 * β (0, 0)) / Dβ) • tensorVec (v' z).1 (fun c => β (c, 1)) := by
              ext ⟨i, j⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVec]
              fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one]; field_simp [hdetβ]; simp only [Dβ]; ring)
            rw [hcomb]
            exact (pairSupport ψ z.1 u).add_mem
              ((pairSupport ψ z.1 u).smul_mem _ h0) ((pairSupport ψ z.1 u).smul_mem _ h1)
          have hxw_all : ∀ (z : V') (hzu : z ≠ u') (q : Qubit),
              tensorVec (v' z).1 q ∈ pairSupport ψ z.1 w := by
            intro z hzu q
            have h0 := hcross_w z hzu 0
            have h1 := hcross_w z hzu 1
            have hcomb : tensorVec (v' z).1 q =
                ((q 0 * β (1, 1) - q 1 * β (1, 0)) / Dβ) • tensorVec (v' z).1 (fun c => β (0, c)) +
                ((-q 0 * β (0, 1) + q 1 * β (0, 0)) / Dβ) • tensorVec (v' z).1 (fun c => β (1, c)) := by
              ext ⟨i, j⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVec]
              fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one]; field_simp [hdetβ]; simp only [Dβ]; ring)
            rw [hcomb]
            exact (pairSupport ψ z.1 w).add_mem
              ((pairSupport ψ z.1 w).smul_mem _ h0) ((pairSupport ψ z.1 w).smul_mem _ h1)
          exact assemble_pairSupport_ext huw a b v' hab_mem
            (fun z hzu => hxu_all z hzu a.1) (fun z hzu => hxw_all z hzu b.1)
            (fun x y h1 h2 h3 => hsupp_off x y h1 h2 h3 (hv' x y h1))

/-! ### Section 6: CCDJZ Theorem 2 — `MonomerDimerSupport` -/

/-- A monomer-dimer support certificate for a many-body qubit state `ψ : State V`:
    sites with `mate x = x` are monomers with nonzero qubit `mono x`;
    sites with `mate x ≠ x` are paired into entangled dimers `{x, mate x}`. -/
structure MonomerDimerSupport {V : Type*} [DecidableEq V] (ψ : State V) where
  mate : V → V
  mate_invol : ∀ x, mate (mate x) = x
  mono : V → NzQubit
  mono_mem : ∀ u, mate u = u → (mono u).1 ∈ singleSupport ψ u
  dimer_full : ∀ u, mate u ≠ u → ∀ x : Qubit, x ∈ singleSupport ψ u
  mm : ∀ u w, u ≠ w → mate u = u → mate w = w →
    tensorVec (mono u).1 (mono w).1 ∈ pairSupport ψ u w
  md : ∀ u w, mate u = u → mate w ≠ w →
    ∀ y : Qubit, tensorVec (mono u).1 y ∈ pairSupport ψ u w
  dm : ∀ u w, mate u ≠ u → mate w = w →
    ∀ x : Qubit, tensorVec x (mono w).1 ∈ pairSupport ψ u w
  dd : ∀ u w, u ≠ w → mate u ≠ u → mate w ≠ w → w ≠ mate u →
    ∀ x y : Qubit, tensorVec x y ∈ pairSupport ψ u w

/-- **CCDJZ Theorem 2** (`exists_monomerDimerSupport`):
    EVERY nonzero `n`-qubit state admits a `MonomerDimerSupport` certificate! -/
theorem exists_monomerDimerSupport : ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ {ψ : State V}, ψ ≠ 0 → Nonempty (MonomerDimerSupport ψ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard ψ hψ
    let q0 : NzQubit := ⟨![1, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))⟩
    by_cases h0 : n = 0
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans h0)
      exact ⟨{
        mate := id, mate_invol := fun x => hempty.elim x, mono := fun x => hempty.elim x
        mono_mem := fun u => hempty.elim u, dimer_full := fun u => hempty.elim u
        mm := fun u => hempty.elim u, md := fun u => hempty.elim u
        dm := fun u => hempty.elim u, dd := fun u => hempty.elim u }⟩
    by_cases h1 : n = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hex : ∃ s₀ : V → Fin 2, ψ s₀ ≠ 0 := by
        by_contra h; push Not at h; exact hψ (funext h)
      rcases hex with ⟨s₀, hs₀⟩
      refine ⟨{
        mate := id, mate_invol := fun _ => rfl
        mono := fun u => ⟨sliceOne ψ u s₀, fun h => hs₀ (by
          have := congr_fun h (s₀ u)
          have hself : setOne s₀ u (s₀ u) = s₀ := by ext x; simp only [setOne]; split_ifs with hx; exact hx.symm ▸ rfl; rfl
          simpa [sliceOne, hself] using this)⟩
        mono_mem := fun u _ => Submodule.subset_span ⟨s₀, rfl⟩
        dimer_full := fun u hu => absurd rfl hu
        mm := fun u w huw => absurd (hsub.elim u w) huw
        md := fun _ w _ hw => absurd rfl hw
        dm := fun u _ hu => absurd rfl hu
        dd := fun u _ _ hu => absurd rfl hu }⟩
    by_cases hirr : IsIrreducible ψ
    · by_cases h2 : n = 2
      · -- Irreducible 2-qubit state: one entangled dimer!
        have hpair : ∀ x : V, ∃ y : V, y ≠ x ∧ ∀ z : V, z = x ∨ z = y := by
          intro x
          have hex : ∃ y : V, y ≠ x := by
            by_contra hall; push Not at hall
            have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
            omega
          rcases hex with ⟨y, hyx⟩
          refine ⟨y, hyx, fun z => ?_⟩
          by_contra hnot; push Not at hnot
          have hsub : ({x, y, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          have h3 : ({x, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hnot.2]
            · simp [hyx.symm, Ne.symm hnot.1]
          omega
        choose mate hmate_ne hmate_cov using hpair
        have hmate_invol : ∀ x, mate (mate x) = x := by
          intro x
          rcases hmate_cov x (mate (mate x)) with h | h
          · exact h
          · exact absurd h (hmate_ne (mate x))
        have hfull : ∀ u : V, ∀ x : Qubit, x ∈ singleSupport ψ u := fun u x => by
          rw [singleSupport_eq_top_of_irreducible hψ hirr (by omega) u]; trivial
        exact ⟨{
          mate := mate, mate_invol := hmate_invol, mono := fun _ => q0
          mono_mem := fun u hu => absurd hu (hmate_ne u)
          dimer_full := fun u _ => hfull u
          mm := fun u _ _ hu => absurd hu (hmate_ne u)
          md := fun u _ hu => absurd hu (hmate_ne u)
          dm := fun _ w _ hw => absurd hw (hmate_ne w)
          dd := fun u w huw _ _ hwm => by
            rcases hmate_cov u w with rfl | h
            · exact absurd rfl huw
            · exact absurd h hwm }⟩
      · -- Irreducible `n ≥ 3`-qubit state: CCDJZ Theorem 1 gives all monomers!
        obtain ⟨v, hv⟩ := ccdjz_thm1 n (by omega) hcard hψ hirr
        refine ⟨{
          mate := id, mate_invol := fun _ => rfl, mono := v
          mono_mem := fun u _ => by
            have hex : ∃ w : V, w ≠ u := by
              by_contra hall; push Not at hall
              have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
              omega
            rcases hex with ⟨w, hwu⟩
            exact mem_singleSupport_of_tensor_mem_pairSupport hwu.symm (v w).2 (hv u w hwu.symm)
          dimer_full := fun u hu => absurd rfl hu
          mm := fun u w huw _ _ => hv u w huw
          md := fun _ w _ hw => absurd rfl hw
          dm := fun u _ hu => absurd rfl hu
          dd := fun u _ _ hu => absurd rfl hu }⟩
    · -- Reducible `ψ`: split across a nontrivial bipartition `P` and apply IH to BOTH sides!
      simp only [IsIrreducible] at hirr
      push Not at hirr
      rcases hirr with ⟨P, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ψ₁, ψ₂, hfac⟩
      classical
      let V₁ := {x : V // P x}
      let V₂ := {x : V // ¬ P x}
      have hcard_sum : Fintype.card V₁ + Fintype.card V₂ = Fintype.card V := by
        have hc := Fintype.card_subtype_compl P
        have hle := Fintype.card_subtype_le P
        dsimp only [V₁, V₂]
        omega
      have hpos1 : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨⟨x₁, hx₁⟩⟩
      have hpos2 : 0 < Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨⟨x₂, hx₂⟩⟩
      have hψ₁_ne : ψ₁ ≠ 0 := by
        intro h0; apply hψ; ext s; rw [hfac, h0]; simp
      have hψ₂_ne : ψ₂ ≠ 0 := by
        intro h0; apply hψ; ext s; rw [hfac, h0]; simp
      obtain ⟨md₁⟩ := ih (Fintype.card V₁) (by omega) rfl hψ₁_ne
      obtain ⟨md₂⟩ := ih (Fintype.card V₂) (by omega) rfl hψ₂_ne
      -- Pick nonzero reference configurations `t₁, t₂` on `V₁, V₂`
      have ht1 : ∃ t₁ : V₁ → Fin 2, ψ₁ t₁ ≠ 0 := by
        by_contra h; push Not at h; exact hψ₁_ne (funext h)
      have ht2 : ∃ t₂ : V₂ → Fin 2, ψ₂ t₂ ≠ 0 := by
        by_contra h; push Not at h; exact hψ₂_ne (funext h)
      rcases ht1 with ⟨t₁, ht₁⟩
      rcases ht2 with ⟨t₂, ht₂⟩
      -- Helper: combine configs on `V₁` and `V₂`
      let glue (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2) : V → Fin 2 :=
        fun x => if hx : P x then s₁ ⟨x, hx⟩ else s₂ ⟨x, hx⟩
      have hψ_glue : ∀ s₁ s₂, ψ (glue s₁ s₂) = ψ₁ s₁ * ψ₂ s₂ := by
        intro s₁ s₂; rw [hfac]
        congr 1
        · congr 1; ext ⟨x, hx⟩; simp [glue, hx]
        · congr 1; ext ⟨x, hx⟩; simp [glue, hx]
      -- Support transfer helpers:
      have hsingle1 : ∀ u : V₁, singleSupport ψ₁ u ≤ singleSupport ψ u.1 := by
        intro u; rw [singleSupport, Submodule.span_le]
        rintro _ ⟨s₁, rfl⟩
        have heq : sliceOne ψ u.1 (glue s₁ t₂) = ψ₂ t₂ • sliceOne ψ₁ u s₁ := by
          ext a; simp only [sliceOne, Pi.smul_apply, smul_eq_mul]
          have hs : setOne (glue s₁ t₂) u.1 a = glue (setOne s₁ u a) t₂ := by
            ext x; simp only [setOne, glue]
            by_cases hxu : x = u.1
            · subst hxu; simp [u.2]
            · by_cases hPx : P x
              · have hne : (⟨x, hPx⟩ : V₁) ≠ u := fun h => hxu (congr_arg Subtype.val h)
                simp [hxu, hPx, hne]
              · simp [hxu, hPx]
          rw [hs, hψ_glue]; ring
        have hmem : sliceOne ψ u.1 (glue s₁ t₂) ∈ singleSupport ψ u.1 := Submodule.subset_span ⟨_, rfl⟩
        rw [heq] at hmem
        have := (singleSupport ψ u.1).smul_mem (ψ₂ t₂)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ ht₂, one_smul] at this
      have hsingle2 : ∀ u : V₂, singleSupport ψ₂ u ≤ singleSupport ψ u.1 := by
        intro u; rw [singleSupport, Submodule.span_le]
        rintro _ ⟨s₂, rfl⟩
        have heq : sliceOne ψ u.1 (glue t₁ s₂) = ψ₁ t₁ • sliceOne ψ₂ u s₂ := by
          ext a; simp only [sliceOne, Pi.smul_apply, smul_eq_mul]
          have hs : setOne (glue t₁ s₂) u.1 a = glue t₁ (setOne s₂ u a) := by
            ext x; simp only [setOne, glue]
            by_cases hxu : x = u.1
            · subst hxu; simp [u.2]
            · by_cases hPx : P x
              · simp [hxu, hPx]
              · have hne : (⟨x, hPx⟩ : V₂) ≠ u := fun h => hxu (congr_arg Subtype.val h)
                simp [hxu, hPx, hne]
          rw [hs, hψ_glue]
        have hmem : sliceOne ψ u.1 (glue t₁ s₂) ∈ singleSupport ψ u.1 := Submodule.subset_span ⟨_, rfl⟩
        rw [heq] at hmem
        have := (singleSupport ψ u.1).smul_mem (ψ₁ t₁)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ ht₁, one_smul] at this
      have hpair1 : ∀ u w : V₁, u ≠ w → pairSupport ψ₁ u w ≤ pairSupport ψ u.1 w.1 := by
        intro u w huw; rw [pairSupport, Submodule.span_le]
        rintro _ ⟨s₁, rfl⟩
        have heq : slice ψ u.1 w.1 (glue s₁ t₂) = ψ₂ t₂ • slice ψ₁ u w s₁ := by
          ext ⟨a, b⟩; simp only [slice, Pi.smul_apply, smul_eq_mul]
          have hs : setTwo (glue s₁ t₂) u.1 w.1 a b = glue (setTwo s₁ u w a b) t₂ := by
            ext x; simp only [setTwo, glue]
            by_cases hxu : x = u.1
            · subst hxu; simp [u.2]
            · by_cases hxw : x = w.1
              · subst hxw; simp [hxu, w.2, huw.symm]
              · by_cases hPx : P x
                · have h1 : (⟨x, hPx⟩ : V₁) ≠ u := fun h => hxu (congr_arg Subtype.val h)
                  have h2 : (⟨x, hPx⟩ : V₁) ≠ w := fun h => hxw (congr_arg Subtype.val h)
                  simp [hxu, hxw, hPx, h1, h2]
                · simp [hxu, hxw, hPx]
          rw [hs, hψ_glue]; ring
        have hmem : slice ψ u.1 w.1 (glue s₁ t₂) ∈ pairSupport ψ u.1 w.1 := Submodule.subset_span ⟨_, rfl⟩
        rw [heq] at hmem
        have := (pairSupport ψ u.1 w.1).smul_mem (ψ₂ t₂)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ ht₂, one_smul] at this
      have hpair2 : ∀ u w : V₂, u ≠ w → pairSupport ψ₂ u w ≤ pairSupport ψ u.1 w.1 := by
        intro u w huw; rw [pairSupport, Submodule.span_le]
        rintro _ ⟨s₂, rfl⟩
        have heq : slice ψ u.1 w.1 (glue t₁ s₂) = ψ₁ t₁ • slice ψ₂ u w s₂ := by
          ext ⟨a, b⟩; simp only [slice, Pi.smul_apply, smul_eq_mul]
          have hs : setTwo (glue t₁ s₂) u.1 w.1 a b = glue t₁ (setTwo s₂ u w a b) := by
            ext x; simp only [setTwo, glue]
            by_cases hxu : x = u.1
            · subst hxu; simp [u.2]
            · by_cases hxw : x = w.1
              · subst hxw; simp [hxu, w.2, huw.symm]
              · by_cases hPx : P x
                · simp [hxu, hxw, hPx]
                · have h1 : (⟨x, hPx⟩ : V₂) ≠ u := fun h => hxu (congr_arg Subtype.val h)
                  have h2 : (⟨x, hPx⟩ : V₂) ≠ w := fun h => hxw (congr_arg Subtype.val h)
                  simp [hxu, hxw, hPx, h1, h2]
          rw [hs, hψ_glue]
        have hmem : slice ψ u.1 w.1 (glue t₁ s₂) ∈ pairSupport ψ u.1 w.1 := Submodule.subset_span ⟨_, rfl⟩
        rw [heq] at hmem
        have := (pairSupport ψ u.1 w.1).smul_mem (ψ₁ t₁)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ ht₁, one_smul] at this
      have hcross12 : ∀ (u : V₁) (w : V₂) (x y : Qubit),
          x ∈ singleSupport ψ₁ u → y ∈ singleSupport ψ₂ w →
            tensorVec x y ∈ pairSupport ψ u.1 w.1 := by
        intro u w x y hx hy
        have hgen : ∀ (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2),
            tensorVec (sliceOne ψ₁ u s₁) (sliceOne ψ₂ w s₂) ∈ pairSupport ψ u.1 w.1 := by
          intro s₁ s₂
          have heq : slice ψ u.1 w.1 (glue s₁ s₂) = tensorVec (sliceOne ψ₁ u s₁) (sliceOne ψ₂ w s₂) := by
            ext ⟨a, b⟩; simp only [slice, tensorVec, sliceOne]
            have hs : setTwo (glue s₁ s₂) u.1 w.1 a b = glue (setOne s₁ u a) (setOne s₂ w b) := by
              ext z; simp only [setTwo, setOne, glue]
              by_cases hzu : z = u.1
              · subst hzu; simp [u.2]
              · by_cases hzw : z = w.1
                · subst hzw; simp [hzu, w.2]
                · by_cases hPz : P z
                  · have h1 : (⟨z, hPz⟩ : V₁) ≠ u := fun h => hzu (congr_arg Subtype.val h)
                    simp [hzu, hzw, hPz, h1]
                  · have h2 : (⟨z, hPz⟩ : V₂) ≠ w := fun h => hzw (congr_arg Subtype.val h)
                    simp [hzu, hzw, hPz, h2]
            rw [hs, hψ_glue]
          rw [← heq]
          exact Submodule.subset_span ⟨_, rfl⟩
        -- Bilinear span induction on `hx` then `hy`!
        refine Submodule.span_induction (p := fun x' _ => tensorVec x' y ∈ pairSupport ψ u.1 w.1)
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨s₁, rfl⟩
          refine Submodule.span_induction
            (p := fun y' _ => tensorVec (sliceOne ψ₁ u s₁) y' ∈ pairSupport ψ u.1 w.1)
            ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨s₂, rfl⟩; exact hgen s₁ s₂
          · have : tensorVec (sliceOne ψ₁ u s₁) 0 = 0 := by ext p; simp [tensorVec]
            rw [this]; exact Submodule.zero_mem _
          · intro y₁ y₂ _ _ h1 h2
            have : tensorVec (sliceOne ψ₁ u s₁) (y₁ + y₂) =
                tensorVec (sliceOne ψ₁ u s₁) y₁ + tensorVec (sliceOne ψ₁ u s₁) y₂ := by
              ext p; simp [tensorVec]; ring
            rw [this]; exact Submodule.add_mem _ h1 h2
          · intro c y₁ _ h1
            have : tensorVec (sliceOne ψ₁ u s₁) (c • y₁) = c • tensorVec (sliceOne ψ₁ u s₁) y₁ := by
              ext p; simp [tensorVec]; ring
            rw [this]; exact Submodule.smul_mem _ c h1
        · have : tensorVec 0 y = 0 := by ext p; simp [tensorVec]
          rw [this]; exact Submodule.zero_mem _
        · intro x₁ x₂ _ _ h1 h2
          have : tensorVec (x₁ + x₂) y = tensorVec x₁ y + tensorVec x₂ y := by
            ext p; simp [tensorVec]; ring
          rw [this]; exact Submodule.add_mem _ h1 h2
        · intro c x₁ _ h1
          have : tensorVec (c • x₁) y = c • tensorVec x₁ y := by
            ext p; simp [tensorVec]; ring
          rw [this]; exact Submodule.smul_mem _ c h1
      -- Assemble the combined `MonomerDimerSupport ψ`!
      let mate : V → V := fun x => if hx : P x then (md₁.mate ⟨x, hx⟩).1 else (md₂.mate ⟨x, hx⟩).1
      let mono : V → NzQubit := fun x => if hx : P x then md₁.mono ⟨x, hx⟩ else md₂.mono ⟨x, hx⟩
      have hmate_eq1 : ∀ (u : V₁), mate u.1 = u.1 ↔ md₁.mate u = u := by
        intro u; simp only [mate, u.2, ↓reduceDIte]
        exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
      have hmate_eq2 : ∀ (u : V₂), mate u.1 = u.1 ↔ md₂.mate u = u := by
        intro u; simp only [mate, u.2, ↓reduceDIte]
        exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
      refine ⟨{
        mate := mate
        mate_invol := fun x => by
          by_cases hx : P x
          · simp only [mate, hx, ↓reduceDIte, (md₁.mate ⟨x, hx⟩).2, Subtype.coe_eta, md₁.mate_invol]
          · simp only [mate, hx, ↓reduceDIte, (md₂.mate ⟨x, hx⟩).2, Subtype.coe_eta, md₂.mate_invol]
        mono := mono
        mono_mem := fun u hu => by
          by_cases hPu : P u
          · simp only [mono, hPu, ↓reduceDIte]
            exact hsingle1 ⟨u, hPu⟩ (md₁.mono_mem ⟨u, hPu⟩ ((hmate_eq1 ⟨u, hPu⟩).mp hu))
          · simp only [mono, hPu, ↓reduceDIte]
            exact hsingle2 ⟨u, hPu⟩ (md₂.mono_mem ⟨u, hPu⟩ ((hmate_eq2 ⟨u, hPu⟩).mp hu))
        dimer_full := fun u hu x => by
          by_cases hPu : P u
          · exact hsingle1 ⟨u, hPu⟩ (md₁.dimer_full ⟨u, hPu⟩ (fun h => hu ((hmate_eq1 ⟨u, hPu⟩).mpr h)) x)
          · exact hsingle2 ⟨u, hPu⟩ (md₂.dimer_full ⟨u, hPu⟩ (fun h => hu ((hmate_eq2 ⟨u, hPu⟩).mpr h)) x)
        mm := fun u w huw hu hw => by
          by_cases hPu : P u <;> by_cases hPw : P w
          · simp only [mono, hPu, hPw, ↓reduceDIte]
            exact hpair1 ⟨u, hPu⟩ ⟨w, hPw⟩ (fun h => huw (congr_arg Subtype.val h))
              (md₁.mm _ _ (fun h => huw (congr_arg Subtype.val h))
                ((hmate_eq1 ⟨u, hPu⟩).mp hu) ((hmate_eq1 ⟨w, hPw⟩).mp hw))
          · simp only [mono, hPu, hPw, ↓reduceDIte]
            exact hcross12 ⟨u, hPu⟩ ⟨w, hPw⟩ _ _
              (md₁.mono_mem _ ((hmate_eq1 ⟨u, hPu⟩).mp hu))
              (md₂.mono_mem _ ((hmate_eq2 ⟨w, hPw⟩).mp hw))
          · simp only [mono, hPu, hPw, ↓reduceDIte]
            exact tensorVec_swap_mem_pairSupport huw.symm
              (hcross12 ⟨w, hPw⟩ ⟨u, hPu⟩ _ _
                (md₁.mono_mem _ ((hmate_eq1 ⟨w, hPw⟩).mp hw))
                (md₂.mono_mem _ ((hmate_eq2 ⟨u, hPu⟩).mp hu)))
          · simp only [mono, hPu, hPw, ↓reduceDIte]
            exact hpair2 ⟨u, hPu⟩ ⟨w, hPw⟩ (fun h => huw (congr_arg Subtype.val h))
              (md₂.mm _ _ (fun h => huw (congr_arg Subtype.val h))
                ((hmate_eq2 ⟨u, hPu⟩).mp hu) ((hmate_eq2 ⟨w, hPw⟩).mp hw))
        md := fun u w hu hw y => by
          by_cases hPu : P u <;> by_cases hPw : P w
          · simp only [mono, hPu, ↓reduceDIte]
            have huw : (⟨u, hPu⟩ : V₁) ≠ ⟨w, hPw⟩ := fun h => by
              have h1 := (hmate_eq1 ⟨u, hPu⟩).mp hu
              rw [h] at h1; exact hw ((hmate_eq1 ⟨w, hPw⟩).mpr h1)
            exact hpair1 ⟨u, hPu⟩ ⟨w, hPw⟩ huw
              (md₁.md _ _ ((hmate_eq1 ⟨u, hPu⟩).mp hu) (fun h => hw ((hmate_eq1 ⟨w, hPw⟩).mpr h)) y)
          · simp only [mono, hPu, ↓reduceDIte]
            exact hcross12 ⟨u, hPu⟩ ⟨w, hPw⟩ _ _
              (md₁.mono_mem _ ((hmate_eq1 ⟨u, hPu⟩).mp hu))
              (md₂.dimer_full _ (fun h => hw ((hmate_eq2 ⟨w, hPw⟩).mpr h)) y)
          · simp only [mono, hPu, ↓reduceDIte]
            have huw : u ≠ w := fun h => hPu (h ▸ hPw)
            exact tensorVec_swap_mem_pairSupport huw.symm
              (hcross12 ⟨w, hPw⟩ ⟨u, hPu⟩ _ _
                (md₁.dimer_full _ (fun h => hw ((hmate_eq1 ⟨w, hPw⟩).mpr h)) y)
                (md₂.mono_mem _ ((hmate_eq2 ⟨u, hPu⟩).mp hu)))
          · simp only [mono, hPu, ↓reduceDIte]
            have huw : (⟨u, hPu⟩ : V₂) ≠ ⟨w, hPw⟩ := fun h => by
              have h1 := (hmate_eq2 ⟨u, hPu⟩).mp hu
              rw [h] at h1; exact hw ((hmate_eq2 ⟨w, hPw⟩).mpr h1)
            exact hpair2 ⟨u, hPu⟩ ⟨w, hPw⟩ huw
              (md₂.md _ _ ((hmate_eq2 ⟨u, hPu⟩).mp hu) (fun h => hw ((hmate_eq2 ⟨w, hPw⟩).mpr h)) y)
        dm := fun u w hu hw x => by
          by_cases hPu : P u <;> by_cases hPw : P w
          · simp only [mono, hPw, ↓reduceDIte]
            have huw : (⟨u, hPu⟩ : V₁) ≠ ⟨w, hPw⟩ := fun h => by
              have h1 := (hmate_eq1 ⟨w, hPw⟩).mp hw
              rw [← h] at h1; exact hu ((hmate_eq1 ⟨u, hPu⟩).mpr h1)
            exact hpair1 ⟨u, hPu⟩ ⟨w, hPw⟩ huw
              (md₁.dm _ _ (fun h => hu ((hmate_eq1 ⟨u, hPu⟩).mpr h)) ((hmate_eq1 ⟨w, hPw⟩).mp hw) x)
          · simp only [mono, hPw, ↓reduceDIte]
            exact hcross12 ⟨u, hPu⟩ ⟨w, hPw⟩ _ _
              (md₁.dimer_full _ (fun h => hu ((hmate_eq1 ⟨u, hPu⟩).mpr h)) x)
              (md₂.mono_mem _ ((hmate_eq2 ⟨w, hPw⟩).mp hw))
          · simp only [mono, hPw, ↓reduceDIte]
            have huw : u ≠ w := fun h => hPu (h ▸ hPw)
            exact tensorVec_swap_mem_pairSupport huw.symm
              (hcross12 ⟨w, hPw⟩ ⟨u, hPu⟩ _ _
                (md₁.mono_mem _ ((hmate_eq1 ⟨w, hPw⟩).mp hw))
                (md₂.dimer_full _ (fun h => hu ((hmate_eq2 ⟨u, hPu⟩).mpr h)) x))
          · simp only [mono, hPw, ↓reduceDIte]
            have huw : (⟨u, hPu⟩ : V₂) ≠ ⟨w, hPw⟩ := fun h => by
              have h1 := (hmate_eq2 ⟨w, hPw⟩).mp hw
              rw [← h] at h1; exact hu ((hmate_eq2 ⟨u, hPu⟩).mpr h1)
            exact hpair2 ⟨u, hPu⟩ ⟨w, hPw⟩ huw
              (md₂.dm _ _ (fun h => hu ((hmate_eq2 ⟨u, hPu⟩).mpr h)) ((hmate_eq2 ⟨w, hPw⟩).mp hw) x)
        dd := fun u w huw hu hw hwm x y => by
          by_cases hPu : P u <;> by_cases hPw : P w
          · exact hpair1 ⟨u, hPu⟩ ⟨w, hPw⟩ (fun h => huw (congr_arg Subtype.val h))
              (md₁.dd _ _ (fun h => huw (congr_arg Subtype.val h))
                (fun h => hu ((hmate_eq1 ⟨u, hPu⟩).mpr h))
                (fun h => hw ((hmate_eq1 ⟨w, hPw⟩).mpr h))
                (fun h => hwm (by simp only [mate, hPu, ↓reduceDIte]; exact congr_arg Subtype.val h)) x y)
          · exact hcross12 ⟨u, hPu⟩ ⟨w, hPw⟩ _ _
              (md₁.dimer_full _ (fun h => hu ((hmate_eq1 ⟨u, hPu⟩).mpr h)) x)
              (md₂.dimer_full _ (fun h => hw ((hmate_eq2 ⟨w, hPw⟩).mpr h)) y)
          · exact tensorVec_swap_mem_pairSupport huw.symm
              (hcross12 ⟨w, hPw⟩ ⟨u, hPu⟩ _ _
                (md₁.dimer_full _ (fun h => hw ((hmate_eq1 ⟨w, hPw⟩).mpr h)) y)
                (md₂.dimer_full _ (fun h => hu ((hmate_eq2 ⟨u, hPu⟩).mpr h)) x))
          · exact hpair2 ⟨u, hPu⟩ ⟨w, hPw⟩ (fun h => huw (congr_arg Subtype.val h))
              (md₂.dd _ _ (fun h => huw (congr_arg Subtype.val h))
                (fun h => hu ((hmate_eq2 ⟨u, hPu⟩).mpr h))
                (fun h => hw ((hmate_eq2 ⟨w, hPw⟩).mpr h))
                (fun h => hwm (by simp only [mate, hPu, ↓reduceDIte]; exact congr_arg Subtype.val h)) x y) }⟩

/-! ### Section 7: 1D & 2D Dimer Elimination Lemmas -/

/-- If `K ≤ TwoQubit` contains all product states `tensorVec x y`, then `K = ⊤`! -/
lemma eq_top_of_all_tensorVec {K : Submodule ℂ TwoQubit}
    (hall : ∀ x y : Qubit, tensorVec x y ∈ K) : K = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z = z (0, 0) • tensorVec ![1, 0] ![1, 0] + z (0, 1) • tensorVec ![1, 0] ![0, 1] +
                z (1, 0) • tensorVec ![0, 1] ![1, 0] + z (1, 1) • tensorVec ![0, 1] ![0, 1] := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVec]
  rw [hz]
  exact K.add_mem (K.add_mem (K.add_mem
    (K.smul_mem _ (hall _ _)) (K.smul_mem _ (hall _ _)))
    (K.smul_mem _ (hall _ _))) (K.smul_mem _ (hall _ _))

/-- If `ℂ² ⊗ b₁ ≤ K` and `ℂ² ⊗ b₂ ≤ K` for proper `K ≠ ⊤`, then `b₁` and `b₂` are collinear! -/
lemma collinear_of_left_full {K : Submodule ℂ TwoQubit} (hK : K ≠ ⊤) {b₁ b₂ : NzQubit}
    (h1 : ∀ x : Qubit, tensorVec x b₁.1 ∈ K) (h2 : ∀ x : Qubit, tensorVec x b₂.1 ∈ K) :
    (Quotient.mk p1Setoid b₁ : P1) = Quotient.mk p1Setoid b₂ := by
  rw [mkP1_eq_iff]
  by_contra hnc
  have hd : b₁.1 0 * b₂.1 1 - b₁.1 1 * b₂.1 0 ≠ 0 := sub_ne_zero.mpr hnc
  apply hK
  apply eq_top_of_all_tensorVec
  intro x y
  set D := b₁.1 0 * b₂.1 1 - b₁.1 1 * b₂.1 0
  have hy : y = ((y 0 * b₂.1 1 - y 1 * b₂.1 0) / D) • b₁.1 +
                ((b₁.1 0 * y 1 - b₁.1 1 * y 0) / D) • b₂.1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hd]; simp only [D]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hd]; simp only [D]; ring
  have ht : tensorVec x y =
      ((y 0 * b₂.1 1 - y 1 * b₂.1 0) / D) • tensorVec x b₁.1 +
      ((b₁.1 0 * y 1 - b₁.1 1 * y 0) / D) • tensorVec x b₂.1 := by
    conv_lhs => rw [hy]
    ext ⟨i, j⟩; simp [tensorVec]; ring
  rw [ht]
  exact K.add_mem (K.smul_mem _ (h1 x)) (K.smul_mem _ (h2 x))

/-- Symmetric version: if `a₁ ⊗ ℂ² ≤ K` and `a₂ ⊗ ℂ² ≤ K` for proper `K ≠ ⊤`, then `a₁ ∥ a₂`! -/
lemma collinear_of_right_full {K : Submodule ℂ TwoQubit} (hK : K ≠ ⊤) {a₁ a₂ : NzQubit}
    (h1 : ∀ y : Qubit, tensorVec a₁.1 y ∈ K) (h2 : ∀ y : Qubit, tensorVec a₂.1 y ∈ K) :
    (Quotient.mk p1Setoid a₁ : P1) = Quotient.mk p1Setoid a₂ := by
  rw [mkP1_eq_iff]
  by_contra hnc
  have hd : a₁.1 0 * a₂.1 1 - a₁.1 1 * a₂.1 0 ≠ 0 := sub_ne_zero.mpr hnc
  apply hK
  apply eq_top_of_all_tensorVec
  intro x y
  set D := a₁.1 0 * a₂.1 1 - a₁.1 1 * a₂.1 0
  have hx : x = ((x 0 * a₂.1 1 - x 1 * a₂.1 0) / D) • a₁.1 +
                ((a₁.1 0 * x 1 - a₁.1 1 * x 0) / D) • a₂.1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hd]; simp only [D]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hd]; simp only [D]; ring
  have ht : tensorVec x y =
      ((x 0 * a₂.1 1 - x 1 * a₂.1 0) / D) • tensorVec a₁.1 y +
      ((a₁.1 0 * x 1 - a₁.1 1 * x 0) / D) • tensorVec a₂.1 y := by
    conv_lhs => rw [hx]
    ext ⟨i, j⟩; simp [tensorVec]; ring
  rw [ht]
  exact K.add_mem (K.smul_mem _ (h1 y)) (K.smul_mem _ (h2 y))

/-- **1D Open Dimer Elimination (`L ≥ 3`, `K ≠ ⊤`)**: frustration-freeness implies a product coloring! -/
theorem exists_prod_1D_open_of_ff {K : Submodule ℂ TwoQubit} (hK : K ≠ ⊤) {L : ℕ} (hL : 3 ≤ L)
    {ψ : State (Fin L)} (hψ : ψ ≠ 0)
    (hsat : ∀ (i : Fin L) (hi : i.val + 1 < L), SatisfiesEdge K i ⟨i.val + 1, hi⟩ ψ) :
    ∃ z : Fin L → P1, ∀ (i : Fin L) (hi : i.val + 1 < L),
      ProdRel K (z i) (z ⟨i.val + 1, hi⟩) := by
  obtain ⟨md⟩ := exists_monomerDimerSupport L (Fintype.card_fin L) hψ
  let p0 : P1 := mkP1 ![1, 0] (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2)))
  have hedge : ∀ (i : Fin L) (hi : i.val + 1 < L),
      pairSupport ψ i ⟨i.val + 1, hi⟩ ≤ K := fun i hi =>
    (satisfiesEdge_iff_pairSupport_le K _ _ ψ).mp (hsat i hi)
  by_cases hadj : ∃ (i : Fin L) (hi : i.val + 1 < L), md.mate i = ⟨i.val + 1, hi⟩
  · -- Adjacent dimer `(i, i+1)`: since `L ≥ 3`, either `i + 2 < L` or `0 < i`, giving a neighbor monomer `b` with `b ⊗ b ∈ K`!
    rcases hadj with ⟨i, hi, hmate⟩
    have hi_dimer : md.mate i ≠ i := by
      intro h; rw [hmate] at h; have := congr_arg Fin.val h; simp at this
    have hi1_dimer : md.mate ⟨i.val + 1, hi⟩ ≠ ⟨i.val + 1, hi⟩ := by
      intro h; have h2 : md.mate (md.mate i) = md.mate i := by rwa [hmate]
      rw [md.mate_invol] at h2; exact hi_dimer h2.symm
    by_cases hright : i.val + 2 < L
    · let u : Fin L := ⟨i.val + 1, hi⟩
      let v : Fin L := ⟨i.val + 2, hright⟩
      have huv : u ≠ v := by intro h; have := congr_arg Fin.val h; simp [u, v] at this
      have hvm : v ≠ md.mate u := by
        have hmu : md.mate u = i := by simp only [u, ← hmate, md.mate_invol]
        intro h; rw [hmu] at h; have := congr_arg Fin.val h; simp [v] at this
      have hv_mono : md.mate v = v := by
        by_contra hvd
        exact hK (eq_top_of_all_tensorVec fun x y => hedge u hright (md.dd u v huv hi1_dimer hvd hvm x y))
      refine ⟨fun _ => Quotient.mk p1Setoid (md.mono v), fun _ _ => ?_⟩
      rw [prodRel_mk]
      exact hedge u hright (md.dm u v hi1_dimer hv_mono (md.mono v).1)
    · have hleft : 0 < i.val := by omega
      let v : Fin L := ⟨i.val - 1, by omega⟩
      have hvi_lt : v.val + 1 < L := by simp [v]; omega
      have hvi_eq : (⟨v.val + 1, hvi_lt⟩ : Fin L) = i := Fin.ext (by simp [v]; omega)
      have hvi : v ≠ i := by intro h; have := congr_arg Fin.val h; simp [v] at this; omega
      have him : i ≠ md.mate v := by
        intro h; have : md.mate i = v := by rw [h, md.mate_invol]
        rw [hmate] at this; have := congr_arg Fin.val this; simp [v] at this; omega
      have hv_mono : md.mate v = v := by
        by_contra hvd
        have hle : pairSupport ψ v i ≤ K := by rw [← hvi_eq]; exact hedge v hvi_lt
        exact hK (eq_top_of_all_tensorVec fun x y => hle (md.dd v i hvi hvd hi_dimer him x y))
      refine ⟨fun _ => Quotient.mk p1Setoid (md.mono v), fun _ _ => ?_⟩
      rw [prodRel_mk]
      have hle : pairSupport ψ v i ≤ K := by rw [← hvi_eq]; exact hedge v hvi_lt
      exact hle (md.md v i hv_mono hi_dimer (md.mono v).1)
  · -- No adjacent dimer: replace every dimer site with `p0`!
    push Not at hadj
    refine ⟨fun x => if md.mate x = x then Quotient.mk p1Setoid (md.mono x) else p0, fun i hi => ?_⟩
    let j : Fin L := ⟨i.val + 1, hi⟩
    have hij : i ≠ j := by intro h; have := congr_arg Fin.val h; simp [j] at this
    by_cases hmi : md.mate i = i <;> by_cases hmj : md.mate j = j
    · simp only [j] at hmj; simp only [hmi, hmj, ↓reduceIte, prodRel_mk]
      exact hedge i hi (md.mm i j hij hmi hmj)
    · simp only [j] at hmj; simp only [hmi, hmj, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedge i hi (md.md i j hmi hmj _)
    · simp only [j] at hmj; simp only [hmi, hmj, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedge i hi (md.dm i j hmi hmj _)
    · exfalso
      have hjm : j ≠ md.mate i := Ne.symm (hadj i hi)
      exact hK (eq_top_of_all_tensorVec fun x y => hedge i hi (md.dd i j hij hmi hmj hjm x y))

/-- **1D Periodic Dimer Elimination (`L = 3`, `K ≠ ⊤`)**: frustration-freeness implies a 3-cycle of `ProdRel K`! -/
theorem exists_prod_1D_periodic_of_ff {K : Submodule ℂ TwoQubit} (hK : K ≠ ⊤)
    {ψ : State (Fin 3)} (hψ : ψ ≠ 0)
    (hsat : ∀ i : Fin 3, SatisfiesEdge K i ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ψ) :
    ∃ z : Fin 3 → P1, ProdRel K (z 0) (z 1) ∧ ProdRel K (z 1) (z 2) ∧ ProdRel K (z 2) (z 0) := by
  obtain ⟨md⟩ := exists_monomerDimerSupport 3 (Fintype.card_fin 3) hψ
  let next (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hedge : ∀ i : Fin 3, pairSupport ψ i (next i) ≤ K := fun i =>
    (satisfiesEdge_iff_pairSupport_le K _ _ ψ).mp (hsat i)
  by_cases hex : ∃ i : Fin 3, md.mate i ≠ i
  · -- On 3 vertices, any dimer leaves exactly 1 monomer `v`, which is connected by a directed edge to/from the dimer!
    rcases hex with ⟨i, hi⟩
    have hnotall : ∃ v : Fin 3, md.mate v = v := by
      by_contra hall; push Not at hall
      -- Involution without fixed points on Fin 3 is impossible!
      have h0 : md.mate 0 = 1 ∨ md.mate 0 = 2 := by
        have := hall 0; generalize hm : md.mate 0 = m at this ⊢; fin_cases m <;> simp_all
      rcases h0 with h01 | h02
      · have h10 : md.mate 1 = 0 := by rw [← h01, md.mate_invol]
        have h2 : md.mate 2 = 0 ∨ md.mate 2 = 1 := by
          have := hall 2; generalize hm : md.mate 2 = m at this ⊢; fin_cases m <;> simp_all
        rcases h2 with h20 | h21
        · have : (2 : Fin 3) = 1 := by rw [← md.mate_invol 2, h20, h01]
          exact absurd this (by decide)
        · have : (2 : Fin 3) = 0 := by rw [← md.mate_invol 2, h21, h10]
          exact absurd this (by decide)
      · have h20 : md.mate 2 = 0 := by rw [← h02, md.mate_invol]
        have h1 : md.mate 1 = 0 ∨ md.mate 1 = 2 := by
          have := hall 1; generalize hm : md.mate 1 = m at this ⊢; fin_cases m <;> simp_all
        rcases h1 with h10 | h12
        · have : (1 : Fin 3) = 2 := by rw [← md.mate_invol 1, h10, h02]
          exact absurd this (by decide)
        · have : (1 : Fin 3) = 0 := by rw [← md.mate_invol 1, h12, h20]
          exact absurd this (by decide)
    rcases hnotall with ⟨v, hv⟩
    have hnext_dimer : md.mate (next v) ≠ next v := by
      intro hnv
      have hne1 : v ≠ next v := by fin_cases v <;> decide
      have hne2 : i ≠ v := fun h => hi (h ▸ hv)
      have hne3 : i ≠ next v := fun h => hi (h ▸ hnv)
      -- Then `i` is the unique third vertex, so `md.mate i ∈ {v, next v}`, contradicting `md.mate_invol`!
      have hmi : md.mate i = v ∨ md.mate i = next v := by
        generalize hm : md.mate i = m at hi ⊢
        fin_cases v <;> fin_cases i <;> fin_cases m <;> simp_all [next]
      rcases hmi with hm | hm
      · have : i = v := by rw [← md.mate_invol i, hm, hv]
        exact hne2 this
      · have : i = next v := by rw [← md.mate_invol i, hm, hnv]
        exact hne3 this
    have hbb : ProdRel K (Quotient.mk p1Setoid (md.mono v)) (Quotient.mk p1Setoid (md.mono v)) := by
      rw [prodRel_mk]
      exact hedge v (md.md v (next v) hv hnext_dimer (md.mono v).1)
    exact ⟨fun _ => Quotient.mk p1Setoid (md.mono v), hbb, hbb, hbb⟩
  · push Not at hex
    refine ⟨fun x => Quotient.mk p1Setoid (md.mono x), ?_, ?_, ?_⟩
    · rw [prodRel_mk]; exact hedge 0 (md.mm 0 1 (by decide) (hex 0) (hex 1))
    · rw [prodRel_mk]; exact hedge 1 (md.mm 1 2 (by decide) (hex 1) (hex 2))
    · rw [prodRel_mk]; exact hedge 2 (md.mm 2 0 (by decide) (hex 2) (hex 0))

/-- **2D Open Dimer Elimination (`L ≥ 2`, `KH ≠ ⊤`, `KV ≠ ⊤`)**:
    frustration-freeness ALWAYS implies a valid 2D product coloring! -/
theorem exists_prod_2D_open_of_ff {KH KV : Submodule ℂ TwoQubit} (hKH : KH ≠ ⊤) (hKV : KV ≠ ⊤)
    {L : ℕ} (hL : 2 ≤ L) {ψ : State (Fin L × Fin L)} (hψ : ψ ≠ 0)
    (hH : ∀ (r c : Fin L) (hc : c.val + 1 < L), SatisfiesEdge KH (r, c) (r, ⟨c.val + 1, hc⟩) ψ)
    (hV : ∀ (r c : Fin L) (hr : r.val + 1 < L), SatisfiesEdge KV (r, c) (⟨r.val + 1, hr⟩, c) ψ) :
    Valid2DOpen (ProdRel KH) (ProdRel KV) L := by
  obtain ⟨md⟩ := exists_monomerDimerSupport (L * L) (by simp [Fintype.card_prod]) hψ
  let p0 : P1 := mkP1 ![1, 0] (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2)))
  have hedgeH : ∀ (r c : Fin L) (hc : c.val + 1 < L),
      pairSupport ψ (r, c) (r, ⟨c.val + 1, hc⟩) ≤ KH := fun r c hc =>
    (satisfiesEdge_iff_pairSupport_le KH _ _ ψ).mp (hH r c hc)
  have hedgeV : ∀ (r c : Fin L) (hr : r.val + 1 < L),
      pairSupport ψ (r, c) (⟨r.val + 1, hr⟩, c) ≤ KV := fun r c hr =>
    (satisfiesEdge_iff_pairSupport_le KV _ _ ψ).mp (hV r c hr)
  -- Check for an adjacent horizontal dimer
  by_cases hadjH : ∃ (r c : Fin L) (hc : c.val + 1 < L), md.mate (r, c) = (r, ⟨c.val + 1, hc⟩)
  · rcases hadjH with ⟨r, c, hc, hmate⟩
    let u : Fin L × Fin L := (r, c)
    let w : Fin L × Fin L := (r, ⟨c.val + 1, hc⟩)
    have hu_d : md.mate u ≠ u := by
      intro h; rw [hmate] at h; have := congr_arg (fun x => x.2.val) h; simp [u] at this
    have hw_d : md.mate w ≠ w := by
      intro h; have h2 : md.mate (md.mate u) = md.mate u := by rwa [hmate]
      rw [md.mate_invol] at h2; exact hu_d h2.symm
    have hconst : ∃ b : P1, ProdRel KH b b ∧ ProdRel KV b b := by
      by_cases hr1 : r.val + 1 < L
      · let r' : Fin L := ⟨r.val + 1, hr1⟩
        let u' : Fin L × Fin L := (r', c)
        let w' : Fin L × Fin L := (r', ⟨c.val + 1, hc⟩)
        have huu' : u ≠ u' := by intro h; have := congr_arg (fun x => x.1.val) h; simp [u, u', r'] at this
        have hww' : w ≠ w' := by intro h; have := congr_arg (fun x => x.1.val) h; simp [w, w', r'] at this
        have hu'm : u' ≠ md.mate u := by
          rw [hmate]; intro h; have := congr_arg (fun x => x.1.val) h; simp [u', r'] at this
        have hw'm : w' ≠ md.mate w := by
          have : md.mate w = u := by dsimp only [u, w]; rw [← hmate, md.mate_invol]
          rw [this]; intro h; have := congr_arg (fun x => x.1.val) h; simp [w', u, r'] at this
        have hu'_mono : md.mate u' = u' := by
          by_contra hd
          exact hKV (eq_top_of_all_tensorVec fun x y => hedgeV r c hr1 (md.dd u u' huu' hu_d hd hu'm x y))
        have hw'_mono : md.mate w' = w' := by
          by_contra hd
          exact hKV (eq_top_of_all_tensorVec fun x y => hedgeV r ⟨c.val + 1, hc⟩ hr1 (md.dd w w' hww' hw_d hd hw'm x y))
        have hcol : (Quotient.mk p1Setoid (md.mono u') : P1) = Quotient.mk p1Setoid (md.mono w') :=
          collinear_of_left_full hKV
            (fun x => hedgeV r c hr1 (md.dm u u' hu_d hu'_mono x))
            (fun x => hedgeV r ⟨c.val + 1, hc⟩ hr1 (md.dm w w' hw_d hw'_mono x))
        refine ⟨Quotient.mk p1Setoid (md.mono u'), ?_, ?_⟩
        · have hu'w' : u' ≠ w' := by intro h; have := congr_arg (fun x => x.2.val) h; simp [u', w'] at this
          have hrel : ProdRel KH (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono w')) := by
            rw [prodRel_mk]; exact hedgeH r' c hc (md.mm u' w' hu'w' hu'_mono hw'_mono)
          rwa [← hcol] at hrel
        · rw [prodRel_mk]
          exact hedgeV r c hr1 (md.dm u u' hu_d hu'_mono (md.mono u').1)
      · have hr0 : 0 < r.val := by omega
        let r' : Fin L := ⟨r.val - 1, by omega⟩
        have hr'1 : r'.val + 1 < L := by simp [r']; omega
        have hr'_eq : (⟨r'.val + 1, hr'1⟩ : Fin L) = r := Fin.ext (by simp [r']; omega)
        let u' : Fin L × Fin L := (r', c)
        let w' : Fin L × Fin L := (r', ⟨c.val + 1, hc⟩)
        have hu'u : u' ≠ u := by intro h; have := congr_arg (fun x => x.1.val) h; simp [u', u, r'] at this; omega
        have hw'w : w' ≠ w := by intro h; have := congr_arg (fun x => x.1.val) h; simp [w', w, r'] at this; omega
        have hum : u ≠ md.mate u' := by
          intro h; have : md.mate u = u' := by rw [h, md.mate_invol]
          rw [hmate] at this; have := congr_arg (fun x => x.1.val) this; simp [u', r'] at this; omega
        have hwm : w ≠ md.mate w' := by
          intro h; have : md.mate w = w' := by rw [h, md.mate_invol]
          have hmu : md.mate w = u := by simp only [u, w, ← hmate, md.mate_invol]
          rw [hmu] at this; have := congr_arg (fun x => x.1.val) this; simp [w', u, r'] at this; omega
        have hle_u : pairSupport ψ u' u ≤ KV := by
          have := hedgeV r' c hr'1; simpa [u', u, hr'_eq] using this
        have hle_w : pairSupport ψ w' w ≤ KV := by
          have := hedgeV r' ⟨c.val + 1, hc⟩ hr'1; simpa [w', w, hr'_eq] using this
        have hu'_mono : md.mate u' = u' := by
          by_contra hd
          exact hKV (eq_top_of_all_tensorVec fun x y => hle_u (md.dd u' u hu'u hd hu_d hum x y))
        have hw'_mono : md.mate w' = w' := by
          by_contra hd
          exact hKV (eq_top_of_all_tensorVec fun x y => hle_w (md.dd w' w hw'w hd hw_d hwm x y))
        have hcol : (Quotient.mk p1Setoid (md.mono u') : P1) = Quotient.mk p1Setoid (md.mono w') :=
          collinear_of_right_full hKV
            (fun y => hle_u (md.md u' u hu'_mono hu_d y))
            (fun y => hle_w (md.md w' w hw'_mono hw_d y))
        refine ⟨Quotient.mk p1Setoid (md.mono u'), ?_, ?_⟩
        · have hu'w' : u' ≠ w' := by intro h; have := congr_arg (fun x => x.2.val) h; simp [u', w'] at this
          have hrel : ProdRel KH (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono w')) := by
            rw [prodRel_mk]; exact hedgeH r' c hc (md.mm u' w' hu'w' hu'_mono hw'_mono)
          rwa [← hcol] at hrel
        · rw [prodRel_mk]
          exact hle_u (md.md u' u hu'_mono hu_d (md.mono u').1)
    rcases hconst with ⟨b, hbH, hbV⟩
    exact valid2DOpen_of_const hbH hbV L
  -- Check for an adjacent vertical dimer (completely symmetric!)
  by_cases hadjV : ∃ (r c : Fin L) (hr : r.val + 1 < L), md.mate (r, c) = (⟨r.val + 1, hr⟩, c)
  · rcases hadjV with ⟨r, c, hr, hmate⟩
    let u : Fin L × Fin L := (r, c)
    let w : Fin L × Fin L := (⟨r.val + 1, hr⟩, c)
    have hu_d : md.mate u ≠ u := by
      intro h; rw [hmate] at h; have := congr_arg (fun x => x.1.val) h; simp [u] at this
    have hw_d : md.mate w ≠ w := by
      intro h; have h2 : md.mate (md.mate u) = md.mate u := by rwa [hmate]
      rw [md.mate_invol] at h2; exact hu_d h2.symm
    have hconst : ∃ b : P1, ProdRel KH b b ∧ ProdRel KV b b := by
      by_cases hc1 : c.val + 1 < L
      · let c' : Fin L := ⟨c.val + 1, hc1⟩
        let u' : Fin L × Fin L := (r, c')
        let w' : Fin L × Fin L := (⟨r.val + 1, hr⟩, c')
        have huu' : u ≠ u' := by intro h; have := congr_arg (fun x => x.2.val) h; simp [u, u', c'] at this
        have hww' : w ≠ w' := by intro h; have := congr_arg (fun x => x.2.val) h; simp [w, w', c'] at this
        have hu'm : u' ≠ md.mate u := by
          rw [hmate]; intro h; have := congr_arg (fun x => x.2.val) h; simp [u', c'] at this
        have hw'm : w' ≠ md.mate w := by
          have : md.mate w = u := by dsimp only [u, w]; rw [← hmate, md.mate_invol]
          rw [this]; intro h; have := congr_arg (fun x => x.2.val) h; simp [w', u, c'] at this
        have hu'_mono : md.mate u' = u' := by
          by_contra hd
          exact hKH (eq_top_of_all_tensorVec fun x y => hedgeH r c hc1 (md.dd u u' huu' hu_d hd hu'm x y))
        have hw'_mono : md.mate w' = w' := by
          by_contra hd
          exact hKH (eq_top_of_all_tensorVec fun x y => hedgeH ⟨r.val + 1, hr⟩ c hc1 (md.dd w w' hww' hw_d hd hw'm x y))
        have hcol : (Quotient.mk p1Setoid (md.mono u') : P1) = Quotient.mk p1Setoid (md.mono w') :=
          collinear_of_left_full hKH
            (fun x => hedgeH r c hc1 (md.dm u u' hu_d hu'_mono x))
            (fun x => hedgeH ⟨r.val + 1, hr⟩ c hc1 (md.dm w w' hw_d hw'_mono x))
        refine ⟨Quotient.mk p1Setoid (md.mono u'), ?_, ?_⟩
        · rw [prodRel_mk]
          exact hedgeH r c hc1 (md.dm u u' hu_d hu'_mono (md.mono u').1)
        · have hu'w' : u' ≠ w' := by intro h; have := congr_arg (fun x => x.1.val) h; simp [u', w'] at this
          have hrel : ProdRel KV (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono w')) := by
            rw [prodRel_mk]; exact hedgeV r c' hr (md.mm u' w' hu'w' hu'_mono hw'_mono)
          rwa [← hcol] at hrel
      · have hc0 : 0 < c.val := by omega
        let c' : Fin L := ⟨c.val - 1, by omega⟩
        have hc'1 : c'.val + 1 < L := by simp [c']; omega
        have hc'_eq : (⟨c'.val + 1, hc'1⟩ : Fin L) = c := Fin.ext (by simp [c']; omega)
        let u' : Fin L × Fin L := (r, c')
        let w' : Fin L × Fin L := (⟨r.val + 1, hr⟩, c')
        have hu'u : u' ≠ u := by intro h; have := congr_arg (fun x => x.2.val) h; simp [u', u, c'] at this; omega
        have hw'w : w' ≠ w := by intro h; have := congr_arg (fun x => x.2.val) h; simp [w', w, c'] at this; omega
        have hum : u ≠ md.mate u' := by
          intro h; have : md.mate u = u' := by rw [h, md.mate_invol]
          rw [hmate] at this; have := congr_arg (fun x => x.2.val) this; simp [u', c'] at this; omega
        have hwm : w ≠ md.mate w' := by
          intro h; have : md.mate w = w' := by rw [h, md.mate_invol]
          have hmu : md.mate w = u := by simp only [u, w, ← hmate, md.mate_invol]
          rw [hmu] at this; have := congr_arg (fun x => x.2.val) this; simp [w', u, c'] at this; omega
        have hle_u : pairSupport ψ u' u ≤ KH := by
          have := hedgeH r c' hc'1; simpa [u', u, hc'_eq] using this
        have hle_w : pairSupport ψ w' w ≤ KH := by
          have := hedgeH ⟨r.val + 1, hr⟩ c' hc'1; simpa [w', w, hc'_eq] using this
        have hu'_mono : md.mate u' = u' := by
          by_contra hd
          exact hKH (eq_top_of_all_tensorVec fun x y => hle_u (md.dd u' u hu'u hd hu_d hum x y))
        have hw'_mono : md.mate w' = w' := by
          by_contra hd
          exact hKH (eq_top_of_all_tensorVec fun x y => hle_w (md.dd w' w hw'w hd hw_d hwm x y))
        have hcol : (Quotient.mk p1Setoid (md.mono u') : P1) = Quotient.mk p1Setoid (md.mono w') :=
          collinear_of_right_full hKH
            (fun y => hle_u (md.md u' u hu'_mono hu_d y))
            (fun y => hle_w (md.md w' w hw'_mono hw_d y))
        refine ⟨Quotient.mk p1Setoid (md.mono u'), ?_, ?_⟩
        · rw [prodRel_mk]
          exact hle_u (md.md u' u hu'_mono hu_d (md.mono u').1)
        · have hu'w' : u' ≠ w' := by intro h; have := congr_arg (fun x => x.1.val) h; simp [u', w'] at this
          have hrel : ProdRel KV (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono w')) := by
            rw [prodRel_mk]; exact hedgeV r c' hr (md.mm u' w' hu'w' hu'_mono hw'_mono)
          rwa [← hcol] at hrel
    rcases hconst with ⟨b, hbH, hbV⟩
    exact valid2DOpen_of_const hbH hbV L
  -- Neither adjacent horizontal nor adjacent vertical dimers: replace all dimer sites with `p0`!
  push Not at hadjH hadjV
  refine ⟨fun r c => if md.mate (r, c) = (r, c) then Quotient.mk p1Setoid (md.mono (r, c)) else p0, ?_, ?_⟩
  · intro r c hc
    let u : Fin L × Fin L := (r, c)
    let w : Fin L × Fin L := (r, ⟨c.val + 1, hc⟩)
    have huw : u ≠ w := by intro h; have := congr_arg (fun x => x.2.val) h; simp [u, w] at this
    by_cases hmu : md.mate u = u <;> by_cases hmw : md.mate w = w
    · simp only [u, w] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, prodRel_mk]
      exact hedgeH r c hc (md.mm u w huw hmu hmw)
    · simp only [u, w] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeH r c hc (md.md u w hmu hmw _)
    · simp only [u, w] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeH r c hc (md.dm u w hmu hmw _)
    · exfalso
      exact hKH (eq_top_of_all_tensorVec fun x y => hedgeH r c hc (md.dd u w huw hmu hmw (Ne.symm (hadjH r c hc)) x y))
  · intro r c hr
    let u : Fin L × Fin L := (r, c)
    let w : Fin L × Fin L := (⟨r.val + 1, hr⟩, c)
    have huw : u ≠ w := by intro h; have := congr_arg (fun x => x.1.val) h; simp [u, w] at this
    by_cases hmu : md.mate u = u <;> by_cases hmw : md.mate w = w
    · simp only [u, w] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, prodRel_mk]
      exact hedgeV r c hr (md.mm u w huw hmu hmw)
    · simp only [u, w] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeV r c hr (md.md u w hmu hmw _)
    · simp only [u, w] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeV r c hr (md.dm u w hmu hmw _)
    · exfalso
      exact hKV (eq_top_of_all_tensorVec fun x y => hedgeV r c hr (md.dd u w huw hmu hmw (Ne.symm (hadjV r c hr)) x y))

/-- **2D Periodic Dimer Elimination (`L = 3`, `KH ≠ ⊤`, `KV ≠ ⊤`)**:
    frustration-freeness on a `3 × 3` torus implies a valid `3 × 3` periodic product coloring! -/
theorem exists_prod_2D_periodic_of_ff {KH KV : Submodule ℂ TwoQubit} (hKH : KH ≠ ⊤) (hKV : KV ≠ ⊤)
    {ψ : State (Fin 3 × Fin 3)} (hψ : ψ ≠ 0)
    (hH : ∀ r c : Fin 3, SatisfiesEdge KH (r, c) (r, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) ψ)
    (hV : ∀ r c : Fin 3, SatisfiesEdge KV (r, c) (⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, c) ψ) :
    Valid2DPeriodic (ProdRel KH) (ProdRel KV) 3 := by
  obtain ⟨md⟩ := exists_monomerDimerSupport 9 (by decide) hψ
  let p0 : P1 := mkP1 ![1, 0] (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2)))
  let nxt (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hnxt_ne : ∀ i : Fin 3, i ≠ nxt i := fun i => by fin_cases i <;> decide
  have hedgeH : ∀ r c : Fin 3, pairSupport ψ (r, c) (r, nxt c) ≤ KH := fun r c =>
    (satisfiesEdge_iff_pairSupport_le KH _ _ ψ).mp (hH r c)
  have hedgeV : ∀ r c : Fin 3, pairSupport ψ (r, c) (nxt r, c) ≤ KV := fun r c =>
    (satisfiesEdge_iff_pairSupport_le KV _ _ ψ).mp (hV r c)
  by_cases hadjH : ∃ r c : Fin 3, md.mate (r, c) = (r, nxt c)
  · rcases hadjH with ⟨r, c, hmate⟩
    let u : Fin 3 × Fin 3 := (r, c)
    let w : Fin 3 × Fin 3 := (r, nxt c)
    let r' : Fin 3 := nxt r
    let u' : Fin 3 × Fin 3 := (r', c)
    let w' : Fin 3 × Fin 3 := (r', nxt c)
    have hu_d : md.mate u ≠ u := by intro h; rw [hmate] at h; exact hnxt_ne c (congr_arg Prod.snd h).symm
    have hw_d : md.mate w ≠ w := by
      intro h; have h2 : md.mate (md.mate u) = md.mate u := by rwa [hmate]
      rw [md.mate_invol] at h2; exact hu_d h2.symm
    have huu' : u ≠ u' := fun h => hnxt_ne r (congr_arg Prod.fst h)
    have hww' : w ≠ w' := fun h => hnxt_ne r (congr_arg Prod.fst h)
    have hu'm : u' ≠ md.mate u := by rw [hmate]; intro h; exact hnxt_ne r (congr_arg Prod.fst h).symm
    have hw'm : w' ≠ md.mate w := by
      have : md.mate w = u := by dsimp only [u, w]; rw [← hmate, md.mate_invol]
      rw [this]; intro h; exact hnxt_ne r (congr_arg Prod.fst h).symm
    have hu'_mono : md.mate u' = u' := by
      by_contra hd; exact hKV (eq_top_of_all_tensorVec fun x y => hedgeV r c (md.dd u u' huu' hu_d hd hu'm x y))
    have hw'_mono : md.mate w' = w' := by
      by_contra hd; exact hKV (eq_top_of_all_tensorVec fun x y => hedgeV r (nxt c) (md.dd w w' hww' hw_d hd hw'm x y))
    have hcol : (Quotient.mk p1Setoid (md.mono u') : P1) = Quotient.mk p1Setoid (md.mono w') :=
      collinear_of_left_full hKV
        (fun x => hedgeV r c (md.dm u u' hu_d hu'_mono x))
        (fun x => hedgeV r (nxt c) (md.dm w w' hw_d hw'_mono x))
    have hbH : ProdRel KH (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono u')) := by
      have hu'w' : u' ≠ w' := fun h => hnxt_ne c (congr_arg Prod.snd h)
      have hrel : ProdRel KH (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono w')) := by
        rw [prodRel_mk]; exact hedgeH r' c (md.mm u' w' hu'w' hu'_mono hw'_mono)
      rwa [← hcol] at hrel
    have hbV : ProdRel KV (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono u')) := by
      rw [prodRel_mk]; exact hedgeV r c (md.dm u u' hu_d hu'_mono (md.mono u').1)
    exact ⟨fun _ _ => Quotient.mk p1Setoid (md.mono u'), fun _ _ => hbH, fun _ _ => hbV⟩
  by_cases hadjV : ∃ r c : Fin 3, md.mate (r, c) = (nxt r, c)
  · rcases hadjV with ⟨r, c, hmate⟩
    let u : Fin 3 × Fin 3 := (r, c)
    let w : Fin 3 × Fin 3 := (nxt r, c)
    let c' : Fin 3 := nxt c
    let u' : Fin 3 × Fin 3 := (r, c')
    let w' : Fin 3 × Fin 3 := (nxt r, c')
    have hu_d : md.mate u ≠ u := by intro h; rw [hmate] at h; exact hnxt_ne r (congr_arg Prod.fst h).symm
    have hw_d : md.mate w ≠ w := by
      intro h; have h2 : md.mate (md.mate u) = md.mate u := by rwa [hmate]
      rw [md.mate_invol] at h2; exact hu_d h2.symm
    have huu' : u ≠ u' := fun h => hnxt_ne c (congr_arg Prod.snd h)
    have hww' : w ≠ w' := fun h => hnxt_ne c (congr_arg Prod.snd h)
    have hu'm : u' ≠ md.mate u := by rw [hmate]; intro h; exact hnxt_ne c (congr_arg Prod.snd h).symm
    have hw'm : w' ≠ md.mate w := by
      have : md.mate w = u := by dsimp only [u, w]; rw [← hmate, md.mate_invol]
      rw [this]; intro h; exact hnxt_ne c (congr_arg Prod.snd h).symm
    have hu'_mono : md.mate u' = u' := by
      by_contra hd; exact hKH (eq_top_of_all_tensorVec fun x y => hedgeH r c (md.dd u u' huu' hu_d hd hu'm x y))
    have hw'_mono : md.mate w' = w' := by
      by_contra hd; exact hKH (eq_top_of_all_tensorVec fun x y => hedgeH (nxt r) c (md.dd w w' hww' hw_d hd hw'm x y))
    have hcol : (Quotient.mk p1Setoid (md.mono u') : P1) = Quotient.mk p1Setoid (md.mono w') :=
      collinear_of_left_full hKH
        (fun x => hedgeH r c (md.dm u u' hu_d hu'_mono x))
        (fun x => hedgeH (nxt r) c (md.dm w w' hw_d hw'_mono x))
    have hbH : ProdRel KH (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono u')) := by
      rw [prodRel_mk]; exact hedgeH r c (md.dm u u' hu_d hu'_mono (md.mono u').1)
    have hbV : ProdRel KV (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono u')) := by
      have hu'w' : u' ≠ w' := fun h => hnxt_ne r (congr_arg Prod.fst h)
      have hrel : ProdRel KV (Quotient.mk p1Setoid (md.mono u')) (Quotient.mk p1Setoid (md.mono w')) := by
        rw [prodRel_mk]; exact hedgeV r c' (md.mm u' w' hu'w' hu'_mono hw'_mono)
      rwa [← hcol] at hrel
    exact ⟨fun _ _ => Quotient.mk p1Setoid (md.mono u'), fun _ _ => hbH, fun _ _ => hbV⟩
  push Not at hadjH hadjV
  refine ⟨fun r c => if md.mate (r, c) = (r, c) then Quotient.mk p1Setoid (md.mono (r, c)) else p0, ?_, ?_⟩
  · intro r c
    let u : Fin 3 × Fin 3 := (r, c)
    let w : Fin 3 × Fin 3 := (r, nxt c)
    have huw : u ≠ w := fun h => hnxt_ne c (congr_arg Prod.snd h)
    by_cases hmu : md.mate u = u <;> by_cases hmw : md.mate w = w
    · simp only [u, w, nxt] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, prodRel_mk]
      exact hedgeH r c (md.mm u w huw hmu hmw)
    · simp only [u, w, nxt] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeH r c (md.md u w hmu hmw _)
    · simp only [u, w, nxt] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeH r c (md.dm u w hmu hmw _)
    · exfalso
      exact hKH (eq_top_of_all_tensorVec fun x y => hedgeH r c (md.dd u w huw hmu hmw (Ne.symm (hadjH r c)) x y))
  · intro r c
    let u : Fin 3 × Fin 3 := (r, c)
    let w : Fin 3 × Fin 3 := (nxt r, c)
    have huw : u ≠ w := fun h => hnxt_ne r (congr_arg Prod.fst h)
    by_cases hmu : md.mate u = u <;> by_cases hmw : md.mate w = w
    · simp only [u, w, nxt] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, prodRel_mk]
      exact hedgeV r c (md.mm u w huw hmu hmw)
    · simp only [u, w, nxt] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeV r c (md.md u w hmu hmw _)
    · simp only [u, w, nxt] at hmu hmw; simp only [hmu, hmw, ↓reduceIte, p0, mkP1, prodRel_mk]
      exact hedgeV r c (md.dm u w hmu hmw _)
    · exfalso
      exact hKV (eq_top_of_all_tensorVec fun x y => hedgeV r c (md.dd u w huw hmu hmw (Ne.symm (hadjV r c)) x y))

end PU2
