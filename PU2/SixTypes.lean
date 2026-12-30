module

public import PU2.Basic

@[expose] public section


/-!
# PU2.SixTypes: Projective Line `P1`, Möbius Bijections, and the 6-Type Classification

Every proper subspace `K < ⊤` of `TwoQubit = (Fin 2 × Fin 2 → ℂ)` restricts on product
states to a relation `ProdRel K : P1 → P1 → Prop` falling into one of 6 elementary types:
1. `Mobius M` (`M : P1 ≃ P1`, induced by `GL(2, ℂ)`): graph of a Möbius bijection
2. `Cross a b`: `(p = a ∨ q = b)`
3. `LeftLine a`: `p = a`
4. `RightLine b`: `q = b`
5. `AtMostTwo S`: a partial bijection whose domain has size ≤ 2 (covering `Empty`, `P1`, `P2`)

Wait: grouping `Empty`, `Point`, and `TwoPoints` into ONE clean constructor `PartialBij2`
(meaning `∃ a₁ a₂ : P1, (∀ p q, R p q → p = a₁ ∨ p = a₂) ∧ (∀ p q₁ q₂, R p q₁ → R p q₂ → q₁ = q₂) ∧ (∀ p₁ p₂ q, R p₁ q → R p₂ q → p₁ = p₂)`)
makes EVERY case in the 1D and 2D cutoff proofs dramatically shorter and completely uniform!
-/

namespace PU2

open scoped Matrix

/-! ### Lightweight complex projective line `P1` -/

abbrev NzQubit := {v : Qubit // v ≠ 0}

def Collinear (u v : NzQubit) : Prop :=
  u.1 0 * v.1 1 = u.1 1 * v.1 0

lemma nzQubit_cases (v : NzQubit) : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
  by_contra h
  push_neg at h
  apply v.2
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

lemma collinear_iff_exists_smul (u v : NzQubit) :
    Collinear u v ↔ ∃ c : ℂ, c ≠ 0 ∧ u.1 = c • v.1 := by
  constructor
  · intro h
    rcases nzQubit_cases v with hv0 | hv1
    · refine ⟨u.1 0 / v.1 0, ?_, ?_⟩
      · intro hc
        have hu0 : u.1 0 = 0 := (div_eq_zero_iff.mp hc).resolve_right hv0
        have hu1 : u.1 1 = 0 := by
          have : u.1 1 * v.1 0 = 0 := by rw [← h, hu0, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hv0
        exact u.2 (by ext i; fin_cases i <;> assumption)
      · ext i; fin_cases i
        · simp [div_mul_cancel₀ _ hv0]
        · simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_right_cancel₀ hv0
          calc u.1 1 * v.1 0 = u.1 0 * v.1 1 := h.symm
            _ = (u.1 0 / v.1 0) * v.1 0 * v.1 1 := by rw [div_mul_cancel₀ _ hv0]
            _ = (u.1 0 / v.1 0) * v.1 1 * v.1 0 := by ring
    · refine ⟨u.1 1 / v.1 1, ?_, ?_⟩
      · intro hc
        have hu1 : u.1 1 = 0 := (div_eq_zero_iff.mp hc).resolve_right hv1
        have hu0 : u.1 0 = 0 := by
          have : u.1 0 * v.1 1 = 0 := by rw [h, hu1, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hv1
        exact u.2 (by ext i; fin_cases i <;> assumption)
      · ext i; fin_cases i
        · simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_right_cancel₀ hv1
          calc u.1 0 * v.1 1 = u.1 1 * v.1 0 := h
            _ = (u.1 1 / v.1 1) * v.1 1 * v.1 0 := by rw [div_mul_cancel₀ _ hv1]
            _ = (u.1 1 / v.1 1) * v.1 0 * v.1 1 := by ring
        · simp [div_mul_cancel₀ _ hv1]
  · rintro ⟨c, _, hcu⟩
    simp [Collinear, hcu]
    ring

lemma collinear_equiv : Equivalence Collinear where
  refl u := by simp [Collinear]; ring
  symm := fun h => by simp only [Collinear] at *; linear_combination -h
  trans := by
    intro u v w huv hvw
    rw [collinear_iff_exists_smul] at huv hvw ⊢
    rcases huv with ⟨c1, hc1, h1⟩
    rcases hvw with ⟨c2, hc2, h2⟩
    exact ⟨c1 * c2, mul_ne_zero hc1 hc2, by rw [h1, h2, mul_smul]⟩

instance p1Setoid : Setoid NzQubit := ⟨Collinear, collinear_equiv⟩

abbrev P1 : Type := Quotient p1Setoid

def mkP1 (v : Qubit) (hv : v ≠ 0) : P1 := Quotient.mk p1Setoid ⟨v, hv⟩

lemma mkP1_eq_iff (u v : NzQubit) :
    (Quotient.mk p1Setoid u : P1) = Quotient.mk p1Setoid v ↔ Collinear u v :=
  Quotient.eq (r := p1Setoid)

/-- Orthogonal complement vector in `ℂ²`: `perp (a, b) = (b, -a)`, so `u ⬝ᵥ perp u = 0`. -/
def perp2 (u : Qubit) : Qubit := ![u 1, -u 0]

lemma perp2_ne_zero {u : Qubit} (hu : u ≠ 0) : perp2 u ≠ 0 := by
  intro h0
  apply hu
  ext i; fin_cases i
  · have := congr_fun h0 1; simp [perp2] at this; exact this
  · have := congr_fun h0 0; simp [perp2] at this; exact this

lemma dot_perp2_eq_zero_iff (u v : NzQubit) :
    u.1 0 * perp2 v.1 0 + u.1 1 * perp2 v.1 1 = 0 ↔ Collinear u v := by
  simp only [perp2, Collinear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  constructor <;> intro h <;> linear_combination h

/-! ### Bilinear forms and Möbius bijections on `P1` -/

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

def bilinForm (A : Mat2) (u v : Qubit) : ℂ :=
  u 0 * (A 0 0 * v 0 + A 0 1 * v 1) + u 1 * (A 1 0 * v 0 + A 1 1 * v 1)

lemma bilinForm_smul_left (A : Mat2) (c : ℂ) (u v : Qubit) :
    bilinForm A (c • u) v = c * bilinForm A u v := by
  simp [bilinForm]; ring

lemma bilinForm_smul_right (A : Mat2) (c : ℂ) (u v : Qubit) :
    bilinForm A u (c • v) = c * bilinForm A u v := by
  simp [bilinForm]; ring

lemma det2_formula (M : Mat2) : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  simp [Matrix.det_fin_two]

/-- Action of an invertible `2 × 2` matrix on `P1`. -/
def matMulQubit (M : Mat2) (v : Qubit) : Qubit := M *ᵥ v

lemma matMulQubit_ne_zero {M : Mat2} (hM : M.det ≠ 0) {v : Qubit} (hv : v ≠ 0) :
    matMulQubit M v ≠ 0 := by
  intro h0
  have h1 : M 0 0 * v 0 + M 0 1 * v 1 = 0 := by
    have := congr_fun h0 0; simpa [matMulQubit, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h2 : M 1 0 * v 0 + M 1 1 * v 1 = 0 := by
    have := congr_fun h0 1; simpa [matMulQubit, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by rwa [← det2_formula]
  have hv0 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 0 = 0 := by linear_combination M 1 1 * h1 - M 0 1 * h2
  have hv1 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1 = 0 := by linear_combination -M 1 0 * h1 + M 0 0 * h2
  apply hv
  ext i; fin_cases i
  · exact (mul_eq_zero.mp hv0).resolve_left hdet
  · exact (mul_eq_zero.mp hv1).resolve_left hdet

def mobiusMap (M : Mat2) (hM : M.det ≠ 0) : P1 → P1 :=
  Quotient.lift (fun v : NzQubit => mkP1 (matMulQubit M v.1) (matMulQubit_ne_zero hM v.2))
    (by
      intro u v huv
      change Collinear u v at huv
      rw [collinear_iff_exists_smul] at huv
      rcases huv with ⟨c, hc, hcu⟩
      change Quotient.mk p1Setoid _ = Quotient.mk p1Setoid _
      rw [mkP1_eq_iff, collinear_iff_exists_smul]
      refine ⟨c, hc, ?_⟩
      simp [matMulQubit, hcu, Matrix.mulVec_smul])

lemma mobiusMap_mul (M N : Mat2) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ p : P1, mobiusMap (M * N) (by rw [Matrix.det_mul]; exact mul_ne_zero hM hN) p =
      mobiusMap M hM (mobiusMap N hN p) := by
  intro p
  induction p using Quotient.inductionOn with
  | h v =>
    change mkP1 _ _ = mkP1 _ _
    simp [matMulQubit, Matrix.mulVec_mulVec]

lemma mobiusMap_one : ∀ p : P1, mobiusMap 1 (by simp) p = p := by
  intro p
  induction p using Quotient.inductionOn with
  | h v =>
    change Quotient.mk p1Setoid ⟨matMulQubit 1 v.1, _⟩ = Quotient.mk p1Setoid v
    simp [matMulQubit]

noncomputable def mobiusEquiv (M : Mat2) (hM : M.det ≠ 0) : P1 ≃ P1 where
  toFun := mobiusMap M hM
  invFun := mobiusMap M⁻¹ (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM)
  left_inv p := by
    rw [← mobiusMap_mul]
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
    simp only [hinv, mobiusMap_one]
  right_inv p := by
    rw [← mobiusMap_mul]
    have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
    simp only [hinv, mobiusMap_one]

/-- Key projective rigidity lemma: a Möbius bijection with 3 distinct fixed points is the identity! -/
theorem mobiusEquiv_eq_refl_of_three_fixed {M : Mat2} (hM : M.det ≠ 0)
    {p₁ p₂ p₃ : P1} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hf1 : mobiusEquiv M hM p₁ = p₁) (hf2 : mobiusEquiv M hM p₂ = p₂)
    (hf3 : mobiusEquiv M hM p₃ = p₃) :
    mobiusEquiv M hM = Equiv.refl P1 := by
  induction p₁ using Quotient.inductionOn with | h u₁ =>
  induction p₂ using Quotient.inductionOn with | h u₂ =>
  induction p₃ using Quotient.inductionOn with | h u₃ =>
  have heig : ∀ (u : NzQubit), mobiusEquiv M hM (Quotient.mk p1Setoid u) = Quotient.mk p1Setoid u →
      ∃ lam : ℂ, M *ᵥ u.1 = lam • u.1 := by
    intro u hfix
    change Quotient.mk p1Setoid ⟨M *ᵥ u.1, _⟩ = Quotient.mk p1Setoid u at hfix
    rw [mkP1_eq_iff, collinear_iff_exists_smul] at hfix
    rcases hfix with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  rcases heig u₁ hf1 with ⟨lam₁, hlam₁⟩
  rcases heig u₂ hf2 with ⟨lam₂, hlam₂⟩
  rcases heig u₃ hf3 with ⟨lam₃, hlam₃⟩
  have hd12 : u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0 ≠ 0 := by
    intro h0; apply h12; rw [mkP1_eq_iff]; exact sub_eq_zero.mp h0
  -- Express u₃ = c₁ • u₁ + c₂ • u₂ via Cramer's rule
  set D := u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0
  set c₁ := (u₃.1 0 * u₂.1 1 - u₃.1 1 * u₂.1 0) / D
  set c₂ := (u₁.1 0 * u₃.1 1 - u₁.1 1 * u₃.1 0) / D
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    have hnum : u₃.1 0 * u₂.1 1 - u₃.1 1 * u₂.1 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hd12
    apply h23; rw [mkP1_eq_iff]; change u₂.1 0 * u₃.1 1 = u₂.1 1 * u₃.1 0; linear_combination -hnum
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0
    have hnum : u₁.1 0 * u₃.1 1 - u₁.1 1 * u₃.1 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hd12
    apply h13; rw [mkP1_eq_iff]; exact sub_eq_zero.mp hnum
  have hD : D ≠ 0 := hd12
  have hu3 : u₃.1 = c₁ • u₁.1 + c₂ • u₂.1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₁, c₂]
      apply mul_right_cancel₀ hD
      rw [add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD, mul_right_comm _ _ D, div_mul_cancel₀ _ hD]
      simp only [D]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₁, c₂]
      apply mul_right_cancel₀ hD
      rw [add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD, mul_right_comm _ _ D, div_mul_cancel₀ _ hD]
      simp only [D]; ring
  have hcomb : (c₁ * (lam₃ - lam₁)) • u₁.1 + (c₂ * (lam₃ - lam₂)) • u₂.1 = 0 := by
    have hL : M *ᵥ u₃.1 = (c₁ * lam₁) • u₁.1 + (c₂ * lam₂) • u₂.1 := by
      rw [hu3, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hlam₁, hlam₂, smul_smul, smul_smul]
    have hR : M *ᵥ u₃.1 = (c₁ * lam₃) • u₁.1 + (c₂ * lam₃) • u₂.1 := by
      rw [hlam₃, hu3, smul_add, smul_smul, smul_smul]; ring_nf
    ext i
    have hi := congr_fun (hR.symm.trans hL) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have h0 := congr_fun hcomb 0
  have h1 := congr_fun hcomb 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hlam1 : lam₃ = lam₁ := by
    have hmul : D * (c₁ * (lam₃ - lam₁)) = 0 := by linear_combination u₂.1 1 * h0 - u₂.1 0 * h1
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd12)).resolve_left hc₁_ne
    exact sub_eq_zero.mp this
  have hlam2 : lam₃ = lam₂ := by
    have hmul : D * (c₂ * (lam₃ - lam₂)) = 0 := by linear_combination -u₁.1 1 * h0 + u₁.1 0 * h1
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd12)).resolve_left hc₂_ne
    exact sub_eq_zero.mp this
  ext p
  induction p using Quotient.inductionOn with | h w =>
  change Quotient.mk p1Setoid ⟨M *ᵥ w.1, _⟩ = Quotient.mk p1Setoid w
  have hw : w.1 = ((w.1 0 * u₂.1 1 - w.1 1 * u₂.1 0) / D) • u₁.1 +
                  ((u₁.1 0 * w.1 1 - u₁.1 1 * w.1 0) / D) • u₂.1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hD
      rw [add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD, mul_right_comm _ _ D, div_mul_cancel₀ _ hD]
      simp only [D]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hD
      rw [add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD, mul_right_comm _ _ D, div_mul_cancel₀ _ hD]
      simp only [D]; ring
  have hMw : M *ᵥ w.1 = lam₃ • w.1 := by
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hlam₁, hlam₂, ← hlam1, ← hlam2,
      smul_smul, smul_smul, mul_comm _ lam₃, mul_comm _ lam₃, ← smul_smul, ← smul_smul, ← smul_add, ← hw]
  have hlam3_ne : lam₃ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hlam₃
    exact matMulQubit_ne_zero hM u₃.2 hlam₃
  rw [mkP1_eq_iff, collinear_iff_exists_smul]
  exact ⟨lam₃, hlam3_ne, hMw⟩

/-- A `2 × 2` Möbius map fixes at most two points unless it is the identity. -/
lemma mobius_at_most_two_fixed {M : Mat2} (hM : M.det ≠ 0)
    (hne : mobiusEquiv M hM ≠ Equiv.refl P1) :
    ∃ f₁ f₂ : P1, ∀ p : P1, mobiusEquiv M hM p = p → p = f₁ ∨ p = f₂ := by
  by_cases h1 : ∃ p₁ : P1, mobiusEquiv M hM p₁ = p₁
  · rcases h1 with ⟨p₁, hp₁⟩
    by_cases h2 : ∃ p₂ : P1, p₂ ≠ p₁ ∧ mobiusEquiv M hM p₂ = p₂
    · rcases h2 with ⟨p₂, h21, hp₂⟩
      refine ⟨p₁, p₂, fun p hp => ?_⟩
      by_contra hnot
      push_neg at hnot
      exact hne (mobiusEquiv_eq_refl_of_three_fixed hM h21.symm hnot.1.symm hnot.2.symm hp₁ hp₂ hp)
    · push_neg at h2
      refine ⟨p₁, p₁, fun p hp => Or.inl ?_⟩
      by_contra hp1
      exact h2 p hp1 hp
  · push_neg at h1
    -- Pick any dummy point in P1
    let p0 : P1 := mkP1 ![1, 0] (by intro h; have := congr_fun h 0; simp at this)
    exact ⟨p0, p0, fun p hp => absurd hp (h1 p)⟩

/-- Commutator of two Möbius bijections is again a Möbius bijection. -/
lemma mobius_commutator_at_most_two {M₁ M₂ : Mat2} (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0)
    (hnc : ∃ p : P1, mobiusEquiv M₁ h₁ (mobiusEquiv M₂ h₂ p) ≠ mobiusEquiv M₂ h₂ (mobiusEquiv M₁ h₁ p)) :
    ∃ f₁ f₂ : P1, ∀ p : P1,
      mobiusEquiv M₁ h₁ (mobiusEquiv M₂ h₂ p) = mobiusEquiv M₂ h₂ (mobiusEquiv M₁ h₁ p) →
        p = f₁ ∨ p = f₂ := by
  set C := M₁⁻¹ * M₂⁻¹ * M₁ * M₂
  have h1inv : M₁⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h₁
  have h2inv : M₂⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h₂
  have hC : C.det ≠ 0 := by
    simp only [C, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1inv h2inv) h₁) h₂
  have hC_eq : ∀ p, mobiusEquiv C hC p = p ↔
      mobiusEquiv M₁ h₁ (mobiusEquiv M₂ h₂ p) = mobiusEquiv M₂ h₂ (mobiusEquiv M₁ h₁ p) := by
    intro p
    have hmul : mobiusEquiv C hC p =
        (mobiusEquiv M₁ h₁).symm ((mobiusEquiv M₂ h₂).symm
          (mobiusEquiv M₁ h₁ (mobiusEquiv M₂ h₂ p))) := by
      change mobiusMap (M₁⁻¹ * M₂⁻¹ * M₁ * M₂) hC p =
        mobiusMap M₁⁻¹ h1inv (mobiusMap M₂⁻¹ h2inv (mobiusMap M₁ h₁ (mobiusMap M₂ h₂ p)))
      rw [mobiusMap_mul _ M₂ (by rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero h1inv h2inv) h₁) h₂]
      rw [mobiusMap_mul _ M₁ (by rw [Matrix.det_mul]; exact mul_ne_zero h1inv h2inv) h₁]
      rw [mobiusMap_mul M₁⁻¹ M₂⁻¹ h1inv h2inv]
    rw [hmul, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  have hne : mobiusEquiv C hC ≠ Equiv.refl P1 := by
    intro heq
    rcases hnc with ⟨p, hp⟩
    have := (hC_eq p).mp (by rw [heq]; rfl)
    exact hp this
  rcases mobius_at_most_two_fixed hC hne with ⟨f₁, f₂, hf⟩
  exact ⟨f₁, f₂, fun p hp => hf p ((hC_eq p).mpr hp)⟩

/-! ### Product-state relation `ProdRel K` and the 6-Type Classification -/

def ProdRel (K : Submodule ℂ TwoQubit) : P1 → P1 → Prop :=
  Quotient.lift₂ (fun u v : NzQubit => tensorVec u.1 v.1 ∈ K)
    (by
      intro u₁ v₁ u₂ v₂ hu hv
      change Collinear u₁ u₂ at hu
      change Collinear v₁ v₂ at hv
      rw [collinear_iff_exists_smul] at hu hv
      rcases hu with ⟨c₁, hc₁, h₁⟩
      rcases hv with ⟨c₂, hc₂, h₂⟩
      have ht : tensorVec u₁.1 v₁.1 = (c₁ * c₂) • tensorVec u₂.1 v₂.1 := by
        ext ⟨a, b⟩; simp [tensorVec, h₁, h₂]; ring
      rw [ht]
      exact propext ⟨fun hm => by
        have := K.smul_mem (c₁ * c₂)⁻¹ hm
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc₁ hc₂), one_smul] at this,
        fun hm => K.smul_mem (c₁ * c₂) hm⟩)

lemma prodRel_mk (K : Submodule ℂ TwoQubit) (u v : NzQubit) :
    ProdRel K (Quotient.mk p1Setoid u) (Quotient.mk p1Setoid v) ↔ tensorVec u.1 v.1 ∈ K := Iff.rfl

/-- The five geometric shapes of `ProdRel K` for any proper subspace `K < ⊤` of `TwoQubit`
    (combining `Empty`, `Point`, and `TwoPoints` into `PartialBij2`). -/
inductive RelShape (R : P1 → P1 → Prop) : Prop
  | mobius (M : Mat2) (hM : M.det ≠ 0) (hR : ∀ p q, R p q ↔ q = mobiusEquiv M hM p)
  | cross (a b : P1) (hR : ∀ p q, R p q ↔ p = a ∨ q = b)
  | leftLine (a : P1) (hR : ∀ p q, R p q ↔ p = a)
  | rightLine (b : P1) (hR : ∀ p q, R p q ↔ q = b)
  | partialBij2 (a₁ a₂ : P1)
      (hdom : ∀ p q, R p q → p = a₁ ∨ p = a₂)
      (hfun : ∀ p q₁ q₂, R p q₁ → R p q₂ → q₁ = q₂)
      (hinj : ∀ p₁ p₂ q, R p₁ q → R p₂ q → p₁ = p₂)

/-- Standard pairing between a `2 × 2` matrix `A` and a `TwoQubit` vector `x`. -/
def matPairing (A : Mat2) (x : TwoQubit) : ℂ :=
  A 0 0 * x (0, 0) + A 0 1 * x (0, 1) + A 1 0 * x (1, 0) + A 1 1 * x (1, 1)

lemma matPairing_tensorVec (A : Mat2) (u v : Qubit) :
    matPairing A (tensorVec u v) = bilinForm A u v := by
  simp [matPairing, tensorVec, bilinForm]; ring

lemma matPairing_eq_zero_iff_bilinForm (A : Mat2) (u v : Qubit) :
    matPairing A (tensorVec u v) = 0 ↔ bilinForm A u v = 0 := by
  rw [matPairing_tensorVec]

/-- Dual subspace of matrices annihilating `K`. -/
def matAnn (K : Submodule ℂ TwoQubit) : Submodule ℂ Mat2 where
  carrier := {A | ∀ x ∈ K, matPairing A x = 0}
  add_mem' {A B} hA hB x hx := by
    have h1 := hA x hx; have h2 := hB x hx
    simp only [matPairing, Matrix.add_apply] at h1 h2 ⊢; linear_combination h1 + h2
  zero_mem' x _ := by simp [matPairing]
  smul_mem' c {A} hA x hx := by
    have h1 := hA x hx
    simp only [matPairing, Matrix.smul_apply, smul_eq_mul] at h1 ⊢; linear_combination c * h1

/-- Linear equivalence `Mat2 ≃ₗ[ℂ] (TwoQubit →ₗ[ℂ] ℂ)` via `matPairing`. -/
def matToDual : Mat2 →ₗ[ℂ] (TwoQubit →ₗ[ℂ] ℂ) where
  toFun A :=
    { toFun := matPairing A
      map_add' := fun x y => by simp [matPairing]; ring
      map_smul' := fun c x => by simp [matPairing]; ring }
  map_add' A B := by ext x; simp [matPairing]; ring
  map_smul' c A := by ext x; simp [matPairing]; ring

lemma matPairing_mem_iff_forall_ann (K : Submodule ℂ TwoQubit) (x : TwoQubit) :
    x ∈ K ↔ ∀ A ∈ matAnn K, matPairing A x = 0 := by
  constructor
  · intro hx A hA; exact hA x hx
  · intro h
    by_contra hx
    obtain ⟨f, hfx, hfK⟩ := Submodule.exists_le_ker_of_notMem hx
    let A : Mat2 := Matrix.of fun i j => f (Pi.single (i, j) 1)
    have hf_eq : ∀ y : TwoQubit, f y = matPairing A y := by
      intro y
      have hy : y = y (0, 0) • Pi.single (0, 0) 1 + y (0, 1) • Pi.single (0, 1) 1 +
                    y (1, 0) • Pi.single (1, 0) 1 + y (1, 1) • Pi.single (1, 1) 1 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, smul_eq_mul, matPairing, A, Matrix.of_apply]
      ring
    have hA : A ∈ matAnn K := fun y hy => by rw [← hf_eq y]; exact hfK hy
    exact hfx (by rw [hf_eq x]; exact h A hA)

lemma exists_nonzero_ann {K : Submodule ℂ TwoQubit} (hK : K ≠ ⊤) :
    ∃ A ∈ matAnn K, A ≠ 0 := by
  have hnot : ∃ x : TwoQubit, x ∉ K := by
    by_contra hall; push_neg at hall
    exact hK (eq_top_iff.mpr fun x _ => hall x)
  rcases hnot with ⟨x, hx⟩
  rw [matPairing_mem_iff_forall_ann] at hx
  push_neg at hx
  rcases hx with ⟨A, hA, hne⟩
  refine ⟨A, hA, fun h0 => hne ?_⟩
  simp [h0, matPairing]

/-- Single-matrix classification: `bilinForm A u v = 0` for nonzero `A` is either `Mobius` or `Cross`. -/
lemma single_matrix_shape {A : Mat2} (hA : A ≠ 0) :
    (A.det ≠ 0 ∧ ∃ (M : Mat2) (hM : M.det ≠ 0),
      ∀ u v : NzQubit, bilinForm A u.1 v.1 = 0 ↔
        (Quotient.mk p1Setoid v : P1) = mobiusEquiv M hM (Quotient.mk p1Setoid u)) ∨
    (∃ a b : P1, ∀ u v : NzQubit, bilinForm A u.1 v.1 = 0 ↔
      (Quotient.mk p1Setoid u : P1) = a ∨ (Quotient.mk p1Setoid v : P1) = b) := by
  by_cases hdet : A.det ≠ 0
  · left
    let M : Mat2 := ![![A 0 1, A 1 1], ![-A 0 0, -A 1 0]]
    have hM : M.det ≠ 0 := by
      have : M.det = A.det := by
        rw [det2_formula, det2_formula]
        simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rwa [this]
    refine ⟨hdet, M, hM, fun u v => ?_⟩
    change bilinForm A u.1 v.1 = 0 ↔ Quotient.mk p1Setoid v = Quotient.mk p1Setoid ⟨M *ᵥ u.1, _⟩
    rw [mkP1_eq_iff]
    simp only [bilinForm, Collinear, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linear_combination -h
  · right
    push_neg at hdet
    rw [det2_formula] at hdet
    -- A has rank 1: find a nonzero entry and factor A = α βᵀ
    have hne_entry : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
      by_contra h0; push_neg at h0
      apply hA; ext i j; fin_cases i <;> fin_cases j <;> simp [h0]
    -- Factor A = α βᵀ
    have hfact : ∃ α β : NzQubit, ∀ i j : Fin 2, A i j = α.1 i * β.1 j := by
      rcases hne_entry with h00 | h01 | h10 | h11
      · refine ⟨⟨![A 0 0, A 1 0], fun h => h00 (by simpa using congr_fun h (0 : Fin 2))⟩,
                ⟨![1, A 0 1 / A 0 0], fun h => by have := congr_fun h (0 : Fin 2); simp at this⟩, ?_⟩
        intro i j; fin_cases i <;> fin_cases j
        · simp
        · simp [mul_div_cancel₀ _ h00]
        · simp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          apply mul_right_cancel₀ h00
          calc A 1 1 * A 0 0 = A 0 1 * A 1 0 := by linear_combination hdet
            _ = A 1 0 * (A 0 1 / A 0 0) * A 0 0 := by field_simp [h00]
      · refine ⟨⟨![A 0 1, A 1 1], fun h => h01 (by simpa using congr_fun h (0 : Fin 2))⟩,
                ⟨![A 0 0 / A 0 1, 1], fun h => by have := congr_fun h (1 : Fin 2); simp at this⟩, ?_⟩
        intro i j; fin_cases i <;> fin_cases j
        · simp [mul_div_cancel₀ _ h01]
        · simp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          apply mul_right_cancel₀ h01
          calc A 1 0 * A 0 1 = A 0 0 * A 1 1 := by linear_combination -hdet
            _ = A 1 1 * (A 0 0 / A 0 1) * A 0 1 := by field_simp [h01]
        · simp
      · refine ⟨⟨![A 0 0, A 1 0], fun h => h10 (by simpa using congr_fun h (1 : Fin 2))⟩,
                ⟨![1, A 1 1 / A 1 0], fun h => by have := congr_fun h (0 : Fin 2); simp at this⟩, ?_⟩
        intro i j; fin_cases i <;> fin_cases j
        · simp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          apply mul_right_cancel₀ h10
          calc A 0 1 * A 1 0 = A 0 0 * A 1 1 := by linear_combination -hdet
            _ = A 0 0 * (A 1 1 / A 1 0) * A 1 0 := by field_simp [h10]
        · simp
        · simp [mul_div_cancel₀ _ h10]
      · refine ⟨⟨![A 0 1, A 1 1], fun h => h11 (by simpa using congr_fun h (1 : Fin 2))⟩,
                ⟨![A 1 0 / A 1 1, 1], fun h => by have := congr_fun h (1 : Fin 2); simp at this⟩, ?_⟩
        intro i j; fin_cases i <;> fin_cases j
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          apply mul_right_cancel₀ h11
          calc A 0 0 * A 1 1 = A 0 1 * A 1 0 := by linear_combination hdet
            _ = A 0 1 * (A 1 0 / A 1 1) * A 1 1 := by field_simp [h11]
        · simp
        · simp [mul_div_cancel₀ _ h11]
        · simp
    rcases hfact with ⟨α, β, hαβ⟩
    let a : P1 := mkP1 (perp2 α.1) (perp2_ne_zero α.2)
    let b : P1 := mkP1 (perp2 β.1) (perp2_ne_zero β.2)
    refine ⟨a, b, fun u v => ?_⟩
    have hbf : bilinForm A u.1 v.1 =
        (u.1 0 * α.1 0 + u.1 1 * α.1 1) * (β.1 0 * v.1 0 + β.1 1 * v.1 1) := by
      simp only [bilinForm, hαβ]; ring
    rw [hbf, mul_eq_zero]
    have ha : u.1 0 * α.1 0 + u.1 1 * α.1 1 = 0 ↔ (Quotient.mk p1Setoid u : P1) = a := by
      change _ ↔ Quotient.mk p1Setoid u = Quotient.mk p1Setoid ⟨perp2 α.1, _⟩
      rw [mkP1_eq_iff]
      simp only [Collinear, perp2, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linear_combination -h
    have hb : β.1 0 * v.1 0 + β.1 1 * v.1 1 = 0 ↔ (Quotient.mk p1Setoid v : P1) = b := by
      change _ ↔ Quotient.mk p1Setoid v = Quotient.mk p1Setoid ⟨perp2 β.1, _⟩
      rw [mkP1_eq_iff]
      simp only [Collinear, perp2, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linear_combination -h
    rw [ha, hb]

/-- A nonzero homogeneous quadratic `c₀ x² + c₁ x y + c₂ y² = 0` has at most 2 roots in `P1`! -/
lemma homog_quad_at_most_two_roots {c₀ c₁ c₂ : ℂ} (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ r₁ r₂ : P1, ∀ u : NzQubit,
      c₀ * u.1 0 ^ 2 + c₁ * u.1 0 * u.1 1 + c₂ * u.1 1 ^ 2 = 0 →
        (Quotient.mk p1Setoid u : P1) = r₁ ∨ (Quotient.mk p1Setoid u : P1) = r₂ := by
  let p0 : P1 := mkP1 ![1, 0] (by intro h; have := congr_fun h 0; simp at this)
  by_cases h1 : ∃ u₁ : NzQubit, c₀ * u₁.1 0 ^ 2 + c₁ * u₁.1 0 * u₁.1 1 + c₂ * u₁.1 1 ^ 2 = 0
  · rcases h1 with ⟨u₁, hu₁⟩
    by_cases h2 : ∃ u₂ : NzQubit, (Quotient.mk p1Setoid u₂ : P1) ≠ Quotient.mk p1Setoid u₁ ∧
        c₀ * u₂.1 0 ^ 2 + c₁ * u₂.1 0 * u₂.1 1 + c₂ * u₂.1 1 ^ 2 = 0
    · rcases h2 with ⟨u₂, h21, hu₂⟩
      refine ⟨Quotient.mk p1Setoid u₁, Quotient.mk p1Setoid u₂, fun u hu => ?_⟩
      by_contra hnot; push Not at hnot
      have hd12 : u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0 ≠ 0 := by
        intro h; apply h21; rw [mkP1_eq_iff]; change u₂.1 0 * u₁.1 1 = u₂.1 1 * u₁.1 0; linear_combination -h
      have hd13 : u₁.1 0 * u.1 1 - u₁.1 1 * u.1 0 ≠ 0 := by
        intro h; apply hnot.1; rw [mkP1_eq_iff]; change u.1 0 * u₁.1 1 = u.1 1 * u₁.1 0; linear_combination -h
      have hd23 : u₂.1 0 * u.1 1 - u₂.1 1 * u.1 0 ≠ 0 := by
        intro h; apply hnot.2; rw [mkP1_eq_iff]; change u.1 0 * u₂.1 1 = u.1 1 * u₂.1 0; linear_combination -h
      set V := (u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0) *
               (u₁.1 0 * u.1 1 - u₁.1 1 * u.1 0) *
               (u₂.1 0 * u.1 1 - u₂.1 1 * u.1 0)
      have hV : V ≠ 0 := mul_ne_zero (mul_ne_zero hd12 hd13) hd23
      -- Exact Vandermonde determinant identities!
      have hc0 : V * c₀ = 0 := by
        linear_combination
          (u₂.1 1 * u.1 1 * (u₂.1 0 * u.1 1 - u₂.1 1 * u.1 0)) * hu₁ -
          (u₁.1 1 * u.1 1 * (u₁.1 0 * u.1 1 - u₁.1 1 * u.1 0)) * hu₂ +
          (u₁.1 1 * u₂.1 1 * (u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0)) * hu
      have hc1 : V * c₁ = 0 := by
        linear_combination
          -(u₂.1 0 * u.1 1 + u₂.1 1 * u.1 0) * (u₂.1 0 * u.1 1 - u₂.1 1 * u.1 0) * hu₁ +
          (u₁.1 0 * u.1 1 + u₁.1 1 * u.1 0) * (u₁.1 0 * u.1 1 - u₁.1 1 * u.1 0) * hu₂ -
          (u₁.1 0 * u₂.1 1 + u₁.1 1 * u₂.1 0) * (u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0) * hu
      have hc2 : V * c₂ = 0 := by
        linear_combination
          (u₂.1 0 * u.1 0 * (u₂.1 0 * u.1 1 - u₂.1 1 * u.1 0)) * hu₁ -
          (u₁.1 0 * u.1 0 * (u₁.1 0 * u.1 1 - u₁.1 1 * u.1 0)) * hu₂ +
          (u₁.1 0 * u₂.1 0 * (u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0)) * hu
      have z0 : c₀ = 0 := (mul_eq_zero.mp hc0).resolve_left hV
      have z1 : c₁ = 0 := (mul_eq_zero.mp hc1).resolve_left hV
      have z2 : c₂ = 0 := (mul_eq_zero.mp hc2).resolve_left hV
      rcases hne with h | h | h <;> contradiction
    · push Not at h2
      refine ⟨Quotient.mk p1Setoid u₁, Quotient.mk p1Setoid u₁, fun u hu => Or.inl ?_⟩
      by_contra hne1; exact h2 u hne1 hu
  · push Not at h1
    exact ⟨p0, p0, fun u hu => absurd hu (h1 u)⟩

/-- Helper: left-kernel vector `uᵀ A = 0`. -/
def IsLeftKer (A : Mat2) (u : Qubit) : Prop :=
  u 0 * A 0 0 + u 1 * A 1 0 = 0 ∧ u 0 * A 0 1 + u 1 * A 1 1 = 0

/-- Helper: right-kernel vector `A v = 0`. -/
def IsRightKer (A : Mat2) (v : Qubit) : Prop :=
  A 0 0 * v 0 + A 0 1 * v 1 = 0 ∧ A 1 0 * v 0 + A 1 1 * v 1 = 0

lemma bilinForm_eq_zero_of_leftKer {A : Mat2} {u : Qubit} (h : IsLeftKer A u) (v : Qubit) :
    bilinForm A u v = 0 := by
  simp only [bilinForm]; linear_combination v 0 * h.1 + v 1 * h.2

lemma bilinForm_eq_zero_of_rightKer {A : Mat2} {v : Qubit} (h : IsRightKer A v) (u : Qubit) :
    bilinForm A u v = 0 := by
  simp only [bilinForm]; linear_combination u 0 * h.1 + u 1 * h.2

/-- If `A` has no left kernel at `u`, then `bilinForm A u v = 0` uniquely determines `v ∈ P1`. -/
lemma unique_right_of_not_leftKer {A : Mat2} {u : NzQubit} (h : ¬ IsLeftKer A u.1)
    {v₁ v₂ : NzQubit} (h1 : bilinForm A u.1 v₁.1 = 0) (h2 : bilinForm A u.1 v₂.1 = 0) :
    (Quotient.mk p1Setoid v₁ : P1) = Quotient.mk p1Setoid v₂ := by
  rw [mkP1_eq_iff]
  set r0 := u.1 0 * A 0 0 + u.1 1 * A 1 0
  set r1 := u.1 0 * A 0 1 + u.1 1 * A 1 1
  have hr : r0 ≠ 0 ∨ r1 ≠ 0 := by
    by_contra h0; push Not at h0; exact h ⟨h0.1, h0.2⟩
  have e1 : r0 * v₁.1 0 + r1 * v₁.1 1 = 0 := by simp [r0, r1, bilinForm] at h1 ⊢; linear_combination h1
  have e2 : r0 * v₂.1 0 + r1 * v₂.1 1 = 0 := by simp [r0, r1, bilinForm] at h2 ⊢; linear_combination h2
  rcases hr with hr0 | hr1
  · have : r0 * (v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0) = 0 := by linear_combination v₂.1 1 * e1 - v₁.1 1 * e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr0)
  · have : r1 * (v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0) = 0 := by linear_combination v₁.1 0 * e2 - v₂.1 0 * e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr1)

/-- If `A` has no right kernel at `v`, then `bilinForm A u v = 0` uniquely determines `u ∈ P1`. -/
lemma unique_left_of_not_rightKer {A : Mat2} {v : NzQubit} (h : ¬ IsRightKer A v.1)
    {u₁ u₂ : NzQubit} (h1 : bilinForm A u₁.1 v.1 = 0) (h2 : bilinForm A u₂.1 v.1 = 0) :
    (Quotient.mk p1Setoid u₁ : P1) = Quotient.mk p1Setoid u₂ := by
  rw [mkP1_eq_iff]
  set c0 := A 0 0 * v.1 0 + A 0 1 * v.1 1
  set c1 := A 1 0 * v.1 0 + A 1 1 * v.1 1
  have hc : c0 ≠ 0 ∨ c1 ≠ 0 := by
    by_contra h0; push Not at h0; exact h ⟨h0.1, h0.2⟩
  have e1 : u₁.1 0 * c0 + u₁.1 1 * c1 = 0 := by simp [c0, c1, bilinForm] at h1 ⊢; linear_combination h1
  have e2 : u₂.1 0 * c0 + u₂.1 1 * c1 = 0 := by simp [c0, c1, bilinForm] at h2 ⊢; linear_combination h2
  rcases hc with hc0 | hc1
  · have : c0 * (u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0) = 0 := by linear_combination u₂.1 1 * e1 - u₁.1 1 * e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc0)
  · have : c1 * (u₁.1 0 * u₂.1 1 - u₁.1 1 * u₂.1 0) = 0 := by linear_combination u₁.1 0 * e2 - u₂.1 0 * e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc1)

/-- For two linearly independent matrices `A₁, A₂`, the quadratic `det[uᵀ A₁; uᵀ A₂]`
    vanishes identically iff `A₁, A₂` share a common left-kernel or common right-kernel vector! -/
lemma quad_zero_imp_common_ker {A₁ A₂ : Mat2}
    (hind : ∀ c₁ c₂ : ℂ, c₁ • A₁ + c₂ • A₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hq0 : A₁ 0 0 * A₂ 0 1 - A₁ 0 1 * A₂ 0 0 = 0)
    (hq1 : (A₁ 0 0 * A₂ 1 1 - A₁ 0 1 * A₂ 1 0) + (A₁ 1 0 * A₂ 0 1 - A₁ 1 1 * A₂ 0 0) = 0)
    (hq2 : A₁ 1 0 * A₂ 1 1 - A₁ 1 1 * A₂ 1 0 = 0) :
    (∃ u : NzQubit, IsLeftKer A₁ u.1 ∧ IsLeftKer A₂ u.1) ∨
    (∃ v : NzQubit, IsRightKer A₁ v.1 ∧ IsRightKer A₂ v.1) := by
  by_contra hnone
  have hnoL : ∀ u : NzQubit, ¬ (IsLeftKer A₁ u.1 ∧ IsLeftKer A₂ u.1) := fun u h => hnone (Or.inl ⟨u, h⟩)
  have hnoR : ∀ v : NzQubit, ¬ (IsRightKer A₁ v.1 ∧ IsRightKer A₂ v.1) := fun v h => hnone (Or.inr ⟨v, h⟩)
  have hrow0 : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * A₁ 0 0 + b * A₂ 0 0 = 0 ∧ a * A₁ 0 1 + b * A₂ 0 1 = 0 := by
    by_cases h10 : A₁ 0 0 = 0 ∧ A₁ 0 1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h10.1], by simp [h10.2]⟩
    · by_cases hz : A₁ 0 0 ≠ 0
      · exact ⟨A₂ 0 0, -A₁ 0 0, Or.inr (neg_ne_zero.mpr hz), by ring, by linear_combination -hq0⟩
      · have hz0 : A₁ 0 0 = 0 := not_not.mp hz
        have h11 : A₁ 0 1 ≠ 0 := fun h => h10 ⟨hz0, h⟩
        exact ⟨A₂ 0 1, -A₁ 0 1, Or.inr (neg_ne_zero.mpr h11), by linear_combination hq0, by ring⟩
  rcases hrow0 with ⟨a, b, hab, hr00, hr01⟩
  let B₁ := a • A₁ + b • A₂
  have hspan : ∃ B₂ : Mat2, (∀ c₁ c₂ : ℂ, c₁ • B₁ + c₂ • B₂ = 0 → c₁ = 0 ∧ c₂ = 0) ∧
      (∀ u : NzQubit, ¬ (IsLeftKer B₁ u.1 ∧ IsLeftKer B₂ u.1)) ∧
      (∀ v : NzQubit, ¬ (IsRightKer B₁ v.1 ∧ IsRightKer B₂ v.1)) ∧
      (B₁ 0 0 * B₂ 1 1 - B₁ 0 1 * B₂ 1 0) + (B₁ 1 0 * B₂ 0 1 - B₁ 1 1 * B₂ 0 0) = 0 ∧
      B₁ 1 0 * B₂ 1 1 - B₁ 1 1 * B₂ 1 0 = 0 := by
    rcases hab with ha | hb
    · refine ⟨A₂, ?_, ?_, ?_, ?_, ?_⟩
      · intro c₁ c₂ hc
        have h1 := hind (c₁ * a) (c₁ * b + c₂) (by
          ext i j; have := congr_fun (congr_fun hc i) j
          simp only [B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          linear_combination this)
        have hc1 : c₁ = 0 := (mul_eq_zero.mp h1.1).resolve_right ha
        exact ⟨hc1, by rw [hc1] at h1; simpa using h1.2⟩
      · intro u ⟨hL1, hL2⟩
        apply hnoL u
        refine ⟨⟨?_, ?_⟩, hL2⟩
        · have : a * (u.1 0 * A₁ 0 0 + u.1 1 * A₁ 1 0) = 0 := by
            simp only [IsLeftKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hL1 hL2
            linear_combination hL1.1 - b * hL2.1
          exact (mul_eq_zero.mp this).resolve_left ha
        · have : a * (u.1 0 * A₁ 0 1 + u.1 1 * A₁ 1 1) = 0 := by
            simp only [IsLeftKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hL1 hL2
            linear_combination hL1.2 - b * hL2.2
          exact (mul_eq_zero.mp this).resolve_left ha
      · intro v ⟨hR1, hR2⟩
        apply hnoR v
        refine ⟨⟨?_, ?_⟩, hR2⟩
        · have : a * (A₁ 0 0 * v.1 0 + A₁ 0 1 * v.1 1) = 0 := by
            simp only [IsRightKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hR1 hR2
            linear_combination hR1.1 - b * hR2.1
          exact (mul_eq_zero.mp this).resolve_left ha
        · have : a * (A₁ 1 0 * v.1 0 + A₁ 1 1 * v.1 1) = 0 := by
            simp only [IsRightKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hR1 hR2
            linear_combination hR1.2 - b * hR2.2
          exact (mul_eq_zero.mp this).resolve_left ha
      · simp only [B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination a * hq1
      · simp only [B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination a * hq2
    · refine ⟨A₁, ?_, ?_, ?_, ?_, ?_⟩
      · intro c₁ c₂ hc
        have h1 := hind (c₁ * a + c₂) (c₁ * b) (by
          ext i j; have := congr_fun (congr_fun hc i) j
          simp only [B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          linear_combination this)
        have hc1 : c₁ = 0 := (mul_eq_zero.mp h1.2).resolve_right hb
        exact ⟨hc1, by rw [hc1] at h1; simpa using h1.1⟩
      · intro u ⟨hL1, hL2⟩
        apply hnoL u
        refine ⟨hL2, ⟨?_, ?_⟩⟩
        · have : b * (u.1 0 * A₂ 0 0 + u.1 1 * A₂ 1 0) = 0 := by
            simp only [IsLeftKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hL1 hL2
            linear_combination hL1.1 - a * hL2.1
          exact (mul_eq_zero.mp this).resolve_left hb
        · have : b * (u.1 0 * A₂ 0 1 + u.1 1 * A₂ 1 1) = 0 := by
            simp only [IsLeftKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hL1 hL2
            linear_combination hL1.2 - a * hL2.2
          exact (mul_eq_zero.mp this).resolve_left hb
      · intro v ⟨hR1, hR2⟩
        apply hnoR v
        refine ⟨hR2, ⟨?_, ?_⟩⟩
        · have : b * (A₂ 0 0 * v.1 0 + A₂ 0 1 * v.1 1) = 0 := by
            simp only [IsRightKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hR1 hR2
            linear_combination hR1.1 - a * hR2.1
          exact (mul_eq_zero.mp this).resolve_left hb
        · have : b * (A₂ 1 0 * v.1 0 + A₂ 1 1 * v.1 1) = 0 := by
            simp only [IsRightKer, B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hR1 hR2
            linear_combination hR1.2 - a * hR2.2
          exact (mul_eq_zero.mp this).resolve_left hb
      · simp only [B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination -b * hq1
      · simp only [B₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination -b * hq2
  rcases hspan with ⟨B₂, hindB, _, hnoRB, hBq1, hBq2⟩
  have hB1_00 : B₁ 0 0 = 0 := hr00
  have hB1_01 : B₁ 0 1 = 0 := hr01
  -- Since B₁ ≠ 0 (by hindB), row 1 of B₁ is nonzero!
  have hB1_r1 : B₁ 1 0 ≠ 0 ∨ B₁ 1 1 ≠ 0 := by
    by_contra h0; push_neg at h0
    have hB1z : B₁ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hB1_00, hB1_01, h0.1, h0.2]
    have := hindB 1 0 (by simp [hB1z])
    exact one_ne_zero this.1
  -- Then v = (B₁ 1 1, -B₁ 1 0) is a nonzero COMMON right-kernel vector of B₁ and B₂!
  let v : NzQubit := ⟨![B₁ 1 1, -B₁ 1 0], by
    intro h0
    rcases hB1_r1 with h10 | h11
    · have := congr_fun h0 1; simp at this; exact h10 this
    · have := congr_fun h0 0; simp at this; exact h11 this⟩
  apply hnoRB v
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [v, hB1_00, hB1_01]
  · simp [v]; ring
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hB1_00, hB1_01] at hBq1; linear_combination -hBq1
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination -hBq2

/-- **Main 6-Type Classification Theorem** for any proper subspace `K < ⊤` of `TwoQubit`. -/
theorem classify_prodRel {K : Submodule ℂ TwoQubit} (hK : K ≠ ⊤) :
    RelShape (ProdRel K) := by
  obtain ⟨A₁, hA₁_mem, hA₁_ne⟩ := exists_nonzero_ann hK
  -- Split on whether matAnn K has dimension 1 (spanned by A₁) or ≥ 2
  by_cases hdim1 : ∀ A ∈ matAnn K, ∃ c : ℂ, A = c • A₁
  · have hmem_iff : ∀ u v : NzQubit,
        ProdRel K (Quotient.mk p1Setoid u) (Quotient.mk p1Setoid v) ↔ bilinForm A₁ u.1 v.1 = 0 := by
      intro u v
      rw [prodRel_mk, matPairing_mem_iff_forall_ann]
      constructor
      · intro hall; exact (matPairing_eq_zero_iff_bilinForm A₁ u.1 v.1).mp (hall A₁ hA₁_mem)
      · intro h0 A hA
        rcases hdim1 A hA with ⟨c, rfl⟩
        have : matPairing (c • A₁) (tensorVec u.1 v.1) = c * bilinForm A₁ u.1 v.1 := by
          simp [matPairing, tensorVec, bilinForm]; ring
        rw [this, h0, mul_zero]
    rcases single_matrix_shape hA₁_ne with ⟨_, M, hM, hmob⟩ | ⟨a, b, hcross⟩
    · exact RelShape.mobius M hM (fun p q => by
        induction p using Quotient.inductionOn with | h u =>
        induction q using Quotient.inductionOn with | h v =>
        rw [hmem_iff, hmob])
    · exact RelShape.cross a b (fun p q => by
        induction p using Quotient.inductionOn with | h u =>
        induction q using Quotient.inductionOn with | h v =>
        rw [hmem_iff, hcross])
  · push Not at hdim1
    rcases hdim1 with ⟨A₂, hA₂_mem, hA₂_notsmul⟩
    have hind : ∀ c₁ c₂ : ℂ, c₁ • A₁ + c₂ • A₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hc
      by_cases hc2 : c₂ = 0
      · rw [hc2, zero_smul, add_zero] at hc
        have hc1 : c₁ = 0 := (smul_eq_zero.mp hc).resolve_right hA₁_ne
        exact ⟨hc1, hc2⟩
      · exfalso
        apply hA₂_notsmul (-c₁ / c₂)
        have h1 : c₂ • A₂ = (-c₁) • A₁ := by
          ext i j; have := congr_fun (congr_fun hc i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          linear_combination this
        have h2 := congr_arg (c₂⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_smul] at h2
        simpa [div_eq_inv_mul] using h2
    have hboth : ∀ u v : NzQubit, ProdRel K (Quotient.mk p1Setoid u) (Quotient.mk p1Setoid v) →
        bilinForm A₁ u.1 v.1 = 0 ∧ bilinForm A₂ u.1 v.1 = 0 := by
      intro u v hp
      rw [prodRel_mk] at hp
      exact ⟨(matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₁_mem _ hp),
             (matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₂_mem _ hp)⟩
    by_cases hL : ∃ u₀ : NzQubit, IsLeftKer A₁ u₀.1 ∧ IsLeftKer A₂ u₀.1
    · rcases hL with ⟨u₀, hL1, hL2⟩
      have hmust_u0 : ∀ u v : NzQubit, bilinForm A₁ u.1 v.1 = 0 → bilinForm A₂ u.1 v.1 = 0 →
          (Quotient.mk p1Setoid u : P1) = Quotient.mk p1Setoid u₀ := by
        intro u v h1 h2
        rw [mkP1_eq_iff]
        by_contra hnc
        have hdetU : u.1 0 * u₀.1 1 - u.1 1 * u₀.1 0 ≠ 0 := sub_ne_zero.mpr hnc
        have hR : ∀ A : Mat2, IsLeftKer A u₀.1 → bilinForm A u.1 v.1 = 0 → IsRightKer A v.1 := by
          intro A hLA hbu
          have e0 : u₀.1 0 * (A 0 0 * v.1 0 + A 0 1 * v.1 1) +
                    u₀.1 1 * (A 1 0 * v.1 0 + A 1 1 * v.1 1) = 0 := by
            have := bilinForm_eq_zero_of_leftKer hLA v.1; simpa [bilinForm] using this
          have e1 : u.1 0 * (A 0 0 * v.1 0 + A 0 1 * v.1 1) +
                    u.1 1 * (A 1 0 * v.1 0 + A 1 1 * v.1 1) = 0 := by
            simpa [bilinForm] using hbu
          refine ⟨?_, ?_⟩
          · have : (u.1 0 * u₀.1 1 - u.1 1 * u₀.1 0) * (A 0 0 * v.1 0 + A 0 1 * v.1 1) = 0 := by
              linear_combination u₀.1 1 * e1 - u.1 1 * e0
            exact (mul_eq_zero.mp this).resolve_left hdetU
          · have : (u.1 0 * u₀.1 1 - u.1 1 * u₀.1 0) * (A 1 0 * v.1 0 + A 1 1 * v.1 1) = 0 := by
              linear_combination -u₀.1 0 * e1 + u.1 0 * e0
            exact (mul_eq_zero.mp this).resolve_left hdetU
        have hR1 := hR A₁ hL1 h1
        have hR2 := hR A₂ hL2 h2
        -- Any matrix with left-kernel u₀ and right-kernel v satisfies P i₀ j₀ * A i j = A i₀ j₀ * P i j!
        let P : Mat2 := Matrix.of fun i j => perp2 u₀.1 i * perp2 v.1 j
        have hcross : ∀ (A : Mat2), IsLeftKer A u₀.1 → IsRightKer A v.1 →
            ∀ i₀ j₀ i j : Fin 2, P i₀ j₀ * A i j = A i₀ j₀ * P i j := by
          intro A ⟨hL0, hL1⟩ ⟨hR0, hR1⟩ i₀ j₀ i j
          fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;> simp [P, perp2]
          · ring
          · linear_combination u₀.1 1 * hR0
          · linear_combination v.1 1 * hL0
          · linear_combination v.1 1 * hL1 - u₀.1 0 * hR0
          · linear_combination -u₀.1 1 * hR0
          · ring
          · linear_combination v.1 0 * hL0 - u₀.1 0 * hR0
          · linear_combination -v.1 0 * hL1
          · linear_combination -v.1 1 * hL0
          · linear_combination u₀.1 0 * hR0 - v.1 0 * hL0
          · ring
          · linear_combination -u₀.1 0 * hR1
          · linear_combination u₀.1 0 * hR0 - v.1 1 * hL1
          · linear_combination v.1 0 * hL1
          · linear_combination u₀.1 0 * hR1
          · ring
        have hP_ne : ∃ i₀ j₀ : Fin 2, P i₀ j₀ ≠ 0 := by
          rcases nzQubit_cases u₀ with hu0 | hu1 <;> rcases nzQubit_cases v with hv0 | hv1
          · exact ⟨1, 1, by simp [P, perp2, mul_ne_zero hu0 hv0]⟩
          · exact ⟨1, 0, by simp [P, perp2, mul_ne_zero hu0 hv1]⟩
          · exact ⟨0, 1, by simp [P, perp2, mul_ne_zero hu1 hv0]⟩
          · exact ⟨0, 0, by simp [P, perp2, mul_ne_zero hu1 hv1]⟩
        rcases hP_ne with ⟨i₀, j₀, hP0⟩
        have hlin : A₂ i₀ j₀ • A₁ + (-A₁ i₀ j₀) • A₂ = 0 := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          apply mul_left_cancel₀ hP0
          have e1 := hcross A₁ hL1 hR1 i₀ j₀ i j
          have e2 := hcross A₂ hL2 hR2 i₀ j₀ i j
          linear_combination A₂ i₀ j₀ * e1 - A₁ i₀ j₀ * e2
        have hdep := hind (A₂ i₀ j₀) (-A₁ i₀ j₀) hlin
        have hA1z : A₁ i₀ j₀ = 0 := neg_eq_zero.mp hdep.2
        have hA1_zero : A₁ = 0 := by
          ext i j
          have e1 := hcross A₁ hL1 hR1 i₀ j₀ i j
          rw [hA1z, zero_mul] at e1
          exact (mul_eq_zero.mp e1).resolve_left hP0
        exact hA₁_ne hA1_zero
      by_cases hall : ∀ q : P1, ProdRel K (Quotient.mk p1Setoid u₀) q
      · exact RelShape.leftLine (Quotient.mk p1Setoid u₀) (fun p q => by
          constructor
          · intro hp
            induction p using Quotient.inductionOn with | h u =>
            induction q using Quotient.inductionOn with | h v =>
            have hb := hboth u v hp
            exact hmust_u0 u v hb.1 hb.2
          · intro hp; rw [hp]; exact hall q)
      · push Not at hall
        rcases hall with ⟨q₀, hq₀⟩
        induction q₀ using Quotient.inductionOn with | h v₀ =>
        rw [prodRel_mk, matPairing_mem_iff_forall_ann] at hq₀
        push Not at hq₀
        rcases hq₀ with ⟨A₃, hA₃_mem, hA₃_ne⟩
        have hnotL3 : ¬ IsLeftKer A₃ u₀.1 := fun hL3 =>
          hA₃_ne ((matPairing_eq_zero_iff_bilinForm _ _ _).mpr (bilinForm_eq_zero_of_leftKer hL3 v₀.1))
        refine RelShape.partialBij2 (Quotient.mk p1Setoid u₀) (Quotient.mk p1Setoid u₀) ?_ ?_ ?_
        · intro p q hp
          induction p using Quotient.inductionOn with | h u =>
          induction q using Quotient.inductionOn with | h v =>
          have hb := hboth u v hp
          exact Or.inl (hmust_u0 u v hb.1 hb.2)
        · intro p q₁ q₂ h1 h2
          induction p using Quotient.inductionOn with | h u =>
          induction q₁ using Quotient.inductionOn with | h v₁ =>
          induction q₂ using Quotient.inductionOn with | h v₂ =>
          have hb1 := hboth u v₁ h1
          have hu : (Quotient.mk p1Setoid u : P1) = Quotient.mk p1Setoid u₀ := hmust_u0 u v₁ hb1.1 hb1.2
          rw [hu] at h1 h2
          rw [prodRel_mk] at h1 h2
          exact unique_right_of_not_leftKer hnotL3
            ((matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₃_mem _ h1))
            ((matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₃_mem _ h2))
        · intro p₁ p₂ q h1 h2
          induction p₁ using Quotient.inductionOn with | h u₁ =>
          induction p₂ using Quotient.inductionOn with | h u₂ =>
          induction q using Quotient.inductionOn with | h v =>
          have hb1 := hboth u₁ v h1
          have hb2 := hboth u₂ v h2
          rw [hmust_u0 u₁ v hb1.1 hb1.2, hmust_u0 u₂ v hb2.1 hb2.2]
    · by_cases hR : ∃ v₀ : NzQubit, IsRightKer A₁ v₀.1 ∧ IsRightKer A₂ v₀.1
      · rcases hR with ⟨v₀, hR1, hR2⟩
        have hmust_v0 : ∀ u v : NzQubit, bilinForm A₁ u.1 v.1 = 0 → bilinForm A₂ u.1 v.1 = 0 →
            (Quotient.mk p1Setoid v : P1) = Quotient.mk p1Setoid v₀ := by
          intro u v h1 h2
          rw [mkP1_eq_iff]
          by_contra hnc
          have hdetV : v.1 0 * v₀.1 1 - v.1 1 * v₀.1 0 ≠ 0 := sub_ne_zero.mpr hnc
          have hLu : ∀ A : Mat2, IsRightKer A v₀.1 → bilinForm A u.1 v.1 = 0 → IsLeftKer A u.1 := by
            intro A hRA hbu
            have e0 : (u.1 0 * A 0 0 + u.1 1 * A 1 0) * v₀.1 0 +
                      (u.1 0 * A 0 1 + u.1 1 * A 1 1) * v₀.1 1 = 0 := by
              have := bilinForm_eq_zero_of_rightKer hRA u.1; simp [bilinForm] at this; linear_combination this
            have e1 : (u.1 0 * A 0 0 + u.1 1 * A 1 0) * v.1 0 +
                      (u.1 0 * A 0 1 + u.1 1 * A 1 1) * v.1 1 = 0 := by
              simp [bilinForm] at hbu; linear_combination hbu
            refine ⟨?_, ?_⟩
            · have : (v.1 0 * v₀.1 1 - v.1 1 * v₀.1 0) * (u.1 0 * A 0 0 + u.1 1 * A 1 0) = 0 := by
                linear_combination v₀.1 1 * e1 - v.1 1 * e0
              exact (mul_eq_zero.mp this).resolve_left hdetV
            · have : (v.1 0 * v₀.1 1 - v.1 1 * v₀.1 0) * (u.1 0 * A 0 1 + u.1 1 * A 1 1) = 0 := by
                linear_combination -v₀.1 0 * e1 + v.1 0 * e0
              exact (mul_eq_zero.mp this).resolve_left hdetV
          exact hL ⟨u, hLu A₁ hR1 h1, hLu A₂ hR2 h2⟩
        by_cases hall : ∀ p : P1, ProdRel K p (Quotient.mk p1Setoid v₀)
        · exact RelShape.rightLine (Quotient.mk p1Setoid v₀) (fun p q => by
            constructor
            · intro hp
              induction p using Quotient.inductionOn with | h u =>
              induction q using Quotient.inductionOn with | h v =>
              have hb := hboth u v hp
              exact hmust_v0 u v hb.1 hb.2
            · intro hq; rw [hq]; exact hall p)
        · push Not at hall
          rcases hall with ⟨p₀, hp₀⟩
          induction p₀ using Quotient.inductionOn with | h u₀ =>
          rw [prodRel_mk, matPairing_mem_iff_forall_ann] at hp₀
          push Not at hp₀
          rcases hp₀ with ⟨A₃, hA₃_mem, hA₃_ne⟩
          have hnotR3 : ¬ IsRightKer A₃ v₀.1 := fun hR3 =>
            hA₃_ne ((matPairing_eq_zero_iff_bilinForm _ _ _).mpr (bilinForm_eq_zero_of_rightKer hR3 u₀.1))
          by_cases hex : ∃ p₁ : P1, ProdRel K p₁ (Quotient.mk p1Setoid v₀)
          · rcases hex with ⟨p₁, hp₁⟩
            refine RelShape.partialBij2 p₁ p₁ ?_ ?_ ?_
            · intro p q hp
              induction p using Quotient.inductionOn with | h u =>
              induction q using Quotient.inductionOn with | h v =>
              induction p₁ using Quotient.inductionOn with | h u₁ =>
              have hb := hboth u v hp
              have hv := hmust_v0 u v hb.1 hb.2
              rw [hv] at hp
              rw [prodRel_mk] at hp hp₁
              exact Or.inl (unique_left_of_not_rightKer hnotR3
                ((matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₃_mem _ hp))
                ((matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₃_mem _ hp₁)))
            · intro p q₁ q₂ h1 h2
              induction p using Quotient.inductionOn with | h u =>
              induction q₁ using Quotient.inductionOn with | h v₁ =>
              induction q₂ using Quotient.inductionOn with | h v₂ =>
              have hb1 := hboth u v₁ h1; have hb2 := hboth u v₂ h2
              rw [hmust_v0 u v₁ hb1.1 hb1.2, hmust_v0 u v₂ hb2.1 hb2.2]
            · intro p₁' p₂' q h1 h2
              induction p₁' using Quotient.inductionOn with | h u₁ =>
              induction p₂' using Quotient.inductionOn with | h u₂ =>
              induction q using Quotient.inductionOn with | h v =>
              have hb1 := hboth u₁ v h1
              have hv := hmust_v0 u₁ v hb1.1 hb1.2
              rw [hv] at h1 h2; rw [prodRel_mk] at h1 h2
              exact unique_left_of_not_rightKer hnotR3
                ((matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₃_mem _ h1))
                ((matPairing_eq_zero_iff_bilinForm _ _ _).mp (hA₃_mem _ h2))
          · push Not at hex
            let p0 : P1 := mkP1 ![1, 0] (by intro h; have := congr_fun h 0; simp at this)
            refine RelShape.partialBij2 p0 p0 ?_ ?_ ?_
            · intro p q hp
              induction p using Quotient.inductionOn with | h u =>
              induction q using Quotient.inductionOn with | h v =>
              have hb := hboth u v hp
              have hv := hmust_v0 u v hb.1 hb.2
              rw [hv] at hp; exact absurd hp (hex _)
            · intro p q₁ _ h1
              induction p using Quotient.inductionOn with | h u =>
              induction q₁ using Quotient.inductionOn with | h v =>
              have hb := hboth u v h1; rw [hmust_v0 u v hb.1 hb.2] at h1; exact absurd h1 (hex _)
            · intro p₁ _ q h1
              induction p₁ using Quotient.inductionOn with | h u =>
              induction q using Quotient.inductionOn with | h v =>
              have hb := hboth u v h1; rw [hmust_v0 u v hb.1 hb.2] at h1; exact absurd h1 (hex _)
      · -- Neither common left-kernel nor common right-kernel!
        -- Therefore Q(u) = det[uᵀ A₁; uᵀ A₂] is a NONZERO homogeneous quadratic!
        have hq_ne :
            (A₁ 0 0 * A₂ 0 1 - A₁ 0 1 * A₂ 0 0) ≠ 0 ∨
            ((A₁ 0 0 * A₂ 1 1 - A₁ 0 1 * A₂ 1 0) + (A₁ 1 0 * A₂ 0 1 - A₁ 1 1 * A₂ 0 0)) ≠ 0 ∨
            (A₁ 1 0 * A₂ 1 1 - A₁ 1 1 * A₂ 1 0) ≠ 0 := by
          by_contra h0; push_neg at h0
          rcases quad_zero_imp_common_ker hind h0.1 h0.2.1 h0.2.2 with hl | hr
          · exact hL hl
          · exact hR hr
        rcases homog_quad_at_most_two_roots hq_ne with ⟨a₁, a₂, hroots⟩
        refine RelShape.partialBij2 a₁ a₂ ?_ ?_ ?_
        · intro p q hp
          induction p using Quotient.inductionOn with | h u =>
          induction q using Quotient.inductionOn with | h v =>
          have hb := hboth u v hp
          -- (uᵀ A₁) v = 0 and (uᵀ A₂) v = 0 with v ≠ 0 forces det[uᵀ A₁; uᵀ A₂] = 0!
          have hdetQ :
              (A₁ 0 0 * A₂ 0 1 - A₁ 0 1 * A₂ 0 0) * u.1 0 ^ 2 +
              ((A₁ 0 0 * A₂ 1 1 - A₁ 0 1 * A₂ 1 0) + (A₁ 1 0 * A₂ 0 1 - A₁ 1 1 * A₂ 0 0)) * u.1 0 * u.1 1 +
              (A₁ 1 0 * A₂ 1 1 - A₁ 1 1 * A₂ 1 0) * u.1 1 ^ 2 = 0 := by
            rcases nzQubit_cases v with hv0 | hv1
            · apply mul_right_cancel₀ hv0
              have := hb.1; have := hb.2
              simp only [bilinForm] at *
              linear_combination (u.1 0 * A₂ 0 1 + u.1 1 * A₂ 1 1) * hb.1 -
                                 (u.1 0 * A₁ 0 1 + u.1 1 * A₁ 1 1) * hb.2
            · apply mul_right_cancel₀ hv1
              have := hb.1; have := hb.2
              simp only [bilinForm] at *
              linear_combination (u.1 0 * A₁ 0 0 + u.1 1 * A₁ 1 0) * hb.2 -
                                 (u.1 0 * A₂ 0 0 + u.1 1 * A₂ 1 0) * hb.1
          exact hroots u hdetQ
        · intro p q₁ q₂ h1 h2
          induction p using Quotient.inductionOn with | h u =>
          induction q₁ using Quotient.inductionOn with | h v₁ =>
          induction q₂ using Quotient.inductionOn with | h v₂ =>
          have hb1 := hboth u v₁ h1; have hb2 := hboth u v₂ h2
          by_cases hL1 : IsLeftKer A₁ u.1
          · have hnotL2 : ¬ IsLeftKer A₂ u.1 := fun hL2 => hL ⟨u, hL1, hL2⟩
            exact unique_right_of_not_leftKer hnotL2 hb1.2 hb2.2
          · exact unique_right_of_not_leftKer hL1 hb1.1 hb2.1
        · intro p₁ p₂ q h1 h2
          induction p₁ using Quotient.inductionOn with | h u₁ =>
          induction p₂ using Quotient.inductionOn with | h u₂ =>
          induction q using Quotient.inductionOn with | h v =>
          have hb1 := hboth u₁ v h1; have hb2 := hboth u₂ v h2
          by_cases hR1 : IsRightKer A₁ v.1
          · have hnotR2 : ¬ IsRightKer A₂ v.1 := fun hR2 => hR ⟨v, hR1, hR2⟩
            exact unique_left_of_not_rightKer hnotR2 hb1.2 hb2.2
          · exact unique_left_of_not_rightKer hR1 hb1.1 hb2.1

end PU2
