module

public import PU2.QutritRankUpper
public import PU2.QutritNewBounds
public import PU2.SymAntisymCutoffs

@[expose] public section


/-!
# PU2.PlateauAndPeriodic: Higher-Degree Twisted-Associative & Dim-2 Plateaus and Exact Qutrit Rank-6 Periodic Cutoff

This module proves four major Wave-2 results (zero `sorry`, zero `native_decide`, zero custom axioms):

1. **Generalized Higher-Degree Twisted-Associative Plateau Theorem** (`higher_twisted_assoc_plateau`,
   `higher_twisted_assoc_plateau_right`, ALL `d ≥ 1`, ALL `L ≥ 1`):
   If `dim A_L > 0`, some `z : Qudit d` induces a surjection `L_z : A_L → A_{L+1}` (or `R_z`),
   and `dim A_L ≤ dim A_{L+2}`, then `h` admits a **globally nonzero finite-bond-dimension TI-MPS**
   (simultaneously a nonzero 1D open ground state for EVERY chain length `M : ℕ`), hence
   `∀ M, IsFF1DOpenQ h M`!
2. **Universal Non-Injective Dimension-2 Product-State Theorem** (`no_inj_algMulL_dim2_imp_prodState`,
   ALL `d ≥ 1`, ALL `L ≥ 2`):
   If `dim G_L(h) = 2`, `2 ≤ dim G_{L+1}(h)`, and no `z : Qudit d` makes `L_z : A_L → A_{L+1}`
   injective, then `∃ u ≠ 0` with `u ⊗ u ∈ opKerQ h` (hence FF across ALL 4 geometries!).
3. **Universal 3-Step Dimension-2 Plateau Theorem** (`dim_groundSpace_eq_two_plateau`,
   ALL `d ≥ 1`, ALL `L ≥ 2`):
   If `dim G_L(h) = 2`, `dim G_{L+1}(h) = 2`, and `2 ≤ dim G_{L+2}(h)`, then `h` admits a globally
   nonzero TI-MPS ground state and is 1D open FF for EVERY `M : ℕ`!
4. **Exact Qutrit Rank-6 (`dim K ≤ 3`) 1D Periodic Cutoff `= 4` & Rank-8 (`dim K = 1`) Periodic Sharpness `= 3`**:
   - `cutoff_1d_periodic_dimK_one_sharp`: exact sharpness of `dim K = 1` 1D periodic cutoff `= 3` (`∀ d ≥ 2`).
   - `qutrit_rank_ge_six_1d_periodic_cutoff_upper`: for every qutrit `h` with `rank(h) ≥ 6` (`dim K ≤ 3`),
     `IsFF1DPeriodicQ h 4 → ∀ L, IsFF1DOpenQ h L`.
   - `qutrit_rank_six_1d_periodic_cutoff_exact`: combined with `qutrit_rank_six_1d_periodic_lower_4`,
     completes the exact 1D periodic cutoff `= 4` for qutrit rank `6` (and hence all ranks `r ∈ {6, 7, 8, 9}`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Arbitrary-Degree Graded Multiplication in `QuadAlg R` -/

/-- Left multiplication `x · - : A_L →ₗ[ℂ] A_{L+1}` in `QuadAlg R` for arbitrary `L : ℕ`. -/
def algMulL {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) (x : Qudit d) :
    QuadAlg R L →ₗ[ℂ] QuadAlg R (L + 1) :=
  (QuadIdeal R L).mapQ (QuadIdeal R (L + 1)) (mulLQ x) fun _ hv => mulLQ_mem_quadIdeal R x hv

/-- Right multiplication `- · y : A_L →ₗ[ℂ] A_{L+1}` in `QuadAlg R` for arbitrary `L : ℕ`. -/
def algMulR {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) (y : Qudit d) :
    QuadAlg R L →ₗ[ℂ] QuadAlg R (L + 1) :=
  (QuadIdeal R L).mapQ (QuadIdeal R (L + 1)) (mulRQ y) fun _ hv => mulRQ_mem_quadIdeal R y hv

lemma algMulL_mkQ {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) (x : Qudit d) (φ : QState d (Fin L)) :
    algMulL R L x ((QuadIdeal R L).mkQ φ) = (QuadIdeal R (L + 1)).mkQ (mulLQ x φ) := rfl

lemma algMulR_mkQ {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) (y : Qudit d) (φ : QState d (Fin L)) :
    algMulR R L y ((QuadIdeal R L).mkQ φ) = (QuadIdeal R (L + 1)).mkQ (mulRQ y φ) := rfl

/-- Linearity of `x ↦ algMulL R L x`. -/
def algMulLLin {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) :
    Qudit d →ₗ[ℂ] (QuadAlg R L →ₗ[ℂ] QuadAlg R (L + 1)) where
  toFun := algMulL R L
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro u
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    change (QuadIdeal R (L + 1)).mkQ (mulLQ (x₁ + x₂) φ) =
      (QuadIdeal R (L + 1)).mkQ (mulLQ x₁ φ) + (QuadIdeal R (L + 1)).mkQ (mulLQ x₂ φ)
    rw [← map_add]; congr 1; ext s; simp [mulLQ, add_mul]
  map_smul' c x := by
    apply LinearMap.ext; intro u
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    change (QuadIdeal R (L + 1)).mkQ (mulLQ (c • x) φ) =
      c • (QuadIdeal R (L + 1)).mkQ (mulLQ x φ)
    rw [← map_smul]; congr 1; ext s; simp [mulLQ, mul_assoc]

/-- Associativity `x · (u · y) = (x · u) · y` in `QuadAlg R (L + 2)` for ALL `L ≥ 1`! -/
lemma algMul_assoc_deg {d L : ℕ} (_hL : 1 ≤ L) (R : Submodule ℂ (TwoQudit d)) (x y : Qudit d)
    (u : QuadAlg R L) :
    algMulL R (L + 1) x (algMulR R L y u) = algMulR R (L + 1) y (algMulL R L x u) := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
  change (QuadIdeal R (L + 2)).mkQ (mulLQ x (mulRQ y φ)) =
    (QuadIdeal R (L + 2)).mkQ (mulRQ y (mulLQ x φ))
  congr 1; ext s
  simp only [mulLQ, mulRQ, LinearMap.coe_mk, AddHom.coe_mk]
  have hmid : Fin.init (Fin.tail s) = Fin.tail (Fin.init s) := by
    funext i; rfl
  have h0 : s (0 : Fin (L + 2)) = Fin.init s (0 : Fin (L + 1)) := by
    simp [Fin.init]
  have hlast : Fin.tail s (Fin.last L) = s (Fin.last (L + 1)) := by
    simp [Fin.tail]
  rw [hmid, h0, hlast]; ring

/-- Every `v ∈ QuadAlg R (L + 1)` is a sum of right multiplications `algMulR R L (Pi.single a 1) u_a`. -/
lemma algMulR_iSup_range_eq_top {d L : ℕ} (R : Submodule ℂ (TwoQudit d)) :
    (⨆ a : Fin d, LinearMap.range (algMulR R L (Pi.single a 1))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R (L + 1)) v
  have hφ_eq : φ = ∑ a : Fin d, mulRQ (Pi.single a 1) (fun t : Fin L → Fin d => φ (Fin.snoc t a)) := by
    ext s
    simp only [Finset.sum_apply, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    rw [Finset.sum_eq_single (s (Fin.last L))]
    · simp [Fin.snoc_init_self]
    · intro a _ ha; simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hφ_eq, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  exact Submodule.mem_iSup_of_mem a ⟨(QuadIdeal R L).mkQ (fun t => φ (Fin.snoc t a)), rfl⟩

/-- Every `v ∈ QuadAlg R (L + 1)` is a sum of left multiplications `algMulL R L (Pi.single a 1) u_a`. -/
lemma algMulL_iSup_range_eq_top {d L : ℕ} (R : Submodule ℂ (TwoQudit d)) :
    (⨆ a : Fin d, LinearMap.range (algMulL R L (Pi.single a 1))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R (L + 1)) v
  have hφ_eq : φ = ∑ a : Fin d, mulLQ (Pi.single a 1) (fun t : Fin L → Fin d => φ (Fin.cons a t)) := by
    ext s
    simp only [Finset.sum_apply, mulLQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    rw [Finset.sum_eq_single (s 0)]
    · simp [Fin.cons_self_tail]
    · intro a _ ha; simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hφ_eq, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  exact Submodule.mem_iSup_of_mem a ⟨(QuadIdeal R L).mkQ (fun t => φ (Fin.cons a t)), rfl⟩

/-- **Surjectivity Propagation**: if `L_z : A_L → A_{L+1}` is surjective (`L ≥ 1`), then
    `L_z : A_{L+1} → A_{L+2}` is AUTOMATICALLY surjective! -/
lemma algMulL_surjective_succ {d L : ℕ} (hL : 1 ≤ L) (R : Submodule ℂ (TwoQudit d)) (z : Qudit d)
    (hsurj : Function.Surjective (algMulL R L z)) :
    Function.Surjective (algMulL R (L + 1) z) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← algMulR_iSup_range_eq_top (L := L + 1) R, iSup_le_iff]
  intro a
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := hsurj v
  refine ⟨algMulR R L (Pi.single a 1) u, ?_⟩
  exact algMul_assoc_deg hL R z (Pi.single a 1) u

/-- **Right Surjectivity Propagation**: if `R_z : A_L → A_{L+1}` is surjective (`L ≥ 1`), then
    `R_z : A_{L+1} → A_{L+2}` is AUTOMATICALLY surjective! -/
lemma algMulR_surjective_succ {d L : ℕ} (hL : 1 ≤ L) (R : Submodule ℂ (TwoQudit d)) (z : Qudit d)
    (hsurj : Function.Surjective (algMulR R L z)) :
    Function.Surjective (algMulR R (L + 1) z) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← algMulL_iSup_range_eq_top (L := L + 1) R, iSup_le_iff]
  intro a
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := hsurj v
  refine ⟨algMulL R L (Pi.single a 1) u, ?_⟩
  exact (algMul_assoc_deg hL R (Pi.single a 1) z u).symm

/-- Quadratic relations vanish on left double-multiplications `u ↦ ∑ r(a,b) e_a · (e_b · u)` in `A_{L+2}`. -/
lemma sum_algMulL_quadRel_eq_zero {d L : ℕ} (R : Submodule ℂ (TwoQudit d))
    {r : TwoQudit d} (hr : r ∈ R) (u : QuadAlg R L) :
    ∑ p : Fin d × Fin d, r p • algMulL R (L + 1) (Pi.single p.1 1) (algMulL R L (Pi.single p.2 1) u) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
  change ∑ p : Fin d × Fin d,
    r p • (QuadIdeal R (L + 2)).mkQ (mulLQ (Pi.single p.1 1) (mulLQ (Pi.single p.2 1) φ)) = 0
  have hsm : (∑ p : Fin d × Fin d,
      r p • (QuadIdeal R (L + 2)).mkQ (mulLQ (Pi.single p.1 1) (mulLQ (Pi.single p.2 1) φ))) =
      (QuadIdeal R (L + 2)).mkQ (∑ p : Fin d × Fin d,
        r p • mulLQ (Pi.single p.1 1) (mulLQ (Pi.single p.2 1) φ)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).symm
  rw [hsm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : (∑ p : Fin 0 × Fin 0, r p • mulLQ (Pi.single p.1 1) (mulLQ (Pi.single p.2 1) φ)) = 0 := by
      ext s; exact Fin.elim0 (s 0)
    rw [h0]; exact Submodule.zero_mem _
  · let z0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    let i0 : Fin (L + 2) := ⟨0, by omega⟩
    have hi0 : i0.val + 1 < L + 2 := by dsimp [i0]; omega
    have hexp : (∑ p : Fin d × Fin d, r p • mulLQ (Pi.single p.1 1) (mulLQ (Pi.single p.2 1) φ)) =
        ∑ w : Fin L → Fin d, φ w • embedRelQ i0 hi0 (Fin.cons z0 (Fin.cons z0 w)) r := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulLQ, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply, embedRelQ]
      have hlhs : (∑ p : Fin d × Fin d,
          r p * ((if s 0 = p.1 then 1 else 0) * ((if Fin.tail s 0 = p.2 then 1 else 0) * φ (Fin.tail (Fin.tail s))))) =
          φ (Fin.tail (Fin.tail s)) * r (s 0, Fin.tail s 0) := by
        rw [Finset.sum_eq_single (s 0, Fin.tail s 0)]
        · simp [mul_comm]
        · intro p _ hp
          by_cases h1 : s 0 = p.1
          · have h2 : Fin.tail s 0 ≠ p.2 := fun e => hp (Prod.ext h1.symm e.symm)
            simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hlhs]
      rw [Finset.sum_eq_single (Fin.tail (Fin.tail s))]
      · have hcond : ∀ k : Fin (L + 2), k ≠ i0 → k ≠ ⟨i0.val + 1, hi0⟩ →
            s k = Fin.cons (α := fun _ => Fin d) z0 (Fin.cons (α := fun _ => Fin d) z0 (Fin.tail (Fin.tail s))) k := by
          intro k
          refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' _ _ => by simp [Fin.tail]) j) k
          · intro hk1 _; exact absurd rfl hk1
          · intro _ hk2; exact absurd (Fin.ext rfl) hk2
        have hs1 : s i0 = s 0 := rfl
        have hs2 : s ⟨i0.val + 1, hi0⟩ = Fin.tail s 0 := rfl
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hs1, hs2]
      · intro w _ hw
        have hnot : ¬ (∀ k : Fin (L + 2), k ≠ i0 → k ≠ ⟨i0.val + 1, hi0⟩ →
            s k = Fin.cons (α := fun _ => Fin d) z0 (Fin.cons (α := fun _ => Fin d) z0 w) k) := by
          intro hall; apply hw; funext j
          have hj1 : j.succ.succ ≠ i0 := by intro e; have := congr_arg Fin.val e; simp [i0] at this
          have hj2 : j.succ.succ ≠ ⟨i0.val + 1, hi0⟩ := by intro e; have := congr_arg Fin.val e; simp [i0] at this
          have h := hall _ hj1 hj2
          simpa [Fin.tail] using h.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]; ring
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hexp]
    exact Submodule.sum_mem _ fun w _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, hi0, _, r, hr, rfl⟩)

/-- Quadratic relations vanish on right double-multiplications `u ↦ ∑ r(a,b) (u · e_a) · e_b` in `A_{L+2}`. -/
lemma sum_algMulR_quadRel_eq_zero {d L : ℕ} (R : Submodule ℂ (TwoQudit d))
    {r : TwoQudit d} (hr : r ∈ R) (u : QuadAlg R L) :
    ∑ p : Fin d × Fin d, r p • algMulR R (L + 1) (Pi.single p.2 1) (algMulR R L (Pi.single p.1 1) u) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
  change ∑ p : Fin d × Fin d,
    r p • (QuadIdeal R (L + 2)).mkQ (mulRQ (Pi.single p.2 1) (mulRQ (Pi.single p.1 1) φ)) = 0
  have hsm : (∑ p : Fin d × Fin d,
      r p • (QuadIdeal R (L + 2)).mkQ (mulRQ (Pi.single p.2 1) (mulRQ (Pi.single p.1 1) φ))) =
      (QuadIdeal R (L + 2)).mkQ (∑ p : Fin d × Fin d,
        r p • mulRQ (Pi.single p.2 1) (mulRQ (Pi.single p.1 1) φ)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).symm
  rw [hsm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : (∑ p : Fin 0 × Fin 0, r p • mulRQ (Pi.single p.2 1) (mulRQ (Pi.single p.1 1) φ)) = 0 := by
      ext s; exact Fin.elim0 (s 0)
    rw [h0]; exact Submodule.zero_mem _
  · let z0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    let iL : Fin (L + 2) := ⟨L, by omega⟩
    have hiL : iL.val + 1 < L + 2 := by dsimp [iL]; omega
    have hexp : (∑ p : Fin d × Fin d, r p • mulRQ (Pi.single p.2 1) (mulRQ (Pi.single p.1 1) φ)) =
        ∑ w : Fin L → Fin d, φ w • embedRelQ iL hiL (Fin.snoc (Fin.snoc w z0) z0) r := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulRQ, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply, embedRelQ]
      have hlhs : (∑ p : Fin d × Fin d,
          r p * (φ (Fin.init (Fin.init s)) * (if Fin.init s (Fin.last L) = p.1 then 1 else 0) *
            (if s (Fin.last (L + 1)) = p.2 then 1 else 0))) =
          φ (Fin.init (Fin.init s)) * r (Fin.init s (Fin.last L), s (Fin.last (L + 1))) := by
        rw [Finset.sum_eq_single (Fin.init s (Fin.last L), s (Fin.last (L + 1)))]
        · simp [mul_comm]
        · intro p _ hp
          by_cases h1 : Fin.init s (Fin.last L) = p.1
          · have h2 : s (Fin.last (L + 1)) ≠ p.2 := fun e => hp (Prod.ext h1.symm e.symm)
            simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hlhs]
      rw [Finset.sum_eq_single (Fin.init (Fin.init s))]
      · have hcond : ∀ k : Fin (L + 2), k ≠ iL → k ≠ ⟨iL.val + 1, hiL⟩ →
            s k = Fin.snoc (α := fun _ => Fin d) (Fin.snoc (α := fun _ => Fin d) (Fin.init (Fin.init s)) z0) z0 k := by
          intro k hk1 hk2
          have hv1 : k.val ≠ L := fun e => hk1 (Fin.ext e)
          have hv2 : k.val ≠ L + 1 := fun e => hk2 (Fin.ext e)
          have hlt : k.val < L := by have := k.isLt; omega
          have hk_eq : k = Fin.castSucc (Fin.castSucc ⟨k.val, hlt⟩) := Fin.ext rfl
          rw [hk_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          rfl
        have hs1 : s iL = Fin.init s (Fin.last L) := rfl
        have hs2 : s ⟨iL.val + 1, hiL⟩ = s (Fin.last (L + 1)) := rfl
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hs1, hs2]
      · intro w _ hw
        have hnot : ¬ (∀ k : Fin (L + 2), k ≠ iL → k ≠ ⟨iL.val + 1, hiL⟩ →
            s k = Fin.snoc (α := fun _ => Fin d) (Fin.snoc (α := fun _ => Fin d) w z0) z0 k) := by
          intro hall; apply hw; funext j
          have hj1 : Fin.castSucc (Fin.castSucc j) ≠ iL := by
            intro e; have := congr_arg Fin.val e; dsimp [iL] at this; omega
          have hj2 : Fin.castSucc (Fin.castSucc j) ≠ ⟨iL.val + 1, hiL⟩ := by
            intro e; have := congr_arg Fin.val e; dsimp [iL] at this; omega
          have h := hall _ hj1 hj2
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
          exact h.symm
        simp [hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hexp]
    exact Submodule.sum_mem _ fun w _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨iL, hiL, _, r, hr, rfl⟩)

/-! ### Part 2: Generalized Higher-Degree Twisted-Associative Plateau Theorem -/

/-- **Generalized Higher-Degree Twisted-Associative Plateau Theorem (ALL `d ≥ 1`, ALL `L ≥ 1`)**:
    If `1 ≤ L`, `0 < dim G_L(h)`, some `z : Qudit d` induces a surjection `L_z : A_L → A_{L+1}`,
    and `dim G_L(h) ≤ dim G_{L+2}(h)`, then:
    1. `h` admits a **globally nonzero finite-bond-dimension TI-MPS** ground state `(D, A, l, r)`
       (valid and nonzero for EVERY chain length `M : ℕ`), and
    2. `∀ M : ℕ, IsFF1DOpenQ h M`! -/
theorem higher_twisted_assoc_plateau {d L : ℕ} (hL : 1 ≤ L) (h : TwoQuditOp d)
    (hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L))
    (z : Qudit d) (hsurj : Function.Surjective (algMulL (rowSpaceQ h) L z))
    (hdim2 : Module.finrank ℂ (GroundSpace1DOpenQ h L) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2))) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  classical
  let R := rowSpaceQ h
  have hposA : 0 < Module.finrank ℂ (QuadAlg R L) := by
    rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  have hdim2A : Module.finrank ℂ (QuadAlg R L) ≤ Module.finrank ℂ (QuadAlg R (L + 2)) := by
    change Module.finrank ℂ (QuadAlg (rowSpaceQ h) L) ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) (L + 2))
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, ← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact hdim2
  have hsurj1 : Function.Surjective (algMulL R (L + 1) z) :=
    algMulL_surjective_succ hL R z hsurj
  -- Both `algMulL R L z` and `algMulL R (L + 1) z` are surjective; combined with `dim A_L ≤ dim A_{L+2}`,
  -- all three have equal dimension, so BOTH are linear equivalences!
  have hle1 : Module.finrank ℂ (QuadAlg R (L + 1)) ≤ Module.finrank ℂ (QuadAlg R L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL R L z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    exact Nat.le_of_add_right_le hrn.le
  have hle2 : Module.finrank ℂ (QuadAlg R (L + 2)) ≤ Module.finrank ℂ (QuadAlg R (L + 1)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL R (L + 1) z)
    rw [LinearMap.range_eq_top.mpr hsurj1, finrank_top] at hrn
    exact Nat.le_of_add_right_le hrn.le
  have heq1 : Module.finrank ℂ (QuadAlg R L) = Module.finrank ℂ (QuadAlg R (L + 1)) := by omega
  have heq2 : Module.finrank ℂ (QuadAlg R (L + 1)) = Module.finrank ℂ (QuadAlg R (L + 2)) := by omega
  have hinj0 : Function.Injective (algMulL R L z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq1).mpr hsurj
  have hinj1 : Function.Injective (algMulL R (L + 1) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq2).mpr hsurj1
  let eL : QuadAlg R L ≃ₗ[ℂ] QuadAlg R (L + 1) :=
    LinearEquiv.ofBijective (algMulL R L z) ⟨hinj0, hsurj⟩
  -- Define right-action endomorphisms `ρ_raw a := eL⁻¹ ∘ algMulR R L (e_a)` on `QuadAlg R L`.
  let ρ_raw (a : Fin d) : Module.End ℂ (QuadAlg R L) :=
    eL.symm.toLinearMap.comp (algMulR R L (Pi.single a 1))
  -- Verify reversed quadratic relations: `∑ r(a,b) (ρ_raw b * ρ_raw a) = 0`.
  have hrel_raw : ∀ r ∈ R, ∑ p : Fin d × Fin d, r p • (ρ_raw p.2 * ρ_raw p.1) = 0 := by
    intro r hr
    apply LinearMap.ext; intro u
    apply hinj0; apply hinj1
    rw [LinearMap.zero_apply, map_zero, map_zero]
    rw [LinearMap.sum_apply, map_sum, map_sum]
    have hterm : ∀ p : Fin d × Fin d,
        algMulL R (L + 1) z (algMulL R L z ((r p • (ρ_raw p.2 * ρ_raw p.1)) u)) =
          r p • algMulR R (L + 1) (Pi.single p.2 1) (algMulR R L (Pi.single p.1 1) u) := by
      intro p
      rw [LinearMap.smul_apply, map_smul, map_smul]
      congr 1
      change algMulL R (L + 1) z (eL (eL.symm (algMulR R L (Pi.single p.2 1) (ρ_raw p.1 u)))) = _
      rw [eL.apply_symm_apply, algMul_assoc_deg hL R z (Pi.single p.2 1)]
      change algMulR R (L + 1) (Pi.single p.2 1) (eL (eL.symm (algMulR R L (Pi.single p.1 1) u))) = _
      rw [eL.apply_symm_apply]
    simp_rw [hterm]
    exact sum_algMulR_quadRel_eq_zero R hr u
  -- `⨆ a, range (ρ_raw a) = ⊤`!
  have hspan_raw : (⨆ a : Fin d, LinearMap.range (ρ_raw a)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_mem : eL v ∈ (⨆ a : Fin d, LinearMap.range (algMulR R L (Pi.single a 1))) := by
      rw [algMulR_iSup_range_eq_top]; trivial
    have hmap := Submodule.mem_map_of_mem (f := eL.symm.toLinearMap) hv_mem
    rw [Submodule.map_iSup] at hmap
    have heq_v : eL.symm.toLinearMap (eL v) = v := eL.symm_apply_apply v
    have hrange_eq : ∀ a : Fin d,
        (LinearMap.range (algMulR R L (Pi.single a 1))).map eL.symm.toLinearMap =
          LinearMap.range (ρ_raw a) := fun a => (LinearMap.range_comp _ _).symm
    simp_rw [hrange_eq] at hmap
    rwa [heq_v] at hmap
  -- By induction on `n`, `⨆ (w : List (Fin d)) (_ : w.length = n), range (wordEnd ρ_raw w) = ⊤`!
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
  -- Transfer via basis `bL` and transpose to obtain a genuine `IsQuadRep h ρ` that is NOT jointly nilpotent!
  let D := Module.finrank ℂ (QuadAlg R L)
  let bL : Module.Basis (Fin D) ℂ (QuadAlg R L) := Module.finBasisOfFinrankEq ℂ (QuadAlg R L) rfl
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
  -- Show `∃ w` of length `D` with `wordEnd ρ w ≠ 0`!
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
      rw [eq_bot_iff]
      refine iSup_le fun w => iSup_le fun hw => ?_
      rw [hall w hw, LinearMap.range_zero]
    have htop_bot : (⊤ : Submodule ℂ (QuadAlg R L)) = ⊥ := (hspan_word D).symm.trans hbot
    have hdim0 : Module.finrank ℂ (QuadAlg R L) = 0 := by
      rw [← finrank_top, htop_bot, finrank_bot]
    omega
  rcases hex_nz_raw with ⟨w, hwlen, hwnz⟩
  have hwnz_ρ : wordEnd ρ w.reverse ≠ 0 := by
    intro h0
    have hm0 := congr_arg LinearMap.toMatrix' h0
    rw [hword_mat w, map_zero] at hm0
    have hm1 : LinearMap.toMatrix bL bL (wordEnd ρ_raw w) = 0 := by
      have := congr_arg Matrix.transpose hm0
      simpa using this
    exact hwnz ((LinearMap.toMatrix bL bL).injective (by rwa [map_zero]))
  -- Contrapositive of `quadRep_jointly_nilpotent_of_no_simple`: `h` has a nontrivial simple finite-dim rep!
  have hex_simple : ∃ (D' : ℕ) (ρ' : Fin d → Module.End ℂ (Fin D' → ℂ)),
      IsQuadRep h ρ' ∧ IsSimpleQuadRep ρ' ∧ IsNontrivialQuadRep ρ' := by
    by_contra hno
    push Not at hno
    have hkill := quadRep_jointly_nilpotent_of_no_simple h
      (fun n ρ' hr hs => hno n ρ' hr hs) D (V := Fin D → ℂ) (by simp) ρ hρ_rep w.reverse
      (by simp [hwlen])
    exact hwnz_ρ hkill
  rcases hex_simple with ⟨D', ρ', hrep', hsimp', hnt'⟩
  obtain ⟨A, l, r, hmem, hne⟩ := exists_ti_mps_of_nontrivial_simple_rep h ρ' hrep' hsimp' hnt'
  exact ⟨⟨D', A, l, r, hmem, hne⟩, fun M => ⟨mpsState A l r M, hne M, hmem M⟩⟩

/-- **Right-Handed Generalized Higher-Degree Twisted-Associative Plateau Theorem (ALL `d ≥ 1`, ALL `L ≥ 1`)**:
    Symmetric right-multiplication version of `higher_twisted_assoc_plateau`. -/
theorem higher_twisted_assoc_plateau_right {d L : ℕ} (hL : 1 ≤ L) (h : TwoQuditOp d)
    (hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L))
    (z : Qudit d) (hsurj : Function.Surjective (algMulR (rowSpaceQ h) L z))
    (hdim2 : Module.finrank ℂ (GroundSpace1DOpenQ h L) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2))) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  classical
  let R := rowSpaceQ h
  have hposA : 0 < Module.finrank ℂ (QuadAlg R L) := by
    rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  have hdim2A : Module.finrank ℂ (QuadAlg R L) ≤ Module.finrank ℂ (QuadAlg R (L + 2)) := by
    change Module.finrank ℂ (QuadAlg (rowSpaceQ h) L) ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) (L + 2))
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, ← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact hdim2
  have hsurj1 : Function.Surjective (algMulR R (L + 1) z) :=
    algMulR_surjective_succ hL R z hsurj
  have hle1 : Module.finrank ℂ (QuadAlg R (L + 1)) ≤ Module.finrank ℂ (QuadAlg R L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulR R L z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    exact Nat.le_of_add_right_le hrn.le
  have hle2 : Module.finrank ℂ (QuadAlg R (L + 2)) ≤ Module.finrank ℂ (QuadAlg R (L + 1)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulR R (L + 1) z)
    rw [LinearMap.range_eq_top.mpr hsurj1, finrank_top] at hrn
    exact Nat.le_of_add_right_le hrn.le
  have heq1 : Module.finrank ℂ (QuadAlg R L) = Module.finrank ℂ (QuadAlg R (L + 1)) := by omega
  have heq2 : Module.finrank ℂ (QuadAlg R (L + 1)) = Module.finrank ℂ (QuadAlg R (L + 2)) := by omega
  have hinj0 : Function.Injective (algMulR R L z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq1).mpr hsurj
  have hinj1 : Function.Injective (algMulR R (L + 1) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq2).mpr hsurj1
  let eR : QuadAlg R L ≃ₗ[ℂ] QuadAlg R (L + 1) :=
    LinearEquiv.ofBijective (algMulR R L z) ⟨hinj0, hsurj⟩
  let ρ (a : Fin d) : Module.End ℂ (QuadAlg R L) :=
    eR.symm.toLinearMap.comp (algMulL R L (Pi.single a 1))
  have hρ_rep : IsQuadRep h ρ := by
    intro r hr
    apply LinearMap.ext; intro u
    apply hinj0; apply hinj1
    rw [LinearMap.zero_apply, map_zero, map_zero, LinearMap.sum_apply, map_sum, map_sum]
    have hterm : ∀ p : Fin d × Fin d,
        algMulR R (L + 1) z (algMulR R L z ((r p • (ρ p.1 * ρ p.2)) u)) =
          r p • algMulL R (L + 1) (Pi.single p.1 1) (algMulL R L (Pi.single p.2 1) u) := by
      intro p
      rw [LinearMap.smul_apply, map_smul, map_smul]; congr 1
      change algMulR R (L + 1) z (eR (eR.symm (algMulL R L (Pi.single p.1 1) (ρ p.2 u)))) = _
      rw [eR.apply_symm_apply, ← algMul_assoc_deg hL R (Pi.single p.1 1) z]
      change algMulL R (L + 1) (Pi.single p.1 1) (eR (eR.symm (algMulL R L (Pi.single p.2 1) u))) = _
      rw [eR.apply_symm_apply]
    simp_rw [hterm]
    exact sum_algMulL_quadRel_eq_zero R hr u
  have hspan : (⨆ a : Fin d, LinearMap.range (ρ a)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_mem : eR v ∈ (⨆ a : Fin d, LinearMap.range (algMulL R L (Pi.single a 1))) := by
      rw [algMulL_iSup_range_eq_top]; trivial
    have hmap := Submodule.mem_map_of_mem (f := eR.symm.toLinearMap) hv_mem
    rw [Submodule.map_iSup] at hmap
    have heq_v : eR.symm.toLinearMap (eR v) = v := eR.symm_apply_apply v
    have hrange_eq : ∀ a : Fin d,
        (LinearMap.range (algMulL R L (Pi.single a 1))).map eR.symm.toLinearMap =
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
  let D := Module.finrank ℂ (QuadAlg R L)
  have hex_nz : ∃ w : List (Fin d), w.length = D ∧ wordEnd ρ w ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ (w : List (Fin d)) (_ : w.length = D), LinearMap.range (wordEnd ρ w)) = ⊥ := by
      rw [eq_bot_iff]; refine iSup_le fun w => iSup_le fun hw => by rw [hall w hw, LinearMap.range_zero]
    have hdim0 : Module.finrank ℂ (QuadAlg R L) = 0 := by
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

/-! ### Part 3: Universal Non-Injective Dimension-2 Product-State & 3-Step Dimension-2 Plateau Theorems -/

/-- Helper: if a family `f : Qudit d →ₗ[ℂ] (U →ₗ[ℂ] W)` with `dim U = 2` has every `f z` non-injective
    and `2 ≤ finrank (⨆ z, range (f z))`, then all `f z` share a nonzero common kernel vector `u₀ ∈ U`. -/
private lemma common_ker_dim2_general {d : ℕ} {U W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (hU : Module.finrank ℂ U = 2)
    (f : Qudit d →ₗ[ℂ] (U →ₗ[ℂ] W))
    (hnot_inj : ∀ z : Qudit d, ¬ Function.Injective (f z))
    (hrange : 2 ≤ Module.finrank ℂ (↥(⨆ z : Qudit d, LinearMap.range (f z)))) :
    ∃ u₀ : U, u₀ ≠ 0 ∧ ∀ z : Qudit d, f z u₀ = 0 := by
  classical
  have hker_ne : ∀ z : Qudit d, ∃ u : U, u ≠ 0 ∧ f z u = 0 := by
    intro z
    by_contra hall; push Not at hall
    apply hnot_inj z
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; by_contra hne; exact hall u hne hu
  -- Pick `z₁` with `f z₁ ≠ 0`, and `z₂` whose range is not contained in `range (f z₁)`.
  have hex1 : ∃ z₁ : Qudit d, f z₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ z : Qudit d, LinearMap.range (f z)) = ⊥ := by
      rw [eq_bot_iff]; refine iSup_le fun z => by rw [hall z, LinearMap.range_zero]
    rw [hbot, finrank_bot] at hrange; omega
  rcases hex1 with ⟨z₁, hz₁⟩
  have hdim_r1 : Module.finrank ℂ (LinearMap.range (f z₁)) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (f z₁)
    rw [hU] at hrn
    obtain ⟨u₁, hu₁_ne, hu₁_0⟩ := hker_ne z₁
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (f z₁)) := by
      rw [Module.finrank_pos_iff]; exact ⟨⟨⟨u₁, hu₁_0⟩, 0, fun e => hu₁_ne (congr_arg Subtype.val e)⟩⟩
    have hr_pos : 0 < Module.finrank ℂ (LinearMap.range (f z₁)) := by
      rw [Module.finrank_pos_iff]
      have hne : ∃ u, f z₁ u ≠ 0 := by
        by_contra hall; push Not at hall; exact hz₁ (LinearMap.ext hall)
      rcases hne with ⟨u, hu⟩
      exact ⟨⟨⟨f z₁ u, u, rfl⟩, 0, fun e => hu (congr_arg Subtype.val e)⟩⟩
    omega
  obtain ⟨u₀, hu₀_ne, hu₀_0⟩ := hker_ne z₁
  -- Every `z` with `range (f z) ≰ range (f z₁)` MUST also kill `u₀` (otherwise `f (z₁ + c • z)` is injective)!
  have hkill_indep : ∀ z : Qudit d, ¬ (LinearMap.range (f z) ≤ LinearMap.range (f z₁)) → f z u₀ = 0 := by
    intro z hnotle
    by_contra hne0
    -- Pick `v` with `f z₁ v ≠ 0`; then `{u₀, v}` is a basis of `U`.
    have hexv : ∃ v : U, f z₁ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hz₁ (LinearMap.ext hall)
    rcases hexv with ⟨v, hv⟩
    have hli_uv : LinearIndependent ℂ ![u₀, v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h1 := congr_arg (f z₁) hg
      simp only [map_add, map_smul, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu₀_0, smul_zero, zero_add] at h1
      have hg1 : g 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv
      rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu₀_ne
      intro i; fin_cases i; exact hg0; exact hg1
    have hspan_uv : ∀ x : U, ∃ α β : ℂ, x = α • u₀ + β • v := by
      intro x
      let B := basisOfLinearIndependentOfCardEqFinrank hli_uv (by rw [hU]; simp)
      refine ⟨B.repr x 0, B.repr x 1, ?_⟩
      have h := (B.sum_repr x).symm
      rw [Fin.sum_univ_two] at h
      simpa [B] using h
    -- Since `range (f z) ≰ range (f z₁)`, either `f z u₀ ∉ range (f z₁)` or `f z v ∉ range (f z₁)`.
    -- In fact `f z u₀` and `f z₁ v` cannot be collinear if `f z u₀ ∉ range (f z₁)`.
    -- Wait: if `f z u₀ ∈ range (f z₁) = span {f z₁ v}`, then `f z u₀ = λ • f z₁ v`, and `f z v ∉ span {f z₁ v}`,
    -- which forces `f z` to have rank 2 (`{f z u₀, f z v}` linearly independent), contradicting `hnot_inj z`!
    have hnotmem : f z u₀ ∉ LinearMap.range (f z₁) := by
      intro hmem
      -- `f z u₀ = c • f z₁ v` for some `c ≠ 0`; pick `w ∈ range (f z) \ range (f z₁)`.
      have hex_w : ∃ x : U, f z x ∉ LinearMap.range (f z₁) := by
        by_contra hall; push Not at hall
        apply hnotle; rintro _ ⟨x, rfl⟩; exact hall x
      rcases hex_w with ⟨x, hx⟩
      obtain ⟨α, β, rfl⟩ := hspan_uv x
      have hfv_nmem : f z v ∉ LinearMap.range (f z₁) := by
        intro hv_mem; apply hx
        rw [map_add, map_smul, map_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ hv_mem)
      -- Then `f z u₀` and `f z v` are linearly independent, so `f z` is injective!
      apply hnot_inj z
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨a, b, rfl⟩ := hspan_uv y
      rw [LinearMap.mem_ker, map_add, map_smul, map_smul] at hy
      have hb0 : b = 0 := by
        by_contra hb
        have heq : f z v = (-(b⁻¹ * a)) • f z u₀ := by
          have h1 : b • f z v = (-a) • f z u₀ := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hy
          have h2 := congr_arg (fun t : W => b⁻¹ • t) h1
          simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
          rw [h2]; congr 1; ring
        apply hfv_nmem; rw [heq]; exact Submodule.smul_mem _ _ hmem
      subst hb0; simp only [zero_smul, add_zero] at hy ⊢
      have ha0 : a = 0 := (smul_eq_zero.mp hy).resolve_right hne0
      rw [ha0, zero_smul]
    -- Now `f z u₀` and `f z₁ v` are linearly independent!
    -- For `c : ℂ` avoiding at most one value, `f (z₁ + c • z)` maps `u₀ ↦ c • f z u₀` and
    -- `v ↦ f z₁ v + c • f z v`, which are linearly independent!
    -- Wait: since `f z` has rank 1 (`f z u₀ ≠ 0` and not injective), `f z v = μ • f z u₀` for some `μ : ℂ`!
    obtain ⟨u₂, hu₂_ne, hu₂_0⟩ := hker_ne z
    obtain ⟨α₂, β₂, hu₂_eq⟩ := hspan_uv u₂
    have hβ₂ : β₂ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul, add_zero] at hu₂_eq
      rw [hu₂_eq, map_smul] at hu₂_0
      have hα₂ : α₂ = 0 := (smul_eq_zero.mp hu₂_0).resolve_right hne0
      exact hu₂_ne (by rw [hu₂_eq, hα₂, zero_smul])
    have hfzv : f z v = (-(β₂⁻¹ * α₂)) • f z u₀ := by
      rw [hu₂_eq, map_add, map_smul, map_smul] at hu₂_0
      have h1 : β₂ • f z v = (-α₂) • f z u₀ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hu₂_0
      have h2 := congr_arg (fun t : W => β₂⁻¹ • t) h1
      simp only [smul_smul, inv_mul_cancel₀ hβ₂, one_smul] at h2
      rw [h2]; congr 1; ring
    -- Then `f (z₁ + z)` IS injective!
    apply hnot_inj (z₁ + z)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨a, b, rfl⟩ := hspan_uv y
    simp only [LinearMap.mem_ker, map_add, map_smul, LinearMap.add_apply, hu₀_0, zero_add,
      hfzv, smul_add, smul_smul] at hy
    -- `b • f z₁ v + (a + b * -(β₂⁻¹ * α₂)) • f z u₀ = 0`!
    have hcoeff_u : a + b * (-(β₂⁻¹ * α₂)) = 0 := by
      by_contra hc
      have hmem : f z u₀ ∈ LinearMap.range (f z₁) := by
        have h1 : (a + b * -(β₂⁻¹ * α₂)) • f z u₀ = (-b) • f z₁ v := by
          have : b • f z₁ v + (a + b * -(β₂⁻¹ * α₂)) • f z u₀ = 0 := by
            rw [← hy]; module
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
        have h2 := congr_arg (fun t : W => (a + b * -(β₂⁻¹ * α₂))⁻¹ • t) h1
        simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
        rw [h2]
        exact ⟨((a + b * -(β₂⁻¹ * α₂))⁻¹ * -b) • v, by rw [map_smul]⟩
      exact hnotmem hmem
    have hb0 : b = 0 := by
      have h1 : b • f z₁ v = 0 := by
        have h2 : b • f z₁ v + (a + b * -(β₂⁻¹ * α₂)) • f z u₀ = 0 := by
          rw [← hy]; module
        rwa [hcoeff_u, zero_smul, add_zero] at h2
      exact (smul_eq_zero.mp h1).resolve_right hv
    have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero] at hcoeff_u; exact hcoeff_u
    rw [ha0, hb0, zero_smul, zero_smul, add_zero]
  -- Pick `z₂` with `range (f z₂) ≰ range (f z₁)`.
  have hex2 : ∃ z₂ : Qudit d, ¬ (LinearMap.range (f z₂) ≤ LinearMap.range (f z₁)) := by
    by_contra hall; push Not at hall
    have hle : (⨆ z : Qudit d, LinearMap.range (f z)) ≤ LinearMap.range (f z₁) := iSup_le hall
    have hfin := Submodule.finrank_mono hle
    omega
  rcases hex2 with ⟨z₂, hz₂⟩
  have hu₀_z₂ : f z₂ u₀ = 0 := hkill_indep z₂ hz₂
  refine ⟨u₀, hu₀_ne, fun z => ?_⟩
  by_cases hle : LinearMap.range (f z) ≤ LinearMap.range (f z₁)
  · -- Then `range (f (z + z₂)) ≰ range (f z₁)` (otherwise `range (f z₂) ≤ range (f z₁)`)!
    have hnotle2 : ¬ (LinearMap.range (f (z + z₂)) ≤ LinearMap.range (f z₁)) := by
      intro hsub; apply hz₂
      rintro _ ⟨x, rfl⟩
      have h1 : f (z + z₂) x ∈ LinearMap.range (f z₁) := hsub ⟨x, rfl⟩
      have h2 : f z x ∈ LinearMap.range (f z₁) := hle ⟨x, rfl⟩
      have h3 := Submodule.sub_mem _ h1 h2
      simpa [map_add] using h3
    have h0 := hkill_indep (z + z₂) hnotle2
    rw [map_add, LinearMap.add_apply, hu₀_z₂, add_zero] at h0
    exact h0
  · exact hkill_indep z hle

/-- **Universal Non-Injective Dimension-2 Product-State Theorem (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    If `2 ≤ L`, `dim G_L(h) = 2`, `2 ≤ dim G_{L+1}(h)`, and no `z : Qudit d` makes
    `algMulL (rowSpaceQ h) L z : A_L → A_{L+1}` injective, then there exists a nonzero `u : Qudit d`
    with `u ⊗ u ∈ opKerQ h` (hence `h` is frustration-free across ALL 4 geometries!). -/
theorem no_inj_algMulL_dim2_imp_prodState {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 2)
    (hdimL1 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)))
    (hno : ∀ z : Qudit d, ¬ Function.Injective (algMulL (rowSpaceQ h) L z)) :
    ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  classical
  let R := rowSpaceQ h
  have hdimAL : Module.finrank ℂ (QuadAlg R L) = 2 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdimL
  have hdimAL1 : 2 ≤ Module.finrank ℂ (QuadAlg R (L + 1)) := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdimL1
  have hrange_top : (⨆ z : Qudit d, LinearMap.range (algMulLLin R L z)) = ⊤ := by
    rw [eq_top_iff, ← algMulL_iSup_range_eq_top (L := L) R]
    exact iSup_le fun a => le_iSup_of_le (Pi.single a 1) le_rfl
  have hrange_dim : 2 ≤ Module.finrank ℂ (↥(⨆ z : Qudit d, LinearMap.range (algMulLLin R L z))) := by
    rw [hrange_top, finrank_top]; exact hdimAL1
  obtain ⟨u₀, hu₀_ne, hu₀_kill⟩ := common_ker_dim2_general hdimAL (algMulLLin R L) hno hrange_dim
  -- Lift `u₀` to `v₀ ∈ QState d (Fin L) \ QuadIdeal R L`; then `mulLQ x v₀ ∈ QuadIdeal R (L+1)` for all `x`.
  obtain ⟨v₀, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u₀
  have hv₀_nmem : v₀ ∉ QuadIdeal R L := fun hm => hu₀_ne ((Submodule.Quotient.mk_eq_zero _).mpr hm)
  -- Define `evalV₀ : GroundSpace1DOpenQ h L →ₗ[ℂ] ℂ` by `Φ ↦ v₀ ⬝ᵥ Φ`.
  let evalV₀ : GroundSpace1DOpenQ h L →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => v₀ ⬝ᵥ Φ.val
      map_add' := fun Φ₁ Φ₂ => by simp [dotProduct_add]
      map_smul' := fun c Φ => by simp [dotProduct_smul] }
  have heval_ne : evalV₀ ≠ 0 := by
    obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hv₀_nmem
    intro h0; exact hdot (congr_arg (fun g : GroundSpace1DOpenQ h L →ₗ[ℂ] ℂ => g ⟨Φ, hΦ⟩) h0)
  have hdim_ker : Module.finrank ℂ (LinearMap.ker evalV₀) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalV₀
    rw [hdimL] at hrn
    have hpos : 0 < Module.finrank ℂ (LinearMap.range evalV₀) := by
      rw [Module.finrank_pos_iff]
      have hex : ∃ Φ, evalV₀ Φ ≠ 0 := by by_contra hall; push Not at hall; exact heval_ne (LinearMap.ext hall)
      rcases hex with ⟨Φ, hΦ⟩
      exact ⟨⟨⟨evalV₀ Φ, Φ, rfl⟩, 0, fun e => hΦ (congr_arg Subtype.val e)⟩⟩
    have hle1 : Module.finrank ℂ (LinearMap.range evalV₀) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    omega
  have hker_ne : LinearMap.ker evalV₀ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim_ker; omega
  obtain ⟨Φ₀_sub, hΦ₀_ker, hΦ₀_sub_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Φ₀ : QState d (Fin L) := Φ₀_sub.val
  have hΦ₀_mem : Φ₀ ∈ GroundSpace1DOpenQ h L := Φ₀_sub.2
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 => hΦ₀_sub_ne (Subtype.ext h0)
  have hker_eq : Submodule.span ℂ ({Φ₀_sub} : Set (GroundSpace1DOpenQ h L)) = LinearMap.ker evalV₀ := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΦ₀_ker)) ?_
    rw [hdim_ker, finrank_span_singleton hΦ₀_sub_ne]
  have hker_span : ∀ Φ ∈ LinearMap.ker evalV₀, ∃ c : ℂ, Φ.val = c • Φ₀ := by
    intro Φ hΦ
    rw [← hker_eq, Submodule.mem_span_singleton] at hΦ
    rcases hΦ with ⟨c, hc⟩
    exact ⟨c, (congr_arg Subtype.val hc).symm⟩
  -- Every `Ψ ∈ G_{L+1}(h)` has ALL its left-contractions `t ↦ Ψ (Fin.cons a t)` in `ker evalV₀ = span {Φ₀}`!
  have hfactor : ∀ Ψ ∈ GroundSpace1DOpenQ h (L + 1), ∃ x : Qudit d,
      ∀ s : Fin (L + 1) → Fin d, Ψ s = x (s 0) * Φ₀ (Fin.tail s) := by
    intro Ψ hΨ
    have hcons_ker : ∀ a : Fin d, (⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ a⟩ :
        GroundSpace1DOpenQ h L) ∈ LinearMap.ker evalV₀ := by
      intro a
      change v₀ ⬝ᵥ (fun t => Ψ (Fin.cons a t)) = 0
      have hmul_ideal : mulLQ (Pi.single a 1) v₀ ∈ QuadIdeal R (L + 1) :=
        (Submodule.Quotient.mk_eq_zero _).mp (hu₀_kill (Pi.single a 1))
      have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hmul_ideal hΨ
      have heq : mulLQ (Pi.single a 1) v₀ ⬝ᵥ Ψ = v₀ ⬝ᵥ (fun t => Ψ (Fin.cons a t)) := by
        let eCons : Fin d × (Fin L → Fin d) ≃ (Fin (L + 1) → Fin d) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun s => (s 0, Fin.tail s)
            left_inv := fun ⟨a', t⟩ => by ext <;> simp
            right_inv := fun s => Fin.cons_self_tail s }
        rw [dotProduct, dotProduct, ← Fintype.sum_equiv eCons _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp [eCons, mulLQ, Fin.cons_zero, Fin.tail_cons]
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun t _ => ?_
          simp [eCons, mulLQ, Pi.single_apply, ha']
        · intro hm; exact absurd (Finset.mem_univ a) hm
      rwa [← heq]
    choose x hx using fun a => hker_span _ (hcons_ker a)
    refine ⟨x, fun s => ?_⟩
    have h2 := congr_fun (hx (s 0)) (Fin.tail s)
    simpa [Fin.cons_self_tail] using h2
  -- Extract two linearly independent vectors `x₁, x₂ : Qudit d` from `2 ≤ dim G_{L+1}(h)`!
  let bL1 := Module.finBasis ℂ (GroundSpace1DOpenQ h (L + 1))
  let Ψ₁ := bL1 ⟨0, by omega⟩
  let Ψ₂ := bL1 ⟨1, by omega⟩
  obtain ⟨x₁, hΨ₁_eq⟩ := hfactor Ψ₁.val Ψ₁.2
  obtain ⟨x₂, hΨ₂_eq⟩ := hfactor Ψ₂.val Ψ₂.2
  have hx_li : LinearIndependent ℂ ![x₁, x₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hlin : g 0 • Ψ₁ + g 1 • Ψ₂ = 0 := by
      apply Subtype.ext; ext s
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hΨ₁_eq s, hΨ₂_eq s]
      have ha := congr_fun hg (s 0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      linear_combination Φ₀ (Fin.tail s) * ha
    have hsum : ∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))),
        (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bL1 i = 0 := by
      let i0 : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))) := ⟨0, by omega⟩
      let i1 : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))) := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
          (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bL1 i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
        have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
        simp [h1, h2]
      rw [hrest, add_zero]
      simpa [i0, i1, Ψ₁, Ψ₂] using hlin
    have hzero := Fintype.linearIndependent_iff.mp bL1.linearIndependent _ hsum
    intro j; fin_cases j
    · simpa using hzero ⟨0, by omega⟩
    · simpa using hzero ⟨1, by omega⟩
  -- Write `L = k + 2` (since `2 ≤ L`) and pick `s₀ : Fin (k + 2) → Fin d` with `Φ₀ s₀ ≠ 0`!
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have hex_s₀ : ∃ s₀ : Fin (k + 2) → Fin d, Φ₀ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΦ₀_ne (funext hall)
  rcases hex_s₀ with ⟨s₀, hs₀_nz⟩
  let c₀ : Fin d := s₀ (Fin.last (k + 1))
  let M₀ : QState d (Fin (k + 1)) := fun t => Φ₀ (Fin.snoc t c₀)
  have hM₀_nz : M₀ (Fin.init s₀) ≠ 0 := by simpa [M₀, c₀, Fin.snoc_init_self] using hs₀_nz
  -- Contracting the LAST site of `Ψ₁, Ψ₂` with `c₀` yields `G₁ = x₁ ⊗ M₀`, `G₂ = x₂ ⊗ M₀` in `G_{k+2}(h)`!
  let G₁ : QState d (Fin (k + 2)) := fun t => x₁ (t 0) * M₀ (Fin.tail t)
  let G₂ : QState d (Fin (k + 2)) := fun t => x₂ (t 0) * M₀ (Fin.tail t)
  have hsnoc_tail : ∀ {m : ℕ} (t : Fin (m + 1) → Fin d) (c : Fin d),
      Fin.tail (Fin.snoc (α := fun _ => Fin d) t c) = Fin.snoc (α := fun _ => Fin d) (Fin.tail t) c := by
    intro m t c; funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.tail, Fin.succ_last]
    · intro j
      rw [Fin.snoc_castSucc]
      change Fin.snoc (α := fun _ => Fin d) t c (Fin.castSucc j.succ) = t j.succ
      rw [Fin.snoc_castSucc]
  have hsnoc0 : ∀ {m : ℕ} (t : Fin (m + 1) → Fin d) (c : Fin d),
      Fin.snoc (α := fun _ => Fin d) t c 0 = t 0 := by
    intro m t c
    exact Fin.snoc_castSucc (α := fun _ => Fin d) c t (0 : Fin (m + 1))
  have hG₁_mem : G₁ ∈ GroundSpace1DOpenQ h (k + 2) := by
    have heq : G₁ = fun t => Ψ₁.val (Fin.snoc t c₀) := by
      ext t; rw [hΨ₁_eq (Fin.snoc t c₀), hsnoc0, hsnoc_tail]
    rw [heq]; exact snoc_mem_groundSpace1DOpenQ Ψ₁.2 c₀
  have hG₂_mem : G₂ ∈ GroundSpace1DOpenQ h (k + 2) := by
    have heq : G₂ = fun t => Ψ₂.val (Fin.snoc t c₀) := by
      ext t; rw [hΨ₂_eq (Fin.snoc t c₀), hsnoc0, hsnoc_tail]
    rw [heq]; exact snoc_mem_groundSpace1DOpenQ Ψ₂.2 c₀
  have hG_li : LinearIndependent ℂ ![(⟨G₁, hG₁_mem⟩ : GroundSpace1DOpenQ h (k + 2)), ⟨G₂, hG₂_mem⟩] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hval := congr_arg Subtype.val hg
    have hx0 : g 0 • x₁ + g 1 • x₂ = 0 := by
      ext a
      have h1 := congr_fun hval (Fin.cons a (Fin.init s₀))
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, G₁, G₂, Fin.cons_zero, Fin.tail_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
      exact mul_right_cancel₀ hM₀_nz (by linear_combination h1)
    exact Fintype.linearIndependent_iff.mp hx_li g (by rw [Fin.sum_univ_two]; exact hx0)
  let bL : Module.Basis (Fin 2) ℂ (GroundSpace1DOpenQ h (k + 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hG_li (by rw [hdimL]; simp)
  -- Therefore `Φ₀ = u ⊗ M₀` for some nonzero `u = α • x₁ + β • x₂`!
  let α := bL.repr ⟨Φ₀, hΦ₀_mem⟩ 0
  let β := bL.repr ⟨Φ₀, hΦ₀_mem⟩ 1
  let u : Qudit d := α • x₁ + β • x₂
  have hΦ₀_uM : ∀ t : Fin (k + 2) → Fin d, Φ₀ t = u (t 0) * M₀ (Fin.tail t) := by
    intro t
    have h1 := (bL.sum_repr ⟨Φ₀, hΦ₀_mem⟩).symm
    rw [Fin.sum_univ_two] at h1
    have h2 := congr_fun (congr_arg Subtype.val h1) t
    simp only [bL, coe_basisOfLinearIndependentOfCardEqFinrank, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, G₁, G₂, u, α, β] at h2 ⊢
    linear_combination h2
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hΦ₀_ne; ext t; rw [hΦ₀_uM t, hu0]; simp
  -- Contract the LAST site of `Ψ₁` with `b₀ := (Fin.init s₀) (Fin.last k)` to get `x₁ ⊗ u ⊗ y ∈ G_{k+2}(h)`!
  let b₀ : Fin d := (Fin.init s₀) (Fin.last k)
  let y : QState d (Fin k) := fun r => M₀ (Fin.snoc r b₀)
  have hy_nz : y (Fin.init (Fin.init s₀)) ≠ 0 := by
    simpa [y, b₀, Fin.snoc_init_self] using hM₀_nz
  have hxy_mem : (fun t : Fin (k + 2) → Fin d =>
      x₁ (t 0) * u (Fin.tail t 0) * y (Fin.tail (Fin.tail t))) ∈ GroundSpace1DOpenQ h (k + 2) := by
    have heq : (fun t : Fin (k + 2) → Fin d =>
        x₁ (t 0) * u (Fin.tail t 0) * y (Fin.tail (Fin.tail t))) =
        fun t => Ψ₁.val (Fin.snoc t b₀) := by
      ext t
      rw [hΨ₁_eq (Fin.snoc t b₀), hsnoc0, hsnoc_tail, hΦ₀_uM (Fin.snoc (Fin.tail t) b₀),
        hsnoc0, hsnoc_tail]
      simp [y]; ring
    rw [heq]; exact snoc_mem_groundSpace1DOpenQ Ψ₁.2 b₀
  let γ₁ := bL.repr ⟨_, hxy_mem⟩ 0
  let γ₂ := bL.repr ⟨_, hxy_mem⟩ 1
  have hxy_eq : ∀ (a : Fin d) (r : Fin (k + 1) → Fin d),
      x₁ a * u (r 0) * y (Fin.tail r) = (γ₁ * x₁ a + γ₂ * x₂ a) * M₀ r := by
    intro a r
    have h1 := (bL.sum_repr ⟨_, hxy_mem⟩).symm
    rw [Fin.sum_univ_two] at h1
    have h2 := congr_fun (congr_arg Subtype.val h1) (Fin.cons a r)
    simp only [bL, coe_basisOfLinearIndependentOfCardEqFinrank, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, G₁, G₂, γ₁, γ₂,
      Fin.cons_zero, Fin.tail_cons] at h2 ⊢
    linear_combination h2
  -- Contract site `0` with dual functional `f₁` of `{x₁, x₂}` to deduce `u ⊗ y = γ₁ • M₀`!
  let S2 : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![x₁, x₂])
  let b2 : Module.Basis (Fin 2) ℂ S2 := Module.Basis.span hx_li
  obtain ⟨S2', hS2'⟩ := Submodule.exists_isCompl S2
  let projS2 : Qudit d →ₗ[ℂ] S2 := LinearMap.fst ℂ S2 S2' ∘ₗ (Submodule.prodEquivOfIsCompl S2 S2' hS2').symm.toLinearMap
  let f₁ : Qudit d →ₗ[ℂ] ℂ := b2.coord 0 ∘ₗ projS2
  have hf₁_x1 : f₁ x₁ = 1 := by
    have h1 : projS2 x₁ = b2 0 := by
      have hx1S : x₁ ∈ S2 := Submodule.subset_span ⟨0, rfl⟩
      have heq : (Submodule.prodEquivOfIsCompl S2 S2' hS2').symm x₁ = (⟨x₁, hx1S⟩, 0) := by
        apply (Submodule.prodEquivOfIsCompl S2 S2' hS2').injective
        rw [LinearEquiv.apply_symm_apply]
        symm; change x₁ + (0 : Qudit d) = x₁; exact add_zero x₁
      change (LinearMap.fst ℂ S2 S2') ((Submodule.prodEquivOfIsCompl S2 S2' hS2').symm x₁) = b2 0
      rw [heq, LinearMap.fst_apply]
      apply Subtype.ext
      change x₁ = ((Module.Basis.span hx_li) 0 : Qudit d)
      rw [Module.Basis.span_apply]; rfl
    change b2.coord 0 (projS2 x₁) = 1; rw [h1]; simp
  have hf₁_x2 : f₁ x₂ = 0 := by
    have h1 : projS2 x₂ = b2 1 := by
      have hx2S : x₂ ∈ S2 := Submodule.subset_span ⟨1, rfl⟩
      have heq : (Submodule.prodEquivOfIsCompl S2 S2' hS2').symm x₂ = (⟨x₂, hx2S⟩, 0) := by
        apply (Submodule.prodEquivOfIsCompl S2 S2' hS2').injective
        rw [LinearEquiv.apply_symm_apply]
        symm; change x₂ + (0 : Qudit d) = x₂; exact add_zero x₂
      change (LinearMap.fst ℂ S2 S2') ((Submodule.prodEquivOfIsCompl S2 S2' hS2').symm x₂) = b2 1
      rw [heq, LinearMap.fst_apply]
      apply Subtype.ext
      change x₂ = ((Module.Basis.span hx_li) 1 : Qudit d)
      rw [Module.Basis.span_apply]; rfl
    change b2.coord 0 (projS2 x₂) = 0; rw [h1]; simp
  have hf₁_sum : ∀ v : Qudit d, ∑ a : Fin d, f₁ (Pi.single a 1) * v a = f₁ v := by
    intro v
    have hv : v = ∑ a : Fin d, v a • Pi.single a (1 : ℂ) := by
      ext a'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hu_y_M₀ : ∀ r : Fin (k + 1) → Fin d, u (r 0) * y (Fin.tail r) = γ₁ * M₀ r := by
    intro r
    have hsum : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * u (r 0) * y (Fin.tail r)) =
        ∑ a : Fin d, f₁ (Pi.single a 1) * ((γ₁ * x₁ a + γ₂ * x₂ a) * M₀ r) :=
      Finset.sum_congr rfl fun a _ => by rw [hxy_eq a r]
    have hlhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * u (r 0) * y (Fin.tail r)) = u (r 0) * y (Fin.tail r) := by
      have hs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * u (r 0) * y (Fin.tail r)) =
          (∑ a, f₁ (Pi.single a 1) * x₁ a) * (u (r 0) * y (Fin.tail r)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hs, hf₁_sum x₁, hf₁_x1, one_mul]
    have hrhs : ∑ a : Fin d, f₁ (Pi.single a 1) * ((γ₁ * x₁ a + γ₂ * x₂ a) * M₀ r) = γ₁ * M₀ r := by
      have hs : ∑ a : Fin d, f₁ (Pi.single a 1) * ((γ₁ * x₁ a + γ₂ * x₂ a) * M₀ r) =
          (γ₁ * (∑ a, f₁ (Pi.single a 1) * x₁ a) + γ₂ * (∑ a, f₁ (Pi.single a 1) * x₂ a)) * M₀ r := by
        rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hs, hf₁_sum x₁, hf₁_sum x₂, hf₁_x1, hf₁_x2]; ring
    rw [hlhs, hrhs] at hsum; exact hsum
  have hγ₁ : γ₁ ≠ 0 := by
    intro h0
    have hexu : ∃ b₁ : Fin d, u b₁ ≠ 0 := by by_contra hall; push Not at hall; exact hu_ne (funext hall)
    rcases hexu with ⟨b₁, hb₁⟩
    have h1 := hu_y_M₀ (Fin.cons b₁ (Fin.init (Fin.init s₀)))
    simp only [Fin.cons_zero, Fin.tail_cons, h0, zero_mul] at h1
    exact mul_ne_zero hb₁ hy_nz h1
  -- Finally, the `(0, 1)`-slice of `Φ₀ ∈ G_{k+2}(h)` at background `t₀` gives `(γ₁⁻¹ * y r₀) • (u ⊗ u) ∈ opKerQ h`!
  let i0 : Fin (k + 2) := ⟨0, by omega⟩
  let i1 : Fin (k + 2) := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  have h01 := ((applyTwoSiteQ_eq_zero_iff h hne01 Φ₀).mp (hΦ₀_mem i0 (by dsimp [i0]; omega)))
    (Fin.cons (s₀ 0) (Fin.cons (s₀ 0) (Fin.init (Fin.init s₀))))
  have hslice : sliceQ Φ₀ i0 i1 (Fin.cons (s₀ 0) (Fin.cons (s₀ 0) (Fin.init (Fin.init s₀)))) =
      (γ₁⁻¹ * y (Fin.init (Fin.init s₀))) • tensorVecQ u u := by
    ext ⟨a, b⟩
    simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
    have hset : setTwoQ (Fin.cons (s₀ 0) (Fin.cons (s₀ 0) (Fin.init (Fin.init s₀)))) i0 i1 a b =
        Fin.cons a (Fin.cons b (Fin.init (Fin.init s₀))) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [setTwoQ, i0]
      · intro j'
        refine Fin.cases ?_ ?_ j'
        · simp [setTwoQ, i0, i1]
        · intro j''
          have h1 : j''.succ.succ ≠ i0 := by intro e; have := congr_arg Fin.val e; simp [i0] at this
          have h2 : j''.succ.succ ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i1] at this
          simp [setTwoQ, h1, h2]
    rw [hset, hΦ₀_uM, Fin.cons_zero, Fin.tail_cons]
    have hM := hu_y_M₀ (Fin.cons b (Fin.init (Fin.init s₀)))
    simp only [Fin.cons_zero, Fin.tail_cons] at hM
    field_simp [hγ₁]; linear_combination u a * hM.symm
  rw [hslice] at h01
  have hcoeff : γ₁⁻¹ * y (Fin.init (Fin.init s₀)) ≠ 0 := mul_ne_zero (inv_ne_zero hγ₁) hy_nz
  refine ⟨u, hu_ne, ?_⟩
  have hsm := (opKerQ h).smul_mem (γ₁⁻¹ * y (Fin.init (Fin.init s₀)))⁻¹ h01
  rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm

/-- **Universal 3-Step Dimension-2 Plateau Theorem (ALL `d ≥ 1`, ALL `L ≥ 2`)**:
    If `dim G_L(h) = 2`, `dim G_{L+1}(h) = 2`, and `2 ≤ dim G_{L+2}(h)`, then `h` admits a
    globally nonzero finite-bond-dimension TI-MPS ground state and is 1D open FF for EVERY `M : ℕ`! -/
theorem dim_groundSpace_eq_two_plateau {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdimL : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 2)
    (hdimL1 : Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) = 2)
    (hdimL2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2))) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ M : ℕ, mpsState A l r M ∈ GroundSpace1DOpenQ h M) ∧
      (∀ M : ℕ, mpsState A l r M ≠ 0)) ∧
    (∀ M : ℕ, IsFF1DOpenQ h M) := by
  by_cases hinj : ∃ z : Qudit d, Function.Injective (algMulL (rowSpaceQ h) L z)
  · rcases hinj with ⟨z, hz_inj⟩
    have heq : Module.finrank ℂ (QuadAlg (rowSpaceQ h) L) = Module.finrank ℂ (QuadAlg (rowSpaceQ h) (L + 1)) := by
      simp only [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, hdimL, hdimL1]
    have hsurj : Function.Surjective (algMulL (rowSpaceQ h) L z) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hz_inj
    exact higher_twisted_assoc_plateau (by omega) h (by omega) z hsurj (by omega)
  · push Not at hinj
    obtain ⟨u, hu_ne, huu⟩ := no_inj_algMulL_dim2_imp_prodState hL h hdimL (by omega) hinj
    -- A product state `|u⟩^{⊗M}` is literally a bond-dimension-1 TI-MPS!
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
        clear hprod
        induction M with
        | zero => simp
        | succ m ih =>
          rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
          congr 1; exact ih (fun i => s i.succ)
      change (∑ i : Fin 1, l i * ∑ j : Fin 1, mpsWordProd A (List.ofFn s) i j * r j) = ∏ i : Fin M, u (s i)
      simp only [Fin.sum_univ_one, l, r, one_mul, mul_one, hprod, hlist]
    have hff_all := (prodStateQ_ff_all_geometries h ⟨u, hu_ne, huu⟩).1
    refine ⟨⟨1, A, l, r, fun M => ?_, fun M => ?_⟩, hff_all⟩
    · rw [hmps_eq M]
      intro i hi
      exact prodStateQ_satisfies_edge huu (by intro e; have := congr_arg Fin.val e; simp at this)
    · rw [hmps_eq M]; exact prodStateQ_const_ne_zero hu_ne

/-! ### Part 4: Exact Sharpness for `dim K = 1` Periodic (`= 3`) & Exact Qutrit Rank-6 Periodic Cutoff (`= 4`) -/

/-- **Exact Sharpness of `dim K = 1` (`rank = d^2 - 1`, qutrit `r = 8`) 1D Periodic Cutoff `= 3` (`∀ d ≥ 2`)**:
    `h := opOfSubspace (span {|01⟩ - |10⟩}) ⪰ 0` has rank `d^2 - 1`, is 1D periodic FF at `L = 2`,
    and is 1D periodic frustrated at `L = 3`. -/
theorem cutoff_1d_periodic_dimK_one_sharp {d : ℕ} (hd : 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d - 1 ∧
      IsFF1DPeriodicQ h 2 ∧ ¬ IsFF1DPeriodicQ h 3 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  let v : TwoQudit d := Pi.single (i0, i1) (1 : ℂ) - Pi.single (i1, i0) (1 : ℂ)
  have hv_ne : v ≠ 0 := by
    intro h0; have := congr_fun h0 (i0, i1)
    simp [v, hne01] at this
  let K : Submodule ℂ (TwoQudit d) := Submodule.span ℂ {v}
  let h : TwoQuditOp d := opOfSubspace K
  have hker : opKerQ h = K := opKerQ_opOfSubspace K
  have hdimK : Module.finrank ℂ (opKerQ h) = 1 := by
    rw [hker]; exact finrank_span_singleton hv_ne
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d - 1 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have : 1 ≤ d * d := by nlinarith
    omega
  refine ⟨h, opOfSubspace_posSemidef K, hrk, ?_, ?_⟩
  · -- Periodic FF at `L = 2` via `ψ(a, b) := v (a, b)`!
    let ψ : QState d (Fin 2) := fun s => v (s 0, s 1)
    have hψ_ne : ψ ≠ 0 := fun h0 => hv_ne (by ext ⟨a, b⟩; exact congr_fun h0 ![a, b])
    refine ⟨ψ, hψ_ne, fun i => ?_⟩
    have hne : i ≠ ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ := by
      fin_cases i <;> decide
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t; rw [hker]
    fin_cases i
    · dsimp only
      have hs : sliceQ ψ 0 ⟨(0 + 1) % 2, Nat.mod_lt _ (by decide)⟩ t = v := by
        ext ⟨a, b⟩; simp [sliceQ, ψ, setTwoQ]
      change sliceQ ψ 0 ⟨(0 + 1) % 2, Nat.mod_lt _ (by decide)⟩ t ∈ K
      rw [hs]; exact Submodule.subset_span rfl
    · dsimp only
      have hs : sliceQ ψ 1 ⟨(1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ t = -v := by
        ext ⟨a, b⟩
        simp only [sliceQ, ψ, setTwoQ, Fin.isValue, Pi.neg_apply, v, Pi.sub_apply, Pi.single_apply]
        have h01' : (0 : Fin 2) ≠ 1 := by decide
        simp only [h01', ↓reduceIte]
        by_cases h1 : (b, a) = (i0, i1)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [hne01, hne01.symm]
        · by_cases h2 : (b, a) = (i1, i0)
          · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [hne01, hne01.symm]
          · have h1' : (a, b) ≠ (i1, i0) := fun e => h1 (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)
            have h2' : (a, b) ≠ (i0, i1) := fun e => h2 (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)
            simp [h1, h2, h1', h2']
      change sliceQ ψ 1 ⟨(1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ t ∈ K
      rw [hs]; exact Submodule.neg_mem _ (Submodule.subset_span rfl)
  · -- Frustrated on periodic 3-ring: every adjacent pair has `{s i, s (i+1)} = {i0, i1}`, impossible on 3-cycle!
    rintro ⟨ψ, hψ_ne, hsat⟩
    apply hψ_ne; ext s
    have hbond : ∀ (i : Fin 3), ψ s ≠ 0 →
        (s i = i0 ∧ s ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = i1) ∨
        (s i = i1 ∧ s ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = i0) := by
      intro i hnz
      have hne : i ≠ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
      have hmem : sliceQ ψ i ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ s ∈ K := by
        rw [← hker]; exact ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat i)) s
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hval := congr_fun hc (s i, s ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩)
      simp only [sliceQ, setTwoQ_self, Pi.smul_apply, smul_eq_mul, v, Pi.sub_apply,
        Pi.single_apply] at hval
      by_contra hneither
      push Not at hneither
      have h1 : (s i, s ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) ≠ (i0, i1) :=
        fun e => hneither.1 (Prod.mk.inj e).1 (Prod.mk.inj e).2
      have h2 : (s i, s ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) ≠ (i1, i0) :=
        fun e => hneither.2 (Prod.mk.inj e).1 (Prod.mk.inj e).2
      simp [h1, h2] at hval
      exact hnz hval.symm
    by_contra hnz
    have hb0 := hbond 0 hnz
    have hb1 := hbond 1 hnz
    have hb2 := hbond 2 hnz
    have e1 : (⟨((0 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
    have e2 : (⟨((1 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
    have e0 : (⟨((2 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
    rw [e1] at hb0; rw [e2] at hb1; rw [e0] at hb2
    rcases hb0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hb1 with ⟨h1', h2⟩ | ⟨h1', h2⟩ <;>
      rcases hb2 with ⟨h2', h0'⟩ | ⟨h2', h0'⟩ <;>
      first | exact hne01 (h0.symm.trans h0') | exact hne01 (h0'.symm.trans h0) |
              exact hne01 (h1.symm.trans h1') | exact hne01 (h1'.symm.trans h1) |
              exact hne01 (h2.symm.trans h2') | exact hne01 (h2'.symm.trans h2)

/-- Helper: cyclic shift of a periodic 4-ring ground state is again a periodic 4-ring ground state. -/
private lemma shift_periodic4 {d : ℕ} {h : TwoQuditOp d} {ψ : QState d (Fin 4)}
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
    ext ⟨a, b⟩
    simp only [sliceQ]
    apply congr_arg ψ; funext k
    fin_cases i <;> fin_cases k <;> simp [j, rot, setTwoQ]
  change sliceQ (fun s => ψ (s ∘ rot)) i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ t ∈ opKerQ h
  rw [hslice]; exact hsatj

/-- Helper (Case 4 of `qutrit_rank_ge_six_1d_periodic_cutoff_upper`):
    If `dim G_3(h) = 2`, `dim G_4(h) = 1`, and `h` has a periodic 4-ring ground state `Ψ`, then
    cyclic shift invariance `T Ψ = λ Ψ` forces ALL 1-site fibers of `Ψ` into a single 2D subspace
    `S2 ≤ ℂ^3`, reducing `Ψ` to a qubit (`d = 2`) open length-4 ground state! -/
private lemma qutrit_g3_two_g4_one_per4_ff (h : TwoQuditOp 3)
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
  let TΨ : QState 3 (Fin 4) := fun s => Ψ (fun k => s ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
  have hTΨ_mem4 : TΨ ∈ GroundSpace1DOpenQ h 4 := fun i hi => by
    have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact shift_periodic4 hΨ_sat i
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
  let fib0 : (Fin 3 → Fin 3) → Qudit 3 := fun t a => Ψ (Fin.cons a t)
  let S : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fib0)
  have hdimS_le2 : Module.finrank ℂ S ≤ 2 := by
    let b3 : Module.Basis (Fin 2) ℂ (GroundSpace1DOpenQ h 3) :=
      Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h 3) hdim3
    let x0 : Qudit 3 := fun a => b3.repr ⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ_mem4 a⟩ 0
    let x1 : Qudit 3 := fun a => b3.repr ⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ_mem4 a⟩ 1
    let g2 : (Fin 2 → ℂ) →ₗ[ℂ] Qudit 3 :=
      { toFun := fun c => c 0 • x0 + c 1 • x1
        map_add' := fun c₁ c₂ => by ext a; simp; ring
        map_smul' := fun r c => by ext a; simp; ring }
    have hS_le : S ≤ LinearMap.range g2 := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      refine ⟨![(b3 0).val t, (b3 1).val t], ?_⟩
      ext a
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
  have hex_S2 : ∃ S2 : Submodule ℂ (Qudit 3), S ≤ S2 ∧ Module.finrank ℂ S2 = 2 := by
    by_cases h2 : Module.finrank ℂ S = 2
    · exact ⟨S, le_rfl, h2⟩
    · obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
      have hsum := Submodule.finrank_add_eq_of_isCompl hS'
      have hdim3' : Module.finrank ℂ (Qudit 3) = 3 := by simp
      rw [hdim3'] at hsum
      let bS' := Module.finBasis ℂ S'
      let k_add := 2 - Module.finrank ℂ S
      have hk_le : k_add ≤ Module.finrank ℂ S' := by omega
      let T : Submodule ℂ (Qudit 3) :=
        Submodule.span ℂ (Set.range fun j : Fin k_add => (bS' ⟨j.val, by omega⟩ : Qudit 3))
      have hT_le : T ≤ S' := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (bS' ⟨j.val, by omega⟩).2
      have hT_li : LinearIndependent ℂ (fun j : Fin k_add => (bS' ⟨j.val, by omega⟩ : Qudit 3)) := by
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
  have hfib_all : ∀ (a b c : Fin 3),
      (fun x => Ψ ![x, a, b, c]) ∈ S2 ∧
      (fun x => Ψ ![a, x, b, c]) ∈ S2 ∧
      (fun x => Ψ ![a, b, x, c]) ∈ S2 ∧
      (fun x => Ψ ![a, b, c, x]) ∈ S2 := by
    have hT : ∀ s0 s1 s2 s3 : Fin 3, Ψ ![s3, s0, s1, s2] = lam * Ψ ![s0, s1, s2, s3] := fun s0 s1 s2 s3 => by
      have h1 := congr_fun hTΨ_lam ![s0, s1, s2, s3]
      have hvec : (fun k : Fin 4 => ![s0, s1, s2, s3] ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩) =
          ![s3, s0, s1, s2] := by funext k; fin_cases k <;> rfl
      change Ψ (fun k : Fin 4 => ![s0, s1, s2, s3] ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩) =
        lam * Ψ ![s0, s1, s2, s3] at h1
      rwa [hvec] at h1
    intro a b c
    have h0 : (fun x => Ψ ![x, a, b, c]) ∈ S2 := by
      apply hS_le_S2
      exact Submodule.subset_span ⟨![a, b, c], rfl⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · have heq : (fun x => Ψ ![a, x, b, c]) = lam • (fun x => Ψ ![x, b, c, a]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]; exact hT x b c a
      rw [heq]; apply S2.smul_mem; apply hS_le_S2
      exact Submodule.subset_span ⟨![b, c, a], rfl⟩
    · have heq : (fun x => Ψ ![a, b, x, c]) = (lam * lam) • (fun x => Ψ ![x, c, a, b]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT b x c a; have h2 := hT x c a b
        linear_combination h1 + lam * h2
      rw [heq]; apply S2.smul_mem; apply hS_le_S2
      exact Submodule.subset_span ⟨![c, a, b], rfl⟩
    · have heq : (fun x => Ψ ![a, b, c, x]) = lam⁻¹ • (fun x => Ψ ![x, a, b, c]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT a b c x; field_simp [hlam_ne]; linear_combination h1.symm
      rw [heq]; exact S2.smul_mem lam⁻¹ h0
  let K_res : Submodule ℂ (TwoQudit 3) := opKerQ h ⊓ tensorSubspace S2 S2
  let h_res : TwoQuditOp 3 := opOfSubspace K_res
  have hker_res : opKerQ h_res = K_res := opKerQ_opOfSubspace K_res
  have hres_ff4 : IsFF1DOpenQ h_res 4 := by
    refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h_res hne]; intro t; rw [hker_res]
    refine ⟨((applyTwoSiteQ_eq_zero_iff h hne Ψ).mp (hΨ_mem4 i hi)) t, ?_⟩
    show sliceQ Ψ i ⟨i.val + 1, hi⟩ t ∈ tensorSubspace S2 S2
    rw [mem_tensorSubspace_iff_slices]
    fin_cases i
    · dsimp only
      refine ⟨fun b => ?_, fun a => ?_⟩
      · convert (hfib_all b (t 2) (t 3)).1 using 1
        ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert (hfib_all a (t 2) (t 3)).2.1 using 1
        ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    · dsimp only
      refine ⟨fun b => ?_, fun a => ?_⟩
      · convert (hfib_all (t 0) b (t 3)).2.1 using 1
        ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert (hfib_all (t 0) a (t 3)).2.2.1 using 1
        ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    · dsimp only
      refine ⟨fun b => ?_, fun a => ?_⟩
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

/-- **Exact Qutrit Rank `r ≥ 6` (`dim K ≤ 3`) 1D Periodic Cutoff Upper Bound (`= 4`)**:
    For EVERY qutrit interaction `h : TwoQuditOp 3` with `rank(h) ≥ 6` (i.e. `dim opKerQ h ≤ 3`),
    if `h` is 1D periodic frustration-free on a 4-ring (`IsFF1DPeriodicQ h 4`), then `h` is
    1D open frustration-free for EVERY length `L : ℕ`! -/
theorem qutrit_rank_ge_six_1d_periodic_cutoff_upper (h : TwoQuditOp 3)
    (hrk : 6 ≤ Module.finrank ℂ (rowSpaceQ h)) (hper4 : IsFF1DPeriodicQ h 4) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  have hdimK_le : Module.finrank ℂ (opKerQ h) ≤ 3 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h; omega
  have hopen4 : IsFF1DOpenQ h 4 := by
    rcases hper4 with ⟨ψ, hψ, hsat⟩
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact hsat i
  by_cases hle2 : Module.finrank ℂ (opKerQ h) ≤ 2
  · exact cutoff_1d_open_dimK_le_two h hle2 hopen4
  · have hdimK : Module.finrank ℂ (opKerQ h) = 3 := by omega
    have hpos3 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
      (isFF1DOpenQ_iff_finrank_pos h 3).mp (isFF1DOpenQ_mono (by decide : 3 ≤ 4) hopen4)
    have hpos4 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
      (isFF1DOpenQ_iff_finrank_pos h 4).mp hopen4
    by_cases h3eq1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h3eq1 hopen4).1
    · by_cases h3ge3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)
      · exact qutrit_dimK_three_g3_ge_three_ff h hdimK h3ge3
      · have hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2 := by omega
        by_cases h4ge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4)
        · -- Case 3: `dim K = 3, dim G_3 = 2, dim G_4 ≥ 2` WITH periodic 4-ring state `Ψ`!
          -- Either left or right `algMulL3` has no injective element (`no_inj_algMulL_dim2_imp_prodState`),
          -- OR both give dim-2 subspaces `K', K'' ≤ K`, and EVERY bond of `Ψ ∈ G_4^{per}` lies in `K' ∩ K''`!
          have hleft_sub : ∀ (h' : TwoQuditOp 3),
              Module.finrank ℂ (opKerQ h') = 3 →
              Module.finrank ℂ (GroundSpace1DOpenQ h' 3) = 2 →
              (∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h') 3 z)) →
              ∃ K' : Submodule ℂ (TwoQudit 3), K' ≤ opKerQ h' ∧ Module.finrank ℂ K' = 2 ∧
                ∀ Φ ∈ GroundSpace1DOpenQ h' 3, ∀ t : Fin 3 → Fin 3,
                  sliceQ Φ 0 ⟨1, by decide⟩ t ∈ K' := by
            intro h' hK' h3' ⟨z, hz_inj⟩
            let R' := rowSpaceQ h'
            have hdimA2 : Module.finrank ℂ (QuadAlg R' 2) = 3 := by
              rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
              exact hK'
            have hdimA3 : Module.finrank ℂ (QuadAlg R' (2 + 1)) = 2 := by
              rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact h3'
            have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (algMulL R' 2 z)) := by
              have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL R' 2 z)
              have hle : Module.finrank ℂ (LinearMap.range (algMulL R' 2 z)) ≤ 2 :=
                (Submodule.finrank_le _).trans hdimA3.le
              omega
            have hker_ne : LinearMap.ker (algMulL R' 2 z) ≠ ⊥ := by
              intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
            obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
            have hu_right : ∀ y : Qudit 3, algMulR R' 2 y u = 0 := by
              intro y; apply hz_inj
              rw [map_zero, algMul_assoc_deg (by decide) R' z y u]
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
            have hdim_kerV : Module.finrank ℂ (LinearMap.ker evalV) = 2 := by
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
              rw [dotProduct, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type]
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
          by_cases hL_inj : ∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h) 3 z)
          · obtain ⟨K', hK'_le, hK'_dim, hK'_slices⟩ := hleft_sub h hdimK hdim3 hL_inj
            have hrev_dimK : Module.finrank ℂ (opKerQ (revOp h)) = 3 := by
              let eSwapK : opKerQ h ≃ₗ[ℂ] opKerQ (revOp h) :=
                { toFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mpr M.2⟩
                  invFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mp M.2⟩
                  left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl,
                  map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              rw [← eSwapK.finrank_eq, hdimK]
            have hrev_dimG : ∀ n : ℕ, Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) =
                Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
              intro n
              let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
                { toFun := fun ψ => ⟨fun s => ψ.val (fun k => s (Fin.rev k)), fun i hi => by
                    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                    rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t; rw [mem_opKerQ_revOp_iff]
                    let j : Fin n := ⟨n - 2 - i.val, by omega⟩
                    have hj : j.val + 1 < n := by dsimp [j]; omega
                    have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                    have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ.val).mp (ψ.2 j hj)) (fun k => t (Fin.rev k))
                    have hslice : (fun p : Fin 3 × Fin 3 =>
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
                        (fun p : Fin 3 × Fin 3 => sliceQ φ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) (p.2, p.1)) := by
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
            have hrev_dim3 : Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) = 2 := by
              rw [hrev_dimG 3, hdim3]
            have hrev_dim4 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 4) := by
              rw [hrev_dimG 4]; exact h4ge2
            by_cases hR_inj : ∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ (revOp h)) 3 z)
            · obtain ⟨K''_rev, hK''_rev_le, hK''_rev_dim, hK''_rev_slices⟩ :=
                hleft_sub (revOp h) hrev_dimK hrev_dim3 hR_inj
              let swapMap : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
                { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl,
                  map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              let K'' : Submodule ℂ (TwoQudit 3) := K''_rev.map swapMap.toLinearMap
              have hK''_dim : Module.finrank ℂ K'' = 2 := by
                rw [LinearEquiv.finrank_map_eq, hK''_rev_dim]
              have hK''_slices : ∀ Φ ∈ GroundSpace1DOpenQ h 3, ∀ t : Fin 3 → Fin 3,
                  sliceQ Φ 1 ⟨2, by decide⟩ t ∈ K'' := by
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
                refine ⟨sliceQ Φrev 0 ⟨1, by decide⟩ (fun k => t (Fin.rev k)),
                  hK''_rev_slices Φrev hΦrev _, ?_⟩
                ext ⟨a, b⟩
                simp only [swapMap, LinearMap.coe_mk, AddHom.coe_mk, sliceQ, Φrev]
                congr 1; funext k; fin_cases k <;> simp [setTwoQ]
              by_cases hKK : K' = K''
              · let h' := opOfSubspace K'
                have hker' : opKerQ h' = K' := opKerQ_opOfSubspace K'
                have hG3_le : GroundSpace1DOpenQ h 3 ≤ GroundSpace1DOpenQ h' 3 := by
                  intro Φ hΦ i hi
                  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                  rw [applyTwoSiteQ_eq_zero_iff h' hne]; intro t; rw [hker']
                  fin_cases i
                  · exact hK'_slices Φ hΦ t
                  · rw [hKK]; exact hK''_slices Φ hΦ t
                  · simp at hi
                have hdim3' : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3) := by
                  rw [← hdim3]; exact Submodule.finrank_mono hG3_le
                have hff' := dimK_eq_two_g3_ge_two_ff h' (by rw [hker', hK'_dim]) hdim3'
                intro L; exact isFF1DOpenQ_of_opKerQ_le (by rw [hker']; exact hK'_le) (hff' L)
              · -- `K' ≠ K''`: `dim (K' ⊓ K'') ≤ 1`, and EVERY bond of our periodic 4-ring state `Ψ`
                -- sits inside BOTH a 3-site window starting at it (so slice ∈ K') AND ending at it (so slice ∈ K'')!
                let Kmid : Submodule ℂ (TwoQudit 3) := K' ⊓ K''
                have hmid_le1 : Module.finrank ℂ Kmid ≤ 1 := by
                  by_contra hgt; push Not at hgt
                  have hle2' : Module.finrank ℂ Kmid ≤ 2 :=
                    (Submodule.finrank_mono (inf_le_left : Kmid ≤ K')).trans hK'_dim.le
                  have heq1 : Kmid = K' :=
                    Submodule.eq_of_le_of_finrank_le (inf_le_left : Kmid ≤ K') (by omega)
                  have heq2 : Kmid = K'' :=
                    Submodule.eq_of_le_of_finrank_le (inf_le_right : Kmid ≤ K'') (by omega)
                  exact hKK (heq1.symm.trans heq2)
                let hmid := opOfSubspace Kmid
                have hker_mid : opKerQ hmid = Kmid := opKerQ_opOfSubspace Kmid
                rcases hper4 with ⟨Ψ, hΨ_ne, hΨ_sat⟩
                let rotΨ (φ : QState 3 (Fin 4)) : QState 3 (Fin 4) :=
                  fun s => φ (fun k => s ⟨(k.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
                have hΨ_rot1 := shift_periodic4 hΨ_sat
                have hΨ_rot2 := shift_periodic4 hΨ_rot1
                have hΨ_rot3 := shift_periodic4 hΨ_rot2
                have hrot_open3 : ∀ (φ : QState 3 (Fin 4)),
                    (∀ i : Fin 4, applyTwoSiteQ h i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ φ = 0) →
                    ∀ c : Fin 3, (fun u : Fin 3 → Fin 3 => φ ![u 0, u 1, u 2, c]) ∈ GroundSpace1DOpenQ h 3 := by
                  intro φ hφ c
                  have h4 : φ ∈ GroundSpace1DOpenQ h 4 := fun i hi => by
                    have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
                      Fin.ext (Nat.mod_eq_of_lt hi)
                    rw [← hmod]; exact hφ i
                  convert snoc_mem_groundSpace1DOpenQ h4 c using 1
                  ext u; congr 1; funext i; fin_cases i <;> rfl
                have hmid_ff4 : IsFF1DOpenQ hmid 4 := by
                  refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
                  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                  rw [applyTwoSiteQ_eq_zero_iff hmid hne]; intro t; rw [hker_mid]
                  fin_cases i
                  · dsimp only
                    constructor
                    · have h1 := hK'_slices _ (hrot_open3 Ψ hΨ_sat (t 3)) ![t 0, t 1, t 2]
                      have heq : sliceQ Ψ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t =
                          sliceQ (fun u => Ψ ![u 0, u 1, u 2, t 3]) 0 ⟨1, by decide⟩ ![t 0, t 1, t 2] := by
                        ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
                      change sliceQ Ψ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t ∈ K'
                      rw [heq]; exact h1
                    · have h2 := hK''_slices _ (hrot_open3 (rotΨ (rotΨ (rotΨ Ψ))) hΨ_rot3 (t 2)) ![t 3, t 0, t 1]
                      have heq : sliceQ Ψ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t =
                          sliceQ (fun u => rotΨ (rotΨ (rotΨ Ψ)) ![u 0, u 1, u 2, t 2]) 1 ⟨2, by decide⟩ ![t 3, t 0, t 1] := by
                        ext ⟨a, b⟩; simp only [sliceQ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
                      change sliceQ Ψ 0 ⟨(0 : Fin 4).val + 1, hi⟩ t ∈ K''
                      rw [heq]; exact h2
                  · dsimp only
                    constructor
                    · have h1 := hK'_slices _ (hrot_open3 (rotΨ Ψ) hΨ_rot1 (t 0)) ![t 1, t 2, t 3]
                      have heq : sliceQ Ψ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t =
                          sliceQ (fun u => rotΨ Ψ ![u 0, u 1, u 2, t 0]) 0 ⟨1, by decide⟩ ![t 1, t 2, t 3] := by
                        ext ⟨a, b⟩; simp only [sliceQ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
                      change sliceQ Ψ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t ∈ K'
                      rw [heq]; exact h1
                    · have h2 := hK''_slices _ (hrot_open3 Ψ hΨ_sat (t 3)) ![t 0, t 1, t 2]
                      have heq : sliceQ Ψ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t =
                          sliceQ (fun u => Ψ ![u 0, u 1, u 2, t 3]) 1 ⟨2, by decide⟩ ![t 0, t 1, t 2] := by
                        ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
                      change sliceQ Ψ 1 ⟨(1 : Fin 4).val + 1, hi⟩ t ∈ K''
                      rw [heq]; exact h2
                  · dsimp only
                    constructor
                    · have h1 := hK'_slices _ (hrot_open3 (rotΨ (rotΨ Ψ)) hΨ_rot2 (t 1)) ![t 2, t 3, t 0]
                      have heq : sliceQ Ψ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t =
                          sliceQ (fun u => rotΨ (rotΨ Ψ) ![u 0, u 1, u 2, t 1]) 0 ⟨1, by decide⟩ ![t 2, t 3, t 0] := by
                        ext ⟨a, b⟩; simp only [sliceQ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
                      change sliceQ Ψ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t ∈ K'
                      rw [heq]; exact h1
                    · have h2 := hK''_slices _ (hrot_open3 (rotΨ Ψ) hΨ_rot1 (t 0)) ![t 1, t 2, t 3]
                      have heq : sliceQ Ψ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t =
                          sliceQ (fun u => rotΨ Ψ ![u 0, u 1, u 2, t 0]) 1 ⟨2, by decide⟩ ![t 1, t 2, t 3] := by
                        ext ⟨a, b⟩; simp only [sliceQ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
                      change sliceQ Ψ 2 ⟨(2 : Fin 4).val + 1, hi⟩ t ∈ K''
                      rw [heq]; exact h2
                  · simp at hi
                have hmid_ff3 : IsFF1DOpenQ hmid 3 := isFF1DOpenQ_mono (by decide) hmid_ff4
                have hff_mid := (cutoff_1d_open_dimK_le_one hmid (by rw [hker_mid]; exact hmid_le1) hmid_ff3).1
                intro L
                exact isFF1DOpenQ_of_opKerQ_le (by rw [hker_mid]; exact inf_le_left.trans hK'_le) (hff_mid L)
            · push Not at hR_inj
              obtain ⟨u, hu_ne, huu⟩ := no_inj_algMulL_dim2_imp_prodState (by decide) (revOp h) hrev_dim3 hrev_dim4 hR_inj
              have huu' : tensorVecQ u u ∈ opKerQ h := by
                have hsw := (mem_opKerQ_revOp_iff h (tensorVecQ u u)).mp huu
                convert hsw using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
              exact (prodStateQ_ff_all_geometries h ⟨u, hu_ne, huu'⟩).1
          · push Not at hL_inj
            obtain ⟨u, hu_ne, huu⟩ := no_inj_algMulL_dim2_imp_prodState (by decide) h hdim3 h4ge2 hL_inj
            exact (prodStateQ_ff_all_geometries h ⟨u, hu_ne, huu⟩).1
        · exact qutrit_g3_two_g4_one_per4_ff h hdim3 (by omega) hper4

/-- **Complete Exact Qutrit Rank-6 (`dim K ≤ 3`) 1D Periodic Cutoff (`= 4`)**:
    1. Upper bound: for EVERY qutrit `h` with `rank(h) ≥ 6`, `IsFF1DPeriodicQ h 4 → ∀ L, IsFF1DOpenQ h L`.
    2. Sharpness: `hQutritAntiSym ⪰ 0` has rank `6`, is 1D periodic FF at `L = 2` and `L = 3`,
       and is 1D open (and periodic) frustrated at `L = 4`. -/
theorem qutrit_rank_six_1d_periodic_cutoff_exact :
    (∀ h : TwoQuditOp 3, 6 ≤ Module.finrank ℂ (rowSpaceQ h) →
      IsFF1DPeriodicQ h 4 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 6 ∧
      IsFF1DPeriodicQ h 2 ∧ IsFF1DPeriodicQ h 3 ∧ ¬ IsFF1DPeriodicQ h 4) := by
  refine ⟨qutrit_rank_ge_six_1d_periodic_cutoff_upper, ?_⟩
  obtain ⟨h, hpsd, hrk, hall, h4⟩ := qutrit_rank_six_1d_periodic_lower_4
  exact ⟨h, hpsd, hrk, hall 2 (by decide) (by decide), hall 3 (by decide) (by decide), h4⟩

end PU2
