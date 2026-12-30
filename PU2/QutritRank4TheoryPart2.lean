module

public import PU2.QutritRank4Theory
public import PU2.QutritRank5Branch4
public import PU2.ReflectionAndSegre

@[expose] public section


/-!
# PU2.QutritRank4TheoryPart2: Exact `ω`-Koszul Counterexample, `g_3 ≥ 8` Bipartite Universality,
`K2 = ⊥` (`g_4^! = 4`) Complete Trichotomy & General Qutrit Rank-4 Cutoff Reduction

Establishes the Wave-5 Track-B breakthroughs for general (non-reflection-symmetric) qutrit
(`d = 3`) interactions at the Segre boundary `r = 4` (`dim K = 5`) (zero `sorry`, zero
`native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Part 1 (P2-A) — Exact `ω`-Koszul Counterexample `hOmegaKoszul`**:
   - Explicit PSD interaction `hOmegaKoszul` built from 4 pure `{0, 1}` rank-1 projectors with
     `dim K = 5` (`rank = 4`) and `dim G_3(h) = 7` (`dim G_3(h^!) = 4`).
   - Exact Segre correspondence `Γ₂(K)` is a single pure 6-cycle of all `C(4,2) = 6` Segre points:
     a period-`k` (`k ≥ 1`) nonzero product ground state exists **if and only if `6 ∣ k`**!
     In particular, `hOmegaKoszul` has **ZERO** period-1, 2, 3, 4, or 5 product ground states,
     refuting period-2 (and period `≤ 5`) product-state universality at `(d = 3, r = 4, g_3 = 7)`.
   - Yet an explicit bond-dim-2 `ω = e^{2πi/3}` translation-invariant MPS certifies
     `∀ L, IsFF1DOpenQ hOmegaKoszul L` AND `∀ L ≥ 2, IsFF1DPeriodicQ hOmegaKoszul L` —
     demonstrating genuine entangled 1D periodic ground states at `L = 2, 3, 4, 5` where no
     periodic product state exists!

2. **Part 2 (P2-B) — Unconditional `g_3 ≥ 8` Bipartite Universality & One-Singular `g_3 = 7` Theorem**:
   - `LeftSing3` / `RightSing3` one-sided contraction singularity predicates on `h^! = koszulDualOp h`.
   - `qutrit_dimK_five_g3_ge_seven_oneSing_period2`: Whenever `dim K = 5`, `7 ≤ dim G_3(h)`, and
     `LeftSing3 (koszulDualOp h) ∨ RightSing3 (koszulDualOp h)`, `h` admits a period-2 product
     state `u ⊗ v, v ⊗ u ∈ opKerQ h` (`u, v ≠ 0`).
   - `qutrit_dimK_five_g3_ge_eight_period2` & `qutrit_dimK_five_g3_ge_eight_bipartite_ff`:
     UNCONDITIONAL universality for EVERY general qutrit `dim K = 5, g_3 ≥ 8` interaction:
     period-2 checkerboard product ground states across ALL 1D open chains, ALL even 1D periodic
     rings, ALL 2D open squares, and ALL even 2D periodic tori!

3. **Part 3 (P2-C) — Complete `K2 = ⊥` (`dim G_4(h^!) = 4`) `M_4(ℂ)` Trichotomy**:
   - `mat4_dim3_vv_le4_trichotomy` & `qutrit_dimK_five_g3_seven_koszul_g4_four_1d_open_ff`.

4. **Part 4 (P2-D & P2-E) — Both-Bijective Low-Slice Closure & Combined Cutoff Reduction**:
   - `qutrit_dimK_five_g3_seven_bothBij_minrc_le_one_period2` & `qutrit_rank_four_cutoff_reduction`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 0: Shared Local-Basis, Reversal, Duality & Polynomial Helpers -/

section SharedHelpersP2

lemma range_vec2_p2 {α : Type*} (a b : α) : ({a, b} : Set α) = Set.range ![a, b] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma range_vec3_p2 {α : Type*} (a b c : α) :
    ({a, b, c} : Set α) = Set.range ![a, b, c] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma range_vec4_p2 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = Set.range ![a, b, c, d] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma poly_coeff_one_mul_p2 (p q : Polynomial ℂ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private lemma poly_X_sq_coeff_zero_one_p2 :
    (Polynomial.X ^ 2 : Polynomial ℂ).coeff 0 = 0 ∧ (Polynomial.X ^ 2 : Polynomial ℂ).coeff 1 = 0 := by
  rw [pow_two]; simp [Polynomial.mul_coeff_zero]

/-- `localBasisE2 E` acts on pure tensors as `(E ⊗ E)(u ⊗ v) = (E u) ⊗ (E v)`. -/
lemma localBasisE2_mulVec_tensorVecQ (E : Matrix (Fin 3) (Fin 3) ℂ) (u v : Qudit 3) :
    localBasisE2 E *ᵥ tensorVecQ u v = tensorVecQ (E *ᵥ u) (E *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply, tensorVecQ,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-- Adjoint identity `(localBasisE2 E *ᵥ R) ⬝ᵥ M = R ⬝ᵥ (localBasisE2 Eᵀ *ᵥ M)`. -/
lemma dotProduct_localBasisE2_mulVec (E : Matrix (Fin 3) (Fin 3) ℂ) (R M : TwoQudit 3) :
    (localBasisE2 E *ᵥ R) ⬝ᵥ M = R ⬝ᵥ (localBasisE2 Eᵀ *ᵥ M) := by
  simp only [dotProduct, Matrix.mulVec, localBasisE2, Matrix.of_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-- `localBasisE2 (A * B) = localBasisE2 A * localBasisE2 B`. -/
lemma localBasisE2_mul_p2 (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    localBasisE2 A * localBasisE2 B = localBasisE2 (A * B) := by
  ext ⟨a, b⟩ ⟨i, j⟩
  simp only [Matrix.mul_apply, localBasisE2, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

lemma localBasisE2_one_p2 : localBasisE2 (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨i, j⟩
  simp only [localBasisE2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [h1, h2]

lemma localBasisE2_mul_inv_p2 (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) :
    localBasisE2 E * localBasisE2 E⁻¹ = 1 := by
  rw [localBasisE2_mul_p2, Matrix.mul_nonsing_inv _ hE, localBasisE2_one_p2]

/-- Pure tensor membership under local basis change `localBasisOp3 h E`. -/
lemma tensorVecQ_mem_opKerQ_localBasisOp3_iff (h : TwoQuditOp 3)
    (E : Matrix (Fin 3) (Fin 3) ℂ) (u v : Qudit 3) :
    tensorVecQ u v ∈ opKerQ (localBasisOp3 h E) ↔ tensorVecQ (E *ᵥ u) (E *ᵥ v) ∈ opKerQ h := by
  rw [mem_opKerQ_localBasisOp3_iff, localBasisE2_mulVec_tensorVecQ]

/-- Dual pairing pullback: if `u ⊗ v` annihilates `R' = opKerQ (localBasisOp3 (koszulDualOp h) E)`,
    then `(Eᵀ⁻¹ *ᵥ u) ⊗ (Eᵀ⁻¹ *ᵥ v) ∈ opKerQ h`! -/
lemma tensorVecQ_mem_opKerQ_of_dual_localBasis (h : TwoQuditOp 3)
    (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) (u v : Qudit 3)
    (horth : ∀ R' ∈ opKerQ (localBasisOp3 (koszulDualOp h) E), R' ⬝ᵥ tensorVecQ u v = 0) :
    tensorVecQ (Eᵀ⁻¹ *ᵥ u) (Eᵀ⁻¹ *ᵥ v) ∈ opKerQ h := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro R hR
  have hET : IsUnit Eᵀ.det := by simpa [Matrix.det_transpose] using hE
  let R' : TwoQudit 3 := localBasisE2 E⁻¹ *ᵥ R
  have hR'_mem : R' ∈ opKerQ (localBasisOp3 (koszulDualOp h) E) := by
    rw [mem_opKerQ_localBasisOp3_iff, opKerQ_koszulDualOp]
    dsimp only [R']
    rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec]
    exact hR
  have hEq : R ⬝ᵥ tensorVecQ (Eᵀ⁻¹ *ᵥ u) (Eᵀ⁻¹ *ᵥ v) = R' ⬝ᵥ tensorVecQ u v := by
    have hR_eq : R = localBasisE2 E *ᵥ R' := by
      dsimp only [R']
      rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec]
    conv_lhs => rw [hR_eq]
    rw [dotProduct_localBasisE2_mulVec, localBasisE2_mulVec_tensorVecQ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hET, Matrix.one_mulVec]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hET, Matrix.one_mulVec]
  rw [hEq]
  exact horth R' hR'_mem

/-- Pull back a period-2 pair `(u, v)` annihilating `opKerQ (localBasisOp3 (koszulDualOp h) E)`
    to a period-2 pair for `h`. -/
lemma period2_of_dual_localBasis (h : TwoQuditOp 3)
    (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) (u v : Qudit 3)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ∀ R' ∈ opKerQ (localBasisOp3 (koszulDualOp h) E), R' ⬝ᵥ tensorVecQ u v = 0)
    (hvu : ∀ R' ∈ opKerQ (localBasisOp3 (koszulDualOp h) E), R' ⬝ᵥ tensorVecQ v u = 0) :
    ∃ u' v' : Qudit 3, u' ≠ 0 ∧ v' ≠ 0 ∧
      tensorVecQ u' v' ∈ opKerQ h ∧ tensorVecQ v' u' ∈ opKerQ h := by
  have hET : IsUnit Eᵀ.det := by simpa [Matrix.det_transpose] using hE
  have hinj : ∀ x : Qudit 3, Eᵀ⁻¹ *ᵥ x = 0 → x = 0 := fun x hx => by
    have h1 := congr_arg (Eᵀ *ᵥ ·) hx
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hET, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  exact ⟨Eᵀ⁻¹ *ᵥ u, Eᵀ⁻¹ *ᵥ v, fun h0 => hu (hinj u h0), fun h0 => hv (hinj v h0),
    tensorVecQ_mem_opKerQ_of_dual_localBasis h E hE u v huv,
    tensorVecQ_mem_opKerQ_of_dual_localBasis h E hE v u hvu⟩

/-- Rewriting `sum` over `Fin L → Fin 3` by splitting off two distinct coordinates `i ≠ j`. -/
private lemma sum_split_two_p2 {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (f : (Fin L → Fin 3) → ℂ) :
    (∑ t : Fin L → Fin 3, f t) =
      ∑ bg : { k : Fin L // k ≠ i ∧ k ≠ j } → Fin 3,
        ∑ p : Fin 3 × Fin 3,
          f (fun k => if h1 : k = i then p.1 else if h2 : k = j then p.2 else bg ⟨k, h1, h2⟩) := by
  let e : (Fin L → Fin 3) ≃ ({ k : Fin L // k ≠ i ∧ k ≠ j } → Fin 3) × (Fin 3 × Fin 3) :=
    { toFun := fun t => (fun k => t k.val, (t i, t j))
      invFun := fun q k => if h1 : k = i then q.2.1 else if h2 : k = j then q.2.2 else q.1 ⟨k, h1, h2⟩
      left_inv := fun t => by
        funext k; dsimp only; split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl
      right_inv := fun q => by
        refine Prod.ext (funext fun k => by simp [k.2.1, k.2.2]) (Prod.ext (by simp) (by simp [hij.symm])) }
  symm
  exact (Fintype.sum_prod_type _).symm.trans (Fintype.sum_equiv e.symm _ _ (fun _ => rfl))

/-- Lift `E^{⊗ L}` on `QState 3 (Fin L)`. -/
private noncomputable def localBasisLiftP2 (E : Matrix (Fin 3) (Fin 3) ℂ) (L : ℕ) :
    QState 3 (Fin L) →ₗ[ℂ] QState 3 (Fin L) where
  toFun φ s := ∑ t : Fin L → Fin 3, (∏ k : Fin L, E (s k) (t k)) * φ t
  map_add' φ₁ φ₂ := by ext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' α φ := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

private lemma localBasisLiftP2_comp (A B : Matrix (Fin 3) (Fin 3) ℂ) (L : ℕ) (φ : QState 3 (Fin L)) :
    localBasisLiftP2 A L (localBasisLiftP2 B L φ) = localBasisLiftP2 (A * B) L φ := by
  ext s
  simp only [localBasisLiftP2, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ t : Fin L → Fin 3, (∏ k : Fin L, A (s k) (t k)) * ((∏ k : Fin L, B (t k) (u k)) * φ u)
      = (∑ t : Fin L → Fin 3, ∏ k : Fin L, (A (s k) (t k) * B (t k) (u k))) * φ u := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc, Finset.prod_mul_distrib]
    _ = (∏ k : Fin L, ∑ m : Fin 3, A (s k) m * B m (u k)) * φ u := by
        congr 1; exact (Fintype.prod_sum (fun k m => A (s k) m * B m (u k))).symm
    _ = (∏ k : Fin L, (A * B) (s k) (u k)) * φ u := rfl

private lemma localBasisLiftP2_one (L : ℕ) (φ : QState 3 (Fin L)) :
    localBasisLiftP2 1 L φ = φ := by
  ext s; simp only [localBasisLiftP2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    have hex : ∃ k : Fin L, s k ≠ t k := by
      by_contra hall; push Not at hall; exact hts (funext fun k => (hall k).symm)
    rcases hex with ⟨k, hk⟩
    have hprod : (∏ j : Fin L, (1 : Matrix (Fin 3) (Fin 3) ℂ) (s j) (t j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [hprod, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma localBasisLiftP2_applyTwoSite_zero (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ)
    {L : ℕ} {i j : Fin L} (hij : i ≠ j) (φ : QState 3 (Fin L))
    (hφ : applyTwoSiteQ (localBasisOp3 h E) i j φ = 0) :
    applyTwoSiteQ h i j (localBasisLiftP2 E L φ) = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h hij]; intro s
  have hsat := (applyTwoSiteQ_eq_zero_iff (localBasisOp3 h E) hij φ).mp hφ
  let extendBg (bg : { k : Fin L // k ≠ i ∧ k ≠ j } → Fin 3) : Fin L → Fin 3 :=
    fun k => if h1 : k = i then 0 else if h2 : k = j then 0 else bg ⟨k, h1, h2⟩
  have hslice : sliceQ (localBasisLiftP2 E L φ) i j s =
      ∑ bg : { k : Fin L // k ≠ i ∧ k ≠ j } → Fin 3,
        (∏ k : { k : Fin L // k ≠ i ∧ k ≠ j }, E (s k.val) (bg k)) •
          (localBasisE2 E *ᵥ sliceQ φ i j (extendBg bg)) := by
    ext ⟨a, b⟩
    simp only [sliceQ, localBasisLiftP2, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply]
    rw [sum_split_two_p2 hij]
    refine Finset.sum_congr rfl fun bg _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => ?_
    let t' : Fin L → Fin 3 := fun k =>
      if h1 : k = i then p1 else if h2 : k = j then p2 else bg ⟨k, h1, h2⟩
    have ht'_eq : t' = setTwoQ (extendBg bg) i j p1 p2 := by
      funext k; simp only [t', setTwoQ, extendBg]; split_ifs <;> rfl
    have hprod_split :
        (∏ k : Fin L, E (setTwoQ s i j a b k) (t' k)) =
          (∏ k : { k : Fin L // k ≠ i ∧ k ≠ j }, E (s k.val) (bg k)) * (E a p1 * E b p2) := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset (Fin L)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hti : E (setTwoQ s i j a b i) (t' i) = E a p1 := by simp [t', setTwoQ]
      have htj : E (setTwoQ s i j a b j) (t' j) = E b p2 := by simp [t', setTwoQ, hij.symm]
      rw [hti, htj]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, E (setTwoQ s i j a b k) (t' k)) =
          ∏ k : { k : Fin L // k ≠ i ∧ k ≠ j }, E (s k.val) (bg k) := by
        symm
        refine Finset.prod_bij (fun k _ => k.val)
          (fun k _ => Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ he => Subtype.ext he)
          (fun k hk => ⟨⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩,
            Finset.mem_univ _, rfl⟩)
          (fun k _ => by simp [setTwoQ, t', k.2.1, k.2.2])
      rw [hrest]; ring
    dsimp only
    change (∏ k : Fin L, E (setTwoQ s i j a b k) (t' k)) * φ t' =
      (∏ k : { k : Fin L // k ≠ i ∧ k ≠ j }, E (s k.val) (bg k)) *
        (E a p1 * E b p2 * φ (setTwoQ (extendBg bg) i j p1 p2))
    rw [hprod_split, ht'_eq]; ring
  rw [hslice]
  exact Submodule.sum_mem _ fun bg _ =>
    (opKerQ h).smul_mem _ ((mem_opKerQ_localBasisOp3_iff h E _).mp (hsat (extendBg bg)))

/-- 1D periodic frustration-freeness is invariant under invertible local basis change `localBasisOp3`
    for all `L ≥ 2`. -/
lemma isFF1DPeriodicQ_localBasisOp3_iff (h : TwoQuditOp 3)
    (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) (L : ℕ) (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (localBasisOp3 h E) L ↔ IsFF1DPeriodicQ h L := by
  have hne_mod : ∀ i : Fin L, i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := fun i e => by
    have hv := congr_arg Fin.val e; dsimp at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  constructor
  · rintro ⟨φ, hφ_ne, hφ_sat⟩
    refine ⟨localBasisLiftP2 E L φ, fun h0 => hφ_ne ?_, fun i =>
      localBasisLiftP2_applyTwoSite_zero h E (hne_mod i) φ (hφ_sat i)⟩
    have h1 := congr_arg (localBasisLiftP2 E⁻¹ L) h0
    rw [localBasisLiftP2_comp, Matrix.nonsing_inv_mul _ hE, localBasisLiftP2_one, map_zero] at h1
    exact h1
  · rintro ⟨ψ, hψ_ne, hψ_sat⟩
    have hker_eq : opKerQ (localBasisOp3 (localBasisOp3 h E) E⁻¹) = opKerQ h := by
      ext M
      rw [mem_opKerQ_localBasisOp3_iff, mem_opKerQ_localBasisOp3_iff,
        Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec]
    have hψ_sat' : ∀ i : Fin L,
        applyTwoSiteQ (localBasisOp3 (localBasisOp3 h E) E⁻¹) i ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ψ = 0 := by
      intro i
      rw [applyTwoSiteQ_eq_zero_iff _ (hne_mod i), hker_eq]
      exact (applyTwoSiteQ_eq_zero_iff h (hne_mod i) ψ).mp (hψ_sat i)
    refine ⟨localBasisLiftP2 E⁻¹ L ψ, fun h0 => hψ_ne ?_, fun i =>
      localBasisLiftP2_applyTwoSite_zero (localBasisOp3 h E) E⁻¹ (hne_mod i) ψ (hψ_sat' i)⟩
    have h1 := congr_arg (localBasisLiftP2 E L) h0
    rw [localBasisLiftP2_comp, Matrix.mul_nonsing_inv _ hE, localBasisLiftP2_one, map_zero] at h1
    exact h1

/-- Two interactions with identical `opKerQ` have identical 1D open and 1D periodic FF. -/
lemma isFF1DOpenQ_of_opKerQ_eq {d : ℕ} {h₁ h₂ : TwoQuditOp d}
    (hker : opKerQ h₁ = opKerQ h₂) (L : ℕ) :
    IsFF1DOpenQ h₁ L ↔ IsFF1DOpenQ h₂ L := by
  constructor <;> rintro ⟨ψ, hne, hsat⟩ <;> refine ⟨ψ, hne, fun i hi => ?_⟩ <;>
    have hne_i : i ≠ ⟨i.val + 1, hi⟩ := (fun e => by have := congr_arg Fin.val e; simp at this)
  · rw [applyTwoSiteQ_eq_zero_iff h₂ hne_i, ← hker]
    exact (applyTwoSiteQ_eq_zero_iff h₁ hne_i ψ).mp (hsat i hi)
  · rw [applyTwoSiteQ_eq_zero_iff h₁ hne_i, hker]
    exact (applyTwoSiteQ_eq_zero_iff h₂ hne_i ψ).mp (hsat i hi)

lemma isFF1DPeriodicQ_of_opKerQ_eq {d : ℕ} {h₁ h₂ : TwoQuditOp d}
    (hker : opKerQ h₁ = opKerQ h₂) {L : ℕ} (hL : 2 ≤ L) :
    IsFF1DPeriodicQ h₁ L ↔ IsFF1DPeriodicQ h₂ L := by
  have hne_mod : ∀ i : Fin L, i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := fun i e => by
    have hv := congr_arg Fin.val e; dsimp at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  constructor <;> rintro ⟨ψ, hne, hsat⟩ <;> refine ⟨ψ, hne, fun i => ?_⟩
  · rw [applyTwoSiteQ_eq_zero_iff h₂ (hne_mod i), ← hker]
    exact (applyTwoSiteQ_eq_zero_iff h₁ (hne_mod i) ψ).mp (hsat i)
  · rw [applyTwoSiteQ_eq_zero_iff h₁ (hne_mod i), hker]
    exact (applyTwoSiteQ_eq_zero_iff h₂ (hne_mod i) ψ).mp (hsat i)

/-- Reversing an operator transposes `rowSpaceQ`, so `opKerQ (koszulDualOp (revOp h)) = opKerQ (revOp (koszulDualOp h))`. -/
lemma opKerQ_koszulDualOp_revOp (h : TwoQuditOp 3) :
    opKerQ (koszulDualOp (revOp h)) = opKerQ (revOp (koszulDualOp h)) := by
  have hrev_ker : ∀ (g : TwoQuditOp 3) (M : TwoQudit 3),
      M ∈ opKerQ (revOp g) ↔ (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) ∈ opKerQ g := fun g M => by
    simp only [opKerQ, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h0; ext ⟨a, b⟩
      have h1 := congr_fun h0 (b, a)
      simp only [Matrix.mulVec, dotProduct, revOp, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type] at h1 ⊢
      rw [Finset.sum_comm]; exact h1
    · intro h0; ext ⟨a, b⟩
      have h1 := congr_fun h0 (b, a)
      simp only [Matrix.mulVec, dotProduct, revOp, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type] at h1 ⊢
      rw [Finset.sum_comm]; exact h1
  -- Show both subspaces have the same orthogonal complement (hence equal by finite dimension)!
  let swapT : TwoQudit 3 →ₗ[ℂ] TwoQudit 3 :=
    { toFun := fun M p => M (p.2, p.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hle : opKerQ (revOp (koszulDualOp h)) ≤ opKerQ (koszulDualOp (revOp h)) := by
    intro R hR
    rw [opKerQ_koszulDualOp]
    rw [hrev_ker, opKerQ_koszulDualOp] at hR
    -- `R ∈ rowSpaceQ (revOp h)` since `swapT R ∈ rowSpaceQ h`!
    -- Wait: check `rowSpaceQ (revOp h)` directly from `mem_opKerQ_iff_forall_rowSpaceQ`?
    -- Actually `M ∈ rowSpaceQ h ↔ M ∈ range hᵀ`! Even cleaner: use `rowSpaceQ` definition directly!
    rw [rowSpaceQ, LinearMap.mem_range] at hR ⊢
    rcases hR with ⟨v, hv⟩
    refine ⟨fun p => v (p.2, p.1), ?_⟩
    ext ⟨a, b⟩
    have h1 := congr_fun hv (b, a)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      revOp, Matrix.of_apply, Fintype.sum_prod_type] at h1 ⊢
    rw [Finset.sum_comm]; exact h1
  have hdim_eq : Module.finrank ℂ (opKerQ (revOp (koszulDualOp h))) =
      Module.finrank ℂ (opKerQ (koszulDualOp (revOp h))) := by
    rw [finrank_opKerQ_revOp_b4, opKerQ_koszulDualOp, opKerQ_koszulDualOp]
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have h2 := finrank_opKerQ_add_rowSpaceQ (revOp h)
    rw [finrank_opKerQ_revOp_b4] at h2
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq).symm

/-- Reversing preserves `finrank (GroundSpace1DOpenQ (koszulDualOp h) L)`. -/
lemma finrank_gs_koszulDualOp_revOp (h : TwoQuditOp 3) (L : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp (revOp h)) L) =
      Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) L) := by
  have hgs_eq : GroundSpace1DOpenQ (koszulDualOp (revOp h)) L =
      GroundSpace1DOpenQ (revOp (koszulDualOp h)) L := by
    ext ψ; constructor <;> intro hψ i hi <;>
      have hne : i ≠ ⟨i.val + 1, hi⟩ := (fun e => by have := congr_arg Fin.val e; simp at this)
    · rw [applyTwoSiteQ_eq_zero_iff _ hne, ← opKerQ_koszulDualOp_revOp h]
      exact (applyTwoSiteQ_eq_zero_iff _ hne ψ).mp (hψ i hi)
    · rw [applyTwoSiteQ_eq_zero_iff _ hne, opKerQ_koszulDualOp_revOp h]
      exact (applyTwoSiteQ_eq_zero_iff _ hne ψ).mp (hψ i hi)
  rw [hgs_eq, finrank_gs_revOp_b4]

end SharedHelpersP2


/-! ### Part 1 (P2-A): Exact `ω`-Koszul Counterexample `hOmegaKoszul` -/

section OmegaKoszulCounterexample

/-- The 4 pure `{0, 1}` rank-1 generators of the `ω`-Koszul qutrit rank-4 interaction:
    - `r₀ = |00⟩`
    - `r₁ = |10⟩ + |11⟩ + |12⟩`
    - `r₂ = |02⟩ + |12⟩ + |22⟩`
    - `r₃ = |21⟩`. -/
def omegaKoszulRel : Fin 4 → TwoQudit 3 :=
  ![fun p => if p = (0, 0) then 1 else 0,
    fun p => if p.1 = 1 then 1 else 0,
    fun p => if p.2 = 2 then 1 else 0,
    fun p => if p = (2, 1) then 1 else 0]

/-- Explicit PSD qutrit rank-4 (`dim K = 5, g_3 = 7`) `ω`-Koszul interaction `hOmegaKoszul`. -/
def hOmegaKoszul : TwoQuditOp 3 :=
  sumRankOneOpQ omegaKoszulRel

theorem posSemidef_hOmegaKoszul : hOmegaKoszul.PosSemidef :=
  posSemidef_sumRankOneOpQ omegaKoszulRel

lemma mem_opKerQ_hOmegaKoszul_iff (M : TwoQudit 3) :
    M ∈ opKerQ hOmegaKoszul ↔
      M (0, 0) = 0 ∧
      M (1, 0) + M (1, 1) + M (1, 2) = 0 ∧
      M (0, 2) + M (1, 2) + M (2, 2) = 0 ∧
      M (2, 1) = 0 := by
  rw [hOmegaKoszul, mem_opKerQ_sumRankOneOpQ_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [omegaKoszulRel, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at h0 h1 h2 h3
    exact ⟨h0, by linear_combination h1, by linear_combination h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ k
    fin_cases k <;> simp [omegaKoszulRel, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    · exact h0
    · linear_combination h1
    · linear_combination h2
    · exact h3

theorem finrank_opKerQ_hOmegaKoszul :
    Module.finrank ℂ (opKerQ hOmegaKoszul) = 5 := by
  let e : opKerQ hOmegaKoszul ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M => ![M.val (0, 1), M.val (0, 2), M.val (1, 0), M.val (1, 2), M.val (2, 0)]
      invFun := fun v => ⟨fun p => match p with
        | (0, 0) => 0 | (0, 1) => v 0 | (0, 2) => v 1
        | (1, 0) => v 2 | (1, 1) => -v 2 - v 3 | (1, 2) => v 3
        | (2, 0) => v 4 | (2, 1) => 0 | (2, 2) => -v 1 - v 3, by
        rw [mem_opKerQ_hOmegaKoszul_iff]; refine ⟨rfl, by ring, by ring, rfl⟩⟩
      left_inv := fun M => by
        obtain ⟨h0, h1, h2, h3⟩ := (mem_opKerQ_hOmegaKoszul_iff M.val).mp M.2
        apply Subtype.ext; ext ⟨a, b⟩; fin_cases a <;> fin_cases b
        · exact h0.symm
        · rfl
        · rfl
        · rfl
        · change -M.val (1, 0) - M.val (1, 2) = M.val (1, 1); linear_combination -h1
        · rfl
        · rfl
        · exact h3.symm
        · change -M.val (0, 2) - M.val (1, 2) = M.val (2, 2); linear_combination -h2
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq]; simp

theorem finrank_rowSpaceQ_hOmegaKoszul :
    Module.finrank ℂ (rowSpaceQ hOmegaKoszul) = 4 := by
  have hsum := finrank_opKerQ_add_rowSpaceQ hOmegaKoszul
  rw [finrank_opKerQ_hOmegaKoszul] at hsum; omega

/-- Exact coordinate characterization of `rowSpaceQ hOmegaKoszul`. -/
lemma mem_rowSpaceQ_hOmegaKoszul_iff (R : TwoQudit 3) :
    R ∈ rowSpaceQ hOmegaKoszul ↔
      R (0, 1) = 0 ∧ R (2, 0) = 0 ∧ R (1, 0) = R (1, 1) ∧
      R (0, 2) = R (2, 2) ∧ R (1, 2) = R (1, 0) + R (0, 2) := by
  -- Define the 4-dim subspace `S4` cut out by these 5 equations and check `S4 = rowSpaceQ hOmegaKoszul`.
  let S4 : Submodule ℂ (TwoQudit 3) :=
    { carrier := { R | R (0, 1) = 0 ∧ R (2, 0) = 0 ∧ R (1, 0) = R (1, 1) ∧
        R (0, 2) = R (2, 2) ∧ R (1, 2) = R (1, 0) + R (0, 2) }
      add_mem' := fun {A B} hA hB =>
        ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1],
         by simp [hA.2.2.1, hB.2.2.1], by simp [hA.2.2.2.1, hB.2.2.2.1],
         by simp only [Pi.add_apply, hA.2.2.2.2, hB.2.2.2.2]; ring⟩
      zero_mem' := ⟨rfl, rfl, rfl, rfl, by simp⟩
      smul_mem' := fun c {A} hA =>
        ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2.1], by simp [hA.2.2.2.1],
         by simp only [Pi.smul_apply, smul_eq_mul, hA.2.2.2.2]; ring⟩ }
  have hdimS4 : Module.finrank ℂ S4 = 4 := by
    let e : S4 ≃ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun R => ![R.val (0, 0), R.val (1, 0), R.val (0, 2), R.val (2, 1)]
        invFun := fun v => ⟨fun p => match p with
          | (0, 0) => v 0 | (0, 1) => 0 | (0, 2) => v 2
          | (1, 0) => v 1 | (1, 1) => v 1 | (1, 2) => v 1 + v 2
          | (2, 0) => 0 | (2, 1) => v 3 | (2, 2) => v 2,
          ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun R => by
          rcases R.2 with ⟨h01, h20, h10, h02, h12⟩
          apply Subtype.ext; ext ⟨a, b⟩; fin_cases a <;> fin_cases b
          · rfl
          · exact h01.symm
          · rfl
          · rfl
          · exact h10
          · exact h12.symm
          · exact h20.symm
          · rfl
          · exact h02
        right_inv := fun v => by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    rw [e.finrank_eq]; simp
  have hle : rowSpaceQ hOmegaKoszul ≤ S4 := by
    intro R hR
    have horth : ∀ M : TwoQudit 3, M ∈ opKerQ hOmegaKoszul → R ⬝ᵥ M = 0 := fun M hM =>
      (mem_opKerQ_iff_forall_rowSpaceQ hOmegaKoszul M).mp hM R hR
    have h01 := horth (fun p => if p = (0, 1) then 1 else 0) (by rw [mem_opKerQ_hOmegaKoszul_iff]; simp)
    have h20 := horth (fun p => if p = (2, 0) then 1 else 0) (by rw [mem_opKerQ_hOmegaKoszul_iff]; simp)
    have h10 := horth (fun p => (if p = (1, 0) then 1 else 0) - (if p = (1, 1) then 1 else 0))
      (by rw [mem_opKerQ_hOmegaKoszul_iff]; simp)
    have h02 := horth (fun p => (if p = (0, 2) then 1 else 0) - (if p = (2, 2) then 1 else 0))
      (by rw [mem_opKerQ_hOmegaKoszul_iff]; simp)
    have h12 := horth (fun p => (if p = (1, 2) then 1 else 0) - (if p = (1, 1) then 1 else 0) -
        (if p = (2, 2) then 1 else 0))
      (by rw [mem_opKerQ_hOmegaKoszul_iff]; simp)
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at h01 h20 h10 h02 h12
    simp only [Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      mul_one, mul_zero, sub_zero, zero_sub, mul_neg, add_zero, zero_add] at h01 h20 h10 h02 h12
    exact ⟨h01, h20, by linear_combination h10, by linear_combination h02,
      by linear_combination h12 - h10 - h02⟩
  have heq : rowSpaceQ hOmegaKoszul = S4 :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_rowSpaceQ_hOmegaKoszul, hdimS4])
  rw [heq]; rfl

/-- Exact 4-dimensional Koszul-dual degree-3 ground space `dim G_3(hOmegaKoszul^!) = 4`. -/
theorem finrank_g3_koszulDualOp_hOmegaKoszul :
    Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp hOmegaKoszul) 3) = 4 := by
  have hmem_iff : ∀ Φ : QState 3 (Fin 3),
      Φ ∈ GroundSpace1DOpenQ (koszulDualOp hOmegaKoszul) 3 ↔
        (∀ c : Fin 3, (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ rowSpaceQ hOmegaKoszul) ∧
        (∀ a : Fin 3, (fun p : Fin 3 × Fin 3 => Φ ![a, p.1, p.2]) ∈ rowSpaceQ hOmegaKoszul) := by
    intro Φ; constructor
    · intro hΦ; constructor
      · intro c
        have h := (applyTwoSiteQ_eq_zero_iff (koszulDualOp hOmegaKoszul) (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp
          (hΦ 0 (by decide)) ![c, c, c]
        rw [opKerQ_koszulDualOp] at h
        convert h using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · intro a
        have h := (applyTwoSiteQ_eq_zero_iff (koszulDualOp hOmegaKoszul) (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ).mp
          (hΦ 1 (by decide)) ![a, a, a]
        rw [opKerQ_koszulDualOp] at h
        convert h using 1; ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    · rintro ⟨hL, hR⟩ i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff (koszulDualOp hOmegaKoszul) hne, opKerQ_koszulDualOp]
      intro t; fin_cases i
      · convert hL (t 2) using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert hR (t 0) using 1; ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · exact absurd hi (by decide)
  let e : GroundSpace1DOpenQ (koszulDualOp hOmegaKoszul) 3 ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![1, 0, 2], Φ.val ![0, 2, 1], Φ.val ![2, 1, 0]]
      invFun := fun v => ⟨fun s =>
        match s 0, s 1, s 2 with
        | 0, 0, 0 => v 0
        | 1, _, 2 => v 1
        | _, 2, 1 => v 2
        | 2, 1, _ => v 3
        | _, _, _ => 0, by
        rw [hmem_iff]
        constructor <;> intro idx <;> rw [mem_rowSpaceQ_hOmegaKoszul_iff] <;>
          fin_cases idx <;> simp⟩
      left_inv := fun Φ => by
        obtain ⟨hL, hR⟩ := (hmem_iff Φ.val).mp Φ.2
        have hL' : ∀ c, Φ.val ![0, 1, c] = 0 ∧ Φ.val ![2, 0, c] = 0 ∧
            Φ.val ![1, 0, c] = Φ.val ![1, 1, c] ∧ Φ.val ![0, 2, c] = Φ.val ![2, 2, c] ∧
            Φ.val ![1, 2, c] = Φ.val ![1, 0, c] + Φ.val ![0, 2, c] := fun c =>
          (mem_rowSpaceQ_hOmegaKoszul_iff _).mp (hL c)
        have hR' : ∀ a, Φ.val ![a, 0, 1] = 0 ∧ Φ.val ![a, 2, 0] = 0 ∧
            Φ.val ![a, 1, 0] = Φ.val ![a, 1, 1] ∧ Φ.val ![a, 0, 2] = Φ.val ![a, 2, 2] ∧
            Φ.val ![a, 1, 2] = Φ.val ![a, 1, 0] + Φ.val ![a, 0, 2] := fun a =>
          (mem_rowSpaceQ_hOmegaKoszul_iff _).mp (hR a)
        have e002 : Φ.val ![0, 0, 2] = 0 := by
          calc Φ.val ![0, 0, 2] = Φ.val ![0, 2, 2] := (hR' 0).2.2.2.1
            _ = Φ.val ![2, 2, 2] := (hL' 2).2.2.2.1
            _ = Φ.val ![2, 0, 2] := (hR' 2).2.2.2.1.symm
            _ = 0 := (hL' 2).2.1
        have e022 : Φ.val ![0, 2, 2] = 0 := (hR' 0).2.2.2.1.symm.trans e002
        have e222 : Φ.val ![2, 2, 2] = 0 := (hL' 2).2.2.2.1.symm.trans e022
        have e111 : Φ.val ![1, 1, 1] = 0 := (hL' 1).2.2.1.symm.trans (hR' 1).1
        have e110 : Φ.val ![1, 1, 0] = 0 := (hR' 1).2.2.1.trans e111
        have e100 : Φ.val ![1, 0, 0] = 0 := (hL' 0).2.2.1.trans e110
        have e120 : Φ.val ![1, 2, 0] = 0 := (hR' 1).2.1
        have e121 : Φ.val ![1, 2, 1] = Φ.val ![0, 2, 1] := by
          rw [(hL' 1).2.2.2.2, (hR' 1).1, zero_add]
        have e112 : Φ.val ![1, 1, 2] = Φ.val ![1, 0, 2] := (hL' 2).2.2.1.symm
        have e122 : Φ.val ![1, 2, 2] = Φ.val ![1, 0, 2] := by
          rw [(hL' 2).2.2.2.2, e022, add_zero]
        have e211 : Φ.val ![2, 1, 1] = Φ.val ![2, 1, 0] := (hR' 2).2.2.1.symm
        have e212 : Φ.val ![2, 1, 2] = Φ.val ![2, 1, 0] := by
          rw [(hR' 2).2.2.2.2, (hL' 2).2.1, add_zero]
        have e221 : Φ.val ![2, 2, 1] = Φ.val ![0, 2, 1] := (hL' 1).2.2.2.1.symm
        apply Subtype.ext; ext s
        have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
        rw [hs]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
        fin_cases a <;> fin_cases b <;> fin_cases c
        · rfl
        · exact ((hR' 0).1).symm
        · exact e002.symm
        · exact ((hL' 0).1).symm
        · exact ((hL' 1).1).symm
        · exact ((hL' 2).1).symm
        · exact ((hR' 0).2.1).symm
        · rfl
        · exact e022.symm
        · exact e100.symm
        · exact ((hR' 1).1).symm
        · rfl
        · exact e110.symm
        · exact e111.symm
        · exact e112.symm
        · exact e120.symm
        · exact e121.symm
        · exact e122.symm
        · exact ((hL' 0).2.1).symm
        · exact ((hL' 1).2.1).symm
        · exact ((hL' 2).2.1).symm
        · rfl
        · exact e211.symm
        · exact e212.symm
        · exact ((hR' 2).2.1).symm
        · exact e221.symm
        · exact e222.symm
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq]; simp

theorem finrank_g3_hOmegaKoszul :
    Module.finrank ℂ (GroundSpace1DOpenQ hOmegaKoszul 3) = 7 := by
  rw [finrank_g3_eq_three_add_dual hOmegaKoszul finrank_opKerQ_hOmegaKoszul,
    finrank_g3_koszulDualOp_hOmegaKoszul]

/-- Primitive cube root of unity `ω = -1/2 + (√3/2) i`. -/
noncomputable def omegaCube : ℂ :=
  (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I

lemma omegaCube_poly : omegaCube ^ 2 + omegaCube + 1 = 0 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : (((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ 2 = -3 := by rw [mul_pow, hsq, hI]; ring
  unfold omegaCube
  linear_combination (1 / 4 : ℂ) * h1

lemma omegaCube_ne_zero : omegaCube ≠ 0 := fun h0 => by
  have h := omegaCube_poly
  rw [h0] at h
  norm_num at h

/-- Bond-dim-2 `ω`-TI-MPS Kraus matrices `A 0, A 1, A 2 ∈ M_2(ℂ)` for `hOmegaKoszul`. -/
noncomputable def omegaMPSA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![-omegaCube, -1], ![omegaCube ^ 2, omegaCube]]
  | 1 => ![![omegaCube, 0], ![0, 0]]
  | 2 => ![![0, 1], ![0, 1]]

private lemma omegaMPSA_mul_zero_zero : omegaMPSA 0 * omegaMPSA 0 = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [omegaMPSA] <;> ring

private lemma omegaMPSA_mul_one_sum :
    omegaMPSA 1 * (omegaMPSA 0 + omegaMPSA 1 + omegaMPSA 2) = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> simp [omegaMPSA]

private lemma omegaMPSA_mul_sum_two :
    (omegaMPSA 0 + omegaMPSA 1 + omegaMPSA 2) * omegaMPSA 2 = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.add_apply]
  fin_cases i <;> fin_cases j
  · simp [omegaMPSA]
  · simp [omegaMPSA]
  · simp [omegaMPSA]
  · simp [omegaMPSA]; linear_combination omegaCube_poly

private lemma omegaMPSA_mul_two_one : omegaMPSA 2 * omegaMPSA 1 = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [omegaMPSA]

private lemma omegaMPSA_one_pow (L : ℕ) (hL : 1 ≤ L) :
    omegaMPSA 1 ^ L = (![![omegaCube ^ L, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction L, hL using Nat.le_induction with
  | base => rw [pow_one, pow_one]; rfl
  | succ k hk ih =>
    rw [pow_succ]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, ih]
    fin_cases i <;> fin_cases j <;> simp [omegaMPSA, pow_succ]

/-- Periodic bond-dim-2 `ω`-TI-MPS state `ψ_L(s) = Tr(∏_{k : Fin L} A_{s_k})`. -/
noncomputable def omegaMPSState (L : ℕ) : QState 3 (Fin L) :=
  fun s => ((List.ofFn (fun k : Fin L => omegaMPSA (s k))).prod).trace

private lemma omegaMPSState_ne_zero (L : ℕ) (hL : 1 ≤ L) : omegaMPSState L ≠ 0 := by
  intro h0
  have h1 := congr_fun h0 (fun _ : Fin L => (1 : Fin 3))
  simp only [omegaMPSState, Pi.zero_apply] at h1
  have hlist : List.ofFn (fun _ : Fin L => omegaMPSA 1) = List.replicate L (omegaMPSA 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _; simp
  rw [hlist, List.prod_replicate, omegaMPSA_one_pow L hL] at h1
  have htr : Matrix.trace (![![omegaCube ^ L, (0 : ℂ)], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) = omegaCube ^ L := by
    unfold Matrix.trace Matrix.diag; rw [Fin.sum_univ_two]; simp
  rw [htr] at h1
  exact pow_ne_zero L omegaCube_ne_zero h1

/-- Any matrix trace functional `(a, b) ↦ Tr(P * A_a * A_b * Q)` lies in `opKerQ hOmegaKoszul`! -/
private lemma trace_omegaMPSA_mem_opKerQ (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun p : Fin 3 × Fin 3 => (P * omegaMPSA p.1 * omegaMPSA p.2 * Q).trace) ∈
      opKerQ hOmegaKoszul := by
  rw [mem_opKerQ_hOmegaKoszul_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : P * omegaMPSA 0 * omegaMPSA 0 * Q = 0 := by
      calc P * omegaMPSA 0 * omegaMPSA 0 * Q
          = P * (omegaMPSA 0 * omegaMPSA 0) * Q := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [omegaMPSA_mul_zero_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [h, Matrix.trace_zero]
  · have h : (P * omegaMPSA 1 * omegaMPSA 0 * Q).trace +
        (P * omegaMPSA 1 * omegaMPSA 1 * Q).trace +
        (P * omegaMPSA 1 * omegaMPSA 2 * Q).trace =
        (P * (omegaMPSA 1 * (omegaMPSA 0 + omegaMPSA 1 + omegaMPSA 2)) * Q).trace := by
      rw [← Matrix.trace_add, ← Matrix.trace_add]
      congr 1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h, omegaMPSA_mul_one_sum, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  · have h : (P * omegaMPSA 0 * omegaMPSA 2 * Q).trace +
        (P * omegaMPSA 1 * omegaMPSA 2 * Q).trace +
        (P * omegaMPSA 2 * omegaMPSA 2 * Q).trace =
        (P * ((omegaMPSA 0 + omegaMPSA 1 + omegaMPSA 2) * omegaMPSA 2) * Q).trace := by
      rw [← Matrix.trace_add, ← Matrix.trace_add]
      congr 1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h, omegaMPSA_mul_sum_two, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  · have h : P * omegaMPSA 2 * omegaMPSA 1 * Q = 0 := by
      calc P * omegaMPSA 2 * omegaMPSA 1 * Q
          = P * (omegaMPSA 2 * omegaMPSA 1) * Q := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [omegaMPSA_mul_two_one, Matrix.mul_zero, Matrix.zero_mul]
    rw [h, Matrix.trace_zero]

/-- Helper: split `List.ofFn f` around adjacent positions `i, i + 1`. -/
private lemma list_ofFn_prod_split_adj {α : Type*} [Monoid α] {L : ℕ}
    (f : Fin L → α) (i : Fin L) (hi : i.val + 1 < L) :
    (List.ofFn f).prod =
      ((List.ofFn f).take i.val).prod * f i * f ⟨i.val + 1, hi⟩ *
        ((List.ofFn f).drop (i.val + 2)).prod := by
  have hdrop : (List.ofFn f).drop i.val = f i :: f ⟨i.val + 1, hi⟩ :: (List.ofFn f).drop (i.val + 2) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k' =>
        cases k' with
        | zero => simp
        | succ k'' =>
          simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_cons_succ]
          congr 1; apply Fin.ext; dsimp; omega
  have h1 : List.ofFn f = (List.ofFn f).take i.val ++ (f i :: f ⟨i.val + 1, hi⟩ :: (List.ofFn f).drop (i.val + 2)) := by
    rw [← hdrop, List.take_append_drop]
  conv_lhs => rw [h1]
  simp [List.prod_append, List.prod_cons, mul_assoc]

/-- Helper: split `List.ofFn f` at ends `0` and `L - 1` (`L ≥ 2`). -/
private lemma list_ofFn_prod_split_ends {α : Type*} [Monoid α] {L : ℕ} (hL : 2 ≤ L)
    (f : Fin L → α) :
    (List.ofFn f).prod =
      f ⟨0, by omega⟩ * (((List.ofFn f).drop 1).take (L - 2)).prod * f ⟨L - 1, by omega⟩ := by
  have h1 : List.ofFn f = f ⟨0, by omega⟩ :: (((List.ofFn f).drop 1).take (L - 2) ++ [f ⟨L - 1, by omega⟩]) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_append,
          List.length_take, List.length_drop, List.length_ofFn]
        by_cases hlt : k' < min (L - 2) (L - 1)
        · simp only [hlt, ↓reduceDIte, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
          congr 1; apply Fin.ext; dsimp; omega
        · simp only [hlt, ↓reduceDIte, List.getElem_singleton]
          congr 1; apply Fin.ext; dsimp; simp at hk1; omega
  conv_lhs => rw [h1]
  simp [List.prod_cons, List.prod_append, mul_assoc]

/-- Every open bond `(i, i + 1)` annihilates `omegaMPSState L` for `hOmegaKoszul`. -/
private lemma omegaMPSState_open_bond {L : ℕ} (i : Fin L) (hi : i.val + 1 < L) :
    applyTwoSiteQ hOmegaKoszul i ⟨i.val + 1, hi⟩ (omegaMPSState L) = 0 := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff hOmegaKoszul hne]; intro t
  let P : Matrix (Fin 2) (Fin 2) ℂ := ((List.ofFn (fun k : Fin L => omegaMPSA (t k))).take i.val).prod
  let Q : Matrix (Fin 2) (Fin 2) ℂ := ((List.ofFn (fun k : Fin L => omegaMPSA (t k))).drop (i.val + 2)).prod
  have hslice : sliceQ (omegaMPSState L) i ⟨i.val + 1, hi⟩ t =
      fun p : Fin 3 × Fin 3 => (P * omegaMPSA p.1 * omegaMPSA p.2 * Q).trace := by
    ext ⟨a, b⟩
    simp only [sliceQ, omegaMPSState]
    rw [list_ofFn_prod_split_adj (fun k => omegaMPSA (setTwoQ t i ⟨i.val + 1, hi⟩ a b k)) i hi]
    have htake : (List.ofFn (fun k : Fin L => omegaMPSA (setTwoQ t i ⟨i.val + 1, hi⟩ a b k))).take i.val =
        (List.ofFn (fun k : Fin L => omegaMPSA (t k))).take i.val := by
      apply List.ext_getElem
      · simp
      · intro k hk1 _
        have hki : k < i.val := by simp at hk1; omega
        have hne1 : (⟨k, by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨k, by omega⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        simp [setTwoQ, hne1, hne2]
    have hdrop : (List.ofFn (fun k : Fin L => omegaMPSA (setTwoQ t i ⟨i.val + 1, hi⟩ a b k))).drop (i.val + 2) =
        (List.ofFn (fun k : Fin L => omegaMPSA (t k))).drop (i.val + 2) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 _
        have hne1 : (⟨i.val + 2 + k, by simp at hk1; omega⟩ : Fin L) ≠ i := fun e => by
          have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨i.val + 2 + k, by simp at hk1; omega⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := fun e => by
          have := congr_arg Fin.val e; dsimp at this; omega
        simp [setTwoQ, hne1, hne2]
    have hsi : setTwoQ t i ⟨i.val + 1, hi⟩ a b i = a := by simp [setTwoQ]
    have hsj : setTwoQ t i ⟨i.val + 1, hi⟩ a b ⟨i.val + 1, hi⟩ = b := by simp [setTwoQ, hne.symm]
    rw [htake, hdrop, hsi, hsj]
  rw [hslice]
  exact trace_omegaMPSA_mem_opKerQ P Q

/-- `hOmegaKoszul` is 1D open frustration-free for ALL `L : ℕ`. -/
theorem isFF1DOpenQ_hOmegaKoszul (L : ℕ) : IsFF1DOpenQ hOmegaKoszul L := by
  by_cases hL : L = 0
  · subst hL
    exact ⟨fun _ => 1, fun h0 => one_ne_zero (congr_fun h0 Fin.elim0), fun i => Fin.elim0 i⟩
  · exact ⟨omegaMPSState L, omegaMPSState_ne_zero L (by omega), fun i hi => omegaMPSState_open_bond i hi⟩

/-- `hOmegaKoszul` is 1D periodic frustration-free for ALL `L ≥ 2` via the bond-dim-2 `ω`-TI-MPS! -/
theorem isFF1DPeriodicQ_hOmegaKoszul (L : ℕ) (hL : 2 ≤ L) : IsFF1DPeriodicQ hOmegaKoszul L := by
  refine ⟨omegaMPSState L, omegaMPSState_ne_zero L (by omega), fun i => ?_⟩
  by_cases hi : i.val + 1 < L
  · have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hmod]
    exact omegaMPSState_open_bond i hi
  · -- Wrap-around bond `(L - 1, 0)`: use cyclicity of trace!
    have hi_lt : i.val < L := i.isLt
    have hil : i = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj0 : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; rw [show i.val + 1 = L by omega, Nat.mod_self])
    suffices hgoal : applyTwoSiteQ hOmegaKoszul ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (omegaMPSState L) = 0 by
      exact (congr_arg₂ (fun a b => applyTwoSiteQ hOmegaKoszul a b (omegaMPSState L)) hil hj0).trans hgoal
    have hne : (⟨L - 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := fun e => by
      have := congr_arg Fin.val e; dsimp at this; omega
    rw [applyTwoSiteQ_eq_zero_iff hOmegaKoszul hne]; intro t
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (((List.ofFn (fun k : Fin L => omegaMPSA (t k))).drop 1).take (L - 2)).prod
    have hslice : sliceQ (omegaMPSState L) ⟨L - 1, by omega⟩ ⟨0, by omega⟩ t =
        fun p : Fin 3 × Fin 3 => (1 * omegaMPSA p.1 * omegaMPSA p.2 * M).trace := by
      ext ⟨a, b⟩
      simp only [sliceQ, omegaMPSState]
      rw [list_ofFn_prod_split_ends hL (fun k => omegaMPSA (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b k))]
      have hmid : (((List.ofFn (fun k : Fin L => omegaMPSA (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b k))).drop 1).take (L - 2)) =
          (((List.ofFn (fun k : Fin L => omegaMPSA (t k))).drop 1).take (L - 2)) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
          have hklt : k < L - 2 := by simp at hk1; omega
          simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, setTwoQ]
          split_ifs with h1 h2
          · exfalso; have := congr_arg Fin.val h1; dsimp at this; omega
          · exfalso; have := congr_arg Fin.val h2; dsimp at this; omega
          · rfl
      have hs0 : setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b ⟨0, by omega⟩ = b := by
        simp [setTwoQ, hne.symm]
      have hsl : setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b ⟨L - 1, by omega⟩ = a := by
        simp [setTwoQ]
      rw [hmid, hs0, hsl, Matrix.one_mul]
      change (omegaMPSA b * M * omegaMPSA a).trace = (omegaMPSA a * omegaMPSA b * M).trace
      rw [Matrix.trace_mul_comm (omegaMPSA b * M) (omegaMPSA a), Matrix.mul_assoc]
    rw [hslice]
    exact trace_omegaMPSA_mem_opKerQ 1 M

/-- The 6 projective rays forming the unique 6-cycle in `Γ₂(hOmegaKoszul)`. -/
private def InOmegaRay (i : Fin 6) (u : Qudit 3) : Prop :=
  match i with
  | 0 => u 1 = 0 ∧ u 2 = 0
  | 1 => u 0 = 0 ∧ u 2 = 0
  | 2 => u 0 + u 1 = 0 ∧ u 2 = 0
  | 3 => u 0 = 0 ∧ u 1 + u 2 = 0
  | 4 => u 1 = 0 ∧ u 0 + u 2 = 0
  | 5 => u 0 = 0 ∧ u 1 = 0

private def omegaRayVec : Fin 6 → Qudit 3
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, -1, 0]
  | 3 => ![0, 1, -1]
  | 4 => ![1, 0, -1]
  | 5 => ![0, 0, 1]

private lemma inOmegaRay_unique {u : Qudit 3} (hu : u ≠ 0) {i j : Fin 6}
    (hi : InOmegaRay i u) (hj : InOmegaRay j u) : i = j := by
  have hzero : u 0 = 0 → u 1 = 0 → u 2 = 0 → False := fun h0 h1 h2 =>
    hu (by ext k; fin_cases k <;> assumption)
  fin_cases i <;> fin_cases j <;> simp only [InOmegaRay] at hi hj <;> try rfl
  all_goals (exfalso; apply hzero <;>
    first | exact hi.1 | exact hi.2 | exact hj.1 | exact hj.2 |
      linear_combination hi.1 - hj.1 | linear_combination hi.2 - hj.2 |
      linear_combination hi.1 - hj.2 | linear_combination hi.2 - hj.1 |
      linear_combination hj.1 - hi.1 | linear_combination hj.2 - hi.2 |
      linear_combination hj.1 - hi.2 | linear_combination hj.2 - hi.1)

/-- Exact Segre correspondence classification for `hOmegaKoszul`:
    every nonzero rank-1 tensor `u ⊗ v ∈ opKerQ hOmegaKoszul` is a step `i ↦ i + 1` on the 6-cycle! -/
private lemma hOmegaKoszul_segre_step {u v : Qudit 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : tensorVecQ u v ∈ opKerQ hOmegaKoszul) :
    ∃ i : Fin 6, InOmegaRay i u ∧ InOmegaRay (i + 1) v := by
  rw [mem_opKerQ_hOmegaKoszul_iff] at huv
  simp only [tensorVecQ] at huv
  rcases huv with ⟨h1, h2, h3, h4⟩
  have h2' : u 1 * (v 0 + v 1 + v 2) = 0 := by linear_combination h2
  have h3' : (u 0 + u 1 + u 2) * v 2 = 0 := by linear_combination h3
  have hu_ex : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (by ext k; fin_cases k <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
  have hv_ex : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (by ext k; fin_cases k <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · -- `u = (0, 0, *)` (`i = 5`), forces `v = (*, 0, 0)` (`i + 1 = 0`)
      have hu2 : u 2 ≠ 0 := by rcases hu_ex with h | h | h; exact absurd hu0 h; exact absurd hu1 h; exact h
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h4).resolve_left hu2
      have hv2 : v 2 = 0 := (mul_eq_zero.mp h3').resolve_left (by simp [hu0, hu1, hu2])
      exact ⟨5, ⟨hu0, hu1⟩, ⟨hv1, hv2⟩⟩
    · by_cases hu2 : u 2 = 0
      · -- `u = (0, *, 0)` (`i = 1`), forces `v 2 = 0 ∧ v 0 + v 1 = 0` (`i + 1 = 2`)
        have hv2 : v 2 = 0 := (mul_eq_zero.mp h3').resolve_left (by simp [hu0, hu1, hu2])
        have hvs : v 0 + v 1 + v 2 = 0 := (mul_eq_zero.mp h2').resolve_left hu1
        exact ⟨1, ⟨hu0, hu2⟩, ⟨by linear_combination hvs - hv2, hv2⟩⟩
      · -- `u 0 = 0, u 1 ≠ 0, u 2 ≠ 0`: forces `v 1 = 0`, `v 0 + v 2 = 0`, and `v 2 ≠ 0 ⇒ u 1 + u 2 = 0` (`i = 3 → 4`)!
        have hv1 : v 1 = 0 := (mul_eq_zero.mp h4).resolve_left hu2
        have hvs : v 0 + v 1 + v 2 = 0 := (mul_eq_zero.mp h2').resolve_left hu1
        have hv02 : v 0 + v 2 = 0 := by linear_combination hvs - hv1
        have hv2 : v 2 ≠ 0 := fun h0 => by
          have hv0 : v 0 = 0 := by linear_combination hv02 - h0
          rcases hv_ex with h | h | h; exact h hv0; exact h hv1; exact h h0
        have hus : u 0 + u 1 + u 2 = 0 := (mul_eq_zero.mp h3').resolve_right hv2
        exact ⟨3, ⟨hu0, by linear_combination hus - hu0⟩, ⟨hv1, hv02⟩⟩
  · -- `u 0 ≠ 0` ⇒ `v 0 = 0`!
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_left hu0
    by_cases hu1 : u 1 = 0
    · by_cases hu2 : u 2 = 0
      · -- `u = (*, 0, 0)` (`i = 0`), forces `v 2 = 0, v 0 = 0` (`i + 1 = 1`)
        have hv2 : v 2 = 0 := (mul_eq_zero.mp h3').resolve_left (by simp [hu0, hu1, hu2])
        exact ⟨0, ⟨hu1, hu2⟩, ⟨hv0, hv2⟩⟩
      · -- `u 0 ≠ 0, u 1 = 0, u 2 ≠ 0`: forces `v 0 = 0, v 1 = 0`, so `v 2 ≠ 0 ⇒ u 0 + u 2 = 0` (`i = 4 → 5`)!
        have hv1 : v 1 = 0 := (mul_eq_zero.mp h4).resolve_left hu2
        have hv2 : v 2 ≠ 0 := by rcases hv_ex with h | h | h; exact absurd hv0 h; exact absurd hv1 h; exact h
        have hus : u 0 + u 1 + u 2 = 0 := (mul_eq_zero.mp h3').resolve_right hv2
        exact ⟨4, ⟨hu1, by linear_combination hus - hu1⟩, ⟨hv0, hv1⟩⟩
    · by_cases hu2 : u 2 = 0
      · -- `u 0 ≠ 0, u 1 ≠ 0, u 2 = 0`: `v 0 = 0, v 1 + v 2 = 0`, so `v 2 ≠ 0 ⇒ u 0 + u 1 = 0` (`i = 2 → 3`)!
        have hvs : v 0 + v 1 + v 2 = 0 := (mul_eq_zero.mp h2').resolve_left hu1
        have hv12 : v 1 + v 2 = 0 := by linear_combination hvs - hv0
        have hv2 : v 2 ≠ 0 := fun h0 => by
          have hv1 : v 1 = 0 := by linear_combination hv12 - h0
          rcases hv_ex with h | h | h; exact h hv0; exact h hv1; exact h h0
        have hus : u 0 + u 1 + u 2 = 0 := (mul_eq_zero.mp h3').resolve_right hv2
        exact ⟨2, ⟨by linear_combination hus - hu2, hu2⟩, ⟨hv0, hv12⟩⟩
      · -- `u 0 ≠ 0, u 1 ≠ 0, u 2 ≠ 0`: `v 0 = 0, v 1 = 0, v 0 + v 1 + v 2 = 0 ⇒ v = 0`, impossible!
        exfalso
        have hv1 : v 1 = 0 := (mul_eq_zero.mp h4).resolve_left hu2
        have hvs : v 0 + v 1 + v 2 = 0 := (mul_eq_zero.mp h2').resolve_left hu1
        have hv2 : v 2 = 0 := by linear_combination hvs - hv0 - hv1
        rcases hv_ex with h | h | h; exact h hv0; exact h hv1; exact h hv2

/-- **Exact Period-6 Product-State Characterization of `hOmegaKoszul`**:
    For every `k ≥ 1`, `hOmegaKoszul` admits a periodic product ground state of period `k`
    **if and only if `6 ∣ k`**!
    In particular, `hOmegaKoszul` has ZERO period-1, 2, 3, 4, or 5 product ground states,
    so at `L ∈ {2, 3, 4, 5}` its 1D periodic ground state (`omegaMPSState L`) is genuinely entangled! -/
theorem hOmegaKoszul_periodic_prodState_iff (k : ℕ) (hk : 1 ≤ k) :
    (∃ vec : Fin k → Qudit 3, (∀ i, vec i ≠ 0) ∧
      ∀ i : Fin k, tensorVecQ (vec i) (vec ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∈
        opKerQ hOmegaKoszul) ↔ 6 ∣ k := by
  constructor
  · rintro ⟨vec, hne, hstep⟩
    have h0 := hOmegaKoszul_segre_step (hne ⟨0, by omega⟩) (hne ⟨1 % k, Nat.mod_lt _ (by omega)⟩)
      (hstep ⟨0, by omega⟩)
    rcases h0 with ⟨i₀, hi₀, _⟩
    have hwalk : ∀ m : ℕ, InOmegaRay (i₀ + Fin.ofNat 6 m) (vec ⟨m % k, Nat.mod_lt _ (by omega)⟩) := by
      intro m; induction m with
      | zero => simpa using hi₀
      | succ m ih =>
        have hs := hstep ⟨m % k, Nat.mod_lt _ (by omega)⟩
        have hmod : ((m % k + 1) % k) = (m + 1) % k := by simp [Nat.add_mod]
        have hs' : tensorVecQ (vec ⟨m % k, Nat.mod_lt _ (by omega)⟩)
            (vec ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩) ∈ opKerQ hOmegaKoszul := by
          rwa [show (⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(m % k + 1) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod.symm]
        obtain ⟨j, hj1, hj2⟩ := hOmegaKoszul_segre_step
          (hne ⟨m % k, Nat.mod_lt _ (by omega)⟩)
          (hne ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩) hs'
        have heqj : j = i₀ + Fin.ofNat 6 m :=
          inOmegaRay_unique (hne ⟨m % k, Nat.mod_lt _ (by omega)⟩) hj1 ih
        rw [heqj] at hj2
        have hcast : i₀ + Fin.ofNat 6 (m + 1) = i₀ + Fin.ofNat 6 m + 1 := by
          apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]; omega
        rwa [hcast]
    have hk_walk := hwalk k
    have hmod0 : (⟨k % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.mod_self k)
    rw [hmod0] at hk_walk
    have heq : i₀ + Fin.ofNat 6 k = i₀ := inOmegaRay_unique (hne ⟨0, by omega⟩) hk_walk hi₀
    have hk0 : Fin.ofNat 6 k = 0 := add_left_cancel (heq.trans (add_zero i₀).symm)
    have hval := congr_arg Fin.val hk0
    simpa [Fin.val_ofNat] using Nat.dvd_of_mod_eq_zero hval
  · rintro ⟨m, rfl⟩
    refine ⟨fun i => omegaRayVec ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩, fun i => ?_, fun i => ?_⟩
    · dsimp only
      generalize (⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = r
      fin_cases r <;> intro h0
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [omegaRayVec] using congr_fun h0 0)
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [omegaRayVec] using congr_fun h0 1)
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [omegaRayVec] using congr_fun h0 0)
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [omegaRayVec] using congr_fun h0 1)
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [omegaRayVec] using congr_fun h0 0)
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [omegaRayVec] using congr_fun h0 2)
    · dsimp only
      have hfin : (⟨((i.val + 1) % (6 * m)) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
          ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ + 1 := by
        apply Fin.ext; simp only [Fin.val_add, Fin.val_one]
        rw [Nat.mod_mul_right_mod, Nat.add_mod]
      rw [hfin, mem_opKerQ_hOmegaKoszul_iff]
      generalize (⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = r
      fin_cases r <;> simp [omegaRayVec, tensorVecQ]

/-- **Flagship Theorem P2-A (`hOmegaKoszul`)**:
    Refutes period-2 (and all periods `k ≤ 5`) product-state universality for general qutrit
    `rank = 4, g_3 = 7` interactions, while simultaneously certifying universal 1D open (`∀ L`)
    and 1D periodic (`∀ L ≥ 2`) frustration-freeness via an explicit bond-dim-2 `ω`-TI-MPS! -/
theorem qutrit_rank_four_g3_seven_min_period_six_entangled_mps :
    ∃ h : TwoQuditOp 3,
      h.PosSemidef ∧
      Module.finrank ℂ (opKerQ h) = 5 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 7 ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
      (∀ k : ℕ, (hk : 1 ≤ k) →
        ((∃ vec : Fin k → Qudit 3, (∀ i, vec i ≠ 0) ∧
          ∀ i : Fin k, tensorVecQ (vec i) (vec ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∈
            opKerQ h) ↔ 6 ∣ k)) :=
  ⟨hOmegaKoszul, posSemidef_hOmegaKoszul, finrank_opKerQ_hOmegaKoszul,
   finrank_g3_hOmegaKoszul, isFF1DOpenQ_hOmegaKoszul, isFF1DPeriodicQ_hOmegaKoszul,
   hOmegaKoszul_periodic_prodState_iff⟩

end OmegaKoszulCounterexample


/-! ### Part 2 (P2-B): One-Sided Singularity (`LeftSing3` / `RightSing3`),
    `g_3 = 7` One-Singular Period-2 Theorem & Unconditional `g_3 ≥ 8` Bipartite Universality -/

section BranchOneSingAndG3GeEight

/-- Left contraction `cFirst(z) : G_3(h) → opKerQ h` is singular for every `z : ℂ³`. -/
def LeftSing3 (h : TwoQuditOp 3) : Prop :=
  ∀ z : Qudit 3, ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ≠ 0 ∧
    (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ ![a, p.1, p.2]) = 0

/-- Right contraction `cLast(z) : G_3(h) → opKerQ h` is singular for every `z : ℂ³`. -/
def RightSing3 (h : TwoQuditOp 3) : Prop :=
  ∀ z : Qudit 3, ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ≠ 0 ∧
    (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ ![p.1, p.2, c]) = 0

lemma leftSing3_of_bothSing3 {h : TwoQuditOp 3} (hb : BothSing3 h) : LeftSing3 h := hb.1
lemma rightSing3_of_bothSing3 {h : TwoQuditOp 3} (hb : BothSing3 h) : RightSing3 h := hb.2

lemma leftSing3_revOp_iff (h : TwoQuditOp 3) :
    LeftSing3 (revOp h) ↔ RightSing3 h := by
  constructor
  · intro hL z
    obtain ⟨Φ, hΦ, hΦne, h0⟩ := hL z
    refine ⟨fun s => Φ (fun i => s i.rev), ?_, fun hzero => hΦne ?_, ?_⟩
    · have h1 := rev_mem_gs_b4 hΦ
      have hrev_rev : revOp (revOp h) = h := by
        ext ⟨a, b⟩ ⟨c, d⟩; simp [revOp]
      rwa [hrev_rev] at h1
    · ext s
      have h1 := congr_fun hzero (fun i => s i.rev)
      simpa [Fin.rev_rev] using h1
    · ext ⟨a, b⟩
      have h1 := congr_fun h0 (b, a)
      simp only [Pi.zero_apply] at h1 ⊢
      convert h1 using 1
      refine Finset.sum_congr rfl fun c _ => congr_arg (z c * ·) (congr_arg Φ ?_)
      funext k; fin_cases k <;> rfl
  · intro hR z
    obtain ⟨Φ, hΦ, hΦne, h0⟩ := hR z
    refine ⟨fun s => Φ (fun i => s i.rev), rev_mem_gs_b4 hΦ, fun hzero => hΦne ?_, ?_⟩
    · ext s
      have h1 := congr_fun hzero (fun i => s i.rev)
      simpa [Fin.rev_rev] using h1
    · ext ⟨b, c⟩
      have h1 := congr_fun h0 (c, b)
      simp only [Pi.zero_apply] at h1 ⊢
      convert h1 using 1
      refine Finset.sum_congr rfl fun a _ => congr_arg (z a * ·) (congr_arg Φ ?_)
      funext k; fin_cases k <;> rfl

lemma leftSing3_koszulDualOp_revOp_iff (h : TwoQuditOp 3) :
    LeftSing3 (koszulDualOp (revOp h)) ↔ RightSing3 (koszulDualOp h) := by
  rw [← leftSing3_revOp_iff (koszulDualOp h)]
  have hgs : GroundSpace1DOpenQ (koszulDualOp (revOp h)) 3 =
      GroundSpace1DOpenQ (revOp (koszulDualOp h)) 3 := by
    ext ψ; constructor <;> intro hψ i hi <;>
      have hne : i ≠ ⟨i.val + 1, hi⟩ := (fun e => by have := congr_arg Fin.val e; simp at this)
    · rw [applyTwoSiteQ_eq_zero_iff _ hne, ← opKerQ_koszulDualOp_revOp h]
      exact (applyTwoSiteQ_eq_zero_iff _ hne ψ).mp (hψ i hi)
    · rw [applyTwoSiteQ_eq_zero_iff _ hne, opKerQ_koszulDualOp_revOp h]
      exact (applyTwoSiteQ_eq_zero_iff _ hne ψ).mp (hψ i hi)
  simp only [LeftSing3, hgs]

/-- `LeftSing3` is preserved under invertible local basis change `localBasisOp3`. -/
lemma leftSing3_localBasisOp3 (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det)
    (hL : LeftSing3 h) : LeftSing3 (localBasisOp3 h E) := by
  intro z
  obtain ⟨Φ, hΦ, hΦne, hcF0⟩ := hL (E⁻¹ᵀ *ᵥ z)
  let Ψ : QState 3 (Fin 3) := localBasisLiftP2 E⁻¹ 3 Φ
  have hker_eq : opKerQ (localBasisOp3 (localBasisOp3 h E) E⁻¹) = opKerQ h := by
    ext M
    rw [mem_opKerQ_localBasisOp3_iff, mem_opKerQ_localBasisOp3_iff,
      Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec]
  have hΨ_mem : Ψ ∈ GroundSpace1DOpenQ (localBasisOp3 h E) 3 := by
    intro i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; simp at this
    have hΦ' : applyTwoSiteQ (localBasisOp3 (localBasisOp3 h E) E⁻¹) i ⟨i.val + 1, hi⟩ Φ = 0 := by
      rw [applyTwoSiteQ_eq_zero_iff _ hne, hker_eq]
      exact (applyTwoSiteQ_eq_zero_iff h hne Φ).mp (hΦ i hi)
    exact localBasisLiftP2_applyTwoSite_zero (localBasisOp3 h E) E⁻¹ hne Φ hΦ'
  have hΨ_ne : Ψ ≠ 0 := fun h0 => hΦne (by
    have h1 := congr_arg (localBasisLiftP2 E 3) h0
    dsimp only [Ψ] at h1
    rw [localBasisLiftP2_comp, Matrix.mul_nonsing_inv _ hE, localBasisLiftP2_one, map_zero] at h1
    exact h1)
  refine ⟨Ψ, hΨ_mem, hΨ_ne, ?_⟩
  ext ⟨b, c⟩
  simp only [Ψ, localBasisLiftP2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hsum : (∑ a : Fin 3, z a * ∑ t : Fin 3 → Fin 3, (∏ k : Fin 3, E⁻¹ (![a, b, c] k) (t k)) * Φ t) =
      ∑ t1 : Fin 3, ∑ t2 : Fin 3, (E⁻¹ b t1 * E⁻¹ c t2) *
        (∑ t0 : Fin 3, (E⁻¹ᵀ *ᵥ z) t0 * Φ ![t0, t1, t2]) := by
    have hfun : ∀ f : (Fin 3 → Fin 3) → ℂ,
        (∑ t : Fin 3 → Fin 3, f t) = ∑ t0 : Fin 3, ∑ t1 : Fin 3, ∑ t2 : Fin 3, f ![t0, t1, t2] := by
      intro f
      let e3 : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
        { toFun := fun t => (t 0, t 1, t 2)
          invFun := fun p => ![p.1, p.2.1, p.2.2]
          left_inv := fun t => by funext k; fin_cases k <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [Fintype.sum_equiv e3 _ (fun p => f ![p.1, p.2.1, p.2.2]) (fun t => by
        congr 1; funext k; fin_cases k <;> rfl)]
      simp only [Fintype.sum_prod_type]
    simp_rw [hfun]
    simp [Fin.prod_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hsum]
  exact Finset.sum_eq_zero fun t1 _ => Finset.sum_eq_zero fun t2 _ => by
    rw [show (∑ t0 : Fin 3, (E⁻¹ᵀ *ᵥ z) t0 * Φ ![t0, t1, t2]) = 0 from congr_fun hcF0 (t1, t2), mul_zero]

/-! #### Ported Independent-Basis `rank1_cramer_classify_p2` (from `QutritRank5Branch4`) -/

private noncomputable def lrMapP2 (P Q : Matrix (Fin 3) (Fin 3) ℂ) : TwoQudit 3 →ₗ[ℂ] TwoQudit 3 where
  toFun M p := ∑ i : Fin 3, ∑ j : Fin 3, P p.1 i * M (i, j) * Q p.2 j
  map_add' M N := by
    ext ⟨a, b⟩; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  map_smul' α M := by
    ext ⟨a, b⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma lrMapP2_comp (P₁ Q₁ P₂ Q₂ : Matrix (Fin 3) (Fin 3) ℂ) (M : TwoQudit 3) :
    lrMapP2 P₁ Q₁ (lrMapP2 P₂ Q₂ M) = lrMapP2 (P₁ * P₂) (Q₁ * Q₂) M := by
  ext ⟨a, b⟩
  simp only [lrMapP2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma lrMapP2_one (M : TwoQudit 3) : lrMapP2 1 1 M = M := by
  ext ⟨a, b⟩; simp only [lrMapP2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [Matrix.one_apply, Ne.symm hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma lrMapP2_tensorVecQ (P Q : Matrix (Fin 3) (Fin 3) ℂ) (u v : Qudit 3) :
    lrMapP2 P Q (tensorVecQ u v) = tensorVecQ (P *ᵥ u) (Q *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [lrMapP2, LinearMap.coe_mk, AddHom.coe_mk, tensorVecQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private noncomputable def lrEquivP2 (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 where
  toFun := lrMapP2 P Q
  invFun := lrMapP2 P⁻¹ Q⁻¹
  left_inv M := by rw [lrMapP2_comp, Matrix.nonsing_inv_mul _ hP, Matrix.nonsing_inv_mul _ hQ, lrMapP2_one]
  right_inv M := by rw [lrMapP2_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMapP2_one]
  map_add' := map_add (lrMapP2 P Q)
  map_smul' := map_smul (lrMapP2 P Q)

private def KzP2 (K : Submodule ℂ (TwoQudit 3)) (z : Qudit 3) : Submodule ℂ (TwoQudit 3) where
  carrier := { M | M ∈ K ∧ ∀ b : Fin 3, ∑ a : Fin 3, z a * M (a, b) = 0 }
  add_mem' {M N} hM hN := ⟨K.add_mem hM.1 hN.1, fun b => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hM.2 b, hN.2 b, add_zero]⟩
  zero_mem' := ⟨K.zero_mem, fun _ => by simp⟩
  smul_mem' α {M} hM := ⟨K.smul_mem α hM.1, fun b => by
    have heq : (∑ a : Fin 3, z a * (α • M) (a, b)) = α * (∑ a : Fin 3, z a * M (a, b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp; ring
    rw [heq, hM.2 b, mul_zero]⟩

private lemma KzP2_comap_lrEquiv (K : Submodule ℂ (TwoQudit 3))
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) (z : Qudit 3) :
    (KzP2 (K.comap (lrMapP2 P Q)) z).map (lrMapP2 P Q) = KzP2 K (P⁻¹ᵀ *ᵥ z) := by
  ext M; simp only [Submodule.mem_map]
  constructor
  · rintro ⟨N, ⟨hNK, hNz⟩, rfl⟩
    refine ⟨hNK, fun b => ?_⟩
    have hsum : (∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * lrMapP2 P Q N (a, b)) =
        ∑ j : Fin 3, Q b j * (∑ i : Fin 3, z i * N (i, j)) := by
      have hPinv : ∀ i : Fin 3, ∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * P a i = z i := fun i => by
        have h1 : (Pᵀ *ᵥ (P⁻¹ᵀ *ᵥ z)) i = z i := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hP,
            Matrix.transpose_one, Matrix.one_mulVec]
        rw [← h1]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      calc ∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * (∑ i : Fin 3, ∑ j : Fin 3, P a i * N (i, j) * Q b j)
          = ∑ j : Fin 3, Q b j * ∑ i : Fin 3, (∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * P a i) * N (i, j) := by
            simp only [Fin.sum_univ_three]; ring
        _ = ∑ j : Fin 3, Q b j * ∑ i : Fin 3, z i * N (i, j) := by
            refine Finset.sum_congr rfl fun j _ => congr_arg _ (Finset.sum_congr rfl fun i _ => by rw [hPinv i])
    rw [hsum]; exact Finset.sum_eq_zero fun j _ => by rw [hNz j, mul_zero]
  · rintro ⟨hMK, hMz⟩
    refine ⟨lrMapP2 P⁻¹ Q⁻¹ M, ⟨?_, ?_⟩, ?_⟩
    · change lrMapP2 P Q (lrMapP2 P⁻¹ Q⁻¹ M) ∈ K
      rw [lrMapP2_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMapP2_one]; exact hMK
    · intro j
      have hsum : (∑ i : Fin 3, z i * lrMapP2 P⁻¹ Q⁻¹ M (i, j)) =
          ∑ b : Fin 3, Q⁻¹ j b * (∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * M (a, b)) := by
        simp only [lrMapP2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Fin.sum_univ_three]; ring
      rw [hsum]; exact Finset.sum_eq_zero fun b _ => by rw [hMz b, mul_zero]
    · rw [lrMapP2_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMapP2_one]

private lemma poly_eq_zero_of_eval_zero_off_delta_p2 (Δ P : Polynomial ℂ) (hΔ0 : Δ.eval 0 = 1)
    (hvan : ∀ t : ℂ, Δ.eval t ≠ 0 → P.eval t = 0) : P = 0 := by
  have hmul : P * Δ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot (P * Δ)
    refine Set.infinite_univ.mono fun t _ => ?_
    change (P * Δ).IsRoot t
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
    by_cases h0 : Δ.eval t = 0
    · rw [h0, mul_zero]
    · rw [hvan t h0, zero_mul]
  have hΔne : Δ ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hΔ0; exact zero_ne_one hΔ0
  exact (mul_eq_zero.mp hmul).resolve_right hΔne

private lemma rank1_cramer_pullback_p2 (K : Submodule ℂ (TwoQudit 3))
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hres :
      (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ K.comap (lrMapP2 P Q) ≤ tensorSubspace S ⊤) ∨
      (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ K.comap (lrMapP2 P Q)) ∨
      (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
        3 ≤ Module.finrank ℂ ↥(K.comap (lrMapP2 P Q) ⊓ tensorSubspace S Y))) :
    (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ K ≤ tensorSubspace S ⊤) ∨
    (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ K) ∨
    (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
      3 ≤ Module.finrank ℂ ↥(K ⊓ tensorSubspace S Y)) := by
  let eP : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
    { toFun := P.mulVecLin, invFun := P⁻¹.mulVecLin,
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP],
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP],
      map_add' := map_add _, map_smul' := map_smul _ }
  let eQ : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
    { toFun := Q.mulVecLin, invFun := Q⁻¹.mulVecLin,
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ],
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ],
      map_add' := map_add _, map_smul' := map_smul _ }
  let eLR := lrEquivP2 P Q hP hQ
  have hmap_ten : ∀ (S Y : Submodule ℂ (Qudit 3)) (M : TwoQudit 3),
      M ∈ tensorSubspace S Y → lrMapP2 P Q M ∈ tensorSubspace (S.map eP.toLinearMap) (Y.map eQ.toLinearMap) := by
    intro S Y M hM; rw [mem_tensorSubspace_iff_slices] at hM ⊢
    refine ⟨fun b => ?_, fun a => ?_⟩
    · have heq : (fun a => lrMapP2 P Q M (a, b)) = ∑ j : Fin 3, Q b j • eP (fun i => M (i, j)) := by
        ext a; simp only [lrMapP2, LinearMap.coe_mk, AddHom.coe_mk, eP, LinearEquiv.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      rw [heq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨_, hM.1 j, rfl⟩
    · have heq : (fun b => lrMapP2 P Q M (a, b)) = ∑ i : Fin 3, P a i • eQ (fun j => M (i, j)) := by
        ext b; simp only [lrMapP2, LinearMap.coe_mk, AddHom.coe_mk, eQ, LinearEquiv.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨_, hM.2 i, rfl⟩
  rcases hres with ⟨S, hdimS, hsub⟩ | ⟨X, hdimX, v₀, hv₀, hXv⟩ | ⟨S, Y, hdimS, hdimY, h3⟩
  · left; refine ⟨S.map eP.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hdimS], fun M hM => ?_⟩
    have hMinv : lrMapP2 P⁻¹ Q⁻¹ M ∈ K.comap (lrMapP2 P Q) := by
      change lrMapP2 P Q (lrMapP2 P⁻¹ Q⁻¹ M) ∈ K
      rw [lrMapP2_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMapP2_one]; exact hM
    have h1 := hmap_ten S ⊤ _ (hsub hMinv)
    rw [lrMapP2_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMapP2_one] at h1
    have htop : (⊤ : Submodule ℂ (Qudit 3)).map eQ.toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro v _; exact ⟨eQ.symm v, trivial, eQ.apply_symm_apply v⟩
    rwa [htop] at h1
  · right; left
    refine ⟨X.map eP.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hdimX], eQ v₀,
      fun h0 => hv₀ (eQ.injective (by rw [h0, map_zero])), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hXv x hx; change lrMapP2 P Q (tensorVecQ x v₀) ∈ K at h1
    rwa [lrMapP2_tensorVecQ] at h1
  · right; right
    refine ⟨S.map eP.toLinearMap, Y.map eQ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hdimS],
      by rw [LinearEquiv.finrank_map_eq, hdimY], ?_⟩
    have hle : (K.comap (lrMapP2 P Q) ⊓ tensorSubspace S Y).map eLR.toLinearMap ≤
        K ⊓ tensorSubspace (S.map eP.toLinearMap) (Y.map eQ.toLinearMap) := by
      rintro _ ⟨M, ⟨hMK', hMSY⟩, rfl⟩
      exact ⟨hMK', hmap_ten S Y M hMSY⟩
    have hfin := Submodule.finrank_mono hle
    rw [LinearEquiv.finrank_map_eq] at hfin; omega

private lemma rank1_cramer_canon_p2 (K' : Submodule ℂ (TwoQudit 3))
    (hdim' : Module.finrank ℂ K' = 4)
    (hKz' : KzP2 K' (Pi.single 2 1) = Submodule.span ℂ {(fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0)}) :
    let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
    ∃ M1 M2 M3 : TwoQudit 3,
      M1 ∈ K' ∧ M2 ∈ K' ∧ M3 ∈ K' ∧
      M1 (0, 0) = 0 ∧ M2 (0, 0) = 0 ∧ M3 (0, 0) = 0 ∧
      (∀ b : Fin 3, M1 (2, b) = if b = 0 then 1 else 0) ∧
      (∀ b : Fin 3, M2 (2, b) = if b = 1 then 1 else 0) ∧
      (∀ b : Fin 3, M3 (2, b) = if b = 2 then 1 else 0) ∧
      LinearIndependent ℂ ![E00, M1, M2, M3] ∧
      K' = Submodule.span ℂ {E00, M1, M2, M3} := by
  let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
  let row2 : K' →ₗ[ℂ] Qudit 3 :=
    { toFun := fun M b => M.val (2, b), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_eq : (LinearMap.ker row2).map K'.subtype = KzP2 K' (Pi.single 2 1) := by
    ext M; simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨N, hN⟩, hN2, rfl⟩; refine ⟨hN, fun b => ?_⟩
      have hb := congr_fun hN2 b; simp [Fin.sum_univ_three, row2] at hb ⊢; exact hb
    · rintro ⟨hMK, hM2⟩; refine ⟨⟨M, hMK⟩, ?_, rfl⟩
      ext b; have hb := hM2 b; simp [Fin.sum_univ_three, row2] at hb ⊢; exact hb
  have hker_dim' : Module.finrank ℂ (LinearMap.ker row2) = 1 := by
    have h1 := (Submodule.equivMapOfInjective K'.subtype Subtype.val_injective (LinearMap.ker row2)).finrank_eq
    rw [hker_eq, hKz', finrank_span_singleton (fun h0 => by have := congr_fun h0 (0, 0); simp at this)] at h1
    exact h1
  have hsurj : Function.Surjective row2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker row2
    rw [hdim', hker_dim'] at hrn
    have htop : LinearMap.range row2 = ⊤ := Submodule.eq_top_of_finrank_eq (by simp; omega)
    exact LinearMap.range_eq_top.mp htop
  have hE00_K' : E00 ∈ K' := (hKz'.symm ▸ Submodule.subset_span rfl : E00 ∈ KzP2 K' (Pi.single 2 1)).1
  obtain ⟨M1a, hM1a⟩ := hsurj (Pi.single 0 1)
  obtain ⟨M2a, hM2a⟩ := hsurj (Pi.single 1 1)
  obtain ⟨M3a, hM3a⟩ := hsurj (Pi.single 2 1)
  let M1 := M1a.val - M1a.val (0, 0) • E00
  let M2 := M2a.val - M2a.val (0, 0) • E00
  let M3 := M3a.val - M3a.val (0, 0) • E00
  have hM1_m : M1 ∈ K' := K'.sub_mem M1a.2 (K'.smul_mem _ hE00_K')
  have hM2_m : M2 ∈ K' := K'.sub_mem M2a.2 (K'.smul_mem _ hE00_K')
  have hM3_m : M3 ∈ K' := K'.sub_mem M3a.2 (K'.smul_mem _ hE00_K')
  have hM1_2 : ∀ b, M1 (2, b) = if b = 0 then 1 else 0 := fun b => by
    have := congr_fun hM1a b; simpa [M1, E00, row2, Pi.single_apply] using this
  have hM2_2 : ∀ b, M2 (2, b) = if b = 1 then 1 else 0 := fun b => by
    have := congr_fun hM2a b; simpa [M2, E00, row2, Pi.single_apply] using this
  have hM3_2 : ∀ b, M3 (2, b) = if b = 2 then 1 else 0 := fun b => by
    have := congr_fun hM3a b; simpa [M3, E00, row2, Pi.single_apply] using this
  have hli : LinearIndependent ℂ ![E00, M1, M2, M3] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_four, E00, M1, M2, M3] using congr_fun hc (0, 0)
    · simpa [Fin.sum_univ_four, E00, hM1_2 0, hM2_2 0, hM3_2 0] using congr_fun hc (2, 0)
    · simpa [Fin.sum_univ_four, E00, hM1_2 1, hM2_2 1, hM3_2 1] using congr_fun hc (2, 1)
    · simpa [Fin.sum_univ_four, E00, hM1_2 2, hM2_2 2, hM3_2 2] using congr_fun hc (2, 2)
  have hsp : K' = Submodule.span ℂ {E00, M1, M2, M3} := by
    have hle : Submodule.span ℂ {E00, M1, M2, M3} ≤ K' := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hset : Submodule.span ℂ {E00, M1, M2, M3} = Submodule.span ℂ (Set.range ![E00, M1, M2, M3]) := by
      congr 1; exact range_vec4_p2 _ _ _ _
    rw [hset, finrank_span_eq_card hli, hdim']; simp
  exact ⟨M1, M2, M3, hM1_m, hM2_m, hM3_m, by simp [M1, E00], by simp [M2, E00], by simp [M3, E00],
    hM1_2, hM2_2, hM3_2, hli, hsp⟩

private lemma rank1_cramer_minors_p2 (K' : Submodule ℂ (TwoQudit 3)) (M1 M2 M3 : TwoQudit 3)
    (hrk' : ∀ z : Qudit 3, Module.finrank ℂ (KzP2 K' z) = 1 → ∀ N ∈ KzP2 K' z, ∃ u v : Qudit 3, N = tensorVecQ u v)
    (hE00 : (fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0) ∈ K')
    (hM1 : M1 ∈ K') (hM2 : M2 ∈ K') (hM3 : M3 ∈ K')
    (h100 : M1 (0, 0) = 0) (h200 : M2 (0, 0) = 0) (h300 : M3 (0, 0) = 0)
    (h12 : ∀ b : Fin 3, M1 (2, b) = if b = 0 then 1 else 0)
    (h22 : ∀ b : Fin 3, M2 (2, b) = if b = 1 then 1 else 0)
    (h32 : ∀ b : Fin 3, M3 (2, b) = if b = 2 then 1 else 0)
    (hsp : K' = Submodule.span ℂ {(fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0), M1, M2, M3})
    (t : ℂ) :
    let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
    let a1 := M1 (0, 1); let b1 := M1 (0, 2); let a2 := M2 (0, 1); let b2 := M2 (0, 2)
    let a3 := M3 (0, 1); let b3 := M3 (0, 2)
    let Δ := (1 + t * a2) * (1 + t * b3) - t ^ 2 * a3 * b2
    Δ ≠ 0 →
    let x0 := Δ
    let x1 := -t * Δ
    let x2 := t ^ 2 * (a1 * (1 + t * b3) - t * a3 * b1)
    let x3 := t ^ 2 * (b1 * (1 + t * a2) - t * a1 * b2)
    let Nt : TwoQudit 3 := x0 • E00 + x1 • M1 + x2 • M2 + x3 • M3
    ∀ r1 r2 c1 c2 : Fin 3, Nt (r1, c1) * Nt (r2, c2) - Nt (r1, c2) * Nt (r2, c1) = 0 := by
  intro E00 a1 b1 a2 b2 a3 b3 Δ hΔ x0 x1 x2 x3 Nt r1 r2 c1 c2
  let zt : Qudit 3 := fun i => if i = 0 then t else if i = 2 then 1 else 0
  have hNt_mem : Nt ∈ KzP2 K' zt := by
    refine ⟨K'.add_mem (K'.add_mem (K'.add_mem (K'.smul_mem _ hE00) (K'.smul_mem _ hM1)) (K'.smul_mem _ hM2)) (K'.smul_mem _ hM3), fun b => ?_⟩
    rw [Fin.sum_univ_three]
    have hz0 : zt 0 = t := rfl; have hz1 : zt 1 = 0 := rfl; have hz2 : zt 2 = 1 := rfl
    rw [hz0, hz1, hz2, zero_mul, add_zero, one_mul]
    fin_cases b
    · have h0 : Nt (0, 0) = x0 := by simp [Nt, E00, h100, h200, h300]
      have h2 : Nt (2, 0) = x1 := by simp [Nt, E00, h12 0, h22 0, h32 0]
      change t * Nt (0, 0) + Nt (2, 0) = 0; rw [h0, h2]; dsimp [x0, x1]; ring
    · have h0 : Nt (0, 1) = x1 * a1 + x2 * a2 + x3 * a3 := by simp [Nt, E00, a1, a2, a3]
      have h2 : Nt (2, 1) = x2 := by simp [Nt, E00, h12 1, h22 1, h32 1]
      change t * Nt (0, 1) + Nt (2, 1) = 0; rw [h0, h2]; dsimp [x1, x2, x3, Δ]; ring
    · have h0 : Nt (0, 2) = x1 * b1 + x2 * b2 + x3 * b3 := by simp [Nt, E00, b1, b2, b3]
      have h2 : Nt (2, 2) = x3 := by simp [Nt, E00, h12 2, h22 2, h32 2]
      change t * Nt (0, 2) + Nt (2, 2) = 0; rw [h0, h2]; dsimp [x1, x2, x3, Δ]; ring
  have hNt_ne : Nt ≠ 0 := fun h0 => hΔ (by
    have := congr_fun h0 (0, 0); simpa [Nt, E00, h100, h200, h300, x0] using this)
  have hdim_zt : Module.finrank ℂ (KzP2 K' zt) = 1 := by
    let ev00 : KzP2 K' zt →ₗ[ℂ] ℂ :=
      { toFun := fun M => M.val (0, 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev_inj : Function.Injective ev00 := by
      rw [injective_iff_map_eq_zero]; intro ⟨M, hMK, hMz⟩ hM00
      have hM_comb : M = M (0, 0) • E00 + M (2, 0) • M1 + M (2, 1) • M2 + M (2, 2) • M3 := by
        have hex : ∃ y0 y1 y2 y3 : ℂ, M = y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3 := by
          rw [hsp] at hMK
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hMK
          · rintro _ (rfl | rfl | rfl | rfl)
            · exact ⟨1, 0, 0, 0, by simp [E00]⟩
            · exact ⟨0, 1, 0, 0, by simp⟩
            · exact ⟨0, 0, 1, 0, by simp⟩
            · exact ⟨0, 0, 0, 1, by simp⟩
          · exact ⟨0, 0, 0, 0, by simp⟩
          · rintro _ _ _ _ ⟨a0, b0, c0, d0, rfl⟩ ⟨a0', b0', c0', d0', rfl⟩
            exact ⟨a0 + a0', b0 + b0', c0 + c0', d0 + d0', by ext p; simp; ring⟩
          · rintro α _ _ ⟨a0, b0, c0, d0, rfl⟩
            exact ⟨α * a0, α * b0, α * c0, α * d0, by ext p; simp; ring⟩
        rcases hex with ⟨y0, y1, y2, y3, rfl⟩
        have e00 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (0, 0) = y0 := by simp [E00, h100, h200, h300]
        have e20 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (2, 0) = y1 := by simp [E00, h12 0, h22 0, h32 0]
        have e21 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (2, 1) = y2 := by simp [E00, h12 1, h22 1, h32 1]
        have e22 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (2, 2) = y3 := by simp [E00, h12 2, h22 2, h32 2]
        rw [e00, e20, e21, e22]
      have hz0' := hMz 0; have hz1' := hMz 1; have hz2' := hMz 2
      simp only [Fin.sum_univ_three, zt, ite_true, ite_false, Fin.reduceEq,
        zero_mul, one_mul, add_zero] at hz0' hz1' hz2'
      have hM20 : M (2, 0) = 0 := by change M (0, 0) = 0 at hM00; rw [hM00, mul_zero, zero_add] at hz0'; exact hz0'
      have hM01 : M (0, 1) = M (2, 1) * a2 + M (2, 2) * a3 := by
        have := congr_fun hM_comb (0, 1); simp [E00, show M (0, 0) = 0 from hM00, hM20] at this; exact this
      have hM02 : M (0, 2) = M (2, 1) * b2 + M (2, 2) * b3 := by
        have := congr_fun hM_comb (0, 2); simp [E00, show M (0, 0) = 0 from hM00, hM20] at this; exact this
      rw [hM01] at hz1'; rw [hM02] at hz2'
      have hM21 : M (2, 1) = 0 := (mul_eq_zero.mp (show Δ * M (2, 1) = 0 by
        dsimp [Δ]; linear_combination (1 + t * b3) * hz1' - (t * a3) * hz2')).resolve_left hΔ
      have hM22 : M (2, 2) = 0 := (mul_eq_zero.mp (show Δ * M (2, 2) = 0 by
        dsimp [Δ]; linear_combination -(t * b2) * hz1' + (1 + t * a2) * hz2')).resolve_left hΔ
      apply Subtype.ext; change M = 0; rw [hM_comb, show M (0, 0) = 0 from hM00, hM20, hM21, hM22]; simp
    have hle1 : Module.finrank ℂ (KzP2 K' zt) ≤ 1 := by
      have := LinearMap.finrank_le_finrank_of_injective hev_inj; simpa using this
    have hge1 : 1 ≤ Module.finrank ℂ (KzP2 K' zt) := by
      have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hNt_mem))
      rw [finrank_span_singleton hNt_ne] at h1; exact h1
    omega
  obtain ⟨u, v, huv⟩ := hrk' zt hdim_zt Nt hNt_mem
  rw [huv]; simp only [tensorVecQ]; ring

/-- Univariate Polynomial Cramer Rank-1 Classification for 4-dim subspaces of `M_3(ℂ)`. -/
private lemma rank1_cramer_classify_p2 (K : Submodule ℂ (TwoQudit 3))
    (hdimK : Module.finrank ℂ K = 4)
    (hz₀ : ∃ z₀ : Qudit 3, Module.finrank ℂ (KzP2 K z₀) = 1)
    (hrk1 : ∀ z : Qudit 3, Module.finrank ℂ (KzP2 K z) = 1 → ∀ N ∈ KzP2 K z, ∃ u v : Qudit 3, N = tensorVecQ u v) :
    (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ K ≤ tensorSubspace S ⊤) ∨
    (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ K) ∨
    (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
      3 ≤ Module.finrank ℂ ↥(K ⊓ tensorSubspace S Y)) := by
  classical
  rcases hz₀ with ⟨z₀, hz₀_dim⟩
  have hz₀_pos : 0 < Module.finrank ℂ (KzP2 K z₀) := by omega
  rw [Module.finrank_pos_iff] at hz₀_pos
  obtain ⟨⟨N₀, hN₀_mem⟩, hN₀_ne⟩ := exists_ne (0 : KzP2 K z₀)
  have hN₀_ne0 : N₀ ≠ 0 := fun h0 => hN₀_ne (Subtype.ext h0)
  obtain ⟨u₀, v₀, hN₀_eq⟩ := hrk1 z₀ hz₀_dim N₀ hN₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 => hN₀_ne0 (by rw [hN₀_eq, h0]; ext ⟨a, b⟩; simp [tensorVecQ])
  have hv₀_ne : v₀ ≠ 0 := fun h0 => hN₀_ne0 (by rw [hN₀_eq, h0]; ext ⟨a, b⟩; simp [tensorVecQ])
  have hz₀_ne : z₀ ≠ 0 := fun h0 => by
    have heq : KzP2 K z₀ = K := by ext M; simp [KzP2, h0]
    rw [heq, hdimK] at hz₀_dim; omega
  have hzu₀ : z₀ ⬝ᵥ u₀ = 0 := by
    have hex_b : ∃ b : Fin 3, v₀ b ≠ 0 := by by_contra hall; push Not at hall; exact hv₀_ne (funext hall)
    rcases hex_b with ⟨b, hb⟩
    have h1 := hN₀_mem.2 b; rw [hN₀_eq] at h1
    have h2 : (∑ a : Fin 3, z₀ a * (u₀ a * v₀ b)) = (z₀ ⬝ᵥ u₀) * v₀ b := by
      simp only [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_right hb
  let zFun : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun x => z₀ ⬝ᵥ x, map_add' := fun _ _ => dotProduct_add _ _ _, map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hzFun_surj : Function.Surjective zFun := by
    have hex_a : ∃ a : Fin 3, z₀ a ≠ 0 := by by_contra hall; push Not at hall; exact hz₀_ne (funext hall)
    rcases hex_a with ⟨a, ha⟩
    intro c; refine ⟨(c * (z₀ a)⁻¹) • Pi.single a 1, ?_⟩
    simp only [zFun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, mul_one]; field_simp [ha]
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hker_dim : Module.finrank ℂ (LinearMap.ker zFun) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker zFun
    rw [LinearMap.range_eq_top.mpr hzFun_surj, finrank_top] at hrn; simp at hrn; omega
  have hex_u1 : ∃ u₁ ∈ LinearMap.ker zFun, u₁ ∉ Submodule.span ℂ {u₀} := by
    by_contra hall; push Not at hall
    have hle : LinearMap.ker zFun ≤ Submodule.span ℂ {u₀} := fun x hx => hall x hx
    have := Submodule.finrank_mono hle; rw [finrank_span_singleton hu₀_ne, hker_dim] at this; omega
  rcases hex_u1 with ⟨u₁, hu₁_ker, hu₁_not⟩
  obtain ⟨u₂, hu₂_eq⟩ := hzFun_surj 1
  have hP0_li : LinearIndependent ℂ ![u₀, u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc2 : c 2 = 0 := by
      have h1 := congr_arg zFun hc
      rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, map_zero] at h1
      have hz0' : zFun (![u₀, u₁, u₂] 0) = 0 := hzu₀
      have hz1' : zFun (![u₀, u₁, u₂] 1) = 0 := hu₁_ker
      have hz2' : zFun (![u₀, u₁, u₂] 2) = 1 := hu₂_eq
      rw [hz0', hz1', hz2'] at h1; simpa using h1
    have hc1 : c 1 = 0 := by
      by_contra h1ne; apply hu₁_not
      rw [Submodule.mem_span_singleton]; refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      ext i; have hi := congr_fun hc i
      simp only [Fin.sum_univ_three, hc2, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
      apply mul_left_cancel₀ h1ne; field_simp [h1ne]; linear_combination -hi
    have hc0 : c 0 = 0 := by
      simp only [Fin.sum_univ_three, hc1, hc2, zero_smul, add_zero, Matrix.cons_val_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hu₀_ne
    intro i; fin_cases i <;> assumption
  let P₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![u₀, u₁, u₂] j) i
  have hP₀ : IsUnit P₀.det := isUnit_det_of_cols_li u₀ u₁ u₂ hP0_li
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({v₀} : Set (Qudit 3)))
  have hdimVc : Module.finrank ℂ Vc = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVc
    rw [finrank_span_singleton hv₀_ne] at hsum; simp at hsum; omega
  let bVc : Module.Basis (Fin 2) ℂ Vc := Module.finBasisOfFinrankEq ℂ Vc hdimVc
  have hQ0_li : LinearIndependent ℂ ![v₀, (bVc 0).val, (bVc 1).val] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmem : c 0 • v₀ ∈ Submodule.span ℂ ({v₀} : Set (Qudit 3)) ⊓ Vc := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      have heq : c 0 • v₀ = (-c 1) • (bVc 0).val + (-c 2) • (bVc 1).val := by
        ext i; have hi := congr_fun hc i
        have hv0 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 0 = v₀ := rfl
        have hv1 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 1 = (bVc 0).val := rfl
        have hv2 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 2 = (bVc 1).val := rfl
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv0, hv1, hv2] at hi ⊢
        linear_combination hi
      rw [heq]; exact Vc.add_mem (Vc.smul_mem _ (bVc 0).2) (Vc.smul_mem _ (bVc 1).2)
    rw [hVc.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hv₀_ne
    have h12 : ∀ j : Fin 2, (![c 1, c 2] j) = 0 :=
      Fintype.linearIndependent_iff.mp bVc.linearIndependent ![c 1, c 2] (Subtype.ext (by
        simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add, Matrix.cons_val_one, Matrix.cons_val_two] at hc
        simpa [Fin.sum_univ_two] using hc))
    intro i; fin_cases i; exact hc0; exact h12 0; exact h12 1
  let Q₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v₀, (bVc 0).val, (bVc 1).val] j) i
  have hQ₀ : IsUnit Q₀.det := isUnit_det_of_cols_li _ _ _ hQ0_li
  refine rank1_cramer_pullback_p2 K P₀ Q₀ hP₀ hQ₀ ?_
  let K₁ : Submodule ℂ (TwoQudit 3) := K.comap (lrMapP2 P₀ Q₀)
  have hdimK₁ : Module.finrank ℂ K₁ = 4 := by
    have heq : K₁ = K.map (lrEquivP2 P₀ Q₀ hP₀ hQ₀).symm.toLinearMap := by
      ext M; simp only [K₁, Submodule.mem_comap, Submodule.mem_map]
      constructor
      · intro hM; exact ⟨lrMapP2 P₀ Q₀ M, hM, (lrEquivP2 P₀ Q₀ hP₀ hQ₀).left_inv M⟩
      · rintro ⟨N, hN, rfl⟩; change lrMapP2 P₀ Q₀ ((lrEquivP2 P₀ Q₀ hP₀ hQ₀).symm N) ∈ K
        rw [show lrMapP2 P₀ Q₀ ((lrEquivP2 P₀ Q₀ hP₀ hQ₀).symm N) = N from (lrEquivP2 P₀ Q₀ hP₀ hQ₀).apply_symm_apply N]; exact hN
    rw [heq, LinearEquiv.finrank_map_eq, hdimK]
  have hrk1_1 : ∀ z : Qudit 3, Module.finrank ℂ (KzP2 K₁ z) = 1 → ∀ N ∈ KzP2 K₁ z, ∃ u v : Qudit 3, N = tensorVecQ u v := by
    intro z hdimz N hN
    have hmap := KzP2_comap_lrEquiv K P₀ Q₀ hP₀ hQ₀ z
    have hdim_img : Module.finrank ℂ (KzP2 K (P₀⁻¹ᵀ *ᵥ z)) = 1 := by
      rw [← hmap]; change Module.finrank ℂ ↥((KzP2 K₁ z).map (lrEquivP2 P₀ Q₀ hP₀ hQ₀).toLinearMap) = 1
      rw [LinearEquiv.finrank_map_eq, hdimz]
    have hmem_img : lrMapP2 P₀ Q₀ N ∈ KzP2 K (P₀⁻¹ᵀ *ᵥ z) := hmap ▸ ⟨N, hN, rfl⟩
    obtain ⟨u, v, huv⟩ := hrk1 (P₀⁻¹ᵀ *ᵥ z) hdim_img (lrMapP2 P₀ Q₀ N) hmem_img
    refine ⟨P₀⁻¹ *ᵥ u, Q₀⁻¹ *ᵥ v, ?_⟩
    have h1 := congr_arg (lrMapP2 P₀⁻¹ Q₀⁻¹) huv
    rw [lrMapP2_comp, Matrix.nonsing_inv_mul _ hP₀, Matrix.nonsing_inv_mul _ hQ₀, lrMapP2_one, lrMapP2_tensorVecQ] at h1
    exact h1
  let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
  have hP0T_z0 : P₀⁻¹ᵀ *ᵥ Pi.single 2 1 = z₀ := by
    have h1 : P₀ᵀ *ᵥ z₀ = Pi.single 2 1 := by
      have hc0 : (![u₀, u₁, u₂] : Fin 3 → Qudit 3) 0 = u₀ := rfl
      have hc1 : (![u₀, u₁, u₂] : Fin 3 → Qudit 3) 1 = u₁ := rfl
      have hc2 : (![u₀, u₁, u₂] : Fin 3 → Qudit 3) 2 = u₂ := rfl
      ext j; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · have h := hzu₀; simp only [dotProduct, Fin.sum_univ_three] at h
        simp only [P₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, hc0, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
        linear_combination h
      · have h : z₀ ⬝ᵥ u₁ = 0 := hu₁_ker; simp only [dotProduct, Fin.sum_univ_three] at h
        simp only [P₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, hc1, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
        linear_combination h
      · have h : z₀ ⬝ᵥ u₂ = 1 := hu₂_eq; simp only [dotProduct, Fin.sum_univ_three] at h
        simp only [P₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, hc2, Pi.single_apply, ↓reduceIte]
        linear_combination h
    rw [← h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hP₀,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hK1_e2_dim : Module.finrank ℂ (KzP2 K₁ (Pi.single 2 1)) = 1 := by
    have hmap := KzP2_comap_lrEquiv K P₀ Q₀ hP₀ hQ₀ (Pi.single 2 1)
    rw [hP0T_z0] at hmap
    have hfin := congr_arg (fun S : Submodule ℂ (TwoQudit 3) => Module.finrank ℂ S) hmap
    change Module.finrank ℂ ↥((KzP2 K₁ (Pi.single 2 1)).map (lrEquivP2 P₀ Q₀ hP₀ hQ₀).toLinearMap) = _ at hfin
    rw [LinearEquiv.finrank_map_eq, hz₀_dim] at hfin; exact hfin
  have hE00_in : E00 ∈ KzP2 K₁ (Pi.single 2 1) := by
    have hten : E00 = tensorVecQ (Pi.single 0 1) (Pi.single 0 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E00, tensorVecQ]
    refine ⟨?_, fun b => by simp [E00, Fin.sum_univ_three]⟩
    change lrMapP2 P₀ Q₀ E00 ∈ K
    rw [hten, lrMapP2_tensorVecQ]
    have hPe0 : P₀ *ᵥ Pi.single 0 1 = u₀ := by ext i; simp [P₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hQe0 : Q₀ *ᵥ Pi.single 0 1 = v₀ := by ext i; simp [Q₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hPe0, hQe0, ← hN₀_eq]; exact hN₀_mem.1
  have hKz1_eq : KzP2 K₁ (Pi.single 2 1) = Submodule.span ℂ {E00} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hE00_in)) ?_).symm
    rw [finrank_span_singleton (fun h0 => by have := congr_fun h0 (0, 0); simp [E00] at this), hK1_e2_dim]
  obtain ⟨M1, M2, M3, hM1, hM2, hM3, h100, h200, h300, h12, h22, h32, hli1, hsp1⟩ :=
    rank1_cramer_canon_p2 K₁ hdimK₁ hKz1_eq
  let a1 := M1 (0, 1); let b1 := M1 (0, 2); let c1 := M1 (1, 0); let d1 := M1 (1, 1); let e1 := M1 (1, 2)
  let a2 := M2 (0, 1); let b2 := M2 (0, 2); let c2 := M2 (1, 0); let d2 := M2 (1, 1); let e2 := M2 (1, 2)
  let a3 := M3 (0, 1); let b3 := M3 (0, 2); let c3 := M3 (1, 0); let d3 := M3 (1, 1); let e3 := M3 (1, 2)
  let Δ1 : Polynomial ℂ :=
    Polynomial.C 1 + Polynomial.C (a2 + b3) * Polynomial.X + Polynomial.C (a2 * b3 - a3 * b2) * Polynomial.X ^ 2
  have hΔ1_eval : ∀ t : ℂ, Δ1.eval t = (1 + t * a2) * (1 + t * b3) - t ^ 2 * a3 * b2 := fun t => by simp [Δ1]; ring
  have hΔ1_0 : Δ1.eval 0 = 1 := by simp [Δ1]
  have hd1_zero : d1 = 0 := by
    let x0p : Polynomial ℂ := Δ1
    let x1p : Polynomial ℂ := -Polynomial.X * Δ1
    let x2p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C a1 * (1 + Polynomial.C b3 * Polynomial.X) - Polynomial.X * Polynomial.C (a3 * b1))
    let x3p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C b1 * (1 + Polynomial.C a2 * Polynomial.X) - Polynomial.X * Polynomial.C (a1 * b2))
    let P : Polynomial ℂ :=
      x0p * (Polynomial.C d1 * x1p + Polynomial.C d2 * x2p + Polynomial.C d3 * x3p) -
      (Polynomial.C a1 * x1p + Polynomial.C a2 * x2p + Polynomial.C a3 * x3p) *
      (Polynomial.C c1 * x1p + Polynomial.C c2 * x2p + Polynomial.C c3 * x3p)
    have hP0 : P = 0 := poly_eq_zero_of_eval_zero_off_delta_p2 Δ1 P hΔ1_0 fun t ht => by
      rw [hΔ1_eval] at ht
      have hmin := rank1_cramer_minors_p2 K₁ M1 M2 M3 hrk1_1 hE00_in.1 hM1 hM2 hM3 h100 h200 h300 h12 h22 h32 hsp1 t ht 0 1 0 1
      simp [h100, h200, h300] at hmin
      simp only [P, x0p, x1p, x2p, x3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ1_eval]
      dsimp only [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
      linear_combination hmin
    have hc1 := congr_arg (fun q : Polynomial ℂ => q.coeff 1) hP0
    have hx0_0 : x0p.coeff 0 = 1 := by simp [x0p, Δ1, Polynomial.mul_coeff_zero]
    have hx1_0 : x1p.coeff 0 = 0 := by simp [x1p, Polynomial.mul_coeff_zero]
    have hx1_1 : x1p.coeff 1 = -1 := by
      rw [show x1p = -Polynomial.X * Δ1 from rfl, poly_coeff_one_mul_p2]; simp [Δ1, Polynomial.mul_coeff_zero]
    have hx2_0 : x2p.coeff 0 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one_p2.1, zero_mul]
    have hx2_1 : x2p.coeff 1 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul_p2,
        poly_X_sq_coeff_zero_one_p2.1, poly_X_sq_coeff_zero_one_p2.2]; ring
    have hx3_0 : x3p.coeff 0 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one_p2.1, zero_mul]
    have hx3_1 : x3p.coeff 1 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul_p2,
        poly_X_sq_coeff_zero_one_p2.1, poly_X_sq_coeff_zero_one_p2.2]; ring
    have hcoeff1 : P.coeff 1 = -d1 := by
      simp only [P, Polynomial.coeff_sub, poly_coeff_one_mul_p2, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, hx0_0, hx1_0, hx1_1, hx2_0, hx2_1, hx3_0, hx3_1]
      ring
    rw [hcoeff1, Polynomial.coeff_zero] at hc1; linear_combination -hc1
  have he1_zero : e1 = 0 := by
    let x0p : Polynomial ℂ := Δ1
    let x1p : Polynomial ℂ := -Polynomial.X * Δ1
    let x2p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C a1 * (1 + Polynomial.C b3 * Polynomial.X) - Polynomial.X * Polynomial.C (a3 * b1))
    let x3p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C b1 * (1 + Polynomial.C a2 * Polynomial.X) - Polynomial.X * Polynomial.C (a1 * b2))
    let P : Polynomial ℂ :=
      x0p * (Polynomial.C e1 * x1p + Polynomial.C e2 * x2p + Polynomial.C e3 * x3p) -
      (Polynomial.C b1 * x1p + Polynomial.C b2 * x2p + Polynomial.C b3 * x3p) *
      (Polynomial.C c1 * x1p + Polynomial.C c2 * x2p + Polynomial.C c3 * x3p)
    have hP0 : P = 0 := poly_eq_zero_of_eval_zero_off_delta_p2 Δ1 P hΔ1_0 fun t ht => by
      rw [hΔ1_eval] at ht
      have hmin := rank1_cramer_minors_p2 K₁ M1 M2 M3 hrk1_1 hE00_in.1 hM1 hM2 hM3 h100 h200 h300 h12 h22 h32 hsp1 t ht 0 1 0 2
      simp [h100, h200, h300] at hmin
      simp only [P, x0p, x1p, x2p, x3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ1_eval]
      dsimp only [a1, a2, a3, b1, b2, b3, c1, c2, c3, e1, e2, e3]
      linear_combination hmin
    have hc1 := congr_arg (fun q : Polynomial ℂ => q.coeff 1) hP0
    have hx0_0 : x0p.coeff 0 = 1 := by simp [x0p, Δ1, Polynomial.mul_coeff_zero]
    have hx1_0 : x1p.coeff 0 = 0 := by simp [x1p, Polynomial.mul_coeff_zero]
    have hx1_1 : x1p.coeff 1 = -1 := by
      rw [show x1p = -Polynomial.X * Δ1 from rfl, poly_coeff_one_mul_p2]; simp [Δ1, Polynomial.mul_coeff_zero]
    have hx2_0 : x2p.coeff 0 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one_p2.1, zero_mul]
    have hx2_1 : x2p.coeff 1 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul_p2,
        poly_X_sq_coeff_zero_one_p2.1, poly_X_sq_coeff_zero_one_p2.2]; ring
    have hx3_0 : x3p.coeff 0 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one_p2.1, zero_mul]
    have hx3_1 : x3p.coeff 1 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul_p2,
        poly_X_sq_coeff_zero_one_p2.1, poly_X_sq_coeff_zero_one_p2.2]; ring
    have hcoeff1 : P.coeff 1 = -e1 := by
      simp only [P, Polynomial.coeff_sub, poly_coeff_one_mul_p2, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, hx0_0, hx1_0, hx1_1, hx2_0, hx2_1, hx3_0, hx3_1]
      ring
    rw [hcoeff1, Polynomial.coeff_zero] at hc1; linear_combination -hc1
  by_cases hab1 : a1 = 0 ∧ b1 = 0
  · right; left
    let x₁ : Qudit 3 := ![0, c1, 1]
    let X : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), x₁}
    have hliX : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), x₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      · simpa [Fin.sum_univ_two, x₁] using congr_fun hg 0
      · simpa [Fin.sum_univ_two, x₁] using congr_fun hg 2
    have hdimX : Module.finrank ℂ X = 2 := by
      have hset : X = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), x₁]) := by
        dsimp only [X]; congr 1; exact range_vec2_p2 _ _
      rw [hset, finrank_span_eq_card hliX]; simp
    refine ⟨X, hdimX, Pi.single 0 1, fun h0 => by have := congr_fun h0 0; simp at this, fun x hx => ?_⟩
    rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨α, β, rfl⟩
    have hM1_eq : M1 = tensorVecQ x₁ (Pi.single 0 1) := by
      dsimp only [a1, b1, d1, e1] at hab1 hd1_zero he1_zero
      ext ⟨a, b⟩
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
        simp [tensorVecQ, x₁, h100, hab1.1, hab1.2, hd1_zero, he1_zero, h12 0, h12 1, h12 2, c1]
    have hE00_eq : E00 = tensorVecQ (Pi.single 0 1) (Pi.single 0 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E00, tensorVecQ]
    have heq : tensorVecQ (α • Pi.single 0 1 + β • x₁) (Pi.single 0 1) = α • E00 + β • M1 := by
      rw [hE00_eq, hM1_eq]; ext ⟨a, b⟩; simp [tensorVecQ]; ring
    rw [heq]; exact K₁.add_mem (K₁.smul_mem _ hE00_in.1) (K₁.smul_mem _ hM1)
  · let P₁ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, c1], ![0, 0, 1]]
    have hP₁ : IsUnit P₁.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [P₁]
    let Q₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      if a1 = 0 then ![![1, 0, 0], ![0, 0, 1], ![0, b1, 0]]
      else ![![1, 0, 0], ![0, a1, 0], ![0, b1, 1]]
    have hQ₁ : IsUnit Q₁.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
      by_cases ha : a1 = 0
      · have hb : b1 ≠ 0 := fun hb => hab1 ⟨ha, hb⟩
        simp [Q₁, ha]; exact hb
      · simp [Q₁, ha]
    refine rank1_cramer_pullback_p2 K₁ P₁ Q₁ hP₁ hQ₁ ?_
    let K₂ : Submodule ℂ (TwoQudit 3) := K₁.comap (lrMapP2 P₁ Q₁)
    have hdimK₂ : Module.finrank ℂ K₂ = 4 := by
      have heq : K₂ = K₁.map (lrEquivP2 P₁ Q₁ hP₁ hQ₁).symm.toLinearMap := by
        ext M; simp only [K₂, Submodule.mem_comap, Submodule.mem_map]
        constructor
        · intro hM; exact ⟨lrMapP2 P₁ Q₁ M, hM, (lrEquivP2 P₁ Q₁ hP₁ hQ₁).left_inv M⟩
        · rintro ⟨N, hN, rfl⟩; change lrMapP2 P₁ Q₁ ((lrEquivP2 P₁ Q₁ hP₁ hQ₁).symm N) ∈ K₁
          rw [show lrMapP2 P₁ Q₁ ((lrEquivP2 P₁ Q₁ hP₁ hQ₁).symm N) = N from (lrEquivP2 P₁ Q₁ hP₁ hQ₁).apply_symm_apply N]; exact hN
      rw [heq, LinearEquiv.finrank_map_eq, hdimK₁]
    have hrk1_2 : ∀ z : Qudit 3, Module.finrank ℂ (KzP2 K₂ z) = 1 → ∀ N ∈ KzP2 K₂ z, ∃ u v : Qudit 3, N = tensorVecQ u v := by
      intro z hdimz N hN
      have hmap := KzP2_comap_lrEquiv K₁ P₁ Q₁ hP₁ hQ₁ z
      have hdim_img : Module.finrank ℂ (KzP2 K₁ (P₁⁻¹ᵀ *ᵥ z)) = 1 := by
        rw [← hmap]; change Module.finrank ℂ ↥((KzP2 K₂ z).map (lrEquivP2 P₁ Q₁ hP₁ hQ₁).toLinearMap) = 1
        rw [LinearEquiv.finrank_map_eq, hdimz]
      have hmem_img : lrMapP2 P₁ Q₁ N ∈ KzP2 K₁ (P₁⁻¹ᵀ *ᵥ z) := hmap ▸ ⟨N, hN, rfl⟩
      obtain ⟨u, v, huv⟩ := hrk1_1 (P₁⁻¹ᵀ *ᵥ z) hdim_img (lrMapP2 P₁ Q₁ N) hmem_img
      refine ⟨P₁⁻¹ *ᵥ u, Q₁⁻¹ *ᵥ v, ?_⟩
      have h1 := congr_arg (lrMapP2 P₁⁻¹ Q₁⁻¹) huv
      rw [lrMapP2_comp, Matrix.nonsing_inv_mul _ hP₁, Matrix.nonsing_inv_mul _ hQ₁, lrMapP2_one, lrMapP2_tensorVecQ] at h1
      exact h1
    have hP1T_e2 : P₁⁻¹ᵀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
      have h1 : P₁ᵀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
        have hP1_2 : P₁ 2 = ![(0 : ℂ), 0, 1] := rfl
        have h001_0 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 0 = 0 := rfl
        have h001_1 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 1 = 0 := rfl
        have h001_2 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 2 = 1 := rfl
        ext j; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hP1_2, h001_0, h001_1, h001_2]
      calc P₁⁻¹ᵀ *ᵥ Pi.single 2 1
          = P₁⁻¹ᵀ *ᵥ (P₁ᵀ *ᵥ Pi.single 2 1) := by rw [h1]
        _ = (P₁ * P₁⁻¹)ᵀ *ᵥ Pi.single 2 1 := by rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
        _ = Pi.single 2 1 := by rw [Matrix.mul_nonsing_inv _ hP₁, Matrix.transpose_one, Matrix.one_mulVec]
    have hE00_fix : lrMapP2 P₁ Q₁ E00 = E00 := by
      by_cases ha : a1 = 0 <;>
      (ext ⟨a, b⟩
       rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
       rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
         simp [lrMapP2, P₁, Q₁, ha, E00, Fin.sum_univ_three])
    have hKz2_eq : KzP2 K₂ (Pi.single 2 1) = Submodule.span ℂ {E00} := by
      have hmap := KzP2_comap_lrEquiv K₁ P₁ Q₁ hP₁ hQ₁ (Pi.single 2 1)
      rw [hP1T_e2, hKz1_eq] at hmap
      ext M; constructor
      · intro hM
        have h1 : lrMapP2 P₁ Q₁ M ∈ Submodule.span ℂ {E00} := hmap ▸ ⟨M, hM, rfl⟩
        rw [Submodule.mem_span_singleton] at h1 ⊢; rcases h1 with ⟨α, hα⟩
        have hEq : lrMapP2 P₁ Q₁ (α • E00) = lrMapP2 P₁ Q₁ M := by rw [map_smul, hE00_fix, hα]
        exact ⟨α, (lrEquivP2 P₁ Q₁ hP₁ hQ₁).injective hEq⟩
      · intro hM; rw [Submodule.mem_span_singleton] at hM; rcases hM with ⟨α, rfl⟩
        have hE00_2 : E00 ∈ KzP2 K₂ (Pi.single 2 1) := by
          refine ⟨?_, fun b => by simp [E00, Fin.sum_univ_three]⟩
          change lrMapP2 P₁ Q₁ E00 ∈ K₁; rw [hE00_fix]; exact hE00_in.1
        exact (KzP2 K₂ (Pi.single 2 1)).smul_mem α hE00_2
    obtain ⟨N1, N2, N3, hN1, hN2, hN3, hN1_00, hN2_00, hN3_00, hN1_2, hN2_2, hN3_2, hli2, hsp2⟩ :=
      rank1_cramer_canon_p2 K₂ hdimK₂ hKz2_eq
    let E01_20 : TwoQudit 3 := fun p => (if p = (0, 1) then 1 else 0) + (if p = (2, 0) then 1 else 0)
    have hE01_20_in : E01_20 ∈ K₂ := by
      change lrMapP2 P₁ Q₁ E01_20 ∈ K₁
      have heq : lrMapP2 P₁ Q₁ E01_20 = M1 := by
        have hd1' : M1 (1, 1) = 0 := hd1_zero
        have he1' : M1 (1, 2) = 0 := he1_zero
        by_cases ha : a1 = 0
        · have ha' : M1 (0, 1) = 0 := ha
          ext ⟨a, b⟩
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
            simp [lrMapP2, P₁, Q₁, ha, E01_20, Fin.sum_univ_three, h100, h12 0, h12 1, h12 2, hd1', he1', ha',
              show M1 (0, 2) = b1 from rfl, show M1 (1, 0) = c1 from rfl]
        · ext ⟨a, b⟩
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
            simp [lrMapP2, P₁, Q₁, ha, E01_20, Fin.sum_univ_three, h100, h12 0, h12 1, h12 2, hd1', he1',
              show M1 (0, 1) = a1 from rfl, show M1 (0, 2) = b1 from rfl, show M1 (1, 0) = c1 from rfl]
      rw [heq]; exact hM1
    have hN1_eq : N1 = E01_20 := by
      have hdiff : N1 - E01_20 ∈ KzP2 K₂ (Pi.single 2 1) := by
        refine ⟨K₂.sub_mem hN1 hE01_20_in, fun b => ?_⟩
        fin_cases b <;> simp [Fin.sum_univ_three, hN1_2 0, hN1_2 1, hN1_2 2, E01_20]
      rw [hKz2_eq, Submodule.mem_span_singleton] at hdiff; rcases hdiff with ⟨α, hα⟩
      have hα0 : α = 0 := by have := congr_fun hα (0, 0); simpa [E00, hN1_00, E01_20] using this
      rw [hα0, zero_smul] at hα; exact sub_eq_zero.mp hα.symm
    let A2 := N2 (0, 1); let B2 := N2 (0, 2); let C2 := N2 (1, 0); let D2 := N2 (1, 1); let E2 := N2 (1, 2)
    let A3 := N3 (0, 1); let B3 := N3 (0, 2); let C3 := N3 (1, 0); let D3 := N3 (1, 1); let E3 := N3 (1, 2)
    let Δ2 : Polynomial ℂ :=
      Polynomial.C 1 + Polynomial.C (A2 + B3) * Polynomial.X + Polynomial.C (A2 * B3 - A3 * B2) * Polynomial.X ^ 2
    have hΔ2_eval : ∀ t : ℂ, Δ2.eval t = (1 + t * A2) * (1 + t * B3) - t ^ 2 * A3 * B2 := fun t => by simp [Δ2]; ring
    have hΔ2_0 : Δ2.eval 0 = 1 := by simp [Δ2]
    have hE00_K2 : E00 ∈ K₂ := (hKz2_eq.symm ▸ Submodule.subset_span rfl : E00 ∈ KzP2 K₂ (Pi.single 2 1)).1
    let x2q : Polynomial ℂ := Polynomial.X ^ 2 * (1 + Polynomial.C B3 * Polynomial.X)
    let x3q : Polynomial ℂ := Polynomial.C (-B2) * Polynomial.X ^ 3
    let P11 : Polynomial ℂ :=
      Δ2 * (Polynomial.C D2 * x2q + Polynomial.C D3 * x3q) +
      (Polynomial.X * (1 + Polynomial.C B3 * Polynomial.X)) * (Polynomial.C C2 * x2q + Polynomial.C C3 * x3q)
    have hP11_0 : P11 = 0 := poly_eq_zero_of_eval_zero_off_delta_p2 Δ2 P11 hΔ2_0 fun t ht => by
      rw [hΔ2_eval] at ht
      have hmin := rank1_cramer_minors_p2 K₂ N1 N2 N3 hrk1_2 hE00_K2 hN1 hN2 hN3 hN1_00 hN2_00 hN3_00 hN1_2 hN2_2 hN3_2 hsp2 t ht 0 1 0 1
      rw [hN1_eq] at hmin
      simp [E01_20, hN2_00, hN3_00] at hmin
      simp only [P11, x2q, x3q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]
      dsimp only [A2, B2, C2, D2, A3, B3, C3, D3]
      linear_combination hmin
    have hP11_exp : P11 = Polynomial.C D2 * Polynomial.X ^ 2 +
        Polynomial.C (D2 * (A2 + 2 * B3) - D3 * B2 + C2) * Polynomial.X ^ 3 +
        Polynomial.C (D2 * (A2 * B3 - A3 * B2 + (A2 + B3) * B3) - D3 * B2 * (A2 + B3) + 2 * C2 * B3 - C3 * B2) * Polynomial.X ^ 4 +
        Polynomial.C ((A2 * B3 - A3 * B2) * (D2 * B3 - D3 * B2) + B3 * (C2 * B3 - C3 * B2)) * Polynomial.X ^ 5 := by
      apply Polynomial.funext; intro t
      simp only [P11, x2q, x3q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]; ring
    have hD2 : D2 = 0 := by
      have hc2 := congr_arg (fun q : Polynomial ℂ => q.coeff 2) hP11_0
      rw [hP11_exp, Polynomial.coeff_zero] at hc2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hc2
      exact hc2
    have hC2_eq : C2 = D3 * B2 := by
      have hc3 := congr_arg (fun q : Polynomial ℂ => q.coeff 3) hP11_0
      rw [hP11_exp, hD2, Polynomial.coeff_zero] at hc3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc3
      linear_combination hc3
    let P12 : Polynomial ℂ :=
      Δ2 * (Polynomial.C E2 * x2q + Polynomial.C E3 * x3q) -
      (Polynomial.C B2 * Polynomial.X ^ 2) * (Polynomial.C C2 * x2q + Polynomial.C C3 * x3q)
    have hP12_0 : P12 = 0 := poly_eq_zero_of_eval_zero_off_delta_p2 Δ2 P12 hΔ2_0 fun t ht => by
      rw [hΔ2_eval] at ht
      have hmin := rank1_cramer_minors_p2 K₂ N1 N2 N3 hrk1_2 hE00_K2 hN1 hN2 hN3 hN1_00 hN2_00 hN3_00 hN1_2 hN2_2 hN3_2 hsp2 t ht 0 1 0 2
      rw [hN1_eq] at hmin
      simp [E01_20, hN2_00, hN3_00] at hmin
      simp only [P12, x2q, x3q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]
      dsimp only [A2, B2, C2, E2, A3, B3, C3, E3]
      linear_combination hmin
    have hP12_exp : P12 = Polynomial.C E2 * Polynomial.X ^ 2 +
        Polynomial.C (E2 * (A2 + 2 * B3) - E3 * B2) * Polynomial.X ^ 3 +
        Polynomial.C (E2 * (A2 * B3 - A3 * B2 + (A2 + B3) * B3) - E3 * B2 * (A2 + B3) - B2 * C2) * Polynomial.X ^ 4 +
        Polynomial.C ((A2 * B3 - A3 * B2) * (E2 * B3 - E3 * B2) - B2 * (C2 * B3 - C3 * B2)) * Polynomial.X ^ 5 := by
      apply Polynomial.funext; intro t
      simp only [P12, x2q, x3q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]; ring
    have hE2 : E2 = 0 := by
      have hc2 := congr_arg (fun q : Polynomial ℂ => q.coeff 2) hP12_0
      rw [hP12_exp, Polynomial.coeff_zero] at hc2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hc2
      exact hc2
    have hE3B2 : E3 * B2 = 0 := by
      have hc3 := congr_arg (fun q : Polynomial ℂ => q.coeff 3) hP12_0
      rw [hP12_exp, hE2, Polynomial.coeff_zero] at hc3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc3
      linear_combination -hc3
    have hB2C2 : B2 * C2 = 0 := by
      have hc4 := congr_arg (fun q : Polynomial ℂ => q.coeff 4) hP12_0
      rw [hP12_exp, hE2, Polynomial.coeff_zero] at hc4
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc4
      linear_combination -hc4 - (A2 + B3) * hE3B2
    have hB2sqC3 : B2 ^ 2 * C3 = 0 := by
      have hc5 := congr_arg (fun q : Polynomial ℂ => q.coeff 5) hP12_0
      rw [hP12_exp, hE2, Polynomial.coeff_zero] at hc5
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, zero_add] at hc5
      linear_combination hc5 + (A2 * B3 - A3 * B2) * hE3B2 + B3 * hB2C2
    by_cases hB2 : B2 ≠ 0
    · have hC2 : C2 = 0 := (mul_eq_zero.mp hB2C2).resolve_left hB2
      have hD3 : D3 = 0 := (mul_eq_zero.mp (hC2_eq.symm.trans hC2)).resolve_right hB2
      have hE3 : E3 = 0 := (mul_eq_zero.mp hE3B2).resolve_right hB2
      have hC3 : C3 = 0 := (mul_eq_zero.mp hB2sqC3).resolve_left (pow_ne_zero 2 hB2)
      left
      let S02 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 2 1}
      have hdimS02 : Module.finrank ℂ S02 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 2
        have hset : S02 = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
          dsimp only [S02]; congr 1; exact range_vec2_p2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hrow1_0 : ∀ M ∈ K₂, ∀ b : Fin 3, M (1, b) = 0 := by
        intro M hM; rw [hsp2] at hM
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
        · rintro _ (rfl | rfl | rfl | rfl) b
          · simp
          · rw [hN1_eq]; fin_cases b <;> simp [E01_20]
          · fin_cases b; exact hC2; exact hD2; exact hE2
          · fin_cases b; exact hC3; exact hD3; exact hE3
        · intro _; rfl
        · intro _ _ _ _ h1 h2 b; simp [h1 b, h2 b]
        · intro α _ _ h1 b; simp [h1 b]
      refine ⟨S02, hdimS02, fun M hM => (mem_tensorSubspace_iff_slices S02 ⊤ M).mpr ⟨fun b => ?_, fun _ => trivial⟩⟩
      rw [Submodule.mem_span_pair]; refine ⟨M (0, b), M (2, b), ?_⟩
      ext a; fin_cases a <;> simp [hrow1_0 M hM b]
    · push Not at hB2
      have hC2 : C2 = 0 := by rw [hC2_eq, hB2, mul_zero]
      right; right
      let S02 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 2 1}
      let Y01 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1}
      have hdimS02 : Module.finrank ℂ S02 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 2
        have hset : S02 = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
          dsimp only [S02]; congr 1; exact range_vec2_p2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hdimY01 : Module.finrank ℂ Y01 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 1
        have hset : Y01 = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)]) := by
          dsimp only [Y01]; congr 1; exact range_vec2_p2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hmemS02 : ∀ v : Qudit 3, v 1 = 0 → v ∈ S02 := fun v hv1 => by
        rw [Submodule.mem_span_pair]; refine ⟨v 0, v 2, ?_⟩; ext a; fin_cases a <;> simp [hv1]
      have hmemY01 : ∀ v : Qudit 3, v 2 = 0 → v ∈ Y01 := fun v hv2 => by
        rw [Submodule.mem_span_pair]; refine ⟨v 0, v 1, ?_⟩; ext b; fin_cases b <;> simp [hv2]
      have h3le : Submodule.span ℂ {E00, N1, N2} ≤ K₂ ⊓ tensorSubspace S02 Y01 := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
        · exact ⟨hE00_K2, (mem_tensorSubspace_iff_slices S02 Y01 _).mpr ⟨fun b => hmemS02 _ (by simp [E00]), fun a => hmemY01 _ (by simp [E00])⟩⟩
        · exact ⟨hN1, (mem_tensorSubspace_iff_slices S02 Y01 _).mpr ⟨fun b => hmemS02 _ (by rw [hN1_eq]; simp [E01_20]),
            fun a => hmemY01 _ (by rw [hN1_eq]; simp [E01_20])⟩⟩
        · refine ⟨hN2, (mem_tensorSubspace_iff_slices S02 Y01 _).mpr ⟨fun b => hmemS02 _ ?_, fun a => hmemY01 _ ?_⟩⟩
          · fin_cases b; exact hC2; exact hD2; exact hE2
          · fin_cases a; exact hB2; exact hE2; exact hN2_2 2
      have hli3 : LinearIndependent ℂ ![E00, N1, N2] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h4 := Fintype.linearIndependent_iff.mp hli2 ![c 0, c 1, c 2, 0] (by
          simpa [Fin.sum_univ_four, Fin.sum_univ_three] using hc)
        intro i; fin_cases i; exact h4 0; exact h4 1; exact h4 2
      refine ⟨S02, Y01, hdimS02, hdimY01, ?_⟩
      have hset : Submodule.span ℂ {E00, N1, N2} = Submodule.span ℂ (Set.range ![E00, N1, N2]) := by
        congr 1; exact range_vec3_p2 _ _ _
      have hfin := Submodule.finrank_mono h3le
      rw [hset, finrank_span_eq_card hli3] at hfin; simpa using hfin

/-! #### Structural Classification of `LeftSing3 hDual` (with `dim R = 4, dim G_3(hDual) ≥ 4`) -/

/-- Whenever `dim opKerQ g = 4` and `LeftSing3 g`, `opKerQ g` falls into one of 4 exact structural cases:
    1A (`opKerQ g ≤ S ⊗ ℂ³`), 1B (`ℂ³ ⊗ v₀ ≤ opKerQ g`), 1C (`X ⊗ v₀ ≤ opKerQ g`), or
    1D (`3 ≤ dim(opKerQ g ⊓ S ⊗ Y)`). -/
private lemma leftSing3_dim4_classify (g : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (opKerQ g) = 4) (hL : LeftSing3 g) :
    (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ opKerQ g ≤ tensorSubspace S ⊤) ∨
    (∃ Y : Submodule ℂ (Qudit 3), Module.finrank ℂ Y = 2 ∧ opKerQ g ≤ tensorSubspace ⊤ Y) ∨
    (∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x : Qudit 3, tensorVecQ x v₀ ∈ opKerQ g) ∨
    (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ opKerQ g) ∨
    (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
      3 ≤ Module.finrank ℂ ↥(opKerQ g ⊓ tensorSubspace S Y)) := by
  classical
  have hKz_pos : ∀ z : Qudit 3, 1 ≤ Module.finrank ℂ (KzP2 (opKerQ g) z) := by
    intro z
    let Lz : opKerQ g →ₗ[ℂ] Qudit 3 :=
      { toFun := fun M b => ∑ a : Fin 3, z a * M.val (a, b)
        map_add' := fun _ _ => by ext b; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun α M => by
          ext b; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring }
    have hrn := LinearMap.finrank_range_add_finrank_ker Lz
    have hle3 : Module.finrank ℂ (LinearMap.range Lz) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
    have hker_eq : (LinearMap.ker Lz).map (opKerQ g).subtype = KzP2 (opKerQ g) z := by
      ext M; simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨N, hN⟩, hN0, rfl⟩; exact ⟨hN, fun b => congr_fun hN0 b⟩
      · rintro ⟨hMK, hMz⟩; exact ⟨⟨M, hMK⟩, funext hMz, rfl⟩
    have hfin := (Submodule.equivMapOfInjective (opKerQ g).subtype Subtype.val_injective (LinearMap.ker Lz)).finrank_eq
    rw [hker_eq] at hfin; omega
  by_cases hcase1 : ∀ z : Qudit 3, 2 ≤ Module.finrank ℂ (KzP2 (opKerQ g) z)
  · let bK : Module.Basis (Fin 4) ℂ (opKerQ g) := Module.finBasisOfFinrankEq ℂ (opKerQ g) hdimR
    let F : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ :=
      { toFun := fun z => Matrix.of fun i b => ∑ a : Fin 3, z a * (bK i).val (a, b)
        map_add' := fun _ _ => by ext i b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun α _ => by ext i b; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
    by_cases hrker : ∃ v : Qudit 3, v ≠ 0 ∧ ∀ z : Qudit 3, F z *ᵥ v = 0
    · rcases hrker with ⟨v, hv_ne, hv_ker⟩
      let vf : Qudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun w => v ⬝ᵥ w, map_add' := fun _ _ => dotProduct_add _ _ _,
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      let Y : Submodule ℂ (Qudit 3) := LinearMap.ker vf
      have hdimY : Module.finrank ℂ Y = 2 := by
        have hsurj : Function.Surjective vf := by
          have hex : ∃ b : Fin 3, v b ≠ 0 := by by_contra h0; push Not at h0; exact hv_ne (funext h0)
          rcases hex with ⟨b, hb⟩; intro c; refine ⟨(c * (v b)⁻¹) • Pi.single b 1, ?_⟩
          simp only [vf, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single b]
          · simp only [Pi.single_eq_same, mul_one]; field_simp [hb]
          · intro i _ hi; simp [hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hrn := LinearMap.finrank_range_add_finrank_ker vf
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; dsimp only [Y]; omega
      right; left
      refine ⟨Y, hdimY, fun M hM => (mem_tensorSubspace_iff_slices ⊤ Y M).mpr ⟨fun _ => trivial, fun a => ?_⟩⟩
      change v ⬝ᵥ (fun b => M (a, b)) = 0
      have hM_rep : M = ∑ i : Fin 4, bK.repr ⟨M, hM⟩ i • (bK i).val :=
        congr_arg Subtype.val (bK.sum_repr ⟨M, hM⟩).symm
      have hzero_i : ∀ i : Fin 4, ∑ b : Fin 3, v b * (bK i).val (a, b) = 0 := fun i => by
        have h1 := congr_fun (hv_ker (Pi.single a 1)) i
        simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.zero_apply] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]; · simp [mul_comm]
        · intro a' _ ha'; simp [ha']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      calc v ⬝ᵥ (fun b => M (a, b))
          = ∑ b : Fin 3, v b * (∑ i : Fin 4, bK.repr ⟨M, hM⟩ i * (bK i).val (a, b)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hb := congr_fun hM_rep (a, b); simp [Finset.sum_apply] at hb; dsimp only; rw [hb]
        _ = ∑ i : Fin 4, bK.repr ⟨M, hM⟩ i * (∑ b : Fin 3, v b * (bK i).val (a, b)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hzero_i i, mul_zero]
    · push Not at hrker
      have hno_right : ∀ v : Qudit 3, (∀ z : Qudit 3, F z *ᵥ v = 0) → v = 0 := fun v hv => by
        by_contra hne; exact (hrker v hne).elim fun z hz => hz (hv z)
      have hF_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (F z).mulVecLin) ≤ 2 := fun z => by
        let toKerT : KzP2 (opKerQ g) z →ₗ[ℂ] LinearMap.ker (F z)ᵀ.mulVecLin :=
          { toFun := fun M => ⟨fun i => bK.repr ⟨M.val, M.2.1⟩ i, by
              rw [LinearMap.mem_ker]; ext b
              have hM_rep := congr_arg Subtype.val (bK.sum_repr ⟨M.val, M.2.1⟩)
              have hsum : ((F z)ᵀ *ᵥ fun i => bK.repr ⟨M.val, M.2.1⟩ i) b = ∑ a : Fin 3, z a * M.val (a, b) := by
                simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  Matrix.of_apply]
                have h1 : ∀ a : Fin 3, M.val (a, b) = ∑ i : Fin 4, bK.repr ⟨M.val, M.2.1⟩ i * (bK i).val (a, b) := fun a => by
                  have := congr_fun hM_rep (a, b)
                  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
                  exact this.symm
                simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
              rw [Matrix.mulVecLin_apply, hsum, M.2.2 b]; rfl⟩
            map_add' := fun M N => Subtype.ext (funext fun i => by
              change bK.repr (⟨M.val, M.2.1⟩ + ⟨N.val, N.2.1⟩) i = bK.repr ⟨M.val, M.2.1⟩ i + bK.repr ⟨N.val, N.2.1⟩ i
              rw [map_add, FunLike.coe_add, Pi.add_apply])
            map_smul' := fun α M => Subtype.ext (funext fun i => by
              change bK.repr (α • ⟨M.val, M.2.1⟩) i = α * bK.repr ⟨M.val, M.2.1⟩ i
              rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]) }
        have hinjT : Function.Injective toKerT := by
          rw [injective_iff_map_eq_zero]; intro M h0
          apply Subtype.ext
          exact congr_arg (Subtype.val : opKerQ g → TwoQudit 3) (bK.repr.injective (show bK.repr ⟨M.val, M.2.1⟩ = bK.repr 0 by
            rw [map_zero]; exact Finsupp.ext fun i => congr_fun (congr_arg Subtype.val h0) i))
        have hkerT_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker (F z)ᵀ.mulVecLin) :=
          (hcase1 z).trans (LinearMap.finrank_le_finrank_of_injective hinjT)
        let KT := LinearMap.ker (F z)ᵀ.mulVecLin
        let evKT : (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ KT :=
          { toFun := fun w =>
              { toFun := fun c => c.val ⬝ᵥ w, map_add' := fun _ _ => add_dotProduct _ _ _,
                map_smul' := fun _ _ => smul_dotProduct _ _ _ }
            map_add' := fun _ _ => LinearMap.ext fun _ => by simp [dotProduct_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [dotProduct_smul] }
        have hevKT_surj : Function.Surjective evKT := fun φ => by
          obtain ⟨G, hG⟩ := φ.exists_extend
          refine ⟨fun i => G (Pi.single i 1), LinearMap.ext fun c => ?_⟩
          have hc_exp : c.val = ∑ i : Fin 4, c.val i • Pi.single i (1 : ℂ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          have hdot : c.val ⬝ᵥ (fun i => G (Pi.single i 1)) = G c.val := by
            conv_rhs => rw [hc_exp]
            rw [map_sum]; simp [dotProduct, map_smul]
          change c.val ⬝ᵥ (fun i => G (Pi.single i 1)) = φ c
          rw [hdot]; exact LinearMap.congr_fun hG c
        have hle_ker : LinearMap.range (F z).mulVecLin ≤ LinearMap.ker evKT := by
          rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro c
          change c.val ⬝ᵥ (F z *ᵥ v) = 0
          have htr : c.val ⬝ᵥ (F z *ᵥ v) = ((F z)ᵀ *ᵥ c.val) ⬝ᵥ v := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          have hc0 : (F z)ᵀ *ᵥ c.val = 0 := c.2
          rw [htr, hc0, zero_dotProduct]
        have hrn := LinearMap.finrank_range_add_finrank_ker evKT
        rw [LinearMap.range_eq_top.mpr hevKT_surj, finrank_top, Subspace.dual_finrank_eq] at hrn
        have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
        have hmono := Submodule.finrank_mono hle_ker
        dsimp only [KT] at hrn; omega
      have hfull_img : (⨆ z : Qudit 3, LinearMap.range (F z).mulVecLin) = ⊤ := by
        let Simg := ⨆ z : Qudit 3, LinearMap.range (F z).mulVecLin
        by_contra hne
        have hlt : Module.finrank ℂ Simg < 4 := by
          have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne); simpa using h1
        let evS : (Fin 4 → ℂ) →ₗ[ℂ] (Simg →ₗ[ℂ] ℂ) :=
          { toFun := fun c =>
              { toFun := fun w => c ⬝ᵥ w.val, map_add' := fun _ _ => dotProduct_add _ _ _,
                map_smul' := fun _ _ => dotProduct_smul _ _ _ }
            map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evS) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker evS
          have hrg_le : Module.finrank ℂ (LinearMap.range evS) ≤ Module.finrank ℂ Simg := by
            have h1 := Submodule.finrank_le (LinearMap.range evS)
            rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1; exact h1
          simp at hrn; omega
        rw [Module.finrank_pos_iff] at hker_pos
        obtain ⟨⟨c, hc⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker evS)
        have hsum0 : ∑ i : Fin 4, c i • bK i = 0 := Subtype.ext (by
          ext ⟨a, b⟩
          have hmem : F (Pi.single a 1) *ᵥ Pi.single b 1 ∈ Simg :=
            Submodule.mem_iSup_of_mem (Pi.single a 1) ⟨Pi.single b 1, rfl⟩
          have h0 : c ⬝ᵥ (F (Pi.single a 1) *ᵥ Pi.single b 1) = 0 := LinearMap.congr_fun hc ⟨_, hmem⟩
          simp only [F, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Matrix.of_apply,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
          change (∑ i : Fin 4, c i * (bK i).val (a, b)) = 0
          rw [← h0]; refine Finset.sum_congr rfl fun i _ => congr_arg _ ?_
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]; · simp
            · intro a' _ ha'; simp [ha']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro b' _ hb'; simp [Pi.single_apply, hb']
          · intro hm; exact absurd (Finset.mem_univ _) hm)
        exact hc_ne (Subtype.ext (funext (Fintype.linearIndependent_iff.mp bK.linearIndependent c hsum0)))
      obtain ⟨U, hdimU, k₀, hk₀_ne, hcomp⟩ := bounded_rank2_mat43_compression F hF_rk hno_right hfull_img
      let evU : (Fin 3 → ℂ) →ₗ[ℂ] (U →ₗ[ℂ] ℂ) :=
        { toFun := fun v =>
            { toFun := fun u => u.val ⬝ᵥ v, map_add' := fun _ _ => add_dotProduct _ _ _,
              map_smul' := fun _ _ => smul_dotProduct _ _ _ }
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [dotProduct_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [dotProduct_smul] }
      have hkerU_dim : Module.finrank ℂ (LinearMap.ker evU) = 1 := by
        have hsurj : Function.Surjective evU := by
          intro φ; obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
          let extφ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
            φ.comp (LinearMap.fst ℂ U Uc) |>.comp (Submodule.prodEquivOfIsCompl U Uc hUc).symm.toLinearMap
          refine ⟨fun j => extφ (Pi.single j 1), LinearMap.ext fun u => ?_⟩
          have hu : u.val = ∑ j : Fin 3, u.val j • Pi.single j 1 := by
            ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
              simp [Fin.sum_univ_three]
          change u.val ⬝ᵥ (fun j => extφ (Pi.single j 1)) = φ u
          calc u.val ⬝ᵥ (fun j => extφ (Pi.single j 1))
              = extφ (∑ j : Fin 3, u.val j • Pi.single j 1) := by rw [map_sum]; simp [dotProduct, map_smul]
            _ = extφ u.val := by rw [← hu]
            _ = φ u := by simp [extφ]
        have hrn := LinearMap.finrank_range_add_finrank_ker evU
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap, Module.finrank_self,
          mul_one, hdimU] at hrn; simp at hrn; omega
      have hkerU_pos : 0 < Module.finrank ℂ (LinearMap.ker evU) := by omega
      rw [Module.finrank_pos_iff] at hkerU_pos
      obtain ⟨⟨v₀, hv₀U⟩, hv₀_ne'⟩ := exists_ne (0 : LinearMap.ker evU)
      have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀_ne' (Subtype.ext h0)
      have hkerU_eq : LinearMap.ker evU = Submodule.span ℂ {v₀} := by
        refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀U)) ?_).symm
        rw [finrank_span_singleton hv₀_ne, hkerU_dim]
      let k0Fun : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun c => k₀ ⬝ᵥ c, map_add' := fun _ _ => dotProduct_add _ _ _,
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      have hk0_surj : Function.Surjective k0Fun := by
        have hex : ∃ i : Fin 4, k₀ i ≠ 0 := by by_contra h0; push Not at h0; exact hk₀_ne (funext h0)
        rcases hex with ⟨i, hi⟩; intro α; refine ⟨(α * (k₀ i)⁻¹) • Pi.single i 1, ?_⟩
        simp only [k0Fun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]; field_simp [hi]
        · intro j _ hj; simp [hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hker_k0_dim : Module.finrank ℂ (LinearMap.ker k0Fun) = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker k0Fun
        rw [LinearMap.range_eq_top.mpr hk0_surj, finrank_top] at hrn; simp at hrn; omega
      let toK : (Fin 4 → ℂ) →ₗ[ℂ] TwoQudit 3 :=
        { toFun := fun c => ∑ i : Fin 4, c i • (bK i).val,
          map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib],
          map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
      have htoK_inj : Function.Injective toK := by
        rw [injective_iff_map_eq_zero]; intro c hc
        exact funext (Fintype.linearIndependent_iff.mp bK.linearIndependent c (Subtype.ext (by simpa [toK] using hc)))
      let K3 := (LinearMap.ker k0Fun).map toK
      have hK3_le_K : K3 ≤ opKerQ g := by
        rintro _ ⟨c, _, rfl⟩
        change (∑ i : Fin 4, c i • (bK i).val) ∈ opKerQ g
        exact Submodule.sum_mem _ fun i _ => (opKerQ g).smul_mem _ (bK i).2
      have hK3_le_ten : K3 ≤ tensorSubspace ⊤ (Submodule.span ℂ {v₀}) := by
        rintro _ ⟨c, hc, rfl⟩
        rw [mem_tensorSubspace_iff_slices]; refine ⟨fun _ => trivial, fun a => ?_⟩
        rw [← hkerU_eq, LinearMap.mem_ker]; apply LinearMap.ext; intro u
        have hm := hcomp (Pi.single a 1) u.val u.2
        rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
        have hcalc : u.val ⬝ᵥ (fun b => toK c (a, b)) = c ⬝ᵥ (F (Pi.single a 1) *ᵥ u.val) := by
          simp only [toK, F, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Matrix.of_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : ∀ i : Fin 4, (∑ b : Fin 3, (∑ a' : Fin 3, (Pi.single a (1 : ℂ) : Qudit 3) a' * (bK i).val (a', b)) * u.val b) =
              ∑ b : Fin 3, (bK i).val (a, b) * u.val b := fun i => Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_eq_single a]; · simp
            · intro a' _ ha'; simp [ha']
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
        change u.val ⬝ᵥ (fun b => toK c (a, b)) = 0
        rw [hcalc, ← hα, dotProduct_smul, dotProduct_comm, show k₀ ⬝ᵥ c = 0 from hc, smul_zero]
      have hdim_ten : Module.finrank ℂ (tensorSubspace (⊤ : Submodule ℂ (Qudit 3)) (Submodule.span ℂ {v₀})) = 3 := by
        let emb : Qudit 3 →ₗ[ℂ] TwoQudit 3 :=
          { toFun := fun x => tensorVecQ x v₀, map_add' := fun _ _ => by ext p; simp [tensorVecQ, add_mul],
            map_smul' := fun _ _ => by ext p; simp [tensorVecQ]; ring }
        have hinj : Function.Injective emb := by
          rw [injective_iff_map_eq_zero]; intro x hx
          have hex : ∃ b : Fin 3, v₀ b ≠ 0 := by by_contra h0; push Not at h0; exact hv₀_ne (funext h0)
          rcases hex with ⟨b, hb⟩; ext a; exact (mul_eq_zero.mp (congr_fun hx (a, b))).resolve_right hb
        have hrg : LinearMap.range emb = tensorSubspace ⊤ (Submodule.span ℂ {v₀}) := by
          ext M; constructor
          · rintro ⟨x, rfl⟩; rw [mem_tensorSubspace_iff_slices]
            exact ⟨fun _ => trivial, fun a => by rw [Submodule.mem_span_singleton]; exact ⟨x a, by ext b; simp [emb, tensorVecQ]⟩⟩
          · intro hM; have hrows := ((mem_tensorSubspace_iff_slices ⊤ (Submodule.span ℂ {v₀}) M).mp hM).2
            choose x hx using fun a => (Submodule.mem_span_singleton.mp (hrows a))
            exact ⟨x, by ext ⟨a, b⟩; simpa [emb, tensorVecQ] using congr_fun (hx a) b⟩
        rw [← hrg, LinearMap.finrank_range_of_inj hinj]; simp
      have hdimK3 : Module.finrank ℂ K3 = 3 := by
        have h1 := (Submodule.equivMapOfInjective toK htoK_inj (LinearMap.ker k0Fun)).finrank_eq
        rw [hker_k0_dim] at h1; exact h1.symm
      have hK3_eq : K3 = tensorSubspace ⊤ (Submodule.span ℂ {v₀}) :=
        Submodule.eq_of_le_of_finrank_eq hK3_le_ten (by rw [hdimK3, hdim_ten])
      right; right; left
      refine ⟨v₀, hv₀_ne, fun x => hK3_le_K (hK3_eq ▸ (mem_tensorSubspace_iff_slices ⊤ (Submodule.span ℂ {v₀}) _).mpr ?_)⟩
      exact ⟨fun _ => trivial, fun a => by rw [Submodule.mem_span_singleton]; exact ⟨x a, by ext b; simp [tensorVecQ]⟩⟩
  · push Not at hcase1
    rcases hcase1 with ⟨z₀, hz₀_lt⟩
    have hz₀_eq1 : Module.finrank ℂ (KzP2 (opKerQ g) z₀) = 1 := by have := hKz_pos z₀; omega
    by_cases h2a : ∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧
        ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ opKerQ g
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2a)))
    · have hrk1 : ∀ z : Qudit 3, Module.finrank ℂ (KzP2 (opKerQ g) z) = 1 →
          ∀ N ∈ KzP2 (opKerQ g) z, ∃ u v : Qudit 3, N = tensorVecQ u v := by
        intro z hdimz N hN
        by_cases hN0 : N = 0
        · exact ⟨0, 0, by rw [hN0]; ext p; simp [tensorVecQ]⟩
        obtain ⟨Θ, hΘ, hΘne, hcF0⟩ := hL z
        have hKz_eq : KzP2 (opKerQ g) z = Submodule.span ℂ {N} := by
          refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hN)) ?_).symm
          rw [finrank_span_singleton hN0, hdimz]
        have hfac : ∀ c : Fin 3, ∃ α : ℂ, (fun p : Fin 3 × Fin 3 => Θ ![p.1, p.2, c]) = α • N := fun c => by
          have hmem : (fun p : Fin 3 × Fin 3 => Θ ![p.1, p.2, c]) ∈ KzP2 (opKerQ g) z :=
            ⟨sliceSpanL3_le_opKerQ g (Submodule.subset_span ⟨Θ, hΘ, c, rfl⟩), fun b => congr_fun hcF0 (b, c)⟩
          rw [hKz_eq, Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
        choose w hw using hfac
        have hw_ne : w ≠ 0 := fun h0 => hΘne (by
          ext s; have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
          rw [← hs]; have := congr_fun (hw (s 2)) (s 0, s 1); simp [h0] at this; exact this)
        let RN : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun a : Fin 3 => (fun b : Fin 3 => N (a, b)))
        have hRN_w : ∀ x ∈ RN, tensorVecQ x w ∈ opKerQ g := by
          intro x hx; refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, rfl⟩
            have heq : tensorVecQ (fun b => N (a, b)) w = (fun p : Fin 3 × Fin 3 => Θ ![a, p.1, p.2]) := by
              ext ⟨b, c⟩; have h1 := congr_fun (hw c) (a, b)
              simpa [tensorVecQ, mul_comm] using h1.symm
            rw [heq]; exact sliceSpanR3_le_opKerQ g (Submodule.subset_span ⟨Θ, hΘ, a, rfl⟩)
          · have heq : tensorVecQ (0 : Qudit 3) w = 0 := by ext p; simp [tensorVecQ]
            rw [heq]; exact (opKerQ g).zero_mem
          · intro x₁ x₂ _ _ h1 h2
            have heq : tensorVecQ (x₁ + x₂) w = tensorVecQ x₁ w + tensorVecQ x₂ w := by ext p; simp [tensorVecQ, add_mul]
            rw [heq]; exact (opKerQ g).add_mem h1 h2
          · intro α x₁ _ h1
            have heq : tensorVecQ (α • x₁) w = α • tensorVecQ x₁ w := by ext p; simp [tensorVecQ]; ring
            rw [heq]; exact (opKerQ g).smul_mem α h1
        have hdimRN : Module.finrank ℂ RN ≤ 1 := by
          by_contra hgt; push Not at hgt
          let bRN := Module.finBasis ℂ RN
          let X : Submodule ℂ (Qudit 3) := Submodule.span ℂ {(bRN ⟨0, by omega⟩).val, (bRN ⟨1, by omega⟩).val}
          have hliX : LinearIndependent ℂ ![(bRN ⟨0, by omega⟩).val, (bRN ⟨1, by omega⟩).val] := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hdep : c 0 • bRN ⟨0, by omega⟩ + c 1 • bRN ⟨1, by omega⟩ = 0 := Subtype.ext (by
              simpa [Fin.sum_univ_two] using hc)
            have h1 := congr_arg bRN.repr hdep
            rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self] at h1
            intro i; fin_cases i
            · have := congr_arg (fun f => f ⟨0, by omega⟩) h1; simpa [Finsupp.single_apply] using this
            · have := congr_arg (fun f => f ⟨1, by omega⟩) h1; simpa [Finsupp.single_apply] using this
          have hdimX : Module.finrank ℂ X = 2 := by
            have hset : X = Submodule.span ℂ (Set.range ![(bRN ⟨0, by omega⟩).val, (bRN ⟨1, by omega⟩).val]) := by
              dsimp only [X]; congr 1; exact range_vec2_p2 _ _
            rw [hset, finrank_span_eq_card hliX]; simp
          have hX_le : X ≤ RN := by rw [Submodule.span_le]; rintro _ (rfl | rfl); exact (bRN ⟨0, _⟩).2; exact (bRN ⟨1, _⟩).2
          exact h2a ⟨X, hdimX, w, hw_ne, fun x hx => hRN_w x (hX_le hx)⟩
        have hex_a : ∃ a₀ : Fin 3, (fun b : Fin 3 => N (a₀, b)) ≠ 0 := by
          by_contra hall; push Not at hall; apply hN0; ext ⟨a, b⟩; exact congr_fun (hall a) b
        rcases hex_a with ⟨a₀, ha₀⟩
        let v : Qudit 3 := fun b => N (a₀, b)
        have hRN_eq : RN = Submodule.span ℂ {v} := by
          have hle : Submodule.span ℂ {v} ≤ RN := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨a₀, rfl⟩))
          have hge := Submodule.finrank_mono hle; rw [finrank_span_singleton ha₀] at hge
          exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton ha₀]; omega)).symm
        have hrow : ∀ a : Fin 3, ∃ α : ℂ, (fun b : Fin 3 => N (a, b)) = α • v := fun a => by
          have hm : (fun b : Fin 3 => N (a, b)) ∈ Submodule.span ℂ {v} := hRN_eq ▸ Submodule.subset_span ⟨a, rfl⟩
          rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
        choose u hu using hrow
        exact ⟨u, v, by ext ⟨a, b⟩; simpa [tensorVecQ] using congr_fun (hu a) b⟩
      rcases rank1_cramer_classify_p2 (opKerQ g) hdimR ⟨z₀, hz₀_eq1⟩ hrk1 with
          h1A | h1C | h1D
      · exact Or.inl h1A
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1C)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1D)))

/-! #### Branch 1 Subcase Closures (1A, 1B, 1C, 1D) → Period-2 Product State for `h` -/

/-- Helper: every 2-dim subspace `S ≤ ℂ³` has a nonzero orthogonal vector `u ≠ 0` (`∀ s ∈ S, u ⬝ᵥ s = 0`). -/
private lemma exists_orth_of_finrank_le_two (S : Submodule ℂ (Qudit 3))
    (hS : Module.finrank ℂ S ≤ 2) :
    ∃ u : Qudit 3, u ≠ 0 ∧ ∀ s ∈ S, u ⬝ᵥ s = 0 := by
  let ev : Qudit 3 →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun u =>
        { toFun := fun s => u ⬝ᵥ s.val, map_add' := fun _ _ => dotProduct_add _ _ _,
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    have hrg : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ S := by
      have h1 := Submodule.finrank_le (LinearMap.range ev)
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1; exact h1
    have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
    rw [h3] at hrn; omega
  rw [Module.finrank_pos_iff] at hpos
  obtain ⟨⟨u, hu⟩, hune⟩ := exists_ne (0 : LinearMap.ker ev)
  exact ⟨u, fun h0 => hune (Subtype.ext h0), fun s hs => LinearMap.congr_fun hu ⟨s, hs⟩⟩

/-- Branch 1A (left): `rowSpaceQ h ≤ S ⊗ ℂ³` (`dim S = 2`) yields `u ⊗ u ∈ opKerQ h` (`u ≠ 0`). -/
private lemma branch1_1A_left (h : TwoQuditOp 3) (S : Submodule ℂ (Qudit 3))
    (hdimS : Module.finrank ℂ S = 2) (hsub : rowSpaceQ h ≤ tensorSubspace S ⊤) :
    ∃ u : Qudit 3, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  obtain ⟨u, hu, horth⟩ := exists_orth_of_finrank_le_two S (by omega)
  refine ⟨u, hu, (mem_opKerQ_iff_forall_rowSpaceQ h _).mpr fun R hR => ?_⟩
  have hcols := ((mem_tensorSubspace_iff_slices S ⊤ R).mp (hsub hR)).1
  calc R ⬝ᵥ tensorVecQ u u
      = ∑ b : Fin 3, u b * (u ⬝ᵥ fun a => R (a, b)) := by
        simp only [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    _ = 0 := Finset.sum_eq_zero fun b _ => by rw [horth _ (hcols b), mul_zero]

/-- Branch 1A (right): `rowSpaceQ h ≤ ℂ³ ⊗ Y` (`dim Y = 2`) yields `v ⊗ v ∈ opKerQ h` (`v ≠ 0`). -/
private lemma branch1_1A_right (h : TwoQuditOp 3) (Y : Submodule ℂ (Qudit 3))
    (hdimY : Module.finrank ℂ Y = 2) (hsub : rowSpaceQ h ≤ tensorSubspace ⊤ Y) :
    ∃ v : Qudit 3, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h := by
  obtain ⟨v, hv, horth⟩ := exists_orth_of_finrank_le_two Y (by omega)
  refine ⟨v, hv, (mem_opKerQ_iff_forall_rowSpaceQ h _).mpr fun R hR => ?_⟩
  have hrows := ((mem_tensorSubspace_iff_slices ⊤ Y R).mp (hsub hR)).2
  calc R ⬝ᵥ tensorVecQ v v
      = ∑ a : Fin 3, v a * (v ⬝ᵥ fun b => R (a, b)) := by
        simp only [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    _ = 0 := Finset.sum_eq_zero fun a _ => by rw [horth _ (hrows a), mul_zero]

/-- Branch 1B: `dim rowSpaceQ h = 4` and `ℂ³ ⊗ v₀ ≤ rowSpaceQ h` yields `u ⊗ u ∈ opKerQ h` (`u ≠ 0`). -/
private lemma branch1_1B (h : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (rowSpaceQ h) = 4)
    (v₀ : Qudit 3) (hv₀ : v₀ ≠ 0) (hsub : ∀ x : Qudit 3, tensorVecQ x v₀ ∈ rowSpaceQ h) :
    ∃ u : Qudit 3, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  let vFun : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun w => v₀ ⬝ᵥ w, map_add' := fun _ _ => dotProduct_add _ _ _,
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let U : Submodule ℂ (Qudit 3) := LinearMap.ker vFun
  have hdimU : Module.finrank ℂ U = 2 := by
    have hsurj : Function.Surjective vFun := by
      have hex : ∃ b : Fin 3, v₀ b ≠ 0 := by by_contra h0; push Not at h0; exact hv₀ (funext h0)
      rcases hex with ⟨b, hb⟩; intro c; refine ⟨(c * (v₀ b)⁻¹) • Pi.single b 1, ?_⟩
      simp only [vFun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp only [Pi.single_eq_same, mul_one]; field_simp [hb]
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hrn := LinearMap.finrank_range_add_finrank_ker vFun
    have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, h3] at hrn; simp at hrn; dsimp only [U]; omega
  -- `W := ℂ³ ⊗ v₀ ≤ rowSpaceQ h` has dim 3, so `rowSpaceQ h = W ⊔ span{M₄}`; `W ⊥ (U ⊗ U)`, hence `dim(K ⊓ U⊗U) ≥ 3`!
  let W : Submodule ℂ (TwoQudit 3) := tensorSubspace ⊤ (Submodule.span ℂ {v₀})
  have hW_le : W ≤ rowSpaceQ h := by
    intro M hM; have hrows := ((mem_tensorSubspace_iff_slices ⊤ (Submodule.span ℂ {v₀}) M).mp hM).2
    choose x hx using fun a => (Submodule.mem_span_singleton.mp (hrows a))
    have hEq : M = tensorVecQ x v₀ := by ext ⟨a, b⟩; simpa [tensorVecQ] using (congr_fun (hx a) b).symm
    rw [hEq]; exact hsub x
  have hdimW : Module.finrank ℂ W = 3 := by
    let emb : Qudit 3 →ₗ[ℂ] TwoQudit 3 :=
      { toFun := fun x => tensorVecQ x v₀, map_add' := fun _ _ => by ext p; simp [tensorVecQ, add_mul],
        map_smul' := fun _ _ => by ext p; simp [tensorVecQ]; ring }
    have hinj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hex : ∃ b : Fin 3, v₀ b ≠ 0 := by by_contra h0; push Not at h0; exact hv₀ (funext h0)
      rcases hex with ⟨b, hb⟩; ext a; exact (mul_eq_zero.mp (congr_fun hx (a, b))).resolve_right hb
    have hrg : LinearMap.range emb = W := by
      ext M; constructor
      · rintro ⟨x, rfl⟩; rw [mem_tensorSubspace_iff_slices]
        exact ⟨fun _ => trivial, fun a => by rw [Submodule.mem_span_singleton]; exact ⟨x a, by ext b; simp [emb, tensorVecQ]⟩⟩
      · intro hM; have hrows := ((mem_tensorSubspace_iff_slices ⊤ (Submodule.span ℂ {v₀}) M).mp hM).2
        choose x hx using fun a => (Submodule.mem_span_singleton.mp (hrows a))
        exact ⟨x, by ext ⟨a, b⟩; simpa [emb, tensorVecQ] using congr_fun (hx a) b⟩
    rw [← hrg, LinearMap.finrank_range_of_inj hinj]; simp
  have hexM4 : ∃ M₄ ∈ rowSpaceQ h, M₄ ∉ W := by
    by_contra hall; push Not at hall
    have hle : rowSpaceQ h ≤ W := fun M hM => hall M hM
    have := Submodule.finrank_mono hle; omega
  rcases hexM4 with ⟨M₄, hM₄, hM₄_not⟩
  have hR_eq : rowSpaceQ h = W ⊔ Submodule.span ℂ {M₄} := by
    have hle : W ⊔ Submodule.span ℂ {M₄} ≤ rowSpaceQ h :=
      sup_le hW_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₄))
    have hdisj : W ⊓ Submodule.span ℂ {M₄} = ⊥ := by
      rw [eq_bot_iff]; intro M ⟨hMW, hMsp⟩
      change M ∈ Submodule.span ℂ {M₄} at hMsp
      rw [Submodule.mem_span_singleton] at hMsp; rcases hMsp with ⟨α, rfl⟩
      by_cases hα : α = 0; · simp [hα]
      · exfalso; apply hM₄_not
        have := W.smul_mem α⁻¹ hMW; simpa [smul_smul, inv_mul_cancel₀ hα] using this
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℂ {M₄})
    have hM4_ne : M₄ ≠ 0 := fun h0 => hM₄_not (h0 ▸ W.zero_mem)
    rw [hdisj, finrank_bot, add_zero, hdimW, finrank_span_singleton hM4_ne] at hsum
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  -- Evaluate `M₄ ⬝ᵥ ·` on `tensorSubspace U U` (dim 4); its kernel has dim ≥ 3 and lies in `opKerQ h`!
  let TUU := tensorSubspace U U
  have hdimTUU : Module.finrank ℂ TUU = 4 := by
    let bU : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hdimU
    let emb : TwoQudit 2 →ₗ[ℂ] TwoQudit 3 :=
      { toFun := fun M p =>
          M (0, 0) * ((bU 0).val p.1 * (bU 0).val p.2) + M (0, 1) * ((bU 0).val p.1 * (bU 1).val p.2) +
          M (1, 0) * ((bU 1).val p.1 * (bU 0).val p.2) + M (1, 1) * ((bU 1).val p.1 * (bU 1).val p.2)
        map_add' := fun _ _ => by ext p; simp; ring
        map_smul' := fun _ _ => by ext p; simp; ring }
    have hliU : LinearIndependent ℂ ![(bU 0).val, (bU 1).val] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hdep := Fintype.linearIndependent_iff.mp bU.linearIndependent c (Subtype.ext (by
        simpa [Fin.sum_univ_two] using hc))
      exact hdep
    have hinj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]; intro M hM
      have hcol : ∀ b : Fin 3, M (0, 0) * (bU 0).val b + M (0, 1) * (bU 1).val b = 0 ∧
          M (1, 0) * (bU 0).val b + M (1, 1) * (bU 1).val b = 0 := fun b => by
        have hcomb : (M (0, 0) * (bU 0).val b + M (0, 1) * (bU 1).val b) • (bU 0).val +
            (M (1, 0) * (bU 0).val b + M (1, 1) * (bU 1).val b) • (bU 1).val = 0 := by
          ext a; have ha := congr_fun hM (a, b)
          simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at ha ⊢; linear_combination ha
        have h0 := Fintype.linearIndependent_iff.mp hliU
          ![M (0, 0) * (bU 0).val b + M (0, 1) * (bU 1).val b,
            M (1, 0) * (bU 0).val b + M (1, 1) * (bU 1).val b]
          (by simpa [Fin.sum_univ_two] using hcomb)
        exact ⟨h0 0, h0 1⟩
      have h0 : M (0, 0) • (bU 0).val + M (0, 1) • (bU 1).val = 0 := by ext b; simpa using (hcol b).1
      have h1 : M (1, 0) • (bU 0).val + M (1, 1) • (bU 1).val = 0 := by ext b; simpa using (hcol b).2
      have c0 := Fintype.linearIndependent_iff.mp hliU ![M (0, 0), M (0, 1)] (by simpa [Fin.sum_univ_two] using h0)
      have c1 := Fintype.linearIndependent_iff.mp hliU ![M (1, 0), M (1, 1)] (by simpa [Fin.sum_univ_two] using h1)
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j; exact c0 0; exact c0 1; exact c1 0; exact c1 1
    have hrg : LinearMap.range emb ≤ TUU := by
      rintro _ ⟨M, rfl⟩
      rw [mem_tensorSubspace_iff_slices]
      refine ⟨fun b => ?_, fun a => ?_⟩
      · have heq : (fun a => emb M (a, b)) =
            (M (0, 0) * (bU 0).val b + M (0, 1) * (bU 1).val b) • (bU 0).val +
            (M (1, 0) * (bU 0).val b + M (1, 1) * (bU 1).val b) • (bU 1).val := by
          ext a; simp [emb]; ring
        rw [heq]; exact U.add_mem (U.smul_mem _ (bU 0).2) (U.smul_mem _ (bU 1).2)
      · have heq : (fun b => emb M (a, b)) =
            (M (0, 0) * (bU 0).val a + M (1, 0) * (bU 1).val a) • (bU 0).val +
            (M (0, 1) * (bU 0).val a + M (1, 1) * (bU 1).val a) • (bU 1).val := by
          ext b; simp [emb]; ring
        rw [heq]; exact U.add_mem (U.smul_mem _ (bU 0).2) (U.smul_mem _ (bU 1).2)
    have hge4 : 4 ≤ Module.finrank ℂ TUU := by
      have h1 := Submodule.finrank_mono hrg
      rw [LinearMap.finrank_range_of_inj hinj] at h1; simpa [TwoQudit] using h1
    -- Actually we only need `4 ≤ Module.finrank ℂ TUU` (and `≤ 4` is trivial, though we don't even need `≤ 4`!).
    have hle4 : Module.finrank ℂ TUU ≤ 4 := by
      let ev : TUU →ₗ[ℂ] (Fin 2 → U) :=
        { toFun := fun M i => ⟨fun b => ∑ a : Fin 3, (bU i).val a * M.val (a, b), by
            have heq : (fun b => ∑ a : Fin 3, (bU i).val a * M.val (a, b)) =
                ∑ a : Fin 3, (bU i).val a • (fun b => M.val (a, b)) := by
              ext b; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [heq]; exact Submodule.sum_mem _ fun a _ => U.smul_mem _ (((mem_tensorSubspace_iff_slices U U M.val).mp M.2).2 a)⟩
          map_add' := fun _ _ => by ext i b; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun α M => by
            ext i b; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring }
      -- Actually `hrg` alone already gives `4 ≤ finrank TUU`; we only need `3 ≤ finrank (opKerQ h ⊓ TUU)`!
      -- Let's just return `le_antisymm` via `TUU ≤ range emb` directly (3 lines using `bU.sum_repr`)!
      have hle_rg : TUU ≤ LinearMap.range emb := by
        intro M hM
        have hcols := ((mem_tensorSubspace_iff_slices U U M).mp hM).1
        have hrows := ((mem_tensorSubspace_iff_slices U U M).mp hM).2
        -- Write each column `b` in basis `bU`, so `M(a,b) = c0(b) bU0(a) + c1(b) bU1(a)`, and each `c_i ∈ U`!
        let c0 : Qudit 3 := fun b => bU.repr ⟨fun a => M (a, b), hcols b⟩ 0
        let c1 : Qudit 3 := fun b => bU.repr ⟨fun a => M (a, b), hcols b⟩ 1
        have hM_c : ∀ a b, M (a, b) = c0 b * (bU 0).val a + c1 b * (bU 1).val a := fun a b => by
          have h1 := congr_arg Subtype.val (bU.sum_repr ⟨fun a => M (a, b), hcols b⟩)
          have h2 := congr_fun h1 a
          simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
          exact h2.symm
        -- Pick dual functionals `φ₀, φ₁ : Qudit 3 →ₗ[ℂ] ℂ` with `φ_i (bU j) = δ_{ij}`!
        obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
        let projU : Qudit 3 →ₗ[ℂ] U :=
          (LinearMap.fst ℂ U Uc).comp (Submodule.prodEquivOfIsCompl U Uc hUc).symm.toLinearMap
        let φ (i : Fin 2) : Qudit 3 →ₗ[ℂ] ℂ :=
          (FunLike.evalLinearMap ℂ (Fin 2 →₀ ℂ) i).comp (bU.repr.toLinearMap.comp projU)
        have hφ_b : ∀ i j : Fin 2, φ i (bU j).val = if i = j then 1 else 0 := fun i j => by
          have hp : projU (bU j).val = bU j := by simp [projU]
          simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp, Module.Basis.repr_self,
            FunLike.evalLinearMap_apply, Finsupp.single_apply]
        have hc0_U : c0 ∈ U := by
          have heq : c0 = ∑ a : Fin 3, (φ 0 (Pi.single a 1)) • (fun b => M (a, b)) := by
            ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hcol_exp : (fun a => M (a, b)) = ∑ a : Fin 3, M (a, b) • Pi.single a (1 : ℂ) := by
              ext a'; simp [Finset.sum_apply, Pi.single_apply]
            calc c0 b = φ 0 (fun a => M (a, b)) := by
                  have h1 : (fun a => M (a, b)) = c0 b • (bU 0).val + c1 b • (bU 1).val := by
                    ext a; simp [hM_c a b]
                  rw [h1, map_add, map_smul, map_smul, hφ_b 0 0, hφ_b 0 1]; simp
              _ = φ 0 (∑ a : Fin 3, M (a, b) • Pi.single a (1 : ℂ)) := by rw [← hcol_exp]
              _ = ∑ a : Fin 3, φ 0 (Pi.single a 1) * M (a, b) := by
                  rw [map_sum]; refine Finset.sum_congr rfl fun a _ => by rw [map_smul]; simp [mul_comm]
          rw [heq]; exact Submodule.sum_mem _ fun a _ => U.smul_mem _ (hrows a)
        have hc1_U : c1 ∈ U := by
          have heq : c1 = ∑ a : Fin 3, (φ 1 (Pi.single a 1)) • (fun b => M (a, b)) := by
            ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hcol_exp : (fun a => M (a, b)) = ∑ a : Fin 3, M (a, b) • Pi.single a (1 : ℂ) := by
              ext a'; simp [Finset.sum_apply, Pi.single_apply]
            calc c1 b = φ 1 (fun a => M (a, b)) := by
                  have h1 : (fun a => M (a, b)) = c0 b • (bU 0).val + c1 b • (bU 1).val := by
                    ext a; simp [hM_c a b]
                  rw [h1, map_add, map_smul, map_smul, hφ_b 1 0, hφ_b 1 1]; simp
              _ = φ 1 (∑ a : Fin 3, M (a, b) • Pi.single a (1 : ℂ)) := by rw [← hcol_exp]
              _ = ∑ a : Fin 3, φ 1 (Pi.single a 1) * M (a, b) := by
                  rw [map_sum]; refine Finset.sum_congr rfl fun a _ => by rw [map_smul]; simp [mul_comm]
          rw [heq]; exact Submodule.sum_mem _ fun a _ => U.smul_mem _ (hrows a)
        let r0 := bU.repr ⟨c0, hc0_U⟩
        let r1 := bU.repr ⟨c1, hc1_U⟩
        refine ⟨fun p => match p with | (0, 0) => r0 0 | (0, 1) => r0 1 | (1, 0) => r1 0 | (1, 1) => r1 1, ?_⟩
        ext ⟨a, b⟩
        have hc0_b : c0 b = r0 0 * (bU 0).val b + r0 1 * (bU 1).val b := by
          have h1 := congr_fun (congr_arg Subtype.val (bU.sum_repr ⟨c0, hc0_U⟩)) b
          simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
          exact h1.symm
        have hc1_b : c1 b = r1 0 * (bU 0).val b + r1 1 * (bU 1).val b := by
          have h1 := congr_fun (congr_arg Subtype.val (bU.sum_repr ⟨c1, hc1_U⟩)) b
          simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
          exact h1.symm
        rw [hM_c a b, hc0_b, hc1_b]; simp [emb]; ring
      have h1 := Submodule.finrank_mono hle_rg
      rw [LinearMap.finrank_range_of_inj hinj] at h1; simpa [TwoQudit] using h1
    omega
  let ev4 : TUU →ₗ[ℂ] ℂ :=
    { toFun := fun M => M₄ ⬝ᵥ M.val, map_add' := fun _ _ => dotProduct_add _ _ _,
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hker_ge3 : 3 ≤ Module.finrank ℂ (LinearMap.ker ev4) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev4
    have hrg : Module.finrank ℂ (LinearMap.range ev4) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    rw [hdimTUU] at hrn; omega
  have hker_le : (LinearMap.ker ev4).map TUU.subtype ≤ opKerQ h ⊓ TUU := by
    rintro _ ⟨M, hM0, rfl⟩
    refine ⟨(mem_opKerQ_iff_forall_rowSpaceQ h M.val).mpr fun R hR => ?_, M.2⟩
    rw [hR_eq] at hR
    rcases Submodule.mem_sup.mp hR with ⟨R1, hR1, R2, hR2, rfl⟩
    rw [add_dotProduct]
    have h1 : R1 ⬝ᵥ M.val = 0 := by
      have hrowsR := ((mem_tensorSubspace_iff_slices ⊤ (Submodule.span ℂ {v₀}) R1).mp hR1).2
      have hrowsM := ((mem_tensorSubspace_iff_slices U U M.val).mp M.2).2
      choose x hx using fun a => (Submodule.mem_span_singleton.mp (hrowsR a))
      calc R1 ⬝ᵥ M.val = ∑ a : Fin 3, x a * (v₀ ⬝ᵥ fun b => M.val (a, b)) := by
            simp only [dotProduct, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            have hxa := congr_fun (hx a) b; simp only [Pi.smul_apply, smul_eq_mul] at hxa
            rw [← hxa]; ring
        _ = 0 := Finset.sum_eq_zero fun a _ => by rw [show v₀ ⬝ᵥ (fun b => M.val (a, b)) = 0 from hrowsM a, mul_zero]
    have h2 : R2 ⬝ᵥ M.val = 0 := by
      rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
      rw [smul_dotProduct, show M₄ ⬝ᵥ M.val = 0 from hM0, smul_zero]
    rw [h1, h2, add_zero]
  have hdim_ge3 : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ TUU) := by
    have hfin := (Submodule.equivMapOfInjective TUU.subtype Subtype.val_injective (LinearMap.ker ev4)).finrank_eq
    have hmono := Submodule.finrank_mono hker_le
    omega
  obtain ⟨⟨u, hu, huu⟩, _⟩ := qubit_subspace_dimK_ge_three_imp_prodState h U hdimU hdim_ge3
  exact ⟨u, hu, huu⟩

/-- Every binary quadratic form over `ℂ` has a nonzero root. -/
lemma exists_quad_root_c2 (α β γ : ℂ) :
    ∃ y z : ℂ, (y ≠ 0 ∨ z ≠ 0) ∧ α * y ^ 2 + β * y * z + γ * z ^ 2 = 0 := by
  by_cases hα : α = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα]⟩
  · let P : Polynomial ℂ := Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
    have hdeg : P.degree ≠ 0 := by
      have h2 : P.coeff 2 = α := by
        simp [P]
      have hle2 : 2 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [h2]; exact hα)
      intro h0
      have hnat : P.natDegree = 0 := by
        have := Polynomial.natDegree_eq_of_degree_eq_some h0; exact this
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
    refine ⟨r, 1, Or.inr one_ne_zero, ?_⟩
    rw [Polynomial.IsRoot.def] at hr
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hr
    linear_combination hr

/-- Branch 1C-i: `E_{10}, E_{20} ∈ R'`, `M_2 = [[p,r1,r2],[0,1,a],[0,-a,0]]`,
    `M_3 = [[q,s1,s2],[0,0,b],[0,-b,1]]`, and `4 ≤ dim G_3(g')` forces `p = q = 0` (`e_0 ⊗ e_0 ⊥ R'`). -/
private lemma branch1_1Ci_pq_zero (g' : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (opKerQ g') = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3))
    (p q a b r1 r2 s1 s2 : ℂ)
    (hE10 : (fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ g')
    (hE20 : (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ g')
    (hM2 : (fun p0 : Fin 3 × Fin 3 => match p0 with
      | (0, 0) => p | (0, 1) => r1 | (0, 2) => r2
      | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => a
      | (2, 0) => 0 | (2, 1) => -a | (2, 2) => 0) ∈ opKerQ g')
    (hM3 : (fun p0 : Fin 3 × Fin 3 => match p0 with
      | (0, 0) => q | (0, 1) => s1 | (0, 2) => s2
      | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => b
      | (2, 0) => 0 | (2, 1) => -b | (2, 2) => 1) ∈ opKerQ g') :
    p = 0 ∧ q = 0 := by
  let E10 : TwoQudit 3 := fun p0 => if p0 = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p0 => if p0 = (2, 0) then 1 else 0
  let M2 : TwoQudit 3 := fun p0 => match p0 with
    | (0, 0) => p | (0, 1) => r1 | (0, 2) => r2
    | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => a
    | (2, 0) => 0 | (2, 1) => -a | (2, 2) => 0
  let M3 : TwoQudit 3 := fun p0 => match p0 with
    | (0, 0) => q | (0, 1) => s1 | (0, 2) => s2
    | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => b
    | (2, 0) => 0 | (2, 1) => -b | (2, 2) => 1
  have hli : LinearIndependent ℂ ![E10, E20, M2, M3] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_four, E10, E20, M2, M3] using congr_fun hc (1, 0)
    · simpa [Fin.sum_univ_four, E10, E20, M2, M3] using congr_fun hc (2, 0)
    · simpa [Fin.sum_univ_four, E10, E20, M2, M3] using congr_fun hc (1, 1)
    · simpa [Fin.sum_univ_four, E10, E20, M2, M3] using congr_fun hc (2, 2)
  have hsp : opKerQ g' = Submodule.span ℂ {E10, E20, M2, M3} := by
    have hle : Submodule.span ℂ {E10, E20, M2, M3} ≤ opKerQ g' := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hset : Submodule.span ℂ {E10, E20, M2, M3} = Submodule.span ℂ (Set.range ![E10, E20, M2, M3]) := by
      congr 1; exact range_vec4_p2 _ _ _ _
    rw [hset, finrank_span_eq_card hli, hdimR]; simp
  have hmemR : ∀ N : TwoQudit 3, N ∈ opKerQ g' →
      N (0, 0) = p * N (1, 1) + q * N (2, 2) ∧
      N (0, 1) = r1 * N (1, 1) + s1 * N (2, 2) ∧
      N (0, 2) = r2 * N (1, 1) + s2 * N (2, 2) ∧
      N (1, 2) = a * N (1, 1) + b * N (2, 2) ∧
      N (2, 1) = -a * N (1, 1) - b * N (2, 2) := by
    intro N hN; rw [hsp] at hN
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [E10, E20, M2, M3]
    · simp
    · rintro _ _ _ _ ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
      exact ⟨by simp [a1, b1]; ring, by simp [a2, b2]; ring, by simp [a3, b3]; ring,
        by simp [a4, b4]; ring, by simp [a5, b5]; ring⟩
    · rintro α _ _ ⟨a1, a2, a3, a4, a5⟩
      exact ⟨by simp [a1]; ring, by simp [a2]; ring, by simp [a3]; ring,
        by simp [a4]; ring, by simp [a5]; ring⟩
  -- For any `Φ ∈ G_3(g')`, denote `x_c = Φ(1,1,c), y_c = Φ(2,2,c)`.
  -- All 27 entries of `Φ` are determined by `(x0, y0, x1, y1, x2, y2)` via `hmemR` on `Φ(·,·,c)` & `Φ(i,·,·)`.
  -- Plus `rA: a x1 + b y1 + x2 = 0`, `rB: y1 - a x2 - b y2 = 0`, and `eq0: p x0 + q y0 + ... = 0`!
  have hPhi_eqs : ∀ Φ ∈ GroundSpace1DOpenQ g' 3,
      let x0 := Φ ![1, 1, 0]; let x1 := Φ ![1, 1, 1]; let x2 := Φ ![1, 1, 2]
      let y0 := Φ ![2, 2, 0]; let y1 := Φ ![2, 2, 1]; let y2 := Φ ![2, 2, 2]
      (p * x0 + q * y0 - p * r1 * x1 - p * s1 * y1 - q * r2 * x2 - q * s2 * y2 = 0) ∧
      (a * x1 + b * y1 + x2 = 0) ∧
      (y1 - a * x2 - b * y2 = 0) ∧
      (x0 = 0 → y0 = 0 → x1 = 0 → y1 = 0 → x2 = 0 → y2 = 0 → Φ = 0) := by
    intro Φ hΦ
    have hL : ∀ c : Fin 3, _ := fun c => hmemR (fun p0 => Φ ![p0.1, p0.2, c])
      (sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩))
    have hR : ∀ i : Fin 3, _ := fun i => hmemR (fun p0 => Φ ![i, p0.1, p0.2])
      (sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, i, rfl⟩))
    dsimp only at hL hR
    have heq0 : p * Φ ![1, 1, 0] + q * Φ ![2, 2, 0] - p * r1 * Φ ![1, 1, 1] -
        p * s1 * Φ ![2, 2, 1] - q * r2 * Φ ![1, 1, 2] - q * s2 * Φ ![2, 2, 2] = 0 := by
      have h000L := (hL 0).1
      have h000R := (hR 0).1
      have h011L := (hL 1).2.1
      have h022L := (hL 2).2.2.1
      linear_combination -h000L + h000R + p * h011L + q * h022L
    have hrA : a * Φ ![1, 1, 1] + b * Φ ![2, 2, 1] + Φ ![1, 1, 2] = 0 := by
      have h112R := (hR 1).2.2.2.1
      have h121R := (hR 1).2.2.2.2
      have h121L := (hL 1).2.2.2.1
      linear_combination h112R + h121R - h121L
    have hrB : Φ ![2, 2, 1] - a * Φ ![1, 1, 2] - b * Φ ![2, 2, 2] = 0 := by
      have h212R := (hR 2).2.2.2.1
      have h221R := (hR 2).2.2.2.2
      have h212L := (hL 2).2.2.2.2
      linear_combination h212R + h221R - h212L
    refine ⟨heq0, hrA, hrB, fun hx0 hy0 hx1 hy1 hx2 hy2 => ?_⟩
    have hxy : ∀ c : Fin 3, Φ ![1, 1, c] = 0 ∧ Φ ![2, 2, c] = 0 := fun c => by
      fin_cases c; exact ⟨hx0, hy0⟩; exact ⟨hx1, hy1⟩; exact ⟨hx2, hy2⟩
    have hnon1020 : ∀ a0 b0 c0 : Fin 3, (a0, b0) ≠ (1, 0) → (a0, b0) ≠ (2, 0) → Φ ![a0, b0, c0] = 0 := by
      intro a0 b0 c0 h1 h2
      have hLc := hL c0
      have h11 := (hxy c0).1; have h22 := (hxy c0).2
      rcases (show a0 = 0 ∨ a0 = 1 ∨ a0 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b0 = 0 ∨ b0 = 1 ∨ b0 = 2 by omega) with rfl | rfl | rfl
      · linear_combination hLc.1 + p * h11 + q * h22
      · linear_combination hLc.2.1 + r1 * h11 + s1 * h22
      · linear_combination hLc.2.2.1 + r2 * h11 + s2 * h22
      · exact absurd rfl h1
      · exact h11
      · linear_combination hLc.2.2.2.1 + a * h11 + b * h22
      · exact absurd rfl h2
      · linear_combination hLc.2.2.2.2 - a * h11 - b * h22
      · exact h22
    have h10 : ∀ c0 : Fin 3, Φ ![1, 0, c0] = 0 := fun c0 => by
      have hR1 := hR 1
      have h111 : Φ ![1, 1, 1] = 0 := hx1
      have h122 : Φ ![1, 2, 2] = 0 := hnon1020 1 2 2 (by decide) (by decide)
      rcases (show c0 = 0 ∨ c0 = 1 ∨ c0 = 2 by omega) with rfl | rfl | rfl
      · linear_combination hR1.1 + p * h111 + q * h122
      · linear_combination hR1.2.1 + r1 * h111 + s1 * h122
      · linear_combination hR1.2.2.1 + r2 * h111 + s2 * h122
    have h20 : ∀ c0 : Fin 3, Φ ![2, 0, c0] = 0 := fun c0 => by
      have hR2 := hR 2
      have h211 : Φ ![2, 1, 1] = 0 := hnon1020 2 1 1 (by decide) (by decide)
      have h222 : Φ ![2, 2, 2] = 0 := hy2
      rcases (show c0 = 0 ∨ c0 = 1 ∨ c0 = 2 by omega) with rfl | rfl | rfl
      · linear_combination hR2.1 + p * h211 + q * h222
      · linear_combination hR2.2.1 + r1 * h211 + s1 * h222
      · linear_combination hR2.2.2.1 + r2 * h211 + s2 * h222
    ext s
    have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
    rw [hs]; generalize s 0 = a0; generalize s 1 = b0; generalize s 2 = c0
    by_cases h1 : (a0, b0) = (1, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h10 c0
    · by_cases h2 : (a0, b0) = (2, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h20 c0
      · exact hnon1020 a0 b0 c0 h1 h2
  -- If `p ≠ 0 ∨ q ≠ 0`, build an injective linear map `G_3(g') →ₗ[ℂ] (Fin 3 → ℂ)`, contradicting `4 ≤ dim G_3(g')`!
  have hkill_dim : ∀ f : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] (Fin 3 → ℂ), Function.Injective f → False := fun f hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle; omega
  by_contra hnot
  have hpq : p ≠ 0 ∨ q ≠ 0 := by tauto
  by_cases h1ab : 1 + a * b ≠ 0
  · -- `(y1, x2)` are uniquely determined by `(x1, y2)` via `hrA, hrB`; `eq0` eliminates `x0` (if `p ≠ 0`) or `y0` (if `q ≠ 0`)!
    rcases hpq with hp | hq
    · refine hkill_dim
        { toFun := fun Φ => ![Φ.val ![2, 2, 0], Φ.val ![1, 1, 1], Φ.val ![2, 2, 2]]
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
      rw [injective_iff_map_eq_zero]; intro Φ h0
      have hy0 : Φ.val ![2, 2, 0] = 0 := congr_fun h0 0
      have hx1 : Φ.val ![1, 1, 1] = 0 := congr_fun h0 1
      have hy2 : Φ.val ![2, 2, 2] = 0 := congr_fun h0 2
      obtain ⟨heq0, hrA, hrB, hvan⟩ := hPhi_eqs Φ.val Φ.2
      have hy1 : Φ.val ![2, 2, 1] = 0 := (mul_eq_zero.mp (show (1 + a * b) * Φ.val ![2, 2, 1] = 0 by
        linear_combination hrB + a * hrA - a ^ 2 * hx1 + b * hy2)).resolve_left h1ab
      have hx2 : Φ.val ![1, 1, 2] = 0 := by linear_combination hrA - a * hx1 - b * hy1
      have hx0 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (show p * Φ.val ![1, 1, 0] = 0 by
        linear_combination heq0 - q * hy0 + p * r1 * hx1 + p * s1 * hy1 + q * r2 * hx2 + q * s2 * hy2)).resolve_left hp
      exact Subtype.ext (hvan hx0 hy0 hx1 hy1 hx2 hy2)
    · refine hkill_dim
        { toFun := fun Φ => ![Φ.val ![1, 1, 0], Φ.val ![1, 1, 1], Φ.val ![2, 2, 2]]
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
      rw [injective_iff_map_eq_zero]; intro Φ h0
      have hx0 : Φ.val ![1, 1, 0] = 0 := congr_fun h0 0
      have hx1 : Φ.val ![1, 1, 1] = 0 := congr_fun h0 1
      have hy2 : Φ.val ![2, 2, 2] = 0 := congr_fun h0 2
      obtain ⟨heq0, hrA, hrB, hvan⟩ := hPhi_eqs Φ.val Φ.2
      have hy1 : Φ.val ![2, 2, 1] = 0 := (mul_eq_zero.mp (show (1 + a * b) * Φ.val ![2, 2, 1] = 0 by
        linear_combination hrB + a * hrA - a ^ 2 * hx1 + b * hy2)).resolve_left h1ab
      have hx2 : Φ.val ![1, 1, 2] = 0 := by linear_combination hrA - a * hx1 - b * hy1
      have hy0 : Φ.val ![2, 2, 0] = 0 := (mul_eq_zero.mp (show q * Φ.val ![2, 2, 0] = 0 by
        linear_combination heq0 - p * hx0 + p * r1 * hx1 + p * s1 * hy1 + q * r2 * hx2 + q * s2 * hy2)).resolve_left hq
      exact Subtype.ext (hvan hx0 hy0 hx1 hy1 hx2 hy2)
  · -- `1 + a * b = 0` ⇒ `a ≠ 0`, so `(x1, y1)` are uniquely determined by `(x2, y2)` via `hrB, hrA`!
    push Not at h1ab
    have ha : a ≠ 0 := fun ha0 => by rw [ha0, zero_mul, add_zero] at h1ab; exact one_ne_zero h1ab
    rcases hpq with hp | hq
    · refine hkill_dim
        { toFun := fun Φ => ![Φ.val ![2, 2, 0], Φ.val ![1, 1, 2], Φ.val ![2, 2, 2]]
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
      rw [injective_iff_map_eq_zero]; intro Φ h0
      have hy0 : Φ.val ![2, 2, 0] = 0 := congr_fun h0 0
      have hx2 : Φ.val ![1, 1, 2] = 0 := congr_fun h0 1
      have hy2 : Φ.val ![2, 2, 2] = 0 := congr_fun h0 2
      obtain ⟨heq0, hrA, hrB, hvan⟩ := hPhi_eqs Φ.val Φ.2
      have hy1 : Φ.val ![2, 2, 1] = 0 := by linear_combination hrB + a * hx2 + b * hy2
      have hx1 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp (show a * Φ.val ![1, 1, 1] = 0 by
        linear_combination hrA - b * hy1 - hx2)).resolve_left ha
      have hx0 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (show p * Φ.val ![1, 1, 0] = 0 by
        linear_combination heq0 - q * hy0 + p * r1 * hx1 + p * s1 * hy1 + q * r2 * hx2 + q * s2 * hy2)).resolve_left hp
      exact Subtype.ext (hvan hx0 hy0 hx1 hy1 hx2 hy2)
    · refine hkill_dim
        { toFun := fun Φ => ![Φ.val ![1, 1, 0], Φ.val ![1, 1, 2], Φ.val ![2, 2, 2]]
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
      rw [injective_iff_map_eq_zero]; intro Φ h0
      have hx0 : Φ.val ![1, 1, 0] = 0 := congr_fun h0 0
      have hx2 : Φ.val ![1, 1, 2] = 0 := congr_fun h0 1
      have hy2 : Φ.val ![2, 2, 2] = 0 := congr_fun h0 2
      obtain ⟨heq0, hrA, hrB, hvan⟩ := hPhi_eqs Φ.val Φ.2
      have hy1 : Φ.val ![2, 2, 1] = 0 := by linear_combination hrB + a * hx2 + b * hy2
      have hx1 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp (show a * Φ.val ![1, 1, 1] = 0 by
        linear_combination hrA - b * hy1 - hx2)).resolve_left ha
      have hy0 : Φ.val ![2, 2, 0] = 0 := (mul_eq_zero.mp (show q * Φ.val ![2, 2, 0] = 0 by
        linear_combination heq0 - p * hx0 + p * r1 * hx1 + p * s1 * hy1 + q * r2 * hx2 + q * s2 * hy2)).resolve_left hq
      exact Subtype.ext (hvan hx0 hy0 hx1 hy1 hx2 hy2)

/-- Helper: `det(M44) = 4 a b` elimination on `(x1, y1, x2, y2)` shared by Case A & Case B of `1C-ii`! -/
private lemma m44_zero_of_ab_ne {a b x1 y1 x2 y2 : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (e7 : -a * b * x2 - a * x1 - b ^ 2 * y2 + x2 = 0)
    (e9 : a * b * x2 + 2 * a * x1 + b ^ 2 * y2 + b * y1 = 0)
    (e12 : a ^ 2 * x1 + a * b * y1 - a * x2 - 2 * b * y2 = 0)
    (e14 : -a ^ 2 * x1 - a * b * y1 + b * y2 + y1 = 0) :
    x1 = 0 ∧ y1 = 0 ∧ x2 = 0 ∧ y2 = 0 := by
  have hrA : a * x1 + b * y1 + x2 = 0 := by linear_combination e7 + e9
  have hrB : y1 - a * x2 - b * y2 = 0 := by linear_combination e12 + e14
  have hx1_eq : a * x1 + b * y1 = -x2 := by linear_combination hrA
  -- Notice `e12 = a*(a*x1 + b*y1) - a*x2 - 2*b*y2 = -2*a*x2 - 2*b*y2 = 0` ⇒ `a*x2 + b*y2 = 0`!
  have hax2 : a * x2 + b * y2 = 0 := by
    have h2 : (-2 : ℂ) * (a * x2 + b * y2) = 0 := by linear_combination e12 - a * hrA
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hy1 : y1 = 0 := by linear_combination hrB + hax2
  -- Now `e7 = x2 - a*x1 - b*(a*x2 + b*y2) = x2 - a*x1 = 0`, and `hrA = a*x1 + x2 = 0`!
  have hx2 : x2 = 0 := by
    have h2 : (2 : ℂ) * x2 = 0 := by linear_combination e7 + hrA - b * hy1 + b * hax2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hx1 : x1 = 0 := (mul_eq_zero.mp (show a * x1 = 0 by linear_combination hrA - b * hy1 - hx2)).resolve_left ha
  have hy2 : y2 = 0 := (mul_eq_zero.mp (show b * y2 = 0 by linear_combination hax2 - a * hx2)).resolve_left hb
  exact ⟨hx1, hy1, hx2, hy2⟩

/-- Branch 1C-ii Case A (`E_{00}, E_{10} ∈ R'`): produces a nonzero period-2 pair `(u, v)` annihilating `R'`. -/
private lemma branch1_1Cii_caseA (g' : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (opKerQ g') = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3))
    (a b r1 r2 s1 s2 t1 u1 : ℂ)
    (hE00 : (fun p0 : Fin 3 × Fin 3 => if p0 = (0, 0) then (1 : ℂ) else 0) ∈ opKerQ g')
    (hE10 : (fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ g')
    (hM2 : (fun p0 : Fin 3 × Fin 3 => match p0 with
      | (0, 0) => 0 | (0, 1) => r1 | (0, 2) => r2
      | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => a
      | (2, 0) => t1 | (2, 1) => -a | (2, 2) => 0) ∈ opKerQ g')
    (hM3 : (fun p0 : Fin 3 × Fin 3 => match p0 with
      | (0, 0) => 0 | (0, 1) => s1 | (0, 2) => s2
      | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => b
      | (2, 0) => u1 | (2, 1) => -b | (2, 2) => 1) ∈ opKerQ g') :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      (∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ u v = 0) ∧
      (∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ v u = 0) := by
  let E00 : TwoQudit 3 := fun p0 => if p0 = (0, 0) then 1 else 0
  let E10 : TwoQudit 3 := fun p0 => if p0 = (1, 0) then 1 else 0
  let M2 : TwoQudit 3 := fun p0 => match p0 with
    | (0, 0) => 0 | (0, 1) => r1 | (0, 2) => r2
    | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => a
    | (2, 0) => t1 | (2, 1) => -a | (2, 2) => 0
  let M3 : TwoQudit 3 := fun p0 => match p0 with
    | (0, 0) => 0 | (0, 1) => s1 | (0, 2) => s2
    | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => b
    | (2, 0) => u1 | (2, 1) => -b | (2, 2) => 1
  have hli : LinearIndependent ℂ ![E00, E10, M2, M3] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_four, E00, E10, M2, M3] using congr_fun hc (0, 0)
    · simpa [Fin.sum_univ_four, E00, E10, M2, M3] using congr_fun hc (1, 0)
    · simpa [Fin.sum_univ_four, E00, E10, M2, M3] using congr_fun hc (1, 1)
    · simpa [Fin.sum_univ_four, E00, E10, M2, M3] using congr_fun hc (2, 2)
  have hsp : opKerQ g' = Submodule.span ℂ {E00, E10, M2, M3} := by
    have hle : Submodule.span ℂ {E00, E10, M2, M3} ≤ opKerQ g' := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hset : Submodule.span ℂ {E00, E10, M2, M3} = Submodule.span ℂ (Set.range ![E00, E10, M2, M3]) := by
      congr 1; exact range_vec4_p2 _ _ _ _
    rw [hset, finrank_span_eq_card hli, hdimR]; simp
  have hmemR : ∀ N : TwoQudit 3, N ∈ opKerQ g' →
      N (0, 1) = r1 * N (1, 1) + s1 * N (2, 2) ∧
      N (0, 2) = r2 * N (1, 1) + s2 * N (2, 2) ∧
      N (1, 2) = a * N (1, 1) + b * N (2, 2) ∧
      N (2, 0) = t1 * N (1, 1) + u1 * N (2, 2) ∧
      N (2, 1) = -a * N (1, 1) - b * N (2, 2) := by
    intro N hN; rw [hsp] at hN
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [E00, E10, M2, M3]
    · simp
    · rintro _ _ _ _ ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
      exact ⟨by simp [a1, b1]; ring, by simp [a2, b2]; ring, by simp [a3, b3]; ring,
        by simp [a4, b4]; ring, by simp [a5, b5]; ring⟩
    · rintro α _ _ ⟨a1, a2, a3, a4, a5⟩
      exact ⟨by simp [a1]; ring, by simp [a2]; ring, by simp [a3]; ring,
        by simp [a4]; ring, by simp [a5]; ring⟩
  have horth_span : ∀ u v : Qudit 3,
      E00 ⬝ᵥ tensorVecQ u v = 0 → E10 ⬝ᵥ tensorVecQ u v = 0 →
      M2 ⬝ᵥ tensorVecQ u v = 0 → M3 ⬝ᵥ tensorVecQ u v = 0 →
      ∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ u v = 0 := by
    intro u v h0 h1 h2 h3 R hR; rw [hsp] at hR
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
    · rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    · simp
    · intro _ _ _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro α _ _ ha; rw [smul_dotProduct, ha, smul_zero]
  -- Extract the exact linear equations on `(w0, u0, x0, y0, x1, y1, x2, y2)` for any `Φ ∈ G_3(g')`:
  have hPhi : ∀ Φ ∈ GroundSpace1DOpenQ g' 3,
      let w0 := Φ ![0, 0, 0]; let u0 := Φ ![1, 0, 0]
      let x0 := Φ ![1, 1, 0]; let x1 := Φ ![1, 1, 1]; let x2 := Φ ![1, 1, 2]
      let y0 := Φ ![2, 2, 0]; let y1 := Φ ![2, 2, 1]; let y2 := Φ ![2, 2, 2]
      (-a * b * x2 - a * x1 - b ^ 2 * y2 + x2 = 0) ∧
      (a * b * x2 + 2 * a * x1 + b ^ 2 * y2 + b * y1 = 0) ∧
      (a ^ 2 * x1 + a * b * y1 - a * x2 - 2 * b * y2 = 0) ∧
      (-a ^ 2 * x1 - a * b * y1 + b * y2 + y1 = 0) ∧
      (a * t1 * x1 + b * t1 * y1 - u1 * y2 + y0 = 0) ∧
      (-a * u1 * x2 + a * x0 - b * u1 * y2 + b * y0 - t1 * x1 = 0) ∧
      (-r1 * t1 * x1 - r2 * u1 * x2 + r2 * x0 - s1 * t1 * y1 - s2 * u1 * y2 + s2 * y0 = 0) ∧
      (w0 = 0 → u0 = 0 → x0 = 0 → y0 = 0 → x1 = 0 → y1 = 0 → x2 = 0 → y2 = 0 → Φ = 0) := by
    intro Φ hΦ
    have hL : ∀ c : Fin 3, _ := fun c => hmemR (fun p0 => Φ ![p0.1, p0.2, c])
      (sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩))
    have hR : ∀ i : Fin 3, _ := fun i => hmemR (fun p0 => Φ ![i, p0.1, p0.2])
      (sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, i, rfl⟩))
    dsimp only at hL hR
    have e7 : -a * b * Φ ![1, 1, 2] - a * Φ ![1, 1, 1] - b ^ 2 * Φ ![2, 2, 2] + Φ ![1, 1, 2] = 0 := by
      have r12 := (hR 1).2.2.1; have l12 := (hL 2).2.2.1; linear_combination r12 + b * l12
    have e9 : a * b * Φ ![1, 1, 2] + 2 * a * Φ ![1, 1, 1] + b ^ 2 * Φ ![2, 2, 2] + b * Φ ![2, 2, 1] = 0 := by
      have r21 := (hR 1).2.2.2.2; have l121 := (hL 1).2.2.1; have l122 := (hL 2).2.2.1
      linear_combination r21 - l121 - b * l122
    have e12 : a ^ 2 * Φ ![1, 1, 1] + a * b * Φ ![2, 2, 1] - a * Φ ![1, 1, 2] - 2 * b * Φ ![2, 2, 2] = 0 := by
      have r12 := (hR 2).2.2.1; have l211 := (hL 1).2.2.2.2; have l212 := (hL 2).2.2.2.2
      linear_combination r12 - l212 + a * l211
    have e14 : -a ^ 2 * Φ ![1, 1, 1] - a * b * Φ ![2, 2, 1] + b * Φ ![2, 2, 2] + Φ ![2, 2, 1] = 0 := by
      have r21 := (hR 2).2.2.2.2; have l211 := (hL 1).2.2.2.2
      linear_combination r21 - a * l211
    have e13 : a * t1 * Φ ![1, 1, 1] + b * t1 * Φ ![2, 2, 1] - u1 * Φ ![2, 2, 2] + Φ ![2, 2, 0] = 0 := by
      have r20 := (hR 2).2.2.2.1; have l211 := (hL 1).2.2.2.2
      linear_combination r20 + t1 * l211
    have e8 : -a * u1 * Φ ![1, 1, 2] + a * Φ ![1, 1, 0] - b * u1 * Φ ![2, 2, 2] + b * Φ ![2, 2, 0] - t1 * Φ ![1, 1, 1] = 0 := by
      have r20 := (hR 1).2.2.2.1; have l120 := (hL 0).2.2.1; have l122 := (hL 2).2.2.1
      linear_combination r20 - l120 + u1 * l122
    have e3 : -r1 * t1 * Φ ![1, 1, 1] - r2 * u1 * Φ ![1, 1, 2] + r2 * Φ ![1, 1, 0] -
        s1 * t1 * Φ ![2, 2, 1] - s2 * u1 * Φ ![2, 2, 2] + s2 * Φ ![2, 2, 0] = 0 := by
      have r20 := (hR 0).2.2.2.1; have l020 := (hL 0).2.1; have l011 := (hL 1).1; have l022 := (hL 2).2.1
      linear_combination r20 - l020 + t1 * l011 + u1 * l022
    refine ⟨e7, e9, e12, e14, e13, e8, e3, fun hw0 hu0 hx0 hy0 hx1 hy1 hx2 hy2 => ?_⟩
    have hxy : ∀ c : Fin 3, Φ ![1, 1, c] = 0 ∧ Φ ![2, 2, c] = 0 := fun c => by
      fin_cases c; exact ⟨hx0, hy0⟩; exact ⟨hx1, hy1⟩; exact ⟨hx2, hy2⟩
    have hnon : ∀ a0 b0 c0 : Fin 3, (a0, b0) ≠ (0, 0) → (a0, b0) ≠ (1, 0) → Φ ![a0, b0, c0] = 0 := by
      intro a0 b0 c0 h1 h2
      have hLc := hL c0; have h11 := (hxy c0).1; have h22 := (hxy c0).2
      rcases (show a0 = 0 ∨ a0 = 1 ∨ a0 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b0 = 0 ∨ b0 = 1 ∨ b0 = 2 by omega) with rfl | rfl | rfl
      · exact absurd rfl h1
      · linear_combination hLc.1 + r1 * h11 + s1 * h22
      · linear_combination hLc.2.1 + r2 * h11 + s2 * h22
      · exact absurd rfl h2
      · exact h11
      · linear_combination hLc.2.2.1 + a * h11 + b * h22
      · linear_combination hLc.2.2.2.1 + t1 * h11 + u1 * h22
      · linear_combination hLc.2.2.2.2 - a * h11 - b * h22
      · exact h22
    have h001 : Φ ![0, 0, 1] = 0 := by
      have r01 := (hR 0).1
      have h011 : Φ ![0, 1, 1] = 0 := hnon 0 1 1 (by decide) (by decide)
      have h022 : Φ ![0, 2, 2] = 0 := hnon 0 2 2 (by decide) (by decide)
      linear_combination r01 + r1 * h011 + s1 * h022
    have h002 : Φ ![0, 0, 2] = 0 := by
      have r02 := (hR 0).2.1
      have h011 : Φ ![0, 1, 1] = 0 := hnon 0 1 1 (by decide) (by decide)
      have h022 : Φ ![0, 2, 2] = 0 := hnon 0 2 2 (by decide) (by decide)
      linear_combination r02 + r2 * h011 + s2 * h022
    have h101 : Φ ![1, 0, 1] = 0 := by
      have r01 := (hR 1).1
      have h122 : Φ ![1, 2, 2] = 0 := hnon 1 2 2 (by decide) (by decide)
      linear_combination r01 + r1 * hx1 + s1 * h122
    have h102 : Φ ![1, 0, 2] = 0 := by
      have r02 := (hR 1).2.1
      have h122 : Φ ![1, 2, 2] = 0 := hnon 1 2 2 (by decide) (by decide)
      linear_combination r02 + r2 * hx1 + s2 * h122
    ext s; have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
    rw [hs]; generalize s 0 = a0; generalize s 1 = b0; generalize s 2 = c0
    by_cases h1 : (a0, b0) = (0, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases c0; exact hw0; exact h001; exact h002
    · by_cases h2 : (a0, b0) = (1, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; fin_cases c0; exact hu0; exact h101; exact h102
      · exact hnon a0 b0 c0 h1 h2
  have hkill : ∀ f : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] (Fin 3 → ℂ), Function.Injective f → False := fun f hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle; omega
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · -- `a = b = 0`: `(e_1, e_2)` is a period-2 pair!
      refine ⟨(Pi.single 1 1 : Qudit 3), (Pi.single 2 1 : Qudit 3),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 1),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 2), ?_, ?_⟩
      · exact horth_span _ _ (by simp [E00, dotProduct, tensorVecQ])
          (by simp [E10, dotProduct, tensorVecQ])
          (by simp [M2, ha, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, hb, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
      · exact horth_span _ _ (by simp [E00, dotProduct, tensorVecQ])
          (by simp [E10, dotProduct, tensorVecQ])
          (by simp [M2, ha, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, hb, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
    · -- `a = 0, b ≠ 0`: forces `y2 = y1 = x2 = y0 = 0`, then `t1 = 0` and `r2 = 0`!
      have hkill_a0 : ∀ Φ ∈ GroundSpace1DOpenQ g' 3,
          Φ ![2, 2, 2] = 0 ∧ Φ ![2, 2, 1] = 0 ∧ Φ ![1, 1, 2] = 0 ∧ Φ ![2, 2, 0] = 0 ∧
          t1 * Φ ![1, 1, 1] = 0 ∧ r2 * Φ ![1, 1, 0] - r1 * t1 * Φ ![1, 1, 1] = 0 := by
        intro Φ hΦ; obtain ⟨e7, _, e12, e14, e13, e8, e3, _⟩ := hPhi Φ hΦ
        rw [ha] at e7 e12 e14 e13 e8
        have hy2 : Φ ![2, 2, 2] = 0 := (mul_eq_zero.mp (show (-2 * b) * Φ ![2, 2, 2] = 0 by linear_combination e12)).resolve_left
          (mul_ne_zero (by norm_num) hb)
        have hy1 : Φ ![2, 2, 1] = 0 := by linear_combination e14 - b * hy2
        have hx2 : Φ ![1, 1, 2] = 0 := by linear_combination e7 + b ^ 2 * hy2
        have hy0 : Φ ![2, 2, 0] = 0 := by linear_combination e13 - b * t1 * hy1 + u1 * hy2
        have ht1 : t1 * Φ ![1, 1, 1] = 0 := by linear_combination -e8 - b * u1 * hy2 + b * hy0
        have hr2 : r2 * Φ ![1, 1, 0] - r1 * t1 * Φ ![1, 1, 1] = 0 := by
          linear_combination e3 + r2 * u1 * hx2 + s1 * t1 * hy1 + s2 * u1 * hy2 - s2 * hy0
        exact ⟨hy2, hy1, hx2, hy0, ht1, hr2⟩
      have ht1_zero : t1 = 0 := by
        by_contra ht1
        refine hkill
          { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![1, 0, 0], Φ.val ![1, 1, 0]]
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
        rw [injective_iff_map_eq_zero]; intro Φ h0
        obtain ⟨hy2, hy1, hx2, hy0, htx1, _⟩ := hkill_a0 Φ.val Φ.2
        have hx1 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp htx1).resolve_left ht1
        exact Subtype.ext ((hPhi Φ.val Φ.2).2.2.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) (congr_fun h0 2) hy0 hx1 hy1 hx2 hy2)
      have hr2_zero : r2 = 0 := by
        by_contra hr2
        refine hkill
          { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![1, 0, 0], Φ.val ![1, 1, 1]]
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
        rw [injective_iff_map_eq_zero]; intro Φ h0
        obtain ⟨hy2, hy1, hx2, hy0, _, hr2x⟩ := hkill_a0 Φ.val Φ.2
        rw [ht1_zero] at hr2x
        have hx0 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (by linear_combination hr2x)).resolve_left hr2
        exact Subtype.ext ((hPhi Φ.val Φ.2).2.2.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) hx0 hy0 (congr_fun h0 2) hy1 hx2 hy2)
      let u : Qudit 3 := ![1, (u1 - s2) / (2 * b), -(s2 + u1) / 2]
      let v : Qudit 3 := Pi.single 2 1
      refine ⟨u, v, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [u] using congr_fun h0 0),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h0 2), ?_, ?_⟩
      · refine horth_span u v
          (by simp [E00, u, v, dotProduct, tensorVecQ])
          (by simp [E10, u, v, dotProduct, tensorVecQ])
          (by simp [M2, ha, hr2_zero, ht1_zero, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; field_simp [hb]; ring)
      · refine horth_span v u
          (by simp [E00, u, v, dotProduct, tensorVecQ])
          (by simp [E10, u, v, dotProduct, tensorVecQ])
          (by simp [M2, ha, hr2_zero, ht1_zero, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; field_simp [hb]; ring)
  · by_cases hb : b = 0
    · -- `a ≠ 0, b = 0`: forces `x1 = x2 = y1 = x0 = 0`, leaving only `(w0, u0, y2)` (dim ≤ 3)!
      exfalso
      refine hkill
        { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![1, 0, 0], Φ.val ![2, 2, 2]]
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
      rw [injective_iff_map_eq_zero]; intro Φ h0
      obtain ⟨e7, e9, _, e14, e13, e8, _, hvan⟩ := hPhi Φ.val Φ.2
      rw [hb] at e7 e9 e14 e13 e8
      have hy2 : Φ.val ![2, 2, 2] = 0 := congr_fun h0 2
      have hx1 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp (show (2 * a) * Φ.val ![1, 1, 1] = 0 by linear_combination e9)).resolve_left
        (mul_ne_zero (by norm_num) ha)
      have hx2 : Φ.val ![1, 1, 2] = 0 := by linear_combination e7 + a * hx1
      have hy1 : Φ.val ![2, 2, 1] = 0 := by linear_combination e14 + a ^ 2 * hx1
      have hy0 : Φ.val ![2, 2, 0] = 0 := by linear_combination e13 - a * t1 * hx1 + u1 * hy2
      have hx0 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (show a * Φ.val ![1, 1, 0] = 0 by
        linear_combination e8 + a * u1 * hx2 + t1 * hx1)).resolve_left ha
      exact Subtype.ext (hvan (congr_fun h0 0) (congr_fun h0 1) hx0 hy0 hx1 hy1 hx2 hy2)
    · -- `a ≠ 0, b ≠ 0`: `m44_zero_of_ab_ne` forces `x1 = y1 = x2 = y2 = y0 = x0 = 0`, dim ≤ 2!
      exfalso
      refine hkill
        { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![1, 0, 0], 0]
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp } ?_
      rw [injective_iff_map_eq_zero]; intro Φ h0
      obtain ⟨e7, e9, e12, e14, e13, e8, _, hvan⟩ := hPhi Φ.val Φ.2
      obtain ⟨hx1, hy1, hx2, hy2⟩ := m44_zero_of_ab_ne ha hb e7 e9 e12 e14
      have hy0 : Φ.val ![2, 2, 0] = 0 := by linear_combination e13 - a * t1 * hx1 - b * t1 * hy1 + u1 * hy2
      have hx0 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (show a * Φ.val ![1, 1, 0] = 0 by
        linear_combination e8 + a * u1 * hx2 + b * u1 * hy2 - b * hy0 + t1 * hx1)).resolve_left ha
      exact Subtype.ext (hvan (congr_fun h0 0) (congr_fun h0 1) hx0 hy0 hx1 hy1 hx2 hy2)

/-- Branch 1C-ii Case B (`E_{00}, c1 E_{10} + E_{20} ∈ R'`, with `a = 0` OR `a ≠ 0 ∧ b ≠ 0`):
    produces a nonzero period-2 pair `(u, v)` annihilating `R'`. -/
private lemma branch1_1Cii_caseB_a0_or_ab (g' : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (opKerQ g') = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3))
    (c1 a b r1 r2 s1 s2 t1 u1 : ℂ) (hab : a = 0 ∨ b ≠ 0)
    (hE00 : (fun p0 : Fin 3 × Fin 3 => if p0 = (0, 0) then (1 : ℂ) else 0) ∈ opKerQ g')
    (hE120 : (fun p0 : Fin 3 × Fin 3 => (if p0 = (1, 0) then c1 else 0) + (if p0 = (2, 0) then 1 else 0)) ∈ opKerQ g')
    (hM2 : (fun p0 : Fin 3 × Fin 3 => match p0 with
      | (0, 0) => 0 | (0, 1) => r1 | (0, 2) => r2
      | (1, 0) => t1 | (1, 1) => 1 | (1, 2) => a
      | (2, 0) => 0 | (2, 1) => -a | (2, 2) => 0) ∈ opKerQ g')
    (hM3 : (fun p0 : Fin 3 × Fin 3 => match p0 with
      | (0, 0) => 0 | (0, 1) => s1 | (0, 2) => s2
      | (1, 0) => u1 | (1, 1) => 0 | (1, 2) => b
      | (2, 0) => 0 | (2, 1) => -b | (2, 2) => 1) ∈ opKerQ g') :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      (∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ u v = 0) ∧
      (∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ v u = 0) := by
  let E00 : TwoQudit 3 := fun p0 => if p0 = (0, 0) then 1 else 0
  let E120 : TwoQudit 3 := fun p0 => (if p0 = (1, 0) then c1 else 0) + (if p0 = (2, 0) then 1 else 0)
  let M2 : TwoQudit 3 := fun p0 => match p0 with
    | (0, 0) => 0 | (0, 1) => r1 | (0, 2) => r2
    | (1, 0) => t1 | (1, 1) => 1 | (1, 2) => a
    | (2, 0) => 0 | (2, 1) => -a | (2, 2) => 0
  let M3 : TwoQudit 3 := fun p0 => match p0 with
    | (0, 0) => 0 | (0, 1) => s1 | (0, 2) => s2
    | (1, 0) => u1 | (1, 1) => 0 | (1, 2) => b
    | (2, 0) => 0 | (2, 1) => -b | (2, 2) => 1
  have hli : LinearIndependent ℂ ![E00, E120, M2, M3] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_four, E00, E120, M2, M3] using congr_fun hc (0, 0)
    · simpa [Fin.sum_univ_four, E00, E120, M2, M3] using congr_fun hc (2, 0)
    · simpa [Fin.sum_univ_four, E00, E120, M2, M3] using congr_fun hc (1, 1)
    · simpa [Fin.sum_univ_four, E00, E120, M2, M3] using congr_fun hc (2, 2)
  have hsp : opKerQ g' = Submodule.span ℂ {E00, E120, M2, M3} := by
    have hle : Submodule.span ℂ {E00, E120, M2, M3} ≤ opKerQ g' := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hset : Submodule.span ℂ {E00, E120, M2, M3} = Submodule.span ℂ (Set.range ![E00, E120, M2, M3]) := by
      congr 1; exact range_vec4_p2 _ _ _ _
    rw [hset, finrank_span_eq_card hli, hdimR]; simp
  have hmemR : ∀ N : TwoQudit 3, N ∈ opKerQ g' →
      N (0, 1) = r1 * N (1, 1) + s1 * N (2, 2) ∧
      N (0, 2) = r2 * N (1, 1) + s2 * N (2, 2) ∧
      N (1, 2) = a * N (1, 1) + b * N (2, 2) ∧
      N (1, 0) = c1 * N (2, 0) + t1 * N (1, 1) + u1 * N (2, 2) ∧
      N (2, 1) = -a * N (1, 1) - b * N (2, 2) := by
    intro N hN; rw [hsp] at hN
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [E00, E120, M2, M3]
    · simp
    · rintro _ _ _ _ ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
      exact ⟨by simp [a1, b1]; ring, by simp [a2, b2]; ring, by simp [a3, b3]; ring,
        by simp [a4, b4]; ring, by simp [a5, b5]; ring⟩
    · rintro α _ _ ⟨a1, a2, a3, a4, a5⟩
      exact ⟨by simp [a1]; ring, by simp [a2]; ring, by simp [a3]; ring,
        by simp [a4]; ring, by simp [a5]; ring⟩
  have horth_span : ∀ u v : Qudit 3,
      E00 ⬝ᵥ tensorVecQ u v = 0 → E120 ⬝ᵥ tensorVecQ u v = 0 →
      M2 ⬝ᵥ tensorVecQ u v = 0 → M3 ⬝ᵥ tensorVecQ u v = 0 →
      ∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ u v = 0 := by
    intro u v h0 h1 h2 h3 R hR; rw [hsp] at hR
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
    · rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    · simp
    · intro _ _ _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro α _ _ ha; rw [smul_dotProduct, ha, smul_zero]
  have hPhi : ∀ Φ ∈ GroundSpace1DOpenQ g' 3,
      let w0 := Φ ![0, 0, 0]; let u0 := Φ ![2, 0, 0]
      let x0 := Φ ![1, 1, 0]; let x1 := Φ ![1, 1, 1]; let x2 := Φ ![1, 1, 2]
      let y0 := Φ ![2, 2, 0]; let y1 := Φ ![2, 2, 1]; let y2 := Φ ![2, 2, 2]
      (-a * b * x2 - a * x1 - b ^ 2 * y2 + x2 = 0) ∧
      (a * b * x2 + 2 * a * x1 + b ^ 2 * y2 + b * y1 = 0) ∧
      (a ^ 2 * x1 + a * b * y1 - a * x2 - 2 * b * y2 = 0) ∧
      (-a ^ 2 * x1 - a * b * y1 + b * y2 + y1 = 0) ∧
      (a * t1 * x1 - a * x0 + b * t1 * y1 - b * y0 - c1 * y0 - u1 * y2 = 0) ∧
      (-a * c1 * x0 - a * u1 * x2 - b * c1 * y0 - b * u1 * y2 - t1 * x1 + x0 = 0) ∧
      (a * r1 * x1 + b * r1 * y1 - s1 * y2 + Φ ![2, 0, 1] = 0) ∧
      (-a * s1 * x2 - b * s1 * y2 + c1 * Φ ![2, 0, 1] - r1 * x1 + t1 * x1 + u1 * y1 = 0) ∧
      (a * r1 * x1 + a * s1 * y1 + b * r2 * x2 + b * s2 * y2 + r2 * x1 + s2 * y1 = 0) ∧
      (-c1 * r2 * x0 - c1 * s2 * y0 - r1 * t1 * x1 + r1 * x0 - r2 * u1 * x2 - s1 * t1 * y1 + s1 * y0 - s2 * u1 * y2 = 0) ∧
      (w0 = 0 → u0 = 0 → x0 = 0 → y0 = 0 → x1 = 0 → y1 = 0 → x2 = 0 → y2 = 0 → Φ = 0) := by
    intro Φ hΦ
    have hL : ∀ c : Fin 3, _ := fun c => hmemR (fun p0 => Φ ![p0.1, p0.2, c])
      (sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩))
    have hR : ∀ i : Fin 3, _ := fun i => hmemR (fun p0 => Φ ![i, p0.1, p0.2])
      (sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ, hΦ, i, rfl⟩))
    dsimp only at hL hR
    have e7 : -a * b * Φ ![1, 1, 2] - a * Φ ![1, 1, 1] - b ^ 2 * Φ ![2, 2, 2] + Φ ![1, 1, 2] = 0 := by
      have r12 := (hR 1).2.2.1; have l12 := (hL 2).2.2.1; linear_combination r12 + b * l12
    have e9 : a * b * Φ ![1, 1, 2] + 2 * a * Φ ![1, 1, 1] + b ^ 2 * Φ ![2, 2, 2] + b * Φ ![2, 2, 1] = 0 := by
      have r21 := (hR 1).2.2.2.2; have l121 := (hL 1).2.2.1; have l122 := (hL 2).2.2.1
      linear_combination r21 - l121 - b * l122
    have e12 : a ^ 2 * Φ ![1, 1, 1] + a * b * Φ ![2, 2, 1] - a * Φ ![1, 1, 2] - 2 * b * Φ ![2, 2, 2] = 0 := by
      have r12 := (hR 2).2.2.1; have l211 := (hL 1).2.2.2.2; have l212 := (hL 2).2.2.2.2
      linear_combination r12 - l212 + a * l211
    have e14 : -a ^ 2 * Φ ![1, 1, 1] - a * b * Φ ![2, 2, 1] + b * Φ ![2, 2, 2] + Φ ![2, 2, 1] = 0 := by
      have r21 := (hR 2).2.2.2.2; have l211 := (hL 1).2.2.2.2
      linear_combination r21 - a * l211
    have e13 : a * t1 * Φ ![1, 1, 1] - a * Φ ![1, 1, 0] + b * t1 * Φ ![2, 2, 1] - b * Φ ![2, 2, 0] -
        c1 * Φ ![2, 2, 0] - u1 * Φ ![2, 2, 2] = 0 := by
      have r10 := (hR 2).2.2.2.1; have l210 := (hL 0).2.2.2.2; have l211 := (hL 1).2.2.2.2
      linear_combination r10 - l210 + t1 * l211
    have e8 : -a * c1 * Φ ![1, 1, 0] - a * u1 * Φ ![1, 1, 2] - b * c1 * Φ ![2, 2, 0] -
        b * u1 * Φ ![2, 2, 2] - t1 * Φ ![1, 1, 1] + Φ ![1, 1, 0] = 0 := by
      have r10 := (hR 1).2.2.2.1; have l120 := (hL 0).2.2.1; have l122 := (hL 2).2.2.1
      linear_combination r10 + c1 * l120 + u1 * l122
    have e10 : a * r1 * Φ ![1, 1, 1] + b * r1 * Φ ![2, 2, 1] - s1 * Φ ![2, 2, 2] + Φ ![2, 0, 1] = 0 := by
      have r01 := (hR 2).1; have l211 := (hL 1).2.2.2.2
      linear_combination r01 + r1 * l211
    have e5 : -a * s1 * Φ ![1, 1, 2] - b * s1 * Φ ![2, 2, 2] + c1 * Φ ![2, 0, 1] -
        r1 * Φ ![1, 1, 1] + t1 * Φ ![1, 1, 1] + u1 * Φ ![2, 2, 1] = 0 := by
      have r01 := (hR 1).1; have l101 := (hL 1).2.2.2.1; have l122 := (hL 2).2.2.1
      linear_combination r01 - l101 + s1 * l122
    have e4 : a * r1 * Φ ![1, 1, 1] + a * s1 * Φ ![2, 2, 1] + b * r2 * Φ ![1, 1, 2] +
        b * s2 * Φ ![2, 2, 2] + r2 * Φ ![1, 1, 1] + s2 * Φ ![2, 2, 1] = 0 := by
      have r21 := (hR 0).2.2.2.2; have l021 := (hL 1).2.1; have l011 := (hL 1).1; have l022 := (hL 2).2.1
      linear_combination r21 - l021 - a * l011 - b * l022
    have e3 : -c1 * r2 * Φ ![1, 1, 0] - c1 * s2 * Φ ![2, 2, 0] - r1 * t1 * Φ ![1, 1, 1] +
        r1 * Φ ![1, 1, 0] - r2 * u1 * Φ ![1, 1, 2] - s1 * t1 * Φ ![2, 2, 1] +
        s1 * Φ ![2, 2, 0] - s2 * u1 * Φ ![2, 2, 2] = 0 := by
      have r10 := (hR 0).2.2.2.1; have l010 := (hL 0).1; have l020 := (hL 0).2.1
      have l011 := (hL 1).1; have l022 := (hL 2).2.1
      linear_combination r10 - l010 + c1 * l020 + t1 * l011 + u1 * l022
    refine ⟨e7, e9, e12, e14, e13, e8, e10, e5, e4, e3, fun hw0 hu0 hx0 hy0 hx1 hy1 hx2 hy2 => ?_⟩
    have hxy : ∀ c : Fin 3, Φ ![1, 1, c] = 0 ∧ Φ ![2, 2, c] = 0 := fun c => by
      fin_cases c; exact ⟨hx0, hy0⟩; exact ⟨hx1, hy1⟩; exact ⟨hx2, hy2⟩
    have hnon : ∀ a0 b0 c0 : Fin 3, (a0, b0) ≠ (0, 0) → (a0, b0) ≠ (1, 0) → (a0, b0) ≠ (2, 0) → Φ ![a0, b0, c0] = 0 := by
      intro a0 b0 c0 h1 h2 h3
      have hLc := hL c0; have h11 := (hxy c0).1; have h22 := (hxy c0).2
      rcases (show a0 = 0 ∨ a0 = 1 ∨ a0 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b0 = 0 ∨ b0 = 1 ∨ b0 = 2 by omega) with rfl | rfl | rfl
      · exact absurd rfl h1
      · linear_combination hLc.1 + r1 * h11 + s1 * h22
      · linear_combination hLc.2.1 + r2 * h11 + s2 * h22
      · exact absurd rfl h2
      · exact h11
      · linear_combination hLc.2.2.1 + a * h11 + b * h22
      · exact absurd rfl h3
      · linear_combination hLc.2.2.2.2 - a * h11 - b * h22
      · exact h22
    have h001 : Φ ![0, 0, 1] = 0 := by
      have r01 := (hR 0).1
      have h011 : Φ ![0, 1, 1] = 0 := hnon 0 1 1 (by decide) (by decide) (by decide)
      have h022 : Φ ![0, 2, 2] = 0 := hnon 0 2 2 (by decide) (by decide) (by decide)
      linear_combination r01 + r1 * h011 + s1 * h022
    have h002 : Φ ![0, 0, 2] = 0 := by
      have r02 := (hR 0).2.1
      have h011 : Φ ![0, 1, 1] = 0 := hnon 0 1 1 (by decide) (by decide) (by decide)
      have h022 : Φ ![0, 2, 2] = 0 := hnon 0 2 2 (by decide) (by decide) (by decide)
      linear_combination r02 + r2 * h011 + s2 * h022
    have h201 : Φ ![2, 0, 1] = 0 := by linear_combination e10 - a * r1 * hx1 - b * r1 * hy1 + s1 * hy2
    have h202 : Φ ![2, 0, 2] = 0 := by
      have r02 := (hR 2).2.1
      have h211 : Φ ![2, 1, 1] = 0 := hnon 2 1 1 (by decide) (by decide) (by decide)
      linear_combination r02 + r2 * h211 + s2 * hy2
    have h20 : ∀ c0 : Fin 3, Φ ![2, 0, c0] = 0 := fun c0 => by
      fin_cases c0; exact hu0; exact h201; exact h202
    have h10 : ∀ c0 : Fin 3, Φ ![1, 0, c0] = 0 := fun c0 => by
      have hLc := hL c0; have h11 := (hxy c0).1; have h22 := (hxy c0).2; have h20c := h20 c0
      linear_combination hLc.2.2.2.1 + c1 * h20c + t1 * h11 + u1 * h22
    ext s; have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
    rw [hs]; generalize s 0 = a0; generalize s 1 = b0; generalize s 2 = c0
    by_cases h1 : (a0, b0) = (0, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases c0; exact hw0; exact h001; exact h002
    · by_cases h2 : (a0, b0) = (1, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h10 c0
      · by_cases h3 : (a0, b0) = (2, 0)
        · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; exact h20 c0
        · exact hnon a0 b0 c0 h1 h2 h3
  have hkill : ∀ f : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] (Fin 3 → ℂ), Function.Injective f → False := fun f hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle; omega
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · refine ⟨(Pi.single 1 1 : Qudit 3), (Pi.single 2 1 : Qudit 3),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 1),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 2), ?_, ?_⟩
      · exact horth_span _ _ (by simp [E00, dotProduct, tensorVecQ])
          (by simp [E120, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M2, ha, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, hb, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
      · exact horth_span _ _ (by simp [E00, dotProduct, tensorVecQ])
          (by simp [E120, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M2, ha, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, hb, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
    · -- `a = 0, b ≠ 0`: forces `y2 = y1 = x2 = 0`, `x0 = b*c1*y0 + t1*x1`, then `c1 = -b`, `r2 = 0`, `t1 = r1`, `s1 = b^2*r1 - b*s2`!
      have hkill_a0 : ∀ Φ ∈ GroundSpace1DOpenQ g' 3,
          Φ ![2, 2, 2] = 0 ∧ Φ ![2, 2, 1] = 0 ∧ Φ ![1, 1, 2] = 0 ∧
          Φ ![1, 1, 0] = b * c1 * Φ ![2, 2, 0] + t1 * Φ ![1, 1, 1] ∧
          (b + c1) * Φ ![2, 2, 0] = 0 ∧
          r2 * Φ ![1, 1, 1] = 0 ∧
          (t1 - r1) * Φ ![1, 1, 1] = 0 ∧
          (r1 - c1 * r2) * Φ ![1, 1, 0] - r1 * t1 * Φ ![1, 1, 1] + (s1 - c1 * s2) * Φ ![2, 2, 0] = 0 := by
        intro Φ hΦ; obtain ⟨e7, _, e12, e14, e13, e8, e10, e5, e4, e3, _⟩ := hPhi Φ hΦ
        rw [ha] at e7 e12 e14 e13 e8 e10 e5 e4
        have hy2 : Φ ![2, 2, 2] = 0 := (mul_eq_zero.mp (show (-2 * b) * Φ ![2, 2, 2] = 0 by linear_combination e12)).resolve_left
          (mul_ne_zero (by norm_num) hb)
        have hy1 : Φ ![2, 2, 1] = 0 := by linear_combination e14 - b * hy2
        have hx2 : Φ ![1, 1, 2] = 0 := by linear_combination e7 + b ^ 2 * hy2
        have hx0 : Φ ![1, 1, 0] = b * c1 * Φ ![2, 2, 0] + t1 * Φ ![1, 1, 1] := by
          linear_combination e8 + b * u1 * hy2
        have hbc1 : (b + c1) * Φ ![2, 2, 0] = 0 := by linear_combination -e13 + b * t1 * hy1 - u1 * hy2
        have h201 : Φ ![2, 0, 1] = 0 := by linear_combination e10 - b * r1 * hy1 + s1 * hy2
        have hr2 : r2 * Φ ![1, 1, 1] = 0 := by linear_combination e4 - b * r2 * hx2 - b * s2 * hy2 - s2 * hy1
        have ht1r1 : (t1 - r1) * Φ ![1, 1, 1] = 0 := by linear_combination e5 + b * s1 * hy2 - c1 * h201 - u1 * hy1
        have he3' : (r1 - c1 * r2) * Φ ![1, 1, 0] - r1 * t1 * Φ ![1, 1, 1] + (s1 - c1 * s2) * Φ ![2, 2, 0] = 0 := by
          linear_combination e3 + r2 * u1 * hx2 + s1 * t1 * hy1 + s2 * u1 * hy2
        exact ⟨hy2, hy1, hx2, hx0, hbc1, hr2, ht1r1, he3'⟩
      have hc1_eq : c1 = -b := by
        by_contra hne
        have hbc : b + c1 ≠ 0 := fun h0 => hne (by linear_combination h0)
        refine hkill
          { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![2, 0, 0], Φ.val ![1, 1, 1]]
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
        rw [injective_iff_map_eq_zero]; intro Φ h0
        obtain ⟨hy2, hy1, hx2, hx0, hbc1, _, _, _⟩ := hkill_a0 Φ.val Φ.2
        have hy0 : Φ.val ![2, 2, 0] = 0 := (mul_eq_zero.mp hbc1).resolve_left hbc
        have hx1 : Φ.val ![1, 1, 1] = 0 := congr_fun h0 2
        have hx0' : Φ.val ![1, 1, 0] = 0 := by rw [hx0, hy0, hx1]; ring
        exact Subtype.ext ((hPhi Φ.val Φ.2).2.2.2.2.2.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) hx0' hy0 hx1 hy1 hx2 hy2)
      have hr2_zero : r2 = 0 := by
        by_contra hr2
        refine hkill
          { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![2, 0, 0], Φ.val ![2, 2, 0]]
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
        rw [injective_iff_map_eq_zero]; intro Φ h0
        obtain ⟨hy2, hy1, hx2, hx0, _, hr2x, _, _⟩ := hkill_a0 Φ.val Φ.2
        have hx1 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp hr2x).resolve_left hr2
        have hy0 : Φ.val ![2, 2, 0] = 0 := congr_fun h0 2
        have hx0' : Φ.val ![1, 1, 0] = 0 := by rw [hx0, hy0, hx1]; ring
        exact Subtype.ext ((hPhi Φ.val Φ.2).2.2.2.2.2.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) hx0' hy0 hx1 hy1 hx2 hy2)
      have ht1_eq : t1 = r1 := by
        by_contra hne
        have htr : t1 - r1 ≠ 0 := sub_ne_zero.mpr hne
        refine hkill
          { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![2, 0, 0], Φ.val ![2, 2, 0]]
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
        rw [injective_iff_map_eq_zero]; intro Φ h0
        obtain ⟨hy2, hy1, hx2, hx0, _, _, htrx, _⟩ := hkill_a0 Φ.val Φ.2
        have hx1 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp htrx).resolve_left htr
        have hy0 : Φ.val ![2, 2, 0] = 0 := congr_fun h0 2
        have hx0' : Φ.val ![1, 1, 0] = 0 := by rw [hx0, hy0, hx1]; ring
        exact Subtype.ext ((hPhi Φ.val Φ.2).2.2.2.2.2.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) hx0' hy0 hx1 hy1 hx2 hy2)
      have hs1_eq : s1 = b ^ 2 * r1 - b * s2 := by
        by_contra hne
        have hs1ne : s1 + b * s2 - b ^ 2 * r1 ≠ 0 := fun h0 => hne (by linear_combination h0)
        refine hkill
          { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![2, 0, 0], Φ.val ![1, 1, 1]]
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
        rw [injective_iff_map_eq_zero]; intro Φ h0
        obtain ⟨hy2, hy1, hx2, hx0, _, _, _, he3'⟩ := hkill_a0 Φ.val Φ.2
        have hy0 : Φ.val ![2, 2, 0] = 0 := (mul_eq_zero.mp (show (s1 + b * s2 - b ^ 2 * r1) * Φ.val ![2, 2, 0] = 0 by
          rw [hx0, hc1_eq, hr2_zero, ht1_eq] at he3'; linear_combination he3')).resolve_left hs1ne
        have hx1 : Φ.val ![1, 1, 1] = 0 := congr_fun h0 2
        have hx0' : Φ.val ![1, 1, 0] = 0 := by rw [hx0, hy0, hx1]; ring
        exact Subtype.ext ((hPhi Φ.val Φ.2).2.2.2.2.2.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) hx0' hy0 hx1 hy1 hx2 hy2)
      let u : Qudit 3 := ![1, -r1, -(u1 + b ^ 2 * r1) / (2 * b)]
      let v : Qudit 3 := ![0, 1, b]
      refine ⟨u, v, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [u] using congr_fun h0 0),
        fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h0 1), ?_, ?_⟩
      · refine horth_span u v
          (by simp [E00, u, v, dotProduct, tensorVecQ])
          (by simp [E120, hc1_eq, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M2, ha, hr2_zero, ht1_eq, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, hs1_eq, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; field_simp [hb]; ring)
      · refine horth_span v u
          (by simp [E00, u, v, dotProduct, tensorVecQ])
          (by simp [E120, hc1_eq, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M2, ha, hr2_zero, ht1_eq, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three])
          (by simp [M3, hs1_eq, u, v, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]; field_simp [hb]; ring)
  · -- `a ≠ 0`, so by `hab`, `b ≠ 0`: `m44_zero_of_ab_ne` + `e13` eliminates `x0`, leaving only `(w0, u0, y0)` (dim ≤ 3)!
    have hb : b ≠ 0 := hab.resolve_left ha
    exfalso
    refine hkill
      { toFun := fun Φ => ![Φ.val ![0, 0, 0], Φ.val ![2, 0, 0], Φ.val ![2, 2, 0]]
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } ?_
    rw [injective_iff_map_eq_zero]; intro Φ h0
    obtain ⟨e7, e9, e12, e14, e13, _, _, _, _, _, hvan⟩ := hPhi Φ.val Φ.2
    obtain ⟨hx1, hy1, hx2, hy2⟩ := m44_zero_of_ab_ne ha hb e7 e9 e12 e14
    have hy0 : Φ.val ![2, 2, 0] = 0 := congr_fun h0 2
    have hx0 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (show a * Φ.val ![1, 1, 0] = 0 by
      linear_combination -e13 + a * t1 * hx1 + b * t1 * hy1 - b * hy0 - c1 * hy0 - u1 * hy2)).resolve_left ha
    exact Subtype.ext (hvan (congr_fun h0 0) (congr_fun h0 1) hx0 hy0 hx1 hy1 hx2 hy2)

/-- Helper for `branch1_1C`: applying triangular `F₂ = ![![1,0,0],![0,1,β₁/2],![0,0,1]]` kills the `yz` cross-term. -/
private lemma branch1_1C_F2_quad_step (P2 P3c : TwoQudit 3) (β₁ : ℂ)
    (hP2_11 : P2 (1, 1) = 1) (hP2_12 : P2 (1, 2) + P2 (2, 1) = 0) (hP2_22 : P2 (2, 2) = 0)
    (hP3_11 : P3c (1, 1) = 0) (hP3_12 : P3c (1, 2) + P3c (2, 1) = β₁) (hP3_22 : P3c (2, 2) = 1) :
    let F₂inv : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, -(β₁ / 2)], ![0, 0, 1]]
    let Q2 : TwoQudit 3 := localBasisE2 F₂inv *ᵥ P2
    let Q3 : TwoQudit 3 := localBasisE2 F₂inv *ᵥ P3c + (β₁ ^ 2 / 4) • Q2
    (Q2 (1, 1) = 1 ∧ Q2 (1, 2) + Q2 (2, 1) = 0 ∧ Q2 (2, 2) = 0) ∧
    (Q3 (1, 1) = 0 ∧ Q3 (1, 2) + Q3 (2, 1) = 0 ∧ Q3 (2, 2) = 1) := by
  intro F₂inv Q2 Q3
  have hQ2_eval : ∀ a b : Fin 3, Q2 (a, b) = ∑ i : Fin 3, ∑ j : Fin 3,
      F₂inv a i * F₂inv b j * P2 (i, j) := fun a b => by
    simp [Q2, Matrix.mulVec, dotProduct, localBasisE2, Fintype.sum_prod_type]
  have hQ3_eval : ∀ a b : Fin 3, Q3 (a, b) = (∑ i : Fin 3, ∑ j : Fin 3,
      F₂inv a i * F₂inv b j * P3c (i, j)) + (β₁ ^ 2 / 4) * Q2 (a, b) := fun a b => by
    simp [Q3, Matrix.mulVec, dotProduct, localBasisE2, Fintype.sum_prod_type]
  have hQ2 : Q2 (1, 1) = 1 ∧ Q2 (1, 2) + Q2 (2, 1) = 0 ∧ Q2 (2, 2) = 0 := by
    rw [hQ2_eval 1 1, hQ2_eval 1 2, hQ2_eval 2 1, hQ2_eval 2 2]
    simp [F₂inv, Fin.sum_univ_three]
    refine ⟨by linear_combination hP2_11 - (β₁ / 2) * hP2_12 + (β₁ ^ 2 / 4) * hP2_22,
            by linear_combination hP2_12 - β₁ * hP2_22,
            hP2_22⟩
  refine ⟨hQ2, ?_⟩
  rw [hQ3_eval 1 1, hQ3_eval 1 2, hQ3_eval 2 1, hQ3_eval 2 2]
  simp [F₂inv, Fin.sum_univ_three]
  refine ⟨by linear_combination hP3_11 - (β₁ / 2) * hP3_12 + (β₁ ^ 2 / 4) * hP3_22 + (β₁ ^ 2 / 4) * hQ2.1,
          by linear_combination hP3_12 - β₁ * hP3_22 + (β₁ ^ 2 / 4) * hQ2.2.1,
          by linear_combination hP3_22 + (β₁ ^ 2 / 4) * hQ2.2.2⟩

/-- Helper for `branch1_1C`: `F₃⁻¹ = ![![1,-k1,-k2],![0,1,0],![0,0,1]]` preserves bottom-right `2 × 2` entries. -/
private lemma branch1_1C_F3_bot (Q : TwoQudit 3) (k1 k2 : ℂ) (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
    (localBasisE2 ![![1, -k1, -k2], ![0, 1, 0], ![0, 0, 1]] *ᵥ Q) (i, j) = Q (i, j) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [Matrix.mulVec, dotProduct, localBasisE2, Fintype.sum_prod_type, Fin.sum_univ_three]

/-- Helper for `branch1_1C`: Step 3 (after diagonalizing `Q2, Q3` to `y^2, z^2` on `g₂ = localBasisOp3 (koszulDualOp h) E₁₂`),
    split into `e₀ ∈ X₂` (`1C-ii`: Case A / Case B / `e₁ ↔ e₂` swap) vs `e₀ ∉ X₂` (`1C-i`: `F₃` shift). -/
private lemma branch1_1C_after_diag (h : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (rowSpaceQ h) = 4)
    (hdim3D : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3))
    (E₁₂ : Matrix (Fin 3) (Fin 3) ℂ) (hE₁₂ : IsUnit E₁₂.det)
    (X₂ : Submodule ℂ (Qudit 3)) (hdimX₂ : Module.finrank ℂ X₂ = 2)
    (hX₂_e0 : ∀ x ∈ X₂, tensorVecQ x (Pi.single 0 1) ∈ opKerQ (localBasisOp3 (koszulDualOp h) E₁₂))
    (Q2 Q3 : TwoQudit 3)
    (hQ2_mem : Q2 ∈ opKerQ (localBasisOp3 (koszulDualOp h) E₁₂))
    (hQ3_mem : Q3 ∈ opKerQ (localBasisOp3 (koszulDualOp h) E₁₂))
    (hQ2_blk : Q2 (1, 1) = 1 ∧ Q2 (1, 2) + Q2 (2, 1) = 0 ∧ Q2 (2, 2) = 0)
    (hQ3_blk : Q3 (1, 1) = 0 ∧ Q3 (1, 2) + Q3 (2, 1) = 0 ∧ Q3 (2, 2) = 1) :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h := by
  classical
  let g₂ := localBasisOp3 (koszulDualOp h) E₁₂
  have hdimR₂ : Module.finrank ℂ (opKerQ g₂) = 4 := by
    rw [finrank_opKerQ_localBasisOp3 _ E₁₂ hE₁₂, opKerQ_koszulDualOp, hdimR]
  have hdim3₂ : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g₂ 3) := by
    rw [finrank_gs_localBasisOp3 _ E₁₂ hE₁₂ 3]; exact hdim3D
  by_cases he0_in : (Pi.single 0 1 : Qudit 3) ∈ X₂
  · -- **1C-ii**: `E_{00} ∈ opKerQ g₂`, pick nonzero `w ∈ X₂` with `w 0 = 0`!
    let ev0 : X₂ →ₗ[ℂ] ℂ := { toFun := fun x => x.val 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hker0_pos : 0 < Module.finrank ℂ (LinearMap.ker ev0) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev0
      have hrg : Module.finrank ℂ (LinearMap.range ev0) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
      rw [hdimX₂] at hrn; omega
    have hker0_ne : LinearMap.ker ev0 ≠ ⊥ := fun hbot => by
      rw [hbot, finrank_bot] at hker0_pos; exact lt_irrefl 0 hker0_pos
    obtain ⟨⟨w, hwX⟩, hw0, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker0_ne
    have hw_ne0 : w ≠ 0 := fun h0 => hwne (Subtype.ext h0)
    have hw0' : w 0 = 0 := hw0
    have hE00_g2 : (fun p0 : Fin 3 × Fin 3 => if p0 = (0, 0) then (1 : ℂ) else 0) ∈ opKerQ g₂ := by
      have heq : (fun p0 : Fin 3 × Fin 3 => if p0 = (0, 0) then (1 : ℂ) else 0) =
          tensorVecQ (Pi.single 0 1) (Pi.single 0 1) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
      rw [heq]; exact hX₂_e0 _ he0_in
    let a := Q2 (1, 2); let b := Q3 (1, 2)
    have hQ2_21 : Q2 (2, 1) = -a := by linear_combination hQ2_blk.2.1
    have hQ3_21 : Q3 (2, 1) = -b := by linear_combination hQ3_blk.2.1
    by_cases hw2 : w 2 = 0
    · have hw1 : w 1 ≠ 0 := fun h1 => hw_ne0 (by ext k; fin_cases k; exact hw0'; exact h1; exact hw2)
      have hE10_g2 : (fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ g₂ := by
        have heq : (fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0) =
            (w 1)⁻¹ • tensorVecQ w (Pi.single 0 1) := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, hw0', hw2, inv_mul_cancel₀ hw1]
        rw [heq]; exact (opKerQ g₂).smul_mem _ (hX₂_e0 w hwX)
      let M2' : TwoQudit 3 := Q2 - Q2 (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
        Q2 (1, 0) • (fun p0 => if p0 = (1, 0) then 1 else 0)
      let M3' : TwoQudit 3 := Q3 - Q3 (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
        Q3 (1, 0) • (fun p0 => if p0 = (1, 0) then 1 else 0)
      have hM2'_m : M2' ∈ opKerQ g₂ := (opKerQ g₂).sub_mem ((opKerQ g₂).sub_mem hQ2_mem ((opKerQ g₂).smul_mem _ hE00_g2)) ((opKerQ g₂).smul_mem _ hE10_g2)
      have hM3'_m : M3' ∈ opKerQ g₂ := (opKerQ g₂).sub_mem ((opKerQ g₂).sub_mem hQ3_mem ((opKerQ g₂).smul_mem _ hE00_g2)) ((opKerQ g₂).smul_mem _ hE10_g2)
      have hM2'_eq : M2' = fun p0 => match p0 with
          | (0, 0) => 0 | (0, 1) => Q2 (0, 1) | (0, 2) => Q2 (0, 2)
          | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => a
          | (2, 0) => Q2 (2, 0) | (2, 1) => -a | (2, 2) => 0 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [M2', hQ2_blk.1, hQ2_blk.2.2, hQ2_21, a]
      have hM3'_eq : M3' = fun p0 => match p0 with
          | (0, 0) => 0 | (0, 1) => Q3 (0, 1) | (0, 2) => Q3 (0, 2)
          | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => b
          | (2, 0) => Q3 (2, 0) | (2, 1) => -b | (2, 2) => 1 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [M3', hQ3_blk.1, hQ3_blk.2.2, hQ3_21, b]
      rw [hM2'_eq] at hM2'_m; rw [hM3'_eq] at hM3'_m
      obtain ⟨u, v, hu, hv, huv, hvu⟩ := branch1_1Cii_caseA g₂ hdimR₂ hdim3₂ a b
        (Q2 (0, 1)) (Q2 (0, 2)) (Q3 (0, 1)) (Q3 (0, 2)) (Q2 (2, 0)) (Q3 (2, 0)) hE00_g2 hE10_g2 hM2'_m hM3'_m
      exact period2_of_dual_localBasis h E₁₂ hE₁₂ u v hu hv huv hvu
    · let c1 : ℂ := (w 2)⁻¹ * w 1
      have hE120_g2 : (fun p0 : Fin 3 × Fin 3 => (if p0 = (1, 0) then c1 else 0) + (if p0 = (2, 0) then 1 else 0)) ∈ opKerQ g₂ := by
        have heq : (fun p0 : Fin 3 × Fin 3 => (if p0 = (1, 0) then c1 else 0) + (if p0 = (2, 0) then 1 else 0)) =
            (w 2)⁻¹ • tensorVecQ w (Pi.single 0 1) := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, hw0', c1, inv_mul_cancel₀ hw2]
        rw [heq]; exact (opKerQ g₂).smul_mem _ (hX₂_e0 w hwX)
      by_cases hab : a = 0 ∨ b ≠ 0
      · let M2' : TwoQudit 3 := Q2 - Q2 (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
          Q2 (2, 0) • (fun p0 => (if p0 = (1, 0) then c1 else 0) + (if p0 = (2, 0) then 1 else 0))
        let M3' : TwoQudit 3 := Q3 - Q3 (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
          Q3 (2, 0) • (fun p0 => (if p0 = (1, 0) then c1 else 0) + (if p0 = (2, 0) then 1 else 0))
        have hM2'_m : M2' ∈ opKerQ g₂ := (opKerQ g₂).sub_mem ((opKerQ g₂).sub_mem hQ2_mem ((opKerQ g₂).smul_mem _ hE00_g2)) ((opKerQ g₂).smul_mem _ hE120_g2)
        have hM3'_m : M3' ∈ opKerQ g₂ := (opKerQ g₂).sub_mem ((opKerQ g₂).sub_mem hQ3_mem ((opKerQ g₂).smul_mem _ hE00_g2)) ((opKerQ g₂).smul_mem _ hE120_g2)
        have hM2'_eq : M2' = fun p0 => match p0 with
            | (0, 0) => 0 | (0, 1) => Q2 (0, 1) | (0, 2) => Q2 (0, 2)
            | (1, 0) => Q2 (1, 0) - Q2 (2, 0) * c1 | (1, 1) => 1 | (1, 2) => a
            | (2, 0) => 0 | (2, 1) => -a | (2, 2) => 0 := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [M2', hQ2_blk.1, hQ2_blk.2.2, hQ2_21, a]
        have hM3'_eq : M3' = fun p0 => match p0 with
            | (0, 0) => 0 | (0, 1) => Q3 (0, 1) | (0, 2) => Q3 (0, 2)
            | (1, 0) => Q3 (1, 0) - Q3 (2, 0) * c1 | (1, 1) => 0 | (1, 2) => b
            | (2, 0) => 0 | (2, 1) => -b | (2, 2) => 1 := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [M3', hQ3_blk.1, hQ3_blk.2.2, hQ3_21, b]
        rw [hM2'_eq] at hM2'_m; rw [hM3'_eq] at hM3'_m
        obtain ⟨u, v, hu, hv, huv, hvu⟩ := branch1_1Cii_caseB_a0_or_ab g₂ hdimR₂ hdim3₂ c1 a b
          (Q2 (0, 1)) (Q2 (0, 2)) (Q3 (0, 1)) (Q3 (0, 2)) (Q2 (1, 0) - Q2 (2, 0) * c1) (Q3 (1, 0) - Q3 (2, 0) * c1)
          hab hE00_g2 hE120_g2 hM2'_m hM3'_m
        exact period2_of_dual_localBasis h E₁₂ hE₁₂ u v hu hv huv hvu
      · push Not at hab; rcases hab with ⟨ha, hb0⟩
        let Fsw : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
        have hFsw : IsUnit Fsw.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [Fsw]
        have hFsw_sq : Fsw * Fsw = 1 := by
          ext i j; change (∑ k : Fin 3, Fsw i k * Fsw k j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
          rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [Fsw]
        let E₃ := E₁₂ * Fsw
        have hE₃ : IsUnit E₃.det := by simp only [E₃, Matrix.det_mul]; exact hE₁₂.mul hFsw
        let g₃ := localBasisOp3 (koszulDualOp h) E₃
        have hdimR₃ : Module.finrank ℂ (opKerQ g₃) = 4 := by
          rw [finrank_opKerQ_localBasisOp3 _ E₃ hE₃, opKerQ_koszulDualOp, hdimR]
        have hdim3₃ : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g₃ 3) := by
          rw [finrank_gs_localBasisOp3 _ E₃ hE₃ 3]; exact hdim3D
        have hsw_mem : ∀ M ∈ opKerQ g₂, (localBasisE2 Fsw *ᵥ M) ∈ opKerQ g₃ := fun M hM => by
          rw [mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_mul_p2,
            show E₃ * Fsw = E₁₂ by simp [E₃, Matrix.mul_assoc, hFsw_sq]]
          exact (mem_opKerQ_localBasisOp3_iff _ E₁₂ M).mp hM
        have hE00_3 : (fun p0 : Fin 3 × Fin 3 => if p0 = (0, 0) then (1 : ℂ) else 0) ∈ opKerQ g₃ := by
          convert hsw_mem _ hE00_g2 using 1
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mulVec, dotProduct, localBasisE2, Fsw]
        let Q2s : TwoQudit 3 := localBasisE2 Fsw *ᵥ Q3
        let Q3s : TwoQudit 3 := localBasisE2 Fsw *ᵥ Q2
        have hQ2s_m : Q2s ∈ opKerQ g₃ := hsw_mem Q3 hQ3_mem
        have hQ3s_m : Q3s ∈ opKerQ g₃ := hsw_mem Q2 hQ2_mem
        have hQ2s_val : ∀ i j : Fin 3, Q2s (i, j) = Q3 (if i = 0 then 0 else if i = 1 then 2 else 1,
            if j = 0 then 0 else if j = 1 then 2 else 1) := fun i j => by
          fin_cases i <;> fin_cases j <;>
            simp [Q2s, Matrix.mulVec, dotProduct, localBasisE2, Fsw, Fintype.sum_prod_type, Fin.sum_univ_three]
        have hQ3s_val : ∀ i j : Fin 3, Q3s (i, j) = Q2 (if i = 0 then 0 else if i = 1 then 2 else 1,
            if j = 0 then 0 else if j = 1 then 2 else 1) := fun i j => by
          fin_cases i <;> fin_cases j <;>
            simp [Q3s, Matrix.mulVec, dotProduct, localBasisE2, Fsw, Fintype.sum_prod_type, Fin.sum_univ_three]
        have hsw_E120 : (fun p0 : Fin 3 × Fin 3 => (if p0 = (1, 0) then 1 else 0) + (if p0 = (2, 0) then c1 else 0)) ∈ opKerQ g₃ := by
          convert hsw_mem _ hE120_g2 using 1
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mulVec, dotProduct, localBasisE2, Fsw, Fintype.sum_prod_type, Fin.sum_univ_three]
        by_cases hc1 : c1 = 0
        · have hE10_3 : (fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ g₃ := by
            convert hsw_E120 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [hc1]
          let M2s := Q2s - Q2s (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
            Q2s (1, 0) • (fun p0 => if p0 = (1, 0) then 1 else 0)
          let M3s := Q3s - Q3s (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
            Q3s (1, 0) • (fun p0 => if p0 = (1, 0) then 1 else 0)
          have hM2s_m : M2s ∈ opKerQ g₃ := (opKerQ g₃).sub_mem ((opKerQ g₃).sub_mem hQ2s_m ((opKerQ g₃).smul_mem _ hE00_3)) ((opKerQ g₃).smul_mem _ hE10_3)
          have hM3s_m : M3s ∈ opKerQ g₃ := (opKerQ g₃).sub_mem ((opKerQ g₃).sub_mem hQ3s_m ((opKerQ g₃).smul_mem _ hE00_3)) ((opKerQ g₃).smul_mem _ hE10_3)
          have hM2s_eq : M2s = fun p0 => match p0 with
              | (0, 0) => 0 | (0, 1) => Q2s (0, 1) | (0, 2) => Q2s (0, 2)
              | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => 0
              | (2, 0) => Q2s (2, 0) | (2, 1) => -0 | (2, 2) => 0 := by
            ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
              simp [M2s, hQ2s_val, hQ3_blk.1, hQ3_blk.2.2, hQ3_21, b, hb0]
          have hM3s_eq : M3s = fun p0 => match p0 with
              | (0, 0) => 0 | (0, 1) => Q3s (0, 1) | (0, 2) => Q3s (0, 2)
              | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => -a
              | (2, 0) => Q3s (2, 0) | (2, 1) => -(-a) | (2, 2) => 1 := by
            ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
              simp [M3s, hQ3s_val, hQ2_blk.1, hQ2_blk.2.2, hQ2_21, a]
          rw [hM2s_eq] at hM2s_m; rw [hM3s_eq] at hM3s_m
          obtain ⟨u, v, hu, hv, huv, hvu⟩ := branch1_1Cii_caseA g₃ hdimR₃ hdim3₃ 0 (-a)
            (Q2s (0, 1)) (Q2s (0, 2)) (Q3s (0, 1)) (Q3s (0, 2)) (Q2s (2, 0)) (Q3s (2, 0)) hE00_3 hE10_3 hM2s_m hM3s_m
          exact period2_of_dual_localBasis h E₃ hE₃ u v hu hv huv hvu
        · have hE120_3 : (fun p0 : Fin 3 × Fin 3 => (if p0 = (1, 0) then c1⁻¹ else 0) + (if p0 = (2, 0) then 1 else 0)) ∈ opKerQ g₃ := by
            convert (opKerQ g₃).smul_mem c1⁻¹ hsw_E120 using 1
            ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel₀ hc1]
          let M2s := Q2s - Q2s (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
            Q2s (2, 0) • (fun p0 => (if p0 = (1, 0) then c1⁻¹ else 0) + (if p0 = (2, 0) then 1 else 0))
          let M3s := Q3s - Q3s (0, 0) • (fun p0 => if p0 = (0, 0) then 1 else 0) -
            Q3s (2, 0) • (fun p0 => (if p0 = (1, 0) then c1⁻¹ else 0) + (if p0 = (2, 0) then 1 else 0))
          have hM2s_m : M2s ∈ opKerQ g₃ := (opKerQ g₃).sub_mem ((opKerQ g₃).sub_mem hQ2s_m ((opKerQ g₃).smul_mem _ hE00_3)) ((opKerQ g₃).smul_mem _ hE120_3)
          have hM3s_m : M3s ∈ opKerQ g₃ := (opKerQ g₃).sub_mem ((opKerQ g₃).sub_mem hQ3s_m ((opKerQ g₃).smul_mem _ hE00_3)) ((opKerQ g₃).smul_mem _ hE120_3)
          have hM2s_eq : M2s = fun p0 => match p0 with
              | (0, 0) => 0 | (0, 1) => Q2s (0, 1) | (0, 2) => Q2s (0, 2)
              | (1, 0) => Q2s (1, 0) - Q2s (2, 0) * c1⁻¹ | (1, 1) => 1 | (1, 2) => 0
              | (2, 0) => 0 | (2, 1) => -0 | (2, 2) => 0 := by
            ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
              simp [M2s, hQ2s_val, hQ3_blk.1, hQ3_blk.2.2, hQ3_21, b, hb0]
          have hM3s_eq : M3s = fun p0 => match p0 with
              | (0, 0) => 0 | (0, 1) => Q3s (0, 1) | (0, 2) => Q3s (0, 2)
              | (1, 0) => Q3s (1, 0) - Q3s (2, 0) * c1⁻¹ | (1, 1) => 0 | (1, 2) => -a
              | (2, 0) => 0 | (2, 1) => -(-a) | (2, 2) => 1 := by
            ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
              simp [M3s, hQ3s_val, hQ2_blk.1, hQ2_blk.2.2, hQ2_21, a]
          rw [hM2s_eq] at hM2s_m; rw [hM3s_eq] at hM3s_m
          obtain ⟨u, v, hu, hv, huv, hvu⟩ := branch1_1Cii_caseB_a0_or_ab g₃ hdimR₃ hdim3₃ c1⁻¹ 0 (-a)
            (Q2s (0, 1)) (Q2s (0, 2)) (Q3s (0, 1)) (Q3s (0, 2)) (Q2s (1, 0) - Q2s (2, 0) * c1⁻¹) (Q3s (1, 0) - Q3s (2, 0) * c1⁻¹)
            (Or.inl rfl) hE00_3 hE120_3 hM2s_m hM3s_m
          exact period2_of_dual_localBasis h E₃ hE₃ u v hu hv huv hvu
  · -- **1C-i** (`e₀ ∉ X₂`): shift via `F₃ = ![![1, k1, k2], ![0, 1, 0], ![0, 0, 1]]`!
    let proj12 : X₂ →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x => ![x.val 1, x.val 2], map_add' := fun _ _ => by ext i; fin_cases i <;> rfl,
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    have hinj12 : Function.Injective proj12 := by
      rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ h0
      have hx1 : x 1 = 0 := congr_fun h0 0; have hx2 : x 2 = 0 := congr_fun h0 1
      have hx_eq : x = x 0 • Pi.single 0 1 := by ext k; fin_cases k; simp; simp [hx1]; simp [hx2]
      by_cases hx0 : x 0 = 0
      · apply Subtype.ext; change x = 0; exact hx_eq.trans (by rw [hx0, zero_smul])
      · exfalso; apply he0_in
        have hmem := X₂.smul_mem (x 0)⁻¹ hx
        have h1 : (x 0)⁻¹ • x = Pi.single 0 1 := by
          ext k; fin_cases k <;> simp [hx1, hx2, inv_mul_cancel₀ hx0]
        rwa [h1] at hmem
    have hsurj12 : Function.Surjective proj12 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker proj12
      rw [LinearMap.ker_eq_bot.mpr hinj12, finrank_bot, add_zero, hdimX₂] at hrn
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simp; omega))
    obtain ⟨⟨v1, hv1X⟩, hv1⟩ := hsurj12 ![1, 0]
    obtain ⟨⟨v2, hv2X⟩, hv2⟩ := hsurj12 ![0, 1]
    let k1 := v1 0; let k2 := v2 0
    have hv1_eq : v1 = ![k1, 1, 0] := by ext i; fin_cases i; rfl; exact congr_fun hv1 0; exact congr_fun hv1 1
    have hv2_eq : v2 = ![k2, 0, 1] := by ext i; fin_cases i; rfl; exact congr_fun hv2 0; exact congr_fun hv2 1
    let F₃ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, k1, k2], ![0, 1, 0], ![0, 0, 1]]
    have hF₃ : IsUnit F₃.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [F₃]
    have hF₃_inv : F₃⁻¹ = ![![1, -k1, -k2], ![0, 1, 0], ![0, 0, 1]] := by
      apply Matrix.inv_eq_right_inv
      ext i j; change (∑ k : Fin 3, F₃ i k * (![![1, -k1, -k2], ![0, 1, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℂ) k j) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [F₃]
    let E₃ := E₁₂ * F₃
    have hE₃ : IsUnit E₃.det := by simp only [E₃, Matrix.det_mul]; exact hE₁₂.mul hF₃
    let g₃ := localBasisOp3 (koszulDualOp h) E₃
    have hdimR₃ : Module.finrank ℂ (opKerQ g₃) = 4 := by
      rw [finrank_opKerQ_localBasisOp3 _ E₃ hE₃, opKerQ_koszulDualOp, hdimR]
    have hdim3₃ : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g₃ 3) := by
      rw [finrank_gs_localBasisOp3 _ E₃ hE₃ 3]; exact hdim3D
    have hF3_mem : ∀ M ∈ opKerQ g₂, (localBasisE2 F₃⁻¹ *ᵥ M) ∈ opKerQ g₃ := fun M hM => by
      rw [mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_mul_p2,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF₃, Matrix.mul_one]
      exact (mem_opKerQ_localBasisOp3_iff _ E₁₂ M).mp hM
    have hE10_3 : (fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ g₃ := by
      have h1 := hF3_mem _ (hX₂_e0 v1 hv1X)
      rw [localBasisE2_mulVec_tensorVecQ] at h1
      convert h1 using 1
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [tensorVecQ, hv1_eq, hF₃_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hE20_3 : (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ g₃ := by
      have h1 := hF3_mem _ (hX₂_e0 v2 hv2X)
      rw [localBasisE2_mulVec_tensorVecQ] at h1
      convert h1 using 1
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [tensorVecQ, hv2_eq, hF₃_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    let R2 := localBasisE2 F₃⁻¹ *ᵥ Q2
    let R3 := localBasisE2 F₃⁻¹ *ᵥ Q3
    have hR2_m : R2 ∈ opKerQ g₃ := hF3_mem Q2 hQ2_mem
    have hR3_m : R3 ∈ opKerQ g₃ := hF3_mem Q3 hQ3_mem
    have hR2_bot : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → R2 (i, j) = Q2 (i, j) := fun i j hi hj => by
      dsimp only [R2]; rw [hF₃_inv]; exact branch1_1C_F3_bot Q2 k1 k2 i j hi hj
    have hR3_bot : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → R3 (i, j) = Q3 (i, j) := fun i j hi hj => by
      dsimp only [R3]; rw [hF₃_inv]; exact branch1_1C_F3_bot Q3 k1 k2 i j hi hj
    let M2c := R2 - R2 (1, 0) • (fun p0 => if p0 = (1, 0) then 1 else 0) - R2 (2, 0) • (fun p0 => if p0 = (2, 0) then 1 else 0)
    let M3c := R3 - R3 (1, 0) • (fun p0 => if p0 = (1, 0) then 1 else 0) - R3 (2, 0) • (fun p0 => if p0 = (2, 0) then 1 else 0)
    have hM2c_m : M2c ∈ opKerQ g₃ := (opKerQ g₃).sub_mem ((opKerQ g₃).sub_mem hR2_m ((opKerQ g₃).smul_mem _ hE10_3)) ((opKerQ g₃).smul_mem _ hE20_3)
    have hM3c_m : M3c ∈ opKerQ g₃ := (opKerQ g₃).sub_mem ((opKerQ g₃).sub_mem hR3_m ((opKerQ g₃).smul_mem _ hE10_3)) ((opKerQ g₃).smul_mem _ hE20_3)
    let a := Q2 (1, 2); let b := Q3 (1, 2)
    have hQ2_21 : Q2 (2, 1) = -a := by linear_combination hQ2_blk.2.1
    have hQ3_21 : Q3 (2, 1) = -b := by linear_combination hQ3_blk.2.1
    have hM2c_eq : M2c = fun p0 => match p0 with
        | (0, 0) => R2 (0, 0) | (0, 1) => R2 (0, 1) | (0, 2) => R2 (0, 2)
        | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => a
        | (2, 0) => 0 | (2, 1) => -a | (2, 2) => 0 := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [M2c, hR2_bot, hQ2_blk.1, hQ2_blk.2.2, hQ2_21, a]
    have hM3c_eq : M3c = fun p0 => match p0 with
        | (0, 0) => R3 (0, 0) | (0, 1) => R3 (0, 1) | (0, 2) => R3 (0, 2)
        | (1, 0) => 0 | (1, 1) => 0 | (1, 2) => b
        | (2, 0) => 0 | (2, 1) => -b | (2, 2) => 1 := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [M3c, hR3_bot, hQ3_blk.1, hQ3_blk.2.2, hQ3_21, b]
    rw [hM2c_eq] at hM2c_m; rw [hM3c_eq] at hM3c_m
    obtain ⟨hp0, hq0⟩ := branch1_1Ci_pq_zero g₃ hdimR₃ hdim3₃
      (R2 (0, 0)) (R3 (0, 0)) a b (R2 (0, 1)) (R2 (0, 2)) (R3 (0, 1)) (R3 (0, 2)) hE10_3 hE20_3 hM2c_m hM3c_m
    have hli3 : LinearIndependent ℂ ![(fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0),
        (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0), M2c, M3c] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      · simpa [Fin.sum_univ_four, hM2c_eq, hM3c_eq] using congr_fun hc (1, 0)
      · simpa [Fin.sum_univ_four, hM2c_eq, hM3c_eq] using congr_fun hc (2, 0)
      · simpa [Fin.sum_univ_four, hM2c_eq, hM3c_eq] using congr_fun hc (1, 1)
      · simpa [Fin.sum_univ_four, hM2c_eq, hM3c_eq] using congr_fun hc (2, 2)
    have hsp3 : opKerQ g₃ = Submodule.span ℂ {(fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0),
        (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0), M2c, M3c} := by
      have hle : Submodule.span ℂ ({(fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0),
          (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0), M2c, M3c} : Set (TwoQudit 3)) ≤ opKerQ g₃ := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
        · exact hE10_3
        · exact hE20_3
        · rw [hM2c_eq]; exact hM2c_m
        · rw [hM3c_eq]; exact hM3c_m
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hset : Submodule.span ℂ ({(fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0),
          (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0), M2c, M3c} : Set (TwoQudit 3)) =
          Submodule.span ℂ (Set.range ![(fun p0 : Fin 3 × Fin 3 => if p0 = (1, 0) then (1 : ℂ) else 0),
            (fun p0 : Fin 3 × Fin 3 => if p0 = (2, 0) then (1 : ℂ) else 0), M2c, M3c]) := by
        congr 1; exact range_vec4_p2 _ _ _ _
      rw [hset, finrank_span_eq_card hli3, hdimR₃]; simp
    have he00_orth : ∀ R ∈ opKerQ g₃, R ⬝ᵥ tensorVecQ (Pi.single 0 1) (Pi.single 0 1) = 0 := by
      intro R hR; rw [hsp3] at hR
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
      · rintro _ (rfl | rfl | rfl | rfl)
        · simp [dotProduct, tensorVecQ]
        · simp [dotProduct, tensorVecQ]
        · simp [hM2c_eq, hp0, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]
        · simp [hM3c_eq, hq0, dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]
      · simp
      · intro _ _ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
      · intro α _ _ h1; rw [smul_dotProduct, h1, smul_zero]
    exact period2_of_dual_localBasis h E₃ hE₃ (Pi.single 0 1) (Pi.single 0 1)
      (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0))
      (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0)) he00_orth he00_orth

/-- **Branch 1C**: Whenever `dim K = 5`, `4 ≤ dim G_3(koszulDualOp h)`, and `X ⊗ v₀ ≤ rowSpaceQ h`
    (`dim X = 2, v₀ ≠ 0`), `h` admits a nonzero period-2 product state `u ⊗ v, v ⊗ u ∈ opKerQ h`! -/
private lemma branch1_1C (h : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (rowSpaceQ h) = 4)
    (hdim3D : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3))
    (X : Submodule ℂ (Qudit 3)) (hdimX : Module.finrank ℂ X = 2)
    (v₀ : Qudit 3) (hv₀ : v₀ ≠ 0) (hXv : ∀ x ∈ X, tensorVecQ x v₀ ∈ rowSpaceQ h) :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h := by
  classical
  -- Step 1: Pick invertible `E₀` with `E₀ *ᵥ e₀ = v₀`, moving `v₀ ↦ e₀` in `g₀ := localBasisOp3 (koszulDualOp h) E₀`!
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({v₀} : Set (Qudit 3)))
  have hdimVc : Module.finrank ℂ Vc = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVc
    have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
    rw [finrank_span_singleton hv₀, h3] at hsum; omega
  let bVc : Module.Basis (Fin 2) ℂ Vc := Module.finBasisOfFinrankEq ℂ Vc hdimVc
  have hE0_li : LinearIndependent ℂ ![v₀, (bVc 0).val, (bVc 1).val] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmem : c 0 • v₀ ∈ Submodule.span ℂ ({v₀} : Set (Qudit 3)) ⊓ Vc := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      have heq : c 0 • v₀ = (-c 1) • (bVc 0).val + (-c 2) • (bVc 1).val := by
        ext i; have hi := congr_fun hc i
        have hv0 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 0 = v₀ := rfl
        have hv1 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 1 = (bVc 0).val := rfl
        have hv2 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 2 = (bVc 1).val := rfl
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv0, hv1, hv2] at hi ⊢
        linear_combination hi
      rw [heq]; exact Vc.add_mem (Vc.smul_mem _ (bVc 0).2) (Vc.smul_mem _ (bVc 1).2)
    rw [hVc.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hv₀
    have h12 : ∀ j : Fin 2, (![c 1, c 2] j) = 0 :=
      Fintype.linearIndependent_iff.mp bVc.linearIndependent ![c 1, c 2] (Subtype.ext (by
        simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add, Matrix.cons_val_one, Matrix.cons_val_two] at hc
        simpa [Fin.sum_univ_two] using hc))
    intro i; fin_cases i; exact hc0; exact h12 0; exact h12 1
  let E₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v₀, (bVc 0).val, (bVc 1).val] j) i
  have hE₀ : IsUnit E₀.det := isUnit_det_of_cols_li _ _ _ hE0_li
  let g₀ := localBasisOp3 (koszulDualOp h) E₀
  have hdimR₀ : Module.finrank ℂ (opKerQ g₀) = 4 := by
    rw [finrank_opKerQ_localBasisOp3 _ E₀ hE₀, opKerQ_koszulDualOp, hdimR]
  have hdim3₀ : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g₀ 3) := by
    rw [finrank_gs_localBasisOp3 _ E₀ hE₀ 3]; exact hdim3D
  let eE₀ : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
    { toFun := E₀.mulVecLin, invFun := E₀⁻¹.mulVecLin,
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE₀],
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE₀],
      map_add' := map_add _, map_smul' := map_smul _ }
  let X₀ : Submodule ℂ (Qudit 3) := X.map eE₀.symm.toLinearMap
  have hdimX₀ : Module.finrank ℂ X₀ = 2 := by rw [LinearEquiv.finrank_map_eq, hdimX]
  have hX₀_e0 : ∀ x ∈ X₀, tensorVecQ x (Pi.single 0 1) ∈ opKerQ g₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [tensorVecQ_mem_opKerQ_localBasisOp3_iff, opKerQ_koszulDualOp]
    have h1 : E₀ *ᵥ (E₀⁻¹ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE₀, Matrix.one_mulVec]
    have h2 : E₀ *ᵥ Pi.single 0 1 = v₀ := by ext i; simp [E₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    change tensorVecQ (E₀ *ᵥ (E₀⁻¹ *ᵥ x)) (E₀ *ᵥ Pi.single 0 1) ∈ rowSpaceQ h
    rw [h1, h2]; exact hXv x hx
  -- Helper: any basis change `F` with `F *ᵥ e₀ = e₀` preserves `X' ⊗ e₀ ≤ opKerQ g'` and pulls back to `h`!
  -- Now inspect the bottom-right `2 × 2` block restriction `resU : opKerQ g₀ →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ)`.
  let resU : opKerQ g₀ →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
    { toFun := fun M p => M.val (p.1.succ, p.2.succ)
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- Notice `X₀ ⊗ e₀` (dim 2) lies inside `ker resU`, so `dim range resU ≤ 2`!
  let bX₀ : Module.Basis (Fin 2) ℂ X₀ := Module.finBasisOfFinrankEq ℂ X₀ hdimX₀
  let Kx₀ : Submodule ℂ (opKerQ g₀) := Submodule.span ℂ
    {⟨tensorVecQ (bX₀ 0).val (Pi.single 0 1), hX₀_e0 _ (bX₀ 0).2⟩,
     ⟨tensorVecQ (bX₀ 1).val (Pi.single 0 1), hX₀_e0 _ (bX₀ 1).2⟩}
  have hKx₀_le_ker : Kx₀ ≤ LinearMap.ker resU := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;>
      (change _ ∈ LinearMap.ker resU; rw [LinearMap.mem_ker]; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [resU, tensorVecQ])
  have hli_Kx₀ : LinearIndependent ℂ
      ![(⟨tensorVecQ (bX₀ 0).val (Pi.single 0 1), hX₀_e0 _ (bX₀ 0).2⟩ : opKerQ g₀),
        ⟨tensorVecQ (bX₀ 1).val (Pi.single 0 1), hX₀_e0 _ (bX₀ 1).2⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcomb : c 0 • (bX₀ 0).val + c 1 • (bX₀ 1).val = 0 := by
      ext a; have ha := congr_fun (congr_arg Subtype.val hc) (a, 0)
      simpa [Fin.sum_univ_two, tensorVecQ] using ha
    exact Fintype.linearIndependent_iff.mp bX₀.linearIndependent c (Subtype.ext (by simpa [Fin.sum_univ_two] using hcomb))
  have hdim_Kx₀ : Module.finrank ℂ Kx₀ = 2 := by
    have hset : Kx₀ = Submodule.span ℂ (Set.range
        ![(⟨tensorVecQ (bX₀ 0).val (Pi.single 0 1), hX₀_e0 _ (bX₀ 0).2⟩ : opKerQ g₀),
          ⟨tensorVecQ (bX₀ 1).val (Pi.single 0 1), hX₀_e0 _ (bX₀ 1).2⟩]) := by
      dsimp only [Kx₀]; congr 1; exact range_vec2_p2 _ _
    rw [hset, finrank_span_eq_card hli_Kx₀]; simp
  have hrg_le2 : Module.finrank ℂ (LinearMap.range resU) ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resU
    have hge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker resU) := by
      have := Submodule.finrank_mono hKx₀_le_ker; omega
    rw [hdimR₀] at hrn; omega
  -- Consider the quadratic form map `qMap : opKerQ g₀ →ₗ[ℂ] (Fin 3 → ℂ)` sending `M ↦ (M(1,1), M(1,2)+M(2,1), M(2,2))`!
  -- Wait: if there exists `(y, z) ≠ (0, 0)` annihilating ALL `M ∈ opKerQ g₀` on `![0, y, z] ⊗ ![0, y, z]`, we're DONE!
  by_cases hroot : ∃ y z : ℂ, (y ≠ 0 ∨ z ≠ 0) ∧
      ∀ M ∈ opKerQ g₀, M ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0
  · rcases hroot with ⟨y, z, hyz, hkill⟩
    have hu_ne : (![0, y, z] : Qudit 3) ≠ 0 := fun h0 => by
      rcases hyz with hy | hz
      · exact hy (by simpa using congr_fun h0 1)
      · exact hz (by simpa using congr_fun h0 2)
    exact period2_of_dual_localBasis h E₀ hE₀ ![0, y, z] ![0, y, z] hu_ne hu_ne hkill hkill
  · -- NO common nonzero root `(y, z)` on `span{e₁, e₂}`!
    push Not at hroot
    -- Therefore `dim range resU = 2` (if `≤ 1`, 1 binary quadratic form always has a nonzero root!),
    -- and we have two complementing basis matrices `M2a, M3a` whose quadratic forms `q2, q3` have NO common nonzero root!
    have hker_eq_Kx₀ : LinearMap.ker resU = Kx₀ := by
      -- First check `dim range resU = 2`!
      by_contra hne
      have hgt2 : 3 ≤ Module.finrank ℂ (LinearMap.ker resU) := by
        have hlt : Kx₀ < LinearMap.ker resU := lt_of_le_of_ne hKx₀_le_ker (Ne.symm hne)
        have := Submodule.finrank_lt_finrank_of_lt hlt; omega
      have hrg_le1 : Module.finrank ℂ (LinearMap.range resU) ≤ 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker resU; rw [hdimR₀] at hrn; omega
      -- Every element of `range resU` is a scalar multiple of a single `2 × 2` block `B₀`, whose quadratic form has a root!
      have hexB : ∃ B₀ : Fin 2 × Fin 2 → ℂ, ∀ M : opKerQ g₀, ∃ lam : ℂ, resU M = lam • B₀ := by
        by_cases h0 : Module.finrank ℂ (LinearMap.range resU) = 0
        · refine ⟨0, fun M => ⟨0, ?_⟩⟩
          have hbot := Submodule.finrank_eq_zero.mp h0
          have hm : resU M ∈ (⊥ : Submodule ℂ _) := hbot ▸ ⟨M, rfl⟩
          simpa using hm
        · have h1 : Module.finrank ℂ (LinearMap.range resU) = 1 := by omega
          have hpos : 0 < Module.finrank ℂ (LinearMap.range resU) := by omega
          rw [Module.finrank_pos_iff] at hpos
          obtain ⟨⟨B₀, hB₀⟩, hB₀_ne⟩ := exists_ne (0 : LinearMap.range resU)
          have hB₀_ne0 : B₀ ≠ 0 := fun h => hB₀_ne (Subtype.ext h)
          have heq : LinearMap.range resU = Submodule.span ℂ {B₀} := by
            refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hB₀)) ?_).symm
            rw [finrank_span_singleton hB₀_ne0, h1]
          refine ⟨B₀, fun M => ?_⟩
          have hm : resU M ∈ Submodule.span ℂ {B₀} := heq ▸ ⟨M, rfl⟩
          rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨lam, hlam⟩; exact ⟨lam, hlam.symm⟩
      rcases hexB with ⟨B₀, hB₀⟩
      obtain ⟨y, z, hyz, hq0⟩ := exists_quad_root_c2 (B₀ (0, 0)) (B₀ (0, 1) + B₀ (1, 0)) (B₀ (1, 1))
      obtain ⟨M, hM, hMne⟩ := hroot y z hyz
      rcases hB₀ ⟨M, hM⟩ with ⟨lam, hlam⟩
      apply hMne
      have e11 : M (1, 1) = lam * B₀ (0, 0) := congr_fun hlam (0, 0)
      have e12 : M (1, 2) = lam * B₀ (0, 1) := congr_fun hlam (0, 1)
      have e21 : M (2, 1) = lam * B₀ (1, 0) := congr_fun hlam (1, 0)
      have e22 : M (2, 2) = lam * B₀ (1, 1) := congr_fun hlam (1, 1)
      simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [e11, e12, e21, e22]; linear_combination lam * hq0
    -- Thus `dim range resU = 2`! Pick `M2a, M3a ∈ opKerQ g₀` whose `resU` images form a basis of `range resU`!
    have hdim_rg : Module.finrank ℂ (LinearMap.range resU) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resU
      rw [hdimR₀, hker_eq_Kx₀, hdim_Kx₀] at hrn; omega
    let bRg : Module.Basis (Fin 2) ℂ (LinearMap.range resU) := Module.finBasisOfFinrankEq ℂ _ hdim_rg
    obtain ⟨M2a, hM2a⟩ := (bRg 0).2
    obtain ⟨M3a, hM3a⟩ := (bRg 1).2
    have hsp_g0 : ∀ M ∈ opKerQ g₀, ∃ c0 c1 c2 c3 : ℂ,
        M = c0 • tensorVecQ (bX₀ 0).val (Pi.single 0 1) + c1 • tensorVecQ (bX₀ 1).val (Pi.single 0 1) +
            c2 • M2a.val + c3 • M3a.val := by
      intro M hM
      let r := bRg.repr ⟨resU ⟨M, hM⟩, ⟨⟨M, hM⟩, rfl⟩⟩
      let diff : opKerQ g₀ := ⟨M, hM⟩ - r 0 • M2a - r 1 • M3a
      have hdiff_ker : diff ∈ LinearMap.ker resU := by
        rw [LinearMap.mem_ker]
        have hsum := bRg.sum_repr ⟨resU ⟨M, hM⟩, ⟨⟨M, hM⟩, rfl⟩⟩
        rw [Fin.sum_univ_two] at hsum
        have hval := congr_arg Subtype.val hsum
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ← hM2a, ← hM3a] at hval
        dsimp only [diff]
        rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero, sub_eq_iff_eq_add]
        exact hval.symm.trans (add_comm _ _)
      rw [hker_eq_Kx₀, Submodule.mem_span_pair] at hdiff_ker
      rcases hdiff_ker with ⟨c0, c1, hc⟩
      refine ⟨c0, c1, r 0, r 1, ?_⟩
      have hv := congr_arg Subtype.val hc
      simp only [diff, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower] at hv
      ext p; have hp := congr_fun hv p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      linear_combination -hp
    -- Step 2: Diagonalize the pair of binary quadratic forms `(q(M2a), q(M3a))` to `(y^2, z^2)` via an invertible
    -- block matrix `F = [[1, 0, 0], [0, f11, f12], [0, f21, f22]]` fixing `e₀`!
    let α2 := M2a.val (1, 1); let β2 := M2a.val (1, 2) + M2a.val (2, 1); let γ2 := M2a.val (2, 2)
    let α3 := M3a.val (1, 1); let β3 := M3a.val (1, 2) + M3a.val (2, 1); let γ3 := M3a.val (2, 2)
    -- Pick `(s₀, t₀) ≠ (0, 0)` where discriminant `(s β2 + t β3)^2 - 4 (s α2 + t α3)(s γ2 + t γ3) = 0`!
    obtain ⟨s₀, t₀, hst_ne, hdisc⟩ := exists_quad_root_c2
      (β2 ^ 2 - 4 * α2 * γ2) (2 * β2 * β3 - 4 * α2 * γ3 - 4 * α3 * γ2) (β3 ^ 2 - 4 * α3 * γ3)
    have hdisc' : (s₀ * β2 + t₀ * β3) ^ 2 - 4 * (s₀ * α2 + t₀ * α3) * (s₀ * γ2 + t₀ * γ3) = 0 := by
      linear_combination hdisc
    -- Build complementary pair `(N2, N3)` spanning `span{M2a, M3a}` with `N2 = s₀ M2a + t₀ M3a`:
    let N2 : TwoQudit 3 := s₀ • M2a.val + t₀ • M3a.val
    let N3 : TwoQudit 3 := if s₀ ≠ 0 then M3a.val else M2a.val
    have hN2_mem : N2 ∈ opKerQ g₀ := (opKerQ g₀).add_mem ((opKerQ g₀).smul_mem _ M2a.2) ((opKerQ g₀).smul_mem _ M3a.2)
    have hN3_mem : N3 ∈ opKerQ g₀ := by dsimp only [N3]; split_ifs; exact M3a.2; exact M2a.2
    have hno_root_N : ∀ y z : ℂ, (y ≠ 0 ∨ z ≠ 0) →
        ¬ (N2 ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0 ∧ N3 ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0) := by
      rintro y z hyz ⟨h2, h3⟩
      obtain ⟨M, hM, hMne⟩ := hroot y z hyz
      obtain ⟨c0, c1, c2, c3, rfl⟩ := hsp_g0 M hM
      have h2a : M2a.val ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0 := by
        by_cases hs : s₀ ≠ 0
        · have h3' : M3a.val ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0 := by simpa [N3, hs] using h3
          rw [show N2 = s₀ • M2a.val + t₀ • M3a.val from rfl, add_dotProduct, smul_dotProduct, smul_dotProduct, h3'] at h2
          simp only [smul_eq_mul, mul_zero, add_zero] at h2
          exact (mul_eq_zero.mp h2).resolve_left hs
        · have hs0 : s₀ = 0 := not_not.mp hs
          simpa [N3, hs0] using h3
      have h3a : M3a.val ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0 := by
        by_cases hs : s₀ ≠ 0
        · simpa [N3, hs] using h3
        · have hs0 : s₀ = 0 := not_not.mp hs
          have ht : t₀ ≠ 0 := hst_ne.resolve_left hs
          rw [show N2 = s₀ • M2a.val + t₀ • M3a.val from rfl, hs0, zero_smul, zero_add, smul_dotProduct] at h2
          exact (mul_eq_zero.mp h2).resolve_left ht
      apply hMne
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h2a, h3a, mul_zero, add_zero]
      have hx00 : ∀ x : Qudit 3, tensorVecQ x (Pi.single 0 1) ⬝ᵥ tensorVecQ ![0, y, z] ![0, y, z] = 0 := fun x => by
        simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [hx00, hx00]; ring
    -- Since `q(N2)` is a nonzero square, find invertible `E₁` fixing `e₀` and `N2', N3' ∈ opKerQ (localBasisOp3 g₀ E₁)`
    -- with bottom-right `2 × 2` blocks `[[1, a], [-a, 0]]` and `[[0, b], [-b, 1]]`!
    let α' := N2 (1, 1); let β' := N2 (1, 2) + N2 (2, 1); let γ' := N2 (2, 2)
    have hα'_eq : α' = s₀ * α2 + t₀ * α3 := by simp [α', N2, α2, α3]
    have hβ'_eq : β' = s₀ * β2 + t₀ * β3 := by simp [β', N2, β2, β3]; ring
    have hγ'_eq : γ' = s₀ * γ2 + t₀ * γ3 := by simp [γ', N2, γ2, γ3]
    have hdiscN : β' ^ 2 - 4 * α' * γ' = 0 := by rw [hα'_eq, hβ'_eq, hγ'_eq]; exact hdisc'
    have hN2_quad_ne : α' ≠ 0 ∨ γ' ≠ 0 := by
      by_contra h0; push Not at h0
      have hβ0 : β' = 0 := sq_eq_zero_iff.mp (show β' ^ 2 = 0 by rw [h0.1, h0.2] at hdiscN; linear_combination hdiscN)
      obtain ⟨y, z, hyz, hq3⟩ := exists_quad_root_c2 (N3 (1, 1)) (N3 (1, 2) + N3 (2, 1)) (N3 (2, 2))
      apply hno_root_N y z hyz
      refine ⟨?_, ?_⟩
      · simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]
        dsimp only [α', β', γ'] at h0 hβ0; linear_combination y ^ 2 * h0.1 + y * z * hβ0 + z ^ 2 * h0.2
      · simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three]
        linear_combination hq3
    -- Build `F₁` (fixing `e₀`) so that `P2 := localBasisE2 F₁⁻¹ *ᵥ N2` has `q(P2)(y, z) = y^2`!
    -- Wait: recall `(localBasisE2 F₁⁻¹ *ᵥ N2) ⬝ᵥ (u ⊗ u) = N2 ⬝ᵥ ((F₁⁻¹ᵀ *ᵥ u) ⊗ (F₁⁻¹ᵀ *ᵥ u))`!
    -- So set `F₁ᵀ` directly by choosing `F₁` so `F₁⁻¹ᵀ *ᵥ ![0, y, z]`:
    -- If `α' ≠ 0`: `q(N2)(y, z) = α' (y + (β'/(2 α')) z)^2`; want `(F₁⁻¹ᵀ *ᵥ ![0, y, z]) = ![0, y - (β'/(2 α')) z, z]`,
    -- i.e. `F₁⁻¹ᵀ = ![![1, 0, 0], ![0, 1, -β'/(2 α')], ![0, 0, 1]]`, so `F₁ = ![![1, 0, 0], ![0, 1, 0], ![0, β'/(2 α'), 1]]`!
    -- If `α' = 0` (`γ' ≠ 0`, `β' = 0`): swap `e₁ ↔ e₂`, i.e., `F₁ = ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]`!
    let F₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      if α' ≠ 0 then ![![1, 0, 0], ![0, 1, 0], ![0, β' / (2 * α'), 1]]
      else ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    have hF₁ : IsUnit F₁.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
      by_cases hα : α' ≠ 0 <;> simp [F₁, hα]
    have hF₁_e0 : F₁ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      ext i; by_cases hα : α' ≠ 0 <;> (fin_cases i <;> simp [F₁, hα, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    let c₀ : ℂ := if α' ≠ 0 then α' else γ'
    have hc₀ : c₀ ≠ 0 := by dsimp only [c₀]; split_ifs with hα; exact hα; exact hN2_quad_ne.resolve_left hα
    let g₁ := localBasisOp3 g₀ F₁
    have hP2_mem : (c₀⁻¹ • (localBasisE2 F₁⁻¹ *ᵥ N2)) ∈ opKerQ g₁ := by
      refine (opKerQ g₁).smul_mem _ ?_
      rw [mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 F₁ hF₁, Matrix.one_mulVec]
      exact hN2_mem
    have hP3_mem : (localBasisE2 F₁⁻¹ *ᵥ N3) ∈ opKerQ g₁ := by
      rw [mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 F₁ hF₁, Matrix.one_mulVec]
      exact hN3_mem
    let P2 : TwoQudit 3 := c₀⁻¹ • (localBasisE2 F₁⁻¹ *ᵥ N2)
    let P3a : TwoQudit 3 := localBasisE2 F₁⁻¹ *ᵥ N3
    have hF₁_inv_pos : α' ≠ 0 → F₁⁻¹ = ![![1, 0, 0], ![0, 1, 0], ![0, -(β' / (2 * α')), 1]] := fun hα => by
      apply Matrix.inv_eq_right_inv
      have hF : F₁ = ![![1, 0, 0], ![0, 1, 0], ![0, β' / (2 * α'), 1]] := by simp [F₁, hα]; rfl
      rw [hF]
      ext i j
      change (∑ k : Fin 3, (![![1, 0, 0], ![0, 1, 0], ![0, β' / (2 * α'), 1]] : Matrix (Fin 3) (Fin 3) ℂ) i k *
        (![![1, 0, 0], ![0, 1, 0], ![0, -(β' / (2 * α')), 1]] : Matrix (Fin 3) (Fin 3) ℂ) k j) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp
    have hF₁_inv_zero : ¬ α' ≠ 0 → F₁⁻¹ = ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] := fun hα => by
      apply Matrix.inv_eq_right_inv
      have hF : F₁ = ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] := by simp [F₁, hα]; rfl
      rw [hF]
      ext i j
      change (∑ k : Fin 3, (![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] : Matrix (Fin 3) (Fin 3) ℂ) i k *
        (![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] : Matrix (Fin 3) (Fin 3) ℂ) k j) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp
    have hP2_quad : P2 (1, 1) = 1 ∧ P2 (1, 2) + P2 (2, 1) = 0 ∧ P2 (2, 2) = 0 := by
      have hP2_eval : ∀ a b : Fin 3, P2 (a, b) = c₀⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
          F₁⁻¹ a i * F₁⁻¹ b j * N2 (i, j) := fun a b => by
        simp [P2, Matrix.mulVec, dotProduct, localBasisE2, Fintype.sum_prod_type]
      by_cases hα : α' ≠ 0
      · have hc0_eq : c₀ = α' := by simp [c₀, hα]
        rw [hP2_eval 1 1, hP2_eval 1 2, hP2_eval 2 1, hP2_eval 2 2, hc0_eq, hF₁_inv_pos hα]
        refine ⟨?_, ?_, ?_⟩
        · simp [Fin.sum_univ_three]; exact inv_mul_cancel₀ hα
        · simp [Fin.sum_univ_three]
          have h1 : N2 (1, 2) + N2 (2, 1) = β' := rfl
          have h2 : N2 (1, 1) = α' := rfl
          rw [← mul_add, mul_eq_zero]; right; field_simp [hα]; linear_combination -β' * h2 + 2 * α' * h1
        · simp [Fin.sum_univ_three]
          have h1 : N2 (1, 2) + N2 (2, 1) = β' := rfl
          have h2 : N2 (1, 1) = α' := rfl
          have h3 : N2 (2, 2) = γ' := rfl
          right; field_simp [hα]
          linear_combination -α' * hdiscN + β' ^ 2 * h2 - 2 * α' * β' * h1 + 4 * α' ^ 2 * h3
      · have hc0_eq : c₀ = γ' := by simp [c₀, hα]
        have hα0 : α' = 0 := not_not.mp hα
        have hγ : γ' ≠ 0 := hN2_quad_ne.resolve_left hα
        have hβ : β' = 0 := sq_eq_zero_iff.mp (show β' ^ 2 = 0 by rw [hα0] at hdiscN; linear_combination hdiscN)
        rw [hP2_eval 1 1, hP2_eval 1 2, hP2_eval 2 1, hP2_eval 2 2, hc0_eq, hF₁_inv_zero hα]
        refine ⟨?_, ?_, ?_⟩
        · simp [Fin.sum_univ_three]; exact inv_mul_cancel₀ hγ
        · simp [Fin.sum_univ_three]
          have h1 : N2 (2, 1) + N2 (1, 2) = 0 := by linear_combination hβ
          rw [← mul_add, h1, mul_zero]
        · simp [Fin.sum_univ_three]; right; exact hα0
    -- Subtract `P3a (1, 1) • P2` so `(1, 1) = 0`, then check `(2, 2) ≠ 0` (else `e₂ ⊗ e₂` is a common root)!
    let P3b : TwoQudit 3 := P3a - P3a (1, 1) • P2
    have hP3b_mem : P3b ∈ opKerQ g₁ := (opKerQ g₁).sub_mem hP3_mem ((opKerQ g₁).smul_mem _ hP2_mem)
    have hP3b_22_ne : P3b (2, 2) ≠ 0 := by
      intro h22
      -- Then `e₂ ⊗ e₂` annihilates both `P2` and `P3b`, hence `F₁⁻¹ᵀ *ᵥ e₂ = ![0, y, z]` annihilates `N2, N3`!
      let w : Qudit 3 := F₁⁻¹ᵀ *ᵥ Pi.single 2 1
      have hw0 : w 0 = 0 := by
        by_cases hα : α' ≠ 0
        · simp [w, hF₁_inv_pos hα]; rfl
        · simp [w, hF₁_inv_zero hα]; rfl
      have hw_ne : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
        by_contra h0; push Not at h0
        have hwz : w = 0 := by ext k; fin_cases k; exact hw0; exact h0.1; exact h0.2
        have hF1T : IsUnit F₁ᵀ.det := by simpa [Matrix.det_transpose] using hF₁
        have h1 := congr_arg (F₁ᵀ *ᵥ ·) hwz
        dsimp only [w] at h1
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hF₁,
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h1 2)
      have hw_eq : w = ![0, w 1, w 2] := by ext k; fin_cases k; exact hw0; rfl; rfl
      have hdot_trans : ∀ M : TwoQudit 3, (localBasisE2 F₁⁻¹ *ᵥ M) ⬝ᵥ tensorVecQ (Pi.single 2 1) (Pi.single 2 1) =
          M ⬝ᵥ tensorVecQ w w := fun M => by
        rw [dotProduct_localBasisE2_mulVec, localBasisE2_mulVec_tensorVecQ]
      have hN2_0 : N2 ⬝ᵥ tensorVecQ ![0, w 1, w 2] ![0, w 1, w 2] = 0 := by
        rw [← hw_eq, ← hdot_trans]
        have hP2_22 : P2 (2, 2) = 0 := hP2_quad.2.2
        have h1 : P2 ⬝ᵥ tensorVecQ (Pi.single 2 1) (Pi.single 2 1) = 0 := by
          simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, hP2_22]
        rw [show P2 = c₀⁻¹ • (localBasisE2 F₁⁻¹ *ᵥ N2) from rfl, smul_dotProduct] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hc₀)
      have hN3_0 : N3 ⬝ᵥ tensorVecQ ![0, w 1, w 2] ![0, w 1, w 2] = 0 := by
        rw [← hw_eq, ← hdot_trans]
        have h1 : P3b ⬝ᵥ tensorVecQ (Pi.single 2 1) (Pi.single 2 1) = 0 := by
          simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, h22]
        have h2 : P2 ⬝ᵥ tensorVecQ (Pi.single 2 1) (Pi.single 2 1) = 0 := by
          simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, hP2_quad.2.2]
        rw [show P3b = P3a - P3a (1, 1) • P2 from rfl, sub_dotProduct, smul_dotProduct, h2] at h1
        simpa [P3a] using h1
      exact hno_root_N (w 1) (w 2) hw_ne ⟨hN2_0, hN3_0⟩
    -- Scale `P3c := (P3b (2, 2))⁻¹ • P3b` so `q(P3c) = β₁ y z + z^2`, then triangular shift `F₂` kills `β₁`!
    let P3c : TwoQudit 3 := (P3b (2, 2))⁻¹ • P3b
    have hP3c_mem : P3c ∈ opKerQ g₁ := (opKerQ g₁).smul_mem _ hP3b_mem
    have hP3c_11 : P3c (1, 1) = 0 := by simp [P3c, P3b, hP2_quad.1]
    have hP3c_22 : P3c (2, 2) = 1 := by simp [P3c, inv_mul_cancel₀ hP3b_22_ne]
    let β₁ : ℂ := P3c (1, 2) + P3c (2, 1)
    let F₂ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, β₁ / 2], ![0, 0, 1]]
    have hF₂ : IsUnit F₂.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [F₂]
    have hF₂_inv : F₂⁻¹ = ![![1, 0, 0], ![0, 1, -(β₁ / 2)], ![0, 0, 1]] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      change (∑ k : Fin 3, F₂ i k * (![![1, 0, 0], ![0, 1, -(β₁ / 2)], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℂ) k j) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [F₂]
    let E₁₂ : Matrix (Fin 3) (Fin 3) ℂ := E₀ * F₁ * F₂
    have hE₁₂ : IsUnit E₁₂.det := by
      simp only [E₁₂, Matrix.det_mul]; exact (hE₀.mul hF₁).mul hF₂
    let g₂ := localBasisOp3 (koszulDualOp h) E₁₂
    have hg₂_eq : opKerQ g₂ = opKerQ (localBasisOp3 g₁ F₂) := by
      ext M
      rw [mem_opKerQ_localBasisOp3_iff, mem_opKerQ_localBasisOp3_iff, mem_opKerQ_localBasisOp3_iff,
        mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        localBasisE2_mul_p2, localBasisE2_mul_p2]
    have hdimR₂ : Module.finrank ℂ (opKerQ g₂) = 4 := by
      rw [finrank_opKerQ_localBasisOp3 _ E₁₂ hE₁₂, opKerQ_koszulDualOp, hdimR]
    have hdim3₂ : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g₂ 3) := by
      rw [finrank_gs_localBasisOp3 _ E₁₂ hE₁₂ 3]; exact hdim3D
    let Q2 : TwoQudit 3 := localBasisE2 F₂⁻¹ *ᵥ P2
    let Q3 : TwoQudit 3 := localBasisE2 F₂⁻¹ *ᵥ P3c + (β₁ ^ 2 / 4) • Q2
    have hQ2_mem : Q2 ∈ opKerQ g₂ := by
      rw [hg₂_eq, mem_opKerQ_localBasisOp3_iff]; dsimp only [Q2]
      rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 F₂ hF₂, Matrix.one_mulVec]; exact hP2_mem
    have hQ3_mem : Q3 ∈ opKerQ g₂ := by
      refine (opKerQ g₂).add_mem ?_ ((opKerQ g₂).smul_mem _ hQ2_mem)
      rw [hg₂_eq, mem_opKerQ_localBasisOp3_iff]
      rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 F₂ hF₂, Matrix.one_mulVec]; exact hP3c_mem
    have hQ23_step := branch1_1C_F2_quad_step P2 P3c β₁ hP2_quad.1 hP2_quad.2.1 hP2_quad.2.2 hP3c_11 rfl hP3c_22
    have hQ2_blk : Q2 (1, 1) = 1 ∧ Q2 (1, 2) + Q2 (2, 1) = 0 ∧ Q2 (2, 2) = 0 := by
      simpa only [Q2, hF₂_inv] using hQ23_step.1
    have hQ3_blk : Q3 (1, 1) = 0 ∧ Q3 (1, 2) + Q3 (2, 1) = 0 ∧ Q3 (2, 2) = 1 := by
      simpa only [Q3, Q2, hF₂_inv] using hQ23_step.2
    -- Also `X₂ := X₀.map (F₁ * F₂)⁻¹` has dim 2 and `X₂ ⊗ e₀ ≤ opKerQ g₂`!
    let F₁₂ : Matrix (Fin 3) (Fin 3) ℂ := F₁ * F₂
    have hF₁₂ : IsUnit F₁₂.det := by simp only [F₁₂, Matrix.det_mul]; exact hF₁.mul hF₂
    let eF₁₂ : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
      { toFun := F₁₂.mulVecLin, invFun := F₁₂⁻¹.mulVecLin,
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hF₁₂],
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF₁₂],
        map_add' := map_add _, map_smul' := map_smul _ }
    let X₂ : Submodule ℂ (Qudit 3) := X₀.map eF₁₂.symm.toLinearMap
    have hdimX₂ : Module.finrank ℂ X₂ = 2 := by rw [LinearEquiv.finrank_map_eq, hdimX₀]
    have hX₂_e0 : ∀ x ∈ X₂, tensorVecQ x (Pi.single 0 1) ∈ opKerQ g₂ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hg₂_eq, tensorVecQ_mem_opKerQ_localBasisOp3_iff, tensorVecQ_mem_opKerQ_localBasisOp3_iff]
      have hF₂_e0 : F₂ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [F₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 : F₁ *ᵥ (F₂ *ᵥ (F₁₂⁻¹ *ᵥ x)) = x := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show F₁ * F₂ = F₁₂ from rfl, Matrix.mul_nonsing_inv _ hF₁₂, Matrix.one_mulVec]
      change tensorVecQ (F₁ *ᵥ (F₂ *ᵥ (F₁₂⁻¹ *ᵥ x))) (F₁ *ᵥ (F₂ *ᵥ Pi.single 0 1)) ∈ opKerQ g₀
      rw [h1, hF₂_e0, hF₁_e0]; exact hX₀_e0 x hx
    exact branch1_1C_after_diag h hdimR hdim3D E₁₂ hE₁₂ X₂ hdimX₂ hX₂_e0 Q2 Q3 hQ2_mem hQ3_mem hQ2_blk hQ3_blk

/-- Transpose of Branch 1C: `v₀ ⊗ Y ≤ rowSpaceQ h` (`v₀ ≠ 0, dim Y = 2`) yields a period-2 pair for `h`! -/
private lemma branch1_1C_transpose (h : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (rowSpaceQ h) = 4)
    (hdim3D : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3))
    (v₀ : Qudit 3) (hv₀ : v₀ ≠ 0)
    (Y : Submodule ℂ (Qudit 3)) (hdimY : Module.finrank ℂ Y = 2)
    (hvY : ∀ y ∈ Y, tensorVecQ v₀ y ∈ rowSpaceQ h) :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h := by
  have hdimR_rev : Module.finrank ℂ (rowSpaceQ (revOp h)) = 4 := by
    rw [← opKerQ_koszulDualOp, opKerQ_koszulDualOp_revOp, finrank_opKerQ_revOp_b4, opKerQ_koszulDualOp, hdimR]
  have hdim3D_rev : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp (revOp h)) 3) := by
    rw [finrank_gs_koszulDualOp_revOp]; exact hdim3D
  have hYv : ∀ y ∈ Y, tensorVecQ y v₀ ∈ rowSpaceQ (revOp h) := by
    intro y hy
    rw [← opKerQ_koszulDualOp, opKerQ_koszulDualOp_revOp, mem_opKerQ_revOp_iff, opKerQ_koszulDualOp]
    convert hvY y hy using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := branch1_1C (revOp h) hdimR_rev hdim3D_rev Y hdimY v₀ hv₀ hYv
  rw [mem_opKerQ_revOp_iff] at huv hvu
  have h1 : tensorVecQ v u ∈ opKerQ h := by convert huv using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  have h2 : tensorVecQ u v ∈ opKerQ h := by convert hvu using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]
  exact ⟨u, v, hu, hv, h2, h1⟩

/-- Helper for `branch1_1D`: the codimension-1 subspace of `S01 ⊗ Y12` cut out by a nonzero functional `c` has `finrank = 3`. -/
private lemma finrank_S01Y12C_eq_three (S01 Y12 : Submodule ℂ (Qudit 3))
    (hS01 : ∀ v : Qudit 3, v ∈ S01 ↔ v 2 = 0) (hY12 : ∀ v : Qudit 3, v ∈ Y12 ↔ v 0 = 0)
    (c : Fin 4 → ℂ) (hc_ne : c ≠ 0) :
    Module.finrank ℂ ({
      carrier := { M : TwoQudit 3 | M ∈ tensorSubspace S01 Y12 ∧
        c 0 * M (0, 1) + c 1 * M (0, 2) + c 2 * M (1, 1) + c 3 * M (1, 2) = 0 }
      add_mem' := fun {A B} hA hB => ⟨(tensorSubspace S01 Y12).add_mem hA.1 hB.1, by
        simp only [Pi.add_apply]; linear_combination hA.2 + hB.2⟩
      zero_mem' := ⟨(tensorSubspace S01 Y12).zero_mem, by simp⟩
      smul_mem' := fun α {A} hA => ⟨(tensorSubspace S01 Y12).smul_mem α hA.1, by
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * hA.2⟩ } : Submodule ℂ (TwoQudit 3)) = 3 := by
  let S01Y12C : Submodule ℂ (TwoQudit 3) :=
    { carrier := { M : TwoQudit 3 | M ∈ tensorSubspace S01 Y12 ∧
        c 0 * M (0, 1) + c 1 * M (0, 2) + c 2 * M (1, 1) + c 3 * M (1, 2) = 0 }
      add_mem' := fun {A B} hA hB => ⟨(tensorSubspace S01 Y12).add_mem hA.1 hB.1, by
        simp only [Pi.add_apply]; linear_combination hA.2 + hB.2⟩
      zero_mem' := ⟨(tensorSubspace S01 Y12).zero_mem, by simp⟩
      smul_mem' := fun α {A} hA => ⟨(tensorSubspace S01 Y12).smul_mem α hA.1, by
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * hA.2⟩ }
  change Module.finrank ℂ S01Y12C = 3
  let c4 : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => c 0 * v 0 + c 1 * v 1 + c 2 * v 2 + c 3 * v 3
      map_add' := fun _ _ => by simp; ring
      map_smul' := fun _ _ => by simp; ring }
  have hsurj : Function.Surjective c4 := by
    have hex : ∃ i : Fin 4, c i ≠ 0 := by by_contra h0; push Not at h0; exact hc_ne (funext h0)
    rcases hex with ⟨i, hi⟩; intro α
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · refine ⟨![α * (c 0)⁻¹, 0, 0, 0], ?_⟩; change c 0 * (α * (c 0)⁻¹) + c 1 * 0 + c 2 * 0 + c 3 * 0 = α
      simp only [mul_zero, add_zero]; field_simp [hi]
    · refine ⟨![0, α * (c 1)⁻¹, 0, 0], ?_⟩; change c 0 * 0 + c 1 * (α * (c 1)⁻¹) + c 2 * 0 + c 3 * 0 = α
      simp only [mul_zero, add_zero, zero_add]; field_simp [hi]
    · refine ⟨![0, 0, α * (c 2)⁻¹, 0], ?_⟩; change c 0 * 0 + c 1 * 0 + c 2 * (α * (c 2)⁻¹) + c 3 * 0 = α
      simp only [mul_zero, add_zero, zero_add]; field_simp [hi]
    · refine ⟨![0, 0, 0, α * (c 3)⁻¹], ?_⟩; change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * (α * (c 3)⁻¹) = α
      simp only [mul_zero, zero_add]; field_simp [hi]
  have hdim_k4 : Module.finrank ℂ (LinearMap.ker c4) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker c4
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; omega
  let eC : S01Y12C ≃ₗ[ℂ] LinearMap.ker c4 :=
    { toFun := fun M => ⟨![M.val (0, 1), M.val (0, 2), M.val (1, 1), M.val (1, 2)], M.2.2⟩
      invFun := fun v => ⟨fun p => match p with
          | (0, 1) => v.val 0 | (0, 2) => v.val 1 | (1, 1) => v.val 2 | (1, 2) => v.val 3 | _ => 0,
          ⟨(mem_tensorSubspace_iff_slices S01 Y12 _).mpr ⟨fun b => (hS01 _).mpr (by fin_cases b <;> rfl),
            fun a => (hY12 _).mpr (by fin_cases a <;> rfl)⟩, v.2⟩⟩
      left_inv := fun M => Subtype.ext (by
        have hcols := ((mem_tensorSubspace_iff_slices S01 Y12 M.val).mp M.2.1).1
        have hrows := ((mem_tensorSubspace_iff_slices S01 Y12 M.val).mp M.2.1).2
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b
        · exact ((hY12 _).mp (hrows 0)).symm
        · rfl
        · rfl
        · exact ((hY12 _).mp (hrows 1)).symm
        · rfl
        · rfl
        · exact ((hS01 _).mp (hcols 0)).symm
        · exact ((hS01 _).mp (hcols 1)).symm
        · exact ((hS01 _).mp (hcols 2)).symm)
      right_inv := fun v => Subtype.ext (by ext i; fin_cases i <;> rfl)
      map_add' := fun _ _ => Subtype.ext (by ext i; fin_cases i <;> rfl)
      map_smul' := fun _ _ => Subtype.ext (by ext i; fin_cases i <;> rfl) }
  rw [eC.finrank_eq, hdim_k4]

/-- Helper for `branch1_1D`: when `det C ≠ 0`, `dim Wr ≤ 1`, and `dim Wc ≤ 1`,
    we obtain `dim G_3(g') ≤ 3`, contradicting `4 ≤ dim G_3(g')`! -/
private lemma branch1_1D_detC_ne_contra (g' : TwoQuditOp 3)
    (hdim3' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3))
    (S01 Y12 : Submodule ℂ (Qudit 3))
    (hS01 : ∀ v : Qudit 3, v ∈ S01 ↔ v 2 = 0) (hY12 : ∀ v : Qudit 3, v ∈ Y12 ↔ v 0 = 0)
    (R3' : Submodule ℂ (TwoQudit 3)) (hR3'_eq : R3' = opKerQ g' ⊓ tensorSubspace S01 Y12)
    (M₄ : TwoQudit 3) (hR'_eq : opKerQ g' = R3' ⊔ Submodule.span ℂ {M₄})
    (a₀ b₀ : Fin 3) (ha₀ : M₄ (a₀, 0) ≠ 0) (hb₀ : M₄ (2, b₀) ≠ 0)
    (c01 c02 c11 c12 : ℂ) (hdetC : c01 * c12 - c02 * c11 ≠ 0)
    (hR3_eq_C : ∀ M ∈ R3', c01 * M (0, 1) + c02 * M (0, 2) + c11 * M (1, 1) + c12 * M (1, 2) = 0)
    (Wr Wc : Submodule ℂ (Qudit 3))
    (hWr_mem : ∀ α : Qudit 3, α ∈ Wr ↔ tensorVecQ (fun b => M₄ (2, b)) α ∈ opKerQ g')
    (hWc_mem : ∀ β : Qudit 3, β ∈ Wc ↔ tensorVecQ β (fun a => M₄ (a, 0)) ∈ opKerQ g')
    (hWr : Module.finrank ℂ Wr ≤ 1) (hWc : Module.finrank ℂ Wc ≤ 1) : False := by
  let r : Qudit 3 := fun b => M₄ (2, b)
  let k : Qudit 3 := fun a => M₄ (a, 0)
  let lam : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] Wr :=
    { toFun := fun Φ => ⟨fun c => (M₄ (2, b₀))⁻¹ * Φ.val ![2, b₀, c], (hWr_mem _).mpr (by
        have hfac : tensorVecQ r (fun c => (M₄ (2, b₀))⁻¹ * Φ.val ![2, b₀, c]) =
            (fun p : Fin 3 × Fin 3 => Φ.val ![2, p.1, p.2]) := by
          ext ⟨b, c⟩
          have hsL : (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) ∈ opKerQ g' :=
            sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)
          rw [hR'_eq] at hsL
          rcases Submodule.mem_sup.mp hsL with ⟨R1, hR1, R2, hR2, hsum⟩
          rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
          have hR1' : R1 ∈ tensorSubspace S01 Y12 := (hR3'_eq ▸ hR1).2
          have hR1_2b : R1 (2, b) = 0 := (hS01 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1').1 b)
          have hR1_2b0 : R1 (2, b₀) = 0 := (hS01 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1').1 b₀)
          have h2b := congr_fun hsum (2, b); have h2b0 := congr_fun hsum (2, b₀)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR1_2b, hR1_2b0, zero_add] at h2b h2b0
          simp only [tensorVecQ, r]; rw [← h2b0, ← h2b]; field_simp [hb₀]
        rw [hfac]; exact sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, 2, rfl⟩))⟩
      map_add' := fun _ _ => Subtype.ext (by ext c; simp [mul_add])
      map_smul' := fun α _ => Subtype.ext (by ext c; simp; ring) }
  let mu : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] Wc :=
    { toFun := fun Φ => ⟨fun a => (M₄ (a₀, 0))⁻¹ * Φ.val ![a, a₀, 0], (hWc_mem _).mpr (by
        have hfac : tensorVecQ (fun a => (M₄ (a₀, 0))⁻¹ * Φ.val ![a, a₀, 0]) k =
            (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, 0]) := by
          ext ⟨a, b⟩
          have hsR : (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) ∈ opKerQ g' :=
            sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩)
          rw [hR'_eq] at hsR
          rcases Submodule.mem_sup.mp hsR with ⟨R1, hR1, R2, hR2, hsum⟩
          rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
          have hR1' : R1 ∈ tensorSubspace S01 Y12 := (hR3'_eq ▸ hR1).2
          have hR1_b0 : R1 (b, 0) = 0 := (hY12 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1').2 b)
          have hR1_a00 : R1 (a₀, 0) = 0 := (hY12 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1').2 a₀)
          have hb0' := congr_fun hsum (b, 0); have ha0' := congr_fun hsum (a₀, 0)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR1_b0, hR1_a00, zero_add] at hb0' ha0'
          simp only [tensorVecQ, k]; rw [← ha0', ← hb0']; field_simp [ha₀]
        rw [hfac]; exact sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, 0, rfl⟩))⟩
      map_add' := fun _ _ => Subtype.ext (by ext a; simp [mul_add])
      map_smul' := fun α _ => Subtype.ext (by ext a; simp; ring) }
  let lm : GroundSpace1DOpenQ g' 3 →ₗ[ℂ] Wr × Wc := lam.prod mu
  have hrg_lm : Module.finrank ℂ (LinearMap.range lm) ≤ 2 := by
    have h1 := Submodule.finrank_le (LinearMap.range lm)
    rw [Module.finrank_prod] at h1; omega
  have hker_le1 : Module.finrank ℂ (LinearMap.ker lm) ≤ 1 := by
    have hsupp : ∀ Φ : LinearMap.ker lm,
        (∀ a b c : Fin 3, (a = 2 ∨ b = 0 ∨ b = 2 ∨ c = 0) → Φ.val.val ![a, b, c] = 0) ∧
        (c01 * Φ.val.val ![0, 1, 1] + c11 * Φ.val.val ![1, 1, 1] = 0) ∧
        (c01 * Φ.val.val ![0, 1, 2] + c11 * Φ.val.val ![1, 1, 2] = 0) ∧
        (c11 * Φ.val.val ![0, 1, 1] + c12 * Φ.val.val ![0, 1, 2] = 0) ∧
        (c11 * Φ.val.val ![1, 1, 1] + c12 * Φ.val.val ![1, 1, 2] = 0) := by
      intro ⟨Φ, hΦlm⟩
      have hlam0 : lam Φ = 0 := congr_arg Prod.fst hΦlm
      have hmu0 : mu Φ = 0 := congr_arg Prod.snd hΦlm
      have hsL_R3 : ∀ c : Fin 3, (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) ∈ R3' := fun c => by
        have hsL := sliceSpanL3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)
        rw [hR'_eq] at hsL
        rcases Submodule.mem_sup.mp hsL with ⟨R1, hR1, R2, hR2, hsum⟩
        rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
        have h2b0 : Φ.val ![2, b₀, c] = 0 := by
          have h1 := congr_fun (congr_arg Subtype.val hlam0) c
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hb₀)
        have hR1' : R1 ∈ tensorSubspace S01 Y12 := (hR3'_eq ▸ hR1).2
        have hR1_2b0 : R1 (2, b₀) = 0 := (hS01 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1').1 b₀)
        have h2b0' := congr_fun hsum (2, b₀)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR1_2b0, zero_add, h2b0] at h2b0'
        have hα : α = 0 := (mul_eq_zero.mp h2b0').resolve_right hb₀
        rw [← hsum, hα, zero_smul, add_zero]; exact hR1
      have hsR_R3 : ∀ a : Fin 3, (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) ∈ R3' := fun a => by
        have hsR := sliceSpanR3_le_opKerQ g' (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩)
        rw [hR'_eq] at hsR
        rcases Submodule.mem_sup.mp hsR with ⟨R1, hR1, R2, hR2, hsum⟩
        rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
        have ha00 : Φ.val ![a, a₀, 0] = 0 := by
          have h1 := congr_fun (congr_arg Subtype.val hmu0) a
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero ha₀)
        have hR1' : R1 ∈ tensorSubspace S01 Y12 := (hR3'_eq ▸ hR1).2
        have hR1_a00 : R1 (a₀, 0) = 0 := (hY12 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1').2 a₀)
        have ha00' := congr_fun hsum (a₀, 0)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR1_a00, zero_add, ha00] at ha00'
        have hα : α = 0 := (mul_eq_zero.mp ha00').resolve_right ha₀
        rw [← hsum, hα, zero_smul, add_zero]; exact hR1
      have hzero : ∀ a b c : Fin 3, (a = 2 ∨ b = 0 ∨ b = 2 ∨ c = 0) → Φ.val ![a, b, c] = 0 := by
        intro a b c hcase; rcases hcase with rfl | rfl | rfl | rfl
        · exact (hS01 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 _).mp (hR3'_eq ▸ hsL_R3 c).2).1 b)
        · exact (hY12 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 _).mp (hR3'_eq ▸ hsL_R3 c).2).2 a)
        · exact (hS01 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 _).mp (hR3'_eq ▸ hsR_R3 a).2).1 c)
        · exact (hY12 _).mp (((mem_tensorSubspace_iff_slices S01 Y12 _).mp (hR3'_eq ▸ hsR_R3 a).2).2 b)
      have hL1 := hR3_eq_C _ (hsL_R3 1)
      have hL2 := hR3_eq_C _ (hsL_R3 2)
      have hR0 := hR3_eq_C _ (hsR_R3 0)
      have hR1 := hR3_eq_C _ (hsR_R3 1)
      rw [hzero 0 2 1 (Or.inr (Or.inr (Or.inl rfl))), hzero 1 2 1 (Or.inr (Or.inr (Or.inl rfl)))] at hL1
      rw [hzero 0 2 2 (Or.inr (Or.inr (Or.inl rfl))), hzero 1 2 2 (Or.inr (Or.inr (Or.inl rfl)))] at hL2
      rw [hzero 0 0 1 (Or.inr (Or.inl rfl)), hzero 0 0 2 (Or.inr (Or.inl rfl))] at hR0
      rw [hzero 1 0 1 (Or.inr (Or.inl rfl)), hzero 1 0 2 (Or.inr (Or.inl rfl))] at hR1
      exact ⟨hzero, by linear_combination hL1, by linear_combination hL2,
        by linear_combination hR0, by linear_combination hR1⟩
    have hcL_ne : c01 ≠ 0 ∨ c11 ≠ 0 := by
      by_contra h0; push Not at h0; exact hdetC (by simp [h0.1, h0.2])
    have hcR_ne : c11 ≠ 0 ∨ c12 ≠ 0 := by
      by_contra h0; push Not at h0; exact hdetC (by simp [h0.1, h0.2])
    have hinj_coord : ∃ f : LinearMap.ker lm →ₗ[ℂ] ℂ, Function.Injective f := by
      have hvan : ∀ Φ : LinearMap.ker lm,
          Φ.val.val ![0, 1, 1] = 0 → Φ.val.val ![0, 1, 2] = 0 →
          Φ.val.val ![1, 1, 1] = 0 → Φ.val.val ![1, 1, 2] = 0 → Φ = 0 := by
        intro Φ h011 h012 h111 h112
        have h0 := (hsupp Φ).1
        apply Subtype.ext; apply Subtype.ext; ext s
        have hs : s = ![s 0, s 1, s 2] := by funext j; fin_cases j <;> rfl
        rw [hs]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = d
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;>
          first | exact h011 | exact h012 | exact h111 | exact h112 | exact h0 _ _ _ (by decide)
      by_cases h11 : c11 ≠ 0
      · by_cases h12 : c12 ≠ 0
        · refine ⟨{ toFun := fun Φ => Φ.val.val ![0, 1, 1], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
          rw [injective_iff_map_eq_zero]; intro Φ h011
          obtain ⟨_, e1, _, e3, e4⟩ := hsupp Φ
          have h111 : Φ.val.val ![1, 1, 1] = 0 := (mul_eq_zero.mp (by linear_combination e1 - c01 * h011)).resolve_left h11
          have h012 : Φ.val.val ![0, 1, 2] = 0 := (mul_eq_zero.mp (by linear_combination e3 - c11 * h011)).resolve_left h12
          have h112 : Φ.val.val ![1, 1, 2] = 0 := (mul_eq_zero.mp (by linear_combination e4 - c11 * h111)).resolve_left h12
          exact hvan Φ h011 h012 h111 h112
        · push Not at h12
          refine ⟨{ toFun := fun Φ => Φ.val.val ![0, 1, 2], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
          rw [injective_iff_map_eq_zero]; intro Φ h012
          obtain ⟨_, _, e2, e3, e4⟩ := hsupp Φ
          rw [h12] at e3 e4
          have h011 : Φ.val.val ![0, 1, 1] = 0 := (mul_eq_zero.mp (by linear_combination e3)).resolve_left h11
          have h111 : Φ.val.val ![1, 1, 1] = 0 := (mul_eq_zero.mp (by linear_combination e4)).resolve_left h11
          have h112 : Φ.val.val ![1, 1, 2] = 0 := (mul_eq_zero.mp (by linear_combination e2 - c01 * h012)).resolve_left h11
          exact hvan Φ h011 h012 h111 h112
      · push Not at h11
        have h01 : c01 ≠ 0 := hcL_ne.resolve_right (not_not.mpr h11)
        have h12 : c12 ≠ 0 := hcR_ne.resolve_left (not_not.mpr h11)
        refine ⟨{ toFun := fun Φ => Φ.val.val ![1, 1, 1], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
        rw [injective_iff_map_eq_zero]; intro Φ h111
        obtain ⟨_, e1, e2, _, e4⟩ := hsupp Φ
        rw [h11] at e1 e2 e4
        have h011 : Φ.val.val ![0, 1, 1] = 0 := (mul_eq_zero.mp (by linear_combination e1)).resolve_left h01
        have h012 : Φ.val.val ![0, 1, 2] = 0 := (mul_eq_zero.mp (by linear_combination e2)).resolve_left h01
        have h112 : Φ.val.val ![1, 1, 2] = 0 := (mul_eq_zero.mp (by linear_combination e4)).resolve_left h12
        exact hvan Φ h011 h012 h111 h112
    rcases hinj_coord with ⟨f, hf⟩
    have := LinearMap.finrank_le_finrank_of_injective hf
    simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker lm
  omega

/-- **Branch 1D**: Whenever `dim rowSpaceQ h = 4`, `4 ≤ dim G_3(koszulDualOp h)`, and
    `3 ≤ dim(rowSpaceQ h ⊓ tensorSubspace S Y)` (`dim S = dim Y = 2`), `h` admits a period-2 product state! -/
private lemma branch1_1D (h : TwoQuditOp 3)
    (hdimR : Module.finrank ℂ (rowSpaceQ h) = 4)
    (hdim3D : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3))
    (S Y : Submodule ℂ (Qudit 3)) (hdimS : Module.finrank ℂ S = 2) (hdimY : Module.finrank ℂ Y = 2)
    (h3 : 3 ≤ Module.finrank ℂ ↥(rowSpaceQ h ⊓ tensorSubspace S Y)) :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h := by
  classical
  -- If `dim(R ⊓ S ⊗ Y) = 4`, then `R ≤ S ⊗ Y ≤ S ⊗ ℂ³` → Branch 1A!
  by_cases hdim4 : 4 ≤ Module.finrank ℂ ↥(rowSpaceQ h ⊓ tensorSubspace S Y)
  · have heq : rowSpaceQ h ⊓ tensorSubspace S Y = rowSpaceQ h :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by
        have hle := Submodule.finrank_mono (inf_le_left : rowSpaceQ h ⊓ tensorSubspace S Y ≤ rowSpaceQ h); omega)
    have hsub : rowSpaceQ h ≤ tensorSubspace S ⊤ := fun M hM => by
      have hMY : M ∈ tensorSubspace S Y := (heq.symm ▸ hM).2
      rw [mem_tensorSubspace_iff_slices] at hMY ⊢
      exact ⟨hMY.1, fun _ => trivial⟩
    obtain ⟨u, hu, huu⟩ := branch1_1A_left h S hdimS hsub
    exact ⟨u, u, hu, hu, huu, huu⟩
  · have hdim3 : Module.finrank ℂ ↥(rowSpaceQ h ⊓ tensorSubspace S Y) = 3 := by omega
    by_cases hSY : S = Y
    · -- **`S = Y` (3-line proof!)**: pick `e₂ ∉ S`, `R = R₃ ⊔ span{M₄}`, kill `M₄ ⬝ᵥ (u ⊗ e₂)` & `M₄ ⬝ᵥ (e₂ ⊗ u)`!
      subst hSY
      obtain ⟨Sc, hSc⟩ := Submodule.exists_isCompl S
      have hdimSc : Module.finrank ℂ Sc = 1 := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hSc
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
        rw [h3] at hsum; omega
      let bS : Module.Basis (Fin 2) ℂ S := Module.finBasisOfFinrankEq ℂ S hdimS
      let bSc : Module.Basis (Fin 1) ℂ Sc := Module.finBasisOfFinrankEq ℂ Sc hdimSc
      have hliE : LinearIndependent ℂ ![(bS 0).val, (bS 1).val, (bSc 0).val] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hmem : c 2 • (bSc 0).val ∈ S ⊓ Sc := by
          refine ⟨?_, Sc.smul_mem _ (bSc 0).2⟩
          have heq : c 2 • (bSc 0).val = (-c 0) • (bS 0).val + (-c 1) • (bS 1).val := by
            ext i; have hi := congr_fun hc i
            have hv0 : (![(bS 0).val, (bS 1).val, (bSc 0).val] : Fin 3 → Qudit 3) 0 = (bS 0).val := rfl
            have hv1 : (![(bS 0).val, (bS 1).val, (bSc 0).val] : Fin 3 → Qudit 3) 1 = (bS 1).val := rfl
            have hv2 : (![(bS 0).val, (bS 1).val, (bSc 0).val] : Fin 3 → Qudit 3) 2 = (bSc 0).val := rfl
            simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              hv0, hv1, hv2] at hi ⊢
            linear_combination hi
          rw [heq]; exact S.add_mem (S.smul_mem _ (bS 0).2) (S.smul_mem _ (bS 1).2)
        rw [hSc.disjoint.eq_bot, Submodule.mem_bot] at hmem
        have hbSc_ne : (bSc 0).val ≠ 0 := fun h0 => (bSc.ne_zero 0) (Subtype.ext h0)
        have hc2 : c 2 = 0 := (smul_eq_zero.mp hmem).resolve_right hbSc_ne
        have h01 := Fintype.linearIndependent_iff.mp bS.linearIndependent ![c 0, c 1] (Subtype.ext (by
          simp only [Fin.sum_univ_three, hc2, zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          simpa [Fin.sum_univ_two] using hc))
        intro i; fin_cases i; exact h01 0; exact h01 1; exact hc2
      let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![(bS 0).val, (bS 1).val, (bSc 0).val] j) i
      have hE : IsUnit E.det := isUnit_det_of_cols_li _ _ _ hliE
      let g' := localBasisOp3 (koszulDualOp h) E
      have hdimR' : Module.finrank ℂ (opKerQ g') = 4 := by
        rw [finrank_opKerQ_localBasisOp3 _ E hE, opKerQ_koszulDualOp, hdimR]
      -- In `g'`, `S` becomes `S01 = { v | v 2 = 0 }`!
      let S01 : Submodule ℂ (Qudit 3) :=
        { carrier := { v | v 2 = 0 }
          add_mem' := fun {a b} ha hb => by
            change (a + b) 2 = 0; rw [Pi.add_apply, show a 2 = 0 from ha, show b 2 = 0 from hb, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {a} ha => by
            change (c • a) 2 = 0; rw [Pi.smul_apply, smul_eq_mul, show a 2 = 0 from ha, mul_zero] }
      have hmapS : ∀ v : Qudit 3, v ∈ S01 ↔ E *ᵥ v ∈ S := fun v => by
        constructor
        · intro hv2
          have hv2' : v 2 = 0 := hv2
          have heq : E *ᵥ v = v 0 • (bS 0).val + v 1 • (bS 1).val := by
            ext i; simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hv2', mul_zero, add_zero,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq]; exact S.add_mem (S.smul_mem _ (bS 0).2) (S.smul_mem _ (bS 1).2)
        · intro hEv
          have hmem : v 2 • (bSc 0).val ∈ S ⊓ Sc := by
            refine ⟨?_, Sc.smul_mem _ (bSc 0).2⟩
            have heq : v 2 • (bSc 0).val = E *ᵥ v - v 0 • (bS 0).val - v 1 • (bS 1).val := by
              ext i; simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
            rw [heq]; exact S.sub_mem (S.sub_mem hEv (S.smul_mem _ (bS 0).2)) (S.smul_mem _ (bS 1).2)
          rw [hSc.disjoint.eq_bot, Submodule.mem_bot] at hmem
          exact (smul_eq_zero.mp hmem).resolve_right (fun h0 => (bSc.ne_zero 0) (Subtype.ext h0))
      let R3' := opKerQ g' ⊓ tensorSubspace S01 S01
      have hdimR3' : Module.finrank ℂ R3' = 3 := by
        let eR3 : R3' ≃ₗ[ℂ] ↥(rowSpaceQ h ⊓ tensorSubspace S S) :=
          { toFun := fun M => ⟨localBasisE2 E *ᵥ M.val,
              ⟨opKerQ_koszulDualOp h ▸ (mem_opKerQ_localBasisOp3_iff _ E M.val).mp M.2.1,
               (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun b => by
                  have hcols := ((mem_tensorSubspace_iff_slices S01 S01 M.val).mp M.2.2).1
                  have heq : (fun a => (localBasisE2 E *ᵥ M.val) (a, b)) =
                      ∑ j : Fin 3, E b j • (E *ᵥ fun i => M.val (i, j)) := by
                    ext a; simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                      Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
                  rw [heq]; exact Submodule.sum_mem _ fun j _ => S.smul_mem _ ((hmapS _).mp (hcols j)),
                fun a => by
                  have hrows := ((mem_tensorSubspace_iff_slices S01 S01 M.val).mp M.2.2).2
                  have heq : (fun b => (localBasisE2 E *ᵥ M.val) (a, b)) =
                      ∑ i : Fin 3, E a i • (E *ᵥ fun j => M.val (i, j)) := by
                    ext b; simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                      Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
                  rw [heq]; exact Submodule.sum_mem _ fun i _ => S.smul_mem _ ((hmapS _).mp (hrows i))⟩⟩⟩
            invFun := fun N => ⟨localBasisE2 E⁻¹ *ᵥ N.val,
              ⟨(mem_opKerQ_localBasisOp3_iff _ E _).mpr (by
                  rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec, opKerQ_koszulDualOp]; exact N.2.1),
               (mem_tensorSubspace_iff_slices S01 S01 _).mpr ⟨fun b => (hmapS _).mpr (by
                  have hcols := ((mem_tensorSubspace_iff_slices S S N.val).mp N.2.2).1
                  have hEinv : ∀ j : Fin 3, E *ᵥ (E⁻¹ *ᵥ fun i => N.val (i, j)) = fun i => N.val (i, j) := fun j => by
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]
                  have heq : E *ᵥ (fun a => (localBasisE2 E⁻¹ *ᵥ N.val) (a, b)) =
                      ∑ j : Fin 3, E⁻¹ b j • (fun i => N.val (i, j)) := by
                    ext a
                    have h1 : (E *ᵥ fun a' => (localBasisE2 E⁻¹ *ᵥ N.val) (a', b)) a =
                        ∑ j : Fin 3, E⁻¹ b j * (E *ᵥ (E⁻¹ *ᵥ fun i => N.val (i, j))) a := by
                      simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                        Fintype.sum_prod_type, Fin.sum_univ_three]; ring
                    rw [h1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                    refine Finset.sum_congr rfl fun j _ => by rw [hEinv j]
                  rw [heq]; exact Submodule.sum_mem _ fun j _ => S.smul_mem _ (hcols j)),
                fun a => (hmapS _).mpr (by
                  have hrows := ((mem_tensorSubspace_iff_slices S S N.val).mp N.2.2).2
                  have hEinv : ∀ i : Fin 3, E *ᵥ (E⁻¹ *ᵥ fun j => N.val (i, j)) = fun j => N.val (i, j) := fun i => by
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]
                  have heq : E *ᵥ (fun b => (localBasisE2 E⁻¹ *ᵥ N.val) (a, b)) =
                      ∑ i : Fin 3, E⁻¹ a i • (fun j => N.val (i, j)) := by
                    ext b
                    have h1 : (E *ᵥ fun b' => (localBasisE2 E⁻¹ *ᵥ N.val) (a, b')) b =
                        ∑ i : Fin 3, E⁻¹ a i * (E *ᵥ (E⁻¹ *ᵥ fun j => N.val (i, j))) b := by
                      simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                        Fintype.sum_prod_type, Fin.sum_univ_three]; ring
                    rw [h1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                    refine Finset.sum_congr rfl fun i _ => by rw [hEinv i]
                  rw [heq]; exact Submodule.sum_mem _ fun i _ => S.smul_mem _ (hrows i))⟩⟩⟩
            left_inv := fun M => Subtype.ext (by
              change localBasisE2 E⁻¹ *ᵥ (localBasisE2 E *ᵥ M.val) = M.val
              rw [Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE, Matrix.one_mulVec])
            right_inv := fun N => Subtype.ext (by
              change localBasisE2 E *ᵥ (localBasisE2 E⁻¹ *ᵥ N.val) = N.val
              rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec])
            map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_add])
            map_smul' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_smul]) }
        rw [eR3.finrank_eq, hdim3]
      obtain ⟨M₄, hM₄, hM₄_not⟩ : ∃ M₄ ∈ opKerQ g', M₄ ∉ R3' := by
        by_contra hall; push Not at hall
        have hle : opKerQ g' ≤ R3' := fun M hM => hall M hM
        have := Submodule.finrank_mono hle; omega
      have hR'_eq : opKerQ g' = R3' ⊔ Submodule.span ℂ {M₄} := by
        have hle : R3' ⊔ Submodule.span ℂ {M₄} ≤ opKerQ g' :=
          sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₄))
        have hdisj : R3' ⊓ Submodule.span ℂ {M₄} = ⊥ := by
          rw [eq_bot_iff]; intro M ⟨hM3, hMsp⟩
          change M ∈ Submodule.span ℂ {M₄} at hMsp
          rw [Submodule.mem_span_singleton] at hMsp; rcases hMsp with ⟨α, rfl⟩
          by_cases hα : α = 0; · simp [hα]
          · exfalso; apply hM₄_not; have := R3'.smul_mem α⁻¹ hM3; simpa [smul_smul, inv_mul_cancel₀ hα] using this
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq R3' (Submodule.span ℂ {M₄})
        have hM4_ne : M₄ ≠ 0 := fun h0 => hM₄_not (h0 ▸ R3'.zero_mem)
        rw [hdisj, finrank_bot, add_zero, hdimR3', finrank_span_singleton hM4_ne] at hsum
        exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
      -- Pick nonzero `u : Qudit 3` annihilating BOTH `M₄(·, 2)` and `M₄(2, ·)`!
      let L2 : Qudit 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun u => ![∑ a : Fin 3, M₄ (a, 2) * u a, ∑ b : Fin 3, M₄ (2, b) * u b]
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun α _ => by
            ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L2) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L2
        have hrg : Module.finrank ℂ (LinearMap.range L2) ≤ 2 := (Submodule.finrank_le _).trans (by simp)
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by unfold Qudit; exact Module.finrank_fin_fun ℂ
        rw [h3] at hrn; omega
      rw [Module.finrank_pos_iff] at hker_pos
      obtain ⟨⟨u, hu_ker⟩, hu_ne⟩ := exists_ne (0 : LinearMap.ker L2)
      have hu_ne0 : u ≠ 0 := fun h0 => hu_ne (Subtype.ext h0)
      have hM4_u2 : M₄ ⬝ᵥ tensorVecQ u (Pi.single 2 1) = 0 := by
        have h0 := congr_fun hu_ker 0
        simp only [L2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Pi.zero_apply] at h0
        simpa [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three] using h0
      have hM4_2u : M₄ ⬝ᵥ tensorVecQ (Pi.single 2 1) u = 0 := by
        have h1 := congr_fun hu_ker 1
        simp only [L2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Pi.zero_apply] at h1
        simpa [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three] using h1
      have hR3_kill : ∀ M ∈ R3', M ⬝ᵥ tensorVecQ u (Pi.single 2 1) = 0 ∧ M ⬝ᵥ tensorVecQ (Pi.single 2 1) u = 0 := by
        intro M hM
        have hcols := ((mem_tensorSubspace_iff_slices S01 S01 M).mp hM.2).1
        have hrows := ((mem_tensorSubspace_iff_slices S01 S01 M).mp hM.2).2
        constructor
        · simp only [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply,
            Fin.reduceEq, ↓reduceIte]
          rw [show M (0, 2) = 0 from hrows 0, show M (1, 2) = 0 from hrows 1, show M (2, 2) = 0 from hrows 2]; ring
        · simp only [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply,
            Fin.reduceEq, ↓reduceIte]
          rw [show M (2, 0) = 0 from hcols 0, show M (2, 1) = 0 from hcols 1, show M (2, 2) = 0 from hcols 2]; ring
      have horth : ∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ u (Pi.single 2 1) = 0 ∧ R ⬝ᵥ tensorVecQ (Pi.single 2 1) u = 0 := by
        intro R hR; rw [hR'_eq] at hR
        rcases Submodule.mem_sup.mp hR with ⟨R1, hR1, R2, hR2, rfl⟩
        rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
        exact ⟨by rw [add_dotProduct, smul_dotProduct, (hR3_kill R1 hR1).1, hM4_u2, smul_zero, add_zero],
               by rw [add_dotProduct, smul_dotProduct, (hR3_kill R1 hR1).2, hM4_2u, smul_zero, add_zero]⟩
      exact period2_of_dual_localBasis h E hE u (Pi.single 2 1) hu_ne0
        (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 2))
        (fun R hR => (horth R hR).1) (fun R hR => (horth R hR).2)
    · -- **`S ≠ Y`**: pick basis `(w0, w1, w2)` with `w1 ∈ S ⊓ Y`, `S = span{w0, w1}`, `Y = span{w1, w2}`!
      have hinf_dim : Module.finrank ℂ ↥(S ⊓ Y) = 1 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq S Y
        have hsup_le : Module.finrank ℂ ↥(S ⊔ Y) ≤ 3 :=
          (Submodule.finrank_le _).trans (by unfold Qudit; exact (Module.finrank_fin_fun ℂ).le)
        have hinf_lt : Module.finrank ℂ ↥(S ⊓ Y) < 2 := by
          by_contra hge; push Not at hge
          have h1 : S ⊓ Y = S := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
            have := Submodule.finrank_mono (inf_le_left : S ⊓ Y ≤ S); omega)
          have h2 : S ⊓ Y = Y := Submodule.eq_of_le_of_finrank_eq inf_le_right (by
            have := Submodule.finrank_mono (inf_le_right : S ⊓ Y ≤ Y); omega)
          exact hSY (h1.symm.trans h2)
        omega
      have hinf_pos : 0 < Module.finrank ℂ ↥(S ⊓ Y) := by omega
      rw [Module.finrank_pos_iff] at hinf_pos
      obtain ⟨⟨w1, hw1S, hw1Y⟩, hw1_ne'⟩ := exists_ne (0 : ↥(S ⊓ Y))
      have hw1_ne : w1 ≠ 0 := fun h0 => hw1_ne' (Subtype.ext h0)
      obtain ⟨w0, hw0S, hw0_not⟩ : ∃ w0 ∈ S, w0 ∉ Submodule.span ℂ {w1} := by
        by_contra hall; push Not at hall
        have := Submodule.finrank_mono (show S ≤ Submodule.span ℂ {w1} from hall)
        rw [finrank_span_singleton hw1_ne, hdimS] at this; omega
      obtain ⟨w2, hw2Y, hw2_not⟩ : ∃ w2 ∈ Y, w2 ∉ Submodule.span ℂ {w1} := by
        by_contra hall; push Not at hall
        have := Submodule.finrank_mono (show Y ≤ Submodule.span ℂ {w1} from hall)
        rw [finrank_span_singleton hw1_ne, hdimY] at this; omega
      have hS_eq : S = Submodule.span ℂ {w0, w1} := by
        have hle : Submodule.span ℂ {w0, w1} ≤ S := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
        have hli : LinearIndependent ℂ ![w0, w1] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hc0 : c 0 = 0 := by
            by_contra h0; apply hw0_not; rw [Submodule.mem_span_singleton]
            refine ⟨-(c 0)⁻¹ * c 1, ?_⟩; ext i; have hi := congr_fun hc i
            simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
            apply mul_left_cancel₀ h0; field_simp [h0]; linear_combination -hi
          have hc1 : c 1 = 0 := by
            simp only [Fin.sum_univ_two, hc0, zero_smul, zero_add, Matrix.cons_val_one] at hc
            exact (smul_eq_zero.mp hc).resolve_right hw1_ne
          intro i; fin_cases i; exact hc0; exact hc1
        have hset : Submodule.span ℂ {w0, w1} = Submodule.span ℂ (Set.range ![w0, w1]) := by congr 1; exact range_vec2_p2 _ _
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        rw [hset, finrank_span_eq_card hli, hdimS]; simp
      have hY_eq : Y = Submodule.span ℂ {w1, w2} := by
        have hle : Submodule.span ℂ {w1, w2} ≤ Y := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
        have hli : LinearIndependent ℂ ![w1, w2] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hc1 : c 1 = 0 := by
            by_contra h1; apply hw2_not; rw [Submodule.mem_span_singleton]
            refine ⟨-(c 1)⁻¹ * c 0, ?_⟩; ext i; have hi := congr_fun hc i
            simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
            apply mul_left_cancel₀ h1; field_simp [h1]; linear_combination -hi
          have hc0 : c 0 = 0 := by
            simp only [Fin.sum_univ_two, hc1, zero_smul, add_zero, Matrix.cons_val_zero] at hc
            exact (smul_eq_zero.mp hc).resolve_right hw1_ne
          intro i; fin_cases i; exact hc0; exact hc1
        have hset : Submodule.span ℂ {w1, w2} = Submodule.span ℂ (Set.range ![w1, w2]) := by congr 1; exact range_vec2_p2 _ _
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        rw [hset, finrank_span_eq_card hli, hdimY]; simp
      have hinf_eq : S ⊓ Y = Submodule.span ℂ {w1} := by
        refine (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show w1 ∈ S ⊓ Y from ⟨hw1S, hw1Y⟩))) ?_).symm
        rw [finrank_span_singleton hw1_ne, hinf_dim]
      have hliE : LinearIndependent ℂ ![w0, w1, w2] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc2 : c 2 = 0 := by
          by_contra h2; apply hw2_not
          have hmem : c 2 • w2 ∈ S ⊓ Y := by
            refine ⟨?_, Y.smul_mem _ hw2Y⟩
            have heq : c 2 • w2 = (-c 0) • w0 + (-c 1) • w1 := by
              ext i; have hi := congr_fun hc i
              simp [Fin.sum_univ_three] at hi ⊢
              linear_combination hi
            rw [heq]; exact S.add_mem (S.smul_mem _ hw0S) (S.smul_mem _ hw1S)
          rw [hinf_eq] at hmem
          have := (Submodule.span ℂ {w1}).smul_mem (c 2)⁻¹ hmem
          simpa [smul_smul, inv_mul_cancel₀ h2] using this
        have hc0 : c 0 = 0 := by
          by_contra h0; apply hw0_not; rw [Submodule.mem_span_singleton]
          refine ⟨-(c 0)⁻¹ * c 1, ?_⟩; ext i; have hi := congr_fun hc i
          simp only [Fin.sum_univ_three, hc2, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
          apply mul_left_cancel₀ h0; field_simp [h0]; linear_combination -hi
        have hc1 : c 1 = 0 := by
          simp only [Fin.sum_univ_three, hc0, hc2, zero_smul, zero_add, add_zero, Matrix.cons_val_one] at hc
          exact (smul_eq_zero.mp hc).resolve_right hw1_ne
        intro i; fin_cases i; exact hc0; exact hc1; exact hc2
      let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![w0, w1, w2] j) i
      have hE : IsUnit E.det := isUnit_det_of_cols_li _ _ _ hliE
      let g' := localBasisOp3 (koszulDualOp h) E
      have hdimR' : Module.finrank ℂ (opKerQ g') = 4 := by
        rw [finrank_opKerQ_localBasisOp3 _ E hE, opKerQ_koszulDualOp, hdimR]
      have hdim3' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ g' 3) := by
        rw [finrank_gs_localBasisOp3 _ E hE 3]; exact hdim3D
      let S01 : Submodule ℂ (Qudit 3) :=
        { carrier := { v | v 2 = 0 }
          add_mem' := fun {a b} ha hb => by
            change (a + b) 2 = 0; rw [Pi.add_apply, show a 2 = 0 from ha, show b 2 = 0 from hb, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {a} ha => by
            change (c • a) 2 = 0; rw [Pi.smul_apply, smul_eq_mul, show a 2 = 0 from ha, mul_zero] }
      let Y12 : Submodule ℂ (Qudit 3) :=
        { carrier := { v | v 0 = 0 }
          add_mem' := fun {a b} ha hb => by
            change (a + b) 0 = 0; rw [Pi.add_apply, show a 0 = 0 from ha, show b 0 = 0 from hb, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {a} ha => by
            change (c • a) 0 = 0; rw [Pi.smul_apply, smul_eq_mul, show a 0 = 0 from ha, mul_zero] }
      have hmapS : ∀ v : Qudit 3, v ∈ S01 ↔ E *ᵥ v ∈ S := fun v => by
        rw [hS_eq, Submodule.mem_span_pair]; constructor
        · intro hv2; have hv2' : v 2 = 0 := hv2; refine ⟨v 0, v 1, ?_⟩
          ext i; simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2']; ring
        · rintro ⟨a, b, hab⟩
          have hdep := Fintype.linearIndependent_iff.mp hliE ![v 0 - a, v 1 - b, v 2] (by
            ext i; have hi := congr_fun hab i
            simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi ⊢
            linear_combination -hi)
          exact hdep 2
      have hmapY : ∀ v : Qudit 3, v ∈ Y12 ↔ E *ᵥ v ∈ Y := fun v => by
        rw [hY_eq, Submodule.mem_span_pair]; constructor
        · intro hv0; have hv0' : v 0 = 0 := hv0; refine ⟨v 1, v 2, ?_⟩
          ext i; simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0']; ring
        · rintro ⟨a, b, hab⟩
          have hdep := Fintype.linearIndependent_iff.mp hliE ![v 0, v 1 - a, v 2 - b] (by
            ext i; have hi := congr_fun hab i
            simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi ⊢
            linear_combination -hi)
          exact hdep 0
      let R3' := opKerQ g' ⊓ tensorSubspace S01 Y12
      have hdimR3' : Module.finrank ℂ R3' = 3 := by
        let eR3 : R3' ≃ₗ[ℂ] ↥(rowSpaceQ h ⊓ tensorSubspace S Y) :=
          { toFun := fun M => ⟨localBasisE2 E *ᵥ M.val,
              ⟨opKerQ_koszulDualOp h ▸ (mem_opKerQ_localBasisOp3_iff _ E M.val).mp M.2.1,
               (mem_tensorSubspace_iff_slices S Y _).mpr ⟨fun b => by
                  have hcols := ((mem_tensorSubspace_iff_slices S01 Y12 M.val).mp M.2.2).1
                  have heq : (fun a => (localBasisE2 E *ᵥ M.val) (a, b)) =
                      ∑ j : Fin 3, E b j • (E *ᵥ fun i => M.val (i, j)) := by
                    ext a; simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                      Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
                  rw [heq]; exact Submodule.sum_mem _ fun j _ => S.smul_mem _ ((hmapS _).mp (hcols j)),
                fun a => by
                  have hrows := ((mem_tensorSubspace_iff_slices S01 Y12 M.val).mp M.2.2).2
                  have heq : (fun b => (localBasisE2 E *ᵥ M.val) (a, b)) =
                      ∑ i : Fin 3, E a i • (E *ᵥ fun j => M.val (i, j)) := by
                    ext b; simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                      Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
                  rw [heq]; exact Submodule.sum_mem _ fun i _ => Y.smul_mem _ ((hmapY _).mp (hrows i))⟩⟩⟩
            invFun := fun N => ⟨localBasisE2 E⁻¹ *ᵥ N.val,
              ⟨(mem_opKerQ_localBasisOp3_iff _ E _).mpr (by
                  rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec, opKerQ_koszulDualOp]; exact N.2.1),
               (mem_tensorSubspace_iff_slices S01 Y12 _).mpr ⟨fun b => (hmapS _).mpr (by
                  have hcols := ((mem_tensorSubspace_iff_slices S Y N.val).mp N.2.2).1
                  have hEinv : ∀ j : Fin 3, E *ᵥ (E⁻¹ *ᵥ fun i => N.val (i, j)) = fun i => N.val (i, j) := fun j => by
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]
                  have heq : E *ᵥ (fun a => (localBasisE2 E⁻¹ *ᵥ N.val) (a, b)) =
                      ∑ j : Fin 3, E⁻¹ b j • (fun i => N.val (i, j)) := by
                    ext a
                    have h1 : (E *ᵥ fun a' => (localBasisE2 E⁻¹ *ᵥ N.val) (a', b)) a =
                        ∑ j : Fin 3, E⁻¹ b j * (E *ᵥ (E⁻¹ *ᵥ fun i => N.val (i, j))) a := by
                      simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                        Fintype.sum_prod_type, Fin.sum_univ_three]; ring
                    rw [h1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                    refine Finset.sum_congr rfl fun j _ => by rw [hEinv j]
                  rw [heq]; exact Submodule.sum_mem _ fun j _ => S.smul_mem _ (hcols j)),
                fun a => (hmapY _).mpr (by
                  have hrows := ((mem_tensorSubspace_iff_slices S Y N.val).mp N.2.2).2
                  have hEinv : ∀ i : Fin 3, E *ᵥ (E⁻¹ *ᵥ fun j => N.val (i, j)) = fun j => N.val (i, j) := fun i => by
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]
                  have heq : E *ᵥ (fun b => (localBasisE2 E⁻¹ *ᵥ N.val) (a, b)) =
                      ∑ i : Fin 3, E⁻¹ a i • (fun j => N.val (i, j)) := by
                    ext b
                    have h1 : (E *ᵥ fun b' => (localBasisE2 E⁻¹ *ᵥ N.val) (a, b')) b =
                        ∑ i : Fin 3, E⁻¹ a i * (E *ᵥ (E⁻¹ *ᵥ fun j => N.val (i, j))) b := by
                      simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
                        Fintype.sum_prod_type, Fin.sum_univ_three]; ring
                    rw [h1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                    refine Finset.sum_congr rfl fun i _ => by rw [hEinv i]
                  rw [heq]; exact Submodule.sum_mem _ fun i _ => Y.smul_mem _ (hrows i))⟩⟩⟩
            left_inv := fun M => Subtype.ext (by
              change localBasisE2 E⁻¹ *ᵥ (localBasisE2 E *ᵥ M.val) = M.val
              rw [Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE, Matrix.one_mulVec])
            right_inv := fun N => Subtype.ext (by
              change localBasisE2 E *ᵥ (localBasisE2 E⁻¹ *ᵥ N.val) = N.val
              rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv_p2 E hE, Matrix.one_mulVec])
            map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_add])
            map_smul' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_smul]) }
        rw [eR3.finrank_eq, hdim3]
      obtain ⟨M₄, hM₄, hM₄_not⟩ : ∃ M₄ ∈ opKerQ g', M₄ ∉ R3' := by
        by_contra hall; push Not at hall
        have := Submodule.finrank_mono (show opKerQ g' ≤ R3' from hall); omega
      have hR'_eq : opKerQ g' = R3' ⊔ Submodule.span ℂ {M₄} := by
        have hle : R3' ⊔ Submodule.span ℂ {M₄} ≤ opKerQ g' :=
          sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₄))
        have hdisj : R3' ⊓ Submodule.span ℂ {M₄} = ⊥ := by
          rw [eq_bot_iff]; intro M ⟨hM3, hMsp⟩
          change M ∈ Submodule.span ℂ {M₄} at hMsp
          rw [Submodule.mem_span_singleton] at hMsp; rcases hMsp with ⟨α, rfl⟩
          by_cases hα : α = 0; · simp [hα]
          · exfalso; apply hM₄_not; have := R3'.smul_mem α⁻¹ hM3; simpa [smul_smul, inv_mul_cancel₀ hα] using this
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq R3' (Submodule.span ℂ {M₄})
        have hM4_ne : M₄ ≠ 0 := fun h0 => hM₄_not (h0 ▸ R3'.zero_mem)
        rw [hdisj, finrank_bot, add_zero, hdimR3', finrank_span_singleton hM4_ne] at hsum
        exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
      -- Check if `row2(M₄) = 0` or `col0(M₄) = 0`:
      by_cases hrow2 : ∀ b : Fin 3, M₄ (2, b) = 0
      · have horth : ∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ (Pi.single 2 1) (Pi.single 2 1) = 0 := by
          intro R hR; rw [hR'_eq] at hR
          rcases Submodule.mem_sup.mp hR with ⟨R1, hR1, R2, hR2, rfl⟩
          rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
          have h1 : R1 (2, 2) = 0 := ((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1.2).1 2
          simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, h1, hrow2 2]
        exact period2_of_dual_localBasis h E hE (Pi.single 2 1) (Pi.single 2 1)
          (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 2))
          (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 2)) horth horth
      · by_cases hcol0 : ∀ a : Fin 3, M₄ (a, 0) = 0
        · have horth : ∀ R ∈ opKerQ g', R ⬝ᵥ tensorVecQ (Pi.single 0 1) (Pi.single 0 1) = 0 := by
            intro R hR; rw [hR'_eq] at hR
            rcases Submodule.mem_sup.mp hR with ⟨R1, hR1, R2, hR2, rfl⟩
            rw [Submodule.mem_span_singleton] at hR2; rcases hR2 with ⟨α, rfl⟩
            have h1 : R1 (0, 0) = 0 := ((mem_tensorSubspace_iff_slices S01 Y12 R1).mp hR1.2).2 0
            simp [dotProduct, tensorVecQ, Fintype.sum_prod_type, Fin.sum_univ_three, h1, hcol0 0]
          exact period2_of_dual_localBasis h E hE (Pi.single 0 1) (Pi.single 0 1)
            (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0))
            (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 0)) horth horth
        · -- Both `r := row2(M₄) ≠ 0` and `k := col0(M₄) ≠ 0`!
          push Not at hrow2 hcol0
          rcases hrow2 with ⟨b₀, hb₀⟩; rcases hcol0 with ⟨a₀, ha₀⟩
          let r : Qudit 3 := fun b => M₄ (2, b)
          let k : Qudit 3 := fun a => M₄ (a, 0)
          have hr_ne : r ≠ 0 := fun h0 => hb₀ (congr_fun h0 b₀)
          have hk_ne : k ≠ 0 := fun h0 => ha₀ (congr_fun h0 a₀)
          -- Extract nonzero functional `C = (c01, c02, c11, c12)` vanishing on `R3'` inside the 4-dim space `S01 ⊗ Y12`!
          let to4 : R3' →ₗ[ℂ] (Fin 4 → ℂ) :=
            { toFun := fun M => ![M.val (0, 1), M.val (0, 2), M.val (1, 1), M.val (1, 2)]
              map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
              map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
          have hrg_lt4 : Module.finrank ℂ (LinearMap.range to4) ≤ 3 := by
            have h1 := LinearMap.finrank_range_le to4; omega
          let ev4 : (Fin 4 → ℂ) →ₗ[ℂ] (LinearMap.range to4 →ₗ[ℂ] ℂ) :=
            { toFun := fun c =>
                { toFun := fun w => c ⬝ᵥ w.val, map_add' := fun _ _ => dotProduct_add _ _ _,
                  map_smul' := fun _ _ => dotProduct_smul _ _ _ }
              map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
              map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
          have hker_ev4 : 0 < Module.finrank ℂ (LinearMap.ker ev4) := by
            have hrn := LinearMap.finrank_range_add_finrank_ker ev4
            have hrg : Module.finrank ℂ (LinearMap.range ev4) ≤ Module.finrank ℂ (LinearMap.range to4) := by
              have h1 := Submodule.finrank_le (LinearMap.range ev4)
              rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1; exact h1
            simp at hrn; omega
          rw [Module.finrank_pos_iff] at hker_ev4
          obtain ⟨⟨c, hc_ker⟩, hc_ne'⟩ := exists_ne (0 : LinearMap.ker ev4)
          have hc_ne : c ≠ 0 := fun h0 => hc_ne' (Subtype.ext h0)
          let c01 := c 0; let c02 := c 1; let c11 := c 2; let c12 := c 3
          have hR3_eq_C : ∀ M ∈ R3', c01 * M (0, 1) + c02 * M (0, 2) + c11 * M (1, 1) + c12 * M (1, 2) = 0 := by
            intro M hM
            have h0 := LinearMap.congr_fun hc_ker ⟨to4 ⟨M, hM⟩, ⟨⟨M, hM⟩, rfl⟩⟩
            simpa [ev4, to4, dotProduct, Fin.sum_univ_four, c01, c02, c11, c12] using h0
          -- Helper: pull back `X' ⊗ v' ≤ opKerQ g'` (or `v' ⊗ Y' ≤ opKerQ g'`) straight to `branch1_1C` / `branch1_1C_transpose`!
          let eE : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
            { toFun := E.mulVecLin, invFun := E⁻¹.mulVecLin,
              left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE],
              right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE],
              map_add' := map_add _, map_smul' := map_smul _ }
          -- Check if `det C = c01 * c12 - c02 * c11 = 0` → `x ⊗ Y12 ≤ R3' ≤ opKerQ g'` → `branch1_1C_transpose`!
          by_cases hdetC : c01 * c12 - c02 * c11 = 0
          · -- Pick nonzero `(x0, x1)` with `x0 * c01 + x1 * c11 = 0 ∧ x0 * c02 + x1 * c12 = 0`!
            obtain ⟨x0, x1, hx_ne, hx1, hx2⟩ : ∃ x0 x1 : ℂ, (x0 ≠ 0 ∨ x1 ≠ 0) ∧
                x0 * c01 + x1 * c11 = 0 ∧ x0 * c02 + x1 * c12 = 0 := by
              by_cases h1 : c01 ≠ 0 ∨ c11 ≠ 0
              · refine ⟨c11, -c01, h1.elim (fun h => Or.inr (neg_ne_zero.mpr h)) Or.inl, by ring, by linear_combination -hdetC⟩
              · push Not at h1
                by_cases h2 : c02 ≠ 0 ∨ c12 ≠ 0
                · refine ⟨c12, -c02, h2.elim (fun h => Or.inr (neg_ne_zero.mpr h)) Or.inl, by simp [h1.1, h1.2], by ring⟩
                · push Not at h2; exfalso; apply hc_ne; ext i; fin_cases i
                  exact h1.1; exact h2.1; exact h1.2; exact h2.2
            let x : Qudit 3 := ![x0, x1, 0]
            have hx_ne0 : x ≠ 0 := fun h0 => by
              rcases hx_ne with h | h
              · exact h (by simpa [x] using congr_fun h0 0)
              · exact h (by simpa [x] using congr_fun h0 1)
            -- Show `R3' = { M ∈ S01 ⊗ Y12 | C(M) = 0 }`, hence `tensorVecQ x y ∈ R3' ≤ opKerQ g'` for all `y ∈ Y12`!
            let S01Y12C : Submodule ℂ (TwoQudit 3) :=
              { carrier := { M | M ∈ tensorSubspace S01 Y12 ∧ c 0 * M (0, 1) + c 1 * M (0, 2) + c 2 * M (1, 1) + c 3 * M (1, 2) = 0 }
                add_mem' := fun {A B} hA hB => ⟨(tensorSubspace S01 Y12).add_mem hA.1 hB.1, by simp only [Pi.add_apply]; linear_combination hA.2 + hB.2⟩
                zero_mem' := ⟨(tensorSubspace S01 Y12).zero_mem, by simp⟩
                smul_mem' := fun α {A} hA => ⟨(tensorSubspace S01 Y12).smul_mem α hA.1, by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * hA.2⟩ }
            have hdimC : Module.finrank ℂ S01Y12C = 3 :=
              finrank_S01Y12C_eq_three S01 Y12 (fun _ => Iff.rfl) (fun _ => Iff.rfl) c hc_ne
            have hR3_eq_C' : R3' = S01Y12C :=
              Submodule.eq_of_le_of_finrank_eq (fun M hM => ⟨hM.2, hR3_eq_C M hM⟩) (by rw [hdimR3', hdimC])
            have hxY_in : ∀ y ∈ Y, tensorVecQ (E *ᵥ x) y ∈ rowSpaceQ h := by
              intro y hy
              have hy' : E⁻¹ *ᵥ y ∈ Y12 := (hmapY _).mpr (by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]; exact hy)
              have hmemC : tensorVecQ x (E⁻¹ *ᵥ y) ∈ S01Y12C := by
                refine ⟨(mem_tensorSubspace_iff_slices S01 Y12 _).mpr ⟨fun b => ?_, fun a => ?_⟩, ?_⟩
                · change x 2 * (E⁻¹ *ᵥ y) b = 0; simp [x]
                · change x a * (E⁻¹ *ᵥ y) 0 = 0; rw [show (E⁻¹ *ᵥ y) 0 = 0 from hy', mul_zero]
                · simp only [tensorVecQ, x, Matrix.cons_val_zero, Matrix.cons_val_one]
                  linear_combination (E⁻¹ *ᵥ y) 1 * hx1 + (E⁻¹ *ᵥ y) 2 * hx2
              have hmem_g' : tensorVecQ x (E⁻¹ *ᵥ y) ∈ opKerQ g' := (hR3_eq_C'.symm ▸ hmemC).1
              rw [tensorVecQ_mem_opKerQ_localBasisOp3_iff, opKerQ_koszulDualOp,
                Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec] at hmem_g'
              exact hmem_g'
            exact branch1_1C_transpose h hdimR hdim3D (E *ᵥ x)
              (fun h0 => hx_ne0 (by
                have h1 := congr_arg (E⁻¹ *ᵥ ·) h0
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1))
              Y hdimY hxY_in
          · -- **`det C ≠ 0`**: check `W_r := { α | r ⊗ α ∈ opKerQ g' }` and `W_c := { β | β ⊗ k ∈ opKerQ g' }`!
            let Wr : Submodule ℂ (Qudit 3) :=
              { carrier := { α | tensorVecQ r α ∈ opKerQ g' }
                add_mem' := fun {a b} ha hb => by
                  change tensorVecQ r (a + b) ∈ opKerQ g'
                  have heq : tensorVecQ r (a + b) = tensorVecQ r a + tensorVecQ r b := by ext p; simp [tensorVecQ, mul_add]
                  rw [heq]; exact (opKerQ g').add_mem ha hb
                zero_mem' := by
                  change tensorVecQ r (0 : Qudit 3) ∈ opKerQ g'
                  have heq : tensorVecQ r (0 : Qudit 3) = 0 := by ext p; simp [tensorVecQ]
                  rw [heq]; exact (opKerQ g').zero_mem
                smul_mem' := fun t {a} ha => by
                  change tensorVecQ r (t • a) ∈ opKerQ g'
                  have heq : tensorVecQ r (t • a) = t • tensorVecQ r a := by ext p; simp [tensorVecQ]; ring
                  rw [heq]; exact (opKerQ g').smul_mem t ha }
            let Wc : Submodule ℂ (Qudit 3) :=
              { carrier := { β | tensorVecQ β k ∈ opKerQ g' }
                add_mem' := fun {a b} ha hb => by
                  change tensorVecQ (a + b) k ∈ opKerQ g'
                  have heq : tensorVecQ (a + b) k = tensorVecQ a k + tensorVecQ b k := by ext p; simp [tensorVecQ, add_mul]
                  rw [heq]; exact (opKerQ g').add_mem ha hb
                zero_mem' := by
                  change tensorVecQ (0 : Qudit 3) k ∈ opKerQ g'
                  have heq : tensorVecQ (0 : Qudit 3) k = 0 := by ext p; simp [tensorVecQ]
                  rw [heq]; exact (opKerQ g').zero_mem
                smul_mem' := fun t {a} ha => by
                  change tensorVecQ (t • a) k ∈ opKerQ g'
                  have heq : tensorVecQ (t • a) k = t • tensorVecQ a k := by ext p; simp [tensorVecQ]; ring
                  rw [heq]; exact (opKerQ g').smul_mem t ha }
            by_cases hWr : 2 ≤ Module.finrank ℂ Wr
            · -- Pick 2-dim subspace of `Wr` → `branch1_1C_transpose`!
              let bWr := Module.finBasis ℂ Wr
              let Y2 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {(bWr ⟨0, by omega⟩).val, (bWr ⟨1, by omega⟩).val}
              have hliY2 : LinearIndependent ℂ ![(bWr ⟨0, by omega⟩).val, (bWr ⟨1, by omega⟩).val] := by
                rw [Fintype.linearIndependent_iff]; intro d hd
                have hdep : d 0 • bWr ⟨0, by omega⟩ + d 1 • bWr ⟨1, by omega⟩ = 0 := Subtype.ext (by simpa [Fin.sum_univ_two] using hd)
                have h1 := congr_arg bWr.repr hdep
                rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self] at h1
                intro i; fin_cases i
                · have := congr_arg (fun f => f ⟨0, by omega⟩) h1; simpa [Finsupp.single_apply] using this
                · have := congr_arg (fun f => f ⟨1, by omega⟩) h1; simpa [Finsupp.single_apply] using this
              have hdimY2 : Module.finrank ℂ Y2 = 2 := by
                have hset : Y2 = Submodule.span ℂ (Set.range ![(bWr ⟨0, by omega⟩).val, (bWr ⟨1, by omega⟩).val]) := by
                  dsimp only [Y2]; congr 1; exact range_vec2_p2 _ _
                rw [hset, finrank_span_eq_card hliY2]; simp
              have hY2_le : Y2 ≤ Wr := by rw [Submodule.span_le]; rintro _ (rfl | rfl); exact (bWr ⟨0, _⟩).2; exact (bWr ⟨1, _⟩).2
              refine branch1_1C_transpose h hdimR hdim3D (E *ᵥ r)
                (fun h0 => hr_ne (by
                  have h1 := congr_arg (E⁻¹ *ᵥ ·) h0
                  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1))
                (Y2.map eE.toLinearMap) (by rw [LinearEquiv.finrank_map_eq, hdimY2]) ?_
              rintro _ ⟨y, hy, rfl⟩
              exact opKerQ_koszulDualOp h ▸ (tensorVecQ_mem_opKerQ_localBasisOp3_iff (koszulDualOp h) E r y).mp (hY2_le hy)
            · by_cases hWc : 2 ≤ Module.finrank ℂ Wc
              · -- Pick 2-dim subspace of `Wc` → `branch1_1C`!
                let bWc := Module.finBasis ℂ Wc
                let X2 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {(bWc ⟨0, by omega⟩).val, (bWc ⟨1, by omega⟩).val}
                have hliX2 : LinearIndependent ℂ ![(bWc ⟨0, by omega⟩).val, (bWc ⟨1, by omega⟩).val] := by
                  rw [Fintype.linearIndependent_iff]; intro d hd
                  have hdep : d 0 • bWc ⟨0, by omega⟩ + d 1 • bWc ⟨1, by omega⟩ = 0 := Subtype.ext (by simpa [Fin.sum_univ_two] using hd)
                  have h1 := congr_arg bWc.repr hdep
                  rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self] at h1
                  intro i; fin_cases i
                  · have := congr_arg (fun f => f ⟨0, by omega⟩) h1; simpa [Finsupp.single_apply] using this
                  · have := congr_arg (fun f => f ⟨1, by omega⟩) h1; simpa [Finsupp.single_apply] using this
                have hdimX2 : Module.finrank ℂ X2 = 2 := by
                  have hset : X2 = Submodule.span ℂ (Set.range ![(bWc ⟨0, by omega⟩).val, (bWc ⟨1, by omega⟩).val]) := by
                    dsimp only [X2]; congr 1; exact range_vec2_p2 _ _
                  rw [hset, finrank_span_eq_card hliX2]; simp
                have hX2_le : X2 ≤ Wc := by rw [Submodule.span_le]; rintro _ (rfl | rfl); exact (bWc ⟨0, _⟩).2; exact (bWc ⟨1, _⟩).2
                refine branch1_1C h hdimR hdim3D (X2.map eE.toLinearMap) (by rw [LinearEquiv.finrank_map_eq, hdimX2])
                  (E *ᵥ k) (fun h0 => hk_ne (by
                    have h1 := congr_arg (E⁻¹ *ᵥ ·) h0
                    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1)) ?_
                rintro _ ⟨x, hx, rfl⟩
                exact opKerQ_koszulDualOp h ▸ (tensorVecQ_mem_opKerQ_localBasisOp3_iff (koszulDualOp h) E x k).mp (hX2_le hx)
              · exfalso; push Not at hWr hWc
                exact branch1_1D_detC_ne_contra g' hdim3' S01 Y12 (fun _ => Iff.rfl) (fun _ => Iff.rfl)
                  R3' rfl M₄ hR'_eq a₀ b₀ ha₀ hb₀ c01 c02 c11 c12 hdetC hR3_eq_C
                  Wr Wc (fun _ => Iff.rfl) (fun _ => Iff.rfl) (by omega) (by omega)

/-- **Flagship Theorem P2-B1 (`g_3 ≥ 7` One-Singular Period-2 Product-State Theorem)**:
    For EVERY general (non-reflection-symmetric) two-qutrit interaction `h` with
    `dim opKerQ h = 5` (`rank h = 4`), `7 ≤ dim G_3(h)`, and `LeftSing3 (koszulDualOp h) ∨
    RightSing3 (koszulDualOp h)`, there exist nonzero `u, v : Qudit 3` with
    `u ⊗ v ∈ opKerQ h` and `v ⊗ u ∈ opKerQ h`! -/
theorem qutrit_dimK_five_g3_ge_seven_oneSing_period2 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : 7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (hsing : LeftSing3 (koszulDualOp h) ∨ RightSing3 (koszulDualOp h)) :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h := by
  have haux : ∀ h' : TwoQuditOp 3,
      Module.finrank ℂ (opKerQ h') = 5 →
      7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3) →
      LeftSing3 (koszulDualOp h') →
      ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
        tensorVecQ u v ∈ opKerQ h' ∧ tensorVecQ v u ∈ opKerQ h' := by
    intro h' hK' h3' hL'
    have hdimR' : Module.finrank ℂ (rowSpaceQ h') = 4 := by
      have hsum := finrank_opKerQ_add_rowSpaceQ h'; omega
    have hdimR_dual : Module.finrank ℂ (opKerQ (koszulDualOp h')) = 4 := by
      rw [opKerQ_koszulDualOp]; exact hdimR'
    have hdim3D' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h') 3) := by
      have hd := finrank_g3_eq_three_add_dual h' hK'; omega
    rcases leftSing3_dim4_classify (koszulDualOp h') hdimR_dual hL' with
        ⟨S, hdimS, hsub⟩ | ⟨Y, hdimY, hsub⟩ | ⟨v₀, hv₀, hsub⟩ | ⟨X, hdimX, v₀, hv₀, hXv⟩ | ⟨S, Y, hdimS, hdimY, h3⟩
    · rw [opKerQ_koszulDualOp] at hsub
      obtain ⟨u, hu, huu⟩ := branch1_1A_left h' S hdimS hsub
      exact ⟨u, u, hu, hu, huu, huu⟩
    · rw [opKerQ_koszulDualOp] at hsub
      obtain ⟨v, hv, hvv⟩ := branch1_1A_right h' Y hdimY hsub
      exact ⟨v, v, hv, hv, hvv, hvv⟩
    · simp_rw [opKerQ_koszulDualOp] at hsub
      obtain ⟨u, hu, huu⟩ := branch1_1B h' hdimR' v₀ hv₀ hsub
      exact ⟨u, u, hu, hu, huu, huu⟩
    · simp_rw [opKerQ_koszulDualOp] at hXv
      exact branch1_1C h' hdimR' hdim3D' X hdimX v₀ hv₀ hXv
    · rw [opKerQ_koszulDualOp] at h3
      exact branch1_1D h' hdimR' hdim3D' S Y hdimS hdimY h3
  rcases hsing with hL | hR
  · exact haux h hdimK hg3 hL
  · have hK_rev : Module.finrank ℂ (opKerQ (revOp h)) = 5 := by rw [finrank_opKerQ_revOp_b4]; exact hdimK
    have h3_rev : 7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) := by rw [finrank_gs_revOp_b4]; exact hg3
    have hL_rev : LeftSing3 (koszulDualOp (revOp h)) := (leftSing3_koszulDualOp_revOp_iff h).mpr hR
    obtain ⟨u, v, hu, hv, huv, hvu⟩ := haux (revOp h) hK_rev h3_rev hL_rev
    rw [mem_opKerQ_revOp_iff] at huv hvu
    exact ⟨u, v, hu, hv,
      by convert hvu using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm],
      by convert huv using 1; ext ⟨a, b⟩; simp [tensorVecQ, mul_comm]⟩

/-- **Flagship Theorem P2-B2 (Unconditional `g_3 ≥ 8` Period-2 Product-State Universality)**:
    For EVERY general (no PSD, no reflection symmetry!) two-qutrit interaction `h` with
    `dim opKerQ h = 5` (`rank h = 4`) and `8 ≤ dim G_3(h)`, there exist nonzero `u, v : Qudit 3`
    with `u ⊗ v ∈ opKerQ h` and `v ⊗ u ∈ opKerQ h`! -/
theorem qutrit_dimK_five_g3_ge_eight_period2 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : 8 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∃ u v : Qudit 3, u ≠ 0 ∧ v ≠ 0 ∧
      tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v u ∈ opKerQ h := by
  have hdimR : Module.finrank ℂ (opKerQ (koszulDualOp h)) = 4 := by
    rw [opKerQ_koszulDualOp]; have hsum := finrank_opKerQ_add_rowSpaceQ h; omega
  have hge5 : 5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) := by
    have hd := finrank_g3_eq_three_add_dual h hdimK; omega
  exact qutrit_dimK_five_g3_ge_seven_oneSing_period2 h hdimK (by omega)
    (Or.inl (leftSing3_of_bothSing3 (bothSing3_of_finrank_ge_five (koszulDualOp h) hdimR hge5)))

/-- **Flagship Theorem P2-B3 (Unconditional `g_3 ≥ 8` All-Bipartite Frustration-Freeness)**:
    Every general two-qutrit `rank = 4` (`dim K = 5`) interaction with `dim G_3(h) ≥ 8` is
    frustration-free on ALL 1D open chains, ALL even 1D periodic rings, ALL isotropic 2D open
    squares, and ALL even isotropic 2D periodic tori! -/
theorem qutrit_dimK_five_g3_ge_eight_bipartite_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : 8 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → Even L → IsFF2DPeriodicQ h h L) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := qutrit_dimK_five_g3_ge_eight_period2 h hdimK hg3
  have h1d := checkerboard_1d_ff hu hv huv hvu
  have h2d := checkerboard_2d_ff hu hv huv hvu huv hvu
  exact ⟨h1d.1, h1d.2, h2d.1, h2d.2⟩

end BranchOneSingAndG3GeEight

end PU2
