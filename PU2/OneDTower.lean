module

public import PU2.QuditBasic
public import PU2.QuadAlg
public import PU2.SuperQuadraticAnd2D

@[expose] public section


/-!
# PU2.OneDTower: Non-Elementary Tetration Tower `tower(Ω(log d))` in 1D Quantum Open Chains & Quadratic Algebras

This module breaks the single-exponential `2^{Ω(d)}` barrier (`PU2.SuperQuadraticAnd2D`) in **1D
quantum open chains** (`IsFF1DOpenQ`) and **finite-dimensional graded quadratic algebras over `ℂ`**
(`QuadAlg`), proving true **non-elementary tetration `tower(Ω(log d))`** (beating double-exponential
`2^{2^{Ω(d)}}`, triple-exponential, and EVERY fixed-height iterated exponential `exp_t(Ω_t(d))`)!

## Proof Architecture (Zero `sorry`, Zero `native_decide`, Zero Custom Axioms)
1. **Part 1 — Universal Mask-Decoupling Tensor Lift (`maskLiftOp`)**:
   - Given ANY 2-local PSD Hamiltonian `hInner : TwoQuditOp d` and ANY constant-size wall-mask-preserving
     2-local binomial Hamiltonian `zipOp` on `ZipSym = ZipWall ⊕ ZipCtrl`, `maskLiftOp hInner` is a
     2-local PSD Hamiltonian on `30 + 276 * d ≤ 306 * d` states whose ground states factor completely
     across fixed wall-masks `M : Fin L → Bool`:
     * **Lower bound** (`isFF1DOpenQ_maskLiftOp_of_periodicMask`): if `hInner` is FF at `w` and `zipOp`
       has a nonzero ground state on the periodic width-`w` wall-mask of length `L`, then
       `maskLiftOp hInner` is FF at `L`.
     * **Upper bound** (`not_isFF1DOpenQ_maskLiftOp`): if `hInner` is frustrated at `M_in` and `zipOp`
       has no nonzero ground state on any length-`L` wall-mask avoiding `M_in` consecutive body cells,
       then `maskLiftOp hInner` is frustrated at `L`.
2. **Part 2 — Constant-Size 306-State Outer-Flagged 2-Local Boustrophedon Zipper (`zipOp`)**:
   - `ZipWall` (`30` states) and `ZipCtrl` (`276` states), allowed-bigram predicate `zipAllowed`, and
     single-valued reversible 2-local rewrite function `zipFwd` implementing a boustrophedon palindromic
     binary counter (`C_0 #_R rev(C_1) #_L C_1 #_R rev(C_2) #_L ...`) checking equal segment lengths,
     exact binary increment (`#_R`) / equality (`#_L`), and forbidding overflow!
3. **Part 3 — Exact Multi-Wall Clock Ground State (`isFF1DOpenQ_zipOp_counterMask`)**:
   - Closed-form single-wall trajectory indexed by `ZipClock w`, lifting to an exact non-overlapping
     multi-wall clock ground state on the width-`w` counter mask of length
     `L_FF(w) = (2 * 2^w - 1) * (w + 1) - 1 ≥ 2^w` for EVERY `w ≥ 1`!
4. **Part 4 — Deterministic Interior Potential Collapse & Frustration Upper Bound (`not_isFF1DOpenQ_zipOp_of_boundedRuns`)**:
   - Lexicographic interior potential `interiorPotential` proving every interior active wall collapses
     deterministically to resting `W_rest` (or hits a forbidden pair), leaving pure-`U` interior segments;
     forward zipper execution then enforces equal segment lengths, alternation `#_R / #_L`, binary
     increment without overflow, and frustration for `L ≥ (2 * 2^wmax + 5) * (wmax + 1)`!
5. **Part 5 — Inductive 1D Tetration Tower & Flagship Theorems**:
   - `qudit_1d_open_iterated_exp_lower`: For EVERY fixed tower height `t`, base `k ≥ 2`, and
     `d ≥ 306 ^ t * k`, exact finite 1D open cutoff `M > towerFrom t k`.
   - `qudit_1d_open_double_exp_lower`: Explicit double-exponential `2^{2^{Ω(d)}}` lower bound.
   - `qudit_1d_open_tower_lower`: For EVERY `t` and EVERY `d ≥ 306 ^ t * 2`, exact finite 1D open
     cutoff `M > tower (t + 1)` (true non-elementary tetration `tower(Ω(log d))`!).
   - `quadAlg_nilpotency_tower_lower`: Exact graded quadratic algebra nilpotency index `M > tower (t + 1)`.
   - `qudit_2d_open_tower_lower_from_1d`: Immediate 2D open corollary (`hV = 0`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 0: General PSD Sum, Padding, and Helper Lemmas -/

private lemma star_pi_single_dot_ot {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (v : α → ℂ) : star (Pi.single a (1 : ℂ)) ⬝ᵥ v = v a := by
  simp only [dotProduct, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma mem_opKerQ_add_iff {d : ℕ} {A B : TwoQuditOp d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : TwoQudit d) :
    v ∈ opKerQ (A + B) ↔ v ∈ opKerQ A ∧ v ∈ opKerQ B := by
  change (A + B) *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ B *ᵥ v = 0
  rw [← (hA.add hB).dotProduct_mulVec_zero_iff, ← hA.dotProduct_mulVec_zero_iff,
    ← hB.dotProduct_mulVec_zero_iff]
  have h1 := hA.dotProduct_mulVec_nonneg v
  have h2 := hB.dotProduct_mulVec_nonneg v
  rw [Complex.le_def] at h1 h2
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  constructor
  · intro hsum
    rw [Matrix.add_mulVec, dotProduct_add] at hsum
    have hre := congr_arg Complex.re hsum
    simp only [Complex.add_re, Complex.zero_re] at hre
    have ha_re : (star v ⬝ᵥ (A *ᵥ v)).re = 0 := by linarith [h1.1, h2.1]
    have hb_re : (star v ⬝ᵥ (B *ᵥ v)).re = 0 := by linarith [h1.1, h2.1]
    exact ⟨Complex.ext ha_re h1.2.symm, Complex.ext hb_re h2.2.symm⟩
  · rintro ⟨ha, hb⟩
    rw [Matrix.add_mulVec, dotProduct_add, ha, hb, add_zero]

private lemma posSemidef_sum_rankOne {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → TwoQudit d) : (∑ k : ι, rankOneOpQ (f k)).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset ι), (∑ k ∈ s, rankOneOpQ (f k)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (f a)).add ih
  exact hgen Finset.univ

private lemma mem_opKerQ_sum_rankOne_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → TwoQudit d) (v : TwoQudit d) :
    v ∈ opKerQ (∑ k : ι, rankOneOpQ (f k)) ↔ ∀ k : ι, star (f k) ⬝ᵥ v = 0 := by
  classical
  have hpsd := posSemidef_sum_rankOne f
  change (∑ k : ι, rankOneOpQ (f k)) *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexp : star v ⬝ᵥ ((∑ k : ι, rankOneOpQ (f k)) *ᵥ v) =
      ∑ k : ι, star (star (f k) ⬝ᵥ v) * (star (f k) ⬝ᵥ v) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => dotProduct_rankOneOpQ (f k) v
  rw [hexp]
  constructor
  · intro hsum k
    have hnn : ∀ j : ι, 0 ≤ (star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re := by
      intro j
      have := Complex.mul_conj (star (f j) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re
      rw [this]; exact Complex.normSq_nonneg _
    have hre0 : ∑ j : ι, (star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ j : ι, star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re =
          ∑ j : ι, (star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [h2, Complex.zero_re] at h1; exact h1
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hre0 k (Finset.mem_univ k)
    have hmul : starRingEnd ℂ (star (f k) ⬝ᵥ v) * (star (f k) ⬝ᵥ v) =
        (Complex.normSq (star (f k) ⬝ᵥ v) : ℂ) := by rw [mul_comm]; exact Complex.mul_conj _
    change (starRingEnd ℂ (star (f k) ⬝ᵥ v) * (star (f k) ⬝ᵥ v)).re = 0 at hk0
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_zero] at hk0
    exact hk0
  · intro hall
    refine Finset.sum_eq_zero fun k _ => by simp [hall k]

/-- Partial isometry embedding `Fin d₁ × Fin d₁` into `Fin d₂ × Fin d₂` (`d₁ ≤ d₂`). -/
def padIso {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    Matrix (Fin d₂ × Fin d₂) (Fin d₁ × Fin d₁) ℂ :=
  Matrix.of fun p q => if p = (Fin.castLE hle q.1, Fin.castLE hle q.2) then 1 else 0

/-- General PSD padding of any two-qudit interaction `h : TwoQuditOp d₁` to `d₂ ≥ d₁`,
    penalizing all pairs with an index `≥ d₁`. -/
def padTwoQuditOp {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : TwoQuditOp d₁) : TwoQuditOp d₂ :=
  padIso hle * h * (padIso hle)ᴴ +
    Matrix.diagonal fun p : Fin d₂ × Fin d₂ =>
      if p.1.val < d₁ ∧ p.2.val < d₁ then (0 : ℂ) else 1

lemma posSemidef_padTwoQuditOp {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {h : TwoQuditOp d₁}
    (hh : h.PosSemidef) : (padTwoQuditOp hle h).PosSemidef := by
  refine (hh.mul_mul_conjTranspose_same (padIso hle)).add ?_
  apply Matrix.PosSemidef.diagonal
  intro p
  dsimp only [Pi.zero_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

lemma mem_opKerQ_padTwoQuditOp_iff {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {h : TwoQuditOp d₁}
    (hh : h.PosSemidef) (v : TwoQudit d₂) :
    v ∈ opKerQ (padTwoQuditOp hle h) ↔
      (fun q : Fin d₁ × Fin d₁ => v (Fin.castLE hle q.1, Fin.castLE hle q.2)) ∈ opKerQ h ∧
      (∀ p : Fin d₂ × Fin d₂, ¬ (p.1.val < d₁ ∧ p.2.val < d₁) → v p = 0) := by
  have hdiag : (Matrix.diagonal fun p : Fin d₂ × Fin d₂ =>
      if p.1.val < d₁ ∧ p.2.val < d₁ then (0 : ℂ) else 1).PosSemidef := by
    apply Matrix.PosSemidef.diagonal; intro p; dsimp only [Pi.zero_apply]
    split_ifs; exact le_rfl; exact zero_le_one
  rw [padTwoQuditOp, mem_opKerQ_add_iff (hh.mul_mul_conjTranspose_same _) hdiag]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · change (padIso hle * h * (padIso hle)ᴴ) *ᵥ v = 0 at h1
      rw [← (hh.mul_mul_conjTranspose_same (padIso hle)).dotProduct_mulVec_zero_iff] at h1
      change h *ᵥ (fun q => v (Fin.castLE hle q.1, Fin.castLE hle q.2)) = 0
      rw [← hh.dotProduct_mulVec_zero_iff]
      have hPv : (padIso hle)ᴴ *ᵥ v = fun q => v (Fin.castLE hle q.1, Fin.castLE hle q.2) := by
        ext q
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, padIso, Matrix.of_apply]
        rw [Finset.sum_eq_single (Fin.castLE hle q.1, Fin.castLE hle q.2)]
        · simp
        · intro p _ hp; simp [hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have heq : star v ⬝ᵥ ((padIso hle * h * (padIso hle)ᴴ) *ᵥ v) =
          star ((padIso hle)ᴴ *ᵥ v) ⬝ᵥ (h *ᵥ ((padIso hle)ᴴ *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
        simp only [dotProduct, Matrix.mulVec, padIso, Matrix.of_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (Fin.castLE hle q.1, Fin.castLE hle q.2)]
        · simp
        · intro p _ hp; simp [hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [heq, hPv] at h1
      exact h1
    · intro p hp
      change Matrix.diagonal _ *ᵥ v = 0 at h2
      have h2p := congr_fun h2 p
      simpa [Matrix.mulVec_diagonal, hp] using h2p
  · rintro ⟨h1, h2⟩
    constructor
    · change (padIso hle * h * (padIso hle)ᴴ) *ᵥ v = 0
      change h *ᵥ _ = 0 at h1
      have hPv : (padIso hle)ᴴ *ᵥ v = fun q => v (Fin.castLE hle q.1, Fin.castLE hle q.2) := by
        ext q
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, padIso, Matrix.of_apply]
        rw [Finset.sum_eq_single (Fin.castLE hle q.1, Fin.castLE hle q.2)]
        · simp
        · intro p _ hp; simp [hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
      change padIso hle *ᵥ (h *ᵥ _) = 0
      rw [h1, Matrix.mulVec_zero]
    · change Matrix.diagonal _ *ᵥ v = 0
      ext p
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      split_ifs with hp
      · simp
      · simp [h2 p hp]

/-- Padding preserves 1D open frustration-freeness for all `L ≥ 2`. -/
theorem isFF1DOpenQ_padTwoQuditOp_iff {d₁ d₂ L : ℕ} (hle : d₁ ≤ d₂) {h : TwoQuditOp d₁}
    (hh : h.PosSemidef) (hL : 2 ≤ L) :
    IsFF1DOpenQ (padTwoQuditOp hle h) L ↔ IsFF1DOpenQ h L := by
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hkill : ∀ s : Fin L → Fin d₂, (∃ i : Fin L, ¬ (s i).val < d₁) → ψ s = 0 := by
      intro s ⟨i, hi_out⟩
      by_cases hi : i.val + 1 < L
      · have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hker := ((applyTwoSiteQ_eq_zero_iff (padTwoQuditOp hle h) hne ψ).mp (hsat i hi)) s
        rw [mem_opKerQ_padTwoQuditOp_iff hle hh] at hker
        have h0 := hker.2 (s i, s ⟨i.val + 1, hi⟩) (fun ⟨h1, _⟩ => hi_out h1)
        simpa [sliceQ, setTwoQ_self] using h0
      · let i0 : Fin L := ⟨i.val - 1, by omega⟩
        have hi0 : i0.val + 1 < L := by dsimp [i0]; omega
        have heq_i : (⟨i0.val + 1, hi0⟩ : Fin L) = i := Fin.ext (by dsimp [i0]; omega)
        have hne : i0 ≠ ⟨i0.val + 1, hi0⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hker := ((applyTwoSiteQ_eq_zero_iff (padTwoQuditOp hle h) hne ψ).mp (hsat i0 hi0)) s
        rw [mem_opKerQ_padTwoQuditOp_iff hle hh] at hker
        have h0 := hker.2 (s i0, s ⟨i0.val + 1, hi0⟩) (fun ⟨_, h2⟩ => hi_out (by rwa [heq_i] at h2))
        simpa [sliceQ, setTwoQ_self] using h0
    let φ : QState d₁ (Fin L) := fun s => ψ (fun j => Fin.castLE hle (s j))
    have hφ : φ ≠ 0 := by
      intro h0; apply hψ; ext s
      by_cases hall : ∀ j : Fin L, (s j).val < d₁
      · simpa [φ] using congr_fun h0 (fun j => ⟨(s j).val, hall j⟩)
      · push Not at hall; rcases hall with ⟨j, hj⟩; exact hkill s ⟨j, by omega⟩
    refine ⟨φ, hφ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    have hker := ((applyTwoSiteQ_eq_zero_iff (padTwoQuditOp hle h) hne ψ).mp (hsat i hi))
      (fun j => Fin.castLE hle (t j))
    rw [mem_opKerQ_padTwoQuditOp_iff hle hh] at hker
    have hslice : sliceQ φ i ⟨i.val + 1, hi⟩ t =
        (fun q : Fin d₁ × Fin d₁ => sliceQ ψ i ⟨i.val + 1, hi⟩
          (fun j => Fin.castLE hle (t j)) (Fin.castLE hle q.1, Fin.castLE hle q.2)) := by
      ext ⟨q1, q2⟩; simp only [sliceQ, φ]; congr 1; ext j; simp only [setTwoQ]; split_ifs <;> rfl
    rw [hslice]; exact hker.1
  · rintro ⟨φ, hφ, hsat⟩
    let ψ : QState d₂ (Fin L) := fun s =>
      if hall : ∀ j : Fin L, (s j).val < d₁ then φ (fun j => ⟨(s j).val, hall j⟩) else 0
    have hψ : ψ ≠ 0 := by
      intro h0; apply hφ; ext s
      have hall : ∀ j : Fin L, (Fin.castLE hle (s j)).val < d₁ := fun j => (s j).isLt
      simpa [ψ, hall] using congr_fun h0 (fun j => Fin.castLE hle (s j))
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (padTwoQuditOp hle h) hne]
    intro t
    rw [mem_opKerQ_padTwoQuditOp_iff hle hh]
    constructor
    · by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → (t j).val < d₁
      · by_cases hd1 : d₁ = 0
        · subst hd1
          show h *ᵥ (fun q : Fin 0 × Fin 0 => sliceQ ψ i ⟨i.val + 1, hi⟩ t (Fin.castLE hle q.1, Fin.castLE hle q.2)) = 0
          ext ⟨a, _⟩; exact Fin.elim0 a
        · let t' : Fin L → Fin d₁ := fun j =>
            if hj : (t j).val < d₁ then ⟨(t j).val, hj⟩ else ⟨0, Nat.pos_of_ne_zero hd1⟩
          have hker := ((applyTwoSiteQ_eq_zero_iff h hne φ).mp (hsat i hi)) t'
          have hslice : (fun q : Fin d₁ × Fin d₁ =>
              sliceQ ψ i ⟨i.val + 1, hi⟩ t (Fin.castLE hle q.1, Fin.castLE hle q.2)) =
              sliceQ φ i ⟨i.val + 1, hi⟩ t' := by
            ext ⟨q1, q2⟩
            have hall : ∀ j : Fin L,
                (setTwoQ t i ⟨i.val + 1, hi⟩ (Fin.castLE hle q1) (Fin.castLE hle q2) j).val < d₁ := by
              intro j; simp only [setTwoQ]; split_ifs with h1 h2
              · exact q1.isLt
              · exact q2.isLt
              · exact hrest j h1 h2
            simp only [sliceQ, ψ, hall, implies_true, ↓reduceDIte]
            congr 1; ext j; simp only [setTwoQ, t']
            split_ifs with h1 h2 h3
            · rfl
            · rfl
            · rfl
            · exact absurd (hrest j h1 h2) h3
          rw [hslice]; exact hker
      · push Not at hrest
        rcases hrest with ⟨j0, hj1, hj2, hj_out⟩
        have hzero : (fun q : Fin d₁ × Fin d₁ =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (Fin.castLE hle q.1, Fin.castLE hle q.2)) = 0 := by
          ext ⟨q1, q2⟩
          have hnot : ¬ ∀ j : Fin L,
              (setTwoQ t i ⟨i.val + 1, hi⟩ (Fin.castLE hle q1) (Fin.castLE hle q2) j).val < d₁ := by
            intro hall; have := hall j0; simp [setTwoQ, hj1, hj2] at this; omega
          simp [sliceQ, ψ, hnot]
        rw [hzero]; exact (opKerQ h).zero_mem
    · intro ⟨a, b⟩ hab
      have hnot : ¬ ∀ j : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b j).val < d₁ := by
        intro hall
        have h1 := hall i; rw [setTwoQ_first] at h1
        have h2 := hall ⟨i.val + 1, hi⟩; rw [setTwoQ_second _ hne] at h2
        exact hab ⟨h1, h2⟩
      simp [sliceQ, ψ, hnot]


/-! ### Part 1: Constant-Size 306-State Outer-Flagged 2-Local Boustrophedon Zipper -/

/-- Wall type: `R` (true: increment, `c0 = true`, left parity `E = false`, right parity `O = true`)
    or `L` (false: equality, `c0 = false`, left parity `O = true`, right parity `E = false`). -/
abbrev WallType := Bool

/-- Segment parity: `false` = Even (`E`, between `#_L` and `#_R`),
    `true` = Odd (`O`, between `#_R` and `#_L`). -/
abbrev SegPar := Bool

def leftPar (τ : WallType) : SegPar := !τ
def rightPar (τ : WallType) : SegPar := τ
def c0Wall (τ : WallType) : Bool := τ
def c0Par (p : SegPar) : Bool := !p

/-- Constant-size wall states (`30` states total: `15` per wall type `τ ∈ {R, L}`). -/
inductive ZipWall where
  | rest (τ : WallType)
  | gt (τ : WallType) (hasR : Bool)
  | toR (τ : WallType) (hasR bL c : Bool)
  | lt (τ : WallType)
  | toL (τ : WallType) (cc : Bool)
  | endW (τ : WallType)
  deriving DecidableEq

/-- Constant-size body control states (`276` states total: `138` per segment parity `p ∈ {E, O}`).
    Note: `klGt` always has `o = false` (head is strictly to its left), and `krLt` always has
    `o = false` (head is strictly to its right). -/
inductive ZipCtrl where
  | uCell (p u : Bool)
  | klLt (p f o u : Bool)
  | klGt (p f u : Bool)
  | hlToL (p f o u cc : Bool)
  | hlToR (p f o u bL c : Bool)
  | hlEnd (p f o u : Bool)
  | krLt (p v cin : Bool)
  | krGt (p o v cin : Bool)
  | hrToR (p o v cin bL c : Bool)
  | hrToL (p o v cin cc : Bool)
  | hrEnd (p o v cin : Bool)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype ZipWall` and `card ZipWall = 30`. -/
def zipWallEquiv : ZipWall ≃
    Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool × Bool) ⊕ Bool ⊕ (Bool × Bool) ⊕ Bool where
  toFun
    | .rest τ => Sum.inl τ
    | .gt τ hr => Sum.inr (Sum.inl (τ, hr))
    | .toR τ hr bL c => Sum.inr (Sum.inr (Sum.inl (τ, hr, bL, c)))
    | .lt τ => Sum.inr (Sum.inr (Sum.inr (Sum.inl τ)))
    | .toL τ cc => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, cc)))))
    | .endW τ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr τ))))
  invFun
    | Sum.inl τ => .rest τ
    | Sum.inr (Sum.inl (τ, hr)) => .gt τ hr
    | Sum.inr (Sum.inr (Sum.inl (τ, hr, bL, c))) => .toR τ hr bL c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl τ))) => .lt τ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, cc))))) => .toL τ cc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr τ)))) => .endW τ
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with τ | ⟨τ, hr⟩ | ⟨τ, hr, bL, c⟩ | τ | ⟨τ, cc⟩ | τ <;> rfl

instance : Fintype ZipWall := Fintype.ofEquiv _ zipWallEquiv.symm

lemma card_zipWall : Fintype.card ZipWall = 30 := by
  rw [Fintype.card_congr zipWallEquiv]
  simp

/-- Explicit equivalence witnessing `Fintype ZipCtrl` and `card ZipCtrl = 276`. -/
def zipCtrlEquiv : ZipCtrl ≃
    (Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool) where
  toFun
    | .uCell p u => Sum.inl (p, u)
    | .klLt p f o u => Sum.inr (Sum.inl (p, f, o, u))
    | .klGt p f u => Sum.inr (Sum.inr (Sum.inl (p, f, u)))
    | .hlToL p f o u cc => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, f, o, u, cc))))
    | .hlToR p f o u bL c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, f, o, u, bL, c)))))
    | .hlEnd p f o u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, f, o, u))))))
    | .krLt p v cin => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, v, cin)))))))
    | .krGt p o v cin => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, o, v, cin))))))))
    | .hrToR p o v cin bL c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, o, v, cin, bL, c)))))))))
    | .hrToL p o v cin cc => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, o, v, cin, cc))))))))))
    | .hrEnd p o v cin => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, o, v, cin))))))))))
  invFun
    | Sum.inl (p, u) => .uCell p u
    | Sum.inr (Sum.inl (p, f, o, u)) => .klLt p f o u
    | Sum.inr (Sum.inr (Sum.inl (p, f, u))) => .klGt p f u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, f, o, u, cc)))) => .hlToL p f o u cc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, f, o, u, bL, c))))) => .hlToR p f o u bL c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, f, o, u)))))) => .hlEnd p f o u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, v, cin))))))) => .krLt p v cin
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, o, v, cin)))))))) => .krGt p o v cin
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, o, v, cin, bL, c))))))))) => .hrToR p o v cin bL c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, o, v, cin, cc)))))))))) => .hrToL p o v cin cc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, o, v, cin)))))))))) => .hrEnd p o v cin
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
      ⟨_, _, _, _⟩ <;> rfl

instance : Fintype ZipCtrl := Fintype.ofEquiv _ zipCtrlEquiv.symm

lemma card_zipCtrl : Fintype.card ZipCtrl = 276 := by
  rw [Fintype.card_congr zipCtrlEquiv]
  simp

/-- Combined zipper alphabet (`30 + 276 = 306` states). -/
abbrev ZipSym := ZipWall ⊕ ZipCtrl

@[simp] def ZipWall.tau : ZipWall → WallType
  | .rest τ => τ
  | .gt τ _ => τ
  | .toR τ _ _ _ => τ
  | .lt τ => τ
  | .toL τ _ => τ
  | .endW τ => τ

@[simp] def ZipCtrl.par : ZipCtrl → SegPar
  | .uCell p _ => p
  | .klLt p _ _ _ => p
  | .klGt p _ _ => p
  | .hlToL p _ _ _ _ => p
  | .hlToR p _ _ _ _ _ => p
  | .hlEnd p _ _ _ => p
  | .krLt p _ _ => p
  | .krGt p _ _ _ => p
  | .hrToR p _ _ _ _ _ => p
  | .hrToL p _ _ _ _ => p
  | .hrEnd p _ _ _ => p

@[simp] def ZipCtrl.isKL : ZipCtrl → Bool
  | .klLt _ _ _ _ => true
  | .klGt _ _ _ => true
  | .hlToL _ _ _ _ _ => true
  | .hlToR _ _ _ _ _ _ => true
  | .hlEnd _ _ _ _ => true
  | _ => false

@[simp] def ZipCtrl.isKR : ZipCtrl → Bool
  | .krLt _ _ _ => true
  | .krGt _ _ _ _ => true
  | .hrToR _ _ _ _ _ _ => true
  | .hrToL _ _ _ _ _ => true
  | .hrEnd _ _ _ _ => true
  | _ => false

def ZipCtrl.isLOuterOk (afterWall : Bool) : ZipCtrl → Bool
  | .klLt _ _ o _ => o
  | .hlToL _ _ o _ cc => o && (!afterWall || !cc)
  | .hlToR p f o u bL c => o && (bL == u) && (!f || (c == c0Par p))
  | .hlEnd _ _ o _ => o && afterWall
  | _ => false

def ZipCtrl.isROuterOk (beforeWall : Bool) : ZipCtrl → Bool
  | .krGt _ o _ _ => o
  | .hrToR _ o _ _ _ _ => o && !beforeWall
  | .hrToL _ o v cin cc => o && (cc == (!v && cin))
  | .hrEnd _ o _ _ => o && beforeWall
  | _ => false

/-- Allowed nearest-neighbour bigrams of the 306-state 1D zipper Hamiltonian. -/
def zipAllowed : ZipSym → ZipSym → Bool
  | Sum.inl _, Sum.inl _ => false  -- No adjacent walls!
  | Sum.inr a, Sum.inl b =>
    if a.par != leftPar b.tau then false
    else match b with
    | .rest _ =>
      match a with
      | .uCell _ _ => true
      | _ => a.isROuterOk true
    | .gt _ false =>
      match a with
      | .hlToR _ true true _ _ _ => true
      | _ => false
    | .gt _ true =>
      match a with
      | .klGt _ true _ => true
      | .hlToR _ true false _ _ _ => true
      | .hlToL _ true _ _ _ => true
      | .hlEnd _ true _ _ => true
      | _ => false
    | .toR _ false _ _ =>
      match a with
      | .klLt _ true true _ => true
      | _ => false
    | .toR _ true _ _ =>
      match a with
      | .klLt _ true false _ => true
      | _ => false
    | .lt _ | .toL _ _ | .endW _ =>
      match a with
      | .klLt _ true _ _ => true
      | _ => false
  | Sum.inl a, Sum.inr b =>
    if b.par != rightPar a.tau then false
    else match a with
    | .rest _ =>
      match b with
      | .uCell _ _ => true
      | _ => b.isLOuterOk true
    | .gt _ true =>
      match b with
      | .krGt _ _ _ _ => true
      | _ => false
    | .gt _ false =>
      match b with
      | .uCell _ _ => true
      | _ => b.isLOuterOk true
    | .toR _ true _ _ =>
      match b with
      | .krGt _ _ _ _ => true
      | _ => false
    | .toR _ false bL c =>
      match b with
      | .uCell _ v => v == xor bL c
      | _ => b.isLOuterOk true
    | .lt _ =>
      match b with
      | .krLt _ _ _ | .hrToR _ _ _ _ _ _ | .hrToL _ _ _ _ _ | .hrEnd _ _ _ _ => true
      | _ => false
    | .toL _ _ | .endW _ =>
      match b with
      | .krGt _ _ _ _ => true
      | _ => false
  | Sum.inr a, Sum.inr b =>
    if a.par != b.par then false
    else match a with
    | .uCell _ _ =>
      match b with
      | .uCell _ _ => true
      | _ => b.isLOuterOk false
    | .klLt _ true _ _ | .klGt _ true _ | .hlToL _ true _ _ _
    | .hlToR _ true _ _ _ _ | .hlEnd _ true _ _ => false
    | .klLt _ false _ _ =>
      match b with
      | .klLt _ _ false _ | .hlToL _ _ false _ _ | .hlToR _ _ false _ _ _
      | .hlEnd _ _ false _ => true
      | _ => false
    | .hlToL _ false _ _ _ | .hlToR _ false _ _ _ _ | .hlEnd _ false _ _ =>
      match b with
      | .klGt _ _ _ => true
      | _ => false
    | .klGt _ false _ =>
      match b with
      | .klGt _ _ _ => true
      | _ => false
    | .krLt _ _ _ =>
      match b with
      | .krLt _ _ _ | .hrToR _ _ _ _ _ _ | .hrToL _ _ _ _ _ | .hrEnd _ _ _ _ => true
      | _ => false
    | .hrToR _ false _ _ _ _ | .hrToL _ false _ _ _ | .hrEnd _ false _ _ =>
      match b with
      | .krGt _ _ _ _ => true
      | _ => false
    | .krGt _ false _ _ =>
      match b with
      | .krGt _ _ _ _ => true
      | _ => false
    | .hrToR _ true _ _ bL c =>
      match b with
      | .uCell _ v => v == xor bL c
      | _ => b.isLOuterOk false
    | .krGt _ true _ _ =>
      match b with
      | .uCell _ _ => true
      | _ => b.isLOuterOk false
    | .hrToL _ true v cin cc =>
      if cc != (!v && cin) then false
      else match b with
      | .uCell _ _ => true
      | _ => b.isLOuterOk false
    | .hrEnd _ true _ _ => false

/-- Single-valued forward 2-local reversible rewrite rules (`964` binomial pairs),
    100% wall-mask-preserving! -/
def zipFwd : ZipSym × ZipSym → Option (ZipSym × ZipSym)
  -- 1. R_wake: U W_rest -> HL_toR(f=1,o=1,u,u,c0) W_gt(hasR=0)
  | (Sum.inr (.uCell pL u), Sum.inl (.rest τ)) =>
    if pL == leftPar τ then
      some (Sum.inr (.hlToR pL true true u u (c0Wall τ)), Sum.inl (.gt τ false))
    else none
  -- 3. R_L_enterW (hasR=0 -> o=1; hasR=1 -> o=0)
  | (Sum.inr (.hlToR pL true o u bL c), Sum.inl (.gt τ hr)) =>
    if pL == leftPar τ && o == !hr then
      some (Sum.inr (.klLt pL true o u), Sum.inl (.toR τ hr bL c))
    else none
  -- 4. R_W_enterR_new (hasR=0 -> o_R=1)
  | (Sum.inl (.toR τ false bL c), Sum.inr (.uCell pR v)) =>
    if pR == rightPar τ && v == xor bL c then
      some (Sum.inl (.lt τ), Sum.inr (.hrToL pR true v c (bL && c)))
    else none
  -- 5. R_W_enterR_old (hasR=1)
  | (Sum.inl (.toR τ true bL c), Sum.inr (.krGt pR oR v cin)) =>
    if pR == rightPar τ then
      some (Sum.inl (.lt τ), Sum.inr (.hrToR pR oR v cin bL c))
    else none
  -- 9. R_R_enterW
  | (Sum.inl (.lt τ), Sum.inr (.hrToL pR oR v cin cc)) =>
    if pR == rightPar τ then
      some (Sum.inl (.toL τ cc), Sum.inr (.krGt pR oR v cin))
    else none
  -- 10. R_W_enterL
  | (Sum.inr (.klLt pL true oL u), Sum.inl (.toL τ cc)) =>
    if pL == leftPar τ then
      some (Sum.inr (.hlToL pL true oL u cc), Sum.inl (.gt τ true))
    else none
  -- 13. R_end_start (for all W_any with b=0: rest, gt false, toR false)
  | (Sum.inl w@(.rest τ), Sum.inr (.hlToL pR f true u false))
  | (Sum.inl w@(.gt τ false), Sum.inr (.hlToL pR f true u false))
  | (Sum.inl w@(.toR τ false _ _), Sum.inr (.hlToL pR f true u false)) =>
    if pR == rightPar τ then
      some (Sum.inl w, Sum.inr (.hlEnd pR f true u))
    else none
  -- 14b. R_end_enterW
  | (Sum.inr (.hlEnd pL true oL u), Sum.inl (.gt τ true)) =>
    if pL == leftPar τ then
      some (Sum.inr (.klLt pL true oL u), Sum.inl (.endW τ))
    else none
  -- 14c. R_end_exitW
  | (Sum.inl (.endW τ), Sum.inr (.krGt pR oR v cin)) =>
    if pR == rightPar τ then
      some (Sum.inl (.lt τ), Sum.inr (.hrEnd pR oR v cin))
    else none
  -- 2. R_L_stepR
  | (Sum.inr (.hlToR p false o1 u bL c), Sum.inr (.klGt p' f2 u2)) =>
    if p == p' then
      some (Sum.inr (.klLt p false o1 u), Sum.inr (.hlToR p f2 false u2 bL c))
    else none
  -- 6. R_R_stepR
  | (Sum.inr (.hrToR p false v cin bL c), Sum.inr (.krGt p' o2 v2 cin2)) =>
    if p == p' then
      some (Sum.inr (.krLt p v cin), Sum.inr (.hrToR p o2 v2 cin2 bL c))
    else none
  -- 7. R_R_bounce
  | (Sum.inr (.hrToR p true v cin bL c), Sum.inr (.uCell p' v2)) =>
    if p == p' && v2 == xor bL c then
      some (Sum.inr (.krLt p v cin), Sum.inr (.hrToL p true v2 c (bL && c)))
    else none
  -- 8. R_R_stepL
  | (Sum.inr (.krLt p v cin), Sum.inr (.hrToL p' o2 v2 cin2 cc)) =>
    if p == p' then
      some (Sum.inr (.hrToL p false v cin cc), Sum.inr (.krGt p o2 v2 cin2))
    else none
  -- 11. R_L_stepL
  | (Sum.inr (.klLt p false o1 u), Sum.inr (.hlToL p' f2 false u2 cc)) =>
    if p == p' then
      some (Sum.inr (.hlToL p false o1 u cc), Sum.inr (.klGt p f2 u2))
    else none
  -- 12. R_L_bounce
  | (Sum.inr (.uCell p u), Sum.inr (.hlToL p' f2 true u2 cc)) =>
    if p == p' then
      some (Sum.inr (.hlToR p false true u u cc), Sum.inr (.klGt p f2 u2))
    else none
  -- 14a. R_end_stepL
  | (Sum.inr (.hlEnd p false o1 u), Sum.inr (.klGt p' f2 u2)) =>
    if p == p' then
      some (Sum.inr (.klLt p false o1 u), Sum.inr (.hlEnd p f2 false u2))
    else none
  -- 14d. R_end_stepR
  | (Sum.inr (.hrEnd p false v cin), Sum.inr (.krGt p' o2 v2 cin2)) =>
    if p == p' then
      some (Sum.inr (.krLt p v cin), Sum.inr (.hrEnd p o2 v2 cin2))
    else none
  | _ => none

lemma zipFwd_preserves_isLeft {a b c d : ZipSym} (h : zipFwd (a, b) = some (c, d)) :
    a.isLeft = c.isLeft ∧ b.isLeft = d.isLeft := by
  have hgen : ∀ p : ZipSym × ZipSym, zipFwd p = some (c, d) →
      p.1.isLeft = c.isLeft ∧ p.2.isLeft = d.isLeft := by
    intro p hp
    unfold zipFwd at hp
    split at hp <;> try split_ifs at hp
    all_goals cases hp
    all_goals exact ⟨rfl, rfl⟩
  exact hgen (a, b) h

/-! ### Part 2: Universal Mask-Decoupling Tensor Lift (`maskLiftOp`) -/

/-- Lifted symbol type: either a wall (`ZipWall`) or a body cell carrying an inner state `Fin d`
    together with a zipper control state (`ZipCtrl`). -/
abbrev LiftSym (d : ℕ) := ZipWall ⊕ (Fin d × ZipCtrl)

/-- Canonical dimension of the lifted system: `30 + 276 * d`. -/
abbrev liftDim (d : ℕ) : ℕ := 30 + 276 * d

/-- Equivalence `LiftSym d ≃ Fin (liftDim d)`. -/
noncomputable def liftSymEquiv (d : ℕ) : LiftSym d ≃ Fin (liftDim d) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_zipWall, card_zipCtrl,
      liftDim]
    ring)

/-- Project a lifted symbol onto `ZipSym` (forgetting the inner `Fin d` coordinate). -/
def liftProj {d : ℕ} : LiftSym d → ZipSym
  | Sum.inl w => Sum.inl w
  | Sum.inr (_, q) => Sum.inr q

/-- Update the `ZipSym` component of a lifted symbol while preserving its `Fin d` track (when
    wall-status matches). -/
def replaceZip {d : ℕ} (s : LiftSym d) (z : ZipSym) : LiftSym d :=
  match s, z with
  | Sum.inl _, Sum.inl w => Sum.inl w
  | Sum.inr (a, _), Sum.inr q => Sum.inr (a, q)
  | _, _ => s

lemma liftProj_replaceZip {d : ℕ} (s : LiftSym d) (z : ZipSym)
    (hmask : (liftProj s).isLeft = z.isLeft) : liftProj (replaceZip s z) = z := by
  cases s with
  | inl w =>
    cases z with
    | inl w' => rfl
    | inr q' => simp [liftProj] at hmask
  | inr aq =>
    cases z with
    | inl w' => simp [liftProj] at hmask
    | inr q' => rfl

lemma replaceZip_liftProj {d : ℕ} (s : LiftSym d) : replaceZip s (liftProj s) = s := by
  cases s with
  | inl w => rfl
  | inr aq => rfl

lemma replaceZip_replaceZip {d : ℕ} (s : LiftSym d) (z₁ z₂ : ZipSym)
    (h1 : (liftProj s).isLeft = z₁.isLeft) (h2 : z₁.isLeft = z₂.isLeft) :
    replaceZip (replaceZip s z₁) z₂ = replaceZip s z₂ := by
  cases s <;> cases z₁ <;> cases z₂ <;> simp [liftProj, replaceZip] at h1 h2 ⊢

/-- Partial isometry embedding `Fin d × Fin d` into body-body pairs with fixed controls `(q₁, q₂)`. -/
noncomputable def bodyPairIso (d : ℕ) (q₁ q₂ : ZipCtrl) :
    Matrix (Fin (liftDim d) × Fin (liftDim d)) (Fin d × Fin d) ℂ :=
  Matrix.of fun p a => by
    classical
    exact if p = (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂))) then 1 else 0

/-- Inner-track component of the Mask-Decoupling Tensor Lift (`H_inner ⊗ I_{Ctrl²}` on body pairs). -/
noncomputable def liftInnerOp {d : ℕ} (hInner : TwoQuditOp d) : TwoQuditOp (liftDim d) :=
  ∑ q : ZipCtrl × ZipCtrl, bodyPairIso d q.1 q.2 * hInner * (bodyPairIso d q.1 q.2)ᴴ

/-- Zipper-track forbidden-pair and binomial-rewrite relation vectors on `Fin (liftDim d)`. -/
noncomputable def liftZipForbRel (d : ℕ) (p : LiftSym d × LiftSym d) : TwoQudit (liftDim d) :=
  if zipAllowed (liftProj p.1) (liftProj p.2) = false then
    Pi.single (liftSymEquiv d p.1, liftSymEquiv d p.2) 1
  else 0

noncomputable def liftZipRewRel (d : ℕ) (p : LiftSym d × LiftSym d) : TwoQudit (liftDim d) :=
  match zipFwd (liftProj p.1, liftProj p.2) with
  | some (c, d') =>
    Pi.single (liftSymEquiv d p.1, liftSymEquiv d p.2) 1 -
      Pi.single (liftSymEquiv d (replaceZip p.1 c), liftSymEquiv d (replaceZip p.2 d')) 1
  | none => 0

/-- Zipper-track component of the Mask-Decoupling Tensor Lift. -/
noncomputable def liftZipOp (d : ℕ) : TwoQuditOp (liftDim d) :=
  (∑ p : LiftSym d × LiftSym d, rankOneOpQ (liftZipForbRel d p)) +
  (∑ p : LiftSym d × LiftSym d, rankOneOpQ (liftZipRewRel d p))

/-- **Universal Mask-Decoupling Tensor Lift**: combines `hInner` (on Track 1 of body-body pairs)
    with the constant-size 306-state 1D Zipper (on Track 2, wall-mask-preserving). -/
noncomputable def maskLiftOp {d : ℕ} (hInner : TwoQuditOp d) : TwoQuditOp (liftDim d) :=
  liftInnerOp hInner + liftZipOp d

lemma posSemidef_liftInnerOp {d : ℕ} {hInner : TwoQuditOp d} (hh : hInner.PosSemidef) :
    (liftInnerOp hInner).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (ZipCtrl × ZipCtrl)),
      (∑ q ∈ s, bodyPairIso d q.1 q.2 * hInner * (bodyPairIso d q.1 q.2)ᴴ).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp (liftDim d)).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hh.mul_mul_conjTranspose_same (bodyPairIso d a.1 a.2)).add ih
  exact hgen Finset.univ

lemma posSemidef_liftZipOp (d : ℕ) : (liftZipOp d).PosSemidef :=
  (posSemidef_sum_rankOne _).add (posSemidef_sum_rankOne _)

theorem posSemidef_maskLiftOp {d : ℕ} {hInner : TwoQuditOp d} (hh : hInner.PosSemidef) :
    (maskLiftOp hInner).PosSemidef :=
  (posSemidef_liftInnerOp hh).add (posSemidef_liftZipOp d)

private lemma sum_posSemidef_quad_eq_zero_iff {α : Type*} [Fintype α] {d : ℕ}
    {hInner : TwoQuditOp d} (hh : hInner.PosSemidef) (f : α → TwoQudit d) :
    (∑ a : α, star (f a) ⬝ᵥ (hInner *ᵥ f a) = 0) ↔ ∀ a : α, f a ∈ opKerQ hInner := by
  have hnn : ∀ a : α, 0 ≤ (star (f a) ⬝ᵥ (hInner *ᵥ f a)).re ∧
      (star (f a) ⬝ᵥ (hInner *ᵥ f a)).im = 0 := by
    intro a
    have h := hh.dotProduct_mulVec_nonneg (f a)
    rw [Complex.le_def] at h
    simp only [Complex.zero_re, Complex.zero_im] at h
    exact ⟨h.1, h.2.symm⟩
  constructor
  · intro hsum a
    have hre0 : ∑ x : α, (star (f x) ⬝ᵥ (hInner *ᵥ f x)).re = 0 := by
      have h1 : Complex.reAddGroupHom (∑ x : α, star (f x) ⬝ᵥ (hInner *ᵥ f x)) = 0 := by
        rw [hsum, map_zero]
      rwa [map_sum] at h1
    have hare := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => (hnn x).1)).mp hre0 a (Finset.mem_univ a)
    have ha0 : star (f a) ⬝ᵥ (hInner *ᵥ f a) = 0 :=
      Complex.ext (by simpa using hare) (by simpa using (hnn a).2)
    exact hh.dotProduct_mulVec_zero_iff.mp ha0
  · intro hall
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : hInner *ᵥ f a = 0 := hall a
    rw [h0, dotProduct_zero]

lemma mem_opKerQ_liftInnerOp_iff {d : ℕ} {hInner : TwoQuditOp d} (hh : hInner.PosSemidef)
    (v : TwoQudit (liftDim d)) :
    v ∈ opKerQ (liftInnerOp hInner) ↔
      ∀ q₁ q₂ : ZipCtrl,
        (fun a : Fin d × Fin d =>
          v (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))) ∈ opKerQ hInner := by
  classical
  have hpsd := posSemidef_liftInnerOp hh
  change liftInnerOp hInner *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hterm : ∀ q : ZipCtrl × ZipCtrl,
      star v ⬝ᵥ ((bodyPairIso d q.1 q.2 * hInner * (bodyPairIso d q.1 q.2)ᴴ) *ᵥ v) =
        star (fun a : Fin d × Fin d =>
          v (liftSymEquiv d (Sum.inr (a.1, q.1)), liftSymEquiv d (Sum.inr (a.2, q.2)))) ⬝ᵥ
          (hInner *ᵥ (fun a : Fin d × Fin d =>
            v (liftSymEquiv d (Sum.inr (a.1, q.1)), liftSymEquiv d (Sum.inr (a.2, q.2))))) := by
    intro ⟨q₁, q₂⟩
    have hPv : (bodyPairIso d q₁ q₂)ᴴ *ᵥ v =
        fun a : Fin d × Fin d =>
          v (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂))) := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, bodyPairIso, Matrix.of_apply]
      rw [Finset.sum_eq_single (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))]
      · simp
      · intro p _ hp; simp [hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
    simp only [dotProduct, Matrix.mulVec, bodyPairIso, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))]
    · simp
    · intro p _ hp; simp [hp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hexp : star v ⬝ᵥ (liftInnerOp hInner *ᵥ v) =
      ∑ q : ZipCtrl × ZipCtrl,
        star (fun a : Fin d × Fin d =>
          v (liftSymEquiv d (Sum.inr (a.1, q.1)), liftSymEquiv d (Sum.inr (a.2, q.2)))) ⬝ᵥ
          (hInner *ᵥ (fun a : Fin d × Fin d =>
            v (liftSymEquiv d (Sum.inr (a.1, q.1)), liftSymEquiv d (Sum.inr (a.2, q.2))))) := by
    simp only [liftInnerOp, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun q _ => hterm q
  rw [hexp, sum_posSemidef_quad_eq_zero_iff hh]
  exact ⟨fun h q₁ q₂ => h (q₁, q₂), fun h q => h q.1 q.2⟩

lemma mem_opKerQ_maskLiftOp_iff {d : ℕ} {hInner : TwoQuditOp d} (hh : hInner.PosSemidef)
    (v : TwoQudit (liftDim d)) :
    v ∈ opKerQ (maskLiftOp hInner) ↔
      (∀ q₁ q₂ : ZipCtrl,
        (fun a : Fin d × Fin d =>
          v (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))) ∈ opKerQ hInner) ∧
      (∀ s₁ s₂ : LiftSym d, zipAllowed (liftProj s₁) (liftProj s₂) = false →
        v (liftSymEquiv d s₁, liftSymEquiv d s₂) = 0) ∧
      (∀ s₁ s₂ : LiftSym d, ∀ c d' : ZipSym,
        zipFwd (liftProj s₁, liftProj s₂) = some (c, d') →
        v (liftSymEquiv d s₁, liftSymEquiv d s₂) =
          v (liftSymEquiv d (replaceZip s₁ c), liftSymEquiv d (replaceZip s₂ d'))) := by
  rw [maskLiftOp, mem_opKerQ_add_iff (posSemidef_liftInnerOp hh) (posSemidef_liftZipOp d),
    mem_opKerQ_liftInnerOp_iff hh, liftZipOp,
    mem_opKerQ_add_iff (posSemidef_sum_rankOne _) (posSemidef_sum_rankOne _),
    mem_opKerQ_sum_rankOne_iff, mem_opKerQ_sum_rankOne_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hIn, hF, hR⟩
    refine ⟨hIn, fun s₁ s₂ hforb => ?_, fun s₁ s₂ c d' hrew => ?_⟩
    · have h0 := hF (s₁, s₂)
      simpa [liftZipForbRel, hforb, star_pi_single_dot_ot] using h0
    · have h0 := hR (s₁, s₂)
      simp only [liftZipRewRel, hrew, star_sub, sub_dotProduct, star_pi_single_dot_ot] at h0
      exact sub_eq_zero.mp h0
  · rintro ⟨hIn, hF, hR⟩
    refine ⟨hIn, fun ⟨s₁, s₂⟩ => ?_, fun ⟨s₁, s₂⟩ => ?_⟩
    · simp only [liftZipForbRel]
      split_ifs with hforb
      · rw [star_pi_single_dot_ot]; exact hF s₁ s₂ hforb
      · simp
    · simp only [liftZipRewRel]
      cases hrew : zipFwd (liftProj s₁, liftProj s₂) with
      | none => simp
      | some cd =>
        rcases cd with ⟨c, d'⟩
        simp only [star_sub, sub_dotProduct, star_pi_single_dot_ot]
        exact sub_eq_zero.mpr (hR s₁ s₂ c d' hrew)

/-- A pure-zipper ground state `φ : (Fin L → ZipSym) → ℂ` supported on wall-mask `M : Fin L → Bool`. -/
def IsZipGroundState (L : ℕ) (M : Fin L → Bool) (φ : (Fin L → ZipSym) → ℂ) : Prop :=
  φ ≠ 0 ∧
  (∀ z : Fin L → ZipSym, φ z ≠ 0 → ∀ i : Fin L, (z i).isLeft = M i) ∧
  (∀ z : Fin L → ZipSym, ∀ (i : Fin L) (hi : i.val + 1 < L),
    zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = false → φ z = 0) ∧
  (∀ z : Fin L → ZipSym, ∀ (i : Fin L) (hi : i.val + 1 < L),
    ∀ c d' : ZipSym, zipFwd (z i, z ⟨i.val + 1, hi⟩) = some (c, d') →
      φ z = φ (fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d' else z k))

/-- Periodic wall-mask with `K` segments of width `w` separated by `K - 1` walls (`L = K * (w + 1) - 1`). -/
def periodicMask (w K : ℕ) : Fin (K * (w + 1) - 1) → Bool :=
  fun i => decide (i.val % (w + 1) = w)

/-- **Mask-Decoupling Lower Bound**: if `hInner` is FF at width `w` and `zipOp` has a nonzero ground
    state on `periodicMask w K`, then `maskLiftOp hInner` is FF at length `K * (w + 1) - 1`. -/
theorem isFF1DOpenQ_maskLiftOp_of_periodicMask {d w K : ℕ} (hw : 1 ≤ w) (_hK : 1 ≤ K)
    {hInner : TwoQuditOp d} (hh : hInner.PosSemidef)
    (hInFF : IsFF1DOpenQ hInner w)
    (hZipFF : ∃ φ, IsZipGroundState (K * (w + 1) - 1) (periodicMask w K) φ) :
    IsFF1DOpenQ (maskLiftOp hInner) (K * (w + 1) - 1) := by
  classical
  let L := K * (w + 1) - 1
  rcases hInFF with ⟨ψIn, hψIn_ne, hψIn_sat⟩
  rcases hZipFF with ⟨φ, hφ_ne, hφ_supp, hφ_forb, hφ_rew⟩
  have hIn_ex : ∃ a₀ : Fin w → Fin d, ψIn a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψIn_ne (funext hall)
  rcases hIn_ex with ⟨a₀, ha₀⟩
  have hd_pos : 0 < d := Fin.pos (a₀ ⟨0, by omega⟩)
  have hZip_ex : ∃ z₀ : Fin L → ZipSym, φ z₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ_ne (funext hall)
  rcases hZip_ex with ⟨z₀, hz₀⟩
  -- Extract the `Fin d` coordinate of a `LiftSym d` (defaulting to `0` on walls).
  let getA : LiftSym d → Fin d
    | Sum.inl _ => ⟨0, hd_pos⟩
    | Sum.inr (a, _) => a
  have hblk_lt : ∀ (j : Fin K) (t : Fin w), j.val * (w + 1) + t.val < L := by
    intro j t
    have hj : j.val + 1 ≤ K := j.isLt
    have ht : t.val < w := t.isLt
    have hmul : (j.val + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right (w + 1) hj
    have hexp : (j.val + 1) * (w + 1) = j.val * (w + 1) + w + 1 := by ring
    dsimp [L]; omega
  -- Define the product state on `Fin L → Fin (liftDim d)`.
  let Ψ : QState (liftDim d) (Fin L) := fun s =>
    let ls : Fin L → LiftSym d := fun i => (liftSymEquiv d).symm (s i)
    if ∀ i : Fin L, (liftProj (ls i)).isLeft = periodicMask w K i then
      φ (fun i => liftProj (ls i)) *
        ∏ j : Fin K, ψIn (fun t : Fin w => getA (ls ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩))
    else 0
  have hΨ_ne : Ψ ≠ 0 := by
    let s₀ : Fin L → Fin (liftDim d) := fun i =>
      liftSymEquiv d (if hm : i.val % (w + 1) < w then
        match z₀ i with
        | Sum.inl wWall => Sum.inl wWall
        | Sum.inr q => Sum.inr (a₀ ⟨i.val % (w + 1), hm⟩, q)
      else
        match z₀ i with
        | Sum.inl wWall => Sum.inl wWall
        | Sum.inr q => Sum.inr (a₀ ⟨0, by omega⟩, q))
    have hproj_s₀ : ∀ i : Fin L, liftProj ((liftSymEquiv d).symm (s₀ i)) = z₀ i := by
      intro i
      simp only [s₀, Equiv.symm_apply_apply]
      split_ifs <;> cases z₀ i <;> rfl
    have hmask_s₀ : ∀ i : Fin L, (liftProj ((liftSymEquiv d).symm (s₀ i))).isLeft = periodicMask w K i := by
      intro i; rw [hproj_s₀ i]; exact hφ_supp z₀ hz₀ i
    have hgetA_s₀ : ∀ (j : Fin K) (t : Fin w),
        getA ((liftSymEquiv d).symm (s₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩)) = a₀ t := by
      intro j t
      have hmod : (j.val * (w + 1) + t.val) % (w + 1) = t.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
      have hm : (j.val * (w + 1) + t.val) % (w + 1) < w := by rw [hmod]; exact t.isLt
      have hnotL : (z₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩).isLeft = false := by
        rw [hφ_supp z₀ hz₀]
        simp only [periodicMask, hmod, decide_eq_false_iff_not]
        have := t.isLt; omega
      simp only [s₀, Equiv.symm_apply_apply, hm, ↓reduceDIte]
      cases hz : z₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩ with
      | inl wWall => rw [hz] at hnotL; simp at hnotL
      | inr q =>
        simp only [getA]
        congr 1; exact Fin.ext hmod
    intro h0
    have hval := congr_fun h0 s₀
    simp only [Ψ, Pi.zero_apply, hmask_s₀, implies_true, ↓reduceIte] at hval
    have hfun_eq : (fun i : Fin L => liftProj ((liftSymEquiv d).symm (s₀ i))) = z₀ := funext hproj_s₀
    rw [hfun_eq] at hval
    have hprod_eq : (∏ j : Fin K, ψIn fun t : Fin w =>
        getA ((liftSymEquiv d).symm (s₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩))) = (ψIn a₀) ^ K := by
      have h1 : ∀ j : Fin K,
          (fun t : Fin w => getA ((liftSymEquiv d).symm (s₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩))) = a₀ :=
        fun j => funext (hgetA_s₀ j)
      simp_rw [h1]
      simp
    rw [hprod_eq] at hval
    rcases mul_eq_zero.mp hval with h1 | h2
    · exact hz₀ h1
    · exact ha₀ (eq_zero_of_pow_eq_zero h2)
  refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  rw [applyTwoSiteQ_eq_zero_iff (maskLiftOp hInner) hne]
  intro t
  rw [mem_opKerQ_maskLiftOp_iff hh]
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: inner bond `(q₁, q₂)`
    intro q₁ q₂
    by_cases hcond : periodicMask w K i = false ∧ periodicMask w K i1 = false ∧
        ∀ k : Fin L, k ≠ i → k ≠ i1 →
          (liftProj ((liftSymEquiv d).symm (t k))).isLeft = periodicMask w K k
    · rcases hcond with ⟨hmi, hmi1, hrest⟩
      have hi_lt : i.val % (w + 1) < w := by
        simp only [periodicMask, decide_eq_false_iff_not] at hmi
        have := Nat.mod_lt i.val (show 0 < w + 1 by omega); omega
      have hi1_lt : (i.val + 1) % (w + 1) < w := by
        simp only [periodicMask, i1, decide_eq_false_iff_not] at hmi1
        have := Nat.mod_lt (i.val + 1) (show 0 < w + 1 by omega); omega
      have hr1_lt : i.val % (w + 1) + 1 < w := by
        by_contra hge
        have heq : i.val % (w + 1) + 1 = w := by omega
        have hmod1 : (i.val + 1) % (w + 1) = w := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w + 1 by omega), heq,
            Nat.mod_eq_of_lt (show w < w + 1 by omega)]
        omega
      have hj0_lt : i.val / (w + 1) < K := by
        have hltL : i.val < (w + 1) * K := by
          have h1 : i.val < K * (w + 1) - 1 := i.isLt
          have h2 : K * (w + 1) = (w + 1) * K := mul_comm _ _
          omega
        exact Nat.div_lt_of_lt_mul hltL
      let j₀ : Fin K := ⟨i.val / (w + 1), hj0_lt⟩
      let r₀ : Fin w := ⟨i.val % (w + 1), hi_lt⟩
      let r₁ : Fin w := ⟨r₀.val + 1, hr1_lt⟩
      have hne_r : r₀ ≠ r₁ := by intro e; have := congr_arg Fin.val e; dsimp [r₁] at this; omega
      have hi_eq : j₀.val * (w + 1) + r₀.val = i.val := by
        dsimp [j₀, r₀]; have := Nat.div_add_mod i.val (w + 1); linarith
      have hi1_eq : j₀.val * (w + 1) + r₁.val = i1.val := by
        dsimp [j₀, r₁, r₀, i1]; have := Nat.div_add_mod i.val (w + 1); linarith
      let zFixed : Fin L → ZipSym := fun k =>
        if k = i then Sum.inr q₁
        else if k = i1 then Sum.inr q₂
        else liftProj ((liftSymEquiv d).symm (t k))
      let aBg : Fin w → Fin d := fun u =>
        getA ((liftSymEquiv d).symm (t ⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩))
      let sc : ℂ := φ zFixed * ∏ j ∈ Finset.univ.erase j₀,
        ψIn (fun u : Fin w => getA ((liftSymEquiv d).symm (t ⟨j.val * (w + 1) + u.val, hblk_lt j u⟩)))
      have hslice_eq : (fun a : Fin d × Fin d =>
          sliceQ Ψ i i1 t (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))) =
          sc • sliceQ ψIn r₀ r₁ aBg := by
        ext ⟨a₁, a₂⟩
        simp only [sliceQ, Ψ, Pi.smul_apply, smul_eq_mul]
        have hmask_all : ∀ k : Fin L,
            (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1
              (liftSymEquiv d (Sum.inr (a₁, q₁))) (liftSymEquiv d (Sum.inr (a₂, q₂))) k))).isLeft =
              periodicMask w K k := by
          intro k
          simp only [setTwoQ]
          split_ifs with h1 h2
          · subst h1; simp [liftProj, hmi]
          · subst h2; simp [liftProj, hmi1]
          · exact hrest k h1 h2
        simp only [hmask_all, implies_true, ↓reduceIte]
        have hz_eq : (fun k : Fin L =>
            liftProj ((liftSymEquiv d).symm (setTwoQ t i i1
              (liftSymEquiv d (Sum.inr (a₁, q₁))) (liftSymEquiv d (Sum.inr (a₂, q₂))) k))) = zFixed := by
          ext k; simp only [setTwoQ, zFixed]
          split_ifs <;> simp [liftProj]
        rw [hz_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hother : ∏ j ∈ Finset.univ.erase j₀,
            ψIn (fun u : Fin w => getA ((liftSymEquiv d).symm (setTwoQ t i i1
              (liftSymEquiv d (Sum.inr (a₁, q₁))) (liftSymEquiv d (Sum.inr (a₂, q₂)))
              ⟨j.val * (w + 1) + u.val, hblk_lt j u⟩))) =
            ∏ j ∈ Finset.univ.erase j₀,
            ψIn (fun u : Fin w => getA ((liftSymEquiv d).symm (t ⟨j.val * (w + 1) + u.val, hblk_lt j u⟩))) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hnej : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          congr 1; ext u
          have hne1 : (⟨j.val * (w + 1) + u.val, hblk_lt j u⟩ : Fin L) ≠ i := by
            intro heq
            have hv := congr_arg Fin.val heq; dsimp at hv
            have hdiv : (j.val * (w + 1) + u.val) / (w + 1) = j.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by have := u.isLt; omega), zero_add]
            apply hnej; apply Fin.ext; dsimp [j₀]; rw [← hv, hdiv]
          have hne2 : (⟨j.val * (w + 1) + u.val, hblk_lt j u⟩ : Fin L) ≠ i1 := by
            intro heq
            have hv := congr_arg Fin.val heq; dsimp at hv
            have hdiv : (j.val * (w + 1) + u.val) / (w + 1) = j.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by have := u.isLt; omega), zero_add]
            have hdiv1 : i1.val / (w + 1) = j₀.val := by
              rw [← hi1_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by have := r₁.isLt; omega), zero_add]
            apply hnej; apply Fin.ext; rw [← hdiv1, ← hv, hdiv]
          simp [setTwoQ, hne1, hne2]
        have hj0_eq : (fun u : Fin w => getA ((liftSymEquiv d).symm (setTwoQ t i i1
            (liftSymEquiv d (Sum.inr (a₁, q₁))) (liftSymEquiv d (Sum.inr (a₂, q₂)))
            ⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩))) = setTwoQ aBg r₀ r₁ a₁ a₂ := by
          ext u; simp only [setTwoQ, aBg]
          by_cases hu0 : u = r₀
          · subst hu0
            have hidx : (⟨j₀.val * (w + 1) + r₀.val, hblk_lt j₀ r₀⟩ : Fin L) = i := Fin.ext hi_eq
            simp [hidx, getA]
          · have hidx_ne1 : (⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩ : Fin L) ≠ i := by
              intro e; apply hu0; apply Fin.ext
              have := congr_arg Fin.val e; dsimp at this; omega
            by_cases hu1 : u = r₁
            · subst hu1
              have hidx : (⟨j₀.val * (w + 1) + r₁.val, hblk_lt j₀ r₁⟩ : Fin L) = i1 := Fin.ext hi1_eq
              simp [hidx, hne.symm, hu0, getA]
            · have hidx_ne2 : (⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩ : Fin L) ≠ i1 := by
                intro e; apply hu1; apply Fin.ext
                have := congr_arg Fin.val e; dsimp at this; omega
              simp [hidx_ne1, hidx_ne2, hu0, hu1]
        rw [hother, hj0_eq]
        dsimp [sc]; ring
      rw [hslice_eq]
      have hkerIn := ((applyTwoSiteQ_eq_zero_iff hInner hne_r ψIn).mp (hψIn_sat r₀ hr1_lt)) aBg
      exact (opKerQ hInner).smul_mem sc hkerIn
    · -- Mask condition fails for EVERY `(a₁, a₂)`, so the slice is identically `0`!
      have hzero : (fun a : Fin d × Fin d =>
          sliceQ Ψ i i1 t (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))) = 0 := by
        ext ⟨a₁, a₂⟩
        simp only [sliceQ, Ψ, Pi.zero_apply]
        have hnot : ¬ ∀ k : Fin L,
            (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1
              (liftSymEquiv d (Sum.inr (a₁, q₁))) (liftSymEquiv d (Sum.inr (a₂, q₂))) k))).isLeft =
              periodicMask w K k := by
          intro hall
          apply hcond
          refine ⟨?_, ?_, ?_⟩
          · have h1 := hall i; simp [setTwoQ_first, liftProj] at h1; exact h1
          · have h2 := hall i1; simp [setTwoQ_second _ hne, liftProj] at h2; exact h2
          · intro k hk1 hk2; have hk := hall k; simpa [setTwoQ, hk1, hk2] using hk
        simp [hnot]
      rw [hzero]; exact (opKerQ hInner).zero_mem
  · -- Clause 2: zip forbidden pair
    intro s₁ s₂ hforb
    simp only [sliceQ, Ψ]
    split_ifs with hmask
    · have hz0 : φ (fun k : Fin L =>
          liftProj ((liftSymEquiv d).symm (setTwoQ t i i1 (liftSymEquiv d s₁) (liftSymEquiv d s₂) k))) = 0 := by
        apply hφ_forb _ i hi
        change zipAllowed (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1 (liftSymEquiv d s₁) (liftSymEquiv d s₂) i)))
          (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1 (liftSymEquiv d s₁) (liftSymEquiv d s₂) i1))) = false
        simp only [setTwoQ_first, setTwoQ_second _ hne, Equiv.symm_apply_apply]
        exact hforb
      rw [hz0, zero_mul]
    · rfl
  · -- Clause 3: zip rewrite pair
    intro s₁ s₂ c d' hrew
    have hpres := zipFwd_preserves_isLeft hrew
    have hmask_iff :
        (∀ k : Fin L, (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1 (liftSymEquiv d s₁) (liftSymEquiv d s₂) k))).isLeft =
          periodicMask w K k) ↔
        (∀ k : Fin L, (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1
          (liftSymEquiv d (replaceZip s₁ c)) (liftSymEquiv d (replaceZip s₂ d')) k))).isLeft =
          periodicMask w K k) := by
      constructor <;> intro hall k
      · have hk := hall k
        by_cases h1 : k = i
        · subst h1
          simp only [setTwoQ_first, Equiv.symm_apply_apply] at hk ⊢
          rw [liftProj_replaceZip s₁ c hpres.1, ← hpres.1]; exact hk
        · by_cases h2 : k = i1
          · subst h2
            simp only [setTwoQ_second _ hne, Equiv.symm_apply_apply] at hk ⊢
            rw [liftProj_replaceZip s₂ d' hpres.2, ← hpres.2]; exact hk
          · simpa [setTwoQ, h1, h2] using hk
      · have hk := hall k
        by_cases h1 : k = i
        · subst h1
          simp only [setTwoQ_first, Equiv.symm_apply_apply] at hk ⊢
          rw [liftProj_replaceZip s₁ c hpres.1, ← hpres.1] at hk; exact hk
        · by_cases h2 : k = i1
          · subst h2
            simp only [setTwoQ_second _ hne, Equiv.symm_apply_apply] at hk ⊢
            rw [liftProj_replaceZip s₂ d' hpres.2, ← hpres.2] at hk; exact hk
          · simpa [setTwoQ, h1, h2] using hk
    have hgetA_replace : ∀ (s : LiftSym d) (z : ZipSym), (liftProj s).isLeft = z.isLeft →
        getA (replaceZip s z) = getA s := by
      intro s z hm
      cases s <;> cases z <;> simp [liftProj, replaceZip, getA] at hm ⊢
    simp only [sliceQ, Ψ]
    by_cases hmask : ∀ k : Fin L,
        (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1 (liftSymEquiv d s₁) (liftSymEquiv d s₂) k))).isLeft =
          periodicMask w K k
    · have hmask' := hmask_iff.mp hmask
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmask), ite_eq_left_of_eq_true _ _ (eq_true hmask')]
      apply congrArg₂ ((· * ·) : ℂ → ℂ → ℂ)
      · let zL : Fin L → ZipSym := fun k =>
          liftProj ((liftSymEquiv d).symm (setTwoQ t i i1 (liftSymEquiv d s₁) (liftSymEquiv d s₂) k))
        have hrew' : zipFwd (zL i, zL ⟨i.val + 1, hi⟩) = some (c, d') := by
          change zipFwd (zL i, zL i1) = some (c, d')
          simpa [zL, setTwoQ_first, setTwoQ_second _ hne] using hrew
        have hEqφ := hφ_rew zL i hi c d' hrew'
        have hzR : (fun k : Fin L => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d' else zL k) =
            (fun k : Fin L => liftProj ((liftSymEquiv d).symm (setTwoQ t i i1
              (liftSymEquiv d (replaceZip s₁ c)) (liftSymEquiv d (replaceZip s₂ d')) k))) := by
          ext k; simp only [zL, setTwoQ]
          split_ifs with h1 h2
          · simp [liftProj_replaceZip s₁ c hpres.1]
          · simp [liftProj_replaceZip s₂ d' hpres.2]
          · rfl
        rw [← hzR]; exact hEqφ
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; funext u
        simp only [setTwoQ]
        split_ifs with h1 h2
        · simp only [Equiv.symm_apply_apply]; exact (hgetA_replace s₁ c hpres.1).symm
        · simp only [Equiv.symm_apply_apply]; exact (hgetA_replace s₂ d' hpres.2).symm
        · rfl
    · have hmask' : ¬ ∀ k : Fin L,
          (liftProj ((liftSymEquiv d).symm (setTwoQ t i i1
            (liftSymEquiv d (replaceZip s₁ c)) (liftSymEquiv d (replaceZip s₂ d')) k))).isLeft =
            periodicMask w K k := fun h => hmask (hmask_iff.mpr h)
      simp [hmask, hmask']

/-- **Mask-Decoupling Upper Bound**: if `hInner` is frustrated at length `M_in`, and `zipOp` has no
    nonzero ground state on any length-`L` wall-mask avoiding `M_in` consecutive body cells, then
    `maskLiftOp hInner` is frustrated at length `L`. -/
theorem not_isFF1DOpenQ_maskLiftOp {d M_in L : ℕ}
    {hInner : TwoQuditOp d} (hh : hInner.PosSemidef)
    (hInFrust : ¬ IsFF1DOpenQ hInner M_in)
    (hZipFrust : ∀ M : Fin L → Bool,
      (∀ start : ℕ, (hst : start + M_in ≤ L) →
        ∃ off : Fin M_in, M ⟨start + off.val, by have := off.isLt; omega⟩ = true) →
      ¬ ∃ φ, IsZipGroundState L M φ) :
    ¬ IsFF1DOpenQ (maskLiftOp hInner) L := by
  classical
  rintro ⟨Ψ, hΨ_ne, hΨ_sat⟩
  have hex : ∃ s₀ : Fin L → Fin (liftDim d), Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let ls₀ : Fin L → LiftSym d := fun k => (liftSymEquiv d).symm (s₀ k)
  let M : Fin L → Bool := fun k => (liftProj (ls₀ k)).isLeft
  -- Step 1: `M` cannot contain `M_in` consecutive `false` (body) sites!
  have hno_run : ∀ start : ℕ, (hst : start + M_in ≤ L) →
      ∃ off : Fin M_in, M ⟨start + off.val, by have := off.isLt; omega⟩ = true := by
    intro start hst
    by_contra hall
    push Not at hall
    have hbody : ∀ off : Fin M_in, M ⟨start + off.val, by have := off.isLt; omega⟩ = false := by
      intro off; cases h : M ⟨start + off.val, by have := off.isLt; omega⟩; rfl; exact absurd h (hall off)
    let replaceInner (a : Fin M_in → Fin d) : Fin L → Fin (liftDim d) := fun k =>
      if hk : start ≤ k.val ∧ k.val < start + M_in then
        match ls₀ k with
        | Sum.inl wWall => liftSymEquiv d (Sum.inl wWall)
        | Sum.inr (_, q) => liftSymEquiv d (Sum.inr (a ⟨k.val - start, by omega⟩, q))
      else s₀ k
    let ψSub : QState d (Fin M_in) := fun a => Ψ (replaceInner a)
    have hψSub_ne : ψSub ≠ 0 := by
      by_cases hM0 : M_in = 0
      · subst hM0
        intro h0
        have hv : Ψ (replaceInner Fin.elim0) = 0 := congr_fun h0 Fin.elim0
        have heq : replaceInner Fin.elim0 = s₀ := by
          funext k; simp only [replaceInner]
          simp
        rw [heq] at hv; exact hs₀ hv
      · have hhd : ∀ off : Fin M_in, ∃ a : Fin d, ∃ q : ZipCtrl,
            ls₀ ⟨start + off.val, by have := off.isLt; omega⟩ = Sum.inr (a, q) := by
          intro off
          have hb := hbody off
          cases hls : ls₀ ⟨start + off.val, by have := off.isLt; omega⟩ with
          | inl wWall => dsimp [M] at hb; rw [hls] at hb; simp [liftProj] at hb
          | inr aq => exact ⟨aq.1, aq.2, rfl⟩
        let a₀ : Fin M_in → Fin d := fun off => Classical.choose (hhd off)
        have heq : replaceInner a₀ = s₀ := by
          funext k; simp only [replaceInner]
          split_ifs with hk
          · let off : Fin M_in := ⟨k.val - start, by omega⟩
            have hk_eq : (⟨start + off.val, by have := off.isLt; omega⟩ : Fin L) = k :=
              Fin.ext (by dsimp [off]; omega)
            obtain ⟨q, hq⟩ := Classical.choose_spec (hhd off)
            have hq' : ls₀ k = Sum.inr (a₀ off, q) := by
              change ls₀ ⟨start + off.val, by have := off.isLt; omega⟩ = Sum.inr (a₀ off, q) at hq
              rwa [hk_eq] at hq
            rw [hq']
            change liftSymEquiv d (Sum.inr (a₀ off, q)) = s₀ k
            rw [← hq']; simp [ls₀]
          · rfl
        intro h0; exact hs₀ (by simpa [ψSub, heq] using congr_fun h0 a₀)
    apply hInFrust
    refine ⟨ψSub, hψSub_ne, fun j hj => ?_⟩
    let j1 : Fin M_in := ⟨j.val + 1, hj⟩
    have hne_j : j ≠ j1 := by intro e; have := congr_arg Fin.val e; dsimp [j1] at this; omega
    let i : Fin L := ⟨start + j.val, by omega⟩
    let i1 : Fin L := ⟨i.val + 1, by dsimp [i]; omega⟩
    have hi : i.val + 1 < L := by dsimp [i]; omega
    have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    rw [applyTwoSiteQ_eq_zero_iff hInner hne_j]
    intro aBg
    -- Extract the fixed control states `q₁, q₂` at `i, i1`.
    have hls_i : ∃ a q, ls₀ i = Sum.inr (a, q) := by
      have hb := hbody j
      cases h : ls₀ i with
      | inl wWall => dsimp [M] at hb; change (liftProj (ls₀ i)).isLeft = false at hb; rw [h] at hb; simp [liftProj] at hb
      | inr aq => exact ⟨aq.1, aq.2, rfl⟩
    have hls_i1 : ∃ a q, ls₀ i1 = Sum.inr (a, q) := by
      have hb := hbody j1
      have heqi1 : (⟨start + j1.val, by omega⟩ : Fin L) = i1 := Fin.ext (by dsimp [i1, i, j1]; omega)
      rw [heqi1] at hb
      cases h : ls₀ i1 with
      | inl wWall => dsimp [M] at hb; rw [h] at hb; simp [liftProj] at hb
      | inr aq => exact ⟨aq.1, aq.2, rfl⟩
    rcases hls_i with ⟨_, q₁, hq₁⟩
    rcases hls_i1 with ⟨_, q₂, hq₂⟩
    have hker := ((applyTwoSiteQ_eq_zero_iff (maskLiftOp hInner) hne_i Ψ).mp (hΨ_sat i hi))
      (replaceInner aBg)
    rw [mem_opKerQ_maskLiftOp_iff hh] at hker
    have hslice_eq : sliceQ ψSub j j1 aBg =
        (fun a : Fin d × Fin d =>
          sliceQ Ψ i i1 (replaceInner aBg)
            (liftSymEquiv d (Sum.inr (a.1, q₁)), liftSymEquiv d (Sum.inr (a.2, q₂)))) := by
      ext ⟨a₁, a₂⟩
      simp only [sliceQ, ψSub]
      congr 1; ext k
      simp only [replaceInner, setTwoQ]
      by_cases h1 : k = i
      · subst h1
        have hkin : start ≤ i.val ∧ i.val < start + M_in := by dsimp [i]; omega
        have hj_eq : (⟨i.val - start, by omega⟩ : Fin M_in) = j := Fin.ext (by dsimp [i]; omega)
        simp only [hkin, and_self, ↓reduceDIte, hq₁, hj_eq, ↓reduceIte]
      · by_cases h2 : k = i1
        · subst h2
          have hkin : start ≤ i1.val ∧ i1.val < start + M_in := by dsimp [i1, i]; omega
          have hj1_eq : (⟨i1.val - start, by omega⟩ : Fin M_in) = j1 := Fin.ext (by dsimp [i1, i, j1]; omega)
          have hne_jj : j1 ≠ j := hne_j.symm
          simp only [hkin, and_self, ↓reduceDIte, hq₂, hj1_eq, hne_jj, ↓reduceIte, h1]
        · by_cases hkin : start ≤ k.val ∧ k.val < start + M_in
          · have hkj : (⟨k.val - start, by omega⟩ : Fin M_in) ≠ j := by
              intro e; apply h1; apply Fin.ext
              have := congr_arg Fin.val e; dsimp [i] at this ⊢; omega
            have hkj1 : (⟨k.val - start, by omega⟩ : Fin M_in) ≠ j1 := by
              intro e; apply h2; apply Fin.ext
              have := congr_arg Fin.val e; dsimp [i1, i, j1] at this ⊢; omega
            simp only [hkin, and_self, ↓reduceDIte, h1, h2, hkj, hkj1, ↓reduceIte]
          · simp only [hkin, ↓reduceDIte, h1, h2, ↓reduceIte]
    rw [hslice_eq]
    exact hker.1 q₁ q₂
  -- Step 2: Construct `φ : (Fin L → ZipSym) → ℂ` satisfying `IsZipGroundState L M φ`!
  let φ : (Fin L → ZipSym) → ℂ := fun z =>
    if ∀ k : Fin L, (z k).isLeft = M k then
      Ψ (fun k => liftSymEquiv d (replaceZip (ls₀ k) (z k)))
    else 0
  apply hZipFrust M hno_run
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hv := congr_fun h0 (fun k => liftProj (ls₀ k))
    have hEq : (fun k : Fin L => liftSymEquiv d (replaceZip (ls₀ k) (liftProj (ls₀ k)))) = s₀ := by
      ext k; simp [replaceZip_liftProj, ls₀]
    simp only [φ, M, implies_true, ↓reduceIte, hEq, Pi.zero_apply] at hv
    exact hs₀ hv
  · intro z hz k
    by_contra hne
    have hnot : ¬ ∀ j : Fin L, (z j).isLeft = M j := fun hall => hne (hall k)
    simp [φ, hnot] at hz
  · intro z i hi hforb
    simp only [φ]
    split_ifs with hmask
    · let i1 : Fin L := ⟨i.val + 1, hi⟩
      have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
      let t : Fin L → Fin (liftDim d) := fun k => liftSymEquiv d (replaceZip (ls₀ k) (z k))
      have hker := ((applyTwoSiteQ_eq_zero_iff (maskLiftOp hInner) hne Ψ).mp (hΨ_sat i hi)) t
      rw [mem_opKerQ_maskLiftOp_iff hh] at hker
      have h0 := hker.2.1 (replaceZip (ls₀ i) (z i)) (replaceZip (ls₀ i1) (z i1)) (by
        rw [liftProj_replaceZip (ls₀ i) (z i) (hmask i).symm,
          liftProj_replaceZip (ls₀ i1) (z i1) (hmask i1).symm]
        exact hforb)
      simpa [sliceQ, t, setTwoQ_self] using h0
    · rfl
  · intro z i hi c d' hrew
    let i1 : Fin L := ⟨i.val + 1, hi⟩
    have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    have hpres := zipFwd_preserves_isLeft hrew
    let z' : Fin L → ZipSym := fun k => if k = i then c else if k = i1 then d' else z k
    have hmask_iff : (∀ k : Fin L, (z k).isLeft = M k) ↔ (∀ k : Fin L, (z' k).isLeft = M k) := by
      constructor <;> intro hall k
      · have hk := hall k; simp only [z']; split_ifs with h1 h2
        · subst h1; rw [← hpres.1]; exact hk
        · subst h2; rw [← hpres.2]; exact hk
        · exact hk
      · have hk := hall k; simp only [z'] at hk; split_ifs at hk with h1 h2
        · subst h1; rw [hpres.1]; exact hk
        · subst h2; rw [hpres.2]; exact hk
        · exact hk
    change φ z = φ z'
    simp only [φ]
    by_cases hmask : ∀ k : Fin L, (z k).isLeft = M k
    · have hmask' := hmask_iff.mp hmask
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmask), ite_eq_left_of_eq_true _ _ (eq_true hmask')]
      let t : Fin L → Fin (liftDim d) := fun k => liftSymEquiv d (replaceZip (ls₀ k) (z k))
      have hker := ((applyTwoSiteQ_eq_zero_iff (maskLiftOp hInner) hne Ψ).mp (hΨ_sat i hi)) t
      rw [mem_opKerQ_maskLiftOp_iff hh] at hker
      have hrew_ls : zipFwd (liftProj (replaceZip (ls₀ i) (z i)),
          liftProj (replaceZip (ls₀ i1) (z i1))) = some (c, d') := by
        rw [liftProj_replaceZip (ls₀ i) (z i) (hmask i).symm,
          liftProj_replaceZip (ls₀ i1) (z i1) (hmask i1).symm]
        exact hrew
      have heq := hker.2.2 (replaceZip (ls₀ i) (z i)) (replaceZip (ls₀ i1) (z i1)) c d' hrew_ls
      simp only [sliceQ] at heq
      have hL_eq : setTwoQ t i i1 (liftSymEquiv d (replaceZip (ls₀ i) (z i)))
          (liftSymEquiv d (replaceZip (ls₀ i1) (z i1))) = t := setTwoQ_self t i i1
      have hR_eq : setTwoQ t i i1
          (liftSymEquiv d (replaceZip (replaceZip (ls₀ i) (z i)) c))
          (liftSymEquiv d (replaceZip (replaceZip (ls₀ i1) (z i1)) d')) =
          (fun k => liftSymEquiv d (replaceZip (ls₀ k) (z' k))) := by
        ext k; simp only [setTwoQ, t, z']
        split_ifs with h1 h2
        · rw [h1, replaceZip_replaceZip (ls₀ i) (z i) c (hmask i).symm hpres.1]
        · rw [h2, replaceZip_replaceZip (ls₀ i1) (z i1) d' (hmask i1).symm hpres.2]
        · rfl
      rw [hL_eq, hR_eq] at heq
      simpa [t, z'] using heq
    · have hmask' : ¬ ∀ k : Fin L, (z' k).isLeft = M k := fun h => hmask (hmask_iff.mpr h)
      simp [hmask, hmask']


/-! ### Part 3: Exact Backward Inversion `zipBwd` & Multi-Wall Clock Ground State (`w ≥ 1`) -/

/-- Exact single-valued inverse of `zipFwd`: `zipFwd p = some q ↔ zipBwd q = some p`. -/
def zipBwd : ZipSym × ZipSym → Option (ZipSym × ZipSym)
  -- 1. R_wake⁻¹
  | (Sum.inr (.hlToR pL true true u bL c), Sum.inl (.gt τ false)) =>
    if pL == leftPar τ && bL == u && c == c0Wall τ then
      some (Sum.inr (.uCell pL u), Sum.inl (.rest τ))
    else none
  -- 3. R_L_enterW⁻¹
  | (Sum.inr (.klLt pL true o u), Sum.inl (.toR τ hr bL c)) =>
    if pL == leftPar τ && o == !hr then
      some (Sum.inr (.hlToR pL true o u bL c), Sum.inl (.gt τ hr))
    else none
  -- 4. R_W_enterR_new⁻¹
  | (Sum.inl (.lt τ), Sum.inr (.hrToL pR true v c cc)) =>
    if pR == rightPar τ && cc == (!v && c) then
      some (Sum.inl (.toR τ false (xor v c) c), Sum.inr (.uCell pR v))
    else none
  -- 5. R_W_enterR_old⁻¹
  | (Sum.inl (.lt τ), Sum.inr (.hrToR pR oR v cin bL c)) =>
    if pR == rightPar τ then
      some (Sum.inl (.toR τ true bL c), Sum.inr (.krGt pR oR v cin))
    else none
  -- 9. R_R_enterW⁻¹
  | (Sum.inl (.toL τ cc), Sum.inr (.krGt pR oR v cin)) =>
    if pR == rightPar τ then
      some (Sum.inl (.lt τ), Sum.inr (.hrToL pR oR v cin cc))
    else none
  -- 10. R_W_enterL⁻¹
  | (Sum.inr (.hlToL pL true oL u cc), Sum.inl (.gt τ true)) =>
    if pL == leftPar τ then
      some (Sum.inr (.klLt pL true oL u), Sum.inl (.toL τ cc))
    else none
  -- 13. R_end_start⁻¹
  | (Sum.inl w@(.rest τ), Sum.inr (.hlEnd pR f true u))
  | (Sum.inl w@(.gt τ false), Sum.inr (.hlEnd pR f true u))
  | (Sum.inl w@(.toR τ false _ _), Sum.inr (.hlEnd pR f true u)) =>
    if pR == rightPar τ then
      some (Sum.inl w, Sum.inr (.hlToL pR f true u false))
    else none
  -- 14b. R_end_enterW⁻¹
  | (Sum.inr (.klLt pL true oL u), Sum.inl (.endW τ)) =>
    if pL == leftPar τ then
      some (Sum.inr (.hlEnd pL true oL u), Sum.inl (.gt τ true))
    else none
  -- 14c. R_end_exitW⁻¹
  | (Sum.inl (.lt τ), Sum.inr (.hrEnd pR oR v cin)) =>
    if pR == rightPar τ then
      some (Sum.inl (.endW τ), Sum.inr (.krGt pR oR v cin))
    else none
  -- 2. R_L_stepR⁻¹
  | (Sum.inr (.klLt p false o1 u), Sum.inr (.hlToR p' f2 false u2 bL c)) =>
    if p == p' then
      some (Sum.inr (.hlToR p false o1 u bL c), Sum.inr (.klGt p f2 u2))
    else none
  -- 6. R_R_stepR⁻¹
  | (Sum.inr (.krLt p v cin), Sum.inr (.hrToR p' o2 v2 cin2 bL c)) =>
    if p == p' then
      some (Sum.inr (.hrToR p false v cin bL c), Sum.inr (.krGt p o2 v2 cin2))
    else none
  -- 7. R_R_bounce⁻¹
  | (Sum.inr (.krLt p v cin), Sum.inr (.hrToL p' true v2 c cc)) =>
    if p == p' && cc == (!v2 && c) then
      some (Sum.inr (.hrToR p true v cin (xor v2 c) c), Sum.inr (.uCell p v2))
    else none
  -- 8. R_R_stepL⁻¹
  | (Sum.inr (.hrToL p false v cin cc), Sum.inr (.krGt p' o2 v2 cin2)) =>
    if p == p' then
      some (Sum.inr (.krLt p v cin), Sum.inr (.hrToL p o2 v2 cin2 cc))
    else none
  -- 11. R_L_stepL⁻¹
  | (Sum.inr (.hlToL p false o1 u cc), Sum.inr (.klGt p' f2 u2)) =>
    if p == p' then
      some (Sum.inr (.klLt p false o1 u), Sum.inr (.hlToL p f2 false u2 cc))
    else none
  -- 12. R_L_bounce⁻¹
  | (Sum.inr (.hlToR p false true u bL cc), Sum.inr (.klGt p' f2 u2)) =>
    if p == p' && bL == u then
      some (Sum.inr (.uCell p u), Sum.inr (.hlToL p f2 true u2 cc))
    else none
  -- 14a. R_end_stepL⁻¹
  | (Sum.inr (.klLt p false o1 u), Sum.inr (.hlEnd p' f2 false u2)) =>
    if p == p' then
      some (Sum.inr (.hlEnd p false o1 u), Sum.inr (.klGt p f2 u2))
    else none
  -- 14d. R_end_stepR⁻¹
  | (Sum.inr (.krLt p v cin), Sum.inr (.hrEnd p' o2 v2 cin2)) =>
    if p == p' then
      some (Sum.inr (.hrEnd p false v cin), Sum.inr (.krGt p o2 v2 cin2))
    else none
  | _ => none

private lemma zip_bwd_xor_car (a b : Bool) : ((a && b) == (!(a ^^ b) && b)) = true := by
  cases a <;> cases b <;> rfl

private lemma zip_fwd_xor_car (v c : Bool) : ((v ^^ c) && c) = (!v && c) := by
  cases v <;> cases c <;> rfl

lemma zipFwd_eq_some_iff_zipBwd {a b c d : ZipSym} :
    zipFwd (a, b) = some (c, d) ↔ zipBwd (c, d) = some (a, b) := by
  have h1 : ∀ p q : ZipSym × ZipSym, zipFwd p = some q → zipBwd q = some p := by
    intro p q h
    unfold zipFwd at h
    split at h <;> try split_ifs at h with hcond
    all_goals cases h
    all_goals
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      try (rcases hcond with ⟨h1, h2⟩; subst h1 h2)
      try subst hcond
      simp [zipBwd, rightPar, c0Wall, zip_bwd_xor_car]
  have h2 : ∀ q p : ZipSym × ZipSym, zipBwd q = some p → zipFwd p = some q := by
    intro q p h
    unfold zipBwd at h
    split at h <;> try split_ifs at h with hcond
    all_goals cases h
    all_goals
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      try (rcases hcond with ⟨⟨h1, h2⟩, h3⟩; subst h1 h2 h3)
      try (rcases hcond with ⟨h1, h2⟩; subst h1 h2)
      try subst hcond
      simp [zipFwd, rightPar, c0Wall, zip_fwd_xor_car]
  exact ⟨h1 (a, b) (c, d), h2 (c, d) (a, b)⟩

/-- Single-wall zipper clock state for segment width `w`. -/
inductive ZipClock (w : ℕ) where
  | rest
  | toR (k : Fin w) (pos : Fin (2 * k.val + 2))
  | toL (k : Fin w) (pos : Fin (2 * k.val + 3))
  | endW (pos : Fin (2 * w + 1))
  deriving DecidableEq

/-- Left footprint `a` (number of `KL` cells owned left of the wall). -/
def ZipClock.a {w : ℕ} : ZipClock w → ℕ
  | .rest => 0
  | .toR k _ => k.val + 1
  | .toL k _ => k.val + 1
  | .endW _ => w

/-- Right footprint `b` (number of `KR` cells owned right of the wall). -/
def ZipClock.b {w : ℕ} : ZipClock w → ℕ
  | .rest => 0
  | .toR k _ => k.val
  | .toL k _ => k.val + 1
  | .endW _ => w

lemma ZipClock.a_le {w : ℕ} (c : ZipClock w) : c.a ≤ w := by
  cases c with
  | rest => exact Nat.zero_le _
  | toR k _ => exact k.isLt
  | toL k _ => exact k.isLt
  | endW _ => exact le_rfl

lemma ZipClock.b_le {w : ℕ} (c : ZipClock w) : c.b ≤ w := by
  cases c with
  | rest => exact Nat.zero_le _
  | toR k _ => exact Nat.le_of_lt k.isLt
  | toL k _ => exact k.isLt
  | endW _ => exact le_rfl

/-! #### Base Counter Bit Layout (`K = 2 * 2^w - 1` segments, `Wcnt = 2 * 2^w - 2` walls) -/

def cntSegs (w : ℕ) : ℕ := 2 * 2 ^ w - 1
def cntWalls (w : ℕ) : ℕ := 2 * 2 ^ w - 2
def cntLen (w : ℕ) : ℕ := cntSegs w * (w + 1) - 1

lemma cntSegs_ge_three {w : ℕ} (hw : 1 ≤ w) : 3 ≤ cntSegs w := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  unfold cntSegs; omega

lemma cntWalls_add_one {w : ℕ} (hw : 1 ≤ w) : cntWalls w + 1 = cntSegs w := by
  have h := cntSegs_ge_three hw; unfold cntSegs cntWalls at *; omega

lemma cntLen_ge_pow {w : ℕ} (hw : 1 ≤ w) : 2 ^ w ≤ cntLen w := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  unfold cntLen cntSegs
  have hmul : (2 * 2 ^ w - 1) * 2 ≤ (2 * 2 ^ w - 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

def cntSegPar (s : ℕ) : SegPar := decide (s % 2 = 1)
def cntSegVal (s : ℕ) : ℕ := (s + 1) / 2

def cntSegBit (w s r : ℕ) : Bool :=
  if cntSegPar s then natBit (cntSegVal s) r else natBit (cntSegVal s) (w - 1 - r)

def cntWallTau (m : ℕ) : WallType := decide (m % 2 = 0)

def cntWallCar (m k : ℕ) : Bool :=
  if cntWallTau m then natCarry (cntSegVal m) k else false

def cntLBit (w m k : ℕ) : Bool := cntSegBit w m (w - 1 - k)
def cntRBit (w m k : ℕ) : Bool := cntSegBit w (m + 1) k

lemma cntWallTau_leftPar (m : ℕ) : leftPar (cntWallTau m) = cntSegPar m := by
  unfold leftPar cntWallTau cntSegPar
  have : m % 2 < 2 := Nat.mod_lt m (by omega)
  by_cases h : m % 2 = 0
  · simp [h]
  · simp [h]; omega

lemma cntWallTau_rightPar (m : ℕ) : rightPar (cntWallTau m) = cntSegPar (m + 1) := by
  unfold rightPar cntWallTau cntSegPar
  have : m % 2 < 2 := Nat.mod_lt m (by omega)
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : (m + 1) % 2 = 0 := by omega
    simp [h, h0]

lemma cntWallCar_zero (m : ℕ) : cntWallCar m 0 = c0Wall (cntWallTau m) := by
  unfold cntWallCar c0Wall
  cases cntWallTau m <;> simp [natCarry_zero]

lemma c0Par_leftPar (τ : WallType) : c0Par (leftPar τ) = c0Wall τ := by
  cases τ <;> rfl

lemma cntRBit_eq_xor {w m k : ℕ} (hk : k < w) :
    cntRBit w m k = xor (cntLBit w m k) (cntWallCar m k) := by
  unfold cntRBit cntLBit cntSegBit cntWallCar cntWallTau cntSegPar cntSegVal
  have hm : m % 2 < 2 := Nat.mod_lt m (by omega)
  by_cases h0 : m % 2 = 0
  · have h1 : (m + 1) % 2 = 1 := by omega
    have hsub : w - 1 - (w - 1 - k) = k := by omega
    have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
    simp [h0, h1, hsub, hdiv, natBit_succ]
  · have hm1 : m % 2 = 1 := by omega
    have h2 : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
    simp [hm1, h2, hdiv]

lemma cntWallCar_succ {w m k : ℕ} (hk : k < w) :
    cntWallCar m (k + 1) = (cntLBit w m k && cntWallCar m k) := by
  unfold cntWallCar cntLBit cntSegBit cntWallTau cntSegPar cntSegVal
  have hm : m % 2 < 2 := Nat.mod_lt m (by omega)
  by_cases h0 : m % 2 = 0
  · have hsub : w - 1 - (w - 1 - k) = k := by omega
    simp [h0, hsub, natCarry_succ]
  · simp [h0]

lemma cntWallCar_top {w m : ℕ} (hw : 1 ≤ w) (hm : m < cntWalls w) :
    cntWallCar m w = false := by
  unfold cntWallCar cntWallTau cntSegVal
  by_cases h0 : m % 2 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    unfold natCarry
    have h2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    have hm_bound : m < 2 * 2 ^ w - 2 := hm
    have hlt : (m + 1) / 2 < 2 ^ w - 1 := by omega
    rw [Nat.mod_eq_of_lt (by omega : (m + 1) / 2 < 2 ^ w)]
    exact decide_eq_false (by omega)
  · simp [h0]

/-! #### Single-Wall Zone Rendering & Multi-Wall `renderConfig` -/

def wallCell {w : ℕ} (m : ℕ) : ZipClock w → ZipWall
  | .rest => .rest (cntWallTau m)
  | .toR k pos =>
    let a := k.val + 1
    let hr := decide (k.val ≠ 0)
    if pos.val < a then .gt (cntWallTau m) hr
    else if pos.val = a then .toR (cntWallTau m) hr (cntLBit w m k.val) (cntWallCar m k.val)
    else .lt (cntWallTau m)
  | .toL k pos =>
    let a := k.val + 1
    if pos.val < a then .gt (cntWallTau m) true
    else if pos.val = a then .toL (cntWallTau m) (cntWallCar m (k.val + 1))
    else .lt (cntWallTau m)
  | .endW pos =>
    if pos.val < w then .gt (cntWallTau m) true
    else if pos.val = w then .endW (cntWallTau m)
    else .lt (cntWallTau m)

def leftCell {w : ℕ} (m : ℕ) (c : ZipClock w) (d : ℕ) : ZipCtrl :=
  let pL := leftPar (cntWallTau m)
  let f := decide (d = 1)
  let u := cntLBit w m (d - 1)
  match c with
  | .rest => .uCell pL u
  | .toR k pos =>
    let o := decide (d = k.val + 1)
    let j := k.val + 1 - d
    if j < pos.val then .klLt pL f o u
    else if j = pos.val then .hlToR pL f o u (cntLBit w m k.val) (cntWallCar m k.val)
    else .klGt pL f u
  | .toL k pos =>
    let o := decide (d = k.val + 1)
    let j := k.val + 1 - d
    if j < pos.val then .klLt pL f o u
    else if j = pos.val then .hlToL pL f o u (cntWallCar m (k.val + 1))
    else .klGt pL f u
  | .endW pos =>
    let o := decide (d = w)
    let j := w - d
    if j < pos.val then .klLt pL f o u
    else if j = pos.val then .hlEnd pL f o u
    else .klGt pL f u

def rightCell {w : ℕ} (m : ℕ) (c : ZipClock w) (r : ℕ) : ZipCtrl :=
  let pR := rightPar (cntWallTau m)
  let v := cntRBit w m r
  let cin := cntWallCar m r
  match c with
  | .rest => .uCell pR v
  | .toR k pos =>
    let o := decide (r + 1 = k.val)
    let j := k.val + 1 + r + 1
    if j < pos.val then .krLt pR v cin
    else if j = pos.val then .hrToR pR o v cin (cntLBit w m k.val) (cntWallCar m k.val)
    else .krGt pR o v cin
  | .toL k pos =>
    let o := decide (r + 1 = k.val + 1)
    let j := k.val + 1 + r + 1
    if j < pos.val then .krLt pR v cin
    else if j = pos.val then .hrToL pR o v cin (cntWallCar m (k.val + 1))
    else .krGt pR o v cin
  | .endW pos =>
    let o := decide (r + 1 = w)
    let j := w + r + 1
    if j < pos.val then .krLt pR v cin
    else if j = pos.val then .hrEnd pR o v cin
    else .krGt pR o v cin

lemma wallCell_tau {w : ℕ} (m : ℕ) (c : ZipClock w) : (wallCell m c).tau = cntWallTau m := by
  cases c <;> (simp only [wallCell]; try split_ifs) <;> rfl

lemma leftCell_par {w : ℕ} (m : ℕ) (c : ZipClock w) (d : ℕ) :
    (leftCell m c d).par = cntSegPar m := by
  rw [← cntWallTau_leftPar m]
  cases c <;> (simp only [leftCell]; try split_ifs) <;> rfl

lemma rightCell_par {w : ℕ} (m : ℕ) (c : ZipClock w) (r : ℕ) :
    (rightCell m c r).par = cntSegPar (m + 1) := by
  rw [← cntWallTau_rightPar m]
  cases c <;> (simp only [rightCell]; try split_ifs) <;> rfl

/-- Non-overlapping footprint predicate for a multi-wall clock tuple `ts`
    (with wall `0` never entering `endW`, since it has no left flanking wall). -/
def ValidClocks (w : ℕ) (ts : Fin (cntWalls w) → ZipClock w) : Prop :=
  (∀ (m : Fin (cntWalls w)) (hm : m.val + 1 < cntWalls w),
    (ts m).b + (ts ⟨m.val + 1, hm⟩).a ≤ w) ∧
  (∀ (m : Fin (cntWalls w)) (pos : Fin (2 * w + 1)), ts m = .endW pos → 0 < m.val)

/-- Body cell at segment `s` and offset `r < w`. -/
def renderBody (w : ℕ) (ts : Fin (cntWalls w) → ZipClock w) (s r : ℕ) : ZipCtrl :=
  if 0 < s then
    if hLw : s - 1 < cntWalls w then
      if r < (ts ⟨s - 1, hLw⟩).b then
        rightCell (s - 1) (ts ⟨s - 1, hLw⟩) r
      else if hR : s < cntWalls w then
        if w - r ≤ (ts ⟨s, hR⟩).a then leftCell s (ts ⟨s, hR⟩) (w - r)
        else .uCell (cntSegPar s) (cntSegBit w s r)
      else .uCell (cntSegPar s) (cntSegBit w s r)
    else .uCell (cntSegPar s) (cntSegBit w s r)
  else if hR : s < cntWalls w then
    if w - r ≤ (ts ⟨s, hR⟩).a then leftCell s (ts ⟨s, hR⟩) (w - r)
    else .uCell (cntSegPar s) (cntSegBit w s r)
  else .uCell (cntSegPar s) (cntSegBit w s r)

/-- Full rendered configuration on `Fin (cntLen w)` from clock tuple `ts`. -/
def renderConfig (w : ℕ) (ts : Fin (cntWalls w) → ZipClock w) (i : Fin (cntLen w)) : ZipSym :=
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  if r = w then
    if hs : s < cntWalls w then Sum.inl (wallCell s (ts ⟨s, hs⟩))
    else Sum.inl (.rest (cntWallTau s))
  else
    Sum.inr (renderBody w ts s r)

def updateClock {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (m : Fin (cntWalls w))
    (c : ZipClock w) : Fin (cntWalls w) → ZipClock w :=
  fun m' => if m' = m then c else ts m'

lemma renderConfig_isLeft {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (i : Fin (cntLen w)) :
    (renderConfig w ts i).isLeft = periodicMask w (cntSegs w) i := by
  unfold renderConfig periodicMask
  dsimp only
  split_ifs with h1 h2 <;> simp [h1]

/-! #### Local Allowedness Lemmas for Single-Wall Zones & Boundaries -/

lemma leftCell_outer_ok {w m : ℕ} (hw : 1 ≤ w) (hm : m < cntWalls w) (c : ZipClock w)
    (ha : 1 ≤ c.a) (afterWall : Bool) (hwall : afterWall = decide (c.a = w)) :
    (leftCell m c c.a).isLOuterOk afterWall = true := by
  cases c with
  | rest => simp [ZipClock.a] at ha
  | toR k pos =>
    simp only [leftCell, ZipClock.a, Nat.sub_self, decide_true]
    split_ifs with h1 h2
    · simp [ZipCtrl.isLOuterOk]
    · simp only [ZipCtrl.isLOuterOk, Bool.true_and, c0Par_leftPar]
      have hsub : k.val + 1 - 1 = k.val := by omega
      rw [hsub, beq_self_eq_true, Bool.true_and]
      by_cases hk0 : k.val = 0
      · simp [hk0, cntWallCar_zero]
      · simp [hk0]
    · omega
  | toL k pos =>
    simp only [leftCell, ZipClock.a, Nat.sub_self, decide_true]
    split_ifs with h1 h2
    · simp [ZipCtrl.isLOuterOk]
    · simp only [ZipCtrl.isLOuterOk, Bool.true_and]
      cases afterWall
      · simp
      · have hkw : k.val + 1 = w := of_decide_eq_true hwall.symm
        rw [hkw, cntWallCar_top hw hm]; rfl
    · omega
  | endW pos =>
    simp only [leftCell, ZipClock.a, Nat.sub_self, decide_true] at hwall ⊢
    split_ifs with h1 h2
    · simp [ZipCtrl.isLOuterOk]
    · simp [ZipCtrl.isLOuterOk, hwall]
    · omega

lemma rightCell_outer_ok {w m : ℕ} (c : ZipClock w)
    (hb : 1 ≤ c.b) (beforeWall : Bool) (hwall : beforeWall = decide (c.b = w)) :
    (rightCell m c (c.b - 1)).isROuterOk beforeWall = true := by
  cases c with
  | rest => simp [ZipClock.b] at hb
  | toR k pos =>
    dsimp [ZipClock.b] at hb hwall ⊢
    have hlt : k.val < w := k.isLt
    have hbw : beforeWall = false := by rw [hwall]; exact decide_eq_false (by omega)
    have hj_ge : k.val + 1 + (k.val - 1) + 1 = 2 * k.val + 1 := by omega
    have hpos_le : pos.val ≤ 2 * k.val + 1 := by have := pos.isLt; omega
    simp only [rightCell, show k.val - 1 + 1 = k.val by omega, decide_true]
    split_ifs with h1 h2
    · omega
    · simp [ZipCtrl.isROuterOk, hbw]
    · simp [ZipCtrl.isROuterOk]
  | toL k pos =>
    dsimp [ZipClock.b] at hb hwall ⊢
    have hj_eq : k.val + 1 + (k.val + 1 - 1) + 1 = 2 * k.val + 2 := by omega
    have hpos_le : pos.val ≤ 2 * k.val + 2 := by have := pos.isLt; omega
    simp only [rightCell, decide_true]
    split_ifs with h1 h2
    · omega
    · simp only [ZipCtrl.isROuterOk, Bool.true_and, beq_iff_eq]
      rw [cntWallCar_succ k.isLt, cntRBit_eq_xor k.isLt]
      cases cntLBit w m k.val <;> cases cntWallCar m k.val <;> rfl
    · simp [ZipCtrl.isROuterOk]
  | endW pos =>
    dsimp [ZipClock.b] at hb hwall ⊢
    have hbw : beforeWall = true := by rw [hwall]; simp
    have hj_eq : w + (w - 1) + 1 = 2 * w := by omega
    have hpos_le : pos.val ≤ 2 * w := by have := pos.isLt; omega
    simp only [rightCell, show w - 1 + 1 = w by omega, decide_true]
    split_ifs with h1 h2
    · omega
    · simp [ZipCtrl.isROuterOk, hbw]
    · simp [ZipCtrl.isROuterOk]

lemma leftCell_adj_allowed {w m : ℕ} (c : ZipClock w) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d + 1 ≤ c.a) :
    zipAllowed (Sum.inr (leftCell m c (d + 1))) (Sum.inr (leftCell m c d)) = true := by
  cases c with
  | rest => simp [ZipClock.a] at hd2
  | toR k pos =>
    dsimp [ZipClock.a] at hd2 ⊢
    have hne1 : d + 1 ≠ 1 := by omega
    have hne_a : d ≠ k.val + 1 := by omega
    simp only [leftCell, hne1, hne_a, decide_false]
    split_ifs <;> simp [zipAllowed, ZipCtrl.par] <;> omega
  | toL k pos =>
    dsimp [ZipClock.a] at hd2 ⊢
    have hne1 : d + 1 ≠ 1 := by omega
    have hne_a : d ≠ k.val + 1 := by omega
    simp only [leftCell, hne1, hne_a, decide_false]
    split_ifs <;> simp [zipAllowed, ZipCtrl.par] <;> omega
  | endW pos =>
    dsimp [ZipClock.a] at hd2 ⊢
    have hne1 : d + 1 ≠ 1 := by omega
    have hne_a : d ≠ w := by omega
    simp only [leftCell, hne1, hne_a, decide_false]
    split_ifs <;> simp [zipAllowed, ZipCtrl.par] <;> omega

lemma rightCell_adj_allowed {w m : ℕ} (c : ZipClock w) {r : ℕ} (hr : r + 1 < c.b) :
    zipAllowed (Sum.inr (rightCell m c r)) (Sum.inr (rightCell m c (r + 1))) = true := by
  cases c with
  | rest => simp [ZipClock.b] at hr
  | toR k pos =>
    dsimp only [ZipClock.b, rightCell, ZipClock.a] at hr ⊢
    have hne : r + 1 ≠ k.val := by omega
    rw [decide_eq_false hne]
    split_ifs <;> first | (simp [zipAllowed]; done) | omega
  | toL k pos =>
    dsimp only [ZipClock.b, rightCell, ZipClock.a] at hr ⊢
    have hne : r + 1 ≠ k.val + 1 := by omega
    rw [decide_eq_false hne]
    split_ifs <;> first | (simp [zipAllowed]; done) | omega
  | endW pos =>
    dsimp only [ZipClock.b, rightCell, ZipClock.a] at hr ⊢
    have hne : r + 1 ≠ w := by omega
    rw [decide_eq_false hne]
    split_ifs <;> first | (simp [zipAllowed]; done) | omega

lemma left_wall_allowed {w m : ℕ} (c : ZipClock w) (ha : 1 ≤ c.a) :
    zipAllowed (Sum.inr (leftCell m c 1)) (Sum.inl (wallCell m c)) = true := by
  cases c with
  | rest => simp [ZipClock.a] at ha
  | toR k pos =>
    dsimp only [ZipClock.a, leftCell, wallCell] at ha ⊢
    by_cases hk0 : k.val = 0
    · rw [decide_eq_true (show (1 : ℕ) = k.val + 1 by omega), decide_eq_false (show ¬ k.val ≠ 0 by omega)]
      split_ifs <;> first | (simp [zipAllowed]; done) | omega
    · rw [decide_eq_false (show (1 : ℕ) ≠ k.val + 1 by omega), decide_eq_true hk0]
      split_ifs <;> first | (simp [zipAllowed]; done) | omega
  | toL k pos =>
    dsimp only [ZipClock.a, leftCell, wallCell] at ha ⊢
    split_ifs <;> first | (simp [zipAllowed]; done) | omega
  | endW pos =>
    dsimp only [ZipClock.a, leftCell, wallCell] at ha ⊢
    split_ifs <;> first | (simp [zipAllowed]; done) | omega

lemma wall_right_allowed {w m : ℕ} (c : ZipClock w) (hb : 1 ≤ c.b) :
    zipAllowed (Sum.inl (wallCell m c)) (Sum.inr (rightCell m c 0)) = true := by
  cases c with
  | rest => simp [ZipClock.b] at hb
  | toR k pos =>
    dsimp only [ZipClock.b, wallCell, rightCell, ZipClock.a] at hb ⊢
    have hk0 : k.val ≠ 0 := by omega
    rw [decide_eq_true hk0]
    split_ifs <;> first | (simp [zipAllowed]; done) | omega
  | toL k pos =>
    dsimp only [ZipClock.b, wallCell, rightCell, ZipClock.a] at hb ⊢
    split_ifs <;> first | (simp [zipAllowed]; done) | omega
  | endW pos =>
    dsimp only [ZipClock.b, wallCell, rightCell, ZipClock.a] at hb ⊢
    split_ifs <;> first | (simp [zipAllowed]; done) | omega

lemma wall_b0_cases {w m : ℕ} (hw : 1 ≤ w) (c : ZipClock w) (hb : c.b = 0) :
    wallCell m c = .rest (cntWallTau m) ∨
    wallCell m c = .gt (cntWallTau m) false ∨
    wallCell m c = .toR (cntWallTau m) false (cntLBit w m 0) (cntWallCar m 0) := by
  cases c with
  | rest => left; rfl
  | toR k pos =>
    have hk0 : k.val = 0 := hb
    have hpos_le : pos.val ≤ 1 := by have := pos.isLt; omega
    dsimp only [wallCell]
    rw [decide_eq_false (show ¬ k.val ≠ 0 by omega)]
    split_ifs with h1 h2
    · right; left; rfl
    · right; right; simp [hk0]
    · exfalso; omega
  | toL k pos => simp [ZipClock.b] at hb
  | endW pos => simp [ZipClock.b] at hb; omega

lemma wall_b0_u_allowed {w m : ℕ} (hw : 1 ≤ w) (c : ZipClock w) (hb : c.b = 0) :
    zipAllowed (Sum.inl (wallCell m c)) (Sum.inr (.uCell (cntSegPar (m + 1)) (cntSegBit w (m + 1) 0))) = true := by
  rcases wall_b0_cases (m := m) hw c hb with h | h | h <;> rw [h]
  · simp [zipAllowed, ZipWall.tau, ZipCtrl.par, cntWallTau_rightPar]
  · simp [zipAllowed, ZipWall.tau, ZipCtrl.par, cntWallTau_rightPar]
  · simp only [zipAllowed, ZipWall.tau, ZipCtrl.par, cntWallTau_rightPar, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    exact cntRBit_eq_xor hw

lemma wall_b0_left_allowed {w m : ℕ} (hw : 1 ≤ w) (hm1 : m + 1 < cntWalls w)
    (c : ZipClock w) (hb : c.b = 0) (cR : ZipClock w) (haR : cR.a = w) :
    zipAllowed (Sum.inl (wallCell m c)) (Sum.inr (leftCell (m + 1) cR w)) = true := by
  have hok : (leftCell (m + 1) cR cR.a).isLOuterOk true = true :=
    leftCell_outer_ok hw hm1 cR (by omega) true (by simp [haR])
  rw [haR] at hok
  have hpar : (leftCell (m + 1) cR w).par = rightPar (cntWallTau m) := by
    rw [leftCell_par, cntWallTau_rightPar]
  have hnotU : ∀ p u, leftCell (m + 1) cR w ≠ .uCell p u := by
    cases cR with
    | rest => simp [ZipClock.a] at haR; omega
    | toR k pos => simp only [leftCell]; split_ifs <;> intro p u h <;> cases h
    | toL k pos => simp only [leftCell]; split_ifs <;> intro p u h <;> cases h
    | endW pos => simp only [leftCell]; split_ifs <;> intro p u h <;> cases h
  rcases wall_b0_cases (m := m) hw c hb with h | h | h <;> rw [h]
  all_goals
    simp only [zipAllowed, ZipWall.tau, hpar, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hl : leftCell (m + 1) cR w
    · exact absurd hl (hnotU _ _)
    all_goals rw [hl] at hok; exact hok

lemma right_u_allowed {w m : ℕ} (c : ZipClock w) (hb1 : 1 ≤ c.b) (hblt : c.b < w) :
    zipAllowed (Sum.inr (rightCell m c (c.b - 1)))
      (Sum.inr (.uCell (cntSegPar (m + 1)) (cntSegBit w (m + 1) c.b))) = true := by
  cases c with
  | rest => simp [ZipClock.b] at hb1
  | toR k pos =>
    dsimp only [ZipClock.b, rightCell, ZipClock.a] at hb1 ⊢
    have hj : k.val + 1 + (k.val - 1) + 1 = 2 * k.val + 1 := by omega
    have hpos_le : pos.val ≤ 2 * k.val + 1 := by have := pos.isLt; omega
    rw [decide_eq_true (show k.val - 1 + 1 = k.val by omega)]
    split_ifs with h1 h2
    · omega
    · simp only [zipAllowed, ZipCtrl.par, cntWallTau_rightPar, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq]
      exact cntRBit_eq_xor k.isLt
    · simp [zipAllowed, cntWallTau_rightPar]
  | toL k pos =>
    dsimp only [ZipClock.b, rightCell, ZipClock.a] at hb1 ⊢
    have hj : k.val + 1 + (k.val + 1 - 1) + 1 = 2 * k.val + 2 := by omega
    have hpos_le : pos.val ≤ 2 * k.val + 2 := by have := pos.isLt; omega
    rw [decide_eq_true (show k.val + 1 - 1 + 1 = k.val + 1 by omega)]
    split_ifs with h1 h2
    · omega
    · simp only [zipAllowed, ZipCtrl.par, cntWallTau_rightPar, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hsub : k.val + 1 - 1 = k.val := Nat.add_sub_cancel k.val 1
      rw [hsub, cntWallCar_succ k.isLt, cntRBit_eq_xor k.isLt]
      have hne : ((cntLBit w m k.val && cntWallCar m k.val) !=
          (!(xor (cntLBit w m k.val) (cntWallCar m k.val)) && cntWallCar m k.val)) = false := by
        cases cntLBit w m k.val <;> cases cntWallCar m k.val <;> rfl
      simp [hne]
    · simp [zipAllowed, cntWallTau_rightPar]
  | endW pos => simp [ZipClock.b] at hblt

lemma right_left_allowed {w m : ℕ} (hw : 1 ≤ w) (hm1 : m + 1 < cntWalls w)
    (cL cR : ZipClock w) (hb1 : 1 ≤ cL.b) (ha1 : 1 ≤ cR.a) (hsum : cL.b + cR.a = w) :
    zipAllowed (Sum.inr (rightCell m cL (cL.b - 1))) (Sum.inr (leftCell (m + 1) cR cR.a)) = true := by
  have hokL := rightCell_outer_ok (m := m) cL hb1 false (by simp [show cL.b ≠ w by omega])
  have hokR := leftCell_outer_ok hw hm1 cR ha1 false (by simp [show cR.a ≠ w by omega])
  have hpar : (rightCell m cL (cL.b - 1)).par = (leftCell (m + 1) cR cR.a).par := by
    rw [rightCell_par, leftCell_par]
  have hnotU : ∀ p u, leftCell (m + 1) cR cR.a ≠ .uCell p u := by
    cases cR with
    | rest => simp [ZipClock.a] at ha1
    | toR k pos => simp only [leftCell]; split_ifs <;> intro p u h <;> cases h
    | toL k pos => simp only [leftCell]; split_ifs <;> intro p u h <;> cases h
    | endW pos => simp only [leftCell]; split_ifs <;> intro p u h <;> cases h
  simp only [zipAllowed, hpar, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases hr : rightCell m cL (cL.b - 1) with
  | krGt _ o _ _ =>
    rw [hr] at hokL; simp [ZipCtrl.isROuterOk] at hokL; subst hokL
    cases hl : leftCell (m + 1) cR cR.a
    · exact absurd hl (hnotU _ _)
    all_goals rw [hl] at hokR; exact hokR
  | hrToR _ o _ _ _ _ =>
    rw [hr] at hokL; simp [ZipCtrl.isROuterOk] at hokL; subst hokL
    cases hl : leftCell (m + 1) cR cR.a
    · exact absurd hl (hnotU _ _)
    all_goals rw [hl] at hokR; exact hokR
  | hrToL _ o v cin cc =>
    rw [hr] at hokL; simp [ZipCtrl.isROuterOk] at hokL
    rcases hokL with ⟨ho, hcc⟩; subst ho
    have hne : (cc != (!v && cin)) = false := by simp [hcc]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases hl : leftCell (m + 1) cR cR.a
    · exact absurd hl (hnotU _ _)
    all_goals rw [hl] at hokR; exact hokR
  | _ =>
    rw [hr] at hokL; simp [ZipCtrl.isROuterOk] at hokL

/-- Every adjacent pair in `renderConfig w ts` (for valid clocks `ts`) is `zipAllowed`. -/
theorem renderConfig_allowed {w : ℕ} (hw : 1 ≤ w)
    (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) :
    zipAllowed (renderConfig w ts i) (renderConfig w ts ⟨i.val + 1, hi⟩) = true := by
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  have hdiv_lt : s < cntSegs w := by
    have h1 : i.val < cntSegs w * (w + 1) := by have := i.isLt; unfold cntLen at this; omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr_le : r ≤ w := by have := Nat.mod_lt i.val (show 0 < w + 1 by omega); omega
  have hw1 : cntWalls w + 1 = cntSegs w := cntWalls_add_one hw
  have hdm : (w + 1) * s + r = i.val := Nat.div_add_mod i.val (w + 1)
  by_cases hrw : r = w
  · -- Geom 1: `i` is wall `s`, `i + 1` is body `(s + 1, 0)`!
    have hs_lt : s < cntWalls w := by
      by_contra hge
      have hseq : s = cntWalls w := by omega
      have hilen : i.val + 1 = cntSegs w * (w + 1) := by
        have : (cntWalls w + 1) * (w + 1) = cntWalls w * (w + 1) + (w + 1) := by ring
        rw [← hw1]; nlinarith
      unfold cntLen at hi; omega
    have hdiv1 : (i.val + 1) / (w + 1) = s + 1 := by
      have heq : i.val + 1 = (w + 1) * (s + 1) := by nlinarith
      rw [heq, Nat.mul_div_right _ (by omega)]
    have hmod1 : (i.val + 1) % (w + 1) = 0 := by
      have heq : i.val + 1 = (w + 1) * (s + 1) := by nlinarith
      rw [heq, Nat.mul_mod_right]
    have h0w : (0 : ℕ) ≠ w := by omega
    have hs1pos : 0 < s + 1 := Nat.succ_pos s
    have hsub1 : s + 1 - 1 = s := Nat.add_sub_cancel s 1
    simp only [renderConfig, show i.val / (w + 1) = s from rfl, show i.val % (w + 1) = r from rfl,
      hrw, ↓reduceIte, hs_lt, ↓reduceDIte, hdiv1, hmod1, h0w, renderBody, hs1pos, hsub1]
    by_cases hb0 : 0 < (ts ⟨s, hs_lt⟩).b
    · simp only [hb0, ↓reduceIte]
      exact wall_right_allowed (ts ⟨s, hs_lt⟩) hb0
    · have hb_eq : (ts ⟨s, hs_lt⟩).b = 0 := by omega
      simp only [hb0, ↓reduceIte]
      by_cases hs1 : s + 1 < cntWalls w
      · simp only [hs1, ↓reduceDIte, Nat.sub_zero]
        by_cases haR : w ≤ (ts ⟨s + 1, hs1⟩).a
        · have haEq : (ts ⟨s + 1, hs1⟩).a = w := le_antisymm (ts ⟨s + 1, hs1⟩).a_le haR
          simp only [haR, ↓reduceIte]
          exact wall_b0_left_allowed hw hs1 (ts ⟨s, hs_lt⟩) hb_eq (ts ⟨s + 1, hs1⟩) haEq
        · simp only [haR, ↓reduceIte]
          exact wall_b0_u_allowed hw (ts ⟨s, hs_lt⟩) hb_eq
      · simp only [hs1, ↓reduceDIte]
        exact wall_b0_u_allowed hw (ts ⟨s, hs_lt⟩) hb_eq
  · have hr_lt : r < w := by omega
    have hdiv1 : (i.val + 1) / (w + 1) = s := by
      have heq : i.val + 1 = (r + 1) + (w + 1) * s := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r + 1 < w + 1), zero_add]
    have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
      have heq : i.val + 1 = (r + 1) + (w + 1) * s := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
    by_cases hrw1 : r + 1 = w
    · -- Geom 2: `i` is body `(s, w - 1)`, `i + 1` is wall `s`!
      have hs_lt : s < cntWalls w := by
        by_contra hge
        have hseq : s = cntWalls w := by omega
        have hilen : i.val + 1 = cntSegs w * (w + 1) - 1 := by
          have h1 : (cntWalls w + 1) * (w + 1) = cntWalls w * (w + 1) + (w + 1) := by ring
          have h2 : cntSegs w * (w + 1) = (cntWalls w + 1) * (w + 1) := by rw [hw1]
          have hcomm : (w + 1) * s = cntWalls w * (w + 1) := by rw [hseq, mul_comm]
          omega
        unfold cntLen at hi; omega
      simp only [renderConfig, show i.val / (w + 1) = s from rfl, show i.val % (w + 1) = r from rfl,
        hrw, ↓reduceIte, hdiv1, hmod1, hrw1, hs_lt, ↓reduceDIte, renderBody]
      have hwr : w - r = 1 := by omega
      by_cases hspos : 0 < s
      · have hs1 : s - 1 < cntWalls w := by omega
        simp only [hspos, hs1, ↓reduceDIte]
        by_cases hrb : r < (ts ⟨s - 1, hs1⟩).b
        · have hb_eq : (ts ⟨s - 1, hs1⟩).b = w := by have := (ts ⟨s - 1, hs1⟩).b_le; omega
          have hsum := hts.1 ⟨s - 1, hs1⟩ (by dsimp; omega)
          have hidx_eq : (⟨s - 1 + 1, by omega⟩ : Fin (cntWalls w)) = ⟨s, hs_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hidx_eq] at hsum
          have ha0 : (ts ⟨s, hs_lt⟩).a = 0 := by omega
          have hrest : ts ⟨s, hs_lt⟩ = .rest := by
            cases hc : ts ⟨s, hs_lt⟩ with
            | rest => rfl
            | toR k _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
            | toL k _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
            | endW _ => rw [hc] at ha0; simp [ZipClock.a] at ha0; omega
          simp only [hrb, ↓reduceIte, hrest, wallCell]
          have hr_eq : r = (ts ⟨s - 1, hs1⟩).b - 1 := by omega
          rw [hr_eq]
          have hok := rightCell_outer_ok (m := s - 1) (ts ⟨s - 1, hs1⟩) (by omega) true (by simp [hb_eq])
          have hpar : (rightCell (s - 1) (ts ⟨s - 1, hs1⟩) ((ts ⟨s - 1, hs1⟩).b - 1)).par =
              leftPar (cntWallTau s) := by
            rw [rightCell_par, cntWallTau_leftPar, show s - 1 + 1 = s by omega]
          have hnotU : ∀ p u, rightCell (s - 1) (ts ⟨s - 1, hs1⟩) ((ts ⟨s - 1, hs1⟩).b - 1) ≠ .uCell p u := by
            cases hc : ts ⟨s - 1, hs1⟩ with
            | rest => rw [hc] at hb_eq; simp [ZipClock.b] at hb_eq; omega
            | toR _ _ => simp only [rightCell]; split_ifs <;> intro p u h <;> cases h
            | toL _ _ => simp only [rightCell]; split_ifs <;> intro p u h <;> cases h
            | endW _ => simp only [rightCell]; split_ifs <;> intro p u h <;> cases h
          simp only [zipAllowed, ZipWall.tau, hpar, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          cases hrc : rightCell (s - 1) (ts ⟨s - 1, hs1⟩) ((ts ⟨s - 1, hs1⟩).b - 1)
          · exact absurd hrc (hnotU _ _)
          all_goals rw [hrc] at hok; exact hok
        · simp only [hrb, ↓reduceIte, hwr]
          by_cases ha1 : 1 ≤ (ts ⟨s, hs_lt⟩).a
          · simp only [ha1, ↓reduceIte]; exact left_wall_allowed (ts ⟨s, hs_lt⟩) ha1
          · have ha0 : (ts ⟨s, hs_lt⟩).a = 0 := by omega
            have hrest : ts ⟨s, hs_lt⟩ = .rest := by
              cases hc : ts ⟨s, hs_lt⟩ with
              | rest => rfl
              | toR _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
              | toL _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
              | endW _ => rw [hc] at ha0; simp [ZipClock.a] at ha0; omega
            simp [hrest, wallCell, ZipClock.a, zipAllowed, ZipWall.tau, ZipCtrl.par, cntWallTau_leftPar]
      · simp only [hspos, hwr]
        by_cases ha1 : 1 ≤ (ts ⟨s, hs_lt⟩).a
        · simp only [ha1, ↓reduceIte]; exact left_wall_allowed (ts ⟨s, hs_lt⟩) ha1
        · have ha0 : (ts ⟨s, hs_lt⟩).a = 0 := by omega
          have hrest : ts ⟨s, hs_lt⟩ = .rest := by
            cases hc : ts ⟨s, hs_lt⟩ with
            | rest => rfl
            | toR _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
            | toL _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
            | endW _ => rw [hc] at ha0; simp [ZipClock.a] at ha0; omega
          simp [hrest, wallCell, ZipClock.a, zipAllowed, ZipWall.tau, ZipCtrl.par, cntWallTau_leftPar]
    · -- Geom 3: Both `(s, r)` and `(s, r + 1)` are body cells inside segment `s`!
      have hr1_lt : r + 1 < w := by omega
      simp only [renderConfig, show i.val / (w + 1) = s from rfl, show i.val % (w + 1) = r from rfl,
        hrw, ↓reduceIte, hdiv1, hmod1, hrw1, renderBody]
      by_cases hL_act : 0 < s ∧ ∃ (hs1 : s - 1 < cntWalls w), r < (ts ⟨s - 1, hs1⟩).b
      · rcases hL_act with ⟨hspos, hs1, hrb⟩
        simp only [hspos, hs1, ↓reduceDIte, hrb, ↓reduceIte]
        by_cases hr1b : r + 1 < (ts ⟨s - 1, hs1⟩).b
        · simp only [hr1b, ↓reduceIte]
          exact rightCell_adj_allowed (ts ⟨s - 1, hs1⟩) hr1b
        · have hb_eq : (ts ⟨s - 1, hs1⟩).b = r + 1 := by omega
          have hr_eq : r = (ts ⟨s - 1, hs1⟩).b - 1 := by omega
          simp only [hr1b, ↓reduceIte]
          by_cases hs_lt : s < cntWalls w
          · simp only [hs_lt, ↓reduceDIte]
            by_cases haR : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a
            · simp only [haR, ↓reduceIte]
              have hsum := hts.1 ⟨s - 1, hs1⟩ (by dsimp; omega)
              have hidx_eq : (⟨s - 1 + 1, by omega⟩ : Fin (cntWalls w)) = ⟨s, hs_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx_eq] at hsum
              have ha_eq : w - (r + 1) = (ts ⟨s, hs_lt⟩).a := by omega
              have hs_eq : (s - 1) + 1 = s := by omega
              rw [ha_eq, hr_eq]
              simpa [hs_eq] using right_left_allowed (m := s - 1) hw (by omega)
                (ts ⟨s - 1, hs1⟩) (ts ⟨s, hs_lt⟩) (by omega) (by omega) (by omega)
            · simp only [haR, ↓reduceIte]
              have hs_eq : (s - 1) + 1 = s := by omega
              rw [← hb_eq, hr_eq]
              simpa [hs_eq] using right_u_allowed (m := s - 1) (ts ⟨s - 1, hs1⟩) (by omega) (by omega)
          · simp only [hs_lt, ↓reduceDIte]
            have hs_eq : (s - 1) + 1 = s := by omega
            rw [← hb_eq, hr_eq]
            simpa [hs_eq] using right_u_allowed (m := s - 1) (ts ⟨s - 1, hs1⟩) (by omega) (by omega)
      · have hnotL1 : ∀ (hspos : 0 < s) (hs1 : s - 1 < cntWalls w), ¬ (r < (ts ⟨s - 1, hs1⟩).b) := by
          intro hspos hs1 hrb; exact hL_act ⟨hspos, hs1, hrb⟩
        have hnotL2 : ∀ (hspos : 0 < s) (hs1 : s - 1 < cntWalls w), ¬ (r + 1 < (ts ⟨s - 1, hs1⟩).b) := by
          intro hspos hs1 hrb; exact hL_act ⟨hspos, hs1, by omega⟩
        have hsimp : ∀ (r' : ℕ), (∀ (hspos : 0 < s) (hs1 : s - 1 < cntWalls w), ¬ (r' < (ts ⟨s - 1, hs1⟩).b)) →
            renderBody w ts s r' =
              if hR : s < cntWalls w then
                if w - r' ≤ (ts ⟨s, hR⟩).a then leftCell s (ts ⟨s, hR⟩) (w - r')
                else .uCell (cntSegPar s) (cntSegBit w s r')
              else .uCell (cntSegPar s) (cntSegBit w s r') := by
          intro r' hn; unfold renderBody
          by_cases hspos : 0 < s
          · by_cases hs1 : s - 1 < cntWalls w
            · simp [hspos, hs1, hn hspos hs1]
            · simp [hspos, hs1, show ¬ (s < cntWalls w) by omega]
          · simp [hspos]
        change zipAllowed (Sum.inr (renderBody w ts s r)) (Sum.inr (renderBody w ts s (r + 1))) = true
        rw [hsimp r hnotL1, hsimp (r + 1) hnotL2]
        by_cases hs_lt : s < cntWalls w
        · simp only [hs_lt, ↓reduceDIte]
          by_cases ha1 : w - r ≤ (ts ⟨s, hs_lt⟩).a
          · have ha2 : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a := by omega
            simp only [ha1, ha2, ↓reduceIte]
            have hstep : w - r = (w - (r + 1)) + 1 := by omega
            rw [hstep]
            exact leftCell_adj_allowed (ts ⟨s, hs_lt⟩) (by omega) (by omega)
          · simp only [ha1, ↓reduceIte]
            by_cases ha2 : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a
            · simp only [ha2, ↓reduceIte]
              have ha_eq : w - (r + 1) = (ts ⟨s, hs_lt⟩).a := by omega
              rw [ha_eq]
              have hok := leftCell_outer_ok hw hs_lt (ts ⟨s, hs_lt⟩) (by omega) false
                (by simp [show (ts ⟨s, hs_lt⟩).a ≠ w by omega])
              have hpar : (leftCell s (ts ⟨s, hs_lt⟩) (ts ⟨s, hs_lt⟩).a).par = cntSegPar s :=
                leftCell_par s _ _
              simp only [zipAllowed, hpar]
              simp only [ZipCtrl.par, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              cases hl : leftCell s (ts ⟨s, hs_lt⟩) (ts ⟨s, hs_lt⟩).a
              · rfl
              all_goals rw [hl] at hok; exact hok
            · simp [ha2, zipAllowed, ZipCtrl.par]
        · simp [hs_lt, zipAllowed, ZipCtrl.par]

/-! #### Single-Wall Clock Step Invariance (`renderConfig_zipFwd` & `renderConfig_zipBwd`) -/

/-- The symbol that wall `m` at clock `c` would place at site `k` (assuming no overlap). -/
def wallOwnVal (w m : ℕ) (c : ZipClock w) (k : Fin (cntLen w)) : ZipSym :=
  let s := k.val / (w + 1)
  let r := k.val % (w + 1)
  if r = w then
    if s = m then Sum.inl (wallCell m c) else Sum.inl (.rest (cntWallTau s))
  else if s = m then
    if w - r ≤ c.a then Sum.inr (leftCell m c (w - r))
    else Sum.inr (.uCell (cntSegPar m) (cntSegBit w m r))
  else if s = m + 1 then
    if r < c.b then Sum.inr (rightCell m c r)
    else Sum.inr (.uCell (cntSegPar (m + 1)) (cntSegBit w (m + 1) r))
  else
    Sum.inr (.uCell (cntSegPar s) (cntSegBit w s r))

/-- Master decoupling lemma: updating wall `m`'s clock from `ts m` to `c'` leaves `renderConfig`
    unchanged at every site `k` where `wallOwnVal w m c' k = wallOwnVal w m (ts m) k`. -/
lemma renderConfig_updateClock_eq_of_wallOwnVal {w : ℕ}
    (ts : Fin (cntWalls w) → ZipClock w)
    (m : Fin (cntWalls w)) (c' : ZipClock w)
    (k : Fin (cntLen w))
    (hown : wallOwnVal w m.val c' k = wallOwnVal w m.val (ts m) k) :
    renderConfig w (updateClock ts m c') k = renderConfig w ts k := by
  let s := k.val / (w + 1)
  let r := k.val % (w + 1)
  have hown' : wallOwnVal w m.val c' k = wallOwnVal w m.val (ts m) k := hown
  unfold renderConfig updateClock
  dsimp only
  by_cases hrw : r = w
  · simp only [show k.val / (w + 1) = s from rfl, show k.val % (w + 1) = r from rfl, hrw, ↓reduceIte]
    by_cases hs : s < cntWalls w
    · simp only [hs, ↓reduceDIte]
      by_cases hsm : (⟨s, hs⟩ : Fin (cntWalls w)) = m
      · subst hsm
        unfold wallOwnVal at hown'; dsimp only at hown'
        simp only [show k.val / (w + 1) = s from rfl, show k.val % (w + 1) = r from rfl, hrw, ↓reduceIte] at hown'
        simpa using hown'
      · simp [hsm]
    · simp [hs]
  · simp only [show k.val / (w + 1) = s from rfl, show k.val % (w + 1) = r from rfl, hrw, ↓reduceIte]
    congr 1
    unfold renderBody
    by_cases hsm : s = m.val
    · have hsm_lt : s < cntWalls w := by rw [hsm]; exact m.isLt
      have hfin_m : (⟨s, hsm_lt⟩ : Fin (cntWalls w)) = m := Fin.ext hsm
      have hown_m :
          (if w - r ≤ c'.a then leftCell m.val c' (w - r) else .uCell (cntSegPar m.val) (cntSegBit w m.val r)) =
          (if w - r ≤ (ts m).a then leftCell m.val (ts m) (w - r) else .uCell (cntSegPar m.val) (cntSegBit w m.val r)) := by
        unfold wallOwnVal at hown'; dsimp only at hown'
        simp only [show k.val / (w + 1) = s from rfl, show k.val % (w + 1) = r from rfl,
          hrw, hsm, ↓reduceIte] at hown'
        split_ifs at hown' ⊢ <;> exact Sum.inr.inj hown'
      by_cases hspos : 0 < s
      · have hs1 : s - 1 < cntWalls w := by omega
        have hne_prev : (⟨s - 1, hs1⟩ : Fin (cntWalls w)) ≠ m := by
          intro e; have := congr_arg Fin.val e; dsimp at this; omega
        simp only [hspos, hs1, ↓reduceDIte, hne_prev, ↓reduceIte]
        by_cases hrb : r < (ts ⟨s - 1, hs1⟩).b
        · simp [hrb]
        · simp only [hrb, ↓reduceIte, hsm_lt, ↓reduceDIte, hfin_m, ↓reduceIte]
          simpa [hsm] using hown_m
      · simp only [hspos, ↓reduceDIte, hsm_lt, hfin_m, ↓reduceIte]
        simpa [hsm] using hown_m
    · by_cases hsm1 : s = m.val + 1
      · have hspos : 0 < s := by omega
        have hs1 : s - 1 < cntWalls w := by have := m.isLt; omega
        have hfin_m : (⟨s - 1, hs1⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
        have hown_m1 :
            (if r < c'.b then rightCell m.val c' r else .uCell (cntSegPar (m.val + 1)) (cntSegBit w (m.val + 1) r)) =
            (if r < (ts m).b then rightCell m.val (ts m) r else .uCell (cntSegPar (m.val + 1)) (cntSegBit w (m.val + 1) r)) := by
          unfold wallOwnVal at hown'; dsimp only at hown'
          have hdiv_ne : k.val / (w + 1) ≠ m.val := hsm
          have hdiv_eq : k.val / (w + 1) = m.val + 1 := hsm1
          have hmod_ne : k.val % (w + 1) ≠ w := hrw
          simp only [hmod_ne, hdiv_ne, ↓reduceIte] at hown'
          simp only [hdiv_eq, ↓reduceIte] at hown'
          split_ifs at hown' ⊢ <;> exact Sum.inr.inj hown'
        simp only [hspos, hs1, ↓reduceDIte, hfin_m, ↓reduceIte]
        by_cases hb1 : r < c'.b
        · by_cases hb2 : r < (ts m).b
          · simp only [hb1, hb2, ↓reduceIte]
            simp only [hb1, hb2, ↓reduceIte] at hown_m1
            simpa [show s - 1 = m.val by omega] using hown_m1
          · exfalso
            simp only [hb1, hb2, ↓reduceIte] at hown_m1
            cases hc' : c' with
            | rest => rw [hc'] at hb1; simp [ZipClock.b] at hb1
            | toR _ _ => rw [hc'] at hown_m1; simp only [rightCell] at hown_m1; split_ifs at hown_m1
            | toL _ _ => rw [hc'] at hown_m1; simp only [rightCell] at hown_m1; split_ifs at hown_m1
            | endW _ => rw [hc'] at hown_m1; simp only [rightCell] at hown_m1; split_ifs at hown_m1
        · by_cases hb2 : r < (ts m).b
          · exfalso
            simp only [hb1, hb2, ↓reduceIte] at hown_m1
            cases hc : ts m with
            | rest => rw [hc] at hb2; simp [ZipClock.b] at hb2
            | toR _ _ => rw [hc] at hown_m1; simp only [rightCell] at hown_m1; split_ifs at hown_m1
            | toL _ _ => rw [hc] at hown_m1; simp only [rightCell] at hown_m1; split_ifs at hown_m1
            | endW _ => rw [hc] at hown_m1; simp only [rightCell] at hown_m1; split_ifs at hown_m1
          · simp only [hb1, hb2, ↓reduceIte]
            by_cases hs_lt : s < cntWalls w
            · have hne_next : (⟨s, hs_lt⟩ : Fin (cntWalls w)) ≠ m := by
                intro e; have := congr_arg Fin.val e; dsimp at this; omega
              simp [hs_lt, hne_next]
            · simp [hs_lt]
      · by_cases hspos : 0 < s
        · by_cases hs1 : s - 1 < cntWalls w
          · have hne1 : (⟨s - 1, hs1⟩ : Fin (cntWalls w)) ≠ m := by
              intro e; have := congr_arg Fin.val e; dsimp at this; omega
            by_cases hs_lt : s < cntWalls w
            · have hne2 : (⟨s, hs_lt⟩ : Fin (cntWalls w)) ≠ m := by
                intro e; have := congr_arg Fin.val e; dsimp at this; omega
              simp [hspos, hs1, hne1, hs_lt, hne2]
            · simp [hspos, hs1, hne1, hs_lt]
          · simp [hspos, hs1]
        · by_cases hs_lt : s < cntWalls w
          · have hne2 : (⟨s, hs_lt⟩ : Fin (cntWalls w)) ≠ m := by
              intro e; have := congr_arg Fin.val e; dsimp at this; omega
            simp [hspos, hs_lt, hne2]
          · simp [hspos, hs_lt]

/-- ValidClocks preservation helper when updating wall `m` to `c'`. -/
lemma validClocks_updateClock {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (c' : ZipClock w)
    (hL : ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by have := m.isLt; omega⟩).b + c'.a ≤ w)
    (hR : ∀ (hm1 : m.val + 1 < cntWalls w), c'.b + (ts ⟨m.val + 1, hm1⟩).a ≤ w)
    (hEnd : ∀ pos, c' = .endW pos → 0 < m.val) :
    ValidClocks w (updateClock ts m c') := by
  refine ⟨fun m0 hm0 => ?_, fun m0 pos heq => ?_⟩
  · unfold updateClock
    by_cases h1 : m0 = m
    · subst h1
      have hne : (⟨m0.val + 1, hm0⟩ : Fin (cntWalls w)) ≠ m0 := by
        intro e; have := congr_arg Fin.val e; dsimp at this; omega
      simp only [↓reduceIte, hne]
      exact hR hm0
    · by_cases h2 : (⟨m0.val + 1, hm0⟩ : Fin (cntWalls w)) = m
      · have hm0_pos : 0 < m.val := by rw [← h2]; dsimp; omega
        have hm0_eq : m0 = ⟨m.val - 1, by have := m.isLt; omega⟩ := by
          apply Fin.ext; have := congr_arg Fin.val h2; dsimp at this ⊢; omega
        simp only [h1, h2, ↓reduceIte]
        rw [hm0_eq]; exact hL hm0_pos
      · simp only [h1, h2, ↓reduceIte]
        exact hts.1 m0 hm0
  · unfold updateClock at heq
    by_cases h1 : m0 = m
    · subst h1; simp only [↓reduceIte] at heq; exact hEnd pos heq
    · simp only [h1, ↓reduceIte] at heq; exact hts.2 m0 pos heq

/-- Helper: site-index equality from `(div, mod)` decomposition. -/
private lemma fin_eq_of_div_mod {w L : ℕ} {k i : Fin L}
    (hdiv : k.val / (w + 1) = i.val / (w + 1)) (hmod : k.val % (w + 1) = i.val % (w + 1)) : k = i := by
  apply Fin.ext
  have h1 := Nat.div_add_mod k.val (w + 1)
  have h2 := Nat.div_add_mod i.val (w + 1)
  rw [hdiv, hmod] at h1
  omega

/-- Helper: `wallOwnVal` when changing ONLY `pos` inside `.toR`, `.toL`, or `.endW`
    (preserving `a` and `b`) agrees at EVERY site `k` except the old and new head sites! -/
lemma wallOwnVal_same_ab_eq {w m : ℕ} {c c' : ZipClock w}
    (ha : c'.a = c.a) (hb : c'.b = c.b)
    (k : Fin (cntLen w))
    (hW : k.val / (w + 1) = m → k.val % (w + 1) = w → wallCell m c' = wallCell m c)
    (hL : k.val / (w + 1) = m → k.val % (w + 1) < w → w - k.val % (w + 1) ≤ c.a →
      leftCell m c' (w - k.val % (w + 1)) = leftCell m c (w - k.val % (w + 1)))
    (hR : k.val / (w + 1) = m + 1 → k.val % (w + 1) < w → k.val % (w + 1) < c.b →
      rightCell m c' (k.val % (w + 1)) = rightCell m c (k.val % (w + 1))) :
    wallOwnVal w m c' k = wallOwnVal w m c k := by
  unfold wallOwnVal
  dsimp only
  have hrmod : k.val % (w + 1) < w + 1 := Nat.mod_lt _ (by omega)
  by_cases hrw : k.val % (w + 1) = w
  · simp only [hrw, ↓reduceIte]
    split_ifs with hsm
    · exact congrArg Sum.inl (hW hsm hrw)
    · rfl
  · have hrlt : k.val % (w + 1) < w := by omega
    simp only [hrw, ↓reduceIte, ha, hb]
    split_ifs with hsm hle hsm1 hlt
    · exact congrArg Sum.inr (hL hsm hrlt hle)
    · rfl
    · exact congrArg Sum.inr (hR hsm1 hrlt hlt)
    · rfl
    · rfl

private lemma updateClock_idem_rev {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w)
    (m : Fin (cntWalls w)) (c : ZipClock w) :
    updateClock (updateClock ts m c) m (ts m) = ts := by
  funext m'; unfold updateClock; split_ifs with h <;> [subst h; skip] <;> rfl

private lemma setTwo_symm {α : Type*} {L : ℕ} {f g : Fin L → α} {i i1 : Fin L} (_hne : i ≠ i1)
    {x y : α} (h : g = fun k => if k = i then x else if k = i1 then y else f k) :
    f = fun k => if k = i then f i else if k = i1 then f i1 else g k := by
  funext k; rw [h]; split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · simp [h1, h2]

/-- Helper: renderConfig at wall `m` (`i = m * (w + 1) + w`). -/
private lemma renderConfig_at_wall {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w)
    (m : Fin (cntWalls w)) (i : Fin (cntLen w))
    (hdiv : i.val / (w + 1) = m.val) (hmod : i.val % (w + 1) = w) :
    renderConfig w ts i = Sum.inl (wallCell m.val (ts m)) := by
  simp only [renderConfig, hdiv, hmod, ↓reduceIte, m.isLt, ↓reduceDIte, Fin.eta]

/-- Helper: renderConfig in segment `m` when owned by `m` (not owned by `m - 1`). -/
private lemma renderConfig_at_left {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w)
    (hts : ValidClocks w ts) (m : Fin (cntWalls w)) (i : Fin (cntLen w))
    (hdiv : i.val / (w + 1) = m.val) (hmod : i.val % (w + 1) < w)
    (hown : w - i.val % (w + 1) ≤ (ts m).a) :
    renderConfig w ts i = Sum.inr (leftCell m.val (ts m) (w - i.val % (w + 1))) := by
  have hne : i.val % (w + 1) ≠ w := by omega
  simp only [renderConfig, hdiv, hne, ↓reduceIte, renderBody]
  congr 1
  by_cases hm0 : 0 < m.val
  · have hm1 : m.val - 1 < cntWalls w := by have := m.isLt; omega
    have hsum := hts.1 ⟨m.val - 1, hm1⟩ (by dsimp; have := m.isLt; omega)
    have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hsum
    have hnotb : ¬ (i.val % (w + 1) < (ts ⟨m.val - 1, hm1⟩).b) := by omega
    simp only [hm0, hm1, ↓reduceDIte, hnotb, ↓reduceIte, m.isLt, hown, Fin.eta]
  · simp only [hm0, ↓reduceDIte, m.isLt, hown, ↓reduceIte, Fin.eta]

/-- Helper: renderConfig in segment `m + 1` when owned by `m`. -/
private lemma renderConfig_at_right {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w)
    (m : Fin (cntWalls w)) (i : Fin (cntLen w))
    (hdiv : i.val / (w + 1) = m.val + 1) (hmod : i.val % (w + 1) < w)
    (hown : i.val % (w + 1) < (ts m).b) :
    renderConfig w ts i = Sum.inr (rightCell m.val (ts m) (i.val % (w + 1))) := by
  have hne : i.val % (w + 1) ≠ w := by omega
  simp only [renderConfig, hdiv, hne, ↓reduceIte, renderBody,
    show 0 < m.val + 1 by omega, show m.val + 1 - 1 = m.val by omega, m.isLt, ↓reduceDIte,
    Fin.eta, hown]

/-- Helper: renderConfig when unowned (`uCell`) at `(s, r)`. -/
private lemma renderConfig_at_u {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w)
    (i : Fin (cntLen w)) (hmod : i.val % (w + 1) < w)
    (hnotL : 0 < i.val / (w + 1) → ∀ (hs1 : i.val / (w + 1) - 1 < cntWalls w),
      ¬ (i.val % (w + 1) < (ts ⟨i.val / (w + 1) - 1, hs1⟩).b))
    (hnotR : ∀ (hs : i.val / (w + 1) < cntWalls w),
      ¬ (w - i.val % (w + 1) ≤ (ts ⟨i.val / (w + 1), hs⟩).a)) :
    renderConfig w ts i =
      Sum.inr (.uCell (cntSegPar (i.val / (w + 1))) (cntSegBit w (i.val / (w + 1)) (i.val % (w + 1)))) := by
  have hne : i.val % (w + 1) ≠ w := by omega
  simp only [renderConfig, hne, ↓reduceIte, renderBody]
  congr 1
  by_cases hs0 : 0 < i.val / (w + 1)
  · by_cases hs1 : i.val / (w + 1) - 1 < cntWalls w
    · by_cases hs : i.val / (w + 1) < cntWalls w
      · simp [hs0, hs1, hnotL hs0 hs1, hs, hnotR hs]
      · simp [hs0, hs1, hnotL hs0 hs1, hs]
    · simp [hs0, hs1]
  · by_cases hs : i.val / (w + 1) < cntWalls w
    · simp [hs0, hs, hnotR hs]
    · simp [hs0, hs]

/-! ##### The 7 Unified Single-Wall Clock Transition Lemmas -/

/-- Transition 1: `rest → toR 0 0` (`R_wake`) at bond `((m, w-1), (m, w))`. -/
lemma step_wake_eq {w : ℕ} (hw : 1 ≤ w) (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (hm_rest : ts m = .rest)
    (hLfree : ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by have := m.isLt; omega⟩).b < w)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hdiv : i.val / (w + 1) = m.val) (hmod : i.val % (w + 1) = w - 1) :
    let c' : ZipClock w := .toR ⟨0, hw⟩ ⟨0, by omega⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun k => if k = i then Sum.inr (.hlToR (leftPar (cntWallTau m.val)) true true
                  (cntLBit w m.val 0) (cntLBit w m.val 0) (c0Wall (cntWallTau m.val)))
               else if k = ⟨i.val + 1, hi⟩ then Sum.inl (.gt (cntWallTau m.val) false)
               else renderConfig w ts k := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ h => by dsimp [c'] at h; cases h)
    · intro hm0; have := hLfree hm0; simp [c', ZipClock.a]; omega
    · intro hm1; simp [c', ZipClock.b]; exact (ts ⟨m.val + 1, hm1⟩).a_le
  refine ⟨hts', ?_⟩
  have hdm := Nat.div_add_mod i.val (w + 1)
  have hdiv1 : (i.val + 1) / (w + 1) = m.val := by
    have heq : i.val + 1 = w + (w + 1) * m.val := by rw [hdiv, hmod] at hdm; omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : w < w + 1), zero_add]
  have hmod1 : (i.val + 1) % (w + 1) = w := by
    have heq : i.val + 1 = w + (w + 1) * m.val := by rw [hdiv, hmod] at hdm; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : w < w + 1)]
  funext k
  by_cases h1 : k = i
  · subst h1
    simp only [↓reduceIte]
    rw [renderConfig_at_left (updateClock ts m c') hts' m k hdiv (by omega)
      (by simp [updateClock, c', ZipClock.a]; omega)]
    simp [updateClock, c', leftCell, hmod, show w - (w - 1) = 1 by omega, cntWallCar_zero]
  · by_cases h2 : k = ⟨i.val + 1, hi⟩
    · subst h2
      simp only [h1, ↓reduceIte]
      rw [renderConfig_at_wall (updateClock ts m c') m ⟨i.val + 1, hi⟩ hdiv1 hmod1]
      simp [updateClock, c', wallCell]
    · simp only [h1, h2, ↓reduceIte]
      apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' k
      unfold wallOwnVal
      dsimp only
      have hrmod := Nat.mod_lt k.val (show 0 < w + 1 by omega)
      by_cases hrw : k.val % (w + 1) = w
      · simp only [hrw, ↓reduceIte]
        by_cases hsm : k.val / (w + 1) = m.val
        · exact absurd (fin_eq_of_div_mod (hdiv := by rw [hsm, hdiv1]) (hmod := by rw [hrw, hmod1])) h2
        · simp [hsm]
      · simp only [hrw, ↓reduceIte, hm_rest, c', ZipClock.a, ZipClock.b]
        by_cases hsm : k.val / (w + 1) = m.val
        · have hne_r : k.val % (w + 1) ≠ w - 1 := fun er =>
            h1 (fin_eq_of_div_mod (hdiv := by rw [hsm, hdiv]) (hmod := by rw [er, hmod]))
          have hgt : ¬ (w - k.val % (w + 1) ≤ 1) := by omega
          have hgt0 : ¬ (w - k.val % (w + 1) ≤ 0) := by omega
          simp [hsm, hgt, hgt0]
        · simp [hsm]

/-- Transition 2: `toR k pos → toR k (pos + 1)` (preserving `(a, b)`) at head bond `(h, h + 1)`. -/
lemma step_toR_inc_eq {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (k : Fin w) (pos : Fin (2 * k.val + 2))
    (hpos1 : pos.val + 1 < 2 * k.val + 2)
    (hm_eq : ts m = .toR k pos)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hi_val : i.val = m.val * (w + 1) + w - (k.val + 1) + pos.val) :
    let c' : ZipClock w := .toR k ⟨pos.val + 1, hpos1⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun x =>
        if x = i then renderConfig w (updateClock ts m c') i
        else if x = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock ts m c') ⟨i.val + 1, hi⟩
        else renderConfig w ts x := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ h => by dsimp [c'] at h; cases h)
    · intro hm0
      have h1 := hts.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
      have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
      rw [hidx, hm_eq] at h1; simpa [c', ZipClock.a] using h1
    · intro hm1
      have h1 := hts.1 m hm1; rw [hm_eq] at h1; simpa [c', ZipClock.b] using h1
  refine ⟨hts', ?_⟩
  funext x
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' x
    rw [hm_eq]
    refine wallOwnVal_same_ab_eq (c := .toR k pos) (c' := c') rfl rfl x ?_ ?_ ?_
    · intro hdiv hmod
      have hx : x.val = m.val * (w + 1) + w := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv, hmod] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hk_lt := k.isLt
      dsimp only [c', wallCell]
      split_ifs <;> first | rfl | omega
    · intro hdiv hmod hle
      have hx : x.val = m.val * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hk_lt := k.isLt
      dsimp [ZipClock.a] at hle
      dsimp only [c', leftCell, ZipClock.a]
      split_ifs <;> first | rfl | omega
    · intro hdiv hmod hlt
      have hx : x.val = (m.val + 1) * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hk_lt := k.isLt
      dsimp [ZipClock.b] at hlt
      have hmul : (m.val + 1) * (w + 1) = m.val * (w + 1) + w + 1 := by ring
      dsimp only [c', rightCell, ZipClock.a, ZipClock.b]
      split_ifs <;> first | rfl | omega

/-- Transition 3: `toR k (2k+1) → toL k (2k+2)` (`R_W_enterR_new` when `k=0`, `R_R_bounce` when `k>0`). -/
lemma step_toR_bounce_eq {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (k : Fin w)
    (hm_eq : ts m = .toR k ⟨2 * k.val + 1, by omega⟩)
    (hRfree : ∀ (hm1 : m.val + 1 < cntWalls w), k.val + 1 + (ts ⟨m.val + 1, hm1⟩).a ≤ w)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hi_val : i.val = m.val * (w + 1) + w + k.val) :
    let c' : ZipClock w := .toL k ⟨2 * k.val + 2, by omega⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun x =>
        if x = i then renderConfig w (updateClock ts m c') i
        else if x = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock ts m c') ⟨i.val + 1, hi⟩
        else renderConfig w ts x := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ h => by dsimp [c'] at h; cases h)
    · intro hm0
      have h1 := hts.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
      have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
      rw [hidx, hm_eq] at h1; simpa [c', ZipClock.a] using h1
    · intro hm1; simpa [c', ZipClock.b] using hRfree hm1
  refine ⟨hts', ?_⟩
  funext x
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' x
    rw [hm_eq]
    unfold wallOwnVal
    dsimp only
    have hrmod := Nat.mod_lt x.val (show 0 < w + 1 by omega)
    have hdm := Nat.div_add_mod x.val (w + 1)
    have hk_lt := k.isLt
    have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
    have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
    by_cases hrw : x.val % (w + 1) = w
    · simp only [hrw, ↓reduceIte]
      by_cases hsm : x.val / (w + 1) = m.val
      · have hx : x.val = m.val * (w + 1) + w := by rw [hsm, hrw] at hdm; linarith
        have hkpos : 0 < k.val := by omega
        simp only [hsm, ↓reduceIte]
        dsimp only [c', wallCell]
        split_ifs <;> first | rfl | omega
      · simp [hsm]
    · simp only [hrw, ↓reduceIte, c', ZipClock.a, ZipClock.b]
      by_cases hsm : x.val / (w + 1) = m.val
      · simp only [hsm, ↓reduceIte]
        by_cases hle : w - x.val % (w + 1) ≤ k.val + 1
        · simp only [hle, ↓reduceIte]
          dsimp only [leftCell, ZipClock.a]
          split_ifs <;> first | rfl | omega
        · simp [hle]
      · by_cases hsm1 : x.val / (w + 1) = m.val + 1
        · have hx : x.val = m.val * (w + 1) + w + 1 + x.val % (w + 1) := by
            rw [hsm1] at hdm; have : (w + 1) * (m.val + 1) = m.val * (w + 1) + w + 1 := by ring
            linarith
          have hner : x.val % (w + 1) ≠ k.val := by omega
          have hner1 : x.val % (w + 1) + 1 ≠ k.val := by omega
          simp only [hsm1, ↓reduceIte]
          by_cases hlt : x.val % (w + 1) < k.val
          · have hlt1 : x.val % (w + 1) < k.val + 1 := by omega
            simp only [hlt, hlt1, ↓reduceIte]
            dsimp only [rightCell, ZipClock.a, ZipClock.b]
            split_ifs <;> first | rfl | omega
          · have hnot1 : ¬ (x.val % (w + 1) < k.val + 1) := by omega
            simp [hlt, hnot1]
        · simp [hsm, hsm1]

/-- Transition 4: `toL k (pos + 1) → toL k pos` (preserving `(a, b)`) at head bond `(h - 1, h)`. -/
lemma step_toL_dec_eq {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (k : Fin w) (pos : ℕ) (hpos1 : pos + 1 < 2 * k.val + 3)
    (hm_eq : ts m = .toL k ⟨pos + 1, hpos1⟩)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hi_val : i.val = m.val * (w + 1) + w - (k.val + 1) + pos) :
    let c' : ZipClock w := .toL k ⟨pos, by omega⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun x =>
        if x = i then renderConfig w (updateClock ts m c') i
        else if x = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock ts m c') ⟨i.val + 1, hi⟩
        else renderConfig w ts x := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ h => by dsimp [c'] at h; cases h)
    · intro hm0
      have h1 := hts.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
      have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
      rw [hidx, hm_eq] at h1; simpa [c', ZipClock.a] using h1
    · intro hm1
      have h1 := hts.1 m hm1; rw [hm_eq] at h1; simpa [c', ZipClock.b] using h1
  refine ⟨hts', ?_⟩
  funext x
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' x
    rw [hm_eq]
    refine wallOwnVal_same_ab_eq (c := .toL k ⟨pos + 1, hpos1⟩) (c' := c') rfl rfl x ?_ ?_ ?_
    · intro hdiv hmod
      have hx : x.val = m.val * (w + 1) + w := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv, hmod] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hk_lt := k.isLt
      dsimp only [c', wallCell]
      split_ifs <;> first | rfl | omega
    · intro hdiv hmod hle
      have hx : x.val = m.val * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hk_lt := k.isLt
      dsimp [ZipClock.a] at hle
      dsimp only [c', leftCell, ZipClock.a]
      split_ifs <;> first | rfl | omega
    · intro hdiv hmod hlt
      have hx : x.val = (m.val + 1) * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hk_lt := k.isLt
      dsimp [ZipClock.b] at hlt
      have hmul : (m.val + 1) * (w + 1) = m.val * (w + 1) + w + 1 := by ring
      dsimp only [c', rightCell, ZipClock.a, ZipClock.b]
      split_ifs <;> first | rfl | omega

/-- Transition 5: `toL k 0 → toR (k + 1) 0` (`R_L_bounce`) when `k + 1 < w`. -/
lemma step_toL_bounce_eq {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (k : Fin w) (hk1 : k.val + 1 < w)
    (hm_eq : ts m = .toL k ⟨0, by omega⟩)
    (hLfree : ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by have := m.isLt; omega⟩).b + (k.val + 2) ≤ w)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hi_val : i.val = m.val * (w + 1) + w - (k.val + 2)) :
    let c' : ZipClock w := .toR ⟨k.val + 1, hk1⟩ ⟨0, by omega⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun x =>
        if x = i then renderConfig w (updateClock ts m c') i
        else if x = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock ts m c') ⟨i.val + 1, hi⟩
        else renderConfig w ts x := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ h => by dsimp [c'] at h; cases h)
    · intro hm0; simpa [c', ZipClock.a] using hLfree hm0
    · intro hm1
      have h1 := hts.1 m hm1; rw [hm_eq] at h1; simpa [c', ZipClock.b] using h1
  refine ⟨hts', ?_⟩
  funext x
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' x
    rw [hm_eq]
    unfold wallOwnVal
    dsimp only
    have hrmod := Nat.mod_lt x.val (show 0 < w + 1 by omega)
    have hdm := Nat.div_add_mod x.val (w + 1)
    have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
    have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
    by_cases hrw : x.val % (w + 1) = w
    · simp only [hrw, ↓reduceIte]
      by_cases hsm : x.val / (w + 1) = m.val
      · simp [hsm, c', wallCell]
      · simp [hsm]
    · simp only [hrw, ↓reduceIte, c', ZipClock.a, ZipClock.b]
      by_cases hsm : x.val / (w + 1) = m.val
      · have hx : x.val = m.val * (w + 1) + x.val % (w + 1) := by rw [hsm] at hdm; linarith
        have hner1 : x.val % (w + 1) ≠ w - (k.val + 2) := by omega
        have hner2 : x.val % (w + 1) ≠ w - (k.val + 1) := by omega
        simp only [hsm, ↓reduceIte]
        by_cases hle : w - x.val % (w + 1) ≤ k.val + 1
        · have hle2 : w - x.val % (w + 1) ≤ k.val + 2 := by omega
          simp only [hle, hle2, ↓reduceIte]
          dsimp only [leftCell, ZipClock.a]
          split_ifs <;> first | rfl | omega
        · have hnot2 : ¬ (w - x.val % (w + 1) ≤ k.val + 2) := by omega
          simp [hle, hnot2]
      · by_cases hsm1 : x.val / (w + 1) = m.val + 1
        · by_cases hlt : x.val % (w + 1) < k.val + 1
          · simp [hsm1, hlt, rightCell]
          · simp [hsm1, hlt]
        · simp [hsm, hsm1]

/-- Transition 6: `toL (w - 1) 0 → endW 0` (`R_end_start`) when `0 < m.val`. -/
lemma step_end_start_eq {w : ℕ} (hw : 1 ≤ w) (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (hm0 : 0 < m.val)
    (hm_eq : ts m = .toL ⟨w - 1, by omega⟩ ⟨0, by omega⟩)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hi1_val : i.val + 1 = m.val * (w + 1)) :
    let c' : ZipClock w := .endW ⟨0, by omega⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun x =>
        if x = i then renderConfig w ts i
        else if x = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock ts m c') ⟨i.val + 1, hi⟩
        else renderConfig w ts x := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ _ => hm0)
    · intro hm0'
      have h1 := hts.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
      have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
      rw [hidx, hm_eq] at h1; simp [c', ZipClock.a] at h1 ⊢; omega
    · intro hm1
      have h1 := hts.1 m hm1; rw [hm_eq] at h1; simp [c', ZipClock.b] at h1 ⊢; omega
  refine ⟨hts', ?_⟩
  funext x
  split_ifs with h1 h2
  · rw [h1]
    apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' i
    rw [hm_eq]
    have hdiv : i.val / (w + 1) = m.val - 1 := by
      have heq : i.val = w + (w + 1) * (m.val - 1) := by
        have : (w + 1) * m.val = (w + 1) * (m.val - 1) + (w + 1) := by
          rw [← Nat.mul_succ]; congr 1; omega
        linarith
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : w < w + 1), zero_add]
    have hmod : i.val % (w + 1) = w := by
      have heq : i.val = w + (w + 1) * (m.val - 1) := by
        have : (w + 1) * m.val = (w + 1) * (m.val - 1) + (w + 1) := by
          rw [← Nat.mul_succ]; congr 1; omega
        linarith
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : w < w + 1)]
    unfold wallOwnVal; simp [hdiv, hmod, show m.val - 1 ≠ m.val by omega]
  · subst h2; rfl
  · apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' x
    rw [hm_eq]
    refine wallOwnVal_same_ab_eq (c := .toL ⟨w - 1, by omega⟩ ⟨0, by omega⟩) (c' := c')
      (by simp [c', ZipClock.a]; omega) (by simp [c', ZipClock.b]; omega) x ?_ ?_ ?_
    · intro _ _; simp [c', wallCell, show 0 < w by omega]
    · intro hdiv hmod hle
      have hx : x.val = m.val * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hrpos : 0 < x.val % (w + 1) := by omega
      dsimp only [c', leftCell, ZipClock.a]
      split_ifs <;> first | rfl | omega
    · intro _ _ _
      dsimp only [c', rightCell, ZipClock.a, ZipClock.b]
      split_ifs <;> first | (congr 1; simp [show w - 1 + 1 = w by omega]) | omega

/-- Transition 7: `endW pos → endW (pos + 1)` (preserving `(a, b)`) at head bond `(h, h + 1)`. -/
lemma step_endW_inc_eq {w : ℕ} (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (pos : Fin (2 * w + 1)) (hpos1 : pos.val + 1 < 2 * w + 1)
    (hm_eq : ts m = .endW pos)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w)
    (hi_val : i.val = m.val * (w + 1) + pos.val) :
    let c' : ZipClock w := .endW ⟨pos.val + 1, hpos1⟩
    ValidClocks w (updateClock ts m c') ∧
    renderConfig w (updateClock ts m c') =
      fun x =>
        if x = i then renderConfig w (updateClock ts m c') i
        else if x = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock ts m c') ⟨i.val + 1, hi⟩
        else renderConfig w ts x := by
  intro c'
  have hts' : ValidClocks w (updateClock ts m c') := by
    refine validClocks_updateClock ts hts m c' ?_ ?_ (fun _ _ => hts.2 m pos hm_eq)
    · intro hm0
      have h1 := hts.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
      have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
      rw [hidx, hm_eq] at h1; simpa [c', ZipClock.a] using h1
    · intro hm1
      have h1 := hts.1 m hm1; rw [hm_eq] at h1; simpa [c', ZipClock.b] using h1
  refine ⟨hts', ?_⟩
  funext x
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · apply renderConfig_updateClock_eq_of_wallOwnVal ts m c' x
    rw [hm_eq]
    refine wallOwnVal_same_ab_eq (c := .endW pos) (c' := c') rfl rfl x ?_ ?_ ?_
    · intro hdiv hmod
      have hx : x.val = m.val * (w + 1) + w := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv, hmod] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      dsimp only [c', wallCell]
      split_ifs <;> first | rfl | omega
    · intro hdiv hmod hle
      have hx : x.val = m.val * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      dsimp only [c', leftCell, ZipClock.a]
      split_ifs <;> first | rfl | omega
    · intro hdiv hmod hlt
      have hx : x.val = (m.val + 1) * (w + 1) + x.val % (w + 1) := by
        have := Nat.div_add_mod x.val (w + 1); rw [hdiv] at this; linarith
      have hne1 : x.val ≠ i.val := fun e => h1 (Fin.ext e)
      have hne2 : x.val ≠ i.val + 1 := fun e => h2 (Fin.ext e)
      have hmul : (m.val + 1) * (w + 1) = m.val * (w + 1) + w + 1 := by ring
      dsimp only [c', rightCell, ZipClock.a, ZipClock.b]
      split_ifs <;> first | rfl | omega

/-! ##### Single-Wall Dispatch Lemmas for `zipFwd` and `zipBwd` across Geom 1, Geom 2, Geom 3 -/

/-- Helper: flipping a forward `updateClock` transition to a backward transition! -/
private lemma flip_updateClock_step {w : ℕ}
    (ts' : Fin (cntWalls w) → ZipClock w)
    (m : Fin (cntWalls w)) (c : ZipClock w)
    (hts : ValidClocks w (updateClock ts' m c))
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (heq : renderConfig w (updateClock (updateClock ts' m c) m (ts' m)) =
      fun k => if k = i then renderConfig w (updateClock (updateClock ts' m c) m (ts' m)) i
               else if k = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock (updateClock ts' m c) m (ts' m)) ⟨i.val + 1, hi⟩
               else renderConfig w (updateClock ts' m c) k)
    (hx : renderConfig w (updateClock ts' m c) i = x)
    (hy : renderConfig w (updateClock ts' m c) ⟨i.val + 1, hi⟩ = y) :
    ∃ ts : Fin (cntWalls w) → ZipClock w, ValidClocks w ts ∧
      renderConfig w ts = fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts' k := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [updateClock_idem_rev] at heq
  refine ⟨updateClock ts' m c, hts, ?_⟩
  have hsym := setTwo_symm hne heq
  rwa [hx, hy] at hsym

/-- Helper: `leftCell m c d` is NEVER `.uCell` or a `KR` constructor when `1 ≤ c.a`. -/
private lemma leftCell_isKL {w m : ℕ} (c : ZipClock w) (ha : 1 ≤ c.a) (d : ℕ) :
    (leftCell m c d).isKL = true := by
  cases c with
  | rest => simp [ZipClock.a] at ha
  | toR _ _ => simp only [leftCell]; split_ifs <;> rfl
  | toL _ _ => simp only [leftCell]; split_ifs <;> rfl
  | endW _ => simp only [leftCell]; split_ifs <;> rfl

/-- Helper: `rightCell m c r` is ALWAYS a `KR` constructor when `1 ≤ c.b`. -/
private lemma rightCell_isKR {w m : ℕ} (c : ZipClock w) (hb : 1 ≤ c.b) (r : ℕ) :
    (rightCell m c r).isKR = true := by
  cases c with
  | rest => simp [ZipClock.b] at hb
  | toR _ _ => simp only [rightCell]; split_ifs <;> rfl
  | toL _ _ => simp only [rightCell]; split_ifs <;> rfl
  | endW _ => simp only [rightCell]; split_ifs <;> rfl

private lemma zipFwd_kr_kl_none {a b : ZipCtrl} (ha : a.isKR = true) (hb : b.isKL = true) :
    zipFwd (Sum.inr a, Sum.inr b) = none := by
  cases a with
  | hrToR _ o _ _ _ _ => cases o <;> cases b <;> simp at hb <;> rfl
  | hrEnd _ o _ _ => cases o <;> cases b <;> simp at hb <;> rfl
  | krLt _ _ _ | krGt _ _ _ _ | hrToL _ _ _ _ _ => cases b <;> simp at hb <;> rfl
  | _ => simp at ha

private lemma zipBwd_kr_kl_none {a b : ZipCtrl} (ha : a.isKR = true) (hb : b.isKL = true) :
    zipBwd (Sum.inr a, Sum.inr b) = none := by
  cases a with
  | hrToL _ o _ _ _ => cases o <;> cases b <;> simp at hb <;> rfl
  | krLt _ _ _ | krGt _ _ _ _ | hrToR _ _ _ _ _ _ | hrEnd _ _ _ _ => cases b <;> simp at hb <;> rfl
  | _ => simp at ha

private lemma zipBwd_right_u_none {a : ZipSym} {p u : Bool} :
    zipBwd (a, Sum.inr (.uCell p u)) = none := by
  cases a with
  | inl w =>
    cases w with
    | gt _ hr => cases hr <;> rfl
    | toR _ hr _ _ => cases hr <;> rfl
    | _ => rfl
  | inr c =>
    cases c with
    | klLt _ f _ _ => cases f <;> rfl
    | hlToL _ f _ _ _ => cases f <;> rfl
    | hlToR _ f o _ _ _ => cases f <;> cases o <;> rfl
    | hrToL _ o _ _ _ => cases o <;> rfl
    | _ => rfl

private lemma zipBwd_left_u_none {b : ZipSym} {p u : Bool} :
    zipBwd (Sum.inr (.uCell p u), b) = none := by
  cases b with
  | inl w => cases w <;> rfl
  | inr c => cases c <;> rfl

private lemma zipFwd_kr_rest_none {a : ZipCtrl} (ha : a.isKR = true) (τ : WallType) :
    zipFwd (Sum.inr a, Sum.inl (.rest τ)) = none := by
  cases a with
  | hrToR _ o _ _ _ _ => cases o <;> rfl
  | hrEnd _ o _ _ => cases o <;> rfl
  | krLt _ _ _ | krGt _ _ _ _ | hrToL _ _ _ _ _ => rfl
  | _ => simp at ha

private lemma zipBwd_kr_rest_none {a : ZipCtrl} (ha : a.isKR = true) (τ : WallType) :
    zipBwd (Sum.inr a, Sum.inl (.rest τ)) = none := by
  cases a with
  | hrToL _ o _ _ _ => cases o <;> rfl
  | krLt _ _ _ | krGt _ _ _ _ | hrToR _ _ _ _ _ _ | hrEnd _ _ _ _ => rfl
  | _ => simp at ha

private lemma zipClock_toR_eq {w : ℕ} {k₁ k₂ : Fin w}
    {p₁ : Fin (2 * k₁.val + 2)} {p₂ : Fin (2 * k₂.val + 2)}
    (hk : k₁.val = k₂.val) (hp : p₁.val = p₂.val) :
    ZipClock.toR k₁ p₁ = ZipClock.toR k₂ p₂ := by
  have hke : k₁ = k₂ := Fin.ext hk
  subst hke; congr 1; exact Fin.ext hp

private lemma zipClock_toL_eq {w : ℕ} {k₁ k₂ : Fin w}
    {p₁ : Fin (2 * k₁.val + 3)} {p₂ : Fin (2 * k₂.val + 3)}
    (hk : k₁.val = k₂.val) (hp : p₁.val = p₂.val) :
    ZipClock.toL k₁ p₁ = ZipClock.toL k₂ p₂ := by
  have hke : k₁ = k₂ := Fin.ext hk
  subst hke; congr 1; exact Fin.ext hp

private lemma renderConfig_zipFwd_geom1 {w : ℕ} (hw : 1 ≤ w)
    (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hrw : i.val % (w + 1) = w)
    (hrew : zipFwd (renderConfig w ts i, renderConfig w ts ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts' : Fin (cntWalls w) → ZipClock w, ValidClocks w ts' ∧
      renderConfig w ts' =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts k := by
  let s := i.val / (w + 1)
  have hw1 : cntWalls w + 1 = cntSegs w := cntWalls_add_one hw
  have hdiv_lt : s < cntSegs w := by
    have h1 : i.val < cntSegs w * (w + 1) := by have := i.isLt; unfold cntLen at this; omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hdm : s * (w + 1) + w = i.val := by
    have := Nat.div_add_mod i.val (w + 1); rw [mul_comm, hrw] at this; exact this
  have hs_lt : s < cntWalls w := by
    by_contra hge
    have hseq : s = cntWalls w := by omega
    have hilen : i.val + 1 = cntSegs w * (w + 1) := by
      rw [← hw1, add_mul, one_mul, ← hseq]; omega
    unfold cntLen at hi; omega
  let m : Fin (cntWalls w) := ⟨s, hs_lt⟩
  have hdiv1 : (i.val + 1) / (w + 1) = m.val + 1 := by
    have heq : i.val + 1 = (w + 1) * (m.val + 1) := by dsimp [m]; nlinarith
    rw [heq, Nat.mul_div_right _ (by omega)]
  have hmod1 : (i.val + 1) % (w + 1) = 0 := by
    have heq : i.val + 1 = (w + 1) * (m.val + 1) := by dsimp [m]; nlinarith
    rw [heq, Nat.mul_mod_right]
  have hi_eq : renderConfig w ts i = Sum.inl (wallCell m.val (ts m)) :=
    renderConfig_at_wall ts m i rfl hrw
  rw [hi_eq] at hrew
  by_cases hb0 : 0 < (ts m).b
  · have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inr (rightCell m.val (ts m) 0) := by
      simpa [hmod1] using renderConfig_at_right ts m ⟨i.val + 1, hi⟩ hdiv1
        (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod1]; exact hb0)
    rw [hi1_eq] at hrew
    cases hc : ts m with
    | rest => rw [hc] at hb0; simp [ZipClock.b] at hb0
    | toR k pos =>
      rw [hc] at hb0 hrew
      dsimp [ZipClock.b] at hb0
      have hk0 : k.val ≠ 0 := by omega
      simp only [wallCell, rightCell, hk0, ne_eq, not_false_eq_true, decide_true] at hrew
      split_ifs at hrew
      all_goals try (simp [zipFwd] at hrew; done)
      · -- `pos = k + 1`: `R_W_enterR_old` (`step_toR_inc_eq`)!
        have hpos_eq : pos.val = k.val + 1 := by omega
        simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        have hpos1 : pos.val + 1 < 2 * k.val + 2 := by omega
        obtain ⟨hts', hrend⟩ := step_toR_inc_eq ts hts m k pos hpos1 hc i hi
          (by have := k.isLt; dsimp [m]; omega)
        refine ⟨updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
        rw [hrend]
        have h1' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) i =
            Sum.inl (.lt (cntWallTau m.val)) := by
          rw [renderConfig_at_wall _ m i rfl hrw]
          simp [updateClock, wallCell, hpos_eq]
        have h2' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
            Sum.inr (.hrToR (rightPar (cntWallTau m.val)) (decide (0 + 1 = k.val))
              (cntRBit w m.val 0) (cntWallCar m.val 0) (cntLBit w m.val k.val) (cntWallCar m.val k.val)) := by
          rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
            (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b]; omega)]
          simp [updateClock, hmod1, rightCell, hpos_eq]
        rw [h1', h2']
    | toL k pos =>
      rw [hc] at hb0 hrew
      simp only [wallCell, rightCell] at hrew
      split_ifs at hrew
      all_goals try (simp [zipFwd] at hrew; done)
      · -- `pos = k + 2`: `R_R_enterW` (`step_toL_dec_eq`)!
        have hpos_eq : pos.val = k.val + 2 := by omega
        simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        have hc' : ts m = .toL k ⟨(k.val + 1) + 1, by omega⟩ :=
          hc.trans (zipClock_toL_eq rfl (by dsimp; omega))
        obtain ⟨hts', hrend⟩ := step_toL_dec_eq ts hts m k (k.val + 1) (by omega) hc' i hi
          (by have := k.isLt; dsimp [m]; omega)
        refine ⟨updateClock ts m (.toL k ⟨k.val + 1, by omega⟩), hts', ?_⟩
        rw [hrend]
        have h1' : renderConfig w (updateClock ts m (.toL k ⟨k.val + 1, by omega⟩)) i =
            Sum.inl (.toL (cntWallTau m.val) (cntWallCar m.val (k.val + 1))) := by
          rw [renderConfig_at_wall _ m i rfl hrw]
          simp [updateClock, wallCell]
        have h2' : renderConfig w (updateClock ts m (.toL k ⟨k.val + 1, by omega⟩)) ⟨i.val + 1, hi⟩ =
            Sum.inr (.krGt (rightPar (cntWallTau m.val)) (decide (0 + 1 = k.val + 1))
              (cntRBit w m.val 0) (cntWallCar m.val 0)) := by
          rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
            (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b])]
          simp [updateClock, hmod1, rightCell]
        rw [h1', h2']
    | endW pos =>
      rw [hc] at hb0 hrew
      simp only [wallCell, rightCell] at hrew
      split_ifs at hrew
      all_goals try (simp [zipFwd] at hrew; done)
      · -- `pos = w`: `R_end_exitW` (`step_endW_inc_eq`)!
        have hpos_eq : pos.val = w := by omega
        simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        have hpos1 : pos.val + 1 < 2 * w + 1 := by omega
        obtain ⟨hts', hrend⟩ := step_endW_inc_eq ts hts m pos hpos1 hc i hi
          (by dsimp [m]; omega)
        refine ⟨updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
        rw [hrend]
        have h1' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) i =
            Sum.inl (.lt (cntWallTau m.val)) := by
          rw [renderConfig_at_wall _ m i rfl hrw]
          simp [updateClock, wallCell, hpos_eq]
        have h2' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
            Sum.inr (.hrEnd (rightPar (cntWallTau m.val)) (decide (0 + 1 = w))
              (cntRBit w m.val 0) (cntWallCar m.val 0)) := by
          rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
            (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b]; omega)]
          simp [updateClock, hmod1, rightCell, hpos_eq]
        rw [h1', h2']
  · have hb_eq : (ts m).b = 0 := by omega
    by_cases hnext_own : ∃ (hm1 : m.val + 1 < cntWalls w), w ≤ (ts ⟨m.val + 1, hm1⟩).a
    · rcases hnext_own with ⟨hm1, haR⟩
      let m1 : Fin (cntWalls w) := ⟨m.val + 1, hm1⟩
      have haR_eq : (ts m1).a = w := le_antisymm (ts m1).a_le haR
      have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inr (leftCell m1.val (ts m1) w) := by
        simpa [hmod1] using renderConfig_at_left ts hts m1 ⟨i.val + 1, hi⟩ hdiv1
          (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod1]; exact haR)
      rw [hi1_eq] at hrew
      cases hc1 : ts m1 with
      | rest => rw [hc1] at haR_eq; simp [ZipClock.a] at haR_eq; omega
      | toR k pos =>
        rw [hc1] at hrew
        rcases wall_b0_cases (m := m.val) hw (ts m) hb_eq with hw0 | hw0 | hw0 <;>
          (rw [hw0] at hrew; simp only [leftCell] at hrew; split_ifs at hrew <;> simp [zipFwd] at hrew)
      | endW pos =>
        rw [hc1] at hrew
        rcases wall_b0_cases (m := m.val) hw (ts m) hb_eq with hw0 | hw0 | hw0 <;>
          (rw [hw0] at hrew; simp only [leftCell] at hrew; split_ifs at hrew <;> simp [zipFwd] at hrew)
      | toL k pos =>
        rw [hc1] at haR_eq hrew
        have hkw : k.val = w - 1 := by simp [ZipClock.a] at haR_eq; omega
        have hcar_top : cntWallCar m1.val w = false := cntWallCar_top hw hm1
        have hpar1 : leftPar (cntWallTau m1.val) = rightPar (cntWallTau m.val) := by
          rw [cntWallTau_leftPar, cntWallTau_rightPar]
        simp only [leftCell, show k.val + 1 = w by omega, Nat.sub_self, decide_true, hcar_top] at hrew
        split_ifs at hrew with hpos_gt hpos_eq
        · rcases wall_b0_cases (m := m.val) hw (ts m) hb_eq with hw0 | hw0 | hw0 <;>
            (rw [hw0] at hrew; simp [zipFwd] at hrew)
        · have hc1' : ts m1 = .toL ⟨w - 1, by omega⟩ ⟨0, by omega⟩ :=
            hc1.trans (zipClock_toL_eq hkw (by dsimp; omega))
          have hxy : x = Sum.inl (wallCell m.val (ts m)) ∧
              y = Sum.inr (.hlEnd (leftPar (cntWallTau m1.val)) (decide (w = 1)) true
                (cntLBit w m1.val (w - 1))) := by
            rcases wall_b0_cases (m := m.val) hw (ts m) hb_eq with hw0 | hw0 | hw0 <;>
              (rw [hw0] at hrew ⊢; simp [zipFwd, hpar1] at hrew; exact ⟨hrew.1.symm, by rw [hpar1]; exact hrew.2.symm⟩)
          rcases hxy with ⟨rfl, rfl⟩
          obtain ⟨hts', hrend⟩ := step_end_start_eq hw ts hts m1 (by dsimp [m1]; omega) hc1' i hi
            (by dsimp [m1, m]; rw [add_mul, one_mul]; omega)
          refine ⟨updateClock ts m1 (.endW ⟨0, by omega⟩), hts', ?_⟩
          rw [hrend, hi_eq]
          have h2' : renderConfig w (updateClock ts m1 (.endW ⟨0, by omega⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inr (.hlEnd (leftPar (cntWallTau m1.val)) (decide (w = 1)) true
                (cntLBit w m1.val (w - 1))) := by
            rw [renderConfig_at_left _ hts' m1 ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
              (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.a])]
            simp [updateClock, hmod1, leftCell]
          rw [h2']
        · omega
    · push Not at hnext_own
      have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ =
          Sum.inr (.uCell (cntSegPar (m.val + 1)) (cntSegBit w (m.val + 1) 0)) := by
        have hu := renderConfig_at_u ts ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; omega)
          (fun _ hs1 => by
            have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = m :=
              Fin.ext (by dsimp only; rw [hdiv1]; omega)
            rw [hfin]; dsimp only; rw [hmod1, hb_eq]; omega)
          (fun hs => by
            have hm1 : m.val + 1 < cntWalls w := by rwa [hdiv1] at hs
            have hfin : (⟨(i.val + 1) / (w + 1), hs⟩ : Fin (cntWalls w)) = ⟨m.val + 1, hm1⟩ :=
              Fin.ext (by dsimp only; exact hdiv1)
            rw [hfin]; dsimp only; rw [hmod1, Nat.sub_zero]; have := hnext_own hm1; omega)
        simpa [hdiv1, hmod1] using hu
      rw [hi1_eq] at hrew
      cases hc : ts m with
      | rest => rw [hc] at hrew; simp [wallCell, zipFwd] at hrew
      | toL _ _ => rw [hc] at hb_eq; simp [ZipClock.b] at hb_eq
      | endW _ => rw [hc] at hb_eq; simp [ZipClock.b] at hb_eq; omega
      | toR k pos =>
        rw [hc] at hb_eq hrew
        have hk0 : k.val = 0 := hb_eq
        have hpos_le : pos.val ≤ 1 := by have := pos.isLt; omega
        simp only [wallCell, hk0, ne_eq, not_true_eq_false, decide_false] at hrew
        split_ifs at hrew with h1 h2
        · simp [zipFwd] at hrew
        · have hc' : ts m = .toR ⟨0, hw⟩ ⟨1, by omega⟩ :=
            hc.trans (zipClock_toR_eq hk0 (by dsimp; omega))
          have hxor : cntRBit w m.val 0 = xor (cntLBit w m.val 0) (cntWallCar m.val 0) := cntRBit_eq_xor hw
          simp only [zipFwd, cntWallTau_rightPar, beq_self_eq_true, Bool.true_and,
            show cntSegBit w (m.val + 1) 0 = cntRBit w m.val 0 from rfl, hxor, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hRfree : ∀ (hm1 : m.val + 1 < cntWalls w), 0 + 1 + (ts ⟨m.val + 1, hm1⟩).a ≤ w := by
            intro hm1; have := hnext_own hm1; omega
          obtain ⟨hts', hrend⟩ := step_toR_bounce_eq ts hts m ⟨0, hw⟩ hc' hRfree i hi
            (by dsimp [m]; omega)
          dsimp only at hts' hrend
          refine ⟨updateClock ts m (.toL ⟨0, hw⟩ ⟨2, by omega⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.toL ⟨0, hw⟩ ⟨2, by omega⟩)) i =
              Sum.inl (.lt (cntWallTau m.val)) := by
            rw [renderConfig_at_wall _ m i rfl hrw]; simp [updateClock, wallCell]
          have h2' : renderConfig w (updateClock ts m (.toL ⟨0, hw⟩ ⟨2, by omega⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inr (.hrToL (cntSegPar (m.val + 1)) true (xor (cntLBit w m.val 0) (cntWallCar m.val 0))
                (cntWallCar m.val 0) (cntLBit w m.val 0 && cntWallCar m.val 0)) := by
            rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
              (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b])]
            simp [updateClock, hmod1, rightCell, cntWallTau_rightPar, hxor, cntWallCar_succ hw]
          rw [h1', h2']
        · omega

private lemma renderConfig_zipFwd_geom2 {w : ℕ} (hw : 1 ≤ w)
    (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hrw1 : i.val % (w + 1) + 1 = w)
    (hrew : zipFwd (renderConfig w ts i, renderConfig w ts ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts' : Fin (cntWalls w) → ZipClock w, ValidClocks w ts' ∧
      renderConfig w ts' =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts k := by
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  have hmod0 : i.val % (w + 1) = r := rfl
  have hr_lt : r < w := by omega
  have hr_eq : r = w - 1 := by omega
  have hw1 : cntWalls w + 1 = cntSegs w := cntWalls_add_one hw
  have hdiv_lt : s < cntSegs w := by
    have h1 : i.val < cntSegs w * (w + 1) := by have := i.isLt; unfold cntLen at this; omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hdm : s * (w + 1) + r = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val (w + 1)
  have hdiv1 : (i.val + 1) / (w + 1) = s := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r + 1 < w + 1), zero_add]
  have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
  have hs_lt : s < cntWalls w := by
    by_contra hge
    have hseq : s = cntWalls w := by omega
    have hilen : i.val + 1 = cntSegs w * (w + 1) - 1 := by
      rw [← hw1, add_mul, one_mul, ← hseq]; omega
    unfold cntLen at hi; omega
  let m : Fin (cntWalls w) := ⟨s, hs_lt⟩
  have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inl (wallCell m.val (ts m)) :=
    renderConfig_at_wall ts m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)
  rw [hi1_eq] at hrew
  by_cases hprev_full : ∃ (hm0 : 0 < m.val), w - 1 < (ts ⟨m.val - 1, by omega⟩).b
  · rcases hprev_full with ⟨hm0, hbf⟩
    have hb_eq : (ts ⟨m.val - 1, by omega⟩).b = w := by have := (ts ⟨m.val - 1, by omega⟩).b_le; omega
    have hsum := hts.1 ⟨m.val - 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨m.val - 1 + 1, by omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
    rw [hidx] at hsum
    have ha0 : (ts m).a = 0 := by omega
    have hrest : ts m = .rest := by
      cases hc : ts m with
      | rest => rfl
      | toR _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
      | toL _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
      | endW _ => rw [hc] at ha0; simp [ZipClock.a] at ha0; omega
    have hi_eq : renderConfig w ts i = Sum.inr (rightCell (m.val - 1) (ts ⟨m.val - 1, by omega⟩) (w - 1)) := by
      simpa [hmod0, hr_eq] using renderConfig_at_right ts ⟨m.val - 1, by omega⟩ i
        (by change s = m.val - 1 + 1; dsimp [m] at hm0 ⊢; omega) hr_lt (by rw [hmod0, hr_eq]; exact hbf)
    rw [hi_eq, hrest] at hrew
    have hnone := zipFwd_kr_rest_none (rightCell_isKR (m := m.val - 1) (ts ⟨m.val - 1, by omega⟩) (by omega) (w - 1)) (cntWallTau m.val)
    simp [wallCell] at hrew
    rw [hnone] at hrew; cases hrew
  · push Not at hprev_full
    by_cases ha1 : 1 ≤ (ts m).a
    · have hwr : w - i.val % (w + 1) = 1 := by rw [hmod0]; omega
      have hi_eq : renderConfig w ts i = Sum.inr (leftCell m.val (ts m) 1) := by
        simpa [hwr] using renderConfig_at_left ts hts m i rfl hr_lt (by rw [hwr]; exact ha1)
      rw [hi_eq] at hrew
      cases hc : ts m with
      | rest => rw [hc] at ha1; simp [ZipClock.a] at ha1
      | toR k pos =>
        rw [hc] at hrew
        simp only [leftCell, wallCell, decide_true] at hrew
        split_ifs at hrew
        all_goals try (simp [zipFwd] at hrew; done)
        · -- `pos = k`: `R_L_enterW` (`step_toR_inc_eq`)!
          have hpos_eq : pos.val = k.val := by omega
          have hcond : (decide (1 = k.val + 1) == !(decide (k.val ≠ 0))) = true := by
            by_cases hk0 : k.val = 0 <;> simp [hk0]
          simp only [zipFwd, beq_self_eq_true, Bool.true_and, hcond, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hpos1 : pos.val + 1 < 2 * k.val + 2 := by omega
          obtain ⟨hts', hrend⟩ := step_toR_inc_eq ts hts m k pos hpos1 hc i hi
            (by have := k.isLt; dsimp [m]; omega)
          refine ⟨updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) i =
              Sum.inr (.klLt (leftPar (cntWallTau m.val)) true (decide (1 = k.val + 1)) (cntLBit w m.val 0)) := by
            rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hwr]; simp [updateClock, ZipClock.a])]
            simp [updateClock, hwr, leftCell, hpos_eq]
          have h2' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inl (.toR (cntWallTau m.val) (decide (k.val ≠ 0)) (cntLBit w m.val k.val) (cntWallCar m.val k.val)) := by
            rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
            simp [updateClock, wallCell, hpos_eq]
          rw [h1', h2']
      | toL k pos =>
        rw [hc] at hrew
        simp only [leftCell, wallCell, decide_true] at hrew
        split_ifs at hrew
        all_goals try (simp [zipFwd] at hrew; done)
        · -- `pos = k + 1`: `R_W_enterL` (`step_toL_dec_eq`)!
          have hpos_eq : pos.val = k.val + 1 := by omega
          simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hc' : ts m = .toL k ⟨k.val + 1, by omega⟩ :=
            hc.trans (zipClock_toL_eq rfl (by dsimp; omega))
          obtain ⟨hts', hrend⟩ := step_toL_dec_eq ts hts m k k.val (by omega) hc' i hi
            (by have := k.isLt; dsimp [m]; omega)
          refine ⟨updateClock ts m (.toL k ⟨k.val, by omega⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.toL k ⟨k.val, by omega⟩)) i =
              Sum.inr (.hlToL (leftPar (cntWallTau m.val)) true (decide (1 = k.val + 1))
                (cntLBit w m.val 0) (cntWallCar m.val (k.val + 1))) := by
            rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hwr]; simp [updateClock, ZipClock.a])]
            simp [updateClock, hwr, leftCell]
          have h2' : renderConfig w (updateClock ts m (.toL k ⟨k.val, by omega⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inl (.gt (cntWallTau m.val) true) := by
            rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
            simp [updateClock, wallCell]
          rw [h1', h2']
      | endW pos =>
        rw [hc] at hrew
        simp only [leftCell, wallCell, decide_true] at hrew
        split_ifs at hrew
        all_goals try (simp [zipFwd] at hrew; done)
        · -- `pos = w - 1`: `R_end_enterW` (`step_endW_inc_eq`)!
          have hpos_eq : pos.val = w - 1 := by omega
          simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hpos1 : pos.val + 1 < 2 * w + 1 := by omega
          obtain ⟨hts', hrend⟩ := step_endW_inc_eq ts hts m pos hpos1 hc i hi
            (by dsimp [m]; omega)
          refine ⟨updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) i =
              Sum.inr (.klLt (leftPar (cntWallTau m.val)) true (decide (1 = w)) (cntLBit w m.val 0)) := by
            rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hwr]; simp [updateClock, ZipClock.a]; omega)]
            simp [updateClock, hwr, leftCell, show w - 1 < pos.val + 1 by omega]
          have h2' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inl (.endW (cntWallTau m.val)) := by
            rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
            simp [updateClock, wallCell, show pos.val + 1 = w by omega]
          rw [h1', h2']
    · have ha0 : (ts m).a = 0 := by omega
      have hrest : ts m = .rest := by
        cases hc : ts m with
        | rest => rfl
        | toR _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
        | toL _ _ => rw [hc] at ha0; simp [ZipClock.a] at ha0
        | endW _ => rw [hc] at ha0; simp [ZipClock.a] at ha0; omega
      have hi_eq : renderConfig w ts i = Sum.inr (.uCell (cntSegPar m.val) (cntSegBit w m.val (w - 1))) := by
        have hu := renderConfig_at_u ts i hr_lt
          (fun hs0 hs1 => by
            have hfin : (⟨i.val / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = ⟨m.val - 1, by dsimp [m]; omega⟩ :=
              Fin.ext rfl
            rw [hfin, hmod0, hr_eq]; exact Nat.not_lt.mpr (hprev_full hs0))
          (fun hs => by
            have hfin : (⟨i.val / (w + 1), hs⟩ : Fin (cntWalls w)) = m := Fin.ext rfl
            rw [hfin, ha0, hmod0]; omega)
        simpa [show i.val / (w + 1) = m.val from rfl, hmod0, hr_eq] using hu
      rw [hi_eq, hrest] at hrew
      simp only [wallCell, zipFwd, cntWallTau_leftPar, beq_self_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hrew
      rcases hrew with ⟨rfl, rfl⟩
      have hLfree : ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by omega⟩).b < w := by
        intro hm0; have := hprev_full hm0; omega
      obtain ⟨hts', hrend⟩ := step_wake_eq hw ts hts m hrest hLfree i hi rfl (by rw [hmod0]; exact hr_eq)
      refine ⟨updateClock ts m (.toR ⟨0, hw⟩ ⟨0, by omega⟩), hts', ?_⟩
      rw [hrend]
      simp [cntWallTau_leftPar, cntLBit]

private lemma renderConfig_zipFwd_geom3 {w : ℕ}
    (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hr1_lt : i.val % (w + 1) + 1 < w)
    (hrew : zipFwd (renderConfig w ts i, renderConfig w ts ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts' : Fin (cntWalls w) → ZipClock w, ValidClocks w ts' ∧
      renderConfig w ts' =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts k := by
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  have hmod0 : i.val % (w + 1) = r := rfl
  have hr_lt : r < w := by omega
  have hdm : s * (w + 1) + r = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val (w + 1)
  have hdiv1 : (i.val + 1) / (w + 1) = s := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r + 1 < w + 1), zero_add]
  have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
  by_cases hL_act : 0 < s ∧ ∃ (hs1 : s - 1 < cntWalls w), r < (ts ⟨s - 1, hs1⟩).b
  · rcases hL_act with ⟨hspos, hs1, hrb⟩
    let m : Fin (cntWalls w) := ⟨s - 1, hs1⟩
    have hs_eq : m.val + 1 = s := by dsimp [m]; omega
    have hmul : s * (w + 1) = m.val * (w + 1) + w + 1 := by rw [← hs_eq]; ring
    have hi_eq : renderConfig w ts i = Sum.inr (rightCell m.val (ts m) r) :=
      renderConfig_at_right ts m i (by rw [hs_eq]) hr_lt hrb
    rw [hi_eq] at hrew
    by_cases hr1b : r + 1 < (ts m).b
    · have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inr (rightCell m.val (ts m) (r + 1)) := by
        simpa [hmod1] using renderConfig_at_right ts m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
          (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact hr1b)
      rw [hi1_eq] at hrew
      cases hc : ts m with
      | rest => rw [hc] at hr1b; simp [ZipClock.b] at hr1b
      | toR k pos =>
        rw [hc] at hr1b hrew
        dsimp [ZipClock.b] at hr1b
        have hne : r + 1 ≠ k.val := by omega
        simp only [rightCell, hne, decide_false] at hrew
        split_ifs at hrew
        all_goals try (simp [zipFwd] at hrew; done)
        · -- `pos = k + 1 + r + 1`: `R_R_stepR` (`step_toR_inc_eq`)!
          have hpos_eq : pos.val = k.val + 1 + r + 1 := by omega
          simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hpos1 : pos.val + 1 < 2 * k.val + 2 := by omega
          obtain ⟨hts', hrend⟩ := step_toR_inc_eq ts hts m k pos hpos1 hc i hi (by have := k.isLt; omega)
          refine ⟨updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) i =
              Sum.inr (.krLt (rightPar (cntWallTau m.val)) (cntRBit w m.val r) (cntWallCar m.val r)) := by
            rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.b]; omega), hmod0]
            simp [updateClock, rightCell, hpos_eq]
          have h2' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inr (.hrToR (rightPar (cntWallTau m.val)) (decide (r + 1 + 1 = k.val))
                (cntRBit w m.val (r + 1)) (cntWallCar m.val (r + 1)) (cntLBit w m.val k.val) (cntWallCar m.val k.val)) := by
            rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b]; omega)]
            simp [updateClock, hmod1, rightCell, show k.val + 1 + (r + 1) + 1 = pos.val + 1 by omega]
          rw [h1', h2']
      | toL k pos =>
        rw [hc] at hr1b hrew
        dsimp [ZipClock.b] at hr1b
        have hne : r + 1 ≠ k.val + 1 := by omega
        simp only [rightCell, hne, decide_false] at hrew
        split_ifs at hrew
        all_goals try (simp [zipFwd] at hrew; done)
        · -- `pos = k + 1 + (r + 1) + 1`: `R_R_stepL` (`step_toL_dec_eq`)!
          have hpos_eq : pos.val = k.val + 1 + (r + 1) + 1 := by omega
          simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hc' : ts m = .toL k ⟨(k.val + 1 + r + 1) + 1, by omega⟩ :=
            hc.trans (zipClock_toL_eq rfl (by dsimp; omega))
          obtain ⟨hts', hrend⟩ := step_toL_dec_eq ts hts m k (k.val + 1 + r + 1) (by omega) hc' i hi
            (by have := k.isLt; omega)
          refine ⟨updateClock ts m (.toL k ⟨k.val + 1 + r + 1, by omega⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.toL k ⟨k.val + 1 + r + 1, by omega⟩)) i =
              Sum.inr (.hrToL (rightPar (cntWallTau m.val)) false (cntRBit w m.val r)
                (cntWallCar m.val r) (cntWallCar m.val (k.val + 1))) := by
            rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.b]; omega), hmod0]
            simp [updateClock, rightCell, show r ≠ k.val by omega]
          have h2' : renderConfig w (updateClock ts m (.toL k ⟨k.val + 1 + r + 1, by omega⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inr (.krGt (rightPar (cntWallTau m.val)) (decide (r + 1 + 1 = k.val + 1))
                (cntRBit w m.val (r + 1)) (cntWallCar m.val (r + 1))) := by
            rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b]; omega)]
            simp [updateClock, hmod1, rightCell,
              show ¬ (k.val + 1 + (r + 1) + 1 < k.val + 1 + r + 1) by omega]
          rw [h1', h2']
      | endW pos =>
        rw [hc] at hr1b hrew
        dsimp [ZipClock.b] at hr1b
        have hne : r + 1 ≠ w := by omega
        simp only [rightCell, hne, decide_false] at hrew
        split_ifs at hrew
        all_goals try (simp [zipFwd] at hrew; done)
        · -- `pos = w + r + 1`: `R_end_stepR` (`step_endW_inc_eq`)!
          have hpos_eq : pos.val = w + r + 1 := by omega
          simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          have hpos1 : pos.val + 1 < 2 * w + 1 := by omega
          obtain ⟨hts', hrend⟩ := step_endW_inc_eq ts hts m pos hpos1 hc i hi (by omega)
          refine ⟨updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
          rw [hrend]
          have h1' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) i =
              Sum.inr (.krLt (rightPar (cntWallTau m.val)) (cntRBit w m.val r) (cntWallCar m.val r)) := by
            rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.b]; omega), hmod0]
            simp [updateClock, rightCell, hpos_eq]
          have h2' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
              Sum.inr (.hrEnd (rightPar (cntWallTau m.val)) (decide (r + 1 + 1 = w))
                (cntRBit w m.val (r + 1)) (cntWallCar m.val (r + 1))) := by
            rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b]; omega)]
            simp [updateClock, hmod1, rightCell, show w + (r + 1) + 1 = pos.val + 1 by omega]
          rw [h1', h2']
    · have hb_eq : (ts m).b = r + 1 := by dsimp [m] at hr1b ⊢; omega
      by_cases hR_own : ∃ (hs_lt : s < cntWalls w), w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a
      · rcases hR_own with ⟨hs_lt, haR⟩
        have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inr (leftCell s (ts ⟨s, hs_lt⟩) (w - (r + 1))) := by
          simpa [hmod1] using renderConfig_at_left ts hts ⟨s, hs_lt⟩ ⟨i.val + 1, hi⟩ hdiv1
            (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact haR)
        rw [hi1_eq] at hrew
        have hnone := zipFwd_kr_kl_none (rightCell_isKR (m := m.val) (ts m) (by omega) r)
          (leftCell_isKL (m := s) (ts ⟨s, hs_lt⟩) (by omega) (w - (r + 1)))
        rw [hnone] at hrew; cases hrew
      · push Not at hR_own
        have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ =
            Sum.inr (.uCell (cntSegPar s) (cntSegBit w s (r + 1))) := by
          have hu := renderConfig_at_u ts ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; exact hr1_lt)
            (fun _ hs1' => by
              have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1'⟩ : Fin (cntWalls w)) = m :=
                Fin.ext (by dsimp only; rw [hdiv1])
              rw [hfin]; dsimp only; rw [hmod1]; exact hr1b)
            (fun hs' => by
              have hs_lt : s < cntWalls w := by rwa [hdiv1] at hs'
              have hfin : (⟨(i.val + 1) / (w + 1), hs'⟩ : Fin (cntWalls w)) = ⟨s, hs_lt⟩ :=
                Fin.ext (by dsimp only; exact hdiv1)
              rw [hfin]; dsimp only; rw [hmod1]; have := hR_own hs_lt; omega)
          simpa [hdiv1, hmod1] using hu
        rw [hi1_eq] at hrew
        cases hc : ts m with
        | rest => rw [hc] at hb_eq; simp [ZipClock.b] at hb_eq
        | toL k pos =>
          rw [hc] at hrew
          simp only [rightCell] at hrew
          split_ifs at hrew <;> simp [zipFwd] at hrew
        | endW pos => rw [hc] at hb_eq; simp [ZipClock.b] at hb_eq; omega
        | toR k pos =>
          rw [hc] at hb_eq hrew
          have hkr : k.val = r + 1 := hb_eq
          have hpos_le : pos.val ≤ 2 * k.val + 1 := by have := pos.isLt; omega
          have hj_eq : k.val + 1 + r + 1 = 2 * k.val + 1 := by omega
          simp only [rightCell, show r + 1 = k.val from hkr.symm, decide_true] at hrew
          split_ifs at hrew with h1 h2
          · omega
          · have hc' : ts m = .toR k ⟨2 * k.val + 1, by omega⟩ :=
              hc.trans (zipClock_toR_eq rfl (by dsimp; omega))
            have hxor : cntRBit w m.val k.val = xor (cntLBit w m.val k.val) (cntWallCar m.val k.val) :=
              cntRBit_eq_xor k.isLt
            have hseg_r : cntSegBit w s k.val = cntRBit w m.val k.val := by rw [← hs_eq]; rfl
            have hpar_s : cntSegPar s = rightPar (cntWallTau m.val) := by
              rw [← hs_eq, cntWallTau_rightPar]
            simp only [zipFwd, hpar_s, hseg_r, hxor, beq_self_eq_true, Bool.true_and, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            have hRfree : ∀ (hm1 : m.val + 1 < cntWalls w), k.val + 1 + (ts ⟨m.val + 1, hm1⟩).a ≤ w := by
              intro hm1
              have hlt := hR_own (by rw [← hs_eq]; exact hm1)
              have hidx : (⟨s, by rw [← hs_eq]; exact hm1⟩ : Fin (cntWalls w)) = ⟨m.val + 1, hm1⟩ :=
                Fin.ext hs_eq.symm
              rw [hidx] at hlt; omega
            obtain ⟨hts', hrend⟩ := step_toR_bounce_eq ts hts m k hc' hRfree i hi (by omega)
            refine ⟨updateClock ts m (.toL k ⟨2 * k.val + 2, by omega⟩), hts', ?_⟩
            rw [hrend]
            have h1' : renderConfig w (updateClock ts m (.toL k ⟨2 * k.val + 2, by omega⟩)) i =
                Sum.inr (.krLt (rightPar (cntWallTau m.val)) (cntRBit w m.val r) (cntWallCar m.val r)) := by
              rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.b]; omega), hmod0]
              simp [updateClock, rightCell, show k.val + 1 + r + 1 < 2 * k.val + 2 by omega]
            have h2' : renderConfig w (updateClock ts m (.toL k ⟨2 * k.val + 2, by omega⟩)) ⟨i.val + 1, hi⟩ =
                Sum.inr (.hrToL (rightPar (cntWallTau m.val)) true (xor (cntLBit w m.val k.val) (cntWallCar m.val k.val))
                  (cntWallCar m.val k.val) (cntLBit w m.val k.val && cntWallCar m.val k.val)) := by
              rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
                (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.b]; omega)]
              simp [updateClock, hmod1, rightCell, hkr.symm,
                show k.val + 1 + k.val + 1 = 2 * k.val + 2 by omega, hxor, cntWallCar_succ k.isLt]
            rw [h1', h2']
          · simp [zipFwd] at hrew
  · have hnotL : ∀ (r' : ℕ), r ≤ r' →
        0 < s → ∀ (hs1 : s - 1 < cntWalls w), ¬ (r' < (ts ⟨s - 1, hs1⟩).b) := by
      intro r' hrr hs0 hs1 hrb; exact hL_act ⟨hs0, hs1, by omega⟩
    by_cases hs_lt : s < cntWalls w
    · let m : Fin (cntWalls w) := ⟨s, hs_lt⟩
      by_cases ha1 : w - r ≤ (ts m).a
      · have ha2 : w - (r + 1) ≤ (ts m).a := by omega
        have hi_eq : renderConfig w ts i = Sum.inr (leftCell m.val (ts m) (w - r)) :=
          renderConfig_at_left ts hts m i rfl hr_lt ha1
        have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inr (leftCell m.val (ts m) (w - (r + 1))) := by
          simpa [hmod1] using renderConfig_at_left ts hts m ⟨i.val + 1, hi⟩ hdiv1
            (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact ha2)
        rw [hi_eq, hi1_eq] at hrew
        have hne1 : w - r ≠ 1 := by omega
        cases hc : ts m with
        | rest => rw [hc] at ha1; simp [ZipClock.a] at ha1; omega
        | toR k pos =>
          rw [hc] at ha1 ha2 hrew
          dsimp [ZipClock.a] at ha1 ha2
          have hne_a : w - (r + 1) ≠ k.val + 1 := by omega
          simp only [leftCell, hne1, hne_a, decide_false] at hrew
          split_ifs at hrew
          all_goals try (simp [zipFwd] at hrew; done)
          · -- `pos = k + 1 - (w - r)`: `R_L_stepR` (`step_toR_inc_eq`)!
            have hpos_eq : pos.val = k.val + 1 - (w - r) := by omega
            simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            have hpos1 : pos.val + 1 < 2 * k.val + 2 := by omega
            obtain ⟨hts', hrend⟩ := step_toR_inc_eq ts hts m k pos hpos1 hc i hi
              (by have := k.isLt; dsimp [m]; omega)
            refine ⟨updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
            rw [hrend]
            have h1' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) i =
                Sum.inr (.klLt (leftPar (cntWallTau m.val)) false (decide (w - r = k.val + 1)) (cntLBit w m.val (w - r - 1))) := by
              rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.a]; omega), hmod0]
              simp [updateClock, leftCell, hne1, hpos_eq]
            have h2' : renderConfig w (updateClock ts m (.toR k ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
                Sum.inr (.hlToR (leftPar (cntWallTau m.val)) (decide (w - (r + 1) = 1)) false
                  (cntLBit w m.val (w - (r + 1) - 1)) (cntLBit w m.val k.val) (cntWallCar m.val k.val)) := by
              rw [renderConfig_at_left _ hts' m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.a]; omega)]
              simp [updateClock, hmod1, leftCell, hne_a,
                show k.val + 1 - (w - (r + 1)) = pos.val + 1 by omega]
            rw [h1', h2']
        | toL k pos =>
          rw [hc] at ha1 ha2 hrew
          dsimp [ZipClock.a] at ha1 ha2
          have hne_a : w - (r + 1) ≠ k.val + 1 := by omega
          simp only [leftCell, hne1, hne_a, decide_false] at hrew
          split_ifs at hrew
          all_goals try (simp [zipFwd] at hrew; done)
          · -- `pos = k + 1 - (w - (r + 1))`: `R_L_stepL` (`step_toL_dec_eq`)!
            have hpos_eq : pos.val = k.val + 1 - (w - (r + 1)) := by omega
            simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            let p0 := k.val + 1 - (w - r)
            have hc' : ts m = .toL k ⟨p0 + 1, by dsimp [p0]; omega⟩ :=
              hc.trans (zipClock_toL_eq rfl (by dsimp [p0]; omega))
            obtain ⟨hts', hrend⟩ := step_toL_dec_eq ts hts m k p0 (by dsimp [p0]; omega) hc' i hi
              (by have := k.isLt; dsimp [m, p0]; omega)
            refine ⟨updateClock ts m (.toL k ⟨p0, by dsimp [p0]; omega⟩), hts', ?_⟩
            rw [hrend]
            have h1' : renderConfig w (updateClock ts m (.toL k ⟨p0, by dsimp [p0]; omega⟩)) i =
                Sum.inr (.hlToL (leftPar (cntWallTau m.val)) false (decide (w - r = k.val + 1))
                  (cntLBit w m.val (w - r - 1)) (cntWallCar m.val (k.val + 1))) := by
              rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.a]; omega), hmod0]
              simp [updateClock, leftCell, hne1, p0]
            have h2' : renderConfig w (updateClock ts m (.toL k ⟨p0, by dsimp [p0]; omega⟩)) ⟨i.val + 1, hi⟩ =
                Sum.inr (.klGt (leftPar (cntWallTau m.val)) (decide (w - (r + 1) = 1))
                  (cntLBit w m.val (w - (r + 1) - 1))) := by
              rw [renderConfig_at_left _ hts' m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.a]; omega)]
              simp [updateClock, hmod1, leftCell, p0,
                show ¬ (k.val + 1 - (w - (r + 1)) < k.val + 1 - (w - r)) by omega,
                show k.val + 1 - (w - (r + 1)) ≠ k.val + 1 - (w - r) by omega]
            rw [h1', h2']
        | endW pos =>
          rw [hc] at ha1 ha2 hrew
          dsimp [ZipClock.a] at ha1 ha2
          have hne_a : w - (r + 1) ≠ w := by omega
          simp only [leftCell, hne1, hne_a, decide_false] at hrew
          split_ifs at hrew
          all_goals try (simp [zipFwd] at hrew; done)
          · -- `pos = r`: `R_end_stepL` (`step_endW_inc_eq`)!
            have hpos_eq : pos.val = r := by omega
            simp only [zipFwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            have hpos1 : pos.val + 1 < 2 * w + 1 := by omega
            obtain ⟨hts', hrend⟩ := step_endW_inc_eq ts hts m pos hpos1 hc i hi (by dsimp [m]; omega)
            refine ⟨updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩), hts', ?_⟩
            rw [hrend]
            have h1' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) i =
                Sum.inr (.klLt (leftPar (cntWallTau m.val)) false (decide (w - r = w)) (cntLBit w m.val (w - r - 1))) := by
              rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.a]), hmod0]
              simp [updateClock, leftCell, hne1, show w - (w - r) < pos.val + 1 by omega]
            have h2' : renderConfig w (updateClock ts m (.endW ⟨pos.val + 1, hpos1⟩)) ⟨i.val + 1, hi⟩ =
                Sum.inr (.hlEnd (leftPar (cntWallTau m.val)) (decide (w - (r + 1) = 1)) false
                  (cntLBit w m.val (w - (r + 1) - 1))) := by
              rw [renderConfig_at_left _ hts' m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.a])]
              simp [updateClock, hmod1, leftCell, hne_a,
                show w - (w - (r + 1)) = pos.val + 1 by omega]
            rw [h1', h2']
      · have hi_eq : renderConfig w ts i = Sum.inr (.uCell (cntSegPar s) (cntSegBit w s r)) :=
          renderConfig_at_u ts i hr_lt
            (fun hs0 hs1 => hnotL r le_rfl hs0 hs1)
            (fun hs' => by
              have hfin : (⟨i.val / (w + 1), hs'⟩ : Fin (cntWalls w)) = m := Fin.ext rfl
              rw [hfin]; exact ha1)
        rw [hi_eq] at hrew
        by_cases ha2 : w - (r + 1) ≤ (ts m).a
        · have ha_eq : (ts m).a = w - (r + 1) := by omega
          have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ = Sum.inr (leftCell m.val (ts m) (w - (r + 1))) := by
            simpa [hmod1] using renderConfig_at_left ts hts m ⟨i.val + 1, hi⟩ hdiv1
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact ha2)
          rw [hi1_eq] at hrew
          cases hc : ts m with
          | rest => rw [hc] at ha_eq; simp [ZipClock.a] at ha_eq; omega
          | toR k pos =>
            rw [hc] at hrew; simp only [leftCell] at hrew
            split_ifs at hrew <;> simp [zipFwd] at hrew
          | endW pos => rw [hc] at ha_eq; simp [ZipClock.a] at ha_eq; omega
          | toL k pos =>
            rw [hc] at ha_eq hrew
            have hk_eq : k.val + 1 = w - (r + 1) := ha_eq
            have hk1_lt : k.val + 1 < w := by omega
            simp only [leftCell, show w - (r + 1) = k.val + 1 from hk_eq.symm,
              Nat.sub_self, decide_true] at hrew
            split_ifs at hrew with h1 h2
            · simp [zipFwd] at hrew
            · have hc' : ts m = .toL k ⟨0, by omega⟩ :=
                hc.trans (zipClock_toL_eq rfl (by dsimp; omega))
              have hpar_m : cntSegPar s = leftPar (cntWallTau m.val) := (cntWallTau_leftPar m.val).symm
              simp only [zipFwd, hpar_m, beq_self_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hrew
              rcases hrew with ⟨rfl, rfl⟩
              have hLfree : ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by omega⟩).b + (k.val + 2) ≤ w := by
                intro hm0; dsimp [m] at hm0 ⊢; have := hnotL r le_rfl hm0 (by omega); omega
              obtain ⟨hts', hrend⟩ := step_toL_bounce_eq ts hts m k hk1_lt hc' hLfree i hi
                (by dsimp [m]; omega)
              refine ⟨updateClock ts m (.toR ⟨k.val + 1, hk1_lt⟩ ⟨0, by omega⟩), hts', ?_⟩
              rw [hrend]
              have hbit_eq : cntLBit w m.val (k.val + 1) = cntSegBit w s r := by
                unfold cntLBit; dsimp [m]; congr 1; omega
              have h1' : renderConfig w (updateClock ts m (.toR ⟨k.val + 1, hk1_lt⟩ ⟨0, by omega⟩)) i =
                  Sum.inr (.hlToR (leftPar (cntWallTau m.val)) false true (cntSegBit w s r)
                    (cntSegBit w s r) (cntWallCar m.val (k.val + 1))) := by
                rw [renderConfig_at_left _ hts' m i rfl hr_lt (by rw [hmod0]; simp [updateClock, ZipClock.a]; omega), hmod0]
                simp [updateClock, leftCell,
                  show w - r = k.val + 1 + 1 by omega, show k.val + 1 + 1 - 1 = k.val + 1 by omega, hbit_eq]
              have h2' : renderConfig w (updateClock ts m (.toR ⟨k.val + 1, hk1_lt⟩ ⟨0, by omega⟩)) ⟨i.val + 1, hi⟩ =
                  Sum.inr (.klGt (leftPar (cntWallTau m.val)) (decide (k.val + 1 = 1))
                    (cntLBit w m.val (k.val + 1 - 1))) := by
                rw [renderConfig_at_left _ hts' m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                  (by dsimp; rw [hmod1]; simp [updateClock, ZipClock.a]; omega)]
                simp [updateClock, hmod1, leftCell, show w - (r + 1) = k.val + 1 from hk_eq.symm]
              rw [h1', h2']
            · omega
        · have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ =
              Sum.inr (.uCell (cntSegPar s) (cntSegBit w s (r + 1))) := by
            have hu := renderConfig_at_u ts ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; exact hr1_lt)
              (fun hs0 hs1 => by
                have hs0' : 0 < s := by rwa [hdiv1] at hs0
                have hs1' : s - 1 < cntWalls w := by rwa [hdiv1] at hs1
                have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = ⟨s - 1, hs1'⟩ :=
                  Fin.ext (by dsimp only; rw [hdiv1])
                rw [hfin]; dsimp only; rw [hmod1]; exact hnotL (r + 1) (by omega) hs0' hs1')
              (fun hs' => by
                have hfin : (⟨(i.val + 1) / (w + 1), hs'⟩ : Fin (cntWalls w)) = m :=
                  Fin.ext (by dsimp only; exact hdiv1)
                rw [hfin]; dsimp only; rw [hmod1]; exact ha2)
            simpa [hdiv1, hmod1] using hu
          rw [hi1_eq] at hrew; simp [zipFwd] at hrew
    · have hi_eq : renderConfig w ts i = Sum.inr (.uCell (cntSegPar s) (cntSegBit w s r)) :=
        renderConfig_at_u ts i hr_lt (fun hs0 hs1 => hnotL r le_rfl hs0 hs1) (fun hs => absurd hs hs_lt)
      have hi1_eq : renderConfig w ts ⟨i.val + 1, hi⟩ =
          Sum.inr (.uCell (cntSegPar s) (cntSegBit w s (r + 1))) := by
        have hu := renderConfig_at_u ts ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; exact hr1_lt)
          (fun hs0 hs1 => by
            have hs0' : 0 < s := by rwa [hdiv1] at hs0
            have hs1' : s - 1 < cntWalls w := by rwa [hdiv1] at hs1
            have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = ⟨s - 1, hs1'⟩ :=
              Fin.ext (by dsimp only; rw [hdiv1])
            rw [hfin]; dsimp only; rw [hmod1]; exact hnotL (r + 1) (by omega) hs0' hs1')
          (fun hs => absurd (by rwa [hdiv1] at hs) hs_lt)
        simpa [hdiv1, hmod1] using hu
      rw [hi_eq, hi1_eq] at hrew; simp [zipFwd] at hrew

/-- Core forward invariance: if `zipFwd` fires on bond `(i, i + 1)` of `renderConfig w ts`,
    the rewritten configuration is `renderConfig w ts'` for a valid updated clock tuple `ts'`. -/
theorem renderConfig_zipFwd {w : ℕ} (hw : 1 ≤ w)
    (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hrew : zipFwd (renderConfig w ts i, renderConfig w ts ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts' : Fin (cntWalls w) → ZipClock w, ValidClocks w ts' ∧
      renderConfig w ts' =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts k := by
  have hr_le : i.val % (w + 1) ≤ w := by have := Nat.mod_lt i.val (show 0 < w + 1 by omega); omega
  by_cases hrw : i.val % (w + 1) = w
  · exact renderConfig_zipFwd_geom1 hw ts hts i hi x y hrw hrew
  · by_cases hrw1 : i.val % (w + 1) + 1 = w
    · exact renderConfig_zipFwd_geom2 hw ts hts i hi x y hrw1 hrew
    · exact renderConfig_zipFwd_geom3 ts hts i hi x y (by omega) hrew

private lemma validClocks_updateClock_shrink {w : ℕ}
    (ts : Fin (cntWalls w) → ZipClock w) (hts : ValidClocks w ts)
    (m : Fin (cntWalls w)) (c : ZipClock w)
    (ha : c.a ≤ (ts m).a) (hb : c.b ≤ (ts m).b)
    (hend : ∀ pos, c = .endW pos → 0 < m.val) :
    ValidClocks w (updateClock ts m c) := by
  refine validClocks_updateClock ts hts m c ?_ ?_ hend
  · intro hm0
    have h1 := hts.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
    have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
    rw [hidx] at h1; omega
  · intro hm1; have h1 := hts.1 m hm1; omega

private lemma xor_xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private lemma renderConfig_zipBwd_geom1 {w : ℕ} (hw : 1 ≤ w)
    (ts' : Fin (cntWalls w) → ZipClock w) (hts' : ValidClocks w ts')
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hrw : i.val % (w + 1) = w)
    (hrew : zipBwd (renderConfig w ts' i, renderConfig w ts' ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts : Fin (cntWalls w) → ZipClock w, ValidClocks w ts ∧
      renderConfig w ts =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts' k := by
  let s := i.val / (w + 1)
  have hw1 : cntWalls w + 1 = cntSegs w := cntWalls_add_one hw
  have hdiv_lt : s < cntSegs w := by
    have h1 : i.val < cntSegs w * (w + 1) := by have := i.isLt; unfold cntLen at this; omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hdm : s * (w + 1) + w = i.val := by
    have := Nat.div_add_mod i.val (w + 1); rw [mul_comm, hrw] at this; exact this
  have hs_lt : s < cntWalls w := by
    by_contra hge
    have hseq : s = cntWalls w := by omega
    have hilen : i.val + 1 = cntSegs w * (w + 1) := by
      rw [← hw1, add_mul, one_mul, ← hseq]; omega
    unfold cntLen at hi; omega
  let m : Fin (cntWalls w) := ⟨s, hs_lt⟩
  have hdiv1 : (i.val + 1) / (w + 1) = m.val + 1 := by
    have heq : i.val + 1 = (w + 1) * (m.val + 1) := by dsimp [m]; nlinarith
    rw [heq, Nat.mul_div_right _ (by omega)]
  have hmod1 : (i.val + 1) % (w + 1) = 0 := by
    have heq : i.val + 1 = (w + 1) * (m.val + 1) := by dsimp [m]; nlinarith
    rw [heq, Nat.mul_mod_right]
  have hi_eq : renderConfig w ts' i = Sum.inl (wallCell m.val (ts' m)) :=
    renderConfig_at_wall ts' m i rfl hrw
  rw [hi_eq] at hrew
  by_cases hb0 : 0 < (ts' m).b
  · have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ = Sum.inr (rightCell m.val (ts' m) 0) := by
      simpa [hmod1] using renderConfig_at_right ts' m ⟨i.val + 1, hi⟩ hdiv1
        (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod1]; exact hb0)
    rw [hi1_eq] at hrew
    cases hc : ts' m with
    | rest => rw [hc] at hb0; simp [ZipClock.b] at hb0
    | toR k pos =>
      rw [hc] at hb0 hrew
      dsimp [ZipClock.b] at hb0
      have hk0 : k.val ≠ 0 := by omega
      simp only [wallCell, rightCell, hk0, ne_eq, not_false_eq_true, decide_true] at hrew
      split_ifs at hrew
      all_goals try (simp [zipBwd] at hrew; done)
      · -- `pos = k + 2`: `R_W_enterR_old⁻¹` (`step_toR_inc_eq`)!
        have hpos_eq : pos.val = k.val + 2 := by omega
        have hpos_lt := pos.isLt
        simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        let c : ZipClock w := .toR k ⟨k.val + 1, by omega⟩
        have hts : ValidClocks w (updateClock ts' m c) :=
          validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
            (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
        have hstep2 := (step_toR_inc_eq (updateClock ts' m c) hts m k ⟨k.val + 1, by omega⟩
          (by dsimp; omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [m]; omega)).2
        dsimp only at hstep2
        have heq_f : updateClock (updateClock ts' m c) m (.toR k ⟨k.val + 1 + 1, by omega⟩) =
            updateClock (updateClock ts' m c) m (ts' m) := by
          rw [hc]; congr 1; exact zipClock_toR_eq rfl (by dsimp; omega)
        rw [heq_f] at hstep2
        refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
        · rw [renderConfig_at_wall _ m i rfl hrw]
          simp [updateClock, c, wallCell, hk0]
        · rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
            (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.b]; omega)]
          simp [updateClock, c, hmod1, rightCell]
    | toL k pos =>
      rw [hc] at hb0 hrew
      simp only [wallCell, rightCell] at hrew
      split_ifs at hrew
      all_goals try (simp [zipBwd] at hrew; done)
      all_goals try omega
      · -- `pos = k + 1`: `R_R_enterW⁻¹` (`step_toL_dec_eq`)!
        have hpos_eq : pos.val = k.val + 1 := by omega
        simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        let c : ZipClock w := .toL k ⟨k.val + 2, by omega⟩
        have hts : ValidClocks w (updateClock ts' m c) :=
          validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
            (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
        have hstep2 := (step_toL_dec_eq (updateClock ts' m c) hts m k (k.val + 1)
          (by omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [m]; omega)).2
        have heq_f : updateClock (updateClock ts' m c) m (.toL k ⟨k.val + 1, by omega⟩) =
            updateClock (updateClock ts' m c) m (ts' m) := by
          rw [hc]; congr 1; exact zipClock_toL_eq rfl (by dsimp; omega)
        rw [heq_f] at hstep2
        refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
        · rw [renderConfig_at_wall _ m i rfl hrw]
          simp [updateClock, c, wallCell]
        · rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
            (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.b])]
          simp [updateClock, c, hmod1, rightCell]
      · -- `pos = k + 2`: `R_W_enterR_new⁻¹` ONLY when `k = 0` (`step_toR_bounce_eq`)!
        have hpos_eq : pos.val = k.val + 2 := by omega
        by_cases hk0 : k.val = 0
        · have hxor : cntRBit w m.val 0 = xor (cntLBit w m.val 0) (cntWallCar m.val 0) :=
            cntRBit_eq_xor hw
          have hcar1 : cntWallCar m.val 1 = (!(cntRBit w m.val 0) && cntWallCar m.val 0) := by
            rw [cntWallCar_succ hw, hxor]
            cases cntLBit w m.val 0 <;> cases cntWallCar m.val 0 <;> rfl
          simp only [hk0, decide_true, zipBwd, cntWallTau_rightPar, hcar1, beq_self_eq_true,
            Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          let c : ZipClock w := .toR ⟨0, hw⟩ ⟨1, by omega⟩
          have hts : ValidClocks w (updateClock ts' m c) :=
            validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a, hk0])
              (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
          have hRfree : ∀ (hm1 : m.val + 1 < cntWalls w),
              (0 : ℕ) + 1 + (updateClock ts' m c ⟨m.val + 1, hm1⟩).a ≤ w := by
            intro hm1
            have hne : (⟨m.val + 1, hm1⟩ : Fin (cntWalls w)) ≠ m := by
              intro e; have := congr_arg Fin.val e; simp at this
            have h1 := hts'.1 m hm1; rw [hc] at h1; simp [updateClock, hne, ZipClock.b, hk0] at h1 ⊢; omega
          have hstep2 := (step_toR_bounce_eq (updateClock ts' m c) hts m ⟨0, hw⟩
            (by simp [updateClock, c]) hRfree i hi (by dsimp [m]; omega)).2
          dsimp only at hstep2
          have heq_f : updateClock (updateClock ts' m c) m (.toL ⟨0, hw⟩ ⟨2 * (⟨0, hw⟩ : Fin w).val + 2, by omega⟩) =
              updateClock (updateClock ts' m c) m (ts' m) := by
            rw [hc]; congr 1; exact zipClock_toL_eq (by dsimp; omega) (by dsimp; omega)
          rw [heq_f] at hstep2
          refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
          · rw [renderConfig_at_wall _ m i rfl hrw]
            simp [updateClock, c, wallCell, hxor]
          · have hu := renderConfig_at_u (updateClock ts' m c) ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; omega)
              (fun _ hs1 => by
                have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = m :=
                  Fin.ext (by dsimp only; rw [hdiv1]; omega)
                rw [hfin]; dsimp only; rw [hmod1]; simp [updateClock, c, ZipClock.b])
              (fun hs' => by
                have hm1 : m.val + 1 < cntWalls w := by rwa [hdiv1] at hs'
                have hfin : (⟨(i.val + 1) / (w + 1), hs'⟩ : Fin (cntWalls w)) = ⟨m.val + 1, hm1⟩ :=
                  Fin.ext (by dsimp only; exact hdiv1)
                rw [hfin]; dsimp only; rw [hmod1]; have := hRfree hm1; omega)
            simpa [hdiv1, hmod1, cntWallTau_rightPar, cntRBit] using hu
        · have hdec : decide (0 + 1 = k.val + 1) = false := by simp [hk0]
          rw [hdec] at hrew; simp [zipBwd] at hrew
    | endW pos =>
      rw [hc] at hb0 hrew
      simp only [wallCell, rightCell] at hrew
      split_ifs at hrew
      all_goals try (simp [zipBwd] at hrew; done)
      · -- `pos = w + 1`: `R_end_exitW⁻¹` (`step_endW_inc_eq`)!
        have hpos_eq : pos.val = w + 1 := by omega
        have hpos_lt := pos.isLt
        simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        let c : ZipClock w := .endW ⟨w, by omega⟩
        have hts : ValidClocks w (updateClock ts' m c) :=
          validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
            (by rw [hc]; simp [c, ZipClock.b]) (fun _ _ => hts'.2 m pos hc)
        have hstep2 := (step_endW_inc_eq (updateClock ts' m c) hts m ⟨w, by omega⟩
          (by dsimp; omega) (by simp [updateClock, c]) i hi (by dsimp [m]; omega)).2
        dsimp only at hstep2
        have heq_f : updateClock (updateClock ts' m c) m (.endW ⟨w + 1, by omega⟩) =
            updateClock (updateClock ts' m c) m (ts' m) := by
          rw [hc]; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
        rw [heq_f] at hstep2
        refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
        · rw [renderConfig_at_wall _ m i rfl hrw]
          simp [updateClock, c, wallCell]
        · rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
            (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.b]; omega)]
          simp [updateClock, c, hmod1, rightCell]
  · have hb_eq : (ts' m).b = 0 := by omega
    by_cases hnext_own : ∃ (hm1 : m.val + 1 < cntWalls w), w ≤ (ts' ⟨m.val + 1, hm1⟩).a
    · rcases hnext_own with ⟨hm1, haR⟩
      let m1 : Fin (cntWalls w) := ⟨m.val + 1, hm1⟩
      have haR_eq : (ts' m1).a = w := le_antisymm (ts' m1).a_le haR
      have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ = Sum.inr (leftCell m1.val (ts' m1) w) := by
        simpa [hmod1] using renderConfig_at_left ts' hts' m1 ⟨i.val + 1, hi⟩ hdiv1
          (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod1]; exact haR)
      rw [hi1_eq] at hrew
      cases hc1 : ts' m1 with
      | rest => rw [hc1] at haR_eq; simp [ZipClock.a] at haR_eq; omega
      | toR k pos =>
        rw [hc1] at hrew
        rcases wall_b0_cases (m := m.val) hw (ts' m) hb_eq with hw0 | hw0 | hw0 <;>
          (rw [hw0] at hrew; simp only [leftCell] at hrew; split_ifs at hrew <;> simp [zipBwd] at hrew)
      | toL k pos =>
        rw [hc1] at hrew
        rcases wall_b0_cases (m := m.val) hw (ts' m) hb_eq with hw0 | hw0 | hw0 <;>
          (rw [hw0] at hrew; simp only [leftCell] at hrew; split_ifs at hrew <;> simp [zipBwd] at hrew)
      | endW pos =>
        rw [hc1] at hrew
        have hpar1 : leftPar (cntWallTau m1.val) = rightPar (cntWallTau m.val) := by
          rw [cntWallTau_leftPar, cntWallTau_rightPar]
        simp only [leftCell, Nat.sub_self, decide_true] at hrew
        split_ifs at hrew with hpos_gt hpos_eq
        · rcases wall_b0_cases (m := m.val) hw (ts' m) hb_eq with hw0 | hw0 | hw0 <;>
            (rw [hw0] at hrew; simp [zipBwd] at hrew)
        · have hc1' : ts' m1 = .endW ⟨0, by omega⟩ := by
            rw [hc1]; congr 1; exact Fin.ext (by dsimp; omega)
          have hxy : x = Sum.inl (wallCell m.val (ts' m)) ∧
              y = Sum.inr (.hlToL (leftPar (cntWallTau m1.val)) (decide (w = 1)) true
                (cntLBit w m1.val (w - 1)) false) := by
            rcases wall_b0_cases (m := m.val) hw (ts' m) hb_eq with hw0 | hw0 | hw0 <;>
              (rw [hw0] at hrew ⊢; simp [zipBwd, hpar1] at hrew; exact ⟨hrew.1.symm, by rw [hpar1]; exact hrew.2.symm⟩)
          rcases hxy with ⟨rfl, rfl⟩
          let c : ZipClock w := .toL ⟨w - 1, by omega⟩ ⟨0, by omega⟩
          have hts : ValidClocks w (updateClock ts' m1 c) :=
            validClocks_updateClock_shrink ts' hts' m1 c (by rw [hc1']; simp [c, ZipClock.a]; omega)
              (by rw [hc1']; simp [c, ZipClock.b]; omega) (fun _ h => by dsimp [c] at h; cases h)
          have hi1_val : i.val + 1 = m1.val * (w + 1) := by dsimp [m1, m]; rw [add_mul, one_mul]; omega
          have hstep2 := (step_end_start_eq hw (updateClock ts' m1 c) hts m1 (by dsimp [m1]; omega)
            (by simp [updateClock, c]) i hi hi1_val).2
          have heq_f : updateClock (updateClock ts' m1 c) m1 (.endW ⟨0, by omega⟩) =
              updateClock (updateClock ts' m1 c) m1 (ts' m1) := by rw [hc1']
          have hne_mm1 : m ≠ m1 := by intro e; have := congr_arg Fin.val e; dsimp [m1] at this; omega
          have hx_eq : renderConfig w (updateClock ts' m1 c) i = Sum.inl (wallCell m.val (ts' m)) := by
            rw [renderConfig_at_wall _ m i rfl hrw]; simp [updateClock, hne_mm1]
          have hy_eq : renderConfig w (updateClock ts' m1 c) ⟨i.val + 1, hi⟩ =
              Sum.inr (.hlToL (leftPar (cntWallTau m1.val)) (decide (w = 1)) true
                (cntLBit w m1.val (w - 1)) false) := by
            rw [renderConfig_at_left _ hts m1 ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; omega)
              (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.a]; omega)]
            have hcar_top : cntWallCar m1.val w = false := cntWallCar_top hw hm1
            simp [updateClock, c, hmod1, leftCell, show w - 1 + 1 = w by omega, hcar_top]
          have hstep_eq : renderConfig w (updateClock (updateClock ts' m1 c) m1 (ts' m1)) =
              fun k => if k = i then renderConfig w (updateClock (updateClock ts' m1 c) m1 (ts' m1)) i
                else if k = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock (updateClock ts' m1 c) m1 (ts' m1)) ⟨i.val + 1, hi⟩
                else renderConfig w (updateClock ts' m1 c) k := by
            rw [heq_f] at hstep2
            funext k
            by_cases h1' : k = i
            · subst h1'; simp only [↓reduceIte]
            · by_cases h2' : k = ⟨i.val + 1, hi⟩
              · subst h2'; simp only [h1', ↓reduceIte]
              · rw [hstep2]; simp only [h1', h2', ↓reduceIte]
          exact flip_updateClock_step ts' m1 c hts i hi _ _ hstep_eq hx_eq hy_eq
        · omega
    · push Not at hnext_own
      have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ =
          Sum.inr (.uCell (cntSegPar (m.val + 1)) (cntSegBit w (m.val + 1) 0)) := by
        have hu := renderConfig_at_u ts' ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; omega)
          (fun _ hs1 => by
            have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = m :=
              Fin.ext (by dsimp only; rw [hdiv1]; omega)
            rw [hfin]; dsimp only; rw [hmod1, hb_eq]; omega)
          (fun hs => by
            have hm1 : m.val + 1 < cntWalls w := by rwa [hdiv1] at hs
            have hfin : (⟨(i.val + 1) / (w + 1), hs⟩ : Fin (cntWalls w)) = ⟨m.val + 1, hm1⟩ :=
              Fin.ext (by dsimp only; exact hdiv1)
            rw [hfin]; dsimp only; rw [hmod1, Nat.sub_zero]; have := hnext_own hm1; omega)
        simpa [hdiv1, hmod1] using hu
      rw [hi1_eq, zipBwd_right_u_none] at hrew; cases hrew

private lemma renderConfig_zipBwd_geom2 {w : ℕ} (hw : 1 ≤ w)
    (ts' : Fin (cntWalls w) → ZipClock w) (hts' : ValidClocks w ts')
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hrw1 : i.val % (w + 1) + 1 = w)
    (hrew : zipBwd (renderConfig w ts' i, renderConfig w ts' ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts : Fin (cntWalls w) → ZipClock w, ValidClocks w ts ∧
      renderConfig w ts =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts' k := by
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  have hmod0 : i.val % (w + 1) = r := rfl
  have hr_lt : r < w := by omega
  have hr_eq : r = w - 1 := by omega
  have hw1 : cntWalls w + 1 = cntSegs w := cntWalls_add_one hw
  have hdiv_lt : s < cntSegs w := by
    have h1 : i.val < cntSegs w * (w + 1) := by have := i.isLt; unfold cntLen at this; omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hdm : s * (w + 1) + r = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val (w + 1)
  have hdiv1 : (i.val + 1) / (w + 1) = s := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r + 1 < w + 1), zero_add]
  have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
  have hs_lt : s < cntWalls w := by
    by_contra hge
    have hseq : s = cntWalls w := by omega
    have hilen : i.val + 1 = cntSegs w * (w + 1) - 1 := by
      rw [← hw1, add_mul, one_mul, ← hseq]; omega
    unfold cntLen at hi; omega
  let m : Fin (cntWalls w) := ⟨s, hs_lt⟩
  have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ = Sum.inl (wallCell m.val (ts' m)) :=
    renderConfig_at_wall ts' m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)
  rw [hi1_eq] at hrew
  by_cases ha0 : 0 < (ts' m).a
  · have hwr : w - i.val % (w + 1) = 1 := by rw [hmod0]; omega
    have hi_eq : renderConfig w ts' i = Sum.inr (leftCell m.val (ts' m) 1) := by
      simpa [hwr] using renderConfig_at_left ts' hts' m i rfl hr_lt (by rw [hwr]; omega)
    rw [hi_eq] at hrew
    cases hc : ts' m with
    | rest => rw [hc] at ha0; simp [ZipClock.a] at ha0
    | toR k pos =>
      rw [hc] at ha0 hrew
      simp only [wallCell, leftCell, Nat.add_sub_cancel, decide_true] at hrew
      split_ifs at hrew
      all_goals try (simp [zipBwd] at hrew; done)
      all_goals try omega
      · -- `pos = k + 1`: `R_L_enterW⁻¹` (`step_toR_inc_eq`)!
        have hpos_eq : pos.val = k.val + 1 := by omega
        have hdec_eq : decide (1 = k.val + 1) = !decide (k.val ≠ 0) := by
          by_cases hk0 : k.val = 0 <;> simp [hk0]
        simp only [zipBwd, hdec_eq, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        let c : ZipClock w := .toR k ⟨k.val, by omega⟩
        have hts : ValidClocks w (updateClock ts' m c) :=
          validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
            (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
        have hstep2 := (step_toR_inc_eq (updateClock ts' m c) hts m k ⟨k.val, by omega⟩
          (by dsimp; omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [m]; omega)).2
        dsimp only at hstep2
        have heq_f : updateClock (updateClock ts' m c) m (.toR k ⟨k.val + 1, by omega⟩) =
            updateClock (updateClock ts' m c) m (ts' m) := by
          rw [hc]; congr 1; exact zipClock_toR_eq rfl (by dsimp; omega)
        rw [heq_f] at hstep2
        refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
        · rw [renderConfig_at_left _ hts m i rfl hr_lt (by rw [hwr]; simp [updateClock, c, ZipClock.a]), hwr]
          simp [updateClock, c, leftCell]
        · rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
          simp [updateClock, c, wallCell]
      · -- `pos = k` and `pos < k + 1` -> ONLY `k = 0, pos = 0`: `R_wake⁻¹` (`step_wake_eq`)!
        have hpos_eq : pos.val = k.val := by omega
        by_cases hk0 : k.val = 0
        · simp only [hk0, ne_eq, not_true_eq_false, decide_false, decide_true,
            zipBwd, cntWallTau_leftPar, cntWallCar_zero, beq_self_eq_true, Bool.and_self,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          let c : ZipClock w := .rest
          have hts : ValidClocks w (updateClock ts' m c) :=
            validClocks_updateClock_shrink ts' hts' m c (by simp [c, ZipClock.a])
              (by simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
          have hLfree : ∀ (hm0 : 0 < m.val), (updateClock ts' m c ⟨m.val - 1, by have := m.isLt; omega⟩).b < w := by
            intro hm0
            have hne : (⟨m.val - 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) ≠ m := by
              intro e; have := congr_arg Fin.val e; simp at this; omega
            have h1' := hts'.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
            have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
            rw [hidx, hc] at h1'; simp [updateClock, hne, ZipClock.a] at h1' ⊢; omega
          have hstep2 := (step_wake_eq hw (updateClock ts' m c) hts m (by simp [updateClock, c]) hLfree
            i hi rfl (by rw [hmod0]; exact hr_eq)).2
          dsimp only at hstep2
          have heq_f : updateClock (updateClock ts' m c) m (.toR ⟨0, hw⟩ ⟨0, by omega⟩) =
              updateClock (updateClock ts' m c) m (ts' m) := by
            rw [hc]; congr 1; exact zipClock_toR_eq (by dsimp; omega) (by dsimp; omega)
          have hstep_eq : renderConfig w (updateClock (updateClock ts' m c) m (ts' m)) =
              fun k' => if k' = i then renderConfig w (updateClock (updateClock ts' m c) m (ts' m)) i
                else if k' = ⟨i.val + 1, hi⟩ then renderConfig w (updateClock (updateClock ts' m c) m (ts' m)) ⟨i.val + 1, hi⟩
                else renderConfig w (updateClock ts' m c) k' := by
            rw [heq_f] at hstep2
            rw [hstep2]; funext k'; split_ifs with h1' h2''
            · subst h1'; simp
            · subst h2''; simp [h1']
            · rfl
          refine flip_updateClock_step ts' m c hts i hi _ _ hstep_eq ?_ ?_
          · have hu := renderConfig_at_u (updateClock ts' m c) i hr_lt
              (fun hs0 hs1 => by
                have hfin : (⟨i.val / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = ⟨m.val - 1, by dsimp [m]; omega⟩ :=
                  Fin.ext rfl
                rw [hfin, hmod0]; have := hLfree hs0; omega)
              (fun hs' => by
                have hfin : (⟨i.val / (w + 1), hs'⟩ : Fin (cntWalls w)) = m := Fin.ext rfl
                rw [hfin, hmod0]; simp [updateClock, c, ZipClock.a]; omega)
            simpa [show i.val / (w + 1) = m.val from rfl, hmod0, hr_eq, cntWallTau_leftPar, cntLBit] using hu
          · rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
            simp [updateClock, c, wallCell]
        · simp [hk0, zipBwd] at hrew
    | toL k pos =>
      rw [hc] at ha0 hrew
      simp only [wallCell, leftCell, Nat.add_sub_cancel, decide_true] at hrew
      split_ifs at hrew
      all_goals try (simp [zipBwd] at hrew; done)
      · -- `pos = k`: `R_W_enterL⁻¹` (`step_toL_dec_eq`)!
        have hpos_eq : pos.val = k.val := by omega
        simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        let c : ZipClock w := .toL k ⟨k.val + 1, by omega⟩
        have hts : ValidClocks w (updateClock ts' m c) :=
          validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
            (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
        have hstep2 := (step_toL_dec_eq (updateClock ts' m c) hts m k k.val
          (by omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [m]; omega)).2
        have heq_f : updateClock (updateClock ts' m c) m (.toL k ⟨k.val, by omega⟩) =
            updateClock (updateClock ts' m c) m (ts' m) := by
          rw [hc]; congr 1; exact zipClock_toL_eq rfl (by dsimp; omega)
        rw [heq_f] at hstep2
        refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
        · rw [renderConfig_at_left _ hts m i rfl hr_lt (by rw [hwr]; simp [updateClock, c, ZipClock.a]), hwr]
          simp [updateClock, c, leftCell]
        · rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
          simp [updateClock, c, wallCell]
    | endW pos =>
      rw [hc] at ha0 hrew
      simp only [wallCell, leftCell, decide_true] at hrew
      split_ifs at hrew
      all_goals try (simp [zipBwd] at hrew; done)
      · -- `pos = w`: `R_end_enterW⁻¹` (`step_endW_inc_eq`)!
        have hpos_eq : pos.val = w := by omega
        simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
        rcases hrew with ⟨rfl, rfl⟩
        let c : ZipClock w := .endW ⟨w - 1, by omega⟩
        have hts : ValidClocks w (updateClock ts' m c) :=
          validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
            (by rw [hc]; simp [c, ZipClock.b]) (fun _ _ => hts'.2 m pos hc)
        have hstep2 := (step_endW_inc_eq (updateClock ts' m c) hts m ⟨w - 1, by omega⟩
          (by dsimp; omega) (by simp [updateClock, c]) i hi (by dsimp [m]; omega)).2
        dsimp only at hstep2
        have heq_f : updateClock (updateClock ts' m c) m (.endW ⟨w - 1 + 1, by omega⟩) =
            updateClock (updateClock ts' m c) m (ts' m) := by
          rw [hc]; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
        rw [heq_f] at hstep2
        refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
        · rw [renderConfig_at_left _ hts m i rfl hr_lt (by rw [hwr]; simp [updateClock, c, ZipClock.a]; omega), hwr]
          simp [updateClock, c, leftCell]
        · rw [renderConfig_at_wall _ m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hrw1)]
          simp [updateClock, c, wallCell, show w - 1 < w by omega]
  · have ha0' : (ts' m).a = 0 := by omega
    have hrest : ts' m = .rest := by
      cases hc : ts' m with
      | rest => rfl
      | toR _ _ => rw [hc] at ha0'; simp [ZipClock.a] at ha0'
      | toL _ _ => rw [hc] at ha0'; simp [ZipClock.a] at ha0'
      | endW _ => rw [hc] at ha0'; simp [ZipClock.a] at ha0'; omega
    rw [hrest] at hrew
    by_cases hprev_full : ∃ (hm0 : 0 < m.val), w - 1 < (ts' ⟨m.val - 1, by omega⟩).b
    · rcases hprev_full with ⟨hm0, hbL⟩
      let m0 : Fin (cntWalls w) := ⟨m.val - 1, by omega⟩
      have hi_eq : renderConfig w ts' i = Sum.inr (rightCell m0.val (ts' m0) (w - 1)) := by
        simpa [hmod0, hr_eq] using renderConfig_at_right ts' m0 i
          (by change s = m0.val + 1; dsimp [m0, m] at hm0 ⊢; omega) hr_lt (by rw [hmod0, hr_eq]; exact hbL)
      rw [hi_eq, wallCell, zipBwd_kr_rest_none (rightCell_isKR (ts' m0) (by dsimp [m0]; omega) (w - 1))] at hrew
      cases hrew
    · push Not at hprev_full
      have hi_eq : renderConfig w ts' i = Sum.inr (.uCell (cntSegPar m.val) (cntSegBit w m.val (w - 1))) := by
        have hu := renderConfig_at_u ts' i hr_lt
          (fun hs0 hs1 => by
            have hfin : (⟨i.val / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = ⟨m.val - 1, by dsimp [m]; omega⟩ :=
              Fin.ext rfl
            rw [hfin, hmod0, hr_eq]; exact Nat.not_lt.mpr (hprev_full hs0))
          (fun hs => by
            have hfin : (⟨i.val / (w + 1), hs⟩ : Fin (cntWalls w)) = m := Fin.ext rfl
            rw [hfin, ha0', hmod0]; omega)
        simpa [show i.val / (w + 1) = m.val from rfl, hmod0, hr_eq] using hu
      rw [hi_eq, zipBwd_left_u_none] at hrew; cases hrew

private lemma renderConfig_zipBwd_geom3 {w : ℕ}
    (ts' : Fin (cntWalls w) → ZipClock w) (hts' : ValidClocks w ts')
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hr1_lt : i.val % (w + 1) + 1 < w)
    (hrew : zipBwd (renderConfig w ts' i, renderConfig w ts' ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts : Fin (cntWalls w) → ZipClock w, ValidClocks w ts ∧
      renderConfig w ts =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts' k := by
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  have hmod0 : i.val % (w + 1) = r := rfl
  have hr_lt : r < w := by omega
  have hdm : s * (w + 1) + r = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val (w + 1)
  have hdiv1 : (i.val + 1) / (w + 1) = s := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r + 1 < w + 1), zero_add]
  have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
    have heq : i.val + 1 = (r + 1) + (w + 1) * s := by rw [mul_comm]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
  by_cases hL_act : 0 < s ∧ ∃ (hs1 : s - 1 < cntWalls w), r < (ts' ⟨s - 1, hs1⟩).b
  · rcases hL_act with ⟨hspos, hs1, hrb⟩
    let m : Fin (cntWalls w) := ⟨s - 1, hs1⟩
    have hs_eq : m.val + 1 = s := by dsimp [m]; omega
    have hmul : s * (w + 1) = m.val * (w + 1) + w + 1 := by rw [← hs_eq]; ring
    have hi_eq : renderConfig w ts' i = Sum.inr (rightCell m.val (ts' m) r) :=
      renderConfig_at_right ts' m i (by rw [hs_eq]) hr_lt hrb
    rw [hi_eq] at hrew
    by_cases hr1b : r + 1 < (ts' m).b
    · have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ = Sum.inr (rightCell m.val (ts' m) (r + 1)) := by
        simpa [hmod1] using renderConfig_at_right ts' m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
          (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact hr1b)
      rw [hi1_eq] at hrew
      cases hc : ts' m with
      | rest => rw [hc] at hr1b; simp [ZipClock.b] at hr1b
      | toR k pos =>
        rw [hc] at hr1b hrew
        dsimp [ZipClock.b] at hr1b
        have hne : r + 1 ≠ k.val := by omega
        simp only [rightCell, hne, decide_false] at hrew
        split_ifs at hrew
        all_goals try (simp [zipBwd] at hrew; done)
        · -- `pos = k + 1 + (r + 1) + 1`: `R_R_stepR⁻¹` (`step_toR_inc_eq`)!
          have hpos_eq : pos.val = k.val + 1 + (r + 1) + 1 := by omega
          simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          let p0 := k.val + 1 + r + 1
          let c : ZipClock w := .toR k ⟨p0, by dsimp [p0]; omega⟩
          have hts : ValidClocks w (updateClock ts' m c) :=
            validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
              (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
          have hstep2 := (step_toR_inc_eq (updateClock ts' m c) hts m k ⟨p0, by dsimp [p0]; omega⟩
            (by dsimp [p0]; omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [p0]; omega)).2
          dsimp only at hstep2
          have heq_f : updateClock (updateClock ts' m c) m (.toR k ⟨p0 + 1, by dsimp [p0]; omega⟩) =
              updateClock (updateClock ts' m c) m (ts' m) := by
            rw [hc]; congr 1; exact zipClock_toR_eq rfl (by dsimp [p0]; omega)
          rw [heq_f] at hstep2
          refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
          · rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.b]; omega), hmod0]
            simp [updateClock, c, p0, rightCell, hne]
          · rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.b]; omega)]
            simp [updateClock, c, p0, hmod1, rightCell,
              show ¬ (k.val + 1 + (r + 1) + 1 < k.val + 1 + r + 1) by omega]
      | toL k pos =>
        rw [hc] at hr1b hrew
        dsimp [ZipClock.b] at hr1b
        have hne : r + 1 ≠ k.val + 1 := by omega
        simp only [rightCell, hne, decide_false] at hrew
        split_ifs at hrew
        all_goals try (simp [zipBwd] at hrew; done)
        all_goals try omega
        · -- `pos = k + 1 + (r + 1) + 1`: `R_R_bounce⁻¹` ONLY when `r + 1 = k` (`step_toR_bounce_eq`)!
          have hpos_eq : pos.val = k.val + 1 + (r + 1) + 1 := by omega
          by_cases hrk : r + 1 = k.val
          · have hxor : cntRBit w m.val k.val = xor (cntLBit w m.val k.val) (cntWallCar m.val k.val) :=
              cntRBit_eq_xor k.isLt
            have hcar1 : cntWallCar m.val (k.val + 1) = (!(cntRBit w m.val k.val) && cntWallCar m.val k.val) := by
              rw [cntWallCar_succ k.isLt, hxor]
              cases cntLBit w m.val k.val <;> cases cntWallCar m.val k.val <;> rfl
            simp only [hrk, decide_true, zipBwd, hcar1, beq_self_eq_true, Bool.and_self,
              ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            let c : ZipClock w := .toR k ⟨2 * k.val + 1, by omega⟩
            have hts : ValidClocks w (updateClock ts' m c) :=
              validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
                (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
            have hRfree : ∀ (hm1 : m.val + 1 < cntWalls w),
                k.val + 1 + (updateClock ts' m c ⟨m.val + 1, hm1⟩).a ≤ w := by
              intro hm1
              have hne' : (⟨m.val + 1, hm1⟩ : Fin (cntWalls w)) ≠ m := by
                intro e; have := congr_arg Fin.val e; simp at this
              have h1' := hts'.1 m hm1; rw [hc] at h1'; simp [updateClock, hne', ZipClock.b] at h1' ⊢; omega
            have hstep2 := (step_toR_bounce_eq (updateClock ts' m c) hts m k
              (by simp [updateClock, c]) hRfree i hi (by omega)).2
            have heq_f : updateClock (updateClock ts' m c) m (.toL k ⟨2 * k.val + 2, by omega⟩) =
                updateClock (updateClock ts' m c) m (ts' m) := by
              rw [hc]; congr 1; exact zipClock_toL_eq rfl (by dsimp; omega)
            rw [heq_f] at hstep2
            refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
            · rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.b]; omega), hmod0]
              simp [updateClock, c, rightCell, hrk,
                show k.val + 1 + r + 1 = 2 * k.val + 1 by omega, hxor]
            · have hu := renderConfig_at_u (updateClock ts' m c) ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; exact hr1_lt)
                (fun _ hs1' => by
                  have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1'⟩ : Fin (cntWalls w)) = m :=
                    Fin.ext (by dsimp only; rw [hdiv1])
                  rw [hfin]; dsimp only; rw [hmod1]; simp [updateClock, c, ZipClock.b, hrk])
                (fun hs' => by
                  have hm1 : m.val + 1 < cntWalls w := by rw [hdiv1, ← hs_eq] at hs'; exact hs'
                  have hfin : (⟨(i.val + 1) / (w + 1), hs'⟩ : Fin (cntWalls w)) = ⟨m.val + 1, hm1⟩ :=
                    Fin.ext (by dsimp only; rw [hdiv1, ← hs_eq])
                  rw [hfin]; dsimp only; rw [hmod1]; have := hRfree hm1; omega)
              simpa [hdiv1, hmod1, ← hs_eq, cntWallTau_rightPar, hrk, cntRBit] using hu
          · have hdec : decide (r + 1 + 1 = k.val + 1) = false := by simp [hrk]
            rw [hdec] at hrew; simp [zipBwd] at hrew
        · -- `pos = k + 1 + r + 1`: `R_R_stepL⁻¹` (`step_toL_dec_eq`)!
          have hpos_eq : pos.val = k.val + 1 + r + 1 := by omega
          simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          let p0 := k.val + 1 + r + 1
          let c : ZipClock w := .toL k ⟨p0 + 1, by dsimp [p0]; omega⟩
          have hts : ValidClocks w (updateClock ts' m c) :=
            validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
              (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
          have hstep2 := (step_toL_dec_eq (updateClock ts' m c) hts m k p0
            (by dsimp [p0]; omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [p0]; omega)).2
          have heq_f : updateClock (updateClock ts' m c) m (.toL k ⟨p0, by dsimp [p0]; omega⟩) =
              updateClock (updateClock ts' m c) m (ts' m) := by
            rw [hc]; congr 1; exact zipClock_toL_eq rfl (by dsimp [p0]; omega)
          rw [heq_f] at hstep2
          refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
          · rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.b]; omega), hmod0]
            simp [updateClock, c, p0, rightCell]
          · rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.b]; omega)]
            simp [updateClock, c, p0, hmod1, rightCell,
              show k.val + 1 + (r + 1) + 1 = k.val + 1 + r + 1 + 1 by omega]
      | endW pos =>
        rw [hc] at hr1b hrew
        dsimp [ZipClock.b] at hr1b
        have hne : r + 1 ≠ w := by omega
        simp only [rightCell, hne, decide_false] at hrew
        split_ifs at hrew
        all_goals try (simp [zipBwd] at hrew; done)
        · -- `pos = w + (r + 1) + 1`: `R_end_stepR⁻¹` (`step_endW_inc_eq`)!
          have hpos_eq : pos.val = w + (r + 1) + 1 := by omega
          simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
          rcases hrew with ⟨rfl, rfl⟩
          let p0 := w + r + 1
          let c : ZipClock w := .endW ⟨p0, by dsimp [p0]; omega⟩
          have hts : ValidClocks w (updateClock ts' m c) :=
            validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
              (by rw [hc]; simp [c, ZipClock.b]) (fun _ _ => hts'.2 m pos hc)
          have hstep2 := (step_endW_inc_eq (updateClock ts' m c) hts m ⟨p0, by dsimp [p0]; omega⟩
            (by dsimp [p0]; omega) (by simp [updateClock, c]) i hi (by dsimp [p0]; omega)).2
          dsimp only at hstep2
          have heq_f : updateClock (updateClock ts' m c) m (.endW ⟨p0 + 1, by dsimp [p0]; omega⟩) =
              updateClock (updateClock ts' m c) m (ts' m) := by
            rw [hc]; congr 1; congr 1; exact Fin.ext (by dsimp [p0]; omega)
          rw [heq_f] at hstep2
          refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
          · rw [renderConfig_at_right _ m i (by rw [hs_eq]) hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.b]; omega), hmod0]
            simp [updateClock, c, p0, rightCell, hne]
          · rw [renderConfig_at_right _ m ⟨i.val + 1, hi⟩ (by rw [hdiv1, hs_eq])
              (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.b]; omega)]
            simp [updateClock, c, p0, hmod1, rightCell,
              show ¬ (w + (r + 1) + 1 < w + r + 1) by omega]
    · by_cases hR_own : ∃ (hs_lt : s < cntWalls w), w - (r + 1) ≤ (ts' ⟨s, hs_lt⟩).a
      · rcases hR_own with ⟨hs_lt, haR⟩
        have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ = Sum.inr (leftCell s (ts' ⟨s, hs_lt⟩) (w - (r + 1))) := by
          simpa [hmod1] using renderConfig_at_left ts' hts' ⟨s, hs_lt⟩ ⟨i.val + 1, hi⟩ hdiv1
            (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact haR)
        rw [hi1_eq, zipBwd_kr_kl_none (rightCell_isKR (ts' m) (by dsimp [m]; omega) r)
          (leftCell_isKL (ts' ⟨s, hs_lt⟩) (by omega) (w - (r + 1)))] at hrew
        cases hrew
      · push Not at hR_own
        have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ =
            Sum.inr (.uCell (cntSegPar s) (cntSegBit w s (r + 1))) := by
          have hu := renderConfig_at_u ts' ⟨i.val + 1, hi⟩ (by dsimp; rw [hmod1]; exact hr1_lt)
            (fun _ hs1' => by
              have hfin : (⟨(i.val + 1) / (w + 1) - 1, hs1'⟩ : Fin (cntWalls w)) = m :=
                Fin.ext (by dsimp only; rw [hdiv1])
              rw [hfin]; dsimp only; rw [hmod1]; exact hr1b)
            (fun hs' => by
              have hs_lt : s < cntWalls w := by rwa [hdiv1] at hs'
              have hfin : (⟨(i.val + 1) / (w + 1), hs'⟩ : Fin (cntWalls w)) = ⟨s, hs_lt⟩ :=
                Fin.ext (by dsimp only; exact hdiv1)
              rw [hfin]; dsimp only; rw [hmod1]; have := hR_own hs_lt; omega)
          simpa [hdiv1, hmod1] using hu
        rw [hi1_eq, zipBwd_right_u_none] at hrew; cases hrew
  · have hnotL : ∀ (r' : ℕ), r ≤ r' →
        0 < s → ∀ (hs1 : s - 1 < cntWalls w), ¬ (r' < (ts' ⟨s - 1, hs1⟩).b) := by
      intro r' hrr hs0 hs1 hrb; exact hL_act ⟨hs0, hs1, by omega⟩
    by_cases hs_lt : s < cntWalls w
    · let m : Fin (cntWalls w) := ⟨s, hs_lt⟩
      by_cases ha1 : w - r ≤ (ts' m).a
      · have ha2 : w - (r + 1) ≤ (ts' m).a := by omega
        have hi_eq : renderConfig w ts' i = Sum.inr (leftCell m.val (ts' m) (w - r)) :=
          renderConfig_at_left ts' hts' m i rfl hr_lt ha1
        have hi1_eq : renderConfig w ts' ⟨i.val + 1, hi⟩ = Sum.inr (leftCell m.val (ts' m) (w - (r + 1))) := by
          simpa [hmod1] using renderConfig_at_left ts' hts' m ⟨i.val + 1, hi⟩ hdiv1
            (by dsimp; rw [hmod1]; exact hr1_lt) (by dsimp; rw [hmod1]; exact ha2)
        rw [hi_eq, hi1_eq] at hrew
        have hne1 : w - r ≠ 1 := by omega
        cases hc : ts' m with
        | rest => rw [hc] at ha1; simp [ZipClock.a] at ha1; omega
        | toR k pos =>
          rw [hc] at ha1 ha2 hrew
          dsimp [ZipClock.a] at ha1 ha2
          have hne_a : w - (r + 1) ≠ k.val + 1 := by omega
          simp only [leftCell, hne1, hne_a, decide_false] at hrew
          split_ifs at hrew
          all_goals try (simp [zipBwd] at hrew; done)
          all_goals try omega
          · -- `pos = k + 1 - (w - (r + 1))`: `R_L_stepR⁻¹` (`step_toR_inc_eq`)!
            have hpos_eq : pos.val = k.val + 1 - (w - (r + 1)) := by omega
            simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            let p0 := k.val + 1 - (w - r)
            let c : ZipClock w := .toR k ⟨p0, by dsimp [p0]; omega⟩
            have hts : ValidClocks w (updateClock ts' m c) :=
              validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
                (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
            have hstep2 := (step_toR_inc_eq (updateClock ts' m c) hts m k ⟨p0, by dsimp [p0]; omega⟩
              (by dsimp [p0]; omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [m, p0]; omega)).2
            dsimp only at hstep2
            have heq_f : updateClock (updateClock ts' m c) m (.toR k ⟨p0 + 1, by dsimp [p0]; omega⟩) =
                updateClock (updateClock ts' m c) m (ts' m) := by
              rw [hc]; congr 1; exact zipClock_toR_eq rfl (by dsimp [p0]; omega)
            rw [heq_f] at hstep2
            refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
            · rw [renderConfig_at_left _ hts m i rfl hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.a]; omega), hmod0]
              simp [updateClock, c, p0, leftCell, hne1]
            · rw [renderConfig_at_left _ hts m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.a]; omega)]
              simp [updateClock, c, p0, hmod1, leftCell,
                show ¬ (k.val + 1 - (w - (r + 1)) < k.val + 1 - (w - r)) by omega,
                show k.val + 1 - (w - (r + 1)) ≠ k.val + 1 - (w - r) by omega]
          · -- `pos = k + 1 - (w - r)`: `R_L_bounce⁻¹` ONLY when `w - r = k + 1` (`pos = 0`, `k ≥ 1`)!
            have hpos_eq : pos.val = k.val + 1 - (w - r) := by omega
            by_cases hwr : w - r = k.val + 1
            · have hk_ge : 1 ≤ k.val := by omega
              simp only [hwr, decide_true, Nat.add_sub_cancel, zipBwd, beq_self_eq_true, Bool.true_and,
                ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
              rcases hrew with ⟨rfl, rfl⟩
              let k0 : Fin w := ⟨k.val - 1, by have := k.isLt; omega⟩
              let c : ZipClock w := .toL k0 ⟨0, by omega⟩
              have hts : ValidClocks w (updateClock ts' m c) :=
                validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, k0, ZipClock.a])
                  (by rw [hc]; simp [c, k0, ZipClock.b]; omega) (fun _ h => by dsimp [c] at h; cases h)
              have hLfree : ∀ (hm0 : 0 < m.val),
                  (updateClock ts' m c ⟨m.val - 1, by have := m.isLt; omega⟩).b + (k0.val + 2) ≤ w := by
                intro hm0
                have hne' : (⟨m.val - 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) ≠ m := by
                  intro e; have := congr_arg Fin.val e; simp at this; omega
                have h1' := hts'.1 ⟨m.val - 1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)
                have hidx : (⟨m.val - 1 + 1, by have := m.isLt; omega⟩ : Fin (cntWalls w)) = m := Fin.ext (by dsimp; omega)
                rw [hidx, hc] at h1'; simp [updateClock, hne', k0, ZipClock.a] at h1' ⊢; omega
              have hstep2 := (step_toL_bounce_eq (updateClock ts' m c) hts m k0 (by dsimp [k0]; have := k.isLt; omega)
                (by simp [updateClock, c]) hLfree i hi (by have := k.isLt; dsimp [m, k0]; omega)).2
              dsimp only at hstep2
              have heq_f : updateClock (updateClock ts' m c) m (.toR ⟨k0.val + 1, by dsimp [k0]; have := k.isLt; omega⟩ ⟨0, by omega⟩) =
                  updateClock (updateClock ts' m c) m (ts' m) := by
                rw [hc]; congr 1; exact zipClock_toR_eq (by dsimp [k0]; omega) (by dsimp; omega)
              rw [heq_f] at hstep2
              refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
              · have hu := renderConfig_at_u (updateClock ts' m c) i hr_lt
                  (fun hs0 hs1 => by
                    have hfin : (⟨i.val / (w + 1) - 1, hs1⟩ : Fin (cntWalls w)) = ⟨m.val - 1, by dsimp [m]; omega⟩ :=
                      Fin.ext rfl
                    rw [hfin, hmod0]; have := hLfree hs0; dsimp [k0] at this; omega)
                  (fun hs' => by
                    have hfin : (⟨i.val / (w + 1), hs'⟩ : Fin (cntWalls w)) = m := Fin.ext rfl
                    rw [hfin, hmod0]; simp [updateClock, c, k0, ZipClock.a]; omega)
                have hseg_eq : cntSegBit w m.val r = cntLBit w m.val k.val := by
                  unfold cntLBit; congr 1; omega
                simpa [show i.val / (w + 1) = m.val from rfl, hmod0, cntWallTau_leftPar, hseg_eq] using hu
              · rw [renderConfig_at_left _ hts m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                  (by dsimp; rw [hmod1]; simp [updateClock, c, k0, ZipClock.a]; omega)]
                have hk0_eq : k0.val + 1 = k.val := by dsimp [k0]; omega
                simp [updateClock, c, hmod1, leftCell, hk0_eq,
                  show w - (r + 1) = k.val by omega]
            · simp [hwr, zipBwd] at hrew
        | toL k pos =>
          rw [hc] at ha1 ha2 hrew
          dsimp [ZipClock.a] at ha1 ha2
          have hne_a : w - (r + 1) ≠ k.val + 1 := by omega
          simp only [leftCell, hne1, hne_a, decide_false] at hrew
          split_ifs at hrew
          all_goals try (simp [zipBwd] at hrew; done)
          · -- `pos = k + 1 - (w - r)`: `R_L_stepL⁻¹` (`step_toL_dec_eq`)!
            have hpos_eq : pos.val = k.val + 1 - (w - r) := by omega
            simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            let p0 := k.val + 1 - (w - r)
            let c : ZipClock w := .toL k ⟨p0 + 1, by dsimp [p0]; omega⟩
            have hts : ValidClocks w (updateClock ts' m c) :=
              validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
                (by rw [hc]; simp [c, ZipClock.b]) (fun _ h => by dsimp [c] at h; cases h)
            have hstep2 := (step_toL_dec_eq (updateClock ts' m c) hts m k p0
              (by dsimp [p0]; omega) (by simp [updateClock, c]) i hi (by have := k.isLt; dsimp [m, p0]; omega)).2
            have heq_f : updateClock (updateClock ts' m c) m (.toL k ⟨p0, by dsimp [p0]; omega⟩) =
                updateClock (updateClock ts' m c) m (ts' m) := by
              rw [hc]; congr 1; exact zipClock_toL_eq rfl (by dsimp [p0]; omega)
            rw [heq_f] at hstep2
            refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
            · rw [renderConfig_at_left _ hts m i rfl hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.a]; omega), hmod0]
              simp [updateClock, c, p0, leftCell, hne1]
            · rw [renderConfig_at_left _ hts m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.a]; omega)]
              simp [updateClock, c, p0, hmod1, leftCell, hne_a,
                show k.val + 1 - (w - (r + 1)) = k.val + 1 - (w - r) + 1 by omega]
        | endW pos =>
          rw [hc] at ha1 ha2 hrew
          dsimp [ZipClock.a] at ha1 ha2
          have hne_a : w - (r + 1) ≠ w := by omega
          simp only [leftCell, hne1, hne_a, decide_false] at hrew
          split_ifs at hrew
          all_goals try (simp [zipBwd] at hrew; done)
          · -- `pos = r + 1`: `R_end_stepL⁻¹` (`step_endW_inc_eq`)!
            have hpos_eq : pos.val = r + 1 := by omega
            simp only [zipBwd, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrew
            rcases hrew with ⟨rfl, rfl⟩
            let c : ZipClock w := .endW ⟨r, by omega⟩
            have hts : ValidClocks w (updateClock ts' m c) :=
              validClocks_updateClock_shrink ts' hts' m c (by rw [hc]; simp [c, ZipClock.a])
                (by rw [hc]; simp [c, ZipClock.b]) (fun _ _ => hts'.2 m pos hc)
            have hstep2 := (step_endW_inc_eq (updateClock ts' m c) hts m ⟨r, by omega⟩
              (by dsimp; omega) (by simp [updateClock, c]) i hi (by dsimp [m]; omega)).2
            dsimp only at hstep2
            have heq_f : updateClock (updateClock ts' m c) m (.endW ⟨r + 1, by omega⟩) =
                updateClock (updateClock ts' m c) m (ts' m) := by
              rw [hc]; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
            rw [heq_f] at hstep2
            refine flip_updateClock_step ts' m c hts i hi _ _ hstep2 ?_ ?_
            · rw [renderConfig_at_left _ hts m i rfl hr_lt (by rw [hmod0]; simp [updateClock, c, ZipClock.a]), hmod0]
              simp [updateClock, c, leftCell, hne1, show w - (w - r) = r by omega]
            · rw [renderConfig_at_left _ hts m ⟨i.val + 1, hi⟩ hdiv1 (by dsimp; rw [hmod1]; exact hr1_lt)
                (by dsimp; rw [hmod1]; simp [updateClock, c, ZipClock.a])]
              simp [updateClock, c, hmod1, leftCell,
                show ¬ (w - (w - (r + 1)) < r) by omega,
                show w - (w - (r + 1)) ≠ r by omega]
      · have hi_eq : renderConfig w ts' i = Sum.inr (.uCell (cntSegPar s) (cntSegBit w s r)) :=
          renderConfig_at_u ts' i hr_lt (fun hs0 hs1 => hnotL r le_rfl hs0 hs1)
            (fun hs' => by
              have hfin : (⟨i.val / (w + 1), hs'⟩ : Fin (cntWalls w)) = m := Fin.ext rfl
              rw [hfin]; exact ha1)
        rw [hi_eq, zipBwd_left_u_none] at hrew; cases hrew
    · have hi_eq : renderConfig w ts' i = Sum.inr (.uCell (cntSegPar s) (cntSegBit w s r)) :=
        renderConfig_at_u ts' i hr_lt (fun hs0 hs1 => hnotL r le_rfl hs0 hs1) (fun hs => absurd hs hs_lt)
      rw [hi_eq, zipBwd_left_u_none] at hrew; cases hrew

/-- Core backward invariance: if `zipBwd` fires on bond `(i, i + 1)` of `renderConfig w ts'`,
    the rewritten configuration is `renderConfig w ts` for a valid predecessor clock tuple `ts`. -/
theorem renderConfig_zipBwd {w : ℕ} (hw : 1 ≤ w)
    (ts' : Fin (cntWalls w) → ZipClock w) (hts' : ValidClocks w ts')
    (i : Fin (cntLen w)) (hi : i.val + 1 < cntLen w) (x y : ZipSym)
    (hrew : zipBwd (renderConfig w ts' i, renderConfig w ts' ⟨i.val + 1, hi⟩) = some (x, y)) :
    ∃ ts : Fin (cntWalls w) → ZipClock w, ValidClocks w ts ∧
      renderConfig w ts =
        fun k => if k = i then x else if k = ⟨i.val + 1, hi⟩ then y else renderConfig w ts' k := by
  have hr_le : i.val % (w + 1) ≤ w := by have := Nat.mod_lt i.val (show 0 < w + 1 by omega); omega
  by_cases hrw : i.val % (w + 1) = w
  · exact renderConfig_zipBwd_geom1 hw ts' hts' i hi x y hrw hrew
  · by_cases hrw1 : i.val % (w + 1) + 1 = w
    · exact renderConfig_zipBwd_geom2 hw ts' hts' i hi x y hrw1 hrew
    · exact renderConfig_zipBwd_geom3 ts' hts' i hi x y (by omega) hrew

/-- **Part 3 Main Theorem**: For every `w ≥ 1`, there exists a nonzero zipper ground state
    supported on the periodic counter mask `periodicMask w (cntSegs w)` of length `cntLen w ≥ 2^w`. -/
theorem exists_zipGroundState_counterMask {w : ℕ} (hw : 1 ≤ w) :
    ∃ φ : (Fin (cntLen w) → ZipSym) → ℂ,
      IsZipGroundState (cntLen w) (periodicMask w (cntSegs w)) φ := by
  classical
  let P : (Fin (cntLen w) → ZipSym) → Prop := fun z =>
    ∃ ts : Fin (cntWalls w) → ZipClock w, ValidClocks w ts ∧ renderConfig w ts = z
  refine ⟨fun z => if P z then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hrest : ValidClocks w (fun _ => .rest) :=
      ⟨fun _ _ => by simp [ZipClock.a, ZipClock.b], fun _ _ h => by cases h⟩
    have h1 : (if P (renderConfig w (fun _ => .rest)) then (1 : ℂ) else 0) = 0 :=
      congr_fun h0 (renderConfig w (fun _ => .rest))
    have hP : P (renderConfig w (fun _ => .rest)) := ⟨fun _ => .rest, hrest, rfl⟩
    simp [hP] at h1
  · intro z hz
    have hP : P z := by by_contra hn; exact hz (by simp [hn])
    rcases hP with ⟨ts, _, rfl⟩
    exact fun k => renderConfig_isLeft ts k
  · intro z i hi hforb
    by_contra hne
    have hP : P z := by by_contra hn; exact hne (by simp [hn])
    rcases hP with ⟨ts, hts, rfl⟩
    have hall := renderConfig_allowed hw ts hts i hi
    rw [hall] at hforb; cases hforb
  · intro z i hi c d hrew
    let z' : Fin (cntLen w) → ZipSym :=
      fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k
    suffices hiff : P z ↔ P z' by
      change (if P z then (1 : ℂ) else 0) = (if P z' then (1 : ℂ) else 0)
      simp [hiff]
    constructor
    · rintro ⟨ts, hts, rfl⟩
      exact renderConfig_zipFwd hw ts hts i hi c d hrew
    · rintro ⟨ts', hts', hEq'⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hbwd : zipBwd (renderConfig w ts' i, renderConfig w ts' ⟨i.val + 1, hi⟩) =
          some (z i, z ⟨i.val + 1, hi⟩) := by
        rw [hEq']
        simp only [z', ↓reduceIte, hne.symm]
        exact zipFwd_eq_some_iff_zipBwd.mp hrew
      obtain ⟨ts, hts, hts_eq⟩ := renderConfig_zipBwd hw ts' hts' i hi (z i) (z ⟨i.val + 1, hi⟩) hbwd
      refine ⟨ts, hts, ?_⟩
      rw [hts_eq, hEq']
      ext k; simp only [z']; split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · rfl


/-! ### Part 4: Deterministic Interior Collapse & Frustration Upper Bound -/

/-! #### Part 4A: `IsZipGroundState` Rewrite Helpers, Wall Extraction & `ZoneDir` -/

/-- Two-site update on a `ZipSym` configuration. -/
def setTwoSym {L : ℕ} (z : Fin L → ZipSym) (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym) :
    Fin L → ZipSym :=
  fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k

@[simp] lemma setTwoSym_first {L : ℕ} (z : Fin L → ZipSym) (i : Fin L) (hi : i.val + 1 < L)
    (c d : ZipSym) : setTwoSym z i hi c d i = c := by
  simp [setTwoSym]

@[simp] lemma setTwoSym_second {L : ℕ} (z : Fin L → ZipSym) (i : Fin L) (hi : i.val + 1 < L)
    (c d : ZipSym) : setTwoSym z i hi c d ⟨i.val + 1, hi⟩ = d := by
  have hne : (⟨i.val + 1, hi⟩ : Fin L) ≠ i := by
    intro e; have := congr_arg Fin.val e; simp at this
  simp [setTwoSym, hne]

lemma setTwoSym_other {L : ℕ} (z : Fin L → ZipSym) (i : Fin L) (hi : i.val + 1 < L)
    (c d : ZipSym) {k : Fin L} (h1 : k ≠ i) (h2 : k ≠ ⟨i.val + 1, hi⟩) :
    setTwoSym z i hi c d k = z k := by
  simp [setTwoSym, h1, h2]

lemma zipGroundState_mask {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) {z : Fin L → ZipSym} (hz : φ z ≠ 0) :
    ∀ k : Fin L, (z k).isLeft = M k :=
  hφ.2.1 z hz

lemma zipGroundState_allowed {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) {z : Fin L → ZipSym} (hz : φ z ≠ 0)
    (i : Fin L) (hi : i.val + 1 < L) :
    zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true := by
  cases hall : zipAllowed (z i) (z ⟨i.val + 1, hi⟩)
  · exact absurd (hφ.2.2.1 z i hi hall) hz
  · rfl

lemma zipGroundState_fwd {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) {z : Fin L → ZipSym} (hz : φ z ≠ 0)
    (i : Fin L) (hi : i.val + 1 < L) {c d : ZipSym}
    (hrew : zipFwd (z i, z ⟨i.val + 1, hi⟩) = some (c, d)) :
    φ (setTwoSym z i hi c d) ≠ 0 := by
  have heq := hφ.2.2.2 z i hi c d hrew
  change φ z = φ (setTwoSym z i hi c d) at heq
  rw [← heq]; exact hz

lemma zipGroundState_bwd {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) {z : Fin L → ZipSym} (hz : φ z ≠ 0)
    (i : Fin L) (hi : i.val + 1 < L) {c d : ZipSym}
    (hrew : zipBwd (z i, z ⟨i.val + 1, hi⟩) = some (c, d)) :
    φ (setTwoSym z i hi c d) ≠ 0 := by
  let z' := setTwoSym z i hi c d
  have hfwd : zipFwd (z' i, z' ⟨i.val + 1, hi⟩) = some (z i, z ⟨i.val + 1, hi⟩) := by
    simp only [z', setTwoSym_first, setTwoSym_second]
    exact zipFwd_eq_some_iff_zipBwd.mpr hrew
  have heq := hφ.2.2.2 z' i hi (z i) (z ⟨i.val + 1, hi⟩) hfwd
  have hback : (fun k => if k = i then z i else if k = ⟨i.val + 1, hi⟩ then z ⟨i.val + 1, hi⟩ else z' k) = z := by
    funext k; simp only [z', setTwoSym]; split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl
  rw [hback] at heq
  rw [heq]; exact hz

/-- Active-zone direction relative to a wall's head (`lt` = left of head, `head` = head, `gt` = right). -/
inductive ZoneDir where
  | lt | head | gt
  deriving DecidableEq

@[simp] def zipDir : ZipSym → Option ZoneDir
  | Sum.inl (.rest _) => none
  | Sum.inl (.gt _ _) => some .gt
  | Sum.inl (.toR _ _ _ _) => some .head
  | Sum.inl (.toL _ _) => some .head
  | Sum.inl (.endW _) => some .head
  | Sum.inl (.lt _) => some .lt
  | Sum.inr (.uCell _ _) => none
  | Sum.inr (.klLt _ _ _ _) => some .lt
  | Sum.inr (.klGt _ _ _) => some .gt
  | Sum.inr (.hlToR _ _ _ _ _ _) => some .head
  | Sum.inr (.hlToL _ _ _ _ _) => some .head
  | Sum.inr (.hlEnd _ _ _ _) => some .head
  | Sum.inr (.krLt _ _ _) => some .lt
  | Sum.inr (.krGt _ _ _ _) => some .gt
  | Sum.inr (.hrToR _ _ _ _ _ _) => some .head
  | Sum.inr (.hrToL _ _ _ _ _) => some .head
  | Sum.inr (.hrEnd _ _ _ _) => some .head

@[simp] def headPhase : ZipSym → ℕ
  | Sum.inl (.toR _ _ _ _) => 0
  | Sum.inr (.hlToR _ _ _ _ _ _) => 0
  | Sum.inr (.hrToR _ _ _ _ _ _) => 0
  | Sum.inl (.toL _ _) => 1
  | Sum.inr (.hlToL _ _ _ _ _) => 1
  | Sum.inr (.hrToL _ _ _ _ _) => 1
  | Sum.inl (.endW _) => 2
  | Sum.inr (.hlEnd _ _ _ _) => 2
  | Sum.inr (.hrEnd _ _ _ _) => 2
  | _ => 0

@[simp] def isKLSym : ZipSym → Bool
  | Sum.inr c => c.isKL
  | Sum.inl _ => false

@[simp] def isKRSym : ZipSym → Bool
  | Sum.inr c => c.isKR
  | Sum.inl _ => false

@[simp] def isRestWall : ZipSym → Bool
  | Sum.inl (.rest _) => true
  | _ => false

lemma isKRSym_eq_false_of_isKLSym {x : ZipSym} (h : isKLSym x = true) : isKRSym x = false := by
  cases x with
  | inl _ => simp at h
  | inr c => cases c <;> simp at h ⊢

lemma isKLSym_eq_false_of_isKRSym {x : ZipSym} (h : isKRSym x = true) : isKLSym x = false := by
  cases x with
  | inl _ => simp at h
  | inr c => cases c <;> simp at h ⊢

lemma zipAllowed_no_adj_walls (w₁ w₂ : ZipWall) : zipAllowed (Sum.inl w₁) (Sum.inl w₂) = false := rfl

lemma zipAllowed_notKL_activeWall_false {x : ZipSym} {w : ZipWall}
    (hx : isKLSym x = false) (hw : isRestWall (Sum.inl w) = false) :
    zipAllowed x (Sum.inl w) = false := by
  cases x with
  | inl _ => rfl
  | inr c =>
    cases w with
    | rest _ => simp at hw
    | gt _ hr => cases hr <;> cases c <;> simp at hx <;> simp [zipAllowed]
    | toR _ hr _ _ => cases hr <;> cases c <;> simp at hx <;> simp [zipAllowed]
    | lt _ | toL _ _ | endW _ => cases c <;> simp at hx <;> simp [zipAllowed]

private lemma zipAllowed_notKL_isLOuterOk {x : ZipSym} {y : ZipCtrl}
    (hx : isKLSym x = false) (hy : y.isKL = true) (hall : zipAllowed x (Sum.inr y) = true) :
    y.isLOuterOk x.isLeft = true := by
  cases x with
  | inl wx =>
    cases wx with
    | rest _ => simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2
    | gt _ hr =>
      cases hr
      · simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2
      · cases y <;> simp at hy <;> simp [zipAllowed] at hall
    | toR _ hr _ _ =>
      cases hr
      · simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2
      · cases y <;> simp at hy <;> simp [zipAllowed] at hall
    | lt _ | toL _ _ | endW _ => cases y <;> simp at hy <;> simp [zipAllowed] at hall
  | inr cx =>
    cases cx with
    | uCell _ _ => simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2
    | krLt _ _ _ => cases y <;> simp at hy <;> simp [zipAllowed] at hall
    | krGt _ o _ _ =>
      cases o
      · cases y <;> simp at hy <;> simp [zipAllowed] at hall
      · simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2
    | hrToR _ o _ _ _ _ =>
      cases o
      · cases y <;> simp at hy <;> simp [zipAllowed] at hall
      · simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2
    | hrToL _ o _ _ _ =>
      cases o
      · cases y <;> simp at hy <;> simp [zipAllowed] at hall
      · simp [zipAllowed] at hall; cases y <;> simp at hy <;> exact hall.2.2
    | hrEnd _ o _ _ =>
      cases o <;> cases y <;> simp at hy <;> simp [zipAllowed] at hall
    | _ => simp at hx

private lemma zipAllowed_kr_isROuterOk {x : ZipCtrl} {y : ZipSym}
    (hx : x.isKR = true) (hy : isKRSym y = false) (hall : zipAllowed (Sum.inr x) y = true) :
    x.isROuterOk y.isLeft = true := by
  cases y with
  | inl wy =>
    cases wy with
    | rest _ =>
      cases x with
      | krLt _ _ _ | krGt _ _ _ _ | hrToR _ _ _ _ _ _ | hrToL _ _ _ _ _ | hrEnd _ _ _ _ =>
        simp [zipAllowed] at hall; exact hall.2
      | _ => simp at hx
    | gt _ hr => cases hr <;> cases x <;> simp at hx <;> simp [zipAllowed] at hall
    | toR _ hr _ _ => cases hr <;> cases x <;> simp at hx <;> simp [zipAllowed] at hall
    | lt _ | toL _ _ | endW _ => cases x <;> simp at hx <;> simp [zipAllowed] at hall
  | inr cy =>
    cases x with
    | krLt _ _ _ => cases cy <;> simp at hy <;> simp [zipAllowed] at hall
    | krGt _ o _ _ =>
      cases o
      · cases cy <;> simp at hy <;> simp [zipAllowed] at hall
      · rfl
    | hrToR _ o _ _ _ _ =>
      cases o
      · cases cy <;> simp at hy <;> simp [zipAllowed] at hall
      · rfl
    | hrToL _ o _ _ _ =>
      cases o
      · cases cy <;> simp at hy <;> simp [zipAllowed] at hall
      · cases cy with
        | uCell _ _ => simp [zipAllowed, ZipCtrl.isROuterOk] at hall ⊢; exact hall.2
        | klLt _ _ _ _ | klGt _ _ _ | hlToL _ _ _ _ _ | hlToR _ _ _ _ _ _ | hlEnd _ _ _ _ =>
          simp [zipAllowed, ZipCtrl.isROuterOk] at hall ⊢; exact hall.2.1
        | _ => simp at hy
    | hrEnd _ o _ _ =>
      cases o <;> cases cy <;> simp at hy <;> simp [zipAllowed] at hall
    | _ => simp at hx

lemma zipAllowed_notKL_kl_not_gt {x y : ZipSym} (hx : isKLSym x = false) (hy : isKLSym y = true)
    (hall : zipAllowed x y = true) : zipDir y = some .lt ∨ zipDir y = some .head := by
  cases y with
  | inl _ => simp at hy
  | inr cy =>
    have ho := zipAllowed_notKL_isLOuterOk hx hy hall
    cases cy <;> simp [ZipCtrl.isLOuterOk] at hy ho ⊢

lemma zipAllowed_kr_notKR_not_lt {x y : ZipSym} (hx : isKRSym x = true) (hy : isKRSym y = false)
    (hall : zipAllowed x y = true) : zipDir x = some .head ∨ zipDir x = some .gt := by
  cases x with
  | inl _ => simp at hx
  | inr cx =>
    have ho := zipAllowed_kr_isROuterOk hx hy hall
    cases cx <;> simp [ZipCtrl.isROuterOk] at hx ho ⊢

lemma zipAllowed_activeWall_notKR_not_lt {w : ZipWall} {y : ZipSym}
    (hw : isRestWall (Sum.inl w) = false) (hy : isKRSym y = false)
    (hall : zipAllowed (Sum.inl w) y = true) :
    zipDir (Sum.inl w) = some .head ∨ zipDir (Sum.inl w) = some .gt := by
  cases w <;> simp at hw ⊢
  cases y with
  | inl _ => simp [zipAllowed] at hall
  | inr cy => cases cy <;> simp at hy <;> simp [zipAllowed] at hall

lemma zipAllowed_kl_kl_dir {x y : ZipSym} (hx : isKLSym x = true) (hy : isKLSym y = true)
    (hall : zipAllowed x y = true) :
    (zipDir x = some .lt → zipDir y = some .lt ∨ zipDir y = some .head) ∧
    (zipDir x = some .head → zipDir y = some .gt) ∧
    (zipDir x = some .gt → zipDir y = some .gt) := by
  cases x with
  | inl _ => simp at hx
  | inr cx =>
    cases y with
    | inl _ => simp at hy
    | inr cy =>
      cases cx with
      | klLt _ f _ _ | klGt _ f _ | hlToL _ f _ _ _ | hlToR _ f _ _ _ _ | hlEnd _ f _ _ =>
        cases f <;> cases cy <;> simp at hy <;> simp [zipAllowed] at hall ⊢
      | _ => simp at hx

lemma zipAllowed_kl_activeWall_dir {x : ZipSym} {w : ZipWall} (hx : isKLSym x = true)
    (hw : isRestWall (Sum.inl w) = false) (hall : zipAllowed x (Sum.inl w) = true) :
    (zipDir x = some .lt → zipDir (Sum.inl w) = some .lt ∨ zipDir (Sum.inl w) = some .head) ∧
    (zipDir x = some .head → zipDir (Sum.inl w) = some .gt) ∧
    (zipDir x = some .gt → zipDir (Sum.inl w) = some .gt) := by
  cases x with
  | inl _ => simp at hx
  | inr cx =>
    cases cx with
    | klLt _ f _ _ | klGt _ f _ | hlToL _ f _ _ _ | hlToR _ f _ _ _ _ | hlEnd _ f _ _ =>
      cases f <;> cases w with
      | rest _ => simp at hw
      | gt _ hr => cases hr <;> simp [zipAllowed] at hall ⊢
      | toR _ hr _ _ => cases hr <;> simp [zipAllowed] at hall ⊢
      | lt _ | toL _ _ | endW _ => simp [zipAllowed] at hall ⊢
    | _ => simp at hx

lemma zipAllowed_activeWall_kr_dir {w : ZipWall} {y : ZipSym}
    (hw : isRestWall (Sum.inl w) = false) (hy : isKRSym y = true)
    (hall : zipAllowed (Sum.inl w) y = true) :
    (zipDir (Sum.inl w) = some .lt → zipDir y = some .lt ∨ zipDir y = some .head) ∧
    (zipDir (Sum.inl w) = some .head → zipDir y = some .gt) ∧
    (zipDir (Sum.inl w) = some .gt → zipDir y = some .gt) := by
  cases y with
  | inl _ => simp at hy
  | inr cy =>
    cases w with
    | rest _ => simp at hw
    | gt _ hr => cases hr <;> cases cy <;> simp at hy <;> simp [zipAllowed, ZipCtrl.isLOuterOk] at hall ⊢
    | toR _ hr _ _ => cases hr <;> cases cy <;> simp at hy <;> simp [zipAllowed, ZipCtrl.isLOuterOk] at hall ⊢
    | lt _ | toL _ _ | endW _ => cases cy <;> simp at hy <;> simp [zipAllowed] at hall ⊢

lemma zipAllowed_kr_kr_dir {x y : ZipSym} (hx : isKRSym x = true) (hy : isKRSym y = true)
    (hall : zipAllowed x y = true) :
    (zipDir x = some .lt → zipDir y = some .lt ∨ zipDir y = some .head) ∧
    (zipDir x = some .head → zipDir y = some .gt) ∧
    (zipDir x = some .gt → zipDir y = some .gt) := by
  cases x with
  | inl _ => simp at hx
  | inr cx =>
    cases y with
    | inl _ => simp at hy
    | inr cy =>
      cases cx with
      | krLt _ _ _ => cases cy <;> simp at hy <;> simp [zipAllowed] at hall ⊢
      | krGt _ o _ _ | hrToR _ o _ _ _ _ | hrToL _ o _ _ _ | hrEnd _ o _ _ =>
        cases o <;> cases cy <;> simp at hy <;> simp [zipAllowed, ZipCtrl.isLOuterOk] at hall ⊢
      | _ => simp at hx

/-- Discrete Intermediate Value Theorem for `<, H, >` orientation along an active zone `[0, N]`. -/
lemma zoneDir_unique_head {N : ℕ} (f : ℕ → Option ZoneDir)
    (h0 : f 0 = some .lt ∨ f 0 = some .head)
    (hN : f N = some .head ∨ f N = some .gt)
    (hstep : ∀ j, j < N →
      (f j = some .lt → f (j + 1) = some .lt ∨ f (j + 1) = some .head) ∧
      (f j = some .head → f (j + 1) = some .gt) ∧
      (f j = some .gt → f (j + 1) = some .gt)) :
    ∃ h, h ≤ N ∧ f h = some .head ∧
      (∀ j, j < h → f j = some .lt) ∧
      (∀ j, h < j → j ≤ N → f j = some .gt) := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, ?_, fun j hj => by omega, fun j hj hle => by omega⟩
    rcases h0 with h0 | h0 <;> rcases hN with hN | hN
    · rw [h0] at hN; cases hN
    · rw [h0] at hN; cases hN
    · exact h0
    · rw [h0] at hN; cases hN
  | succ n ih =>
    -- First show `f j` stays `.gt` once it hits `.gt`, and `.lt` or `.head` propagates from `0`.
    by_cases hfn : f n = some .lt
    · have hst := (hstep n (by omega)).1 hfn
      have hhead : f (n + 1) = some .head := by
        rcases hst with h | h
        · rcases hN with hN | hN <;> (rw [h] at hN; cases hN)
        · exact h
      -- Show `∀ j ≤ n, f j = some .lt` by reverse propagation (actually forward: if any `j ≤ n` weren't `.lt`, `f n` would be `.head` or `.gt`).
      have hall_lt : ∀ j, j ≤ n → f j = some .lt := by
        intro j hjn
        -- First establish `∀ k ≤ n + 1, f k = some .lt ∨ f k = some .head ∨ f k = some .gt`
        have htri : ∀ k, k ≤ n → f k = some .lt ∨ f k = some .head ∨ f k = some .gt := by
          intro k hk
          induction k with
          | zero => rcases h0 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          | succ m ihm =>
            rcases ihm (by omega) with hm | hm | hm
            · rcases (hstep m (by omega)).1 hm with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ((hstep m (by omega)).2.1 hm))
            · exact Or.inr (Or.inr ((hstep m (by omega)).2.2 hm))
        have hgt_prop : ∀ k, k ≤ n → (f k = some .head ∨ f k = some .gt) → k < n → f n = some .gt := by
          intro k hk hhg hlt
          have h1 : f (k + 1) = some .gt := by
            rcases hhg with h | h
            · exact (hstep k (by omega)).2.1 h
            · exact (hstep k (by omega)).2.2 h
          have hwalk : ∀ d, k + 1 + d ≤ n → f (k + 1 + d) = some .gt := by
            intro d hd
            induction d with
            | zero => simpa using h1
            | succ d ihd => exact (hstep (k + 1 + d) (by omega)).2.2 (ihd (by omega))
          simpa [show k + 1 + (n - (k + 1)) = n by omega] using hwalk (n - (k + 1)) (by omega)
        rcases htri j hjn with hj | hj | hj
        · exact hj
        · by_cases hje : j = n
          · subst hje; rw [hj] at hfn; cases hfn
          · have hgt := hgt_prop j hjn (Or.inl hj) (by omega); rw [hgt] at hfn; cases hfn
        · by_cases hje : j = n
          · subst hje; rw [hj] at hfn; cases hfn
          · have hgt := hgt_prop j hjn (Or.inr hj) (by omega); rw [hgt] at hfn; cases hfn
      exact ⟨n + 1, le_rfl, hhead, fun j hj => hall_lt j (by omega), fun j hj hle => by omega⟩
    · have hfn_hg : f n = some .head ∨ f n = some .gt := by
        have htri : ∀ k, k ≤ n → f k = some .lt ∨ f k = some .head ∨ f k = some .gt := by
          intro k hk
          induction k with
          | zero => rcases h0 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          | succ m ihm =>
            rcases ihm (by omega) with hm | hm | hm
            · rcases (hstep m (by omega)).1 hm with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ((hstep m (by omega)).2.1 hm))
            · exact Or.inr (Or.inr ((hstep m (by omega)).2.2 hm))
        rcases htri n le_rfl with h | h | h
        · exact absurd h hfn
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨h, hle, hhead, hlt, hgt⟩ := ih hfn_hg (fun j hj => hstep j (by omega))
      refine ⟨h, by omega, hhead, hlt, fun j hj1 hj2 => ?_⟩
      by_cases hjn : j ≤ n
      · exact hgt j hj1 hjn
      · have hj_eq : j = n + 1 := by omega
        subst hj_eq
        rcases hfn_hg with hfn' | hfn'
        · exact (hstep n (by omega)).2.1 hfn'
        · exact (hstep n (by omega)).2.2 hfn'

/-! #### Part 4B: Contiguous Zone Counts (`countKL`, `countKR`), Wall Potential & Backward Collapse -/

/-- Count contiguous `KL` cells walking left from `wpos - d`, with step budget `fuel`. -/
def countKLFrom {L : ℕ} (z : Fin L → ZipSym) (wpos : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, d =>
    if h : d ≤ wpos ∧ wpos - d < L then
      if isKLSym (z ⟨wpos - d, h.2⟩) then 1 + countKLFrom z wpos fuel (d + 1) else 0
    else 0

/-- Number of contiguous `KL` cells immediately left of `wpos` inside `(pL, wpos)`. -/
def countKL {L : ℕ} (z : Fin L → ZipSym) (pL wpos : ℕ) : ℕ :=
  countKLFrom z wpos (wpos - pL - 1) 1

/-- Count contiguous `KR` cells walking right from `wpos + 1 + r`, with step budget `fuel`. -/
def countKRFrom {L : ℕ} (z : Fin L → ZipSym) (wpos : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r =>
    if h : wpos + 1 + r < L then
      if isKRSym (z ⟨wpos + 1 + r, h⟩) then 1 + countKRFrom z wpos fuel (r + 1) else 0
    else 0

/-- Number of contiguous `KR` cells immediately right of `wpos` inside `(wpos, pR)`. -/
def countKR {L : ℕ} (z : Fin L → ZipSym) (wpos pR : ℕ) : ℕ :=
  countKRFrom z wpos (pR - wpos - 1) 0

private lemma countKLFrom_spec {L : ℕ} (z : Fin L → ZipSym) (wpos : ℕ) (hwL : wpos < L) :
    ∀ fuel d, d + fuel ≤ wpos →
      countKLFrom z wpos fuel d ≤ fuel ∧
      (∀ t, t < countKLFrom z wpos fuel d → isKLSym (z ⟨wpos - (d + t), by omega⟩) = true) ∧
      (countKLFrom z wpos fuel d < fuel → isKLSym (z ⟨wpos - (d + countKLFrom z wpos fuel d), by omega⟩) = false) := by
  intro fuel
  induction fuel with
  | zero => intro d _; simp only [countKLFrom]; exact ⟨le_rfl, fun t ht => by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro d hdf
    unfold countKLFrom
    have hd : d ≤ wpos ∧ wpos - d < L := ⟨by omega, by omega⟩
    simp only [hd, and_self, ↓reduceDIte]
    by_cases hkl : isKLSym (z ⟨wpos - d, hd.2⟩) = true
    · simp only [hkl, ↓reduceIte]
      obtain ⟨hle, hall, hstop⟩ := ih (d + 1) (by omega)
      refine ⟨by omega, fun t ht => ?_, fun hlt => ?_⟩
      · cases t with
        | zero => simpa using hkl
        | succ t' =>
          have h1 := hall t' (by omega)
          have hidx : (⟨wpos - (d + (t' + 1)), by omega⟩ : Fin L) = ⟨wpos - (d + 1 + t'), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx]
      · have h1 := hstop (by omega)
        have hidx : (⟨wpos - (d + (1 + countKLFrom z wpos fuel (d + 1))), by omega⟩ : Fin L) =
            ⟨wpos - (d + 1 + countKLFrom z wpos fuel (d + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hidx]
    · have hklf : isKLSym (z ⟨wpos - d, hd.2⟩) = false := Bool.eq_false_iff.mpr hkl
      simp only [hklf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun t ht => by omega, fun _ => by simpa using hklf⟩

lemma countKL_spec {L : ℕ} (z : Fin L → ZipSym) {pL wpos : ℕ} (hwL : wpos < L) (hpL : pL < wpos) :
    countKL z pL wpos ≤ wpos - pL - 1 ∧
    (∀ d, 1 ≤ d → d ≤ countKL z pL wpos → isKLSym (z ⟨wpos - d, by omega⟩) = true) ∧
    (countKL z pL wpos < wpos - pL - 1 → isKLSym (z ⟨wpos - (countKL z pL wpos + 1), by omega⟩) = false) := by
  unfold countKL
  obtain ⟨hle, hall, hstop⟩ := countKLFrom_spec z wpos hwL (wpos - pL - 1) 1 (by omega)
  refine ⟨hle, fun d hd1 hda => ?_, fun hlt => ?_⟩
  · have h1 := hall (d - 1) (by omega)
    have hidx : (⟨wpos - d, by omega⟩ : Fin L) = ⟨wpos - (1 + (d - 1)), by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx]
  · have h1 := hstop hlt
    have hidx : (⟨wpos - (countKLFrom z wpos (wpos - pL - 1) 1 + 1), by omega⟩ : Fin L) =
        ⟨wpos - (1 + countKLFrom z wpos (wpos - pL - 1) 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx]

lemma countKL_eq_iff {L : ℕ} (z : Fin L → ZipSym) {pL wpos a : ℕ} (hwL : wpos < L) (hpL : pL < wpos) :
    countKL z pL wpos = a ↔
      a ≤ wpos - pL - 1 ∧
      (∀ d, 1 ≤ d → d ≤ a → isKLSym (z ⟨wpos - d, by omega⟩) = true) ∧
      (a < wpos - pL - 1 → isKLSym (z ⟨wpos - (a + 1), by omega⟩) = false) := by
  obtain ⟨hle, hall, hstop⟩ := countKL_spec z hwL hpL
  constructor
  · rintro rfl; exact ⟨hle, hall, hstop⟩
  · rintro ⟨ha_le, ha_all, ha_stop⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hstop (by omega)
      have h2 := ha_all (countKL z pL wpos + 1) (by omega) (by omega)
      rw [h1] at h2; cases h2
    · have h1 := ha_stop (by omega)
      have h2 := hall (a + 1) (by omega) (by omega)
      rw [h1] at h2; cases h2

private lemma countKRFrom_le {L : ℕ} (z : Fin L → ZipSym) (wpos : ℕ) :
    ∀ fuel r, countKRFrom z wpos fuel r ≤ fuel
  | 0, _ => le_rfl
  | fuel + 1, r => by
    unfold countKRFrom
    split_ifs
    · have := countKRFrom_le z wpos fuel (r + 1); omega
    · omega
    · omega

lemma countKR_le {L : ℕ} (z : Fin L → ZipSym) (wpos pR : ℕ) :
    countKR z wpos pR ≤ pR - wpos - 1 :=
  countKRFrom_le z wpos (pR - wpos - 1) 0

private lemma countKRFrom_spec {L : ℕ} (z : Fin L → ZipSym) (wpos : ℕ) :
    ∀ fuel r (hrf : wpos + 1 + r + fuel ≤ L),
      countKRFrom z wpos fuel r ≤ fuel ∧
      (∀ t (ht : t < countKRFrom z wpos fuel r),
        isKRSym (z ⟨wpos + 1 + r + t, by have := countKRFrom_le z wpos fuel r; omega⟩) = true) ∧
      (∀ (hlt : countKRFrom z wpos fuel r < fuel),
        isKRSym (z ⟨wpos + 1 + r + countKRFrom z wpos fuel r, by have := countKRFrom_le z wpos fuel r; omega⟩) = false) := by
  intro fuel
  induction fuel with
  | zero => intro r _; simp only [countKRFrom]; exact ⟨le_rfl, fun t ht => by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro r hrf
    unfold countKRFrom
    have hr : wpos + 1 + r < L := by omega
    simp only [hr, ↓reduceDIte]
    by_cases hkr : isKRSym (z ⟨wpos + 1 + r, hr⟩) = true
    · simp only [hkr, ↓reduceIte]
      obtain ⟨hle, hall, hstop⟩ := ih (r + 1) (by omega)
      refine ⟨by omega, fun t ht => ?_, fun hlt => ?_⟩
      · cases t with
        | zero => simpa using hkr
        | succ t' =>
          have h1 := hall t' (by omega)
          have hidx : (⟨wpos + 1 + r + (t' + 1), by omega⟩ : Fin L) =
              ⟨wpos + 1 + (r + 1) + t', by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx]
      · have h1 := hstop (by omega)
        have hidx : (⟨wpos + 1 + r + (1 + countKRFrom z wpos fuel (r + 1)), by omega⟩ : Fin L) =
            ⟨wpos + 1 + (r + 1) + countKRFrom z wpos fuel (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hidx]
    · have hkrf : isKRSym (z ⟨wpos + 1 + r, hr⟩) = false := Bool.eq_false_iff.mpr hkr
      simp only [hkrf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun t ht => by omega, fun _ => by simpa using hkrf⟩

lemma countKR_spec {L : ℕ} (z : Fin L → ZipSym) {wpos pR : ℕ} (hpR : pR < L) (hlt : wpos < pR) :
    countKR z wpos pR ≤ pR - wpos - 1 ∧
    (∀ r (hr : r < countKR z wpos pR),
      isKRSym (z ⟨wpos + 1 + r, by have := countKR_le z wpos pR; omega⟩) = true) ∧
    (∀ (hb : countKR z wpos pR < pR - wpos - 1),
      isKRSym (z ⟨wpos + 1 + countKR z wpos pR, by have := countKR_le z wpos pR; omega⟩) = false) := by
  unfold countKR
  obtain ⟨hle, hall, hstop⟩ := countKRFrom_spec z wpos (pR - wpos - 1) 0 (by omega)
  refine ⟨hle, fun r hr => ?_, fun hb => ?_⟩
  · simpa using hall r hr
  · simpa using hstop hb

lemma countKR_eq_iff {L : ℕ} (z : Fin L → ZipSym) {wpos pR b : ℕ} (hpR : pR < L) (hlt : wpos < pR) :
    countKR z wpos pR = b ↔
      ∃ hb : b ≤ pR - wpos - 1,
        (∀ r (hr : r < b), isKRSym (z ⟨wpos + 1 + r, by omega⟩) = true) ∧
        (∀ (hblt : b < pR - wpos - 1), isKRSym (z ⟨wpos + 1 + b, by omega⟩) = false) := by
  obtain ⟨hle, hall, hstop⟩ := countKR_spec z hpR hlt
  constructor
  · rintro rfl; exact ⟨hle, hall, hstop⟩
  · rintro ⟨hb_le, hb_all, hb_stop⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt
    · have h1 := hstop (by omega)
      have h2 := hb_all (countKR z wpos pR) (by omega)
      rw [h1] at h2; cases h2
    · have h1 := hb_stop (by omega)
      have h2 := hall b (by omega)
      rw [h1] at h2; cases h2

/-- Potential of an interior wall `wpos` bounded by flanking walls `pL < wpos < pR`:
    `0` when `z wpos = W_rest`, otherwise `((a + b) * 3 + phase) * (L + 2) + dist + 1`. -/
noncomputable def wallPot {L : ℕ} (z : Fin L → ZipSym) (pL wpos pR : Fin L) : ℕ := by
  classical
  exact
    if isRestWall (z wpos) then 0
    else
      let a := countKL z pL.val wpos.val
      let b := countKR z wpos.val pR.val
      if ex : ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ zipDir (z h) = some .head then
        let h := Classical.choose ex
        let ph := headPhase (z h)
        let dist := if ph = 1 then (wpos.val + b) - h.val else h.val - (wpos.val - a)
        ((a + b) * 3 + ph) * (L + 2) + dist + 1
      else 0

lemma wallPot_rest {L : ℕ} (z : Fin L → ZipSym) (pL wpos pR : Fin L)
    (hrest : isRestWall (z wpos) = true) : wallPot z pL wpos pR = 0 := by
  unfold wallPot; simp only [hrest, ↓reduceIte]

lemma wallPot_eq_of_unique_head {L : ℕ} (z : Fin L → ZipSym) (pL wpos pR : Fin L)
    (hact : isRestWall (z wpos) = false)
    {a b : ℕ} (ha : countKL z pL.val wpos.val = a) (hb : countKR z wpos.val pR.val = b)
    (h : Fin L) (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_dir : zipDir (z h) = some .head)
    (huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b →
      zipDir (z j) = some .head → j = h) :
    wallPot z pL wpos pR =
      ((a + b) * 3 + headPhase (z h)) * (L + 2) +
        (if headPhase (z h) = 1 then (wpos.val + b) - h.val else h.val - (wpos.val - a)) + 1 := by
  classical
  unfold wallPot
  simp only [hact, Bool.false_eq_true, ↓reduceIte, ha, hb]
  have hex : ∃ h' : Fin L, wpos.val - a ≤ h'.val ∧ h'.val ≤ wpos.val + b ∧ zipDir (z h') = some .head :=
    ⟨h, hh_lo, hh_hi, hh_dir⟩
  simp only [hex, ↓reduceDIte]
  have hch : Classical.choose hex = h := by
    have hsp := Classical.choose_spec hex
    exact huniq _ hsp.1 hsp.2.1 hsp.2.2
  rw [hch]

/-- Locality of `wallPot`: modifying `z` without changing `z wpos` and without touching any `KL`
    in `(pL, wpos)` or any `KR` in `(wpos, pR)` leaves `wallPot` strictly unchanged! -/
lemma wallPot_eq_of_no_zone_touch {L : ℕ} (z z' : Fin L → ZipSym)
    (pL wpos pR : Fin L) (hpL : pL.val < wpos.val) (hpR : wpos.val < pR.val)
    (hw : z' wpos = z wpos)
    (hL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val →
      z' k = z k ∨ (isKLSym (z k) = false ∧ isKLSym (z' k) = false))
    (hR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val →
      z' k = z k ∨ (isKRSym (z k) = false ∧ isKRSym (z' k) = false)) :
    wallPot z' pL wpos pR = wallPot z pL wpos pR := by
  classical
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countKL_spec z (pL := pL.val) wpos.isLt hpL
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countKR_spec z (wpos := wpos.val) pR.isLt hpR
  set a := countKL z pL.val wpos.val with ha_def
  set b := countKR z wpos.val pR.val with hb_def
  have ha' : countKL z' pL.val wpos.val = a := by
    rw [countKL_eq_iff z' wpos.isLt hpL]
    refine ⟨ha_le, fun d hd1 hda => ?_, fun hlt => ?_⟩
    · have hk := ha_all d hd1 hda
      rcases hL ⟨wpos.val - d, by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨hf, _⟩
      · rwa [heq]
      · rw [hf] at hk; cases hk
    · have hk := ha_stop hlt
      rcases hL ⟨wpos.val - (a + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨_, hf'⟩
      · rwa [heq]
      · exact hf'
  have hb' : countKR z' wpos.val pR.val = b := by
    rw [countKR_eq_iff z' pR.isLt hpR]
    refine ⟨hb_le, fun r hr => ?_, fun hlt => ?_⟩
    · have hk := hb_all r hr
      rcases hR ⟨wpos.val + 1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨hf, _⟩
      · rwa [heq]
      · rw [hf] at hk; cases hk
    · have hk := hb_stop hlt
      rcases hR ⟨wpos.val + 1 + b, by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨_, hf'⟩
      · rwa [heq]
      · exact hf'
  have hzone : ∀ k : Fin L, wpos.val - a ≤ k.val → k.val ≤ wpos.val + b → z' k = z k := by
    intro k hk1 hk2
    by_cases hkw : k = wpos
    · subst hkw; exact hw
    · have hne : k.val ≠ wpos.val := fun e => hkw (Fin.ext e)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hkl := ha_all (wpos.val - k.val) (by omega) (by omega)
        have hk_eq : (⟨wpos.val - (wpos.val - k.val), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq] at hkl
        rcases hL k (by omega) hlt with heq | ⟨hf, _⟩
        · exact heq
        · rw [hf] at hkl; cases hkl
      · have hkr := hb_all (k.val - wpos.val - 1) (by omega)
        have hk_eq : (⟨wpos.val + 1 + (k.val - wpos.val - 1), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq] at hkr
        rcases hR k hgt (by omega) with heq | ⟨hf, _⟩
        · exact heq
        · rw [hf] at hkr; cases hkr
  unfold wallPot
  simp only [hw, ha', hb', ← ha_def, ← hb_def]
  cases hrest : isRestWall (z wpos)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hex_eq : (fun h : Fin L => wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ zipDir (z' h) = some .head) =
        (fun h : Fin L => wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ zipDir (z h) = some .head) := by
      funext h; apply propext; constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, by rwa [← hzone h h1 h2]⟩
      · exact ⟨h1, h2, by rwa [hzone h h1 h2]⟩
    have hchoose : ∀ {p q : Fin L → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x),
        p = q → Classical.choose hp = Classical.choose hq := by
      intro p q hp hq e; subst e; rfl
    by_cases ex1 : ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ zipDir (z' h) = some .head
    · have ex2 : ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ zipDir (z h) = some .head := by
        rcases ex1 with ⟨h, h1, h2, h3⟩
        exact ⟨h, h1, h2, by rwa [← hzone h h1 h2]⟩
      simp only [ex1, ex2, ↓reduceDIte]
      have hch : Classical.choose ex1 = Classical.choose ex2 := hchoose ex1 ex2 hex_eq
      have hsp := Classical.choose_spec ex2
      rw [hch, hzone _ hsp.1 hsp.2.1]
    · have nex2 : ¬ ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ zipDir (z h) = some .head := by
        rintro ⟨h, h1, h2, h3⟩
        exact ex1 ⟨h, h1, h2, by rwa [hzone h h1 h2]⟩
      simp only [ex1, nex2, ↓reduceDIte]
  · simp only [↓reduceIte]

/-- Unique head theorem for an active interior wall `wpos` between walls `pL` and `pR`. -/
lemma activeWall_unique_head {L : ℕ} {z : Fin L → ZipSym}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWall (z wpos) = false)
    (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    (_hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (_hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false) :
    1 ≤ countKL z pL.val wpos.val ∧
    ∃ h : Fin L, wpos.val - countKL z pL.val wpos.val ≤ h.val ∧
      h.val ≤ wpos.val + countKR z wpos.val pR.val ∧ zipDir (z h) = some .head ∧
      (∀ j : Fin L, wpos.val - countKL z pL.val wpos.val ≤ j.val → j.val < h.val → zipDir (z j) = some .lt) ∧
      (∀ j : Fin L, h.val < j.val → j.val ≤ wpos.val + countKR z wpos.val pR.val → zipDir (z j) = some .gt) := by
  have hwL := wpos.isLt
  have hpRL := pR.isLt
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countKL_spec z (pL := pL.val) wpos.isLt (by omega)
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countKR_spec z (wpos := wpos.val) pR.isLt (by omega)
  set a := countKL z pL.val wpos.val
  set b := countKR z wpos.val pR.val
  cases hw_eq : z wpos with
  | inr _ => rw [hw_eq] at hw_wall; simp at hw_wall
  | inl wW =>
    rw [hw_eq] at hact
    -- First: `1 ≤ a` because `z (wpos - 1)` must be `KL` to precede active wall `wW`!
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hkl0 : isKLSym (z ⟨wpos.val - 1, by omega⟩) = false := by
        have hidx0 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨wpos.val - (a + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx0]; exact ha_stop (by omega)
      have hok := hall ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨wpos.val - 1 + 1, by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
      rw [hidx, hw_eq] at hok
      rw [zipAllowed_notKL_activeWall_false hkl0 hact] at hok; cases hok
    -- Left boundary `wpos - a - 1` has `isKLSym = false`
    have hleft_notKL : isKLSym (z ⟨wpos.val - a - 1, by omega⟩) = false := by
      by_cases hfull : a = wpos.val - pL.val - 1
      · have heq : (⟨wpos.val - a - 1, by omega⟩ : Fin L) = pL := Fin.ext (by dsimp; omega)
        rw [heq]; cases h : z pL
        · rfl
        · rw [h] at hpL_wall; simp at hpL_wall
      · have h1 := ha_stop (by omega)
        have heq : (⟨wpos.val - a - 1, by omega⟩ : Fin L) = ⟨wpos.val - (a + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq]
    -- Right boundary `wpos + b + 1` has `isKRSym = false`
    have hright_notKR : isKRSym (z ⟨wpos.val + b + 1, by omega⟩) = false := by
      by_cases hfull : b = pR.val - wpos.val - 1
      · have heq : (⟨wpos.val + b + 1, by omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
        rw [heq]; cases h : z pR
        · rfl
        · rw [h] at hpR_wall; simp at hpR_wall
      · have h1 := hb_stop (by omega)
        have heq : (⟨wpos.val + b + 1, by omega⟩ : Fin L) = ⟨wpos.val + 1 + b, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq]
    -- Apply Discrete IVT to `f t := zipDir (z ⟨wpos - a + t, _⟩)` for `0 ≤ t ≤ a + b`!
    let f : ℕ → Option ZoneDir := fun t =>
      if ht : wpos.val - a + t < L then zipDir (z ⟨wpos.val - a + t, ht⟩) else none
    have h0 : f 0 = some .lt ∨ f 0 = some .head := by
      have hok := hall ⟨wpos.val - a - 1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨wpos.val - a - 1 + 1, by omega⟩ : Fin L) = ⟨wpos.val - a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hok
      have hkl := ha_all a ha1 le_rfl
      have hres := zipAllowed_notKL_kl_not_gt hleft_notKL hkl hok
      have hlt0 : wpos.val - a < L := by omega
      simp only [f, Nat.add_zero, hlt0, ↓reduceDIte]
      exact hres
    have hN : f (a + b) = some .head ∨ f (a + b) = some .gt := by
      have hok := hall ⟨wpos.val + b, by omega⟩ (by dsimp; omega)
      have hidx : (⟨wpos.val - a + (a + b), by omega⟩ : Fin L) = ⟨wpos.val + b, by omega⟩ := Fin.ext (by dsimp; omega)
      have hf_eq : f (a + b) = zipDir (z ⟨wpos.val + b, by omega⟩) := by
        have hlt : wpos.val - a + (a + b) < L := by omega
        simp only [f, hlt, ↓reduceDIte, hidx]
      rw [hf_eq]
      by_cases hb0 : b = 0
      · have hidxw : (⟨wpos.val + b, by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        have hok0 := hall wpos (by omega)
        have hr0 : isKRSym (z ⟨wpos.val + 1, by omega⟩) = false := by
          have e : (⟨wpos.val + b + 1, by omega⟩ : Fin L) = ⟨wpos.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [e] at hright_notKR
        rw [hidxw, hw_eq]; rw [hw_eq] at hok0
        exact zipAllowed_activeWall_notKR_not_lt hact hr0 hok0
      · have hkr := hb_all (b - 1) (by omega)
        have hidxr : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = ⟨wpos.val + b, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidxr] at hkr
        exact zipAllowed_kr_notKR_not_lt hkr hright_notKR hok
    have hstep : ∀ j, j < a + b →
        (f j = some .lt → f (j + 1) = some .lt ∨ f (j + 1) = some .head) ∧
        (f j = some .head → f (j + 1) = some .gt) ∧
        (f j = some .gt → f (j + 1) = some .gt) := by
      intro j hj
      have hok := hall ⟨wpos.val - a + j, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨wpos.val - a + j + 1, by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1] at hok
      have hlt1 : wpos.val - a + j < L := by omega
      have hlt2 : wpos.val - a + (j + 1) < L := by omega
      simp only [f, hlt1, hlt2, ↓reduceDIte]
      by_cases h1 : j + 1 < a
      · have hkl1 := ha_all (a - j) (by omega) (by omega)
        have hkl2 := ha_all (a - (j + 1)) (by omega) (by omega)
        have e1 : (⟨wpos.val - (a - j), by omega⟩ : Fin L) = ⟨wpos.val - a + j, by omega⟩ := Fin.ext (by dsimp; omega)
        have e2 : (⟨wpos.val - (a - (j + 1)), by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e1] at hkl1; rw [e2] at hkl2
        exact zipAllowed_kl_kl_dir hkl1 hkl2 hok
      · by_cases h2 : j + 1 = a
        · have hkl1 := ha_all 1 le_rfl ha1
          have e1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨wpos.val - a + j, by omega⟩ := Fin.ext (by dsimp; omega)
          have e2 : (⟨wpos.val - a + (j + 1), by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [e1] at hkl1; rw [e2, hw_eq] at hok ⊢
          exact zipAllowed_kl_activeWall_dir hkl1 hact hok
        · by_cases h3 : j = a
          · have hkr2 := hb_all 0 (by omega)
            have e1 : (⟨wpos.val - a + j, by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            have e2 : (⟨wpos.val + 1 + 0, by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e2] at hkr2; rw [e1, hw_eq] at hok ⊢
            exact zipAllowed_activeWall_kr_dir hact hkr2 hok
          · have hkr1 := hb_all (j - a - 1) (by omega)
            have hkr2 := hb_all (j - a) (by omega)
            have e1 : (⟨wpos.val + 1 + (j - a - 1), by omega⟩ : Fin L) = ⟨wpos.val - a + j, by omega⟩ := Fin.ext (by dsimp; omega)
            have e2 : (⟨wpos.val + 1 + (j - a), by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e1] at hkr1; rw [e2] at hkr2
            exact zipAllowed_kr_kr_dir hkr1 hkr2 hok
    obtain ⟨t, ht_le, ht_head, ht_lt, ht_gt⟩ := zoneDir_unique_head f h0 hN hstep
    refine ⟨ha1, ⟨wpos.val - a + t, by omega⟩, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
    · have hlt : wpos.val - a + t < L := by omega
      simp only [f, hlt, ↓reduceDIte] at ht_head
      exact ht_head
    · intro j hj1 hj2
      have h1 := ht_lt (j.val - (wpos.val - a)) (by dsimp at hj2; omega)
      have hlt : wpos.val - a + (j.val - (wpos.val - a)) < L := by omega
      have e : (⟨wpos.val - a + (j.val - (wpos.val - a)), hlt⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
      simp only [f, hlt, ↓reduceDIte, e] at h1
      exact h1
    · intro j hj1 hj2
      dsimp at hj1
      have h1 := ht_gt (j.val - (wpos.val - a)) (by omega) (by omega)
      have hlt : wpos.val - a + (j.val - (wpos.val - a)) < L := by omega
      have e : (⟨wpos.val - a + (j.val - (wpos.val - a)), hlt⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
      simp only [f, hlt, ↓reduceDIte, e] at h1
      exact h1

private lemma countKL_setTwoSym_eq {L : ℕ} (z : Fin L → ZipSym) (pL wpos i : Fin L) (hi : i.val + 1 < L)
    (c d : ZipSym) (hpL : pL.val < wpos.val)
    (hc : pL.val < i.val → i.val < wpos.val → isKLSym c = isKLSym (z i))
    (hd : pL.val < i.val + 1 → i.val + 1 < wpos.val → isKLSym d = isKLSym (z ⟨i.val + 1, hi⟩)) :
    countKL (setTwoSym z i hi c d) pL.val wpos.val = countKL z pL.val wpos.val := by
  have hpres : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val →
      isKLSym (setTwoSym z i hi c d k) = isKLSym (z k) := by
    intro k hk1 hk2
    by_cases h1 : k = i
    · subst h1; rw [setTwoSym_first]; exact hc hk1 hk2
    · by_cases h2 : k = ⟨i.val + 1, hi⟩
      · subst h2; rw [setTwoSym_second]; exact hd hk1 hk2
      · rw [setTwoSym_other _ _ _ _ _ h1 h2]
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countKL_spec z (pL := pL.val) wpos.isLt hpL
  rw [countKL_eq_iff (setTwoSym z i hi c d) wpos.isLt hpL]
  refine ⟨ha_le, fun m hm1 hma => ?_, fun hlt => ?_⟩
  · rw [hpres ⟨wpos.val - m, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact ha_all m hm1 hma
  · rw [hpres ⟨wpos.val - (countKL z pL.val wpos.val + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact ha_stop hlt

private lemma countKR_setTwoSym_eq {L : ℕ} (z : Fin L → ZipSym) (wpos pR i : Fin L) (hi : i.val + 1 < L)
    (c d : ZipSym) (hpR : wpos.val < pR.val)
    (hc : wpos.val < i.val → i.val < pR.val → isKRSym c = isKRSym (z i))
    (hd : wpos.val < i.val + 1 → i.val + 1 < pR.val → isKRSym d = isKRSym (z ⟨i.val + 1, hi⟩)) :
    countKR (setTwoSym z i hi c d) wpos.val pR.val = countKR z wpos.val pR.val := by
  have hpres : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val →
      isKRSym (setTwoSym z i hi c d k) = isKRSym (z k) := by
    intro k hk1 hk2
    by_cases h1 : k = i
    · subst h1; rw [setTwoSym_first]; exact hc hk1 hk2
    · by_cases h2 : k = ⟨i.val + 1, hi⟩
      · subst h2; rw [setTwoSym_second]; exact hd hk1 hk2
      · rw [setTwoSym_other _ _ _ _ _ h1 h2]
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countKR_spec z (wpos := wpos.val) pR.isLt hpR
  rw [countKR_eq_iff (setTwoSym z i hi c d) pR.isLt hpR]
  refine ⟨hb_le, fun r hr => ?_, fun hlt => ?_⟩
  · rw [hpres ⟨wpos.val + 1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact hb_all r hr
  · rw [hpres ⟨wpos.val + 1 + countKR z wpos.val pR.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact hb_stop hlt

private lemma wallPot_lt_of_slot_lt {s1 s2 M d1 d2 : ℕ} (hs : s1 < s2) (hd1 : d1 < M) :
    s1 * M + d1 + 1 < s2 * M + d2 + 1 := by
  have h1 : (s1 + 1) * M ≤ s2 * M := Nat.mul_le_mul_right M hs
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private def BwdStepPost {L : ℕ} (z : Fin L → ZipSym) (pL wpos pR : Fin L) : Prop :=
  ∃ (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym),
    zipBwd (z i, z ⟨i.val + 1, hi⟩) = some (c, d) ∧
    let z' := setTwoSym z i hi c d
    wallPot z' pL wpos pR < wallPot z pL wpos pR ∧
    pL.val ≤ i.val ∧ i.val + 1 < pR.val ∧
    (i.val = pL.val → c = z i) ∧
    (pL.val < i.val → i.val < wpos.val → isKRSym (z i) = false ∧ isKRSym c = false) ∧
    (wpos.val < i.val → i.val < pR.val → isKLSym (z i) = false ∧ isKLSym c = false) ∧
    (pL.val < i.val + 1 → i.val + 1 < wpos.val → isKRSym (z ⟨i.val + 1, hi⟩) = false ∧ isKRSym d = false) ∧
    (wpos.val < i.val + 1 → i.val + 1 < pR.val → isKLSym (z ⟨i.val + 1, hi⟩) = false ∧ isKLSym d = false)

private lemma activeWall_bwd_step_wall {L : ℕ} {z : Fin L → ZipSym}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR h : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false)
    (a b : ℕ) (ha_eq : countKL z pL.val wpos.val = a) (hb_eq : countKR z wpos.val pR.val = b)
    (ha_le : a ≤ wpos.val - pL.val - 1) (hb_le : b ≤ pR.val - wpos.val - 1)
    (ha1 : 1 ≤ a) (hb_stop : b < pR.val - wpos.val - 1 → isKRSym (z ⟨wpos.val + 1 + b, by have := pR.isLt; omega⟩) = false)
    (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_dir : zipDir (z h) = some .head)
    (hh_lt : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < h.val → zipDir (z j) = some .lt)
    (hKL_at : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < wpos.val → isKLSym (z j) = true)
    (hpot_z : wallPot z pL wpos pR =
      ((a + b) * 3 + headPhase (z h)) * (L + 2) +
        (if headPhase (z h) = 1 then (wpos.val + b) - h.val else h.val - (wpos.val - a)) + 1)
    (huniq_after : ∀ (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym) (a' b' : ℕ) (h' : Fin L),
      a' ≤ a → b' ≤ b →
      (h = i ∨ h = ⟨i.val + 1, hi⟩) →
      ((h' = i ∧ zipDir c = some .head ∧ zipDir d ≠ some .head) ∨
       (h' = ⟨i.val + 1, hi⟩ ∧ zipDir d = some .head ∧ zipDir c ≠ some .head)) →
      ∀ j : Fin L, wpos.val - a' ≤ j.val → j.val ≤ wpos.val + b' →
        zipDir (setTwoSym z i hi c d j) = some .head → j = h')
    (wH : ZipWall) (hzh : z h = Sum.inl wH) :
    BwdStepPost z pL wpos pR := by
  have hwL := wpos.isLt
  have hpRL := pR.isLt
  have hhL := h.isLt
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have hhw : h = wpos := by
    by_contra hne
    have hne' : h.val ≠ wpos.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hbodyL h (by omega) hlt; rw [hzh] at this; simp at this
    · have := hbodyR h hgt (by omega); rw [hzh] at this; simp at this
  subst h
  cases wH with
  | rest _ => rw [hzh] at hh_dir; simp at hh_dir
  | gt _ _ => rw [hzh] at hh_dir; simp at hh_dir
  | lt _ => rw [hzh] at hh_dir; simp at hh_dir
  | toR τ hr bL c =>
    -- Case 2 (`W_toR`): `z (wpos - 1)` is `klLt`, apply `R_L_enterW⁻¹` at `(wpos - 1, wpos)`!
    let i : Fin L := ⟨wpos.val - 1, by omega⟩
    have hi : i.val + 1 < L := by dsimp [i]; omega
    have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = wpos := Fin.ext (by dsimp [i]; omega)
    have hkl_i := hKL_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hok := hall i hi; rw [hi1, hzh] at hok
    cases hzi : z i with
    | inl _ => rw [hzi] at hkl_i; simp at hkl_i
    | inr ci =>
      cases ci with
      | klLt pL_ f1 o1 u1 =>
        rw [hzi] at hok
        have hcond : pL_ = leftPar τ ∧ f1 = true ∧ o1 = !hr := by
          cases pL_ <;> cases τ <;> cases f1 <;> cases o1 <;> cases hr <;>
            simp [zipAllowed, leftPar] at hok ⊢
        rcases hcond with ⟨hpL_, hf1, ho1⟩; subst pL_; subst f1; subst o1
        refine ⟨i, hi, Sum.inr (.hlToR (leftPar τ) true (!hr) u1 bL c), Sum.inl (.gt τ hr), ?_, ?_⟩
        · rw [hzi, hi1, hzh]; simp [zipBwd]
        · dsimp only
          let z' := setTwoSym z i hi (Sum.inr (.hlToR (leftPar τ) true (!hr) u1 bL c)) (Sum.inl (.gt τ hr))
          have ha' : countKL z' pL.val wpos.val = a := by
            rw [← ha_eq]
            exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
              (by intro _ _; rw [hzi]; rfl) (by intro _ hlt; dsimp [i] at hlt; omega)
          have hb' : countKR z' wpos.val pR.val = b := by
            rw [← hb_eq]
            exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
              (by intro hgt _; dsimp [i] at hgt; omega) (by intro hgt _; dsimp [i] at hgt; omega)
          have hact' : isRestWall (z' wpos) = false := by rw [← hi1]; simp [z']
          have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
            (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a b i le_rfl le_rfl
              (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
          have hz'_head : z' i = Sum.inr (.hlToR (leftPar τ) true (!hr) u1 bL c) := setTwoSym_first _ _ _ _ _
          rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
          refine ⟨by dsimp [i]; omega, by dsimp [i]; omega, by dsimp [i]; omega,
            by intro e; dsimp [i] at e; omega,
            by intro _ _; rw [hzi]; simp, by intro hgt _; dsimp [i] at hgt; omega,
            by intro _ hlt; dsimp [i] at hlt; omega, by intro hgt _; dsimp [i] at hgt; omega⟩
      | _ => rw [hzi] at hkl_i hdir_i; simp at hkl_i hdir_i
  | toL τ cc =>
    -- Case 5 (`W_toL`): `z (wpos + 1)` MUST be `krGt`, so `b ≥ 1`, apply `R_R_enterW⁻¹` at `(wpos, wpos + 1)`!
    let i1 : Fin L := ⟨wpos.val + 1, by omega⟩
    have hi : wpos.val + 1 < L := by omega
    have hok := hall wpos hi; rw [hzh] at hok
    cases hzi1 : z i1 with
    | inl _ => rw [show (⟨wpos.val + 1, hi⟩ : Fin L) = i1 from rfl, hzi1] at hok; simp [zipAllowed] at hok
    | inr ci1 =>
      cases ci1 with
      | krGt pR_ oR v cin =>
        rw [show (⟨wpos.val + 1, hi⟩ : Fin L) = i1 from rfl, hzi1] at hok
        have hpar : pR_ = rightPar τ := by
          cases pR_ <;> cases τ <;> simp [zipAllowed, rightPar] at hok ⊢
        subst pR_
        have hb1 : 1 ≤ b := by
          by_contra h0; have hb0 : b = 0 := by omega
          have h1 := hb_stop (by omega)
          have e : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) = i1 := Fin.ext (by dsimp [i1]; omega)
          rw [e, hzi1] at h1; simp at h1
        refine ⟨wpos, hi, Sum.inl (.lt τ), Sum.inr (.hrToL (rightPar τ) oR v cin cc), ?_, ?_⟩
        · rw [hzh, show (⟨wpos.val + 1, hi⟩ : Fin L) = i1 from rfl, hzi1]; simp [zipBwd]
        · dsimp only
          let z' := setTwoSym z wpos hi (Sum.inl (.lt τ)) (Sum.inr (.hrToL (rightPar τ) oR v cin cc))
          have ha' : countKL z' pL.val wpos.val = a := by
            rw [← ha_eq]
            exact countKL_setTwoSym_eq z pL wpos wpos hi _ _ (by omega)
              (by intro _ hlt; omega) (by intro _ hlt; omega)
          have hb' : countKR z' wpos.val pR.val = b := by
            rw [← hb_eq]
            exact countKR_setTwoSym_eq z wpos pR wpos hi _ _ (by omega)
              (by intro hgt _; omega)
              (by intro _ _; rw [show (⟨wpos.val + 1, hi⟩ : Fin L) = i1 from rfl, hzi1]; rfl)
          have hact' : isRestWall (z' wpos) = false := by simp [z']
          have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i1 (by dsimp [i1]; omega)
            (by dsimp [i1]; omega) (by change zipDir (z' ⟨wpos.val + 1, hi⟩) = _; simp [z'])
            (huniq_after wpos hi _ _ a b i1 le_rfl le_rfl (Or.inl rfl) (Or.inr ⟨rfl, rfl, by simp⟩))
          have hz'_head : z' i1 = Sum.inr (.hrToL (rightPar τ) oR v cin cc) := setTwoSym_second _ _ _ _ _
          rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [↓reduceIte]
          refine ⟨by dsimp [i1]; omega, by omega, by omega, by intro e; omega,
            by intro _ hlt; omega, by intro hgt _; omega,
            by intro _ hlt; omega, by intro _ _; rw [show (⟨wpos.val + 1, hi⟩ : Fin L) = i1 from rfl, hzi1]; simp⟩
      | _ => rw [show (⟨wpos.val + 1, hi⟩ : Fin L) = i1 from rfl, hzi1] at hok; simp [zipAllowed] at hok
  | endW τ =>
    -- Case 8 (`W_end`): `z (wpos - 1)` is `klLt`, apply `R_end_enterW⁻¹` at `(wpos - 1, wpos)`!
    let i : Fin L := ⟨wpos.val - 1, by omega⟩
    have hi : i.val + 1 < L := by dsimp [i]; omega
    have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = wpos := Fin.ext (by dsimp [i]; omega)
    have hkl_i := hKL_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hok := hall i hi; rw [hi1, hzh] at hok
    cases hzi : z i with
    | inl _ => rw [hzi] at hkl_i; simp at hkl_i
    | inr ci =>
      cases ci with
      | klLt pL_ f1 o1 u1 =>
        rw [hzi] at hok
        have hcond : pL_ = leftPar τ ∧ f1 = true := by
          cases pL_ <;> cases τ <;> cases f1 <;> simp [zipAllowed, leftPar] at hok ⊢
        rcases hcond with ⟨hpL_, hf1⟩; subst pL_; subst f1
        refine ⟨i, hi, Sum.inr (.hlEnd (leftPar τ) true o1 u1), Sum.inl (.gt τ true), ?_, ?_⟩
        · rw [hzi, hi1, hzh]; simp [zipBwd]
        · dsimp only
          let z' := setTwoSym z i hi (Sum.inr (.hlEnd (leftPar τ) true o1 u1)) (Sum.inl (.gt τ true))
          have ha' : countKL z' pL.val wpos.val = a := by
            rw [← ha_eq]
            exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
              (by intro _ _; rw [hzi]; rfl) (by intro _ hlt; dsimp [i] at hlt; omega)
          have hb' : countKR z' wpos.val pR.val = b := by
            rw [← hb_eq]
            exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
              (by intro hgt _; dsimp [i] at hgt; omega) (by intro hgt _; dsimp [i] at hgt; omega)
          have hact' : isRestWall (z' wpos) = false := by rw [← hi1]; simp [z']
          have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
            (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a b i le_rfl le_rfl
              (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
          have hz'_head : z' i = Sum.inr (.hlEnd (leftPar τ) true o1 u1) := setTwoSym_first _ _ _ _ _
          rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h21, ↓reduceIte]
          refine ⟨by dsimp [i]; omega, by dsimp [i]; omega, by dsimp [i]; omega,
            by intro e; dsimp [i] at e; omega,
            by intro _ _; rw [hzi]; simp, by intro hgt _; dsimp [i] at hgt; omega,
            by intro _ hlt; dsimp [i] at hlt; omega, by intro hgt _; dsimp [i] at hgt; omega⟩
      | _ => rw [hzi] at hkl_i hdir_i; simp at hkl_i hdir_i

private lemma activeWall_bwd_step_hl {L : ℕ} {z : Fin L → ZipSym}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR h : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWall (z wpos) = false)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (a b : ℕ) (ha_eq : countKL z pL.val wpos.val = a) (hb_eq : countKR z wpos.val pR.val = b)
    (ha_le : a ≤ wpos.val - pL.val - 1) (hb_le : b ≤ pR.val - wpos.val - 1)
    (ha_all : ∀ d, 1 ≤ d → d ≤ a → isKLSym (z ⟨wpos.val - d, by have := wpos.isLt; omega⟩) = true)
    (ha1 : 1 ≤ a)
    (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_lt : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < h.val → zipDir (z j) = some .lt)
    (hh_gt : ∀ j : Fin L, h.val < j.val → j.val ≤ wpos.val + b → zipDir (z j) = some .gt)
    (huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b →
      zipDir (z j) = some .head → j = h)
    (hKL_at : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < wpos.val → isKLSym (z j) = true)
    (hKR_at : ∀ j : Fin L, wpos.val < j.val → j.val ≤ wpos.val + b → isKRSym (z j) = true)
    (hleft_notKL : isKLSym (z ⟨wpos.val - a - 1, by have := wpos.isLt; omega⟩) = false)
    (hpot_z : wallPot z pL wpos pR =
      ((a + b) * 3 + headPhase (z h)) * (L + 2) +
        (if headPhase (z h) = 1 then (wpos.val + b) - h.val else h.val - (wpos.val - a)) + 1)
    (huniq_after : ∀ (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym) (a' b' : ℕ) (h' : Fin L),
      a' ≤ a → b' ≤ b →
      (h = i ∨ h = ⟨i.val + 1, hi⟩) →
      ((h' = i ∧ zipDir c = some .head ∧ zipDir d ≠ some .head) ∨
       (h' = ⟨i.val + 1, hi⟩ ∧ zipDir d = some .head ∧ zipDir c ≠ some .head)) →
      ∀ j : Fin L, wpos.val - a' ≤ j.val → j.val ≤ wpos.val + b' →
        zipDir (setTwoSym z i hi c d j) = some .head → j = h')
    (cH : ZipCtrl) (hzh : z h = Sum.inr cH)
    (hcH : cH.isKL = true ∧ zipDir (Sum.inr cH) = some .head) :
    BwdStepPost z pL wpos pR := by
  have hwL := wpos.isLt
  have hpRL := pR.isLt
  have hhL := h.isLt
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have hne_w : h.val ≠ wpos.val := by
    intro e; have : h = wpos := Fin.ext e; subst this; rw [hzh] at hw_wall; simp at hw_wall
  have hh_lt_w : h.val < wpos.val := by
    by_contra hge
    have hkr := hKR_at h (by omega) hh_hi; rw [hzh] at hkr
    cases cH <;> simp at hcH hkr
  cases cH with
  | hlToR pL_ f oL u bL c =>
    by_cases h_edge : h.val = wpos.val - a
    · -- Outer left edge (`h = wpos - a`): `oL = true`, `bL = u`, `f → c = c0Par pL_`!
      have hokL := hall ⟨wpos.val - a - 1, by omega⟩ (by dsimp; omega)
      have e_h : (⟨wpos.val - a - 1 + 1, by omega⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
      rw [e_h, hzh] at hokL
      have ho := zipAllowed_notKL_isLOuterOk hleft_notKL (y := .hlToR pL_ f oL u bL c) rfl hokL
      have houter : oL = true ∧ bL = u ∧ (f = true → c = c0Par pL_) := by
        cases oL <;> cases f <;> simp [ZipCtrl.isLOuterOk] at ho ⊢ <;> exact ho
      rcases houter with ⟨hoL, hbL, hfc⟩; subst oL; subst bL
      by_cases ha_eq1 : a = 1
      · -- Case 1b (`a = 1`, `h = wpos - 1`): `R_wake⁻¹` at `(wpos - 1, wpos)` -> `wallPot = 0`!
        have hi : h.val + 1 < L := by omega
        have hi1 : (⟨h.val + 1, hi⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        have hokR := hall h hi; rw [hzh, hi1] at hokR
        have hdir_w := hh_gt wpos (by omega) (by omega)
        cases hzw : z wpos with
        | inr _ => rw [hzw] at hw_wall; simp at hw_wall
        | inl wW =>
          cases wW with
          | gt τ hr =>
            rw [hzw] at hokR
            have hcond : pL_ = leftPar τ ∧ f = true ∧ hr = false := by
              cases pL_ <;> cases τ <;> cases f <;> cases hr <;> simp [zipAllowed, leftPar] at hokR ⊢
            rcases hcond with ⟨hpL_, hf, hhr⟩; subst pL_; subst f; subst hr
            have hc0 : c = c0Wall τ := by
              have := hfc rfl; cases τ <;> simpa [c0Par, leftPar, c0Wall] using this
            subst c
            refine ⟨h, hi, Sum.inr (.uCell (leftPar τ) u), Sum.inl (.rest τ), ?_, ?_⟩
            · rw [hzh, hi1, hzw]; simp [zipBwd]
            · dsimp only
              let z' := setTwoSym z h hi (Sum.inr (.uCell (leftPar τ) u)) (Sum.inl (.rest τ))
              have hpot0 : wallPot z' pL wpos pR = 0 :=
                wallPot_rest z' pL wpos pR (by rw [← hi1]; simp [z'])
              rw [hpot0, hpot_z]
              refine ⟨by omega, by omega, by omega, by intro e; omega,
                by intro _ _; rw [hzh]; simp, by intro hgt _; omega,
                by intro _ hlt; omega, by intro hgt _; omega⟩
          | _ => rw [hzw] at hdir_w; simp at hdir_w
      · -- Case 1c (`a ≥ 2`, `h < wpos - 1`): `R_L_bounce⁻¹` at `(h, h + 1)` -> `a' = a - 1`!
        have hi : h.val + 1 < L := by omega
        let h1 : Fin L := ⟨h.val + 1, hi⟩
        have hkl1 := hKL_at h1 (by dsimp [h1]; omega) (by dsimp [h1]; omega)
        have hdir1 := hh_gt h1 (by dsimp [h1]; omega) (by dsimp [h1]; omega)
        have hokR := hall h hi; rw [hzh] at hokR
        cases hzh1 : z h1 with
        | inl _ => rw [hzh1] at hkl1; simp at hkl1
        | inr c1 =>
          cases c1 with
          | klGt p2 f2 u2 =>
            rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1] at hokR
            have hcond : p2 = pL_ ∧ f = false := by
              cases pL_ <;> cases p2 <;> cases f <;> simp [zipAllowed] at hokR ⊢
            rcases hcond with ⟨hp2, hf⟩; subst p2; subst f
            refine ⟨h, hi, Sum.inr (.uCell pL_ u), Sum.inr (.hlToL pL_ f2 true u2 c), ?_, ?_⟩
            · rw [hzh, show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; simp [zipBwd]
            · dsimp only
              let z' := setTwoSym z h hi (Sum.inr (.uCell pL_ u)) (Sum.inr (.hlToL pL_ f2 true u2 c))
              have ha' : countKL z' pL.val wpos.val = a - 1 := by
                rw [countKL_eq_iff z' wpos.isLt (by omega)]
                refine ⟨by omega, fun d hd1 hda => ?_, fun _ => ?_⟩
                · by_cases hd : d = a - 1
                  · have e : (⟨wpos.val - d, by omega⟩ : Fin L) = h1 := Fin.ext (by dsimp [h1]; omega)
                    rw [e]; change isKLSym (z' ⟨h.val + 1, hi⟩) = true; simp [z']
                  · have hne1 : (⟨wpos.val - d, by omega⟩ : Fin L) ≠ h := by intro e; have := congr_arg Fin.val e; simp at this; omega
                    have hne2 : (⟨wpos.val - d, by omega⟩ : Fin L) ≠ ⟨h.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
                    rw [show z' ⟨wpos.val - d, by omega⟩ = z ⟨wpos.val - d, by omega⟩ from setTwoSym_other _ _ _ _ _ hne1 hne2]
                    exact ha_all d hd1 (by omega)
                · have e : (⟨wpos.val - (a - 1 + 1), by omega⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
                  rw [e]; simp [z']
              have hb' : countKR z' wpos.val pR.val = b := by
                rw [← hb_eq]
                exact countKR_setTwoSym_eq z wpos pR h hi _ _ (by omega)
                  (by intro hgt _; omega) (by intro hgt _; omega)
              have hne_w1 : wpos ≠ h := fun e => hne_w (congr_arg Fin.val e.symm)
              have hne_w2 : wpos ≠ ⟨h.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
              have hact' : isRestWall (z' wpos) = false := by
                dsimp only [z']; rw [setTwoSym_other z h hi _ _ hne_w1 hne_w2]; exact hact
              have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' h1
                (by dsimp [h1]; omega) (by dsimp [h1]; omega)
                (by change zipDir (z' ⟨h.val + 1, hi⟩) = _; simp [z'])
                (huniq_after h hi _ _ (a - 1) b h1 (by omega) le_rfl (Or.inl rfl)
                  (Or.inr ⟨rfl, rfl, by simp⟩))
              have hz'_head : z' h1 = Sum.inr (.hlToL pL_ f2 true u2 c) := setTwoSym_second _ _ _ _ _
              rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
              refine ⟨wallPot_lt_of_slot_lt (by omega) (by have := pR.isLt; dsimp [h1]; omega),
                by omega, by omega, by intro e; omega,
                by intro _ _; simp, by intro hgt _; omega,
                by intro _ _; rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; simp,
                by intro hgt _; omega⟩
          | _ => rw [hzh1] at hkl1 hdir1; simp at hkl1 hdir1
    · -- Case 1a (`h > wpos - a`): `z (h - 1)` is `klLt`, apply `R_L_stepR⁻¹` at `(h - 1, h)`!
      let i : Fin L := ⟨h.val - 1, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
      have hkl_i := hKL_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hok := hall i hi; rw [hi1, hzh] at hok
      cases hzi : z i with
      | inl _ => rw [hzi] at hkl_i; simp at hkl_i
      | inr ci =>
        cases ci with
        | klLt p1 f1 o1 u1 =>
          rw [hzi] at hok
          have hcond : p1 = pL_ ∧ f1 = false ∧ oL = false := by
            cases p1 <;> cases pL_ <;> cases f1 <;> cases oL <;> simp [zipAllowed] at hok ⊢
          rcases hcond with ⟨hp1, hf1, hoL⟩; subst pL_; subst f1; subst oL
          refine ⟨i, hi, Sum.inr (.hlToR p1 false o1 u1 bL c), Sum.inr (.klGt p1 f u), ?_, ?_⟩
          · rw [hzi, hi1, hzh]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z i hi (Sum.inr (.hlToR p1 false o1 u1 bL c)) (Sum.inr (.klGt p1 f u))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
                (by intro _ _; rw [hzi]; rfl) (by intro _ _; rw [hi1, hzh]; rfl)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
                (by intro hgt _; dsimp [i] at hgt; omega) (by intro hgt _; dsimp [i] at hgt; omega)
            have hne_w1 : wpos ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hne_w2 : wpos ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
              (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a b i le_rfl le_rfl
                (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' i = Sum.inr (.hlToR p1 false o1 u1 bL c) := setTwoSym_first _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
            refine ⟨by dsimp [i]; omega, by dsimp [i]; omega, by dsimp [i]; omega,
              by intro e; dsimp [i] at e; omega,
              by intro _ _; rw [hzi]; simp, by intro hgt _; dsimp [i] at hgt; omega,
              by intro _ _; rw [hi1, hzh]; simp, by intro hgt _; dsimp [i] at hgt; omega⟩
        | _ => rw [hzi] at hkl_i hdir_i; simp at hkl_i hdir_i
  | hlToL pL_ f oL u cc =>
    have hi : h.val + 1 < L := by omega
    by_cases h_adj : h.val + 1 = wpos.val
    · -- Case 4a (`h = wpos - 1`): `z wpos` is `W_gt true`, apply `R_W_enterL⁻¹` at `(wpos - 1, wpos)`!
      have hi1 : (⟨h.val + 1, hi⟩ : Fin L) = wpos := Fin.ext h_adj
      have hdir_w := hh_gt wpos (by omega) (by omega)
      have hok := hall h hi; rw [hzh, hi1] at hok
      cases hzw : z wpos with
      | inr _ => rw [hzw] at hw_wall; simp at hw_wall
      | inl wW =>
        cases wW with
        | gt τ hr =>
          rw [hzw] at hok
          have hcond : pL_ = leftPar τ ∧ f = true ∧ hr = true := by
            cases pL_ <;> cases τ <;> cases f <;> cases hr <;> simp [zipAllowed, leftPar] at hok ⊢
          rcases hcond with ⟨hpL_, hf, hhr⟩; subst pL_; subst f; subst hr
          refine ⟨h, hi, Sum.inr (.klLt (leftPar τ) true oL u), Sum.inl (.toL τ cc), ?_, ?_⟩
          · rw [hzh, hi1, hzw]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z h hi (Sum.inr (.klLt (leftPar τ) true oL u)) (Sum.inl (.toL τ cc))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos h hi _ _ (by omega)
                (by intro _ _; rw [hzh]; rfl) (by intro _ hlt; omega)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR h hi _ _ (by omega)
                (by intro hgt _; omega) (by intro hgt _; omega)
            have hact' : isRestWall (z' wpos) = false := by rw [← hi1]; simp [z']
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' wpos (by omega)
              (by omega) (by rw [← hi1]; simp [z']) (huniq_after h hi _ _ a b wpos le_rfl le_rfl
                (Or.inl rfl) (Or.inr ⟨hi1.symm, rfl, by simp⟩))
            have hz'_head : z' wpos = Sum.inl (.toL τ cc) := by rw [← hi1]; exact setTwoSym_second _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [↓reduceIte]
            refine ⟨by omega, by omega, by omega, by intro e; omega,
              by intro _ _; simp, by intro hgt _; omega,
              by intro _ hlt; omega, by intro hgt _; omega⟩
        | _ => rw [hzw] at hdir_w; simp at hdir_w
    · -- Case 4b (`h < wpos - 1`): `z (h + 1)` is `klGt`, apply `R_L_stepL⁻¹` at `(h, h + 1)`!
      let h1 : Fin L := ⟨h.val + 1, hi⟩
      have hkl1 := hKL_at h1 (by dsimp [h1]; omega) (by dsimp [h1]; omega)
      have hdir1 := hh_gt h1 (by dsimp [h1]; omega) (by dsimp [h1]; omega)
      have hok := hall h hi; rw [hzh] at hok
      cases hzh1 : z h1 with
      | inl _ => rw [hzh1] at hkl1; simp at hkl1
      | inr c1 =>
        cases c1 with
        | klGt p2 f2 u2 =>
          rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1] at hok
          have hcond : p2 = pL_ ∧ f = false := by
            cases pL_ <;> cases p2 <;> cases f <;> simp [zipAllowed] at hok ⊢
          rcases hcond with ⟨hp2, hf⟩; subst p2; subst f
          refine ⟨h, hi, Sum.inr (.klLt pL_ false oL u), Sum.inr (.hlToL pL_ f2 false u2 cc), ?_, ?_⟩
          · rw [hzh, show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z h hi (Sum.inr (.klLt pL_ false oL u)) (Sum.inr (.hlToL pL_ f2 false u2 cc))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos h hi _ _ (by omega)
                (by intro _ _; rw [hzh]; rfl)
                (by intro _ _; rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; rfl)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR h hi _ _ (by omega)
                (by intro hgt _; omega) (by intro hgt _; omega)
            have hne_w1 : wpos ≠ h := fun e => hne_w (congr_arg Fin.val e.symm)
            have hne_w2 : wpos ≠ ⟨h.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
            have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' h1 (by dsimp [h1]; omega)
              (by dsimp [h1]; omega) (by change zipDir (z' ⟨h.val + 1, hi⟩) = _; simp [z'])
              (huniq_after h hi _ _ a b h1 le_rfl le_rfl (Or.inl rfl) (Or.inr ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' h1 = Sum.inr (.hlToL pL_ f2 false u2 cc) := setTwoSym_second _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [↓reduceIte]
            refine ⟨by dsimp [h1]; omega, by omega, by omega, by intro e; omega,
              by intro _ _; simp, by intro hgt _; omega,
              by intro _ _; rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; simp,
              by intro hgt _; omega⟩
        | _ => rw [hzh1] at hkl1 hdir1; simp at hkl1 hdir1
  | hlEnd pL_ f oL u =>
    by_cases h_edge : h.val = wpos.val - a
    · -- Case 7b (`h = wpos - a`): `z (h - 1)` MUST be `pL` (`W_b0`), apply `R_end_start⁻¹` -> phase `2 → 1`!
      let i : Fin L := ⟨h.val - 1, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
      have hok := hall i hi; rw [hi1, hzh] at hok
      have hi_notKL : isKLSym (z i) = false := by
        have e : i = ⟨wpos.val - a - 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rwa [e]
      have ho := zipAllowed_notKL_isLOuterOk hi_notKL (y := .hlEnd pL_ f oL u) rfl hok
      cases hzi : z i with
      | inr ci =>
        rw [hzi] at ho; simp [ZipCtrl.isLOuterOk] at ho
      | inl w0 =>
        rw [hzi] at ho hok
        have hoL : oL = true := by simpa [ZipCtrl.isLOuterOk] using ho
        subst hoL
        have hcond : ∃ τ, pL_ = rightPar τ ∧
            (w0 = .rest τ ∨ w0 = .gt τ false ∨ ∃ bL c, w0 = .toR τ false bL c) := by
          cases w0 with
          | rest τ =>
            exact ⟨τ, by cases pL_ <;> cases τ <;> simp [zipAllowed, ZipCtrl.isLOuterOk, rightPar] at hok ⊢, Or.inl rfl⟩
          | gt τ hr =>
            cases hr
            · exact ⟨τ, by cases pL_ <;> cases τ <;> simp [zipAllowed, ZipCtrl.isLOuterOk, rightPar] at hok ⊢, Or.inr (Or.inl rfl)⟩
            · simp [zipAllowed] at hok
          | toR τ hr bL c =>
            cases hr
            · exact ⟨τ, by cases pL_ <;> cases τ <;> simp [zipAllowed, ZipCtrl.isLOuterOk, rightPar] at hok ⊢, Or.inr (Or.inr ⟨bL, c, rfl⟩)⟩
            · simp [zipAllowed] at hok
          | lt _ | toL _ _ | endW _ => simp [zipAllowed] at hok
        rcases hcond with ⟨τ, hpL_, hw0⟩; subst pL_
        have hi_pL : i = pL := by
          by_contra hne
          have hne' : i.val ≠ pL.val := fun e => hne (Fin.ext e)
          have := hbodyL i (by dsimp [i] at hne' ⊢; omega) (by dsimp [i]; omega)
          rw [hzi] at this; simp at this
        refine ⟨i, hi, Sum.inl w0, Sum.inr (.hlToL (rightPar τ) f true u false), ?_, ?_⟩
        · rw [hzi, hi1, hzh]
          rcases hw0 with hw0 | hw0 | ⟨bL, c, hw0⟩ <;> (rw [hw0]; simp [zipBwd])
        · dsimp only
          let z' := setTwoSym z i hi (Sum.inl w0) (Sum.inr (.hlToL (rightPar τ) f true u false))
          have ha' : countKL z' pL.val wpos.val = a := by
            rw [← ha_eq]
            exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
              (by intro hgt _; rw [hi_pL] at hgt; omega) (by intro _ _; rw [hi1, hzh]; rfl)
          have hb' : countKR z' wpos.val pR.val = b := by
            rw [← hb_eq]
            exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
              (by intro hgt _; dsimp [i] at hgt; omega) (by intro hgt _; dsimp [i] at hgt; omega)
          have hne_w1 : wpos ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
          have hne_w2 : wpos ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
          have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
          have huniq' : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b →
              zipDir (z' j) = some .head → j = h := by
            intro j hj1 hj2 hdj
            have hj_ne_i : j ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            by_cases hj_h : j = ⟨i.val + 1, hi⟩
            · exact hj_h.trans hi1
            · dsimp only [z'] at hdj; rw [setTwoSym_other _ _ _ _ _ hj_ne_i hj_h] at hdj
              exact huniq j hj1 hj2 hdj
          have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' h hh_lo hh_hi
            (by rw [← hi1]; simp [z']) huniq'
          have hz'_head : z' h = Sum.inr (.hlToL (rightPar τ) f true u false) := by rw [← hi1]; exact setTwoSym_second _ _ _ _ _
          rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h21, ↓reduceIte]
          refine ⟨wallPot_lt_of_slot_lt (by omega) (by have := pR.isLt; omega),
            by rw [hi_pL], by dsimp [i]; omega,
            by intro _; exact hzi.symm,
            by intro hlt _; rw [hi_pL] at hlt; omega, by intro hgt _; rw [hi_pL] at hgt; omega,
            by intro _ _; rw [hi1, hzh]; simp, by intro hgt _; dsimp [i] at hgt; omega⟩
    · -- Case 7a (`h > wpos - a`): `z (h - 1)` is `klLt`, apply `R_end_stepL⁻¹` at `(h - 1, h)`!
      let i : Fin L := ⟨h.val - 1, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
      have hkl_i := hKL_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hok := hall i hi; rw [hi1, hzh] at hok
      cases hzi : z i with
      | inl _ => rw [hzi] at hkl_i; simp at hkl_i
      | inr ci =>
        cases ci with
        | klLt p1 f1 o1 u1 =>
          rw [hzi] at hok
          have hcond : p1 = pL_ ∧ f1 = false ∧ oL = false := by
            cases p1 <;> cases pL_ <;> cases f1 <;> cases oL <;> simp [zipAllowed] at hok ⊢
          rcases hcond with ⟨hp1, hf1, hoL⟩; subst pL_; subst f1; subst oL
          refine ⟨i, hi, Sum.inr (.hlEnd p1 false o1 u1), Sum.inr (.klGt p1 f u), ?_, ?_⟩
          · rw [hzi, hi1, hzh]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z i hi (Sum.inr (.hlEnd p1 false o1 u1)) (Sum.inr (.klGt p1 f u))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
                (by intro _ _; rw [hzi]; rfl) (by intro _ _; rw [hi1, hzh]; rfl)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
                (by intro hgt _; dsimp [i] at hgt; omega) (by intro hgt _; dsimp [i] at hgt; omega)
            have hne_w1 : wpos ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hne_w2 : wpos ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
              (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a b i le_rfl le_rfl
                (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' i = Sum.inr (.hlEnd p1 false o1 u1) := setTwoSym_first _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h21, ↓reduceIte]
            refine ⟨by dsimp [i]; omega, by dsimp [i]; omega, by dsimp [i]; omega,
              by intro e; dsimp [i] at e; omega,
              by intro _ _; rw [hzi]; simp, by intro hgt _; dsimp [i] at hgt; omega,
              by intro _ _; rw [hi1, hzh]; simp, by intro hgt _; dsimp [i] at hgt; omega⟩
        | _ => rw [hzi] at hkl_i hdir_i; simp at hkl_i hdir_i
  | _ => simp at hcH

private lemma activeWall_bwd_step_hr {L : ℕ} {z : Fin L → ZipSym}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR h : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWall (z wpos) = false)
    (a b : ℕ) (ha_eq : countKL z pL.val wpos.val = a) (hb_eq : countKR z wpos.val pR.val = b)
    (ha_le : a ≤ wpos.val - pL.val - 1) (hb_le : b ≤ pR.val - wpos.val - 1)
    (hb_all : ∀ r (hr : r < b), isKRSym (z ⟨wpos.val + 1 + r, by have := pR.isLt; omega⟩) = true)
    (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_lt : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < h.val → zipDir (z j) = some .lt)
    (hh_gt : ∀ j : Fin L, h.val < j.val → j.val ≤ wpos.val + b → zipDir (z j) = some .gt)
    (hKL_at : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < wpos.val → isKLSym (z j) = true)
    (hKR_at : ∀ j : Fin L, wpos.val < j.val → j.val ≤ wpos.val + b → isKRSym (z j) = true)
    (hright_notKR : isKRSym (z ⟨wpos.val + b + 1, by have := pR.isLt; omega⟩) = false)
    (hpot_z : wallPot z pL wpos pR =
      ((a + b) * 3 + headPhase (z h)) * (L + 2) +
        (if headPhase (z h) = 1 then (wpos.val + b) - h.val else h.val - (wpos.val - a)) + 1)
    (huniq_after : ∀ (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym) (a' b' : ℕ) (h' : Fin L),
      a' ≤ a → b' ≤ b →
      (h = i ∨ h = ⟨i.val + 1, hi⟩) →
      ((h' = i ∧ zipDir c = some .head ∧ zipDir d ≠ some .head) ∨
       (h' = ⟨i.val + 1, hi⟩ ∧ zipDir d = some .head ∧ zipDir c ≠ some .head)) →
      ∀ j : Fin L, wpos.val - a' ≤ j.val → j.val ≤ wpos.val + b' →
        zipDir (setTwoSym z i hi c d j) = some .head → j = h')
    (cH : ZipCtrl) (hzh : z h = Sum.inr cH)
    (hcH : cH.isKR = true ∧ zipDir (Sum.inr cH) = some .head) :
    BwdStepPost z pL wpos pR := by
  have hwL := wpos.isLt
  have hpRL := pR.isLt
  have hhL := h.isLt
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have hne_w : h.val ≠ wpos.val := by
    intro e; have : h = wpos := Fin.ext e; subst this; rw [hzh] at hw_wall; simp at hw_wall
  have hh_gt_w : wpos.val < h.val := by
    by_contra hle
    have hkl := hKL_at h hh_lo (by omega); rw [hzh] at hkl
    cases cH <;> simp at hcH hkl
  cases cH with
  | hrToR pR_ oR v cin bL c =>
    by_cases h_adj : h.val = wpos.val + 1
    · -- Case 3a (`h = wpos + 1`): `z wpos` is `W_lt`, apply `R_W_enterR_old⁻¹` at `(wpos, wpos + 1)`!
      have hi : wpos.val + 1 < L := by omega
      have hi1 : (⟨wpos.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
      have hdir_w := hh_lt wpos (by omega) (by omega)
      have hok := hall wpos hi; rw [hi1, hzh] at hok
      cases hzw : z wpos with
      | inr _ => rw [hzw] at hw_wall; simp at hw_wall
      | inl wW =>
        cases wW with
        | lt τ =>
          rw [hzw] at hok
          have hpar : pR_ = rightPar τ := by
            cases pR_ <;> cases τ <;> simp [zipAllowed, rightPar] at hok ⊢
          subst pR_
          refine ⟨wpos, hi, Sum.inl (.toR τ true bL c), Sum.inr (.krGt (rightPar τ) oR v cin), ?_, ?_⟩
          · rw [hzw, hi1, hzh]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z wpos hi (Sum.inl (.toR τ true bL c)) (Sum.inr (.krGt (rightPar τ) oR v cin))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos wpos hi _ _ (by omega)
                (by intro _ hlt; omega) (by intro _ hlt; omega)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR wpos hi _ _ (by omega)
                (by intro hgt _; omega) (by intro _ _; rw [hi1, hzh]; rfl)
            have hact' : isRestWall (z' wpos) = false := by simp [z']
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' wpos (by omega)
              (by omega) (by simp [z']) (huniq_after wpos hi _ _ a b wpos le_rfl le_rfl
                (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' wpos = Sum.inl (.toR τ true bL c) := setTwoSym_first _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, by intro e; omega,
              by intro _ hlt; omega, by intro hgt _; omega,
              by intro _ hlt; omega, by intro _ _; rw [hi1, hzh]; simp⟩
        | _ => rw [hzw] at hdir_w; simp at hdir_w
    · -- Case 3b (`h > wpos + 1`): `z (h - 1)` is `krLt`, apply `R_R_stepR⁻¹` at `(h - 1, h)`!
      let i : Fin L := ⟨h.val - 1, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
      have hkr_i := hKR_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hok := hall i hi; rw [hi1, hzh] at hok
      cases hzi : z i with
      | inl _ => rw [hzi] at hkr_i; simp at hkr_i
      | inr ci =>
        cases ci with
        | krLt p1 v1 cin1 =>
          rw [hzi] at hok
          have hpar : p1 = pR_ := by cases p1 <;> cases pR_ <;> simp [zipAllowed] at hok ⊢
          subst pR_
          refine ⟨i, hi, Sum.inr (.hrToR p1 false v1 cin1 bL c), Sum.inr (.krGt p1 oR v cin), ?_, ?_⟩
          · rw [hzi, hi1, hzh]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z i hi (Sum.inr (.hrToR p1 false v1 cin1 bL c)) (Sum.inr (.krGt p1 oR v cin))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
                (by intro _ hlt; dsimp [i] at hlt; omega) (by intro _ hlt; dsimp [i] at hlt; omega)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
                (by intro _ _; rw [hzi]; rfl) (by intro _ _; rw [hi1, hzh]; rfl)
            have hne_w1 : wpos ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hne_w2 : wpos ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
              (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a b i le_rfl le_rfl
                (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' i = Sum.inr (.hrToR p1 false v1 cin1 bL c) := setTwoSym_first _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
            refine ⟨by dsimp [i]; omega, by dsimp [i]; omega, by dsimp [i]; omega,
              by intro e; dsimp [i] at e; omega,
              by intro _ hlt; dsimp [i] at hlt; omega, by intro _ _; rw [hzi]; simp,
              by intro _ hlt; dsimp [i] at hlt; omega, by intro _ _; rw [hi1, hzh]; simp⟩
        | _ => rw [hzi] at hkr_i hdir_i; simp at hkr_i hdir_i
  | hrToL pR_ oR v cin cc =>
    by_cases h_edge : h.val = wpos.val + b
    · -- Outer right edge (`h = wpos + b`): `oR = true` and `cc = (!v && cin)`!
      have hokR := hall h (by omega)
      have e_r : (⟨h.val + 1, by omega⟩ : Fin L) = ⟨wpos.val + b + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hzh, e_r] at hokR
      have ho := zipAllowed_kr_isROuterOk (x := .hrToL pR_ oR v cin cc) rfl hright_notKR hokR
      have houter : oR = true ∧ cc = (!v && cin) := by
        cases oR <;> simp [ZipCtrl.isROuterOk] at ho ⊢
        exact ho
      rcases houter with ⟨hoR, hcc⟩; subst oR; subst cc
      by_cases hb_eq1 : b = 1
      · -- Case 6b (`b = 1`, `h = wpos + 1`): `R_W_enterR_new⁻¹` at `(wpos, wpos + 1)` -> `b' = 0`!
        have hi : wpos.val + 1 < L := by omega
        have hi1 : (⟨wpos.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
        have hdir_w := hh_lt wpos (by omega) (by omega)
        have hokL := hall wpos hi; rw [hi1, hzh] at hokL
        cases hzw : z wpos with
        | inr _ => rw [hzw] at hw_wall; simp at hw_wall
        | inl wW =>
          cases wW with
          | lt τ =>
            rw [hzw] at hokL
            have hpar : pR_ = rightPar τ := by
              cases pR_ <;> cases τ <;> simp [zipAllowed, rightPar] at hokL ⊢
            subst pR_
            refine ⟨wpos, hi, Sum.inl (.toR τ false (xor v cin) cin), Sum.inr (.uCell (rightPar τ) v), ?_, ?_⟩
            · rw [hzw, hi1, hzh]; simp [zipBwd]
            · dsimp only
              let z' := setTwoSym z wpos hi (Sum.inl (.toR τ false (xor v cin) cin)) (Sum.inr (.uCell (rightPar τ) v))
              have ha' : countKL z' pL.val wpos.val = a := by
                rw [← ha_eq]
                exact countKL_setTwoSym_eq z pL wpos wpos hi _ _ (by omega)
                  (by intro _ hlt; omega) (by intro _ hlt; omega)
              have hb' : countKR z' wpos.val pR.val = 0 := by
                rw [countKR_eq_iff z' pR.isLt (by omega)]
                exact ⟨Nat.zero_le _, fun r hr => by omega, fun _ => by simp [z']⟩
              have hact' : isRestWall (z' wpos) = false := by simp [z']
              have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' wpos (by omega)
                (by omega) (by simp [z']) (huniq_after wpos hi _ _ a 0 wpos le_rfl (Nat.zero_le _)
                  (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
              have hz'_head : z' wpos = Sum.inl (.toR τ false (xor v cin) cin) := setTwoSym_first _ _ _ _ _
              rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
              refine ⟨wallPot_lt_of_slot_lt (by omega) (by have := wpos.isLt; omega),
                by omega, by omega, by intro e; omega,
                by intro _ hlt; omega, by intro hgt _; omega,
                by intro _ hlt; omega, by intro _ _; rw [hi1, hzh]; simp⟩
          | _ => rw [hzw] at hdir_w; simp at hdir_w
      · -- Case 6c (`b ≥ 2`, `h > wpos + 1`): `R_R_bounce⁻¹` at `(h - 1, h)` -> `b' = b - 1`!
        let i : Fin L := ⟨h.val - 1, by omega⟩
        have hi : i.val + 1 < L := by dsimp [i]; omega
        have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
        have hkr_i := hKR_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
        have hokL := hall i hi; rw [hi1, hzh] at hokL
        cases hzi : z i with
        | inl _ => rw [hzi] at hkr_i; simp at hkr_i
        | inr ci =>
          cases ci with
          | krLt p1 v1 cin1 =>
            rw [hzi] at hokL
            have hpar : p1 = pR_ := by cases p1 <;> cases pR_ <;> simp [zipAllowed] at hokL ⊢
            subst pR_
            refine ⟨i, hi, Sum.inr (.hrToR p1 true v1 cin1 (xor v cin) cin), Sum.inr (.uCell p1 v), ?_, ?_⟩
            · rw [hzi, hi1, hzh]; simp [zipBwd]
            · dsimp only
              let z' := setTwoSym z i hi (Sum.inr (.hrToR p1 true v1 cin1 (xor v cin) cin)) (Sum.inr (.uCell p1 v))
              have ha' : countKL z' pL.val wpos.val = a := by
                rw [← ha_eq]
                exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
                  (by intro _ hlt; dsimp [i] at hlt; omega) (by intro _ hlt; dsimp [i] at hlt; omega)
              have hb' : countKR z' wpos.val pR.val = b - 1 := by
                rw [countKR_eq_iff z' pR.isLt (by omega)]
                refine ⟨by omega, fun r hr' => ?_, fun _ => ?_⟩
                · by_cases hr_e : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) = i
                  · rw [hr_e]; simp [z']
                  · have hne2 : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
                      intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
                    dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hr_e hne2]; exact hb_all r (by omega)
                · have e : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
                    Fin.ext (by dsimp [i]; omega)
                  rw [e]; simp [z']
              have hne_w1 : wpos ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
              have hne_w2 : wpos ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
              have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
              have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
                (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a (b - 1) i le_rfl (by omega)
                  (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
              have hz'_head : z' i = Sum.inr (.hrToR p1 true v1 cin1 (xor v cin) cin) := setTwoSym_first _ _ _ _ _
              rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h01, ↓reduceIte]
              refine ⟨wallPot_lt_of_slot_lt (by omega) (by have := i.isLt; omega),
                by dsimp [i]; omega, by dsimp [i]; omega,
                by intro e; dsimp [i] at e; omega,
                by intro _ hlt; dsimp [i] at hlt; omega, by intro _ _; rw [hzi]; simp,
                by intro _ hlt; dsimp [i] at hlt; omega, by intro _ _; rw [hi1, hzh]; simp⟩
          | _ => rw [hzi] at hkr_i hdir_i; simp at hkr_i hdir_i
    · -- Case 6a (`h < wpos + b`): `z (h + 1)` is `krGt`, apply `R_R_stepL⁻¹` at `(h, h + 1)`!
      have hi : h.val + 1 < L := by omega
      let h1 : Fin L := ⟨h.val + 1, hi⟩
      have hkr1 := hKR_at h1 (by dsimp [h1]; omega) (by dsimp [h1]; omega)
      have hdir1 := hh_gt h1 (by dsimp [h1]; omega) (by dsimp [h1]; omega)
      have hok := hall h hi; rw [hzh] at hok
      cases hzh1 : z h1 with
      | inl _ => rw [hzh1] at hkr1; simp at hkr1
      | inr c1 =>
        cases c1 with
        | krGt p2 o2 v2 cin2 =>
          rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1] at hok
          have hcond : p2 = pR_ ∧ oR = false := by
            cases pR_ <;> cases p2 <;> cases oR <;> simp [zipAllowed, ZipCtrl.isLOuterOk] at hok ⊢
          rcases hcond with ⟨hp2, hoR⟩; subst p2; subst oR
          refine ⟨h, hi, Sum.inr (.krLt pR_ v cin), Sum.inr (.hrToL pR_ o2 v2 cin2 cc), ?_, ?_⟩
          · rw [hzh, show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z h hi (Sum.inr (.krLt pR_ v cin)) (Sum.inr (.hrToL pR_ o2 v2 cin2 cc))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos h hi _ _ (by omega)
                (by intro _ hlt; omega) (by intro _ hlt; omega)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR h hi _ _ (by omega)
                (by intro _ _; rw [hzh]; rfl)
                (by intro _ _; rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; rfl)
            have hne_w1 : wpos ≠ h := fun e => hne_w (congr_arg Fin.val e.symm)
            have hne_w2 : wpos ≠ ⟨h.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
            have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' h1 (by dsimp [h1]; omega)
              (by dsimp [h1]; omega) (by change zipDir (z' ⟨h.val + 1, hi⟩) = _; simp [z'])
              (huniq_after h hi _ _ a b h1 le_rfl le_rfl (Or.inl rfl) (Or.inr ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' h1 = Sum.inr (.hrToL pR_ o2 v2 cin2 cc) := setTwoSym_second _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [↓reduceIte]
            refine ⟨by dsimp [h1]; omega, by omega, by omega, by intro e; omega,
              by intro _ hlt; omega, by intro _ _; simp,
              by intro _ hlt; omega, by intro _ _; rw [show (⟨h.val + 1, hi⟩ : Fin L) = h1 from rfl, hzh1]; simp⟩
        | _ => rw [hzh1] at hkr1 hdir1; simp at hkr1 hdir1
  | hrEnd pR_ oR v cin =>
    by_cases h_adj : h.val = wpos.val + 1
    · -- Case 9a (`h = wpos + 1`): `z wpos` is `W_lt`, apply `R_end_exitW⁻¹` at `(wpos, wpos + 1)`!
      have hi : wpos.val + 1 < L := by omega
      have hi1 : (⟨wpos.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
      have hdir_w := hh_lt wpos (by omega) (by omega)
      have hok := hall wpos hi; rw [hi1, hzh] at hok
      cases hzw : z wpos with
      | inr _ => rw [hzw] at hw_wall; simp at hw_wall
      | inl wW =>
        cases wW with
        | lt τ =>
          rw [hzw] at hok
          have hpar : pR_ = rightPar τ := by
            cases pR_ <;> cases τ <;> simp [zipAllowed, rightPar] at hok ⊢
          subst pR_
          refine ⟨wpos, hi, Sum.inl (.endW τ), Sum.inr (.krGt (rightPar τ) oR v cin), ?_, ?_⟩
          · rw [hzw, hi1, hzh]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z wpos hi (Sum.inl (.endW τ)) (Sum.inr (.krGt (rightPar τ) oR v cin))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos wpos hi _ _ (by omega)
                (by intro _ hlt; omega) (by intro _ hlt; omega)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR wpos hi _ _ (by omega)
                (by intro hgt _; omega) (by intro _ _; rw [hi1, hzh]; rfl)
            have hact' : isRestWall (z' wpos) = false := by simp [z']
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' wpos (by omega)
              (by omega) (by simp [z']) (huniq_after wpos hi _ _ a b wpos le_rfl le_rfl
                (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' wpos = Sum.inl (.endW τ) := setTwoSym_first _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h21, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, by intro e; omega,
              by intro _ hlt; omega, by intro hgt _; omega,
              by intro _ hlt; omega, by intro _ _; rw [hi1, hzh]; simp⟩
        | _ => rw [hzw] at hdir_w; simp at hdir_w
    · -- Case 9b (`h > wpos + 1`): `z (h - 1)` is `krLt`, apply `R_end_stepR⁻¹` at `(h - 1, h)`!
      let i : Fin L := ⟨h.val - 1, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
      have hkr_i := hKR_at i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hdir_i := hh_lt i (by dsimp [i]; omega) (by dsimp [i]; omega)
      have hok := hall i hi; rw [hi1, hzh] at hok
      cases hzi : z i with
      | inl _ => rw [hzi] at hkr_i; simp at hkr_i
      | inr ci =>
        cases ci with
        | krLt p1 v1 cin1 =>
          rw [hzi] at hok
          have hpar : p1 = pR_ := by cases p1 <;> cases pR_ <;> simp [zipAllowed] at hok ⊢
          subst pR_
          refine ⟨i, hi, Sum.inr (.hrEnd p1 false v1 cin1), Sum.inr (.krGt p1 oR v cin), ?_, ?_⟩
          · rw [hzi, hi1, hzh]; simp [zipBwd]
          · dsimp only
            let z' := setTwoSym z i hi (Sum.inr (.hrEnd p1 false v1 cin1)) (Sum.inr (.krGt p1 oR v cin))
            have ha' : countKL z' pL.val wpos.val = a := by
              rw [← ha_eq]
              exact countKL_setTwoSym_eq z pL wpos i hi _ _ (by omega)
                (by intro _ hlt; dsimp [i] at hlt; omega) (by intro _ hlt; dsimp [i] at hlt; omega)
            have hb' : countKR z' wpos.val pR.val = b := by
              rw [← hb_eq]
              exact countKR_setTwoSym_eq z wpos pR i hi _ _ (by omega)
                (by intro _ _; rw [hzi]; rfl) (by intro _ _; rw [hi1, hzh]; rfl)
            have hne_w1 : wpos ≠ i := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hne_w2 : wpos ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp [i] at this; omega
            have hact' : isRestWall (z' wpos) = false := by dsimp only [z']; rw [setTwoSym_other _ _ _ _ _ hne_w1 hne_w2]; exact hact
            have hpot' := wallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' i (by dsimp [i]; omega)
              (by dsimp [i]; omega) (by simp [z']) (huniq_after i hi _ _ a b i le_rfl le_rfl
                (Or.inr hi1.symm) (Or.inl ⟨rfl, rfl, by simp⟩))
            have hz'_head : z' i = Sum.inr (.hrEnd p1 false v1 cin1) := setTwoSym_first _ _ _ _ _
            rw [hpot', hpot_z, hzh, hz'_head]; dsimp only [headPhase]; simp only [h21, ↓reduceIte]
            refine ⟨by dsimp [i]; omega, by dsimp [i]; omega, by dsimp [i]; omega,
              by intro e; dsimp [i] at e; omega,
              by intro _ hlt; dsimp [i] at hlt; omega, by intro _ _; rw [hzi]; simp,
              by intro _ hlt; dsimp [i] at hlt; omega, by intro _ _; rw [hi1, hzh]; simp⟩
        | _ => rw [hzi] at hkr_i hdir_i; simp at hkr_i hdir_i
  | _ => simp at hcH

/-- Deterministic single-wall backward collapse step: for ANY active interior wall `wpos`, there is
    a `zipBwd` transition on a single bond `(i, i + 1) ⊆ [pL, pR - 1]` that strictly decreases
    `wallPot z pL wpos pR` while preserving `wallPot` of every disjoint/flanking interior wall! -/
theorem activeWall_bwd_step {L : ℕ} {z : Fin L → ZipSym}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWall (z wpos) = false)
    (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false) :
    ∃ (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym),
      zipBwd (z i, z ⟨i.val + 1, hi⟩) = some (c, d) ∧
      let z' := setTwoSym z i hi c d
      wallPot z' pL wpos pR < wallPot z pL wpos pR ∧
      pL.val ≤ i.val ∧ i.val + 1 < pR.val ∧
      (i.val = pL.val → c = z i) ∧
      (pL.val < i.val → i.val < wpos.val → isKRSym (z i) = false ∧ isKRSym c = false) ∧
      (wpos.val < i.val → i.val < pR.val → isKLSym (z i) = false ∧ isKLSym c = false) ∧
      (pL.val < i.val + 1 → i.val + 1 < wpos.val → isKRSym (z ⟨i.val + 1, hi⟩) = false ∧ isKRSym d = false) ∧
      (wpos.val < i.val + 1 → i.val + 1 < pR.val → isKLSym (z ⟨i.val + 1, hi⟩) = false ∧ isKLSym d = false) := by
  have hwL := wpos.isLt
  have hpRL := pR.isLt
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countKL_spec z (pL := pL.val) wpos.isLt (by omega)
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countKR_spec z (wpos := wpos.val) pR.isLt (by omega)
  obtain ⟨ha1, h, hh_lo, hh_hi, hh_dir, hh_lt, hh_gt⟩ :=
    activeWall_unique_head hall pL wpos pR hpL hpR hw_wall hact hpL_wall hpR_wall hbodyL hbodyR
  set a := countKL z pL.val wpos.val
  set b := countKR z wpos.val pR.val
  have huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b →
      zipDir (z j) = some .head → j = h := by
    intro j hj1 hj2 hdj
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
    · have := hh_lt j hj1 hlt; rw [this] at hdj; cases hdj
    · have := hh_gt j hgt hj2; rw [this] at hdj; cases hdj
  have hpot_z : wallPot z pL wpos pR =
      ((a + b) * 3 + headPhase (z h)) * (L + 2) +
        (if headPhase (z h) = 1 then (wpos.val + b) - h.val else h.val - (wpos.val - a)) + 1 :=
    wallPot_eq_of_unique_head z pL wpos pR hact rfl rfl h hh_lo hh_hi hh_dir huniq
  have hKL_at : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val < wpos.val → isKLSym (z j) = true := by
    intro j hj1 hj2
    have h1 := ha_all (wpos.val - j.val) (by omega) (by omega)
    have e : (⟨wpos.val - (wpos.val - j.val), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    rwa [e] at h1
  have hKR_at : ∀ j : Fin L, wpos.val < j.val → j.val ≤ wpos.val + b → isKRSym (z j) = true := by
    intro j hj1 hj2
    have h1 := hb_all (j.val - wpos.val - 1) (by omega)
    have e : (⟨wpos.val + 1 + (j.val - wpos.val - 1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    rwa [e] at h1
  have hleft_notKL : isKLSym (z ⟨wpos.val - a - 1, by omega⟩) = false := by
    by_cases hfull : a = wpos.val - pL.val - 1
    · have e : (⟨wpos.val - a - 1, by omega⟩ : Fin L) = pL := Fin.ext (by dsimp; omega)
      rw [e]; cases hz : z pL
      · rfl
      · rw [hz] at hpL_wall; simp at hpL_wall
    · have h1 := ha_stop (by omega)
      have e : (⟨wpos.val - a - 1, by omega⟩ : Fin L) = ⟨wpos.val - (a + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [e]
  have hright_notKR : isKRSym (z ⟨wpos.val + b + 1, by omega⟩) = false := by
    by_cases hfull : b = pR.val - wpos.val - 1
    · have e : (⟨wpos.val + b + 1, by omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
      rw [e]; cases hz : z pR
      · rfl
      · rw [hz] at hpR_wall; simp at hpR_wall
    · have h1 := hb_stop (by omega)
      have e : (⟨wpos.val + b + 1, by omega⟩ : Fin L) = ⟨wpos.val + 1 + b, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [e]
  have huniq_after : ∀ (i : Fin L) (hi : i.val + 1 < L) (c d : ZipSym) (a' b' : ℕ) (h' : Fin L),
      a' ≤ a → b' ≤ b →
      (h = i ∨ h = ⟨i.val + 1, hi⟩) →
      ((h' = i ∧ zipDir c = some .head ∧ zipDir d ≠ some .head) ∨
       (h' = ⟨i.val + 1, hi⟩ ∧ zipDir d = some .head ∧ zipDir c ≠ some .head)) →
      ∀ j : Fin L, wpos.val - a' ≤ j.val → j.val ≤ wpos.val + b' →
        zipDir (setTwoSym z i hi c d j) = some .head → j = h' := by
    intro i hi c d a' b' h' ha' hb' hhi hh' j hj1 hj2 hdj
    by_cases hj_i : j = i
    · subst hj_i; rw [setTwoSym_first] at hdj
      rcases hh' with ⟨rfl, _, _⟩ | ⟨_, _, hnc⟩
      · rfl
      · exact absurd hdj hnc
    · by_cases hj_i1 : j = ⟨i.val + 1, hi⟩
      · subst hj_i1; rw [setTwoSym_second] at hdj
        rcases hh' with ⟨_, _, hnd⟩ | ⟨rfl, _, _⟩
        · exact absurd hdj hnd
        · rfl
      · rw [setTwoSym_other z i hi c d hj_i hj_i1] at hdj
        have hjh := huniq j (by omega) (by omega) hdj
        rcases hhi with rfl | rfl
        · exact absurd hjh hj_i
        · exact absurd hjh hj_i1
  cases hzh : z h with
  | inl wH =>
    exact activeWall_bwd_step_wall hall pL wpos pR h hpL hpR hbodyL hbodyR a b rfl rfl
      ha_le hb_le ha1 hb_stop hh_lo hh_hi hh_dir hh_lt hKL_at hpot_z huniq_after wH hzh
  | inr cH =>
    cases hkl : cH.isKL
    · cases hkr : cH.isKR
      · rw [hzh] at hh_dir; cases cH <;> simp at hkl hkr hh_dir
      · exact activeWall_bwd_step_hr hall pL wpos pR h hpL hpR hw_wall hact a b rfl rfl
          ha_le hb_le hb_all hh_lo hh_hi hh_lt hh_gt hKL_at hKR_at hright_notKR hpot_z huniq_after
          cH hzh ⟨hkr, by rwa [← hzh]⟩
    · exact activeWall_bwd_step_hl hall pL wpos pR h hpL hpR hw_wall hact hbodyL a b rfl rfl
        ha_le hb_le ha_all ha1 hh_lo hh_hi hh_lt hh_gt huniq hKL_at hKR_at hleft_notKL hpot_z
        huniq_after cH hzh ⟨hkl, by rwa [← hzh]⟩


/-! #### Part 4C: Multi-Wall Collapse to Pure-`U` Interior Segments & Forward Zipper Verification -/

private lemma zipAllowed_kl_nonKL_false {x y : ZipSym} (hx : isKLSym x = true)
    (hy : isKLSym y = false) (hyw : y.isLeft = false ∨ isRestWall y = true) :
    zipAllowed x y = false := by
  cases x with
  | inl _ => simp at hx
  | inr cx =>
    cases cx with
    | klLt _ f _ _ | klGt _ f _ | hlToL _ f _ _ _ | hlToR _ f _ _ _ _ | hlEnd _ f _ _ =>
      cases f <;> cases y with
      | inl wy =>
        rcases hyw with h | h
        · simp at h
        · cases wy with
          | rest _ => simp [zipAllowed, ZipCtrl.isROuterOk]
          | _ => simp at h
      | inr cy => cases cy <;> simp at hy <;> simp [zipAllowed]
    | _ => simp at hx

private lemma zipAllowed_nonKR_kr_false {x y : ZipSym} (hx : isKRSym x = false)
    (hxw : x.isLeft = false ∨ isRestWall x = true) (hy : isKRSym y = true) :
    zipAllowed x y = false := by
  cases y with
  | inl _ => simp at hy
  | inr cy =>
    cases cy with
    | krLt _ _ _ | krGt _ _ _ _ | hrToR _ _ _ _ _ _ | hrToL _ _ _ _ _ | hrEnd _ _ _ _ =>
      cases x with
      | inl wx =>
        rcases hxw with h | h
        · simp at h
        · cases wx with
          | rest _ => simp [zipAllowed, ZipCtrl.isLOuterOk]
          | _ => simp at h
      | inr cx =>
        cases cx with
        | uCell _ _ => simp [zipAllowed, ZipCtrl.isLOuterOk]
        | klLt _ f _ _ | klGt _ f _ | hlToL _ f _ _ _ | hlToR _ f _ _ _ _ | hlEnd _ f _ _ =>
          cases f <;> simp [zipAllowed]
        | _ => simp at hx
    | _ => simp at hy

/-- If two walls `pL < pR` are both `W_rest` and all sites strictly between them are body cells,
    then every site strictly between `pL` and `pR` is a `uCell` with uniform parity
    `rightPar τL = leftPar τR`. -/
lemma segment_pure_u_of_rest_walls {L : ℕ} {z : Fin L → ZipSym}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → zipAllowed (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL pR : Fin L) (hgap : pL.val + 2 ≤ pR.val) (τL τR : WallType)
    (hL : z pL = Sum.inl (.rest τL)) (hR : z pR = Sum.inl (.rest τR))
    (hbody : ∀ k : Fin L, pL.val < k.val → k.val < pR.val → (z k).isLeft = false) :
    rightPar τL = leftPar τR ∧
    ∀ k : Fin L, pL.val < k.val → k.val < pR.val →
      ∃ u : Bool, z k = Sum.inr (.uCell (rightPar τL) u) := by
  -- 1. No `KL` cell in `(pL, pR)` by reverse induction from `pR - 1`.
  have hpRL := pR.isLt
  have hnoKL : ∀ d (hd : d < pR.val - pL.val - 1), isKLSym (z ⟨pR.val - 1 - d, by omega⟩) = false := by
    intro d
    induction d with
    | zero =>
      intro hd
      cases hkl : isKLSym (z ⟨pR.val - 1 - 0, by omega⟩)
      · rfl
      · exfalso
        have hok := hall ⟨pR.val - 1, by omega⟩ (by dsimp; omega)
        have e : (⟨pR.val - 1 + 1, by omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
        rw [e, hR] at hok
        rw [zipAllowed_kl_nonKL_false (by simpa using hkl) rfl (Or.inr rfl)] at hok
        cases hok
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      cases hkl : isKLSym (z ⟨pR.val - 1 - (d + 1), by omega⟩)
      · rfl
      · exfalso
        have hok := hall ⟨pR.val - 1 - (d + 1), by omega⟩ (by dsimp; omega)
        have e : (⟨pR.val - 1 - (d + 1) + 1, by omega⟩ : Fin L) = ⟨pR.val - 1 - d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [e] at hok
        have hbd := hbody ⟨pR.val - 1 - d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [zipAllowed_kl_nonKL_false hkl hnext (Or.inl hbd)] at hok
        cases hok
  -- 2. No `KR` cell in `(pL, pR)` by forward induction from `pL + 1`.
  have hnoKR : ∀ r (hr : r < pR.val - pL.val - 1), isKRSym (z ⟨pL.val + 1 + r, by omega⟩) = false := by
    intro r
    induction r with
    | zero =>
      intro hr
      cases hkr : isKRSym (z ⟨pL.val + 1 + 0, by omega⟩)
      · rfl
      · exfalso
        have hok := hall pL (by omega)
        have e : (⟨pL.val + 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + 0, by omega⟩ := Fin.ext rfl
        rw [hL, e] at hok
        rw [zipAllowed_nonKR_kr_false rfl (Or.inr rfl) hkr] at hok
        cases hok
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      cases hkr : isKRSym (z ⟨pL.val + 1 + (r + 1), by omega⟩)
      · rfl
      · exfalso
        have hok := hall ⟨pL.val + 1 + r, by omega⟩ (by dsimp; omega)
        have e : (⟨pL.val + 1 + r + 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (r + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [e] at hok
        have hbd := hbody ⟨pL.val + 1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [zipAllowed_nonKR_kr_false hprev (Or.inl hbd) hkr] at hok
        cases hok
  -- 3. Every cell in `(pL, pR)` is `.uCell p u` for some `p, u`.
  have hallU : ∀ k : Fin L, pL.val < k.val → k.val < pR.val → ∃ p u : Bool, z k = Sum.inr (.uCell p u) := by
    intro k hk1 hk2
    have hbd := hbody k hk1 hk2
    have hkl : isKLSym (z k) = false := by
      have h1 := hnoKL (pR.val - 1 - k.val) (by omega)
      have e : (⟨pR.val - 1 - (pR.val - 1 - k.val), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
      rwa [e] at h1
    have hkr : isKRSym (z k) = false := by
      have h1 := hnoKR (k.val - pL.val - 1) (by omega)
      have e : (⟨pL.val + 1 + (k.val - pL.val - 1), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
      rwa [e] at h1
    cases hzk : z k with
    | inl _ => rw [hzk] at hbd; simp at hbd
    | inr c =>
      rw [hzk] at hkl hkr
      cases c <;> simp at hkl hkr
      exact ⟨_, _, rfl⟩
  -- 4. Parity propagates from `pL` across `(pL, pR)` to `pR`.
  have hpar_prop : ∀ r (hr : r < pR.val - pL.val - 1),
      ∃ u : Bool, z ⟨pL.val + 1 + r, by omega⟩ = Sum.inr (.uCell (rightPar τL) u) := by
    intro r
    induction r with
    | zero =>
      intro hr
      obtain ⟨p, u, hzu⟩ := hallU ⟨pL.val + 1 + 0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hok := hall pL (by omega)
      have e : (⟨pL.val + 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + 0, by omega⟩ := Fin.ext rfl
      rw [hL, e, hzu] at hok
      have hp : p = rightPar τL := by cases p <;> cases τL <;> simp [zipAllowed, rightPar] at hok ⊢
      subst p; exact ⟨u, hzu⟩
    | succ r ih =>
      intro hr
      obtain ⟨u0, hzu0⟩ := ih (by omega)
      obtain ⟨p, u, hzu⟩ := hallU ⟨pL.val + 1 + (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hok := hall ⟨pL.val + 1 + r, by omega⟩ (by dsimp; omega)
      have e : (⟨pL.val + 1 + r + 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (r + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hzu0, e, hzu] at hok
      have hp : p = rightPar τL := by cases p <;> cases τL <;> simp [zipAllowed, rightPar] at hok ⊢
      subst p; exact ⟨u, hzu⟩
  have hparR : rightPar τL = leftPar τR := by
    obtain ⟨u, hzu⟩ := hpar_prop (pR.val - pL.val - 2) (by omega)
    have hok := hall ⟨pR.val - 1, by omega⟩ (by dsimp; omega)
    have e1 : (⟨pL.val + 1 + (pR.val - pL.val - 2), by omega⟩ : Fin L) = ⟨pR.val - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have e2 : (⟨pR.val - 1 + 1, by omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
    rw [e1] at hzu; rw [hzu, e2, hR] at hok
    cases τL <;> cases τR <;> simp [zipAllowed, rightPar, leftPar] at hok ⊢
  refine ⟨hparR, fun k hk1 hk2 => ?_⟩
  obtain ⟨u, hzu⟩ := hpar_prop (k.val - pL.val - 1) (by omega)
  have e : (⟨pL.val + 1 + (k.val - pL.val - 1), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
  exact ⟨u, by rwa [e] at hzu⟩

/-- Carry sequence computed outward from a wall of type `τ` with left bits `lBit`. -/
def localCar (τ : WallType) (lBit : ℕ → Bool) : ℕ → Bool
  | 0 => c0Wall τ
  | j + 1 => lBit j && localCar τ lBit j

/-- Single-wall local zipper configuration inside `(pL, pR)` around wall `wpos`, leaving sites
    outside `[wpos - a, wpos + b]` equal to `z0`. -/
def localCfg {L : ℕ} (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (a b : ℕ) (phase : Fin 3) (hpos : ℕ) (x : Fin L) : ZipSym :=
  if wpos.val - a ≤ x.val ∧ x.val < wpos.val then
    let d := wpos.val - x.val
    let f := decide (d = 1)
    let o := decide (d = a)
    let u := lBit (d - 1)
    if x.val < hpos then Sum.inr (.klLt (leftPar τ) f o u)
    else if x.val = hpos then
      match phase.val with
      | 0 => Sum.inr (.hlToR (leftPar τ) f o u (lBit (a - 1)) (localCar τ lBit (a - 1)))
      | 1 => Sum.inr (.hlToL (leftPar τ) f o u (localCar τ lBit a))
      | _ => Sum.inr (.hlEnd (leftPar τ) f o u)
    else Sum.inr (.klGt (leftPar τ) f u)
  else if x = wpos then
    if wpos.val < hpos then Sum.inl (.lt τ)
    else if wpos.val = hpos then
      match phase.val with
      | 0 => Sum.inl (.toR τ (decide (0 < b)) (lBit (a - 1)) (localCar τ lBit (a - 1)))
      | 1 => Sum.inl (.toL τ (localCar τ lBit a))
      | _ => Sum.inl (.endW τ)
    else
      match phase.val with
      | 0 => Sum.inl (.gt τ (decide (0 < b)))
      | _ => Sum.inl (.gt τ true)
  else if wpos.val < x.val ∧ x.val ≤ wpos.val + b then
    let r := x.val - wpos.val - 1
    let o := decide (r + 1 = b)
    let v := rBit r
    let cin := localCar τ lBit r
    if x.val < hpos then Sum.inr (.krLt (rightPar τ) v cin)
    else if x.val = hpos then
      match phase.val with
      | 0 => Sum.inr (.hrToR (rightPar τ) o v cin (lBit (a - 1)) (localCar τ lBit (a - 1)))
      | 1 => Sum.inr (.hrToL (rightPar τ) o v cin (localCar τ lBit a))
      | _ => Sum.inr (.hrEnd (rightPar τ) o v cin)
    else Sum.inr (.krGt (rightPar τ) o v cin)
  else z0 x

private lemma localCfg_left {L : ℕ} (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (a b : ℕ) (phase : Fin 3) (hpos : ℕ) (x : Fin L)
    (h1 : wpos.val - a ≤ x.val) (h2 : x.val < wpos.val) :
    localCfg z0 wpos τ lBit rBit a b phase hpos x =
      let d := wpos.val - x.val
      let f := decide (d = 1)
      let o := decide (d = a)
      let u := lBit (d - 1)
      if x.val < hpos then Sum.inr (.klLt (leftPar τ) f o u)
      else if x.val = hpos then
        match phase.val with
        | 0 => Sum.inr (.hlToR (leftPar τ) f o u (lBit (a - 1)) (localCar τ lBit (a - 1)))
        | 1 => Sum.inr (.hlToL (leftPar τ) f o u (localCar τ lBit a))
        | _ => Sum.inr (.hlEnd (leftPar τ) f o u)
      else Sum.inr (.klGt (leftPar τ) f u) := by
  unfold localCfg; simp only [h1, h2, and_self, ↓reduceIte]

private lemma localCfg_wall {L : ℕ} (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (a b : ℕ) (phase : Fin 3) (hpos : ℕ) :
    localCfg z0 wpos τ lBit rBit a b phase hpos wpos =
      if wpos.val < hpos then Sum.inl (.lt τ)
      else if wpos.val = hpos then
        match phase.val with
        | 0 => Sum.inl (.toR τ (decide (0 < b)) (lBit (a - 1)) (localCar τ lBit (a - 1)))
        | 1 => Sum.inl (.toL τ (localCar τ lBit a))
        | _ => Sum.inl (.endW τ)
      else
        match phase.val with
        | 0 => Sum.inl (.gt τ (decide (0 < b)))
        | _ => Sum.inl (.gt τ true) := by
  unfold localCfg; simp only [lt_irrefl, and_false, ↓reduceIte]

private lemma localCfg_right {L : ℕ} (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (a b : ℕ) (phase : Fin 3) (hpos : ℕ) (x : Fin L)
    (h1 : wpos.val < x.val) (h2 : x.val ≤ wpos.val + b) :
    localCfg z0 wpos τ lBit rBit a b phase hpos x =
      let r := x.val - wpos.val - 1
      let o := decide (r + 1 = b)
      let v := rBit r
      let cin := localCar τ lBit r
      if x.val < hpos then Sum.inr (.krLt (rightPar τ) v cin)
      else if x.val = hpos then
        match phase.val with
        | 0 => Sum.inr (.hrToR (rightPar τ) o v cin (lBit (a - 1)) (localCar τ lBit (a - 1)))
        | 1 => Sum.inr (.hrToL (rightPar τ) o v cin (localCar τ lBit a))
        | _ => Sum.inr (.hrEnd (rightPar τ) o v cin)
      else Sum.inr (.krGt (rightPar τ) o v cin) := by
  have hne : x ≠ wpos := by intro e; rw [e] at h1; exact lt_irrefl _ h1
  unfold localCfg; simp only [show ¬ (wpos.val - a ≤ x.val ∧ x.val < wpos.val) by omega,
    hne, h1, h2, and_self, ↓reduceIte]

private lemma localCfg_out {L : ℕ} (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (a b : ℕ) (phase : Fin 3) (hpos : ℕ) (x : Fin L)
    (h : x.val < wpos.val - a ∨ wpos.val + b < x.val) :
    localCfg z0 wpos τ lBit rBit a b phase hpos x = z0 x := by
  have hne : x ≠ wpos := by intro e; rw [e] at h; omega
  unfold localCfg; simp only [show ¬ (wpos.val - a ≤ x.val ∧ x.val < wpos.val) by omega,
    hne, show ¬ (wpos.val < x.val ∧ x.val ≤ wpos.val + b) by omega, ↓reduceIte]

private lemma localCfg_step_toR {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (k : ℕ) (ha : k + 1 ≤ wpos.val) (hb : wpos.val + k < L)
    (hpos : ℕ) (hlo : wpos.val - (k + 1) ≤ hpos) (hhi : hpos < wpos.val + k)
    (hval : φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 hpos) ≠ 0) :
    φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (hpos + 1)) ≠ 0 := by
  let cfg := localCfg z0 wpos τ lBit rBit (k + 1) k 0
  let i : Fin L := ⟨hpos, by omega⟩
  have hi : i.val + 1 < L := by dsimp [i]; omega
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hrew : zipFwd (cfg hpos i, cfg hpos i1) = some (cfg (hpos + 1) i, cfg (hpos + 1) i1) := by
    dsimp only [cfg]
    by_cases h1 : hpos + 1 < wpos.val
    · -- `R_L_stepR`
      rw [localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
          localCfg_left _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega),
          localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
          localCfg_left _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
      simp [i, i1, show wpos.val - hpos ≠ 1 by omega, show wpos.val - (hpos + 1) ≠ k + 1 by omega, zipFwd]
    · by_cases h2 : hpos + 1 = wpos.val
      · -- `R_L_enterW`
        have hi1_w : i1 = wpos := Fin.ext (by dsimp [i1, i]; omega)
        have hwv : wpos.val = hpos + 1 := h2.symm
        rw [hi1_w, localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
            localCfg_wall, localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
            localCfg_wall]
        cases k <;> simp [i, hwv, zipFwd]
      · by_cases h3 : hpos = wpos.val
        · -- `R_W_enterR_old` (`k ≥ 1`)
          have hkpos : 0 < k := by omega
          have hi_w : i = wpos := Fin.ext (by dsimp [i]; omega)
          rw [hi_w, localCfg_wall, localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega),
              localCfg_wall, localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
          simp [i1, i, h3, hkpos, zipFwd]
        · -- `R_R_stepR` (`wpos < hpos < wpos + k`)
          have ho1 : hpos - wpos.val - 1 + 1 ≠ k := by omega
          rw [localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega),
              localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
          simp [i, i1, ho1, zipFwd]
  have hnext : setTwoSym (cfg hpos) i hi (cfg (hpos + 1) i) (cfg (hpos + 1) i1) = cfg (hpos + 1) := by
    funext x; simp only [setTwoSym]
    split_ifs with hx1 hx2
    · subst hx1; rfl
    · subst hx2; rfl
    · have hne1 : x.val ≠ hpos := fun e => hx1 (Fin.ext e)
      have hne2 : x.val ≠ hpos + 1 := fun e => hx2 (Fin.ext e)
      dsimp only [cfg, localCfg]
      split_ifs <;> first | rfl | omega
  change φ (cfg (hpos + 1)) ≠ 0
  rw [← hnext]
  exact zipGroundState_fwd hφ hval i hi hrew

private lemma localCfg_sweep_toR {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (k : ℕ) (ha : k + 1 ≤ wpos.val) (hb : wpos.val + k < L)
    (hstart : φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val - (k + 1))) ≠ 0) :
    φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val + k)) ≠ 0 := by
  have hwalk : ∀ n, n ≤ 2 * k + 1 →
      φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val - (k + 1) + n)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hstart
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hst := localCfg_step_toR hφ z0 wpos τ lBit rBit k ha hb (wpos.val - (k + 1) + n)
        (by omega) (by omega) hprev
      simpa [Nat.add_assoc] using hst
  simpa [show wpos.val - (k + 1) + (2 * k + 1) = wpos.val + k by omega] using hwalk (2 * k + 1) le_rfl

private lemma localCfg_step_toL {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (k : ℕ) (ha : k + 1 ≤ wpos.val) (hb : wpos.val + (k + 1) < L)
    (hpos : ℕ) (hlo : wpos.val - (k + 1) < hpos) (hhi : hpos ≤ wpos.val + (k + 1))
    (hval : φ (localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1 hpos) ≠ 0) :
    φ (localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1 (hpos - 1)) ≠ 0 := by
  let cfg := localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1
  let i : Fin L := ⟨hpos - 1, by omega⟩
  have hi : i.val + 1 < L := by dsimp [i]; omega
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hi1_val : i1.val = hpos := by dsimp [i1, i]; omega
  have hrew : zipFwd (cfg hpos i, cfg hpos i1) = some (cfg (hpos - 1) i, cfg (hpos - 1) i1) := by
    dsimp only [cfg]
    by_cases h1 : wpos.val + 1 < hpos
    · -- `R_R_stepL`
      have ho1 : decide (i.val - wpos.val - 1 + 1 = k + 1) = false := decide_eq_false (by dsimp [i]; omega)
      rw [localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
          localCfg_right _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega),
          localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
          localCfg_right _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega)]
      dsimp only; rw [ho1]
      simp [i, hi1_val, show hpos - 1 < hpos by omega, show ¬ (hpos < hpos - 1) by omega,
        show hpos ≠ hpos - 1 by omega, zipFwd]
    · by_cases h2 : hpos = wpos.val + 1
      · -- `R_R_enterW`
        have hi_w : i = wpos := Fin.ext (by dsimp [i]; omega)
        rw [hi_w, localCfg_wall, localCfg_right _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega),
            localCfg_wall, localCfg_right _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega)]
        simp [hi1_val, h2, zipFwd]
      · by_cases h3 : hpos = wpos.val
        · -- `R_W_enterL`
          have hi1_w : i1 = wpos := Fin.ext (by omega)
          have hf1 : wpos.val - (wpos.val - 1) = 1 := by omega
          rw [hi1_w, localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_wall, localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_wall]
          simp [i, h3, hf1, show wpos.val - 1 < wpos.val by omega, show ¬ (wpos.val < wpos.val - 1) by omega,
            show wpos.val ≠ wpos.val - 1 by omega, zipFwd]
        · -- `R_L_stepL` (`wpos - (k + 1) < hpos < wpos`)
          have hf1 : wpos.val - (hpos - 1) ≠ 1 := by omega
          have ho2 : wpos.val - hpos ≠ k + 1 := by omega
          rw [localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega),
              localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega)]
          simp [i, hi1_val, show hpos - 1 < hpos by omega, show ¬ (hpos < hpos - 1) by omega,
            show hpos ≠ hpos - 1 by omega, hf1, ho2, zipFwd]
  have hnext : setTwoSym (cfg hpos) i hi (cfg (hpos - 1) i) (cfg (hpos - 1) i1) = cfg (hpos - 1) := by
    funext x; simp only [setTwoSym]
    split_ifs with hx1 hx2
    · subst hx1; rfl
    · subst hx2; rfl
    · have hne1 : x.val ≠ hpos - 1 := fun e => hx1 (Fin.ext e)
      have hne2 : x.val ≠ hpos := fun e => hx2 (Fin.ext (by dsimp [i1, i]; omega))
      dsimp only [cfg, localCfg]
      split_ifs <;> first | rfl | omega
  change φ (cfg (hpos - 1)) ≠ 0
  rw [← hnext]
  exact zipGroundState_fwd hφ hval i hi hrew

private lemma localCfg_sweep_toL {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (k : ℕ) (ha : k + 1 ≤ wpos.val) (hb : wpos.val + (k + 1) < L)
    (hstart : φ (localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1 (wpos.val + (k + 1))) ≠ 0) :
    φ (localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1 (wpos.val - (k + 1))) ≠ 0 := by
  have hwalk : ∀ n, n ≤ 2 * (k + 1) →
      φ (localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1 (wpos.val + (k + 1) - n)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hstart
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hst := localCfg_step_toL hφ z0 wpos τ lBit rBit k ha hb (wpos.val + (k + 1) - n)
        (by omega) (by omega) hprev
      simpa [Nat.sub_sub] using hst
  simpa [show wpos.val + (k + 1) - 2 * (k + 1) = wpos.val - (k + 1) by omega] using hwalk (2 * (k + 1)) le_rfl

private lemma localCfg_step_end {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (w : ℕ) (hw : 1 ≤ w) (ha : w ≤ wpos.val) (hb : wpos.val + w < L)
    (hpos : ℕ) (hlo : wpos.val - w ≤ hpos) (hhi : hpos < wpos.val + w)
    (hval : φ (localCfg z0 wpos τ lBit rBit w w 2 hpos) ≠ 0) :
    φ (localCfg z0 wpos τ lBit rBit w w 2 (hpos + 1)) ≠ 0 := by
  let cfg := localCfg z0 wpos τ lBit rBit w w 2
  let i : Fin L := ⟨hpos, by omega⟩
  have hi : i.val + 1 < L := by dsimp [i]; omega
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hrew : zipFwd (cfg hpos i, cfg hpos i1) = some (cfg (hpos + 1) i, cfg (hpos + 1) i1) := by
    dsimp only [cfg]
    by_cases h1 : hpos + 1 < wpos.val
    · -- `R_end_stepL`
      rw [localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
          localCfg_left _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega),
          localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
          localCfg_left _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
      simp [i, i1, show wpos.val - hpos ≠ 1 by omega, show wpos.val - (hpos + 1) ≠ w by omega, zipFwd]
    · by_cases h2 : hpos + 1 = wpos.val
      · -- `R_end_enterW`
        have hi1_w : i1 = wpos := Fin.ext (by dsimp [i1, i]; omega)
        have hwv : wpos.val = hpos + 1 := h2.symm
        rw [hi1_w, localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
            localCfg_wall, localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
            localCfg_wall]
        simp [i, hwv, zipFwd]
      · by_cases h3 : hpos = wpos.val
        · -- `R_end_exitW`
          have hi_w : i = wpos := Fin.ext (by dsimp [i]; omega)
          rw [hi_w, localCfg_wall, localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega),
              localCfg_wall, localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
          simp [i1, i, h3, zipFwd]
        · -- `R_end_stepR`
          have ho1 : hpos - wpos.val - 1 + 1 ≠ w := by omega
          rw [localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega),
              localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega),
              localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
          simp [i, i1, ho1, zipFwd]
  have hnext : setTwoSym (cfg hpos) i hi (cfg (hpos + 1) i) (cfg (hpos + 1) i1) = cfg (hpos + 1) := by
    funext x; simp only [setTwoSym]
    split_ifs with hx1 hx2
    · subst hx1; rfl
    · subst hx2; rfl
    · have hne1 : x.val ≠ hpos := fun e => hx1 (Fin.ext e)
      have hne2 : x.val ≠ hpos + 1 := fun e => hx2 (Fin.ext e)
      dsimp only [cfg, localCfg]
      split_ifs <;> first | rfl | omega
  change φ (cfg (hpos + 1)) ≠ 0
  rw [← hnext]
  exact zipGroundState_fwd hφ hval i hi hrew

private lemma localCfg_sweep_end {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (wpos : Fin L) (τ : WallType)
    (lBit rBit : ℕ → Bool) (w : ℕ) (hw : 1 ≤ w) (ha : w ≤ wpos.val) (hb : wpos.val + w < L)
    (hstart : φ (localCfg z0 wpos τ lBit rBit w w 2 (wpos.val - w)) ≠ 0) :
    φ (localCfg z0 wpos τ lBit rBit w w 2 (wpos.val + w)) ≠ 0 := by
  have hwalk : ∀ n, n ≤ 2 * w →
      φ (localCfg z0 wpos τ lBit rBit w w 2 (wpos.val - w + n)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hstart
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hst := localCfg_step_end hφ z0 wpos τ lBit rBit w hw ha hb (wpos.val - w + n)
        (by omega) (by omega) hprev
      simpa [Nat.add_assoc] using hst
  simpa [show wpos.val - w + 2 * w = wpos.val + w by omega] using hwalk (2 * w) le_rfl

/-- **Forward Zipper Verification**: on any pure-`U` interior pair `(S_L, wpos, S_R)` bounded by
    `W_rest` walls `pL, wpos, pR`, a nonzero zipper ground state enforces equal segment lengths
    `wL = wR`, exact mirrored increment/equality `rBit j = xor (lBit j) (localCar τ lBit j)`,
    and no overflow (`localCar τ lBit wL = false`). -/
theorem forward_zipper_verify {L : ℕ} {M : Fin L → Bool} {φ : (Fin L → ZipSym) → ℂ}
    (hφ : IsZipGroundState L M φ) (z0 : Fin L → ZipSym) (hz0 : φ z0 ≠ 0)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (τL τ τR : WallType)
    (hRestL : z0 pL = Sum.inl (.rest τL)) (hRestW : z0 wpos = Sum.inl (.rest τ))
    (hRestR : z0 pR = Sum.inl (.rest τR))
    (hparL : rightPar τL = leftPar τ) (_hparR : rightPar τ = leftPar τR)
    (lBit rBit : ℕ → Bool)
    (hU_L : ∀ d, d < wpos.val - pL.val - 1 →
      z0 ⟨wpos.val - 1 - d, by have := wpos.isLt; omega⟩ = Sum.inr (.uCell (leftPar τ) (lBit d)))
    (hU_R : ∀ r (hr : r < pR.val - wpos.val - 1),
      z0 ⟨wpos.val + 1 + r, by have := pR.isLt; omega⟩ = Sum.inr (.uCell (rightPar τ) (rBit r))) :
    let wL := wpos.val - pL.val - 1
    let wR := pR.val - wpos.val - 1
    wL = wR ∧
    (∀ j, j < wL → rBit j = xor (lBit j) (localCar τ lBit j)) ∧
    localCar τ lBit wL = false := by
  intro wL wR
  have hwposL := wpos.isLt
  have hpRL := pR.isLt
  have hwL : 1 ≤ wL := by dsimp [wL]; omega
  have hwR : 1 ≤ wR := by dsimp [wR]; omega
  -- Helper: launch round `k + 1` from `z0` (when `k = 0`) or `localCfg k k 1 (wpos - k)` (when `k ≥ 1`),
  -- sweep `toR` all the way to `wpos + k`!
  have hlaunch_and_sweep : ∀ k, k < wL → k ≤ wR →
      (k = 0 ∨ φ (localCfg z0 wpos τ lBit rBit k k 1 (wpos.val - k)) ≠ 0) →
      φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val + k)) ≠ 0 := by
    intro k hkL hkR hprev
    have hstart : φ (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val - (k + 1))) ≠ 0 := by
      cases k with
      | zero =>
        -- `R_wake` at `(wpos - 1, wpos)`
        let i : Fin L := ⟨wpos.val - 1, by omega⟩
        have hi : i.val + 1 < L := by dsimp [i]; omega
        have hi1 : (⟨i.val + 1, hi⟩ : Fin L) = wpos := Fin.ext (by dsimp [i]; omega)
        have hzi : z0 i = Sum.inr (.uCell (leftPar τ) (lBit 0)) := by
          have := hU_L 0 (by omega); simpa [i] using this
        have hrew : zipFwd (z0 i, z0 ⟨i.val + 1, hi⟩) =
            some (Sum.inr (.hlToR (leftPar τ) true true (lBit 0) (lBit 0) (c0Wall τ)), Sum.inl (.gt τ false)) := by
          rw [hzi, hi1, hRestW]; simp [zipFwd]
        have heq : setTwoSym z0 i hi (Sum.inr (.hlToR (leftPar τ) true true (lBit 0) (lBit 0) (c0Wall τ)))
            (Sum.inl (.gt τ false)) = localCfg z0 wpos τ lBit rBit 1 0 0 (wpos.val - 1) := by
          funext x
          by_cases hx1 : x = i
          · rw [hx1, setTwoSym_first,
                localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega)]
            simp [i, show wpos.val - (wpos.val - 1) = 1 by omega, localCar]
          · by_cases hx2 : x = ⟨i.val + 1, hi⟩
            · rw [hx2, setTwoSym_second, hi1, localCfg_wall]
              simp [show ¬ (wpos.val < wpos.val - 1) by omega, show wpos.val ≠ wpos.val - 1 by omega]
            · rw [setTwoSym_other _ _ _ _ _ hx1 hx2]
              have hne1 : x.val ≠ wpos.val - 1 := fun e => hx1 (Fin.ext e)
              have hne2 : x.val ≠ wpos.val := fun e => hx2 (Fin.ext (by dsimp [i]; omega))
              rw [localCfg_out _ _ _ _ _ _ _ _ _ x (by omega)]
        rw [← heq]
        exact zipGroundState_fwd hφ hz0 i hi hrew
      | succ k' =>
        have hprev' : φ (localCfg z0 wpos τ lBit rBit (k' + 1) (k' + 1) 1 (wpos.val - (k' + 1))) ≠ 0 := by
          rcases hprev with h0 | h1; omega; exact h1
        -- `R_L_bounce` at `(wpos - (k' + 2), wpos - (k' + 1))`
        let i : Fin L := ⟨wpos.val - (k' + 2), by omega⟩
        have hi : i.val + 1 < L := by dsimp [i]; omega
        let i1 : Fin L := ⟨i.val + 1, hi⟩
        have hi1_v : i1.val = wpos.val - (k' + 1) := by dsimp [i1, i]; omega
        have hzi : localCfg z0 wpos τ lBit rBit (k' + 1) (k' + 1) 1 (wpos.val - (k' + 1)) i =
            Sum.inr (.uCell (leftPar τ) (lBit (k' + 1))) := by
          rw [localCfg_out _ _ _ _ _ _ _ _ _ i (Or.inl (by dsimp [i]; omega))]
          have := hU_L (k' + 1) (by omega)
          have e : (⟨wpos.val - 1 - (k' + 1), by omega⟩ : Fin L) = i := Fin.ext (by dsimp [i]; omega)
          rwa [e] at this
        have hzi1 : localCfg z0 wpos τ lBit rBit (k' + 1) (k' + 1) 1 (wpos.val - (k' + 1)) i1 =
            Sum.inr (.hlToL (leftPar τ) (decide (k' + 1 = 1)) true (lBit k') (localCar τ lBit (k' + 1))) := by
          rw [localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega)]
          simp [hi1_v, show wpos.val - (wpos.val - (k' + 1)) = k' + 1 by omega]
        have hrew : zipFwd (localCfg z0 wpos τ lBit rBit (k' + 1) (k' + 1) 1 (wpos.val - (k' + 1)) i,
            localCfg z0 wpos τ lBit rBit (k' + 1) (k' + 1) 1 (wpos.val - (k' + 1)) i1) =
            some (Sum.inr (.hlToR (leftPar τ) false true (lBit (k' + 1)) (lBit (k' + 1)) (localCar τ lBit (k' + 1))),
                  Sum.inr (.klGt (leftPar τ) (decide (k' + 1 = 1)) (lBit k'))) := by
          rw [hzi, hzi1]; simp [zipFwd]
        have heq : setTwoSym (localCfg z0 wpos τ lBit rBit (k' + 1) (k' + 1) 1 (wpos.val - (k' + 1))) i hi
            (Sum.inr (.hlToR (leftPar τ) false true (lBit (k' + 1)) (lBit (k' + 1)) (localCar τ lBit (k' + 1))))
            (Sum.inr (.klGt (leftPar τ) (decide (k' + 1 = 1)) (lBit k'))) =
            localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 1) 0 (wpos.val - (k' + 2)) := by
          funext x
          by_cases hx1 : x = i
          · rw [hx1, setTwoSym_first,
                localCfg_left _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega)]
            simp [i, show wpos.val - (wpos.val - (k' + 2)) = k' + 2 by omega, show k' + 2 ≠ 1 by omega]
          · by_cases hx2 : x = ⟨i.val + 1, hi⟩
            · rw [hx2, setTwoSym_second]
              change _ = localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 1) 0 (wpos.val - (k' + 2)) i1
              rw [localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by omega)]
              simp [hi1_v, show ¬ (wpos.val - (k' + 1) < wpos.val - (k' + 2)) by omega,
                show wpos.val - (k' + 1) ≠ wpos.val - (k' + 2) by omega,
                show wpos.val - (wpos.val - (k' + 1)) = k' + 1 by omega]
            · rw [setTwoSym_other _ _ _ _ _ hx1 hx2]
              have hne1 : x.val ≠ wpos.val - (k' + 2) := fun e => hx1 (Fin.ext e)
              have hne2 : x.val ≠ wpos.val - (k' + 1) := fun e => hx2 (Fin.ext (by dsimp [i]; omega))
              by_cases hL : wpos.val - (k' + 1) ≤ x.val ∧ x.val < wpos.val
              · rw [localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2,
                    localCfg_left _ _ _ _ _ _ _ _ _ x (by omega) hL.2]
                simp [show ¬ (x.val < wpos.val - (k' + 1)) by omega,
                  show ¬ (x.val < wpos.val - (k' + 2)) by omega, hne1, hne2]
              · by_cases hW : x = wpos
                · rw [hW, localCfg_wall, localCfg_wall]
                  simp [show ¬ (wpos.val < wpos.val - (k' + 1)) by omega,
                    show wpos.val ≠ wpos.val - (k' + 1) by omega,
                    show ¬ (wpos.val < wpos.val - (k' + 2)) by omega,
                    show wpos.val ≠ wpos.val - (k' + 2) by omega]
                · by_cases hR : wpos.val < x.val ∧ x.val ≤ wpos.val + (k' + 1)
                  · rw [localCfg_right _ _ _ _ _ _ _ _ _ x hR.1 hR.2,
                        localCfg_right _ _ _ _ _ _ _ _ _ x hR.1 hR.2]
                    simp [show ¬ (x.val < wpos.val - (k' + 1)) by omega,
                      show ¬ (x.val < wpos.val - (k' + 2)) by omega, hne1, hne2]
                  · rw [localCfg_out _ _ _ _ _ _ _ _ _ x (by have : x.val ≠ wpos.val := fun e => hW (Fin.ext e); omega),
                        localCfg_out _ _ _ _ _ _ _ _ _ x (by have : x.val ≠ wpos.val := fun e => hW (Fin.ext e); omega)]
        rw [← heq]
        exact zipGroundState_fwd hφ hprev' i hi hrew
    exact localCfg_sweep_toR hφ z0 wpos τ lBit rBit k (by omega) (by omega) hstart
  -- Inductive round invariant for `0 ≤ k ≤ min wL wR`!
  have hround : ∀ k, k ≤ min wL wR →
      (k = 0 ∨ φ (localCfg z0 wpos τ lBit rBit k k 1 (wpos.val - k)) ≠ 0) ∧
      (∀ j, j < k → rBit j = xor (lBit j) (localCar τ lBit j)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Or.inl rfl, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      have hkL : k < wL := by omega
      have hkR : k < wR := by omega
      obtain ⟨hprev, hbits_prev⟩ := ih (by omega)
      have htop := hlaunch_and_sweep k hkL (by omega) hprev
      -- Check bond `(wpos + k, wpos + k + 1)` where right side is `uCell (rightPar τ) (rBit k)`!
      let i : Fin L := ⟨wpos.val + k, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      let i1 : Fin L := ⟨i.val + 1, hi⟩
      have hzi1 : localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val + k) i1 =
          Sum.inr (.uCell (rightPar τ) (rBit k)) := by
        rw [localCfg_out _ _ _ _ _ _ _ _ _ i1 (Or.inr (by dsimp [i1, i]; omega))]
        have := hU_R k hkR
        have e : (⟨wpos.val + 1 + k, by omega⟩ : Fin L) = i1 := Fin.ext (by dsimp [i1, i]; omega)
        rwa [e] at this
      have hok := zipGroundState_allowed hφ htop i hi
      change zipAllowed (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val + k) i)
        (localCfg z0 wpos τ lBit rBit (k + 1) k 0 (wpos.val + k) i1) = true at hok
      rw [hzi1] at hok
      have hbit_k : rBit k = xor (lBit k) (localCar τ lBit k) := by
        cases k with
        | zero =>
          have hi_w : i = wpos := Fin.ext (Nat.add_zero _)
          rw [hi_w, localCfg_wall] at hok
          simpa [zipAllowed] using hok
        | succ k' =>
          rw [localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega)] at hok
          simpa [i, show wpos.val + (k' + 1) - wpos.val - 1 + 1 = k' + 1 by omega, zipAllowed] using hok
      -- Bounce at `(wpos + k, wpos + k + 1)` -> `localCfg (k + 1) (k + 1) 1 (wpos + k + 1)`!
      have hbounce : φ (localCfg z0 wpos τ lBit rBit (k + 1) (k + 1) 1 (wpos.val + (k + 1))) ≠ 0 := by
        cases k with
        | zero =>
          have hi_w : i = wpos := Fin.ext (Nat.add_zero _)
          have hrew : zipFwd (localCfg z0 wpos τ lBit rBit 1 0 0 (wpos.val + 0) i,
              localCfg z0 wpos τ lBit rBit 1 0 0 (wpos.val + 0) i1) =
              some (Sum.inl (.lt τ), Sum.inr (.hrToL (rightPar τ) true (rBit 0) (localCar τ lBit 0) (localCar τ lBit 1))) := by
            rw [hzi1, hi_w, localCfg_wall]
            simp [zipFwd, hbit_k, localCar]
          have heq : setTwoSym (localCfg z0 wpos τ lBit rBit 1 0 0 (wpos.val + 0)) i hi
              (Sum.inl (.lt τ))
              (Sum.inr (.hrToL (rightPar τ) true (rBit 0) (localCar τ lBit 0) (localCar τ lBit 1))) =
              localCfg z0 wpos τ lBit rBit 1 1 1 (wpos.val + 1) := by
            funext x
            by_cases hx1 : x = i
            · rw [hx1, setTwoSym_first, hi_w, localCfg_wall]; simp
            · by_cases hx2 : x = ⟨i.val + 1, hi⟩
              · rw [hx2, setTwoSym_second]
                change _ = localCfg z0 wpos τ lBit rBit 1 1 1 (wpos.val + 1) i1
                rw [localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
                simp [i1, i]
              · rw [setTwoSym_other _ _ _ _ _ hx1 hx2]
                have hne1 : x.val ≠ wpos.val := fun e => hx1 (Fin.ext (by dsimp [i]; omega))
                have hne2 : x.val ≠ wpos.val + 1 := fun e => hx2 (Fin.ext (by dsimp [i]; omega))
                by_cases hL : wpos.val - 1 ≤ x.val ∧ x.val < wpos.val
                · rw [localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2,
                      localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2]
                  simp [hL.2, show x.val < wpos.val + 1 by omega]
                · rw [localCfg_out _ _ _ _ _ _ _ _ _ x (by omega),
                      localCfg_out _ _ _ _ _ _ _ _ _ x (by omega)]
          rw [← heq]
          exact zipGroundState_fwd hφ htop i hi hrew
        | succ k' =>
          have hrew : zipFwd (localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 1) 0 (wpos.val + (k' + 1)) i,
              localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 1) 0 (wpos.val + (k' + 1)) i1) =
              some (Sum.inr (.krLt (rightPar τ) (rBit k') (localCar τ lBit k')),
                    Sum.inr (.hrToL (rightPar τ) true (rBit (k' + 1)) (localCar τ lBit (k' + 1)) (localCar τ lBit (k' + 2)))) := by
            rw [hzi1, localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega)]
            simp [i, zipFwd, hbit_k, localCar]
          have heq : setTwoSym (localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 1) 0 (wpos.val + (k' + 1))) i hi
              (Sum.inr (.krLt (rightPar τ) (rBit k') (localCar τ lBit k')))
              (Sum.inr (.hrToL (rightPar τ) true (rBit (k' + 1)) (localCar τ lBit (k' + 1)) (localCar τ lBit (k' + 2)))) =
              localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 2) 1 (wpos.val + (k' + 2)) := by
            funext x
            by_cases hx1 : x = i
            · rw [hx1, setTwoSym_first,
                  localCfg_right _ _ _ _ _ _ _ _ _ i (by dsimp [i]; omega) (by dsimp [i]; omega)]
              simp [i]
            · by_cases hx2 : x = ⟨i.val + 1, hi⟩
              · rw [hx2, setTwoSym_second]
                change _ = localCfg z0 wpos τ lBit rBit (k' + 2) (k' + 2) 1 (wpos.val + (k' + 2)) i1
                rw [localCfg_right _ _ _ _ _ _ _ _ _ i1 (by dsimp [i1, i]; omega) (by dsimp [i1, i]; omega)]
                simp [i1, i, show wpos.val + (k' + 1) + 1 = wpos.val + (k' + 2) by omega]
              · rw [setTwoSym_other _ _ _ _ _ hx1 hx2]
                have hne1 : x.val ≠ wpos.val + (k' + 1) := fun e => hx1 (Fin.ext e)
                have hne2 : x.val ≠ wpos.val + (k' + 2) := fun e => hx2 (Fin.ext (by dsimp [i]; omega))
                by_cases hL : wpos.val - (k' + 2) ≤ x.val ∧ x.val < wpos.val
                · rw [localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2,
                      localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2]
                  simp [show x.val < wpos.val + (k' + 1) by omega, show x.val < wpos.val + (k' + 2) by omega]
                · by_cases hW : x = wpos
                  · rw [hW, localCfg_wall, localCfg_wall]
                    simp [show wpos.val < wpos.val + (k' + 1) by omega, show wpos.val < wpos.val + (k' + 2) by omega]
                  · by_cases hR : wpos.val < x.val ∧ x.val ≤ wpos.val + (k' + 1)
                    · rw [localCfg_right _ _ _ _ _ _ _ _ _ x hR.1 hR.2,
                          localCfg_right _ _ _ _ _ _ _ _ _ x hR.1 (by omega)]
                      simp [show x.val < wpos.val + (k' + 1) by omega, show x.val < wpos.val + (k' + 2) by omega]
                    · rw [localCfg_out _ _ _ _ _ _ _ _ _ x (by have : x.val ≠ wpos.val := fun e => hW (Fin.ext e); omega),
                          localCfg_out _ _ _ _ _ _ _ _ _ x (by have : x.val ≠ wpos.val := fun e => hW (Fin.ext e); omega)]
          rw [← heq]
          exact zipGroundState_fwd hφ htop i hi hrew
      have hback := localCfg_sweep_toL hφ z0 wpos τ lBit rBit k (by omega) (by omega) hbounce
      refine ⟨Or.inr hback, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact hbit_k
      · exact hbits_prev j (by omega)
  obtain ⟨hmin_cfg, hmin_bits⟩ := hround (min wL wR) le_rfl
  have hmin_pos : 1 ≤ min wL wR := by omega
  have hmin_nz : φ (localCfg z0 wpos τ lBit rBit (min wL wR) (min wL wR) 1 (wpos.val - min wL wR)) ≠ 0 := by
    rcases hmin_cfg with h0 | h1; omega; exact h1
  -- Ruling out `wL < wR` via `R_end_start` + `end` sweep!
  have hwR_le_wL : wR ≤ wL := by
    by_contra hlt
    have hmin_eq : min wL wR = wL := Nat.min_eq_left (by omega)
    rw [hmin_eq] at hmin_nz
    have hi : pL.val + 1 < L := by omega
    let i1 : Fin L := ⟨pL.val + 1, hi⟩
    have hi1_v : i1.val = wpos.val - wL := by dsimp [i1, wL]; omega
    have hzpL : localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) pL = Sum.inl (.rest τL) := by
      rw [localCfg_out _ _ _ _ _ _ _ _ _ pL (Or.inl (by dsimp [wL]; omega)), hRestL]
    have hzi1 : localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) i1 =
        Sum.inr (.hlToL (leftPar τ) (decide (wL = 1)) true (lBit (wL - 1)) (localCar τ lBit wL)) := by
      rw [localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by dsimp [wL] at *; omega)]
      simp [hi1_v, show wpos.val - (wpos.val - wL) = wL by dsimp [wL]; omega]
    have hok := zipGroundState_allowed hφ hmin_nz pL hi
    change zipAllowed (localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) pL)
      (localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) i1) = true at hok
    rw [hzpL, hzi1] at hok
    have hcar0 : localCar τ lBit wL = false := by
      simpa [zipAllowed, hparL, ZipCtrl.isLOuterOk] using hok
    -- Fire `R_end_start` at `(pL, pL + 1)` -> `localCfg wL wL 2 (wpos - wL)`!
    have hrew : zipFwd (localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) pL,
        localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) i1) =
        some (Sum.inl (.rest τL), Sum.inr (.hlEnd (leftPar τ) (decide (wL = 1)) true (lBit (wL - 1)))) := by
      rw [hzpL, hzi1, hcar0]; simp [zipFwd, hparL]
    have heq : setTwoSym (localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL)) pL hi
        (Sum.inl (.rest τL)) (Sum.inr (.hlEnd (leftPar τ) (decide (wL = 1)) true (lBit (wL - 1)))) =
        localCfg z0 wpos τ lBit rBit wL wL 2 (wpos.val - wL) := by
      funext x
      by_cases hx1 : x = pL
      · rw [hx1, setTwoSym_first,
            localCfg_out _ _ _ _ _ _ _ _ _ pL (Or.inl (by dsimp [wL]; omega)), hRestL]
      · by_cases hx2 : x = ⟨pL.val + 1, hi⟩
        · rw [hx2, setTwoSym_second]
          change _ = localCfg z0 wpos τ lBit rBit wL wL 2 (wpos.val - wL) i1
          rw [localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by dsimp [wL] at *; omega)]
          simp [hi1_v, show wpos.val - (wpos.val - wL) = wL by dsimp [wL]; omega]
        · rw [setTwoSym_other _ _ _ _ _ hx1 hx2]
          have hne2 : x.val ≠ wpos.val - wL := fun e => hx2 (Fin.ext (by dsimp [wL]; omega))
          by_cases hL : wpos.val - wL ≤ x.val ∧ x.val < wpos.val
          · rw [localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2,
                localCfg_left _ _ _ _ _ _ _ _ _ x hL.1 hL.2]
            simp [show ¬ (x.val < wpos.val - wL) by omega, hne2]
          · by_cases hW : x = wpos
            · rw [hW, localCfg_wall, localCfg_wall]
              simp [show ¬ (wpos.val < wpos.val - wL) by dsimp [wL]; omega,
                show wpos.val ≠ wpos.val - wL by dsimp [wL]; omega]
            · by_cases hR : wpos.val < x.val ∧ x.val ≤ wpos.val + wL
              · rw [localCfg_right _ _ _ _ _ _ _ _ _ x hR.1 hR.2,
                    localCfg_right _ _ _ _ _ _ _ _ _ x hR.1 hR.2]
                simp [show ¬ (x.val < wpos.val - wL) by omega, hne2]
              · rw [localCfg_out _ _ _ _ _ _ _ _ _ x (by have : x.val ≠ wpos.val := fun e => hW (Fin.ext e); omega),
                    localCfg_out _ _ _ _ _ _ _ _ _ x (by have : x.val ≠ wpos.val := fun e => hW (Fin.ext e); omega)]
    have hend0 : φ (localCfg z0 wpos τ lBit rBit wL wL 2 (wpos.val - wL)) ≠ 0 := by
      rw [← heq]; exact zipGroundState_fwd hφ hmin_nz pL hi hrew
    have hend_top := localCfg_sweep_end hφ z0 wpos τ lBit rBit wL hwL (by dsimp [wL]; omega)
      (by dsimp [wL, wR] at *; omega) hend0
    -- At `(wpos + wL, wpos + wL + 1)` we have `(hrEnd ... true ..., uCell ...)` -> FORBIDDEN!
    let j : Fin L := ⟨wpos.val + wL, by dsimp [wL, wR] at *; omega⟩
    have hj : j.val + 1 < L := by dsimp [j, wL, wR] at *; omega
    have hok_end := zipGroundState_allowed hφ hend_top j hj
    have hzj : localCfg z0 wpos τ lBit rBit wL wL 2 (wpos.val + wL) j =
        Sum.inr (.hrEnd (rightPar τ) true (rBit (wL - 1)) (localCar τ lBit (wL - 1))) := by
      rw [localCfg_right _ _ _ _ _ _ _ _ _ j (by dsimp [j]; omega) (by dsimp [j]; omega)]
      simp [j, Nat.sub_add_cancel hwL]
    have hzj1 : localCfg z0 wpos τ lBit rBit wL wL 2 (wpos.val + wL) ⟨j.val + 1, hj⟩ =
        Sum.inr (.uCell (rightPar τ) (rBit wL)) := by
      rw [localCfg_out _ _ _ _ _ _ _ _ _ ⟨j.val + 1, hj⟩ (Or.inr (by dsimp [j]; omega))]
      have := hU_R wL (by dsimp [wL, wR] at *; omega)
      have e : (⟨wpos.val + 1 + wL, by dsimp [wL, wR] at *; omega⟩ : Fin L) = ⟨j.val + 1, hj⟩ := Fin.ext (by dsimp [j]; omega)
      rwa [e] at this
    rw [hzj, hzj1] at hok_end
    simp [zipAllowed] at hok_end
  -- Ruling out `wR < wL` via `R_L_bounce` + `toR` sweep hitting `W_rest τR`!
  have hwL_le_wR : wL ≤ wR := by
    by_contra hlt
    have hmin_eq : min wL wR = wR := Nat.min_eq_right (by omega)
    rw [hmin_eq] at hmin_nz
    have htop := hlaunch_and_sweep wR (by omega) le_rfl (Or.inr hmin_nz)
    -- At `(wpos + wR, pR)` we have `(hrToR ... true ..., W_rest τR)` -> FORBIDDEN!
    let j : Fin L := ⟨wpos.val + wR, by dsimp [wR]; omega⟩
    have hj : j.val + 1 < L := by dsimp [j, wR]; omega
    have hj1 : (⟨j.val + 1, hj⟩ : Fin L) = pR := Fin.ext (by dsimp [j, wR]; omega)
    have hok_r := zipGroundState_allowed hφ htop j hj
    have hzj : localCfg z0 wpos τ lBit rBit (wR + 1) wR 0 (wpos.val + wR) j =
        Sum.inr (.hrToR (rightPar τ) true (rBit (wR - 1)) (localCar τ lBit (wR - 1))
          (lBit wR) (localCar τ lBit wR)) := by
      rw [localCfg_right _ _ _ _ _ _ _ _ _ j (by dsimp [j]; omega) (by dsimp [j]; omega)]
      simp [j, Nat.sub_add_cancel hwR]
    have hzpR : localCfg z0 wpos τ lBit rBit (wR + 1) wR 0 (wpos.val + wR) pR = Sum.inl (.rest τR) := by
      rw [localCfg_out _ _ _ _ _ _ _ _ _ pR (Or.inr (by dsimp [wR]; omega)), hRestR]
    rw [hj1, hzj, hzpR] at hok_r
    simp [zipAllowed, ZipCtrl.isROuterOk] at hok_r
  have hw_eq : wL = wR := le_antisymm hwL_le_wR hwR_le_wL
  have hmin_eq : min wL wR = wL := by rw [hw_eq, min_self]
  rw [hmin_eq] at hmin_nz hmin_bits
  -- Finally, extract no-overflow `localCar τ lBit wL = false` at `(pL, pL + 1)`!
  have hi : pL.val + 1 < L := by omega
  let i1 : Fin L := ⟨pL.val + 1, hi⟩
  have hi1_v : i1.val = wpos.val - wL := by dsimp [i1, wL]; omega
  have hzpL : localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) pL = Sum.inl (.rest τL) := by
    rw [localCfg_out _ _ _ _ _ _ _ _ _ pL (Or.inl (by dsimp [wL]; omega)), hRestL]
  have hzi1 : localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) i1 =
      Sum.inr (.hlToL (leftPar τ) (decide (wL = 1)) true (lBit (wL - 1)) (localCar τ lBit wL)) := by
    rw [localCfg_left _ _ _ _ _ _ _ _ _ i1 (by omega) (by dsimp [wL] at *; omega)]
    simp [hi1_v, show wpos.val - (wpos.val - wL) = wL by dsimp [wL]; omega]
  have hok := zipGroundState_allowed hφ hmin_nz pL hi
  change zipAllowed (localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) pL)
    (localCfg z0 wpos τ lBit rBit wL wL 1 (wpos.val - wL) i1) = true at hok
  rw [hzpL, hzi1] at hok
  have hcar0 : localCar τ lBit wL = false := by
    simpa [zipAllowed, hparL, ZipCtrl.isLOuterOk] using hok
  exact ⟨hw_eq, hmin_bits, hcar0⟩


/-! #### Part 4D: Frustration Upper Bound for Bounded-Run Wall Masks -/

private lemma localCar_wallL (lBit : ℕ → Bool) (j : ℕ) : localCar false lBit j = false := by
  induction j with
  | zero => rfl
  | succ j ih => simp [localCar, ih]

private lemma localCar_wallR_iff (lBit : ℕ → Bool) (j : ℕ) :
    localCar true lBit j = true ↔ ∀ u, u < j → lBit u = true := by
  induction j with
  | zero => simp [localCar, c0Wall]
  | succ j ih =>
    simp only [localCar, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hj, hlt⟩ u hu
      by_cases heq : u = j
      · subst heq; exact hj
      · exact hlt u (by omega)
    · intro hall
      exact ⟨hall j (by omega), fun u hu => hall u (by omega)⟩

/-- **Part 4 Main Theorem**: Any wall mask `M` on `L ≥ (2 * 2^wmax + 5) * (wmax + 1)` sites
    avoiding `wmax + 1` consecutive body cells admits NO nonzero zipper ground state! -/
theorem not_exists_zipGroundState_of_boundedRuns {wmax L : ℕ} (hw : 1 ≤ wmax)
    (hL : (2 * 2 ^ wmax + 5) * (wmax + 1) ≤ L)
    (M : Fin L → Bool)
    (hno : ∀ start : ℕ, (hst : start + (wmax + 1) ≤ L) →
      ∃ off : Fin (wmax + 1), M ⟨start + off.val, by have := off.isLt; omega⟩ = true) :
    ¬ ∃ φ, IsZipGroundState L M φ := by
  classical
  rintro ⟨φ, hφ⟩
  -- 1. Extract a witness configuration `z₀` with `φ z₀ ≠ 0`.
  have hex0 : ∃ z₀ : Fin L → ZipSym, φ z₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ.1 (funext hall)
  rcases hex0 with ⟨z₀, hz₀⟩
  -- 2. Extract the strictly increasing sequence of all wall sites `p : Fin W.card ↪o Fin L`.
  let W : Finset (Fin L) := Finset.univ.filter (fun k => M k = true)
  let p : Fin W.card ↪o Fin L := W.orderEmbOfFin rfl
  have hp_mem : ∀ m : Fin W.card, p m ∈ W := fun m => W.orderEmbOfFin_mem rfl m
  have hp_mask : ∀ m : Fin W.card, M (p m) = true := fun m => (Finset.mem_filter.mp (hp_mem m)).2
  have hp_body : ∀ (m : Fin W.card) (hm : m.val + 1 < W.card) (k : Fin L),
      (p m).val < k.val → k.val < (p ⟨m.val + 1, hm⟩).val → M k = false := by
    intro m hm k hk1 hk2
    cases hMk : M k
    · rfl
    · exfalso
      have hkW : k ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMk⟩
      have hr : k ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hkW
      rcases hr with ⟨j, hj⟩
      have hlt1 : m < j := p.lt_iff_lt.mp (by rw [hj]; exact hk1)
      have hlt2 : j < ⟨m.val + 1, hm⟩ := p.lt_iff_lt.mp (by rw [hj]; exact hk2)
      have h1 : m.val < j.val := hlt1
      have h2 : j.val < m.val + 1 := hlt2
      omega
  have hp_gap_lo : ∀ (m : Fin W.card) (hm : m.val + 1 < W.card),
      (p m).val + 2 ≤ (p ⟨m.val + 1, hm⟩).val := by
    intro m hm
    have hlt : (p m).val < (p ⟨m.val + 1, hm⟩).val := p.lt_iff_lt.mpr (by show m.val < m.val + 1; omega)
    by_contra hle
    have heq : (p ⟨m.val + 1, hm⟩).val = (p m).val + 1 := by omega
    have hi : (p m).val + 1 < L := by have := (p ⟨m.val + 1, hm⟩).isLt; omega
    have hok := zipGroundState_allowed hφ hz₀ (p m) hi
    have e : (⟨(p m).val + 1, hi⟩ : Fin L) = p ⟨m.val + 1, hm⟩ := Fin.ext heq.symm
    rw [e] at hok
    have h1 := zipGroundState_mask hφ hz₀ (p m); rw [hp_mask m] at h1
    have h2 := zipGroundState_mask hφ hz₀ (p ⟨m.val + 1, hm⟩); rw [hp_mask ⟨m.val + 1, hm⟩] at h2
    cases hz1 : z₀ (p m) with
    | inr _ => rw [hz1] at h1; simp at h1
    | inl w1 =>
      cases hz2 : z₀ (p ⟨m.val + 1, hm⟩) with
      | inr _ => rw [hz2] at h2; simp at h2
      | inl w2 => rw [hz1, hz2, zipAllowed_no_adj_walls] at hok; cases hok
  have hp_gap_hi : ∀ (m : Fin W.card) (hm : m.val + 1 < W.card),
      (p ⟨m.val + 1, hm⟩).val - (p m).val ≤ wmax + 1 := by
    intro m hm
    by_contra hgt
    have hst : (p m).val + 1 + (wmax + 1) ≤ L := by have := (p ⟨m.val + 1, hm⟩).isLt; omega
    obtain ⟨off, hoff⟩ := hno ((p m).val + 1) hst
    have hbd := hp_body m hm ⟨(p m).val + 1 + off.val, by have := off.isLt; omega⟩
      (by dsimp; omega) (by dsimp; have := off.isLt; omega)
    rw [hoff] at hbd; cases hbd
  -- 3. Lower bound `2 * 2 ^ wmax + 5 ≤ W.card` by counting one wall per disjoint block of size `wmax + 1`.
  have hW_card : 2 * 2 ^ wmax + 5 ≤ W.card := by
    have hst_fn : ∀ q : Fin (2 * 2 ^ wmax + 5), q.val * (wmax + 1) + (wmax + 1) ≤ L := by
      intro q
      have hq : q.val + 1 ≤ 2 * 2 ^ wmax + 5 := q.isLt
      have hmul : (q.val + 1) * (wmax + 1) = q.val * (wmax + 1) + (wmax + 1) := by ring
      nlinarith
    let pick : Fin (2 * 2 ^ wmax + 5) → {x : Fin L // x ∈ W} := fun q =>
      let off := Classical.choose (hno (q.val * (wmax + 1)) (hst_fn q))
      ⟨⟨q.val * (wmax + 1) + off.val, by have := off.isLt; have := hst_fn q; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hno (q.val * (wmax + 1)) (hst_fn q))⟩⟩
    have hinj : Function.Injective pick := by
      intro q₁ q₂ heq
      have hv : (pick q₁).1.val = (pick q₂).1.val := congr_arg (fun y => y.1.val) heq
      dsimp only [pick] at hv
      set o1 := Classical.choose (hno (q₁.val * (wmax + 1)) (hst_fn q₁))
      set o2 := Classical.choose (hno (q₂.val * (wmax + 1)) (hst_fn q₂))
      have hd1 : (q₁.val * (wmax + 1) + o1.val) / (wmax + 1) = q₁.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt o1.isLt, zero_add]
      have hd2 : (q₂.val * (wmax + 1) + o2.val) / (wmax + 1) = q₂.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt o2.isLt, zero_add]
      exact Fin.ext (by rw [← hd1, hv, hd2])
    have hle := Fintype.card_le_of_injective pick hinj
    simpa [Fintype.card_coe] using hle
  -- 4. Collapse all interior walls `1 ≤ m ≤ W.card - 2` to `W_rest` by strong induction on total potential!
  let interiorPot (z : Fin L → ZipSym) : ℕ :=
    ∑ m : Fin W.card,
      if hm : 0 < m.val ∧ m.val + 1 < W.card then
        wallPot z (p ⟨m.val - 1, by omega⟩) (p m) (p ⟨m.val + 1, hm.2⟩)
      else 0
  have hcollapse : ∀ N : ℕ, ∀ z : Fin L → ZipSym, interiorPot z = N → φ z ≠ 0 →
      ∃ z' : Fin L → ZipSym, φ z' ≠ 0 ∧
        ∀ m : Fin W.card, 0 < m.val → m.val + 1 < W.card → isRestWall (z' (p m)) = true := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro z hN hz
      by_cases hall_rest : ∀ m : Fin W.card, 0 < m.val → m.val + 1 < W.card → isRestWall (z (p m)) = true
      · exact ⟨z, hz, hall_rest⟩
      · push Not at hall_rest
        rcases hall_rest with ⟨m₀, hm0_lo, hm0_hi, hact0⟩
        have hact0' : isRestWall (z (p m₀)) = false := by
          cases h : isRestWall (z (p m₀)); rfl; exact absurd h hact0
        let mL : Fin W.card := ⟨m₀.val - 1, by omega⟩
        let mR : Fin W.card := ⟨m₀.val + 1, hm0_hi⟩
        have hmask_z := zipGroundState_mask hφ hz
        obtain ⟨i, hi, c, d, hbwd, hdec, hi_lo, hi_hi, h_pL_fix, hL_i, hR_i, hL_i1, hR_i1⟩ :=
          activeWall_bwd_step (zipGroundState_allowed hφ hz) (p mL) (p m₀) (p mR)
            (by simpa [mL, show m₀.val - 1 + 1 = m₀.val by omega] using hp_gap_lo mL (by dsimp [mL]; omega))
            (hp_gap_lo m₀ hm0_hi)
            (by rw [hmask_z, hp_mask]) hact0'
            (by rw [hmask_z, hp_mask]) (by rw [hmask_z, hp_mask])
            (fun k hk1 hk2 => by
              rw [hmask_z]; exact hp_body mL (by dsimp [mL]; omega) k hk1 (by simpa [mL, show m₀.val - 1 + 1 = m₀.val by omega] using hk2))
            (fun k hk1 hk2 => by rw [hmask_z]; exact hp_body m₀ hm0_hi k hk1 hk2)
        let z' := setTwoSym z i hi c d
        have hz' : φ z' ≠ 0 := zipGroundState_bwd hφ hz i hi hbwd
        -- Every OTHER interior wall `m ≠ m₀` has IDENTICAL `wallPot`!
        have hother : ∀ m : Fin W.card, m ≠ m₀ →
            (if hm : 0 < m.val ∧ m.val + 1 < W.card then
              wallPot z' (p ⟨m.val - 1, by omega⟩) (p m) (p ⟨m.val + 1, hm.2⟩) else 0) =
            (if hm : 0 < m.val ∧ m.val + 1 < W.card then
              wallPot z (p ⟨m.val - 1, by omega⟩) (p m) (p ⟨m.val + 1, hm.2⟩) else 0) := by
          intro m hne
          by_cases hm : 0 < m.val ∧ m.val + 1 < W.card
          · simp only [hm]
            let pmL := p ⟨m.val - 1, by omega⟩
            let pm := p m
            let pmR := p ⟨m.val + 1, hm.2⟩
            have hgap1 : pmL.val < pm.val := p.lt_iff_lt.mpr (by show m.val - 1 < m.val; omega)
            have hgap2 : pm.val < pmR.val := p.lt_iff_lt.mpr (by show m.val < m.val + 1; omega)
            have hne_val : m.val ≠ m₀.val := fun e => hne (Fin.ext e)
            have hw_eq : z' pm = z pm := by
              by_cases h1 : pm = i
              · dsimp only [z']; rw [h1, setTwoSym_first]
                by_cases hlt : m.val < m₀.val
                · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                  have heq_pL : i.val = (p mL).val := by rw [← h1]; omega
                  exact h_pL_fix heq_pL
                · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                  rw [h1] at hge_pR; omega
              · by_cases h2 : pm = ⟨i.val + 1, hi⟩
                · exfalso
                  rcases lt_or_gt_of_ne hne_val with hlt | hgt
                  · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                    rw [h2] at hle_pL; dsimp at hle_pL; omega
                  · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                    rw [h2] at hge_pR; dsimp at hge_pR; omega
                · exact setTwoSym_other z i hi c d h1 h2
            refine wallPot_eq_of_no_zone_touch z z' pmL pm pmR hgap1 hgap2 hw_eq ?_ ?_
            · intro k hk1 hk2
              by_cases h1 : k = i
              · subst k; right
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                  omega
                · have hge_w : (p m₀).val ≤ pmL.val := p.le_iff_le.mpr (by show m₀.val ≤ m.val - 1; omega)
                  dsimp only [z']; rw [setTwoSym_first]; exact hR_i (by omega) (by omega)
              · by_cases h2 : k = ⟨i.val + 1, hi⟩
                · subst h2; dsimp at hk1 hk2; right
                  rcases lt_or_gt_of_ne hne_val with hlt | hgt
                  · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                    omega
                  · have hge_w : (p m₀).val ≤ pmL.val := p.le_iff_le.mpr (by show m₀.val ≤ m.val - 1; omega)
                    dsimp only [z']; rw [setTwoSym_second]; exact hR_i1 (by omega) (by omega)
                · exact Or.inl (setTwoSym_other z i hi c d h1 h2)
            · intro k hk1 hk2
              by_cases h1 : k = i
              · subst k; right
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have hle_w : pmR.val ≤ (p m₀).val := p.le_iff_le.mpr (by show m.val + 1 ≤ m₀.val; omega)
                  have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                  by_cases heq_pL : i.val = (p mL).val
                  · by_cases hm_adj : m.val = m₀.val - 1
                    · have hpm_eq : pm = p mL := congr_arg p (Fin.ext hm_adj)
                      rw [hpm_eq] at hk1; omega
                    · have hpmR_le : pmR.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val + 1 ≤ m₀.val - 1; omega)
                      omega
                  · dsimp only [z']; rw [setTwoSym_first]; exact hL_i (by omega) (by omega)
                · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                  omega
              · by_cases h2 : k = ⟨i.val + 1, hi⟩
                · subst h2; dsimp at hk1 hk2; right
                  rcases lt_or_gt_of_ne hne_val with hlt | hgt
                  · have hle_w : pmR.val ≤ (p m₀).val := p.le_iff_le.mpr (by show m.val + 1 ≤ m₀.val; omega)
                    dsimp only [z']; rw [setTwoSym_second]; exact hL_i1 (by omega) (by omega)
                  · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                    omega
                · exact Or.inl (setTwoSym_other z i hi c d h1 h2)
          · simp [hm]
        have hlt_pot : interiorPot z' < interiorPot z := by
          apply Finset.sum_lt_sum
          · intro m _
            by_cases hm : m = m₀
            · subst hm; simp only [hm0_lo, hm0_hi, and_self, ↓reduceDIte]; exact le_of_lt hdec
            · exact le_of_eq (hother m hm)
          · refine ⟨m₀, Finset.mem_univ _, ?_⟩
            simp only [hm0_lo, hm0_hi, and_self, ↓reduceDIte]; exact hdec
        exact ih (interiorPot z') (by omega) z' rfl hz'
  obtain ⟨zStar, hzStar, hrest_int⟩ := hcollapse (interiorPot z₀) z₀ rfl hz₀
  -- 5. Extract wall types `τ(m)` for every interior wall `1 ≤ m ≤ W.card - 2`!
  have hwall_type : ∀ m : Fin W.card, 0 < m.val → m.val + 1 < W.card →
      ∃ τ : WallType, zStar (p m) = Sum.inl (.rest τ) := by
    intro m hm1 hm2
    have hr := hrest_int m hm1 hm2
    cases h : zStar (p m) with
    | inr _ => rw [h] at hr; simp [isRestWall] at hr
    | inl w => rw [h] at hr; cases w <;> simp [isRestWall] at hr; exact ⟨_, rfl⟩
  let τAt (m : ℕ) (hm1 : 0 < m) (hm2 : m + 1 < W.card) : WallType :=
    Classical.choose (hwall_type ⟨m, by omega⟩ hm1 hm2)
  have hτAt_spec : ∀ m (hm1 : 0 < m) (hm2 : m + 1 < W.card),
      zStar (p ⟨m, by omega⟩) = Sum.inl (.rest (τAt m hm1 hm2)) := fun m hm1 hm2 =>
    Classical.choose_spec (hwall_type ⟨m, by omega⟩ hm1 hm2)
  -- 6. Every interior segment `S_s = (p s, p (s + 1))` (`1 ≤ s ≤ W.card - 3`) is pure `uCell`!
  have hseg_pure : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card),
      rightPar (τAt s (by omega) (by omega)) = leftPar (τAt (s + 1) (by omega) (by omega)) ∧
      ∀ k : Fin L, (p ⟨s, by omega⟩).val < k.val → k.val < (p ⟨s + 1, by omega⟩).val →
        ∃ u : Bool, zStar k = Sum.inr (.uCell (rightPar (τAt s (by omega) (by omega))) u) := by
    intro s hs1 hs2
    exact segment_pure_u_of_rest_walls (zipGroundState_allowed hφ hzStar)
      (p ⟨s, by omega⟩) (p ⟨s + 1, by omega⟩) (hp_gap_lo ⟨s, by omega⟩ (by dsimp; omega))
      (τAt s (by omega) (by omega)) (τAt (s + 1) (by omega) (by omega))
      (hτAt_spec s (by omega) (by omega)) (hτAt_spec (s + 1) (by omega) (by omega))
      (fun k hk1 hk2 => by rw [zipGroundState_mask hφ hzStar]; exact hp_body ⟨s, by omega⟩ (by dsimp; omega) k hk1 hk2)
  -- Extract bit function `segBit s r` for interior segment `1 ≤ s ≤ W.card - 3`!
  let segWidth (s : ℕ) (hs2 : s + 1 < W.card) : ℕ :=
    (p ⟨s + 1, hs2⟩).val - (p ⟨s, by omega⟩).val - 1
  let segBit (s : ℕ) (r : ℕ) : Bool :=
    if hs : 1 ≤ s ∧ s + 2 < W.card then
      if hr : r < (p ⟨s + 1, by omega⟩).val - (p ⟨s, by omega⟩).val - 1 then
        match zStar ⟨(p ⟨s, by omega⟩).val + 1 + r, by have := (p ⟨s + 1, by omega⟩).isLt; omega⟩ with
        | Sum.inr (.uCell _ u) => u
        | _ => false
      else false
    else false
  have hsegBit_eq : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card) r (hr : r < segWidth s (by omega)),
      zStar ⟨(p ⟨s, by omega⟩).val + 1 + r, by have := (p ⟨s + 1, by omega⟩).isLt; dsimp only [segWidth] at hr; omega⟩ =
        Sum.inr (.uCell (rightPar (τAt s (by omega) (by omega))) (segBit s r)) := by
    intro s hs1 hs2 r hr
    obtain ⟨_, hallU⟩ := hseg_pure s hs1 hs2
    obtain ⟨u, hzu⟩ := hallU ⟨(p ⟨s, by omega⟩).val + 1 + r, by have := (p ⟨s + 1, by omega⟩).isLt; dsimp only [segWidth] at hr; omega⟩
      (by dsimp; omega) (by dsimp only [segWidth] at hr; dsimp; omega)
    have hsb : segBit s r = u := by
      simp only [segBit, hs1, hs2, and_self, ↓reduceDIte,
        show r < (p ⟨s + 1, by omega⟩).val - (p ⟨s, by omega⟩).val - 1 from hr, hzu]
    rw [hsb]; exact hzu
  -- 7. Forward zipper verification on every interior wall `2 ≤ m ≤ W.card - 3`!
  have hwall_check : ∀ m (hm1 : 2 ≤ m) (hm2 : m + 2 < W.card),
      segWidth (m - 1) (by omega) = segWidth m (by omega) ∧
      (∀ j, j < segWidth (m - 1) (by omega) →
        segBit m j = xor (segBit (m - 1) (segWidth (m - 1) (by omega) - 1 - j))
          (localCar (τAt m (by omega) (by omega))
            (fun d => segBit (m - 1) (segWidth (m - 1) (by omega) - 1 - d)) j)) ∧
      localCar (τAt m (by omega) (by omega))
        (fun d => segBit (m - 1) (segWidth (m - 1) (by omega) - 1 - d))
        (segWidth (m - 1) (by omega)) = false := by
    intro m hm1 hm2
    have hparL := (hseg_pure (m - 1) (by omega) (by omega)).1
    have hparR := (hseg_pure m (by omega) hm2).1
    have hm_sub : m - 1 + 1 = m := by omega
    have hparL' : rightPar (τAt (m - 1) (by omega) (by omega)) = leftPar (τAt m (by omega) (by omega)) := by
      simpa [hm_sub] using hparL
    have hfv := forward_zipper_verify hφ zStar hzStar
      (p ⟨m - 1, by omega⟩) (p ⟨m, by omega⟩) (p ⟨m + 1, by omega⟩)
      (by simpa [hm_sub] using hp_gap_lo ⟨m - 1, by omega⟩ (by dsimp; omega))
      (hp_gap_lo ⟨m, by omega⟩ (by dsimp; omega))
      (τAt (m - 1) (by omega) (by omega)) (τAt m (by omega) (by omega)) (τAt (m + 1) (by omega) (by omega))
      (hτAt_spec (m - 1) (by omega) (by omega))
      (hτAt_spec m (by omega) (by omega))
      (hτAt_spec (m + 1) (by omega) (by omega))
      hparL' hparR
      (fun d => segBit (m - 1) (segWidth (m - 1) (by omega) - 1 - d))
      (fun r => segBit m r)
      (fun d hd => by
        have hw_eq : (p ⟨m, by omega⟩).val - (p ⟨m - 1, by omega⟩).val - 1 = segWidth (m - 1) (by omega) := by
          simp [segWidth, hm_sub]
        have hgap := hp_gap_lo ⟨m - 1, by omega⟩ (by dsimp; omega)
        simp only [hm_sub] at hgap
        have hr : segWidth (m - 1) (by omega) - 1 - d < segWidth (m - 1) (by omega) := by omega
        have hsb := hsegBit_eq (m - 1) (by omega) (by omega) (segWidth (m - 1) (by omega) - 1 - d) hr
        rw [hparL'] at hsb
        have e : (⟨(p ⟨m - 1, by omega⟩).val + 1 + (segWidth (m - 1) (by omega) - 1 - d),
            by have := (p ⟨m, by omega⟩).isLt; omega⟩ : Fin L) =
            ⟨(p ⟨m, by omega⟩).val - 1 - d, by have := (p ⟨m, by omega⟩).isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rwa [e] at hsb)
      (fun r hr => hsegBit_eq m (by omega) hm2 r hr)
    have hw_eq : (p ⟨m, by omega⟩).val - (p ⟨m - 1, by omega⟩).val - 1 = segWidth (m - 1) (by omega) := by
      simp [segWidth, hm_sub]
    simpa [segWidth, hw_eq] using hfv
  -- 8. All interior segments `1 ≤ s ≤ W.card - 3` share the SAME width `w := segWidth 1` with `1 ≤ w ≤ wmax`!
  let w := segWidth 1 (by omega)
  have hw_lo : 1 ≤ w := by
    have := hp_gap_lo ⟨1, by omega⟩ (by dsimp; omega); dsimp [w, segWidth] at this ⊢; omega
  have hw_hi : w ≤ wmax := by
    have := hp_gap_hi ⟨1, by omega⟩ (by dsimp; omega); dsimp [w, segWidth] at this ⊢; omega
  have hsegW_eq : ∀ {a b} {ha hb}, a = b → segWidth a ha = segWidth b hb := by
    rintro a _ _ _ rfl; rfl
  have hwidth_const : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card), segWidth s (by omega) = w := by
    intro s hs1 hs2
    have haux : ∀ d (hd : 1 + d + 2 < W.card), segWidth (1 + d) (by omega) = w := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep := (hwall_check (1 + d + 1) (by omega) (by omega)).1
        rw [hsegW_eq (a := 1 + d + 1 - 1) (b := 1 + d) (hb := by omega) (by omega)] at hstep
        rw [hsegW_eq (a := 1 + (d + 1)) (b := 1 + d + 1) (hb := by omega) (by omega), ← hstep]
        exact hprev
    rw [hsegW_eq (a := s) (b := 1 + (s - 1)) (hb := by omega) (by omega)]
    exact haux (s - 1) (by omega)
  -- 9. Define canonical counter value `segVal s < 2 ^ w` for each interior segment `1 ≤ s ≤ W.card - 3`!
  let segBits (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card) : Fin w → Bool :=
    fun j =>
      if rightPar (τAt s (by omega) (by omega)) then segBit s j.val
      else segBit s (w - 1 - j.val)
  let segVal (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card) : ℕ :=
    bitsToNat (segBits s hs1 hs2)
  -- Strict wall alternation: `τAt (m + 1) = !(τAt m)` for `1 ≤ m ≤ W.card - 3`!
  have hτ_alt : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card),
      τAt (s + 1) (by omega) (by omega) = !(τAt s (by omega) (by omega)) := by
    intro s hs1 hs2
    have hp := (hseg_pure s hs1 hs2).1
    cases h1 : τAt s (by omega) (by omega) <;> cases h2 : τAt (s + 1) (by omega) (by omega) <;>
      (rw [h1, h2] at hp; simp [rightPar, leftPar] at hp ⊢)
  -- Single-wall value transition: `.wallR` (`true`) increments `segVal` by `+1`; `.wallL` (`false`) preserves `segVal`!
  have hval_step : ∀ m (hm1 : 2 ≤ m) (hm2 : m + 2 < W.card),
      segVal m (by omega) hm2 =
        segVal (m - 1) (by omega) (by omega) + (if τAt m (by omega) (by omega) then 1 else 0) := by
    intro m hm1 hm2
    obtain ⟨_, hbits_m, hno_ovf⟩ := hwall_check m hm1 hm2
    have hwm1 : segWidth (m - 1) (by omega) = w := hwidth_const (m - 1) (by omega) (by omega)
    rw [hwm1] at hbits_m hno_ovf
    have hτ_prev : τAt m (by omega) (by omega) = !(τAt (m - 1) (by omega) (by omega)) := by
      simpa [show m - 1 + 1 = m by omega] using hτ_alt (m - 1) (by omega) (by omega)
    cases hτm : τAt m (by omega) (by omega)
    · -- `.wallL` (`false`): `τAt (m - 1) = true`, `segVal m = segVal (m - 1)`!
      have hτp : τAt (m - 1) (by omega) (by omega) = true := by
        rw [hτm] at hτ_prev; cases h : τAt (m - 1) (by omega) (by omega) <;> simp [h] at hτ_prev ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      dsimp only [segVal]; congr 1; funext j
      simp only [segBits, hτm, hτp, rightPar, Bool.false_eq_true, ↓reduceIte]
      have hb := hbits_m (w - 1 - j.val) (by omega)
      rw [hτm, localCar_wallL, Bool.xor_false] at hb
      simpa [show w - 1 - (w - 1 - j.val) = j.val by omega] using hb
    · -- `.wallR` (`true`): `τAt (m - 1) = false`, `segVal m = segVal (m - 1) + 1`!
      have hτp : τAt (m - 1) (by omega) (by omega) = false := by
        rw [hτm] at hτ_prev; cases h : τAt (m - 1) (by omega) (by omega) <;> simp [h] at hτ_prev ⊢
      simp only [↓reduceIte]
      dsimp only [segVal]
      let bL : Fin w → Bool := segBits (m - 1) (by omega) (by omega)
      let bR : Fin w → Bool := segBits m (by omega) hm2
      let car : Fin w → Bool := fun j => localCar true (fun d => segBit (m - 1) (w - 1 - d)) j.val
      have hbL_eq : ∀ j : Fin w, bL j = segBit (m - 1) (w - 1 - j.val) := by
        intro j; simp [bL, segBits, hτp, rightPar]
      have hbR_eq : ∀ j : Fin w, bR j = segBit m j.val := by
        intro j; simp [bR, segBits, hτm, rightPar]
      refine bitsToNat_succ_of_not_all_true bL bR car ?_ ?_ ?_
      · intro t
        simp only [car, localCar_wallR_iff]
        constructor
        · intro hall u hu; rw [hbL_eq]; exact hall u.val hu
        · intro hall u hu; have := hall ⟨u, by omega⟩ hu; rwa [hbL_eq] at this
      · intro t
        rw [hbR_eq, hbL_eq]
        simpa [car, hτm] using hbits_m t.val t.isLt
      · intro hall
        have htrue : localCar true (fun d => segBit (m - 1) (w - 1 - d)) w = true := by
          rw [localCar_wallR_iff]
          intro u hu; have := hall ⟨u, hu⟩; rwa [hbL_eq] at this
        rw [hτm] at hno_ovf; rw [htrue] at hno_ovf; cases hno_ovf
  -- 10. Every pair of consecutive interior walls increments `segVal` by `+1`: after `2^w` pairs, contradiction!
  have hsegVal_eq : ∀ {a b} {ha1 ha2 hb1 hb2}, a = b → segVal a ha1 ha2 = segVal b hb1 hb2 := by
    rintro a _ _ _ _ _ rfl; rfl
  have htwo_step : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 4 < W.card),
      segVal (s + 2) (by omega) (by omega) = segVal s hs1 (by omega) + 1 := by
    intro s hs1 hs2
    have h1 := hval_step (s + 1) (by omega) (by omega)
    have h2 := hval_step (s + 2) (by omega) (by omega)
    have halt := hτ_alt (s + 1) (by omega) (by omega)
    rw [hsegVal_eq (a := s + 1 - 1) (b := s) (ha1 := by omega) (ha2 := by omega) (hb1 := hs1) (hb2 := by omega) (by omega)] at h1
    rw [hsegVal_eq (a := s + 2 - 1) (b := s + 1) (ha1 := by omega) (ha2 := by omega) (hb1 := by omega) (hb2 := by omega) (by omega)] at h2
    rw [h2, h1, halt]
    cases τAt (s + 1) (by omega) (by omega) <;> simp
  have hgrow : ∀ k (hk : k ≤ 2 ^ w),
      segVal (1 + 2 * k) (by omega) (by
        have hpow : 2 ^ w ≤ 2 ^ wmax := Nat.pow_le_pow_right (by omega) hw_hi
        omega) = segVal 1 le_rfl (by omega) + k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (hsegVal_eq (a := 1 + 2 * 0) (b := 1) (ha1 := by omega) (ha2 := by omega)
        (hb1 := le_rfl) (hb2 := by omega) (by omega)).trans
        (Nat.add_zero (segVal 1 le_rfl (by omega))).symm
    | succ k ih =>
      intro hk
      have hpow : 2 ^ w ≤ 2 ^ wmax := Nat.pow_le_pow_right (by omega) hw_hi
      have hprev := ih (by omega)
      have hst := htwo_step (1 + 2 * k) (by omega) (by omega)
      rw [hsegVal_eq (a := 1 + 2 * (k + 1)) (b := 1 + 2 * k + 2) (ha1 := by omega) (ha2 := by omega) (hb1 := by omega) (hb2 := by omega) (by omega), hst, hprev]
      omega
  have hpow : 2 ^ w ≤ 2 ^ wmax := Nat.pow_le_pow_right (by omega) hw_hi
  have hfinal := hgrow (2 ^ w) le_rfl
  have hlt : segVal (1 + 2 * 2 ^ w) (by omega) (by omega) < 2 ^ w := bitsToNat_lt _
  omega


/-! ### Part 5: Inductive 1D Tetration Tower & Flagship Theorems -/

/-- Level-`t` 1D quantum open interaction on `ℂ^{d_t}`, obtained by iterating `maskLiftOp`
    `t` times starting from the sharp `k`-state directed-path diagonal Hamiltonian (`k ≥ 2`). -/
noncomputable def iter1DTower (k : ℕ) (hk : 2 ≤ k) : ℕ → Σ d : ℕ, TwoQuditOp d
  | 0 => ⟨k, diagOpQ (Classical.choose (diag_1d_open_cutoff_sharp (by omega : 1 ≤ k)))⟩
  | t + 1 => ⟨liftDim (iter1DTower k hk t).1, maskLiftOp (iter1DTower k hk t).2⟩

lemma iter1DTower_posSemidef (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (iter1DTower k hk t).2.PosSemidef := by
  induction t with
  | zero => exact posSemidef_diagOpQ _
  | succ t ih => exact posSemidef_maskLiftOp ih

lemma iter1DTower_dim_ge_two (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    2 ≤ (iter1DTower k hk t).1 := by
  induction t with
  | zero => exact hk
  | succ t ih => simp only [iter1DTower, liftDim]; omega

lemma iter1DTower_dim_le (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (iter1DTower k hk t).1 ≤ 306 ^ t * k := by
  induction t with
  | zero => simp [iter1DTower]
  | succ t ih =>
    have hge := iter1DTower_dim_ge_two k hk t
    simp only [iter1DTower, liftDim]
    have hstep : 30 + 276 * (iter1DTower k hk t).1 ≤ 306 * (iter1DTower k hk t).1 := by omega
    have hpow : 306 ^ (t + 1) * k = 306 * (306 ^ t * k) := by rw [pow_succ']; ring
    linarith

lemma two_le_towerFrom (t : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 ≤ towerFrom t k := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    unfold towerFrom
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ towerFrom t k := Nat.pow_le_pow_right (by omega) (by omega)

/-- Inductive lower & upper cutoff bounds for `iter1DTower k hk t`:
    at level `t`, the Hamiltonian is frustration-free at some `N ≥ towerFrom t k` and
    frustrated at some finite `M`. -/
theorem iter1DTower_ff_and_frust (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    ∃ N M : ℕ, towerFrom t k ≤ N ∧
      IsFF1DOpenQ (iter1DTower k hk t).2 N ∧
      ¬ IsFF1DOpenQ (iter1DTower k hk t).2 M := by
  induction t with
  | zero =>
    have hspec := Classical.choose_spec (diag_1d_open_cutoff_sharp (by omega : 1 ≤ k))
    exact ⟨k, k + 1, le_rfl, hspec.1, hspec.2⟩
  | succ t ih =>
    obtain ⟨N, M, hNt, hFF, hFrust⟩ := ih
    have hN2 : 2 ≤ N := le_trans (two_le_towerFrom t hk) hNt
    have hNM : N < M := by
      by_contra hle
      exact hFrust (isFF1DOpenQ_mono (by omega) hFF)
    have hM2 : 2 ≤ M := by omega
    let H := (iter1DTower k hk t).2
    have hHpsd : H.PosSemidef := iter1DTower_posSemidef k hk t
    refine ⟨cntLen N, (2 * 2 ^ (M - 1) + 5) * M, ?_, ?_, ?_⟩
    · unfold towerFrom
      exact le_trans (Nat.pow_le_pow_right (by omega) hNt) (cntLen_ge_pow (by omega))
    · exact isFF1DOpenQ_maskLiftOp_of_periodicMask (by omega)
        (by unfold cntSegs; have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega); omega)
        hHpsd hFF (exists_zipGroundState_counterMask (by omega))
    · refine not_isFF1DOpenQ_maskLiftOp hHpsd hFrust (fun mask hno => ?_)
      have hM_eq : M - 1 + 1 = M := by omega
      exact not_exists_zipGroundState_of_boundedRuns (wmax := M - 1) (by omega)
        (by rw [hM_eq]) mask (fun start hst => by
          rw [hM_eq] at hst
          obtain ⟨off, hoff⟩ := hno start hst
          exact ⟨⟨off.val, by omega⟩, hoff⟩)

/-- **Flagship Theorem 1 (1D Quantum Open Iterated-Exponential Cutoff)**:
    For every tower height `t`, base `k ≥ 2`, and qudit dimension `d ≥ 306^t · k`, there exists
    a translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite
    1D open frustration cutoff `M > towerFrom t k`. -/
theorem qudit_1d_open_iterated_exp_lower {t k d : ℕ} (hk : 2 ≤ k) (hd : 306 ^ t * k ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      towerFrom t k < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  let S := iter1DTower k hk t
  have hle : S.1 ≤ d := le_trans (iter1DTower_dim_le k hk t) hd
  have hpsd : S.2.PosSemidef := iter1DTower_posSemidef k hk t
  obtain ⟨N, M₀, hNt, hFF, hFrust⟩ := iter1DTower_ff_and_frust k hk t
  have hN2 : 2 ≤ N := le_trans (two_le_towerFrom t hk) hNt
  have hM2 : 2 ≤ M₀ := by
    by_contra hlt
    exact hFrust (isFF1DOpenQ_mono (by omega) hFF)
  let hPad := padTwoQuditOp hle S.2
  have hPad_psd : hPad.PosSemidef := posSemidef_padTwoQuditOp hle hpsd
  have hPad_FF : IsFF1DOpenQ hPad N := (isFF1DOpenQ_padTwoQuditOp_iff hle hpsd hN2).mpr hFF
  have hPad_Frust : ¬ IsFF1DOpenQ hPad M₀ := fun h => hFrust ((isFF1DOpenQ_padTwoQuditOp_iff hle hpsd hM2).mp h)
  obtain ⟨M, hNM, _, hMp, hMn⟩ := exists_exact_cutoff_of_mono (fun h => isFF1DOpenQ_mono h) hPad_FF hPad_Frust
  exact ⟨hPad, hPad_psd, M, lt_of_le_of_lt hNt hNM, hMp, hMn⟩

/-- **Flagship Theorem 2 (Explicit Double-Exponential `2^{2^{Ω(d)}}` 1D Quantum Open Cutoff)**:
    For all `d ≥ 2 · 306² = 187272`, there exists a 2-local PSD Hamiltonian on `ℂ^d` with exact
    finite 1D open frustration cutoff `M > 2 ^ (2 ^ (d / 306²))`. -/
theorem qudit_1d_open_double_exp_lower {d : ℕ} (hd : 2 * 306 ^ 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      2 ^ (2 ^ (d / 306 ^ 2)) < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  have hk : 2 ≤ d / 306 ^ 2 := by omega
  have hmul : 306 ^ 2 * (d / 306 ^ 2) ≤ d := Nat.mul_div_le d (306 ^ 2)
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ := qudit_1d_open_iterated_exp_lower (t := 2) hk hmul
  exact ⟨h, hpsd, M, by simpa [towerFrom] using hM, hMp, hMn⟩

/-- **Flagship Theorem 3 (Non-Elementary Tetration Tower `tower(Ω(log d))` in 1D Quantum Open Chains)**:
    For every height `t` and every qudit dimension `d ≥ 306^t · 2`, there exists a translation-invariant
    2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite 1D open frustration cutoff
    `M > tower (t + 1)` — strictly outgrowing every fixed-height exponential tower! -/
theorem qudit_1d_open_tower_lower {t d : ℕ} (hd : 306 ^ t * 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      tower (t + 1) < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ := qudit_1d_open_iterated_exp_lower (t := t) (k := 2) le_rfl hd
  rw [← tower_succ_eq_towerFrom_two t] at hM
  exact ⟨h, hpsd, M, hM, hMp, hMn⟩

/-- **Flagship Theorem 4 (Non-Elementary Tetration Tower Nilpotency Index for Graded Quadratic Algebras)**:
    For every height `t` and every generator count `d ≥ 306^t · 2`, there exists a graded quadratic
    algebra `A = T(ℂ^d) / ⟨R⟩` over `ℂ` that is finite-dimensional with exact nilpotency index
    `M > tower (t + 1)` (`dim A_{M-1} > 0` and `dim A_M = 0`). -/
theorem quadAlg_nilpotency_tower_lower {t d : ℕ} (hd : 306 ^ t * 2 ≤ d) :
    ∃ R : Submodule ℂ (TwoQudit d), ∃ M : ℕ,
      tower (t + 1) < M ∧
      0 < Module.finrank ℂ (QuadAlg R (M - 1)) ∧
      Module.finrank ℂ (QuadAlg R M) = 0 := by
  obtain ⟨h, _, M, hM, hMp, hMn⟩ := qudit_1d_open_tower_lower hd
  refine ⟨rowSpaceQ h, M, hM, ?_, ?_⟩
  · exact (isFF1DOpenQ_iff_finrank_quadAlg_pos h (M - 1)).mp hMp
  · by_contra hne
    exact hMn ((isFF1DOpenQ_iff_finrank_quadAlg_pos h M).mpr (Nat.pos_of_ne_zero hne))

/-- **Flagship Theorem 5 (2D Open Tetration Tower Corollary from 1D)**:
    Setting `hV = 0` lifts `qudit_1d_open_tower_lower` immediately to 2D open grids. -/
theorem qudit_2d_open_tower_lower_from_1d {t d : ℕ} (hd : 306 ^ t * 2 ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ ∃ M : ℕ,
      tower (t + 1) < M ∧ IsFF2DOpenQ hH hV (M - 1) ∧ ¬ IsFF2DOpenQ hH hV M := by
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ := qudit_1d_open_tower_lower hd
  have ht2 : 2 ≤ tower (t + 1) := by
    rw [tower_succ_eq_towerFrom_two]; exact two_le_towerFrom t le_rfl
  refine ⟨h, 0, hpsd, Matrix.PosSemidef.zero, M, hM, ?_, ?_⟩
  · exact (isFF2DOpenQ_zeroV_iff h (by omega)).mpr hMp
  · exact fun h2 => hMn ((isFF2DOpenQ_zeroV_iff h (by omega)).mp h2)

end PU2
