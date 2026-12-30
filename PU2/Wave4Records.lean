module

public import PU2.BonusScaling

@[expose] public section


/-!
# PU2.Wave4Records: Exponential `2^{Ω(d)}` 1D Periodic Lower Bounds via Universal `seamLift` & Wave 4 Breakthroughs

This module establishes major Wave 4 breakthroughs across 1D periodic and genuinely-2D small-`d`
open & periodic frustration-freeness cutoffs (pure kernel Lean 4 proofs, zero unverified escapes,
standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

## Part 1: Universal Black-Box Open-to-Periodic Lift (`seamLiftOp`) & Exponential `2^{Ω(d)}` 1D Periodic Cutoff
- **`seamLiftOp`**: Given ANY local dimension `d₀ ≥ 1` and ANY positive-semidefinite interaction
  `h : TwoQuditOp d₀`, constructs an explicit PSD two-qudit interaction
  `seamLiftOp h : TwoQuditOp (3 * d₀ + 2)` such that for **EVERY** ring length `L ≥ 2`:

    `IsFF1DPeriodicQ (seamLiftOp h) L ↔ IsFF1DOpenQ h (L - 1)`.

  Mechanism: three cell tags `0` (unswept), `1` (swept body), `2` (active wavefront) plus two seam
  markers `S` (idle) and `S'` (active). Rewrite rules `|S, C₀ x⟩ = |S', C₂ x⟩` and
  `|C₂ x, C₀ y⟩ = |C₁ x, C₂ y⟩` sweep a unique active wavefront around a single seam, while
  forbidding `(C₂ x, S)` kills every configuration with `≥ 2` seams by induction on the number
  of active seams `S'`.
- **`qudit_1d_periodic_exponential_lower`**: Applying `seamLiftOp` to `exp1DOp k` shatters Wave 3's
  `Ω(d² log d)` 1D periodic barrier (`PU2.BonusScaling`) and every polynomial `Ω(d^C)`, proving an
  explicit **exponential `2^{Ω(d)}`** 1D periodic cutoff for EVERY `d ≥ 98`.
- **`qudit_1d_periodic_exponential_with_open_sep`**: Taking the disjoint direct sum with
  `perQuadOp 1 1 (fun _ _ => 2)` proves **exponential `2^{Ω(d)}`** 1D periodic lower bounds
  **together with infinite 1D open-vs-periodic separation** (`∀ L, IsFF1DOpenQ h L`) for EVERY
  `d ≥ 101`.

## Part 2: Exact Genuinely-2D Classical Diagonal Open Cutoff `2 * d - 3` (`∀ d ≥ 4`)
- **`diag_2d_open_exact_linear_wang` / `diag_2d_open_small_d_records`**: Explicit genuinely-2D
  (`hH ≠ 0, hV ≠ 0`) classical diagonal interactions with exact finite 2D open cutoff `2 * d - 3`
  for every `d ≥ 4`, hitting the optimal Wang-tile bounds `d = 4 → 5`, `d = 5 → 7`, `d = 6 → 9`.

## Part 3: Genuinely-2D Qutrit (`d = 3`) Classical Diagonal 2D Periodic Cutoff `= 5` + Open Separation
- **`diag_2d_periodic_qutrit_lower_5_with_open_sep`**: Strictly beats the exact 1D classical
  diagonal periodic cutoff (`= 3`, `PU2.ClassicalPeriodic`) at qutrits (`d = 3`) via a genuinely-2D
  diagonal pair `(hH, hV)` that is 2D open FF for EVERY `L`, 2D periodic FF on `2 ≤ L < 5`
  (in fact all `2 ∣ L` and `3 ∣ L`), and 2D periodic frustrated at `5 × 5`.

## Part 4: Genuinely-2D `d = 5` Classical Diagonal 2D Periodic Cutoff `= 7` + Open Separation
- **`diag_2d_periodic_d5_lower_7_with_open_sep`**: Strictly beats the exact 1D classical
  diagonal periodic cutoff (`= 5`, `PU2.ClassicalPeriodic`) at `d = 5` via a genuinely-2D
  diagonal pair `(hH, hV)` that is 2D open FF for EVERY `L`, 2D periodic FF on `2 ≤ L < 7`
  (all `2 ∣ L`, `3 ∣ L`, and `5 ∣ L`), and 2D periodic frustrated at `7 × 7` via a 2-pattern local
  elimination and 11-orbit parity contradiction.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 0: PSD Sum, Pair-Embedding, Padding, and Disjoint Direct Sum Infrastructure -/

/-- For PSD operators `A, B`, `v ∈ ker(A + B) ↔ v ∈ ker A ∧ v ∈ ker B`. -/
lemma mem_opKerQ_add_iff {d : ℕ} {A B : TwoQuditOp d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : TwoQudit d) :
    v ∈ opKerQ (A + B) ↔ v ∈ opKerQ A ∧ v ∈ opKerQ B := by
  have hAB : (A + B).PosSemidef := hA.add hB
  change (A + B) *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ B *ᵥ v = 0
  rw [← hAB.dotProduct_mulVec_zero_iff, ← hA.dotProduct_mulVec_zero_iff,
      ← hB.dotProduct_mulVec_zero_iff]
  have hsplit : star v ⬝ᵥ ((A + B) *ᵥ v) =
      star v ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ (B *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hsplit]
  constructor
  · intro h0
    have hnnA := hA.dotProduct_mulVec_nonneg v
    have hnnB := hB.dotProduct_mulVec_nonneg v
    rw [Complex.le_def] at hnnA hnnB
    simp only [Complex.zero_re, Complex.zero_im] at hnnA hnnB
    have hre : (star v ⬝ᵥ (A *ᵥ v)).re + (star v ⬝ᵥ (B *ᵥ v)).re = 0 := by
      have := congr_arg Complex.re h0; simpa using this
    have hreA : (star v ⬝ᵥ (A *ᵥ v)).re = 0 := by linarith [hnnA.1, hnnB.1]
    have hreB : (star v ⬝ᵥ (B *ᵥ v)).re = 0 := by linarith [hnnA.1, hnnB.1]
    exact ⟨Complex.ext hreA hnnA.2.symm, Complex.ext hreB hnnB.2.symm⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2, add_zero]

/-- Finite sum of PSD operators is PSD. -/
lemma posSemidef_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → TwoQuditOp d)
    (hF : ∀ i ∈ s, (F i).PosSemidef) : (∑ i ∈ s, F i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Kernel of a finite sum of PSD operators is the intersection of kernels. -/
lemma mem_opKerQ_finset_sum_iff {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → TwoQuditOp d)
    (hF : ∀ i ∈ s, (F i).PosSemidef) (v : TwoQudit d) :
    v ∈ opKerQ (∑ i ∈ s, F i) ↔ ∀ i ∈ s, v ∈ opKerQ (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [opKerQ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,
        mem_opKerQ_add_iff (hF a (Finset.mem_insert_self a s))
          (posSemidef_finset_sum s F fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    simp [Finset.mem_insert]

/-- Exact kernel characterization for a single rank-1 operator `rankOneOpQ r`. -/
lemma mem_opKerQ_rankOneOpQ_iff {d : ℕ} (r v : TwoQudit d) :
    v ∈ opKerQ (rankOneOpQ r) ↔ star r ⬝ᵥ v = 0 := by
  have heq : rankOneOpQ r = sumRankOneOpQ (fun _ : Fin 1 => r) := by
    simp [sumRankOneOpQ]
  rw [heq, mem_opKerQ_sumRankOneOpQ_iff]
  constructor
  · intro h; exact h 0
  · intro h _; exact h

/-- Lift a two-qudit operator `h : TwoQuditOp d₀` onto a target pair of embeddings
    `fA, fB : Fin d₀ → Fin d` via `E * h * Eᴴ`. -/
def embedPairOp {d₀ d : ℕ} (fA fB : Fin d₀ → Fin d) (h : TwoQuditOp d₀) : TwoQuditOp d :=
  let E : Matrix (Fin d × Fin d) (Fin d₀ × Fin d₀) ℂ :=
    Matrix.of fun p q => if p = (fA q.1, fB q.2) then 1 else 0
  E * h * Eᴴ

lemma posSemidef_embedPairOp {d₀ d : ℕ} (fA fB : Fin d₀ → Fin d) {h : TwoQuditOp d₀}
    (hh : h.PosSemidef) : (embedPairOp fA fB h).PosSemidef :=
  Matrix.PosSemidef.mul_mul_conjTranspose_same hh _

lemma mem_opKerQ_embedPairOp_iff {d₀ d : ℕ} (fA fB : Fin d₀ → Fin d) {h : TwoQuditOp d₀}
    (hh : h.PosSemidef) (v : TwoQudit d) :
    v ∈ opKerQ (embedPairOp fA fB h) ↔ (fun q : Fin d₀ × Fin d₀ => v (fA q.1, fB q.2)) ∈ opKerQ h := by
  let E : Matrix (Fin d × Fin d) (Fin d₀ × Fin d₀) ℂ :=
    Matrix.of fun p q => if p = (fA q.1, fB q.2) then 1 else 0
  have hpsdE : (E * h * Eᴴ).PosSemidef := posSemidef_embedPairOp fA fB hh
  change (E * h * Eᴴ) *ᵥ v = 0 ↔ h *ᵥ (fun q => v (fA q.1, fB q.2)) = 0
  rw [← hpsdE.dotProduct_mulVec_zero_iff, ← hh.dotProduct_mulVec_zero_iff]
  have hEhv : Eᴴ *ᵥ v = fun q => v (fA q.1, fB q.2) := by
    ext q
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single (fA q.1, fB q.2)]
    · simp
    · intro p _ hp; simp [hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hquad : star v ⬝ᵥ ((E * h * Eᴴ) *ᵥ v) =
      star (Eᴴ *ᵥ v) ⬝ᵥ (h *ᵥ (Eᴴ *ᵥ v)) := by
    have h1 : (E * h * Eᴴ) *ᵥ v = E *ᵥ (h *ᵥ (Eᴴ *ᵥ v)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1]
    set u : TwoQudit d₀ := h *ᵥ (Eᴴ *ᵥ v)
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  rw [hquad, hEhv]

/-- Helper: cyclic index step `(i + k) % L`. -/
private def cycStep {L : ℕ} (hL : 0 < L) (i : Fin L) (k : ℕ) : Fin L :=
  ⟨(i.val + k) % L, Nat.mod_lt _ hL⟩

private lemma cycStep_zero {L : ℕ} (hL : 0 < L) (i : Fin L) : cycStep hL i 0 = i := by
  ext; simp [cycStep, Nat.mod_eq_of_lt i.isLt]

private lemma cycStep_add {L : ℕ} (hL : 0 < L) (i : Fin L) (a b : ℕ) :
    cycStep hL (cycStep hL i a) b = cycStep hL i (a + b) := by
  ext; simp [cycStep, Nat.mod_add_mod, add_assoc]

private lemma cycStep_L {L : ℕ} (hL : 0 < L) (i : Fin L) : cycStep hL i L = i := by
  ext; simp [cycStep, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma cycStep_one_ne {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    i ≠ cycStep (by omega) i 1 := by
  intro heq
  have hv := congr_arg Fin.val heq
  dsimp [cycStep] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = L := by omega
    rw [this, Nat.mod_self] at hv; omega

private def cycDist {L : ℕ} (p j : Fin L) : ℕ :=
  (j.val + L - p.val) % L

private lemma cycDist_lt {L : ℕ} (hL : 0 < L) (p j : Fin L) : cycDist p j < L :=
  Nat.mod_lt _ hL

private lemma cycDist_self {L : ℕ} (p : Fin L) : cycDist p p = 0 := by
  have hp := p.isLt
  simp [cycDist, show p.val + L - p.val = L by omega]

private lemma cycDist_cycStep {L : ℕ} (hL : 0 < L) (p : Fin L) (k : ℕ) :
    cycDist p (cycStep hL p k) = k % L := by
  dsimp [cycDist, cycStep]
  have hp := p.isLt
  have h1 : ((p.val + k) % L + L - p.val) % L = ((p.val + k) % L + (L - p.val)) % L := by
    congr 1; omega
  rw [h1, Nat.mod_add_mod]
  have h2 : p.val + k + (L - p.val) = k + L := by omega
  rw [h2, Nat.add_mod_right]

private lemma cycStep_cycDist {L : ℕ} (hL : 0 < L) (p j : Fin L) :
    cycStep hL p (cycDist p j) = j := by
  ext; dsimp [cycStep, cycDist]
  have hp := p.isLt; have hj := j.isLt
  rw [Nat.add_mod_mod]
  have h1 : p.val + (j.val + L - p.val) = j.val + L := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma cycDist_eq_zero_iff {L : ℕ} (hL : 0 < L) (p j : Fin L) :
    cycDist p j = 0 ↔ j = p := by
  constructor
  · intro h; rw [← cycStep_cycDist hL p j, h, cycStep_zero]
  · rintro rfl; exact cycDist_self j

private lemma cycDist_succ {L : ℕ} (hL : 0 < L) (p i : Fin L) :
    cycDist p (cycStep hL i 1) = (cycDist p i + 1) % L := by
  have hi : i = cycStep hL p (cycDist p i) := (cycStep_cycDist hL p i).symm
  conv_lhs => rw [hi, cycStep_add, cycDist_cycStep]

private lemma cycStep_inj_of_lt {L : ℕ} (hL : 0 < L) (p : Fin L) {a b : ℕ}
    (ha : a < L) (hb : b < L) (h : cycStep hL p a = cycStep hL p b) : a = b := by
  have h1 := congr_arg (cycDist p) h
  rw [cycDist_cycStep, cycDist_cycStep, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

/-- General PSD padding of `h : TwoQuditOp d₁` to `TwoQuditOp d₂` (`d₁ ≤ d₂`). -/
def padOpQ {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : TwoQuditOp d₁) : TwoQuditOp d₂ :=
  embedPairOp (Fin.castLE hd) (Fin.castLE hd) h +
  diagOpQ (fun a b : Fin d₂ => decide (a.val < d₁ ∧ b.val < d₁))

lemma posSemidef_padOpQ {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {h : TwoQuditOp d₁} (hh : h.PosSemidef) :
    (padOpQ hd h).PosSemidef :=
  (posSemidef_embedPairOp _ _ hh).add (posSemidef_diagOpQ _)

lemma mem_opKerQ_padOpQ_iff {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {h : TwoQuditOp d₁} (hh : h.PosSemidef)
    (v : TwoQudit d₂) :
    v ∈ opKerQ (padOpQ hd h) ↔
      (fun q : Fin d₁ × Fin d₁ => v (Fin.castLE hd q.1, Fin.castLE hd q.2)) ∈ opKerQ h ∧
      (∀ a b : Fin d₂, ¬ (a.val < d₁ ∧ b.val < d₁) → v (a, b) = 0) := by
  rw [padOpQ, mem_opKerQ_add_iff (posSemidef_embedPairOp _ _ hh) (posSemidef_diagOpQ _),
      mem_opKerQ_embedPairOp_iff _ _ hh, mem_opKerQ_diagOpQ_iff]
  simp [decide_eq_false_iff_not]

lemma isFF1DOpenQ_padOpQ_iff {d₁ d₂ L : ℕ} (hd : d₁ ≤ d₂) {h : TwoQuditOp d₁} (hh : h.PosSemidef)
    (hL : 2 ≤ L) :
    IsFF1DOpenQ (padOpQ hd h) L ↔ IsFF1DOpenQ h L := by
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hkill : ∀ (s : Fin L → Fin d₂), (∃ j : Fin L, d₁ ≤ (s j).val) → ψ s = 0 := by
      intro s ⟨j, hj⟩
      by_cases hlt : j.val + 1 < L
      · have hne : j ≠ ⟨j.val + 1, hlt⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hk := ((applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne ψ).mp (hsat j hlt)) s
        have h0 := ((mem_opKerQ_padOpQ_iff hd hh _).mp hk).2 (s j) (s ⟨j.val + 1, hlt⟩) (fun hc => by omega)
        simpa [sliceQ, setTwoQ_self] using h0
      · have hjpos : 0 < j.val := by omega
        let j0 : Fin L := ⟨j.val - 1, by omega⟩
        have hj0 : j0.val + 1 < L := by dsimp [j0]; omega
        have heq : (⟨j0.val + 1, hj0⟩ : Fin L) = j := Fin.ext (by dsimp [j0]; omega)
        have hne : j0 ≠ ⟨j0.val + 1, hj0⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hk := ((applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne ψ).mp (hsat j0 hj0)) s
        have h0 := ((mem_opKerQ_padOpQ_iff hd hh _).mp hk).2 (s j0) (s ⟨j0.val + 1, hj0⟩)
          (fun hc => by rw [heq] at hc; omega)
        simpa [sliceQ, setTwoQ_self] using h0
    let φ : QState d₁ (Fin L) := fun s => ψ (fun j => Fin.castLE hd (s j))
    have hφ : φ ≠ 0 := by
      intro h0; apply hψ; ext s
      by_cases hall : ∀ j : Fin L, (s j).val < d₁
      · simpa [φ] using congr_fun h0 (fun j => ⟨(s j).val, hall j⟩)
      · push Not at hall; exact hkill s hall
    refine ⟨φ, hφ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
    have hk := ((applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne ψ).mp (hsat i hi)) (fun j => Fin.castLE hd (t j))
    have h1 := ((mem_opKerQ_padOpQ_iff hd hh _).mp hk).1
    convert h1 using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext j; simp only [setTwoQ]; split_ifs <;> rfl
  · rintro ⟨φ, hφ, hsat⟩
    classical
    let ψ : QState d₂ (Fin L) := fun s =>
      if hall : ∀ j : Fin L, (s j).val < d₁ then φ (fun j => ⟨(s j).val, hall j⟩) else 0
    have hψ : ψ ≠ 0 := by
      intro h0; apply hφ; ext s
      have hall : ∀ j : Fin L, (Fin.castLE hd (s j)).val < d₁ := fun j => (s j).isLt
      simpa [ψ, hall] using congr_fun h0 (fun j => Fin.castLE hd (s j))
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne]; intro t
    rw [mem_opKerQ_padOpQ_iff hd hh]
    refine ⟨?_, fun a b hab => ?_⟩
    · by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → (t j).val < d₁
      · have hd1 : 0 < d₁ := by
          by_contra h0; have hd0 : d₁ = 0 := by omega
          subst hd0; apply hφ; ext s; exact Fin.elim0 (s ⟨0, by omega⟩)
        let t' : Fin L → Fin d₁ := fun j => if hj : (t j).val < d₁ then ⟨(t j).val, hj⟩ else ⟨0, hd1⟩
        have hk := ((applyTwoSiteQ_eq_zero_iff h hne φ).mp (hsat i hi)) t'
        convert hk using 1; ext ⟨a, b⟩
        have hall : ∀ j : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ (Fin.castLE hd a) (Fin.castLE hd b) j).val < d₁ := by
          intro j; simp only [setTwoQ]; split_ifs with h1 h2
          · exact a.isLt
          · exact b.isLt
          · exact hrest j h1 h2
        simp only [sliceQ, ψ]
        split_ifs
        congr 1; funext j
        by_cases h1 : j = i
        · subst h1; simp [setTwoQ_first]
        · by_cases h2 : j = ⟨i.val + 1, hi⟩
          · subst h2; simp [setTwoQ_second _ hne]
          · simp [setTwoQ, h1, h2, t', hrest j h1 h2]
      · push Not at hrest; rcases hrest with ⟨j0, hj1, hj2, hjout⟩
        have hzero : (fun q : Fin d₁ × Fin d₁ =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (Fin.castLE hd q.1, Fin.castLE hd q.2)) = 0 := by
          ext ⟨a, b⟩
          have hnot : ¬ ∀ j : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ (Fin.castLE hd a) (Fin.castLE hd b) j).val < d₁ :=
            fun hall => by have := hall j0; simp [setTwoQ, hj1, hj2] at this; omega
          simp [sliceQ, ψ, hnot]
        rw [hzero]; exact (opKerQ h).zero_mem
    · have hnot : ¬ ∀ j : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b j).val < d₁ := fun hall =>
        hab ⟨by simpa [setTwoQ_first] using hall i, by simpa [setTwoQ_second _ hne] using hall ⟨i.val + 1, hi⟩⟩
      simp [sliceQ, ψ, hnot]

lemma isFF1DPeriodicQ_padOpQ_iff {d₁ d₂ L : ℕ} (hd : d₁ ≤ d₂) {h : TwoQuditOp d₁} (hh : h.PosSemidef)
    (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (padOpQ hd h) L ↔ IsFF1DPeriodicQ h L := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hkill : ∀ (s : Fin L → Fin d₂), (∃ j : Fin L, d₁ ≤ (s j).val) → ψ s = 0 := by
      intro s ⟨j, hj⟩
      let j' : Fin L := cycStep hLpos j 1
      have hne : j ≠ j' := cycStep_one_ne hL j
      have hk := ((applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne ψ).mp (hsat j)) s
      have h0 := ((mem_opKerQ_padOpQ_iff hd hh _).mp hk).2 (s j) (s j') (fun hc => by omega)
      simpa [sliceQ, setTwoQ_self] using h0
    let φ : QState d₁ (Fin L) := fun s => ψ (fun j => Fin.castLE hd (s j))
    have hφ : φ ≠ 0 := by
      intro h0; apply hψ; ext s
      by_cases hall : ∀ j : Fin L, (s j).val < d₁
      · simpa [φ] using congr_fun h0 (fun j => ⟨(s j).val, hall j⟩)
      · push Not at hall; exact hkill s hall
    refine ⟨φ, hφ, fun i => ?_⟩
    let i' : Fin L := cycStep hLpos i 1
    have hne : i ≠ i' := cycStep_one_ne hL i
    change applyTwoSiteQ h i i' φ = 0
    rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
    have hk := ((applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne ψ).mp (hsat i)) (fun j => Fin.castLE hd (t j))
    have h1 := ((mem_opKerQ_padOpQ_iff hd hh _).mp hk).1
    convert h1 using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext j; simp only [setTwoQ]; split_ifs <;> rfl
  · rintro ⟨φ, hφ, hsat⟩
    classical
    let ψ : QState d₂ (Fin L) := fun s =>
      if hall : ∀ j : Fin L, (s j).val < d₁ then φ (fun j => ⟨(s j).val, hall j⟩) else 0
    have hψ : ψ ≠ 0 := by
      intro h0; apply hφ; ext s
      have hall : ∀ j : Fin L, (Fin.castLE hd (s j)).val < d₁ := fun j => (s j).isLt
      simpa [ψ, hall] using congr_fun h0 (fun j => Fin.castLE hd (s j))
    refine ⟨ψ, hψ, fun i => ?_⟩
    let i' : Fin L := cycStep hLpos i 1
    have hne : i ≠ i' := cycStep_one_ne hL i
    change applyTwoSiteQ (padOpQ hd h) i i' ψ = 0
    rw [applyTwoSiteQ_eq_zero_iff (padOpQ hd h) hne]; intro t
    rw [mem_opKerQ_padOpQ_iff hd hh]
    refine ⟨?_, fun a b hab => ?_⟩
    · by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ i' → (t j).val < d₁
      · have hd1 : 0 < d₁ := by
          by_contra h0; have hd0 : d₁ = 0 := by omega
          subst hd0; apply hφ; ext s; exact Fin.elim0 (s ⟨0, by omega⟩)
        let t' : Fin L → Fin d₁ := fun j => if hj : (t j).val < d₁ then ⟨(t j).val, hj⟩ else ⟨0, hd1⟩
        have hk := ((applyTwoSiteQ_eq_zero_iff h hne φ).mp (hsat i)) t'
        convert hk using 1; ext ⟨a, b⟩
        have hall : ∀ j : Fin L, (setTwoQ t i i' (Fin.castLE hd a) (Fin.castLE hd b) j).val < d₁ := by
          intro j; simp only [setTwoQ]; split_ifs with h1 h2
          · exact a.isLt
          · exact b.isLt
          · exact hrest j h1 h2
        simp only [sliceQ, ψ]
        split_ifs
        congr 1; funext j
        by_cases h1 : j = i
        · subst h1; simp [setTwoQ_first]
        · by_cases h2 : j = i'
          · subst h2; simp [setTwoQ_second _ hne]
          · simp [setTwoQ, h1, h2, t', hrest j h1 h2]
      · push Not at hrest; rcases hrest with ⟨j0, hj1, hj2, hjout⟩
        have hzero : (fun q : Fin d₁ × Fin d₁ =>
            sliceQ ψ i i' t (Fin.castLE hd q.1, Fin.castLE hd q.2)) = 0 := by
          ext ⟨a, b⟩
          have hnot : ¬ ∀ j : Fin L, (setTwoQ t i i' (Fin.castLE hd a) (Fin.castLE hd b) j).val < d₁ :=
            fun hall => by have := hall j0; simp [setTwoQ, hj1, hj2] at this; omega
          simp [sliceQ, ψ, hnot]
        rw [hzero]; exact (opKerQ h).zero_mem
    · have hnot : ¬ ∀ j : Fin L, (setTwoQ t i i' a b j).val < d₁ := fun hall =>
        hab ⟨by simpa [setTwoQ_first] using hall i, by simpa [setTwoQ_second _ hne] using hall i'⟩
      simp [sliceQ, ψ, hnot]

/-- Disjoint direct sum of two PSD interactions `h₁ : TwoQuditOp d₁` and `h₂ : TwoQuditOp d₂`. -/
def directSumOpQ {d₁ d₂ : ℕ} (h₁ : TwoQuditOp d₁) (h₂ : TwoQuditOp d₂) : TwoQuditOp (d₁ + d₂) :=
  let embL : Fin d₁ → Fin (d₁ + d₂) := fun x => ⟨x.val, by omega⟩
  let embR : Fin d₂ → Fin (d₁ + d₂) := fun x => ⟨d₁ + x.val, by omega⟩
  embedPairOp embL embL h₁ + embedPairOp embR embR h₂ +
  diagOpQ (fun a b : Fin (d₁ + d₂) => decide ((a.val < d₁ ∧ b.val < d₁) ∨ (d₁ ≤ a.val ∧ d₁ ≤ b.val)))

lemma posSemidef_directSumOpQ {d₁ d₂ : ℕ} {h₁ : TwoQuditOp d₁} {h₂ : TwoQuditOp d₂}
    (hh₁ : h₁.PosSemidef) (hh₂ : h₂.PosSemidef) : (directSumOpQ h₁ h₂).PosSemidef :=
  ((posSemidef_embedPairOp _ _ hh₁).add (posSemidef_embedPairOp _ _ hh₂)).add (posSemidef_diagOpQ _)

lemma mem_opKerQ_directSumOpQ_iff {d₁ d₂ : ℕ} {h₁ : TwoQuditOp d₁} {h₂ : TwoQuditOp d₂}
    (hh₁ : h₁.PosSemidef) (hh₂ : h₂.PosSemidef) (v : TwoQudit (d₁ + d₂)) :
    v ∈ opKerQ (directSumOpQ h₁ h₂) ↔
      (fun q : Fin d₁ × Fin d₁ => v (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)) ∈ opKerQ h₁ ∧
      (fun q : Fin d₂ × Fin d₂ => v (⟨d₁ + q.1.val, by omega⟩, ⟨d₁ + q.2.val, by omega⟩)) ∈ opKerQ h₂ ∧
      (∀ a b : Fin (d₁ + d₂), ¬ ((a.val < d₁ ∧ b.val < d₁) ∨ (d₁ ≤ a.val ∧ d₁ ≤ b.val)) → v (a, b) = 0) := by
  rw [directSumOpQ,
      mem_opKerQ_add_iff ((posSemidef_embedPairOp _ _ hh₁).add (posSemidef_embedPairOp _ _ hh₂)) (posSemidef_diagOpQ _),
      mem_opKerQ_add_iff (posSemidef_embedPairOp _ _ hh₁) (posSemidef_embedPairOp _ _ hh₂),
      mem_opKerQ_embedPairOp_iff _ _ hh₁, mem_opKerQ_embedPairOp_iff _ _ hh₂,
      mem_opKerQ_diagOpQ_iff]
  simp [decide_eq_false_iff_not, and_assoc]

/-- Right summand lifts directly into `IsFF1DOpenQ (directSumOpQ h₁ h₂) L` for every `L : ℕ`. -/
lemma isFF1DOpenQ_directSumOpQ_of_right {d₁ d₂ L : ℕ} {h₁ : TwoQuditOp d₁} {h₂ : TwoQuditOp d₂}
    (hh₁ : h₁.PosSemidef) (hh₂ : h₂.PosSemidef) (hff : IsFF1DOpenQ h₂ L) :
    IsFF1DOpenQ (directSumOpQ h₁ h₂) L := by
  classical
  rcases hff with ⟨φ, hφ, hsat⟩
  let ψ : QState (d₁ + d₂) (Fin L) := fun s =>
    if hall : ∀ j : Fin L, d₁ ≤ (s j).val then φ (fun j => ⟨(s j).val - d₁, by have := (s j).isLt; have := hall j; omega⟩) else 0
  have hψ : ψ ≠ 0 := by
    intro h0; apply hφ; ext s
    have hall : ∀ j : Fin L, d₁ ≤ (⟨d₁ + (s j).val, by omega⟩ : Fin (d₁ + d₂)).val := fun j => by dsimp; omega
    have h1 := congr_fun h0 (fun j => ⟨d₁ + (s j).val, by omega⟩)
    simpa [ψ, hall] using h1
  refine ⟨ψ, hψ, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (directSumOpQ h₁ h₂) hne]; intro t
  rw [mem_opKerQ_directSumOpQ_iff hh₁ hh₂]
  refine ⟨?_, ?_, fun a b hab => ?_⟩
  · have hzero : (fun q : Fin d₁ × Fin d₁ =>
        sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)) = 0 := by
      ext ⟨a, b⟩
      have hnot : ¬ ∀ j : Fin L, d₁ ≤ (setTwoQ t i ⟨i.val + 1, hi⟩ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ j).val := by
        intro hall; have := hall i; rw [setTwoQ_first] at this; dsimp at this; omega
      simp [sliceQ, ψ, hnot]
    rw [hzero]; exact (opKerQ h₁).zero_mem
  · by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → d₁ ≤ (t j).val
    · have hd2 : 0 < d₂ := by
        by_contra h0; have : d₂ = 0 := by omega
        subst this; apply hφ; ext s; exact Fin.elim0 (s i)
      let t' : Fin L → Fin d₂ := fun j =>
        if hj : d₁ ≤ (t j).val then ⟨(t j).val - d₁, by have := (t j).isLt; omega⟩ else ⟨0, hd2⟩
      have hk := ((applyTwoSiteQ_eq_zero_iff h₂ hne φ).mp (hsat i hi)) t'
      convert hk using 1; ext ⟨a, b⟩
      have hall : ∀ j : Fin L, d₁ ≤ (setTwoQ t i ⟨i.val + 1, hi⟩ ⟨d₁ + a.val, by omega⟩ ⟨d₁ + b.val, by omega⟩ j).val := by
        intro j; simp only [setTwoQ]; split_ifs with h1 h2
        · dsimp; omega
        · dsimp; omega
        · exact hrest j h1 h2
      simp only [sliceQ, ψ]
      split_ifs with hcond
      swap
      · exact absurd hall hcond
      congr 1; funext j
      by_cases h1 : j = i
      · subst h1; apply Fin.ext; simp [setTwoQ_first]
      · by_cases h2 : j = ⟨i.val + 1, hi⟩
        · subst h2; apply Fin.ext; simp [setTwoQ_second _ hne]
        · apply Fin.ext; simp [setTwoQ, h1, h2, t', hrest j h1 h2]
    · push Not at hrest; rcases hrest with ⟨j0, hj1, hj2, hjout⟩
      have hzero : (fun q : Fin d₂ × Fin d₂ =>
          sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨d₁ + q.1.val, by omega⟩, ⟨d₁ + q.2.val, by omega⟩)) = 0 := by
        ext ⟨a, b⟩
        have hnot : ¬ ∀ j : Fin L, d₁ ≤ (setTwoQ t i ⟨i.val + 1, hi⟩ ⟨d₁ + a.val, by omega⟩ ⟨d₁ + b.val, by omega⟩ j).val :=
          fun hall => by have := hall j0; simp [setTwoQ, hj1, hj2] at this; omega
        simp [sliceQ, ψ, hnot]
      rw [hzero]; exact (opKerQ h₂).zero_mem
  · have hnot : ¬ ∀ j : Fin L, d₁ ≤ (setTwoQ t i ⟨i.val + 1, hi⟩ a b j).val := fun hall => by
      have ha : d₁ ≤ a.val := by simpa [setTwoQ_first] using hall i
      have hb : d₁ ≤ b.val := by simpa [setTwoQ_second _ hne] using hall ⟨i.val + 1, hi⟩
      exact hab (Or.inr ⟨ha, hb⟩)
    simp [sliceQ, ψ, hnot]

/-- Exact 1D periodic characterization of `directSumOpQ h₁ h₂` (`L ≥ 2`). -/
theorem isFF1DPeriodicQ_directSumOpQ_iff {d₁ d₂ L : ℕ} {h₁ : TwoQuditOp d₁} {h₂ : TwoQuditOp d₂}
    (hh₁ : h₁.PosSemidef) (hh₂ : h₂.PosSemidef) (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (directSumOpQ h₁ h₂) L ↔ IsFF1DPeriodicQ h₁ L ∨ IsFF1DPeriodicQ h₂ L := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hex : ∃ s₀ : Fin L → Fin (d₁ + d₂), ψ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨s₀, hs₀⟩
    have hsame_step : ∀ (s : Fin L → Fin (d₁ + d₂)) (i : Fin L),
        ψ s ≠ 0 → ((s i).val < d₁ ↔ (s (cycStep hLpos i 1)).val < d₁) := by
      intro s i hne0
      have hne : i ≠ cycStep hLpos i 1 := cycStep_one_ne hL i
      have hk := ((applyTwoSiteQ_eq_zero_iff (directSumOpQ h₁ h₂) hne ψ).mp (hsat i)) s
      have hforb := ((mem_opKerQ_directSumOpQ_iff hh₁ hh₂ _).mp hk).2.2 (s i) (s (cycStep hLpos i 1))
      by_contra hnot
      apply hne0
      have hbad : ¬ (((s i).val < d₁ ∧ (s (cycStep hLpos i 1)).val < d₁) ∨
                     (d₁ ≤ (s i).val ∧ d₁ ≤ (s (cycStep hLpos i 1)).val)) := by omega
      simpa [sliceQ, setTwoQ_self] using hforb hbad
    have hsame_all : ∀ (s : Fin L → Fin (d₁ + d₂)), ψ s ≠ 0 →
        (∀ j : Fin L, (s j).val < d₁) ∨ (∀ j : Fin L, d₁ ≤ (s j).val) := by
      intro s hne0
      have hprog : ∀ (k : ℕ) (hk : k < L),
          ((s ⟨k, hk⟩).val < d₁ ↔ (s ⟨0, hLpos⟩).val < d₁) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hs := hsame_step s ⟨k, by omega⟩ hne0
          have heq : cycStep hLpos ⟨k, by omega⟩ 1 = ⟨k + 1, hk⟩ :=
            Fin.ext (by dsimp [cycStep]; exact Nat.mod_eq_of_lt hk)
          rw [heq] at hs
          exact hs.symm.trans (ih (by omega))
      by_cases h0 : (s ⟨0, hLpos⟩).val < d₁
      · left; intro j; exact (hprog j.val j.isLt).mpr h0
      · right; intro j
        have : ¬ (s j).val < d₁ := fun hj => h0 ((hprog j.val j.isLt).mp hj)
        omega
    rcases hsame_all s₀ hs₀ with hL1 | hR1
    · left
      let φ : QState d₁ (Fin L) := fun s => ψ (fun j => ⟨(s j).val, by omega⟩)
      have hφ : φ ≠ 0 := by
        intro h0; apply hs₀
        simpa [φ] using congr_fun h0 (fun j => ⟨(s₀ j).val, hL1 j⟩)
      refine ⟨φ, hφ, fun i => ?_⟩
      let i' : Fin L := cycStep hLpos i 1
      have hne : i ≠ i' := cycStep_one_ne hL i
      change applyTwoSiteQ h₁ i i' φ = 0
      rw [applyTwoSiteQ_eq_zero_iff h₁ hne]; intro t
      have hk := ((applyTwoSiteQ_eq_zero_iff (directSumOpQ h₁ h₂) hne ψ).mp (hsat i))
        (fun j => ⟨(t j).val, by omega⟩)
      have h1 := ((mem_opKerQ_directSumOpQ_iff hh₁ hh₂ _).mp hk).1
      convert h1 using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext j; simp only [setTwoQ]; split_ifs <;> rfl
    · right
      let φ : QState d₂ (Fin L) := fun s => ψ (fun j => ⟨d₁ + (s j).val, by omega⟩)
      have hφ : φ ≠ 0 := by
        intro h0; apply hs₀
        have h1 := congr_fun h0 (fun j => ⟨(s₀ j).val - d₁, by have := (s₀ j).isLt; have := hR1 j; omega⟩)
        have heq : (fun j => (⟨d₁ + ((s₀ j).val - d₁), by have := (s₀ j).isLt; have := hR1 j; omega⟩ : Fin (d₁ + d₂))) = s₀ := by
          ext j; dsimp; have := hR1 j; omega
        simpa [φ, heq] using h1
      refine ⟨φ, hφ, fun i => ?_⟩
      let i' : Fin L := cycStep hLpos i 1
      have hne : i ≠ i' := cycStep_one_ne hL i
      change applyTwoSiteQ h₂ i i' φ = 0
      rw [applyTwoSiteQ_eq_zero_iff h₂ hne]; intro t
      have hk := ((applyTwoSiteQ_eq_zero_iff (directSumOpQ h₁ h₂) hne ψ).mp (hsat i))
        (fun j => ⟨d₁ + (t j).val, by omega⟩)
      have h2 := ((mem_opKerQ_directSumOpQ_iff hh₁ hh₂ _).mp hk).2.1
      convert h2 using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext j; simp only [setTwoQ]; split_ifs <;> rfl
  · rintro (⟨φ, hφ, hsat⟩ | ⟨φ, hφ, hsat⟩)
    · classical
      let ψ : QState (d₁ + d₂) (Fin L) := fun s =>
        if hall : ∀ j : Fin L, (s j).val < d₁ then φ (fun j => ⟨(s j).val, hall j⟩) else 0
      have hψ : ψ ≠ 0 := by
        intro h0; apply hφ; ext s
        have hall : ∀ j : Fin L, (⟨(s j).val, by omega⟩ : Fin (d₁ + d₂)).val < d₁ := fun j => (s j).isLt
        simpa [ψ, hall] using congr_fun h0 (fun j => ⟨(s j).val, by omega⟩)
      refine ⟨ψ, hψ, fun i => ?_⟩
      let i' : Fin L := cycStep hLpos i 1
      have hne : i ≠ i' := cycStep_one_ne hL i
      change applyTwoSiteQ (directSumOpQ h₁ h₂) i i' ψ = 0
      rw [applyTwoSiteQ_eq_zero_iff (directSumOpQ h₁ h₂) hne]; intro t
      rw [mem_opKerQ_directSumOpQ_iff hh₁ hh₂]
      refine ⟨?_, ?_, fun a b hab => ?_⟩
      · by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ i' → (t j).val < d₁
        · have hd1 : 0 < d₁ := by
            by_contra h0; have : d₁ = 0 := by omega
            subst this; apply hφ; ext s; exact Fin.elim0 (s i)
          let t' : Fin L → Fin d₁ := fun j => if hj : (t j).val < d₁ then ⟨(t j).val, hj⟩ else ⟨0, hd1⟩
          have hk := ((applyTwoSiteQ_eq_zero_iff h₁ hne φ).mp (hsat i)) t'
          convert hk using 1; ext ⟨a, b⟩
          have hall : ∀ j : Fin L, (setTwoQ t i i' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ j).val < d₁ := by
            intro j; simp only [setTwoQ]; split_ifs with h1 h2
            · exact a.isLt
            · exact b.isLt
            · exact hrest j h1 h2
          simp only [sliceQ, ψ]
          split_ifs with hcond
          swap
          · exact absurd hall hcond
          congr 1; funext j
          by_cases h1 : j = i
          · subst h1; simp [setTwoQ_first]
          · by_cases h2 : j = i'
            · subst h2; simp [setTwoQ_second _ hne]
            · simp [setTwoQ, h1, h2, t', hrest j h1 h2]
        · push Not at hrest; rcases hrest with ⟨j0, hj1, hj2, hjout⟩
          have hzero : (fun q : Fin d₁ × Fin d₁ =>
              sliceQ ψ i i' t (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)) = 0 := by
            ext ⟨a, b⟩
            have hnot : ¬ ∀ j : Fin L, (setTwoQ t i i' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ j).val < d₁ :=
              fun hall => by have := hall j0; simp [setTwoQ, hj1, hj2] at this; omega
            simp [sliceQ, ψ, hnot]
          rw [hzero]; exact (opKerQ h₁).zero_mem
      · have hzero : (fun q : Fin d₂ × Fin d₂ =>
            sliceQ ψ i i' t (⟨d₁ + q.1.val, by omega⟩, ⟨d₁ + q.2.val, by omega⟩)) = 0 := by
          ext ⟨a, b⟩
          have hnot : ¬ ∀ j : Fin L, (setTwoQ t i i' ⟨d₁ + a.val, by omega⟩ ⟨d₁ + b.val, by omega⟩ j).val < d₁ := by
            intro hall; have := hall i; rw [setTwoQ_first] at this; dsimp at this; omega
          simp [sliceQ, ψ, hnot]
        rw [hzero]; exact (opKerQ h₂).zero_mem
      · have hnot : ¬ ∀ j : Fin L, (setTwoQ t i i' a b j).val < d₁ := fun hall =>
          hab (Or.inl ⟨by simpa [setTwoQ_first] using hall i, by simpa [setTwoQ_second _ hne] using hall i'⟩)
        simp [sliceQ, ψ, hnot]
    · classical
      let ψ : QState (d₁ + d₂) (Fin L) := fun s =>
        if hall : ∀ j : Fin L, d₁ ≤ (s j).val then φ (fun j => ⟨(s j).val - d₁, by have := (s j).isLt; have := hall j; omega⟩) else 0
      have hψ : ψ ≠ 0 := by
        intro h0; apply hφ; ext s
        have hall : ∀ j : Fin L, d₁ ≤ (⟨d₁ + (s j).val, by omega⟩ : Fin (d₁ + d₂)).val := fun j => by dsimp; omega
        simpa [ψ, hall] using congr_fun h0 (fun j => ⟨d₁ + (s j).val, by omega⟩)
      refine ⟨ψ, hψ, fun i => ?_⟩
      let i' : Fin L := cycStep hLpos i 1
      have hne : i ≠ i' := cycStep_one_ne hL i
      change applyTwoSiteQ (directSumOpQ h₁ h₂) i i' ψ = 0
      rw [applyTwoSiteQ_eq_zero_iff (directSumOpQ h₁ h₂) hne]; intro t
      rw [mem_opKerQ_directSumOpQ_iff hh₁ hh₂]
      refine ⟨?_, ?_, fun a b hab => ?_⟩
      · have hzero : (fun q : Fin d₁ × Fin d₁ =>
            sliceQ ψ i i' t (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)) = 0 := by
          ext ⟨a, b⟩
          have hnot : ¬ ∀ j : Fin L, d₁ ≤ (setTwoQ t i i' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ j).val := by
            intro hall; have := hall i; rw [setTwoQ_first] at this; dsimp at this; omega
          simp [sliceQ, ψ, hnot]
        rw [hzero]; exact (opKerQ h₁).zero_mem
      · by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ i' → d₁ ≤ (t j).val
        · have hd2 : 0 < d₂ := by
            by_contra h0; have : d₂ = 0 := by omega
            subst this; apply hφ; ext s; exact Fin.elim0 (s i)
          let t' : Fin L → Fin d₂ := fun j =>
            if hj : d₁ ≤ (t j).val then ⟨(t j).val - d₁, by have := (t j).isLt; omega⟩ else ⟨0, hd2⟩
          have hk := ((applyTwoSiteQ_eq_zero_iff h₂ hne φ).mp (hsat i)) t'
          convert hk using 1; ext ⟨a, b⟩
          have hall : ∀ j : Fin L, d₁ ≤ (setTwoQ t i i' ⟨d₁ + a.val, by omega⟩ ⟨d₁ + b.val, by omega⟩ j).val := by
            intro j; simp only [setTwoQ]; split_ifs with h1 h2
            · dsimp; omega
            · dsimp; omega
            · exact hrest j h1 h2
          simp only [sliceQ, ψ]
          split_ifs with hcond
          swap
          · exact absurd hall hcond
          congr 1; funext j
          by_cases h1 : j = i
          · subst h1; apply Fin.ext; simp [setTwoQ_first]
          · by_cases h2 : j = i'
            · subst h2; apply Fin.ext; simp [setTwoQ_second _ hne]
            · apply Fin.ext; simp [setTwoQ, h1, h2, t', hrest j h1 h2]
        · push Not at hrest; rcases hrest with ⟨j0, hj1, hj2, hjout⟩
          have hzero : (fun q : Fin d₂ × Fin d₂ =>
              sliceQ ψ i i' t (⟨d₁ + q.1.val, by omega⟩, ⟨d₁ + q.2.val, by omega⟩)) = 0 := by
            ext ⟨a, b⟩
            have hnot : ¬ ∀ j : Fin L, d₁ ≤ (setTwoQ t i i' ⟨d₁ + a.val, by omega⟩ ⟨d₁ + b.val, by omega⟩ j).val :=
              fun hall => by have := hall j0; simp [setTwoQ, hj1, hj2] at this; omega
            simp [sliceQ, ψ, hnot]
          rw [hzero]; exact (opKerQ h₂).zero_mem
      · have hnot : ¬ ∀ j : Fin L, d₁ ≤ (setTwoQ t i i' a b j).val := fun hall =>
          hab (Or.inr ⟨by simpa [setTwoQ_first] using hall i, by simpa [setTwoQ_second _ hne] using hall i'⟩)
        simp [sliceQ, ψ, hnot]


/-! ### Part 1: Universal Black-Box Open-to-Periodic Lift `seamLiftOp` (`3 * d₀ + 2` States) -/

/-- State embeddings into `Fin (3 * d₀ + 2)`:
    `slC0` (tag 0: unswept), `slC1` (tag 1: swept body), `slC2` (tag 2: wavefront),
    `slS` (tag 3: idle seam), `slSp` (tag 4: active seam). -/
def slC0 {d₀ : ℕ} (x : Fin d₀) : Fin (3 * d₀ + 2) := ⟨x.val, by omega⟩
def slC1 {d₀ : ℕ} (x : Fin d₀) : Fin (3 * d₀ + 2) := ⟨d₀ + x.val, by omega⟩
def slC2 {d₀ : ℕ} (x : Fin d₀) : Fin (3 * d₀ + 2) := ⟨2 * d₀ + x.val, by omega⟩
def slS (d₀ : ℕ) : Fin (3 * d₀ + 2) := ⟨3 * d₀, by omega⟩
def slSp (d₀ : ℕ) : Fin (3 * d₀ + 2) := ⟨3 * d₀ + 1, by omega⟩

/-- Tag of a state in `Fin (3 * d₀ + 2)`: `0, 1, 2` for cells, `3` for `S`, `4` for `S'`. -/
def slTag {d₀ : ℕ} (a : Fin (3 * d₀ + 2)) : Fin 5 :=
  if a.val < d₀ then 0
  else if a.val < 2 * d₀ then 1
  else if a.val < 3 * d₀ then 2
  else if a.val = 3 * d₀ then 3
  else 4

/-- Underlying symbol in `Fin d₀` (for cell states `a.val < 3 * d₀`; `0` for seams if `0 < d₀`). -/
def slVal {d₀ : ℕ} (hd₀ : 0 < d₀) (a : Fin (3 * d₀ + 2)) : Fin d₀ :=
  if h0 : a.val < d₀ then ⟨a.val, h0⟩
  else if h1 : a.val < 2 * d₀ then ⟨a.val - d₀, by omega⟩
  else if h2 : a.val < 3 * d₀ then ⟨a.val - 2 * d₀, by omega⟩
  else ⟨0, hd₀⟩

def slIsSeam {d₀ : ℕ} (a : Fin (3 * d₀ + 2)) : Bool :=
  decide (3 * d₀ ≤ a.val)

/-- Allowed tag transitions on `{0, 1, 2, 3=S, 4=S'}`:
    - `S  → 0`
    - `S' → 1, 2`
    - `0  → 0, S, S'`
    - `1  → 1, 2`
    - `2  → 0, S'` -/
def slTagAdj (t₁ t₂ : Fin 5) : Bool :=
  match t₁.val, t₂.val with
  | 3, 0 => true
  | 4, 1 => true
  | 4, 2 => true
  | 0, 0 => true
  | 0, 3 => true
  | 0, 4 => true
  | 1, 1 => true
  | 1, 2 => true
  | 2, 0 => true
  | 2, 4 => true
  | _, _ => false

private lemma slTag_C0 {d₀ : ℕ} (x : Fin d₀) : slTag (slC0 x) = 0 := by
  simp [slTag, slC0, x.isLt]
private lemma slTag_C1 {d₀ : ℕ} (x : Fin d₀) : slTag (slC1 x) = 1 := by
  have hx := x.isLt; simp [slTag, slC1, show ¬ d₀ + x.val < d₀ by omega, show d₀ + x.val < 2 * d₀ by omega]
private lemma slTag_C2 {d₀ : ℕ} (x : Fin d₀) : slTag (slC2 x) = 2 := by
  have hx := x.isLt
  simp [slTag, slC2, show ¬ 2 * d₀ + x.val < d₀ by omega,
        show ¬ 2 * d₀ + x.val < 2 * d₀ by omega, show 2 * d₀ + x.val < 3 * d₀ by omega]
private lemma slTag_S (d₀ : ℕ) : slTag (slS d₀) = 3 := by
  simp [slTag, slS, show ¬ 3 * d₀ < d₀ by omega, show ¬ 3 * d₀ < 2 * d₀ by omega]
private lemma slTag_Sp (d₀ : ℕ) : slTag (slSp d₀) = 4 := by
  simp [slTag, slSp, show ¬ 3 * d₀ + 1 < d₀ by omega,
        show ¬ 3 * d₀ + 1 < 2 * d₀ by omega, show ¬ 3 * d₀ + 1 < 3 * d₀ by omega]

private lemma slVal_C0 {d₀ : ℕ} (hd₀ : 0 < d₀) (x : Fin d₀) : slVal hd₀ (slC0 x) = x := by
  ext; simp [slVal, slC0, x.isLt]
private lemma slVal_C1 {d₀ : ℕ} (hd₀ : 0 < d₀) (x : Fin d₀) : slVal hd₀ (slC1 x) = x := by
  have hx := x.isLt; ext; simp [slVal, slC1, show ¬ d₀ + x.val < d₀ by omega, show d₀ + x.val < 2 * d₀ by omega]
private lemma slVal_C2 {d₀ : ℕ} (hd₀ : 0 < d₀) (x : Fin d₀) : slVal hd₀ (slC2 x) = x := by
  have hx := x.isLt
  ext; simp [slVal, slC2, show ¬ 2 * d₀ + x.val < d₀ by omega,
             show ¬ 2 * d₀ + x.val < 2 * d₀ by omega, show 2 * d₀ + x.val < 3 * d₀ by omega]

private lemma sl_eq_C0 {d₀ : ℕ} (hd₀ : 0 < d₀) {a : Fin (3 * d₀ + 2)} (h : slTag a = 0) :
    a = slC0 (slVal hd₀ a) := by
  have ha : a.val < d₀ := by
    by_contra hge
    simp only [slTag, hge, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)
  ext; simp [slC0, slVal, ha]

private lemma sl_eq_C1 {d₀ : ℕ} (hd₀ : 0 < d₀) {a : Fin (3 * d₀ + 2)} (h : slTag a = 1) :
    a = slC1 (slVal hd₀ a) := by
  have ha1 : ¬ a.val < d₀ := by
    intro hlt; simp [slTag, hlt] at h
  have ha2 : a.val < 2 * d₀ := by
    by_contra hge; simp only [slTag, ha1, hge, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)
  ext; simp [slC1, slVal, ha1, ha2]; omega

private lemma sl_eq_C2 {d₀ : ℕ} (hd₀ : 0 < d₀) {a : Fin (3 * d₀ + 2)} (h : slTag a = 2) :
    a = slC2 (slVal hd₀ a) := by
  have ha1 : ¬ a.val < d₀ := by intro hlt; simp [slTag, hlt] at h
  have ha2 : ¬ a.val < 2 * d₀ := by intro hlt; simp [slTag, ha1, hlt] at h
  have ha3 : a.val < 3 * d₀ := by
    by_contra hge; simp only [slTag, ha1, ha2, hge, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)
  ext; simp [slC2, slVal, ha1, ha2, ha3]; omega

private lemma sl_eq_S {d₀ : ℕ} {a : Fin (3 * d₀ + 2)} (h : slTag a = 3) : a = slS d₀ := by
  have ha1 : ¬ a.val < d₀ := by intro hlt; simp [slTag, hlt] at h
  have ha2 : ¬ a.val < 2 * d₀ := by intro hlt; simp [slTag, ha1, hlt] at h
  have ha3 : ¬ a.val < 3 * d₀ := by intro hlt; simp [slTag, ha1, ha2, hlt] at h
  have ha4 : a.val = 3 * d₀ := by
    by_contra hne; simp [slTag, ha1, ha2, ha3, hne] at h
  exact Fin.ext ha4

private lemma sl_eq_Sp {d₀ : ℕ} {a : Fin (3 * d₀ + 2)} (h : slTag a = 4) : a = slSp d₀ := by
  have ha1 : ¬ a.val < d₀ := by intro hlt; simp [slTag, hlt] at h
  have ha2 : ¬ a.val < 2 * d₀ := by intro hlt; simp [slTag, ha1, hlt] at h
  have ha3 : ¬ a.val < 3 * d₀ := by intro hlt; simp [slTag, ha1, ha2, hlt] at h
  have ha4 : a.val ≠ 3 * d₀ := by
    intro heq
    have htag : slTag a = 3 := by
      unfold slTag
      rw [ite_eq_right_iff.mpr (fun c => absurd c ha1),
          ite_eq_right_iff.mpr (fun c => absurd c ha2),
          ite_eq_right_iff.mpr (fun c => absurd c ha3),
          ite_eq_left_iff.mpr (fun c => absurd heq c)]
    rw [htag] at h; exact absurd h (by decide)
  have hlt := a.isLt
  exact Fin.ext (by dsimp [slSp]; omega)

private lemma slIsSeam_iff_tag {d₀ : ℕ} (a : Fin (3 * d₀ + 2)) :
    slIsSeam a = true ↔ slTag a = 3 ∨ slTag a = 4 := by
  simp only [slIsSeam, decide_eq_true_eq, slTag]
  split_ifs with h1 h2 h3 h4
  · constructor <;> intro h
    · omega
    · rcases h with h | h <;> exact absurd h (by decide)
  · constructor <;> intro h
    · omega
    · rcases h with h | h <;> exact absurd h (by decide)
  · constructor <;> intro h
    · omega
    · rcases h with h | h <;> exact absurd h (by decide)
  · exact ⟨fun _ => Or.inl rfl, fun _ => by omega⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => by omega⟩

private lemma slIsSeam_iff_eq {d₀ : ℕ} (a : Fin (3 * d₀ + 2)) :
    slIsSeam a = true ↔ a = slS d₀ ∨ a = slSp d₀ := by
  rw [slIsSeam_iff_tag]
  constructor
  · rintro (h | h); exact Or.inl (sl_eq_S h); exact Or.inr (sl_eq_Sp h)
  · rintro (rfl | rfl); exact Or.inl (slTag_S d₀); exact Or.inr (slTag_Sp d₀)

/-- Universal black-box open-to-periodic lift operator `seamLiftOp h : TwoQuditOp (3 * d₀ + 2)`. -/
def seamLiftOp {d₀ : ℕ} (h : TwoQuditOp d₀) : TwoQuditOp (3 * d₀ + 2) :=
  diagOpQ (fun a b => slTagAdj (slTag a) (slTag b)) +
  (∑ x : Fin d₀, rankOneOpQ (Pi.single (slS d₀, slC0 x) (1 : ℂ) - Pi.single (slSp d₀, slC2 x) 1)) +
  (∑ p : Fin d₀ × Fin d₀, rankOneOpQ (Pi.single (slC2 p.1, slC0 p.2) (1 : ℂ) - Pi.single (slC1 p.1, slC2 p.2) 1)) +
  embedPairOp slC0 slC0 h +
  embedPairOp slC1 slC1 h +
  embedPairOp slC1 slC2 h +
  embedPairOp slC2 slC0 h

/-- `seamLiftOp h` is positive-semidefinite whenever `h` is positive-semidefinite. -/
theorem posSemidef_seamLiftOp {d₀ : ℕ} {h : TwoQuditOp d₀} (hh : h.PosSemidef) :
    (seamLiftOp h).PosSemidef := by
  have h1 : (diagOpQ (fun a b : Fin (3 * d₀ + 2) => slTagAdj (slTag a) (slTag b))).PosSemidef :=
    posSemidef_diagOpQ _
  have h2 : (∑ x : Fin d₀, rankOneOpQ (Pi.single (slS d₀, slC0 x) (1 : ℂ) - Pi.single (slSp d₀, slC2 x) 1)).PosSemidef :=
    posSemidef_finset_sum _ _ fun _ _ => posSemidef_rankOneOpQ _
  have h3 : (∑ p : Fin d₀ × Fin d₀,
      rankOneOpQ (Pi.single (slC2 p.1, slC0 p.2) (1 : ℂ) - Pi.single (slC1 p.1, slC2 p.2) 1)).PosSemidef :=
    posSemidef_finset_sum _ _ fun _ _ => posSemidef_rankOneOpQ _
  exact (((((h1.add h2).add h3).add (posSemidef_embedPairOp _ _ hh)).add
    (posSemidef_embedPairOp _ _ hh)).add (posSemidef_embedPairOp _ _ hh)).add
    (posSemidef_embedPairOp _ _ hh)

private lemma dot_single_sub_single {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α) (v : α → ℂ) :
    star (Pi.single p (1 : ℂ) - Pi.single q 1) ⬝ᵥ v = v p - v q := by
  rw [star_sub, sub_dotProduct]
  simp only [dotProduct, Pi.star_apply, Pi.single_apply]
  have hp : (∑ x : α, star (if x = p then (1 : ℂ) else 0) * v x) = v p := by
    rw [Finset.sum_eq_single p]; · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hq : (∑ x : α, star (if x = q then (1 : ℂ) else 0) * v x) = v q := by
    rw [Finset.sum_eq_single q]; · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hp, hq]

/-- Exact kernel characterization of `seamLiftOp h`. -/
lemma mem_opKerQ_seamLiftOp_iff {d₀ : ℕ} {h : TwoQuditOp d₀} (hh : h.PosSemidef)
    (v : TwoQudit (3 * d₀ + 2)) :
    v ∈ opKerQ (seamLiftOp h) ↔
      (∀ a b : Fin (3 * d₀ + 2), slTagAdj (slTag a) (slTag b) = false → v (a, b) = 0) ∧
      (∀ x : Fin d₀, v (slS d₀, slC0 x) = v (slSp d₀, slC2 x)) ∧
      (∀ x y : Fin d₀, v (slC2 x, slC0 y) = v (slC1 x, slC2 y)) ∧
      (fun q : Fin d₀ × Fin d₀ => v (slC0 q.1, slC0 q.2)) ∈ opKerQ h ∧
      (fun q : Fin d₀ × Fin d₀ => v (slC1 q.1, slC1 q.2)) ∈ opKerQ h ∧
      (fun q : Fin d₀ × Fin d₀ => v (slC1 q.1, slC2 q.2)) ∈ opKerQ h ∧
      (fun q : Fin d₀ × Fin d₀ => v (slC2 q.1, slC0 q.2)) ∈ opKerQ h := by
  have h1 : (diagOpQ (fun a b : Fin (3 * d₀ + 2) => slTagAdj (slTag a) (slTag b))).PosSemidef :=
    posSemidef_diagOpQ _
  have h2 : (∑ x : Fin d₀, rankOneOpQ (Pi.single (slS d₀, slC0 x) (1 : ℂ) - Pi.single (slSp d₀, slC2 x) 1)).PosSemidef :=
    posSemidef_finset_sum _ _ fun _ _ => posSemidef_rankOneOpQ _
  have h3 : (∑ p : Fin d₀ × Fin d₀,
      rankOneOpQ (Pi.single (slC2 p.1, slC0 p.2) (1 : ℂ) - Pi.single (slC1 p.1, slC2 p.2) 1)).PosSemidef :=
    posSemidef_finset_sum _ _ fun _ _ => posSemidef_rankOneOpQ _
  have h4 := posSemidef_embedPairOp (slC0 (d₀ := d₀)) slC0 hh
  have h5 := posSemidef_embedPairOp (slC1 (d₀ := d₀)) slC1 hh
  have h6 := posSemidef_embedPairOp (slC1 (d₀ := d₀)) slC2 hh
  have h7 := posSemidef_embedPairOp (slC2 (d₀ := d₀)) slC0 hh
  unfold seamLiftOp
  rw [mem_opKerQ_add_iff (((((h1.add h2).add h3).add h4).add h5).add h6) h7,
      mem_opKerQ_add_iff ((((h1.add h2).add h3).add h4).add h5) h6,
      mem_opKerQ_add_iff (((h1.add h2).add h3).add h4) h5,
      mem_opKerQ_add_iff ((h1.add h2).add h3) h4,
      mem_opKerQ_add_iff (h1.add h2) h3,
      mem_opKerQ_add_iff h1 h2,
      mem_opKerQ_diagOpQ_iff,
      mem_opKerQ_finset_sum_iff _ _ (fun _ _ => posSemidef_rankOneOpQ _),
      mem_opKerQ_finset_sum_iff _ _ (fun _ _ => posSemidef_rankOneOpQ _),
      mem_opKerQ_embedPairOp_iff _ _ hh, mem_opKerQ_embedPairOp_iff _ _ hh,
      mem_opKerQ_embedPairOp_iff _ _ hh, mem_opKerQ_embedPairOp_iff _ _ hh]
  simp only [Finset.mem_univ, forall_true_left, mem_opKerQ_rankOneOpQ_iff, dot_single_sub_single,
    sub_eq_zero, Prod.forall, and_assoc]

/-- Canonical single-seam wave predicate on a ring `Fin L`:
    seam at `p` (`S` if `k = 0`, `S'` if `1 ≤ k < L`), `1` at distances `1..k-1`, `2` at `k`,
    `0` at `k+1..L-1`. -/
private def slMatches {d₀ L : ℕ} (p k : Fin L) (w : Fin L → Fin (3 * d₀ + 2)) : Prop :=
  w p = (if k.val = 0 then slS d₀ else slSp d₀) ∧
  ∀ j : Fin L, j ≠ p →
    slTag (w j) =
      if k.val = 0 then 0
      else if cycDist p j < k.val then 1
      else if cycDist p j = k.val then 2
      else 0

private lemma slMatches_unique {d₀ L : ℕ} (hL : 0 < L) {p₁ p₂ k₁ k₂ : Fin L}
    {w : Fin L → Fin (3 * d₀ + 2)}
    (h1 : slMatches p₁ k₁ w) (h2 : slMatches p₂ k₂ w) : p₁ = p₂ ∧ k₁ = k₂ := by
  have hp : p₁ = p₂ := by
    by_contra hne
    have htag := h1.2 p₂ (Ne.symm hne)
    have hwp2 := h2.1
    split_ifs at hwp2
    · rw [hwp2, slTag_S] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · rw [hwp2, slTag_Sp] at htag; split_ifs at htag <;> exact absurd htag (by decide)
  subst hp
  refine ⟨rfl, ?_⟩
  by_cases hk1 : k₁.val = 0
  · have hk2 : k₂.val = 0 := by
      by_contra hnz
      have h1' := h1.1; have h2' := h2.1
      simp only [hk1, ↓reduceIte, hnz] at h1' h2'
      have heq := h1'.symm.trans h2'
      have hv := congr_arg Fin.val heq; simp [slS, slSp] at hv
    exact Fin.ext (hk1.trans hk2.symm)
  · have hk2 : k₂.val ≠ 0 := by
      intro hz
      have h1' := h1.1; have h2' := h2.1
      simp only [hk1, hz, ↓reduceIte] at h1' h2'
      have heq := h1'.symm.trans h2'
      have hv := congr_arg Fin.val heq; simp [slS, slSp] at hv
    let j : Fin L := cycStep hL p₁ k₁.val
    have hj_dist : cycDist p₁ j = k₁.val := by
      rw [cycDist_cycStep, Nat.mod_eq_of_lt k₁.isLt]
    have hj_ne : j ≠ p₁ := by
      intro heq; have := congr_arg (cycDist p₁) heq
      rw [hj_dist, cycDist_self] at this; exact hk1 this
    have ht1 := h1.2 j hj_ne
    have ht2 := h2.2 j hj_ne
    rw [hj_dist] at ht1 ht2
    simp only [hk1, hk2, lt_irrefl, ↓reduceIte] at ht1 ht2
    rw [ht1] at ht2
    by_cases hlt : k₁.val < k₂.val
    · simp [hlt] at ht2
    · by_cases heq : k₁.val = k₂.val
      · exact Fin.ext heq
      · simp [hlt, heq] at ht2

/-- **Backward Direction of `seamLiftOp`**:
    For EVERY `L ≥ 2`, `IsFF1DOpenQ h (L - 1) → IsFF1DPeriodicQ (seamLiftOp h) L`! -/
theorem isFF1DPeriodicQ_seamLiftOp_of_open {d₀ L : ℕ} (hd₀ : 0 < d₀) (hL : 2 ≤ L)
    {h : TwoQuditOp d₀} (hh : h.PosSemidef) (hopen : IsFF1DOpenQ h (L - 1)) :
    IsFF1DPeriodicQ (seamLiftOp h) L := by
  classical
  have hLpos : 0 < L := by omega
  rcases hopen with ⟨φ, hφ_ne, hφ_sat⟩
  let decodeWord (p : Fin L) (w : Fin L → Fin (3 * d₀ + 2)) : Fin (L - 1) → Fin d₀ :=
    fun m => slVal hd₀ (w (cycStep hLpos p (m.val + 1)))
  let ψ : QState (3 * d₀ + 2) (Fin L) := fun w =>
    ∑ p : Fin L, ∑ k : Fin L, if slMatches p k w then φ (decodeWord p w) else 0
  have hψ_eval : ∀ (p k : Fin L) (w : Fin L → Fin (3 * d₀ + 2)),
      slMatches p k w → ψ w = φ (decodeWord p w) := by
    intro p k w hmk
    dsimp only [ψ]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single k]
      · simp [hmk]
      · intro k' _ hk'
        have hnot : ¬ slMatches p k' w := fun h2 => hk' (slMatches_unique hLpos hmk h2).2.symm
        simp [hnot]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun k' _ => ?_
      have hnot : ¬ slMatches p' k' w := fun h2 => hp' (slMatches_unique hLpos hmk h2).1.symm
      simp [hnot]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hψ_zero : ∀ w : Fin L → Fin (3 * d₀ + 2), (∀ p k, ¬ slMatches p k w) → ψ w = 0 := by
    intro w hno
    dsimp only [ψ]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => by simp [hno p k]
  -- Nonzero witness from `hφ_ne`!
  have hψ_ne : ψ ≠ 0 := by
    have hex : ∃ u : Fin (L - 1) → Fin d₀, φ u ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne (funext hall)
    rcases hex with ⟨u, hu⟩
    let p0 : Fin L := ⟨0, hLpos⟩
    let w0 : Fin L → Fin (3 * d₀ + 2) := fun j =>
      if hj : j = p0 then slS d₀
      else slC0 (u ⟨j.val - 1, by
        have hpos : 0 < j.val := by
          by_contra h0; apply hj; exact Fin.ext (by dsimp [p0]; omega)
        have := j.isLt; omega⟩)
    have hm0 : slMatches p0 p0 w0 := by
      refine ⟨by simp [w0, p0], fun j hj => ?_⟩
      simp [w0, p0, hj, slTag_C0]
    have hdec : decodeWord p0 w0 = u := by
      ext m; dsimp [decodeWord, w0, cycStep, p0]
      have hmod : (0 + (m.val + 1)) % L = m.val + 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by have := m.isLt; omega)
      have hne : (⟨(0 + (m.val + 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ≠ ⟨0, hLpos⟩ := by
        intro e; have := congr_arg Fin.val e; dsimp at this; rw [hmod] at this; omega
      simp only [hne, ↓reduceDIte, slVal_C0]
      exact congr_arg (fun idx : Fin (L - 1) => (u idx).val) (Fin.ext (show (0 + (m.val + 1)) % L - 1 = m.val by rw [hmod]; omega))
    intro h0
    have hv := congr_fun h0 w0
    rw [hψ_eval p0 p0 w0 hm0, hdec] at hv
    exact hu hv
  refine ⟨ψ, hψ_ne, fun i => ?_⟩
  let i' : Fin L := cycStep hLpos i 1
  have hne : i ≠ i' := cycStep_one_ne hL i
  change applyTwoSiteQ (seamLiftOp h) i i' ψ = 0
  rw [applyTwoSiteQ_eq_zero_iff (seamLiftOp h) hne]; intro t
  rw [mem_opKerQ_seamLiftOp_iff hh]
  -- Helper: adjacent tags in any `slMatches p k w` satisfy `slTagAdj = true`!
  have hmatch_adj : ∀ (p k : Fin L) (w : Fin L → Fin (3 * d₀ + 2)),
      slMatches p k w → slTagAdj (slTag (w i)) (slTag (w i')) = true := by
    intro p k w hm
    by_cases h1 : i = p
    · subst h1
      have hwp := hm.1
      have hwi' := hm.2 i' hne.symm
      have hd : cycDist i i' = 1 := by
        change cycDist i (cycStep hLpos i 1) = 1
        rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
      rw [hd] at hwi'
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte] at hwp hwi'
        rw [hwp, slTag_S, hwi']; rfl
      · simp only [hk0, ↓reduceIte] at hwp hwi'
        rw [hwp, slTag_Sp, hwi']
        by_cases hk1 : 1 < k.val
        · simp [hk1, slTagAdj]
        · have hk_eq : 1 = k.val := by omega
          simp [hk_eq, slTagAdj]
    · by_cases h2 : i' = p
      · have hwp := hm.1
        rw [← h2] at hwp
        have hwi := hm.2 i h1
        have hd : cycDist p i = L - 1 := by
          have hi_eq : i = cycStep hLpos p (L - 1) := by
            rw [← h2]; dsimp [i']; rw [cycStep_add, show 1 + (L - 1) = L by omega, cycStep_L]
          rw [hi_eq, cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
        rw [hd] at hwi
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte] at hwp hwi
          rw [hwp, slTag_S, hwi]; rfl
        · simp only [hk0, ↓reduceIte] at hwp hwi
          have hnotlt : ¬ L - 1 < k.val := by have := k.isLt; omega
          rw [hwp, slTag_Sp, hwi]
          simp only [hnotlt, ↓reduceIte]
          split_ifs <;> rfl
      · have hwi := hm.2 i h1
        have hwi' := hm.2 i' h2
        have hd_pos : 0 < cycDist p i := by
          by_contra h0; exact h1 ((cycDist_eq_zero_iff hLpos p i).mp (by omega))
        have hd'_pos : 0 < cycDist p i' := by
          by_contra h0; exact h2 ((cycDist_eq_zero_iff hLpos p i').mp (by omega))
        have hd_lt : cycDist p i < L := cycDist_lt hLpos p i
        have hd'_eq : cycDist p i' = cycDist p i + 1 := by
          have hstep := cycDist_succ hLpos p i
          change cycDist p i' = (cycDist p i + 1) % L at hstep
          by_cases hlast : cycDist p i + 1 = L
          · rw [hlast, Nat.mod_self] at hstep; omega
          · rw [hstep, Nat.mod_eq_of_lt (by omega)]
        rw [hwi, hwi', hd'_eq]
        by_cases hk0 : k.val = 0
        · simp [hk0, slTagAdj]
        · simp only [hk0, ↓reduceIte]
          by_cases hlt1 : cycDist p i < k.val
          · by_cases hlt2 : cycDist p i + 1 < k.val
            · simp [hlt1, hlt2, slTagAdj]
            · have heq : cycDist p i + 1 = k.val := by omega
              simp [hlt1, heq, slTagAdj]
          · by_cases heq1 : cycDist p i = k.val
            · simp [heq1, slTagAdj]
            · have hlt2 : ¬ cycDist p i + 1 < k.val := by omega
              have hne2 : cycDist p i + 1 ≠ k.val := by omega
              simp [hlt1, heq1, hlt2, hne2, slTagAdj]
  -- Helper for R1: `(S, C0 x)` and `(S', C2 x)` match the exact same backgrounds!
  have hR1_iff : ∀ (x : Fin d₀),
      (∃ p k, slMatches p k (setTwoQ t i i' (slS d₀) (slC0 x))) ↔
      (∀ j : Fin L, j ≠ i → j ≠ i' → slTag (t j) = 0) := by
    intro x; constructor
    · rintro ⟨p, k, hm⟩ j hj1 hj2
      have hp : p = i := by
        by_contra hpi
        have ht := hm.2 i (Ne.symm hpi)
        rw [setTwoQ_first, slTag_S] at ht; split_ifs at ht <;> exact absurd ht (by decide)
      subst hp
      have hk0 : k.val = 0 := by
        have hwp := hm.1; rw [setTwoQ_first] at hwp
        by_contra hnz; simp only [hnz, ↓reduceIte] at hwp
        have := congr_arg Fin.val hwp; simp [slS, slSp] at this
      have hj := hm.2 j hj1
      simp only [hk0, ↓reduceIte, setTwoQ, hj1, hj2] at hj
      exact hj
    · intro hall
      refine ⟨i, ⟨0, hLpos⟩, by simp [setTwoQ_first], fun j hj => ?_⟩
      simp only [↓reduceIte]
      by_cases hj' : j = i'
      · subst hj'; rw [setTwoQ_second _ hne, slTag_C0]
      · simp [setTwoQ, hj, hj', hall j hj hj']
  have hR1'_iff : ∀ (x : Fin d₀),
      (∃ p k, slMatches p k (setTwoQ t i i' (slSp d₀) (slC2 x))) ↔
      (∀ j : Fin L, j ≠ i → j ≠ i' → slTag (t j) = 0) := by
    intro x; constructor
    · rintro ⟨p, k, hm⟩ j hj1 hj2
      have hp : p = i := by
        by_contra hpi
        have ht := hm.2 i (Ne.symm hpi)
        rw [setTwoQ_first, slTag_Sp] at ht; split_ifs at ht <;> exact absurd ht (by decide)
      subst p
      have hk_nz : k.val ≠ 0 := by
        have hwp := hm.1; rw [setTwoQ_first] at hwp
        intro hz; simp only [hz, ↓reduceIte] at hwp
        have := congr_arg Fin.val hwp; simp [slS, slSp] at this
      have hk1 : k.val = 1 := by
        have hwi' := hm.2 i' hne.symm
        rw [setTwoQ_second _ hne, slTag_C2] at hwi'
        have hd : cycDist i i' = 1 := by
          change cycDist i (cycStep hLpos i 1) = 1
          rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
        rw [hd] at hwi'
        simp only [hk_nz, ↓reduceIte] at hwi'
        by_cases hlt : 1 < k.val
        · simp [hlt] at hwi'
        · omega
      have hj := hm.2 j hj1
      have hdj : 1 < cycDist i j := by
        have hpos : 0 < cycDist i j := by
          by_contra h0; exact hj1 ((cycDist_eq_zero_iff hLpos i j).mp (by omega))
        have hne1 : cycDist i j ≠ 1 := by
          intro h1; apply hj2
          have := cycStep_cycDist hLpos i j; rw [h1] at this; exact this.symm
        omega
      simp only [hk1, show ¬ cycDist i j < 1 by omega, show cycDist i j ≠ 1 by omega,
        ↓reduceIte, setTwoQ, hj1, hj2] at hj
      simpa using hj
    · intro hall
      refine ⟨i, ⟨1, by omega⟩, by simp [setTwoQ_first], fun j hj => ?_⟩
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      by_cases hj' : j = i'
      · subst hj'
        have hd : cycDist i i' = 1 := by
          change cycDist i (cycStep hLpos i 1) = 1
          rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
        rw [setTwoQ_second _ hne, slTag_C2, hd]; simp
      · have hpos : 0 < cycDist i j := by
          by_contra h0; exact hj ((cycDist_eq_zero_iff hLpos i j).mp (by omega))
        have hne1 : cycDist i j ≠ 1 := by
          intro h1; apply hj'
          have := cycStep_cycDist hLpos i j; rw [h1] at this; exact this.symm
        simp [setTwoQ, hj, hj', show ¬ cycDist i j < 1 by omega, hne1, hall j hj hj']
  -- Helper for non-seam pairs `(a, b)` with tags `(tA, tB) ∈ {(0,0),(1,1),(1,2),(2,0)}`:
  have hcell_slice : ∀ (fA fB : Fin d₀ → Fin (3 * d₀ + 2)) (tA tB : Fin 5),
      (∀ x, slTag (fA x) = tA ∧ slVal hd₀ (fA x) = x) →
      (∀ y, slTag (fB y) = tB ∧ slVal hd₀ (fB y) = y) →
      tA ≠ 3 → tA ≠ 4 → tB ≠ 3 → tB ≠ 4 →
      (fun q : Fin d₀ × Fin d₀ => sliceQ ψ i i' t (fA q.1, fB q.2)) ∈ opKerQ h := by
    intro fA fB tA tB hfA hfB hA3 hA4 hB3 hB4
    -- Whether `slMatches p k (setTwoQ t i i' (fA x) (fB y))` holds is INDEPENDENT of `(x, y)`!
    have hind : ∀ (p k : Fin L) (x₁ y₁ x₂ y₂ : Fin d₀),
        slMatches p k (setTwoQ t i i' (fA x₁) (fB y₁)) ↔
        slMatches p k (setTwoQ t i i' (fA x₂) (fB y₂)) := by
      have hdir : ∀ (p k : Fin L) (x₁ y₁ x₂ y₂ : Fin d₀),
          slMatches p k (setTwoQ t i i' (fA x₁) (fB y₁)) →
          slMatches p k (setTwoQ t i i' (fA x₂) (fB y₂)) := by
        intro p k x₁ y₁ x₂ y₂ hm
        have hp1 : p ≠ i := by
          intro heq; subst heq; have hwp := hm.1; rw [setTwoQ_first] at hwp
          have ht := congr_arg slTag hwp; rw [(hfA x₁).1] at ht
          split_ifs at ht
          · rw [slTag_S] at ht; exact hA3 ht
          · rw [slTag_Sp] at ht; exact hA4 ht
        have hp2 : p ≠ i' := by
          intro heq; subst heq; have hwp := hm.1; rw [setTwoQ_second _ hne] at hwp
          have ht := congr_arg slTag hwp; rw [(hfB y₁).1] at ht
          split_ifs at ht
          · rw [slTag_S] at ht; exact hB3 ht
          · rw [slTag_Sp] at ht; exact hB4 ht
        refine ⟨by simpa [setTwoQ, hp1, hp2] using hm.1, fun j hj => ?_⟩
        have hmj := hm.2 j hj
        by_cases hj1 : j = i
        · subst hj1; simpa [setTwoQ_first, (hfA x₁).1, (hfA x₂).1] using hmj
        · by_cases hj2 : j = i'
          · subst hj2; simpa [setTwoQ_second _ hne, (hfB y₁).1, (hfB y₂).1] using hmj
          · simpa [setTwoQ, hj1, hj2] using hmj
      intro p k x₁ y₁ x₂ y₂
      exact ⟨hdir p k x₁ y₁ x₂ y₂, hdir p k x₂ y₂ x₁ y₁⟩
    let x0 : Fin d₀ := ⟨0, hd₀⟩
    by_cases hex : ∃ p k : Fin L, slMatches p k (setTwoQ t i i' (fA x0) (fB x0))
    · rcases hex with ⟨p, k, hm0⟩
      have hp1 : p ≠ i := by
        intro heq; subst heq; have hwp := hm0.1; rw [setTwoQ_first] at hwp
        have ht := congr_arg slTag hwp; rw [(hfA x0).1] at ht
        split_ifs at ht
        · rw [slTag_S] at ht; exact hA3 ht
        · rw [slTag_Sp] at ht; exact hA4 ht
      have hp2 : p ≠ i' := by
        intro heq; subst heq; have hwp := hm0.1; rw [setTwoQ_second _ hne] at hwp
        have ht := congr_arg slTag hwp; rw [(hfB x0).1] at ht
        split_ifs at ht
        · rw [slTag_S] at ht; exact hB3 ht
        · rw [slTag_Sp] at ht; exact hB4 ht
      have hd_pos : 0 < cycDist p i := by
        by_contra h0; exact hp1 ((cycDist_eq_zero_iff hLpos p i).mp (by omega)).symm
      have hd'_pos : 0 < cycDist p i' := by
        by_contra h0; exact hp2 ((cycDist_eq_zero_iff hLpos p i').mp (by omega)).symm
      have hd_lt : cycDist p i < L := cycDist_lt hLpos p i
      have hd'_eq : cycDist p i' = cycDist p i + 1 := by
        have hstep := cycDist_succ hLpos p i
        change cycDist p i' = (cycDist p i + 1) % L at hstep
        by_cases hlast : cycDist p i + 1 = L
        · rw [hlast, Nat.mod_self] at hstep; omega
        · rw [hstep, Nat.mod_eq_of_lt (by omega)]
      have hd'_lt : cycDist p i' < L := cycDist_lt hLpos p i'
      let m : Fin (L - 1) := ⟨cycDist p i - 1, by omega⟩
      have hm_lt : m.val + 1 < L - 1 := by dsimp [m]; omega
      have hm_ne : m ≠ ⟨m.val + 1, hm_lt⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hker := ((applyTwoSiteQ_eq_zero_iff h hm_ne φ).mp (hφ_sat m hm_lt)) (decodeWord p t)
      convert hker using 1
      ext ⟨a, b⟩
      have hmab : slMatches p k (setTwoQ t i i' (fA a) (fB b)) :=
        (hind p k x0 x0 a b).mp hm0
      change ψ (setTwoQ t i i' (fA a) (fB b)) =
        φ (setTwoQ (decodeWord p t) m ⟨m.val + 1, hm_lt⟩ a b)
      rw [hψ_eval p k _ hmab]
      congr 1; ext j
      dsimp only [decodeWord]
      have hj_lt : j.val + 1 < L := by have := j.isLt; omega
      by_cases hjm : j = m
      · subst hjm
        have hstep_i : cycStep hLpos p (m.val + 1) = i := by
          have : m.val + 1 = cycDist p i := by dsimp [m]; omega
          rw [this, cycStep_cycDist]
        rw [hstep_i, setTwoQ_first, setTwoQ_first, (hfA a).2]
      · by_cases hjm1 : j = ⟨m.val + 1, hm_lt⟩
        · subst hjm1
          have hstep_i' : cycStep hLpos p (m.val + 1 + 1) = i' := by
            have : m.val + 1 + 1 = cycDist p i' := by dsimp [m]; omega
            rw [this, cycStep_cycDist]
          rw [hstep_i', setTwoQ_second _ hne, setTwoQ_second _ hm_ne, (hfB b).2]
        · have hne1 : cycStep hLpos p (j.val + 1) ≠ i := fun heq => hjm (Fin.ext (by
            have h1 := congr_arg (cycDist p) heq
            rw [cycDist_cycStep, Nat.mod_eq_of_lt hj_lt] at h1
            dsimp [m]; omega))
          have hne2 : cycStep hLpos p (j.val + 1) ≠ i' := fun heq => hjm1 (Fin.ext (by
            have h1 := congr_arg (cycDist p) heq
            rw [cycDist_cycStep, Nat.mod_eq_of_lt hj_lt] at h1
            dsimp [m]; omega))
          simp [setTwoQ, hjm, hjm1, hne1, hne2]
    · push Not at hex
      have hzero : (fun q : Fin d₀ × Fin d₀ => sliceQ ψ i i' t (fA q.1, fB q.2)) = 0 := by
        ext ⟨a, b⟩
        exact hψ_zero _ fun p k hm => hex p k ((hind p k x0 x0 a b).mpr hm)
      rw [hzero]; exact (opKerQ h).zero_mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Forbidden tag pairs vanish on `ψ`!
    intro a b hforb
    refine hψ_zero _ fun p k hm => ?_
    have hok := hmatch_adj p k _ hm
    rw [setTwoQ_first, setTwoQ_second _ hne, hforb] at hok
    exact Bool.noConfusion hok
  · -- R1: `ψ(S, C0 x) = ψ(S', C2 x)`
    intro x
    simp only [sliceQ]
    by_cases hall : ∀ j : Fin L, j ≠ i → j ≠ i' → slTag (t j) = 0
    · have hmL : slMatches i ⟨0, hLpos⟩ (setTwoQ t i i' (slS d₀) (slC0 x)) := by
        refine ⟨by simp [setTwoQ_first], fun j hj => ?_⟩
        simp only [↓reduceIte]
        by_cases hj' : j = i'
        · subst hj'; rw [setTwoQ_second _ hne, slTag_C0]
        · simp [setTwoQ, hj, hj', hall j hj hj']
      have hmR : slMatches i ⟨1, by omega⟩ (setTwoQ t i i' (slSp d₀) (slC2 x)) := by
        refine ⟨by simp [setTwoQ_first], fun j hj => ?_⟩
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        by_cases hj' : j = i'
        · subst hj'
          have hd : cycDist i i' = 1 := by
            change cycDist i (cycStep hLpos i 1) = 1
            rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
          rw [setTwoQ_second _ hne, slTag_C2, hd]; simp
        · have hpos : 0 < cycDist i j := by
            by_contra h0; exact hj ((cycDist_eq_zero_iff hLpos i j).mp (by omega))
          have hne1 : cycDist i j ≠ 1 := by
            intro h1; apply hj'
            have := cycStep_cycDist hLpos i j; rw [h1] at this; exact this.symm
          simp [setTwoQ, hj, hj', show ¬ cycDist i j < 1 by omega, hne1, hall j hj hj']
      rw [hψ_eval i ⟨0, hLpos⟩ _ hmL, hψ_eval i ⟨1, by omega⟩ _ hmR]
      congr 1; ext m
      dsimp only [decodeWord]
      by_cases hm0 : m.val = 0
      · have hstep : cycStep hLpos i (m.val + 1) = i' := by rw [hm0]
        rw [hstep, setTwoQ_second _ hne, setTwoQ_second _ hne, slVal_C0, slVal_C2]
      · have hne1 : cycStep hLpos i (m.val + 1) ≠ i := fun heq => by
          have := congr_arg (cycDist i) heq
          rw [cycDist_cycStep, cycDist_self, Nat.mod_eq_of_lt (by have := m.isLt; omega)] at this
          omega
        have hne2 : cycStep hLpos i (m.val + 1) ≠ i' := fun heq => by
          have := congr_arg (cycDist i) heq
          have hd : cycDist i i' = 1 := by
            change cycDist i (cycStep hLpos i 1) = 1
            rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
          rw [cycDist_cycStep, hd, Nat.mod_eq_of_lt (by have := m.isLt; omega)] at this
          omega
        simp [setTwoQ, hne1, hne2]
    · have hL0 : ψ (setTwoQ t i i' (slS d₀) (slC0 x)) = 0 :=
        hψ_zero _ fun p k hm => hall ((hR1_iff x).mp ⟨p, k, hm⟩)
      have hR0 : ψ (setTwoQ t i i' (slSp d₀) (slC2 x)) = 0 :=
        hψ_zero _ fun p k hm => hall ((hR1'_iff x).mp ⟨p, k, hm⟩)
      rw [hL0, hR0]
  · -- R2: `ψ(C2 x, C0 y) = ψ(C1 x, C2 y)`
    intro x y
    simp only [sliceQ]
    -- Show exact correspondence of `slMatches p k (L)` with `slMatches p (k + 1) (R)`!
    have hLtoR : ∀ (p k : Fin L), slMatches p k (setTwoQ t i i' (slC2 x) (slC0 y)) →
        ∃ hk' : k.val + 1 < L, slMatches p ⟨k.val + 1, hk'⟩ (setTwoQ t i i' (slC1 x) (slC2 y)) := by
      intro p k hm
      have hp1 : p ≠ i := by
        intro heq; subst heq; have hwp := hm.1; rw [setTwoQ_first] at hwp
        have ht := congr_arg slTag hwp; rw [slTag_C2] at ht
        split_ifs at ht <;> simp [slTag_S, slTag_Sp] at ht
      have hp2 : p ≠ i' := by
        intro heq; subst heq; have hwp := hm.1; rw [setTwoQ_second _ hne] at hwp
        have ht := congr_arg slTag hwp; rw [slTag_C0] at ht
        split_ifs at ht <;> simp [slTag_S, slTag_Sp] at ht
      have hk_nz : k.val ≠ 0 := by
        intro hz
        have hwi := hm.2 i hp1.symm; rw [setTwoQ_first, slTag_C2] at hwi
        simp [hz] at hwi
      have hdi_eq : cycDist p i = k.val := by
        have hwi := hm.2 i hp1.symm; rw [setTwoQ_first, slTag_C2] at hwi
        simp only [hk_nz, ↓reduceIte] at hwi
        by_cases hlt : cycDist p i < k.val
        · simp [hlt] at hwi
        · by_cases heq : cycDist p i = k.val
          · exact heq
          · simp [hlt, heq] at hwi
      have hdi'_eq : cycDist p i' = k.val + 1 := by
        have hstep := cycDist_succ hLpos p i
        change cycDist p i' = (cycDist p i + 1) % L at hstep
        rw [hdi_eq] at hstep
        have hpos : 0 < cycDist p i' := by
          by_contra h0; exact hp2 ((cycDist_eq_zero_iff hLpos p i').mp (by omega)).symm
        by_cases hlast : k.val + 1 = L
        · rw [hlast, Nat.mod_self] at hstep; omega
        · rw [hstep, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      have hk' : k.val + 1 < L := by rw [← hdi'_eq]; exact cycDist_lt hLpos p i'
      refine ⟨hk', ?_, fun j hj => ?_⟩
      · have hwp := hm.1
        simp only [setTwoQ, hp1, hp2, ↓reduceIte, hk_nz] at hwp ⊢
        simpa [show k.val + 1 ≠ 0 by omega] using hwp
      · simp only [show k.val + 1 ≠ 0 by omega, ↓reduceIte]
        by_cases hj1 : j = i
        · subst hj1; rw [setTwoQ_first, slTag_C1, hdi_eq]; simp
        · by_cases hj2 : j = i'
          · subst hj2; rw [setTwoQ_second _ hne, slTag_C2, hdi'_eq]; simp
          · have hmj := hm.2 j hj
            simp only [setTwoQ, hj1, hj2, ↓reduceIte, hk_nz] at hmj ⊢
            have hne_k : cycDist p j ≠ k.val := fun e => hj1 (by
              rw [← cycStep_cycDist hLpos p j, e, ← hdi_eq, cycStep_cycDist])
            have hne_k1 : cycDist p j ≠ k.val + 1 := fun e => hj2 (by
              rw [← cycStep_cycDist hLpos p j, e, ← hdi'_eq, cycStep_cycDist])
            by_cases hlt : cycDist p j < k.val
            · simp [hlt, show cycDist p j < k.val + 1 by omega] at hmj ⊢; exact hmj
            · simp [hlt, hne_k, show ¬ cycDist p j < k.val + 1 by omega, hne_k1] at hmj ⊢; exact hmj
    have hRtoL : ∀ (p k : Fin L), slMatches p k (setTwoQ t i i' (slC1 x) (slC2 y)) →
        ∃ hk' : 1 ≤ k.val, slMatches p ⟨k.val - 1, by have := k.isLt; omega⟩ (setTwoQ t i i' (slC2 x) (slC0 y)) := by
      intro p k hm
      have hp1 : p ≠ i := by
        intro heq; subst heq; have hwp := hm.1; rw [setTwoQ_first] at hwp
        have ht := congr_arg slTag hwp; rw [slTag_C1] at ht
        split_ifs at ht <;> simp [slTag_S, slTag_Sp] at ht
      have hp2 : p ≠ i' := by
        intro heq; subst heq; have hwp := hm.1; rw [setTwoQ_second _ hne] at hwp
        have ht := congr_arg slTag hwp; rw [slTag_C2] at ht
        split_ifs at ht <;> simp [slTag_S, slTag_Sp] at ht
      have hk_nz : k.val ≠ 0 := by
        intro hz
        have hwi' := hm.2 i' hp2.symm; rw [setTwoQ_second _ hne, slTag_C2] at hwi'
        simp [hz] at hwi'
      have hdi'_eq : cycDist p i' = k.val := by
        have hwi' := hm.2 i' hp2.symm; rw [setTwoQ_second _ hne, slTag_C2] at hwi'
        simp only [hk_nz, ↓reduceIte] at hwi'
        by_cases hlt : cycDist p i' < k.val
        · simp [hlt] at hwi'
        · by_cases heq : cycDist p i' = k.val
          · exact heq
          · simp [hlt, heq] at hwi'
      have hdi_lt : cycDist p i < k.val := by
        have hwi := hm.2 i hp1.symm; rw [setTwoQ_first, slTag_C1] at hwi
        simp only [hk_nz, ↓reduceIte] at hwi
        by_cases hlt : cycDist p i < k.val
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hwi; split_ifs at hwi <;> exact absurd hwi (by decide)
      have hdi_pos : 0 < cycDist p i := by
        by_contra h0; exact hp1 ((cycDist_eq_zero_iff hLpos p i).mp (by omega)).symm
      have hdi_eq : cycDist p i = k.val - 1 := by
        have hstep := cycDist_succ hLpos p i
        change cycDist p i' = (cycDist p i + 1) % L at hstep
        rw [hdi'_eq, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hstep
        omega
      have hk_ge2 : 2 ≤ k.val := by omega
      refine ⟨by omega, ?_, fun j hj => ?_⟩
      · have hwp := hm.1
        simp only [setTwoQ, hp1, hp2, ↓reduceIte, hk_nz] at hwp ⊢
        simpa [show k.val - 1 ≠ 0 by omega] using hwp
      · simp only [show k.val - 1 ≠ 0 by omega, ↓reduceIte]
        by_cases hj1 : j = i
        · subst hj1; rw [setTwoQ_first, slTag_C2, hdi_eq]; simp
        · by_cases hj2 : j = i'
          · subst hj2; rw [setTwoQ_second _ hne, slTag_C0, hdi'_eq]
            simp [show ¬ k.val < k.val - 1 by omega, show k.val ≠ k.val - 1 by omega]
          · have hmj := hm.2 j hj
            simp only [setTwoQ, hj1, hj2, ↓reduceIte, hk_nz] at hmj ⊢
            have hne_k : cycDist p j ≠ k.val := fun e => hj2 (by
              rw [← cycStep_cycDist hLpos p j, e, ← hdi'_eq, cycStep_cycDist])
            have hne_km1 : cycDist p j ≠ k.val - 1 := fun e => hj1 (by
              rw [← cycStep_cycDist hLpos p j, e, ← hdi_eq, cycStep_cycDist])
            by_cases hlt : cycDist p j < k.val - 1
            · simp [hlt, show cycDist p j < k.val by omega] at hmj ⊢; exact hmj
            · simp [hlt, hne_km1, show ¬ cycDist p j < k.val by omega, hne_k] at hmj ⊢; exact hmj
    by_cases hex : ∃ p k, slMatches p k (setTwoQ t i i' (slC2 x) (slC0 y))
    · rcases hex with ⟨p, k, hmL⟩
      obtain ⟨hk', hmR⟩ := hLtoR p k hmL
      rw [hψ_eval p k _ hmL, hψ_eval p ⟨k.val + 1, hk'⟩ _ hmR]
      congr 1; ext m; dsimp only [decodeWord]
      by_cases h1 : cycStep hLpos p (m.val + 1) = i
      · rw [h1, setTwoQ_first, setTwoQ_first, slVal_C2, slVal_C1]
      · by_cases h2 : cycStep hLpos p (m.val + 1) = i'
        · rw [h2, setTwoQ_second _ hne, setTwoQ_second _ hne, slVal_C0, slVal_C2]
        · simp [setTwoQ, h1, h2]
    · push Not at hex
      have hL0 : ψ (setTwoQ t i i' (slC2 x) (slC0 y)) = 0 := hψ_zero _ hex
      have hR0 : ψ (setTwoQ t i i' (slC1 x) (slC2 y)) = 0 := hψ_zero _ fun p k hmR => by
        obtain ⟨_, hmL⟩ := hRtoL p k hmR
        exact hex p _ hmL
      rw [hL0, hR0]
  · exact hcell_slice slC0 slC0 0 0 (fun x => ⟨slTag_C0 x, slVal_C0 hd₀ x⟩)
      (fun y => ⟨slTag_C0 y, slVal_C0 hd₀ y⟩) (by decide) (by decide) (by decide) (by decide)
  · exact hcell_slice slC1 slC1 1 1 (fun x => ⟨slTag_C1 x, slVal_C1 hd₀ x⟩)
      (fun y => ⟨slTag_C1 y, slVal_C1 hd₀ y⟩) (by decide) (by decide) (by decide) (by decide)
  · exact hcell_slice slC1 slC2 1 2 (fun x => ⟨slTag_C1 x, slVal_C1 hd₀ x⟩)
      (fun y => ⟨slTag_C2 y, slVal_C2 hd₀ y⟩) (by decide) (by decide) (by decide) (by decide)
  · exact hcell_slice slC2 slC0 2 0 (fun x => ⟨slTag_C2 x, slVal_C2 hd₀ x⟩)
      (fun y => ⟨slTag_C0 y, slVal_C0 hd₀ y⟩) (by decide) (by decide) (by decide) (by decide)

/-- **Forward Direction (Soundness) of `seamLiftOp`**:
    For EVERY `L ≥ 2`, `IsFF1DPeriodicQ (seamLiftOp h) L → IsFF1DOpenQ h (L - 1)`! -/
theorem isFF1DOpenQ_of_isFF1DPeriodicQ_seamLiftOp {d₀ L : ℕ} (hd₀ : 0 < d₀) (hL : 2 ≤ L)
    {h : TwoQuditOp d₀} (hh : h.PosSemidef) (hper : IsFF1DPeriodicQ (seamLiftOp h) L) :
    IsFF1DOpenQ h (L - 1) := by
  classical
  have hLpos : 0 < L := by omega
  rcases hper with ⟨ψ, hψ_ne, hψ_sat⟩
  have hker : ∀ (i : Fin L) (t : Fin L → Fin (3 * d₀ + 2)),
      sliceQ ψ i (cycStep hLpos i 1) t ∈ opKerQ (seamLiftOp h) := fun i =>
    (applyTwoSiteQ_eq_zero_iff (seamLiftOp h) (cycStep_one_ne hL i) ψ).mp (hψ_sat i)
  have hforb : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (i : Fin L),
      slTagAdj (slTag (w i)) (slTag (w (cycStep hLpos i 1))) = false → ψ w = 0 := by
    intro w i hf
    have h0 := ((mem_opKerQ_seamLiftOp_iff hh _).mp (hker i w)).1 _ _ hf
    simpa [sliceQ, setTwoQ_self] using h0
  have hR1 : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (i : Fin L) (x : Fin d₀),
      ψ (setTwoQ w i (cycStep hLpos i 1) (slS d₀) (slC0 x)) =
      ψ (setTwoQ w i (cycStep hLpos i 1) (slSp d₀) (slC2 x)) := fun w i x =>
    ((mem_opKerQ_seamLiftOp_iff hh _).mp (hker i w)).2.1 x
  have hR2 : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (i : Fin L) (x y : Fin d₀),
      ψ (setTwoQ w i (cycStep hLpos i 1) (slC2 x) (slC0 y)) =
      ψ (setTwoQ w i (cycStep hLpos i 1) (slC1 x) (slC2 y)) := fun w i x y =>
    ((mem_opKerQ_seamLiftOp_iff hh _).mp (hker i w)).2.2.1 x y
  -- Helper: forward sweep starting from `S` at `p` followed by `r ≥ 1` tag-0 cells!
  have hsweep_fwd : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (p : Fin L) (r : ℕ) (hr1 : 1 ≤ r) (hrL : r < L),
      w p = slS d₀ →
      (∀ t : ℕ, 1 ≤ t → t ≤ r → slTag (w (cycStep hLpos p t)) = 0) →
      ∃ w' : Fin L → Fin (3 * d₀ + 2),
        ψ w' = ψ w ∧
        slTag (w' (cycStep hLpos p r)) = 2 ∧
        (∀ j : Fin L, r < cycDist p j → w' j = w j) := by
    intro w p r hr1 hrL hwp hall0
    -- Build `sw m` for `1 ≤ m ≤ r`: `S'` at `p`, `1` at `1..m-1`, `2` at `m`, unchanged elsewhere.
    let sw (m : ℕ) : Fin L → Fin (3 * d₀ + 2) := fun j =>
      if j = p then slSp d₀
      else if cycDist p j < m then slC1 (slVal hd₀ (w j))
      else if cycDist p j = m then slC2 (slVal hd₀ (w j))
      else w j
    have hsw_eq : ∀ m : ℕ, 1 ≤ m → m ≤ r → ψ (sw m) = ψ w := by
      intro m hm1 hmr
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          let x := slVal hd₀ (w (cycStep hLpos p 1))
          have h1 := hR1 w p x
          have hL_eq : setTwoQ w p (cycStep hLpos p 1) (slS d₀) (slC0 x) = w := by
            have hw1 : w (cycStep hLpos p 1) = slC0 x := sl_eq_C0 hd₀ (hall0 1 le_rfl (by omega))
            rw [← hwp, ← hw1, setTwoQ_self]
          have hR_eq : setTwoQ w p (cycStep hLpos p 1) (slSp d₀) (slC2 x) = sw 1 := by
            ext j
            by_cases hj1 : j = p
            · subst hj1; simp [setTwoQ_first, sw]
            · by_cases hj2 : j = cycStep hLpos p 1
              · subst hj2
                have hd : cycDist p (cycStep hLpos p 1) = 1 := by
                  rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
                simp [setTwoQ_second _ (cycStep_one_ne hL p), sw, hj1, hd, x]
              · have hpos : 0 < cycDist p j := by
                  by_contra h0; exact hj1 ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
                have hne1 : cycDist p j ≠ 1 := fun e => hj2 (by rw [← cycStep_cycDist hLpos p j, e])
                simp [setTwoQ, sw, hj1, hj2, show ¬ cycDist p j < 1 by omega, hne1]
          rw [hL_eq, hR_eq] at h1
          exact h1.symm
        · have hprev := ih (by omega) (by omega)
          let im : Fin L := cycStep hLpos p m
          let im1 : Fin L := cycStep hLpos im 1
          have him1 : im1 = cycStep hLpos p (m + 1) := by dsimp [im1, im]; rw [cycStep_add]
          let x := slVal hd₀ (w im)
          let y := slVal hd₀ (w im1)
          have h2 := hR2 (sw m) im x y
          have hdm : cycDist p im = m := by dsimp [im]; rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
          have hdm1 : cycDist p im1 = m + 1 := by rw [him1, cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
          have him_ne : im ≠ p := fun e => by rw [e, cycDist_self] at hdm; omega
          have him1_ne : im1 ≠ p := fun e => by rw [e, cycDist_self] at hdm1; omega
          have hL_eq : setTwoQ (sw m) im im1 (slC2 x) (slC0 y) = sw m := by
            have ha : sw m im = slC2 x := by simp [sw, him_ne, hdm, x]
            have hb : sw m im1 = slC0 y := by
              simp only [sw, him1_ne, hdm1, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, ↓reduceIte]
              exact sl_eq_C0 hd₀ (by rw [him1]; exact hall0 (m + 1) (by omega) hmr)
            rw [← ha, ← hb, setTwoQ_self]
          have hR_eq : setTwoQ (sw m) im im1 (slC1 x) (slC2 y) = sw (m + 1) := by
            ext j
            by_cases hj1 : j = im
            · subst hj1; simp [setTwoQ_first, sw, him_ne, hdm, x]
            · by_cases hj2 : j = im1
              · subst hj2
                have h2eq : setTwoQ (sw m) im im1 (slC1 x) (slC2 y) im1 = slC2 y :=
                  setTwoQ_second (sw m) (cycStep_one_ne hL im) (slC1 x) (slC2 y)
                rw [h2eq]; simp [sw, him1_ne, hdm1, y]
              · have hne_m : cycDist p j ≠ m := fun e => hj1 (by
                  rw [← cycStep_cycDist hLpos p j, e])
                have hne_m1 : cycDist p j ≠ m + 1 := fun e => hj2 (by
                  rw [← cycStep_cycDist hLpos p j, e, ← him1])
                by_cases hjp : j = p
                · subst hjp; simp [setTwoQ, hj1, hj2, sw]
                · by_cases hlt : cycDist p j < m
                  · simp [setTwoQ, hj1, hj2, sw, hjp, hlt, show cycDist p j < m + 1 by omega]
                  · simp [setTwoQ, hj1, hj2, sw, hjp, hlt, hne_m,
                          show ¬ cycDist p j < m + 1 by omega, hne_m1]
          rw [hL_eq, hR_eq] at h2
          rw [← h2, hprev]
    refine ⟨sw r, hsw_eq r hr1 le_rfl, ?_, fun j hj => ?_⟩
    · have hdr : cycDist p (cycStep hLpos p r) = r := by rw [cycDist_cycStep, Nat.mod_eq_of_lt hrL]
      have hne_p : cycStep hLpos p r ≠ p := fun e => by rw [e, cycDist_self] at hdr; omega
      simp [sw, hne_p, hdr, slTag_C2]
    · have hjp : j ≠ p := fun e => by rw [e, cycDist_self] at hj; omega
      simp [sw, hjp, show ¬ cycDist p j < r by omega, show cycDist p j ≠ r by omega]
  -- Helper: backward sweep turning `S'` at `p` + `1..1, 2` (at offset `k`) into `S` + `0..0`!
  have hsweep_bwd : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (p : Fin L) (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L),
      w p = slSp d₀ →
      (∀ t : ℕ, 1 ≤ t → t < k → slTag (w (cycStep hLpos p t)) = 1) →
      slTag (w (cycStep hLpos p k)) = 2 →
      ∃ w' : Fin L → Fin (3 * d₀ + 2),
        ψ w' = ψ w ∧
        w' p = slS d₀ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ k → slTag (w' (cycStep hLpos p t)) = 0) ∧
        (∀ j : Fin L, k < cycDist p j → w' j = w j) := by
    intro w p k hk1 hkL hwp hall1 hk2
    let bw (m : ℕ) : Fin L → Fin (3 * d₀ + 2) := fun j =>
      if j = p then if m = 0 then slS d₀ else slSp d₀
      else if cycDist p j ≤ k then
        if m = 0 then slC0 (slVal hd₀ (w j))
        else if cycDist p j < m then slC1 (slVal hd₀ (w j))
        else if cycDist p j = m then slC2 (slVal hd₀ (w j))
        else slC0 (slVal hd₀ (w j))
      else w j
    have hbw_k : bw k = w := by
      ext j
      by_cases hjp : j = p
      · subst hjp; simp [bw, show k ≠ 0 by omega, hwp]
      · by_cases hle : cycDist p j ≤ k
        · have hpos : 0 < cycDist p j := by
            by_contra h0; exact hjp ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
          have hstep : cycStep hLpos p (cycDist p j) = j := cycStep_cycDist hLpos p j
          by_cases hlt : cycDist p j < k
          · simp only [bw, hjp, hle, show k ≠ 0 by omega, hlt, ↓reduceIte]
            have h1 := hall1 _ hpos hlt; rw [hstep] at h1
            exact congr_arg Fin.val (sl_eq_C1 hd₀ h1).symm
          · have heq : cycDist p j = k := by omega
            simp only [bw, hjp, show k ≠ 0 by omega, heq, le_refl, lt_irrefl, ↓reduceIte]
            have h2 : slTag (w j) = 2 := by rw [← hstep, heq]; exact hk2
            exact congr_arg Fin.val (sl_eq_C2 hd₀ h2).symm
        · simp [bw, hjp, hle]
    have hbw_step : ∀ m : ℕ, m < k → ψ (bw m) = ψ (bw (m + 1)) := by
      intro m hmk
      by_cases hm0 : m = 0
      · subst hm0
        let x := slVal hd₀ (w (cycStep hLpos p 1))
        have h1 := hR1 (bw 1) p x
        have hR_eq : setTwoQ (bw 1) p (cycStep hLpos p 1) (slSp d₀) (slC2 x) = bw 1 := by
          have ha : bw 1 p = slSp d₀ := by simp [bw]
          have hd1 : cycDist p (cycStep hLpos p 1) = 1 := by rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
          have hne1 : cycStep hLpos p 1 ≠ p := fun e => by rw [e, cycDist_self] at hd1; omega
          have hb : bw 1 (cycStep hLpos p 1) = slC2 x := by simp [bw, hne1, hd1, hk1, x]
          rw [← ha, ← hb, setTwoQ_self]
        have hL_eq : setTwoQ (bw 1) p (cycStep hLpos p 1) (slS d₀) (slC0 x) = bw 0 := by
          ext j
          by_cases hj1 : j = p
          · subst hj1; simp [setTwoQ_first, bw]
          · by_cases hj2 : j = cycStep hLpos p 1
            · subst hj2
              have hd1 : cycDist p (cycStep hLpos p 1) = 1 := by rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
              simp [setTwoQ_second _ (cycStep_one_ne hL p), bw, hj1, hd1, hk1, x]
            · have hpos : 0 < cycDist p j := by
                by_contra h0; exact hj1 ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
              have hne1 : cycDist p j ≠ 1 := fun e => hj2 (by rw [← cycStep_cycDist hLpos p j, e])
              by_cases hle : cycDist p j ≤ k
              · simp [setTwoQ, hj1, hj2, bw, hle, show ¬ cycDist p j < 1 by omega, hne1]
              · simp [setTwoQ, hj1, hj2, bw, hle]
        rw [hL_eq, hR_eq] at h1; exact h1
      · let im : Fin L := cycStep hLpos p m
        let im1 : Fin L := cycStep hLpos im 1
        have him1 : im1 = cycStep hLpos p (m + 1) := by dsimp [im1, im]; rw [cycStep_add]
        let x := slVal hd₀ (w im)
        let y := slVal hd₀ (w im1)
        have h2 := hR2 (bw (m + 1)) im x y
        have hdm : cycDist p im = m := by dsimp [im]; rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
        have hdm1 : cycDist p im1 = m + 1 := by rw [him1, cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
        have him_ne : im ≠ p := fun e => by rw [e, cycDist_self] at hdm; omega
        have him1_ne : im1 ≠ p := fun e => by rw [e, cycDist_self] at hdm1; omega
        have hR_eq : setTwoQ (bw (m + 1)) im im1 (slC1 x) (slC2 y) = bw (m + 1) := by
          have ha : bw (m + 1) im = slC1 x := by
            simp [bw, him_ne, hdm, show m ≤ k by omega, x]
          have hb : bw (m + 1) im1 = slC2 y := by
            simp [bw, him1_ne, hdm1, show m + 1 ≤ k by omega, y]
          rw [← ha, ← hb, setTwoQ_self]
        have hL_eq : setTwoQ (bw (m + 1)) im im1 (slC2 x) (slC0 y) = bw m := by
          ext j
          by_cases hj1 : j = im
          · subst hj1; simp [setTwoQ_first, bw, him_ne, hdm, show m ≤ k by omega, hm0, x]
          · by_cases hj2 : j = im1
            · subst hj2
              have h2eq : setTwoQ (bw (m + 1)) im im1 (slC2 x) (slC0 y) im1 = slC0 y :=
                setTwoQ_second (bw (m + 1)) (cycStep_one_ne hL im) (slC2 x) (slC0 y)
              rw [h2eq]
              simp [bw, him1_ne, hdm1, show m + 1 ≤ k by omega, hm0, show ¬ m + 1 < m by omega, y]
            · have hne_m : cycDist p j ≠ m := fun e => hj1 (by rw [← cycStep_cycDist hLpos p j, e])
              have hne_m1 : cycDist p j ≠ m + 1 := fun e => hj2 (by rw [← cycStep_cycDist hLpos p j, e, ← him1])
              by_cases hjp : j = p
              · subst hjp; simp [setTwoQ, hj1, hj2, bw, hm0]
              · by_cases hle : cycDist p j ≤ k
                · by_cases hlt : cycDist p j < m
                  · simp [setTwoQ, hj1, hj2, bw, hjp, hle, hm0, hlt, show cycDist p j < m + 1 by omega]
                  · simp [setTwoQ, hj1, hj2, bw, hjp, hle, hm0, hlt, hne_m,
                          show ¬ cycDist p j < m + 1 by omega, hne_m1]
                · simp [setTwoQ, hj1, hj2, bw, hjp, hle]
        rw [hL_eq, hR_eq] at h2; exact h2
    have hbw0 : ψ (bw 0) = ψ w := by
      have hdesc : ∀ d : ℕ, d ≤ k → ψ (bw (k - d)) = ψ w := by
        intro d; induction d with
        | zero => intro _; simp [hbw_k]
        | succ d ih =>
          intro hd
          have h1 := hbw_step (k - (d + 1)) (by omega)
          have heq : k - (d + 1) + 1 = k - d := by omega
          rw [heq] at h1
          exact h1.trans (ih (by omega))
      simpa using hdesc k le_rfl
    refine ⟨bw 0, hbw0, by simp [bw], fun t ht1 htk => ?_, fun j hj => ?_⟩
    · have hdt : cycDist p (cycStep hLpos p t) = t := by rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
      have hne_p : cycStep hLpos p t ≠ p := fun e => by rw [e, cycDist_self] at hdt; omega
      simp [bw, hne_p, hdt, htk, slTag_C0]
    · have hjp : j ≠ p := fun e => by rw [e, cycDist_self] at hj; omega
      simp [bw, hjp, show ¬ cycDist p j ≤ k by omega]
  -- Helper: from `S'` at `p` followed by `r - 1` non-seams and a seam at `p + r` (or back to `p` when `r = L`),
  -- find the unique `k ∈ [1, r - 1]` with tag `2` and tags `1` on `[1, k - 1]`!
  have hfind_wave : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (p : Fin L) (r : ℕ) (hr2 : 2 ≤ r) (hrL : r ≤ L),
      ψ w ≠ 0 → w p = slSp d₀ → slIsSeam (w (cycStep hLpos p r)) = true →
      (∀ t : ℕ, 1 ≤ t → t < r → slIsSeam (w (cycStep hLpos p t)) = false) →
      ∃ k : ℕ, 1 ≤ k ∧ k < r ∧
        (∀ t : ℕ, 1 ≤ t → t < k → slTag (w (cycStep hLpos p t)) = 1) ∧
        slTag (w (cycStep hLpos p k)) = 2 := by
    intro w p r hr2 hrL hne0 hwp hseam_r hno_seam
    have hok : ∀ i : Fin L, slTagAdj (slTag (w i)) (slTag (w (cycStep hLpos i 1))) = true := by
      intro i
      cases h' : slTagAdj (slTag (w i)) (slTag (w (cycStep hLpos i 1))) with
      | true => rfl
      | false => exact absurd (hforb w i h') hne0
    -- Prove there exists `t ∈ [1, r - 1]` with tag ≠ 1 (actually = 2), else `p + (r - 1)` has tag 1 before seam!
    have hex_not1 : ∃ t : ℕ, 1 ≤ t ∧ t < r ∧ slTag (w (cycStep hLpos p t)) ≠ 1 := by
      by_contra hall; push Not at hall
      have hlast1 : slTag (w (cycStep hLpos p (r - 1))) = 1 := hall (r - 1) (by omega) (by omega)
      have hstep := hok (cycStep hLpos p (r - 1))
      rw [cycStep_add, show r - 1 + 1 = r by omega, hlast1] at hstep
      rcases (slIsSeam_iff_tag _).mp hseam_r with ht3 | ht4
      · rw [ht3] at hstep; exact Bool.noConfusion hstep
      · rw [ht4] at hstep; exact Bool.noConfusion hstep
    let k := Nat.find hex_not1
    have hk_spec : 1 ≤ k ∧ k < r ∧ slTag (w (cycStep hLpos p k)) ≠ 1 := Nat.find_spec hex_not1
    have hk_min : ∀ t, 1 ≤ t → t < k → slTag (w (cycStep hLpos p t)) = 1 := by
      intro t ht1 htk
      by_contra hne1
      exact Nat.find_min hex_not1 htk ⟨ht1, by omega, hne1⟩
    have hk2 : slTag (w (cycStep hLpos p k)) = 2 := by
      have hprev := hok (cycStep hLpos p (k - 1))
      rw [cycStep_add, show k - 1 + 1 = k by omega] at hprev
      by_cases hk1 : k = 1
      · rw [hk1] at hprev ⊢
        simp only [Nat.sub_self, cycStep_zero, hwp, slTag_Sp] at hprev
        have hk_ne1 : slTag (w (cycStep hLpos p 1)) ≠ 1 := by simpa [hk1] using hk_spec.2.2
        generalize ht : slTag (w (cycStep hLpos p 1)) = tg at hprev hk_ne1 ⊢
        fin_cases tg <;> simp [slTagAdj] at hprev hk_ne1 ⊢
      · have hp1 : slTag (w (cycStep hLpos p (k - 1))) = 1 := hk_min (k - 1) (by omega) (by omega)
        rw [hp1] at hprev
        have hk_ne1 := hk_spec.2.2
        generalize ht : slTag (w (cycStep hLpos p k)) = tg at hprev hk_ne1 ⊢
        fin_cases tg <;> simp [slTagAdj] at hprev hk_ne1 ⊢
    exact ⟨k, hk_spec.1, hk_spec.2.1, hk_min, hk2⟩
  -- Helper: from `S` at `p`, all non-seams up to the next seam `p + r` have tag `0`!
  have hS_run0 : ∀ (w : Fin L → Fin (3 * d₀ + 2)) (p : Fin L) (r : ℕ) (hrL : r ≤ L),
      ψ w ≠ 0 → w p = slS d₀ →
      (∀ t : ℕ, 1 ≤ t → t < r → slIsSeam (w (cycStep hLpos p t)) = false) →
      ∀ t : ℕ, 1 ≤ t → t < r → slTag (w (cycStep hLpos p t)) = 0 := by
    intro w p r hrL hne0 hwp hno_seam t ht1 htr
    have hok : ∀ i : Fin L, slTagAdj (slTag (w i)) (slTag (w (cycStep hLpos i 1))) = true := by
      intro i
      cases h' : slTagAdj (slTag (w i)) (slTag (w (cycStep hLpos i 1))) with
      | true => rfl
      | false => exact absurd (hforb w i h') hne0
    induction t with
    | zero => omega
    | succ t ih =>
      have hprev := hok (cycStep hLpos p t)
      rw [cycStep_add] at hprev
      by_cases ht0 : t = 0
      · subst ht0
        simp only [cycStep_zero, hwp, slTag_S] at hprev
        generalize ht : slTag (w (cycStep hLpos p 1)) = tg at hprev ⊢
        fin_cases tg <;> simp [slTagAdj] at hprev ⊢
      · have hp0 : slTag (w (cycStep hLpos p t)) = 0 := ih (by omega) (by omega)
        rw [hp0] at hprev
        have hns : slIsSeam (w (cycStep hLpos p (t + 1))) = false := hno_seam (t + 1) (by omega) htr
        have hnot34 : slTag (w (cycStep hLpos p (t + 1))) ≠ 3 ∧ slTag (w (cycStep hLpos p (t + 1))) ≠ 4 := by
          constructor <;> intro h34 <;>
            exact Bool.noConfusion (hns.symm.trans ((slIsSeam_iff_tag _).mpr (by tauto)))
        generalize ht : slTag (w (cycStep hLpos p (t + 1))) = tg at hprev hnot34 ⊢
        fin_cases tg <;> simp [slTagAdj] at hprev hnot34 ⊢
  -- STEP 1: Kill EVERY configuration with `≥ 2` seams by induction on `slSpCount w`!
  let seamSet (w : Fin L → Fin (3 * d₀ + 2)) : Finset (Fin L) :=
    Finset.univ.filter fun i => slIsSeam (w i) = true
  let spCount (w : Fin L → Fin (3 * d₀ + 2)) : ℕ :=
    (Finset.univ.filter fun i => w i = slSp d₀).card
  have hkill_two_seams : ∀ (n : ℕ) (w : Fin L → Fin (3 * d₀ + 2)),
      2 ≤ (seamSet w).card → spCount w ≤ n → ψ w = 0 := by
    intro n
    induction n with
    | zero =>
      intro w hge2 hsp0
      by_contra hne0
      have hnoSp : ∀ i : Fin L, w i ≠ slSp d₀ := by
        intro i hi
        have hmem : i ∈ Finset.univ.filter (fun j : Fin L => w j = slSp d₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hsp_eq : (Finset.univ.filter fun j : Fin L => w j = slSp d₀).card = 0 := by
          dsimp only [spCount] at hsp0; omega
        have hempty : (Finset.univ.filter fun j : Fin L => w j = slSp d₀) = ∅ :=
          Finset.card_eq_zero.mp hsp_eq
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (seamSet w).card)
      have hp_seam : slIsSeam (w p) = true := (Finset.mem_filter.mp hp).2
      have hq_seam : slIsSeam (w q) = true := (Finset.mem_filter.mp hq).2
      have hwp : w p = slS d₀ := ((slIsSeam_iff_eq _).mp hp_seam).resolve_right (hnoSp p)
      -- Find minimal `r ≥ 1` (`r < L`) with `slIsSeam (w (cycStep p r)) = true`!
      have hex_r : ∃ r : ℕ, 1 ≤ r ∧ r < L ∧ slIsSeam (w (cycStep hLpos p r)) = true := by
        refine ⟨cycDist p q, ?_, cycDist_lt hLpos p q, ?_⟩
        · by_contra h0; exact hpq ((cycDist_eq_zero_iff hLpos p q).mp (by omega)).symm
        · rw [cycStep_cycDist]; exact hq_seam
      let r := Nat.find hex_r
      have hr_spec : 1 ≤ r ∧ r < L ∧ slIsSeam (w (cycStep hLpos p r)) = true := Nat.find_spec hex_r
      have hr_no : ∀ t : ℕ, 1 ≤ t → t < r → slIsSeam (w (cycStep hLpos p t)) = false := by
        intro t ht1 htr
        cases h' : slIsSeam (w (cycStep hLpos p t)) with
        | false => rfl
        | true => exact absurd ⟨ht1, by omega, h'⟩ (Nat.find_min hex_r htr)
      have hwr : w (cycStep hLpos p r) = slS d₀ :=
        ((slIsSeam_iff_eq _).mp hr_spec.2.2).resolve_right (hnoSp _)
      have hr2 : 2 ≤ r := by
        by_contra hlt2
        have hr1 : r = 1 := by omega
        rw [hr1] at hwr
        apply hne0
        refine hforb w p ?_
        rw [hwp, hwr, slTag_S]; rfl
      have hall0 := hS_run0 w p r (by omega) hne0 hwp hr_no
      obtain ⟨w', hw'_eq, hw'_2, hw'_keep⟩ := hsweep_fwd w p (r - 1) (by omega) (by omega) hwp
        (fun t ht1 htr => hall0 t ht1 (by omega))
      apply hne0; rw [← hw'_eq]
      refine hforb w' (cycStep hLpos p (r - 1)) ?_
      rw [cycStep_add, show r - 1 + 1 = r by omega, hw'_2]
      have hdr : r - 1 < cycDist p (cycStep hLpos p r) := by
        rw [cycDist_cycStep, Nat.mod_eq_of_lt hr_spec.2.1]; omega
      rw [hw'_keep _ hdr, hwr, slTag_S]; rfl
    | succ n ih =>
      intro w hge2 hsp
      by_cases hsp_le : spCount w ≤ n
      · exact ih w hge2 hsp_le
      · by_contra hne0
        have hsp_pos : 0 < spCount w := by omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hsp_pos
        have hwp : w p = slSp d₀ := (Finset.mem_filter.mp hp).2
        have hp_mem : p ∈ seamSet w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, (slIsSeam_iff_eq _).mpr (Or.inr hwp)⟩
        obtain ⟨q, hq_mem, hqp⟩ : ∃ q ∈ seamSet w, q ≠ p := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (seamSet w).card)
          by_cases hap : a = p
          · exact ⟨b, hb, fun h => hab (hap.trans h.symm)⟩
          · exact ⟨a, ha, hap⟩
        have hq_seam : slIsSeam (w q) = true := (Finset.mem_filter.mp hq_mem).2
        have hex_r : ∃ r : ℕ, 1 ≤ r ∧ r < L ∧ slIsSeam (w (cycStep hLpos p r)) = true := by
          refine ⟨cycDist p q, ?_, cycDist_lt hLpos p q, ?_⟩
          · by_contra h0; exact hqp ((cycDist_eq_zero_iff hLpos p q).mp (by omega))
          · rw [cycStep_cycDist]; exact hq_seam
        let r := Nat.find hex_r
        have hr_spec : 1 ≤ r ∧ r < L ∧ slIsSeam (w (cycStep hLpos p r)) = true := Nat.find_spec hex_r
        have hr_no : ∀ t : ℕ, 1 ≤ t → t < r → slIsSeam (w (cycStep hLpos p t)) = false := by
          intro t ht1 htr
          cases h' : slIsSeam (w (cycStep hLpos p t)) with
          | false => rfl
          | true => exact absurd ⟨ht1, by omega, h'⟩ (Nat.find_min hex_r htr)
        have hr2 : 2 ≤ r := by
          by_contra hlt2
          have hr1 : r = 1 := by omega
          have hsr := hr_spec.2.2; rw [hr1] at hsr
          apply hne0; refine hforb w p ?_
          rw [hwp, slTag_Sp]
          rcases (slIsSeam_iff_tag _).mp hsr with ht3 | ht4
          · rw [ht3]; rfl
          · rw [ht4]; rfl
        obtain ⟨k, hk1, hkr, hall1, hk2⟩ := hfind_wave w p r hr2 (by omega) hne0 hwp hr_spec.2.2 hr_no
        obtain ⟨w', hw'_eq, hw'_p, hw'_0, hw'_keep⟩ := hsweep_bwd w p k hk1 (by omega) hwp hall1 hk2
        -- Check `seamSet w' = seamSet w` and `spCount w' < spCount w`!
        have hseams_eq : seamSet w' = seamSet w := by
          ext j; simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hjp : j = p
          · subst hjp
            rw [hw'_p, hwp]
            simp [(slIsSeam_iff_eq _).mpr (Or.inl rfl), (slIsSeam_iff_eq _).mpr (Or.inr rfl)]
          · by_cases hle : cycDist p j ≤ k
            · have hpos : 0 < cycDist p j := by
                by_contra h0; exact hjp ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
              have hj_step : cycStep hLpos p (cycDist p j) = j := cycStep_cycDist hLpos p j
              have hns_w : slIsSeam (w j) = false := by rw [← hj_step]; exact hr_no _ hpos (by omega)
              have ht0 : slTag (w' j) = 0 := by rw [← hj_step]; exact hw'_0 _ hpos hle
              have hns_w' : slIsSeam (w' j) = false := by
                cases h' : slIsSeam (w' j) with
                | false => rfl
                | true =>
                  rcases (slIsSeam_iff_tag _).mp h' with h3 | h4
                  · rw [ht0] at h3; exact absurd h3 (by decide)
                  · rw [ht0] at h4; exact absurd h4 (by decide)
              rw [hns_w, hns_w']
            · rw [hw'_keep j (by omega)]
        have hsp_drop : spCount w' < spCount w := by
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hjp : j = p
            · subst hjp; rw [hw'_p] at hj
              have := congr_arg Fin.val hj; simp [slS, slSp] at this
            · by_cases hle : cycDist p j ≤ k
              · have hpos : 0 < cycDist p j := by
                  by_contra h0; exact hjp ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
                have ht0 : slTag (w' j) = 0 := by
                  rw [← cycStep_cycDist hLpos p j]; exact hw'_0 _ hpos hle
                rw [hj, slTag_Sp] at ht0; exact absurd ht0 (by decide)
              · rw [hw'_keep j (by omega)] at hj; exact hj
          · intro hsub
            have hp_in := hsub hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw'_p] at hp_in
            have := congr_arg Fin.val hp_in; simp [slS, slSp] at this
        have hzero := ih w' (by rw [hseams_eq]; exact hge2) (by omega)
        exact hne0 (hw'_eq.symm.trans hzero)
  -- STEP 2: Pick `w₀` with `ψ w₀ ≠ 0`; then `(seamSet w₀).card ≤ 1`!
  have hex0 : ∃ w₀ : Fin L → Fin (3 * d₀ + 2), ψ w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ_ne (funext hall)
  rcases hex0 with ⟨w₀, hw₀⟩
  have hle1 : (seamSet w₀).card ≤ 1 := by
    by_contra hgt; exact hw₀ (hkill_two_seams (spCount w₀) w₀ (by omega) le_rfl)
  by_cases hcard0 : (seamSet w₀).card = 0
  · -- Subcase A: `0` seams in `w₀` → every site has tag `0` OR every site has tag `1` → `IsFF1DOpenQ h L` → `L - 1`!
    have hno_seam : ∀ j : Fin L, slIsSeam (w₀ j) = false := by
      intro j
      have hnot : j ∉ seamSet w₀ := by rw [Finset.card_eq_zero.mp hcard0]; simp
      simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases h' : slIsSeam (w₀ j) <;> simp_all
    have hok : ∀ i : Fin L, slTagAdj (slTag (w₀ i)) (slTag (w₀ (cycStep hLpos i 1))) = true := by
      intro i
      cases h' : slTagAdj (slTag (w₀ i)) (slTag (w₀ (cycStep hLpos i 1))) with
      | true => rfl
      | false => exact absurd (hforb w₀ i h') hw₀
    have hnot34 : ∀ j : Fin L, slTag (w₀ j) ≠ 3 ∧ slTag (w₀ j) ≠ 4 := fun j => by
      constructor <;> intro h34 <;>
        exact Bool.noConfusion ((hno_seam j).symm.trans ((slIsSeam_iff_tag _).mpr (by tauto)))
    have hprop0 : ∀ (j : Fin L), slTag (w₀ j) = 0 → ∀ (t : ℕ), slTag (w₀ (cycStep hLpos j t)) = 0 := by
      intro j hj0 t
      induction t with
      | zero => rwa [cycStep_zero]
      | succ t ih =>
        have hstep := hok (cycStep hLpos j t)
        rw [cycStep_add, ih] at hstep
        have hn := hnot34 (cycStep hLpos j (t + 1))
        generalize ht : slTag (w₀ (cycStep hLpos j (t + 1))) = tg at hstep hn ⊢
        fin_cases tg <;> simp [slTagAdj] at hstep hn ⊢
    have hno2 : ∀ j : Fin L, slTag (w₀ j) ≠ 2 := by
      intro j hj2
      have hstep := hok j; rw [hj2] at hstep
      have hn := hnot34 (cycStep hLpos j 1)
      have hnext0 : slTag (w₀ (cycStep hLpos j 1)) = 0 := by
        generalize ht : slTag (w₀ (cycStep hLpos j 1)) = tg at hstep hn ⊢
        fin_cases tg <;> simp [slTagAdj] at hstep hn ⊢
      have hall := hprop0 (cycStep hLpos j 1) hnext0 (L - 1)
      rw [cycStep_add, show 1 + (L - 1) = L by omega, cycStep_L, hj2] at hall
      exact absurd hall (by decide)
    have hall0_or_1 : (∀ j : Fin L, slTag (w₀ j) = 0) ∨ (∀ j : Fin L, slTag (w₀ j) = 1) := by
      by_cases h0 : slTag (w₀ ⟨0, hLpos⟩) = 0
      · left; intro j
        have := hprop0 ⟨0, hLpos⟩ h0 (cycDist ⟨0, hLpos⟩ j)
        rwa [cycStep_cycDist] at this
      · right; intro j
        have hn0 : slTag (w₀ j) ≠ 0 := by
          intro hj0
          have := hprop0 j hj0 (cycDist j ⟨0, hLpos⟩)
          rw [cycStep_cycDist] at this; exact h0 this
        have hn2 := hno2 j; have hn34 := hnot34 j
        generalize ht : slTag (w₀ j) = tg at hn0 hn2 hn34 ⊢
        fin_cases tg <;> simp at hn0 hn2 hn34 ⊢
    have hopenL : IsFF1DOpenQ h L := by
      rcases hall0_or_1 with hall0 | hall1
      · let φ : QState d₀ (Fin L) := fun s => ψ (fun j => slC0 (s j))
        have hφ_ne : φ ≠ 0 := by
          intro h0; apply hw₀
          have h1 := congr_fun h0 (fun j => slVal hd₀ (w₀ j))
          have heq : (fun j => slC0 (slVal hd₀ (w₀ j))) = w₀ := funext fun j => (sl_eq_C0 hd₀ (hall0 j)).symm
          simpa [φ, heq] using h1
        refine ⟨φ, hφ_ne, fun i hi => ?_⟩
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
        have hstep_eq : cycStep hLpos i 1 = ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp [cycStep]; exact Nat.mod_eq_of_lt hi)
        have hk := ((mem_opKerQ_seamLiftOp_iff hh _).mp (hker i (fun j => slC0 (t j)))).2.2.2.1
        convert hk using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext j
        rw [hstep_eq]; simp only [setTwoQ]; split_ifs <;> rfl
      · let φ : QState d₀ (Fin L) := fun s => ψ (fun j => slC1 (s j))
        have hφ_ne : φ ≠ 0 := by
          intro h0; apply hw₀
          have h1 := congr_fun h0 (fun j => slVal hd₀ (w₀ j))
          have heq : (fun j => slC1 (slVal hd₀ (w₀ j))) = w₀ := funext fun j => (sl_eq_C1 hd₀ (hall1 j)).symm
          simpa [φ, heq] using h1
        refine ⟨φ, hφ_ne, fun i hi => ?_⟩
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
        have hstep_eq : cycStep hLpos i 1 = ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp [cycStep]; exact Nat.mod_eq_of_lt hi)
        have hk := ((mem_opKerQ_seamLiftOp_iff hh _).mp (hker i (fun j => slC1 (t j)))).2.2.2.2.1
        convert hk using 1; ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext j
        rw [hstep_eq]; simp only [setTwoQ]; split_ifs <;> rfl
    exact isFF1DOpenQ_mono (by omega) hopenL
  · -- Subcase B: `1` seam in `w₀` (at unique position `p`) → reduce to `S` + all `0`s → `IsFF1DOpenQ h (L - 1)`!
    have hcard1 : (seamSet w₀).card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_seam : slIsSeam (w₀ p) = true := by
      have : p ∈ seamSet w₀ := by rw [hp_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hother_ns : ∀ j : Fin L, j ≠ p → slIsSeam (w₀ j) = false := by
      intro j hjp
      have hnot : j ∉ seamSet w₀ := by rw [hp_eq]; simp [hjp]
      simp only [seamSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases h' : slIsSeam (w₀ j) <;> simp_all
    have hno_seam_t : ∀ t : ℕ, 1 ≤ t → t < L → slIsSeam (w₀ (cycStep hLpos p t)) = false := by
      intro t ht1 htL
      refine hother_ns _ fun heq => ?_
      have := congr_arg (cycDist p) heq
      rw [cycDist_cycStep, cycDist_self, Nat.mod_eq_of_lt htL] at this; omega
    -- Obtain `w₁` with `ψ w₁ ≠ 0`, `w₁ p = slS d₀`, and `∀ t ∈ [1, L-1], slTag (w₁ (p+t)) = 0`!
    have hex_w1 : ∃ w₁ : Fin L → Fin (3 * d₀ + 2),
        ψ w₁ ≠ 0 ∧ w₁ p = slS d₀ ∧
        ∀ t : ℕ, 1 ≤ t → t < L → slTag (w₁ (cycStep hLpos p t)) = 0 := by
      rcases (slIsSeam_iff_eq _).mp hp_seam with hwpS | hwpSp
      · exact ⟨w₀, hw₀, hwpS, hS_run0 w₀ p L le_rfl hw₀ hwpS hno_seam_t⟩
      · have hseamL : slIsSeam (w₀ (cycStep hLpos p L)) = true := by rw [cycStep_L]; exact hp_seam
        obtain ⟨k, hk1, hkL, hall1, hk2⟩ := hfind_wave w₀ p L hL le_rfl hw₀ hwpSp hseamL hno_seam_t
        obtain ⟨w₁, hw₁_eq, hw₁_p, hw₁_0, hw₁_keep⟩ := hsweep_bwd w₀ p k hk1 hkL hwpSp hall1 hk2
        have hw₁_ne : ψ w₁ ≠ 0 := by rw [hw₁_eq]; exact hw₀
        have hw₁_ns : ∀ t : ℕ, 1 ≤ t → t < L → slIsSeam (w₁ (cycStep hLpos p t)) = false := by
          intro t ht1 htL
          by_cases htk : t ≤ k
          · have ht0 := hw₁_0 t ht1 htk
            cases h' : slIsSeam (w₁ (cycStep hLpos p t)) with
            | false => rfl
            | true =>
              rcases (slIsSeam_iff_tag _).mp h' with h3 | h4
              · rw [ht0] at h3; exact absurd h3 (by decide)
              · rw [ht0] at h4; exact absurd h4 (by decide)
          · have hdt : k < cycDist p (cycStep hLpos p t) := by
              rw [cycDist_cycStep, Nat.mod_eq_of_lt htL]; omega
            rw [hw₁_keep _ hdt]; exact hno_seam_t t ht1 htL
        exact ⟨w₁, hw₁_ne, hw₁_p, hS_run0 w₁ p L le_rfl hw₁_ne hw₁_p hw₁_ns⟩
    rcases hex_w1 with ⟨w₁, hw₁_ne, hw₁_p, hw₁_0⟩
    -- Extract the open ground state `φ : QState d₀ (Fin (L - 1))`!
    let embed (u : Fin (L - 1) → Fin d₀) : Fin L → Fin (3 * d₀ + 2) := fun j =>
      if hj : j = p then slS d₀
      else slC0 (u ⟨cycDist p j - 1, by
        have hpos : 0 < cycDist p j := by
          by_contra h0; exact hj ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
        have hlt := cycDist_lt hLpos p j; omega⟩)
    let φ : QState d₀ (Fin (L - 1)) := fun u => ψ (embed u)
    have hφ_ne : φ ≠ 0 := by
      intro h0; apply hw₁_ne
      let u₁ : Fin (L - 1) → Fin d₀ := fun m => slVal hd₀ (w₁ (cycStep hLpos p (m.val + 1)))
      have h1 := congr_fun h0 u₁
      have heq : embed u₁ = w₁ := by
        ext j
        by_cases hjp : j = p
        · subst hjp; simp [embed, hw₁_p]
        · have hpos : 0 < cycDist p j := by
            by_contra h0; exact hjp ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
          have hlt := cycDist_lt hLpos p j
          simp only [embed, hjp, ↓reduceDIte, u₁]
          have hadd : cycDist p j - 1 + 1 = cycDist p j := by omega
          rw [hadd, cycStep_cycDist]
          have h0' : slTag (w₁ j) = 0 := by have := hw₁_0 _ hpos hlt; rwa [cycStep_cycDist] at this
          exact congr_arg Fin.val (sl_eq_C0 hd₀ h0').symm
      simpa [φ, heq] using h1
    refine ⟨φ, hφ_ne, fun m hm => ?_⟩
    have hm_ne : m ≠ ⟨m.val + 1, hm⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hm_ne]; intro u
    let i : Fin L := cycStep hLpos p (m.val + 1)
    let i' : Fin L := cycStep hLpos i 1
    have hi' : i' = cycStep hLpos p (m.val + 2) := by dsimp [i', i]; rw [cycStep_add]
    have hk := ((mem_opKerQ_seamLiftOp_iff hh _).mp (hker i (embed u))).2.2.2.1
    convert hk using 1
    ext ⟨a, b⟩
    simp only [sliceQ, φ]
    congr 1; ext j
    by_cases hj1 : j = i
    · subst hj1
      have hdi : cycDist p i = m.val + 1 := by
        dsimp [i]; rw [cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
      have hip : i ≠ p := fun e => by rw [e, cycDist_self] at hdi; omega
      have hidx : (⟨cycDist p i - 1, by omega⟩ : Fin (L - 1)) = m := Fin.ext (by dsimp; omega)
      simp [embed, hip, hidx, setTwoQ_first]
    · by_cases hj2 : j = i'
      · subst hj2
        have hdi' : cycDist p i' = m.val + 2 := by
          rw [hi', cycDist_cycStep, Nat.mod_eq_of_lt (by omega)]
        have hi'p : i' ≠ p := fun e => by rw [e, cycDist_self] at hdi'; omega
        have hidx : (⟨cycDist p i' - 1, by omega⟩ : Fin (L - 1)) = ⟨m.val + 1, hm⟩ :=
          Fin.ext (by dsimp; omega)
        have h2eq : setTwoQ (embed u) i (cycStep hLpos i 1) (slC0 a) (slC0 b) i' = slC0 b :=
          setTwoQ_second (embed u) (cycStep_one_ne hL i) (slC0 a) (slC0 b)
        rw [h2eq]; simp [embed, hi'p, hidx, setTwoQ_second _ hm_ne]
      · have hj2' : j ≠ cycStep hLpos i 1 := hj2
        by_cases hjp : j = p
        · subst hjp; simp [embed, setTwoQ, hj1, hj2']
        · have hpos : 0 < cycDist p j := by
            by_contra h0; exact hjp ((cycDist_eq_zero_iff hLpos p j).mp (by omega))
          have hlt := cycDist_lt hLpos p j
          have hne_m : (⟨cycDist p j - 1, by omega⟩ : Fin (L - 1)) ≠ m := fun e => hj1 (by
            have hv := congr_arg Fin.val e; dsimp at hv
            rw [← cycStep_cycDist hLpos p j]; dsimp [i]; congr 1; omega)
          have hne_m1 : (⟨cycDist p j - 1, by omega⟩ : Fin (L - 1)) ≠ ⟨m.val + 1, hm⟩ := fun e => hj2 (by
            have hv := congr_arg Fin.val e; dsimp at hv
            rw [← cycStep_cycDist hLpos p j, hi']; congr 1; omega)
          simp [embed, hjp, setTwoQ, hj1, hj2', hne_m, hne_m1]

/-- **Flagship Master Theorem (Exact Black-Box Open-to-Periodic Equivalence)**:
    For EVERY `d₀ ≥ 1`, EVERY PSD interaction `h : TwoQuditOp d₀`, and EVERY ring length `L ≥ 2`:
      `IsFF1DPeriodicQ (seamLiftOp h) L ↔ IsFF1DOpenQ h (L - 1)`. -/
theorem isFF1DPeriodicQ_seamLiftOp_iff {d₀ L : ℕ} (hd₀ : 0 < d₀) (hL : 2 ≤ L)
    {h : TwoQuditOp d₀} (hh : h.PosSemidef) :
    IsFF1DPeriodicQ (seamLiftOp h) L ↔ IsFF1DOpenQ h (L - 1) :=
  ⟨isFF1DOpenQ_of_isFF1DPeriodicQ_seamLiftOp hd₀ hL hh,
   isFF1DPeriodicQ_seamLiftOp_of_open hd₀ hL hh⟩

/-- **Flagship Breakthrough 1A (Exponential `2^{Ω(d)}` 1D Periodic Quantum Cutoff, All `d ≥ 98`)**:
    Shatters Wave 3's `Ω(d² log d)` 1D periodic lower bound (`PU2.BonusScaling`) and EVERY
    polynomial `Ω(d^C)`: for EVERY `d ≥ 98`, with `k = (d - 2) / 48 ≥ 2`, there exists an
    explicit PSD two-qudit interaction `h : TwoQuditOp d` and an exact finite cutoff `M` with
      `k * 2^k + 1 < M ≤ k * 2^k + 2 * k + 3`
    such that:
    1. `∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L` (periodic FF on EVERY ring `< M`);
    2. `¬ IsFF1DPeriodicQ h M` (periodic frustrated at `M`);
    3. `∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L` (periodic frustrated at EVERY ring `≥ M`). -/
theorem qudit_1d_periodic_exponential_lower {d : ℕ} (hd : 98 ≤ d) :
    let k := (d - 2) / 48
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      k * 2 ^ k + 1 < M ∧ M ≤ k * 2 ^ k + 2 * k + 3 ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  intro k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hdim : 3 * (16 * k) + 2 ≤ d := by dsimp [k]; omega
  have hd0 : 0 < 16 * k := by omega
  let hBase := seamLiftOp (exp1DOp k)
  have hBase_psd : hBase.PosSemidef := posSemidef_seamLiftOp (posSemidef_exp1DOp k)
  let h := padOpQ hdim hBase
  have h_psd : h.PosSemidef := posSemidef_padOpQ hdim hBase_psd
  have hiff : ∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ IsFF1DOpenQ (exp1DOp k) (L - 1)) := fun L hL =>
    (isFF1DPeriodicQ_padOpQ_iff hdim hBase_psd hL).trans
      (isFF1DPeriodicQ_seamLiftOp_iff hd0 hL (posSemidef_exp1DOp k))
  have hff_open : IsFF1DOpenQ (exp1DOp k) (k * 2 ^ k) := isFF1DOpenQ_exp1DOp hk
  have hfr_open : ¬ IsFF1DOpenQ (exp1DOp k) (k * 2 ^ k + 2 * k + 2) := not_isFF1DOpenQ_exp1DOp hk
  obtain ⟨M₀, hM₀_gt, hM₀_le, hM₀_ff, hM₀_fr⟩ :=
    exists_exact_cutoff_of_mono (fun hle' h' => isFF1DOpenQ_mono hle' h') hff_open hfr_open
  refine ⟨h, h_psd, M₀ + 1, by omega, by omega, ?_, ?_⟩
  · intro L hL2 hLM
    rw [hiff L hL2]
    exact isFF1DOpenQ_mono (by omega : L - 1 ≤ M₀ - 1) hM₀_ff
  · intro L hLM hperL
    have hL2 : 2 ≤ L := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      nlinarith
    rw [hiff L hL2] at hperL
    exact hM₀_fr (isFF1DOpenQ_mono (by omega : M₀ ≤ L - 1) hperL)

private lemma two_pow_ne_one_C {L : ℕ} (hL : 1 ≤ L) : (2 : ℂ) ^ L ≠ 1 := by
  intro h
  have hN : (2 : ℕ) ^ L = 1 := by exact_mod_cast h
  have hge : 2 ≤ (2 : ℕ) ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  omega

/-- **Flagship Breakthrough 1B (Exponential `2^{Ω(d)}` 1D Periodic Cutoff WITH Infinite Open-vs-Periodic Separation, All `d ≥ 101`)**:
    For EVERY `d ≥ 101`, with `k = (d - 5) / 48 ≥ 2`, there exists an explicit PSD `h : TwoQuditOp d`
    and an exact smallest frustrated periodic ring length `M` with `k * 2^k + 1 < M ≤ k * 2^k + 2 * k + 4`
    such that:
    1. `∀ L : ℕ, IsFF1DOpenQ h L` (1D open FF on **EVERY** chain length — infinite open-vs-periodic separation!);
    2. `∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L` (1D periodic FF on EVERY ring `2 ≤ L < M`);
    3. `¬ IsFF1DPeriodicQ h M` (1D periodic frustrated at `M`). -/
theorem qudit_1d_periodic_exponential_with_open_sep {d : ℕ} (hd : 101 ≤ d) :
    let k := (d - 5) / 48
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      ∃ M : ℕ, k * 2 ^ k + 1 < M ∧ M ≤ k * 2 ^ k + 2 * k + 4 ∧
        (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
        ¬ IsFF1DPeriodicQ h M := by
  classical
  intro k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hdim : (3 * (16 * k) + 2) + (1 + 2 * 1) ≤ d := by dsimp [k]; omega
  have hd0 : 0 < 16 * k := by omega
  let hA := seamLiftOp (exp1DOp k)
  have hA_psd : hA.PosSemidef := posSemidef_seamLiftOp (posSemidef_exp1DOp k)
  let α2 : Fin 1 → Fin 1 → ℂ := fun _ _ => 2
  let hB := perQuadOp 1 1 α2
  have hB_psd : hB.PosSemidef := posSemidef_perQuadOp 1 1 α2
  let hSum := directSumOpQ hA hB
  have hSum_psd : hSum.PosSemidef := posSemidef_directSumOpQ hA_psd hB_psd
  let h := padOpQ hdim hSum
  have h_psd : h.PosSemidef := posSemidef_padOpQ hdim hSum_psd
  -- 1. Infinite 1D open FF (from `hB` via `directSumOpQ` + `padOpQ`)!
  have hopen_all : ∀ L : ℕ, IsFF1DOpenQ h L := by
    intro L
    by_cases hL2 : 2 ≤ L
    · exact (isFF1DOpenQ_padOpQ_iff hdim hSum_psd hL2).mpr
        (isFF1DOpenQ_directSumOpQ_of_right hA_psd hB_psd (isFF1DOpenQ_perQuadOp_all le_rfl α2 L))
    · refine ⟨fun _ => 1, fun h0 => by simpa using congr_fun h0 (fun _ => ⟨0, by omega⟩), fun i hi => ?_⟩
      omega
  -- 2. Periodic FF for all `2 ≤ L ≤ k * 2^k + 1` (from `hA`)!
  have hper_le : ∀ L : ℕ, 2 ≤ L → L ≤ k * 2 ^ k + 1 → IsFF1DPeriodicQ h L := by
    intro L hL2 hLle
    rw [isFF1DPeriodicQ_padOpQ_iff hdim hSum_psd hL2, isFF1DPeriodicQ_directSumOpQ_iff hA_psd hB_psd hL2]
    left
    rw [isFF1DPeriodicQ_seamLiftOp_iff hd0 hL2 (posSemidef_exp1DOp k)]
    exact isFF1DOpenQ_mono (by omega : L - 1 ≤ k * 2 ^ k) (isFF1DOpenQ_exp1DOp hk)
  -- 3. Pick an ODD ring length `L_bad ∈ {k * 2^k + 2*k + 3, k * 2^k + 2*k + 4}` where BOTH `hA` and `hB` fail!
  let L_bad : ℕ :=
    if (k * 2 ^ k + 2 * k + 3) % 2 = 1 then k * 2 ^ k + 2 * k + 3 else k * 2 ^ k + 2 * k + 4
  have hLbad_odd : L_bad % 2 = 1 := by dsimp [L_bad]; split_ifs with h1 <;> omega
  have hLbad_ge : k * 2 ^ k + 2 * k + 3 ≤ L_bad := by dsimp [L_bad]; split_ifs <;> omega
  have hLbad_le : L_bad ≤ k * 2 ^ k + 2 * k + 4 := by dsimp [L_bad]; split_ifs <;> omega
  have hLbad_ge3 : 3 ≤ L_bad := by omega
  have hnot_bad : ¬ IsFF1DPeriodicQ h L_bad := by
    rw [isFF1DPeriodicQ_padOpQ_iff hdim hSum_psd (by omega),
        isFF1DPeriodicQ_directSumOpQ_iff hA_psd hB_psd (by omega)]
    rintro (h1 | h2)
    · rw [isFF1DPeriodicQ_seamLiftOp_iff hd0 (by omega) (posSemidef_exp1DOp k)] at h1
      exact not_isFF1DOpenQ_exp1DOp hk (isFF1DOpenQ_mono (by omega : k * 2 ^ k + 2 * k + 2 ≤ L_bad - 1) h1)
    · rw [isFF1DPeriodicQ_perQuadOp_odd_iff α2 hLbad_ge3 hLbad_odd] at h2
      rcases h2 with ⟨_, _, hpow⟩
      exact two_pow_ne_one_C (by omega : 1 ≤ L_bad) hpow
  -- 4. Extract the exact smallest frustrated `M ≥ 2` via `Nat.find`!
  have hex_bad : ∃ L : ℕ, 2 ≤ L ∧ ¬ IsFF1DPeriodicQ h L := ⟨L_bad, by omega, hnot_bad⟩
  let M := Nat.find hex_bad
  have hM_spec : 2 ≤ M ∧ ¬ IsFF1DPeriodicQ h M := Nat.find_spec hex_bad
  have hM_le : M ≤ L_bad := Nat.find_min' hex_bad ⟨by omega, hnot_bad⟩
  have hM_gt : k * 2 ^ k + 1 < M := by
    by_contra hle; exact hM_spec.2 (hper_le M hM_spec.1 (by omega))
  refine ⟨h, h_psd, hopen_all, M, hM_gt, by omega, ?_, hM_spec.2⟩
  intro L hL2 hLM
  by_contra hnot
  exact Nat.find_min hex_bad hLM ⟨hL2, hnot⟩


/-! ### Part 2: Exact Genuinely-2D Classical Diagonal Open Cutoff `2 * d - 3` for All `d ≥ 4` (`BBWT(4..6)`) -/

/-- Horizontal adjacency for the `(d - 2)`-step column-counter + alternating-reset Wang tile set
    (`d ≥ 4`): normal tiles `0..(d-3)` freely mix horizontally; reset tiles `A = d-2` and `B = d-1`
    strictly alternate (`A ↔ B`). -/
def wang2DLinAdjH (d : ℕ) (a b : Fin d) : Bool :=
  decide ((a.val < d - 2 ∧ b.val < d - 2) ∨
          (a.val = d - 2 ∧ b.val = d - 1) ∨
          (a.val = d - 1 ∧ b.val = d - 2))

/-- Vertical adjacency for the `(d - 2)`-step column-counter + alternating-reset Wang tile set
    (`d ≥ 4`): `i → i + 1` for `0 ≤ i < d - 3`, `d - 3 → {A, B}`, `A → 0`, `B → 1`. -/
def wang2DLinAdjV (d : ℕ) (a b : Fin d) : Bool :=
  decide ((a.val + 1 < d - 2 ∧ b.val = a.val + 1) ∨
          (a.val + 1 = d - 2 ∧ d - 2 ≤ b.val) ∨
          (a.val = d - 2 ∧ b.val = 0) ∨
          (a.val = d - 1 ∧ b.val = 1))

lemma diagOpQ_wang2DLinAdjH_ne_zero {d : ℕ} (hd : 4 ≤ d) :
    diagOpQ (wang2DLinAdjH d) ≠ 0 := by
  intro h0
  let a0 : Fin d := ⟨0, by omega⟩
  let aR : Fin d := ⟨d - 2, by omega⟩
  have he := congr_fun (congr_fun h0 (a0, aR)) (a0, aR)
  have hf : wang2DLinAdjH d a0 aR = false := by
    simp only [wang2DLinAdjH, a0, aR, decide_eq_false_iff_not]; omega
  simp [diagOpQ, hf] at he

lemma diagOpQ_wang2DLinAdjV_ne_zero {d : ℕ} (hd : 4 ≤ d) :
    diagOpQ (wang2DLinAdjV d) ≠ 0 := by
  intro h0
  let a0 : Fin d := ⟨0, by omega⟩
  have he := congr_fun (congr_fun h0 (a0, a0)) (a0, a0)
  have hf : wang2DLinAdjV d a0 a0 = false := by
    simp only [wang2DLinAdjV, a0, decide_eq_false_iff_not]; omega
  simp [diagOpQ, hf] at he

/-- **2D Open Frustration-Freeness at `L = 2 * d - 4`** (`(2d-4) × (2d-4)` tiling). -/
theorem isFF2DOpenQ_wang2DLin {d : ℕ} (hd : 4 ≤ d) :
    IsFF2DOpenQ (diagOpQ (wang2DLinAdjH d)) (diagOpQ (wang2DLinAdjV d)) (2 * d - 4) := by
  rw [isFF2DOpenQ_diag_iff]
  let m : ℕ := d - 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  let w : Fin (2 * d - 4) × Fin (2 * d - 4) → Fin d := fun ⟨r, c⟩ =>
    if hr1 : r.val < m then ⟨r.val, by omega⟩
    else if hr2 : r.val = m then
      if c.val % 2 = 0 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩
    else
      if c.val % 2 = 0 then ⟨r.val - m - 1, by omega⟩ else ⟨r.val - m, by omega⟩
  refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
  · -- Horizontal bond `(r, c) → (r, c + 1)`
    simp only [wang2DLinAdjH, decide_eq_true_eq, w]
    have hr_lt := r.isLt
    split_ifs <;> dsimp only [m] at * <;> omega
  · -- Vertical bond `(r, c) → (r + 1, c)`
    simp only [wang2DLinAdjV, decide_eq_true_eq, w]
    have hr_lt := r.isLt
    split_ifs <;> dsimp only [m] at * <;> omega

/-- **2D Open Frustration at `L = 2 * d - 3`** (`(2d-3) × (2d-3)` is UNSAT):
    any valid tiling has a reset row `r₁ ≤ d - 2` containing both `A` and `B` in columns `0, 1`;
    `d - 2` rows below `r₁`, column `B` must hit a reset row while column `A` is still normal! -/
theorem not_isFF2DOpenQ_wang2DLin {d : ℕ} (hd : 4 ≤ d) :
    ¬ IsFF2DOpenQ (diagOpQ (wang2DLinAdjH d)) (diagOpQ (wang2DLinAdjV d)) (2 * d - 3) := by
  rw [isFF2DOpenQ_diag_iff]
  rintro ⟨w, hH, hV⟩
  let m : ℕ := d - 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  let L : ℕ := 2 * d - 3
  have hLm : L = 2 * m + 1 := by dsimp [L, m]; omega
  -- Column step from a normal cell (`val < m`)!
  have hstep_norm : ∀ (r c : Fin L) (hr : r.val + 1 < L),
      (w (r, c)).val < m →
      ((w (r, c)).val + 1 < m → (w (⟨r.val + 1, hr⟩, c)).val = (w (r, c)).val + 1) ∧
      ((w (r, c)).val + 1 = m → m ≤ (w (⟨r.val + 1, hr⟩, c)).val) := by
    intro r c hr hlt
    have hv := hV r c hr
    simp only [wang2DLinAdjV, decide_eq_true_eq] at hv
    constructor
    · intro h1; rcases hv with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp [m] at * <;> omega
    · intro h1; rcases hv with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp [m] at * <;> omega
  -- Multi-step normal progression along a column!
  have hprog : ∀ (r0 : ℕ) (c : Fin L) (t : ℕ) (hr0 : r0 < L) (hrt : r0 + t < L),
      (w (⟨r0, hr0⟩, c)).val < m → (w (⟨r0, hr0⟩, c)).val + t < m →
      (w (⟨r0 + t, hrt⟩, c)).val = (w (⟨r0, hr0⟩, c)).val + t := by
    intro r0 c t
    induction t with
    | zero => intro _ _ _ _; simp
    | succ t ih =>
      intro hr0 hrt hlt hsum
      have hprev := ih hr0 (by omega) hlt (by omega)
      have hs := (hstep_norm ⟨r0 + t, by omega⟩ c hrt (by omega)).1 (by omega)
      rw [hprev] at hs; simpa [Nat.add_assoc] using hs
  -- Step 1: Find a reset row `r1 ≤ m` (`m ≤ (w (r1, 0)).val`)!
  let c0 : Fin L := ⟨0, by omega⟩
  let c1 : Fin L := ⟨1, by omega⟩
  have hex_r1 : ∃ r1 : ℕ, r1 ≤ m ∧ ∃ hr1 : r1 < L, m ≤ (w (⟨r1, hr1⟩, c0)).val := by
    by_cases h0 : m ≤ (w (c0, c0)).val
    · exact ⟨0, by omega, by omega, h0⟩
    · push Not at h0
      let v0 := (w (c0, c0)).val
      let r1 := m - v0
      have hr1_le : r1 ≤ m := by dsimp [r1]; omega
      have hr1_lt : r1 < L := by omega
      have hpred : (w (⟨r1 - 1, by omega⟩, c0)).val = m - 1 := by
        have h0' : (w (⟨0, by omega⟩, c0)).val < m := h0
        have hp := hprog 0 c0 (r1 - 1) (by omega) (by omega) h0' (by change v0 + (r1 - 1) < m; dsimp [r1, v0]; omega)
        have h1 : (w (⟨0 + (r1 - 1), by omega⟩, c0)).val = v0 + (r1 - 1) := hp
        have h2 : (⟨0 + (r1 - 1), by omega⟩ : Fin L) = ⟨r1 - 1, by omega⟩ := Fin.ext (by simp)
        rw [h2] at h1; dsimp [r1, v0] at h1 ⊢; omega
      have hhit := (hstep_norm ⟨r1 - 1, by omega⟩ c0 (by dsimp [r1, v0]; omega) (by omega)).2 (by omega)
      have heq : (⟨r1 - 1 + 1, by dsimp [r1, v0]; omega⟩ : Fin L) = ⟨r1, hr1_lt⟩ := Fin.ext (by dsimp [r1, v0]; omega)
      rw [heq] at hhit
      exact ⟨r1, hr1_le, hr1_lt, hhit⟩
  rcases hex_r1 with ⟨r1, hr1_le, hr1_lt, hr1_reset⟩
  -- Step 2: Inspect horizontal bond `(r1, 0) → (r1, 1)` to locate `A (= m)` and `B (= m + 1)`!
  have hH_r1 := hH ⟨r1, hr1_lt⟩ c0 (by dsimp [c0]; omega)
  simp only [wang2DLinAdjH, decide_eq_true_eq] at hH_r1
  have hAB : ∃ cA cB : Fin L, (cA = c0 ∧ cB = c1 ∨ cA = c1 ∧ cB = c0) ∧
      (w (⟨r1, hr1_lt⟩, cA)).val = m ∧ (w (⟨r1, hr1_lt⟩, cB)).val = m + 1 := by
    have hlt_c1 : (⟨c0.val + 1, by dsimp [c0]; omega⟩ : Fin L) = c1 := Fin.ext rfl
    rw [hlt_c1] at hH_r1
    rcases hH_r1 with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; dsimp [m] at hr1_reset; omega
    · exact ⟨c0, c1, Or.inl ⟨rfl, rfl⟩, by dsimp [m]; omega, by dsimp [m]; omega⟩
    · exact ⟨c1, c0, Or.inr ⟨rfl, rfl⟩, by dsimp [m]; omega, by dsimp [m]; omega⟩
  rcases hAB with ⟨cA, cB, hcAB, hA, hB⟩
  -- Step 3: At row `r1 + 1`, `cA` has value `0` and `cB` has value `1`!
  have hr1_1 : r1 + 1 < L := by omega
  have hA_next : (w (⟨r1 + 1, hr1_1⟩, cA)).val = 0 := by
    have hv := hV ⟨r1, hr1_lt⟩ cA hr1_1
    simp only [wang2DLinAdjV, decide_eq_true_eq] at hv
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> dsimp [m] at hA <;> omega
  have hB_next : (w (⟨r1 + 1, hr1_1⟩, cB)).val = 1 := by
    have hv := hV ⟨r1, hr1_lt⟩ cB hr1_1
    simp only [wang2DLinAdjV, decide_eq_true_eq] at hv
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> dsimp [m] at hB <;> omega
  -- Step 4: At row `r1 + m < L`, `cA` has value `m - 1 < m` (NORMAL), while `cB` has value `≥ m` (RESET)!
  have hr1_m : r1 + m < L := by omega
  have hA_end : (w (⟨r1 + m, hr1_m⟩, cA)).val < m := by
    have hp := hprog (r1 + 1) cA (m - 1) hr1_1 (by omega) (by omega) (by omega)
    have heq : (⟨r1 + 1 + (m - 1), by omega⟩ : Fin L) = ⟨r1 + m, hr1_m⟩ := Fin.ext (by dsimp; omega)
    rw [heq, hA_next] at hp; omega
  have hB_end : m ≤ (w (⟨r1 + m, hr1_m⟩, cB)).val := by
    have hp := hprog (r1 + 1) cB (m - 2) hr1_1 (by omega) (by omega) (by omega)
    have hhit := (hstep_norm ⟨r1 + 1 + (m - 2), by omega⟩ cB (by dsimp; omega) (by rw [hp, hB_next]; omega)).2 (by rw [hp, hB_next]; omega)
    have heq : (⟨r1 + 1 + (m - 2) + 1, by omega⟩ : Fin L) = ⟨r1 + m, hr1_m⟩ := Fin.ext (by dsimp; omega)
    rwa [heq] at hhit
  -- Step 5: Horizontal bond `(r1 + m, 0) → (r1 + m, 1)` cannot mix normal (`< m`) and reset (`≥ m`)!
  have hH_end := hH ⟨r1 + m, hr1_m⟩ c0 (by dsimp [c0]; omega)
  simp only [wang2DLinAdjH, decide_eq_true_eq] at hH_end
  have hlt_c1 : (⟨c0.val + 1, by dsimp [c0]; omega⟩ : Fin L) = c1 := Fin.ext rfl
  rw [hlt_c1] at hH_end
  have hm1 : d - 1 = m + 1 := by dsimp [m]; omega
  rcases hcAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hH_end with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h2 (by change ¬ (w (⟨r1 + m, hr1_m⟩, c1)).val < m; omega)
    · exact absurd h1 (by change (w (⟨r1 + m, hr1_m⟩, c0)).val ≠ m; omega)
    · rw [hm1] at h1; omega
  · rcases hH_end with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd h1 (by change ¬ (w (⟨r1 + m, hr1_m⟩, c0)).val < m; omega)
    · rw [hm1] at h2; omega
    · exact absurd h2 (by change (w (⟨r1 + m, hr1_m⟩, c1)).val ≠ m; omega)

/-- **Flagship Breakthrough 2A (Exact Genuinely-2D Classical Diagonal Open Cutoff `2 * d - 3` for ALL `d ≥ 4`)**:
    For EVERY `d ≥ 4`, there exist diagonal PSD interactions `(hH, hV)` with `hH ≠ 0` and `hV ≠ 0`
    that are 2D open FF at `(2*d - 4) × (2*d - 4)` and frustrated at `(2*d - 3) × (2*d - 3)`!
    Matches the exact Wang-tile Busy Beaver records `BBWT(4)+1 = 5`, `BBWT(5)+1 = 7`, `BBWT(6)+1 = 9`,
    and strictly surpasses both 1D classical diagonal (`d + 1`) for all `d ≥ 5` and Wave 3's `bin2D`
    (`2^(d/4) + 1`) for all `4 ≤ d ≤ 23`! -/
theorem diag_2d_open_exact_linear_wang {d : ℕ} (hd : 4 ≤ d) :
    ∃ hH hV : TwoQuditOp d,
      hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpenQ hH hV (2 * d - 4) ∧ ¬ IsFF2DOpenQ hH hV (2 * d - 3) :=
  ⟨diagOpQ (wang2DLinAdjH d), diagOpQ (wang2DLinAdjV d),
   posSemidef_diagOpQ _, posSemidef_diagOpQ _,
   diagOpQ_wang2DLinAdjH_ne_zero hd, diagOpQ_wang2DLinAdjV_ne_zero hd,
   isFF2DOpenQ_wang2DLin hd, not_isFF2DOpenQ_wang2DLin hd⟩

/-- Explicit small-`d` milestones: genuinely-2D classical diagonal open cutoffs
    `d = 4 → 5`, `d = 5 → 7`, `d = 6 → 9`. -/
theorem diag_2d_open_small_d_records :
    (∃ hH hV : TwoQuditOp 4, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpenQ hH hV 4 ∧ ¬ IsFF2DOpenQ hH hV 5) ∧
    (∃ hH hV : TwoQuditOp 5, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpenQ hH hV 6 ∧ ¬ IsFF2DOpenQ hH hV 7) ∧
    (∃ hH hV : TwoQuditOp 6, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpenQ hH hV 8 ∧ ¬ IsFF2DOpenQ hH hV 9) :=
  ⟨diag_2d_open_exact_linear_wang (by decide),
   diag_2d_open_exact_linear_wang (by decide),
   diag_2d_open_exact_linear_wang (by decide)⟩


/-! ### Part 3: Genuinely-2D Qutrit (`d = 3`) Classical Diagonal 2D Periodic Cutoff `= 5` (Beating 1D Periodic `= 3`!) -/

/-- Exact 2D periodic torus tiling characterization of 2D diagonal frustration-freeness (`L ≥ 2`). -/
private lemma isFF2DPeriodicQ_diag_iff_w4 {d L : ℕ} (hL : 2 ≤ L) (adjH adjV : Fin d → Fin d → Bool) :
    IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L ↔
      ∃ w : Fin L × Fin L → Fin d,
        (∀ r c : Fin L, adjH (w (r, c)) (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) = true) ∧
        (∀ r c : Fin L, adjV (w (r, c)) (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)) = true) := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hH, hV⟩
    have hex : ∃ w : Fin L × Fin L → Fin d, ψ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨w, hw⟩
    refine ⟨w, fun r c => ?_, fun r c => ?_⟩
    · have hne1 : c ≠ cycStep hLpos c 1 := cycStep_one_ne hL c
      have hne : (r, c) ≠ (r, cycStep hLpos c 1) := fun h => hne1 (congr_arg Prod.snd h)
      have hslice := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adjH) hne ψ).mp (hH r c)) w
      rw [mem_opKerQ_diagOpQ_iff] at hslice
      cases h : adjH (w (r, c)) (w (r, cycStep hLpos c 1)) with
      | true => exact h
      | false =>
        exfalso
        have h0 := hslice (w (r, c)) (w (r, cycStep hLpos c 1)) h
        simp only [sliceQ, setTwoQ_self] at h0
        exact hw h0
    · have hne1 : r ≠ cycStep hLpos r 1 := cycStep_one_ne hL r
      have hne : (r, c) ≠ (cycStep hLpos r 1, c) := fun h => hne1 (congr_arg Prod.fst h)
      have hslice := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adjV) hne ψ).mp (hV r c)) w
      rw [mem_opKerQ_diagOpQ_iff] at hslice
      cases h : adjV (w (r, c)) (w (cycStep hLpos r 1, c)) with
      | true => exact h
      | false =>
        exfalso
        have h0 := hslice (w (r, c)) (w (cycStep hLpos r 1, c)) h
        simp only [sliceQ, setTwoQ_self] at h0
        exact hw h0
  · rintro ⟨w, hH, hV⟩
    let ψ : QState d (Fin L × Fin L) := fun s => if s = w then 1 else 0
    have hψ : ψ ≠ 0 := by
      intro h0; have := congr_fun h0 w; simp [ψ] at this
    refine ⟨ψ, hψ, fun r c => ?_, fun r c => ?_⟩
    · have hne1 : c ≠ cycStep hLpos c 1 := cycStep_one_ne hL c
      have hne : (r, c) ≠ (r, cycStep hLpos c 1) := fun h => hne1 (congr_arg Prod.snd h)
      change applyTwoSiteQ (diagOpQ adjH) (r, c) (r, cycStep hLpos c 1) ψ = 0
      rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adjH) hne]
      intro t; rw [mem_opKerQ_diagOpQ_iff]; intro a b hab
      simp only [sliceQ, ψ]
      split_ifs with heq
      · exfalso
        have ha : a = w (r, c) := by have := congr_fun heq (r, c); simpa [setTwoQ_first] using this
        have hb : b = w (r, cycStep hLpos c 1) := by
          have := congr_fun heq (r, cycStep hLpos c 1); simpa [setTwoQ_second _ hne] using this
        have hH' : adjH (w (r, c)) (w (r, cycStep hLpos c 1)) = true := hH r c
        rw [ha, hb, hH'] at hab; exact Bool.noConfusion hab
      · rfl
    · have hne1 : r ≠ cycStep hLpos r 1 := cycStep_one_ne hL r
      have hne : (r, c) ≠ (cycStep hLpos r 1, c) := fun h => hne1 (congr_arg Prod.fst h)
      change applyTwoSiteQ (diagOpQ adjV) (r, c) (cycStep hLpos r 1, c) ψ = 0
      rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adjV) hne]
      intro t; rw [mem_opKerQ_diagOpQ_iff]; intro a b hab
      simp only [sliceQ, ψ]
      split_ifs with heq
      · exfalso
        have ha : a = w (r, c) := by have := congr_fun heq (r, c); simpa [setTwoQ_first] using this
        have hb : b = w (cycStep hLpos r 1, c) := by
          have := congr_fun heq (cycStep hLpos r 1, c); simpa [setTwoQ_second _ hne] using this
        have hV' : adjV (w (r, c)) (w (cycStep hLpos r 1, c)) = true := hV r c
        rw [ha, hb, hV'] at hab; exact Bool.noConfusion hab
      · rfl

/-- Horizontal adjacency for the genuinely-2D qutrit (`d = 3`) classical diagonal periodic-5 witness:
    `0 → {0, 1, 2}`, `1 → {0, 2}` (no `11`), `2 → {1}` (`2` forces `1` to its right). -/
def qutritDiagPer5AdjH (a b : Fin 3) : Bool :=
  match a.val, b.val with
  | 0, _ => true
  | 1, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | _, _ => false

/-- Vertical adjacency for the genuinely-2D qutrit (`d = 3`) classical diagonal periodic-5 witness:
    `0 → {1, 2}`, `1 → {1, 2}`, `2 → {0}` (`0` appears directly below `2`, and ONLY below `2`!). -/
def qutritDiagPer5AdjV (a b : Fin 3) : Bool :=
  match a.val, b.val with
  | 0, 1 => true
  | 0, 2 => true
  | 1, 1 => true
  | 1, 2 => true
  | 2, 0 => true
  | _, _ => false

lemma diagOpQ_qutritDiagPer5AdjH_ne_zero : diagOpQ qutritDiagPer5AdjH ≠ 0 := by
  intro h0
  have he := congr_fun (congr_fun h0 (1, 1)) (1, 1)
  simp [diagOpQ, qutritDiagPer5AdjH] at he

lemma diagOpQ_qutritDiagPer5AdjV_ne_zero : diagOpQ qutritDiagPer5AdjV ≠ 0 := by
  intro h0
  have he := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  simp [diagOpQ, qutritDiagPer5AdjV] at he

/-- Infinite 2D open FF (`∀ L, IsFF2DOpenQ`) via the `2 × 2` periodic pattern `[[0, 1], [2, 1]]`. -/
theorem isFF2DOpenQ_qutritDiagPer5_all (L : ℕ) :
    IsFF2DOpenQ (diagOpQ qutritDiagPer5AdjH) (diagOpQ qutritDiagPer5AdjV) L := by
  rw [isFF2DOpenQ_diag_iff]
  let w : Fin L × Fin L → Fin 3 := fun ⟨r, c⟩ =>
    if c.val % 2 = 1 then 1 else if r.val % 2 = 0 then 0 else 2
  refine ⟨w, fun r c _ => ?_, fun r c _ => ?_⟩
  · dsimp only [w]
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    rcases hc with hc0 | hc1 <;> rcases hr with hr0 | hr1
    · simp [hc0, hr0, show (c.val + 1) % 2 = 1 by omega, qutritDiagPer5AdjH]
    · simp [hc0, hr1, show (c.val + 1) % 2 = 1 by omega, qutritDiagPer5AdjH]
    · simp [hc1, hr0, show (c.val + 1) % 2 = 0 by omega, qutritDiagPer5AdjH]
    · simp [hc1, hr1, show (c.val + 1) % 2 = 0 by omega, qutritDiagPer5AdjH]
  · dsimp only [w]
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    rcases hc with hc0 | hc1 <;> rcases hr with hr0 | hr1
    · simp [hc0, hr0, show (r.val + 1) % 2 = 1 by omega, qutritDiagPer5AdjV]
    · simp [hc0, hr1, show (r.val + 1) % 2 = 0 by omega, qutritDiagPer5AdjV]
    · simp [hc1, qutritDiagPer5AdjV]
    · simp [hc1, qutritDiagPer5AdjV]

/-- 2D periodic FF on EVERY even torus `L ≥ 2` (`2 ∣ L`) via `[[0, 1], [2, 1]]`. -/
theorem isFF2DPeriodicQ_qutritDiagPer5_even {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF2DPeriodicQ (diagOpQ qutritDiagPer5AdjH) (diagOpQ qutritDiagPer5AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff_w4 hL]
  let w : Fin L × Fin L → Fin 3 := fun ⟨r, c⟩ =>
    if c.val % 2 = 1 then 1 else if r.val % 2 = 0 then 0 else 2
  have hmod2 : ∀ x : ℕ, (x + 1) % L % 2 = (x + 1) % 2 := fun x => by
    have h2 : 2 ∣ L := Nat.dvd_of_mod_eq_zero heven
    rw [Nat.mod_mod_of_dvd _ h2]
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    rw [hmod2 c.val]
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    rcases hc with hc0 | hc1 <;> rcases hr with hr0 | hr1
    · simp [hc0, hr0, show (c.val + 1) % 2 = 1 by omega, qutritDiagPer5AdjH]
    · simp [hc0, hr1, show (c.val + 1) % 2 = 1 by omega, qutritDiagPer5AdjH]
    · simp [hc1, hr0, show (c.val + 1) % 2 = 0 by omega, qutritDiagPer5AdjH]
    · simp [hc1, hr1, show (c.val + 1) % 2 = 0 by omega, qutritDiagPer5AdjH]
  · dsimp only [w]
    rw [hmod2 r.val]
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    rcases hc with hc0 | hc1 <;> rcases hr with hr0 | hr1
    · simp [hc0, hr0, show (r.val + 1) % 2 = 1 by omega, qutritDiagPer5AdjV]
    · simp [hc0, hr1, show (r.val + 1) % 2 = 0 by omega, qutritDiagPer5AdjV]
    · simp [hc1, qutritDiagPer5AdjV]
    · simp [hc1, qutritDiagPer5AdjV]

/-- 2D periodic FF on EVERY multiple-of-3 torus (`3 ∣ L`, in particular `L = 3`) via `w(r, c) = (2c + r) % 3`. -/
theorem isFF2DPeriodicQ_qutritDiagPer5_mod3 {L : ℕ} (hL : 2 ≤ L) (h3 : L % 3 = 0) :
    IsFF2DPeriodicQ (diagOpQ qutritDiagPer5AdjH) (diagOpQ qutritDiagPer5AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff_w4 hL]
  let w : Fin L × Fin L → Fin 3 := fun ⟨r, c⟩ => ⟨(2 * c.val + r.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hmod3 : ∀ x : ℕ, (x + 1) % L % 3 = (x + 1) % 3 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h3)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w, qutritDiagPer5AdjH]
    have hc' : (2 * ((c.val + 1) % L) + r.val) % 3 = (2 * c.val + r.val + 2) % 3 := by
      have h1 : (2 * ((c.val + 1) % L) + r.val) % 3 = (2 * (((c.val + 1) % L) % 3) + r.val) % 3 := by omega
      rw [h1, hmod3 c.val]; omega
    rw [hc']
    have hrem : (2 * c.val + r.val) % 3 = 0 ∨ (2 * c.val + r.val) % 3 = 1 ∨ (2 * c.val + r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, show (2 * c.val + r.val + 2) % 3 = ((2 * c.val + r.val) % 3 + 2) % 3 by omega]
  · dsimp only [w, qutritDiagPer5AdjV]
    have hr' : (2 * c.val + (r.val + 1) % L) % 3 = (2 * c.val + r.val + 1) % 3 := by
      rw [Nat.add_mod, hmod3 r.val, ← Nat.add_mod, add_assoc]
    rw [hr']
    have hrem : (2 * c.val + r.val) % 3 = 0 ∨ (2 * c.val + r.val) % 3 = 1 ∨ (2 * c.val + r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, show (2 * c.val + r.val + 1) % 3 = ((2 * c.val + r.val) % 3 + 1) % 3 by omega]

/-- **2D Periodic Frustration at `L = 5` (10-Line Double-Counting / Discharging Proof!)**:
    1. Vertical adjacency forces `w(r, c) = 2 ↔ w(r + 1 mod 5, c) = 0`, so `cnt₂ r = cnt₀ (r + 1)`
       and `∑ r, cnt₂ r = ∑ r, cnt₀ r`.
    2. Horizontal adjacency forces `cnt₂ r ≤ cnt₁ r ≤ 2` in every row; hence either `cnt₂ r = 2`
       (a "heavy" row with `cnt₀ r = 1`, `cnt₂ - cnt₀ = +1`) or `cnt₂ r ≤ 1` (`cnt₀ r ≥ 2`, `cnt₂ - cnt₀ ≤ -1`).
    3. Below any heavy row (`cnt₂ r = 2`), row `r + 1` has `cnt₀ (r + 1) = 2`, so no two cyclically
       adjacent rows can be heavy; on a 5-cycle at most `2` rows are heavy.
    4. Summing `cnt₂ - cnt₀` over all 5 rows yields `0 ≤ 2·(+1) + 3·(-1) = -1`, contradiction! -/
theorem not_isFF2DPeriodicQ_qutritDiagPer5_5 :
    ¬ IsFF2DPeriodicQ (diagOpQ qutritDiagPer5AdjH) (diagOpQ qutritDiagPer5AdjV) 5 := by
  rw [isFF2DPeriodicQ_diag_iff_w4 (by decide)]
  rintro ⟨w, hH, hV⟩
  let next5 : Fin 5 → Fin 5 := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  have hnext5_inj : Function.Injective next5 := by
    intro a b hab
    have hv := congr_arg Fin.val hab; dsimp [next5] at hv
    fin_cases a <;> fin_cases b <;> simp_all
  -- Helper: any subset of `Fin 5` with no cyclically adjacent elements has card ≤ 2!
  have hno_adj_card : ∀ (S : Finset (Fin 5)), (∀ x ∈ S, next5 x ∉ S) → S.card ≤ 2 := by
    intro S hno
    have hdisj : Disjoint S (S.image next5) := by
      rw [Finset.disjoint_left]
      intro y hyS hyIm
      rcases Finset.mem_image.mp hyIm with ⟨x, hxS, rfl⟩
      exact hno x hxS hyS
    have hle : (S ∪ S.image next5).card ≤ 5 := by
      simpa using Finset.card_le_univ (S ∪ S.image next5)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hnext5_inj] at hle
    omega
  let cnt0 (r : Fin 5) : ℕ := (Finset.univ.filter fun c : Fin 5 => w (r, c) = 0).card
  let cnt1 (r : Fin 5) : ℕ := (Finset.univ.filter fun c : Fin 5 => w (r, c) = 1).card
  let cnt2 (r : Fin 5) : ℕ := (Finset.univ.filter fun c : Fin 5 => w (r, c) = 2).card
  -- 1. Row partition `cnt0 r + cnt1 r + cnt2 r = 5`!
  have hrow_sum : ∀ r : Fin 5, cnt0 r + cnt1 r + cnt2 r = 5 := by
    intro r
    have h1 : ∀ c : Fin 5, (if w (r, c) = 0 then (1 : ℕ) else 0) +
        (if w (r, c) = 1 then 1 else 0) + (if w (r, c) = 2 then 1 else 0) = 1 := by
      intro c; generalize hx : w (r, c) = x; fin_cases x <;> simp
    have hsum : ∑ c : Fin 5, ((if w (r, c) = 0 then (1 : ℕ) else 0) +
        (if w (r, c) = 1 then 1 else 0) + (if w (r, c) = 2 then 1 else 0)) = 5 := by
      simp [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    exact hsum
  -- 2. Vertical shift `w(r, c) = 2 ↔ w(next5 r, c) = 0`, hence `cnt2 r = cnt0 (next5 r)`!
  have hv_iff : ∀ r c : Fin 5, w (r, c) = 2 ↔ w (next5 r, c) = 0 := by
    intro r c
    have hv := hV r c
    change qutritDiagPer5AdjV (w (r, c)) (w (next5 r, c)) = true at hv
    generalize ha : w (r, c) = a at hv ⊢
    generalize hb : w (next5 r, c) = b at hv ⊢
    fin_cases a <;> fin_cases b <;> simp [qutritDiagPer5AdjV] at hv ⊢
  have hcnt2_eq_next0 : ∀ r : Fin 5, cnt2 r = cnt0 (next5 r) := by
    intro r; dsimp only [cnt2, cnt0]; congr 1; ext c; simp [hv_iff]
  -- 3. Horizontal bounds: `cnt1 r ≤ 2` and `cnt2 r ≤ cnt1 r`!
  have hcnt1_le2 : ∀ r : Fin 5, cnt1 r ≤ 2 := by
    intro r
    refine hno_adj_card (Finset.univ.filter fun c : Fin 5 => w (r, c) = 1) fun c hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro hnext
    have hh := hH r c
    change qutritDiagPer5AdjH (w (r, c)) (w (r, next5 c)) = true at hh
    rw [hc, hnext] at hh; exact Bool.noConfusion hh
  have hcnt2_le1 : ∀ r : Fin 5, cnt2 r ≤ cnt1 r := by
    intro r
    let S2 := Finset.univ.filter fun c : Fin 5 => w (r, c) = 2
    let S1 := Finset.univ.filter fun c : Fin 5 => w (r, c) = 1
    have hsub : S2.image next5 ⊆ S1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hh := hH r c
      change qutritDiagPer5AdjH (w (r, c)) (w (r, next5 c)) = true at hh
      rw [hc] at hh
      generalize hb : w (r, next5 c) = b at hh ⊢
      fin_cases b <;> simp [qutritDiagPer5AdjH] at hh ⊢
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective S2 hnext5_inj] at hcard
  -- 4. Heavy rows (`cnt2 r = 2`) cannot be cyclically adjacent!
  let heavy : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 => cnt2 r = 2
  have hheavy_le2 : heavy.card ≤ 2 := by
    refine hno_adj_card heavy fun r hr => ?_
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have h0 : cnt0 (next5 r) = 2 := (hcnt2_eq_next0 r).symm.trans hr
    have hs := hrow_sum (next5 r)
    have h1 := hcnt1_le2 (next5 r)
    have h2 := hcnt2_le1 (next5 r)
    omega
  -- 5. Sum `cnt2 r - cnt0 r` over `Fin 5`: LHS = 0, RHS ≤ 2·(+1) + 3·(-1) = -1!
  have hsum_eq : ∑ r : Fin 5, cnt2 r = ∑ r : Fin 5, cnt0 r := by
    calc ∑ r : Fin 5, cnt2 r
        = ∑ r : Fin 5, cnt0 (next5 r) := Finset.sum_congr rfl fun r _ => hcnt2_eq_next0 r
      _ = ∑ r : Fin 5, cnt0 r := by
          have hn0 : next5 0 = 1 := rfl
          have hn1 : next5 1 = 2 := rfl
          have hn2 : next5 2 = 3 := rfl
          have hn3 : next5 3 = 4 := rfl
          have hn4 : next5 4 = 0 := rfl
          rw [Fin.sum_univ_five, Fin.sum_univ_five, hn0, hn1, hn2, hn3, hn4]; ring
  have hbound : ∀ r : Fin 5,
      ((cnt2 r : ℤ) - (cnt0 r : ℤ)) ≤ if cnt2 r = 2 then 1 else -1 := by
    intro r
    have hs := hrow_sum r; have h1 := hcnt1_le2 r; have h2 := hcnt2_le1 r
    split_ifs with hheav <;> omega
  have hsum_le : ∑ r : Fin 5, ((cnt2 r : ℤ) - (cnt0 r : ℤ)) ≤
      ∑ r : Fin 5, (if cnt2 r = 2 then (1 : ℤ) else -1) :=
    Finset.sum_le_sum fun r _ => hbound r
  have hlhs : ∑ r : Fin 5, ((cnt2 r : ℤ) - (cnt0 r : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hcast : (∑ r : Fin 5, (cnt2 r : ℤ)) = ∑ r : Fin 5, (cnt0 r : ℤ) := by exact_mod_cast hsum_eq
    omega
  have hrhs : ∑ r : Fin 5, (if cnt2 r = 2 then (1 : ℤ) else -1) = 2 * (heavy.card : ℤ) - 5 := by
    have hterm : ∀ r : Fin 5, (if cnt2 r = 2 then (1 : ℤ) else -1) =
        2 * (if cnt2 r = 2 then (1 : ℤ) else 0) - 1 := fun r => by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp only [heavy, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hlhs, hrhs] at hsum_le
  omega

/-- **Flagship Breakthrough 3 (Genuinely-2D Classical Diagonal Qutrit 2D Periodic Cutoff `= 5` + Infinite Open Separation)**:
    Strictly beats the exact 1D classical diagonal periodic cutoff (`= 3`, `PU2.ClassicalPeriodic`)
    already at qutrits (`d = 3`) via a purely elementary diagonal interaction `(hH, hV)` with
    `hH ≠ 0, hV ≠ 0`:
    1. 2D open FF on **EVERY** square lattice `L × L` (`∀ L : ℕ`);
    2. 2D periodic FF on **EVERY** torus of size `2 ≤ L < 5` (in fact all `2 ∣ L` and all `3 ∣ L`);
    3. 2D periodic **frustrated** on `5 × 5`! -/
theorem diag_2d_periodic_qutrit_lower_5_with_open_sep :
    ∃ hH hV : TwoQuditOp 3,
      hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
      (∀ L : ℕ, 2 ≤ L → L < 5 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 5 := by
  refine ⟨diagOpQ qutritDiagPer5AdjH, diagOpQ qutritDiagPer5AdjV,
    posSemidef_diagOpQ _, posSemidef_diagOpQ _,
    diagOpQ_qutritDiagPer5AdjH_ne_zero, diagOpQ_qutritDiagPer5AdjV_ne_zero,
    isFF2DOpenQ_qutritDiagPer5_all, ?_, not_isFF2DPeriodicQ_qutritDiagPer5_5⟩
  intro L hL2 hL5
  have hcases : L = 2 ∨ L = 3 ∨ L = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact isFF2DPeriodicQ_qutritDiagPer5_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_qutritDiagPer5_mod3 (by decide) (by decide)
  · exact isFF2DPeriodicQ_qutritDiagPer5_even (by decide) (by decide)


/-! ### Part 4: Genuinely-2D `d = 5` Classical Diagonal 2D Periodic Cutoff `= 7` (Beating 1D Periodic `= 5`!) -/

/-- Horizontal adjacency for the genuinely-2D `d = 5` classical diagonal periodic-7 witness:
    `0 → {2, 4}`, `1 → {1, 3, 4}`, `2 → {0}`, `3 → {0, 4}`, `4 → {0, 1, 2}`. -/
def d5Per7AdjH (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 2 | 0, 4 => true
  | 1, 1 | 1, 3 | 1, 4 => true
  | 2, 0 => true
  | 3, 0 | 3, 4 => true
  | 4, 0 | 4, 1 | 4, 2 => true
  | _, _ => false

/-- Vertical adjacency for the genuinely-2D `d = 5` classical diagonal periodic-7 witness:
    `0 → {1, 2, 3, 4}`, `1 → {0, 2, 4}`, `2 → {0, 1}`, `3 → {1}`, `4 → {3}`. -/
def d5Per7AdjV (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 => true
  | 1, 0 | 1, 2 | 1, 4 => true
  | 2, 0 | 2, 1 => true
  | 3, 1 => true
  | 4, 3 => true
  | _, _ => false

lemma diagOpQ_d5Per7AdjH_ne_zero : diagOpQ d5Per7AdjH ≠ 0 := by
  intro h0
  have he := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  simp [diagOpQ, d5Per7AdjH] at he

lemma diagOpQ_d5Per7AdjV_ne_zero : diagOpQ d5Per7AdjV ≠ 0 := by
  intro h0
  have he := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  simp [diagOpQ, d5Per7AdjV] at he

/-- Infinite 2D open FF (`∀ L, IsFF2DOpenQ`) via the `2 × 2` periodic pattern `[[0, 2], [1, 1]]`. -/
theorem isFF2DOpenQ_d5Per7_all (L : ℕ) :
    IsFF2DOpenQ (diagOpQ d5Per7AdjH) (diagOpQ d5Per7AdjV) L := by
  rw [isFF2DOpenQ_diag_iff]
  let w : Fin L × Fin L → Fin 5 := fun ⟨r, c⟩ =>
    if r.val % 2 = 0 then (if c.val % 2 = 0 then 0 else 2) else 1
  refine ⟨w, fun r c _ => ?_, fun r c _ => ?_⟩
  · dsimp only [w]
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
    · simp [hr0, hc0, show (c.val + 1) % 2 = 1 by omega, d5Per7AdjH]
    · simp [hr0, hc1, show (c.val + 1) % 2 = 0 by omega, d5Per7AdjH]
    · simp [hr1, d5Per7AdjH]
    · simp [hr1, d5Per7AdjH]
  · dsimp only [w]
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
    · simp [hr0, hc0, show (r.val + 1) % 2 = 1 by omega, d5Per7AdjV]
    · simp [hr0, hc1, show (r.val + 1) % 2 = 1 by omega, d5Per7AdjV]
    · simp [hr1, hc0, show (r.val + 1) % 2 = 0 by omega, d5Per7AdjV]
    · simp [hr1, hc1, show (r.val + 1) % 2 = 0 by omega, d5Per7AdjV]

/-- 2D periodic FF on EVERY even torus (`2 ∣ L`, covering `L = 2, 4, 6`) via `[[0, 2], [1, 1]]`. -/
theorem isFF2DPeriodicQ_d5Per7_even {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF2DPeriodicQ (diagOpQ d5Per7AdjH) (diagOpQ d5Per7AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff_w4 hL]
  let w : Fin L × Fin L → Fin 5 := fun ⟨r, c⟩ =>
    if r.val % 2 = 0 then (if c.val % 2 = 0 then 0 else 2) else 1
  have hmod2 : ∀ x : ℕ, (x + 1) % L % 2 = (x + 1) % 2 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]; rw [hmod2 c.val]
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
    · simp [hr0, hc0, show (c.val + 1) % 2 = 1 by omega, d5Per7AdjH]
    · simp [hr0, hc1, show (c.val + 1) % 2 = 0 by omega, d5Per7AdjH]
    · simp [hr1, d5Per7AdjH]
    · simp [hr1, d5Per7AdjH]
  · dsimp only [w]; rw [hmod2 r.val]
    have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
    · simp [hr0, hc0, show (r.val + 1) % 2 = 1 by omega, d5Per7AdjV]
    · simp [hr0, hc1, show (r.val + 1) % 2 = 1 by omega, d5Per7AdjV]
    · simp [hr1, hc0, show (r.val + 1) % 2 = 0 by omega, d5Per7AdjV]
    · simp [hr1, hc1, show (r.val + 1) % 2 = 0 by omega, d5Per7AdjV]

/-- 2D periodic FF on EVERY multiple-of-3 torus (`3 ∣ L`, in particular `L = 3`) via the circulant
    `w(r, c) = ![1, 3, 4] ((c + 2r) % 3)`. -/
theorem isFF2DPeriodicQ_d5Per7_mod3 {L : ℕ} (hL : 2 ≤ L) (h3 : L % 3 = 0) :
    IsFF2DPeriodicQ (diagOpQ d5Per7AdjH) (diagOpQ d5Per7AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff_w4 hL]
  let pat3 : Fin 3 → Fin 5 := ![1, 3, 4]
  let w : Fin L × Fin L → Fin 5 := fun ⟨r, c⟩ => pat3 ⟨(c.val + 2 * r.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hmod3 : ∀ x : ℕ, (x + 1) % L % 3 = (x + 1) % 3 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h3)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + 2 * r.val) % 3 = ((c.val + 2 * r.val) % 3 + 1) % 3 := by
      have h1 : ((c.val + 1) % L + 2 * r.val) % 3 = (((c.val + 1) % L) % 3 + 2 * r.val) % 3 := by omega
      rw [h1, hmod3 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + 2 * r.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨((c.val + 2 * r.val) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + 2 * r.val) % 3 = 0 ∨ (c.val + 2 * r.val) % 3 = 1 ∨ (c.val + 2 * r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, pat3, d5Per7AdjH]
  · dsimp only [w]
    have hr' : (c.val + 2 * ((r.val + 1) % L)) % 3 = ((c.val + 2 * r.val) % 3 + 2) % 3 := by
      have h1 : (c.val + 2 * ((r.val + 1) % L)) % 3 = (c.val + 2 * (((r.val + 1) % L) % 3)) % 3 := by omega
      rw [h1, hmod3 r.val]; omega
    have hfin : (⟨(c.val + 2 * ((r.val + 1) % L)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨((c.val + 2 * r.val) % 3 + 2) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + 2 * r.val) % 3 = 0 ∨ (c.val + 2 * r.val) % 3 = 1 ∨ (c.val + 2 * r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, pat3, d5Per7AdjV]

/-- 2D periodic FF on EVERY multiple-of-5 torus (`5 ∣ L`, in particular `L = 5`) via the circulant
    `w(r, c) = ![0, 4, 1, 1, 3] ((c + 3r) % 5)`. -/
theorem isFF2DPeriodicQ_d5Per7_mod5 {L : ℕ} (hL : 2 ≤ L) (h5 : L % 5 = 0) :
    IsFF2DPeriodicQ (diagOpQ d5Per7AdjH) (diagOpQ d5Per7AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff_w4 hL]
  let pat5 : Fin 5 → Fin 5 := ![0, 4, 1, 1, 3]
  let w : Fin L × Fin L → Fin 5 := fun ⟨r, c⟩ => pat5 ⟨(c.val + 3 * r.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hmod5 : ∀ x : ℕ, (x + 1) % L % 5 = (x + 1) % 5 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + 3 * r.val) % 5 = ((c.val + 3 * r.val) % 5 + 1) % 5 := by
      have h1 : ((c.val + 1) % L + 3 * r.val) % 5 = (((c.val + 1) % L) % 5 + 3 * r.val) % 5 := by omega
      rw [h1, hmod5 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + 3 * r.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((c.val + 3 * r.val) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + 3 * r.val) % 5 = 0 ∨ (c.val + 3 * r.val) % 5 = 1 ∨
        (c.val + 3 * r.val) % 5 = 2 ∨ (c.val + 3 * r.val) % 5 = 3 ∨ (c.val + 3 * r.val) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;> simp [h, pat5, d5Per7AdjH]
  · dsimp only [w]
    have hr' : (c.val + 3 * ((r.val + 1) % L)) % 5 = ((c.val + 3 * r.val) % 5 + 3) % 5 := by
      have h1 : (c.val + 3 * ((r.val + 1) % L)) % 5 = (c.val + 3 * (((r.val + 1) % L) % 5)) % 5 := by omega
      rw [h1, hmod5 r.val]; omega
    have hfin : (⟨(c.val + 3 * ((r.val + 1) % L)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((c.val + 3 * r.val) % 5 + 3) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + 3 * r.val) % 5 = 0 ∨ (c.val + 3 * r.val) % 5 = 1 ∨
        (c.val + 3 * r.val) % 5 = 2 ∨ (c.val + 3 * r.val) % 5 = 3 ∨ (c.val + 3 * r.val) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;> simp [h, pat5, d5Per7AdjV]

/-! ##### 2-Pattern Local Elimination & 11-Orbit Parity Proof of `7 × 7` Torus Frustration -/

private def d5ConsOk (a : Fin 5) : List (Fin 5) → Bool
  | [] => true
  | [b] => d5Per7AdjH a b && !(a == 1 && b == 4)
  | b :: c :: _ => d5Per7AdjH a b && !(a == 1 && b == 4) && !(a == 4 && b == 0 && c == 4)

private def d5ListOk : List (Fin 5) → Bool
  | [] => true
  | a :: rest => d5ConsOk a rest && d5ListOk rest

private def d5Walks : ℕ → List (List (Fin 5))
  | 0 => [[]]
  | n + 1 => (d5Walks n).flatMap fun rest =>
      ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun a =>
        if d5ConsOk a rest then some (a :: rest) else none

private lemma mem_d5Walks_of_ok (w : List (Fin 5)) (hok : d5ListOk w = true) :
    w ∈ d5Walks w.length := by
  induction w with
  | nil => simp [d5Walks]
  | cons a rest ih =>
    simp only [d5ListOk, Bool.and_eq_true] at hok
    simp only [List.length_cons, d5Walks, List.mem_flatMap]
    refine ⟨rest, ih hok.2, List.mem_filterMap.mpr ⟨a, ?_, by simp [hok.1]⟩⟩
    fin_cases a <;> simp

private def d5WrapOk (w : List (Fin 5)) : Bool :=
  match w with
  | [a0, a1, _, _, _, a5, a6] =>
      d5Per7AdjH a6 a0 && !(a6 == 1 && a0 == 4) &&
      !(a5 == 4 && a6 == 0 && a0 == 4) && !(a6 == 4 && a0 == 0 && a1 == 4)
  | _ => false

private def d5Orbs : Fin 11 → List (Fin 5)
  | 0  => [0, 2, 0, 2, 0, 4, 2]
  | 1  => [0, 2, 0, 4, 1, 1, 3]
  | 2  => [0, 2, 0, 4, 1, 3, 4]
  | 3  => [0, 2, 0, 4, 2, 0, 4]
  | 4  => [0, 4, 1, 1, 1, 1, 3]
  | 5  => [0, 4, 1, 1, 3, 4, 2]
  | 6  => [0, 4, 1, 3, 0, 4, 2]
  | 7  => [0, 4, 1, 3, 4, 1, 3]
  | 8  => [1, 1, 1, 1, 1, 1, 1]
  | 9  => [1, 1, 1, 1, 1, 3, 4]
  | 10 => [1, 1, 3, 4, 1, 3, 4]

private def d5RotList (sh : Fin 7) (l : List (Fin 5)) : List (Fin 5) :=
  (List.finRange 7).map fun c => l.getD ((c.val + sh.val) % 7) 0

private def d5MatchesOrb (w : List (Fin 5)) : Bool :=
  (List.finRange 11).any fun i => (List.finRange 7).any fun sh => d5RotList sh (d5Orbs i) == w

private lemma d5Walks7_matches_orb :
    (d5Walks 7).all (fun w => !d5WrapOk w || d5MatchesOrb w) = true := by
  decide

private def d5OrbAdj : Fin 11 → Fin 11 → Bool
  | 0, 1 | 0, 4 => true
  | 1, 4 => true
  | 2, 10 => true
  | 4, 1 | 4, 5 => true
  | 7, 10 => true
  | 8, 0 | 8, 3 => true
  | 9, 2 | 9, 6 => true
  | 10, 7 => true
  | _, _ => false

private def d5OrbPar : Fin 11 → Bool := fun i => i == 4 || i == 7

private def d5InCore : Fin 11 → Bool := fun i => i == 1 || i == 4 || i == 7 || i == 10

private lemma d5Orb_adj_sound :
    ∀ i j : Fin 11, ∀ sh : Fin 7,
      ((List.finRange 7).all fun c =>
        d5Per7AdjV ((d5Orbs i).getD c.val 0) ((d5Orbs j).getD ((c.val + sh.val) % 7) 0)) = true →
      d5OrbAdj i j = true := by
  decide

/-- **2D Periodic Frustration at `L = 7` (2-Pattern Local Elimination + 11-Orbit Parity Proof)**:
    1. Every row of a valid `7 × 7` torus avoids `(1, 4)` (below `4` is `3`, left of `3` is `1`,
       but `1 ↚_V 1`) and `(4, 0, 4)` (below `4, _, 4` is `3, x, 3`, left of `3` forces `x = 1`,
       but `3 ↚_H 1`).
    2. All 71 cyclic length-7 rows avoiding `(1, 4)` and `(4, 0, 4)` belong to 11 cyclic orbits.
    3. Pruning source/sink orbits in the `11 × 11` vertical orbit graph leaves only two isolated
       2-cycles (`1 ↔ 4` and `7 ↔ 10`), impossible on an odd 7-ring! -/
theorem not_isFF2DPeriodicQ_d5Per7_7 :
    ¬ IsFF2DPeriodicQ (diagOpQ d5Per7AdjH) (diagOpQ d5Per7AdjV) 7 := by
  rw [isFF2DPeriodicQ_diag_iff_w4 (by decide)]
  rintro ⟨w, hH, hV⟩
  let next7 : Fin 7 → Fin 7 := fun i => ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
  let prev7 : Fin 7 → Fin 7 := fun i => ⟨(i.val + 6) % 7, Nat.mod_lt _ (by decide)⟩
  have hnext_prev : ∀ i : Fin 7, next7 (prev7 i) = i := fun i => by fin_cases i <;> decide
  -- Local elimination 1: `(1, 4)` cannot appear horizontally anywhere on the torus!
  have hno14 : ∀ r c : Fin 7, ¬ (w (r, c) = 1 ∧ w (r, next7 c) = 4) := by
    rintro r c ⟨h1, h4⟩
    have hv4 : d5Per7AdjV (w (r, next7 c)) (w (next7 r, next7 c)) = true := hV r (next7 c)
    rw [h4] at hv4
    have hbelow3 : w (next7 r, next7 c) = 3 := by
      generalize hx : w (next7 r, next7 c) = x at hv4 ⊢
      fin_cases x <;> simp [d5Per7AdjV] at hv4 ⊢
    have hh3 : d5Per7AdjH (w (next7 r, c)) (w (next7 r, next7 c)) = true := hH (next7 r) c
    rw [hbelow3] at hh3
    have hbelow1 : w (next7 r, c) = 1 := by
      generalize hx : w (next7 r, c) = x at hh3 ⊢
      fin_cases x <;> simp [d5Per7AdjH] at hh3 ⊢
    have hv1 : d5Per7AdjV (w (r, c)) (w (next7 r, c)) = true := hV r c
    rw [h1, hbelow1] at hv1
    exact Bool.noConfusion hv1
  -- Local elimination 2: `(4, 0, 4)` cannot appear horizontally anywhere on the torus!
  have hno404 : ∀ r c : Fin 7, ¬ (w (r, c) = 4 ∧ w (r, next7 c) = 0 ∧ w (r, next7 (next7 c)) = 4) := by
    rintro r c ⟨h4a, _, h4b⟩
    have hdown3 : ∀ c' : Fin 7, w (r, c') = 4 → w (next7 r, c') = 3 := fun c' hc' => by
      have hv := hV r c'; rw [hc'] at hv
      generalize hx : w (next7 r, c') = x at hv ⊢
      fin_cases x <;> simp [d5Per7AdjV] at hv ⊢
    have hb1 : w (next7 r, c) = 3 := hdown3 c h4a
    have hb3 : w (next7 r, next7 (next7 c)) = 3 := hdown3 (next7 (next7 c)) h4b
    have hh2 : d5Per7AdjH (w (next7 r, next7 c)) (w (next7 r, next7 (next7 c))) = true :=
      hH (next7 r) (next7 c)
    rw [hb3] at hh2
    have hb2 : w (next7 r, next7 c) = 1 := by
      generalize hx : w (next7 r, next7 c) = x at hh2 ⊢
      fin_cases x <;> simp [d5Per7AdjH] at hh2 ⊢
    have hh1 : d5Per7AdjH (w (next7 r, c)) (w (next7 r, next7 c)) = true := hH (next7 r) c
    rw [hb1, hb2] at hh1
    exact Bool.noConfusion hh1
  -- Every row matches one of the 11 orbits up to a cyclic shift!
  have hrow_orb : ∀ r : Fin 7, ∃ (i : Fin 11) (sh : Fin 7),
      ∀ c : Fin 7, w (r, c) = (d5Orbs i).getD ((c.val + sh.val) % 7) 0 := by
    intro r
    let Lr : List (Fin 5) :=
      [w (r, 0), w (r, 1), w (r, 2), w (r, 3), w (r, 4), w (r, 5), w (r, 6)]
    have hnot14_b : ∀ c : Fin 7, Bool.not (w (r, c) == 1 && w (r, next7 c) == 4) = true := fun c => by
      by_cases h1 : w (r, c) = 1 <;> by_cases h4 : w (r, next7 c) = 4
      · exact absurd ⟨h1, h4⟩ (hno14 r c)
      · simp [h1, h4]
      · simp [h1, h4]
      · simp [h1, h4]
    have hnot404_b : ∀ c : Fin 7,
        Bool.not (w (r, c) == 4 && w (r, next7 c) == 0 && w (r, next7 (next7 c)) == 4) = true := fun c => by
      by_cases h1 : w (r, c) = 4 <;> by_cases h2 : w (r, next7 c) = 0 <;>
        by_cases h3 : w (r, next7 (next7 c)) = 4
      · exact absurd ⟨h1, h2, h3⟩ (hno404 r c)
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    have hok : d5ListOk Lr = true := by
      simp only [Lr, d5ListOk, d5ConsOk, Bool.and_eq_true, and_true]
      refine ⟨⟨⟨hH r 0, hnot14_b 0⟩, hnot404_b 0⟩,
        ⟨⟨hH r 1, hnot14_b 1⟩, hnot404_b 1⟩,
        ⟨⟨hH r 2, hnot14_b 2⟩, hnot404_b 2⟩,
        ⟨⟨hH r 3, hnot14_b 3⟩, hnot404_b 3⟩,
        ⟨⟨hH r 4, hnot14_b 4⟩, hnot404_b 4⟩,
        ⟨hH r 5, hnot14_b 5⟩⟩
    have hwrap : d5WrapOk Lr = true := by
      have h6 : d5Per7AdjH (w (r, 6)) (w (r, 0)) = true := hH r 6
      have hn14 := hnot14_b 6
      have hn404_5 := hnot404_b 5
      have hn404_6 := hnot404_b 6
      have hnext5 : next7 5 = 6 := rfl
      have hnext6 : next7 6 = 0 := rfl
      have hnext0 : next7 0 = 1 := rfl
      rw [hnext6] at hn14
      rw [hnext5, hnext6] at hn404_5
      rw [hnext6, hnext0] at hn404_6
      dsimp only [Lr, d5WrapOk]
      rw [h6, hn14, hn404_5, hn404_6]
      rfl
    have hmem : Lr ∈ d5Walks 7 := mem_d5Walks_of_ok Lr hok
    have hmatch : d5MatchesOrb Lr = true := by
      have hall := List.all_eq_true.mp d5Walks7_matches_orb Lr hmem
      simpa [hwrap] using hall
    simp only [d5MatchesOrb, List.any_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨i, _, sh, _, heq⟩
    refine ⟨i, sh, fun c => ?_⟩
    have hget := congr_arg (fun l : List (Fin 5) => l.getD c.val 0) heq
    fin_cases c <;> simpa [d5RotList, Lr] using hget.symm
  choose orb sh hrow_eq using hrow_orb
  -- Every consecutive pair of rows `(r, next7 r)` satisfies `d5OrbAdj (orb r) (orb (next7 r)) = true`!
  have hadj : ∀ r : Fin 7, d5OrbAdj (orb r) (orb (next7 r)) = true := by
    intro r
    let dsh : Fin 7 := ⟨(7 - (sh r).val + (sh (next7 r)).val) % 7, Nat.mod_lt _ (by decide)⟩
    refine d5Orb_adj_sound (orb r) (orb (next7 r)) dsh ?_
    rw [List.all_eq_true]
    intro c _
    let c0 : Fin 7 := ⟨(c.val + 7 - (sh r).val) % 7, Nat.mod_lt _ (by decide)⟩
    have hc1 : (c0.val + (sh r).val) % 7 = c.val := by dsimp [c0]; omega
    have hc2 : (c0.val + (sh (next7 r)).val) % 7 = (c.val + dsh.val) % 7 := by dsimp [c0, dsh]; omega
    have hv := hV r c0
    rw [hrow_eq r c0, hrow_eq (next7 r) c0, hc1, hc2] at hv
    exact hv
  -- Prune orbits without predecessors/successors: every row must lie in `{1, 4, 7, 10}`!
  have hno_in89 : ∀ i : Fin 11, d5OrbAdj i 8 = false ∧ d5OrbAdj i 9 = false := by decide
  have hne89 : ∀ r : Fin 7, orb r ≠ 8 ∧ orb r ≠ 9 := fun r => by
    have h1 := hadj (prev7 r); rw [hnext_prev r] at h1
    constructor <;> (intro heq; rw [heq] at h1)
    · rw [(hno_in89 (orb (prev7 r))).1] at h1; exact Bool.noConfusion h1
    · rw [(hno_in89 (orb (prev7 r))).2] at h1; exact Bool.noConfusion h1
  have hno_in0236 : ∀ i : Fin 11, i ≠ 8 → i ≠ 9 →
      d5OrbAdj i 0 = false ∧ d5OrbAdj i 2 = false ∧ d5OrbAdj i 3 = false ∧ d5OrbAdj i 6 = false := by
    decide
  have hne0236 : ∀ r : Fin 7, orb r ≠ 0 ∧ orb r ≠ 2 ∧ orb r ≠ 3 ∧ orb r ≠ 6 := fun r => by
    have h1 := hadj (prev7 r); rw [hnext_prev r] at h1
    have hp := hno_in0236 (orb (prev7 r)) (hne89 (prev7 r)).1 (hne89 (prev7 r)).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; rw [heq] at h1)
    · rw [hp.1] at h1; exact Bool.noConfusion h1
    · rw [hp.2.1] at h1; exact Bool.noConfusion h1
    · rw [hp.2.2.1] at h1; exact Bool.noConfusion h1
    · rw [hp.2.2.2] at h1; exact Bool.noConfusion h1
  have hno_out5 : ∀ j : Fin 11, d5OrbAdj 5 j = false := by decide
  have hne5 : ∀ r : Fin 7, orb r ≠ 5 := fun r heq => by
    have h1 := hadj r; rw [heq, hno_out5] at h1; exact Bool.noConfusion h1
  -- On `{1, 4, 7, 10}`, every valid edge flips parity!
  have hcore : ∀ r : Fin 7, d5InCore (orb r) = true := fun r => by
    have h1 := hne0236 r; have h2 := hne5 r; have h3 := hne89 r
    generalize hx : orb r = x at h1 h2 h3 ⊢
    fin_cases x <;> simp [d5InCore] at h1 h2 h3 ⊢
  have hpar_flip : ∀ i j : Fin 11,
      d5InCore i = true → d5InCore j = true →
      d5OrbAdj i j = true → d5OrbPar j = !(d5OrbPar i) := by
    decide
  have hstep : ∀ r : Fin 7, d5OrbPar (orb (next7 r)) = !(d5OrbPar (orb r)) := fun r =>
    hpar_flip (orb r) (orb (next7 r)) (hcore r) (hcore (next7 r)) (hadj r)
  have h01 := hstep 0; have h12 := hstep 1; have h23 := hstep 2; have h34 := hstep 3
  have h45 := hstep 4; have h56 := hstep 5; have h60 := hstep 6
  have hn0 : next7 0 = 1 := rfl; have hn1 : next7 1 = 2 := rfl; have hn2 : next7 2 = 3 := rfl
  have hn3 : next7 3 = 4 := rfl; have hn4 : next7 4 = 5 := rfl; have hn5 : next7 5 = 6 := rfl
  have hn6 : next7 6 = 0 := rfl
  rw [hn0] at h01; rw [hn1] at h12; rw [hn2] at h23; rw [hn3] at h34
  rw [hn4] at h45; rw [hn5] at h56; rw [hn6] at h60
  rw [h56, h45, h34, h23, h12, h01] at h60
  cases h : d5OrbPar (orb 0) <;> simp [h] at h60

/-- **Flagship Breakthrough 4 (Genuinely-2D `d = 5` Classical Diagonal 2D Periodic Cutoff `= 7` + Infinite Open Separation)**:
    Strictly beats the exact 1D classical diagonal periodic cutoff (`= 5`, `PU2.ClassicalPeriodic`)
    at `d = 5` via a purely elementary diagonal interaction `(hH, hV)` with `hH ≠ 0, hV ≠ 0`:
    1. 2D open FF on **EVERY** square lattice `L × L` (`∀ L : ℕ`);
    2. 2D periodic FF on **EVERY** torus of size `2 ≤ L < 7` (all `2 ∣ L`, `3 ∣ L`, and `5 ∣ L`);
    3. 2D periodic **frustrated** on `7 × 7`! -/
theorem diag_2d_periodic_d5_lower_7_with_open_sep :
    ∃ hH hV : TwoQuditOp 5,
      hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
      (∀ L : ℕ, 2 ≤ L → L < 7 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 7 := by
  refine ⟨diagOpQ d5Per7AdjH, diagOpQ d5Per7AdjV,
    posSemidef_diagOpQ _, posSemidef_diagOpQ _,
    diagOpQ_d5Per7AdjH_ne_zero, diagOpQ_d5Per7AdjV_ne_zero,
    isFF2DOpenQ_d5Per7_all, ?_, not_isFF2DPeriodicQ_d5Per7_7⟩
  intro L hL2 hL7
  have hcases : L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact isFF2DPeriodicQ_d5Per7_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d5Per7_mod3 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d5Per7_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d5Per7_mod5 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d5Per7_even (by decide) (by decide)

end PU2
