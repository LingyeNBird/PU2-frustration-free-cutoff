module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List

@[expose] public section

/-!
# Frustration-Freeness Cutoffs for Translation-Invariant 1D/2D Hamiltonians (PU2)

This file is the self-contained, Mathlib-only audited statement surface for the `PU2`
Lean 4 formalization (`https://openquantumproblems.com/p/PU2`; Shiraishi, `arXiv:2611.07337`).
It covers 23 headline theorems across five pillars:

1. **Exact qubit (`d = 2`) cutoffs** (1D open `= 4`, 2D open `= 4`, 1D periodic `= 3`,
   2D periodic `= 3`, with anisotropic PSD sharpness witnesses `hH ≠ hV`).
2. **Exact qutrit (`d = 3`) 1D open cutoff `L_min^{1D,open}(3) = 14`** (unconditional across all
   10 interaction ranks `0..9`, plus the equivalent degree-14 nilpotency cutoff for 3-generator
   quadratic algebras, and exact rank-3 (`= 14`), rank-4 (`= 8`), rank-5 open (`= 6`), and
   rank-5 periodic-to-open (`= 5`) cutoffs).
3. **Dimensional separation at `d = 3`**: an explicit genuinely-2D anisotropic PSD pair of ranks
   `(2, 1)` that is individually 1D frustration-free at all lengths yet survives `17 × 17` and
   fails on `18 × 18`, strictly exceeding the exact 1D cutoff `14`.
4. **Uncomputability, undecidability, and non-recognizability without boundary terms**:
   no computable bound `f : ℕ → ℕ` (without monotonicity) majorizes the finite 1D open (integer
   PSD), 1D periodic, 2D open/periodic, quadratic-algebra nilpotency, or zero-forbidden-bigram
   half-rank orthogonal-projector (`h * h = h`, `2 * rank = d^2`) cutoffs; and all-length 1D open
   frustration-freeness on dense integer PSD tables is neither computable, nor semi-decidable
   (`REPred`), nor decidable by any partial recursive Boolean procedure promised on valid PSD
   inputs.
5. **Sharp decidable boundaries**: involutive Yang–Baxter braid operators (`= d + 1`),
   bosonic and fermionic interactions (`= d + 1`), low-rank product-state (`rank < d`) and Segre
   rank-1 kernel (`rank ≤ 2d - 2`) thresholds, and Golod–Shafarevich (`4r ≤ d²`, 1D) and
   Quantum Shearer (`12r ≤ d²`, 2D isotropic) frustration-freeness criteria.

All foundational definitions below match `PU2/Basic.lean`, `PU2/QuditBasic.lean`,
`PU2/QuadAlg.lean`, `PU2/SymAntisymCutoffs.lean`, `PU2/InvolutiveYangBaxterSites.lean`,
`PU2/SignedMatchingLiftFunctors.lean`, and `PU2/OneDUndecidableDense.lean`.
No `PU2` module is imported here.
-/

namespace PU2.Challenge

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Qubit (`d = 2`) Operators and Frustration-Freeness -/

abbrev Qubit := Fin 2 → ℂ
abbrev TwoQubit := Fin 2 × Fin 2 → ℂ
abbrev TwoQubitOp := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev State (V : Type*) := (V → Fin 2) → ℂ

/-- Replace entries at two sites `u` and `w` in a qubit basis configuration `s`. -/
def setTwo {V : Type*} [DecidableEq V] (s : V → Fin 2) (u w : V) (a b : Fin 2) : V → Fin 2 :=
  fun x => if x = u then a else if x = w then b else s x

/-- Action of a two-qubit operator `h` on ordered edge `(u, w)` of `State V`. -/
def applyTwoSite {V : Type*} [DecidableEq V] (h : TwoQubitOp) (u w : V) (ψ : State V) : State V :=
  fun s => ∑ p : Fin 2 × Fin 2, h (s u, s w) p * ψ (setTwo s u w p.1 p.2)

/-- 1D open qubit chain of length `L` with translation-invariant interaction `h`. -/
def IsFF1DOpen (h : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSite h i ⟨i.val + 1, hi⟩ ψ = 0

/-- 2D open `L × L` qubit square lattice with possibly anisotropic interactions `(hH, hV)`. -/
def IsFF2DOpen (hH hV : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L) (hc : c.val + 1 < L),
      applyTwoSite hH (r, c) (r, ⟨c.val + 1, hc⟩) ψ = 0) ∧
    (∀ (r c : Fin L) (hr : r.val + 1 < L),
      applyTwoSite hV (r, c) (⟨r.val + 1, hr⟩, c) ψ = 0)

/-- 1D periodic qubit ring of length `L` (`L ≥ 2`). -/
def IsFF1DPeriodic (h : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L),
      applyTwoSite h i
        ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ψ = 0

/-- 2D periodic `L × L` qubit torus (`L ≥ 2`) with possibly anisotropic interactions `(hH, hV)`. -/
def IsFF2DPeriodic (hH hV : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L),
      applyTwoSite hH (r, c)
        (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩) ψ = 0) ∧
    (∀ (r c : Fin L),
      applyTwoSite hV (r, c)
        (⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩, c) ψ = 0)

/-! ## Section 2: Arbitrary-`d` Qudit Operators, Ground Spaces, and Quadratic Algebras -/

abbrev Qudit (d : ℕ) := Fin d → ℂ
abbrev TwoQudit (d : ℕ) := Fin d × Fin d → ℂ
abbrev TwoQuditOp (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
abbrev QState (d : ℕ) (V : Type*) := (V → Fin d) → ℂ

/-- Tensor product of two single-qudit vectors. -/
def tensorVecQ {d : ℕ} (u v : Qudit d) : TwoQudit d :=
  fun p => u p.1 * v p.2

/-- Replace entries at two sites `u` and `w` in a qudit basis configuration `s`. -/
def setTwoQ {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) (u w : V) (a b : Fin d) :
    V → Fin d :=
  fun x => if x = u then a else if x = w then b else s x

/-- Action of a two-qudit operator `h` on ordered edge `(u, w)` of `QState d V`. -/
def applyTwoSiteQ {d : ℕ} {V : Type*} [DecidableEq V] (h : TwoQuditOp d) (u w : V)
    (ψ : QState d V) : QState d V :=
  fun s => ∑ p : Fin d × Fin d, h (s u, s w) p * ψ (setTwoQ s u w p.1 p.2)

/-- The kernel subspace of a two-qudit operator `h`. -/
def opKerQ {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  LinearMap.ker h.mulVecLin

/-- The row space of a two-qudit operator `h`, equal to `range(hᵀ)`. -/
def rowSpaceQ {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  LinearMap.range hᵀ.mulVecLin

/-- 1D open qudit chain of length `L`. -/
def IsFF1DOpenQ {d : ℕ} (h : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ ψ = 0

/-- 2D open `L × L` qudit square lattice with possibly anisotropic interactions `(hH, hV)`. -/
def IsFF2DOpenQ {d : ℕ} (hH hV : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L) (hc : c.val + 1 < L),
      applyTwoSiteQ hH (r, c) (r, ⟨c.val + 1, hc⟩) ψ = 0) ∧
    (∀ (r c : Fin L) (hr : r.val + 1 < L),
      applyTwoSiteQ hV (r, c) (⟨r.val + 1, hr⟩, c) ψ = 0)

/-- 1D periodic qudit ring of length `L` (`L ≥ 2`). -/
def IsFF1DPeriodicQ {d : ℕ} (h : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L),
      applyTwoSiteQ h i
        ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ψ = 0

/-- 2D periodic `L × L` qudit torus (`L ≥ 2`). -/
def IsFF2DPeriodicQ {d : ℕ} (hH hV : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L),
      applyTwoSiteQ hH (r, c)
        (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩) ψ = 0) ∧
    (∀ (r c : Fin L),
      applyTwoSiteQ hV (r, c)
        (⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩, c) ψ = 0)

/-- Embedding a two-qudit relation `r` at bond `(i, i + 1)` with fixed background `t`. -/
def embedRelQ {d L : ℕ} (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d) : QState d (Fin L) :=
  fun s => if ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → s k = t k
    then r (s i, s ⟨i.val + 1, hi⟩) else 0

/-- Degree-`L` component of the two-sided ideal generated by quadratic relations `R`. -/
def QuadIdeal {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) : Submodule ℂ (QState d (Fin L)) :=
  Submodule.span ℂ { v | ∃ (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d), r ∈ R ∧ v = embedRelQ i hi t r }

/-- Degree-`L` component of the quadratic associative algebra `T(ℂ^d) / ⟨R⟩`. -/
abbrev QuadAlg {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) :=
  QState d (Fin L) ⧸ QuadIdeal R L

/-! ## Section 3: Structural Predicates and Dense Integer PSD Encoding -/

/-- No forbidden computational bigram: every pair `(a, b)` admits a kernel vector nonzero at `(a, b)`. -/
def NoForbiddenBigram {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ p : Fin d × Fin d, ∃ v ∈ opKerQ h, v p = 1

/-- Exchange-symmetric (bosonic) interaction: `ker h ⊆ Sym²(ℂ^d)`. -/
def IsSymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (a, b) = v (b, a)

/-- Antisymmetric (fermionic) interaction: `ker h ⊆ Λ²(ℂ^d)`. -/
def IsAntisymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (a, b) = - v (b, a)

/-- Local braid (Yang–Baxter) relation `Y₁₂ Y₂₃ Y₁₂ = Y₂₃ Y₁₂ Y₂₃` on three qudits. -/
def Braid {d : ℕ} (Y : TwoQuditOp d) : Prop :=
  ∀ ψ : QState d (Fin 3),
    applyTwoSiteQ Y 0 1 (applyTwoSiteQ Y 1 2 (applyTwoSiteQ Y 0 1 ψ)) =
      applyTwoSiteQ Y 1 2 (applyTwoSiteQ Y 0 1 (applyTwoSiteQ Y 1 2 ψ))

/-- The canonical projection `(1 - Y) / 2` associated with an involution `Y` (`Y² = 1`). -/
noncomputable def ybProj {d : ℕ} (Y : TwoQuditOp d) : TwoQuditOp d :=
  (2 : ℂ)⁻¹ • (1 - Y)

/-- Signed integer encoded as a pair `(pos, neg)` of naturals with at least one component zero. -/
abbrev SignedInt := ℕ × ℕ

/-- Dense row-major integer matrix input: local dimension `d` and a `d² × d²` table. -/
abbrev Dense := ℕ × List (List SignedInt)

/-- Integer value of a `SignedInt`. -/
def Dense.integer (s : SignedInt) : ℤ := (s.1 : ℤ) - (s.2 : ℤ)

/-- Validity predicate for a canonical dense `d² × d²` signed-integer table. -/
def Dense.Valid (x : Dense) : Prop :=
  x.2.length = x.1 * x.1 ∧ ∀ row ∈ x.2, row.length = x.1 * x.1 ∧
    ∀ s ∈ row, s.1 = 0 ∨ s.2 = 0

/-- Lexicographic row/column index of a two-qudit basis pair in `0 .. d² - 1`. -/
def Dense.offset {d : ℕ} (p : Fin d × Fin d) : ℕ := p.2.val + d * p.1.val

/-- Total decoding of a dense signed-integer table to a complex two-qudit operator. -/
def Dense.read (x : Dense) : TwoQuditOp x.1 :=
  Matrix.of fun p q => (Dense.integer ((x.2.getD (Dense.offset p) []).getD (Dense.offset q) (0, 0)) : ℂ)

/-! ## Section 4: Group 1 — Exact Qubit (`d = 2`) Cutoffs -/

/-- **Exact 1D open qubit cutoff `= 4`**: upper bound for all complex interactions plus PSD witness. -/
theorem qubit_1d_open_cutoff_exact :
    (∀ h : TwoQubitOp, IsFF1DOpen h 4 → ∀ L : ℕ, IsFF1DOpen h L) ∧
    (∃ h : TwoQubitOp, h.PosSemidef ∧ IsFF1DOpen h 3 ∧ ¬ IsFF1DOpen h 4) := by
  sorry

/-- **Exact 2D open qubit cutoff `= 4`** (anisotropic `hH ≠ hV`). -/
theorem qubit_2d_open_cutoff_exact :
    (∀ hH hV : TwoQubitOp, IsFF2DOpen hH hV 4 → ∀ L : ℕ, IsFF2DOpen hH hV L) ∧
    (∃ hH hV : TwoQubitOp, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpen hH hV 3 ∧ ¬ IsFF2DOpen hH hV 4) := by
  sorry

/-- **Exact 1D periodic qubit cutoff `= 3`** (`L ≥ 2`). -/
theorem qubit_1d_periodic_cutoff_exact :
    (∀ h : TwoQubitOp, IsFF1DPeriodic h 3 → ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodic h L) ∧
    (∃ h : TwoQubitOp, h.PosSemidef ∧ IsFF1DPeriodic h 2 ∧ ¬ IsFF1DPeriodic h 3) := by
  sorry

/-- **Exact 2D periodic qubit cutoff `= 3`** (anisotropic `hH ≠ hV`, `L ≥ 2`). -/
theorem qubit_2d_periodic_cutoff_exact :
    (∀ hH hV : TwoQubitOp, IsFF2DPeriodic hH hV 3 → ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodic hH hV L) ∧
    (∃ hH hV : TwoQubitOp, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DPeriodic hH hV 2 ∧ ¬ IsFF2DPeriodic hH hV 3) := by
  sorry

/-! ## Section 5: Group 2 — Exact Qutrit (`d = 3`) 1D Open Cutoff `L_min = 14` and `QuadAlg` -/

/-- **Unconditional exact qutrit 1D open cutoff `L_min^{1D,open}(3) = 14`** across all 10 ranks. -/
theorem qutrit_1d_open_cutoff_exact_14 :
    (∀ h : TwoQuditOp 3, IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14) := by
  sorry

/-- `14` is the least universal 1D open frustration-freeness cutoff for arbitrary two-qutrit operators. -/
theorem qutrit_1d_open_cutoff_isLeast_14 :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 := by
  sorry

/-- `14` is the least universal 1D open frustration-freeness cutoff for PSD two-qutrit operators. -/
theorem qutrit_1d_open_psd_cutoff_isLeast_14 :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, h.PosSemidef → IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 := by
  sorry

/-- **Exact degree-14 nilpotency cutoff** for all 3-generator quadratic algebras `QuadAlg (rowSpaceQ h)`. -/
theorem qutrit_quadAlg_nilpotency_cutoff_exact_14 :
    (∀ h : TwoQuditOp 3,
      0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) ↔
        ∀ n : ℕ, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n)) ∧
    (∀ h : TwoQuditOp 3,
      (∃ m : ℕ, Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) = 0) ↔
        ∀ n : ℕ, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 3 ∧
      0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 13) ∧
      Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) = 0) := by
  sorry

/-- **Exact qutrit rank-3 (`dim ker = 6`) 1D open cutoff `= 14`**. -/
theorem qutrit_rank_three_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 6 →
      IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 6 ∧
      IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14) := by
  sorry

/-- **Exact qutrit rank-4 (`dim ker = 5`) 1D open cutoff `= 8`**. -/
theorem qutrit_rank_four_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      IsFF1DOpenQ h 8 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8) := by
  sorry

/-- **Exact qutrit rank-`≥ 5` 1D open cutoff `= 6`**. -/
theorem qutrit_rank_five_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, 5 ≤ Module.finrank ℂ (rowSpaceQ h) →
      IsFF1DOpenQ h 6 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6) := by
  sorry

/-- **Exact qutrit rank-5 periodic-to-open cutoff `= 5`**: periodic FF at `L = 5` forces open FF
    at all lengths, while a PSD rank-5 witness passes periodic tests at `L = 2, 3, 4` and fails
    open at `L = 5`. -/
theorem qutrit_rank_five_1d_periodic_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (rowSpaceQ h) = 5 →
      IsFF1DPeriodicQ h 5 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DPeriodicQ h 2 ∧ IsFF1DPeriodicQ h 3 ∧ IsFF1DPeriodicQ h 4 ∧
      ¬ IsFF1DOpenQ h 5) := by
  sorry

/-! ## Section 6: Group 3 — Dimensional Separation at `d = 3` -/

/-- **Genuinely 2D qutrit open lower bound `≥ 18`**: two nonzero PSD operators of ranks `(2, 1)`,
    each individually 1D frustration-free at all lengths, jointly survive `17 × 17` and fail at
    `18 × 18` — strictly separating 2D from the exact 1D cutoff `14`. -/
theorem qutrit_2d_open_lower_18 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      Module.finrank ℂ (rowSpaceQ hH) = 2 ∧ Module.finrank ℂ (rowSpaceQ hV) = 1 ∧
      (∀ L : ℕ, IsFF1DOpenQ hH L) ∧ (∀ L : ℕ, IsFF1DOpenQ hV L) ∧
      IsFF2DOpenQ hH hV 17 ∧ ¬ IsFF2DOpenQ hH hV 18 := by
  sorry

/-! ## Section 7: Group 4 — Uncomputability, Undecidability, and Non-Recognizability -/

/-- **Uncomputability of the 1D open cutoff** (integer PSD operators, arbitrary computable
    `f : ℕ → ℕ` without monotonicity). -/
theorem oneD_open_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d : ℕ, 0 < d ∧ ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ p q : Fin d × Fin d, ∃ z : ℤ, h p q = (z : ℂ)) ∧
      ∃ M : ℕ, 2 ≤ M ∧ f d < M ∧ ∀ L : ℕ, IsFF1DOpenQ h L ↔ L < M := by
  sorry

/-- **Uncomputability of the 1D periodic cutoff** (`L ≥ 2`, arbitrary computable `f`). -/
theorem oneD_periodic_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d : ℕ, ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      f d < M ∧ 3 ≤ M ∧ ∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ L < M) := by
  sorry

/-- **Uncomputability of the 2D open and 2D periodic cutoffs** (PSD interactions, `hV = 0`). -/
theorem twoD_open_and_periodic_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    (∃ d : ℕ, ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      ∃ M : ℕ, f d < M ∧ IsFF2DOpenQ hH hV (M - 1) ∧ ¬ IsFF2DOpenQ hH hV M) ∧
    (∃ d : ℕ, ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      ∃ M : ℕ, f d < M ∧ (∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ hH hV L) ∧
        (∀ L : ℕ, M ≤ L → ¬ IsFF2DPeriodicQ hH hV L)) := by
  sorry

/-- **Uncomputability of quadratic-algebra nilpotency** across local dimension `d`. -/
theorem quadAlg_nilpotency_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d : ℕ, ∃ R : Submodule ℂ (TwoQudit d), ∃ M : ℕ, 2 ≤ M ∧ f d < M ∧
      ∀ n : ℕ, Module.finrank ℂ (QuadAlg R n) = 0 ↔ M ≤ n := by
  sorry

/-- **Uncomputability with zero forbidden bigrams**: half-rank orthogonal projectors
    (`h * h = h`, `2 * rank = d²`, PSD, `NoForbiddenBigram`, no basis pair in `rowSpaceQ`)
    have uncomputable cutoffs in both 1D open and 1D periodic geometries. -/
theorem zero_forbidden_bigram_1d_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d e m : ℕ, f d < m ∧ f e < m ∧
      (∃ H : TwoQuditOp d, H.PosSemidef ∧ H * H = H ∧
        2 * Module.finrank ℂ (rowSpaceQ H) = d * d ∧ NoForbiddenBigram H ∧
        (∀ p : Fin d × Fin d, Pi.single p (1 : ℂ) ∉ rowSpaceQ H) ∧
        IsFF1DOpenQ H (m - 1) ∧ ¬ IsFF1DOpenQ H m) ∧
      (∃ J : TwoQuditOp e, J.PosSemidef ∧ J * J = J ∧
        2 * Module.finrank ℂ (rowSpaceQ J) = e * e ∧ NoForbiddenBigram J ∧
        (∀ p : Fin e × Fin e, Pi.single p (1 : ℂ) ∉ rowSpaceQ J) ∧
        (∀ L : ℕ, 2 ≤ L → L < m → IsFF1DPeriodicQ J L) ∧ ¬ IsFF1DPeriodicQ J m) := by
  sorry

/-- **Undecidability and non-recognizability of all-length 1D open frustration-freeness** on dense
    integer PSD matrix tables (including the promise-problem impossibility for partial deciders). -/
theorem oneD_open_ff_undecidable_and_not_recognizable :
    ¬ ComputablePred (fun x : Dense => x.Valid ∧ x.read.PosSemidef ∧ ∀ L : ℕ, IsFF1DOpenQ x.read L) ∧
    ¬ REPred (fun x : Dense => x.Valid ∧ x.read.PosSemidef ∧ ∀ L : ℕ, IsFF1DOpenQ x.read L) ∧
    ¬ ∃ F : Dense →. Bool, Partrec F ∧ ∀ x : Dense,
      x.Valid ∧ x.read.PosSemidef → (F x).Dom ∧ (true ∈ F x ↔ ∀ L : ℕ, IsFF1DOpenQ x.read L) := by
  sorry

/-! ## Section 8: Group 5 — Sharp Decidable Boundaries -/

/-- **Exact involutive Yang–Baxter 1D open cutoff `= d + 1`** for all `d ≥ 1` (upper bound needs
    only `Y² = 1` and `Braid Y`; sharpness witness is Hermitian with PSD `(1 - Y) / 2`). -/
theorem involutive_yang_baxter_1d_open_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    (∀ Y : TwoQuditOp d, Y * Y = 1 → Braid Y →
      IsFF1DOpenQ (ybProj Y) (d + 1) → ∀ L : ℕ, IsFF1DOpenQ (ybProj Y) L) ∧
    (∃ Y : TwoQuditOp d, Y * Y = 1 ∧ Braid Y ∧ Y.IsHermitian ∧
      (ybProj Y).PosSemidef ∧ (∀ L : ℕ, L ≤ d → IsFF1DOpenQ (ybProj Y) L) ∧
      ¬ IsFF1DOpenQ (ybProj Y) (d + 1)) := by
  sorry

/-- **Exact bosonic and fermionic 1D open cutoffs `= d + 1`** for all `d ≥ 1`. -/
theorem bosonic_and_fermionic_1d_open_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    ((∀ h : TwoQuditOp d, IsSymOpQ h → IsFF1DOpenQ h (d + 1) → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsSymOpQ h ∧ IsFF1DOpenQ h d ∧ ¬ IsFF1DOpenQ h (d + 1))) ∧
    ((∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → d + 1 ≤ L → ¬ IsFF1DOpenQ h L) ∧
      (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
        (∀ L : ℕ, L ≤ d → IsFF1DOpenQ h L) ∧ ¬ IsFF1DOpenQ h (d + 1))) := by
  sorry

/-- **Low-rank product-state universality (`rank < d`) and Segre rank-1 kernel threshold (`rank ≤ 2d - 2`)**. -/
theorem low_rank_and_segre_boundaries :
    (∀ {d : ℕ} (h : TwoQuditOp d), Module.finrank ℂ (rowSpaceQ h) < d →
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, IsFF2DOpenQ h h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : TwoQuditOp d), Module.finrank ℂ (rowSpaceQ h) ≤ 2 * d - 2 →
      ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h) := by
  sorry

/-- **Golod–Shafarevich (1D: `4r ≤ d²`) and Quantum Shearer (2D isotropic: `12r ≤ d²`) bounds**. -/
theorem golod_shafarevich_and_quantum_shearer :
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : TwoQuditOp d), 4 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d →
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : TwoQuditOp d), 12 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d →
      (∀ L : ℕ, IsFF2DOpenQ h h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L)) := by
  sorry

end PU2.Challenge
