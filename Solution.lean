module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
import PU2

@[expose] public section

/-!
# Proved Solution for `PU2` Palomar Statement Surface

Mirrors all definitions of `Challenge.lean` verbatim (using only Mathlib in public definitions),
imports the full `PU2` proof development privately, and discharges all 23 compared theorems
without `sorry`, `admit`, `native_decide`, or non-standard axioms.
-/

namespace PU2.Challenge

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Qubit (`d = 2`) Operators and Frustration-Freeness -/

abbrev Qubit := Fin 2 → ℂ
abbrev TwoQubit := Fin 2 × Fin 2 → ℂ
abbrev TwoQubitOp := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev State (V : Type*) := (V → Fin 2) → ℂ

def setTwo {V : Type*} [DecidableEq V] (s : V → Fin 2) (u w : V) (a b : Fin 2) : V → Fin 2 :=
  fun x => if x = u then a else if x = w then b else s x

def applyTwoSite {V : Type*} [DecidableEq V] (h : TwoQubitOp) (u w : V) (ψ : State V) : State V :=
  fun s => ∑ p : Fin 2 × Fin 2, h (s u, s w) p * ψ (setTwo s u w p.1 p.2)

def IsFF1DOpen (h : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSite h i ⟨i.val + 1, hi⟩ ψ = 0

def IsFF2DOpen (hH hV : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L) (hc : c.val + 1 < L),
      applyTwoSite hH (r, c) (r, ⟨c.val + 1, hc⟩) ψ = 0) ∧
    (∀ (r c : Fin L) (hr : r.val + 1 < L),
      applyTwoSite hV (r, c) (⟨r.val + 1, hr⟩, c) ψ = 0)

def IsFF1DPeriodic (h : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L),
      applyTwoSite h i
        ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ψ = 0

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

def tensorVecQ {d : ℕ} (u v : Qudit d) : TwoQudit d :=
  fun p => u p.1 * v p.2

def setTwoQ {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) (u w : V) (a b : Fin d) :
    V → Fin d :=
  fun x => if x = u then a else if x = w then b else s x

def applyTwoSiteQ {d : ℕ} {V : Type*} [DecidableEq V] (h : TwoQuditOp d) (u w : V)
    (ψ : QState d V) : QState d V :=
  fun s => ∑ p : Fin d × Fin d, h (s u, s w) p * ψ (setTwoQ s u w p.1 p.2)

def opKerQ {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  LinearMap.ker h.mulVecLin

def rowSpaceQ {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  LinearMap.range hᵀ.mulVecLin

def IsFF1DOpenQ {d : ℕ} (h : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ ψ = 0

def IsFF2DOpenQ {d : ℕ} (hH hV : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L) (hc : c.val + 1 < L),
      applyTwoSiteQ hH (r, c) (r, ⟨c.val + 1, hc⟩) ψ = 0) ∧
    (∀ (r c : Fin L) (hr : r.val + 1 < L),
      applyTwoSiteQ hV (r, c) (⟨r.val + 1, hr⟩, c) ψ = 0)

def IsFF1DPeriodicQ {d : ℕ} (h : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L),
      applyTwoSiteQ h i
        ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ψ = 0

def IsFF2DPeriodicQ {d : ℕ} (hH hV : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L),
      applyTwoSiteQ hH (r, c)
        (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩) ψ = 0) ∧
    (∀ (r c : Fin L),
      applyTwoSiteQ hV (r, c)
        (⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩, c) ψ = 0)

def embedRelQ {d L : ℕ} (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d) : QState d (Fin L) :=
  fun s => if ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → s k = t k
    then r (s i, s ⟨i.val + 1, hi⟩) else 0

def QuadIdeal {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) : Submodule ℂ (QState d (Fin L)) :=
  Submodule.span ℂ { v | ∃ (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d), r ∈ R ∧ v = embedRelQ i hi t r }

abbrev QuadAlg {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) :=
  QState d (Fin L) ⧸ QuadIdeal R L

/-! ## Section 3: Structural Predicates and Dense Integer PSD Encoding -/

def NoForbiddenBigram {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ p : Fin d × Fin d, ∃ v ∈ opKerQ h, v p = 1

def IsSymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (a, b) = v (b, a)

def IsAntisymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (a, b) = - v (b, a)

def Braid {d : ℕ} (Y : TwoQuditOp d) : Prop :=
  ∀ ψ : QState d (Fin 3),
    applyTwoSiteQ Y 0 1 (applyTwoSiteQ Y 1 2 (applyTwoSiteQ Y 0 1 ψ)) =
      applyTwoSiteQ Y 1 2 (applyTwoSiteQ Y 0 1 (applyTwoSiteQ Y 1 2 ψ))

noncomputable def ybProj {d : ℕ} (Y : TwoQuditOp d) : TwoQuditOp d :=
  (2 : ℂ)⁻¹ • (1 - Y)

abbrev SignedInt := ℕ × ℕ
abbrev Dense := ℕ × List (List SignedInt)

def Dense.integer (s : SignedInt) : ℤ := (s.1 : ℤ) - (s.2 : ℤ)

def Dense.Valid (x : Dense) : Prop :=
  x.2.length = x.1 * x.1 ∧ ∀ row ∈ x.2, row.length = x.1 * x.1 ∧
    ∀ s ∈ row, s.1 = 0 ∨ s.2 = 0

def Dense.offset {d : ℕ} (p : Fin d × Fin d) : ℕ := p.2.val + d * p.1.val

def Dense.read (x : Dense) : TwoQuditOp x.1 :=
  Matrix.of fun p q => (Dense.integer ((x.2.getD (Dense.offset p) []).getD (Dense.offset q) (0, 0)) : ℂ)

/-! ## Private Bridges to `PU2` -/

private lemma braid_iff {d : ℕ} (Y : TwoQuditOp d) :
    Braid Y ↔ PU2.YB.Braid Y := by
  change (∀ ψ : QState d (Fin 3),
      PU2.applyTwoSiteQ Y 0 1 (PU2.applyTwoSiteQ Y 1 2 (PU2.applyTwoSiteQ Y 0 1 ψ)) =
        PU2.applyTwoSiteQ Y 1 2 (PU2.applyTwoSiteQ Y 0 1 (PU2.applyTwoSiteQ Y 1 2 ψ))) ↔
    PU2.YB.slots Y 3 0 * PU2.YB.slots Y 3 1 * PU2.YB.slots Y 3 0 =
      PU2.YB.slots Y 3 1 * PU2.YB.slots Y 3 0 * PU2.YB.slots Y 3 1
  constructor
  · intro h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro ψ
    change (PU2.YB.slots Y 3 0 * PU2.YB.slots Y 3 1 * PU2.YB.slots Y 3 0) *ᵥ ψ =
      (PU2.YB.slots Y 3 1 * PU2.YB.slots Y 3 0 * PU2.YB.slots Y 3 1) *ᵥ ψ
    simp only [← Matrix.mulVec_mulVec,
      PU2.YB.slot_apply Y 0 (by decide : 0 + 1 < 3),
      PU2.YB.slot_apply Y 1 (by decide : 1 + 1 < 3)]
    exact h ψ
  · intro h ψ
    have hψ : (PU2.YB.slots Y 3 0 * PU2.YB.slots Y 3 1 * PU2.YB.slots Y 3 0) *ᵥ ψ =
        (PU2.YB.slots Y 3 1 * PU2.YB.slots Y 3 0 * PU2.YB.slots Y 3 1) *ᵥ ψ :=
      congr_arg (fun M => M *ᵥ ψ) h
    simp only [← Matrix.mulVec_mulVec,
      PU2.YB.slot_apply Y 0 (by decide : 0 + 1 < 3),
      PU2.YB.slot_apply Y 1 (by decide : 1 + 1 < 3)] at hψ
    exact hψ

private lemma full_idemp {d : ℕ} {H : TwoQuditOp d} (hF : PU2.MatchLift.Full H) :
    H * H = H := by
  obtain ⟨A, M, e, _, rfl⟩ := hF
  unfold PU2.MatchLift.Matching.op PU2.YB.proj
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, one_mul, one_mul,
    mul_sub, mul_one, M.U_square]
  module

/-! ## Section 4: Group 1 — Exact Qubit (`d = 2`) Cutoffs -/

theorem qubit_1d_open_cutoff_exact :
    (∀ h : TwoQubitOp, IsFF1DOpen h 4 → ∀ L : ℕ, IsFF1DOpen h L) ∧
    (∃ h : TwoQubitOp, h.PosSemidef ∧ IsFF1DOpen h 3 ∧ ¬ IsFF1DOpen h 4) :=
  ⟨PU2.cutoff_1d_open_upper, PU2.cutoff_1d_open_sharp⟩

theorem qubit_2d_open_cutoff_exact :
    (∀ hH hV : TwoQubitOp, IsFF2DOpen hH hV 4 → ∀ L : ℕ, IsFF2DOpen hH hV L) ∧
    (∃ hH hV : TwoQubitOp, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpen hH hV 3 ∧ ¬ IsFF2DOpen hH hV 4) :=
  ⟨PU2.cutoff_2d_open_upper, PU2.cutoff_2d_open_sharp⟩

theorem qubit_1d_periodic_cutoff_exact :
    (∀ h : TwoQubitOp, IsFF1DPeriodic h 3 → ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodic h L) ∧
    (∃ h : TwoQubitOp, h.PosSemidef ∧ IsFF1DPeriodic h 2 ∧ ¬ IsFF1DPeriodic h 3) :=
  ⟨PU2.cutoff_1d_periodic_upper, PU2.cutoff_1d_periodic_sharp⟩

theorem qubit_2d_periodic_cutoff_exact :
    (∀ hH hV : TwoQubitOp, IsFF2DPeriodic hH hV 3 → ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodic hH hV L) ∧
    (∃ hH hV : TwoQubitOp, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DPeriodic hH hV 2 ∧ ¬ IsFF2DPeriodic hH hV 3) :=
  ⟨PU2.cutoff_2d_periodic_upper, PU2.cutoff_2d_periodic_sharp⟩

/-! ## Section 5: Group 2 — Exact Qutrit (`d = 3`) 1D Open Cutoff `L_min = 14` and `QuadAlg` -/

theorem qutrit_1d_open_cutoff_exact_14 :
    (∀ h : TwoQuditOp 3, IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14) :=
  PU2.qutrit_1d_open_cutoff_exact_14

theorem qutrit_1d_open_cutoff_isLeast_14 :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 :=
  PU2.qutrit_1d_open_cutoff_isLeast_14

theorem qutrit_1d_open_psd_cutoff_isLeast_14 :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, h.PosSemidef → IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 :=
  PU2.qutrit_1d_open_psd_cutoff_isLeast_14

theorem qutrit_quadAlg_nilpotency_cutoff_exact_14 :
    (∀ h : TwoQuditOp 3,
      0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) ↔
        ∀ n : ℕ, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n)) ∧
    (∀ h : TwoQuditOp 3,
      (∃ m : ℕ, Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) = 0) ↔
        ∀ n : ℕ, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 3 ∧
      0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 13) ∧
      Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) = 0) :=
  PU2.qutrit_quadAlg_nilpotency_cutoff_exact_14

theorem qutrit_rank_three_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 6 →
      IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 6 ∧
      IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14) :=
  PU2.qutrit_rank_three_1d_open_cutoff_exact

theorem qutrit_rank_four_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      IsFF1DOpenQ h 8 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8) :=
  PU2.qutrit_rank_four_1d_open_cutoff_exact

theorem qutrit_rank_five_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, 5 ≤ Module.finrank ℂ (rowSpaceQ h) →
      IsFF1DOpenQ h 6 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6) :=
  PU2.qutrit_rank_five_1d_open_cutoff_exact

theorem qutrit_rank_five_1d_periodic_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (rowSpaceQ h) = 5 →
      IsFF1DPeriodicQ h 5 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DPeriodicQ h 2 ∧ IsFF1DPeriodicQ h 3 ∧ IsFF1DPeriodicQ h 4 ∧
      ¬ IsFF1DOpenQ h 5) :=
  ⟨PU2.qutrit_rank_five_1d_periodic_of_rank, PU2.qutrit_rank_five_1d_periodic_sharp_witness⟩

/-! ## Section 6: Group 3 — Dimensional Separation at `d = 3` -/

theorem qutrit_2d_open_lower_18 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      Module.finrank ℂ (rowSpaceQ hH) = 2 ∧ Module.finrank ℂ (rowSpaceQ hV) = 1 ∧
      (∀ L : ℕ, IsFF1DOpenQ hH L) ∧ (∀ L : ℕ, IsFF1DOpenQ hV L) ∧
      IsFF2DOpenQ hH hV 17 ∧ ¬ IsFF2DOpenQ hH hV 18 :=
  PU2.qutrit_2d_open_cutoff_ge_18_genuinely_2d

/-! ## Section 7: Group 4 — Uncomputability, Undecidability, and Non-Recognizability -/

theorem oneD_open_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d : ℕ, 0 < d ∧ ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ p q : Fin d × Fin d, ∃ z : ℤ, h p q = (z : ℂ)) ∧
      ∃ M : ℕ, 2 ≤ M ∧ f d < M ∧ ∀ L : ℕ, IsFF1DOpenQ h L ↔ L < M :=
  PU2.oneD_open_cutoff_uncomputable_integer hf

theorem oneD_periodic_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d : ℕ, ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      f d < M ∧ 3 ≤ M ∧ ∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ L < M) :=
  PU2.oneD_periodic_cutoff_uncomputable_exact hf

theorem twoD_open_and_periodic_cutoff_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    (∃ d : ℕ, ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      ∃ M : ℕ, f d < M ∧ IsFF2DOpenQ hH hV (M - 1) ∧ ¬ IsFF2DOpenQ hH hV M) ∧
    (∃ d : ℕ, ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      ∃ M : ℕ, f d < M ∧ (∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ hH hV L) ∧
        (∀ L : ℕ, M ≤ L → ¬ IsFF2DPeriodicQ hH hV L)) :=
  PU2.twoD_open_and_periodic_cutoff_uncomputable hf

theorem quadAlg_nilpotency_uncomputable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ d : ℕ, ∃ R : Submodule ℂ (TwoQudit d), ∃ M : ℕ, 2 ≤ M ∧ f d < M ∧
      ∀ n : ℕ, Module.finrank ℂ (QuadAlg R n) = 0 ↔ M ≤ n :=
  PU2.quadAlg_nilpotency_uncomputable_exact hf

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
  obtain ⟨d, e, m, hd, he, ⟨H, hHF, hHpsd, hHnb, hH1, hH2⟩, ⟨J, hJF, hJpsd, hJnb, hJ1, hJ2⟩⟩ :=
    PU2.zero_forbidden_bigram_1d_cutoff_uncomputable hf
  obtain ⟨_, _, hHnorow, hHrk⟩ := hHF.properties
  obtain ⟨_, _, hJnorow, hJrk⟩ := hJF.properties
  exact ⟨d, e, m, hd, he,
    ⟨H, hHpsd, full_idemp hHF, hHrk, hHnb, hHnorow, hH1, hH2⟩,
    ⟨J, hJpsd, full_idemp hJF, hJrk, hJnb, hJnorow, hJ1, hJ2⟩⟩

theorem oneD_open_ff_undecidable_and_not_recognizable :
    ¬ ComputablePred (fun x : Dense => x.Valid ∧ x.read.PosSemidef ∧ ∀ L : ℕ, IsFF1DOpenQ x.read L) ∧
    ¬ REPred (fun x : Dense => x.Valid ∧ x.read.PosSemidef ∧ ∀ L : ℕ, IsFF1DOpenQ x.read L) ∧
    ¬ ∃ F : Dense →. Bool, Partrec F ∧ ∀ x : Dense,
      x.Valid ∧ x.read.PosSemidef → (F x).Dom ∧ (true ∈ F x ↔ ∀ L : ℕ, IsFF1DOpenQ x.read L) :=
  ⟨fun hc => PU2.oneD_open_ff_not_recognizable hc.to_re,
   PU2.oneD_open_ff_not_recognizable,
   PU2.oneD_open_ff_undecidable_on_psd⟩

/-! ## Section 8: Group 5 — Sharp Decidable Boundaries -/

theorem involutive_yang_baxter_1d_open_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    (∀ Y : TwoQuditOp d, Y * Y = 1 → Braid Y →
      IsFF1DOpenQ (ybProj Y) (d + 1) → ∀ L : ℕ, IsFF1DOpenQ (ybProj Y) L) ∧
    (∃ Y : TwoQuditOp d, Y * Y = 1 ∧ Braid Y ∧ Y.IsHermitian ∧
      (ybProj Y).PosSemidef ∧ (∀ L : ℕ, L ≤ d → IsFF1DOpenQ (ybProj Y) L) ∧
      ¬ IsFF1DOpenQ (ybProj Y) (d + 1)) := by
  refine ⟨fun Y hs hb hf => PU2.involutive_yang_baxter_cutoff hd Y hs ((braid_iff Y).mp hb) hf, ?_⟩
  obtain ⟨Y, hs, hb, hh, hpsd, hle, hno⟩ := PU2.involutive_yang_baxter_cutoff_sharp d
  exact ⟨Y, hs, (braid_iff Y).mpr hb, hh, hpsd, hle, hno⟩

theorem bosonic_and_fermionic_1d_open_cutoff_exact {d : ℕ} (hd : 1 ≤ d) :
    ((∀ h : TwoQuditOp d, IsSymOpQ h → IsFF1DOpenQ h (d + 1) → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsSymOpQ h ∧ IsFF1DOpenQ h d ∧ ¬ IsFF1DOpenQ h (d + 1))) ∧
    ((∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → d + 1 ≤ L → ¬ IsFF1DOpenQ h L) ∧
      (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
        (∀ L : ℕ, L ≤ d → IsFF1DOpenQ h L) ∧ ¬ IsFF1DOpenQ h (d + 1))) :=
  ⟨PU2.sym_1d_open_cutoff_exact hd, PU2.antisym_1d_open_cutoff_exact d⟩

theorem low_rank_and_segre_boundaries :
    (∀ {d : ℕ} (h : TwoQuditOp d), Module.finrank ℂ (rowSpaceQ h) < d →
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, IsFF2DOpenQ h h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : TwoQuditOp d), Module.finrank ℂ (rowSpaceQ h) ≤ 2 * d - 2 →
      ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h) :=
  ⟨fun h hr => PU2.low_rowRank_ff_all_geometries h hr,
   fun hd h hr => PU2.exists_rankOne_of_rowRank_le hd h hr⟩

theorem golod_shafarevich_and_quantum_shearer :
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : TwoQuditOp d), 4 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d →
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : TwoQuditOp d), 12 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d →
      (∀ L : ℕ, IsFF2DOpenQ h h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L)) :=
  ⟨fun hd h hr => ⟨PU2.golod_shafarevich_1d_open_ff hd h hr,
      PU2.golod_shafarevich_1d_periodic_ff hd h hr⟩,
   fun hd h hr => PU2.quantum_shearer_2d_isotropic_ff hd h hr⟩

end PU2.Challenge
