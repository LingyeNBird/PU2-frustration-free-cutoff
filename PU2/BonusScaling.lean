module

public import PU2.SuperQuadraticAnd2D
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section


/-!
# PU2.BonusScaling: Non-Elementary Tetration 2D Periodic Torus & Explicit `Ω(d² log d)` 1D Periodic Lower Bounds

Establishes TWO arbitrary-`d` periodic frustration-freeness breakthroughs shattering the previous
`Ω(d log d)` (`PU2.Qutrit2DAndPeriodic`) periodic records in both 2D and 1D, with infinite
open-vs-periodic separation in both dimensions:

1. **Non-Elementary Tetration Tower for 2D Periodic Torus (`diag_2d_periodic_tower_lower`,
   `qudit_2d_periodic_tower_lower`)** — purely classical diagonal (`diagOpQ adjH`, `diagOpQ adjV`,
   with `diagOpQ adjV ≠ 0` genuinely 2D anisotropic):

     `L_min^{diag, 2D, per}(d) ≥ M > tower (t + 2)`  for EVERY `t : ℕ` and EVERY `d ≥ 13 * 16 ^ (t + 1)`,

   shattering `Ω(d log d)`, every polynomial `Ω(d^C)`, single-exponential `2^{Ω(d)}`, and every
   fixed-height iterated exponential, while `∀ L, IsFF2DOpenQ hH hV L`.

2. **Explicit Superquadratic `Ω(d² log d)` 1D Periodic Quantum Lower Bound
   (`qudit_1d_periodic_superquadratic_lower`)** — cyclotomic particle-background swap Hamiltonian
   `perQuadOp mA mB α` on `mA + 2 * mB = d` states (`mB = (d + 1) / 4`, `mA = d - 2 * mB`,
   encoding `mA * mB = d^2 / 8` independent odd-prime holonomies in a single 2-local interaction!):

     `L_min^{1D, per}(d) ≥ Nat.nth Nat.Prime (d * d / 8 + 1) = Ω(d² log d)`  for EVERY `d ≥ 3`,

   with `∀ L, IsFF1DOpenQ h L`, plus concrete milestones `d = 8 ≥ 29` (`qudit_1d_periodic_d8_ge_29`)
   and `d = 12 ≥ 71` (`qudit_1d_periodic_d12_ge_71`).

## Proof Architecture
- **Part 0**: Diagonal 2D periodic characterization (`isFF2DPeriodicQ_diag_iff`), periodic-to-open
  transfer, padding (`isFF2DPeriodicQ_padDiagAdj_iff`), disjoint sum (`sumDiagAdj`,
  `isFF2DPeriodicQ_sumDiagAdj_iff`), and binary prefix/equality helpers.
- **Part 1**: Flexible Torus Horizontal Rulers (`TorusHRuler`), 3-state base ruler (`baseTorusHRuler`,
  `P = 2`), inductive transpose-and-count lift (`liftTorusHRuler`: `(d, P) ↦ (16 * d, 2 ^ P)` using
  `complete`/`colReset` truncation so EVERY `L ≥ 2^P` tiles periodically with zero divisibility
  restriction, while every valid `L × L` torus forces a complete unbroken `2^P`-column block),
  and `iterLiftTorusHRuler t` (`d = 3 * 16^t`, `P = tower (t + 1)`).
- **Part 2**: Torus Period Counter (`torusCounter R`, `64 * R.d` states: FF on `L × L` torus iff
  `L ≥ R.P` and `∃ m ∈ [2, 2^R.P], m ∣ L`), disjoint tower union `torusTower t`
  (`≤ 13 * 16^(t + 1)` states), and flagship theorems `diag_2d_periodic_tower_lower` and
  `qudit_2d_periodic_tower_lower`.
- **Part 3**: Cyclotomic Particle-Background Swap Hamiltonian (`perQuadOp mA mB α`), exact odd-ring
  holonomy equivalence (`isFF1DPeriodicQ_perQuadOp_odd_iff`), universal `Ω(d² log d)` 1D periodic
  theorem (`qudit_1d_periodic_superquadratic_lower`), and milestones `d = 8 ≥ 29`, `d = 12 ≥ 71`.

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 0: 2D Periodic Diagonal Tools & Binary Prefix Arithmetic -/

private lemma mod_succ_ne {L : ℕ} (hL : 2 ≤ L) (c : Fin L) :
    (⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ≠ c := by
  intro h
  have hv := congr_arg Fin.val h
  dsimp at hv
  have hc := c.isLt
  by_cases hlt : c.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : c.val + 1 = L := by omega
    rw [heq, Nat.mod_self] at hv; omega

private lemma mod_add_one_step (a t L : ℕ) :
    ((a + t) % L + 1) % L = (a + (t + 1)) % L := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma mod_prev_succ {L : ℕ} (hL : 1 ≤ L) (a : ℕ) (ha : a < L) :
    ((a + L - 1) % L + 1) % L = a := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have heq : a + L - 1 + 1 = a + L := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma dvd_of_add_mod_eq {x L m : ℕ} (hx : x < m) (h : (x + L) % m = x) : m ∣ L := by
  have hm : 0 < m := by omega
  have h1 : (x + L % m) % m = x := by
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hr : L % m < m := Nat.mod_lt L hm
  by_cases hlt : x + L % m < m
  · rw [Nat.mod_eq_of_lt hlt] at h1
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have hsub : x + L % m - m < m := by omega
    have hadd : x + L % m = (x + L % m - m) + m := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at h1
    omega

/-- Exact combinatorial characterization of 2D periodic torus frustration-freeness for diagonal
    interactions (`L ≥ 2`): `IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L` holds iff there
    exists a valid `L × L` periodic Wang tiling `w : Fin L × Fin L → Fin d`. -/
theorem isFF2DPeriodicQ_diag_iff {d L : ℕ} (hL : 2 ≤ L)
    (adjH adjV : Fin d → Fin d → Bool) :
    IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L ↔
      ∃ w : Fin L × Fin L → Fin d,
        (∀ r c : Fin L, adjH (w (r, c)) (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) = true) ∧
        (∀ r c : Fin L, adjV (w (r, c)) (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)) = true) := by
  constructor
  · rintro ⟨ψ, hψ, hH, hV⟩
    have hex : ∃ w : Fin L × Fin L → Fin d, ψ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨w, hw⟩
    refine ⟨w, fun r c => ?_, fun r c => ?_⟩
    · have hne : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun h =>
        mod_succ_ne hL c (congr_arg Prod.snd h).symm
      have hker := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adjH) hne ψ).mp (hH r c)) w
      have h0 := (mem_opKerQ_diagOpQ_iff adjH _).mp hker (w (r, c))
        (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
      cases hval : adjH (w (r, c)) (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) with
      | true => rfl
      | false =>
        exfalso; apply hw
        have := h0 hval
        simpa [sliceQ, setTwoQ_self] using this
    · have hne : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := fun h =>
        mod_succ_ne hL r (congr_arg Prod.fst h).symm
      have hker := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adjV) hne ψ).mp (hV r c)) w
      have h0 := (mem_opKerQ_diagOpQ_iff adjV _).mp hker (w (r, c))
        (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c))
      cases hval : adjV (w (r, c)) (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)) with
      | true => rfl
      | false =>
        exfalso; apply hw
        have := h0 hval
        simpa [sliceQ, setTwoQ_self] using this
  · rintro ⟨w, hH, hV⟩
    classical
    let ψ : QState d (Fin L × Fin L) := fun s => if s = w then 1 else 0
    have hψ : ψ ≠ 0 := by
      intro h0
      have := congr_fun h0 w
      simp [ψ] at this
    refine ⟨ψ, hψ, fun r c => ?_, fun r c => ?_⟩
    · have hne : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun h =>
        mod_succ_ne hL c (congr_arg Prod.snd h).symm
      rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adjH) hne]
      intro t
      rw [mem_opKerQ_diagOpQ_iff]
      intro a b hab
      simp only [sliceQ, ψ]
      split_ifs with heq
      · exfalso
        have ha : a = w (r, c) := by
          have := congr_fun heq (r, c); simpa [setTwoQ_first] using this
        have hb : b = w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
          have := congr_fun heq (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
          simpa [setTwoQ_second _ hne] using this
        rw [ha, hb, hH r c] at hab; exact Bool.noConfusion hab
      · rfl
    · have hne : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := fun h =>
        mod_succ_ne hL r (congr_arg Prod.fst h).symm
      rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adjV) hne]
      intro t
      rw [mem_opKerQ_diagOpQ_iff]
      intro a b hab
      simp only [sliceQ, ψ]
      split_ifs with heq
      · exfalso
        have ha : a = w (r, c) := by
          have := congr_fun heq (r, c); simpa [setTwoQ_first] using this
        have hb : b = w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := by
          have := congr_fun heq (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)
          simpa [setTwoQ_second _ hne] using this
        rw [ha, hb, hV r c] at hab; exact Bool.noConfusion hab
      · rfl

/-- Any 2D periodic diagonal ground state restricts immediately to a 2D open ground state. -/
lemma isFF2DOpenQ_of_isFF2DPeriodicQ_diag {d L : ℕ} (hL : 2 ≤ L)
    (adjH adjV : Fin d → Fin d → Bool)
    (hper : IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L) :
    IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL] at hper
  rw [isFF2DOpenQ_diag_iff]
  rcases hper with ⟨w, hH, hV⟩
  refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
  · have h := hH r c
    have heq : (⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨c.val + 1, hc⟩ :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hc)
    rwa [heq] at h
  · have h := hV r c
    have heq : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r.val + 1, hr⟩ :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hr)
    rwa [heq] at h

/-- Padding diagonal 2D periodic interactions preserves frustration-freeness for all `L ≥ 2`. -/
lemma isFF2DPeriodicQ_padDiagAdj_iff {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (adjH adjV : Fin d₁ → Fin d₁ → Bool) {L : ℕ} (hL : 2 ≤ L) :
    IsFF2DPeriodicQ (diagOpQ (padDiagAdj h adjH)) (diagOpQ (padDiagAdj h adjV)) L ↔
      IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL, isFF2DPeriodicQ_diag_iff hL]
  constructor
  · rintro ⟨w, hH, hV⟩
    have hlt : ∀ p : Fin L × Fin L, (w p).val < d₁ := by
      intro ⟨r, c⟩
      have hstep := hH r c
      simp only [padDiagAdj] at hstep
      by_cases ha : (w (r, c)).val < d₁
      · exact ha
      · simp [ha] at hstep
    refine ⟨fun p => ⟨(w p).val, hlt p⟩, fun r c => ?_, fun r c => ?_⟩
    · have hstep := hH r c
      simp only [padDiagAdj, hlt (r, c), hlt (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩),
        ↓reduceDIte] at hstep
      exact hstep
    · have hstep := hV r c
      simp only [padDiagAdj, hlt (r, c), hlt (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c),
        ↓reduceDIte] at hstep
      exact hstep
  · rintro ⟨w, hH, hV⟩
    refine ⟨fun p => Fin.castLE h (w p), fun r c => ?_, fun r c => ?_⟩
    · simp only [padDiagAdj, Fin.val_castLE, (w _).isLt, ↓reduceDIte, Fin.eta]
      exact hH r c
    · simp only [padDiagAdj, Fin.val_castLE, (w _).isLt, ↓reduceDIte, Fin.eta]
      exact hV r c

/-- Disjoint sum of two classical diagonal adjacency relations on `d₁ + d₂` states. -/
def sumDiagAdj {d₁ d₂ : ℕ} (a₁ : Fin d₁ → Fin d₁ → Bool) (a₂ : Fin d₂ → Fin d₂ → Bool) :
    Fin (d₁ + d₂) → Fin (d₁ + d₂) → Bool :=
  fun x y =>
    if hx : x.val < d₁ then
      if hy : y.val < d₁ then a₁ ⟨x.val, hx⟩ ⟨y.val, hy⟩ else false
    else
      if hy : y.val < d₁ then false else a₂ ⟨x.val - d₁, by omega⟩ ⟨y.val - d₁, by omega⟩

/-- Exact 2D periodic torus disjoint-sum equivalence (`L ≥ 2`): a connected torus tiling must stay
    within a single summand. -/
theorem isFF2DPeriodicQ_sumDiagAdj_iff {d₁ d₂ L : ℕ} (hL : 2 ≤ L)
    (H₁ V₁ : Fin d₁ → Fin d₁ → Bool) (H₂ V₂ : Fin d₂ → Fin d₂ → Bool) :
    IsFF2DPeriodicQ (diagOpQ (sumDiagAdj H₁ H₂)) (diagOpQ (sumDiagAdj V₁ V₂)) L ↔
      IsFF2DPeriodicQ (diagOpQ H₁) (diagOpQ V₁) L ∨
      IsFF2DPeriodicQ (diagOpQ H₂) (diagOpQ V₂) L := by
  rw [isFF2DPeriodicQ_diag_iff hL, isFF2DPeriodicQ_diag_iff hL, isFF2DPeriodicQ_diag_iff hL]
  constructor
  · rintro ⟨w, hH, hV⟩
    have hstepH : ∀ r c : Fin L,
        ((w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)).val < d₁) ↔ ((w (r, c)).val < d₁) := by
      intro r c
      have h := hH r c
      simp only [sumDiagAdj] at h
      by_cases h1 : (w (r, c)).val < d₁ <;> by_cases h2 :
          (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)).val < d₁ <;> simp [h1, h2] at h ⊢
    have hstepV : ∀ r c : Fin L,
        ((w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)).val < d₁) ↔ ((w (r, c)).val < d₁) := by
      intro r c
      have h := hV r c
      simp only [sumDiagAdj] at h
      by_cases h1 : (w (r, c)).val < d₁ <;> by_cases h2 :
          (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)).val < d₁ <;> simp [h1, h2] at h ⊢
    have hrow : ∀ (r : Fin L) (c : ℕ) (hc : c < L),
        ((w (r, ⟨c, hc⟩)).val < d₁) ↔ ((w (r, ⟨0, by omega⟩)).val < d₁) := by
      intro r c
      induction c with
      | zero => intro _; rfl
      | succ c ih =>
        intro hc
        have hs := hstepH r ⟨c, by omega⟩
        have heq : (⟨(c + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨c + 1, hc⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hc)
        rw [heq] at hs
        exact hs.trans (ih (by omega))
    have hcol0 : ∀ (r : ℕ) (hr : r < L),
        ((w (⟨r, hr⟩, ⟨0, by omega⟩)).val < d₁) ↔ ((w (⟨0, by omega⟩, ⟨0, by omega⟩)).val < d₁) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hs := hstepV ⟨r, by omega⟩ ⟨0, by omega⟩
        have heq : (⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r + 1, hr⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hr)
        rw [heq] at hs
        exact hs.trans (ih (by omega))
    have hsame : ∀ p : Fin L × Fin L,
        ((w p).val < d₁) ↔ ((w (⟨0, by omega⟩, ⟨0, by omega⟩)).val < d₁) :=
      fun ⟨r, c⟩ => (hrow r c.val c.isLt).trans (hcol0 r.val r.isLt)
    by_cases h0 : (w (⟨0, by omega⟩, ⟨0, by omega⟩)).val < d₁
    · left
      have hall : ∀ p, (w p).val < d₁ := fun p => (hsame p).mpr h0
      refine ⟨fun p => ⟨(w p).val, hall p⟩, fun r c => ?_, fun r c => ?_⟩
      · have h := hH r c
        simp only [sumDiagAdj, hall (r, c), hall (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩),
          ↓reduceDIte] at h
        exact h
      · have h := hV r c
        simp only [sumDiagAdj, hall (r, c), hall (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c),
          ↓reduceDIte] at h
        exact h
    · right
      have hall : ∀ p, ¬ (w p).val < d₁ := fun p hp => h0 ((hsame p).mp hp)
      refine ⟨fun p => ⟨(w p).val - d₁, by have := (w p).isLt; have := hall p; omega⟩,
        fun r c => ?_, fun r c => ?_⟩
      · have h := hH r c
        simp only [sumDiagAdj, hall (r, c), hall (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩),
          ↓reduceDIte] at h
        exact h
      · have h := hV r c
        simp only [sumDiagAdj, hall (r, c), hall (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c),
          ↓reduceDIte] at h
        exact h
  · rintro (⟨w, hH, hV⟩ | ⟨w, hH, hV⟩)
    · refine ⟨fun p => ⟨(w p).val, by have := (w p).isLt; omega⟩, fun r c => ?_, fun r c => ?_⟩
      · simp only [sumDiagAdj, (w _).isLt, ↓reduceDIte, Fin.eta]; exact hH r c
      · simp only [sumDiagAdj, (w _).isLt, ↓reduceDIte, Fin.eta]; exact hV r c
    · refine ⟨fun p => ⟨d₁ + (w p).val, by have := (w p).isLt; omega⟩, fun r c => ?_, fun r c => ?_⟩
      · have h1 : ¬ d₁ + (w (r, c)).val < d₁ := by omega
        have h2 : ¬ d₁ + (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)).val < d₁ := by omega
        simp only [sumDiagAdj, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        exact hH r c
      · have h1 : ¬ d₁ + (w (r, c)).val < d₁ := by omega
        have h2 : ¬ d₁ + (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)).val < d₁ := by omega
        simp only [sumDiagAdj, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        exact hV r c

/-! #### Extra Binary Arithmetic Helpers -/

lemma natBit_zero (t : ℕ) : natBit 0 t = false := by
  simp [natBit]

lemma bitsToNat_eq_zero_iff {n : ℕ} (b : Fin n → Bool) :
    bitsToNat b = 0 ↔ ∀ t : Fin n, b t = false := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ]
    constructor
    · intro h0 t
      have hb0 : b 0 = false := by
        cases h : b 0
        · rfl
        · simp [h, bitVal] at h0
      have htail : bitsToNat (fun u : Fin n => b u.succ) = 0 := by
        simp [hb0, bitVal] at h0; omega
      have hall := (ih _).mp htail
      exact Fin.cases hb0 (fun u => hall u) t
    · intro hall
      have hb0 : b 0 = false := hall 0
      have htail : bitsToNat (fun u : Fin n => b u.succ) = 0 := (ih _).mpr fun u => hall u.succ
      rw [hb0, htail]; simp [bitVal]

lemma bitsToNat_eq_iff {n : ℕ} (a b : Fin n → Bool) :
    bitsToNat a = bitsToNat b ↔ ∀ t : Fin n, a t = b t := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ a, bitsToNat_succ b]
    constructor
    · intro heq t
      have h0 : a 0 = b 0 := by
        cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb, bitVal] at heq ⊢ <;> omega
      have htail : bitsToNat (fun u : Fin n => a u.succ) = bitsToNat (fun u : Fin n => b u.succ) := by
        rw [h0] at heq; omega
      have hall := (ih _ _).mp htail
      exact Fin.cases h0 (fun u => hall u) t
    · intro hall
      have h0 : a 0 = b 0 := hall 0
      have htail := (ih (fun u : Fin n => a u.succ) (fun u : Fin n => b u.succ)).mpr fun u => hall u.succ
      rw [h0, htail]

private lemma mod_pow_succ_split (x s : ℕ) :
    x % 2 ^ (s + 1) = x % 2 ^ s + 2 ^ s * ((x / 2 ^ s) % 2) := by
  have hpow : 0 < 2 ^ s := Nat.pow_pos (by omega)
  let q := x / 2 ^ s
  let r := x % 2 ^ s
  have hr : r < 2 ^ s := Nat.mod_lt x hpow
  have hdm1 : 2 ^ s * q + r = x := Nat.div_add_mod x (2 ^ s)
  have hdm2 : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
  have hq2 : q % 2 < 2 := Nat.mod_lt q (by omega)
  have hx : x = (r + 2 ^ s * (q % 2)) + 2 ^ (s + 1) * (q / 2) := by
    calc x = 2 ^ s * q + r := hdm1.symm
      _ = 2 ^ s * (2 * (q / 2) + q % 2) + r := by rw [hdm2]
      _ = (r + 2 ^ s * (q % 2)) + (2 ^ s * 2) * (q / 2) := by ring
      _ = (r + 2 ^ s * (q % 2)) + 2 ^ (s + 1) * (q / 2) := by rw [pow_succ]
  have hlt : r + 2 ^ s * (q % 2) < 2 ^ (s + 1) := by
    rw [pow_succ']
    have : 2 ^ s * (q % 2) ≤ 2 ^ s := by
      have : q % 2 ≤ 1 := by omega
      calc 2 ^ s * (q % 2) ≤ 2 ^ s * 1 := Nat.mul_le_mul_left _ this
        _ = 2 ^ s := mul_one _
    omega
  conv_lhs => rw [hx]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Prefix equality predicate: bits `0..t` of `x` and `m'` match. -/
def eqPrefix (x m' t : ℕ) : Bool :=
  decide (x % 2 ^ (t + 1) = m' % 2 ^ (t + 1))

lemma eqPrefix_zero (x m' : ℕ) : eqPrefix x m' 0 = decide (natBit x 0 = natBit m' 0) := by
  unfold eqPrefix natBit
  simp only [zero_add, pow_one, pow_zero, Nat.div_one]
  have hx : x % 2 < 2 := Nat.mod_lt x (by omega)
  have hm : m' % 2 < 2 := Nat.mod_lt m' (by omega)
  by_cases h1 : x % 2 = 1 <;> by_cases h2 : m' % 2 = 1 <;> simp [h1, h2] <;> omega

lemma eqPrefix_succ (x m' t : ℕ) :
    eqPrefix x m' (t + 1) = (eqPrefix x m' t && decide (natBit x (t + 1) = natBit m' (t + 1))) := by
  unfold eqPrefix natBit
  have hsx := mod_pow_succ_split x (t + 1)
  have hsm := mod_pow_succ_split m' (t + 1)
  have hpow : 0 < 2 ^ (t + 1) := Nat.pow_pos (by omega)
  have hrx : x % 2 ^ (t + 1) < 2 ^ (t + 1) := Nat.mod_lt x hpow
  have hrm : m' % 2 ^ (t + 1) < 2 ^ (t + 1) := Nat.mod_lt m' hpow
  have hbx : (x / 2 ^ (t + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hbm : (m' / 2 ^ (t + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [hsx, hsm]
  by_cases h1 : (x / 2 ^ (t + 1)) % 2 = 1 <;> by_cases h2 : (m' / 2 ^ (t + 1)) % 2 = 1
  · rw [h1, h2, mul_one]
    by_cases he : x % 2 ^ (t + 1) = m' % 2 ^ (t + 1)
    · simp [he]
    · simp [he]
  · have h2' : (m' / 2 ^ (t + 1)) % 2 = 0 := by omega
    rw [h1, h2', mul_one, mul_zero, add_zero]
    have hne : x % 2 ^ (t + 1) + 2 ^ (t + 1) ≠ m' % 2 ^ (t + 1) := by omega
    simp [hne]
  · have h1' : (x / 2 ^ (t + 1)) % 2 = 0 := by omega
    rw [h1', h2, mul_zero, add_zero, mul_one]
    have hne : x % 2 ^ (t + 1) ≠ m' % 2 ^ (t + 1) + 2 ^ (t + 1) := by omega
    simp [hne]
  · have h1' : (x / 2 ^ (t + 1)) % 2 = 0 := by omega
    have h2' : (m' / 2 ^ (t + 1)) % 2 = 0 := by omega
    rw [h1', h2', mul_zero, add_zero]
    by_cases he : x % 2 ^ (t + 1) = m' % 2 ^ (t + 1)
    · simp [he]
    · simp [he]

lemma eqPrefix_top (x m' P : ℕ) (hP : 1 ≤ P) (hx : x < 2 ^ P) (hm : m' < 2 ^ P) :
    eqPrefix x m' (P - 1) = decide (x = m') := by
  unfold eqPrefix
  have heq : P - 1 + 1 = P := by omega
  rw [heq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm]

/-- Prefix non-zero predicate: some bit `≤ t` of `m'` is `true`. -/
def nzPrefix (m' t : ℕ) : Bool :=
  decide (m' % 2 ^ (t + 1) ≠ 0)

lemma nzPrefix_zero (m' : ℕ) : nzPrefix m' 0 = natBit m' 0 := by
  unfold nzPrefix natBit
  simp only [zero_add, pow_one, pow_zero, Nat.div_one]
  have hm : m' % 2 < 2 := Nat.mod_lt m' (by omega)
  by_cases h : m' % 2 = 1
  · simp [h]
  · have h0 : m' % 2 = 0 := by omega
    simp [h0]

lemma nzPrefix_succ (m' t : ℕ) :
    nzPrefix m' (t + 1) = (nzPrefix m' t || natBit m' (t + 1)) := by
  unfold nzPrefix natBit
  rw [mod_pow_succ_split m' (t + 1)]
  have hpow : 0 < 2 ^ (t + 1) := Nat.pow_pos (by omega)
  have hbm : (m' / 2 ^ (t + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : (m' / 2 ^ (t + 1)) % 2 = 1
  · rw [h, mul_one]
    simp
  · have h' : (m' / 2 ^ (t + 1)) % 2 = 0 := by omega
    rw [h', mul_zero, add_zero]
    simp

lemma nzPrefix_top (m' P : ℕ) (hP : 1 ≤ P) (hm : m' < 2 ^ P) (hpos : 1 ≤ m') :
    nzPrefix m' (P - 1) = true := by
  unfold nzPrefix
  have heq : P - 1 + 1 = P := by omega
  rw [heq, Nat.mod_eq_of_lt hm]
  exact decide_eq_true (by omega)


/-! ### Part 1: Flexible Torus Horizontal Rulers (`TorusHRuler`) & Exponential Lift -/

/-- A flexible 2D periodic horizontal ruler on `d` states with exact block length `P ≥ 2`:
    - Admits a valid periodic tiling of the `L × L` torus for **every** `L ≥ P` (with no
      divisibility condition on `L`, via complete blocks of length `P` and optional filler blocks);
    - On **every** valid `L × L` torus (`L ≥ 2`), enforces `P ≤ L` and a complete unbroken
      `P`-column block with vertically constant `isComplete` and `isEnd` markers. -/
structure TorusHRuler where
  d : ℕ
  P : ℕ
  hP : 2 ≤ P
  adjH : Fin d → Fin d → Bool
  adjV : Fin d → Fin d → Bool
  isComplete : Fin d → Bool
  isEnd : Fin d → Bool
  adjV_complete : ∀ a b, adjV a b = true → isComplete b = isComplete a
  adjV_end : ∀ a b, adjV a b = true → isEnd b = isEnd a
  tile : ∀ (L : ℕ), P ≤ L → Fin L → Fin L → Fin d
  colBitPos : ∀ (L : ℕ), P ≤ L → Fin L → Fin P
  tile_adjH : ∀ L hL (r c : Fin L),
    adjH (tile L hL r c) (tile L hL r ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true
  tile_adjV : ∀ L hL (r c : Fin L),
    adjV (tile L hL r c) (tile L hL ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ c) = true
  tile_end_complete : ∀ L hL (r c : Fin L),
    isEnd (tile L hL r c) = true →
    isComplete (tile L hL r ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true →
    (colBitPos L hL ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩).val = 0
  tile_step_bitPos : ∀ L hL (r c : Fin L),
    isComplete (tile L hL r c) = true → isEnd (tile L hL r c) = false →
    isComplete (tile L hL r ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true ∧
    (colBitPos L hL ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩).val = (colBitPos L hL c).val + 1
  tile_complete_end_iff : ∀ L hL (r c : Fin L),
    isComplete (tile L hL r c) = true →
    (isEnd (tile L hL r c) = true ↔ (colBitPos L hL c).val = P - 1)
  rigid : ∀ (L : ℕ) (_hL : 2 ≤ L) (w : Fin L × Fin L → Fin d),
    (∀ r c : Fin L, adjH (w (r, c)) (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) = true) →
    (∀ r c : Fin L, adjV (w (r, c)) (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)) = true) →
    P ≤ L ∧ ∃ c₀ : Fin L,
      (∀ r : Fin L, isEnd (w (r, ⟨(c₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩)) = true) ∧
      (∀ (r : Fin L) (t : Fin P),
        isComplete (w (r, ⟨(c₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)) = true ∧
        isEnd (w (r, ⟨(c₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)) = decide (t.val = P - 1))

/-- Base 3-state flexible torus horizontal ruler (`P = 2`):
    `0 → 1`, `1 → 0 | 2`, `2 → 0`, vertically constant. -/
def baseTorusHRuler : TorusHRuler where
  d := 3
  P := 2
  hP := le_rfl
  adjH := fun a b =>
    if a.val = 0 then decide (b.val = 1)
    else if a.val = 1 then decide (b.val = 0 ∨ b.val = 2)
    else decide (b.val = 0)
  adjV := fun a b => decide (b = a)
  isComplete := fun a => decide (a.val ≠ 2)
  isEnd := fun a => decide (a.val = 1 ∨ a.val = 2)
  adjV_complete := by intro a b h; simp only [decide_eq_true_eq] at h; subst h; rfl
  adjV_end := by intro a b h; simp only [decide_eq_true_eq] at h; subst h; rfl
  tile := fun L _ _ c =>
    if L % 2 = 0 then ⟨c.val % 2, by omega⟩
    else if c.val + 1 = L then ⟨2, by omega⟩
    else ⟨c.val % 2, by omega⟩
  colBitPos := fun _ _ c => ⟨c.val % 2, Nat.mod_lt _ (by omega)⟩
  tile_adjH := by
    intro L hL r c
    have hc := c.isLt
    by_cases heven : L % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hnext : (c.val + 1) % L % 2 = (c.val % 2 + 1) % 2 := by
        by_cases hlt : c.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq : c.val + 1 = L := by omega
          rw [heq, Nat.mod_self]; omega
      by_cases h0 : c.val % 2 = 0
      · simp [h0, hnext]
      · have h1 : c.val % 2 = 1 := by omega
        simp [h1, hnext]
    · simp only [heven, ↓reduceIte]
      by_cases hlast : c.val + 1 = L
      · have hwrap : (c.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        have hne : (0 : ℕ) + 1 ≠ L := by omega
        simp [hlast, hne]
      · have hlt : c.val + 1 < L := by omega
        have hnext : (c.val + 1) % L = c.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hlast, ↓reduceIte, hnext]
        by_cases hlast2 : c.val + 1 + 1 = L
        · have h1 : c.val % 2 = 1 := by omega
          simp [hlast2, h1]
        · simp only [hlast2, ↓reduceIte]
          by_cases h0 : c.val % 2 = 0
          · have h1' : (c.val + 1) % 2 = 1 := by omega
            simp [h0, h1']
          · have h1 : c.val % 2 = 1 := by omega
            have h0' : (c.val + 1) % 2 = 0 := by omega
            simp [h1, h0']
  tile_adjV := by intro L hL r c; simp
  tile_end_complete := by
    intro L hL r c hend hcomp
    have hc := c.isLt
    dsimp only
    by_cases heven : L % 2 = 0
    · simp only [heven, ↓reduceIte, decide_eq_true_eq] at hend hcomp
      have h1 : c.val % 2 = 1 := by omega
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : c.val + 1 = L := by omega
        rw [heq, Nat.mod_self]
    · simp only [heven, ↓reduceIte] at hend hcomp
      by_cases hlast : c.val + 1 = L
      · rw [hlast, Nat.mod_self]
      · have hlt : c.val + 1 < L := by omega
        have hnext : (c.val + 1) % L = c.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hlast, ↓reduceIte, decide_eq_true_eq] at hend
        simp only [hnext] at hcomp ⊢
        by_cases hlast2 : c.val + 1 + 1 = L
        · simp [hlast2] at hcomp
        · omega
  tile_step_bitPos := by
    intro L hL r c hcomp hnotend
    have hc := c.isLt
    by_cases heven : L % 2 = 0
    · simp only [heven, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at hcomp hnotend ⊢
      have h0 : c.val % 2 = 0 := by omega
      have hlt : c.val + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hlt]
      refine ⟨by omega, by omega⟩
    · simp only [heven, ↓reduceIte] at hcomp hnotend ⊢
      by_cases hlast : c.val + 1 = L
      · simp [hlast] at hcomp
      · simp only [hlast, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at hcomp hnotend
        have h0 : c.val % 2 = 0 := by omega
        have hlt : c.val + 1 < L := by omega
        have hnext : (c.val + 1) % L = c.val + 1 := Nat.mod_eq_of_lt hlt
        have hne2 : c.val + 1 + 1 ≠ L := by omega
        simp only [hnext, hne2, ↓reduceIte, decide_eq_true_eq]
        refine ⟨by omega, by omega⟩
  tile_complete_end_iff := by
    intro L hL r c hcomp
    by_cases heven : L % 2 = 0
    · simp only [heven, ↓reduceIte, decide_eq_true_eq] at hcomp ⊢; omega
    · simp only [heven, ↓reduceIte] at hcomp ⊢
      by_cases hlast : c.val + 1 = L
      · simp [hlast] at hcomp
      · simp only [hlast, ↓reduceIte, decide_eq_true_eq] at hcomp ⊢; omega
  rigid := by
    intro L hL w hH hV
    have hvert : ∀ (r c : Fin L), w (r, c) = w (⟨0, by omega⟩, c) := by
      intro r c
      have haux : ∀ (m : ℕ) (hm : m < L), w (⟨m, hm⟩, c) = w (⟨0, by omega⟩, c) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hv := hV ⟨m, by omega⟩ c
          simp only [decide_eq_true_eq] at hv
          have heq : (⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨m + 1, hm⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hm)
          rw [heq] at hv
          rw [hv, ih (by omega)]
      exact haux r.val r.isLt
    -- Find a column `c₀` with state `0` (and predecessor state `1` or `2`).
    have hex0 : ∃ c₀ : Fin L, (w (⟨0, by omega⟩, c₀)).val = 0 := by
      let r0 : Fin L := ⟨0, by omega⟩
      let c_init : Fin L := ⟨0, by omega⟩
      have hlt3 : (w (r0, c_init)).val < 3 := (w _).isLt
      by_cases h0 : (w (r0, c_init)).val = 0
      · exact ⟨c_init, h0⟩
      · have h1 := hH r0 c_init
        let c1 : Fin L := ⟨(c_init.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        by_cases ha1 : (w (r0, c_init)).val = 1
        · have h1' : (w (r0, c1)).val = 0 ∨ (w (r0, c1)).val = 2 := by
            simpa [ha1] using h1
          rcases h1' with hc0 | hc2
          · exact ⟨c1, hc0⟩
          · have h2 := hH r0 c1
            have hne0 : (w (r0, c1)).val ≠ 0 := by omega
            have hne1 : (w (r0, c1)).val ≠ 1 := by omega
            simp only [hne0, hne1, ↓reduceIte, decide_eq_true_eq] at h2
            exact ⟨⟨(c1.val + 1) % L, Nat.mod_lt _ (by omega)⟩, h2⟩
        · simp only [h0, ha1, ↓reduceIte, decide_eq_true_eq] at h1
          exact ⟨c1, h1⟩
    obtain ⟨c₀, hc₀⟩ := hex0
    refine ⟨hL, c₀, ?_, ?_⟩
    · intro r
      rw [hvert r]
      set cPrev : Fin L := ⟨(c₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      have hstep := hH ⟨0, by omega⟩ cPrev
      have hwrap : (⟨(cPrev.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₀ :=
        Fin.ext (by dsimp [cPrev]; exact mod_prev_succ (by omega) c₀.val c₀.isLt)
      rw [hwrap, hc₀] at hstep
      have hlt3 := (w (⟨0, by omega⟩, cPrev)).isLt
      by_cases h0 : (w (⟨0, by omega⟩, cPrev)).val = 0
      · simp [h0] at hstep
      · by_cases h1 : (w (⟨0, by omega⟩, cPrev)).val = 1
        · simp [h1]
        · have h2 : (w (⟨0, by omega⟩, cPrev)).val = 2 := by omega
          simp [h2]
    · intro r t
      rw [hvert r]
      have ht := t.isLt
      by_cases ht0 : t.val = 0
      · have heq : (⟨(c₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₀ :=
          Fin.ext (by dsimp; rw [ht0, add_zero, Nat.mod_eq_of_lt c₀.isLt])
        rw [heq, hc₀, ht0]
        simp
      · have ht1 : t.val = 1 := by omega
        have hstep := hH ⟨0, by omega⟩ c₀
        simp only [hc₀, ↓reduceIte, decide_eq_true_eq] at hstep
        have heq : (⟨(c₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(c₀.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [ht1])
        rw [heq, hstep, ht1]
        simp

/-! #### Inductive Torus Ruler Lift (`(d, P) ↦ (16 * d, 2 ^ P)`) -/

def trLiftEnc (d : ℕ) (s : Fin d) (hb hc comp rst : Bool) : Fin (16 * d) :=
  ⟨(((s.val * 2 + bitVal hb) * 2 + bitVal hc) * 2 + bitVal comp) * 2 + bitVal rst, by
    have := s.isLt
    cases hb <;> cases hc <;> cases comp <;> cases rst <;> simp [bitVal] <;> omega⟩

def trLiftState {d : ℕ} (x : Fin (16 * d)) : Fin d :=
  ⟨x.val / 16, by have := x.isLt; omega⟩

def trLiftBit {d : ℕ} (x : Fin (16 * d)) : Bool := decide ((x.val / 8) % 2 = 1)
def trLiftCar {d : ℕ} (x : Fin (16 * d)) : Bool := decide ((x.val / 4) % 2 = 1)
def trLiftComp {d : ℕ} (x : Fin (16 * d)) : Bool := decide ((x.val / 2) % 2 = 1)
def trLiftRst {d : ℕ} (x : Fin (16 * d)) : Bool := decide (x.val % 2 = 1)

lemma trLiftState_enc {d : ℕ} (s : Fin d) (hb hc comp rst : Bool) :
    trLiftState (trLiftEnc d s hb hc comp rst) = s := by
  ext; simp only [trLiftState, trLiftEnc]
  cases hb <;> cases hc <;> cases comp <;> cases rst <;> simp [bitVal] <;> omega

lemma trLiftBit_enc {d : ℕ} (s : Fin d) (hb hc comp rst : Bool) :
    trLiftBit (trLiftEnc d s hb hc comp rst) = hb := by
  simp only [trLiftBit, trLiftEnc]
  cases hb <;> cases hc <;> cases comp <;> cases rst <;> simp [bitVal] <;> omega

lemma trLiftCar_enc {d : ℕ} (s : Fin d) (hb hc comp rst : Bool) :
    trLiftCar (trLiftEnc d s hb hc comp rst) = hc := by
  simp only [trLiftCar, trLiftEnc]
  cases hb <;> cases hc <;> cases comp <;> cases rst <;> simp [bitVal] <;> omega

lemma trLiftComp_enc {d : ℕ} (s : Fin d) (hb hc comp rst : Bool) :
    trLiftComp (trLiftEnc d s hb hc comp rst) = comp := by
  simp only [trLiftComp, trLiftEnc]
  cases hb <;> cases hc <;> cases comp <;> cases rst <;> simp [bitVal] <;> omega

lemma trLiftRst_enc {d : ℕ} (s : Fin d) (hb hc comp rst : Bool) :
    trLiftRst (trLiftEnc d s hb hc comp rst) = rst := by
  simp only [trLiftRst, trLiftEnc]
  cases hb <;> cases hc <;> cases comp <;> cases rst <;> simp [bitVal]

def trLiftValid (R : TorusHRuler) (x : Fin (16 * R.d)) : Bool :=
  if R.isComplete (trLiftState x) && R.isEnd (trLiftState x) then
    if trLiftComp x then
      decide (trLiftRst x = (trLiftBit x && trLiftCar x))
    else
      !(trLiftBit x && trLiftCar x && !(trLiftRst x))
  else true

def trLiftAdjH (R : TorusHRuler) (x₁ x₂ : Fin (16 * R.d)) : Bool :=
  trLiftValid R x₁ && trLiftValid R x₂ &&
  R.adjV (trLiftState x₁) (trLiftState x₂) &&
  (if !(trLiftRst x₁) then decide (trLiftComp x₂ = trLiftComp x₁)
   else if !(trLiftComp x₁) then trLiftComp x₂ else true) &&
  (if R.isComplete (trLiftState x₁) then
    if trLiftRst x₁ then !(trLiftBit x₂)
    else decide (trLiftBit x₂ = xor (trLiftBit x₁) (trLiftCar x₁))
   else true)

def trLiftAdjV (R : TorusHRuler) (x₁ x₂ : Fin (16 * R.d)) : Bool :=
  trLiftValid R x₁ && trLiftValid R x₂ &&
  R.adjH (trLiftState x₁) (trLiftState x₂) &&
  decide (trLiftComp x₂ = trLiftComp x₁) &&
  decide (trLiftRst x₂ = trLiftRst x₁) &&
  (if R.isEnd (trLiftState x₁) && R.isComplete (trLiftState x₂) then trLiftCar x₂ else true) &&
  (if R.isComplete (trLiftState x₁) && !(R.isEnd (trLiftState x₁)) then
    decide (trLiftCar x₂ = (trLiftBit x₁ && trLiftCar x₁)) else true)

def trLiftColH (P' L c : ℕ) : ℕ :=
  let full := (L / P') * P'
  if c < full then c % P' else c - full

def trLiftColComp (P' L c : ℕ) : Bool :=
  decide (c < (L / P') * P')

def trLiftColRst (P' L c : ℕ) : Bool :=
  let full := (L / P') * P'
  if c < full then decide (c % P' = P' - 1) else decide (c + 1 = L)

private lemma trLiftColH_lt {P' L c : ℕ} (hP' : 1 ≤ P') (hc : c < L) :
    trLiftColH P' L c < P' := by
  unfold trLiftColH; dsimp only
  split_ifs with h
  · exact Nat.mod_lt c (by omega)
  · have hdm : P' * (L / P') + L % P' = L := Nat.div_add_mod L P'
    have hcomm : (L / P') * P' = P' * (L / P') := Nat.mul_comm _ _
    have hmod : L % P' < P' := Nat.mod_lt L (by omega)
    omega

private lemma trLift_full_ge {P' L : ℕ} (hP' : 1 ≤ P') (hL : P' ≤ L) :
    P' ≤ (L / P') * P' ∧ (L / P') * P' ≤ L := by
  have hq : 1 ≤ L / P' := by
    calc 1 = P' / P' := (Nat.div_self (by omega)).symm
      _ ≤ L / P' := Nat.div_le_div_right hL
  have hge : P' ≤ (L / P') * P' := by
    calc P' = 1 * P' := (one_mul P').symm
      _ ≤ (L / P') * P' := Nat.mul_le_mul_right P' hq
  have hle : (L / P') * P' ≤ L := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le L P'
  exact ⟨hge, hle⟩

def trLiftTile (R : TorusHRuler) (L : ℕ) (hL : 2 ^ R.P ≤ L) (r c : Fin L) :
    Fin (16 * R.d) :=
  have hPR : R.P ≤ L := by
    have hlt : R.P < 2 ^ R.P := Nat.lt_two_pow_self
    omega
  let s := R.tile L hPR c r
  let hVal := trLiftColH (2 ^ R.P) L c.val
  let comp := trLiftColComp (2 ^ R.P) L c.val
  let rst := trLiftColRst (2 ^ R.P) L c.val
  if R.isComplete s then
    let bp := (R.colBitPos L hPR r).val
    trLiftEnc R.d s (natBit hVal bp) (natCarry hVal bp) comp rst
  else
    trLiftEnc R.d s false false comp rst

private lemma trLiftValid_tile (R : TorusHRuler) (L : ℕ) (hL : 2 ^ R.P ≤ L) (r c : Fin L) :
    trLiftValid R (trLiftTile R L hL r c) = true := by
  have hP := R.hP
  have hc := c.isLt
  have hPR : R.P ≤ L := lt_of_lt_of_le Nat.lt_two_pow_self hL |> le_of_lt
  have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
  unfold trLiftTile
  by_cases hcomp : R.isComplete (R.tile L hPR c r) = true
  · simp only [hcomp, ↓reduceIte, trLiftValid, trLiftState_enc, trLiftBit_enc, trLiftCar_enc,
      trLiftComp_enc, trLiftRst_enc, Bool.true_and]
    by_cases hend : R.isEnd (R.tile L hPR c r) = true
    · simp only [hend, ↓reduceIte]
      have hbp : (R.colBitPos L hPR r).val = R.P - 1 :=
        (R.tile_complete_end_iff L hPR c r hcomp).mp hend
      have hHlt : trLiftColH (2 ^ R.P) L c.val < 2 ^ R.P := trLiftColH_lt hpow c.isLt
      rw [hbp, natBit_and_natCarry_top _ R.P (by omega) hHlt]
      unfold trLiftColComp trLiftColRst trLiftColH
      by_cases hfull : c.val < (L / 2 ^ R.P) * 2 ^ R.P
      · simp [hfull]
      · simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hdm : 2 ^ R.P * (L / 2 ^ R.P) + L % 2 ^ R.P = L := Nat.div_add_mod L (2 ^ R.P)
        have hcomm : (L / 2 ^ R.P) * 2 ^ R.P = 2 ^ R.P * (L / 2 ^ R.P) := Nat.mul_comm _ _
        have hmod : L % 2 ^ R.P < 2 ^ R.P := Nat.mod_lt L (by omega)
        have hne : c.val - (L / 2 ^ R.P) * 2 ^ R.P ≠ 2 ^ R.P - 1 := by omega
        simp [hne]
    · simp [hend]
  · simp only [hcomp, Bool.false_eq_true, ↓reduceIte, trLiftValid, trLiftState_enc,
      Bool.false_and]

/-- **Inductive Torus Horizontal Ruler Lift (`liftTorusHRuler`)**:
    Transforms any `TorusHRuler` with `(d, P)` into one with `(16 * d, 2 ^ P)`! -/
def liftTorusHRuler (R : TorusHRuler) : TorusHRuler where
  d := 16 * R.d
  P := 2 ^ R.P
  hP := by
    calc 2 ≤ 4 := by omega
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R.P := Nat.pow_le_pow_right (by omega) R.hP
  adjH := trLiftAdjH R
  adjV := trLiftAdjV R
  isComplete := trLiftComp
  isEnd := trLiftRst
  adjV_complete := by
    intro a b h
    simp only [trLiftAdjV, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  adjV_end := by
    intro a b h
    simp only [trLiftAdjV, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  tile := trLiftTile R
  colBitPos := fun L _ c => ⟨c.val % 2 ^ R.P, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  tile_adjH := by
    intro L hL r c
    have hP := R.hP
    have hPR : R.P ≤ L := le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self hL)
    have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
    have hfull_b := trLift_full_ge hpow hL
    have hc := c.isLt
    set c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hv1 := trLiftValid_tile R L hL r c
    have hv2 := trLiftValid_tile R L hL r c'
    have hRadjV : R.adjV (R.tile L hPR c r) (R.tile L hPR c' r) = true := R.tile_adjV L hPR c r
    have hcomp_eq : R.isComplete (R.tile L hPR c' r) = R.isComplete (R.tile L hPR c r) :=
      R.adjV_complete _ _ hRadjV
    -- Helper: step properties of `trLiftColH`, `trLiftColComp`, `trLiftColRst` from `c` to `c'`.
    have hcol_step :
        (if !(trLiftColRst (2 ^ R.P) L c.val) then
          trLiftColComp (2 ^ R.P) L c'.val = trLiftColComp (2 ^ R.P) L c.val ∧
          trLiftColH (2 ^ R.P) L c'.val = trLiftColH (2 ^ R.P) L c.val + 1
        else
          (trLiftColComp (2 ^ R.P) L c.val = false → trLiftColComp (2 ^ R.P) L c'.val = true) ∧
          trLiftColH (2 ^ R.P) L c'.val = 0) := by
      set P' := 2 ^ R.P
      have hfull_ge : P' ≤ (L / P') * P' := hfull_b.1
      have hfull_le : (L / P') * P' ≤ L := hfull_b.2
      have hfull_dvd : ((L / P') * P') % P' = 0 := Nat.mul_mod_left (L / P') P'
      by_cases h1 : c.val < (L / P') * P'
      · by_cases htop : c.val % P' = P' - 1
        · have hrst : trLiftColRst P' L c.val = true := by
            simp [trLiftColRst, h1, htop]
          simp only [hrst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => by simp [trLiftColComp, h1] at h, ?_⟩
          by_cases hltL : c.val + 1 < L
          · have hc' : c'.val = c.val + 1 := Nat.mod_eq_of_lt hltL
            by_cases h2 : c.val + 1 < (L / P') * P'
            · simp only [trLiftColH, hc', h2, ↓reduceIte]
              have hdm : P' * (c.val / P') + c.val % P' = c.val := Nat.div_add_mod c.val P'
              have heq : c.val + 1 = P' * (c.val / P' + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [heq, Nat.mul_mod_right]
            · have heq : c.val + 1 = (L / P') * P' := by omega
              simp [trLiftColH, hc', heq]
          · have hc' : c'.val = 0 := by
              have : c.val + 1 = L := by omega
              dsimp [c']; rw [this, Nat.mod_self]
            have h0lt : 0 < (L / P') * P' := by omega
            simp [trLiftColH, hc', h0lt]
        · have hrst : trLiftColRst P' L c.val = false := by
            simp [trLiftColRst, h1, htop]
          simp only [hrst, Bool.not_false, ↓reduceIte]
          have hrem_lt : c.val % P' + 1 < P' := by have := Nat.mod_lt c.val (by omega : 0 < P'); omega
          have h2 : c.val + 1 < (L / P') * P' := by
            by_contra hge
            have heq : c.val + 1 = (L / P') * P' := by omega
            have hmod0 : (c.val + 1) % P' = 0 := by rw [heq]; exact hfull_dvd
            have hdm : P' * (c.val / P') + c.val % P' = c.val := Nat.div_add_mod c.val P'
            have hadd : c.val + 1 = (c.val % P' + 1) + P' * (c.val / P') := by omega
            rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt] at hmod0
            omega
          have hc' : c'.val = c.val + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨by simp [trLiftColComp, h1, hc', h2], ?_⟩
          simp only [trLiftColH, h1, hc', h2, ↓reduceIte]
          have hdm : P' * (c.val / P') + c.val % P' = c.val := Nat.div_add_mod c.val P'
          have hadd : c.val + 1 = (c.val % P' + 1) + P' * (c.val / P') := by omega
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
      · by_cases hlast : c.val + 1 = L
        · have hrst : trLiftColRst P' L c.val = true := by simp [trLiftColRst, h1, hlast]
          have hc' : c'.val = 0 := by dsimp [c']; rw [hlast, Nat.mod_self]
          have h0lt : 0 < (L / P') * P' := by omega
          simp [hrst, trLiftColComp, trLiftColH, hc', h0lt]
        · have hrst : trLiftColRst P' L c.val = false := by simp [trLiftColRst, h1, hlast]
          have hc' : c'.val = c.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : ¬ c.val + 1 < (L / P') * P' := by omega
          simp only [hrst, Bool.not_false, ↓reduceIte, trLiftColComp, trLiftColH, h1, hc', h2,
            decide_false]
          exact ⟨trivial, by omega⟩
    simp only [trLiftAdjH, hv1, hv2, Bool.true_and]
    by_cases hcomp : R.isComplete (R.tile L hPR c r) = true
    · have hcomp' : R.isComplete (R.tile L hPR c' r) = true := by rw [hcomp_eq]; exact hcomp
      simp only [trLiftTile, hcomp, hcomp', ↓reduceIte, trLiftState_enc, trLiftBit_enc,
        trLiftCar_enc, trLiftComp_enc, trLiftRst_enc, hRadjV, Bool.true_and]
      cases hrst : trLiftColRst (2 ^ R.P) L c.val with
      | false =>
        simp only [hrst, Bool.not_false, ↓reduceIte] at hcol_step
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, hcol_step.1, hcol_step.2,
          natBit_succ, decide_true, Bool.and_self]
      | true =>
        simp only [hrst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcol_step
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcol_step.2, natBit_zero,
          Bool.not_false, Bool.and_true]
        cases hcc : trLiftColComp (2 ^ R.P) L c.val with
        | false => simp [hcol_step.1 hcc]
        | true => simp
    · have hcomp' : R.isComplete (R.tile L hPR c' r) = false := by
        rw [hcomp_eq]; cases h : R.isComplete (R.tile L hPR c r) <;> simp_all
      simp only [trLiftTile, hcomp, hcomp', Bool.false_eq_true, ↓reduceIte, trLiftState_enc,
        trLiftComp_enc, trLiftRst_enc, hRadjV, Bool.true_and, Bool.and_true]
      cases hrst : trLiftColRst (2 ^ R.P) L c.val with
      | false =>
        simp only [hrst, Bool.not_false, ↓reduceIte] at hcol_step
        simp [hcol_step.1]
      | true =>
        simp only [hrst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcol_step
        cases hcc : trLiftColComp (2 ^ R.P) L c.val with
        | false => simp [hcol_step.1 hcc]
        | true => simp
  tile_adjV := by
    intro L hL r c
    have hP := R.hP
    have hPR : R.P ≤ L := le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self hL)
    set r' : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hv1 := trLiftValid_tile R L hL r c
    have hv2 := trLiftValid_tile R L hL r' c
    have hRadjH : R.adjH (R.tile L hPR c r) (R.tile L hPR c r') = true := R.tile_adjH L hPR c r
    simp only [trLiftAdjV, hv1, hv2, Bool.true_and]
    by_cases hcomp1 : R.isComplete (R.tile L hPR c r) = true
    · by_cases hcomp2 : R.isComplete (R.tile L hPR c r') = true
      · simp only [trLiftTile, hcomp1, hcomp2, ↓reduceIte, trLiftState_enc, trLiftBit_enc,
          trLiftCar_enc, trLiftComp_enc, trLiftRst_enc, hRadjH, decide_true, Bool.true_and,
          Bool.and_true]
        cases hend1 : R.isEnd (R.tile L hPR c r) with
        | true =>
          have hbp0 : (R.colBitPos L hPR r').val = 0 := R.tile_end_complete L hPR c r hend1 hcomp2
          simp [hbp0, natCarry_zero]
        | false =>
          have hstep := R.tile_step_bitPos L hPR c r hcomp1 hend1
          change _ ∧ (R.colBitPos L hPR r').val = (R.colBitPos L hPR r).val + 1 at hstep
          simp [hstep.2, natCarry_succ]
      · have hcomp2' : R.isComplete (R.tile L hPR c r') = false := by
          cases h : R.isComplete (R.tile L hPR c r') <;> simp_all
        have hend1 : R.isEnd (R.tile L hPR c r) = true := by
          cases h : R.isEnd (R.tile L hPR c r) with
          | true => rfl
          | false =>
            have hstep := R.tile_step_bitPos L hPR c r hcomp1 h
            rw [hcomp2'] at hstep; exact Bool.noConfusion hstep.1
        simp only [trLiftTile, hcomp1, hcomp2', Bool.false_eq_true, ↓reduceIte, trLiftState_enc,
          trLiftComp_enc, trLiftRst_enc, hRadjH, decide_true, Bool.true_and, Bool.and_false,
          hend1, Bool.not_true]
    · have hcomp1' : R.isComplete (R.tile L hPR c r) = false := by
        cases h : R.isComplete (R.tile L hPR c r) <;> simp_all
      by_cases hcomp2 : R.isComplete (R.tile L hPR c r') = true
      · simp only [trLiftTile, hcomp1', hcomp2, Bool.false_eq_true, ↓reduceIte, trLiftState_enc,
          trLiftCar_enc, trLiftComp_enc, trLiftRst_enc, hRadjH, decide_true, Bool.true_and,
          Bool.and_true, Bool.false_and, Bool.and_true]
        by_cases hend1 : R.isEnd (R.tile L hPR c r) = true
        · have hbp0 : (R.colBitPos L hPR r').val = 0 := R.tile_end_complete L hPR c r hend1 hcomp2
          simp [hend1, hbp0, natCarry_zero]
        · simp [hend1]
      · have hcomp2' : R.isComplete (R.tile L hPR c r') = false := by
          cases h : R.isComplete (R.tile L hPR c r') <;> simp_all
        simp [trLiftTile, hcomp1', hcomp2', trLiftState_enc, trLiftComp_enc, trLiftRst_enc, hRadjH]
  tile_end_complete := by
    intro L hL r c hend hcomp
    have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
    have hfull_b := trLift_full_ge hpow hL
    have hc := c.isLt
    have hrst : trLiftColRst (2 ^ R.P) L c.val = true := by
      unfold trLiftTile at hend; dsimp only at hend
      split_ifs at hend <;> simp only [trLiftRst_enc] at hend <;> exact hend
    have hcc : trLiftColComp (2 ^ R.P) L ((c.val + 1) % L) = true := by
      unfold trLiftTile at hcomp; dsimp only at hcomp
      split_ifs at hcomp <;> simp only [trLiftComp_enc] at hcomp <;> exact hcomp
    dsimp only
    unfold trLiftColRst at hrst
    unfold trLiftColComp at hcc
    simp only [decide_eq_true_eq] at hcc
    by_cases h1 : c.val < (L / 2 ^ R.P) * 2 ^ R.P
    · simp only [h1, ↓reduceIte, decide_eq_true_eq] at hrst
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
        have hdm : 2 ^ R.P * (c.val / 2 ^ R.P) + c.val % 2 ^ R.P = c.val := Nat.div_add_mod c.val (2 ^ R.P)
        have heq : c.val + 1 = 2 ^ R.P * (c.val / 2 ^ R.P + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [heq, Nat.mul_mod_right]
      · have heq : c.val + 1 = L := by omega
        rw [heq, Nat.mod_self]; simp
    · simp only [h1, ↓reduceIte, decide_eq_true_eq] at hrst
      rw [hrst, Nat.mod_self]; simp
  tile_step_bitPos := by
    intro L hL r c hcomp hnotend
    have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
    have hfull_b := trLift_full_ge hpow hL
    have hc := c.isLt
    have hcc : trLiftColComp (2 ^ R.P) L c.val = true := by
      unfold trLiftTile at hcomp; dsimp only at hcomp
      split_ifs at hcomp <;> simp only [trLiftComp_enc] at hcomp <;> exact hcomp
    have hrst : trLiftColRst (2 ^ R.P) L c.val = false := by
      unfold trLiftTile at hnotend; dsimp only at hnotend
      split_ifs at hnotend <;> simp only [trLiftRst_enc] at hnotend <;> exact hnotend
    unfold trLiftColComp at hcc
    simp only [decide_eq_true_eq] at hcc
    unfold trLiftColRst at hrst
    simp only [hcc, ↓reduceIte, decide_eq_false_iff_not] at hrst
    have hrem_lt : c.val % 2 ^ R.P + 1 < 2 ^ R.P := by
      have := Nat.mod_lt c.val (by omega : 0 < 2 ^ R.P); omega
    have hfull_dvd : ((L / 2 ^ R.P) * 2 ^ R.P) % 2 ^ R.P = 0 := Nat.mul_mod_left (L / 2 ^ R.P) (2 ^ R.P)
    have h2 : c.val + 1 < (L / 2 ^ R.P) * 2 ^ R.P := by
      by_contra hge
      have heq : c.val + 1 = (L / 2 ^ R.P) * 2 ^ R.P := by omega
      have hmod0 : (c.val + 1) % 2 ^ R.P = 0 := by rw [heq]; exact hfull_dvd
      have hdm : 2 ^ R.P * (c.val / 2 ^ R.P) + c.val % 2 ^ R.P = c.val := Nat.div_add_mod c.val (2 ^ R.P)
      have hadd : c.val + 1 = (c.val % 2 ^ R.P + 1) + 2 ^ R.P * (c.val / 2 ^ R.P) := by omega
      rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt] at hmod0
      omega
    have hltL : c.val + 1 < L := by omega
    have hcc' : trLiftColComp (2 ^ R.P) L ((c.val + 1) % L) = true := by
      unfold trLiftColComp; rw [Nat.mod_eq_of_lt hltL]; exact decide_eq_true h2
    refine ⟨?_, ?_⟩
    · unfold trLiftTile; dsimp only
      split_ifs <;> simp only [trLiftComp_enc] <;> exact hcc'
    · dsimp only
      rw [Nat.mod_eq_of_lt hltL]
      have hdm : 2 ^ R.P * (c.val / 2 ^ R.P) + c.val % 2 ^ R.P = c.val := Nat.div_add_mod c.val (2 ^ R.P)
      have hadd : c.val + 1 = (c.val % 2 ^ R.P + 1) + 2 ^ R.P * (c.val / 2 ^ R.P) := by omega
      rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  tile_complete_end_iff := by
    intro L hL r c hcomp
    have hcc : trLiftColComp (2 ^ R.P) L c.val = true := by
      unfold trLiftTile at hcomp; dsimp only at hcomp
      split_ifs at hcomp <;> simp only [trLiftComp_enc] at hcomp <;> exact hcomp
    have hrst_eq : trLiftRst (trLiftTile R L hL r c) = trLiftColRst (2 ^ R.P) L c.val := by
      unfold trLiftTile; dsimp only; split_ifs <;> simp only [trLiftRst_enc]
    rw [hrst_eq]
    unfold trLiftColComp at hcc; simp only [decide_eq_true_eq] at hcc
    unfold trLiftColRst; simp [hcc]
  rigid := by
    intro L hL w hH hV
    have hP := R.hP
    have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
    -- Validity holds at every cell.
    have hval : ∀ p : Fin L × Fin L, trLiftValid R (w p) = true := by
      intro ⟨r, c⟩
      have h := hH r c
      simp only [trLiftAdjH, Bool.and_eq_true] at h
      exact h.1.1.1.1
    -- `comp` and `rst` are constant vertically.
    have hcomp_v : ∀ r c : Fin L, trLiftComp (w (r, c)) = trLiftComp (w (⟨0, by omega⟩, c)) := by
      intro r c
      have haux : ∀ (m : ℕ) (hm : m < L), trLiftComp (w (⟨m, hm⟩, c)) = trLiftComp (w (⟨0, by omega⟩, c)) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hv := hV ⟨m, by omega⟩ c
          simp only [trLiftAdjV, Bool.and_eq_true, decide_eq_true_eq] at hv
          have heq : (⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨m + 1, hm⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hm)
          rw [heq] at hv
          rw [hv.1.1.1.2, ih (by omega)]
      exact haux r.val r.isLt
    have hrst_v : ∀ r c : Fin L, trLiftRst (w (r, c)) = trLiftRst (w (⟨0, by omega⟩, c)) := by
      intro r c
      have haux : ∀ (m : ℕ) (hm : m < L), trLiftRst (w (⟨m, hm⟩, c)) = trLiftRst (w (⟨0, by omega⟩, c)) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hv := hV ⟨m, by omega⟩ c
          simp only [trLiftAdjV, Bool.and_eq_true, decide_eq_true_eq] at hv
          have heq : (⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨m + 1, hm⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hm)
          rw [heq] at hv
          rw [hv.1.1.2, ih (by omega)]
      exact haux r.val r.isLt
    -- Project transposed `w` onto `R` and apply `R.rigid` to obtain an unbroken `R.P`-row band!
    let wR : Fin L × Fin L → Fin R.d := fun ⟨r, c⟩ => trLiftState (w (c, r))
    have hwRH : ∀ r c : Fin L, R.adjH (wR (r, c)) (wR (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) = true := by
      intro r c; have h := hV c r; simp only [trLiftAdjV, Bool.and_eq_true] at h; exact h.1.1.1.1.2
    have hwRV : ∀ r c : Fin L, R.adjV (wR (r, c)) (wR (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c)) = true := by
      intro r c; have h := hH c r; simp only [trLiftAdjH, Bool.and_eq_true] at h; exact h.1.1.2
    obtain ⟨hPL, r₀, hr₀_prev, hr₀_band⟩ := R.rigid L hL wR hwRH hwRV
    let rowIdx (t : Fin R.P) : Fin L := ⟨(r₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    let comp (c : Fin L) : Bool := trLiftComp (w (⟨0, by omega⟩, c))
    let rst (c : Fin L) : Bool := trLiftRst (w (⟨0, by omega⟩, c))
    -- Carry characterization inside the `R.P`-row band for every column `c`.
    have hcar_char : ∀ (c : Fin L) (t : Fin R.P),
        trLiftCar (w (rowIdx t, c)) = true ↔
          ∀ u : Fin R.P, u.val < t.val → trLiftBit (w (rowIdx u, c)) = true := by
      intro c
      have haux : ∀ (t : ℕ) (ht : t < R.P),
          trLiftCar (w (⟨(r₀.val + t) % L, Nat.mod_lt _ (by omega)⟩, c)) = true ↔
            ∀ u : Fin R.P, u.val < t → trLiftBit (w (rowIdx u, c)) = true := by
        intro t
        induction t with
        | zero =>
          intro ht
          let rPrev : Fin L := ⟨(r₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
          have hv := hV rPrev c
          simp only [trLiftAdjV, Bool.and_eq_true] at hv
          have hwrap : (⟨(rPrev.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(r₀.val + 0) % L, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp [rPrev]; rw [Nat.mod_eq_of_lt r₀.isLt]; exact mod_prev_succ (by omega) r₀.val r₀.isLt)
          have hendP : R.isEnd (trLiftState (w (rPrev, c))) = true := hr₀_prev c
          have hcomp0 : R.isComplete (trLiftState (w (⟨(r₀.val + 0) % L, Nat.mod_lt _ (by omega)⟩, c))) = true :=
            (hr₀_band c ⟨0, ht⟩).1
          have hcar0 := hv.1.2
          rw [hwrap] at hcar0
          simp only [hendP, hcomp0, and_self, ↓reduceIte] at hcar0
          rw [hcar0]; simp
        | succ t ih =>
          intro ht
          let rCur : Fin L := ⟨(r₀.val + t) % L, Nat.mod_lt _ (by omega)⟩
          have hv := hV rCur c
          simp only [trLiftAdjV, Bool.and_eq_true] at hv
          have hcomp_t : R.isComplete (trLiftState (w (rCur, c))) = true :=
            (hr₀_band c ⟨t, by omega⟩).1
          have hnotend_t : R.isEnd (trLiftState (w (rCur, c))) = false := by
            have h := (hr₀_band c ⟨t, by omega⟩).2
            simpa [show t ≠ R.P - 1 by omega] using h
          have hstep : (⟨(rCur.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(r₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp [rCur]; exact mod_add_one_step r₀.val t L)
          have hcar1 := hv.2
          rw [hstep] at hcar1
          simp only [hcomp_t, hnotend_t, Bool.not_false, and_self, ↓reduceIte,
            decide_eq_true_eq] at hcar1
          rw [hcar1, Bool.and_eq_true, ih (by omega)]
          constructor
          · rintro ⟨hbt, hall⟩ u hu
            by_cases hut : u.val = t
            · have heu : rowIdx u = rCur := Fin.ext (by dsimp [rowIdx, rCur]; rw [hut])
              rw [heu]; exact hbt
            · exact hall u (by omega)
          · intro hall
            refine ⟨hall ⟨t, by omega⟩ (by simp), fun u hu => hall u (by omega)⟩
      intro t; exact haux t.val t.isLt
    -- Column counter value `H c = bitsToNat` in the `R.P`-row band.
    let H (c : Fin L) : ℕ := bitsToNat fun t : Fin R.P => trLiftBit (w (rowIdx t, c))
    have hH_lt : ∀ c : Fin L, H c < 2 ^ R.P := fun c => bitsToNat_lt _
    -- Top-of-band check: `rst c` vs `H c = 2 ^ R.P - 1`.
    have htop_check : ∀ c : Fin L,
        (comp c = true → (rst c = true ↔ H c = 2 ^ R.P - 1)) ∧
        (H c = 2 ^ R.P - 1 → rst c = true) := by
      intro c
      let top : Fin R.P := ⟨R.P - 1, by omega⟩
      have hv := hval (rowIdx top, c)
      have hband := hr₀_band c top
      have hct : R.isComplete (trLiftState (w (rowIdx top, c))) = true := hband.1
      have het : R.isEnd (trLiftState (w (rowIdx top, c))) = true := by
        simpa [top] using hband.2
      have hiff_top : (trLiftBit (w (rowIdx top, c)) && trLiftCar (w (rowIdx top, c))) = true ↔
          H c = 2 ^ R.P - 1 := by
        rw [bitsToNat_eq_pred_iff, Bool.and_eq_true, hcar_char c top]
        constructor
        · rintro ⟨hbt, hall⟩ u
          by_cases hu : u.val = R.P - 1
          · have heu : u = top := Fin.ext hu
            rw [heu]; exact hbt
          · exact hall u (by have := u.isLt; dsimp [top]; omega)
        · intro hall; exact ⟨hall top, fun u _ => hall u⟩
      simp only [trLiftValid, hct, het, Bool.and_self, ↓reduceIte,
        hcomp_v (rowIdx top) c, hrst_v (rowIdx top) c] at hv
      change (if comp c = true then
          decide (rst c = (trLiftBit (w (rowIdx top, c)) && trLiftCar (w (rowIdx top, c))))
        else !(trLiftBit (w (rowIdx top, c)) && trLiftCar (w (rowIdx top, c)) && !(rst c))) = true at hv
      constructor
      · intro hcc
        simp only [hcc, ↓reduceIte, decide_eq_true_eq] at hv
        rw [hv]; exact hiff_top
      · intro hmax
        have hbc := hiff_top.mpr hmax
        cases hcc : comp c with
        | true => simp only [hcc, ↓reduceIte, decide_eq_true_eq] at hv; rw [hv, hbc]
        | false =>
          simp only [hcc, Bool.false_eq_true, ↓reduceIte, hbc, Bool.true_and] at hv
          cases hr : rst c <;> simp [hr] at hv ⊢
    -- Horizontal transitions of `H` and `comp`.
    have hH_false : ∀ c : Fin L, rst c = false →
        comp ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = comp c ∧
        H ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = H c + 1 := by
      intro c hrst0
      have hne_max : ¬ ∀ t : Fin R.P, trLiftBit (w (rowIdx t, c)) = true := by
        intro hall
        have hmax := (bitsToNat_eq_pred_iff _).mpr hall
        have hr1 := (htop_check c).2 hmax
        rw [hrst0] at hr1; exact Bool.noConfusion hr1
      refine ⟨?_, ?_⟩
      · have hh := hH ⟨0, by omega⟩ c
        simp only [trLiftAdjH, Bool.and_eq_true] at hh
        have hc_eq := hh.1.2
        change (if !(rst c) = true then
          decide (comp ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = comp c) else _) = true at hc_eq
        simp [hrst0] at hc_eq
        exact hc_eq
      · refine bitsToNat_succ_of_not_all_true _ _ _ (hcar_char c) (fun t => ?_) hne_max
        have hh := hH (rowIdx t) c
        simp only [trLiftAdjH, Bool.and_eq_true] at hh
        have hct : R.isComplete (trLiftState (w (rowIdx t, c))) = true := (hr₀_band c t).1
        have hrt : trLiftRst (w (rowIdx t, c)) = false := by rw [hrst_v]; exact hrst0
        have hb := hh.2
        simp only [hct, ↓reduceIte, hrt, Bool.false_eq_true, decide_eq_true_eq] at hb
        exact hb
    have hH_true : ∀ c : Fin L, rst c = true →
        (comp c = false → comp ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = true) ∧
        H ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = 0 := by
      intro c hrst1
      refine ⟨?_, ?_⟩
      · intro hcf
        have hh := hH ⟨0, by omega⟩ c
        simp only [trLiftAdjH, Bool.and_eq_true] at hh
        have hc_eq := hh.1.2
        change (if !(rst c) = true then _ else if !(comp c) = true then
          comp ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ else true) = true at hc_eq
        simp only [hrst1, hcf, Bool.false_eq_true] at hc_eq
        simpa using hc_eq
      · refine (bitsToNat_eq_zero_iff _).mpr fun t => ?_
        have hh := hH (rowIdx t) c
        simp only [trLiftAdjH, Bool.and_eq_true] at hh
        have hct : R.isComplete (trLiftState (w (rowIdx t, c))) = true := (hr₀_band c t).1
        have hrt : trLiftRst (w (rowIdx t, c)) = true := by rw [hrst_v]; exact hrst1
        have hb := hh.2
        simp only [hct, hrt, ↓reduceIte, Bool.not_eq_true'] at hb
        exact hb
    -- Claim 1: `rst` must be `true` at some column (otherwise `H` grows unboundedly!).
    have hex_rst : ∃ c₁ : Fin L, rst c₁ = true := by
      by_contra hnone
      push Not at hnone
      have hfalse : ∀ c : Fin L, rst c = false := fun c => by
        cases hr : rst c with
        | false => rfl
        | true => exact absurd hr (hnone c)
      have hgrow : ∀ n : ℕ, H ⟨n % L, Nat.mod_lt _ (by omega)⟩ = H ⟨0, by omega⟩ + n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep := (hH_false ⟨n % L, Nat.mod_lt _ (by omega)⟩ (hfalse _)).2
          have heq : (⟨(n % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(n + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
          rw [heq] at hstep
          rw [hstep, ih]; omega
      have hbig := hgrow (2 ^ R.P)
      have hlt := hH_lt ⟨2 ^ R.P % L, Nat.mod_lt _ (by omega)⟩
      omega
    -- Claim 2: There exists a starting column `c₀` with `rst (c₀ - 1) = true` and `comp c₀ = true`!
    have hex_start : ∃ c₀ : Fin L,
        rst ⟨(c₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ = true ∧ comp c₀ = true := by
      obtain ⟨c₁, hc₁⟩ := hex_rst
      let c' : Fin L := ⟨(c₁.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hprev_c' : (⟨(c'.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₁ := by
        apply Fin.ext; dsimp [c']
        by_cases hlt : c₁.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt]
          have : c₁.val + 1 + L - 1 = c₁.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c₁.isLt]
        · have heq : c₁.val + 1 = L := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      cases hcc' : comp c' with
      | true => exact ⟨c', by rw [hprev_c']; exact hc₁, hcc'⟩
      | false =>
        -- Starting at `c'`, walk forward until the first `rst = true` (must happen in `< 2^R.P` steps).
        have hex_t : ∃ t : ℕ, rst ⟨(c'.val + t) % L, Nat.mod_lt _ (by omega)⟩ = true := by
          refine ⟨(c₁.val + L - c'.val) % L, ?_⟩
          have heq : (⟨(c'.val + (c₁.val + L - c'.val) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₁ := by
            have hmod : (c'.val + (c₁.val + L - c'.val) % L) % L = c₁.val := by
              rw [Nat.add_mod c'.val, Nat.mod_mod (c₁.val + L - c'.val), ← Nat.add_mod]
              have : c'.val + (c₁.val + L - c'.val) = c₁.val + L := by have := c'.isLt; omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c₁.isLt]
            exact Fin.ext hmod
          rw [heq]; exact hc₁
        classical
        let tMin := Nat.find hex_t
        have htMin_spec : rst ⟨(c'.val + tMin) % L, Nat.mod_lt _ (by omega)⟩ = true :=
          Nat.find_spec hex_t
        have hcomp_stay : ∀ s : ℕ, s ≤ tMin →
            comp ⟨(c'.val + s) % L, Nat.mod_lt _ (by omega)⟩ = false := by
          intro s
          induction s with
          | zero =>
            intro _
            have heq : (⟨(c'.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c' :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt c'.isLt])
            rw [heq]; exact hcc'
          | succ s ih =>
            intro hs
            have hnot : rst ⟨(c'.val + s) % L, Nat.mod_lt _ (by omega)⟩ ≠ true :=
              Nat.find_min hex_t (by omega)
            have hr0 : rst ⟨(c'.val + s) % L, Nat.mod_lt _ (by omega)⟩ = false := by
              cases hr : rst ⟨(c'.val + s) % L, Nat.mod_lt _ (by omega)⟩ <;> simp_all
            have hstep := (hH_false _ hr0).1
            have heq : (⟨((c'.val + s) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(c'.val + (s + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by dsimp; exact mod_add_one_step c'.val s L)
            rw [heq] at hstep
            rw [hstep, ih (by omega)]
        let cEnd : Fin L := ⟨(c'.val + tMin) % L, Nat.mod_lt _ (by omega)⟩
        let c₀ : Fin L := ⟨(cEnd.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        have hprev_c₀ : (⟨(c₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = cEnd := by
          apply Fin.ext; dsimp [c₀]
          by_cases hlt : cEnd.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt]
            have : cEnd.val + 1 + L - 1 = cEnd.val + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt cEnd.isLt]
          · have heq : cEnd.val + 1 = L := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hcomp_c₀ : comp c₀ = true := (hH_true cEnd htMin_spec).1 (hcomp_stay tMin le_rfl)
        exact ⟨c₀, by rw [hprev_c₀]; exact htMin_spec, hcomp_c₀⟩
    obtain ⟨c₀, hc₀_prev, hc₀_comp⟩ := hex_start
    -- Claim 3: Starting at `c₀`, for every `t < 2 ^ R.P`, `H = t`, `comp = true`, `rst = (t == 2^R.P - 1)`!
    have hblk : ∀ (t : ℕ) (ht : t < 2 ^ R.P),
        H ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ = t ∧
        comp ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ = true ∧
        rst ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ = decide (t = 2 ^ R.P - 1) := by
      intro t
      induction t with
      | zero =>
        intro ht
        have heq0 : (⟨(c₀.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₀ :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt c₀.isLt])
        have hwrap : (⟨((c₀.val + L - 1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = c₀ :=
          Fin.ext (by dsimp; exact mod_prev_succ (by omega) c₀.val c₀.isLt)
        have hH0 : H c₀ = 0 := by
          have h := (hH_true ⟨(c₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ hc₀_prev).2
          rwa [hwrap] at h
        have hr0 : rst c₀ = false := by
          have hiff := (htop_check c₀).1 hc₀_comp
          cases hr : rst c₀ with
          | false => rfl
          | true =>
            have hmax := hiff.mp hr
            have hpow2 : 2 ≤ 2 ^ R.P := by
              calc 2 ≤ 4 := by omega
                _ = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ R.P := Nat.pow_le_pow_right (by omega) hP
            omega
        rw [heq0, hH0, hc₀_comp, hr0]
        have hne : (0 : ℕ) ≠ 2 ^ R.P - 1 := by
          have hpow2 : 2 ≤ 2 ^ R.P := by
            calc 2 ≤ 4 := by omega
              _ = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ R.P := Nat.pow_le_pow_right (by omega) hP
          omega
        simp [hne]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hr_prev : rst ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ = false := by
          rw [hprev.2.2]; exact decide_eq_false (by omega)
        have hstep := hH_false _ hr_prev
        have heq : (⟨((c₀.val + t) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(c₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; exact mod_add_one_step c₀.val t L)
        rw [heq] at hstep
        have hcomp1 : comp ⟨(c₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ = true := by
          rw [hstep.1, hprev.2.1]
        have hH1 : H ⟨(c₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ = t + 1 := by
          rw [hstep.2, hprev.1]
        have hiff := (htop_check ⟨(c₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩).1 hcomp1
        have hr1 : rst ⟨(c₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ = decide (t + 1 = 2 ^ R.P - 1) := by
          by_cases htop : t + 1 = 2 ^ R.P - 1
          · rw [decide_eq_true htop]; exact hiff.mpr (by omega)
          · rw [decide_eq_false htop]
            cases hr : rst ⟨(c₀.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ with
            | false => rfl
            | true => exact absurd (by have := hiff.mp hr; omega) htop
        exact ⟨hH1, hcomp1, hr1⟩
    -- Claim 4: `2 ^ R.P ≤ L` (if `L < 2 ^ R.P`, `H` at `0` and `L` coincide giving `0 = L`!).
    have hP'_le : 2 ^ R.P ≤ L := by
      by_contra hlt
      push Not at hlt
      have h0 := (hblk 0 (by omega)).1
      have hL_eq := (hblk L hlt).1
      have hmod : (c₀.val + L) % L = (c₀.val + 0) % L := by
        rw [Nat.add_mod_right, add_zero]
      have heq_fin : (⟨(c₀.val + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(c₀.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
      rw [heq_fin] at hL_eq
      omega
    refine ⟨hP'_le, c₀, fun r => ?_, fun r t => ?_⟩
    · rw [hrst_v r]; exact hc₀_prev
    · rw [hcomp_v r, hrst_v r]
      exact ⟨(hblk t.val t.isLt).2.1, (hblk t.val t.isLt).2.2⟩

/-- Iterate `liftTorusHRuler` `t` times starting from `baseTorusHRuler`. -/
def iterLiftTorusHRuler : ℕ → TorusHRuler
  | 0 => baseTorusHRuler
  | t + 1 => liftTorusHRuler (iterLiftTorusHRuler t)

lemma iterLiftTorusHRuler_d (t : ℕ) : (iterLiftTorusHRuler t).d = 3 * 16 ^ t := by
  induction t with
  | zero => simp [iterLiftTorusHRuler, baseTorusHRuler]
  | succ t ih =>
    simp only [iterLiftTorusHRuler, liftTorusHRuler, ih]
    rw [pow_succ']; ring

lemma iterLiftTorusHRuler_P (t : ℕ) : (iterLiftTorusHRuler t).P = tower (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iterLiftTorusHRuler, liftTorusHRuler, ih, tower]


/-! ### Part 2: Torus Period Counter, Disjoint Tower & Flagship 2D Periodic Tetration Theorems -/

/-- State encoding for `torusCounter R`: `Fin R.d × Bool^6 ≃ Fin (64 * R.d)`. -/
def tcEnc (d : ℕ) (s : Fin d) (mb xb xc eq rst nz : Bool) : Fin (64 * d) :=
  ⟨(((((s.val * 2 + bitVal mb) * 2 + bitVal xb) * 2 + bitVal xc) * 2 + bitVal eq) * 2 +
      bitVal rst) * 2 + bitVal nz, by
    have := s.isLt
    have h1 : bitVal mb ≤ 1 := by cases mb <;> simp [bitVal]
    have h2 : bitVal xb ≤ 1 := by cases xb <;> simp [bitVal]
    have h3 : bitVal xc ≤ 1 := by cases xc <;> simp [bitVal]
    have h4 : bitVal eq ≤ 1 := by cases eq <;> simp [bitVal]
    have h5 : bitVal rst ≤ 1 := by cases rst <;> simp [bitVal]
    have h6 : bitVal nz ≤ 1 := by cases nz <;> simp [bitVal]
    omega⟩

def tcState {d : ℕ} (x : Fin (64 * d)) : Fin d := ⟨x.val / 64, by have := x.isLt; omega⟩
def tcMBit {d : ℕ} (x : Fin (64 * d)) : Bool := decide ((x.val / 32) % 2 = 1)
def tcXBit {d : ℕ} (x : Fin (64 * d)) : Bool := decide ((x.val / 16) % 2 = 1)
def tcCar {d : ℕ} (x : Fin (64 * d)) : Bool := decide ((x.val / 8) % 2 = 1)
def tcEq {d : ℕ} (x : Fin (64 * d)) : Bool := decide ((x.val / 4) % 2 = 1)
def tcRst {d : ℕ} (x : Fin (64 * d)) : Bool := decide ((x.val / 2) % 2 = 1)
def tcNz {d : ℕ} (x : Fin (64 * d)) : Bool := decide (x.val % 2 = 1)

private lemma bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by cases b <;> simp [bitVal]
private lemma bitVal_false_eq : bitVal false = 0 := rfl
private lemma bitVal_true_eq : bitVal true = 1 := rfl

lemma tcState_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcState (tcEnc d s mb xb xc eq rst nz) = s := by
  ext; simp only [tcState, tcEnc]
  have := bitVal_le_one mb; have := bitVal_le_one xb; have := bitVal_le_one xc
  have := bitVal_le_one eq; have := bitVal_le_one rst; have := bitVal_le_one nz
  omega

lemma tcMBit_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcMBit (tcEnc d s mb xb xc eq rst nz) = mb := by
  have := bitVal_le_one xb; have := bitVal_le_one xc
  have := bitVal_le_one eq; have := bitVal_le_one rst; have := bitVal_le_one nz
  cases mb
  · unfold tcMBit tcEnc; dsimp only; rw [decide_eq_false_iff_not, bitVal_false_eq]; omega
  · unfold tcMBit tcEnc; dsimp only; rw [decide_eq_true_eq, bitVal_true_eq]; omega

lemma tcXBit_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcXBit (tcEnc d s mb xb xc eq rst nz) = xb := by
  have := bitVal_le_one mb; have := bitVal_le_one xc
  have := bitVal_le_one eq; have := bitVal_le_one rst; have := bitVal_le_one nz
  cases xb
  · unfold tcXBit tcEnc; dsimp only; rw [decide_eq_false_iff_not, bitVal_false_eq]; omega
  · unfold tcXBit tcEnc; dsimp only; rw [decide_eq_true_eq, bitVal_true_eq]; omega

lemma tcCar_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcCar (tcEnc d s mb xb xc eq rst nz) = xc := by
  have := bitVal_le_one mb; have := bitVal_le_one xb
  have := bitVal_le_one eq; have := bitVal_le_one rst; have := bitVal_le_one nz
  cases xc
  · unfold tcCar tcEnc; dsimp only; rw [decide_eq_false_iff_not, bitVal_false_eq]; omega
  · unfold tcCar tcEnc; dsimp only; rw [decide_eq_true_eq, bitVal_true_eq]; omega

lemma tcEq_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcEq (tcEnc d s mb xb xc eq rst nz) = eq := by
  have := bitVal_le_one mb; have := bitVal_le_one xb; have := bitVal_le_one xc
  have := bitVal_le_one rst; have := bitVal_le_one nz
  cases eq
  · unfold tcEq tcEnc; dsimp only; rw [decide_eq_false_iff_not, bitVal_false_eq]; omega
  · unfold tcEq tcEnc; dsimp only; rw [decide_eq_true_eq, bitVal_true_eq]; omega

lemma tcRst_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcRst (tcEnc d s mb xb xc eq rst nz) = rst := by
  have := bitVal_le_one mb; have := bitVal_le_one xb; have := bitVal_le_one xc
  have := bitVal_le_one eq; have := bitVal_le_one nz
  cases rst
  · unfold tcRst tcEnc; dsimp only; rw [decide_eq_false_iff_not, bitVal_false_eq]; omega
  · unfold tcRst tcEnc; dsimp only; rw [decide_eq_true_eq, bitVal_true_eq]; omega

lemma tcNz_enc {d : ℕ} (s : Fin d) (mb xb xc eq rst nz : Bool) :
    tcNz (tcEnc d s mb xb xc eq rst nz) = nz := by
  simp only [tcNz, tcEnc]
  cases nz <;> simp [bitVal]

def tcValid (R : TorusHRuler) (x : Fin (64 * R.d)) : Bool :=
  if R.isComplete (tcState x) && R.isEnd (tcState x) then
    tcNz x && decide (tcRst x = tcEq x) && !((!(tcRst x)) && tcXBit x && tcCar x)
  else true

def tcAdjH (R : TorusHRuler) (x₁ x₂ : Fin (64 * R.d)) : Bool :=
  tcValid R x₁ && tcValid R x₂ &&
  R.adjH (tcState x₁) (tcState x₂) &&
  (if R.isEnd (tcState x₁) && R.isComplete (tcState x₂) then
    tcCar x₂ && decide (tcEq x₂ = decide (tcXBit x₂ = tcMBit x₂)) && decide (tcNz x₂ = tcMBit x₂)
   else true) &&
  (if R.isComplete (tcState x₁) && !(R.isEnd (tcState x₁)) then
    decide (tcCar x₂ = (tcXBit x₁ && tcCar x₁)) &&
    decide (tcEq x₂ = (tcEq x₁ && decide (tcXBit x₂ = tcMBit x₂))) &&
    decide (tcNz x₂ = (tcNz x₁ || tcMBit x₂)) &&
    decide (tcRst x₂ = tcRst x₁)
   else true)

def tcAdjV (R : TorusHRuler) (x₁ x₂ : Fin (64 * R.d)) : Bool :=
  tcValid R x₁ && tcValid R x₂ &&
  R.adjV (tcState x₁) (tcState x₂) &&
  (if R.isComplete (tcState x₁) then
    decide (tcMBit x₂ = tcMBit x₁) &&
    (if tcRst x₁ then !(tcXBit x₂) else decide (tcXBit x₂ = xor (tcXBit x₁) (tcCar x₁)))
   else true)

/-- **Torus Period Counter Lower Bound**: `torusCounter R` is 2D periodic FF on `L × L` whenever
    `R.P ≤ L` and `L` has a divisor `m ∈ [2, 2 ^ R.P]`. -/
theorem isFF2DPeriodicQ_torusCounter_of_dvd (R : TorusHRuler) {L m : ℕ}
    (hL : R.P ≤ L) (hm2 : 2 ≤ m) (hmU : m ≤ 2 ^ R.P) (hdvd : m ∣ L) :
    IsFF2DPeriodicQ (diagOpQ (tcAdjH R)) (diagOpQ (tcAdjV R)) L := by
  have hP := R.hP
  have hL2 : 2 ≤ L := le_trans hP hL
  rw [isFF2DPeriodicQ_diag_iff hL2]
  let m' := m - 1
  have hm'_pos : 1 ≤ m' := by omega
  have hm'_lt : m' < 2 ^ R.P := by omega
  let w : Fin L × Fin L → Fin (64 * R.d) := fun ⟨r, c⟩ =>
    let s := R.tile L hL r c
    if R.isComplete s then
      let bp := (R.colBitPos L hL c).val
      let xr := r.val % m
      tcEnc R.d s (natBit m' bp) (natBit xr bp) (natCarry xr bp)
        (eqPrefix xr m' bp) (decide (xr = m')) (nzPrefix m' bp)
    else
      tcEnc R.d s false false false false false false
  have hval : ∀ p : Fin L × Fin L, tcValid R (w p) = true := by
    intro ⟨r, c⟩
    dsimp only [w]
    by_cases hcomp : R.isComplete (R.tile L hL r c) = true
    · simp only [hcomp, ↓reduceIte, tcValid, tcState_enc, tcXBit_enc, tcCar_enc,
        tcEq_enc, tcRst_enc, tcNz_enc, Bool.true_and]
      by_cases hend : R.isEnd (R.tile L hL r c) = true
      · simp only [hend, ↓reduceIte]
        have hbp : (R.colBitPos L hL c).val = R.P - 1 :=
          (R.tile_complete_end_iff L hL r c hcomp).mp hend
        have hxr_lt : r.val % m < 2 ^ R.P := lt_of_lt_of_le (Nat.mod_lt r.val (by omega)) hmU
        rw [hbp, nzPrefix_top m' R.P (by omega) hm'_lt hm'_pos,
          eqPrefix_top (r.val % m) m' R.P (by omega) hxr_lt hm'_lt,
          Bool.true_and, decide_eq_true rfl, Bool.true_and, Bool.and_assoc,
          natBit_and_natCarry_top (r.val % m) R.P (by omega) hxr_lt]
        have hxr_le : r.val % m ≤ m' := by
          have hrm : r.val % m < m := Nat.mod_lt r.val (by omega)
          dsimp only [m']; omega
        by_cases heq : r.val % m = m'
        · simp [heq]
        · have hne : r.val % m ≠ 2 ^ R.P - 1 := by dsimp only [m'] at hxr_le heq; omega
          simp [heq, hne]
      · simp [hend]
    · simp only [hcomp, Bool.false_eq_true, ↓reduceIte, tcValid, tcState_enc, Bool.false_and]
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · set c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hRadjH : R.adjH (R.tile L hL r c) (R.tile L hL r c') = true := R.tile_adjH L hL r c
    simp only [tcAdjH, hval (r, c), hval (r, c'), Bool.true_and]
    by_cases hcomp1 : R.isComplete (R.tile L hL r c) = true
    · by_cases hcomp2 : R.isComplete (R.tile L hL r c') = true
      · simp only [w, hcomp1, hcomp2, ↓reduceIte, tcState_enc, tcMBit_enc, tcXBit_enc, tcCar_enc,
          tcEq_enc, tcRst_enc, tcNz_enc, hRadjH, Bool.true_and]
        cases hend1 : R.isEnd (R.tile L hL r c) with
        | true =>
          have hbp0 : (R.colBitPos L hL c').val = 0 := R.tile_end_complete L hL r c hend1 hcomp2
          simp [hbp0, natCarry_zero, eqPrefix_zero, nzPrefix_zero]
        | false =>
          have hstep := R.tile_step_bitPos L hL r c hcomp1 hend1
          change _ ∧ (R.colBitPos L hL c').val = (R.colBitPos L hL c).val + 1 at hstep
          simp [hstep.2, natCarry_succ, eqPrefix_succ, nzPrefix_succ]
      · have hcomp2' : R.isComplete (R.tile L hL r c') = false := by
          cases h : R.isComplete (R.tile L hL r c') <;> simp_all
        have hend1 : R.isEnd (R.tile L hL r c) = true := by
          cases h : R.isEnd (R.tile L hL r c) with
          | true => rfl
          | false =>
            have hstep := R.tile_step_bitPos L hL r c hcomp1 h
            rw [hcomp2'] at hstep; exact Bool.noConfusion hstep.1
        simp [w, hcomp1, hcomp2', tcState_enc, hRadjH, hend1]
    · have hcomp1' : R.isComplete (R.tile L hL r c) = false := by
        cases h : R.isComplete (R.tile L hL r c) <;> simp_all
      by_cases hcomp2 : R.isComplete (R.tile L hL r c') = true
      · simp only [w, hcomp1', hcomp2, Bool.false_eq_true, ↓reduceIte, tcState_enc, tcMBit_enc,
          tcXBit_enc, tcCar_enc, tcEq_enc, tcNz_enc, hRadjH, Bool.and_true, Bool.false_and]
        by_cases hend1 : R.isEnd (R.tile L hL r c) = true
        · have hbp0 : (R.colBitPos L hL c').val = 0 := R.tile_end_complete L hL r c hend1 hcomp2
          simp [hend1, hbp0, natCarry_zero, eqPrefix_zero, nzPrefix_zero]
        · simp [hend1]
      · have hcomp2' : R.isComplete (R.tile L hL r c') = false := by
          cases h : R.isComplete (R.tile L hL r c') <;> simp_all
        simp [w, hcomp1', hcomp2', tcState_enc, hRadjH]
  · set r' : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hRadjV : R.adjV (R.tile L hL r c) (R.tile L hL r' c) = true := R.tile_adjV L hL r c
    have hcomp_eq : R.isComplete (R.tile L hL r' c) = R.isComplete (R.tile L hL r c) :=
      R.adjV_complete _ _ hRadjV
    simp only [tcAdjV, hval (r, c), hval (r', c), Bool.true_and]
    by_cases hcomp : R.isComplete (R.tile L hL r c) = true
    · have hcomp' : R.isComplete (R.tile L hL r' c) = true := by rw [hcomp_eq]; exact hcomp
      simp only [w, hcomp, hcomp', ↓reduceIte, tcState_enc, tcMBit_enc, tcXBit_enc, tcCar_enc,
        tcRst_enc, hRadjV, decide_true, Bool.true_and]
      have hr'_mod : r'.val % m = (r.val % m + 1) % m := by
        dsimp [r']
        rw [Nat.mod_mod_of_dvd _ hdvd, eq_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases htop : r.val % m = m'
      · have hzero : r'.val % m = 0 := by
          rw [hr'_mod, htop]
          have : m' + 1 = m := by dsimp only [m']; omega
          rw [this, Nat.mod_self]
        simp [htop, hzero, natBit_zero]
      · have hlt_m : r.val % m + 1 < m := by
          have hrm : r.val % m < m := Nat.mod_lt r.val (by omega)
          dsimp only [m'] at htop; omega
        have hsucc : r'.val % m = r.val % m + 1 := by
          rw [hr'_mod, Nat.mod_eq_of_lt hlt_m]
        simp [htop, hsucc, natBit_succ]
    · have hcomp' : R.isComplete (R.tile L hL r' c) = false := by
        rw [hcomp_eq]; cases h : R.isComplete (R.tile L hL r c) <;> simp_all
      simp [w, hcomp, hcomp', tcState_enc, hRadjV]

/-- **Torus Period Counter Soundness**: Any valid `L × L` periodic torus tiling of `torusCounter R`
    forces a divisor `m` of `L` with `2 ≤ m ≤ 2 ^ R.P`! -/
theorem dvd_of_isFF2DPeriodicQ_torusCounter (R : TorusHRuler) {L : ℕ} (hL : 2 ≤ L)
    (hff : IsFF2DPeriodicQ (diagOpQ (tcAdjH R)) (diagOpQ (tcAdjV R)) L) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 2 ^ R.P ∧ m ∣ L := by
  rw [isFF2DPeriodicQ_diag_iff hL] at hff
  rcases hff with ⟨w, hH, hV⟩
  have hP := R.hP
  have hval : ∀ p : Fin L × Fin L, tcValid R (w p) = true := by
    intro ⟨r, c⟩
    have h := hH r c
    simp only [tcAdjH, Bool.and_eq_true] at h
    exact h.1.1.1.1
  have hprojH : ∀ r c : Fin L,
      R.adjH (tcState (w (r, c))) (tcState (w (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩))) = true := by
    intro r c; have h := hH r c; simp only [tcAdjH, Bool.and_eq_true] at h; exact h.1.1.2
  have hprojV : ∀ r c : Fin L,
      R.adjV (tcState (w (r, c))) (tcState (w (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c))) = true := by
    intro r c; have h := hV r c; simp only [tcAdjV, Bool.and_eq_true] at h; exact h.1.2
  obtain ⟨_hPL, c₀, hc₀_prev, hc₀_band⟩ := R.rigid L hL (fun p => tcState (w p)) hprojH hprojV
  let colIdx (t : Fin R.P) : Fin L := ⟨(c₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
  -- `tcMBit` is vertically constant across all rows in the complete block `c₀..c₀+R.P-1`.
  have hmb_vert : ∀ (r : Fin L) (t : Fin R.P),
      tcMBit (w (r, colIdx t)) = tcMBit (w (⟨0, by omega⟩, colIdx t)) := by
    intro r t
    have haux : ∀ (s : ℕ) (hs : s < L),
        tcMBit (w (⟨s, hs⟩, colIdx t)) = tcMBit (w (⟨0, by omega⟩, colIdx t)) := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs
        have hv := hV ⟨s, by omega⟩ (colIdx t)
        simp only [tcAdjV, Bool.and_eq_true] at hv
        have hct : R.isComplete (tcState (w (⟨s, by omega⟩, colIdx t))) = true :=
          (hc₀_band ⟨s, by omega⟩ t).1
        have hstep := hv.2
        simp only [hct, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
        have heq : (⟨(s + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨s + 1, hs⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hs)
        rw [heq] at hstep
        rw [hstep.1, ih (by omega)]
    exact haux r.val r.isLt
  -- Horizontal wire characterizations in every row `r` inside the complete block.
  have hwires : ∀ (r : Fin L) (t : Fin R.P),
      (tcCar (w (r, colIdx t)) = true ↔
        ∀ u : Fin R.P, u.val < t.val → tcXBit (w (r, colIdx u)) = true) ∧
      (tcEq (w (r, colIdx t)) = true ↔
        ∀ u : Fin R.P, u.val ≤ t.val → tcXBit (w (r, colIdx u)) = tcMBit (w (⟨0, by omega⟩, colIdx u))) ∧
      (tcNz (w (r, colIdx t)) = true ↔
        ∃ u : Fin R.P, u.val ≤ t.val ∧ tcMBit (w (⟨0, by omega⟩, colIdx u)) = true) ∧
      tcRst (w (r, colIdx t)) = tcRst (w (r, colIdx ⟨0, by omega⟩)) := by
    intro r
    have haux : ∀ (t : ℕ) (ht : t < R.P),
        (tcCar (w (r, ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩)) = true ↔
          ∀ u : Fin R.P, u.val < t → tcXBit (w (r, colIdx u)) = true) ∧
        (tcEq (w (r, ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩)) = true ↔
          ∀ u : Fin R.P, u.val ≤ t → tcXBit (w (r, colIdx u)) = tcMBit (w (⟨0, by omega⟩, colIdx u))) ∧
        (tcNz (w (r, ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩)) = true ↔
          ∃ u : Fin R.P, u.val ≤ t ∧ tcMBit (w (⟨0, by omega⟩, colIdx u)) = true) ∧
        tcRst (w (r, ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩)) =
          tcRst (w (r, colIdx ⟨0, by omega⟩)) := by
      intro t
      induction t with
      | zero =>
        intro ht
        let cPrev : Fin L := ⟨(c₀.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
        have hh := hH r cPrev
        simp only [tcAdjH, Bool.and_eq_true] at hh
        have hwrap : (⟨(cPrev.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            colIdx ⟨0, ht⟩ :=
          Fin.ext (by dsimp [cPrev, colIdx]; rw [Nat.mod_eq_of_lt c₀.isLt]; exact mod_prev_succ (by omega) c₀.val c₀.isLt)
        have hendP : R.isEnd (tcState (w (r, cPrev))) = true := hc₀_prev r
        have hcomp0 : R.isComplete (tcState (w (r, colIdx ⟨0, ht⟩))) = true := (hc₀_band r ⟨0, ht⟩).1
        have hinit := hh.1.2
        rw [hwrap] at hinit
        simp only [hendP, hcomp0, and_self, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hinit
        have hmb0 := hmb_vert r ⟨0, ht⟩
        refine ⟨?_, ?_, ?_, rfl⟩
        · change tcCar (w (r, colIdx ⟨0, ht⟩)) = true ↔ _
          rw [hinit.1.1]; simp
        · change tcEq (w (r, colIdx ⟨0, ht⟩)) = true ↔ _
          rw [hinit.1.2, hmb0, decide_eq_true_eq]
          constructor
          · intro heq u hu
            have hu0 : u = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
            rw [hu0]; exact heq
          · intro hall; exact hall ⟨0, ht⟩ le_rfl
        · change tcNz (w (r, colIdx ⟨0, ht⟩)) = true ↔ _
          rw [hinit.2, hmb0]
          constructor
          · intro hm; exact ⟨⟨0, ht⟩, le_rfl, hm⟩
          · rintro ⟨u, hu, hm⟩
            have hu0 : u = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
            rwa [hu0] at hm
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        let cCur : Fin L := ⟨(c₀.val + t) % L, Nat.mod_lt _ (by omega)⟩
        have hh := hH r cCur
        simp only [tcAdjH, Bool.and_eq_true] at hh
        have hcomp_t : R.isComplete (tcState (w (r, cCur))) = true := (hc₀_band r ⟨t, by omega⟩).1
        have hnotend_t : R.isEnd (tcState (w (r, cCur))) = false := by
          have h := (hc₀_band r ⟨t, by omega⟩).2
          simpa [show t ≠ R.P - 1 by omega] using h
        have hstep_idx : (⟨(cCur.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            colIdx ⟨t + 1, ht⟩ :=
          Fin.ext (by dsimp [cCur, colIdx]; exact mod_add_one_step c₀.val t L)
        have hst := hh.2
        rw [hstep_idx] at hst
        simp only [hcomp_t, hnotend_t, Bool.not_false, and_self, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hst
        have hmb1 := hmb_vert r ⟨t + 1, ht⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · change tcCar (w (r, colIdx ⟨t + 1, ht⟩)) = true ↔ _
          rw [hst.1.1.1, Bool.and_eq_true, hprev.1]
          constructor
          · rintro ⟨hbt, hall⟩ u hu
            by_cases hut : u.val = t
            · have heu : colIdx u = cCur := Fin.ext (by dsimp [colIdx, cCur]; rw [hut])
              rw [heu]; exact hbt
            · exact hall u (by omega)
          · intro hall
            refine ⟨hall ⟨t, by omega⟩ (by simp), fun u hu => hall u (by omega)⟩
        · change tcEq (w (r, colIdx ⟨t + 1, ht⟩)) = true ↔ _
          rw [hst.1.1.2, Bool.and_eq_true, hprev.2.1, hmb1, decide_eq_true_eq]
          constructor
          · rintro ⟨hall, hcur⟩ u hu
            by_cases hut : u.val = t + 1
            · have heu : u = ⟨t + 1, ht⟩ := Fin.ext hut
              rw [heu]; exact hcur
            · exact hall u (by omega)
          · intro hall
            exact ⟨fun u hu => hall u (by omega), hall ⟨t + 1, ht⟩ le_rfl⟩
        · change tcNz (w (r, colIdx ⟨t + 1, ht⟩)) = true ↔ _
          rw [hst.1.2, Bool.or_eq_true, hprev.2.2.1, hmb1]
          constructor
          · rintro (⟨u, hu, hm⟩ | hcur)
            · exact ⟨u, by omega, hm⟩
            · exact ⟨⟨t + 1, ht⟩, le_rfl, hcur⟩
          · rintro ⟨u, hu, hm⟩
            by_cases hut : u.val = t + 1
            · right; have heu : u = ⟨t + 1, ht⟩ := Fin.ext hut; rwa [← heu]
            · left; exact ⟨u, by omega, hm⟩
        · change tcRst (w (r, colIdx ⟨t + 1, ht⟩)) = _
          rw [hst.2, hprev.2.2.2]
    intro t; exact haux t.val t.isLt
  -- Extract constant `m' = bitsToNat(tcMBit)` and row values `X r = bitsToNat(tcXBit r)`.
  let m' : ℕ := bitsToNat fun t : Fin R.P => tcMBit (w (⟨0, by omega⟩, colIdx t))
  let X (r : Fin L) : ℕ := bitsToNat fun t : Fin R.P => tcXBit (w (r, colIdx t))
  have hm'_lt : m' < 2 ^ R.P := bitsToNat_lt _
  have hX_lt : ∀ r : Fin L, X r < 2 ^ R.P := fun r => bitsToNat_lt _
  let top : Fin R.P := ⟨R.P - 1, by omega⟩
  -- Top-of-block validity gives `1 ≤ m'`, `rst r ↔ X r = m'`, and no overflow when `X r ≠ m'`.
  have htop_props : ∀ r : Fin L,
      1 ≤ m' ∧
      (∀ t : Fin R.P, tcRst (w (r, colIdx t)) = true ↔ X r = m') ∧
      (X r ≠ m' → X r ≠ 2 ^ R.P - 1) := by
    intro r
    have hv := hval (r, colIdx top)
    have hct : R.isComplete (tcState (w (r, colIdx top))) = true := (hc₀_band r top).1
    have het : R.isEnd (tcState (w (r, colIdx top))) = true := by simpa [top] using (hc₀_band r top).2
    simp only [tcValid, hct, het, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    have hm'_pos : 1 ≤ m' := by
      obtain ⟨u, _, hmu⟩ := (hwires r top).2.2.1.mp hv.1.1
      by_contra h0
      have hmz : m' = 0 := by omega
      have hall0 := (bitsToNat_eq_zero_iff _).mp hmz u
      rw [hall0] at hmu; exact Bool.noConfusion hmu
    have heq_iff : tcEq (w (r, colIdx top)) = true ↔ X r = m' := by
      rw [(hwires r top).2.1, bitsToNat_eq_iff]
      constructor
      · intro hall u; exact hall u (by have := u.isLt; dsimp [top]; omega)
      · intro hall u _; exact hall u
    have hrst_iff : ∀ t : Fin R.P, tcRst (w (r, colIdx t)) = true ↔ X r = m' := by
      intro t
      have h1 := (hwires r t).2.2.2
      have h2 := (hwires r top).2.2.2
      rw [h1, ← h2, hv.1.2]; exact heq_iff
    refine ⟨hm'_pos, hrst_iff, fun hne hmax => ?_⟩
    have hr0 : tcRst (w (r, colIdx top)) = false := by
      cases hr : tcRst (w (r, colIdx top)) with
      | false => rfl
      | true => exact absurd ((hrst_iff top).mp hr) hne
    have hall1 := (bitsToNat_eq_pred_iff _).mp hmax
    have hbt : tcXBit (w (r, colIdx top)) = true := hall1 top
    have hct' : tcCar (w (r, colIdx top)) = true :=
      (hwires r top).1.mpr fun u _ => hall1 u
    have hno := hv.2
    simp [hr0, hbt, hct'] at hno
  have hm'_pos : 1 ≤ m' := (htop_props ⟨0, by omega⟩).1
  -- Vertical step: `X (r + 1) = 0` when `X r = m'`, and `X (r + 1) = X r + 1` when `X r ≠ m'`.
  have hX_step_eq : ∀ r : Fin L, X r = m' →
      X ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = 0 := by
    intro r heq
    refine (bitsToNat_eq_zero_iff _).mpr fun t => ?_
    have hv := hV r (colIdx t)
    simp only [tcAdjV, Bool.and_eq_true] at hv
    have hct : R.isComplete (tcState (w (r, colIdx t))) = true := (hc₀_band r t).1
    have hr1 : tcRst (w (r, colIdx t)) = true := ((htop_props r).2.1 t).mpr heq
    have hst := hv.2
    simp only [hct, ↓reduceIte, Bool.and_eq_true, hr1, Bool.not_eq_true'] at hst
    exact hst.2
  have hX_step_ne : ∀ r : Fin L, X r ≠ m' →
      X ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = X r + 1 := by
    intro r hne
    have hnot_all : ¬ ∀ t : Fin R.P, tcXBit (w (r, colIdx t)) = true := fun hall =>
      (htop_props r).2.2 hne ((bitsToNat_eq_pred_iff _).mpr hall)
    refine bitsToNat_succ_of_not_all_true _ _ _ (fun t => (hwires r t).1) (fun t => ?_) hnot_all
    have hv := hV r (colIdx t)
    simp only [tcAdjV, Bool.and_eq_true] at hv
    have hct : R.isComplete (tcState (w (r, colIdx t))) = true := (hc₀_band r t).1
    have hr0 : tcRst (w (r, colIdx t)) = false := by
      cases hr : tcRst (w (r, colIdx t)) with
      | false => rfl
      | true => exact absurd (((htop_props r).2.1 t).mp hr) hne
    have hst := hv.2
    simp only [hct, ↓reduceIte, Bool.and_eq_true, hr0, Bool.false_eq_true, decide_eq_true_eq] at hst
    exact hst.2
  -- No row can have `m' < X r` (otherwise `X` grows strictly forever around the finite torus!).
  have hX_le : ∀ r : Fin L, X r ≤ m' := by
    intro r
    by_contra hgt
    push Not at hgt
    have hgrow : ∀ n : ℕ, X ⟨(r.val + n) % L, Nat.mod_lt _ (by omega)⟩ = X r + n := by
      intro n
      induction n with
      | zero =>
        have heq : (⟨(r.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = r :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt r.isLt])
        rw [heq, add_zero]
      | succ n ih =>
        have hne : X ⟨(r.val + n) % L, Nat.mod_lt _ (by omega)⟩ ≠ m' := by omega
        have hstep := hX_step_ne _ hne
        have heq : (⟨((r.val + n) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(r.val + (n + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; exact mod_add_one_step r.val n L)
        rw [heq] at hstep
        rw [hstep, ih]; omega
    have hbig := hgrow (2 ^ R.P)
    have hlt := hX_lt ⟨(r.val + 2 ^ R.P) % L, Nat.mod_lt _ (by omega)⟩
    omega
  -- Therefore `X ((r + 1) % L) = (X r + 1) % (m' + 1)` on every row!
  have hX_mod : ∀ r : Fin L,
      X ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = (X r + 1) % (m' + 1) := by
    intro r
    have hle := hX_le r
    by_cases heq : X r = m'
    · rw [hX_step_eq r heq, heq, Nat.mod_self]
    · rw [hX_step_ne r heq, Nat.mod_eq_of_lt (by omega)]
  have hX_add : ∀ n : ℕ, X ⟨n % L, Nat.mod_lt _ (by omega)⟩ = (X ⟨0, by omega⟩ + n) % (m' + 1) := by
    intro n
    induction n with
    | zero =>
      have hlt : X ⟨0, by omega⟩ < m' + 1 := by have := hX_le ⟨0, by omega⟩; omega
      simp [Nat.mod_eq_of_lt hlt]
    | succ n ih =>
      have hstep := hX_mod ⟨n % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨(n % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(n + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
      rw [heq] at hstep
      rw [hstep, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hwrap := hX_add L
  have heq0 : (⟨L % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
    Fin.ext (by dsimp; exact Nat.mod_self L)
  rw [heq0] at hwrap
  have hdvd : (m' + 1) ∣ L :=
    dvd_of_add_mod_eq (by have := hX_le ⟨0, by omega⟩; omega) hwrap.symm
  exact ⟨m' + 1, by omega, by omega, hdvd⟩

/-! #### Disjoint Tower Union `torusTower t` (`≤ 13 * 16 ^ (t + 1)` States) -/

/-- State count of the disjoint union of `torusCounter (iterLiftTorusHRuler i)` for `i = 0..t`. -/
def torusTowerD : ℕ → ℕ
  | 0 => 64 * (iterLiftTorusHRuler 0).d
  | t + 1 => torusTowerD t + 64 * (iterLiftTorusHRuler (t + 1)).d

lemma torusTowerD_le (t : ℕ) : torusTowerD t ≤ 13 * 16 ^ (t + 1) := by
  induction t with
  | zero =>
    simp [torusTowerD, iterLiftTorusHRuler, baseTorusHRuler]
  | succ t ih =>
    simp only [torusTowerD, iterLiftTorusHRuler_d]
    have h1 : 13 * 16 ^ (t + 2) = 13 * 16 * 16 ^ (t + 1) := by rw [pow_succ']; ring
    omega

/-- Horizontal adjacency of the `t`-level disjoint torus tower. -/
def torusTowerAdjH : (t : ℕ) → Fin (torusTowerD t) → Fin (torusTowerD t) → Bool
  | 0 => tcAdjH (iterLiftTorusHRuler 0)
  | t + 1 => sumDiagAdj (torusTowerAdjH t) (tcAdjH (iterLiftTorusHRuler (t + 1)))

/-- Vertical adjacency of the `t`-level disjoint torus tower. -/
def torusTowerAdjV : (t : ℕ) → Fin (torusTowerD t) → Fin (torusTowerD t) → Bool
  | 0 => tcAdjV (iterLiftTorusHRuler 0)
  | t + 1 => sumDiagAdj (torusTowerAdjV t) (tcAdjV (iterLiftTorusHRuler (t + 1)))

lemma isFF2DPeriodicQ_torusTower_iff (t : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    IsFF2DPeriodicQ (diagOpQ (torusTowerAdjH t)) (diagOpQ (torusTowerAdjV t)) L ↔
      ∃ i : ℕ, i ≤ t ∧
        IsFF2DPeriodicQ (diagOpQ (tcAdjH (iterLiftTorusHRuler i)))
          (diagOpQ (tcAdjV (iterLiftTorusHRuler i))) L := by
  induction t with
  | zero =>
    simp only [torusTowerAdjH, torusTowerAdjV]
    constructor
    · intro h; exact ⟨0, le_rfl, h⟩
    · rintro ⟨i, hi, h⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact h
  | succ t ih =>
    simp only [torusTowerAdjH, torusTowerAdjV, torusTowerD]
    rw [isFF2DPeriodicQ_sumDiagAdj_iff hL, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨t + 1, le_rfl, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hle : i ≤ t
      · exact Or.inl ⟨i, hle, h⟩
      · have heq : i = t + 1 := by omega
        subst heq; exact Or.inr h

private lemma exists_tower_band {t L : ℕ} (h2 : 2 ≤ L) (hU : L ≤ tower (t + 2)) :
    ∃ i : ℕ, i ≤ t ∧ tower (i + 1) ≤ L ∧ L ≤ tower (i + 2) := by
  induction t with
  | zero => exact ⟨0, le_rfl, h2, hU⟩
  | succ t ih =>
    by_cases hle : L ≤ tower (t + 2)
    · obtain ⟨i, hi, h1, h2'⟩ := ih hle
      exact ⟨i, by omega, h1, h2'⟩
    · exact ⟨t + 1, le_rfl, show tower (t + 2) ≤ L by omega, hU⟩

private lemma tower_mono {a b : ℕ} (h : a ≤ b) : tower a ≤ tower b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact le_trans ih (le_of_lt Nat.lt_two_pow_self)

private lemma torusTowerAdjV_not_all_true (t : ℕ) :
    ∃ a b : Fin (torusTowerD t), torusTowerAdjV t a b = false := by
  induction t with
  | zero =>
    let a : Fin (torusTowerD 0) := ⟨0, by decide⟩
    let b : Fin (torusTowerD 0) := ⟨64, by decide⟩
    refine ⟨a, b, ?_⟩
    decide
  | succ t ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨⟨a.val, by have := a.isLt; dsimp [torusTowerD]; omega⟩,
            ⟨b.val, by have := b.isLt; dsimp [torusTowerD]; omega⟩, ?_⟩
    simp only [torusTowerAdjV, sumDiagAdj, a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
    exact hab

/-- **Flagship Bonus Theorem (Non-Elementary Tetration Tower 2D Periodic Torus Lower Bound —
    Purely Classical Diagonal)**:
    For EVERY tower height `t : ℕ` and EVERY local dimension `d ≥ 13 * 16 ^ (t + 1)`, there exist
    classical diagonal interactions `(adjH, adjV)` on `Fin d` (with `diagOpQ adjV ≠ 0`, genuinely
    2D anisotropic) and an exact prime 2D periodic torus cutoff `M > tower (t + 2)` such that:
    1. `IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L` holds for **EVERY** `L` with `2 ≤ L < M`;
    2. `¬ IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) M` (frustrated on the `M × M` torus);
    3. `IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L` holds for **EVERY** `L : ℕ` (infinite
       open-vs-periodic separation at tetration cutoff `M > tower (t + 2)`!). -/
theorem diag_2d_periodic_tower_lower {t d : ℕ} (hd : 13 * 16 ^ (t + 1) ≤ d) :
    ∃ adjH adjV : Fin d → Fin d → Bool,
      diagOpQ adjV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L) ∧
      ∃ M : ℕ,
        tower (t + 2) < M ∧
        (∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L) ∧
        ¬ IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) M := by
  classical
  have hd_le : torusTowerD t ≤ d := le_trans (torusTowerD_le t) hd
  let adjH := padDiagAdj hd_le (torusTowerAdjH t)
  let adjV := padDiagAdj hd_le (torusTowerAdjV t)
  -- `diagOpQ adjV ≠ 0` since `torusTowerAdjV t` forbids at least one vertical pair.
  have hV_ne : diagOpQ adjV ≠ 0 := by
    obtain ⟨a, b, hab⟩ := torusTowerAdjV_not_all_true t
    intro h0
    have hent := congr_fun (congr_fun h0 (Fin.castLE hd_le a, Fin.castLE hd_le b))
      (Fin.castLE hd_le a, Fin.castLE hd_le b)
    have hpad : adjV (Fin.castLE hd_le a) (Fin.castLE hd_le b) = false := by
      simp only [adjV, padDiagAdj, Fin.val_castLE, a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
      exact hab
    simp [diagOpQ, hpad] at hent
  -- Let `M` be the smallest prime `> tower (t + 2)`!
  have hexP : ∃ p : ℕ, tower (t + 2) + 1 ≤ p ∧ Nat.Prime p :=
    Nat.exists_infinite_primes (tower (t + 2) + 1)
  let M : ℕ := Nat.find hexP
  have hM_spec : tower (t + 2) + 1 ≤ M ∧ Nat.Prime M := Nat.find_spec hexP
  have hM_gt : tower (t + 2) < M := by omega
  have hM_prime : Nat.Prime M := hM_spec.2
  have hM_ge2 : 2 ≤ M := hM_prime.two_le
  -- Every `2 ≤ L < M` is 2D periodic FF!
  have hFF_lt : ∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L := by
    intro L hL2 hLM
    rw [isFF2DPeriodicQ_padDiagAdj_iff hd_le _ _ hL2, isFF2DPeriodicQ_torusTower_iff t hL2]
    by_cases hle : L ≤ tower (t + 2)
    · obtain ⟨i, hi, h1, h2⟩ := exists_tower_band hL2 hle
      refine ⟨i, hi, ?_⟩
      have hP_eq : (iterLiftTorusHRuler i).P = tower (i + 1) := iterLiftTorusHRuler_P i
      have hU_eq : 2 ^ (iterLiftTorusHRuler i).P = tower (i + 2) := by rw [hP_eq]; rfl
      exact isFF2DPeriodicQ_torusCounter_of_dvd (iterLiftTorusHRuler i)
        (by rw [hP_eq]; exact h1) hL2 (by rw [hU_eq]; exact h2) dvd_rfl
    · -- `tower (t + 2) < L < M`: by minimality of `M`, `L` is composite, so its smallest prime
      -- factor `q = L.minFac` satisfies `2 ≤ q ≤ tower (t + 2)` and `q ∣ L`!
      have hnotP : ¬ Nat.Prime L := fun hp =>
        Nat.find_min hexP hLM ⟨by omega, hp⟩
      let q := L.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_ge2 : 2 ≤ q := hq_prime.two_le
      have hq_dvd : q ∣ L := Nat.minFac_dvd L
      have hq_lt_L : q < L := by
        have hleL : q ≤ L := Nat.minFac_le (by omega)
        have hne : q ≠ L := fun h => hnotP (h ▸ hq_prime)
        omega
      have hq_le_tower : q ≤ tower (t + 2) := by
        by_contra hgt
        push Not at hgt
        exact Nat.find_min hexP (lt_trans hq_lt_L hLM) ⟨by omega, hq_prime⟩
      refine ⟨t, le_rfl, ?_⟩
      have hP_eq : (iterLiftTorusHRuler t).P = tower (t + 1) := iterLiftTorusHRuler_P t
      have hU_eq : 2 ^ (iterLiftTorusHRuler t).P = tower (t + 2) := by rw [hP_eq]; rfl
      have hPt_le_L : tower (t + 1) ≤ L := by
        have : tower (t + 1) ≤ tower (t + 2) := tower_mono (by omega)
        omega
      exact isFF2DPeriodicQ_torusCounter_of_dvd (iterLiftTorusHRuler t)
        (by rw [hP_eq]; exact hPt_le_L) hq_ge2 (by rw [hU_eq]; exact hq_le_tower) hq_dvd
  -- `M` is 2D periodic FRUSTRATED!
  have hFR_M : ¬ IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) M := by
    intro hff
    rw [isFF2DPeriodicQ_padDiagAdj_iff hd_le _ _ hM_ge2, isFF2DPeriodicQ_torusTower_iff t hM_ge2] at hff
    rcases hff with ⟨i, hi, hffi⟩
    obtain ⟨m, hm2, hmU, hdvd⟩ := dvd_of_isFF2DPeriodicQ_torusCounter (iterLiftTorusHRuler i) hM_ge2 hffi
    have hU_eq : 2 ^ (iterLiftTorusHRuler i).P = tower (i + 2) := by rw [iterLiftTorusHRuler_P]; rfl
    have hm_le : m ≤ tower (t + 2) := by
      have : tower (i + 2) ≤ tower (t + 2) := tower_mono (by omega)
      omega
    rcases hM_prime.eq_one_or_self_of_dvd m hdvd with h1 | hself <;> omega
  -- 2D open FF for EVERY `L : ℕ` (take a periodic even torus `2 * max 2 L` in level 0 and restrict!).
  have hOpen_all : ∀ L : ℕ, IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L := by
    intro L
    let L' := 2 * max 2 L
    have hL'_ge2 : 2 ≤ L' := by dsimp [L']; omega
    have hper : IsFF2DPeriodicQ (diagOpQ adjH) (diagOpQ adjV) L' := by
      rw [isFF2DPeriodicQ_padDiagAdj_iff hd_le _ _ hL'_ge2, isFF2DPeriodicQ_torusTower_iff t hL'_ge2]
      refine ⟨0, Nat.zero_le t, ?_⟩
      exact isFF2DPeriodicQ_torusCounter_of_dvd (iterLiftTorusHRuler 0)
        hL'_ge2 le_rfl (by decide) ⟨max 2 L, rfl⟩
    have hopenL' : IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L' :=
      isFF2DOpenQ_of_isFF2DPeriodicQ_diag hL'_ge2 adjH adjV hper
    exact isFF2DOpenQ_diag_mono (by dsimp [L']; omega) hopenL'
  exact ⟨adjH, adjV, hV_ne, hOpen_all, M, hM_gt, hFF_lt, hFR_M⟩

/-- **Quantum PSD Corollary (Non-Elementary Tetration Tower 2D Periodic Torus Lower Bound)**:
    For EVERY tower height `t : ℕ` and EVERY local dimension `d ≥ 13 * 16 ^ (t + 1)`, there exist
    positive-semidefinite two-qudit interactions `(hH, hV)` on `ℂ^d` with `hV ≠ 0`, open FF for
    all `L`, periodic FF on every `L × L` torus with `2 ≤ L < M`, and frustrated on the `M × M`
    torus for an exact cutoff `M > tower (t + 2)`. -/
theorem qudit_2d_periodic_tower_lower {t d : ℕ} (hd : 13 * 16 ^ (t + 1) ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
      ∃ M : ℕ,
        tower (t + 2) < M ∧
        (∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ hH hV L) ∧
        ¬ IsFF2DPeriodicQ hH hV M := by
  obtain ⟨adjH, adjV, hVne, hOpen, M, hM, hFF, hFR⟩ := diag_2d_periodic_tower_lower hd
  exact ⟨diagOpQ adjH, diagOpQ adjV, posSemidef_diagOpQ adjH, posSemidef_diagOpQ adjV,
    hVne, hOpen, M, hM, hFF, hFR⟩


/-! ### Part 3: Explicit `Ω(d² log d)` 1D Periodic Quantum Lower Bound (`perQuadOp`) -/

/-- Primitive `k`-th root of unity `exp(2πi / k)` in `ℂ`. -/
noncomputable def cycPhase (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))

/-- For `k ≥ 1`, `(cycPhase k) ^ L = 1 ↔ k ∣ L`. -/
lemma cycPhase_pow_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    (cycPhase k) ^ L = 1 ↔ k ∣ L := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [cycPhase, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hmul : (L : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) =
        ((L : ℂ) / (k : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hmul] at hn
    have hdiv : (L : ℂ) / (k : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hn
    have heqC : (L : ℂ) = (n : ℂ) * (k : ℂ) := (div_eq_iff hkC).mp hdiv
    have heqZ : (L : ℤ) = n * (k : ℤ) := by exact_mod_cast heqC
    have hn_nonneg : 0 ≤ n := by
      by_contra hneg
      have hlt : n * (k : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by omega)
      omega
    refine ⟨n.toNat, ?_⟩
    have htoNat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
    have hL : (L : ℤ) = (k : ℤ) * (n.toNat : ℤ) := by rw [htoNat]; linarith
    exact_mod_cast hL
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℤ), ?_⟩
    push_cast
    field_simp [hkC]

/-! #### State Encoding for `perQuadOp mA mB α` on `Fin (mA + 2 * mB)` -/

def pqA {mA mB : ℕ} (i : Fin mA) : Fin (mA + 2 * mB) := ⟨i.val, by omega⟩
def pqB {mA mB : ℕ} (j : Fin mB) : Fin (mA + 2 * mB) := ⟨mA + 2 * j.val, by omega⟩
def pqC {mA mB : ℕ} (j : Fin mB) : Fin (mA + 2 * mB) := ⟨mA + 2 * j.val + 1, by omega⟩

def isPQA {mA mB : ℕ} (x : Fin (mA + 2 * mB)) : Bool := decide (x.val < mA)
def isPQB {mA mB : ℕ} (x : Fin (mA + 2 * mB)) : Bool :=
  decide (mA ≤ x.val ∧ (x.val - mA) % 2 = 0)
def isPQC {mA mB : ℕ} (x : Fin (mA + 2 * mB)) : Bool :=
  decide (mA ≤ x.val ∧ (x.val - mA) % 2 = 1)
def pqBIdx {mA mB : ℕ} (x : Fin (mA + 2 * mB)) : ℕ := (x.val - mA) / 2

private lemma pqA_ne_pqB {mA mB : ℕ} (i : Fin mA) (j : Fin mB) :
    (pqA i : Fin (mA + 2 * mB)) ≠ pqB j := by
  intro h; have hv := congr_arg Fin.val h; dsimp [pqA, pqB] at hv; omega

private lemma pqA_ne_pqC {mA mB : ℕ} (i : Fin mA) (j : Fin mB) :
    (pqA i : Fin (mA + 2 * mB)) ≠ pqC j := by
  intro h; have hv := congr_arg Fin.val h; dsimp [pqA, pqC] at hv; omega

private lemma pqB_ne_pqC {mA mB : ℕ} (j₁ j₂ : Fin mB) :
    (pqB j₁ : Fin (mA + 2 * mB)) ≠ pqC j₂ := by
  intro h; have hv := congr_arg Fin.val h; dsimp [pqB, pqC] at hv; omega

private lemma pqA_inj {mA mB : ℕ} {i₁ i₂ : Fin mA}
    (h : (pqA i₁ : Fin (mA + 2 * mB)) = pqA i₂) : i₁ = i₂ :=
  Fin.ext (by have hv := congr_arg Fin.val h; dsimp [pqA] at hv; exact hv)

private lemma pqB_inj {mA mB : ℕ} {j₁ j₂ : Fin mB}
    (h : (pqB j₁ : Fin (mA + 2 * mB)) = pqB j₂) : j₁ = j₂ :=
  Fin.ext (by have hv := congr_arg Fin.val h; dsimp [pqB] at hv; omega)

private lemma pqC_inj {mA mB : ℕ} {j₁ j₂ : Fin mB}
    (h : (pqC j₁ : Fin (mA + 2 * mB)) = pqC j₂) : j₁ = j₂ :=
  Fin.ext (by have hv := congr_arg Fin.val h; dsimp [pqC] at hv; omega)

private lemma pq_cases {mA mB : ℕ} (x : Fin (mA + 2 * mB)) :
    (∃ i : Fin mA, x = pqA i) ∨ (∃ j : Fin mB, x = pqB j) ∨ (∃ j : Fin mB, x = pqC j) := by
  by_cases h1 : x.val < mA
  · exact Or.inl ⟨⟨x.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : (x.val - mA) % 2 = 0
    · refine Or.inr (Or.inl ⟨⟨(x.val - mA) / 2, by have := x.isLt; omega⟩, ?_⟩)
      exact Fin.ext (by dsimp [pqB]; omega)
    · refine Or.inr (Or.inr ⟨⟨(x.val - mA) / 2, by have := x.isLt; omega⟩, ?_⟩)
      exact Fin.ext (by dsimp [pqC]; omega)

private lemma isPQA_pqA {mA mB : ℕ} (i : Fin mA) : isPQA (pqA i : Fin (mA + 2 * mB)) = true := by
  simp [isPQA, pqA, i.isLt]

private lemma isPQA_pqB {mA mB : ℕ} (j : Fin mB) : isPQA (pqB j : Fin (mA + 2 * mB)) = false := by
  unfold isPQA pqB; dsimp only; rw [decide_eq_false_iff_not]; omega

private lemma isPQA_pqC {mA mB : ℕ} (j : Fin mB) : isPQA (pqC j : Fin (mA + 2 * mB)) = false := by
  unfold isPQA pqC; dsimp only; rw [decide_eq_false_iff_not]; omega

private lemma isPQB_pqB {mA mB : ℕ} (j : Fin mB) : isPQB (pqB j : Fin (mA + 2 * mB)) = true := by
  unfold isPQB pqB; dsimp only; rw [decide_eq_true_eq]; omega

private lemma isPQB_pqC {mA mB : ℕ} (j : Fin mB) : isPQB (pqC j : Fin (mA + 2 * mB)) = false := by
  unfold isPQB pqC; dsimp only; rw [decide_eq_false_iff_not]; omega

private lemma isPQC_pqB {mA mB : ℕ} (j : Fin mB) : isPQC (pqB j : Fin (mA + 2 * mB)) = false := by
  unfold isPQC pqB; dsimp only; rw [decide_eq_false_iff_not]; omega

private lemma isPQC_pqC {mA mB : ℕ} (j : Fin mB) : isPQC (pqC j : Fin (mA + 2 * mB)) = true := by
  unfold isPQC pqC; dsimp only; rw [decide_eq_true_eq]; omega

private lemma pqBIdx_pqB {mA mB : ℕ} (j : Fin mB) : pqBIdx (pqB j : Fin (mA + 2 * mB)) = j.val := by
  dsimp [pqBIdx, pqB]; omega

private lemma pqBIdx_pqC {mA mB : ℕ} (j : Fin mB) : pqBIdx (pqC j : Fin (mA + 2 * mB)) = j.val := by
  dsimp [pqBIdx, pqC]; omega

/-- Forbidden adjacent pairs for `perQuadOp mA mB α`:
    `(A, A)`, `(B, B)`, `(C, C)`, and cross-sector `(B_j, C_{j'})` / `(C_j, B_{j'})` (`j ≠ j'`). -/
def perQuadForb (mA mB : ℕ) (p : Fin (mA + 2 * mB) × Fin (mA + 2 * mB)) : Bool :=
  (isPQA p.1 && isPQA p.2) ||
  (isPQB p.1 && isPQB p.2) ||
  (isPQC p.1 && isPQC p.2) ||
  ((isPQB p.1 || isPQC p.1) && (isPQB p.2 || isPQC p.2) && decide (pqBIdx p.1 ≠ pqBIdx p.2))

/-- Relation vectors indexed by `p : Fin (mA + 2 * mB) × Fin (mA + 2 * mB)`:
    - forbidden pair `p`: `|p⟩`
    - `(A_i, B_j)`: `|A_i, B_j⟩ - conj(α i j) |B_j, A_i⟩`
    - `(A_i, C_j)`: `|A_i, C_j⟩ - |C_j, A_i⟩`
    - all other pairs: `0`. -/
noncomputable def perQuadRel (mA mB : ℕ) (α : Fin mA → Fin mB → ℂ)
    (p : Fin (mA + 2 * mB) × Fin (mA + 2 * mB)) : TwoQudit (mA + 2 * mB) :=
  if perQuadForb mA mB p then
    Pi.single p 1
  else if h1 : p.1.val < mA then
    if h2 : mA ≤ p.2.val ∧ (p.2.val - mA) % 2 = 0 then
      let i : Fin mA := ⟨p.1.val, h1⟩
      let j : Fin mB := ⟨(p.2.val - mA) / 2, by have := p.2.isLt; have := h2.1; omega⟩
      Pi.single p 1 - star (α i j) • Pi.single (p.2, p.1) 1
    else if mA ≤ p.2.val then
      Pi.single p 1 - Pi.single (p.2, p.1) 1
    else 0
  else 0

/-- Positive-semidefinite two-qudit cyclotomic swap Hamiltonian `∑_p |perQuadRel p⟩⟨perQuadRel p|`. -/
noncomputable def perQuadOp (mA mB : ℕ) (α : Fin mA → Fin mB → ℂ) : TwoQuditOp (mA + 2 * mB) :=
  ∑ p : Fin (mA + 2 * mB) × Fin (mA + 2 * mB), rankOneOpQ (perQuadRel mA mB α p)

theorem posSemidef_perQuadOp (mA mB : ℕ) (α : Fin mA → Fin mB → ℂ) :
    (perQuadOp mA mB α).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin (mA + 2 * mB) × Fin (mA + 2 * mB))),
      (∑ p ∈ s, rankOneOpQ (perQuadRel mA mB α p)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp (mA + 2 * mB)).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (perQuadRel mA mB α a)).add ih
  exact hgen Finset.univ

private lemma dot_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (v : ι → ℂ) :
    star (Pi.single p (1 : ℂ)) ⬝ᵥ v = v p := by
  simp only [dotProduct, Pi.star_apply, Pi.single_apply, star_ite, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma dot_single_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (c : ℂ) (v : ι → ℂ) :
    star (Pi.single p (1 : ℂ) - c • Pi.single q (1 : ℂ)) ⬝ᵥ v = v p - star c * v q := by
  simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    star_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, star_ite, star_one, star_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mem_opKerQ_perQuadOp_iff_dot (mA mB : ℕ) (α : Fin mA → Fin mB → ℂ)
    (v : TwoQudit (mA + 2 * mB)) :
    v ∈ opKerQ (perQuadOp mA mB α) ↔
      ∀ p : Fin (mA + 2 * mB) × Fin (mA + 2 * mB), star (perQuadRel mA mB α p) ⬝ᵥ v = 0 := by
  have hpsd := posSemidef_perQuadOp mA mB α
  change perQuadOp mA mB α *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexpand : star v ⬝ᵥ (perQuadOp mA mB α *ᵥ v) =
      ∑ p : Fin (mA + 2 * mB) × Fin (mA + 2 * mB),
        star (star (perQuadRel mA mB α p) ⬝ᵥ v) * (star (perQuadRel mA mB α p) ⬝ᵥ v) := by
    simp only [perQuadOp, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun p _ => dotProduct_rankOneOpQ (perQuadRel mA mB α p) v
  rw [hexpand]
  constructor
  · intro hsum p
    have hre_nonneg : ∀ q,
        0 ≤ (star (star (perQuadRel mA mB α q) ⬝ᵥ v) * (star (perQuadRel mA mB α q) ⬝ᵥ v)).re := by
      intro q
      have := Complex.mul_conj (star (perQuadRel mA mB α q) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (perQuadRel mA mB α q) ⬝ᵥ v) *
        (star (perQuadRel mA mB α q) ⬝ᵥ v)).re
      rw [this]
      exact Complex.normSq_nonneg _
    have hre0 : ∑ q, (star (star (perQuadRel mA mB α q) ⬝ᵥ v) *
        (star (perQuadRel mA mB α q) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ q, star (star (perQuadRel mA mB α q) ⬝ᵥ v) *
            (star (perQuadRel mA mB α q) ⬝ᵥ v)).re =
          ∑ q, (star (star (perQuadRel mA mB α q) ⬝ᵥ v) *
            (star (perQuadRel mA mB α q) ⬝ᵥ v)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [h2, Complex.zero_re] at h1
      exact h1
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hre_nonneg q)).mp hre0 p
      (Finset.mem_univ p)
    have hmul : starRingEnd ℂ (star (perQuadRel mA mB α p) ⬝ᵥ v) *
        (star (perQuadRel mA mB α p) ⬝ᵥ v) =
        (Complex.normSq (star (perQuadRel mA mB α p) ⬝ᵥ v) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    change (starRingEnd ℂ (star (perQuadRel mA mB α p) ⬝ᵥ v) *
      (star (perQuadRel mA mB α p) ⬝ᵥ v)).re = 0 at hp0
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_zero] at hp0
    exact hp0
  · intro hall
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [hall p]

private lemma perQuadForb_pqA_pqB {mA mB : ℕ} (i : Fin mA) (j : Fin mB) :
    perQuadForb mA mB (pqA i, pqB j) = false := by
  simp only [perQuadForb, isPQA, isPQB, isPQC, pqA, pqB]
  have hi := i.isLt
  have h1 : ¬ mA + 2 * j.val < mA := by omega
  have h2 : ¬ mA ≤ i.val := by omega
  simp [hi, h1, h2]

private lemma perQuadForb_pqA_pqC {mA mB : ℕ} (i : Fin mA) (j : Fin mB) :
    perQuadForb mA mB (pqA i, pqC j) = false := by
  simp only [perQuadForb, isPQA, isPQB, isPQC, pqA, pqC]
  have hi := i.isLt
  have h1 : ¬ mA + 2 * j.val + 1 < mA := by omega
  have h2 : ¬ mA ≤ i.val := by omega
  simp [hi, h1, h2]

private lemma perQuadForb_pqB_pqA {mA mB : ℕ} (j : Fin mB) (i : Fin mA) :
    perQuadForb mA mB (pqB j, pqA i) = false := by
  simp only [perQuadForb, isPQA, isPQB, isPQC, pqA, pqB]
  have hi := i.isLt
  have h1 : ¬ mA + 2 * j.val < mA := by omega
  have h2 : ¬ mA ≤ i.val := by omega
  simp [hi, h1, h2]

private lemma perQuadForb_pqC_pqA {mA mB : ℕ} (j : Fin mB) (i : Fin mA) :
    perQuadForb mA mB (pqC j, pqA i) = false := by
  simp only [perQuadForb, isPQA, isPQB, isPQC, pqA, pqC]
  have hi := i.isLt
  have h1 : ¬ mA + 2 * j.val + 1 < mA := by omega
  have h2 : ¬ mA ≤ i.val := by omega
  simp [hi, h1, h2]

private lemma perQuadForb_pqB_pqC_same {mA mB : ℕ} (j : Fin mB) :
    perQuadForb mA mB (pqB j, pqC j) = false := by
  simp [perQuadForb, isPQA_pqB, isPQA_pqC, isPQB_pqB, isPQB_pqC, isPQC_pqB, isPQC_pqC,
    pqBIdx_pqB, pqBIdx_pqC]

private lemma perQuadForb_pqC_pqB_same {mA mB : ℕ} (j : Fin mB) :
    perQuadForb mA mB (pqC j, pqB j) = false := by
  simp [perQuadForb, isPQA_pqB, isPQA_pqC, isPQB_pqB, isPQB_pqC, isPQC_pqB, isPQC_pqC,
    pqBIdx_pqB, pqBIdx_pqC]

/-- Exact kernel characterization of `perQuadOp mA mB α`. -/
lemma mem_opKerQ_perQuadOp_iff (mA mB : ℕ) (α : Fin mA → Fin mB → ℂ)
    (v : TwoQudit (mA + 2 * mB)) :
    v ∈ opKerQ (perQuadOp mA mB α) ↔
      (∀ a b, perQuadForb mA mB (a, b) = true → v (a, b) = 0) ∧
      (∀ (i : Fin mA) (j : Fin mB), v (pqA i, pqB j) = α i j * v (pqB j, pqA i)) ∧
      (∀ (i : Fin mA) (j : Fin mB), v (pqA i, pqC j) = v (pqC j, pqA i)) := by
  rw [mem_opKerQ_perQuadOp_iff_dot]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro a b hforb
      have h := hall (a, b)
      simp only [perQuadRel, hforb, ↓reduceIte, dot_single_one] at h
      exact h
    · intro i j
      have h := hall (pqA i, pqB j)
      have hf := perQuadForb_pqA_pqB i j
      have hi : (pqA i : Fin (mA + 2 * mB)).val < mA := i.isLt
      have hge : mA ≤ (pqB j : Fin (mA + 2 * mB)).val := by dsimp [pqB]; omega
      have hev : ((pqB j : Fin (mA + 2 * mB)).val - mA) % 2 = 0 := by dsimp [pqB]; omega
      have hj_eq : (⟨((pqB j : Fin (mA + 2 * mB)).val - mA) / 2,
          by have := (pqB j : Fin (mA + 2 * mB)).isLt; omega⟩ : Fin mB) = j :=
        Fin.ext (by dsimp [pqB]; omega)
      simp only [perQuadRel, hf, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte, hge, hev,
        and_self, hj_eq, dot_single_sub_smul, star_star] at h
      exact sub_eq_zero.mp h
    · intro i j
      have h := hall (pqA i, pqC j)
      have hf := perQuadForb_pqA_pqC i j
      have hi : (pqA i : Fin (mA + 2 * mB)).val < mA := i.isLt
      have hge : mA ≤ (pqC j : Fin (mA + 2 * mB)).val := by dsimp [pqC]; omega
      have hne : ((pqC j : Fin (mA + 2 * mB)).val - mA) % 2 ≠ 0 := by dsimp [pqC]; omega
      simp only [perQuadRel, hf, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte, hge, hne,
        and_false] at h
      have h1 : star (Pi.single (pqA i, pqC j) (1 : ℂ) -
          (1 : ℂ) • Pi.single (pqC j, pqA i) (1 : ℂ)) ⬝ᵥ v = 0 := by
        simpa using h
      rw [dot_single_sub_smul, star_one, one_mul] at h1
      exact sub_eq_zero.mp h1
  · rintro ⟨hforb, hB, hC⟩ ⟨a, b⟩
    by_cases hf : perQuadForb mA mB (a, b) = true
    · simp only [perQuadRel, hf, ↓reduceIte, dot_single_one]
      exact hforb a b hf
    · have hf' : perQuadForb mA mB (a, b) = false := by
        cases h : perQuadForb mA mB (a, b) <;> simp_all
      simp only [perQuadRel, hf', Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2 h3
      · let i : Fin mA := ⟨a.val, h1⟩
        let j : Fin mB := ⟨(b.val - mA) / 2, by have := b.isLt; have := h2.1; omega⟩
        have ha : a = pqA i := Fin.ext rfl
        have hb : b = pqB j := Fin.ext (by dsimp [pqB, j]; omega)
        rw [dot_single_sub_smul, star_star]
        change v (a, b) - α i j * v (b, a) = 0
        rw [ha, hb]
        exact sub_eq_zero.mpr (hB i j)
      · let i : Fin mA := ⟨a.val, h1⟩
        let j : Fin mB := ⟨(b.val - mA) / 2, by have := b.isLt; omega⟩
        have ha : a = pqA i := Fin.ext rfl
        have hodd : (b.val - mA) % 2 = 1 := by omega
        have hb : b = pqC j := Fin.ext (by dsimp [pqC, j]; omega)
        have hsub : star (Pi.single (a, b) (1 : ℂ) - (1 : ℂ) • Pi.single (b, a) (1 : ℂ)) ⬝ᵥ v = 0 := by
          rw [dot_single_sub_smul, star_one, one_mul, ha, hb]
          exact sub_eq_zero.mpr (hC i j)
        simpa using hsub
      · simp
      · simp

/-- `perQuadOp mA mB α` is 1D open frustration-free for EVERY `L : ℕ` (when `1 ≤ mB`). -/
theorem isFF1DOpenQ_perQuadOp_all {mA mB : ℕ} (hmB : 1 ≤ mB) (α : Fin mA → Fin mB → ℂ) (L : ℕ) :
    IsFF1DOpenQ (perQuadOp mA mB α) L := by
  classical
  let j0 : Fin mB := ⟨0, by omega⟩
  let w0 : Fin L → Fin (mA + 2 * mB) := fun k => if k.val % 2 = 0 then pqB j0 else pqC j0
  let ψ : QState (mA + 2 * mB) (Fin L) := fun s => if s = w0 then 1 else 0
  have hψ : ψ ≠ 0 := by intro h; have := congr_fun h w0; simp [ψ] at this
  refine ⟨ψ, hψ, fun k hk => ?_⟩
  have hne : k ≠ ⟨k.val + 1, hk⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
  rw [applyTwoSiteQ_eq_zero_iff (perQuadOp mA mB α) hne]
  intro t
  rw [mem_opKerQ_perQuadOp_iff]
  have hnoA : ∀ (i : Fin mA) (x : Fin (mA + 2 * mB)),
      setTwoQ t k ⟨k.val + 1, hk⟩ (pqA i) x ≠ w0 ∧
      setTwoQ t k ⟨k.val + 1, hk⟩ x (pqA i) ≠ w0 := by
    intro i x
    constructor
    · intro heq
      have hk_eq := congr_fun heq k
      rw [setTwoQ_first] at hk_eq
      dsimp only [w0] at hk_eq
      split_ifs at hk_eq
      · exact pqA_ne_pqB i j0 hk_eq
      · exact pqA_ne_pqC i j0 hk_eq
    · intro heq
      have hk_eq := congr_fun heq ⟨k.val + 1, hk⟩
      rw [setTwoQ_second _ hne] at hk_eq
      dsimp only [w0] at hk_eq
      split_ifs at hk_eq
      · exact pqA_ne_pqB i j0 hk_eq
      · exact pqA_ne_pqC i j0 hk_eq
  refine ⟨fun a b hforb => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [sliceQ, ψ]
    split_ifs with heq
    · exfalso
      have ha : a = w0 k := by have := congr_fun heq k; simpa [setTwoQ_first] using this
      have hb : b = w0 ⟨k.val + 1, hk⟩ := by
        have := congr_fun heq ⟨k.val + 1, hk⟩; simpa [setTwoQ_second _ hne] using this
      rw [ha, hb] at hforb
      dsimp only [w0] at hforb
      by_cases hev : k.val % 2 = 0
      · have hne2 : (k.val + 1) % 2 ≠ 0 := by omega
        simp only [hev, hne2, ↓reduceIte, perQuadForb_pqB_pqC_same] at hforb
        exact Bool.noConfusion hforb
      · have hev2 : (k.val + 1) % 2 = 0 := by omega
        simp only [hev, hev2, ↓reduceIte, perQuadForb_pqC_pqB_same] at hforb
        exact Bool.noConfusion hforb
    · rfl
  · simp only [sliceQ, ψ, (hnoA i (pqB j)).1, (hnoA i (pqB j)).2, ↓reduceIte, mul_zero]
  · simp only [sliceQ, ψ, (hnoA i (pqC j)).1, (hnoA i (pqC j)).2, ↓reduceIte]

/-- `perQuadOp mA mB α` is 1D periodic frustration-free for EVERY even `L ≥ 2` (when `1 ≤ mB`). -/
theorem isFF1DPeriodicQ_perQuadOp_even {mA mB L : ℕ} (hmB : 1 ≤ mB) (α : Fin mA → Fin mB → ℂ)
    (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF1DPeriodicQ (perQuadOp mA mB α) L := by
  classical
  let j0 : Fin mB := ⟨0, by omega⟩
  let w0 : Fin L → Fin (mA + 2 * mB) := fun k => if k.val % 2 = 0 then pqB j0 else pqC j0
  let ψ : QState (mA + 2 * mB) (Fin L) := fun s => if s = w0 then 1 else 0
  have hψ : ψ ≠ 0 := by intro h; have := congr_fun h w0; simp [ψ] at this
  refine ⟨ψ, hψ, fun k => ?_⟩
  let k' : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne : k ≠ k' := (mod_succ_ne hL k).symm
  rw [applyTwoSiteQ_eq_zero_iff (perQuadOp mA mB α) hne]
  intro t
  rw [mem_opKerQ_perQuadOp_iff]
  have hnoA : ∀ (i : Fin mA) (x : Fin (mA + 2 * mB)),
      setTwoQ t k k' (pqA i) x ≠ w0 ∧ setTwoQ t k k' x (pqA i) ≠ w0 := by
    intro i x
    constructor
    · intro heq
      have hk_eq := congr_fun heq k; rw [setTwoQ_first] at hk_eq; dsimp only [w0] at hk_eq
      split_ifs at hk_eq
      · exact pqA_ne_pqB i j0 hk_eq
      · exact pqA_ne_pqC i j0 hk_eq
    · intro heq
      have hk_eq := congr_fun heq k'; rw [setTwoQ_second _ hne] at hk_eq; dsimp only [w0] at hk_eq
      split_ifs at hk_eq
      · exact pqA_ne_pqB i j0 hk_eq
      · exact pqA_ne_pqC i j0 hk_eq
  refine ⟨fun a b hforb => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [sliceQ, ψ]
    split_ifs with heq
    · exfalso
      have ha : a = w0 k := by have := congr_fun heq k; simpa [setTwoQ_first] using this
      have hb : b = w0 k' := by have := congr_fun heq k'; simpa [setTwoQ_second _ hne] using this
      rw [ha, hb] at hforb
      dsimp only [w0, k'] at hforb
      have hpar : (k.val + 1) % L % 2 = (k.val + 1) % 2 := by
        have hdvd : 2 ∣ L := Nat.dvd_of_mod_eq_zero heven
        exact Nat.mod_mod_of_dvd _ hdvd
      by_cases hev : k.val % 2 = 0
      · have hne2 : (k.val + 1) % L % 2 ≠ 0 := by rw [hpar]; omega
        simp only [hev, hne2, ↓reduceIte, perQuadForb_pqB_pqC_same] at hforb
        exact Bool.noConfusion hforb
      · have hev2 : (k.val + 1) % L % 2 = 0 := by rw [hpar]; omega
        simp only [hev, hev2, ↓reduceIte, perQuadForb_pqC_pqB_same] at hforb
        exact Bool.noConfusion hforb
    · rfl
  · simp only [sliceQ, ψ, (hnoA i (pqB j)).1, (hnoA i (pqB j)).2, ↓reduceIte, mul_zero]
  · simp only [sliceQ, ψ, (hnoA i (pqC j)).1, (hnoA i (pqC j)).2, ↓reduceIte]

/-! #### Exact Odd-Ring Holonomy Theorem for `perQuadOp mA mB α` -/

/-- Canonical alternating 1-particle ring word with `A_i` at `u` and alternating `B_j`/`C_j`
    around the ring (`b = false`: `B_j` right of `u`; `b = true`: `C_j` right of `u`). -/
def pqWord {mA mB L : ℕ} (i : Fin mA) (j : Fin mB) (u : Fin L) (b : Bool) (k : Fin L) :
    Fin (mA + 2 * mB) :=
  if k = u then pqA i
  else
    let dist := (k.val + L - u.val) % L
    if xor (decide (dist % 2 = 1)) b then pqB j else pqC j

private lemma dist_succ_eq_one {L : ℕ} (hL : 2 ≤ L) (u : Fin L) :
    ((u.val + 1) % L + L - u.val) % L = 1 := by
  have hu := u.isLt
  by_cases hlt : u.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : u.val + 1 + L - u.val = 1 + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have heq : u.val + 1 = L := by omega
    rw [heq, Nat.mod_self]
    have h1 : 0 + L - u.val = 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma dist_pred_eq_pred {L : ℕ} (hL : 2 ≤ L) (u : Fin L) :
    (u.val + L - (u.val + 1) % L) % L = L - 1 := by
  have hu := u.isLt
  by_cases hlt : u.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : u.val + L - (u.val + 1) = L - 1 := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  · have heq : u.val + 1 = L := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    omega

private lemma dist_shift_pred {L : ℕ} (hL : 3 ≤ L) (u k : Fin L)
    (hku : k ≠ u) (hku' : k ≠ ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩) :
    (k.val + L - (u.val + 1) % L) % L + 1 = (k.val + L - u.val) % L := by
  have hu := u.isLt
  have hk := k.isLt
  have hne1 : k.val ≠ u.val := fun h => hku (Fin.ext h)
  have hne2 : k.val ≠ (u.val + 1) % L := fun h => hku' (Fin.ext h)
  by_cases hlt : u.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hne2 ⊢
    by_cases hgt : u.val + 1 < k.val
    · have h1 : k.val + L - (u.val + 1) = (k.val - (u.val + 1)) + L := by omega
      have h2 : k.val + L - u.val = (k.val - u.val) + L := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt2 : k.val < u.val := by omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · have heq : u.val + 1 = L := by omega
    rw [heq, Nat.mod_self] at hne2 ⊢
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have h1 : k.val + L - u.val = k.val + 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma pqWord_at_u {mA mB L : ℕ} (i : Fin mA) (j : Fin mB) (u : Fin L) (b : Bool) :
    pqWord i j u b u = pqA i := by simp [pqWord]

private lemma pqWord_at_succ {mA mB L : ℕ} (hL : 2 ≤ L) (i : Fin mA) (j : Fin mB)
    (u : Fin L) (b : Bool) :
    pqWord i j u b ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = if b then pqC j else pqB j := by
  unfold pqWord
  have hne : (⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ≠ u := mod_succ_ne hL u
  simp only [hne, ↓reduceIte, dist_succ_eq_one hL u]
  cases b <;> simp

private lemma pqWord_at_pred {mA mB L : ℕ} (hL : 2 ≤ L) (hodd : L % 2 = 1)
    (i : Fin mA) (j : Fin mB) (u : Fin L) (b : Bool) :
    pqWord i j ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ b u = if b then pqB j else pqC j := by
  unfold pqWord
  have hne : u ≠ (⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) := (mod_succ_ne hL u).symm
  simp only [hne, ↓reduceIte, dist_pred_eq_pred hL u]
  have hev : (L - 1) % 2 = 0 := by omega
  cases b <;> simp [hev]

private lemma pqWord_inj {mA mB L : ℕ} (hL : 2 ≤ L) {i : Fin mA} {j : Fin mB}
    {u₁ u₂ : Fin L} {b₁ b₂ : Bool}
    (h : pqWord i j u₁ b₁ = pqWord i j u₂ b₂) : u₁ = u₂ ∧ b₁ = b₂ := by
  have hu : u₁ = u₂ := by
    by_contra hne
    have hv := congr_fun h u₁
    rw [pqWord_at_u] at hv
    unfold pqWord at hv
    simp only [hne, ↓reduceIte] at hv
    split_ifs at hv
    · exact pqA_ne_pqB i j hv
    · exact pqA_ne_pqC i j hv
  subst hu
  refine ⟨rfl, ?_⟩
  have hv := congr_fun h ⟨(u₁.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  rw [pqWord_at_succ hL, pqWord_at_succ hL] at hv
  cases b₁ <;> cases b₂
  · rfl
  · exact (pqB_ne_pqC j j hv).elim
  · exact (pqB_ne_pqC j j hv.symm).elim
  · rfl

private lemma setTwoQ_pqWord_swap {mA mB L : ℕ} (hL : 3 ≤ L) (hodd : L % 2 = 1)
    (i : Fin mA) (j : Fin mB) (u : Fin L) (b : Bool) :
    let u' : Fin L := ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    setTwoQ (pqWord i j u b) u u' (if b then pqC j else pqB j) (pqA i) =
      pqWord i j u' (!b) := by
  intro u'
  have hne : u ≠ u' := (mod_succ_ne (by omega) u).symm
  ext k
  by_cases hku : k = u
  · subst hku
    rw [setTwoQ_first, pqWord_at_pred (by omega) hodd]
    cases b <;> rfl
  · by_cases hku' : k = u'
    · subst hku'
      rw [setTwoQ_second _ hne, pqWord_at_u]
    · simp only [setTwoQ, hku, hku', ↓reduceIte]
      unfold pqWord
      simp only [hku, hku', ↓reduceIte]
      have hshift := dist_shift_pred hL u k hku hku'
      dsimp only [u']
      have hpar : decide (((k.val + L - u.val) % L) % 2 = 1) =
          !(decide (((k.val + L - (u.val + 1) % L) % L) % 2 = 1)) := by
        rw [← hshift]
        by_cases h0 : (k.val + L - (u.val + 1) % L) % L % 2 = 1
        · have h1 : ((k.val + L - (u.val + 1) % L) % L + 1) % 2 ≠ 1 := by omega
          simp [h0, h1]
        · have h1 : ((k.val + L - (u.val + 1) % L) % L + 1) % 2 = 1 := by omega
          simp [h0, h1]
      rw [hpar]
      cases decide ((k.val + L - (u.val + 1) % L) % L % 2 = 1) <;> cases b <;> rfl

private lemma setTwoQ_overwrite {d : ℕ} {V : Type*} [DecidableEq V]
    (t : V → Fin d) (u w : V) (a b c d' : Fin d) :
    setTwoQ (setTwoQ t u w a b) u w c d' = setTwoQ t u w c d' := by
  ext x; simp only [setTwoQ]; split_ifs <;> rfl

private lemma perQuadForb_pqWord_false {mA mB L : ℕ} (hL : 3 ≤ L) (hodd : L % 2 = 1)
    (i : Fin mA) (j : Fin mB) (u k : Fin L) (b : Bool) :
    perQuadForb mA mB (pqWord i j u b k,
      pqWord i j u b ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = false := by
  set k' : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  by_cases hku : k = u
  · subst hku
    rw [pqWord_at_u, pqWord_at_succ (by omega)]
    cases b <;> simp [perQuadForb_pqA_pqB, perQuadForb_pqA_pqC]
  · by_cases hk'u : k' = u
    · have hu_eq : u = k' := hk'u.symm
      rw [hu_eq, pqWord_at_u]
      change perQuadForb mA mB (pqWord i j k' b k, pqA i) = false
      rw [pqWord_at_pred (by omega) hodd]
      cases b <;> simp [perQuadForb_pqB_pqA, perQuadForb_pqC_pqA]
    · unfold pqWord
      simp only [hku, hk'u, ↓reduceIte]
      have hstep : (k'.val + L - u.val) % L = (k.val + L - u.val) % L + 1 := by
        have hk := k.isLt; have hu := u.isLt
        have hne1 : k.val ≠ u.val := fun h => hku (Fin.ext h)
        have hne2 : (k.val + 1) % L ≠ u.val := fun h => hk'u (Fin.ext h)
        dsimp only [k']
        by_cases hlt : k.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hne2 ⊢
          by_cases hgt : u.val < k.val
          · have h1 : k.val + 1 + L - u.val = (k.val + 1 - u.val) + L := by omega
            have h2 : k.val + L - u.val = (k.val - u.val) + L := by omega
            rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have hlt2 : k.val + 1 < u.val := by omega
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        · have heq : k.val + 1 = L := by omega
          rw [heq, Nat.mod_self] at hne2 ⊢
          have h1 : 0 + L - u.val = L - u.val := by omega
          have h2 : k.val + L - u.val = L - 1 - u.val + L := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hstep]
      by_cases hp : ((k.val + L - u.val) % L) % 2 = 1
      · have hp' : ((k.val + L - u.val) % L + 1) % 2 ≠ 1 := by omega
        cases b <;> simp [hp, hp', perQuadForb_pqB_pqC_same, perQuadForb_pqC_pqB_same]
      · have hp' : ((k.val + L - u.val) % L + 1) % 2 = 1 := by omega
        cases b <;> simp [hp, hp', perQuadForb_pqB_pqC_same, perQuadForb_pqC_pqB_same]

/-- **Exact Odd-Ring Holonomy Theorem for `perQuadOp mA mB α`**:
    For every odd `L ≥ 3`, `IsFF1DPeriodicQ (perQuadOp mA mB α) L` holds **if and only if**
    some particle-background pair `(i, j)` satisfies `(α i j) ^ L = 1`! -/
theorem isFF1DPeriodicQ_perQuadOp_odd_iff {mA mB L : ℕ} (α : Fin mA → Fin mB → ℂ)
    (hL : 3 ≤ L) (hodd : L % 2 = 1) :
    IsFF1DPeriodicQ (perQuadOp mA mB α) L ↔ ∃ (i : Fin mA) (j : Fin mB), (α i j) ^ L = 1 := by
  classical
  constructor
  · -- Soundness: if `∀ i j, (α i j) ^ L ≠ 1`, then every ground state `ψ` is identically `0`.
    rintro ⟨ψ, hψ, hsat⟩
    by_contra hnone
    push Not at hnone
    have hker : ∀ (k : Fin L) (t : Fin L → Fin (mA + 2 * mB)),
        sliceQ ψ k ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ t ∈ opKerQ (perQuadOp mA mB α) := by
      intro k
      exact (applyTwoSiteQ_eq_zero_iff (perQuadOp mA mB α) (mod_succ_ne (by omega) k).symm ψ).mp
        (hsat k)
    have hforb_zero : ∀ (s : Fin L → Fin (mA + 2 * mB)) (k : Fin L),
        perQuadForb mA mB (s k, s ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true → ψ s = 0 := by
      intro s k hf
      have h := ((mem_opKerQ_perQuadOp_iff mA mB α _).mp (hker k s)).1 _ _ hf
      simpa [sliceQ, setTwoQ_self] using h
    have hswapB : ∀ (s : Fin L → Fin (mA + 2 * mB)) (k : Fin L) (i : Fin mA) (j : Fin mB),
        s k = pqA i → s ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = pqB j →
        ψ s = α i j * ψ (setTwoQ s k ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ (pqB j) (pqA i)) := by
      intro s k i j h1 h2
      have h := ((mem_opKerQ_perQuadOp_iff mA mB α _).mp (hker k s)).2.1 i j
      simp only [sliceQ] at h
      have hself : setTwoQ s k ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ (pqA i) (pqB j) = s := by
        rw [← h1, ← h2, setTwoQ_self]
      rwa [hself] at h
    have hswapC : ∀ (s : Fin L → Fin (mA + 2 * mB)) (k : Fin L) (i : Fin mA) (j : Fin mB),
        s k = pqA i → s ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = pqC j →
        ψ s = ψ (setTwoQ s k ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ (pqC j) (pqA i)) := by
      intro s k i j h1 h2
      have h := ((mem_opKerQ_perQuadOp_iff mA mB α _).mp (hker k s)).2.2 i j
      simp only [sliceQ] at h
      have hself : setTwoQ s k ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ (pqA i) (pqC j) = s := by
        rw [← h1, ← h2, setTwoQ_self]
      rwa [hself] at h
    -- Step A: Every canonical `pqWord i j u b` vanishes by the `2L`-step ring holonomy!
    have hpqWord_zero : ∀ (i : Fin mA) (j : Fin mB) (u : Fin L) (b : Bool),
        ψ (pqWord i j u b) = 0 := by
      intro i j
      have hstepF : ∀ u : Fin L,
          ψ (pqWord i j u false) = α i j * ψ (pqWord i j ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ true) := by
        intro u
        have h := hswapB (pqWord i j u false) u i j (pqWord_at_u i j u false)
          (by simpa using pqWord_at_succ (by omega) i j u false)
        have hsw := setTwoQ_pqWord_swap hL hodd i j u false
        simpa using hsw ▸ h
      have hstepT : ∀ u : Fin L,
          ψ (pqWord i j u true) = ψ (pqWord i j ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ false) := by
        intro u
        have h := hswapC (pqWord i j u true) u i j (pqWord_at_u i j u true)
          (by simpa using pqWord_at_succ (by omega) i j u true)
        have hsw := setTwoQ_pqWord_swap hL hodd i j u true
        simpa using hsw ▸ h
      have hstep2 : ∀ u : Fin L,
          ψ (pqWord i j u false) = α i j * ψ (pqWord i j ⟨(u.val + 2) % L, Nat.mod_lt _ (by omega)⟩ false) := by
        intro u
        rw [hstepF u, hstepT]
        have heq : (⟨((u.val + 1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(u.val + 2) % L, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        rw [heq]
      have hiter : ∀ (n : ℕ) (u : Fin L),
          ψ (pqWord i j u false) = (α i j) ^ n * ψ (pqWord i j ⟨(u.val + 2 * n) % L, Nat.mod_lt _ (by omega)⟩ false) := by
        intro n
        induction n with
        | zero =>
          intro u
          have heq : (⟨(u.val + 2 * 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = u :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt u.isLt])
          rw [heq, pow_zero, one_mul]
        | succ n ih =>
          intro u
          rw [hstep2 u, ih ⟨(u.val + 2) % L, Nat.mod_lt _ (by omega)⟩]
          have heq : (⟨((u.val + 2) % L + 2 * n) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(u.val + 2 * (n + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring)
          rw [heq, pow_succ', mul_assoc]
      have hzeroF : ∀ u : Fin L, ψ (pqWord i j u false) = 0 := by
        intro u
        have hL_eq := hiter L u
        have heq : (⟨(u.val + 2 * L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = u :=
          Fin.ext (by
            dsimp
            have : u.val + 2 * L = u.val + L * 2 := by ring
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt])
        rw [heq] at hL_eq
        have hfac : (1 - (α i j) ^ L) * ψ (pqWord i j u false) = 0 := by
          calc (1 - (α i j) ^ L) * ψ (pqWord i j u false)
              = ψ (pqWord i j u false) - (α i j) ^ L * ψ (pqWord i j u false) := by ring
            _ = 0 := sub_eq_zero.mpr hL_eq
        have hne1 : 1 - (α i j) ^ L ≠ 0 := sub_ne_zero.mpr (Ne.symm (hnone i j))
        exact (mul_eq_zero.mp hfac).resolve_left hne1
      intro u b
      cases b with
      | false => exact hzeroF u
      | true => rw [hstepT u, hzeroF]
    -- Step B: Any word with `≥ 2` copies of `A` vanishes by induction on cyclic distance!
    have htwo : ∀ (dist : ℕ) (s : Fin L → Fin (mA + 2 * mB)) (u v : Fin L),
        u ≠ v → (v.val + L - u.val) % L = dist →
        isPQA (s u) = true → isPQA (s v) = true → ψ s = 0 := by
      intro dist
      induction dist with
      | zero =>
        intro s u v huv hdist _ _
        exfalso; apply huv; apply Fin.ext
        have hu := u.isLt; have hv := v.isLt
        by_cases hle : u.val ≤ v.val
        · have h1 : v.val + L - u.val = (v.val - u.val) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdist; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hdist; omega
      | succ d ih =>
        intro s u v huv hdist huA hvA
        set u' : Fin L := ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        have huu' : u ≠ u' := (mod_succ_ne (by omega) u).symm
        by_cases hu'A : isPQA (s u') = true
        · refine hforb_zero s u ?_
          have hu'A' : isPQA (s ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true := hu'A
          simp [perQuadForb, huA, hu'A']
        · have hv_ne_u' : v ≠ u' := by
            intro heq; rw [heq] at hvA; exact hu'A hvA
          have hshift : (v.val + L - u'.val) % L = d := by
            have := dist_shift_pred hL u v huv.symm hv_ne_u'
            dsimp only [u'] at this ⊢; omega
          rcases pq_cases (s u) with ⟨i, hsu⟩ | ⟨j, hsu⟩ | ⟨j, hsu⟩
          · rcases pq_cases (s u') with ⟨i', hsu'⟩ | ⟨j', hsu'⟩ | ⟨j', hsu'⟩
            · exfalso; rw [hsu', isPQA_pqA] at hu'A; exact hu'A rfl
            · rw [hswapB s u i j' hsu hsu']
              let s' := setTwoQ s u u' (pqB j') (pqA i)
              have hs'0 : ψ s' = 0 := by
                refine ih s' u' v hv_ne_u'.symm hshift ?_ ?_
                · simp [s', setTwoQ_second _ huu', isPQA_pqA]
                · have : s' v = s v := by simp [s', setTwoQ, huv.symm, hv_ne_u']
                  rw [this]; exact hvA
              rw [hs'0, mul_zero]
            · rw [hswapC s u i j' hsu hsu']
              let s' := setTwoQ s u u' (pqC j') (pqA i)
              refine ih s' u' v hv_ne_u'.symm hshift ?_ ?_
              · simp [s', setTwoQ_second _ huu', isPQA_pqA]
              · have : s' v = s v := by simp [s', setTwoQ, huv.symm, hv_ne_u']
                rw [this]; exact hvA
          · exfalso; rw [hsu, isPQA_pqB] at huA; exact Bool.noConfusion huA
          · exfalso; rw [hsu, isPQA_pqC] at huA; exact Bool.noConfusion huA
    -- Step C: Show `ψ s = 0` for every configuration `s`, contradicting `hψ`.
    apply hψ; funext s; change ψ s = 0
    let S := Finset.univ.filter fun k : Fin L => isPQA (s k) = true
    by_cases hS0 : S.card = 0
    · -- Zero `A`'s: every site is `B` or `C`, so odd ring parity forces a forbidden `(B,B)` or `(C,C)`!
      have hnoA : ∀ k : Fin L, isPQA (s k) = false := by
        intro k
        have hnot : k ∉ S := by rw [Finset.card_eq_zero.mp hS0]; simp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        cases h : isPQA (s k) <;> simp_all
      by_contra hne0
      have halt : ∀ (t : ℕ) (ht : t < L),
          isPQB (s ⟨t, ht⟩) = xor (isPQB (s ⟨0, by omega⟩)) (decide (t % 2 = 1)) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hnf : perQuadForb mA mB (s ⟨t, by omega⟩,
              s ⟨(t + 1) % L, Nat.mod_lt _ (by omega)⟩) = false := by
            cases hf : perQuadForb mA mB (s ⟨t, by omega⟩, s ⟨(t + 1) % L, Nat.mod_lt _ (by omega)⟩) with
            | false => rfl
            | true => exact absurd (hforb_zero s ⟨t, by omega⟩ hf) hne0
          have heq_idx : (⟨(t + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t + 1, ht⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt ht)
          rw [heq_idx] at hnf
          have hnotA1 := hnoA ⟨t, by omega⟩
          have hnotA2 := hnoA ⟨t + 1, ht⟩
          rcases pq_cases (s ⟨t, by omega⟩) with ⟨i, h1⟩ | ⟨j1, h1⟩ | ⟨j1, h1⟩
          · rw [h1, isPQA_pqA] at hnotA1; exact Bool.noConfusion hnotA1
          · rcases pq_cases (s ⟨t + 1, ht⟩) with ⟨i, h2⟩ | ⟨j2, h2⟩ | ⟨j2, h2⟩
            · rw [h2, isPQA_pqA] at hnotA2; exact Bool.noConfusion hnotA2
            · rw [h1, h2] at hnf
              simp [perQuadForb, isPQB_pqB] at hnf
            · rw [h1, isPQB_pqB] at hprev; rw [h2, isPQB_pqC]
              by_cases hp : t % 2 = 1
              · have hp' : (t + 1) % 2 ≠ 1 := by omega
                cases h0 : isPQB (s ⟨0, by omega⟩) <;> simp [h0, hp, hp'] at hprev ⊢
              · have hp' : (t + 1) % 2 = 1 := by omega
                cases h0 : isPQB (s ⟨0, by omega⟩) <;> simp [h0, hp, hp'] at hprev ⊢
          · rcases pq_cases (s ⟨t + 1, ht⟩) with ⟨i, h2⟩ | ⟨j2, h2⟩ | ⟨j2, h2⟩
            · rw [h2, isPQA_pqA] at hnotA2; exact Bool.noConfusion hnotA2
            · rw [h1, isPQB_pqC] at hprev; rw [h2, isPQB_pqB]
              by_cases hp : t % 2 = 1
              · have hp' : (t + 1) % 2 ≠ 1 := by omega
                cases h0 : isPQB (s ⟨0, by omega⟩) <;> simp [h0, hp, hp'] at hprev ⊢
              · have hp' : (t + 1) % 2 = 1 := by omega
                cases h0 : isPQB (s ⟨0, by omega⟩) <;> simp [h0, hp, hp'] at hprev ⊢
            · rw [h1, h2] at hnf
              simp [perQuadForb, isPQC_pqC] at hnf
      have hlast := halt (L - 1) (by omega)
      have hev_last : (L - 1) % 2 = 0 := by omega
      simp [hev_last] at hlast
      have hwrap_idx : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
      apply hne0
      refine hforb_zero s ⟨L - 1, by omega⟩ ?_
      rw [hwrap_idx]
      have hnotA0 := hnoA ⟨0, by omega⟩
      have hnotAL := hnoA ⟨L - 1, by omega⟩
      rcases pq_cases (s ⟨0, by omega⟩) with ⟨i, h0⟩ | ⟨j0, h0⟩ | ⟨j0, h0⟩
      · rw [h0, isPQA_pqA] at hnotA0; exact Bool.noConfusion hnotA0
      · rcases pq_cases (s ⟨L - 1, by omega⟩) with ⟨i, hL1⟩ | ⟨jL, hL1⟩ | ⟨jL, hL1⟩
        · rw [hL1, isPQA_pqA] at hnotAL; exact Bool.noConfusion hnotAL
        · rw [h0, hL1]; simp [perQuadForb, isPQB_pqB]
        · rw [h0, hL1, isPQB_pqB, isPQB_pqC] at hlast; exact Bool.noConfusion hlast
      · rcases pq_cases (s ⟨L - 1, by omega⟩) with ⟨i, hL1⟩ | ⟨jL, hL1⟩ | ⟨jL, hL1⟩
        · rw [hL1, isPQA_pqA] at hnotAL; exact Bool.noConfusion hnotAL
        · rw [h0, hL1, isPQB_pqB, isPQB_pqC] at hlast; exact Bool.noConfusion hlast
        · rw [h0, hL1]; simp [perQuadForb, isPQC_pqC]
    · by_cases hS1 : S.card = 1
      · -- Exactly one `A`: either some non-`A` bond is forbidden (`ψ s = 0`), or `s = pqWord i j u b`!
        obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp hS1
        have huA : isPQA (s u) = true := by
          have : u ∈ S := by rw [hSu]; simp
          exact (Finset.mem_filter.mp this).2
        have hother : ∀ k : Fin L, k ≠ u → isPQA (s k) = false := by
          intro k hku
          have hnot : k ∉ S := by rw [hSu]; simp [hku]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          cases h : isPQA (s k) <;> simp_all
        rcases pq_cases (s u) with ⟨i, hsu⟩ | ⟨j, hsu⟩ | ⟨j, hsu⟩
        · by_contra hne0
          let u1 : Fin L := ⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩
          have hu1_ne : u1 ≠ u := mod_succ_ne (by omega) u
          have hu1_notA := hother u1 hu1_ne
          -- Extract sector `j` and phase `b` from `s u1`.
          have hex_jb : ∃ (j : Fin mB) (b : Bool), s u1 = if b then pqC j else pqB j := by
            rcases pq_cases (s u1) with ⟨i', h1⟩ | ⟨j', h1⟩ | ⟨j', h1⟩
            · rw [h1] at hu1_notA; simp [isPQA, pqA, i'.isLt] at hu1_notA
            · exact ⟨j', false, by simp [h1]⟩
            · exact ⟨j', true, by simp [h1]⟩
          obtain ⟨j, b, hsu1⟩ := hex_jb
          have hmatch : ∀ (t : ℕ) (ht1 : 1 ≤ t) (htL : t < L),
              s ⟨(u.val + t) % L, Nat.mod_lt _ (by omega)⟩ =
                pqWord i j u b ⟨(u.val + t) % L, Nat.mod_lt _ (by omega)⟩ := by
            intro t
            induction t with
            | zero => intro ht1 _; omega
            | succ t ih =>
              intro _ htL
              by_cases ht0 : t = 0
              · subst ht0
                have h1 : (⟨(u.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = u1 := rfl
                rw [h1, hsu1, pqWord_at_succ (by omega)]
              · have hprev := ih (by omega) (by omega)
                let kt : Fin L := ⟨(u.val + t) % L, Nat.mod_lt _ (by omega)⟩
                let kt1 : Fin L := ⟨(u.val + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩
                have hstep_idx : (⟨(kt.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = kt1 :=
                  Fin.ext (by dsimp [kt, kt1]; exact mod_add_one_step u.val t L)
                have hnf : perQuadForb mA mB (s kt, s kt1) = false := by
                  rw [← hstep_idx]
                  cases hf : perQuadForb mA mB (s kt, s ⟨(kt.val + 1) % L, Nat.mod_lt _ (by omega)⟩) with
                  | false => rfl
                  | true => exact absurd (hforb_zero s kt hf) hne0
                have hkt_ne : kt ≠ u := by
                  intro heq
                  have hv := congr_arg Fin.val heq; dsimp [kt] at hv
                  have hu := u.isLt
                  by_cases hlt : u.val + t < L
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · have hsub : u.val + t - L < L := by omega
                    have hadd : u.val + t = (u.val + t - L) + L := by omega
                    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hv; omega
                have hkt1_ne : kt1 ≠ u := by
                  intro heq
                  have hv := congr_arg Fin.val heq; dsimp [kt1] at hv
                  have hu := u.isLt
                  by_cases hlt : u.val + (t + 1) < L
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · have hsub : u.val + (t + 1) - L < L := by omega
                    have hadd : u.val + (t + 1) = (u.val + (t + 1) - L) + L := by omega
                    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hv; omega
                have hdist_kt : (kt.val + L - u.val) % L = t := by
                  dsimp [kt]; have hu := u.isLt
                  by_cases hlt : u.val + t < L
                  · rw [Nat.mod_eq_of_lt hlt]
                    have : u.val + t + L - u.val = t + L := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · have hsub : u.val + t - L < L := by omega
                    have hadd : u.val + t = (u.val + t - L) + L := by omega
                    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                    have : u.val + t - L + L - u.val = t := by omega
                    rw [this, Nat.mod_eq_of_lt (by omega)]
                have hdist_kt1 : (kt1.val + L - u.val) % L = t + 1 := by
                  dsimp [kt1]; have hu := u.isLt
                  by_cases hlt : u.val + (t + 1) < L
                  · rw [Nat.mod_eq_of_lt hlt]
                    have : u.val + (t + 1) + L - u.val = (t + 1) + L := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · have hsub : u.val + (t + 1) - L < L := by omega
                    have hadd : u.val + (t + 1) = (u.val + (t + 1) - L) + L := by omega
                    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                    have : u.val + (t + 1) - L + L - u.val = t + 1 := by omega
                    rw [this, Nat.mod_eq_of_lt (by omega)]
                have hkt1_notA := hother kt1 hkt1_ne
                change s kt = pqWord i j u b kt at hprev
                change s kt1 = pqWord i j u b kt1
                unfold pqWord at hprev ⊢
                simp only [hkt_ne, hkt1_ne, ↓reduceIte, hdist_kt, hdist_kt1] at hprev ⊢
                rcases pq_cases (s kt1) with ⟨i', h2⟩ | ⟨j2, h2⟩ | ⟨j2, h2⟩
                · rw [h2, isPQA_pqA] at hkt1_notA; exact Bool.noConfusion hkt1_notA
                · rw [hprev, h2] at hnf
                  by_cases hx : xor (decide (t % 2 = 1)) b = true
                  · simp only [hx, ↓reduceIte] at hnf
                    simp [perQuadForb, isPQB_pqB] at hnf
                  · have hxf : xor (decide (t % 2 = 1)) b = false := by
                      cases h : xor (decide (t % 2 = 1)) b <;> simp_all
                    simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hnf
                    have hj_eq : j2 = j := by
                      by_contra hne_j
                      have hne_val : j.val ≠ j2.val := fun h => hne_j (Fin.ext h.symm)
                      simp [perQuadForb, isPQC_pqC, isPQB_pqB, pqBIdx_pqC, pqBIdx_pqB, hne_val] at hnf
                    subst hj_eq
                    have hx1 : xor (decide ((t + 1) % 2 = 1)) b = true := by
                      by_cases hp : t % 2 = 1
                      · have hp' : (t + 1) % 2 ≠ 1 := by omega
                        cases b <;> simp [hp, hp'] at hxf ⊢
                      · have hp' : (t + 1) % 2 = 1 := by omega
                        cases b <;> simp [hp, hp'] at hxf ⊢
                    simp [h2, hx1]
                · rw [hprev, h2] at hnf
                  by_cases hx : xor (decide (t % 2 = 1)) b = true
                  · simp only [hx, ↓reduceIte] at hnf
                    have hj_eq : j2 = j := by
                      by_contra hne_j
                      have hne_val : j.val ≠ j2.val := fun h => hne_j (Fin.ext h.symm)
                      simp [perQuadForb, isPQB_pqB, isPQC_pqC, pqBIdx_pqB, pqBIdx_pqC, hne_val] at hnf
                    subst hj_eq
                    have hx1 : xor (decide ((t + 1) % 2 = 1)) b = false := by
                      by_cases hp : t % 2 = 1
                      · have hp' : (t + 1) % 2 ≠ 1 := by omega
                        cases b <;> simp [hp, hp'] at hx ⊢
                      · have hp' : (t + 1) % 2 = 1 := by omega
                        cases b <;> simp [hp, hp'] at hx ⊢
                    simp [h2, hx1]
                  · have hxf : xor (decide (t % 2 = 1)) b = false := by
                      cases h : xor (decide (t % 2 = 1)) b <;> simp_all
                    simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hnf
                    simp [perQuadForb, isPQC_pqC] at hnf
          have hs_eq : s = pqWord i j u b := by
            funext k
            by_cases hku : k = u
            · subst hku; rw [hsu, pqWord_at_u]
            · let dist := (k.val + L - u.val) % L
              have hdist_lt : dist < L := Nat.mod_lt _ (by omega)
              have hdist_pos : 1 ≤ dist := by
                by_contra h0
                have hdz : dist = 0 := by omega
                apply hku; apply Fin.ext
                have hu := u.isLt; have hk := k.isLt
                by_cases hle : u.val ≤ k.val
                · have h1 : k.val + L - u.val = (k.val - u.val) + L := by omega
                  dsimp [dist] at hdz; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdz; omega
                · dsimp [dist] at hdz; rw [Nat.mod_eq_of_lt (by omega)] at hdz; omega
              have hk_eq : (⟨(u.val + dist) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = k := by
                apply Fin.ext; dsimp [dist]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have hu := u.isLt; have hk := k.isLt
                have : u.val + (k.val + L - u.val) = k.val + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
              have hm := hmatch dist hdist_pos hdist_lt
              rwa [hk_eq] at hm
          exact hne0 (hs_eq ▸ hpqWord_zero i j u b)
        · rw [hsu, isPQA_pqB] at huA; exact Bool.noConfusion huA
        · rw [hsu, isPQA_pqC] at huA; exact Bool.noConfusion huA
      · -- `2 ≤ S.card`: extract two distinct `A` positions and invoke `htwo`.
        have hgt1 : 1 < S.card := by omega
        obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp hgt1
        exact htwo ((v.val + L - u.val) % L) s u v huv rfl
          (Finset.mem_filter.mp huS).2 (Finset.mem_filter.mp hvS).2
  · -- Completeness: given `(α i j) ^ L = 1`, construct the explicit `2L`-term ring ground state!
    rintro ⟨i, j, hpow⟩
    let ω : ℂ := (α i j) ^ ((L + 1) / 2)
    have hω2 : ω ^ 2 = α i j := by
      dsimp [ω]
      rw [← pow_mul]
      have hmul : (L + 1) / 2 * 2 = L + 1 := by omega
      rw [hmul, pow_succ, hpow, one_mul]
    have hωL : ω ^ L = 1 := by
      dsimp [ω]
      rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
    have hω_ne : ω ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hωL; exact zero_ne_one hωL
    have hωinvL : (ω⁻¹) ^ L = 1 := by rw [inv_pow, hωL, inv_one]
    have hωinv_succ : ∀ k : Fin L, (ω⁻¹) ^ ((k.val + 1) % L) = ω⁻¹ * (ω⁻¹) ^ k.val := by
      intro k
      have hk := k.isLt
      by_cases hlt : k.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, pow_succ']
      · have heq : k.val + 1 = L := by omega
        rw [heq, Nat.mod_self, pow_zero]
        have h1 : ω⁻¹ * (ω⁻¹) ^ k.val = (ω⁻¹) ^ L := by rw [← pow_succ', heq]
        rw [h1, hωinvL]
    let ψ : QState (mA + 2 * mB) (Fin L) := fun s =>
      ∑ u : Fin L,
        ((if s = pqWord i j u false then ω * (ω⁻¹) ^ u.val else 0) +
         (if s = pqWord i j u true then (ω⁻¹) ^ u.val else 0))
    have hψ_eval : ∀ (u : Fin L) (b : Bool),
        ψ (pqWord i j u b) = if b then (ω⁻¹) ^ u.val else ω * (ω⁻¹) ^ u.val := by
      intro u b
      dsimp only [ψ]
      rw [Finset.sum_eq_single u]
      · cases b with
        | false =>
          have hne : pqWord i j u false ≠ pqWord i j u true := fun h =>
            Bool.noConfusion (pqWord_inj (by omega) h).2
          simp [hne]
        | true =>
          have hne : pqWord i j u true ≠ pqWord i j u false := fun h =>
            Bool.noConfusion (pqWord_inj (by omega) h).2
          simp [hne]
      · intro u' _ hu'
        have h1 : pqWord i j u b ≠ pqWord i j u' false := fun h =>
          hu' (pqWord_inj (by omega) h).1.symm
        have h2 : pqWord i j u b ≠ pqWord i j u' true := fun h =>
          hu' (pqWord_inj (by omega) h).1.symm
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hψ_zero_other : ∀ s : Fin L → Fin (mA + 2 * mB),
        (∀ u b, s ≠ pqWord i j u b) → ψ s = 0 := by
      intro s hne
      dsimp only [ψ]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hne u false, hne u true]
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      have h := congr_fun h0 (pqWord i j ⟨0, by omega⟩ true)
      rw [hψ_eval] at h
      simp at h
    refine ⟨ψ, hψ_ne, fun k => ?_⟩
    set k' : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne : k ≠ k' := (mod_succ_ne (by omega) k).symm
    rw [applyTwoSiteQ_eq_zero_iff (perQuadOp mA mB α) hne]
    intro t
    rw [mem_opKerQ_perQuadOp_iff]
    refine ⟨fun a x hforb => ?_, fun i' j' => ?_, fun i' j' => ?_⟩
    · -- Forbidden pair: cannot equal any `pqWord i j u b`!
      refine hψ_zero_other _ fun u b heq => ?_
      have ha : a = pqWord i j u b k := by
        have := congr_fun heq k; simpa [setTwoQ_first] using this
      have hx : x = pqWord i j u b k' := by
        have := congr_fun heq k'; simpa [setTwoQ_second _ hne] using this
      rw [ha, hx] at hforb
      have hfl := perQuadForb_pqWord_false hL hodd i j u k b
      rw [hfl] at hforb
      exact Bool.noConfusion hforb
    · -- Swap `(A_{i'}, B_{j'}) ↔ (B_{j'}, A_{i'})`!
      simp only [sliceQ]
      by_cases hmatch : i' = i ∧ j' = j ∧ setTwoQ t k k' (pqA i) (pqB j) = pqWord i j k false
      · rcases hmatch with ⟨hi', hj', hL1⟩
        subst i'; subst j'
        have hR1 : setTwoQ t k k' (pqB j) (pqA i) = pqWord i j k' true := by
          rw [← setTwoQ_overwrite t k k' (pqA i) (pqB j) (pqB j) (pqA i), hL1]
          simpa using setTwoQ_pqWord_swap hL hodd i j k false
        rw [hL1, hR1, hψ_eval, hψ_eval]
        have hk'_pow : (ω⁻¹) ^ k'.val = ω⁻¹ * (ω⁻¹) ^ k.val := hωinv_succ k
        simp only [Bool.false_eq_true, ↓reduceIte, hk'_pow, ← hω2]
        rw [pow_two, mul_assoc, ← mul_assoc ω ω⁻¹, mul_inv_cancel₀ hω_ne, one_mul]
      · have hL0 : ψ (setTwoQ t k k' (pqA i') (pqB j')) = 0 := by
          refine hψ_zero_other _ fun u b heq => hmatch ?_
          have hk_eq := congr_fun heq k
          rw [setTwoQ_first] at hk_eq
          have hu : u = k := by
            by_contra hku
            unfold pqWord at hk_eq
            have hku' : k ≠ u := fun h => hku h.symm
            simp only [hku', ↓reduceIte] at hk_eq
            split_ifs at hk_eq
            · exact pqA_ne_pqB i' j hk_eq
            · exact pqA_ne_pqC i' j hk_eq
          subst hu
          rw [pqWord_at_u] at hk_eq
          have hi' : i' = i := pqA_inj hk_eq
          subst i'
          have hk'_eq := congr_fun heq k'
          rw [setTwoQ_second _ hne, pqWord_at_succ (by omega)] at hk'_eq
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hk'_eq
            have hj' : j' = j := pqB_inj hk'_eq
            subst j'
            exact ⟨rfl, rfl, heq⟩
          | true =>
            simp only [↓reduceIte] at hk'_eq
            exact (pqB_ne_pqC j' j hk'_eq).elim
        have hR0 : ψ (setTwoQ t k k' (pqB j') (pqA i')) = 0 := by
          refine hψ_zero_other _ fun u b heq => hmatch ?_
          have hk'_eq := congr_fun heq k'
          rw [setTwoQ_second _ hne] at hk'_eq
          have hu : u = k' := by
            by_contra hku
            unfold pqWord at hk'_eq
            have hku' : k' ≠ u := fun h => hku h.symm
            simp only [hku', ↓reduceIte] at hk'_eq
            split_ifs at hk'_eq
            · exact pqA_ne_pqB i' j hk'_eq
            · exact pqA_ne_pqC i' j hk'_eq
          rw [hu, pqWord_at_u] at hk'_eq
          have hi' : i' = i := pqA_inj hk'_eq
          subst i'
          have hk_eq := congr_fun heq k
          rw [setTwoQ_first, hu, pqWord_at_pred (by omega) hodd] at hk_eq
          cases b with
          | true =>
            simp only [↓reduceIte] at hk_eq
            have hj' : j' = j := pqB_inj hk_eq
            subst j'
            have hsw : setTwoQ (pqWord i j k false) k k' (pqB j) (pqA i) = pqWord i j k' true := by
              simpa using setTwoQ_pqWord_swap hL hodd i j k false
            have hback : setTwoQ (pqWord i j k' true) k k' (pqA i) (pqB j) = pqWord i j k false := by
              rw [← hsw, setTwoQ_overwrite]
              have h1 := pqWord_at_u i j k false
              have h2 := pqWord_at_succ (by omega) i j k false
              simp only [Bool.false_eq_true, ↓reduceIte] at h2
              rw [← h1, ← h2, setTwoQ_self]
            refine ⟨rfl, rfl, ?_⟩
            rw [← setTwoQ_overwrite t k k' (pqB j) (pqA i) (pqA i) (pqB j), heq, hu, hback]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hk_eq
            exact (pqB_ne_pqC j' j hk_eq).elim
        rw [hL0, hR0, mul_zero]
    · -- Swap `(A_{i'}, C_{j'}) ↔ (C_{j'}, A_{i'})`!
      simp only [sliceQ]
      by_cases hmatch : i' = i ∧ j' = j ∧ setTwoQ t k k' (pqA i) (pqC j) = pqWord i j k true
      · rcases hmatch with ⟨hi', hj', hL1⟩
        subst i'; subst j'
        have hR1 : setTwoQ t k k' (pqC j) (pqA i) = pqWord i j k' false := by
          rw [← setTwoQ_overwrite t k k' (pqA i) (pqC j) (pqC j) (pqA i), hL1]
          simpa using setTwoQ_pqWord_swap hL hodd i j k true
        rw [hL1, hR1, hψ_eval, hψ_eval]
        have hk'_pow : (ω⁻¹) ^ k'.val = ω⁻¹ * (ω⁻¹) ^ k.val := hωinv_succ k
        simp only [Bool.false_eq_true, ↓reduceIte, hk'_pow]
        rw [← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul]
      · have hL0 : ψ (setTwoQ t k k' (pqA i') (pqC j')) = 0 := by
          refine hψ_zero_other _ fun u b heq => hmatch ?_
          have hk_eq := congr_fun heq k
          rw [setTwoQ_first] at hk_eq
          have hu : u = k := by
            by_contra hku
            unfold pqWord at hk_eq
            have hku' : k ≠ u := fun h => hku h.symm
            simp only [hku', ↓reduceIte] at hk_eq
            split_ifs at hk_eq
            · exact pqA_ne_pqB i' j hk_eq
            · exact pqA_ne_pqC i' j hk_eq
          subst hu
          rw [pqWord_at_u] at hk_eq
          have hi' : i' = i := pqA_inj hk_eq
          subst i'
          have hk'_eq := congr_fun heq k'
          rw [setTwoQ_second _ hne, pqWord_at_succ (by omega)] at hk'_eq
          cases b with
          | true =>
            simp only [↓reduceIte] at hk'_eq
            have hj' : j' = j := pqC_inj hk'_eq
            subst j'
            exact ⟨rfl, rfl, heq⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hk'_eq
            exact (pqB_ne_pqC j j' hk'_eq.symm).elim
        have hR0 : ψ (setTwoQ t k k' (pqC j') (pqA i')) = 0 := by
          refine hψ_zero_other _ fun u b heq => hmatch ?_
          have hk'_eq := congr_fun heq k'
          rw [setTwoQ_second _ hne] at hk'_eq
          have hu : u = k' := by
            by_contra hku
            unfold pqWord at hk'_eq
            have hku' : k' ≠ u := fun h => hku h.symm
            simp only [hku', ↓reduceIte] at hk'_eq
            split_ifs at hk'_eq
            · exact pqA_ne_pqB i' j hk'_eq
            · exact pqA_ne_pqC i' j hk'_eq
          rw [hu, pqWord_at_u] at hk'_eq
          have hi' : i' = i := pqA_inj hk'_eq
          subst i'
          have hk_eq := congr_fun heq k
          rw [setTwoQ_first, hu, pqWord_at_pred (by omega) hodd] at hk_eq
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hk_eq
            have hj' : j' = j := pqC_inj hk_eq
            subst j'
            have hsw : setTwoQ (pqWord i j k true) k k' (pqC j) (pqA i) = pqWord i j k' false := by
              simpa using setTwoQ_pqWord_swap hL hodd i j k true
            have hback : setTwoQ (pqWord i j k' false) k k' (pqA i) (pqC j) = pqWord i j k true := by
              rw [← hsw, setTwoQ_overwrite]
              have h1 := pqWord_at_u i j k true
              have h2 := pqWord_at_succ (by omega) i j k true
              simp only [↓reduceIte] at h2
              rw [← h1, ← h2, setTwoQ_self]
            refine ⟨rfl, rfl, ?_⟩
            rw [← setTwoQ_overwrite t k k' (pqC j) (pqA i) (pqA i) (pqC j), heq, hu, hback]
          | true =>
            simp only [↓reduceIte] at hk_eq
            exact (pqB_ne_pqC j j' hk_eq.symm).elim
        rw [hL0, hR0]

private lemma perQuad_prod_eq (d : ℕ) (hd : 3 ≤ d) :
    (d - 2 * ((d + 1) / 4)) * ((d + 1) / 4) = d * d / 8 := by
  set q := d / 4
  set r := d % 4
  have hd_eq : d = 4 * q + r := (Nat.div_add_mod d 4).symm
  have hr : r < 4 := Nat.mod_lt d (by omega)
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 | hr3
  · rw [hd_eq, hr0, add_zero]
    have hdiv : (4 * q + 1) / 4 = q := by omega
    rw [hdiv]
    have hsub : 4 * q - 2 * q = 2 * q := by omega
    rw [hsub]
    have hmul : 4 * q * (4 * q) = 8 * (2 * q * q) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
  · rw [hd_eq, hr1]
    have hdiv : (4 * q + 1 + 1) / 4 = q := by omega
    rw [hdiv]
    have hsub : 4 * q + 1 - 2 * q = 2 * q + 1 := by omega
    rw [hsub]
    have hmul : (4 * q + 1) * (4 * q + 1) = 1 + 8 * (2 * q * q + q) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; norm_num; ring
  · rw [hd_eq, hr2]
    have hdiv : (4 * q + 2 + 1) / 4 = q := by omega
    rw [hdiv]
    have hsub : 4 * q + 2 - 2 * q = 2 * q + 2 := by omega
    rw [hsub]
    have hmul : (4 * q + 2) * (4 * q + 2) = 4 + 8 * (2 * q * q + 2 * q) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; norm_num; ring
  · rw [hd_eq, hr3]
    have hdiv : (4 * q + 3 + 1) / 4 = q + 1 := by omega
    rw [hdiv]
    have hsub : 4 * q + 3 - 2 * (q + 1) = 2 * q + 1 := by omega
    rw [hsub]
    have hmul : (4 * q + 3) * (4 * q + 3) = 1 + 8 * (2 * q * q + 3 * q + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; norm_num; ring

private lemma qudit_1d_periodic_superquadratic_aux {mA mB : ℕ} (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) :
    let P := Nat.nth Nat.Prime (mA * mB + 1)
    ∃ h : TwoQuditOp (mA + 2 * mB), h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L < P → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h P := by
  intro P
  let α : Fin mA → Fin mB → ℂ := fun i j =>
    cycPhase (Nat.nth Nat.Prime (i.val * mB + j.val + 1))
  have hinf : Set.Infinite {p : ℕ | Nat.Prime p} := Nat.infinite_setOfPred_prime
  have hnth_prime : ∀ n : ℕ, Nat.Prime (Nat.nth Nat.Prime n) := fun n =>
    Nat.nth_mem_of_infinite hinf n
  have hnth_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hp0 : Nat.nth Nat.Prime 0 = 2 := by
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    simpa [hc] using Nat.nth_count (by decide : Nat.Prime 2)
  have hodd_gt : ∀ n : ℕ, 1 ≤ n → 3 ≤ Nat.nth Nat.Prime n ∧ Nat.nth Nat.Prime n % 2 = 1 := by
    intro n hn
    have hgt2 : 2 < Nat.nth Nat.Prime n := by rw [← hp0]; exact hnth_mono (by omega)
    have hp := hnth_prime n
    have hne2 : Nat.nth Nat.Prime n ≠ 2 := by omega
    refine ⟨by omega, ?_⟩
    rcases hp.eq_two_or_odd with h | h
    · exact (hne2 h).elim
    · exact h
  have hmAB_pos : 1 ≤ mA * mB := Nat.mul_pos hmA hmB
  have hP_prime : Nat.Prime P := hnth_prime (mA * mB + 1)
  have hP_ge3 : 3 ≤ P := (hodd_gt (mA * mB + 1) (by omega)).1
  have hP_odd : P % 2 = 1 := (hodd_gt (mA * mB + 1) (by omega)).2
  refine ⟨perQuadOp mA mB α, posSemidef_perQuadOp mA mB α,
    isFF1DOpenQ_perQuadOp_all hmB α, ?_, ?_⟩
  · intro L hL2 hLP
    by_cases hev : L % 2 = 0
    · exact isFF1DPeriodicQ_perQuadOp_even hmB α hL2 hev
    · have hodd : L % 2 = 1 := by omega
      have hL3 : 3 ≤ L := by omega
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
      have hr_le : r ≤ L := Nat.le_of_dvd (by omega) hr_dvd
      have hr_ltP : r < P := lt_of_le_of_lt hr_le hLP
      have hr_ne2 : r ≠ 2 := by
        intro h2; subst h2; obtain ⟨m, hm⟩ := hr_dvd; omega
      have hr_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr_prime
      have hc_lt : Nat.count Nat.Prime r < mA * mB + 1 := by
        by_contra hge
        have hle : P ≤ r := by rw [← hr_eq]; exact hnth_mono.monotone (by omega)
        omega
      have hc_pos : 1 ≤ Nat.count Nat.Prime r := by
        by_contra h0
        have hc0 : Nat.count Nat.Prime r = 0 := by omega
        rw [hc0, hp0] at hr_eq; exact hr_ne2 hr_eq.symm
      let idx := Nat.count Nat.Prime r - 1
      have hidx_lt : idx < mA * mB := by omega
      have hi_lt : idx / mB < mA := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
      let i : Fin mA := ⟨idx / mB, hi_lt⟩
      let j : Fin mB := ⟨idx % mB, Nat.mod_lt idx (by omega)⟩
      have hij : i.val * mB + j.val + 1 = Nat.count Nat.Prime r := by
        dsimp [i, j]
        have hdm : mB * (idx / mB) + idx % mB = idx := Nat.div_add_mod idx mB
        have hcomm : idx / mB * mB = mB * (idx / mB) := Nat.mul_comm _ _
        omega
      rw [isFF1DPeriodicQ_perQuadOp_odd_iff α hL3 hodd]
      refine ⟨i, j, ?_⟩
      dsimp [α]
      rw [hij, hr_eq]
      exact (cycPhase_pow_eq_one_iff (by have := hr_prime.two_le; omega) L).mpr hr_dvd
  · rw [isFF1DPeriodicQ_perQuadOp_odd_iff α hP_ge3 hP_odd]
    rintro ⟨i, j, hpow⟩
    dsimp [α] at hpow
    have hidx_lt : i.val * mB + j.val < mA * mB := by
      have hi := i.isLt; have hj := j.isLt
      have hle : (i.val + 1) * mB ≤ mA * mB := Nat.mul_le_mul_right mB (by omega)
      have hexp : (i.val + 1) * mB = i.val * mB + mB := by ring
      omega
    set r := Nat.nth Nat.Prime (i.val * mB + j.val + 1)
    have hr3 : 3 ≤ r := (hodd_gt (i.val * mB + j.val + 1) (by omega)).1
    have hr_ltP : r < P := hnth_mono (by omega)
    have hdvd : r ∣ P := (cycPhase_pow_eq_one_iff (by omega) P).mp hpow
    rcases (Nat.dvd_prime hP_prime).mp hdvd with hr1 | hrP <;> omega

/-- **Flagship Bonus Theorem (Arbitrary-`d` Superquadratic `Ω(d² log d)` 1D Periodic Quantum Lower Bound)**:
    For EVERY local dimension `d ≥ 3`, let `P := Nat.nth Nat.Prime (d * d / 8 + 1) = Ω(d² log d)`.
    There exists an explicit PSD two-qudit interaction `h : TwoQuditOp d` such that:
    1. `∀ L : ℕ, IsFF1DOpenQ h L` (infinite 1D open-vs-periodic separation);
    2. `∀ L : ℕ, 2 ≤ L → L < P → IsFF1DPeriodicQ h L`;
    3. `¬ IsFF1DPeriodicQ h P`. -/
theorem qudit_1d_periodic_superquadratic_lower (d : ℕ) (hd : 3 ≤ d) :
    let P := Nat.nth Nat.Prime (d * d / 8 + 1)
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L < P → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h P := by
  set mB := (d + 1) / 4
  set mA := d - 2 * mB
  have hmB : 1 ≤ mB := by dsimp [mB]; omega
  have hmA : 1 ≤ mA := by dsimp [mA, mB]; omega
  have hprod : mA * mB = d * d / 8 := perQuad_prod_eq d hd
  have hdim : mA + 2 * mB = d := by dsimp [mA, mB]; omega
  dsimp only
  rw [← hprod]
  clear_value mA mB
  subst hdim
  exact qudit_1d_periodic_superquadratic_aux hmA hmB

/-- Concrete milestone: at `d = 8`, `Nat.nth Nat.Prime (8 * 8 / 8 + 1) = Nat.nth Nat.Prime 9 = 29`,
    proving 1D periodic cutoff `≥ 29` with infinite 1D open-vs-periodic separation! -/
theorem qudit_1d_periodic_d8_ge_29 :
    ∃ h : TwoQuditOp 8, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 28 → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h 29 := by
  have h29 : Nat.nth Nat.Prime (8 * 8 / 8 + 1) = 29 := by
    have hcount : Nat.count Nat.Prime 29 = 9 := by decide
    have h29p : Nat.Prime 29 := by decide
    simpa [hcount] using Nat.nth_count h29p
  obtain ⟨h, hpsd, hopen, hff, hfr⟩ := qudit_1d_periodic_superquadratic_lower 8 (by omega)
  rw [h29] at hff hfr
  exact ⟨h, hpsd, hopen, fun L h2 h28 => hff L h2 (by omega), hfr⟩

/-- Concrete milestone: at `d = 12`, `Nat.nth Nat.Prime (12 * 12 / 8 + 1) = Nat.nth Nat.Prime 19 = 71`,
    proving 1D periodic cutoff `≥ 71` (5.5× higher than the prior `d = 12 ≥ 13` record)! -/
theorem qudit_1d_periodic_d12_ge_71 :
    ∃ h : TwoQuditOp 12, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 70 → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h 71 := by
  have h71 : Nat.nth Nat.Prime (12 * 12 / 8 + 1) = 71 := by
    have hcount : Nat.count Nat.Prime 71 = 19 := by decide
    have h71p : Nat.Prime 71 := by decide
    simpa [hcount] using Nat.nth_count h71p
  obtain ⟨h, hpsd, hopen, hff, hfr⟩ := qudit_1d_periodic_superquadratic_lower 12 (by omega)
  rw [h71] at hff hfr
  exact ⟨h, hpsd, hopen, fun L h2 h70 => hff L h2 (by omega), hfr⟩

end PU2
