module

public import PU2.BosonicUpper

@[expose] public section


/-!
# PU2.FermionicAllGeom: Complete Exact Cutoffs for All Fermionic (Antisymmetric) Hamiltonians

Completes the exact arbitrary-`d` cutoff characterization for EVERY antisymmetric (fermionic)
nearest-neighbour two-qudit interaction `h` (`ker h ⊆ ∧²(ℂ^d)`) across ALL FOUR lattice geometries,
matching `PU2.BosonicUpper` with an even stronger universal frustration property (no product states
exist in `∧²(ℂ^d)`, so EVERY antisymmetric interaction is automatically frustrated at or above
the exact threshold):

1. **1D Open Fermionic Cutoff `= d + 1`** (`∀ d ≥ 1`):
   `antisym_1d_open_cutoff_exact` — every antisymmetric `h` is frustrated at ALL `L ≥ d + 1`,
   while `fermionOp d ⪰ 0` is FF at ALL `L ≤ d`.
2. **1D Periodic Fermionic Cutoff `= d + 1`** (`∀ d ≥ 2`):
   `antisym_1d_periodic_cutoff_exact` — every antisymmetric `h` is frustrated on ALL rings `L ≥ d + 1`,
   while `fermionOp d ⪰ 0` is FF on ALL rings `2 ≤ L ≤ d`.
3. **2D Open Fermionic Cutoff `= ⌈√(d + 1)⌉`** (`∀ d ≥ 1`, exact threshold `L² ≥ d + 1`):
   `antisym_2d_open_cutoff_exact` — every isotropic antisymmetric `(h, h)` is frustrated on ALL
   `L × L` grids with `L² ≥ d + 1`, while `(fermionOp d, fermionOp d)` is FF whenever `L² ≤ d`.
4. **2D Periodic Fermionic Cutoff `= ⌈√(d + 1)⌉`** (`∀ d ≥ 1`, exact threshold `L² ≥ d + 1` for `L ≥ 2`):
   `antisym_2d_periodic_cutoff_exact` — every isotropic antisymmetric `(h, h)` is frustrated on ALL
   `L × L` tori with `2 ≤ L` and `L² ≥ d + 1`, while `(fermionOp d, fermionOp d)` is FF whenever
   `2 ≤ L` and `L² ≤ d`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Universal Slater-Determinant Ground State on Any Finite Site Set `|V| ≤ d` -/

open Classical in
/-- Slater determinant state on an arbitrary site set `V` equipped with `e : V ≃ Fin k` (`k ≤ d`),
    supported on injective configurations taking values in `{0, ..., k - 1}`. -/
noncomputable def slaterStateV {d k : ℕ} {V : Type*} (e : V ≃ Fin k) : QState d V :=
  fun s =>
    if h : Function.Injective s ∧ ∀ v : V, (s v).val < k then
      ((Equiv.Perm.sign
        (Equiv.ofBijective (fun j : Fin k => (⟨(s (e.symm j)).val, h.2 (e.symm j)⟩ : Fin k))
          ((Finite.injective_iff_bijective).mp fun j₁ j₂ heq => by
            have hv := congr_arg Fin.val heq
            exact e.symm.injective (h.1 (Fin.ext hv)))) : ℤ) : ℂ)
    else 0

lemma slaterStateV_ne_zero {d k : ℕ} {V : Type*} (e : V ≃ Fin k) (hk : k ≤ d) :
    slaterStateV (d := d) e ≠ 0 := by
  intro h0
  let s₀ : V → Fin d := fun v => ⟨(e v).val, by have := (e v).isLt; omega⟩
  have hs₀ : Function.Injective s₀ ∧ ∀ v : V, (s₀ v).val < k := by
    refine ⟨fun u w huw => ?_, fun v => (e v).isLt⟩
    have hv : (s₀ u).val = (s₀ w).val := congr_arg Fin.val huw
    exact e.injective (Fin.ext hv)
  have hv := congr_fun h0 s₀
  change slaterStateV e s₀ = 0 at hv
  rw [slaterStateV] at hv
  split_ifs at hv
  have hid : Equiv.ofBijective (fun j : Fin k => (⟨(s₀ (e.symm j)).val, hs₀.2 (e.symm j)⟩ : Fin k))
      ((Finite.injective_iff_bijective).mp fun j₁ j₂ heq => by
        have hv' := congr_arg Fin.val heq
        exact e.symm.injective (hs₀.1 (Fin.ext hv'))) = Equiv.refl (Fin k) := by
    ext j; simp [s₀]
  rw [hid, Equiv.Perm.sign_refl] at hv
  norm_num at hv

lemma slaterStateV_swap {d k : ℕ} {V : Type*} [DecidableEq V] (e : V ≃ Fin k)
    {u w : V} (huw : u ≠ w) (s : V → Fin d) :
    slaterStateV (d := d) e (s ∘ Equiv.swap u w) = - slaterStateV (d := d) e s := by
  have hcond : (Function.Injective (s ∘ Equiv.swap u w) ∧ ∀ v : V, ((s ∘ Equiv.swap u w) v).val < k) ↔
      (Function.Injective s ∧ ∀ v : V, (s v).val < k) := by
    constructor
    · rintro ⟨hinj, hlt⟩
      refine ⟨fun x y hxy => ?_, fun v => ?_⟩
      · have h1 := hinj (show (s ∘ Equiv.swap u w) (Equiv.swap u w x) =
            (s ∘ Equiv.swap u w) (Equiv.swap u w y) by simpa using hxy)
        exact (Equiv.swap u w).injective h1
      · simpa using hlt (Equiv.swap u w v)
    · rintro ⟨hinj, hlt⟩
      exact ⟨hinj.comp (Equiv.swap u w).injective, fun v => hlt (Equiv.swap u w v)⟩
  by_cases h : Function.Injective s ∧ ∀ v : V, (s v).val < k
  · have h' : Function.Injective (s ∘ Equiv.swap u w) ∧ ∀ v : V, ((s ∘ Equiv.swap u w) v).val < k :=
      hcond.mpr h
    rw [slaterStateV, slaterStateV]
    split_ifs
    have hconj : ∀ j : Fin k, Equiv.swap u w (e.symm j) = e.symm (Equiv.swap (e u) (e w) j) := by
      intro j
      by_cases h1' : j = e u
      · subst h1'; simp [Equiv.swap_apply_left]
      · by_cases h2' : j = e w
        · subst h2'; simp [Equiv.swap_apply_right]
        · have hu' : e.symm j ≠ u := fun eq => h1' (by rw [← eq, Equiv.apply_symm_apply])
          have hw' : e.symm j ≠ w := fun eq => h2' (by rw [← eq, Equiv.apply_symm_apply])
          simp [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne hu' hw']
    have hperm_eq :
        Equiv.ofBijective (fun j : Fin k => (⟨((s ∘ Equiv.swap u w) (e.symm j)).val, h'.2 (e.symm j)⟩ : Fin k))
          ((Finite.injective_iff_bijective).mp fun j₁ j₂ heq => by
            have hv := congr_arg Fin.val heq
            exact e.symm.injective (h'.1 (Fin.ext hv))) =
        Equiv.ofBijective (fun j : Fin k => (⟨(s (e.symm j)).val, h.2 (e.symm j)⟩ : Fin k))
          ((Finite.injective_iff_bijective).mp fun j₁ j₂ heq => by
            have hv := congr_arg Fin.val heq
            exact e.symm.injective (h.1 (Fin.ext hv))) * Equiv.swap (e u) (e w) := by
      ext j
      simp [Equiv.Perm.mul_apply, hconj j]
    rw [hperm_eq, map_mul, Equiv.Perm.sign_swap (e.injective.ne huw)]
    simp
  · have h' : ¬ (Function.Injective (s ∘ Equiv.swap u w) ∧ ∀ v : V, ((s ∘ Equiv.swap u w) v).val < k) :=
      fun hc => h (hcond.mp hc)
    rw [slaterStateV, slaterStateV]
    simp only [h', h, ↓reduceDIte, neg_zero]

lemma slaterStateV_satisfies_fermionOp {d k : ℕ} {V : Type*} [DecidableEq V] (e : V ≃ Fin k)
    {u w : V} (huw : u ≠ w) :
    applyTwoSiteQ (fermionOp d) u w (slaterStateV (d := d) e) = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff (fermionOp d) huw]
  intro t
  rw [mem_opKerQ_fermionOp_iff]
  intro a b
  have hcomp : setTwoQ t u w a b = setTwoQ t u w b a ∘ Equiv.swap u w := by
    ext x
    simp only [Function.comp_apply, setTwoQ]
    by_cases h1 : x = u
    · subst h1; simp [Equiv.swap_apply_left, huw.symm]
    · by_cases h2 : x = w
      · subst h2; simp [h1, Equiv.swap_apply_right]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  change slaterStateV e (setTwoQ t u w a b) = - slaterStateV e (setTwoQ t u w b a)
  rw [hcomp]
  exact slaterStateV_swap e huw (setTwoQ t u w b a)

/-! ### Part 2: Bond Symmetry and 2D Snake-Path Lifting for Antisymmetric Interactions -/

/-- For an antisymmetric operator `h`, `applyTwoSiteQ h u w ψ = 0 → applyTwoSiteQ h w u ψ = 0`. -/
lemma applyTwoSiteQ_antisym_comm {d : ℕ} {V : Type*} [DecidableEq V] {h : TwoQuditOp d}
    (hanti : IsAntisymOpQ h) {u w : V} (huw : u ≠ w) {ψ : QState d V}
    (h0 : applyTwoSiteQ h u w ψ = 0) : applyTwoSiteQ h w u ψ = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h huw.symm]
  have hsat := (applyTwoSiteQ_eq_zero_iff h huw ψ).mp h0
  intro t
  have hslice : sliceQ ψ w u t = - sliceQ ψ u w t := by
    ext ⟨a, b⟩
    have hker := hsat t
    have hsw := hanti _ hker b a
    have hset : setTwoQ t w u a b = setTwoQ t u w b a := by
      ext k; simp only [setTwoQ]
      by_cases h1 : k = u
      · subst h1; simp [huw]
      · by_cases h2 : k = w
        · subst h2; simp [h1]
        · simp [h1, h2]
    change ψ (setTwoQ t w u a b) = - ψ (setTwoQ t u w a b)
    rw [hset]
    exact hsw
  rw [hslice]
  exact Submodule.neg_mem _ (hsat t)

/-- **Snake-Path Lifting for Antisymmetric Interactions**: Any 2D open ground state of an isotropic
    antisymmetric interaction `(h, h)` on an `L × L` grid lifts to a 1D open ground state on a
    chain of length `L * L`! -/
lemma isFF1DOpenQ_mul_of_isFF2DOpenQ_antisym {d L : ℕ} (hL : 0 < L) {h : TwoQuditOp d}
    (hanti : IsAntisymOpQ h) (h2d : IsFF2DOpenQ h h L) :
    IsFF1DOpenQ h (L * L) := by
  rcases h2d with ⟨ψ, hψ_ne, hHsat, hVsat⟩
  let e := snakeEquiv L hL
  let φ : QState d (Fin (L * L)) := fun s => ψ (s ∘ e.symm)
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hψ_ne; ext t
    have hv := congr_fun h0 (t ∘ e)
    have hcomp : (t ∘ e) ∘ e.symm = t := by ext p; simp
    simpa [φ, hcomp] using hv
  refine ⟨φ, hφ_ne, fun i hi => ?_⟩
  let i1 : Fin (L * L) := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro eq; have := congr_arg Fin.val eq; dsimp [i1] at this; omega
  have hne_e : e i ≠ e i1 := fun eq => hne (e.injective eq)
  have hedge : applyTwoSiteQ h (e i) (e i1) ψ = 0 := by
    by_cases hlast : i.val % L + 1 < L
    · have hdiv : (i.val + 1) / L = i.val / L := by
        have h1 : i.val + 1 = L * (i.val / L) + (i.val % L + 1) := by
          have := Nat.div_add_mod i.val L; omega
        rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlast, add_zero]
      have hmod : (i.val + 1) % L = i.val % L + 1 := by
        have h1 : i.val + 1 = (i.val / L) * L + (i.val % L + 1) := by
          have := Nat.div_add_mod i.val L; rw [mul_comm] at this; omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlast]
      by_cases heven : (i.val / L) % 2 = 0
      · have he1 : e i1 = ((e i).1, ⟨(e i).2.val + 1, by simp [e, snakeEquiv, heven, hlast]⟩) := by
          ext <;> simp [e, snakeEquiv, i1, hdiv, hmod, heven]
        rw [he1]
        exact hHsat (e i).1 (e i).2 (by simp [e, snakeEquiv, heven, hlast])
      · have hc : (e i1).2.val + 1 < L := by
          simp only [e, snakeEquiv, i1, Equiv.coe_fn_mk, hdiv, hmod, heven, ↓reduceIte]; omega
        have he0 : e i = ((e i1).1, ⟨(e i1).2.val + 1, hc⟩) := by
          ext <;> simp [e, snakeEquiv, i1, hdiv, hmod, heven]; omega
        rw [he0]
        exact applyTwoSiteQ_antisym_comm hanti (by intro eq; exact hne_e (by rw [he0]; exact eq.symm))
          (hHsat (e i1).1 (e i1).2 hc)
    · have hmod_i : i.val % L = L - 1 := by have := Nat.mod_lt i.val hL; omega
      have hLsub : L - 1 + 1 = L := Nat.sub_add_cancel hL
      have hdiv : (i.val + 1) / L = i.val / L + 1 := by
        have h1 : i.val + 1 = L * (i.val / L + 1) + 0 := by
          calc i.val + 1 = L * (i.val / L) + i.val % L + 1 := by rw [Nat.div_add_mod]
            _ = L * (i.val / L) + (L - 1 + 1) := by rw [hmod_i, add_assoc]
            _ = L * (i.val / L + 1) + 0 := by rw [hLsub]; ring
        rw [h1, Nat.mul_add_div hL, Nat.zero_div, add_zero]
      have hmod : (i.val + 1) % L = 0 := by
        have h1 : i.val + 1 = (i.val / L + 1) * L + 0 := by
          calc i.val + 1 = L * (i.val / L) + i.val % L + 1 := by rw [Nat.div_add_mod]
            _ = L * (i.val / L) + (L - 1 + 1) := by rw [hmod_i, add_assoc]
            _ = (i.val / L + 1) * L + 0 := by rw [hLsub]; ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.zero_mod]
      have hr : (e i).1.val + 1 < L := by
        have hlt := (e i1).1.isLt
        simpa [e, snakeEquiv, i1, hdiv] using hlt
      have he1 : e i1 = (⟨(e i).1.val + 1, hr⟩, (e i).2) := by
        ext
        · simp [e, snakeEquiv, i1, hdiv]
        · simp only [e, snakeEquiv, i1, Equiv.coe_fn_mk, hdiv, hmod, hmod_i]
          by_cases heven : (i.val / L) % 2 = 0
          · have hodd : (i.val / L + 1) % 2 ≠ 0 := by omega
            simp [heven, hodd]
          · have heven' : (i.val / L + 1) % 2 = 0 := by omega
            simp [heven, heven']
      rw [he1]
      exact hVsat (e i).1 (e i).2 hr
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  have hsat := (applyTwoSiteQ_eq_zero_iff h hne_e ψ).mp hedge
  intro t
  have hslice : sliceQ φ i i1 t = sliceQ ψ (e i) (e i1) (t ∘ e.symm) := by
    ext ⟨a, b⟩
    simp only [sliceQ, φ]
    congr 1; ext p
    simp only [Function.comp_apply, setTwoQ]
    by_cases h1 : e.symm p = i
    · have hp1 : p = e i := by rw [← h1, Equiv.apply_symm_apply]
      simp [hp1]
    · have hp1 : p ≠ e i := fun eq => h1 (by rw [eq, Equiv.symm_apply_apply])
      by_cases h2 : e.symm p = i1
      · have hp2 : p = e i1 := by rw [← h2, Equiv.apply_symm_apply]
        simp [hp2]
      · have hp2 : p ≠ e i1 := fun eq => h2 (by rw [eq, Equiv.symm_apply_apply])
        simp [h1, hp1, h2, hp2]
  rw [hslice]
  exact hsat (t ∘ e.symm)

/-! ### Part 3: Exact Cutoffs Across All 4 Lattice Geometries for Fermionic Interactions -/

private lemma isFF1DOpenQ_of_isFF1DPeriodicQ {d L : ℕ} {h : TwoQuditOp d}
    (hper : IsFF1DPeriodicQ h L) : IsFF1DOpenQ h L := by
  rcases hper with ⟨ψ, hψ_ne, hsat⟩
  refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
  have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  simpa [hmod] using hsat i

private lemma isFF2DOpenQ_of_isFF2DPeriodicQ {d L : ℕ} {h : TwoQuditOp d}
    (hper : IsFF2DPeriodicQ h h L) : IsFF2DOpenQ h h L := by
  rcases hper with ⟨ψ, hψ_ne, hH, hV⟩
  refine ⟨ψ, hψ_ne, fun r c hc => ?_, fun r c hr => ?_⟩
  · have hmod : (⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨c.val + 1, hc⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hc)
    simpa [hmod] using hH r c
  · have hmod : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨r.val + 1, hr⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    simpa [hmod] using hV r c

/-- **Complete Exact 1D Open Fermionic Cutoff (`= d + 1`, all `d ≥ 1`)**:
    Every antisymmetric interaction is frustrated for ALL `L ≥ d + 1`, while `fermionOp d ⪰ 0`
    is 1D open FF for ALL `L ≤ d`. -/
theorem antisym_1d_open_cutoff_exact (d : ℕ) :
    (∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → d + 1 ≤ L → ¬ IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
      (∀ L : ℕ, L ≤ d → IsFF1DOpenQ h L) ∧ ¬ IsFF1DOpenQ h (d + 1)) := by
  refine ⟨fun h L hanti hL hff => antisym_1d_open_cutoff_upper h hanti (isFF1DOpenQ_mono hL hff),
    fermionOp d, posSemidef_fermionOp d, isAntisymOpQ_fermionOp d, fun L hL => ?_,
    antisym_1d_open_cutoff_upper _ (isAntisymOpQ_fermionOp d)⟩
  refine ⟨slaterStateV (Equiv.refl (Fin L)), slaterStateV_ne_zero _ hL, fun i hi => ?_⟩
  exact slaterStateV_satisfies_fermionOp (Equiv.refl (Fin L)) (by
    intro eq; have := congr_arg Fin.val eq; simp at this)

/-- **Complete Exact 1D Periodic Fermionic Cutoff (`= d + 1`, all `d ≥ 2`)**:
    Every antisymmetric interaction is 1D periodic frustrated for ALL `L ≥ d + 1`, while
    `fermionOp d ⪰ 0` is 1D periodic FF on ALL rings `2 ≤ L ≤ d`. -/
theorem antisym_1d_periodic_cutoff_exact (d : ℕ) :
    (∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → d + 1 ≤ L → ¬ IsFF1DPeriodicQ h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ d → IsFF1DPeriodicQ h L) ∧ ¬ IsFF1DPeriodicQ h (d + 1)) := by
  refine ⟨fun h L hanti hL hper =>
      antisym_1d_open_cutoff_upper h hanti (isFF1DOpenQ_mono hL (isFF1DOpenQ_of_isFF1DPeriodicQ hper)),
    fermionOp d, posSemidef_fermionOp d, isAntisymOpQ_fermionOp d, fun L hL2 hLd => ?_,
    fun hper => antisym_1d_open_cutoff_upper _ (isAntisymOpQ_fermionOp d) (isFF1DOpenQ_of_isFF1DPeriodicQ hper)⟩
  refine ⟨slaterStateV (Equiv.refl (Fin L)), slaterStateV_ne_zero _ hLd, fun i => ?_⟩
  refine slaterStateV_satisfies_fermionOp (Equiv.refl (Fin L)) ?_
  intro eq
  have hv := congr_arg Fin.val eq; dsimp at hv
  by_cases hlt : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = L := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- **Complete Exact 2D Open Fermionic Cutoff (`L² ≥ d + 1`, all `d ≥ 1`)**:
    Every isotropic antisymmetric interaction `(h, h)` is 2D open frustrated on ALL `L × L` grids
    with `d + 1 ≤ L * L`, while `(fermionOp d, fermionOp d)` is 2D open FF whenever `L * L ≤ d`. -/
theorem antisym_2d_open_cutoff_exact (d : ℕ) :
    (∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → d + 1 ≤ L * L → ¬ IsFF2DOpenQ h h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
      (∀ L : ℕ, L * L ≤ d → IsFF2DOpenQ h h L) ∧
      (∀ L : ℕ, d + 1 ≤ L * L → ¬ IsFF2DOpenQ h h L)) := by
  have hup : ∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → d + 1 ≤ L * L → ¬ IsFF2DOpenQ h h L := by
    intro h L hanti hLL h2d
    have hLpos : 0 < L := by nlinarith
    exact antisym_1d_open_cutoff_upper h hanti
      (isFF1DOpenQ_mono hLL (isFF1DOpenQ_mul_of_isFF2DOpenQ_antisym hLpos hanti h2d))
  refine ⟨hup, fermionOp d, posSemidef_fermionOp d, isAntisymOpQ_fermionOp d, fun L hLL => ?_,
    fun L hLL => hup _ L (isAntisymOpQ_fermionOp d) hLL⟩
  by_cases hL0 : L = 0
  · subst hL0
    exact ⟨fun _ => 1, fun h0 => one_ne_zero (congr_fun h0 (fun p => p.1.elim0)),
      fun r _ _ => r.elim0, fun r _ _ => r.elim0⟩
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    let e := (snakeEquiv L hLpos).symm
    refine ⟨slaterStateV e, slaterStateV_ne_zero e hLL, fun r c hc => ?_, fun r c hr => ?_⟩
    · refine slaterStateV_satisfies_fermionOp e ?_
      intro eq; have := congr_arg (fun p : Fin L × Fin L => p.2.val) eq; simp at this
    · refine slaterStateV_satisfies_fermionOp e ?_
      intro eq; have := congr_arg (fun p : Fin L × Fin L => p.1.val) eq; simp at this

/-- **Complete Exact 2D Periodic Fermionic Cutoff (`L² ≥ d + 1`, all `d ≥ 1`)**:
    Every isotropic antisymmetric interaction `(h, h)` is 2D periodic frustrated on ALL `L × L` tori
    with `2 ≤ L` and `d + 1 ≤ L * L`, while `(fermionOp d, fermionOp d)` is 2D periodic FF whenever
    `2 ≤ L` and `L * L ≤ d`. -/
theorem antisym_2d_periodic_cutoff_exact (d : ℕ) :
    (∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → 2 ≤ L → d + 1 ≤ L * L → ¬ IsFF2DPeriodicQ h h L) ∧
    (∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
      (∀ L : ℕ, 2 ≤ L → L * L ≤ d → IsFF2DPeriodicQ h h L) ∧
      (∀ L : ℕ, 2 ≤ L → d + 1 ≤ L * L → ¬ IsFF2DPeriodicQ h h L)) := by
  have hup : ∀ (h : TwoQuditOp d) (L : ℕ), IsAntisymOpQ h → 2 ≤ L → d + 1 ≤ L * L →
      ¬ IsFF2DPeriodicQ h h L := by
    intro h L hanti hL2 hLL hper
    exact (antisym_2d_open_cutoff_exact d).1 h L hanti hLL (isFF2DOpenQ_of_isFF2DPeriodicQ hper)
  refine ⟨hup, fermionOp d, posSemidef_fermionOp d, isAntisymOpQ_fermionOp d, fun L hL2 hLL => ?_,
    fun L hL2 hLL => hup _ L (isAntisymOpQ_fermionOp d) hL2 hLL⟩
  let e := (snakeEquiv L (by omega)).symm
  refine ⟨slaterStateV e, slaterStateV_ne_zero e hLL, fun r c => ?_, fun r c => ?_⟩
  · refine slaterStateV_satisfies_fermionOp e ?_
    intro eq; have hv := congr_arg (fun p : Fin L × Fin L => p.2.val) eq; dsimp at hv
    by_cases hlt : c.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : c.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  · refine slaterStateV_satisfies_fermionOp e ?_
    intro eq; have hv := congr_arg (fun p : Fin L × Fin L => p.1.val) eq; dsimp at hv
    by_cases hlt : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : r.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega

end PU2
