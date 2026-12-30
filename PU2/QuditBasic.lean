module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section


/-!
# PU2.QuditBasic: Arbitrary-`d` Frustration-Free Hamiltonians & Exact Diagonal Cutoffs

Generalizes `PU2.Basic` from qubits (`d = 2`) to arbitrary local Hilbert space dimension `d : ℕ`:
- Exact many-body Hilbert space `(V → Fin d) → ℂ`, two-site local operators `applyTwoSiteQ`,
  positive-semidefinite energy expectation equivalence `edgeEnergyQ_nonneg_and_eq_zero_iff`.
- Exact frustration-freeness predicates `IsFF1DOpenQ`, `IsFF2DOpenQ`, `IsFF1DPeriodicQ`,
  `IsFF2DPeriodicQ`, monotonicity for open chains, and exact 1D-to-2D lifting theorems
  (`isFF2DOpenQ_zeroV_iff`, `isFF2DPeriodicQ_zeroV_iff`).
- Exact rank-1 sum construction `sumRankOneOpQ` (`∑_k |r_k⟩⟨r_k| ⪰ 0`) with exact kernel
  characterization `mem_opKerQ_sumRankOneOpQ_iff`.
- Exact classical diagonal cutoffs:
  * `diag_1d_open_cutoff_upper` & `diag_1d_open_cutoff_sharp`: exact cutoff `d + 1` for all `d ≥ 1`.
  * `diag_1d_periodic_cutoff_d3_upper` & `diag_1d_periodic_cutoff_d3_sharp`: exact cutoff `3` for `d = 3`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

abbrev Qudit (d : ℕ) := Fin d → ℂ
abbrev TwoQudit (d : ℕ) := Fin d × Fin d → ℂ
abbrev TwoQuditOp (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
abbrev QState (d : ℕ) (V : Type*) := (V → Fin d) → ℂ

/-- Tensor product of two single-qudit vectors. -/
def tensorVecQ {d : ℕ} (u v : Qudit d) : TwoQudit d :=
  fun p => u p.1 * v p.2

/-- Product state on a finite set of qudits `V`. -/
def prodStateQ {d : ℕ} {V : Type*} [Fintype V] (v : V → Qudit d) : QState d V :=
  fun s => ∏ x : V, v x (s x)

/-- Replace entries at two sites `u` and `w` in a computational-basis configuration `s`. -/
def setTwoQ {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) (u w : V) (a b : Fin d) :
    V → Fin d :=
  fun x => if x = u then a else if x = w then b else s x

/-- Two-qudit slice of a many-body state `ψ` at sites `(u, w)` conditioned on background `t`. -/
def sliceQ {d : ℕ} {V : Type*} [DecidableEq V] (ψ : QState d V) (u w : V) (t : V → Fin d) :
    TwoQudit d :=
  fun p => ψ (setTwoQ t u w p.1 p.2)

/-- Action of a two-qudit operator `h` on ordered edge `(u, w)` of `QState d V`. -/
def applyTwoSiteQ {d : ℕ} {V : Type*} [DecidableEq V] (h : TwoQuditOp d) (u w : V)
    (ψ : QState d V) : QState d V :=
  fun s => ∑ p : Fin d × Fin d, h (s u, s w) p * ψ (setTwoQ s u w p.1 p.2)

/-- The kernel subspace of a two-qudit operator `h`. -/
def opKerQ {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  LinearMap.ker h.mulVecLin

/-- Predicate that every two-qudit slice of `ψ` on `(u, w)` lies in `K`. -/
def SatisfiesEdgeQ {d : ℕ} {V : Type*} [DecidableEq V] (K : Submodule ℂ (TwoQudit d)) (u w : V)
    (ψ : QState d V) : Prop :=
  ∀ t : V → Fin d, sliceQ ψ u w t ∈ K

lemma setTwoQ_self {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) (u w : V) :
    setTwoQ s u w (s u) (s w) = s := by
  ext x
  simp only [setTwoQ]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

lemma setTwoQ_first {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) (u w : V) (a b : Fin d) :
    setTwoQ s u w a b u = a := by
  simp [setTwoQ]

lemma setTwoQ_second {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) {u w : V} (h : u ≠ w)
    (a b : Fin d) : setTwoQ s u w a b w = b := by
  simp [setTwoQ, h.symm]

lemma setTwoQ_setTwoQ {d : ℕ} {V : Type*} [DecidableEq V] (s : V → Fin d) (u w : V)
    (a b a' b' : Fin d) :
    setTwoQ (setTwoQ s u w a b) u w a' b' = setTwoQ s u w a' b' := by
  ext x
  simp only [setTwoQ]
  split_ifs <;> rfl

lemma applyTwoSiteQ_eq_zero_iff {d : ℕ} {V : Type*} [DecidableEq V] (h : TwoQuditOp d)
    {u w : V} (huw : u ≠ w) (ψ : QState d V) :
    applyTwoSiteQ h u w ψ = 0 ↔ SatisfiesEdgeQ (opKerQ h) u w ψ := by
  constructor
  · intro h0 t
    change h *ᵥ sliceQ ψ u w t = 0
    ext ⟨p, q⟩
    have hval := congr_fun h0 (setTwoQ t u w p q)
    simp only [applyTwoSiteQ, Pi.zero_apply, setTwoQ_first, setTwoQ_second _ huw,
      setTwoQ_setTwoQ] at hval
    simpa [Matrix.mulVec, dotProduct, sliceQ] using hval
  · intro hsat
    ext s
    have ht := hsat s
    change h *ᵥ sliceQ ψ u w s = 0 at ht
    have hval := congr_fun ht (s u, s w)
    simpa [applyTwoSiteQ, Matrix.mulVec, dotProduct, sliceQ] using hval

lemma applyTwoSiteQ_zero {d : ℕ} {V : Type*} [DecidableEq V] (u w : V) (ψ : QState d V) :
    applyTwoSiteQ (0 : TwoQuditOp d) u w ψ = 0 := by
  ext s
  simp [applyTwoSiteQ]

/-- Edge energy expectation `⟨ψ, h_{u,w} ψ⟩`. -/
def edgeEnergyQ {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (h : TwoQuditOp d) (u w : V)
    (ψ : QState d V) : ℂ :=
  ∑ s : V → Fin d, star (ψ s) * applyTwoSiteQ h u w ψ s

lemma dsq_mul_edgeEnergyQ {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (h : TwoQuditOp d)
    {u w : V} (huw : u ≠ w) (ψ : QState d V) :
    ((d * d : ℕ) : ℂ) * edgeEnergyQ h u w ψ =
      ∑ t : V → Fin d, star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t) := by
  have hrhs :
      (∑ t : V → Fin d, star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)) =
      ∑ p : Fin d × Fin d, ∑ t : V → Fin d,
        star (ψ (setTwoQ t u w p.1 p.2)) * applyTwoSiteQ h u w ψ (setTwoQ t u w p.1 p.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, sliceQ, applyTwoSiteQ,
      setTwoQ_first, setTwoQ_second _ huw, setTwoQ_setTwoQ]
  let φ : (V → Fin d) × (Fin d × Fin d) → (V → Fin d) × (Fin d × Fin d) :=
    fun ⟨t, p⟩ => (setTwoQ t u w p.1 p.2, (t u, t w))
  have hφ_inv : Function.Involutive φ := by
    intro ⟨t, ⟨a, b⟩⟩
    ext x
    · simp only [φ, setTwoQ]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    · simp [φ, setTwoQ_first]
    · simp [φ, setTwoQ_second _ huw]
  have hbij :
      (∑ x : (V → Fin d) × (Fin d × Fin d),
        star (ψ (setTwoQ x.1 u w x.2.1 x.2.2)) *
          applyTwoSiteQ h u w ψ (setTwoQ x.1 u w x.2.1 x.2.2)) =
      ∑ y : (V → Fin d) × (Fin d × Fin d),
        star (ψ y.1) * applyTwoSiteQ h u w ψ y.1 := by
    refine Fintype.sum_equiv hφ_inv.toPerm _ _ fun ⟨t, ⟨a, b⟩⟩ => ?_
    rfl
  have h1 :
      (∑ p : Fin d × Fin d, ∑ t : V → Fin d,
        star (ψ (setTwoQ t u w p.1 p.2)) * applyTwoSiteQ h u w ψ (setTwoQ t u w p.1 p.2)) =
      ∑ x : (V → Fin d) × (Fin d × Fin d),
        star (ψ (setTwoQ x.1 u w x.2.1 x.2.2)) *
          applyTwoSiteQ h u w ψ (setTwoQ x.1 u w x.2.1 x.2.2) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [hrhs, h1, hbij, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    edgeEnergyQ, Finset.mul_sum]

lemma edgeEnergyQ_nonneg_and_eq_zero_iff {d : ℕ} (hd : 0 < d) {V : Type*} [Fintype V]
    [DecidableEq V] {h : TwoQuditOp d} (hh : h.PosSemidef) {u w : V} (huw : u ≠ w)
    (ψ : QState d V) :
    0 ≤ (edgeEnergyQ h u w ψ).re ∧ (edgeEnergyQ h u w ψ).im = 0 ∧
      (edgeEnergyQ h u w ψ = 0 ↔ applyTwoSiteQ h u w ψ = 0) := by
  have hdsq := dsq_mul_edgeEnergyQ h huw ψ
  have hd_pos : (0 : ℝ) < (d * d : ℕ) := by positivity
  have hterm : ∀ t : V → Fin d,
      0 ≤ (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).re ∧
      (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).im = 0 := by
    intro t
    have hnn := hh.dotProduct_mulVec_nonneg (sliceQ ψ u w t)
    rw [Complex.le_def] at hnn
    exact ⟨hnn.1, hnn.2.symm⟩
  have hre : ((d * d : ℕ) : ℝ) * (edgeEnergyQ h u w ψ).re =
      ∑ t : V → Fin d, (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).re := by
    have := congr_arg Complex.re hdsq
    have hsum : (∑ t : V → Fin d, star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).re =
        ∑ t : V → Fin d, (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).re :=
      map_sum Complex.reAddGroupHom _ _
    rw [hsum] at this
    simpa [Complex.mul_re] using this
  have him : ((d * d : ℕ) : ℝ) * (edgeEnergyQ h u w ψ).im =
      ∑ t : V → Fin d, (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).im := by
    have := congr_arg Complex.im hdsq
    have hsum : (∑ t : V → Fin d, star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).im =
        ∑ t : V → Fin d, (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).im :=
      map_sum Complex.imAddGroupHom _ _
    rw [hsum] at this
    simpa [Complex.mul_im] using this
  have hre_nn : 0 ≤ (edgeEnergyQ h u w ψ).re := by
    have hsum_nn : 0 ≤ ∑ t : V → Fin d, (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).re :=
      Finset.sum_nonneg fun t _ => (hterm t).1
    nlinarith
  have him_zero : (edgeEnergyQ h u w ψ).im = 0 := by
    have hsum_im : ∑ t : V → Fin d, (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).im = 0 :=
      Finset.sum_eq_zero fun t _ => (hterm t).2
    nlinarith
  refine ⟨hre_nn, him_zero, ?_⟩
  constructor
  · intro he0
    rw [applyTwoSiteQ_eq_zero_iff h huw]
    intro t
    have hsum0 : ∑ t' : V → Fin d, (star (sliceQ ψ u w t') ⬝ᵥ (h *ᵥ sliceQ ψ u w t')).re = 0 := by
      rw [← hre, he0]; simp
    have ht_re : (star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => (hterm t').1)).mp hsum0 t (Finset.mem_univ t)
    have ht0 : star (sliceQ ψ u w t) ⬝ᵥ (h *ᵥ sliceQ ψ u w t) = 0 :=
      Complex.ext ht_re (hterm t).2
    exact hh.dotProduct_mulVec_zero_iff.mp ht0
  · intro happ
    simp [edgeEnergyQ, happ]

/-! ### Exact Frustration-Freeness Predicates on 1D and 2D Lattices (Arbitrary `d`) -/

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
      applyTwoSiteQ h i ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ψ = 0

def IsFF2DPeriodicQ {d : ℕ} (hH hV : TwoQuditOp d) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L),
      applyTwoSiteQ hH (r, c)
        (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩) ψ = 0) ∧
    (∀ (r c : Fin L),
      applyTwoSiteQ hV (r, c)
        (⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩, c) ψ = 0)

/-- Monotonicity of 1D open frustration-freeness: FF at `L` implies FF at all `L' ≤ L`. -/
theorem isFF1DOpenQ_mono {d : ℕ} {h : TwoQuditOp d} {L' L : ℕ} (hle : L' ≤ L)
    (hff : IsFF1DOpenQ h L) : IsFF1DOpenQ h L' := by
  rcases hff with ⟨ψ, hψ, hsat⟩
  have hex : ∃ s₀ : Fin L → Fin d, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let embed (t : Fin L' → Fin d) : Fin L → Fin d :=
    fun j => if hj : j.val < L' then t ⟨j.val, hj⟩ else s₀ j
  let φ : QState d (Fin L') := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun j : Fin L' => s₀ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩)
    have heq : embed (fun j : Fin L' => s₀ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) = s₀ := by
      ext j; simp only [embed]; split_ifs with hj <;> rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun i hi => ?_⟩
  have hne1 : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
  have hiL : i.val + 1 < L := lt_of_lt_of_le hi hle
  let iL : Fin L := ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have hne2 : iL ≠ ⟨iL.val + 1, hiL⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne1]
  have hsat2 := (applyTwoSiteQ_eq_zero_iff h hne2 ψ).mp (hsat iL hiL)
  intro t
  have hslice : sliceQ φ i ⟨i.val + 1, hi⟩ t = sliceQ ψ iL ⟨iL.val + 1, hiL⟩ (embed t) := by
    ext ⟨a, b⟩
    simp only [sliceQ, φ]
    congr 1
    ext j
    simp only [embed, setTwoQ]
    by_cases hj : j.val < L'
    · simp only [hj, ↓reduceDIte]
      by_cases h1 : j.val = i.val
      · have hj1 : j = iL := Fin.ext h1
        have h1' : (⟨j.val, hj⟩ : Fin L') = i := Fin.ext h1
        rw [h1', hj1]; simp
      · have hj1 : j ≠ iL := fun heq => h1 (congr_arg Fin.val heq)
        have h1' : (⟨j.val, hj⟩ : Fin L') ≠ i := fun heq => h1 (congr_arg Fin.val heq)
        by_cases h2 : j.val = i.val + 1
        · have hj2 : j = ⟨iL.val + 1, hiL⟩ := Fin.ext h2
          have h2' : (⟨j.val, hj⟩ : Fin L') = ⟨i.val + 1, hi⟩ := Fin.ext h2
          rw [h2', hj2]; simp [hne1.symm, hne2.symm]
        · have hj2 : j ≠ ⟨iL.val + 1, hiL⟩ := fun heq => h2 (congr_arg Fin.val heq)
          have h2' : (⟨j.val, hj⟩ : Fin L') ≠ ⟨i.val + 1, hi⟩ := fun heq => h2 (congr_arg Fin.val heq)
          simp [h1', h2', hj1, hj2]
    · simp only [hj, ↓reduceDIte]
      have hj1 : j ≠ iL := fun heq => hj (by rw [heq]; exact i.isLt)
      have hj2 : j ≠ ⟨iL.val + 1, hiL⟩ := fun heq => hj (by rw [heq]; exact hi)
      simp [hj1, hj2]
  rw [hslice]
  exact hsat2 (embed t)

/-! ### Exact 1D-to-2D Lifting Theorems (Arbitrary `d`) -/

/-- With zero vertical interaction (`hV = 0 ⪰ 0`), 2D open `L × L` frustration-freeness is
    equivalent to 1D open length-`L` frustration-freeness (`L ≥ 1`). -/
theorem isFF2DOpenQ_zeroV_iff {d : ℕ} (hH : TwoQuditOp d) {L : ℕ} (hL : 1 ≤ L) :
    IsFF2DOpenQ hH 0 L ↔ IsFF1DOpenQ hH L := by
  constructor
  · rintro ⟨ψ, hψ, hHsat, _⟩
    have hex : ∃ s₀ : (Fin L × Fin L) → Fin d, ψ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨s₀, hs₀⟩
    let r0 : Fin L := ⟨0, hL⟩
    let embed (t : Fin L → Fin d) : (Fin L × Fin L) → Fin d :=
      fun p => if p.1 = r0 then t p.2 else s₀ p
    let φ : QState d (Fin L) := fun t => ψ (embed t)
    have hφ : φ ≠ 0 := by
      intro h0; apply hs₀
      have h1 := congr_fun h0 (fun c => s₀ (r0, c))
      have heq : embed (fun c => s₀ (r0, c)) = s₀ := by
        ext ⟨r, c⟩; simp only [embed]; split_ifs with hr; subst hr; rfl; rfl
      simpa [φ, heq] using h1
    refine ⟨φ, hφ, fun c hc => ?_⟩
    have hne1 : c ≠ ⟨c.val + 1, hc⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
    have hne2 : (r0, c) ≠ (r0, ⟨c.val + 1, hc⟩) := fun heq => hne1 (congr_arg Prod.snd heq)
    rw [applyTwoSiteQ_eq_zero_iff hH hne1]
    have hsat := (applyTwoSiteQ_eq_zero_iff hH hne2 ψ).mp (hHsat r0 c hc)
    intro t
    have hslice : sliceQ φ c ⟨c.val + 1, hc⟩ t = sliceQ ψ (r0, c) (r0, ⟨c.val + 1, hc⟩) (embed t) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext ⟨r, k⟩
      simp only [embed, setTwoQ]
      by_cases hr : r = r0
      · subst hr
        by_cases hkc : k = c
        · subst hkc; simp
        · by_cases hkc1 : k = ⟨c.val + 1, hc⟩
          · subst hkc1; simp [hkc]
          · simp [hkc, hkc1]
      · simp [hr]
    rw [hslice]
    exact hsat (embed t)
  · rintro ⟨φ, hφ, hsat⟩
    let ψ : QState d (Fin L × Fin L) := fun s => ∏ r : Fin L, φ (fun c => s (r, c))
    have hψ : ψ ≠ 0 := by
      have hex : ∃ t₀ : Fin L → Fin d, φ t₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ (funext hall)
      rcases hex with ⟨t₀, ht₀⟩
      intro h0
      have h1 := congr_fun h0 (fun p : Fin L × Fin L => t₀ p.2)
      simp only [ψ, Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact ht₀ (eq_zero_of_pow_eq_zero h1)
    refine ⟨ψ, hψ, ?_, fun r c hr => applyTwoSiteQ_zero _ _ _⟩
    intro r c hc
    have hne1 : c ≠ ⟨c.val + 1, hc⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
    have hne2 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := fun heq => hne1 (congr_arg Prod.snd heq)
    rw [applyTwoSiteQ_eq_zero_iff hH hne2]
    have hsat1 := (applyTwoSiteQ_eq_zero_iff hH hne1 φ).mp (hsat c hc)
    intro t
    have hslice : sliceQ ψ (r, c) (r, ⟨c.val + 1, hc⟩) t =
        (∏ r' ∈ Finset.univ.erase r, φ (fun k => t (r', k))) •
          sliceQ φ c ⟨c.val + 1, hc⟩ (fun k => t (r, k)) := by
      ext ⟨a, b⟩
      simp only [sliceQ, ψ, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r' hr' => ?_
        have hne_r : r' ≠ r := (Finset.mem_erase.mp hr').1
        congr 1; ext k
        simp [setTwoQ, hne_r]
      · congr 1; ext k
        simp only [setTwoQ]
        by_cases hkc : k = c
        · subst hkc; simp
        · by_cases hkc1 : k = ⟨c.val + 1, hc⟩
          · subst hkc1; simp [hkc]
          · simp [hkc, hkc1]
    rw [hslice]
    exact (opKerQ hH).smul_mem _ (hsat1 _)

/-- With zero vertical interaction (`hV = 0 ⪰ 0`), 2D periodic `L × L` frustration-freeness is
    equivalent to 1D periodic length-`L` frustration-freeness (`L ≥ 2`). -/
theorem isFF2DPeriodicQ_zeroV_iff {d : ℕ} (hH : TwoQuditOp d) {L : ℕ} (hL : 2 ≤ L) :
    IsFF2DPeriodicQ hH 0 L ↔ IsFF1DPeriodicQ hH L := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hHsat, _⟩
    have hex : ∃ s₀ : (Fin L × Fin L) → Fin d, ψ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨s₀, hs₀⟩
    let r0 : Fin L := ⟨0, hLpos⟩
    let embed (t : Fin L → Fin d) : (Fin L × Fin L) → Fin d :=
      fun p => if p.1 = r0 then t p.2 else s₀ p
    let φ : QState d (Fin L) := fun t => ψ (embed t)
    have hφ : φ ≠ 0 := by
      intro h0; apply hs₀
      have h1 := congr_fun h0 (fun c => s₀ (r0, c))
      have heq : embed (fun c => s₀ (r0, c)) = s₀ := by
        ext ⟨r, c⟩; simp only [embed]; split_ifs with hr; subst hr; rfl; rfl
      simpa [φ, heq] using h1
    refine ⟨φ, hφ, fun c => ?_⟩
    let c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hne1 : c ≠ c' := by
      intro heq; have hv := congr_arg Fin.val heq; simp only [c'] at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hne2 : (r0, c) ≠ (r0, c') := fun heq => hne1 (congr_arg Prod.snd heq)
    rw [applyTwoSiteQ_eq_zero_iff hH hne1]
    have hsat := (applyTwoSiteQ_eq_zero_iff hH hne2 ψ).mp (hHsat r0 c)
    intro t
    have hslice : sliceQ φ c c' t = sliceQ ψ (r0, c) (r0, c') (embed t) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext ⟨r, k⟩
      simp only [embed, setTwoQ]
      by_cases hr : r = r0
      · subst hr
        by_cases hkc : k = c
        · subst hkc; simp
        · by_cases hkc1 : k = c'
          · subst hkc1; simp [hkc]
          · simp [hkc, hkc1]
      · simp [hr]
    rw [hslice]
    exact hsat (embed t)
  · rintro ⟨φ, hφ, hsat⟩
    let ψ : QState d (Fin L × Fin L) := fun s => ∏ r : Fin L, φ (fun c => s (r, c))
    have hψ : ψ ≠ 0 := by
      have hex : ∃ t₀ : Fin L → Fin d, φ t₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ (funext hall)
      rcases hex with ⟨t₀, ht₀⟩
      intro h0
      have h1 := congr_fun h0 (fun p : Fin L × Fin L => t₀ p.2)
      simp only [ψ, Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact ht₀ (eq_zero_of_pow_eq_zero h1)
    refine ⟨ψ, hψ, ?_, fun r c => applyTwoSiteQ_zero _ _ _⟩
    intro r c
    let c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hne1 : c ≠ c' := by
      intro heq; have hv := congr_arg Fin.val heq; simp only [c'] at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hne2 : (r, c) ≠ (r, c') := fun heq => hne1 (congr_arg Prod.snd heq)
    rw [applyTwoSiteQ_eq_zero_iff hH hne2]
    have hsat1 := (applyTwoSiteQ_eq_zero_iff hH hne1 φ).mp (hsat c)
    intro t
    have hslice : sliceQ ψ (r, c) (r, c') t =
        (∏ r' ∈ Finset.univ.erase r, φ (fun k => t (r', k))) •
          sliceQ φ c c' (fun k => t (r, k)) := by
      ext ⟨a, b⟩
      simp only [sliceQ, ψ, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r' hr' => ?_
        have hne_r : r' ≠ r := (Finset.mem_erase.mp hr').1
        congr 1; ext k
        simp [setTwoQ, hne_r]
      · congr 1; ext k
        simp only [setTwoQ]
        by_cases hkc : k = c
        · subst hkc; simp
        · by_cases hkc1 : k = c'
          · subst hkc1; simp [hkc]
          · simp [hkc, hkc1]
    rw [hslice]
    exact (opKerQ hH).smul_mem _ (hsat1 _)

/-! ### Positive-Semidefinite Rank-1 Sums `∑ |r_k⟩⟨r_k|` and Exact Kernel Characterization -/

/-- Rank-1 PSD operator `|r⟩⟨r|` on `TwoQudit d`. -/
def rankOneOpQ {d : ℕ} (r : TwoQudit d) : TwoQuditOp d :=
  Matrix.of fun p q => r p * star (r q)

lemma posSemidef_rankOneOpQ {d : ℕ} (r : TwoQudit d) : (rankOneOpQ r).PosSemidef := by
  let M : Matrix (Fin d × Fin d) (Fin 1) ℂ := Matrix.of fun p _ => r p
  have heq : rankOneOpQ r = M * Mᴴ := by
    ext p q
    simp [rankOneOpQ, M, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose M

/-- Sum of rank-1 PSD operators `∑_k |rs k⟩⟨rs k|`. -/
def sumRankOneOpQ {d m : ℕ} (rs : Fin m → TwoQudit d) : TwoQuditOp d :=
  ∑ k : Fin m, rankOneOpQ (rs k)

lemma posSemidef_sumRankOneOpQ {d m : ℕ} (rs : Fin m → TwoQudit d) :
    (sumRankOneOpQ rs).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin m)), (∑ k ∈ s, rankOneOpQ (rs k)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (rs a)).add ih
  exact hgen Finset.univ

lemma dotProduct_rankOneOpQ {d : ℕ} (r v : TwoQudit d) :
    star v ⬝ᵥ (rankOneOpQ r *ᵥ v) = star (star r ⬝ᵥ v) * (star r ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, rankOneOpQ, Matrix.of_apply, Pi.star_apply,
    star_sum, star_mul', star_star]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Exact kernel characterization for `∑_k |rs k⟩⟨rs k|`: `v ∈ ker ↔ ∀ k, ⟨rs k, v⟩ = 0`. -/
lemma mem_opKerQ_sumRankOneOpQ_iff {d m : ℕ} (rs : Fin m → TwoQudit d) (v : TwoQudit d) :
    v ∈ opKerQ (sumRankOneOpQ rs) ↔ ∀ k : Fin m, star (rs k) ⬝ᵥ v = 0 := by
  have hpsd := posSemidef_sumRankOneOpQ rs
  change sumRankOneOpQ rs *ᵥ v = 0 ↔ ∀ k : Fin m, star (rs k) ⬝ᵥ v = 0
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexpand : star v ⬝ᵥ (sumRankOneOpQ rs *ᵥ v) =
      ∑ k : Fin m, star (star (rs k) ⬝ᵥ v) * (star (rs k) ⬝ᵥ v) := by
    simp only [sumRankOneOpQ, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => dotProduct_rankOneOpQ (rs k) v
  rw [hexpand]
  constructor
  · intro hsum k
    have hre_nonneg : ∀ j : Fin m, 0 ≤ (star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re := by
      intro j
      have := Complex.mul_conj (star (rs j) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re
      rw [this]
      exact Complex.normSq_nonneg _
    have hre0 : ∑ j : Fin m, (star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ j : Fin m, star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re =
          ∑ j : Fin m, (star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [h2, Complex.zero_re] at h1
      exact h1
    have hk0 : (star (star (rs k) ⬝ᵥ v) * (star (rs k) ⬝ᵥ v)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hre_nonneg j)).mp hre0 k (Finset.mem_univ k)
    have hmul : starRingEnd ℂ (star (rs k) ⬝ᵥ v) * (star (rs k) ⬝ᵥ v) =
        (Complex.normSq (star (rs k) ⬝ᵥ v) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    change (starRingEnd ℂ (star (rs k) ⬝ᵥ v) * (star (rs k) ⬝ᵥ v)).re = 0 at hk0
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_zero] at hk0
    exact hk0
  · intro hall
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hall k]

/-! ### Exact Classical Diagonal Interactions & Exact Cutoffs -/

/-- Classical diagonal projection penalizing every pair `(a, b)` with `adj a b = false`. -/
def diagOpQ {d : ℕ} (adj : Fin d → Fin d → Bool) : TwoQuditOp d :=
  Matrix.diagonal fun p => if adj p.1 p.2 then (0 : ℂ) else 1

lemma posSemidef_diagOpQ {d : ℕ} (adj : Fin d → Fin d → Bool) : (diagOpQ adj).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro p
  dsimp only [Pi.zero_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

lemma mem_opKerQ_diagOpQ_iff {d : ℕ} (adj : Fin d → Fin d → Bool) (v : TwoQudit d) :
    v ∈ opKerQ (diagOpQ adj) ↔ ∀ a b : Fin d, adj a b = false → v (a, b) = 0 := by
  change diagOpQ adj *ᵥ v = 0 ↔ _
  constructor
  · intro h0 a b hab
    have h1 := congr_fun h0 (a, b)
    simpa [diagOpQ, Matrix.mulVec_diagonal, hab] using h1
  · intro hall
    ext ⟨a, b⟩
    simp only [diagOpQ, Matrix.mulVec_diagonal, Pi.zero_apply]
    cases hab : adj a b
    · simp [hall a b hab]
    · simp

/-- Exact walk characterization of 1D open diagonal frustration-freeness. -/
theorem isFF1DOpenQ_diag_iff {d : ℕ} (adj : Fin d → Fin d → Bool) (L : ℕ) :
    IsFF1DOpenQ (diagOpQ adj) L ↔
      ∃ w : Fin L → Fin d, ∀ (i : Fin L) (hi : i.val + 1 < L), adj (w i) (w ⟨i.val + 1, hi⟩) = true := by
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hex : ∃ w : Fin L → Fin d, ψ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨w, hw⟩
    refine ⟨w, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    have hslice := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adj) hne ψ).mp (hsat i hi)) w
    rw [mem_opKerQ_diagOpQ_iff] at hslice
    cases h : adj (w i) (w ⟨i.val + 1, hi⟩) with
    | true => rfl
    | false =>
      exfalso
      have h0 := hslice (w i) (w ⟨i.val + 1, hi⟩) h
      simp only [sliceQ, setTwoQ_self] at h0
      exact hw h0
  · rintro ⟨w, hw⟩
    let ψ : QState d (Fin L) := fun s => if s = w then 1 else 0
    have hψ : ψ ≠ 0 := by
      intro h0; have := congr_fun h0 w; simp [ψ] at this
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adj) hne]
    intro t
    rw [mem_opKerQ_diagOpQ_iff]
    intro a b hab
    simp only [sliceQ, ψ]
    split_ifs with heq
    · exfalso
      have ha : a = w i := by
        have := congr_fun heq i; simpa [setTwoQ_first] using this
      have hb : b = w ⟨i.val + 1, hi⟩ := by
        have := congr_fun heq ⟨i.val + 1, hi⟩; simpa [setTwoQ_second _ hne] using this
      rw [ha, hb, hw i hi] at hab
      exact Bool.noConfusion hab
    · rfl

/-- Exact closed-walk characterization of 1D periodic diagonal frustration-freeness (`L ≥ 2`). -/
theorem isFF1DPeriodicQ_diag_iff {d : ℕ} (adj : Fin d → Fin d → Bool) {L : ℕ} (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (diagOpQ adj) L ↔
      ∃ w : Fin L → Fin d, ∀ (i : Fin L),
        adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hex : ∃ w : Fin L → Fin d, ψ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨w, hw⟩
    refine ⟨w, fun i => ?_⟩
    let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hne : i ≠ i' := by
      intro h; have hv := congr_arg Fin.val h; simp only [i'] at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hslice := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adj) hne ψ).mp (hsat i)) w
    rw [mem_opKerQ_diagOpQ_iff] at hslice
    cases h : adj (w i) (w i') with
    | true => rfl
    | false =>
      exfalso
      have h0 := hslice (w i) (w i') h
      simp only [sliceQ, setTwoQ_self] at h0
      exact hw h0
  · rintro ⟨w, hw⟩
    let ψ : QState d (Fin L) := fun s => if s = w then 1 else 0
    have hψ : ψ ≠ 0 := by
      intro h0; have := congr_fun h0 w; simp [ψ] at this
    refine ⟨ψ, hψ, fun i => ?_⟩
    let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have hne : i ≠ i' := by
      intro h; have hv := congr_arg Fin.val h; simp only [i'] at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adj) hne]
    intro t
    rw [mem_opKerQ_diagOpQ_iff]
    intro a b hab
    simp only [sliceQ, ψ]
    split_ifs with heq
    · exfalso
      have ha : a = w i := by
        have := congr_fun heq i; simpa [setTwoQ_first] using this
      have hb : b = w i' := by
        have := congr_fun heq i'; simpa [setTwoQ_second _ hne] using this
      rw [ha, hb, hw i] at hab
      exact Bool.noConfusion hab
    · rfl

/-- **Exact Diagonal 1D Open Cutoff Upper Bound (all `d ≥ 1`)**:
    For any diagonal nearest-neighbour constraint on `d` states, frustration-freeness at `L = d + 1`
    implies frustration-freeness at EVERY length `L`. -/
theorem diag_1d_open_cutoff_upper {d : ℕ} (adj : Fin d → Fin d → Bool)
    (hff : IsFF1DOpenQ (diagOpQ adj) (d + 1)) : ∀ L : ℕ, IsFF1DOpenQ (diagOpQ adj) L := by
  rw [isFF1DOpenQ_diag_iff] at hff
  rcases hff with ⟨w, hw⟩
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by simp
  obtain ⟨i, j, hij, hwij⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hwij.symm (by omega)
  let p := j.val - i.val
  have hp : 0 < p := by omega
  intro L
  rw [isFF1DOpenQ_diag_iff]
  refine ⟨fun k => w ⟨i.val + k.val % p, by
    have hm : k.val % p < p := Nat.mod_lt _ hp
    omega⟩, ?_⟩
  intro k hk
  have hm : k.val % p < p := Nat.mod_lt _ hp
  have hjlt : j.val < d + 1 := j.isLt
  have hdiv : (k.val + 1) % p = (k.val % p + 1) % p := (Nat.mod_add_mod k.val p 1).symm
  have hstep := hw ⟨i.val + k.val % p, by omega⟩ (by dsimp; omega)
  by_cases he : k.val % p + 1 = p
  · have hm_next : (k.val + 1) % p = 0 := by rw [hdiv, he, Nat.mod_self]
    have hidx : (⟨i.val + (k.val + 1) % p, by omega⟩ : Fin (d + 1)) = i := by
      apply Fin.ext; dsimp; omega
    have hidx2 : (⟨i.val + k.val % p + 1, by omega⟩ : Fin (d + 1)) = j := by
      apply Fin.ext; dsimp [p] at he ⊢; omega
    dsimp only
    rw [hidx, hwij]
    rw [hidx2] at hstep
    exact hstep
  · have hm_next : (k.val + 1) % p = k.val % p + 1 := by rw [hdiv, Nat.mod_eq_of_lt (by omega)]
    have hidx : (⟨i.val + (k.val + 1) % p, by omega⟩ : Fin (d + 1)) =
        ⟨i.val + k.val % p + 1, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    simpa [hidx] using hstep

/-- **Exact Diagonal 1D Open Cutoff Sharpness (all `d ≥ 1`)**:
    The directed path `0 → 1 → … → d - 1` is FF at `L = d` and frustrated at `L = d + 1`. -/
theorem diag_1d_open_cutoff_sharp {d : ℕ} (hd : 1 ≤ d) :
    ∃ adj : Fin d → Fin d → Bool,
      IsFF1DOpenQ (diagOpQ adj) d ∧ ¬ IsFF1DOpenQ (diagOpQ adj) (d + 1) := by
  let adj : Fin d → Fin d → Bool := fun a b => decide (a.val + 1 = b.val)
  refine ⟨adj, ?_, ?_⟩
  · rw [isFF1DOpenQ_diag_iff]
    refine ⟨id, fun i hi => ?_⟩
    simp [adj]
  · rw [isFF1DOpenQ_diag_iff]
    rintro ⟨w, hw⟩
    have hval : ∀ k : ℕ, (hk : k < d + 1) → (w ⟨k, hk⟩).val = (w ⟨0, by omega⟩).val + k := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have hstep := hw ⟨k, by omega⟩ hk
        simp only [adj, decide_eq_true_eq] at hstep
        have := ih (by omega)
        omega
    have hlast := hval d (by omega)
    have hlt := (w ⟨d, by omega⟩).isLt
    omega

/-- **Exact Diagonal 1D Periodic Cutoff Upper Bound for Qutrits (`d = 3`)**:
    Any diagonal interaction on 3 states that is FF on periodic rings of lengths `L = 2` and `L = 3`
    is FF on periodic rings of EVERY length `L ≥ 2`. -/
theorem diag_1d_periodic_cutoff_d3_upper (adj : Fin 3 → Fin 3 → Bool)
    (h2 : IsFF1DPeriodicQ (diagOpQ adj) 2) (h3 : IsFF1DPeriodicQ (diagOpQ adj) 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  rw [isFF1DPeriodicQ_diag_iff adj (by omega)] at h2 h3
  rcases h2 with ⟨w2, hw2⟩
  rcases h3 with ⟨w3, hw3⟩
  have ha2_01 : adj (w2 0) (w2 1) = true := by simpa using hw2 0
  have ha2_10 : adj (w2 1) (w2 0) = true := by simpa using hw2 1
  have ha3_01 : adj (w3 0) (w3 1) = true := by simpa using hw3 0
  have ha3_12 : adj (w3 1) (w3 2) = true := by simpa using hw3 1
  have ha3_20 : adj (w3 2) (w3 0) = true := by simpa using hw3 2
  by_cases hloop : ∃ x : Fin 3, adj x x = true
  · rcases hloop with ⟨x, hx⟩
    intro L hL
    rw [isFF1DPeriodicQ_diag_iff adj hL]
    exact ⟨fun _ => x, fun _ => hx⟩
  · push Not at hloop
    have hne01 : w3 0 ≠ w3 1 := fun h => by rw [h] at ha3_01; exact hloop (w3 1) ha3_01
    have hne12 : w3 1 ≠ w3 2 := fun h => by rw [h] at ha3_12; exact hloop (w3 2) ha3_12
    have hne20 : w3 2 ≠ w3 0 := fun h => by rw [h] at ha3_20; exact hloop (w3 0) ha3_20
    have hhit : w2 0 = w3 0 ∨ w2 0 = w3 1 ∨ w2 0 = w3 2 := by
      have h0 : (w3 0).val < 3 := (w3 0).isLt
      have h1 : (w3 1).val < 3 := (w3 1).isLt
      have h2' : (w3 2).val < 3 := (w3 2).isLt
      have hv : (w2 0).val < 3 := (w2 0).isLt
      have hv01 : (w3 0).val ≠ (w3 1).val := fun h => hne01 (Fin.ext h)
      have hv12 : (w3 1).val ≠ (w3 2).val := fun h => hne12 (Fin.ext h)
      have hv20 : (w3 2).val ≠ (w3 0).val := fun h => hne20 (Fin.ext h)
      by_cases e0 : (w2 0).val = (w3 0).val
      · exact Or.inl (Fin.ext e0)
      · by_cases e1 : (w2 0).val = (w3 1).val
        · exact Or.inr (Or.inl (Fin.ext e1))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    have hrot : ∃ u0 u1 u2 : Fin 3, u0 = w2 0 ∧
        adj u0 u1 = true ∧ adj u1 u2 = true ∧ adj u2 u0 = true := by
      rcases hhit with h | h | h
      · exact ⟨w3 0, w3 1, w3 2, h.symm, ha3_01, ha3_12, ha3_20⟩
      · exact ⟨w3 1, w3 2, w3 0, h.symm, ha3_12, ha3_20, ha3_01⟩
      · exact ⟨w3 2, w3 0, w3 1, h.symm, ha3_20, ha3_01, ha3_12⟩
    rcases hrot with ⟨u0, u1, u2, hu0, hu01, hu12, hu20⟩
    intro L hL
    rw [isFF1DPeriodicQ_diag_iff adj hL]
    by_cases heven : L % 2 = 0
    · refine ⟨fun k => if k.val % 2 = 0 then w2 0 else w2 1, fun k => ?_⟩
      dsimp only
      by_cases hk : k.val % 2 = 0
      · have hlt : k.val + 1 < L := by omega
        have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
        have hk1 : (k.val + 1) % L % 2 ≠ 0 := by rw [hmod]; omega
        simp [hk, hk1, ha2_01]
      · by_cases hlt : k.val + 1 < L
        · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
          have hk1 : (k.val + 1) % L % 2 = 0 := by rw [hmod]; omega
          simp [hk, hk1, ha2_10]
        · have heq : k.val + 1 = L := by omega
          have hmod : (k.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
          simp [hk, hmod, ha2_10]
    · have hL3 : 3 ≤ L := by omega
      let w : Fin L → Fin 3 := fun k =>
        if k.val = 0 then u0
        else if k.val = 1 then u1
        else if k.val = 2 then u2
        else if k.val % 2 = 1 then w2 0
        else w2 1
      refine ⟨w, fun k => ?_⟩
      dsimp only [w]
      by_cases h0 : k.val = 0
      · have hmod : (k.val + 1) % L = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]; simp [h0, hu01]
      · by_cases h1 : k.val = 1
        · have hmod : (k.val + 1) % L = 2 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod]; simp [h1, hu12]
        · by_cases h2k : k.val = 2
          · by_cases hL3eq : L = 3
            · have hmod : (k.val + 1) % L = 0 := by rw [h2k, hL3eq]
              simp only [hmod]; simp [h2k, hu20]
            · have hmod : (k.val + 1) % L = 3 := by rw [h2k]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hmod]; simp [h2k, ← hu0, hu20]
          · by_cases hodd : k.val % 2 = 1
            · have hlt : k.val + 1 < L := by omega
              have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
              have hne0 : (k.val + 1) % L ≠ 0 := by omega
              have hne1 : (k.val + 1) % L ≠ 1 := by omega
              have hne2 : (k.val + 1) % L ≠ 2 := by omega
              have hneodd : (k.val + 1) % L % 2 ≠ 1 := by rw [hmod]; omega
              simp [h0, h1, h2k, hodd, hne0, hne1, hne2, hneodd, ha2_01]
            · by_cases hlt : k.val + 1 < L
              · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
                have hne0 : (k.val + 1) % L ≠ 0 := by omega
                have hne1 : (k.val + 1) % L ≠ 1 := by omega
                have hne2 : (k.val + 1) % L ≠ 2 := by omega
                have hodd1 : (k.val + 1) % L % 2 = 1 := by rw [hmod]; omega
                simp [h0, h1, h2k, hodd, hne0, hne1, hne2, hodd1, ha2_10]
              · have heq : k.val + 1 = L := by omega
                have hmod : (k.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
                simp [h0, h1, h2k, hodd, hmod, hu0, ha2_10]

/-- **Exact Diagonal 1D Periodic Cutoff Sharpness for Qutrits (`d = 3`)**:
    The bipartite 2-cycle `0 ↔ 1` is FF at `L = 2` and frustrated at `L = 3`. -/
theorem diag_1d_periodic_cutoff_d3_sharp :
    ∃ adj : Fin 3 → Fin 3 → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 ∧ ¬ IsFF1DPeriodicQ (diagOpQ adj) 3 := by
  let adj : Fin 3 → Fin 3 → Bool := fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
  refine ⟨adj, ?_, ?_⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    refine ⟨fun i => if i.val = 0 then 0 else 1, fun i => ?_⟩
    fin_cases i <;> decide
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    rintro ⟨w, hw⟩
    have h01 : adj (w 0) (w 1) = true := by simpa using hw 0
    have h12 : adj (w 1) (w 2) = true := by simpa using hw 1
    have h20 : adj (w 2) (w 0) = true := by simpa using hw 2
    simp only [adj, decide_eq_true_eq] at h01 h12 h20
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h12 with ⟨h1', h2⟩ | ⟨h1', h2⟩ <;>
      rcases h20 with ⟨h2', h0'⟩ | ⟨h2', h0'⟩ <;> simp_all

end PU2
