module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# PU2.Basic: Qubit Frustration-Free Hamiltonians on 1D/2D Lattices

Defines the exact many-body Hilbert space `(V → Fin 2) → ℂ`, two-body local operators acting
on ordered edges `(u, w)`, positive-semidefinite energy expectation, and frustration-freeness
on 1D open chains, 2D open square lattices (Shiraishi, arXiv:2611.07337, Eq. (1)), 1D periodic
rings, and 2D periodic tori.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

abbrev Qubit := Fin 2 → ℂ
abbrev TwoQubit := Fin 2 × Fin 2 → ℂ
abbrev TwoQubitOp := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev State (V : Type*) := (V → Fin 2) → ℂ

/-- Tensor product of two single-qubit vectors. -/
def tensorVec (u v : Qubit) : TwoQubit :=
  fun p => u p.1 * v p.2

/-- Product state on a finite set of qubits `V`. -/
def prodState {V : Type*} [Fintype V] (v : V → Qubit) : State V :=
  fun s => ∏ x : V, v x (s x)

/-- Replace entries at two sites `u` and `w` in a computational-basis configuration `s`. -/
def setTwo {V : Type*} [DecidableEq V] (s : V → Fin 2) (u w : V) (a b : Fin 2) : V → Fin 2 :=
  fun x => if x = u then a else if x = w then b else s x

/-- Replace entry at a single site `u`. -/
def setOne {V : Type*} [DecidableEq V] (s : V → Fin 2) (u : V) (a : Fin 2) : V → Fin 2 :=
  fun x => if x = u then a else s x

/-- Two-qubit slice of a many-body state `ψ` at sites `(u, w)` conditioned on background `t`. -/
def slice {V : Type*} [DecidableEq V] (ψ : State V) (u w : V) (t : V → Fin 2) : TwoQubit :=
  fun p => ψ (setTwo t u w p.1 p.2)

/-- Single-qubit slice of `ψ` at site `u` conditioned on background `t`. -/
def sliceOne {V : Type*} [DecidableEq V] (ψ : State V) (u : V) (t : V → Fin 2) : Qubit :=
  fun a => ψ (setOne t u a)

/-- Action of a two-qubit operator `h` on ordered edge `(u, w)` of `State V`. -/
def applyTwoSite {V : Type*} [DecidableEq V] (h : TwoQubitOp) (u w : V) (ψ : State V) : State V :=
  fun s => ∑ p : Fin 2 × Fin 2, h (s u, s w) p * ψ (setTwo s u w p.1 p.2)

/-- The kernel subspace of a two-qubit operator `h`. -/
def opKer (h : TwoQubitOp) : Submodule ℂ TwoQubit :=
  LinearMap.ker h.mulVecLin

/-- Predicate that every two-qubit slice of `ψ` on `(u, w)` lies in `K`. -/
def SatisfiesEdge {V : Type*} [DecidableEq V] (K : Submodule ℂ TwoQubit) (u w : V) (ψ : State V) :
    Prop :=
  ∀ t : V → Fin 2, slice ψ u w t ∈ K

/-- The two-qubit support subspace of `ψ` on `(u, w)`. -/
def pairSupport {V : Type*} [DecidableEq V] (ψ : State V) (u w : V) : Submodule ℂ TwoQubit :=
  Submodule.span ℂ (Set.range (slice ψ u w))

/-- The single-qubit support subspace of `ψ` at site `u`. -/
def singleSupport {V : Type*} [DecidableEq V] (ψ : State V) (u : V) : Submodule ℂ Qubit :=
  Submodule.span ℂ (Set.range (sliceOne ψ u))

/-! ### Basic `setTwo` and `applyTwoSite` lemmas -/

lemma setTwo_self {V : Type*} [DecidableEq V] (s : V → Fin 2) (u w : V) :
    setTwo s u w (s u) (s w) = s := by
  ext x
  simp only [setTwo]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

lemma setTwo_first {V : Type*} [DecidableEq V] (s : V → Fin 2) (u w : V) (a b : Fin 2) :
    setTwo s u w a b u = a := by
  simp [setTwo]

lemma setTwo_second {V : Type*} [DecidableEq V] (s : V → Fin 2) {u w : V} (h : u ≠ w)
    (a b : Fin 2) : setTwo s u w a b w = b := by
  simp [setTwo, h.symm]

lemma setTwo_setTwo {V : Type*} [DecidableEq V] (s : V → Fin 2) (u w : V)
    (a b a' b' : Fin 2) :
    setTwo (setTwo s u w a b) u w a' b' = setTwo s u w a' b' := by
  ext x
  simp only [setTwo]
  split_ifs <;> rfl

lemma applyTwoSite_eq_zero_iff {V : Type*} [DecidableEq V] (h : TwoQubitOp) {u w : V}
    (huw : u ≠ w) (ψ : State V) :
    applyTwoSite h u w ψ = 0 ↔ SatisfiesEdge (opKer h) u w ψ := by
  constructor
  · intro h0 t
    change h *ᵥ slice ψ u w t = 0
    ext ⟨p, q⟩
    have hval := congr_fun h0 (setTwo t u w p q)
    simp only [applyTwoSite, Pi.zero_apply, setTwo_first, setTwo_second _ huw, setTwo_setTwo] at hval
    simpa [Matrix.mulVec, dotProduct, slice] using hval
  · intro hsat
    ext s
    have ht := hsat s
    change h *ᵥ slice ψ u w s = 0 at ht
    have hval := congr_fun ht (s u, s w)
    simpa [applyTwoSite, Matrix.mulVec, dotProduct, slice] using hval

lemma satisfiesEdge_iff_pairSupport_le {V : Type*} [DecidableEq V]
    (K : Submodule ℂ TwoQubit) (u w : V) (ψ : State V) :
    SatisfiesEdge K u w ψ ↔ pairSupport ψ u w ≤ K := by
  simp [SatisfiesEdge, pairSupport, Submodule.span_le, Set.range_subset_iff]

lemma prodState_ne_zero {V : Type*} [Fintype V] {v : V → Qubit}
    (hv : ∀ x, v x ≠ 0) : prodState v ≠ 0 := by
  have hpick : ∀ x, ∃ a : Fin 2, v x a ≠ 0 := by
    intro x
    by_contra h
    push_neg at h
    exact hv x (funext h)
  choose s hs using hpick
  intro h0
  have := congr_fun h0 s
  simp only [prodState, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
  obtain ⟨x, _, hx⟩ := this
  exact hs x hx

lemma slice_prodState {V : Type*} [Fintype V] [DecidableEq V] (v : V → Qubit)
    {u w : V} (huw : u ≠ w) (t : V → Fin 2) :
    slice (prodState v) u w t =
      (∏ x ∈ (Finset.univ.erase u).erase w, v x (t x)) • tensorVec (v u) (v w) := by
  ext ⟨a, b⟩
  simp only [slice, prodState, Pi.smul_apply, smul_eq_mul, tensorVec]
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hw_mem : w ∈ (Finset.univ : Finset V).erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
  rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hw_mem]
  rw [setTwo_first, setTwo_second _ huw]
  have hprod :
      ∏ x ∈ (Finset.univ.erase u).erase w, v x (setTwo t u w a b x) =
      ∏ x ∈ (Finset.univ.erase u).erase w, v x (t x) := by
    refine Finset.prod_congr rfl ?_
    intro x hx
    have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
    have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [setTwo, hxu, hxw]
  rw [hprod]
  ring

lemma satisfiesEdge_prodState {V : Type*} [Fintype V] [DecidableEq V]
    (K : Submodule ℂ TwoQubit) (v : V → Qubit) {u w : V} (huw : u ≠ w)
    (hmem : tensorVec (v u) (v w) ∈ K) :
    SatisfiesEdge K u w (prodState v) := by
  intro t
  rw [slice_prodState v huw t]
  exact K.smul_mem _ hmem

lemma applyTwoSite_prodState_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (h : TwoQubitOp) (v : V → Qubit) {u w : V} (huw : u ≠ w)
    (hmem : tensorVec (v u) (v w) ∈ opKer h) :
    applyTwoSite h u w (prodState v) = 0 :=
  (applyTwoSite_eq_zero_iff h huw _).mpr (satisfiesEdge_prodState _ v huw hmem)

/-! ### Exact Energy Expectation Equivalence for Positive Semidefinite Interactions -/

/-- Edge energy expectation `⟨ψ, h_{u,w} ψ⟩`. -/
def edgeEnergy {V : Type*} [Fintype V] [DecidableEq V] (h : TwoQubitOp) (u w : V)
    (ψ : State V) : ℂ :=
  ∑ s : V → Fin 2, star (ψ s) * applyTwoSite h u w ψ s

lemma four_mul_edgeEnergy {V : Type*} [Fintype V] [DecidableEq V] (h : TwoQubitOp)
    {u w : V} (huw : u ≠ w) (ψ : State V) :
    (4 : ℂ) * edgeEnergy h u w ψ =
      ∑ t : V → Fin 2, star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t) := by
  -- Expand RHS as a sum over `t` and `(a, b) : Fin 2 × Fin 2`
  have hrhs :
      (∑ t : V → Fin 2, star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)) =
      ∑ p : Fin 2 × Fin 2, ∑ t : V → Fin 2,
        star (ψ (setTwo t u w p.1 p.2)) * applyTwoSite h u w ψ (setTwo t u w p.1 p.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, slice, applyTwoSite,
      setTwo_first, setTwo_second _ huw, setTwo_setTwo]
  -- For fixed `p = (a, b)` and fixed `s`, `setTwo t u w a b = s` iff `s u = a ∧ s w = b` and
  -- `t` agrees with `s` off `{u, w}`; summing over `p` partitions `t` by `(t u, t w)`!
  -- Actually even simpler: for each `p' = (c, d) : Fin 2 × Fin 2`, the map `s ↦ setTwo s u w c d`
  -- maps `{s}` onto `{t | t u = c ∧ t w = d}`, giving a bijection `(V → Fin 2) × (Fin 2 × Fin 2)`!
  let φ : (V → Fin 2) × (Fin 2 × Fin 2) → (V → Fin 2) × (Fin 2 × Fin 2) :=
    fun ⟨t, p⟩ => (setTwo t u w p.1 p.2, (t u, t w))
  have hφ_inv : Function.Involutive φ := by
    intro ⟨t, ⟨a, b⟩⟩
    ext x
    · simp only [φ, setTwo]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    · simp [φ, setTwo_first]
    · simp [φ, setTwo_second _ huw]
  have hbij :
      (∑ x : (V → Fin 2) × (Fin 2 × Fin 2),
        star (ψ (setTwo x.1 u w x.2.1 x.2.2)) * applyTwoSite h u w ψ (setTwo x.1 u w x.2.1 x.2.2)) =
      ∑ y : (V → Fin 2) × (Fin 2 × Fin 2),
        star (ψ y.1) * applyTwoSite h u w ψ y.1 := by
    refine Fintype.sum_equiv hφ_inv.toPerm _ _ fun ⟨t, ⟨a, b⟩⟩ => ?_
    rfl
  have h1 :
      (∑ p : Fin 2 × Fin 2, ∑ t : V → Fin 2,
        star (ψ (setTwo t u w p.1 p.2)) * applyTwoSite h u w ψ (setTwo t u w p.1 p.2)) =
      ∑ x : (V → Fin 2) × (Fin 2 × Fin 2),
        star (ψ (setTwo x.1 u w x.2.1 x.2.2)) * applyTwoSite h u w ψ (setTwo x.1 u w x.2.1 x.2.2) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [hrhs, h1, hbij, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num [edgeEnergy, Finset.mul_sum]

lemma edgeEnergy_nonneg_and_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {h : TwoQubitOp} (hh : h.PosSemidef) {u w : V} (huw : u ≠ w) (ψ : State V) :
    0 ≤ (edgeEnergy h u w ψ).re ∧ (edgeEnergy h u w ψ).im = 0 ∧
      (edgeEnergy h u w ψ = 0 ↔ applyTwoSite h u w ψ = 0) := by
  have h4 := four_mul_edgeEnergy h huw ψ
  have hterm : ∀ t : V → Fin 2,
      0 ≤ (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).re ∧
      (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).im = 0 := by
    intro t
    have hnn := hh.dotProduct_mulVec_nonneg (slice ψ u w t)
    rw [Complex.le_def] at hnn
    exact ⟨hnn.1, hnn.2.symm⟩
  have hre4 : (4 : ℝ) * (edgeEnergy h u w ψ).re =
      ∑ t : V → Fin 2, (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).re := by
    have := congr_arg Complex.re h4
    have hsum : (∑ t : V → Fin 2, star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).re =
        ∑ t : V → Fin 2, (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).re :=
      map_sum Complex.reAddGroupHom _ _
    rw [hsum] at this
    simpa [Complex.mul_re] using this
  have him4 : (4 : ℝ) * (edgeEnergy h u w ψ).im =
      ∑ t : V → Fin 2, (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).im := by
    have := congr_arg Complex.im h4
    have hsum : (∑ t : V → Fin 2, star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).im =
        ∑ t : V → Fin 2, (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).im :=
      map_sum Complex.imAddGroupHom _ _
    rw [hsum] at this
    simpa [Complex.mul_im] using this
  have hre_nn : 0 ≤ (edgeEnergy h u w ψ).re := by
    have hsum_nn : 0 ≤ ∑ t : V → Fin 2, (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).re :=
      Finset.sum_nonneg fun t _ => (hterm t).1
    linarith
  have him_zero : (edgeEnergy h u w ψ).im = 0 := by
    have hsum_im : ∑ t : V → Fin 2, (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).im = 0 :=
      Finset.sum_eq_zero fun t _ => (hterm t).2
    linarith
  refine ⟨hre_nn, him_zero, ?_⟩
  constructor
  · intro he0
    rw [applyTwoSite_eq_zero_iff h huw]
    intro t
    have hsum0 : ∑ t' : V → Fin 2, (star (slice ψ u w t') ⬝ᵥ (h *ᵥ slice ψ u w t')).re = 0 := by
      rw [← hre4, he0]; simp
    have ht_re : (star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => (hterm t').1)).mp hsum0 t (Finset.mem_univ t)
    have ht0 : star (slice ψ u w t) ⬝ᵥ (h *ᵥ slice ψ u w t) = 0 :=
      Complex.ext ht_re (hterm t).2
    exact hh.dotProduct_mulVec_zero_iff.mp ht0
  · intro happ
    simp [edgeEnergy, happ]

/-! ### Exact Frustration-Freeness Definitions on 1D and 2D Lattices -/

/-- 1D open chain of length `L` with translation-invariant nearest-neighbour interaction `h`. -/
def IsFF1DOpen (h : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSite h i ⟨i.val + 1, hi⟩ ψ = 0

/-- 2D open `L × L` square lattice (Shiraishi, arXiv:2611.07337, Eq. (1)) with possibly
    anisotropic nearest-neighbour interactions `hH` (horizontal) and `hV` (vertical). -/
def IsFF2DOpen (hH hV : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L) (hc : c.val + 1 < L),
      applyTwoSite hH (r, c) (r, ⟨c.val + 1, hc⟩) ψ = 0) ∧
    (∀ (r c : Fin L) (hr : r.val + 1 < L),
      applyTwoSite hV (r, c) (⟨r.val + 1, hr⟩, c) ψ = 0)

/-- 1D periodic ring of length `L` (`L ≥ 2`). -/
def IsFF1DPeriodic (h : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L), applyTwoSite h i ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ψ = 0

/-- 2D periodic `L × L` torus (`L ≥ 2`). -/
def IsFF2DPeriodic (hH hV : TwoQubitOp) (L : ℕ) : Prop :=
  ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
    (∀ (r c : Fin L),
      applyTwoSite hH (r, c) (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩) ψ = 0) ∧
    (∀ (r c : Fin L),
      applyTwoSite hV (r, c) (⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩, c) ψ = 0)

end PU2
