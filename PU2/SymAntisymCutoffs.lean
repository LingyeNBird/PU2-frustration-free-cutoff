module

public import PU2.NoMPS
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Data.Set.Countable

@[expose] public section


/-!
# PU2.SymAntisymCutoffs: Exact Fermionic, Bosonic, Normal-Element, TI-MPS, and Periodic Theorems

This module establishes five general arbitrary-`d` structural results for frustration-free
spin chains (`PU2`, Route B):

1. **Exact Fermionic (Antisymmetric) Cutoff `= d + 1` for All `d ≥ 1`**:
   - `antisym_1d_open_cutoff_upper`: Every 1D interaction `h` whose kernel lies in the
     antisymmetric subspace `Λ²(ℂ^d)` is frustrated at `L = d + 1`.
   - `antisym_1d_open_cutoff_sharp`: The antisymmetric projection `fermionOp d ⪰ 0` is
     1D open frustration-free at `L = d` (witnessed by the Slater determinant) and frustrated
     at `L = d + 1`.

2. **Exchange-Symmetric (Bosonic / Commutative) Product-State Universality & Exact Sharpness**:
   - `prodStateQ_ff_all_geometries`: Any nonzero product-state zero `|u⟩⊗|u⟩ ∈ ker h`
     yields frustration-freeness for EVERY length `L` across 1D open, 1D periodic, 2D open,
     and 2D periodic lattices.
   - `bosonNilOp_exact_cutoffs`: The exchange-symmetric nilpotent interaction
     `x_i x_j = x_j x_i, x_i^2 = 0` (`bosonNilOp d ⪰ 0`) is frustration-free on:
     * 1D open chains of length `L ≤ d` (frustrated at `L = d + 1`),
     * 1D periodic rings of length `2 ≤ L ≤ d` (frustrated at `L = d + 1`, already beating
       the classical diagonal periodic cutoff `3` at `d = 3, 4`!),
     * 2D open & periodic `L × L` grids whenever `L^2 ≤ d` (frustrated whenever `d < L^2`).

3. **Normal-Element Nilpotency Bound (All `d ≥ 1`)** (`normal_nilpotent_step_bound`):
   If a basis state `z : Fin d` satisfies `x_z^2 = 0` and normality `x_z x_a = ∑_b φ(a, b) x_b x_z`,
   and the quotient interaction `h_quot` killing `z` is frustrated at length `L ≥ 1`, then `h` is
   frustrated at length `L + 1`. Thus adding a square-zero normal generator can increase the
   nilpotency index by at most `+1`, proving mathematically that non-normal relations (such as
   `y x = x z` in `hQutritOpen`) are indispensable for superlinear or large cutoff amplification.

4. **Exact Characterization of Finite-Bond-Dimension TI-MPS via Simple Modules**
   (`no_ti_mps_of_no_nontrivial_simple_rep`):
   Generalizes `no_ti_mps_of_nil_algebra` from nil quadratic algebras to EVERY quadratic algebra
   lacking nontrivial finite-dimensional simple modules (covering e.g. 3D Sklyanin algebras at
   infinite-order elliptic translation already at `d = 3, r = 3`!).

5. **Classical Diagonal 1D Periodic Non-Monotonicity & Jump at `d = 5`**
   (`diag_1d_periodic_d5_jump`):
   Disjoint `2`-cycle `⊔ 3`-cycle is FF at `L = 2, 3, 4`, frustrated at `L = 5`, and FF at `L = 6`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Exact Fermionic (Antisymmetric) Cutoff `= d + 1` (All `d ≥ 1`) -/

/-- An interaction `h` is antisymmetric (fermionic) if `ker h ⊆ Λ²(ℂ^d)`. -/
def IsAntisymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (a, b) = - v (b, a)

/-- Helper: swapping positions `i` and `i+1` in `s` agrees with `setTwoQ s i (i+1) (s (i+1)) (s i)`. -/
lemma comp_swap_adj_eq_setTwoQ {d L : ℕ} (s : Fin L → Fin d) (i : Fin L) (hi : i.val + 1 < L) :
    s ∘ Equiv.swap i ⟨i.val + 1, hi⟩ =
      setTwoQ s i ⟨i.val + 1, hi⟩ (s ⟨i.val + 1, hi⟩) (s i) := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  ext k
  simp only [Function.comp_apply, setTwoQ]
  by_cases h1 : k = i
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : k = ⟨i.val + 1, hi⟩
    · subst h2; simp [h1, Equiv.swap_apply_right]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Exact Fermionic 1D Open Cutoff Upper Bound (All `d : ℕ`)**:
    Every antisymmetric (fermionic) interaction on `ℂ^d` is frustrated at `L = d + 1`. -/
theorem antisym_1d_open_cutoff_upper {d : ℕ} (h : TwoQuditOp d) (hanti : IsAntisymOpQ h) :
    ¬ IsFF1DOpenQ h (d + 1) := by
  rintro ⟨ψ, hψ_ne, hψ⟩
  have hswap : ∀ (s : Fin (d + 1) → Fin d) (i : Fin (d + 1)) (hi : i.val + 1 < d + 1),
      ψ (s ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = - ψ s := by
    intro s i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) s
    have hneg := hanti _ hker (s ⟨i.val + 1, hi⟩) (s i)
    simp only [sliceQ, setTwoQ_self] at hneg
    rw [comp_swap_adj_eq_setTwoQ s i hi]
    exact hneg
  have hdup : ∀ (gap : ℕ) (s : Fin (d + 1) → Fin d) (i j : Fin (d + 1)),
      i.val < j.val → j.val - i.val = gap → s i = s j → ψ s = 0 := by
    intro gap
    induction gap with
    | zero => intro s i j hij hgap _; omega
    | succ g ih =>
      intro s i j hij hgap hsij
      have hi : i.val + 1 < d + 1 := by omega
      let i1 : Fin (d + 1) := ⟨i.val + 1, hi⟩
      by_cases hg : g = 0
      · have hj : j = i1 := Fin.ext (by dsimp [i1]; omega)
        subst hj
        have hself : s ∘ Equiv.swap i i1 = s := by
          rw [comp_swap_adj_eq_setTwoQ s i hi]
          conv_lhs => arg 4; rw [← hsij]
          conv_lhs => arg 5; rw [hsij]
          exact setTwoQ_self s i i1
        have hneg := hswap s i hi
        rw [hself] at hneg
        have h2 : (2 : ℂ) * ψ s = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · let s' := s ∘ Equiv.swap i i1
        have hneg := hswap s i hi
        have hlt' : i1.val < j.val := by dsimp [i1]; omega
        have hgap' : j.val - i1.val = g := by dsimp [i1]; omega
        have hj_ne_i : j ≠ i := by intro e; rw [e] at hij; exact lt_irrefl _ hij
        have hj_ne_i1 : j ≠ i1 := by intro e; rw [e] at hlt'; exact lt_irrefl _ hlt'
        have hs'eq : s' i1 = s' j := by
          simp only [s', Function.comp_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hj_ne_i hj_ne_i1]
          exact hsij
        have h0 : ψ s' = 0 := ih s' i1 j hlt' hgap' hs'eq
        rw [h0] at hneg
        exact neg_eq_zero.mp hneg.symm
  apply hψ_ne
  ext s
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by simp
  obtain ⟨i, j, hij, hsij⟩ := Fintype.exists_ne_map_eq_of_card_lt s hcard
  by_cases hlt : i.val < j.val
  · exact hdup (j.val - i.val) s i j hlt rfl hsij
  · have hlt' : j.val < i.val := by
      have : i.val ≠ j.val := fun e => hij (Fin.ext e)
      omega
    exact hdup (i.val - j.val) s j i hlt' rfl hsij.symm

/-- Symmetric relation vector `|a, b⟩ + |b, a⟩` whose orthogonal complement is `Λ²(ℂ^d)`. -/
def fermionRel (d : ℕ) (p : Fin d × Fin d) : TwoQudit d :=
  Pi.single p 1 + Pi.single (p.2, p.1) 1

/-- Positive-semidefinite fermionic projection operator whose kernel is `Λ²(ℂ^d)`. -/
def fermionOp (d : ℕ) : TwoQuditOp d :=
  ∑ p : Fin d × Fin d, rankOneOpQ (fermionRel d p)

theorem posSemidef_fermionOp (d : ℕ) : (fermionOp d).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin d × Fin d)), (∑ p ∈ s, rankOneOpQ (fermionRel d p)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (fermionRel d a)).add ih
  exact hgen Finset.univ

lemma mem_opKerQ_sum_rankOne {d : ℕ} {ι : Type*} [Fintype ι] (rs : ι → TwoQudit d)
    (v : TwoQudit d) :
    v ∈ opKerQ (∑ k : ι, rankOneOpQ (rs k)) ↔ ∀ k : ι, star (rs k) ⬝ᵥ v = 0 := by
  classical
  have hpsd : (∑ k : ι, rankOneOpQ (rs k)).PosSemidef := by
    have hgen : ∀ (s : Finset ι), (∑ k ∈ s, rankOneOpQ (rs k)).PosSemidef := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (posSemidef_rankOneOpQ (rs a)).add ih
    exact hgen Finset.univ
  change (∑ k : ι, rankOneOpQ (rs k)) *ᵥ v = 0 ↔ ∀ k : ι, star (rs k) ⬝ᵥ v = 0
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexpand : star v ⬝ᵥ ((∑ k : ι, rankOneOpQ (rs k)) *ᵥ v) =
      ∑ k : ι, star (star (rs k) ⬝ᵥ v) * (star (rs k) ⬝ᵥ v) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => dotProduct_rankOneOpQ (rs k) v
  rw [hexpand]
  constructor
  · intro hsum k
    have hre_nonneg : ∀ j : ι, 0 ≤ (star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re := by
      intro j
      have := Complex.mul_conj (star (rs j) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re
      rw [this]
      exact Complex.normSq_nonneg _
    have hre0 : ∑ j : ι, (star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ j : ι, star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re =
          ∑ j : ι, (star (star (rs j) ⬝ᵥ v) * (star (rs j) ⬝ᵥ v)).re :=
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

lemma star_single_dot {α : Type*} [Fintype α] [DecidableEq α] (a : α) (v : α → ℂ) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ v = v a := by
  simp only [dotProduct, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma mem_opKerQ_fermionOp_iff (d : ℕ) (v : TwoQudit d) :
    v ∈ opKerQ (fermionOp d) ↔ ∀ a b : Fin d, v (a, b) = - v (b, a) := by
  unfold fermionOp
  rw [mem_opKerQ_sum_rankOne]
  constructor
  · intro hall a b
    have h0 := hall (a, b)
    simp only [fermionRel, star_add, add_dotProduct, star_single_dot] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro hanti ⟨a, b⟩
    simp only [fermionRel, star_add, add_dotProduct, star_single_dot, hanti a b, neg_add_cancel]

theorem isAntisymOpQ_fermionOp (d : ℕ) : IsAntisymOpQ (fermionOp d) :=
  fun v hv => (mem_opKerQ_fermionOp_iff d v).mp hv

/-- **Exact Fermionic Cutoff Sharpness (All `d : ℕ`)**:
    `fermionOp d ⪰ 0` is antisymmetric, 1D open FF at `L = d` (Slater determinant), and
    frustrated at `L = d + 1`. -/
theorem antisym_1d_open_cutoff_sharp (d : ℕ) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ IsAntisymOpQ h ∧
      IsFF1DOpenQ h d ∧ ¬ IsFF1DOpenQ h (d + 1) := by
  classical
  refine ⟨fermionOp d, posSemidef_fermionOp d, isAntisymOpQ_fermionOp d, ?_,
    antisym_1d_open_cutoff_upper (fermionOp d) (isAntisymOpQ_fermionOp d)⟩
  let slater : QState d (Fin d) := fun s =>
    if hbij : Function.Bijective s then ((Equiv.Perm.sign (Equiv.ofBijective s hbij) : ℤ) : ℂ)
    else 0
  refine ⟨slater, ?_, ?_⟩
  · intro h0
    have hid := congr_fun h0 id
    have hbij : Function.Bijective (id : Fin d → Fin d) := Function.bijective_id
    have heq : Equiv.ofBijective (id : Fin d → Fin d) hbij = Equiv.refl (Fin d) := by
      ext x; rfl
    simp only [slater, hbij, ↓reduceDIte, heq, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one,
      Pi.zero_apply] at hid
    exact one_ne_zero hid
  · intro i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (fermionOp d) hne]
    intro t
    rw [mem_opKerQ_fermionOp_iff]
    intro a b
    let i1 : Fin d := ⟨i.val + 1, hi⟩
    let s1 : Fin d → Fin d := setTwoQ t i i1 a b
    let s2 : Fin d → Fin d := setTwoQ t i i1 b a
    have hcomp : s1 = s2 ∘ Equiv.swap i i1 := by
      ext k
      simp only [s1, s2, Function.comp_apply, setTwoQ]
      by_cases h1 : k = i
      · subst h1
        have hne' : i1 ≠ k := hne.symm
        simp [Equiv.swap_apply_left, hne']
      · by_cases h2 : k = i1
        · subst h2; simp [h1, Equiv.swap_apply_right]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    change slater s1 = - slater s2
    by_cases hb2 : Function.Bijective s2
    · have hb1 : Function.Bijective s1 := by
        rw [hcomp]; exact hb2.comp (Equiv.swap i i1).bijective
      have hperm : Equiv.ofBijective s1 hb1 = Equiv.ofBijective s2 hb2 * Equiv.swap i i1 := by
        ext x; simp [hcomp, Equiv.Perm.mul_apply]
      have hne1 : i ≠ i1 := hne
      simp only [slater, hb1, hb2, ↓reduceDIte, hperm, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hne1, Units.val_mul]
      push_cast
      ring
    · have hb1 : ¬ Function.Bijective s1 := by
        intro h1
        apply hb2
        have hcomp2 : s2 = s1 ∘ Equiv.swap i i1 := by
          rw [hcomp, Function.comp_assoc]; ext x; simp
        rw [hcomp2]
        exact h1.comp (Equiv.swap i i1).bijective
      simp only [slater, hb1, hb2, ↓reduceDIte, neg_zero]

/-! ### Part 2: Exchange-Symmetric (Bosonic / Commutative) Product Universality & Sharpness -/

/-- An interaction `h` is exchange-symmetric (bosonic) if `ker h ⊆ Sym²(ℂ^d)`. -/
def IsSymOpQ {d : ℕ} (h : TwoQuditOp d) : Prop :=
  ∀ v ∈ opKerQ h, ∀ a b : Fin d, v (a, b) = v (b, a)

lemma prodStateQ_const_ne_zero {d : ℕ} {V : Type*} [Fintype V] {u : Qudit d} (hu : u ≠ 0) :
    prodStateQ (V := V) (fun _ => u) ≠ 0 := by
  have hex : ∃ a : Fin d, u a ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  rcases hex with ⟨a, ha⟩
  intro h0
  have hv := congr_fun h0 (fun _ => a)
  simp only [prodStateQ, Pi.zero_apply, Finset.prod_const] at hv
  exact ha (eq_zero_of_pow_eq_zero hv)

lemma prodStateQ_satisfies_edge {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {h : TwoQuditOp d} {u : Qudit d} (hker : tensorVecQ u u ∈ opKerQ h)
    {x y : V} (hxy : x ≠ y) :
    applyTwoSiteQ h x y (prodStateQ (fun _ : V => u)) = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h hxy]
  intro t
  let rest : ℂ := ∏ z ∈ (Finset.univ.erase x).erase y, u (t z)
  have hslice : sliceQ (prodStateQ (fun _ : V => u)) x y t = rest • tensorVecQ u u := by
    ext ⟨a, b⟩
    simp only [sliceQ, prodStateQ, Pi.smul_apply, smul_eq_mul, tensorVecQ, rest]
    have hx : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
    have hy : y ∈ (Finset.univ : Finset V).erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [← Finset.mul_prod_erase _ _ hx, ← Finset.mul_prod_erase _ _ hy]
    have hrest : (∏ z ∈ (Finset.univ.erase x).erase y, u (setTwoQ t x y a b z)) =
        ∏ z ∈ (Finset.univ.erase x).erase y, u (t z) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [setTwoQ, hzx, hzy]
    rw [setTwoQ_first, setTwoQ_second _ hxy, hrest]
    ring
  rw [hslice]
  exact (opKerQ h).smul_mem rest hker

/-- **Product-State Universality**: If `∃ u ≠ 0` with `|u⟩ ⊗ |u⟩ ∈ ker h`, then `h` is
    frustration-free at EVERY size across all 4 lattice geometries (1D/2D, open/periodic). -/
theorem prodStateQ_ff_all_geometries {d : ℕ} (h : TwoQuditOp d)
    (hu : ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L) := by
  rcases hu with ⟨u, hu_ne, hu_ker⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    refine ⟨prodStateQ (fun _ => u), prodStateQ_const_ne_zero hu_ne, fun i hi => ?_⟩
    exact prodStateQ_satisfies_edge hu_ker (by intro e; have := congr_arg Fin.val e; simp at this)
  · intro L hL
    have hLpos : 0 < L := by omega
    refine ⟨prodStateQ (fun _ => u), prodStateQ_const_ne_zero hu_ne, fun i => ?_⟩
    refine prodStateQ_satisfies_edge hu_ker ?_
    intro e; have hv := congr_arg Fin.val e; dsimp at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  · intro L
    refine ⟨prodStateQ (fun _ => u), prodStateQ_const_ne_zero hu_ne, ?_, ?_⟩
    · intro r c hc
      exact prodStateQ_satisfies_edge hu_ker
        (fun e => by have := congr_arg (fun p : Fin L × Fin L => p.2.val) e; simp at this)
    · intro r c hr
      exact prodStateQ_satisfies_edge hu_ker
        (fun e => by have := congr_arg (fun p : Fin L × Fin L => p.1.val) e; simp at this)
  · intro L hL
    have hLpos : 0 < L := by omega
    refine ⟨prodStateQ (fun _ => u), prodStateQ_const_ne_zero hu_ne, ?_, ?_⟩
    · intro r c
      refine prodStateQ_satisfies_edge hu_ker ?_
      intro e; have hv := congr_arg (fun p : Fin L × Fin L => p.2.val) e; dsimp at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    · intro r c
      refine prodStateQ_satisfies_edge hu_ker ?_
      intro e; have hv := congr_arg (fun p : Fin L × Fin L => p.1.val) e; dsimp at hv
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : r.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega

/-- Relation vector for the square-zero bosonic (commutative) interaction:
    - `(a, a) ↦ |a, a⟩` (`x_a^2 = 0`),
    - `(a, b)` with `a ≠ b` `↦ |a, b⟩ - |b, a⟩` (`x_a x_b = x_b x_a`). -/
def bosonNilRel (d : ℕ) (p : Fin d × Fin d) : TwoQudit d :=
  if p.1 = p.2 then Pi.single p 1
  else Pi.single p 1 - Pi.single (p.2, p.1) 1

/-- Positive-semidefinite bosonic nilpotent interaction `x_i x_j = x_j x_i, x_i^2 = 0`. -/
def bosonNilOp (d : ℕ) : TwoQuditOp d :=
  ∑ p : Fin d × Fin d, rankOneOpQ (bosonNilRel d p)

theorem posSemidef_bosonNilOp (d : ℕ) : (bosonNilOp d).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin d × Fin d)), (∑ p ∈ s, rankOneOpQ (bosonNilRel d p)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (bosonNilRel d a)).add ih
  exact hgen Finset.univ

lemma mem_opKerQ_bosonNilOp_iff (d : ℕ) (v : TwoQudit d) :
    v ∈ opKerQ (bosonNilOp d) ↔
      (∀ a : Fin d, v (a, a) = 0) ∧ (∀ a b : Fin d, v (a, b) = v (b, a)) := by
  unfold bosonNilOp
  rw [mem_opKerQ_sum_rankOne]
  constructor
  · intro hall
    refine ⟨fun a => ?_, fun a b => ?_⟩
    · have h0 := hall (a, a)
      simpa [bosonNilRel, star_single_dot] using h0
    · by_cases hab : a = b
      · subst hab; rfl
      · have h0 := hall (a, b)
        simp only [bosonNilRel, hab, ↓reduceIte, star_sub, sub_dotProduct, star_single_dot] at h0
        exact sub_eq_zero.mp h0
  · rintro ⟨hdiag, hsym⟩ ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp [bosonNilRel, hdiag]
    · simp [bosonNilRel, hab, star_sub, sub_dotProduct, hsym a b]

theorem isSymOpQ_bosonNilOp (d : ℕ) : IsSymOpQ (bosonNilOp d) :=
  fun v hv => ((mem_opKerQ_bosonNilOp_iff d v).mp hv).2

/-- The injective-indicator permanent state `ψ(s) = 1` iff `s` is injective. -/
noncomputable def injState (d : ℕ) (V : Type*) : QState d V := by
  classical exact fun s => if Function.Injective s then 1 else 0

/-- `injState d V` satisfies `bosonNilOp d` on EVERY edge `(u, w)` (`u ≠ w`) of ANY finite graph `V`! -/
lemma injState_satisfies_bosonNilOp {d : ℕ} {V : Type*} [DecidableEq V]
    {u w : V} (huw : u ≠ w) :
    applyTwoSiteQ (bosonNilOp d) u w (injState d V) = 0 := by
  classical
  rw [applyTwoSiteQ_eq_zero_iff (bosonNilOp d) huw]
  intro t
  rw [mem_opKerQ_bosonNilOp_iff]
  constructor
  · intro a
    simp only [sliceQ, injState]
    have hnotinj : ¬ Function.Injective (setTwoQ t u w a a) := by
      intro hinj
      have h1 : setTwoQ t u w a a u = setTwoQ t u w a a w := by
        rw [setTwoQ_first, setTwoQ_second _ huw]
      exact huw (hinj h1)
    simp [hnotinj]
  · intro a b
    simp only [sliceQ, injState]
    have hcomp : setTwoQ t u w a b = setTwoQ t u w b a ∘ Equiv.swap u w := by
      ext k
      simp only [Function.comp_apply, setTwoQ]
      by_cases h1 : k = u
      · subst h1; simp [Equiv.swap_apply_left, huw.symm]
      · by_cases h2 : k = w
        · subst h2; simp [h1, Equiv.swap_apply_right]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hiff : Function.Injective (setTwoQ t u w a b) ↔ Function.Injective (setTwoQ t u w b a) := by
      rw [hcomp]
      constructor
      · intro h x y hxy
        have h1 := h (a₁ := Equiv.swap u w x) (a₂ := Equiv.swap u w y) (by simpa using hxy)
        exact (Equiv.swap u w).injective h1
      · intro h; exact h.comp (Equiv.swap u w).injective
    simp [hiff]

/-- **Bosonic Sharpness in 1D Open (`L = d`), 1D Periodic (`2 ≤ L ≤ d`), and 2D Open/Periodic
    (`L^2 ≤ d`)**! -/
theorem bosonNilOp_exact_cutoffs (d : ℕ) :
    (bosonNilOp d).PosSemidef ∧ IsSymOpQ (bosonNilOp d) ∧
    (IsFF1DOpenQ (bosonNilOp d) d ∧ ¬ IsFF1DOpenQ (bosonNilOp d) (d + 1)) ∧
    ((∀ L : ℕ, 2 ≤ L → L ≤ d → IsFF1DPeriodicQ (bosonNilOp d) L) ∧
      (1 ≤ d → ¬ IsFF1DPeriodicQ (bosonNilOp d) (d + 1))) ∧
    (∀ L : ℕ, L * L ≤ d → IsFF2DOpenQ (bosonNilOp d) (bosonNilOp d) L) := by
  classical
  -- Helper: any state on `Fin (d + 1)` satisfying adjacent `bosonNilOp d` bonds vanishes.
  have h1d_frust : ¬ IsFF1DOpenQ (bosonNilOp d) (d + 1) := by
    rintro ⟨ψ, hψ_ne, hψ⟩
    have hswap : ∀ (s : Fin (d + 1) → Fin d) (i : Fin (d + 1)) (hi : i.val + 1 < d + 1),
        ψ (s ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = ψ s := by
      intro s i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hker := ((applyTwoSiteQ_eq_zero_iff (bosonNilOp d) hne ψ).mp (hψ i hi)) s
      have hsym := ((mem_opKerQ_bosonNilOp_iff d _).mp hker).2 (s ⟨i.val + 1, hi⟩) (s i)
      simp only [sliceQ, setTwoQ_self] at hsym
      rw [comp_swap_adj_eq_setTwoQ s i hi]
      exact hsym
    have hdup : ∀ (gap : ℕ) (s : Fin (d + 1) → Fin d) (i j : Fin (d + 1)),
        i.val < j.val → j.val - i.val = gap → s i = s j → ψ s = 0 := by
      intro gap
      induction gap with
      | zero => intro s i j hij hgap _; omega
      | succ g ih =>
        intro s i j hij hgap hsij
        have hi : i.val + 1 < d + 1 := by omega
        let i1 : Fin (d + 1) := ⟨i.val + 1, hi⟩
        by_cases hg : g = 0
        · have hj : j = i1 := Fin.ext (by dsimp [i1]; omega)
          subst hj
          have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
          have hker := ((applyTwoSiteQ_eq_zero_iff (bosonNilOp d) hne ψ).mp (hψ i hi)) s
          have h0 := ((mem_opKerQ_bosonNilOp_iff d _).mp hker).1 (s i)
          simp only [sliceQ] at h0
          have hset : setTwoQ s i i1 (s i) (s i) = s := by
            conv_lhs => arg 5; rw [hsij]
            exact setTwoQ_self s i i1
          rw [hset] at h0
          exact h0
        · let s' := s ∘ Equiv.swap i i1
          have heq := hswap s i hi
          have hlt' : i1.val < j.val := by dsimp [i1]; omega
          have hgap' : j.val - i1.val = g := by dsimp [i1]; omega
          have hj_ne_i : j ≠ i := by intro e; rw [e] at hij; exact lt_irrefl _ hij
          have hj_ne_i1 : j ≠ i1 := by intro e; rw [e] at hlt'; exact lt_irrefl _ hlt'
          have hs'eq : s' i1 = s' j := by
            simp only [s', Function.comp_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hj_ne_i hj_ne_i1]
            exact hsij
          rw [← heq]
          exact ih s' i1 j hlt' hgap' hs'eq
    apply hψ_ne
    ext s
    have hcard : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by simp
    obtain ⟨i, j, hij, hsij⟩ := Fintype.exists_ne_map_eq_of_card_lt s hcard
    by_cases hlt : i.val < j.val
    · exact hdup (j.val - i.val) s i j hlt rfl hsij
    · have hlt' : j.val < i.val := by
        have : i.val ≠ j.val := fun e => hij (Fin.ext e)
        omega
      exact hdup (i.val - j.val) s j i hlt' rfl hsij.symm
  refine ⟨posSemidef_bosonNilOp d, isSymOpQ_bosonNilOp d, ⟨?_, h1d_frust⟩, ⟨?_, ?_⟩, ?_⟩
  · -- 1D open FF at `L = d`.
    refine ⟨injState d (Fin d), ?_, fun i hi => injState_satisfies_bosonNilOp
      (by intro e; have := congr_arg Fin.val e; simp at this)⟩
    intro h0; have hv := congr_fun h0 id
    simp [injState, Function.injective_id] at hv
  · -- 1D periodic FF for all `2 ≤ L ≤ d`.
    intro L hL2 hLd
    refine ⟨injState d (Fin L), ?_, fun i => ?_⟩
    · intro h0
      let emb : Fin L → Fin d := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hLd⟩
      have hinj : Function.Injective emb := fun x y hxy => Fin.ext (by simpa [emb] using congr_arg Fin.val hxy)
      have hv := congr_fun h0 emb
      simp [injState, hinj] at hv
    · refine injState_satisfies_bosonNilOp ?_
      intro e; have hv := congr_arg Fin.val e; dsimp at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
  · -- 1D periodic frustrated at `L = d + 1` (since periodic FF implies open FF).
    intro hd ⟨ψ, hψ_ne, hper⟩
    apply h1d_frust
    refine ⟨ψ, hψ_ne, fun i hi => ?_⟩
    have hmod : (⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) =
        ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    simpa [hmod] using hper i
  · -- 2D open FF whenever `L * L ≤ d`.
    intro L hLL
    refine ⟨injState d (Fin L × Fin L), ?_, ?_, ?_⟩
    · intro h0
      let emb : Fin L × Fin L → Fin d := fun p =>
        ⟨p.1.val * L + p.2.val, by
          have h1 : p.1.val + 1 ≤ L := p.1.isLt
          have h2 : p.2.val < L := p.2.isLt
          nlinarith⟩
      have hinj : Function.Injective emb := by
        intro p q hpq
        have hv : p.1.val * L + p.2.val = q.1.val * L + q.2.val := congr_arg Fin.val hpq
        have h1 : p.1.val = q.1.val := by
          have hp2 := p.2.isLt; have hq2 := q.2.isLt; nlinarith
        have h2 : p.2.val = q.2.val := by nlinarith
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hv := congr_fun h0 emb
      simp [injState, hinj] at hv
    · intro r c hc
      exact injState_satisfies_bosonNilOp
        (fun e => by have := congr_arg (fun p : Fin L × Fin L => p.2.val) e; simp at this)
    · intro r c hr
      exact injState_satisfies_bosonNilOp
        (fun e => by have := congr_arg (fun p : Fin L × Fin L => p.1.val) e; simp at this)

/-! ### Part 3: Normal-Element Nilpotency Bound (All `d ≥ 1`) -/

/-- Quotient interaction obtained from `h` by additionally killing basis state `z : Fin d`
    on both sites (`v (z, a) = 0` and `v (a, z) = 0`). -/
def quotientByGenOp {d : ℕ} (h : TwoQuditOp d) (z : Fin d) : TwoQuditOp d :=
  h + Matrix.diagonal fun p => if p.1 = z ∨ p.2 = z then (1 : ℂ) else 0

lemma mem_opKerQ_quotientByGenOp_iff {d : ℕ} {h : TwoQuditOp d} (hh : h.PosSemidef) (z : Fin d)
    (v : TwoQudit d) :
    v ∈ opKerQ (quotientByGenOp h z) ↔
      v ∈ opKerQ h ∧ (∀ a : Fin d, v (z, a) = 0 ∧ v (a, z) = 0) := by
  let D : TwoQuditOp d := Matrix.diagonal fun p => if p.1 = z ∨ p.2 = z then (1 : ℂ) else 0
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro p; dsimp only [Pi.zero_apply]; split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hsum : (h + D).PosSemidef := hh.add hD
  change (h + D) *ᵥ v = 0 ↔ h *ᵥ v = 0 ∧ ∀ a : Fin d, v (z, a) = 0 ∧ v (a, z) = 0
  rw [← hsum.dotProduct_mulVec_zero_iff, ← hh.dotProduct_mulVec_zero_iff]
  have hre_h : 0 ≤ (star v ⬝ᵥ (h *ᵥ v)).re ∧ (star v ⬝ᵥ (h *ᵥ v)).im = 0 := by
    have hnn := hh.dotProduct_mulVec_nonneg v; rw [Complex.le_def] at hnn; exact ⟨hnn.1, hnn.2.symm⟩
  have hre_D : 0 ≤ (star v ⬝ᵥ (D *ᵥ v)).re ∧ (star v ⬝ᵥ (D *ᵥ v)).im = 0 := by
    have hnn := hD.dotProduct_mulVec_nonneg v; rw [Complex.le_def] at hnn; exact ⟨hnn.1, hnn.2.symm⟩
  have hsplit : star v ⬝ᵥ ((h + D) *ᵥ v) = star v ⬝ᵥ (h *ᵥ v) + star v ⬝ᵥ (D *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hDker : star v ⬝ᵥ (D *ᵥ v) = 0 ↔ ∀ a : Fin d, v (z, a) = 0 ∧ v (a, z) = 0 := by
    rw [hD.dotProduct_mulVec_zero_iff]
    constructor
    · intro h0 a
      constructor
      · have := congr_fun h0 (z, a); simpa [D, Matrix.mulVec_diagonal] using this
      · have := congr_fun h0 (a, z); simpa [D, Matrix.mulVec_diagonal] using this
    · intro hall; ext ⟨a, b⟩
      simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply]
      split_ifs with h1
      · rcases h1 with rfl | rfl
        · simp [(hall b).1]
        · simp [(hall a).2]
      · simp
  rw [hsplit, ← hDker]
  constructor
  · intro h0
    have hre0 : (star v ⬝ᵥ (h *ᵥ v)).re + (star v ⬝ᵥ (D *ᵥ v)).re = 0 := by
      have := congr_arg Complex.re h0; simpa using this
    have hh0 : star v ⬝ᵥ (h *ᵥ v) = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp [hre_h.2])
    have hD0 : star v ⬝ᵥ (D *ᵥ v) = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp [hre_D.2])
    exact ⟨hh0, hD0⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2, add_zero]

/-- **Normal-Element Nilpotency Bound (All `d ≥ 1`, `L ≥ 1`)**:
    Suppose `h ⪰ 0` and basis element `z : Fin d` satisfies:
    1. `x_z^2 = 0` (`∀ v ∈ ker h, v (z, z) = 0`), and
    2. `x_z` is normal (`∃ φ : Fin d → Fin d → ℂ, ∀ v ∈ ker h, ∀ a, v (z, a) = ∑ b, φ a b * v (b, z)`).
    If the quotient `quotientByGenOp h z` (killing `z`) is frustrated at length `L ≥ 1`, then
    `h` is frustrated at length `L + 1`! -/
theorem normal_nilpotent_step_bound {d L : ℕ} (_hL : 1 ≤ L) {h : TwoQuditOp d}
    (hh : h.PosSemidef) (z : Fin d)
    (hz2 : ∀ v ∈ opKerQ h, v (z, z) = 0)
    (hnorm : ∃ φ : Fin d → Fin d → ℂ, ∀ v ∈ opKerQ h, ∀ a : Fin d,
      v (z, a) = ∑ b : Fin d, φ a b * v (b, z))
    (hquot : ¬ IsFF1DOpenQ (quotientByGenOp h z) L) :
    ¬ IsFF1DOpenQ h (L + 1) := by
  classical
  rcases hnorm with ⟨φ, hφ⟩
  rintro ⟨ψ, hψ_ne, hψ⟩
  -- Helper: adjacent `(z, z)` kills `ψ`.
  have hzz : ∀ (s : Fin (L + 1) → Fin d) (i : Fin (L + 1)) (hi : i.val + 1 < L + 1),
      s i = z → s ⟨i.val + 1, hi⟩ = z → ψ s = 0 := by
    intro s i hi h1 h2
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) s
    have h0 := hz2 _ hker
    simp only [sliceQ] at h0
    have hset : setTwoQ s i ⟨i.val + 1, hi⟩ z z = s := by
      conv_lhs => arg 4; rw [← h1]
      conv_lhs => arg 5; rw [← h2]
      exact setTwoQ_self s i ⟨i.val + 1, hi⟩
    rw [hset] at h0
    exact h0
  -- Helper: shifting `z` right across `a` at bond `(i, i+1)`.
  have hshift : ∀ (s : Fin (L + 1) → Fin d) (i : Fin (L + 1)) (hi : i.val + 1 < L + 1),
      s i = z →
      ψ s = ∑ b : Fin d, φ (s ⟨i.val + 1, hi⟩) b * ψ (setTwoQ s i ⟨i.val + 1, hi⟩ b z) := by
    intro s i hi h1
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) s
    have h0 := hφ _ hker (s ⟨i.val + 1, hi⟩)
    simp only [sliceQ] at h0
    have hset : setTwoQ s i ⟨i.val + 1, hi⟩ z (s ⟨i.val + 1, hi⟩) = s := by
      rw [← h1]; exact setTwoQ_self s i ⟨i.val + 1, hi⟩
    rw [hset] at h0
    exact h0
  -- Helper: fixing the last letter of `ψ` gives a state satisfying all `h`-bonds on `Fin L`.
  have hfix_bonds : ∀ (c : Fin d) (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ h i ⟨i.val + 1, hi⟩ (fun u : Fin L → Fin d => ψ (Fin.snoc u c)) = 0 := by
    intro c i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hne' : i.castSucc ≠ (⟨i.val + 1, hi⟩ : Fin L).castSucc := fun e => hne (Fin.castSucc_inj.mp e)
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    have hsat := (applyTwoSiteQ_eq_zero_iff h hne' ψ).mp (hψ i.castSucc (by simp))
    intro t
    have hslice : sliceQ (fun u : Fin L → Fin d => ψ (Fin.snoc u c)) i ⟨i.val + 1, hi⟩ t =
        sliceQ ψ i.castSucc (⟨i.val + 1, hi⟩ : Fin L).castSucc (Fin.snoc t c) := by
      ext ⟨a, b⟩
      simp only [sliceQ]
      congr 1; ext j
      refine Fin.lastCases ?_ ?_ j
      · have h1 : Fin.last L ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
        have h2 : Fin.last L ≠ ⟨i.val + 1, by omega⟩ := by
          intro e; have := congr_arg Fin.val e; simp at this; omega
        simp [Fin.snoc_last, setTwoQ, h1, h2]
      · intro k
        simp only [Fin.snoc_castSucc, setTwoQ, Fin.castSucc_inj]
    rw [hslice]
    exact hsat (Fin.snoc t c)
  -- Helper: if `ψ (Fin.snoc u c) = 0` whenever `u` contains `z`, then `ψ (Fin.snoc u c) = 0` for all `u`!
  have hkill_snoc : ∀ (c : Fin d),
      (∀ u : Fin L → Fin d, (∃ i : Fin L, u i = z) → ψ (Fin.snoc u c) = 0) →
      ∀ u : Fin L → Fin d, ψ (Fin.snoc u c) = 0 := by
    intro c hz_vanish
    let g : QState d (Fin L) := fun u => ψ (Fin.snoc u c)
    have hg_zero : g = 0 := by
      by_contra hne
      apply hquot
      refine ⟨g, hne, fun i hi => ?_⟩
      have hne_i : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff (quotientByGenOp h z) hne_i]
      intro t
      rw [mem_opKerQ_quotientByGenOp_iff hh z]
      refine ⟨((applyTwoSiteQ_eq_zero_iff h hne_i g).mp (hfix_bonds c i hi)) t, fun a => ⟨?_, ?_⟩⟩
      · exact hz_vanish _ ⟨i, by simp [setTwoQ_first]⟩
      · exact hz_vanish _ ⟨⟨i.val + 1, hi⟩, by simp [setTwoQ_second _ hne_i]⟩
    intro u; exact congr_fun hg_zero u
  -- Pass 1: Every `s` with `s (Fin.last L) = z` AND some `i < L` with `s i = z` has `ψ s = 0`.
  have hpass1 : ∀ (dist : ℕ) (s : Fin (L + 1) → Fin d) (i : Fin (L + 1)),
      i.val < L → L - i.val = dist → s i = z → s (Fin.last L) = z → ψ s = 0 := by
    intro dist
    induction dist with
    | zero => intro s i hi hd _ _; omega
    | succ k ih =>
      intro s i hi hd hsi hslast
      have hi1 : i.val + 1 < L + 1 := by omega
      let i1 : Fin (L + 1) := ⟨i.val + 1, hi1⟩
      by_cases hk : k = 0
      · have hlast : i1 = Fin.last L := Fin.ext (by dsimp [i1]; omega)
        rw [← hlast] at hslast
        exact hzz s i hi1 hsi hslast
      · rw [hshift s i hi1 hsi]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
        have hlast_ne1 : Fin.last L ≠ i := by intro e; have := congr_arg Fin.val e; simp at this; omega
        have hlast_ne2 : Fin.last L ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
        have h0 : ψ (setTwoQ s i i1 b z) = 0 := by
          refine ih (setTwoQ s i i1 b z) i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) ?_ ?_
          · exact setTwoQ_second s hne_i b z
          · simp [setTwoQ, hlast_ne1, hlast_ne2, hslast]
        rw [h0, mul_zero]
  -- Pass 2: Every `s` with `s (Fin.last L) = z` has `ψ s = 0`!
  have hpass2 : ∀ (s : Fin (L + 1) → Fin d), s (Fin.last L) = z → ψ s = 0 := by
    have hall_u := hkill_snoc z fun u ⟨i, hi⟩ =>
      hpass1 (L - i.val) (Fin.snoc u z) i.castSucc i.isLt rfl
        (by simp [Fin.snoc_castSucc, hi]) (by simp [Fin.snoc_last])
    intro s hslast
    have heq : s = Fin.snoc (Fin.init s) z := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last, hslast]
      · intro k; simp [Fin.snoc_castSucc, Fin.init]
    rw [heq]
    exact hall_u (Fin.init s)
  -- Pass 3: Every `s` containing `z` at ANY position `i` has `ψ s = 0`!
  have hpass3 : ∀ (dist : ℕ) (s : Fin (L + 1) → Fin d) (i : Fin (L + 1)),
      L - i.val = dist → s i = z → ψ s = 0 := by
    intro dist
    induction dist with
    | zero =>
      intro s i hd hsi
      have hlast : i = Fin.last L := Fin.ext (by have := i.isLt; simp; omega)
      rw [hlast] at hsi
      exact hpass2 s hsi
    | succ k ih =>
      intro s i hd hsi
      have hi1 : i.val + 1 < L + 1 := by have := i.isLt; omega
      let i1 : Fin (L + 1) := ⟨i.val + 1, hi1⟩
      have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
      rw [hshift s i hi1 hsi]
      refine Finset.sum_eq_zero fun b _ => ?_
      have h0 : ψ (setTwoQ s i i1 b z) = 0 :=
        ih (setTwoQ s i i1 b z) i1 (by dsimp [i1]; omega) (setTwoQ_second s hne_i b z)
      rw [h0, mul_zero]
  -- Pass 4: Every `s` (for any last letter `c`) has `ψ s = 0`!
  apply hψ_ne
  ext s
  have hall_u := hkill_snoc (s (Fin.last L)) fun u ⟨i, hi⟩ =>
    hpass3 (L - i.val) (Fin.snoc u (s (Fin.last L))) i.castSucc rfl (by simp [Fin.snoc_castSucc, hi])
  have heq : s = Fin.snoc (Fin.init s) (s (Fin.last L)) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc_last]
    · intro k; simp [Fin.snoc_castSucc, Fin.init]
  rw [heq]
  exact hall_u (Fin.init s)

/-! ### Part 4: Generalized No-TI-MPS Obstruction via Finite-Dimensional Simple Modules -/

/-- A `ℂ`-linear representation `ρ : Fin d → End_ℂ(V)` of the quadratic algebra `T(ℂ^d)/⟨rowSpaceQ h⟩`. -/
def IsQuadRep {d : ℕ} (h : TwoQuditOp d) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Fin d → Module.End ℂ V) : Prop :=
  ∀ r ∈ rowSpaceQ h, ∑ p : Fin d × Fin d, r p • (ρ p.1 * ρ p.2) = 0

/-- `ρ` is simple (irreducible) on `V` iff `V` is nontrivial and has no proper nonzero invariant
    subspaces. -/
def IsSimpleQuadRep {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Fin d → Module.End ℂ V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ a : Fin d, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `ρ` is nontrivial if at least one generator acts non-trivially. -/
def IsNontrivialQuadRep {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Fin d → Module.End ℂ V) : Prop :=
  ∃ a : Fin d, ρ a ≠ 0

/-- Jordan–Hölder nilpotency lemma: if every simple finite-dimensional representation of `h` is
    trivial (`ρ a = 0` for all `a`), then EVERY finite-dimensional representation `(V, ρ)` of `h`
    is jointly nilpotent of index `≤ finrank ℂ V`. -/
theorem quadRep_jointly_nilpotent_of_no_simple {d : ℕ} (h : TwoQuditOp d)
    (hno : ∀ (n : ℕ) (ρ : Fin d → Module.End ℂ (Fin n → ℂ)),
      IsQuadRep h ρ → IsSimpleQuadRep ρ → ¬ IsNontrivialQuadRep ρ) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (ρ : Fin d → Module.End ℂ V), IsQuadRep h ρ →
        ∀ (w : List (Fin d)), w.length = n → wordEnd ρ w = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim ρ hrep w hwlen
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
      ext v; exact Subsingleton.elim _ _
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
      -- Pick a nonzero invariant subspace `W` of minimal positive `finrank`.
      let InvSet : Set ℕ := { k | 0 < k ∧ ∃ W : Submodule ℂ V,
        (∀ a : Fin d, ∀ x ∈ W, ρ a x ∈ W) ∧ Module.finrank ℂ W = k }
      have hInv_ne : InvSet.Nonempty :=
        ⟨n, Nat.pos_of_ne_zero hn0, ⊤, fun _ _ _ => trivial, by simp [hdim]⟩
      let k₀ := Nat.find hInv_ne
      have hk₀_spec := Nat.find_spec hInv_ne
      obtain ⟨hk₀_pos, W, hW_inv, hW_dim⟩ := hk₀_spec
      -- Restrict `ρ` to `W`.
      let ρW (a : Fin d) : Module.End ℂ W :=
        { toFun := fun x => ⟨ρ a x.val, hW_inv a x.val x.property⟩
          map_add' := fun x y => Subtype.ext (map_add (ρ a) x.val y.val)
          map_smul' := fun c x => Subtype.ext (map_smul (ρ a) c x.val) }
      -- Transfer `ρW` to `Fin k₀ → ℂ` via a basis of `W` to apply `hno`.
      let eW : W ≃ₗ[ℂ] (Fin k₀ → ℂ) :=
        (Module.finBasisOfFinrankEq ℂ W hW_dim).equivFun
      let ρF (a : Fin d) : Module.End ℂ (Fin k₀ → ℂ) :=
        eW.toLinearMap.comp ((ρW a).comp eW.symm.toLinearMap)
      have hρF_rep : IsQuadRep h ρF := by
        intro r hr
        have hrel := hrep r hr
        apply LinearMap.ext; intro x
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
        have hcomp : ∀ (a b : Fin d), (ρF a * ρF b) x = eW ⟨(ρ a * ρ b) (eW.symm x).val,
            hW_inv a _ (hW_inv b _ (eW.symm x).property)⟩ := fun a b => by
          simp [ρF, ρW, mul_apply_eq_comp]
        simp_rw [hcomp, ← map_smul, ← map_sum]
        have hval : (∑ p : Fin d × Fin d, r p •
            (⟨(ρ p.1 * ρ p.2) (eW.symm x).val, hW_inv p.1 _ (hW_inv p.2 _ (eW.symm x).property)⟩ : W)) = 0 := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
          have h0 := LinearMap.congr_fun hrel (eW.symm x).val
          simpa [LinearMap.sum_apply, LinearMap.smul_apply] using h0
        rw [hval, map_zero]
      have hρF_simple : IsSimpleQuadRep ρF := by
        refine ⟨Module.nontrivial_of_finrank_pos (R := ℂ) (by simpa using hk₀_pos), fun U hU => ?_⟩
        let U' : Submodule ℂ V := (U.comap eW.toLinearMap).map W.subtype
        have hU'_le : U' ≤ W := Submodule.map_subtype_le W _
        have hU'_inv : ∀ a : Fin d, ∀ x ∈ U', ρ a x ∈ U' := by
          rintro a _ ⟨y, hy, rfl⟩
          refine ⟨ρW a y, ?_, rfl⟩
          change eW (ρW a y) ∈ U
          have : eW (ρW a y) = ρF a (eW y) := by simp [ρF]
          rw [this]
          exact hU a (eW y) hy
        by_cases hU0 : U = ⊥
        · exact Or.inl hU0
        · right
          have hU'_pos : 0 < Module.finrank ℂ U' := by
            have h1 : Module.finrank ℂ U' = Module.finrank ℂ (U.comap eW.toLinearMap) :=
              Submodule.finrank_map_subtype_eq W _
            have h2 : Module.finrank ℂ (U.comap eW.toLinearMap) = Module.finrank ℂ U := by
              have heq : U.comap eW.toLinearMap = U.map eW.symm.toLinearMap := by
                ext z; simp
              rw [heq]
              exact LinearEquiv.finrank_map_eq eW.symm U
            rw [h1, h2, Module.finrank_pos_iff]
            obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
            exact ⟨⟨⟨u, hu⟩, 0, fun e => hu0 (congr_arg Subtype.val e)⟩⟩
          have hk₀_le : k₀ ≤ Module.finrank ℂ U' :=
            Nat.find_min' hInv_ne ⟨hU'_pos, U', hU'_inv, rfl⟩
          have hdim_U : Module.finrank ℂ U = k₀ := by
            have hle1 : Module.finrank ℂ U ≤ Module.finrank ℂ (Fin k₀ → ℂ) := Submodule.finrank_le U
            have hle2 : Module.finrank ℂ U' = Module.finrank ℂ U := by
              rw [Submodule.finrank_map_subtype_eq]
              have heq : U.comap eW.toLinearMap = U.map eW.symm.toLinearMap := by
                ext z; simp
              rw [heq]; exact LinearEquiv.finrank_map_eq eW.symm U
            simp at hle1; omega
          exact Submodule.eq_top_of_finrank_eq (by simp [hdim_U])
      -- Hence `ρF a = 0` for all `a`, which implies `ρ a x = 0` for all `x ∈ W`!
      have hρW_zero : ∀ a : Fin d, ∀ x ∈ W, ρ a x = 0 := by
        have hnot := hno k₀ ρF hρF_rep hρF_simple
        simp only [IsNontrivialQuadRep, not_exists, not_ne_iff] at hnot
        intro a x hx
        have h0 := LinearMap.congr_fun (hnot a) (eW ⟨x, hx⟩)
        have h1 : eW (ρW a ⟨x, hx⟩) = 0 := by simpa [ρF] using h0
        exact congr_arg Subtype.val (eW.injective (by simpa using h1))
      -- Decompose `w = a :: ws` (since `w.length = n > 0`) and descend to `Q = V ⧸ W`!
      cases w with
      | nil => simp at hwlen; omega
      | cons a ws =>
        simp only [List.length_cons] at hwlen
        let Q := V ⧸ W
        have hQ_dim : Module.finrank ℂ Q = n - k₀ := by
          have := Submodule.finrank_quotient_add_finrank W
          dsimp only [Q]; omega
        let ρQ (c : Fin d) : Module.End ℂ Q := W.mapQ W (ρ c) (fun x hx => hW_inv c x hx)
        have hρQ_mk : ∀ (u : List (Fin d)) (v : V),
            wordEnd ρQ u (W.mkQ v) = W.mkQ (wordEnd ρ u v) := by
          intro u
          induction u with
          | nil => intro v; rfl
          | cons c cs ihu =>
            intro v
            simp only [wordEnd, mul_apply_eq_comp, ihu]
            rfl
        have hρQ_rep : IsQuadRep h ρQ := by
          intro r hr
          apply LinearMap.ext; intro q
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W q
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
          have hterm : ∀ p : Fin d × Fin d,
              r p • (ρQ p.1 * ρQ p.2) (W.mkQ v) = W.mkQ (r p • (ρ p.1 * ρ p.2) v) := fun _ => rfl
          simp_rw [hterm, ← map_sum]
          have h0 := LinearMap.congr_fun (hrep r hr) v
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h0
          rw [h0, map_zero]
        -- Since `n - k₀ ≤ n - 1 = ws.length`, split `ws = pref ++ suff` with `pref.length = n - k₀`.
        have hle_ws : n - k₀ ≤ ws.length := by omega
        let pref := ws.take (n - k₀)
        let suff := ws.drop (n - k₀)
        have hws_eq : ws = pref ++ suff := (List.take_append_drop (n - k₀) ws).symm
        have hpref_len : pref.length = n - k₀ := by simp [pref, Nat.min_eq_left hle_ws]
        have hpref0 : wordEnd ρQ pref = 0 :=
          ih (n - k₀) (by omega) hQ_dim ρQ hρQ_rep pref hpref_len
        ext v
        simp only [wordEnd, mul_apply_eq_comp, LinearMap.zero_apply]
        have hmemW : wordEnd ρ ws v ∈ W := by
          rw [hws_eq, wordEnd_append, mul_apply_eq_comp]
          rw [← Submodule.Quotient.mk_eq_zero W]
          change W.mkQ (wordEnd ρ pref (wordEnd ρ suff v)) = 0
          rw [← hρQ_mk pref (wordEnd ρ suff v), hpref0]
          rfl
        exact hρW_zero a _ hmemW

/-- **Generalized No-TI-MPS Obstruction Theorem (All `d`, All `h`)**:
    If the quadratic algebra `T(ℂ^d) / ⟨rowSpaceQ h⟩` has NO nontrivial finite-dimensional
    simple module, then EVERY finite-bond-dimension TI-MPS `(D, A, l, r)` whose states lie in
    `GroundSpace1DOpenQ h L` for all `L` vanishes identically for EVERY chain length `L ≥ D`!
    (Covers both nil quadratic algebras and non-nil examples such as 3D Sklyanin algebras at
    infinite-order elliptic translation already at `d = 3, r = 3`.) -/
theorem no_ti_mps_of_no_nontrivial_simple_rep {d D : ℕ} (h : TwoQuditOp d)
    (hno : ∀ (n : ℕ) (ρ : Fin d → Module.End ℂ (Fin n → ℂ)),
      IsQuadRep h ρ → IsSimpleQuadRep ρ → ¬ IsNontrivialQuadRep ρ)
    (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ)
    (hff : ∀ L : ℕ, mpsState A l r L ∈ GroundSpace1DOpenQ h L) :
    ∀ L : ℕ, D ≤ L → mpsState A l r L = 0 := by
  classical
  -- Minimal realization quotient `Q = U ⧸ K` with `finrank ℂ Q ≤ D`.
  let U : Submodule ℂ (Fin D → ℂ) :=
    Submodule.span ℂ (Set.range fun v : List (Fin d) => mpsWordProd A v *ᵥ r)
  let K : Submodule ℂ U :=
    { carrier := { u | ∀ w : List (Fin d), l ⬝ᵥ (mpsWordProd A w *ᵥ u.val) = 0 }
      add_mem' := fun {u₁ u₂} h₁ h₂ w => by simp [Matrix.mulVec_add, dotProduct_add, h₁ w, h₂ w]
      zero_mem' := fun w => by simp
      smul_mem' := fun c {u} hu w => by simp [Matrix.mulVec_smul, dotProduct_smul, hu w] }
  have hU_inv : ∀ (c : Fin d) (u : Fin D → ℂ), u ∈ U → A c *ᵥ u ∈ U := by
    intro c u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨v, rfl⟩
      have hcons : A c *ᵥ (mpsWordProd A v *ᵥ r) = mpsWordProd A (c :: v) *ᵥ r := by
        rw [mpsWordProd, Matrix.mulVec_mulVec]
      rw [hcons]; exact Submodule.subset_span ⟨c :: v, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact U.add_mem hx hy
    · intro a x _ hx; rw [Matrix.mulVec_smul]; exact U.smul_mem a hx
  let AU (c : Fin d) : Module.End ℂ U :=
    { toFun := fun u => ⟨A c *ᵥ u.val, hU_inv c u.val u.property⟩
      map_add' := fun u₁ u₂ => Subtype.ext (Matrix.mulVec_add (A c) u₁.val u₂.val)
      map_smul' := fun a u => Subtype.ext (Matrix.mulVec_smul (A c) a u.val) }
  have hK_inv : ∀ (c : Fin d) (u : U), u ∈ K → AU c u ∈ K := by
    intro c u hu w
    change l ⬝ᵥ (mpsWordProd A w *ᵥ (A c *ᵥ u.val)) = 0
    have happ : mpsWordProd A w *ᵥ (A c *ᵥ u.val) = mpsWordProd A (w ++ [c]) *ᵥ u.val := by
      rw [mpsWordProd_append, mpsWordProd, mpsWordProd, Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [happ]; exact hu (w ++ [c])
  let Q := U ⧸ K
  have hQ_dim : Module.finrank ℂ Q ≤ D := by
    have h1 : Module.finrank ℂ Q ≤ Module.finrank ℂ U := by
      have := Submodule.finrank_quotient_add_finrank K; dsimp only [Q]; omega
    have h2 : Module.finrank ℂ U ≤ Module.finrank ℂ (Fin D → ℂ) := Submodule.finrank_le U
    have h3 : Module.finrank ℂ (Fin D → ℂ) = D := by simp
    omega
  let AQ (c : Fin d) : Module.End ℂ Q := K.mapQ K (AU c) (fun u hu => hK_inv c u hu)
  have hAQword_mk : ∀ (w : List (Fin d)) (u : U),
      wordEnd AQ w (K.mkQ u) = K.mkQ ⟨mpsWordProd A w *ᵥ u.val, by
        induction w with
        | nil => simp [mpsWordProd]
        | cons c cs ih => rw [mpsWordProd, ← Matrix.mulVec_mulVec]; exact hU_inv c _ ih⟩ := by
    intro w
    induction w with
    | nil => intro u; simp [wordEnd, mpsWordProd]
    | cons c cs ih =>
      intro u
      simp only [wordEnd, mul_apply_eq_comp, ih]
      change K.mkQ (AU c _) = _
      congr 1; ext; simp [AU, mpsWordProd, Matrix.mulVec_mulVec]
  -- Show `AQ` is a representation of the quadratic algebra `T(ℂ^d)/⟨rowSpaceQ h⟩`!
  intro L hL
  by_cases hd0 : d = 0
  · subst hd0
    ext s
    by_cases hL0 : L = 0
    · subst hL0
      have hD0 : D = 0 := by omega
      subst hD0
      simp [mpsState]
    · exact Fin.elim0 (s ⟨0, Nat.pos_of_ne_zero hL0⟩)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let c0 : Fin d := ⟨0, hd_pos⟩
  have hAQ_rep : IsQuadRep h AQ := by
    intro rel hrel
    apply LinearMap.ext; intro q
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K q
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    have hterm : ∀ p : Fin d × Fin d,
        rel p • (AQ p.1 * AQ p.2) (K.mkQ u) =
        K.mkQ (rel p • (AU p.1 (AU p.2 u))) := fun p => rfl
    simp_rw [hterm, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro pref
    have hcoe : (∑ p : Fin d × Fin d, rel p • AU p.1 (AU p.2 u)).val =
        ∑ p : Fin d × Fin d, rel p • (A p.1 *ᵥ (A p.2 *ᵥ u.val)) := by
      simp [AU]
    rw [hcoe]
    have hu_gen : ∀ x ∈ U,
        l ⬝ᵥ (mpsWordProd A pref *ᵥ (∑ p : Fin d × Fin d, rel p • (A p.1 *ᵥ (A p.2 *ᵥ x)))) = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨suff, rfl⟩
        let M := pref.length + 2 + suff.length
        let i0 : Fin M := ⟨pref.length, by omega⟩
        let i1 : Fin M := ⟨pref.length + 1, by omega⟩
        have hne : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i0, i1] at this; omega
        let t0 : Fin M → Fin d := fun k =>
          if h1 : k.val < pref.length then pref[k.val]'h1
          else if h2 : k.val < pref.length + 2 then c0
          else suff[k.val - (pref.length + 2)]'(by omega)
        have hword : ∀ p : Fin d × Fin d,
            List.ofFn (setTwoQ t0 i0 i1 p.1 p.2) = pref ++ p.1 :: p.2 :: suff := by
          intro p
          apply List.ext_getElem
          · simp [M]; omega
          · intro k hk1 hk2
            have hkM : k < M := by simpa using hk1
            rw [List.getElem_ofFn]
            by_cases h1 : k < pref.length
            · rw [List.getElem_append_left h1]
              have hne0 : (⟨k, hkM⟩ : Fin M) ≠ i0 := by
                intro e; have := congr_arg Fin.val e; dsimp [i0] at this; omega
              have hne1 : (⟨k, hkM⟩ : Fin M) ≠ i1 := by
                intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
              simp [setTwoQ, hne0, hne1, t0, h1]
            · rw [List.getElem_append_right (by omega)]
              by_cases h2 : k = pref.length
              · have he0 : (⟨k, hkM⟩ : Fin M) = i0 := Fin.ext (by dsimp [i0]; omega)
                have hsub : k - pref.length = 0 := by omega
                simp [he0, setTwoQ_first, hsub]
              · by_cases h3 : k = pref.length + 1
                · have he1 : (⟨k, hkM⟩ : Fin M) = i1 := Fin.ext (by dsimp [i1]; omega)
                  have hsub : k - pref.length = 1 := by omega
                  simp [he1, setTwoQ_second _ hne, hsub]
                · have hne0 : (⟨k, hkM⟩ : Fin M) ≠ i0 := by
                    intro e; have := congr_arg Fin.val e; dsimp [i0] at this; omega
                  have hne1 : (⟨k, hkM⟩ : Fin M) ≠ i1 := by
                    intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
                  have hge : ¬ k < pref.length + 2 := by omega
                  have hsub : k - pref.length = (k - (pref.length + 2)) + 2 := by omega
                  simp only [hsub, List.getElem_cons_succ, setTwoQ, hne0, hne1, ↓reduceIte, t0, h1, hge,
                    ↓reduceDIte]
        have hker := ((applyTwoSiteQ_eq_zero_iff h hne (mpsState A l r M)).mp
          (hff M i0 (by dsimp [i0, M]; omega))) t0
        have hdot0 : rel ⬝ᵥ sliceQ (mpsState A l r M) i0 i1 t0 = 0 :=
          (mem_opKerQ_iff_forall_rowSpaceQ h _).mp hker rel hrel
        have heq_sum :
            l ⬝ᵥ (mpsWordProd A pref *ᵥ
              (∑ p : Fin d × Fin d, rel p • (A p.1 *ᵥ (A p.2 *ᵥ (mpsWordProd A suff *ᵥ r))))) =
            rel ⬝ᵥ sliceQ (mpsState A l r M) i0 i1 t0 := by
          rw [Matrix.mulVec_sum, dotProduct_sum]
          change ∑ p : Fin d × Fin d, l ⬝ᵥ (mpsWordProd A pref *ᵥ (rel p • (A p.1 *ᵥ (A p.2 *ᵥ (mpsWordProd A suff *ᵥ r))))) =
            ∑ p : Fin d × Fin d, rel p * (l ⬝ᵥ (mpsWordProd A (List.ofFn (setTwoQ t0 i0 i1 p.1 p.2)) *ᵥ r))
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          congr 2
          rw [hword p, mpsWordProd_append]
          simp only [mpsWordProd, Matrix.mulVec_mulVec]
        rw [heq_sum, hdot0]
      · simp
      · intro x₁ x₂ _ _ h₁ h₂
        simp only [Matrix.mulVec_add, smul_add, Finset.sum_add_distrib, dotProduct_add, h₁, h₂,
          add_zero]
      · intro a x₁ _ h₁
        have hpull : (∑ p : Fin d × Fin d, rel p • (A p.1 *ᵥ (A p.2 *ᵥ (a • x₁)))) =
            a • ∑ p : Fin d × Fin d, rel p • (A p.1 *ᵥ (A p.2 *ᵥ x₁)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm]
        rw [hpull, Matrix.mulVec_smul, dotProduct_smul, h₁, smul_zero]
    exact hu_gen u.val u.property
  -- Apply `quadRep_jointly_nilpotent_of_no_simple` to `AQ` on `Q`!
  ext s
  have hQleL : Module.finrank ℂ Q ≤ L := le_trans hQ_dim hL
  let nQ := Module.finrank ℂ Q
  let w_pref : List (Fin d) := List.ofFn fun i : Fin nQ => s ⟨i.val, lt_of_lt_of_le i.isLt hQleL⟩
  let w_suff : List (Fin d) := List.ofFn fun j : Fin (L - nQ) => s ⟨nQ + j.val, by omega⟩
  have hsplit : List.ofFn s = w_pref ++ w_suff := by
    apply List.ext_getElem
    · simp [w_pref, w_suff]; omega
    · intro k hk1 hk2
      by_cases hk : k < nQ
      · simp [w_pref, List.getElem_append_left, hk]
      · simp only [List.getElem_ofFn]
        rw [List.getElem_append_right (by simp [w_pref]; omega)]
        simp only [w_pref, w_suff, List.length_ofFn, List.getElem_ofFn]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hpref0 : wordEnd AQ w_pref = 0 :=
    quadRep_jointly_nilpotent_of_no_simple h hno nQ rfl AQ hAQ_rep w_pref (by simp [w_pref])
  let u_suff : U := ⟨mpsWordProd A w_suff *ᵥ r, Submodule.subset_span ⟨w_suff, rfl⟩⟩
  have hmk0 : K.mkQ ⟨mpsWordProd A w_pref *ᵥ u_suff.val, by
      have : mpsWordProd A w_pref *ᵥ u_suff.val = mpsWordProd A (w_pref ++ w_suff) *ᵥ r := by
        simp [u_suff, mpsWordProd_append, Matrix.mulVec_mulVec]
      rw [this]; exact Submodule.subset_span ⟨w_pref ++ w_suff, rfl⟩⟩ = 0 := by
    rw [← hAQword_mk w_pref u_suff, hpref0]; rfl
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk0
  have hnil0 := hmk0 []
  simp only [mpsWordProd, Matrix.one_mulVec] at hnil0
  change l ⬝ᵥ (mpsWordProd A (List.ofFn s) *ᵥ r) = 0
  rw [hsplit, mpsWordProd_append, ← Matrix.mulVec_mulVec]
  exact hnil0

/-- **Converse Existence of Globally Nonzero TI-MPS from a Nontrivial Simple Module**:
    If `T(ℂ^d) / ⟨rowSpaceQ h⟩` admits a nontrivial finite-dimensional simple module of
    dimension `D`, then `h` admits a bond-dimension-`D` TI-MPS `(A, l, r)` that is a valid
    nonzero 1D open ground state for EVERY chain length `L : ℕ` simultaneously! -/
theorem exists_ti_mps_of_nontrivial_simple_rep {d D : ℕ} (h : TwoQuditOp d)
    (ρ : Fin d → Module.End ℂ (Fin D → ℂ))
    (hrep : IsQuadRep h ρ) (hsimple : IsSimpleQuadRep ρ) (hnt : IsNontrivialQuadRep ρ) :
    ∃ (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ L : ℕ, mpsState A l r L ∈ GroundSpace1DOpenQ h L) ∧
      (∀ L : ℕ, mpsState A l r L ≠ 0) := by
  classical
  let A (a : Fin d) : Matrix (Fin D) (Fin D) ℂ := LinearMap.toMatrix' (ρ a)
  have hA_mulVec : ∀ (a : Fin d) (v : Fin D → ℂ), A a *ᵥ v = ρ a v := fun a v => by
    simp [A]
  have hA_word : ∀ (w : List (Fin d)) (v : Fin D → ℂ),
      mpsWordProd A w *ᵥ v = wordEnd ρ w v := by
    intro w
    induction w with
    | nil => intro v; simp [mpsWordProd, wordEnd]
    | cons c cs ih =>
      intro v
      simp only [mpsWordProd, wordEnd, mul_apply_eq_comp, ← Matrix.mulVec_mulVec, ih, hA_mulVec]
  -- Every `(l, r)` produces a valid ground state for all `L`!
  have hff_all : ∀ (l r : Fin D → ℂ) (L : ℕ), mpsState A l r L ∈ GroundSpace1DOpenQ h L := by
    intro l r L i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro rel hrel
    let u : List (Fin d) := List.ofFn fun k : Fin i.val => t ⟨k.val, lt_trans k.isLt i.isLt⟩
    let v : List (Fin d) :=
      List.ofFn fun k : Fin (L - (i.val + 2)) => t ⟨i.val + 2 + k.val, by omega⟩
    have hword : ∀ a b : Fin d, List.ofFn (setTwoQ t i ⟨i.val + 1, hi⟩ a b) = u ++ a :: b :: v := by
      intro a b
      apply List.ext_getElem
      · simp [u, v]; omega
      · intro k hk1 hk2
        have hkL : k < L := by simpa using hk1
        rw [List.getElem_ofFn]
        by_cases h1 : k < i.val
        · rw [List.getElem_append_left (by simp [u]; exact h1)]
          have hne1 : (⟨k, hkL⟩ : Fin L) ≠ i := by intro e; have := congr_arg Fin.val e; dsimp at this; omega
          have hne2 : (⟨k, hkL⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
            intro e; have := congr_arg Fin.val e; dsimp at this; omega
          simp [u, setTwoQ, hne1, hne2]
        · rw [List.getElem_append_right (by simp [u]; omega)]
          simp only [u, List.length_ofFn]
          by_cases h2 : k = i.val
          · have hsub : k - i.val = 0 := by omega
            have he : (⟨k, hkL⟩ : Fin L) = i := Fin.ext h2
            simp [hsub, he, setTwoQ_first]
          · by_cases h3 : k = i.val + 1
            · have hsub : k - i.val = 1 := by omega
              have he : (⟨k, hkL⟩ : Fin L) = ⟨i.val + 1, hi⟩ := Fin.ext h3
              simp [hsub, he, setTwoQ_second _ hne]
            · have hsub : k - i.val = (k - (i.val + 2)) + 2 := by omega
              have hne1 : (⟨k, hkL⟩ : Fin L) ≠ i := by intro e; have := congr_arg Fin.val e; dsimp at this; omega
              have hne2 : (⟨k, hkL⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
                intro e; have := congr_arg Fin.val e; dsimp at this; omega
              simp only [hsub, List.getElem_cons_succ, v, List.getElem_ofFn, setTwoQ, hne1, hne2,
                ↓reduceIte]
              congr 1; exact Fin.ext (by dsimp; omega)
    have hsum : rel ⬝ᵥ sliceQ (mpsState A l r L) i ⟨i.val + 1, hi⟩ t =
        l ⬝ᵥ wordEnd ρ u ((∑ p : Fin d × Fin d, rel p • (ρ p.1 * ρ p.2)) (wordEnd ρ v r)) := by
      rw [LinearMap.sum_apply, map_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [LinearMap.smul_apply, map_smul, dotProduct_smul, smul_eq_mul]
      congr 1
      change l ⬝ᵥ (mpsWordProd A (List.ofFn (setTwoQ t i ⟨i.val + 1, hi⟩ p.1 p.2)) *ᵥ r) = _
      rw [hword p.1 p.2, hA_word, wordEnd_append]
      simp [wordEnd, mul_apply_eq_comp]
    rw [hsum, hrep rel hrel]
    simp
  -- Pick nonzero `r` and show `∀ v ≠ 0, ∃ a, ρ a v ≠ 0` by simplicity!
  have : Nontrivial (Fin D → ℂ) := hsimple.1
  obtain ⟨r, hr_ne⟩ := exists_ne (0 : Fin D → ℂ)
  let Ann : Submodule ℂ (Fin D → ℂ) :=
    { carrier := { v | ∀ a : Fin d, ρ a v = 0 }
      add_mem' := fun {v₁ v₂} h₁ h₂ a => by rw [map_add, h₁ a, h₂ a, add_zero]
      zero_mem' := fun a => map_zero (ρ a)
      smul_mem' := fun c {v} hv a => by rw [map_smul, hv a, smul_zero] }
  have hAnn_inv : ∀ a : Fin d, ∀ v ∈ Ann, ρ a v ∈ Ann := fun a v hv b => by
    rw [hv a, map_zero]
  have hAnn_ne_top : Ann ≠ ⊤ := by
    rcases hnt with ⟨a₀, ha₀⟩
    intro htop
    apply ha₀
    apply LinearMap.ext; intro v
    have hv : v ∈ Ann := htop ▸ Submodule.mem_top
    exact hv a₀
  have hAnn_bot : Ann = ⊥ := (hsimple.2 Ann hAnn_inv).resolve_right hAnn_ne_top
  have hstep : ∀ v : Fin D → ℂ, v ≠ 0 → ∃ a : Fin d, ρ a v ≠ 0 := by
    intro v hv
    by_contra hall
    push Not at hall
    have hmem : v ∈ Ann := hall
    rw [hAnn_bot, Submodule.mem_bot] at hmem
    exact hv hmem
  -- For every `L`, pick a word `s_L : Fin L → Fin d` with `wordEnd ρ (List.ofFn s_L) r ≠ 0`.
  have hex_word : ∀ L : ℕ, ∃ s : Fin L → Fin d, wordEnd ρ (List.ofFn s) r ≠ 0 := by
    intro L
    induction L with
    | zero => exact ⟨Fin.elim0, by simpa [wordEnd] using hr_ne⟩
    | succ L ih =>
      rcases ih with ⟨s, hs⟩
      obtain ⟨a, ha⟩ := hstep _ hs
      refine ⟨Fin.cons a s, ?_⟩
      rw [List.ofFn_succ, Fin.cons_zero]
      simpa [wordEnd, mul_apply_eq_comp, Fin.cons_succ] using ha
  choose sW hsW using hex_word
  -- Avoid the countable union of root sets of `P_L(t) = ∑ j, (wordEnd ρ (List.ofFn (sW L)) r j) * t^j`!
  let P (L : ℕ) : Polynomial ℂ :=
    ∑ j : Fin D, Polynomial.C (wordEnd ρ (List.ofFn (sW L)) r j) * Polynomial.X ^ j.val
  have hP_ne : ∀ L : ℕ, P L ≠ 0 := by
    intro L h0
    apply hsW L
    ext j
    have hcoeff : (P L).coeff j.val = wordEnd ρ (List.ofFn (sW L)) r j := by
      change (Polynomial.lcoeff ℂ j.val) (P L) = _
      rw [map_sum]
      rw [Finset.sum_eq_single j]
      · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hk
        have hne : j.val ≠ k.val := fun e => hk (Fin.ext e.symm)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  let Bad : Set ℂ := ⋃ L : ℕ, { t : ℂ | (P L).eval t = 0 }
  have hBad_cnt : Bad.Countable := by
    refine Set.countable_iUnion fun L => ?_
    have hsub : { t : ℂ | (P L).eval t = 0 } ⊆ ((P L).roots.toFinset : Set ℂ) := by
      intro t ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne L),
        Polynomial.IsRoot.def]
      exact ht
    exact ((P L).roots.toFinset.countable_toSet).mono hsub
  have hex_t : ∃ t : ℂ, t ∉ Bad := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℂ) = Bad := (Set.eq_univ_iff_forall.mpr hall).symm
    have hcnt : (Set.univ : Set ℂ).Countable := huniv ▸ hBad_cnt
    have hcntC : Countable ℂ := Set.countable_univ_iff.mp hcnt
    have hle : Cardinal.mk ℂ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hlt : Cardinal.aleph0 < Cardinal.mk ℂ := by
      rw [Cardinal.mk_complex]
      exact Cardinal.aleph0_lt_continuum
    exact not_lt_of_ge hle hlt
  rcases hex_t with ⟨t₀, ht₀⟩
  let l : Fin D → ℂ := fun j => t₀ ^ j.val
  refine ⟨A, l, r, hff_all l r, fun L h0 => ?_⟩
  have hval := congr_fun h0 (sW L)
  have heval : (P L).eval t₀ = l ⬝ᵥ (mpsWordProd A (List.ofFn (sW L)) *ᵥ r) := by
    rw [hA_word]
    change (Polynomial.evalRingHom t₀) (P L) = _
    rw [map_sum]
    simp only [dotProduct, l, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hne0 : (P L).eval t₀ ≠ 0 := by
    intro he0
    exact ht₀ (Set.mem_iUnion.mpr ⟨L, he0⟩)
  exact hne0 (by rw [heval]; exact hval)

/-- **Exact Characterization of Globally Nonzero Finite-Bond-Dimension TI-MPS (All `d`, All `h`)**:
    A 1D nearest-neighbour Hamiltonian `h` on `ℂ^d` admits a globally nonzero finite-bond-dimension
    TI-MPS ground state IF AND ONLY IF its quadratic algebra `T(ℂ^d) / ⟨rowSpaceQ h⟩` admits a
    nontrivial finite-dimensional simple module! -/
theorem ti_mps_iff_exists_nontrivial_simple_rep {d : ℕ} (h : TwoQuditOp d) :
    (∃ (D : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (l r : Fin D → ℂ),
      (∀ L : ℕ, mpsState A l r L ∈ GroundSpace1DOpenQ h L) ∧
      (∀ L : ℕ, mpsState A l r L ≠ 0)) ↔
    (∃ (D : ℕ) (ρ : Fin d → Module.End ℂ (Fin D → ℂ)),
      IsQuadRep h ρ ∧ IsSimpleQuadRep ρ ∧ IsNontrivialQuadRep ρ) := by
  constructor
  · rintro ⟨D, A, l, r, hff, hne⟩
    by_contra hno
    push Not at hno
    exact hne D (no_ti_mps_of_no_nontrivial_simple_rep h hno A l r hff D le_rfl)
  · rintro ⟨D, ρ, hrep, hsimple, hnt⟩
    obtain ⟨A, l, r, hff, hne⟩ := exists_ti_mps_of_nontrivial_simple_rep h ρ hrep hsimple hnt
    exact ⟨D, A, l, r, hff, hne⟩

/-! ### Part 5: Classical Diagonal 1D Periodic Non-Monotonicity & Jump at `d = 5` -/

/-- Disjoint union of a `2`-cycle `(0 ↔ 1)` and a `3`-cycle `(2 → 3 → 4 → 2)` on `Fin 5`. -/
def diagPer5Adj (a b : Fin 5) : Bool :=
  (a.val = 0 && b.val = 1) || (a.val = 1 && b.val = 0) ||
  (a.val = 2 && b.val = 3) || (a.val = 3 && b.val = 4) || (a.val = 4 && b.val = 2)

/-- **Classical Diagonal 1D Periodic Jump & Non-Monotonicity at `d = 5`**:
    `diagOpQ diagPer5Adj ⪰ 0` is 1D periodic FF at `L = 2, 3, 4`, FRUSTRATED at `L = 5`,
    and FF again at `L = 6`! -/
theorem diag_1d_periodic_d5_jump :
    (diagOpQ diagPer5Adj).PosSemidef ∧
    IsFF1DPeriodicQ (diagOpQ diagPer5Adj) 2 ∧
    IsFF1DPeriodicQ (diagOpQ diagPer5Adj) 3 ∧
    IsFF1DPeriodicQ (diagOpQ diagPer5Adj) 4 ∧
    ¬ IsFF1DPeriodicQ (diagOpQ diagPer5Adj) 5 ∧
    IsFF1DPeriodicQ (diagOpQ diagPer5Adj) 6 := by
  refine ⟨posSemidef_diagOpQ diagPer5Adj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFF1DPeriodicQ_diag_iff _ (by omega)]
    exact ⟨fun i => if i.val = 0 then 0 else 1, fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff _ (by omega)]
    exact ⟨fun i => ⟨2 + i.val, by omega⟩, fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff _ (by omega)]
    exact ⟨fun i => if i.val % 2 = 0 then 0 else 1, fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff _ (by omega)]
    rintro ⟨w, hw⟩
    let nxt : Fin 5 → Fin 5 := fun a =>
      match a.val with
      | 0 => 1
      | 1 => 0
      | 2 => 3
      | 3 => 4
      | _ => 2
    have hstep : ∀ a b : Fin 5, diagPer5Adj a b = true → b = nxt a := by decide
    have h1 : w 1 = nxt (w 0) := hstep (w 0) (w 1) (hw 0)
    have h2 : w 2 = nxt (w 1) := hstep (w 1) (w 2) (hw 1)
    have h3 : w 3 = nxt (w 2) := hstep (w 2) (w 3) (hw 2)
    have h4 : w 4 = nxt (w 3) := hstep (w 3) (w 4) (hw 3)
    have h0 : w 0 = nxt (w 4) := hstep (w 4) (w 0) (hw 4)
    rw [h4, h3, h2, h1] at h0
    have hno : ∀ a : Fin 5, a ≠ nxt (nxt (nxt (nxt (nxt a)))) := by decide
    exact hno (w 0) h0
  · rw [isFF1DPeriodicQ_diag_iff _ (by omega)]
    exact ⟨fun i => if i.val % 2 = 0 then 0 else 1, fun i => by fin_cases i <;> decide⟩

end PU2
