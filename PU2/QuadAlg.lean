module

public import PU2.QuditBasic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


/-!
# PU2.QuadAlg: General-`d` 1D Structural Theorems for Frustration-Free Chains

This module establishes the general arbitrary-`d` structural theory for 1D nearest-neighbour
frustration-free Hamiltonians (`Target 2` of `PU2`):

1. **Exact Quadratic Algebra Duality** (`finrank_groundSpace1DOpenQ_eq_finrank_quadAlg`):
   For every local dimension `d`, two-qudit operator `h`, and chain length `L`,
   `dim_ℂ GroundSpace1DOpenQ h L = dim_ℂ (QState d (Fin L) ⧸ QuadIdeal (rowSpaceQ h) L)`.
   Hence 1D open frustration-freeness for all `L` is equivalent to non-nilpotency (infinite
   dimensionality) of the associated quadratic algebra `T(ℂ^d) / ⟨rowSpaceQ h⟩`.

2. **Golod–Shafarevich / Movassagh Recurrence & Bound**:
   - `golod_shafarevich_recurrence`: `d * dim G_{L+1} ≤ dim G_{L+2} + r * dim G_L`.
   - `golod_shafarevich_1d_open_ff`: whenever `4 * r ≤ d^2` (`d ≥ 1`), `h` is unconditionally
     frustration-free on 1D open chains of EVERY length `L`.
   - `qutrit_rank_le_two_ff` and `qutrit_rank_le_three_ff_le_four`: sharp qutrit (`d = 3`)
     corollaries (`r ≤ 2` is always FF; `r ≤ 3` is always FF for `L ≤ 4` with `dim G_4 ≥ 9`).

3. **Exact Superadditivity of 1D Open Cutoffs** (`superadditivity_1d_open`):
   Block-chaining PSD witnesses on `d1` (FF at `L1`, frustrated at `L1 + 1`) and `d2` (FF at `L2`,
   frustrated at `L2 + 1`) yields a PSD witness on `d1 + d2` that is FF at `L1 + L2` and
   frustrated at `L1 + L2 + 1`. Thus `L_min^{1D,open}(d1 + d2) - 1 ≥ (L_min(d1) - 1) + (L_min(d2) - 1)`.

4. **Exact `k`-Local to `2`-Local Blocking Reduction** (`isFF1DOpenQ_blockedOp_iff`,
   `isFF1DPeriodicQ_blockedOp_iff`):
   Any translation-invariant `(m + 1)`-local 1D PSD interaction on `ℂ^d` reduces computably to a
   `2`-local PSD interaction on `ℂ^(d^m)` preserving frustration-freeness for both open and
   periodic boundary conditions.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Ground Space, Row Space, Quadratic Ideal, and Exact Duality -/

/-- The 1D open frustration-free ground space at length `L`. -/
def GroundSpace1DOpenQ {d : ℕ} (h : TwoQuditOp d) (L : ℕ) : Submodule ℂ (QState d (Fin L)) where
  carrier := { ψ | ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ ψ = 0 }
  add_mem' {ψ₁ ψ₂} h₁ h₂ i hi := by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
    have h1' := (applyTwoSiteQ_eq_zero_iff h hne ψ₁).mp (h₁ i hi)
    have h2' := (applyTwoSiteQ_eq_zero_iff h hne ψ₂).mp (h₂ i hi)
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    have hslice : sliceQ (ψ₁ + ψ₂) i ⟨i.val + 1, hi⟩ t =
        sliceQ ψ₁ i ⟨i.val + 1, hi⟩ t + sliceQ ψ₂ i ⟨i.val + 1, hi⟩ t := by
      ext p; rfl
    rw [hslice]
    exact (opKerQ h).add_mem (h1' t) (h2' t)
  zero_mem' i hi := by
    ext s; simp [applyTwoSiteQ]
  smul_mem' c {ψ} hψ i hi := by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
    have hψ' := (applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    have hslice : sliceQ (c • ψ) i ⟨i.val + 1, hi⟩ t = c • sliceQ ψ i ⟨i.val + 1, hi⟩ t := by
      ext p; rfl
    rw [hslice]
    exact (opKerQ h).smul_mem c (hψ' t)

lemma isFF1DOpenQ_iff_finrank_pos {d : ℕ} (h : TwoQuditOp d) (L : ℕ) :
    IsFF1DOpenQ h L ↔ 0 < Module.finrank ℂ (GroundSpace1DOpenQ h L) := by
  rw [Module.finrank_pos_iff]
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    exact ⟨⟨⟨ψ, hsat⟩, 0, fun heq => hψ (congr_arg Subtype.val heq)⟩⟩
  · intro hnt
    obtain ⟨x, hx⟩ := exists_ne (0 : GroundSpace1DOpenQ h L)
    exact ⟨x.val, fun h0 => hx (Subtype.ext h0), x.property⟩

/-- The row space of a two-qudit operator `h`, equal to `range(hᵀ)`. -/
def rowSpaceQ {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  LinearMap.range hᵀ.mulVecLin

lemma mem_opKerQ_iff_forall_rowSpaceQ {d : ℕ} (h : TwoQuditOp d) (v : TwoQudit d) :
    v ∈ opKerQ h ↔ ∀ r ∈ rowSpaceQ h, r ⬝ᵥ v = 0 := by
  change h *ᵥ v = 0 ↔ ∀ r ∈ LinearMap.range hᵀ.mulVecLin, r ⬝ᵥ v = 0
  constructor
  · intro h0 r hr
    rcases hr with ⟨u, rfl⟩
    change (hᵀ *ᵥ u) ⬝ᵥ v = 0
    have hcomm : (hᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (h *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hcomm, h0, dotProduct_zero]
  · intro hall
    ext p
    have hrow : hᵀ *ᵥ Pi.single p (1 : ℂ) = h p := by
      ext q
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    have hp := hall (h p) ⟨Pi.single p 1, hrow⟩
    simpa [Matrix.mulVec, dotProduct] using hp

/-- Embedding a two-qudit relation `r` at bond `(i, i + 1)` with fixed background `t`. -/
def embedRelQ {d L : ℕ} (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d) : QState d (Fin L) :=
  fun s => if ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → s k = t k
    then r (s i, s ⟨i.val + 1, hi⟩) else 0

lemma embedRelQ_dotProduct {d L : ℕ} (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d) (ψ : QState d (Fin L)) :
    embedRelQ i hi t r ⬝ᵥ ψ = r ⬝ᵥ sliceQ ψ i ⟨i.val + 1, hi⟩ t := by
  classical
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
  let P : (Fin L → Fin d) → Prop := fun s => ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → s k = t k
  have h1 : embedRelQ i hi t r ⬝ᵥ ψ =
      ∑ s ∈ Finset.univ.filter P, r (s i, s ⟨i.val + 1, hi⟩) * ψ s := by
    simp only [dotProduct, embedRelQ, P]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [h1]
  symm
  simp only [dotProduct, sliceQ]
  refine Finset.sum_bij (fun (p : Fin d × Fin d) _ => setTwoQ t i ⟨i.val + 1, hi⟩ p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun k hk1 hk2 => ?_⟩
    simp [setTwoQ, hk1, hk2]
  · intro p₁ _ p₂ _ heq
    have hfst : p₁.1 = p₂.1 := by
      have := congr_fun heq i; simpa [setTwoQ_first] using this
    have hsnd : p₁.2 = p₂.2 := by
      have := congr_fun heq ⟨i.val + 1, hi⟩; simpa [setTwoQ_second _ hne] using this
    exact Prod.ext hfst hsnd
  · intro s hs
    rw [Finset.mem_filter] at hs
    refine ⟨(s i, s ⟨i.val + 1, hi⟩), Finset.mem_univ _, ?_⟩
    ext k
    simp only [setTwoQ]
    by_cases hk1 : k = i
    · subst hk1; simp
    · by_cases hk2 : k = ⟨i.val + 1, hi⟩
      · subst hk2; simp [hk1]
      · simp [hk1, hk2, hs.2 k hk1 hk2]
  · intro p _
    simp [setTwoQ_first, setTwoQ_second _ hne]

/-- The degree-`L` component of the two-sided ideal generated by quadratic relations `R`. -/
def QuadIdeal {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) : Submodule ℂ (QState d (Fin L)) :=
  Submodule.span ℂ { v | ∃ (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
    (r : TwoQudit d), r ∈ R ∧ v = embedRelQ i hi t r }

/-- The degree-`L` component of the quadratic associative algebra `T(ℂ^d) / ⟨R⟩`. -/
abbrev QuadAlg {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (L : ℕ) :=
  QState d (Fin L) ⧸ QuadIdeal R L

/-- **Exact Quadratic Algebra Duality (all `d`, `h`, `L`)**:
    The 1D open ground-space dimension at length `L` equals the Hilbert-series coefficient
    `dim_ℂ (T(ℂ^d) / ⟨rowSpaceQ h⟩)_L`. -/
theorem finrank_groundSpace1DOpenQ_eq_finrank_quadAlg {d : ℕ} (h : TwoQuditOp d) (L : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ h L) = Module.finrank ℂ (QuadAlg (rowSpaceQ h) L) := by
  classical
  let I := QuadIdeal (rowSpaceQ h) L
  let Φ : QState d (Fin L) →ₗ[ℂ] Module.Dual ℂ I :=
    { toFun := fun ψ =>
        { toFun := fun w => w.val ⬝ᵥ ψ
          map_add' := fun w₁ w₂ => by simp [add_dotProduct]
          map_smul' := fun c w => by simp [smul_dotProduct] }
      map_add' := fun ψ₁ ψ₂ => by ext w; simp [dotProduct_add]
      map_smul' := fun c ψ => by ext w; simp [dotProduct_smul] }
  have hker : LinearMap.ker Φ = GroundSpace1DOpenQ h L := by
    ext ψ
    constructor
    · intro hψ i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h hne]
      intro t
      rw [mem_opKerQ_iff_forall_rowSpaceQ]
      intro r hr
      have hmem : embedRelQ i hi t r ∈ I :=
        Submodule.subset_span ⟨i, hi, t, r, hr, rfl⟩
      have h0 : Φ ψ ⟨embedRelQ i hi t r, hmem⟩ = 0 := by
        have := congr_arg (fun f : Module.Dual ℂ I => f ⟨embedRelQ i hi t r, hmem⟩) hψ
        simpa using this
      simpa [Φ, embedRelQ_dotProduct] using h0
    · intro hψ
      ext ⟨w, hw⟩
      change w ⬝ᵥ ψ = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, hi, t, r, hr, rfl⟩
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
        have hslice := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) t
        rw [mem_opKerQ_iff_forall_rowSpaceQ] at hslice
        rw [embedRelQ_dotProduct]
        exact hslice r hr
      · simp
      · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]
  have hsurj : Function.Surjective Φ := by
    intro g
    obtain ⟨G, hG⟩ := g.exists_extend
    let ψ : QState d (Fin L) := fun s => G (Pi.single s 1)
    refine ⟨ψ, ?_⟩
    ext ⟨w, hw⟩
    have hw_exp : w = ∑ s : Fin L → Fin d, w s • Pi.single s (1 : ℂ) := by
      ext s'
      simp [Finset.sum_apply, Pi.single_apply]
    have hdot : w ⬝ᵥ ψ = G w := by
      conv_rhs => rw [hw_exp]
      rw [map_sum]
      simp only [dotProduct, ψ, map_smul, smul_eq_mul]
    change w ⬝ᵥ ψ = g ⟨w, hw⟩
    rw [hdot]
    have := LinearMap.congr_fun hG ⟨w, hw⟩
    simpa using this
  have hrange : Module.finrank ℂ (LinearMap.range Φ) = Module.finrank ℂ I := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker] at hrn
  have hquot := Submodule.finrank_quotient_add_finrank I
  dsimp only [I, QuadAlg] at *
  omega

/-- 1D open frustration-freeness at length `L` is equivalent to non-vanishing of the degree-`L`
    graded piece of the quadratic algebra `T(ℂ^d) / ⟨rowSpaceQ h⟩`. -/
theorem isFF1DOpenQ_iff_finrank_quadAlg_pos {d : ℕ} (h : TwoQuditOp d) (L : ℕ) :
    IsFF1DOpenQ h L ↔ 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) L) := by
  rw [isFF1DOpenQ_iff_finrank_pos, finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]

/-! ### Part 2: Golod–Shafarevich / Movassagh Recurrence & Unconditional FF Bound -/

lemma finrank_groundSpace1DOpenQ_zero {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 0) = 1 := by
  have htop : GroundSpace1DOpenQ h 0 = ⊤ := by
    ext ψ; simp only [Submodule.mem_top, iff_true]
    intro i; exact Fin.elim0 i
  rw [htop, finrank_top]
  simp

lemma finrank_groundSpace1DOpenQ_one {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 1) = d := by
  have htop : GroundSpace1DOpenQ h 1 = ⊤ := by
    ext ψ; simp only [Submodule.mem_top, iff_true]
    intro i hi; omega
  rw [htop, finrank_top]
  simp

lemma finrank_groundSpace1DOpenQ_two_add_rank {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 2) + Module.finrank ℂ (rowSpaceQ h) = d * d := by
  let e : QState d (Fin 2) ≃ₗ[ℂ] TwoQudit d :=
    { toFun := fun ψ p => ψ (fun i => if i.val = 0 then p.1 else p.2)
      invFun := fun v s => v (s 0, s 1)
      left_inv := fun ψ => by
        funext s; dsimp only; congr 1; funext i; fin_cases i <;> rfl
      right_inv := fun v => by
        funext ⟨a, b⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_eq : (GroundSpace1DOpenQ h 2).map e.toLinearMap = opKerQ h := by
    ext v
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      by_cases hd0 : d = 0
      · subst hd0; change h *ᵥ e ψ = 0; funext ⟨a, _⟩; exact Fin.elim0 a
      · have h0 := hψ 0 (by omega)
        have hne : (0 : Fin 2) ≠ ⟨1, by omega⟩ := by decide
        let c0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
        have hsat := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp h0) (fun _ => c0)
        have hslice : sliceQ ψ 0 ⟨1, by omega⟩ (fun _ => c0) = e ψ := by
          funext ⟨a, b⟩; simp only [sliceQ, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1; funext i; fin_cases i <;> simp [setTwoQ]
        rwa [hslice] at hsat
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      intro i hi
      have hi0 : i = 0 := by fin_cases i; rfl; omega
      subst hi0
      have hne : (0 : Fin 2) ≠ ⟨(0 : Fin 2).val + 1, hi⟩ := by
        intro heq; have := congr_arg Fin.val heq; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h hne]
      intro t
      have hslice : sliceQ (e.symm v) 0 ⟨(0 : Fin 2).val + 1, hi⟩ t = v := by
        funext ⟨a, b⟩; simp [sliceQ, e, setTwoQ]
      rwa [hslice]
  have hdim_g2 : Module.finrank ℂ (GroundSpace1DOpenQ h 2) = Module.finrank ℂ (opKerQ h) := by
    rw [← hker_eq]
    exact (LinearEquiv.finrank_map_eq e (GroundSpace1DOpenQ h 2)).symm
  -- Rank of `hᵀ` equals rank of `h`, so `finrank (opKerQ h) + finrank (rowSpaceQ h) = d * d`.
  have hrk : Module.finrank ℂ (opKerQ h) + Module.finrank ℂ (rowSpaceQ h) = d * d := by
    let Ψ : TwoQudit d →ₗ[ℂ] Module.Dual ℂ (rowSpaceQ h) :=
      { toFun := fun v =>
          { toFun := fun r => r.val ⬝ᵥ v
            map_add' := fun r₁ r₂ => by simp [add_dotProduct]
            map_smul' := fun c r => by simp [smul_dotProduct] }
        map_add' := fun v₁ v₂ => by ext r; simp [dotProduct_add]
        map_smul' := fun c v => by ext r; simp [dotProduct_smul] }
    have hkerΨ : LinearMap.ker Ψ = opKerQ h := by
      ext v
      rw [mem_opKerQ_iff_forall_rowSpaceQ]
      constructor
      · intro hv r hr
        have := congr_arg (fun f : Module.Dual ℂ (rowSpaceQ h) => f ⟨r, hr⟩) hv
        simpa [Ψ] using this
      · intro hall; ext ⟨r, hr⟩; exact hall r hr
    have hsurjΨ : Function.Surjective Ψ := by
      intro g
      obtain ⟨G, hG⟩ := g.exists_extend
      let v : TwoQudit d := fun p => G (Pi.single p 1)
      refine ⟨v, ?_⟩
      ext ⟨r, hr⟩
      have hr_exp : r = ∑ p : Fin d × Fin d, r p • Pi.single p (1 : ℂ) := by
        ext p'; simp [Finset.sum_apply, Pi.single_apply]
      change r ⬝ᵥ v = g ⟨r, hr⟩
      have hdot : r ⬝ᵥ v = G r := by
        conv_rhs => rw [hr_exp]
        rw [map_sum]
        simp only [dotProduct, v, map_smul, smul_eq_mul]
      rw [hdot]
      simpa using LinearMap.congr_fun hG ⟨r, hr⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hsurjΨ, finrank_top, Subspace.dual_finrank_eq, hkerΨ] at hrn
    have htot : Module.finrank ℂ (TwoQudit d) = d * d := by
      simp [TwoQudit]
    omega
  omega

/-- **Exact Golod–Shafarevich / Movassagh Recurrence (all `d`, `h`, `L`)**:
    `d * dim G_{L+1} ≤ dim G_{L+2} + rank(h) * dim G_L`. -/
theorem golod_shafarevich_recurrence {d : ℕ} (h : TwoQuditOp d) (L : ℕ) :
    d * Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2)) +
        Module.finrank ℂ (rowSpaceQ h) * Module.finrank ℂ (GroundSpace1DOpenQ h L) := by
  classical
  let W := Fin d → GroundSpace1DOpenQ h (L + 1)
  let r := Module.finrank ℂ (rowSpaceQ h)
  let e : Module.Basis (Fin r) ℂ (rowSpaceQ h) := Module.finBasis ℂ (rowSpaceQ h)
  -- Helper: fixing the last symbol of a state in `G_{L+1}` gives a state in `G_L`.
  have hfix : ∀ (φ : GroundSpace1DOpenQ h (L + 1)) (a : Fin d),
      (fun t : Fin L → Fin d => φ.val (Fin.snoc t a)) ∈ GroundSpace1DOpenQ h L := by
    intro φ a i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
    have hne' : i.castSucc ≠ (⟨i.val + 1, hi⟩ : Fin L).castSucc := by
      intro heq; exact hne (Fin.castSucc_inj.mp heq)
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    have hsat := (applyTwoSiteQ_eq_zero_iff h hne' φ.val).mp (φ.property i.castSucc (by
      simp only [Fin.val_castSucc]; omega))
    intro t
    have hslice : sliceQ (fun u : Fin L → Fin d => φ.val (Fin.snoc u a)) i ⟨i.val + 1, hi⟩ t =
        sliceQ φ.val i.castSucc (⟨i.val + 1, hi⟩ : Fin L).castSucc (Fin.snoc t a) := by
      funext ⟨p, q⟩
      simp only [sliceQ]
      refine congrArg φ.val ?_
      funext j
      refine Fin.lastCases ?_ ?_ j
      · have h1 : Fin.last L ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
        have h2 : Fin.last L ≠ ⟨i.val + 1, by omega⟩ := by
          intro e; have := congr_arg Fin.val e; simp at this; omega
        simp [Fin.snoc_last, setTwoQ, h1, h2]
      · intro k
        simp only [Fin.snoc_castSucc, setTwoQ, Fin.castSucc_inj]
    rw [hslice]
    exact hsat (Fin.snoc t a)
  -- The last-bond constraint linear map `W → (Fin r → G_L)`.
  let lastBondMap : W →ₗ[ℂ] (Fin r → GroundSpace1DOpenQ h L) :=
    { toFun := fun f k =>
        ⟨fun t => ∑ p : Fin d × Fin d, (e k).val p * (f p.2).val (Fin.snoc t p.1), by
          have heq : (fun t : Fin L → Fin d =>
              ∑ p : Fin d × Fin d, (e k).val p * (f p.2).val (Fin.snoc t p.1)) =
              ∑ p : Fin d × Fin d, (e k).val p • (fun t => (f p.2).val (Fin.snoc t p.1)) := by
            ext t; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [heq]
          exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hfix (f p.2) p.1)⟩
      map_add' := fun f₁ f₂ => by
        ext k t
        change ∑ p : Fin d × Fin d, (e k).val p * (f₁ p.2 + f₂ p.2).val (Fin.snoc t p.1) =
          (∑ p : Fin d × Fin d, (e k).val p * (f₁ p.2).val (Fin.snoc t p.1)) +
          (∑ p : Fin d × Fin d, (e k).val p * (f₂ p.2).val (Fin.snoc t p.1))
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext k t
        change ∑ p : Fin d × Fin d, (e k).val p * (c • f p.2).val (Fin.snoc t p.1) =
          c * ∑ p : Fin d × Fin d, (e k).val p * (f p.2).val (Fin.snoc t p.1)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        ring }
  -- Unfold `W` injectively into `QState d (Fin (L + 2))`.
  let unfoldW : W →ₗ[ℂ] QState d (Fin (L + 2)) :=
    { toFun := fun f s => (f (s (Fin.last (L + 1)))).val (Fin.init s)
      map_add' := fun f₁ f₂ => by ext s; rfl
      map_smul' := fun c f => by ext s; rfl }
  have hunfold_inj : Function.Injective unfoldW := by
    intro f₁ f₂ heq
    ext c t
    have hval := congr_fun heq (Fin.snoc t c)
    simpa [unfoldW, Fin.snoc_last, Fin.init_snoc] using hval
  -- Every `f ∈ ker lastBondMap` unfolds into `GroundSpace1DOpenQ h (L + 2)`.
  have hker_maps : ∀ f ∈ LinearMap.ker lastBondMap, unfoldW f ∈ GroundSpace1DOpenQ h (L + 2) := by
    intro f hf i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro heq; have := congr_arg Fin.val heq; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    by_cases hlt : i.val + 1 < L + 1
    · -- Bond strictly before the last site `L + 1`.
      let i' : Fin (L + 1) := ⟨i.val, by omega⟩
      let i1' : Fin (L + 1) := ⟨i.val + 1, hlt⟩
      have hne' : i' ≠ i1' := by intro heq; have := congr_arg Fin.val heq; simp [i', i1'] at this
      have hsat := (applyTwoSiteQ_eq_zero_iff h hne' (f (t (Fin.last (L + 1)))).val).mp
        ((f (t (Fin.last (L + 1)))).property i' hlt)
      have hslice : sliceQ (unfoldW f) i ⟨i.val + 1, hi⟩ t =
          sliceQ (f (t (Fin.last (L + 1)))).val i' i1' (Fin.init t) := by
        funext ⟨a, b⟩
        simp only [sliceQ, unfoldW, LinearMap.coe_mk, AddHom.coe_mk]
        have hlast_ne1 : Fin.last (L + 1) ≠ i := by
          intro heq; have := congr_arg Fin.val heq; simp at this; omega
        have hlast_ne2 : Fin.last (L + 1) ≠ ⟨i.val + 1, hi⟩ := by
          intro heq; have := congr_arg Fin.val heq; simp at this; omega
        have hlast_eq : setTwoQ t i ⟨i.val + 1, hi⟩ a b (Fin.last (L + 1)) = t (Fin.last (L + 1)) := by
          simp [setTwoQ, hlast_ne1, hlast_ne2]
        rw [hlast_eq]
        refine congrArg (f (t (Fin.last (L + 1)))).val ?_
        funext j
        simp only [Fin.init, setTwoQ]
        by_cases hj1 : j = i'
        · subst hj1
          have hi'_eq : i'.castSucc = i := Fin.ext rfl
          simp [hi'_eq]
        · have hj1' : j.castSucc ≠ i := fun h0 => hj1 (Fin.ext (by simpa [i'] using congr_arg Fin.val h0))
          by_cases hj2 : j = i1'
          · subst hj2
            have hi1'_eq : i1'.castSucc = ⟨i.val + 1, hi⟩ := Fin.ext rfl
            simp [hj1, hne.symm, hi1'_eq]
          · have hj2' : j.castSucc ≠ ⟨i.val + 1, hi⟩ :=
              fun h0 => hj2 (Fin.ext (by simpa [i1'] using congr_arg Fin.val h0))
            simp [hj1, hj1', hj2, hj2']
      rw [hslice]
      exact hsat (Fin.init t)
    · -- The last bond `(L, L + 1)`.
      have hiL : i.val = L := by omega
      have hi1L : (⟨i.val + 1, hi⟩ : Fin (L + 2)) = Fin.last (L + 1) := Fin.ext (by simp; omega)
      rw [mem_opKerQ_iff_forall_rowSpaceQ]
      intro u hu
      have hu_exp : (⟨u, hu⟩ : rowSpaceQ h) = ∑ k : Fin r, e.repr ⟨u, hu⟩ k • e k :=
        (e.sum_repr ⟨u, hu⟩).symm
      have hu_val : u = ∑ k : Fin r, e.repr ⟨u, hu⟩ k • (e k).val := by
        have h1 := congr_arg (rowSpaceQ h).subtype hu_exp
        simp only [Submodule.coe_subtype, map_sum, map_smul] at h1
        exact h1
      rw [hu_val, sum_dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [smul_dotProduct]
      suffices hzero : (e k).val ⬝ᵥ sliceQ (unfoldW f) i ⟨i.val + 1, hi⟩ t = 0 by
        rw [hzero, smul_zero]
      let t0 : Fin L → Fin d := Fin.init (Fin.init t)
      have hslice_eq : ∀ p : Fin d × Fin d,
          sliceQ (unfoldW f) i ⟨i.val + 1, hi⟩ t p = (f p.2).val (Fin.snoc t0 p.1) := by
        intro ⟨a, b⟩
        simp only [sliceQ, unfoldW, LinearMap.coe_mk, AddHom.coe_mk]
        have hlast : setTwoQ t i ⟨i.val + 1, hi⟩ a b (Fin.last (L + 1)) = b := by
          rw [← hi1L, setTwoQ_second _ hne]
        rw [hlast]
        refine congrArg (f b).val ?_
        funext j
        refine Fin.lastCases ?_ ?_ j
        · have hj : (Fin.last L).castSucc = i := Fin.ext (by simp [hiL])
          simp [Fin.init, Fin.snoc_last, hj, setTwoQ_first]
        · intro m
          have hm1 : m.castSucc.castSucc ≠ i := by
            intro h0; have := congr_arg Fin.val h0; simp [hiL] at this; omega
          have hm2 : m.castSucc.castSucc ≠ ⟨i.val + 1, hi⟩ := by
            intro h0; have := congr_arg Fin.val h0; simp [hiL] at this; omega
          simp [Fin.init, Fin.snoc_castSucc, t0, setTwoQ, hm1, hm2]
      have hdot : (e k).val ⬝ᵥ sliceQ (unfoldW f) i ⟨i.val + 1, hi⟩ t =
          (lastBondMap f k).val t0 := by
        simp only [dotProduct, lastBondMap, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun p _ => by rw [hslice_eq p]
      rw [hdot]
      have hk0 : lastBondMap f = 0 := hf
      have := congr_arg (fun g : Fin r → GroundSpace1DOpenQ h L => (g k).val t0) hk0
      simpa using this
  -- Inject `ker lastBondMap` into `GroundSpace1DOpenQ h (L + 2)` via `unfoldW`.
  let kerToG : LinearMap.ker lastBondMap →ₗ[ℂ] GroundSpace1DOpenQ h (L + 2) :=
    { toFun := fun x => ⟨unfoldW x.val, hker_maps x.val x.property⟩
      map_add' := fun x y => Subtype.ext (unfoldW.map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (unfoldW.map_smul c x.val) }
  have hker_inj : Function.Injective kerToG := by
    intro x y heq
    exact Subtype.ext (hunfold_inj (congr_arg Subtype.val heq))
  have hle_ker : Module.finrank ℂ (LinearMap.ker lastBondMap) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2)) :=
    LinearMap.finrank_le_finrank_of_injective hker_inj
  have hle_range : Module.finrank ℂ (LinearMap.range lastBondMap) ≤
      r * Module.finrank ℂ (GroundSpace1DOpenQ h L) := by
    calc Module.finrank ℂ (LinearMap.range lastBondMap)
        ≤ Module.finrank ℂ (Fin r → GroundSpace1DOpenQ h L) := Submodule.finrank_le _
      _ = r * Module.finrank ℂ (GroundSpace1DOpenQ h L) := by
          simp [Module.finrank_pi_fintype]
  have hdimW : Module.finrank ℂ W = d * Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1)) := by
    simp [W, Module.finrank_pi_fintype]
  have hrn := LinearMap.finrank_range_add_finrank_ker lastBondMap
  calc d * Module.finrank ℂ (GroundSpace1DOpenQ h (L + 1))
      = Module.finrank ℂ W := hdimW.symm
    _ = Module.finrank ℂ (LinearMap.range lastBondMap) +
          Module.finrank ℂ (LinearMap.ker lastBondMap) := hrn.symm
    _ ≤ r * Module.finrank ℂ (GroundSpace1DOpenQ h L) +
          Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2)) := Nat.add_le_add hle_range hle_ker
    _ = Module.finrank ℂ (GroundSpace1DOpenQ h (L + 2)) +
          Module.finrank ℂ (rowSpaceQ h) * Module.finrank ℂ (GroundSpace1DOpenQ h L) :=
          Nat.add_comm _ _

/-- **Golod–Shafarevich / Movassagh Unconditional 1D Open Frustration-Freeness Bound**:
    For any local dimension `d ≥ 1`, any two-qudit operator `h` with `4 * rank(h) ≤ d^2`
    is frustration-free on 1D open chains of EVERY length `L`. -/
theorem golod_shafarevich_1d_open_ff {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (hr : 4 * Module.finrank ℂ (rowSpaceQ h) ≤ d * d) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let g : ℕ → ℕ := fun L => Module.finrank ℂ (GroundSpace1DOpenQ h L)
  let r : ℕ := Module.finrank ℂ (rowSpaceQ h)
  have hgrow : ∀ L : ℕ, d * g L ≤ 2 * g (L + 1) ∧ 0 < g L := by
    intro L
    induction L with
    | zero =>
      have hg0 : g 0 = 1 := finrank_groundSpace1DOpenQ_zero h
      have hg1 : g 1 = d := finrank_groundSpace1DOpenQ_one h
      rw [hg0, hg1]
      constructor <;> omega
    | succ L ih =>
      rcases ih with ⟨hratio, hposL⟩
      have hposL1 : 0 < g (L + 1) := by nlinarith
      have hrec := golod_shafarevich_recurrence h L
      change d * g (L + 1) ≤ g (L + 2) + r * g L at hrec
      have hmul : 2 * d * g (L + 1) ≤ 2 * g (L + 2) + 2 * r * g L := by nlinarith
      have hstep : 2 * d * (d * g (L + 1)) ≤ 2 * d * g (L + 2) + 2 * r * (d * g L) := by
        nlinarith
      have hbound : 2 * r * (d * g L) ≤ d * d * g (L + 1) := by
        calc 2 * r * (d * g L) ≤ 2 * r * (2 * g (L + 1)) := by nlinarith
          _ = (4 * r) * g (L + 1) := by ring
          _ ≤ (d * d) * g (L + 1) := by nlinarith
      have hfinal : d * d * g (L + 1) ≤ 2 * d * g (L + 2) := by nlinarith
      have hratio' : d * g (L + 1) ≤ 2 * g (L + 2) := by nlinarith
      exact ⟨hratio', hposL1⟩
  intro L
  rw [isFF1DOpenQ_iff_finrank_pos]
  exact (hgrow L).2

/-- Qutrit (`d = 3`) corollary: every two-qutrit interaction of rank `≤ 2` is frustration-free
    on 1D open chains of EVERY length `L`. -/
theorem qutrit_rank_le_two_ff (h : TwoQuditOp 3) (hr : Module.finrank ℂ (rowSpaceQ h) ≤ 2) :
    ∀ L : ℕ, IsFF1DOpenQ h L :=
  golod_shafarevich_1d_open_ff (by omega) h (by omega)

/-- Qutrit (`d = 3`) corollary: every two-qutrit interaction of rank `≤ 3` is frustration-free
    on all 1D open chains of length `L ≤ 4` (with `dim G_4 ≥ 9`). -/
theorem qutrit_rank_le_three_ff_le_four (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) ≤ 3) :
    ∀ L : ℕ, L ≤ 4 → IsFF1DOpenQ h L := by
  have hg0 := finrank_groundSpace1DOpenQ_zero h
  have hg1 := finrank_groundSpace1DOpenQ_one h
  have hg2 := finrank_groundSpace1DOpenQ_two_add_rank h
  have hrec1 := golod_shafarevich_recurrence h 1
  have hrec2 := golod_shafarevich_recurrence h 2
  intro L hL
  rw [isFF1DOpenQ_iff_finrank_pos]
  interval_cases L
  · omega
  · omega
  · omega
  · nlinarith
  · nlinarith

/-! ### Part 3: Exact Superadditivity of 1D Open Cutoffs -/

/-- Block-chaining two two-qudit operators `h1` (on `Fin d1`) and `h2` (on `Fin d2`) into a
    two-qudit operator on `Fin (d1 + d2)`:
    - `(Block 1, Block 1)` carries `h1`
    - `(Block 2, Block 2)` carries `h2`
    - `(Block 1, Block 2)` is `0` (free transition `1 → 2`)
    - `(Block 2, Block 1)` is `I` (forbids transition `2 → 1`). -/
def blockChainOpQ {d1 d2 : ℕ} (h1 : TwoQuditOp d1) (h2 : TwoQuditOp d2) :
    TwoQuditOp (d1 + d2) :=
  Matrix.of fun p q =>
    if hp1 : p.1.val < d1 then
      if hp2 : p.2.val < d1 then
        if hq1 : q.1.val < d1 then
          if hq2 : q.2.val < d1 then
            h1 (⟨p.1.val, hp1⟩, ⟨p.2.val, hp2⟩) (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩)
          else 0
        else 0
      else 0
    else
      if hp2 : p.2.val < d1 then
        if p = q then 1 else 0
      else
        if hq1 : q.1.val < d1 then 0
        else if hq2 : q.2.val < d1 then 0
        else h2 (⟨p.1.val - d1, by omega⟩, ⟨p.2.val - d1, by omega⟩)
                (⟨q.1.val - d1, by omega⟩, ⟨q.2.val - d1, by omega⟩)

lemma posSemidef_blockChainOpQ {d1 d2 : ℕ} {h1 : TwoQuditOp d1} {h2 : TwoQuditOp d2}
    (hh1 : h1.PosSemidef) (hh2 : h2.PosSemidef) :
    (blockChainOpQ h1 h2).PosSemidef := by
  classical
  -- Decompose `blockChainOpQ h1 h2 = lift1 h1 + lift2 h2 + diagForbid21`.
  let P1 : Matrix (Fin (d1 + d2) × Fin (d1 + d2)) (Fin d1 × Fin d1) ℂ :=
    Matrix.of fun p a =>
      if p.1.val = a.1.val ∧ p.2.val = a.2.val then 1 else 0
  let P2 : Matrix (Fin (d1 + d2) × Fin (d1 + d2)) (Fin d2 × Fin d2) ℂ :=
    Matrix.of fun p b =>
      if p.1.val = d1 + b.1.val ∧ p.2.val = d1 + b.2.val then 1 else 0
  let D21 : TwoQuditOp (d1 + d2) :=
    Matrix.diagonal fun p => if ¬ p.1.val < d1 ∧ p.2.val < d1 then (1 : ℂ) else 0
  have hdecomp : blockChainOpQ h1 h2 = P1 * h1 * P1ᴴ + P2 * h2 * P2ᴴ + D21 := by
    ext p q
    simp only [blockChainOpQ, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, P1, P2, D21, Matrix.diagonal_apply]
    have hterm1 : (∑ x : Fin d1 × Fin d1,
        (∑ y : Fin d1 × Fin d1,
          (if p.1.val = y.1.val ∧ p.2.val = y.2.val then (1 : ℂ) else 0) * h1 y x) *
        star (if q.1.val = x.1.val ∧ q.2.val = x.2.val then (1 : ℂ) else 0)) =
        if hp1 : p.1.val < d1 then if hp2 : p.2.val < d1 then
          if hq1 : q.1.val < d1 then if hq2 : q.2.val < d1 then
            h1 (⟨p.1.val, hp1⟩, ⟨p.2.val, hp2⟩) (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩)
          else 0 else 0 else 0 else 0 := by
      split_ifs with hp1 hp2 hq1 hq2
      · rw [Finset.sum_eq_single (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩)]
        · rw [Finset.sum_eq_single (⟨p.1.val, hp1⟩, ⟨p.2.val, hp2⟩)]
          · simp
          · intro y _ hy
            have hne : ¬ (p.1.val = y.1.val ∧ p.2.val = y.2.val) := by
              rintro ⟨h1', h2'⟩; exact hy (Prod.ext (Fin.ext h1'.symm) (Fin.ext h2'.symm))
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x _ hx
          have hne : ¬ (q.1.val = x.1.val ∧ q.2.val = x.2.val) := by
            rintro ⟨h1', h2'⟩; exact hx (Prod.ext (Fin.ext h1'.symm) (Fin.ext h2'.symm))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hne : ¬ (q.1.val = x.1.val ∧ q.2.val = x.2.val) := by
          rintro ⟨_, h2'⟩; exact hq2 (h2' ▸ x.2.isLt)
        simp [hne]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hne : ¬ (q.1.val = x.1.val ∧ q.2.val = x.2.val) := by
          rintro ⟨h1', _⟩; exact hq1 (h1' ▸ x.1.isLt)
        simp [hne]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hz : ∑ y : Fin d1 × Fin d1,
            (if p.1.val = y.1.val ∧ p.2.val = y.2.val then (1 : ℂ) else 0) * h1 y x = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : ¬ (p.1.val = y.1.val ∧ p.2.val = y.2.val) := by
            rintro ⟨_, h2'⟩; exact hp2 (h2' ▸ y.2.isLt)
          simp [hne]
        rw [hz, zero_mul]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hz : ∑ y : Fin d1 × Fin d1,
            (if p.1.val = y.1.val ∧ p.2.val = y.2.val then (1 : ℂ) else 0) * h1 y x = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : ¬ (p.1.val = y.1.val ∧ p.2.val = y.2.val) := by
            rintro ⟨h1', _⟩; exact hp1 (h1' ▸ y.1.isLt)
          simp [hne]
        rw [hz, zero_mul]
    have hterm2 : (∑ x : Fin d2 × Fin d2,
        (∑ y : Fin d2 × Fin d2,
          (if p.1.val = d1 + y.1.val ∧ p.2.val = d1 + y.2.val then (1 : ℂ) else 0) * h2 y x) *
        star (if q.1.val = d1 + x.1.val ∧ q.2.val = d1 + x.2.val then (1 : ℂ) else 0)) =
        if hp1 : p.1.val < d1 then 0 else if hp2 : p.2.val < d1 then 0 else
          if hq1 : q.1.val < d1 then 0 else if hq2 : q.2.val < d1 then 0 else
            h2 (⟨p.1.val - d1, by omega⟩, ⟨p.2.val - d1, by omega⟩)
               (⟨q.1.val - d1, by omega⟩, ⟨q.2.val - d1, by omega⟩) := by
      split_ifs with hp1 hp2 hq1 hq2
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hz : ∑ y : Fin d2 × Fin d2,
            (if p.1.val = d1 + y.1.val ∧ p.2.val = d1 + y.2.val then (1 : ℂ) else 0) * h2 y x = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have : ¬ (p.1.val = d1 + y.1.val ∧ p.2.val = d1 + y.2.val) := by omega
          simp [this]
        rw [hz, zero_mul]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hz : ∑ y : Fin d2 × Fin d2,
            (if p.1.val = d1 + y.1.val ∧ p.2.val = d1 + y.2.val then (1 : ℂ) else 0) * h2 y x = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have : ¬ (p.1.val = d1 + y.1.val ∧ p.2.val = d1 + y.2.val) := by omega
          simp [this]
        rw [hz, zero_mul]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have : ¬ (q.1.val = d1 + x.1.val ∧ q.2.val = d1 + x.2.val) := by omega
        simp [this]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have : ¬ (q.1.val = d1 + x.1.val ∧ q.2.val = d1 + x.2.val) := by omega
        simp [this]
      · rw [Finset.sum_eq_single (⟨q.1.val - d1, by omega⟩, ⟨q.2.val - d1, by omega⟩)]
        · rw [Finset.sum_eq_single (⟨p.1.val - d1, by omega⟩, ⟨p.2.val - d1, by omega⟩)]
          · have e1 : p.1.val = d1 + (p.1.val - d1) := by omega
            have e2 : p.2.val = d1 + (p.2.val - d1) := by omega
            have e3 : q.1.val = d1 + (q.1.val - d1) := by omega
            have e4 : q.2.val = d1 + (q.2.val - d1) := by omega
            split_ifs with h1 h2
            · simp
            · exact absurd ⟨e3, e4⟩ h2
            · exact absurd ⟨e1, e2⟩ h1
            · exact absurd ⟨e1, e2⟩ h1
          · intro y _ hy
            have hne : ¬ (p.1.val = d1 + y.1.val ∧ p.2.val = d1 + y.2.val) := by
              rintro ⟨h1', h2'⟩
              exact hy (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x _ hx
          have hne : ¬ (q.1.val = d1 + x.1.val ∧ q.2.val = d1 + x.2.val) := by
            rintro ⟨h1', h2'⟩
            exact hx (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hterm1, hterm2]
    split_ifs <;> simp_all
  rw [hdecomp]
  have hD21 : D21.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro p; dsimp only [Pi.zero_apply]; split_ifs
    · exact zero_le_one
    · exact le_rfl
  exact ((hh1.mul_mul_conjTranspose_same P1).add (hh2.mul_mul_conjTranspose_same P2)).add hD21

/-- Characterization of `opKerQ (blockChainOpQ h1 h2)` by the 4 block sectors. -/
lemma mem_opKerQ_blockChainOpQ_iff {d1 d2 : ℕ} (h1 : TwoQuditOp d1) (h2 : TwoQuditOp d2)
    (v : TwoQudit (d1 + d2)) :
    v ∈ opKerQ (blockChainOpQ h1 h2) ↔
      (fun a : Fin d1 × Fin d1 => v (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) ∈ opKerQ h1 ∧
      (fun b : Fin d2 × Fin d2 => v (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) ∈ opKerQ h2 ∧
      (∀ (a : Fin (d1 + d2)) (b : Fin (d1 + d2)), ¬ a.val < d1 → b.val < d1 → v (a, b) = 0) := by
  classical
  change blockChainOpQ h1 h2 *ᵥ v = 0 ↔
    h1 *ᵥ (fun a => v (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) = 0 ∧
    h2 *ᵥ (fun b => v (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) = 0 ∧
    (∀ a b, ¬ a.val < d1 → b.val < d1 → v (a, b) = 0)
  have h11 : ∀ (a : Fin d1 × Fin d1),
      (blockChainOpQ h1 h2 *ᵥ v) (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩) =
        (h1 *ᵥ (fun x : Fin d1 × Fin d1 => v (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩))) a := by
    intro a
    simp only [Matrix.mulVec, dotProduct, blockChainOpQ, Matrix.of_apply, a.1.isLt, a.2.isLt,
      ↓reduceDIte]
    have hfilt : (∑ q : Fin (d1 + d2) × Fin (d1 + d2),
        (if hq1 : q.1.val < d1 then if hq2 : q.2.val < d1 then
          h1 a (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩) else 0 else 0) * v q) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin (d1 + d2) × Fin (d1 + d2) =>
          q.1.val < d1 ∧ q.2.val < d1),
          (if hq1 : q.1.val < d1 then if hq2 : q.2.val < d1 then
            h1 a (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩) else 0 else 0) * v q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq1 : q.1.val < d1 <;> by_cases hq2 : q.2.val < d1 <;> simp [hq1, hq2]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (x : Fin d1 × Fin d1) _ =>
      (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩)) ?_ ?_ ?_ ?_
    · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, x.1.isLt, x.2.isLt⟩
    · intro x₁ _ x₂ _ heq
      exact Prod.ext (Fin.ext (by simpa using congr_arg (fun p => p.1.val) heq))
        (Fin.ext (by simpa using congr_arg (fun p => p.2.val) heq))
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact ⟨(⟨q.1.val, hq.2.1⟩, ⟨q.2.val, hq.2.2⟩), Finset.mem_univ _, rfl⟩
    · intro x _; simp [x.1.isLt, x.2.isLt]
  have h22 : ∀ (b : Fin d2 × Fin d2),
      (blockChainOpQ h1 h2 *ᵥ v) (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩) =
        (h2 *ᵥ (fun x : Fin d2 × Fin d2 => v (⟨d1 + x.1.val, by omega⟩, ⟨d1 + x.2.val, by omega⟩))) b := by
    intro b
    have hb1 : ¬ (d1 + b.1.val < d1) := by omega
    have hb2 : ¬ (d1 + b.2.val < d1) := by omega
    simp only [Matrix.mulVec, dotProduct, blockChainOpQ, Matrix.of_apply, hb1, hb2, ↓reduceDIte]
    have hfilt : (∑ q : Fin (d1 + d2) × Fin (d1 + d2),
        (if hq1 : q.1.val < d1 then (0 : ℂ) else if hq2 : q.2.val < d1 then 0 else
          h2 (⟨d1 + b.1.val - d1, by omega⟩, ⟨d1 + b.2.val - d1, by omega⟩)
             (⟨q.1.val - d1, by omega⟩, ⟨q.2.val - d1, by omega⟩)) * v q) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin (d1 + d2) × Fin (d1 + d2) =>
          ¬ q.1.val < d1 ∧ ¬ q.2.val < d1),
          (if hq1 : q.1.val < d1 then (0 : ℂ) else if hq2 : q.2.val < d1 then 0 else
            h2 (⟨d1 + b.1.val - d1, by omega⟩, ⟨d1 + b.2.val - d1, by omega⟩)
               (⟨q.1.val - d1, by omega⟩, ⟨q.2.val - d1, by omega⟩)) * v q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq1 : q.1.val < d1 <;> by_cases hq2 : q.2.val < d1 <;> simp [hq1, hq2]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (x : Fin d2 × Fin d2) _ =>
      (⟨d1 + x.1.val, by omega⟩, ⟨d1 + x.2.val, by omega⟩)) ?_ ?_ ?_ ?_
    · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro x₁ _ x₂ _ heq
      have e1 : d1 + x₁.1.val = d1 + x₂.1.val := by simpa using congr_arg (fun p => p.1.val) heq
      have e2 : d1 + x₁.2.val = d1 + x₂.2.val := by simpa using congr_arg (fun p => p.2.val) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(⟨q.1.val - d1, by omega⟩, ⟨q.2.val - d1, by omega⟩), Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · intro x _
      have hx1 : ¬ (d1 + x.1.val < d1) := by omega
      have hx2 : ¬ (d1 + x.2.val < d1) := by omega
      simp only [hx1, hx2, ↓reduceDIte]
      have eb : (⟨d1 + b.1.val - d1, by omega⟩, ⟨d1 + b.2.val - d1, by omega⟩) = b :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have ex : (⟨d1 + x.1.val - d1, by omega⟩, ⟨d1 + x.2.val - d1, by omega⟩) = x :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      rw [eb, ex]
  have h21 : ∀ (a b : Fin (d1 + d2)), ¬ a.val < d1 → b.val < d1 →
      (blockChainOpQ h1 h2 *ᵥ v) (a, b) = v (a, b) := by
    intro a b ha hb
    simp only [Matrix.mulVec, dotProduct, blockChainOpQ, Matrix.of_apply, ha, hb, ↓reduceDIte]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro q _ hq; simp [hq.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h12 : ∀ (a b : Fin (d1 + d2)), a.val < d1 → ¬ b.val < d1 →
      (blockChainOpQ h1 h2 *ᵥ v) (a, b) = 0 := by
    intro a b ha hb
    simp [Matrix.mulVec, dotProduct, blockChainOpQ, ha, hb]
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · ext a; rw [← h11 a, h0]; rfl
    · ext b; rw [← h22 b, h0]; rfl
    · intro a b ha hb; rw [← h21 a b ha hb, h0]; rfl
  · rintro ⟨hk1, hk2, hk21⟩
    ext ⟨a, b⟩
    by_cases ha : a.val < d1
    · by_cases hb : b.val < d1
      · have h := h11 (⟨a.val, ha⟩, ⟨b.val, hb⟩)
        have h' : (⟨a.val, by omega⟩, ⟨b.val, by omega⟩) = (a, b) :=
          Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        rw [h'] at h
        rw [h, hk1]; rfl
      · exact h12 a b ha hb
    · by_cases hb : b.val < d1
      · rw [h21 a b ha hb, hk21 a b ha hb]; rfl
      · have h := h22 (⟨a.val - d1, by omega⟩, ⟨b.val - d1, by omega⟩)
        have h' : (⟨d1 + (a.val - d1), by omega⟩, ⟨d1 + (b.val - d1), by omega⟩) = (a, b) :=
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        rw [h'] at h
        rw [h, hk2]; rfl

/-- **Exact Superadditivity of 1D Open Frustration-Freeness Cutoffs**:
    If `h1` on `d1` is FF at `L1` and frustrated at `L1 + 1`, and `h2` on `d2` is FF at `L2`
    and frustrated at `L2 + 1`, then `blockChainOpQ h1 h2` on `d1 + d2` is PSD, FF at `L1 + L2`,
    and frustrated at `L1 + L2 + 1`. -/
theorem superadditivity_1d_open {d1 d2 L1 L2 : ℕ}
    {h1 : TwoQuditOp d1} {h2 : TwoQuditOp d2}
    (hh1 : h1.PosSemidef) (hh2 : h2.PosSemidef)
    (hff1 : IsFF1DOpenQ h1 L1) (hfr1 : ¬ IsFF1DOpenQ h1 (L1 + 1))
    (hff2 : IsFF1DOpenQ h2 L2) (hfr2 : ¬ IsFF1DOpenQ h2 (L2 + 1)) :
    (blockChainOpQ h1 h2).PosSemidef ∧
    IsFF1DOpenQ (blockChainOpQ h1 h2) (L1 + L2) ∧
    ¬ IsFF1DOpenQ (blockChainOpQ h1 h2) (L1 + L2 + 1) := by
  refine ⟨posSemidef_blockChainOpQ hh1 hh2, ?_, ?_⟩
  · -- Part A: FF at `L1 + L2` via explicit concatenated product state.
    rcases hff1 with ⟨φ1, hφ1, hsat1⟩
    rcases hff2 with ⟨φ2, hφ2, hsat2⟩
    have hex1 : ∃ s1 : Fin L1 → Fin d1, φ1 s1 ≠ 0 := by
      by_contra h; push Not at h; exact hφ1 (funext h)
    have hex2 : ∃ s2 : Fin L2 → Fin d2, φ2 s2 ≠ 0 := by
      by_contra h; push Not at h; exact hφ2 (funext h)
    rcases hex1 with ⟨s1, hs1⟩
    rcases hex2 with ⟨s2, hs2⟩
    let ψ : QState (d1 + d2) (Fin (L1 + L2)) := fun s =>
      if h : (∀ j : Fin L1, (s ⟨j.val, by omega⟩).val < d1) ∧
             (∀ j : Fin L2, ¬ (s ⟨L1 + j.val, by omega⟩).val < d1) then
        φ1 (fun j => ⟨(s ⟨j.val, by omega⟩).val, h.1 j⟩) *
        φ2 (fun j => ⟨(s ⟨L1 + j.val, by omega⟩).val - d1, by
          have hlt := (s ⟨L1 + j.val, by omega⟩).isLt
          have hge := h.2 j; omega⟩)
      else 0
    have hψ : ψ ≠ 0 := by
      let s0 : Fin (L1 + L2) → Fin (d1 + d2) := fun k =>
        if hk : k.val < L1 then ⟨(s1 ⟨k.val, hk⟩).val, by omega⟩
        else ⟨d1 + (s2 ⟨k.val - L1, by omega⟩).val, by omega⟩
      intro h0
      have hval := congr_fun h0 s0
      have hcond : (∀ j : Fin L1, (s0 ⟨j.val, by omega⟩).val < d1) ∧
          (∀ j : Fin L2, ¬ (s0 ⟨L1 + j.val, by omega⟩).val < d1) := by
        constructor
        · intro j; simp [s0, j.isLt]
        · intro j; have : ¬ (L1 + j.val < L1) := by omega
          simp [s0, this]
      simp only [ψ, Pi.zero_apply] at hval
      split_ifs at hval
      have e1 : (fun j : Fin L1 => (⟨(s0 ⟨j.val, by omega⟩).val, hcond.1 j⟩ : Fin d1)) = s1 := by
        funext j; apply Fin.ext; simp [s0, j.isLt]
      have e2 : (fun j : Fin L2 => (⟨(s0 ⟨L1 + j.val, by omega⟩).val - d1, by
          have hlt := (s0 ⟨L1 + j.val, by omega⟩).isLt
          have hge := hcond.2 j; omega⟩ : Fin d2)) = s2 := by
        funext j; apply Fin.ext; have : ¬ (L1 + j.val < L1) := by omega
        simp [s0, this]
      rw [e1, e2] at hval
      exact mul_ne_zero hs1 hs2 hval
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (blockChainOpQ h1 h2) hne]
    intro t
    rw [mem_opKerQ_blockChainOpQ_iff]
    by_cases hleft : i.val + 1 < L1
    · -- Bond `(i, i + 1)` lies entirely inside Block 1 (`< L1`).
      refine ⟨?_, ?_, ?_⟩
      · -- Sector `(1, 1)` matches a scalar multiple of `sliceQ φ1`.
        by_cases hbg : (∀ j : Fin L1, j.val ≠ i.val → j.val ≠ i.val + 1 →
            (t ⟨j.val, by omega⟩).val < d1) ∧
            (∀ j : Fin L2, ¬ (t ⟨L1 + j.val, by omega⟩).val < d1)
        · let t1 : Fin L1 → Fin d1 := fun j =>
            if hj : (t ⟨j.val, by omega⟩).val < d1 then ⟨(t ⟨j.val, by omega⟩).val, hj⟩ else ⟨0, by
              have := (s1 ⟨0, by omega⟩).isLt; omega⟩
          let t2 : Fin L2 → Fin d2 := fun j =>
            ⟨(t ⟨L1 + j.val, by omega⟩).val - d1, by
              have hlt := (t ⟨L1 + j.val, by omega⟩).isLt
              have hge := hbg.2 j; omega⟩
          let i1 : Fin L1 := ⟨i.val, by omega⟩
          let i1' : Fin L1 := ⟨i.val + 1, hleft⟩
          have hne1 : i1 ≠ i1' := by intro h; have := congr_arg Fin.val h; simp [i1, i1'] at this
          have hsat := ((applyTwoSiteQ_eq_zero_iff h1 hne1 φ1).mp (hsat1 i1 hleft)) t1
          have heq : (fun a : Fin d1 × Fin d1 =>
              sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) =
              φ2 t2 • sliceQ φ1 i1 i1' t1 := by
            ext ⟨a, b⟩
            simp only [sliceQ, ψ, Pi.smul_apply, smul_eq_mul]
            have hcond : (∀ j : Fin L1,
                (setTwoQ t i ⟨i.val + 1, hi⟩ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
                  ⟨j.val, by omega⟩).val < d1) ∧
                (∀ j : Fin L2, ¬ (setTwoQ t i ⟨i.val + 1, hi⟩ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
                  ⟨L1 + j.val, by omega⟩).val < d1) := by
              constructor
              · intro j
                by_cases hj1 : j.val = i.val
                · have : (⟨j.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext hj1
                  rw [this, setTwoQ_first]; exact a.isLt
                · by_cases hj2 : j.val = i.val + 1
                  · have : (⟨j.val, by omega⟩ : Fin (L1 + L2)) = ⟨i.val + 1, hi⟩ := Fin.ext hj2
                    rw [this, setTwoQ_second _ hne]; exact b.isLt
                  · have hn1 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ i :=
                      fun h => hj1 (congr_arg Fin.val h)
                    have hn2 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ :=
                      fun h => hj2 (congr_arg Fin.val h)
                    simp only [setTwoQ, hn1, hn2, ↓reduceIte]
                    exact hbg.1 j hj1 hj2
              · intro j
                have hn1 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                  intro h; have := congr_arg Fin.val h; simp at this; omega
                have hn2 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                  intro h; have := congr_arg Fin.val h; simp at this; omega
                simp only [setTwoQ, hn1, hn2, ↓reduceIte]
                exact hbg.2 j
            split_ifs with hcond'
            · rw [mul_comm]
              congr 1
              · congr 1; funext j
                have hn1 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                  intro h; have := congr_arg Fin.val h; simp at this; omega
                have hn2 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                  intro h; have := congr_arg Fin.val h; simp at this; omega
                apply Fin.ext; simp [t2, setTwoQ, hn1, hn2]
              · congr 1; funext j
                apply Fin.ext
                simp only [setTwoQ]
                by_cases hj1 : j = i1
                · subst hj1
                  have he : (⟨i1.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext rfl
                  simp [he]
                · have he1 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ i :=
                    fun h => hj1 (Fin.ext (by simpa [i1] using congr_arg Fin.val h))
                  by_cases hj2 : j = i1'
                  · subst hj2
                    have he : (⟨i1'.val, by omega⟩ : Fin (L1 + L2)) = ⟨i.val + 1, hi⟩ := Fin.ext rfl
                    simp [hj1, hne.symm, he]
                  · have he2 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ :=
                      fun h => hj2 (Fin.ext (by simpa [i1'] using congr_arg Fin.val h))
                    have hlt : (t ⟨j.val, by omega⟩).val < d1 :=
                      hbg.1 j (fun h => hj1 (Fin.ext h)) (fun h => hj2 (Fin.ext h))
                    simp [hj1, hj2, he1, he2, t1, hlt]
            · exact absurd hcond hcond'
          rw [heq]
          exact (opKerQ h1).smul_mem _ hsat
        · -- Background violates sector condition, so slice is identically `0`.
          have hz : (fun a : Fin d1 × Fin d1 =>
              sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) = 0 := by
            ext ⟨a, b⟩
            simp only [sliceQ, ψ, Pi.zero_apply]
            split_ifs with hcond
            · exfalso; apply hbg
              refine ⟨fun j hj1 hj2 => ?_, fun j => ?_⟩
              · have hn1 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ i :=
                  fun h => hj1 (congr_arg Fin.val h)
                have hn2 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ :=
                  fun h => hj2 (congr_arg Fin.val h)
                have := hcond.1 j; simpa [setTwoQ, hn1, hn2] using this
              · have hn1 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                  intro h; have := congr_arg Fin.val h; simp at this; omega
                have hn2 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                  intro h; have := congr_arg Fin.val h; simp at this; omega
                have := hcond.2 j; simpa [setTwoQ, hn1, hn2] using this
            · rfl
          rw [hz]; exact (opKerQ h1).zero_mem
      · -- Sector `(2, 2)` is identically `0` because site `i < L1` requires `< d1`.
        have hz : (fun b : Fin d2 × Fin d2 =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) = 0 := by
          ext ⟨a, b⟩
          simp only [sliceQ, ψ, Pi.zero_apply]
          split_ifs with hcond
          · exfalso
            have := hcond.1 ⟨i.val, by omega⟩
            have he : (⟨i.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext rfl
            rw [he, setTwoQ_first] at this; dsimp at this; omega
          · rfl
        rw [hz]; exact (opKerQ h2).zero_mem
      · -- Sector `(2, 1)` is `0` because site `i < L1` requires `< d1`.
        intro a b ha _
        simp only [sliceQ, ψ]
        split_ifs with hcond
        · exfalso
          have := hcond.1 ⟨i.val, by omega⟩
          have he : (⟨i.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext rfl
          rw [he, setTwoQ_first] at this; exact ha this
        · rfl
    · by_cases hmid : i.val + 1 = L1
      · -- Boundary bond `(L1 - 1, L1)`: `ψ` only supports `(Block 1, Block 2)`.
        refine ⟨?_, ?_, ?_⟩
        · have hz : (fun a : Fin d1 × Fin d1 =>
              sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) = 0 := by
            ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
            split_ifs with hcond
            · exfalso
              have := hcond.2 ⟨0, by omega⟩
              have he : (⟨L1 + 0, by omega⟩ : Fin (L1 + L2)) = ⟨i.val + 1, hi⟩ :=
                Fin.ext (by dsimp; omega)
              rw [he, setTwoQ_second _ hne] at this; exact this b.isLt
            · rfl
          rw [hz]; exact (opKerQ h1).zero_mem
        · have hz : (fun b : Fin d2 × Fin d2 =>
              sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) = 0 := by
            ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
            split_ifs with hcond
            · exfalso
              have := hcond.1 ⟨i.val, by omega⟩
              have he : (⟨i.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext rfl
              rw [he, setTwoQ_first] at this; dsimp at this; omega
            · rfl
          rw [hz]; exact (opKerQ h2).zero_mem
        · intro a b ha _
          simp only [sliceQ, ψ]
          split_ifs with hcond
          · exfalso
            have := hcond.1 ⟨i.val, by omega⟩
            have he : (⟨i.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext rfl
            rw [he, setTwoQ_first] at this; exact ha this
          · rfl
      · -- Bond `(i, i + 1)` lies entirely inside Block 2 (`L1 ≤ i`).
        have hge : L1 ≤ i.val := by omega
        refine ⟨?_, ?_, ?_⟩
        · have hz : (fun a : Fin d1 × Fin d1 =>
              sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) = 0 := by
            ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
            split_ifs with hcond
            · exfalso
              have := hcond.2 ⟨i.val - L1, by omega⟩
              have he : (⟨L1 + (i.val - L1), by omega⟩ : Fin (L1 + L2)) = i :=
                Fin.ext (by dsimp; omega)
              rw [he, setTwoQ_first] at this; exact this a.isLt
            · rfl
          rw [hz]; exact (opKerQ h1).zero_mem
        · by_cases hbg : (∀ j : Fin L1, (t ⟨j.val, by omega⟩).val < d1) ∧
              (∀ j : Fin L2, L1 + j.val ≠ i.val → L1 + j.val ≠ i.val + 1 →
                ¬ (t ⟨L1 + j.val, by omega⟩).val < d1)
          · let t1 : Fin L1 → Fin d1 := fun j => ⟨(t ⟨j.val, by omega⟩).val, hbg.1 j⟩
            let t2 : Fin L2 → Fin d2 := fun j =>
              if hj : ¬ (t ⟨L1 + j.val, by omega⟩).val < d1 then
                ⟨(t ⟨L1 + j.val, by omega⟩).val - d1, by
                  have := (t ⟨L1 + j.val, by omega⟩).isLt; omega⟩
              else ⟨0, by have := (s2 ⟨0, by omega⟩).isLt; omega⟩
            let i2 : Fin L2 := ⟨i.val - L1, by omega⟩
            let i2' : Fin L2 := ⟨i.val - L1 + 1, by omega⟩
            have hne2 : i2 ≠ i2' := by intro h; have := congr_arg Fin.val h; simp [i2, i2'] at this
            have hsat := ((applyTwoSiteQ_eq_zero_iff h2 hne2 φ2).mp (hsat2 i2 (by dsimp [i2]; omega))) t2
            have heq : (fun b : Fin d2 × Fin d2 =>
                sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) =
                φ1 t1 • sliceQ φ2 i2 i2' t2 := by
              ext ⟨a, b⟩
              simp only [sliceQ, ψ, Pi.smul_apply, smul_eq_mul]
              have hcond : (∀ j : Fin L1,
                  (setTwoQ t i ⟨i.val + 1, hi⟩ ⟨d1 + a.val, by omega⟩ ⟨d1 + b.val, by omega⟩
                    ⟨j.val, by omega⟩).val < d1) ∧
                  (∀ j : Fin L2, ¬ (setTwoQ t i ⟨i.val + 1, hi⟩
                    ⟨d1 + a.val, by omega⟩ ⟨d1 + b.val, by omega⟩
                    ⟨L1 + j.val, by omega⟩).val < d1) := by
                constructor
                · intro j
                  have hn1 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  have hn2 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  simp only [setTwoQ, hn1, hn2, ↓reduceIte]
                  exact hbg.1 j
                · intro j
                  by_cases hj1 : L1 + j.val = i.val
                  · have : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) = i := Fin.ext hj1
                    rw [this, setTwoQ_first]; dsimp; omega
                  · by_cases hj2 : L1 + j.val = i.val + 1
                    · have : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) = ⟨i.val + 1, hi⟩ := Fin.ext hj2
                      rw [this, setTwoQ_second _ hne]; dsimp; omega
                    · have hn1 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ i :=
                        fun h => hj1 (congr_arg Fin.val h)
                      have hn2 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ :=
                        fun h => hj2 (congr_arg Fin.val h)
                      simp only [setTwoQ, hn1, hn2, ↓reduceIte]
                      exact hbg.2 j hj1 hj2
              split_ifs with hcond'
              · congr 1
                · congr 1; funext j
                  have hn1 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  have hn2 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  apply Fin.ext; simp [t1, setTwoQ, hn1, hn2]
                · congr 1; funext j
                  apply Fin.ext
                  simp only [setTwoQ]
                  by_cases hj1 : j = i2
                  · subst hj1
                    have he : (⟨L1 + i2.val, by omega⟩ : Fin (L1 + L2)) = i :=
                      Fin.ext (by dsimp [i2]; omega)
                    simp [he]
                  · have he1 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                      intro h; apply hj1; apply Fin.ext
                      have := congr_arg Fin.val h; dsimp [i2] at this ⊢; omega
                    by_cases hj2 : j = i2'
                    · subst hj2
                      have he : (⟨L1 + i2'.val, by omega⟩ : Fin (L1 + L2)) = ⟨i.val + 1, hi⟩ :=
                        Fin.ext (by dsimp [i2']; omega)
                      simp [hj1, hne.symm, he]
                    · have he2 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                        intro h; apply hj2; apply Fin.ext
                        have := congr_arg Fin.val h; dsimp [i2'] at this ⊢; omega
                      have hge' : ¬ (t ⟨L1 + j.val, by omega⟩).val < d1 :=
                        hbg.2 j (fun h => he1 (Fin.ext h)) (fun h => he2 (Fin.ext h))
                      have hge'' : d1 ≤ (t ⟨L1 + j.val, by omega⟩).val := by omega
                      simp [hj1, hj2, he1, he2, t2, hge'']
              · exact absurd hcond hcond'
            rw [heq]
            exact (opKerQ h2).smul_mem _ hsat
          · have hz : (fun b : Fin d2 × Fin d2 =>
                sliceQ ψ i ⟨i.val + 1, hi⟩ t (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) = 0 := by
              ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
              split_ifs with hcond
              · exfalso; apply hbg
                refine ⟨fun j => ?_, fun j hj1 hj2 => ?_⟩
                · have hn1 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ i := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  have hn2 : (⟨j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ := by
                    intro h; have := congr_arg Fin.val h; simp at this; omega
                  have := hcond.1 j; simpa [setTwoQ, hn1, hn2] using this
                · have hn1 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ i :=
                    fun h => hj1 (congr_arg Fin.val h)
                  have hn2 : (⟨L1 + j.val, by omega⟩ : Fin (L1 + L2)) ≠ ⟨i.val + 1, hi⟩ :=
                    fun h => hj2 (congr_arg Fin.val h)
                  have := hcond.2 j; simpa [setTwoQ, hn1, hn2] using this
              · rfl
            rw [hz]; exact (opKerQ h2).zero_mem
        · intro a b _ hb
          simp only [sliceQ, ψ]
          split_ifs with hcond
          · exfalso
            have := hcond.2 ⟨i.val + 1 - L1, by omega⟩
            have he : (⟨L1 + (i.val + 1 - L1), by omega⟩ : Fin (L1 + L2)) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (by dsimp; omega)
            rw [he, setTwoQ_second _ hne] at this; exact this hb
          · rfl
  · -- Part B: Frustrated at `L1 + L2 + 1`.
    rintro ⟨ψ, hψ, hsat⟩
    apply hψ
    ext s
    -- Check if `s` has any forbidden `2 → 1` step.
    by_cases hbad : ∃ (i : Fin (L1 + L2 + 1)) (hi : i.val + 1 < L1 + L2 + 1),
        ¬ (s i).val < d1 ∧ (s ⟨i.val + 1, hi⟩).val < d1
    · rcases hbad with ⟨i, hi, hge, hlt⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
      have hker := ((applyTwoSiteQ_eq_zero_iff (blockChainOpQ h1 h2) hne ψ).mp (hsat i hi)) s
      rw [mem_opKerQ_blockChainOpQ_iff] at hker
      have h0 := hker.2.2 (s i) (s ⟨i.val + 1, hi⟩) hge hlt
      simpa [sliceQ, setTwoQ_self] using h0
    · push Not at hbad
      -- No `2 → 1` step: once `s` enters Block 2 (`≥ d1`), it stays in Block 2 forever.
      have hmono : ∀ (i j : Fin (L1 + L2 + 1)), i.val ≤ j.val →
          d1 ≤ (s i).val → d1 ≤ (s j).val := by
        intro i j hij hi2
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
        induction k generalizing j with
        | zero =>
          have : j = i := Fin.ext (by omega)
          rwa [this]
        | succ k ih =>
          have hltj : j.val < L1 + L2 + 1 := j.isLt
          have hprev : d1 ≤ (s ⟨i.val + k, by omega⟩).val :=
            ih ⟨i.val + k, by omega⟩ (by dsimp; omega) rfl
          have hstep := hbad ⟨i.val + k, by omega⟩ (by dsimp; omega) hprev
          have heq : (⟨i.val + k + 1, by omega⟩ : Fin (L1 + L2 + 1)) = j := Fin.ext (by dsimp; omega)
          rwa [heq] at hstep
      -- Inspect site `L1` (`⟨L1, by omega⟩`): either in Block 1 (`< d1`) or Block 2 (`≥ d1`).
      by_cases hmid : (s ⟨L1, by omega⟩).val < d1
      · -- All sites `0, ..., L1` are in Block 1 (`< d1`) -> restricts to a state in `G_{L1+1}(h1)`.
        have hall1 : ∀ j : Fin (L1 + 1), (s ⟨j.val, by omega⟩).val < d1 := by
          intro j
          by_contra hge
          have := hmono ⟨j.val, by omega⟩ ⟨L1, by omega⟩ (by dsimp; omega) (by omega)
          omega
        let φ : QState d1 (Fin (L1 + 1)) := fun t =>
          ψ (fun k => if hk : k.val < L1 + 1 then ⟨(t ⟨k.val, hk⟩).val, by omega⟩ else s k)
        have hφ_sat : ∀ (i : Fin (L1 + 1)) (hi : i.val + 1 < L1 + 1),
            applyTwoSiteQ h1 i ⟨i.val + 1, hi⟩ φ = 0 := by
          intro i hi
          have hne1 : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
          let i' : Fin (L1 + L2 + 1) := ⟨i.val, by omega⟩
          let i1' : Fin (L1 + L2 + 1) := ⟨i.val + 1, by omega⟩
          have hne' : i' ≠ i1' := by intro h; have := congr_arg Fin.val h; simp [i', i1'] at this
          rw [applyTwoSiteQ_eq_zero_iff h1 hne1]
          intro t
          let T : Fin (L1 + L2 + 1) → Fin (d1 + d2) := fun k =>
            if hk : k.val < L1 + 1 then ⟨(t ⟨k.val, hk⟩).val, by omega⟩ else s k
          have hker := ((applyTwoSiteQ_eq_zero_iff (blockChainOpQ h1 h2) hne' ψ).mp
            (hsat i' (by dsimp [i']; omega))) T
          rw [mem_opKerQ_blockChainOpQ_iff] at hker
          have hslice : sliceQ φ i ⟨i.val + 1, hi⟩ t =
              (fun a : Fin d1 × Fin d1 =>
                sliceQ ψ i' i1' T (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩)) := by
            funext ⟨a, b⟩
            simp only [sliceQ, φ]
            congr 1; funext k
            apply Fin.ext
            by_cases hk : k.val < L1 + 1
            · simp only [hk, ↓reduceDIte, setTwoQ]
              by_cases hki : (⟨k.val, hk⟩ : Fin (L1 + 1)) = i
              · have hki' : k = i' := Fin.ext (by simpa [i'] using congr_arg Fin.val hki)
                simp only [hki, ↓reduceIte]
                simp [hki']
              · have hki' : k ≠ i' := fun h => hki (Fin.ext (by simpa [i'] using congr_arg Fin.val h))
                by_cases hki1 : (⟨k.val, hk⟩ : Fin (L1 + 1)) = ⟨i.val + 1, hi⟩
                · have hki1' : k = i1' := Fin.ext (by simpa [i1'] using congr_arg Fin.val hki1)
                  simp only [hki1, ↓reduceIte]
                  simp [hki1', hne1.symm, hne'.symm]
                · have hki1' : k ≠ i1' :=
                    fun h => hki1 (Fin.ext (by simpa [i1'] using congr_arg Fin.val h))
                  simp only [hki, hki1, hki', hki1', ↓reduceIte, T, hk, ↓reduceDIte]
            · have hki' : k ≠ i' := by intro h; have := congr_arg Fin.val h; simp [i'] at this; omega
              have hki1' : k ≠ i1' := by intro h; have := congr_arg Fin.val h; simp [i1'] at this; omega
              simp only [hk, ↓reduceDIte, setTwoQ, hki', hki1', ↓reduceIte, T]
          rw [hslice]
          exact hker.1
        have hφ0 : φ = 0 := by
          by_contra hne0; exact hfr1 ⟨φ, hne0, hφ_sat⟩
        have hval := congr_fun hφ0 (fun j : Fin (L1 + 1) => ⟨(s ⟨j.val, by omega⟩).val, hall1 j⟩)
        have heq : (fun k : Fin (L1 + L2 + 1) =>
            if hk : k.val < L1 + 1 then (⟨(s ⟨k.val, by omega⟩).val, by omega⟩ : Fin (d1 + d2))
            else s k) = s := by
          funext k; split_ifs; exact Fin.ext rfl; rfl
        simpa [φ, heq] using hval
      · -- All sites `L1, ..., L1 + L2` are in Block 2 (`≥ d1`) -> restricts to a state in `G_{L2+1}(h2)`.
        have hall2 : ∀ j : Fin (L2 + 1), d1 ≤ (s ⟨L1 + j.val, by omega⟩).val := fun j =>
          hmono ⟨L1, by omega⟩ ⟨L1 + j.val, by omega⟩ (by dsimp; omega) (by omega)
        let φ : QState d2 (Fin (L2 + 1)) := fun t =>
          ψ (fun k => if hk : k.val < L1 then s k
            else ⟨d1 + (t ⟨k.val - L1, by omega⟩).val, by omega⟩)
        have hφ_sat : ∀ (i : Fin (L2 + 1)) (hi : i.val + 1 < L2 + 1),
            applyTwoSiteQ h2 i ⟨i.val + 1, hi⟩ φ = 0 := by
          intro i hi
          have hne2 : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
          let i' : Fin (L1 + L2 + 1) := ⟨L1 + i.val, by omega⟩
          let i1' : Fin (L1 + L2 + 1) := ⟨L1 + i.val + 1, by omega⟩
          have hne' : i' ≠ i1' := by intro h; have := congr_arg Fin.val h; simp [i', i1'] at this
          rw [applyTwoSiteQ_eq_zero_iff h2 hne2]
          intro t
          let T : Fin (L1 + L2 + 1) → Fin (d1 + d2) := fun k =>
            if hk : k.val < L1 then s k else ⟨d1 + (t ⟨k.val - L1, by omega⟩).val, by omega⟩
          have hker := ((applyTwoSiteQ_eq_zero_iff (blockChainOpQ h1 h2) hne' ψ).mp
            (hsat i' (by dsimp [i']; omega))) T
          rw [mem_opKerQ_blockChainOpQ_iff] at hker
          have hslice : sliceQ φ i ⟨i.val + 1, hi⟩ t =
              (fun b : Fin d2 × Fin d2 =>
                sliceQ ψ i' i1' T (⟨d1 + b.1.val, by omega⟩, ⟨d1 + b.2.val, by omega⟩)) := by
            funext ⟨a, b⟩
            simp only [sliceQ, φ]
            congr 1; funext k
            apply Fin.ext
            by_cases hk : k.val < L1
            · have hki' : k ≠ i' := by intro h; have := congr_arg Fin.val h; simp [i'] at this; omega
              have hki1' : k ≠ i1' := by intro h; have := congr_arg Fin.val h; simp [i1'] at this; omega
              simp only [hk, ↓reduceDIte, setTwoQ, hki', hki1', ↓reduceIte, T]
            · simp only [hk, ↓reduceDIte, setTwoQ]
              by_cases hki : (⟨k.val - L1, by omega⟩ : Fin (L2 + 1)) = i
              · have hki' : k = i' := Fin.ext (by
                  have := congr_arg Fin.val hki; dsimp [i'] at this ⊢; omega)
                simp only [hki, ↓reduceIte]
                simp [hki']
              · have hki' : k ≠ i' := by
                  intro h; apply hki; apply Fin.ext
                  have := congr_arg Fin.val h; dsimp [i'] at this ⊢; omega
                by_cases hki1 : (⟨k.val - L1, by omega⟩ : Fin (L2 + 1)) = ⟨i.val + 1, hi⟩
                · have hki1' : k = i1' := Fin.ext (by
                    have := congr_arg Fin.val hki1; dsimp [i1'] at this ⊢; omega)
                  simp only [hki1, ↓reduceIte]
                  simp [hki1', hne2.symm, hne'.symm]
                · have hki1' : k ≠ i1' := by
                    intro h; apply hki1; apply Fin.ext
                    have := congr_arg Fin.val h; dsimp [i1'] at this ⊢; omega
                  simp only [hki, hki1, hki', hki1', ↓reduceIte, T, hk, ↓reduceDIte]
          rw [hslice]
          exact hker.2.1
        have hφ0 : φ = 0 := by
          by_contra hne0; exact hfr2 ⟨φ, hne0, hφ_sat⟩
        have hval := congr_fun hφ0 (fun j : Fin (L2 + 1) =>
          ⟨(s ⟨L1 + j.val, by omega⟩).val - d1, by
            have hlt := (s ⟨L1 + j.val, by omega⟩).isLt
            have hge := hall2 j; omega⟩)
        have heq : (fun k : Fin (L1 + L2 + 1) =>
            if hk : k.val < L1 then s k
            else (⟨d1 + ((s ⟨L1 + (k.val - L1), by omega⟩).val - d1), by omega⟩ : Fin (d1 + d2))) = s := by
          funext k
          by_cases hk : k.val < L1
          · simp [hk]
          · simp only [hk, ↓reduceDIte]
            have hk' : (⟨L1 + (k.val - L1), by omega⟩ : Fin (L1 + L2 + 1)) = k :=
              Fin.ext (by dsimp; omega)
            have hge := hall2 ⟨k.val - L1, by omega⟩
            apply Fin.ext
            dsimp only
            rw [hk'] at hge ⊢
            omega
        simpa [φ, heq] using hval

/-- Trivial `d = 1` padding witness: `1 : TwoQuditOp 1` is PSD, FF at `L = 1`, frustrated at `L = 2`. -/
lemma padOne_witness :
    (1 : TwoQuditOp 1).PosSemidef ∧ IsFF1DOpenQ (1 : TwoQuditOp 1) 1 ∧
      ¬ IsFF1DOpenQ (1 : TwoQuditOp 1) 2 := by
  refine ⟨Matrix.PosSemidef.one, ?_, ?_⟩
  · refine ⟨fun _ => 1, fun h0 => by simpa using congr_fun h0 (fun _ => 0), fun i hi => by omega⟩
  · rintro ⟨ψ, hψ, hsat⟩
    apply hψ; ext s
    have h0 := hsat 0 (by omega)
    have hne : (0 : Fin 2) ≠ ⟨1, by omega⟩ := by decide
    have hker := ((applyTwoSiteQ_eq_zero_iff (1 : TwoQuditOp 1) hne ψ).mp h0) s
    change (1 : TwoQuditOp 1) *ᵥ sliceQ ψ 0 ⟨1, by omega⟩ s = 0 at hker
    rw [Matrix.one_mulVec] at hker
    have := congr_fun hker (s 0, s 1)
    simpa [sliceQ, setTwoQ_self] using this

/-! ### Part 4: Exact `k`-Local to `2`-Local Coarse-Graining Reduction (Open & Periodic) -/

/-- A translation-invariant `k`-local operator on `k` consecutive `d`-dimensional qudits. -/
abbrev KLocalOp (d k : ℕ) := Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ

/-- Replace the contiguous window `[i, i + k - 1]` in an open chain configuration `t`. -/
def setWindowOpen {d k L : ℕ} (t : Fin L → Fin d) (i : Fin L) (_hi : i.val + k ≤ L)
    (u : Fin k → Fin d) : Fin L → Fin d :=
  fun x => if h : i.val ≤ x.val ∧ x.val < i.val + k then u ⟨x.val - i.val, by omega⟩ else t x

/-- Open-chain `k`-site slice of `ψ` at starting site `i` conditioned on background `t`. -/
def sliceWindowOpen {d k L : ℕ} (ψ : QState d (Fin L)) (i : Fin L) (hi : i.val + k ≤ L)
    (t : Fin L → Fin d) : (Fin k → Fin d) → ℂ :=
  fun u => ψ (setWindowOpen t i hi u)

/-- A `k`-local interaction `H` is frustration-free on a 1D open chain of length `L`. -/
def IsFF1DOpenKLocal {d k : ℕ} (H : KLocalOp d k) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (hi : i.val + k ≤ L) (t : Fin L → Fin d),
      H *ᵥ sliceWindowOpen ψ i hi t = 0

/-- Replace the cyclic window `i, i + 1, ..., i + k - 1 (mod L)` in a ring configuration `t`. -/
def setWindowPer {d k L : ℕ} (t : Fin L → Fin d) (i : Fin L) (u : Fin k → Fin d) :
    Fin L → Fin d :=
  fun x =>
    if h : (x.val + L - i.val) % L < k then u ⟨(x.val + L - i.val) % L, h⟩ else t x

/-- Periodic-ring `k`-site slice of `ψ` at starting site `i` conditioned on background `t`. -/
def sliceWindowPer {d k L : ℕ} (ψ : QState d (Fin L)) (i : Fin L) (t : Fin L → Fin d) :
    (Fin k → Fin d) → ℂ :=
  fun u => ψ (setWindowPer t i u)

/-- A `k`-local interaction `H` is frustration-free on a 1D periodic ring of length `L`. -/
def IsFF1DPeriodicKLocal {d k : ℕ} (H : KLocalOp d k) (L : ℕ) : Prop :=
  ∃ ψ : QState d (Fin L), ψ ≠ 0 ∧
    ∀ (i : Fin L) (t : Fin L → Fin d),
      H *ᵥ sliceWindowPer ψ i t = 0

/-- Canonical encoding `(Fin m → Fin d) ≃ Fin (d ^ m)`. -/
noncomputable def blockEquiv (d m : ℕ) : (Fin m → Fin d) ≃ Fin (d ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Concatenate two length-`m` blocks into a length-`2m` tuple. -/
def catBlock {d m : ℕ} (a b : Fin m → Fin d) : Fin (2 * m) → Fin d :=
  fun j => if h : j.val < m then a ⟨j.val, h⟩ else b ⟨j.val - m, by omega⟩

/-- Split a length-`2m` tuple into its left and right length-`m` blocks. -/
noncomputable def splitBlock {d m : ℕ} (x : Fin (2 * m) → Fin d) :
    Fin (d ^ m) × Fin (d ^ m) :=
  (blockEquiv d m (fun j => x ⟨j.val, by omega⟩),
   blockEquiv d m (fun j => x ⟨m + j.val, by omega⟩))

/-- Background type for the `m - 1` spectator sites outside window `[r, r + m]` in `Fin (2 * m)`. -/
abbrev WindowBg (d m : ℕ) (r : Fin m) :=
  { j : Fin (2 * m) // ¬ (r.val ≤ j.val ∧ j.val < r.val + (m + 1)) } → Fin d

/-- Embed window `u : Fin (m + 1) → Fin d` at offset `r` with spectator background `bg`. -/
noncomputable def embedWindow2 {d m : ℕ} (r : Fin m) (bg : WindowBg d m r)
    (u : Fin (m + 1) → Fin d) : Fin (d ^ m) × Fin (d ^ m) :=
  splitBlock fun j : Fin (2 * m) =>
    if h : r.val ≤ j.val ∧ j.val < r.val + (m + 1) then
      u ⟨j.val - r.val, by omega⟩
    else
      bg ⟨j, h⟩

/-- Partial isometry embedding `Fin (m + 1) → Fin d` at offset `r` and background `bg`. -/
noncomputable def shiftIso {d m : ℕ} (r : Fin m) (bg : WindowBg d m r) :
    Matrix (Fin (d ^ m) × Fin (d ^ m)) (Fin (m + 1) → Fin d) ℂ :=
  Matrix.of fun p u => by classical exact if p = embedWindow2 r bg u then 1 else 0

/-- Coarse-grained `2`-local operator on `ℂ^(d^m)` representing an `(m + 1)`-local interaction `H`. -/
noncomputable def coarseBlockOp {d m : ℕ} (H : KLocalOp d (m + 1)) : TwoQuditOp (d ^ m) :=
  ∑ r : Fin m, ∑ bg : WindowBg d m r, shiftIso r bg * H * (shiftIso r bg)ᴴ

lemma posSemidef_coarseBlockOp {d m : ℕ} {H : KLocalOp d (m + 1)} (hH : H.PosSemidef) :
    (coarseBlockOp H).PosSemidef := by
  classical
  have hinner : ∀ (r : Fin m) (s : Finset (WindowBg d m r)),
      (∑ bg ∈ s, shiftIso r bg * H * (shiftIso r bg)ᴴ).PosSemidef := by
    intro r s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp (d ^ m)).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hH.mul_mul_conjTranspose_same (shiftIso r a)).add ih
  have houter : ∀ (s : Finset (Fin m)),
      (∑ r ∈ s, ∑ bg : WindowBg d m r, shiftIso r bg * H * (shiftIso r bg)ᴴ).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp (d ^ m)).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hinner a Finset.univ).add ih
  exact houter Finset.univ

lemma embedWindow2_injective {d m : ℕ} (r : Fin m) (bg : WindowBg d m r) :
    Function.Injective (embedWindow2 r bg) := by
  intro u₁ u₂ heq
  have hleft : (fun j : Fin m =>
      (if h : r.val ≤ j.val ∧ j.val < r.val + (m + 1) then u₁ ⟨j.val - r.val, by omega⟩
        else bg ⟨⟨j.val, by omega⟩, h⟩)) =
      (fun j : Fin m =>
      (if h : r.val ≤ j.val ∧ j.val < r.val + (m + 1) then u₂ ⟨j.val - r.val, by omega⟩
        else bg ⟨⟨j.val, by omega⟩, h⟩)) :=
    (blockEquiv d m).injective (congr_arg Prod.fst heq)
  have hright : (fun j : Fin m =>
      (if h : r.val ≤ m + j.val ∧ m + j.val < r.val + (m + 1) then u₁ ⟨m + j.val - r.val, by omega⟩
        else bg ⟨⟨m + j.val, by omega⟩, h⟩)) =
      (fun j : Fin m =>
      (if h : r.val ≤ m + j.val ∧ m + j.val < r.val + (m + 1) then u₂ ⟨m + j.val - r.val, by omega⟩
        else bg ⟨⟨m + j.val, by omega⟩, h⟩)) :=
    (blockEquiv d m).injective (congr_arg Prod.snd heq)
  funext k
  by_cases hk : r.val + k.val < m
  · have h1 := congr_fun hleft ⟨r.val + k.val, hk⟩
    have hc : r.val ≤ r.val + k.val ∧ r.val + k.val < r.val + (m + 1) := by omega
    dsimp only at h1
    simp only [hc, and_self, ↓reduceDIte] at h1
    have ek : (⟨r.val + k.val - r.val, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
    rwa [ek] at h1
  · have h1 := congr_fun hright ⟨r.val + k.val - m, by omega⟩
    have hc : r.val ≤ m + (r.val + k.val - m) ∧ m + (r.val + k.val - m) < r.val + (m + 1) := by omega
    dsimp only at h1
    simp only [hc, and_self, ↓reduceDIte] at h1
    have ek : (⟨m + (r.val + k.val - m) - r.val, by omega⟩ : Fin (m + 1)) = k :=
      Fin.ext (by dsimp; omega)
    rwa [ek] at h1

lemma mem_opKerQ_coarseBlockOp_iff {d m : ℕ} {H : KLocalOp d (m + 1)} (hH : H.PosSemidef)
    (v : TwoQudit (d ^ m)) :
    v ∈ opKerQ (coarseBlockOp H) ↔
      ∀ (r : Fin m) (bg : WindowBg d m r), H *ᵥ (fun u => v (embedWindow2 r bg u)) = 0 := by
  classical
  have hpsd := posSemidef_coarseBlockOp hH
  change coarseBlockOp H *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hterm : ∀ (r : Fin m) (bg : WindowBg d m r),
      star v ⬝ᵥ ((shiftIso r bg * H * (shiftIso r bg)ᴴ) *ᵥ v) =
        star (fun u => v (embedWindow2 r bg u)) ⬝ᵥ (H *ᵥ (fun u => v (embedWindow2 r bg u))) := by
    intro r bg
    have hPv : (shiftIso r bg)ᴴ *ᵥ v = fun u => v (embedWindow2 r bg u) := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, shiftIso, Matrix.of_apply]
      rw [Finset.sum_eq_single (embedWindow2 r bg u)]
      · simp
      · intro p _ hp; simp [hp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hmul : (shiftIso r bg * H * (shiftIso r bg)ᴴ) *ᵥ v =
        shiftIso r bg *ᵥ (H *ᵥ ((shiftIso r bg)ᴴ *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul, hPv]
    simp only [dotProduct, Matrix.mulVec, shiftIso, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (embedWindow2 r bg u)]
    · simp
    · intro p _ hp; simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hexp : star v ⬝ᵥ (coarseBlockOp H *ᵥ v) =
      ∑ r : Fin m, ∑ bg : WindowBg d m r,
        star (fun u => v (embedWindow2 r bg u)) ⬝ᵥ (H *ᵥ (fun u => v (embedWindow2 r bg u))) := by
    simp only [coarseBlockOp, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun bg _ => hterm r bg
  rw [hexp]
  have hnonneg : ∀ (r : Fin m) (bg : WindowBg d m r),
      0 ≤ (star (fun u => v (embedWindow2 r bg u)) ⬝ᵥ
        (H *ᵥ (fun u => v (embedWindow2 r bg u)))).re ∧
      (star (fun u => v (embedWindow2 r bg u)) ⬝ᵥ
        (H *ᵥ (fun u => v (embedWindow2 r bg u)))).im = 0 := by
    intro r bg
    have hnn := hH.dotProduct_mulVec_nonneg (fun u => v (embedWindow2 r bg u))
    rw [Complex.le_def] at hnn
    exact ⟨hnn.1, hnn.2.symm⟩
  constructor
  · intro hsum r bg
    have hre0 : ∑ r' : Fin m, ∑ bg' : WindowBg d m r',
        (star (fun u => v (embedWindow2 r' bg' u)) ⬝ᵥ
          (H *ᵥ (fun u => v (embedWindow2 r' bg' u)))).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ r' : Fin m, ∑ bg' : WindowBg d m r',
          star (fun u => v (embedWindow2 r' bg' u)) ⬝ᵥ
            (H *ᵥ (fun u => v (embedWindow2 r' bg' u)))).re =
          ∑ r' : Fin m, ∑ bg' : WindowBg d m r',
          (star (fun u => v (embedWindow2 r' bg' u)) ⬝ᵥ
            (H *ᵥ (fun u => v (embedWindow2 r' bg' u)))).re := by
        simp only [Complex.re_sum]
      rw [h2, Complex.zero_re] at h1
      exact h1
    have hr0 : ∑ bg' : WindowBg d m r,
        (star (fun u => v (embedWindow2 r bg' u)) ⬝ᵥ
          (H *ᵥ (fun u => v (embedWindow2 r bg' u)))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ =>
        Finset.sum_nonneg fun bg' _ => (hnonneg r' bg').1)).mp hre0 r (Finset.mem_univ r)
    have hbg0 : (star (fun u => v (embedWindow2 r bg u)) ⬝ᵥ
        (H *ᵥ (fun u => v (embedWindow2 r bg u)))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun bg' _ => (hnonneg r bg').1)).mp hr0 bg (Finset.mem_univ bg)
    have hzero : star (fun u => v (embedWindow2 r bg u)) ⬝ᵥ
        (H *ᵥ (fun u => v (embedWindow2 r bg u))) = 0 :=
      Complex.ext hbg0 (hnonneg r bg).2
    exact hH.dotProduct_mulVec_zero_iff.mp hzero
  · intro hall
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun bg _ => ?_
    rw [hall r bg, dotProduct_zero]

lemma div_lt_of_lt_mul_comm {a b c : ℕ} (h : a < c * b) : a / b < c :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Bijection between `N` coarse-grained blocks of `m` sites and `N * m` fine sites. -/
noncomputable def coarseConfigEquiv (d m N : ℕ) (hm : 1 ≤ m) :
    (Fin N → Fin (d ^ m)) ≃ (Fin (N * m) → Fin d) where
  toFun S k := (blockEquiv d m).symm (S ⟨k.val / m, div_lt_of_lt_mul_comm k.isLt⟩)
    ⟨k.val % m, Nat.mod_lt _ (by omega)⟩
  invFun s I := blockEquiv d m (fun j => s ⟨I.val * m + j.val, by
    have hI : I.val + 1 ≤ N := I.isLt
    nlinarith [j.isLt]⟩)
  left_inv S := by
    funext I
    apply (blockEquiv d m).symm.injective
    funext j
    simp only [Equiv.symm_apply_apply]
    have hdiv : (I.val * m + j.val) / m = I.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add]
    have hmod : (I.val * m + j.val) % m = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hI' : (⟨(I.val * m + j.val) / m, div_lt_of_lt_mul_comm (by
      nlinarith [I.isLt, j.isLt])⟩ : Fin N) = I := Fin.ext hdiv
    have hj' : (⟨(I.val * m + j.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext hmod
    rw [hI', hj']
  right_inv s := by
    funext k
    simp only [Equiv.symm_apply_apply]
    congr 1
    apply Fin.ext
    have := Nat.div_add_mod k.val m
    linarith

/-- **Exact `k`-Local to `2`-Local Open-Chain Blocking Equivalence**:
    For any `(m + 1)`-local PSD operator `H` on `ℂ^d` (`m ≥ 1`) and any `N`,
    `coarseBlockOp H` (a `2`-local PSD operator on `ℂ^(d^m)`) is 1D open FF at length `N`
    if and only if `H` is 1D open FF at length `N * m`. -/
theorem isFF1DOpenQ_coarseBlockOp_iff {d m N : ℕ} (hm : 1 ≤ m)
    {H : KLocalOp d (m + 1)} (hH : H.PosSemidef) :
    IsFF1DOpenQ (coarseBlockOp H) N ↔ IsFF1DOpenKLocal H (N * m) := by
  let eqv := coarseConfigEquiv d m N hm
  have hslice_eq : ∀ (ψ : QState d (Fin (N * m))) (I : Fin N) (hI : I.val + 1 < N)
      (r : Fin m) (T : Fin N → Fin (d ^ m)),
      let t := eqv T
      let bg : WindowBg d m r := fun j =>
        t ⟨I.val * m + j.val.val, by have := j.val.isLt; nlinarith⟩
      (fun u => sliceQ (fun S => ψ (eqv S)) I ⟨I.val + 1, hI⟩ T (embedWindow2 r bg u)) =
        sliceWindowOpen ψ ⟨I.val * m + r.val, by nlinarith [r.isLt]⟩
          (by dsimp; nlinarith [r.isLt]) t := by
    intro ψ I hI r T t bg
    funext u
    simp only [sliceQ, sliceWindowOpen]
    congr 1; funext k
    simp only [setWindowOpen, eqv, coarseConfigEquiv, Equiv.coe_fn_mk]
    have hdiv_lt : k.val / m < N := div_lt_of_lt_mul_comm k.isLt
    have hmod_lt : k.val % m < m := Nat.mod_lt _ (by omega)
    have hk_eq : k.val = (k.val / m) * m + k.val % m := by
      have := Nat.div_add_mod k.val m; linarith
    by_cases hI0 : k.val / m = I.val
    · have hEqI : (⟨k.val / m, hdiv_lt⟩ : Fin N) = I := Fin.ext hI0
      have hk' : k.val = I.val * m + k.val % m := by rw [← hI0]; exact hk_eq
      rw [hEqI, setTwoQ_first]
      simp only [embedWindow2, splitBlock, Equiv.symm_apply_apply]
      by_cases hwin : r.val ≤ k.val % m ∧ k.val % m < r.val + (m + 1)
      · have hwin' : I.val * m + r.val ≤ k.val ∧ k.val < I.val * m + r.val + (m + 1) := by omega
        simp only [hwin, hwin', and_self, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      · have hwin' : ¬ (I.val * m + r.val ≤ k.val ∧ k.val < I.val * m + r.val + (m + 1)) := by omega
        simp only [hwin, hwin', ↓reduceDIte]
        change t _ = t k
        congr 1; apply Fin.ext; exact hk'.symm
    · by_cases hI1 : k.val / m = I.val + 1
      · have hneI : I ≠ ⟨I.val + 1, hI⟩ := by intro h; have := congr_arg Fin.val h; simp at this
        have hEqI1 : (⟨k.val / m, hdiv_lt⟩ : Fin N) = ⟨I.val + 1, hI⟩ := Fin.ext hI1
        have hmul : (I.val + 1) * m = I.val * m + m := by ring
        have hk' : k.val = I.val * m + m + k.val % m := by rw [← hmul, ← hI1]; exact hk_eq
        rw [hEqI1, setTwoQ_second _ hneI]
        simp only [embedWindow2, splitBlock, Equiv.symm_apply_apply]
        by_cases hwin : r.val ≤ m + k.val % m ∧ m + k.val % m < r.val + (m + 1)
        · have hwin' : I.val * m + r.val ≤ k.val ∧ k.val < I.val * m + r.val + (m + 1) := by omega
          simp only [hwin, hwin', and_self, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        · have hwin' : ¬ (I.val * m + r.val ≤ k.val ∧ k.val < I.val * m + r.val + (m + 1)) := by omega
          simp only [hwin, hwin', ↓reduceDIte]
          change t _ = t k
          congr 1; apply Fin.ext; dsimp; omega
      · have hne0 : (⟨k.val / m, hdiv_lt⟩ : Fin N) ≠ I := fun h => hI0 (congr_arg Fin.val h)
        have hne1 : (⟨k.val / m, hdiv_lt⟩ : Fin N) ≠ ⟨I.val + 1, hI⟩ :=
          fun h => hI1 (congr_arg Fin.val h)
        have hwin' : ¬ (I.val * m + r.val ≤ k.val ∧ k.val < I.val * m + r.val + (m + 1)) := by
          intro ⟨hlo, hhi⟩
          have : k.val / m = I.val ∨ k.val / m = I.val + 1 := by
            by_cases hlt : k.val < (I.val + 1) * m
            · left; have : I.val * m ≤ k.val := by omega
              have h1 : I.val ≤ k.val / m := (Nat.le_div_iff_mul_le (by omega)).mpr this
              have h2 : k.val / m < I.val + 1 := div_lt_of_lt_mul_comm hlt
              omega
            · right
              have h1 : I.val + 1 ≤ k.val / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have h2 : k.val < (I.val + 2) * m := by nlinarith [r.isLt]
              have h3 : k.val / m < I.val + 2 := div_lt_of_lt_mul_comm h2
              omega
          rcases this with h | h
          · exact hI0 h
          · exact hI1 h
        simp [setTwoQ, hne0, hne1, hwin', t, eqv, coarseConfigEquiv]
  constructor
  · rintro ⟨Ψ, hΨ, hsat⟩
    let ψ : QState d (Fin (N * m)) := fun s => Ψ (eqv.symm s)
    have hψ : ψ ≠ 0 := by
      intro h0; apply hΨ; ext S
      have := congr_fun h0 (eqv S); simpa [ψ] using this
    refine ⟨ψ, hψ, fun i hi t => ?_⟩
    have hI_lt : i.val / m + 1 < N := by
      have h1 : (i.val / m) * m ≤ i.val := Nat.div_mul_le_self i.val m
      by_contra hge
      have hNge : N ≤ i.val / m + 1 := by omega
      have hmul : N * m ≤ (i.val / m + 1) * m := Nat.mul_le_mul_right m hNge
      have hexp : (i.val / m + 1) * m = (i.val / m) * m + m := by ring
      omega
    let I : Fin N := ⟨i.val / m, by omega⟩
    let r : Fin m := ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
    have hne : I ≠ ⟨I.val + 1, hI_lt⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff (coarseBlockOp H) hne Ψ).mp (hsat I hI_lt)) (eqv.symm t)
    rw [mem_opKerQ_coarseBlockOp_iff hH] at hker
    have hΨ_eq : Ψ = fun S => ψ (eqv S) := by ext S; simp [ψ]
    rw [hΨ_eq] at hker
    have hI2 : I.val + 2 ≤ N := by dsimp [I]; omega
    have hbg := hker r (fun j => t ⟨I.val * m + j.val.val, by have := j.val.isLt; nlinarith⟩)
    have hcor := hslice_eq ψ I hI_lt r (eqv.symm t)
    simp only [Equiv.apply_symm_apply] at hcor
    have hi_eq : (⟨I.val * m + r.val, by nlinarith [r.isLt]⟩ : Fin (N * m)) = i := by
      apply Fin.ext; dsimp [I, r]; have := Nat.div_add_mod i.val m; linarith
    have hsw : sliceWindowOpen ψ ⟨I.val * m + r.val, by nlinarith [r.isLt]⟩
        (by dsimp; nlinarith [r.isLt]) t = sliceWindowOpen ψ i hi t := by
      funext u; simp only [sliceWindowOpen]
      congr 1; funext x
      simp only [setWindowOpen]
      have hv : I.val * m + r.val = i.val := congr_arg Fin.val hi_eq
      simp only [hv]
    rw [hcor, hsw] at hbg
    exact hbg
  · rintro ⟨ψ, hψ, hsat⟩
    let Ψ : QState (d ^ m) (Fin N) := fun S => ψ (eqv S)
    have hΨ : Ψ ≠ 0 := by
      intro h0; apply hψ; ext s
      have := congr_fun h0 (eqv.symm s); simpa [Ψ] using this
    refine ⟨Ψ, hΨ, fun I hI => ?_⟩
    have hne : I ≠ ⟨I.val + 1, hI⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (coarseBlockOp H) hne]
    intro T
    rw [mem_opKerQ_coarseBlockOp_iff hH]
    intro r bg
    let x0 : Fin (2 * m) → Fin d := fun j =>
      if h : r.val ≤ j.val ∧ j.val < r.val + (m + 1) then
        (eqv T) ⟨I.val * m + j.val, by have := j.isLt; nlinarith⟩
      else bg ⟨j, h⟩
    let p0 := splitBlock x0
    let T' : Fin N → Fin (d ^ m) := setTwoQ T I ⟨I.val + 1, hI⟩ p0.1 p0.2
    have hslice_same : sliceQ Ψ I ⟨I.val + 1, hI⟩ T = sliceQ Ψ I ⟨I.val + 1, hI⟩ T' := by
      ext ⟨a, b⟩; simp [sliceQ, T', setTwoQ_setTwoQ]
    rw [hslice_same]
    have hbg_eq : (fun j : { j : Fin (2 * m) // ¬ (r.val ≤ j.val ∧ j.val < r.val + (m + 1)) } =>
        eqv T' ⟨I.val * m + j.val.val, by have := j.val.isLt; nlinarith⟩) = bg := by
      funext ⟨j, hj⟩
      dsimp only [eqv, coarseConfigEquiv, Equiv.coe_fn_mk]
      by_cases hjm : j.val < m
      · have hdiv : (I.val * m + j.val) / m = I.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hjm, zero_add]
        have hmod : (I.val * m + j.val) % m = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjm]
        have hI' : (⟨(I.val * m + j.val) / m, div_lt_of_lt_mul_comm (by
          have := j.isLt; nlinarith)⟩ : Fin N) = I := Fin.ext hdiv
        rw [hI']; simp only [T', setTwoQ_first, p0, splitBlock, Equiv.symm_apply_apply]
        have ej : (⟨(I.val * m + j.val) % m, by omega⟩ : Fin (2 * m)) = j := Fin.ext hmod
        change x0 ⟨(I.val * m + j.val) % m, by omega⟩ = bg ⟨j, hj⟩
        rw [ej]; simp [x0, hj]
      · have hjm' : j.val - m < m := by have := j.isLt; omega
        have hmul : (I.val + 1) * m = I.val * m + m := by ring
        have hrewrite : I.val * m + j.val = (j.val - m) + (I.val + 1) * m := by omega
        have hdiv : (I.val * m + j.val) / m = I.val + 1 := by
          rw [hrewrite, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hjm', zero_add]
        have hmod : (I.val * m + j.val) % m = j.val - m := by
          rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjm']
        have hI1' : (⟨(I.val * m + j.val) / m, div_lt_of_lt_mul_comm (by
          have := j.isLt; nlinarith)⟩ : Fin N) = ⟨I.val + 1, hI⟩ := Fin.ext hdiv
        rw [hI1']; simp only [T', setTwoQ_second _ hne, p0, splitBlock, Equiv.symm_apply_apply]
        have ej : (⟨m + (I.val * m + j.val) % m, by omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by dsimp; omega)
        change x0 ⟨m + (I.val * m + j.val) % m, by omega⟩ = bg ⟨j, hj⟩
        rw [ej]; simp [x0, hj]
    rw [← hbg_eq]
    rw [hslice_eq ψ I hI r T']
    exact hsat ⟨I.val * m + r.val, by nlinarith [r.isLt]⟩ (by dsimp; nlinarith [r.isLt]) (eqv T')

/-- **Exact `k`-Local to `2`-Local Periodic-Ring Blocking Equivalence**:
    For any `(m + 1)`-local PSD operator `H` on `ℂ^d` (`m ≥ 1`) and any `N ≥ 2`,
    `coarseBlockOp H` (a `2`-local PSD operator on `ℂ^(d^m)`) is 1D periodic FF on a ring of
    `N` blocks if and only if `H` is 1D periodic FF on a ring of `N * m` qudits. -/
theorem isFF1DPeriodicQ_coarseBlockOp_iff {d m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    {H : KLocalOp d (m + 1)} (hH : H.PosSemidef) :
    IsFF1DPeriodicQ (coarseBlockOp H) N ↔ IsFF1DPeriodicKLocal H (N * m) := by
  have hNpos : 0 < N := by omega
  have hNmpos : 0 < N * m := by nlinarith
  have h2m_le : 2 * m ≤ N * m := by nlinarith
  let eqv := coarseConfigEquiv d m N hm
  have hslice_eq : ∀ (ψ : QState d (Fin (N * m))) (I : Fin N) (r : Fin m)
      (T : Fin N → Fin (d ^ m)),
      let I' : Fin N := ⟨(I.val + 1) % N, Nat.mod_lt _ hNpos⟩
      let t := eqv T
      let bg : WindowBg d m r := fun j =>
        t ⟨(I.val * m + j.val.val) % (N * m), Nat.mod_lt _ hNmpos⟩
      (fun u => sliceQ (fun S => ψ (eqv S)) I I' T (embedWindow2 r bg u)) =
        sliceWindowPer ψ ⟨I.val * m + r.val, by nlinarith [I.isLt, r.isLt]⟩ t := by
    intro ψ I r T I' t bg
    have hneI : I ≠ I' := by
      intro h; have hv := congr_arg Fin.val h; simp only [I'] at hv
      by_cases hlt : I.val + 1 < N
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : I.val + 1 = N := by omega
        rw [this, Nat.mod_self] at hv; omega
    funext u
    simp only [sliceQ, sliceWindowPer]
    congr 1; funext k
    simp only [setWindowPer, eqv, coarseConfigEquiv, Equiv.coe_fn_mk]
    have hdiv_lt : k.val / m < N := div_lt_of_lt_mul_comm k.isLt
    have hmod_lt : k.val % m < m := Nat.mod_lt _ (by omega)
    have hk_eq : k.val = (k.val / m) * m + k.val % m := by
      have := Nat.div_add_mod k.val m; linarith
    have hdist_calc : ∀ (j : ℕ), j < 2 * m →
        ((I.val * m + j) % (N * m) + N * m - (I.val * m + r.val)) % (N * m) =
          if r.val ≤ j then j - r.val else N * m + j - r.val := by
      intro j hj
      have hI1 : I.val * m + r.val < N * m := by nlinarith [I.isLt, r.isLt]
      by_cases hwrap : I.val * m + j < N * m
      · rw [Nat.mod_eq_of_lt hwrap]
        by_cases hle : r.val ≤ j
        · simp only [hle, ↓reduceIte]
          have h1 : I.val * m + j + N * m - (I.val * m + r.val) = (j - r.val) + N * m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          have h1 : I.val * m + j + N * m - (I.val * m + r.val) = N * m + j - r.val := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
      · have hwrap2 : I.val * m + j < 2 * (N * m) := by nlinarith [I.isLt]
        have hmod_val : (I.val * m + j) % (N * m) = I.val * m + j - N * m := by
          have hadd : I.val * m + j = (I.val * m + j - N * m) + N * m := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_val]
        by_cases hle : r.val ≤ j
        · simp only [hle, ↓reduceIte]
          have h1 : I.val * m + j - N * m + N * m - (I.val * m + r.val) = j - r.val := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        · exfalso; apply hwrap; nlinarith [I.isLt, r.isLt]
    by_cases hI0 : k.val / m = I.val
    · have hEqI : (⟨k.val / m, hdiv_lt⟩ : Fin N) = I := Fin.ext hI0
      have hk' : k.val = I.val * m + k.val % m := by rw [← hI0]; exact hk_eq
      rw [hEqI, setTwoQ_first]
      simp only [embedWindow2, splitBlock, Equiv.symm_apply_apply]
      have hk_id : k.val = (I.val * m + k.val % m) % (N * m) := by
        rw [← hk', Nat.mod_eq_of_lt k.isLt]
      have hdist := hdist_calc (k.val % m) (by omega)
      rw [← hk_id] at hdist
      rw [hdist]
      by_cases hwin : r.val ≤ k.val % m ∧ k.val % m < r.val + (m + 1)
      · have hlt : k.val % m - r.val < m + 1 := by omega
        simp only [hwin, hlt, and_self, ↓reduceIte, ↓reduceDIte]
      · have hnotle : ¬ (r.val ≤ k.val % m) := by omega
        have hge : ¬ (N * m + k.val % m - r.val < m + 1) := by have := r.isLt; omega
        simp only [hnotle, hge, false_and, ↓reduceIte, ↓reduceDIte]
        change t _ = t k
        congr 1; exact Fin.ext hk_id.symm
    · by_cases hI1 : k.val / m = (I.val + 1) % N
      · have hEqI1 : (⟨k.val / m, hdiv_lt⟩ : Fin N) = I' := Fin.ext hI1
        rw [hEqI1, setTwoQ_second _ hneI]
        simp only [embedWindow2, splitBlock, Equiv.symm_apply_apply]
        have hk_id : k.val = (I.val * m + (m + k.val % m)) % (N * m) := by
          by_cases hlt : I.val + 1 < N
          · rw [Nat.mod_eq_of_lt hlt] at hI1
            have hmul : (I.val + 1) * m = I.val * m + m := by ring
            have he : I.val * m + (m + k.val % m) = k.val := by
              rw [← add_assoc, ← hmul, ← hI1]; exact hk_eq.symm
            rw [he, Nat.mod_eq_of_lt k.isLt]
          · have hIN : I.val + 1 = N := by omega
            rw [hIN, Nat.mod_self] at hI1
            have hNm : N * m = I.val * m + m :=
              (congrArg (· * m) hIN.symm).trans (by ring)
            have hk0 : k.val = k.val % m := by
              calc k.val = (k.val / m) * m + k.val % m := hk_eq
                _ = 0 * m + k.val % m := by rw [hI1]
                _ = k.val % m := by simp
            have he : I.val * m + (m + k.val % m) = k.val + N * m := by omega
            rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        have hdist := hdist_calc (m + k.val % m) (by omega)
        rw [← hk_id] at hdist
        rw [hdist]
        have hle : r.val ≤ m + k.val % m := by omega
        by_cases hwin : m + k.val % m < r.val + (m + 1)
        · have hlt : m + k.val % m - r.val < m + 1 := by omega
          simp only [hle, hwin, hlt, and_self, ↓reduceIte, ↓reduceDIte]
        · have hge : ¬ (m + k.val % m - r.val < m + 1) := by omega
          simp only [hle, hwin, hge, and_false, ↓reduceIte, ↓reduceDIte]
          change t _ = t k
          congr 1; exact Fin.ext hk_id.symm
      · have hne0 : (⟨k.val / m, hdiv_lt⟩ : Fin N) ≠ I := fun h => hI0 (congr_arg Fin.val h)
        have hne1 : (⟨k.val / m, hdiv_lt⟩ : Fin N) ≠ I' := fun h => hI1 (congr_arg Fin.val h)
        have hnotwin : ¬ ((k.val + N * m - (I.val * m + r.val)) % (N * m) < m + 1) := by
          intro hlt
          let d0 := (k.val + N * m - (I.val * m + r.val)) % (N * m)
          have hd0 : d0 < m + 1 := hlt
          have hIr : I.val * m + r.val < N * m := by nlinarith [I.isLt, r.isLt]
          have hmod_eq : k.val = (I.val * m + r.val + d0) % (N * m) := by
            have h1 : (I.val * m + r.val + d0) % (N * m) =
                (I.val * m + r.val + (k.val + N * m - (I.val * m + r.val))) % (N * m) := by
              dsimp [d0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : I.val * m + r.val + (k.val + N * m - (I.val * m + r.val)) =
                k.val + N * m := by omega
            rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          have hsum_lt : r.val + d0 < 2 * m := by omega
          by_cases hlt1 : r.val + d0 < m
          · have hltN : I.val * m + (r.val + d0) < N * m := by nlinarith [I.isLt]
            have hkval : k.val = I.val * m + (r.val + d0) := by
              rw [hmod_eq, add_assoc, Nat.mod_eq_of_lt hltN]
            have : k.val / m = I.val := by
              rw [hkval, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt hlt1, zero_add]
            exact hI0 this
          · have hrem : r.val + d0 - m < m := by omega
            by_cases hIN : I.val + 1 < N
            · have hmul : (I.val + 1) * m = I.val * m + m := by ring
              have hltN : (I.val + 1) * m + (r.val + d0 - m) < N * m := by nlinarith
              have hkval : k.val = (I.val + 1) * m + (r.val + d0 - m) := by
                have e : I.val * m + r.val + d0 = (I.val + 1) * m + (r.val + d0 - m) := by omega
                rw [hmod_eq, e, Nat.mod_eq_of_lt hltN]
              have : k.val / m = (I.val + 1) % N := by
                rw [Nat.mod_eq_of_lt hIN, hkval, Nat.add_comm,
                  Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrem, zero_add]
              exact hI1 this
            · have hINeq : I.val + 1 = N := by omega
              have hNm : N * m = I.val * m + m :=
                (congrArg (· * m) hINeq.symm).trans (by ring)
              have hkval : k.val = r.val + d0 - m := by
                have e : I.val * m + r.val + d0 = (r.val + d0 - m) + N * m := by omega
                rw [hmod_eq, e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have : k.val / m = (I.val + 1) % N := by
                rw [hINeq, Nat.mod_self, hkval, Nat.div_eq_of_lt hrem]
              exact hI1 this
        simp [setTwoQ, hne0, hne1, hnotwin, t, eqv, coarseConfigEquiv]
  constructor
  · rintro ⟨Ψ, hΨ, hsat⟩
    let ψ : QState d (Fin (N * m)) := fun s => Ψ (eqv.symm s)
    have hψ : ψ ≠ 0 := by
      intro h0; apply hΨ; ext S
      have := congr_fun h0 (eqv S); simpa [ψ] using this
    refine ⟨ψ, hψ, fun i t => ?_⟩
    let I : Fin N := ⟨i.val / m, div_lt_of_lt_mul_comm i.isLt⟩
    let r : Fin m := ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
    let I' : Fin N := ⟨(I.val + 1) % N, Nat.mod_lt _ hNpos⟩
    have hne : I ≠ I' := by
      intro h; have hv := congr_arg Fin.val h; simp only [I'] at hv
      by_cases hlt : I.val + 1 < N
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : I.val + 1 = N := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hker := ((applyTwoSiteQ_eq_zero_iff (coarseBlockOp H) hne Ψ).mp (hsat I)) (eqv.symm t)
    rw [mem_opKerQ_coarseBlockOp_iff hH] at hker
    have hΨ_eq : Ψ = fun S => ψ (eqv S) := by ext S; simp [ψ]
    rw [hΨ_eq] at hker
    have hbg := hker r (fun j => t ⟨(I.val * m + j.val.val) % (N * m), Nat.mod_lt _ hNmpos⟩)
    have hcor := hslice_eq ψ I r (eqv.symm t)
    simp only [Equiv.apply_symm_apply] at hcor
    have hi_eq : (⟨I.val * m + r.val, by nlinarith [I.isLt, r.isLt]⟩ : Fin (N * m)) = i := by
      apply Fin.ext; dsimp [I, r]; have := Nat.div_add_mod i.val m; linarith
    rw [hcor, hi_eq] at hbg
    exact hbg
  · rintro ⟨ψ, hψ, hsat⟩
    let Ψ : QState (d ^ m) (Fin N) := fun S => ψ (eqv S)
    have hΨ : Ψ ≠ 0 := by
      intro h0; apply hψ; ext s
      have := congr_fun h0 (eqv.symm s); simpa [Ψ] using this
    refine ⟨Ψ, hΨ, fun I => ?_⟩
    let I' : Fin N := ⟨(I.val + 1) % N, Nat.mod_lt _ hNpos⟩
    have hne : I ≠ I' := by
      intro h; have hv := congr_arg Fin.val h; simp only [I'] at hv
      by_cases hlt : I.val + 1 < N
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : I.val + 1 = N := by omega
        rw [this, Nat.mod_self] at hv; omega
    rw [applyTwoSiteQ_eq_zero_iff (coarseBlockOp H) hne]
    intro T
    rw [mem_opKerQ_coarseBlockOp_iff hH]
    intro r bg
    let x0 : Fin (2 * m) → Fin d := fun j =>
      if h : r.val ≤ j.val ∧ j.val < r.val + (m + 1) then
        (eqv T) ⟨(I.val * m + j.val) % (N * m), Nat.mod_lt _ hNmpos⟩
      else bg ⟨j, h⟩
    let p0 := splitBlock x0
    let T' : Fin N → Fin (d ^ m) := setTwoQ T I I' p0.1 p0.2
    have hslice_same : sliceQ Ψ I I' T = sliceQ Ψ I I' T' := by
      ext ⟨a, b⟩; simp [sliceQ, T', setTwoQ_setTwoQ]
    rw [hslice_same]
    have hbg_eq : (fun j : { j : Fin (2 * m) // ¬ (r.val ≤ j.val ∧ j.val < r.val + (m + 1)) } =>
        eqv T' ⟨(I.val * m + j.val.val) % (N * m), Nat.mod_lt _ hNmpos⟩) = bg := by
      funext ⟨j, hj⟩
      dsimp only [eqv, coarseConfigEquiv, Equiv.coe_fn_mk]
      by_cases hjm : j.val < m
      · have hltN : I.val * m + j.val < N * m := by nlinarith [I.isLt]
        have hmodN : (I.val * m + j.val) % (N * m) = I.val * m + j.val := Nat.mod_eq_of_lt hltN
        have hdiv : ((I.val * m + j.val) % (N * m)) / m = I.val := by
          rw [hmodN, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt hjm, zero_add]
        have hmod : ((I.val * m + j.val) % (N * m)) % m = j.val := by
          rw [hmodN, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjm]
        have hIeq : (⟨((I.val * m + j.val) % (N * m)) / m,
          div_lt_of_lt_mul_comm (Nat.mod_lt _ hNmpos)⟩ : Fin N) = I := Fin.ext hdiv
        rw [hIeq]; simp only [T', setTwoQ_first, p0, splitBlock, Equiv.symm_apply_apply]
        have ej : (⟨((I.val * m + j.val) % (N * m)) % m, by omega⟩ : Fin (2 * m)) = j := Fin.ext hmod
        change x0 ⟨((I.val * m + j.val) % (N * m)) % m, by omega⟩ = bg ⟨j, hj⟩
        rw [ej]; simp [x0, hj]
      · have hjm' : j.val - m < m := by have := j.isLt; omega
        have hmul : (I.val + 1) * m = I.val * m + m := by ring
        have hdiv : ((I.val * m + j.val) % (N * m)) / m = (I.val + 1) % N := by
          by_cases hIN : I.val + 1 < N
          · have hltN : I.val * m + j.val < N * m := by have := j.isLt; nlinarith
            have e : I.val * m + j.val = (j.val - m) + (I.val + 1) * m := by omega
            rw [Nat.mod_eq_of_lt hltN, e, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt hjm', zero_add, Nat.mod_eq_of_lt hIN]
          · have hINeq : I.val + 1 = N := by omega
            have hNm : N * m = I.val * m + m :=
              (congrArg (· * m) hINeq.symm).trans (by ring)
            have e : I.val * m + j.val = (j.val - m) + N * m := by omega
            have hlt_Nm : j.val - m < N * m := by nlinarith
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_Nm,
              Nat.div_eq_of_lt hjm', hINeq, Nat.mod_self]
        have hmod : ((I.val * m + j.val) % (N * m)) % m = j.val - m := by
          by_cases hIN : I.val + 1 < N
          · have hltN : I.val * m + j.val < N * m := by have := j.isLt; nlinarith
            have e : I.val * m + j.val = (j.val - m) + (I.val + 1) * m := by omega
            rw [Nat.mod_eq_of_lt hltN, e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjm']
          · have hINeq : I.val + 1 = N := by omega
            have hNm : N * m = I.val * m + m :=
              (congrArg (· * m) hINeq.symm).trans (by ring)
            have e : I.val * m + j.val = (j.val - m) + N * m := by omega
            have hlt_Nm : j.val - m < N * m := by nlinarith
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_Nm, Nat.mod_eq_of_lt hjm']
        have hI1eq : (⟨((I.val * m + j.val) % (N * m)) / m,
          div_lt_of_lt_mul_comm (Nat.mod_lt _ hNmpos)⟩ : Fin N) = I' := Fin.ext hdiv
        rw [hI1eq]; simp only [T', setTwoQ_second _ hne, p0, splitBlock, Equiv.symm_apply_apply]
        have ej : (⟨m + ((I.val * m + j.val) % (N * m)) % m, by omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by dsimp; omega)
        change x0 ⟨m + ((I.val * m + j.val) % (N * m)) % m, by omega⟩ = bg ⟨j, hj⟩
        rw [ej]; simp [x0, hj]
    rw [← hbg_eq]
    rw [hslice_eq ψ I r T']
    exact hsat ⟨I.val * m + r.val, by nlinarith [I.isLt, r.isLt]⟩ (eqv T')

end PU2
