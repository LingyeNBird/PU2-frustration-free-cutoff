module

public import PU2.QuditBasic
public import PU2.QuadAlg
public import PU2.Cutoffs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


/-!
# PU2.QutritRankUpper: Universal Plateau Theorems & Exact Rank-by-Rank 1D Cutoffs

Establishes exact, formally verified 1D frustration-freeness upper bounds and universal plateau
theorems for arbitrary local dimension `d ≥ 1` and qutrits (`d = 3`, ranks `r = 9, 8, 7, 6`):

1. **Universal Dimension-1 Plateau Theorem (all `d ≥ 1`, all `L ≥ 2`)**:
   `dim_groundSpace_eq_one_plateau`: if `dim G_L(h) = 1` and `IsFF1DOpenQ h (L + 1)`, then there
   exists `x ≠ 0` with `x ⊗ x ∈ opKerQ h`, so `h` is FF on EVERY open chain `M` and EVERY
   periodic ring `M ≥ 2`.
   - Exact cutoff for `dim K = 0` (`rank = d^2`, qutrit `r = 9`): **`L = 2`** (sharp).
   - Exact cutoff for `dim K ≤ 1` (`rank ≥ d^2 - 1`, qutrit `r = 8`): **`L = 3`** (sharp for `d ≥ 2`).

2. **Universal Twisted-Associative Plateau Theorem (all `d ≥ 1`)**:
   `twisted_assoc_plateau` & `twisted_assoc_plateau_right`: if some `z ∈ A_1` induces a bijection
   `L_z : A_1 ≃ A_2` (or `R_z : A_1 ≃ A_2`) and `dim A_3 ≥ dim A_2`, then `h` is 1D open FF for
   EVERY `L` (via an explicit bond-dimension-`d` twisted product-operator ground state).

3. **Exact Cutoff for `dim K ≤ 2` & Universal Dimension-2 Plateau Theorem (all `d ≥ 1`)**:
   - `cutoff_1d_open_dimK_le_two`: exact 1D open cutoff **`L = 4`** for all `d ≥ 1` (`rank ≥ d^2 - 2`,
     qutrit `r = 7`), sharp for all `d ≥ 2`.
   - `cutoff_1d_periodic_dimK_le_two`: exact 1D periodic cutoff **`L = 3`** for all `d ≥ 1`
     (`rank ≥ d^2 - 2`, qutrit `r = 7`), sharp for all `d ≥ 2`.
   - `dim_groundSpace_eq_two_plateau`: if `dim G_L(h) = 2` and `dim G_{L+1}(h) ≥ 2` (`L ≥ 2`),
     then `h` is 1D open FF for EVERY `M`.

4. **Exact Qutrit Rank-6 (`dim K = 3`) 1D Open Cutoff `= 5`**:
   - `qutrit_rank_ge_six_cutoff_upper`: for ANY two-qutrit operator `h` of rank `≥ 6` (`dim K ≤ 3`),
     `IsFF1DOpenQ h 5 → ∀ L, IsFF1DOpenQ h L`.
   - `qutrit_rank_six_cutoff_sharp`: explicit PSD rank-6 two-qutrit witness `hQutritRank6` that is
     1D open FF at `L = 4` and frustrated at `L = 5`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Basic Helpers, Product States, Subspace Operators, and Subspace Restriction -/

lemma finrank_groundSpace1DOpenQ_two_eq_opKerQ {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 2) = Module.finrank ℂ (opKerQ h) := by
  let e : QState d (Fin 2) ≃ₗ[ℂ] TwoQudit d :=
    { toFun := fun ψ p => ψ (fun i => if i.val = 0 then p.1 else p.2)
      invFun := fun v s => v (s 0, s 1)
      left_inv := fun ψ => by funext s; dsimp only; congr 1; funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap : (GroundSpace1DOpenQ h 2).map e.toLinearMap = opKerQ h := by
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
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e (GroundSpace1DOpenQ h 2)).symm

lemma finrank_opKerQ_add_rowSpaceQ {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (opKerQ h) + Module.finrank ℂ (rowSpaceQ h) = d * d := by
  have h1 := finrank_groundSpace1DOpenQ_two_add_rank h
  have h2 := finrank_groundSpace1DOpenQ_two_eq_opKerQ h
  omega

lemma prodStateQ_ne_zero {d : ℕ} {V : Type*} [Fintype V] {v : V → Qudit d}
    (hv : ∀ x, v x ≠ 0) : prodStateQ v ≠ 0 := by
  have hpick : ∀ x, ∃ a : Fin d, v x a ≠ 0 := by
    intro x
    by_contra h
    push Not at h
    exact hv x (funext h)
  choose s hs using hpick
  intro h0
  have := congr_fun h0 s
  simp only [prodStateQ, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
  obtain ⟨x, _, hx⟩ := this
  exact hs x hx

lemma sliceQ_prodStateQ {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (v : V → Qudit d)
    {u w : V} (huw : u ≠ w) (t : V → Fin d) :
    sliceQ (prodStateQ v) u w t =
      (∏ x ∈ (Finset.univ.erase u).erase w, v x (t x)) • tensorVecQ (v u) (v w) := by
  ext ⟨a, b⟩
  simp only [sliceQ, prodStateQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hw_mem : w ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
  rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hw_mem]
  rw [setTwoQ_first, setTwoQ_second _ huw]
  have hprod :
      ∏ x ∈ (Finset.univ.erase u).erase w, v x (setTwoQ t u w a b x) =
      ∏ x ∈ (Finset.univ.erase u).erase w, v x (t x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
    have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [setTwoQ, hxu, hxw]
  rw [hprod]
  ring

lemma isFF1DOpenQ_of_tensorSelf_mem {d : ℕ} {h : TwoQuditOp d} {v : Qudit d}
    (hv : v ≠ 0) (hmem : tensorVecQ v v ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  intro L
  refine ⟨prodStateQ (fun _ : Fin L => v), prodStateQ_ne_zero (fun _ => hv), fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  rw [sliceQ_prodStateQ _ hne t]
  exact (opKerQ h).smul_mem _ hmem

lemma isFF1DPeriodicQ_of_tensorSelf_mem {d : ℕ} {h : TwoQuditOp d} {v : Qudit d}
    (hv : v ≠ 0) (hmem : tensorVecQ v v ∈ opKerQ h) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L := by
  intro L hL
  refine ⟨prodStateQ (fun _ : Fin L => v), prodStateQ_ne_zero (fun _ => hv), fun i => ?_⟩
  let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne : i ≠ i' := by
    intro e; have hval := congr_arg Fin.val e; simp only [i'] at hval
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : i.val + 1 = L := by omega
      rw [heq, Nat.mod_self] at hval; omega
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  rw [sliceQ_prodStateQ _ hne t]
  exact (opKerQ h).smul_mem _ hmem

lemma isFF1DOpenQ_of_opKerQ_le {d : ℕ} {h₁ h₂ : TwoQuditOp d} (hle : opKerQ h₁ ≤ opKerQ h₂)
    {L : ℕ} (hff : IsFF1DOpenQ h₁ L) : IsFF1DOpenQ h₂ L := by
  rcases hff with ⟨ψ, hψ, hsat⟩
  refine ⟨ψ, hψ, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h₂ hne]
  intro t
  exact hle (((applyTwoSiteQ_eq_zero_iff h₁ hne ψ).mp (hsat i hi)) t)

lemma isFF1DPeriodicQ_of_opKerQ_le {d : ℕ} {h₁ h₂ : TwoQuditOp d} (hle : opKerQ h₁ ≤ opKerQ h₂)
    {L : ℕ} (hL : 2 ≤ L) (hff : IsFF1DPeriodicQ h₁ L) : IsFF1DPeriodicQ h₂ L := by
  rcases hff with ⟨ψ, hψ, hsat⟩
  refine ⟨ψ, hψ, fun i => ?_⟩
  let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne : i ≠ i' := by
    intro e; have hval := congr_arg Fin.val e; simp only [i'] at hval
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : i.val + 1 = L := by omega
      rw [heq, Nat.mod_self] at hval; omega
  rw [applyTwoSiteQ_eq_zero_iff h₂ hne]
  intro t
  exact hle (((applyTwoSiteQ_eq_zero_iff h₁ hne ψ).mp (hsat i)) t)

/-- Construct a PSD `TwoQuditOp d` whose kernel is **exactly** a given subspace `K ≤ TwoQudit d`. -/
noncomputable def opOfSubspace {d : ℕ} (K : Submodule ℂ (TwoQudit d)) : TwoQuditOp d :=
  let b := Module.finBasis ℂ (TwoQudit d ⧸ K)
  let r : Fin (Module.finrank ℂ (TwoQudit d ⧸ K)) → TwoQudit d :=
    fun k p => star (b.repr (K.mkQ (Pi.single p 1)) k)
  sumRankOneOpQ r

lemma opOfSubspace_posSemidef {d : ℕ} (K : Submodule ℂ (TwoQudit d)) :
    (opOfSubspace K).PosSemidef :=
  posSemidef_sumRankOneOpQ _

lemma opKerQ_opOfSubspace {d : ℕ} (K : Submodule ℂ (TwoQudit d)) :
    opKerQ (opOfSubspace K) = K := by
  classical
  ext v
  simp only [opOfSubspace, mem_opKerQ_sumRankOneOpQ_iff]
  let b := Module.finBasis ℂ (TwoQudit d ⧸ K)
  have hdot : ∀ k : Fin (Module.finrank ℂ (TwoQudit d ⧸ K)),
      (star (fun p => star (b.repr (K.mkQ (Pi.single p 1)) k))) ⬝ᵥ v =
        b.repr (K.mkQ v) k := by
    intro k
    have hv_exp : v = ∑ p : Fin d × Fin d, v p • Pi.single p (1 : ℂ) := by
      ext p'; simp [Finset.sum_apply, Pi.single_apply]
    change ∑ p : Fin d × Fin d, star (star (b.coord k (K.mkQ (Pi.single p 1)))) * v p =
      b.coord k (K.mkQ v)
    conv_rhs => rw [hv_exp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_star, map_smul, map_smul, smul_eq_mul, mul_comm]
  constructor
  · intro hall
    have h0 : b.repr (K.mkQ v) = 0 := by ext k; exact (hdot k).symm.trans (hall k)
    have hq0 : K.mkQ v = 0 := b.repr.injective (by simpa using h0)
    exact (Submodule.Quotient.mk_eq_zero K).mp hq0
  · intro hv k
    rw [hdot k]
    have hq0 : K.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hv
    simp [hq0]

lemma isFF1DOpenQ_two_iff (h : TwoQuditOp 2) (L : ℕ) :
    IsFF1DOpenQ h L ↔ IsFF1DOpen h L := Iff.rfl

lemma isFF1DPeriodicQ_two_iff (h : TwoQuditOp 2) (L : ℕ) :
    IsFF1DPeriodicQ h L ↔ IsFF1DPeriodic h L := Iff.rfl

/-- Reversed two-qudit operator `(revOp h)(a, b)(c, e) = h(b, a)(e, c)`. -/
def revOp {d : ℕ} (h : TwoQuditOp d) : TwoQuditOp d :=
  Matrix.of fun p q => h (p.2, p.1) (q.2, q.1)

lemma mem_opKerQ_revOp_iff {d : ℕ} (h : TwoQuditOp d) (v : TwoQudit d) :
    v ∈ opKerQ (revOp h) ↔ (fun p : Fin d × Fin d => v (p.2, p.1)) ∈ opKerQ h := by
  change revOp h *ᵥ v = 0 ↔ h *ᵥ (fun p => v (p.2, p.1)) = 0
  have heval : ∀ p : Fin d × Fin d,
      (revOp h *ᵥ v) p = (h *ᵥ (fun q => v (q.2, q.1))) (p.2, p.1) := by
    intro ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, revOp, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun ⟨c, e⟩ => rfl
  constructor
  · intro h0; ext ⟨a, b⟩; simpa [heval (b, a)] using congr_fun h0 (b, a)
  · intro h0; ext ⟨a, b⟩; rw [heval (a, b)]; exact congr_fun h0 (b, a)

lemma isFF1DOpenQ_revOp_iff {d : ℕ} (h : TwoQuditOp d) (L : ℕ) :
    IsFF1DOpenQ (revOp h) L ↔ IsFF1DOpenQ h L := by
  have hrev_rev : ∀ (h' : TwoQuditOp d), IsFF1DOpenQ h' L → IsFF1DOpenQ (revOp h') L := by
    intro h' ⟨ψ, hψ, hsat⟩
    let φ : QState d (Fin L) := fun s => ψ (fun k => s (Fin.rev k))
    have hφ : φ ≠ 0 := by
      intro h0; apply hψ; ext s
      have := congr_fun h0 (fun k => s (Fin.rev k))
      simpa [φ, Fin.rev_rev] using this
    refine ⟨φ, hφ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (revOp h') hne]
    intro t
    rw [mem_opKerQ_revOp_iff]
    let j : Fin L := ⟨L - 2 - i.val, by omega⟩
    have hj : j.val + 1 < L := by dsimp [j]; omega
    have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hsatj := ((applyTwoSiteQ_eq_zero_iff h' hnej ψ).mp (hsat j hj)) (fun k => t (Fin.rev k))
    have hslice : (fun p : Fin d × Fin d => sliceQ φ i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
        sliceQ ψ j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) := by
      ext ⟨a, b⟩
      simp only [sliceQ, φ]
      congr 1; funext k
      simp only [setTwoQ]
      have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
        constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
          simp only [Fin.val_rev, j] at this ⊢ <;> omega
      have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
        constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
          simp only [Fin.val_rev, j] at this ⊢ <;> omega
      by_cases h1 : k = j
      · subst h1
        have hr1 : Fin.rev j = ⟨i.val + 1, hi⟩ := hrev_i1.mpr rfl
        simp [hr1, hne.symm]
      · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
        by_cases h2 : k = ⟨j.val + 1, hj⟩
        · subst h2
          have hr0 : Fin.rev ⟨j.val + 1, hj⟩ = i := hrev_i.mpr rfl
          simp [hr0, h1]
        · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e)
          simp [hr0, hr1, h1, h2]
    rwa [hslice]
  constructor
  · intro h1
    have h2 := hrev_rev (revOp h) h1
    have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; rfl
    rwa [hrr] at h2
  · exact hrev_rev h

/-- Tensor product of two subspaces `U, W ≤ Qudit d` inside `TwoQudit d`. -/
def tensorSubspace {d : ℕ} (U W : Submodule ℂ (Qudit d)) : Submodule ℂ (TwoQudit d) :=
  Submodule.span ℂ { v | ∃ u ∈ U, ∃ w ∈ W, v = tensorVecQ u w }

lemma mem_tensorSubspace_iff_slices {d : ℕ} (U W : Submodule ℂ (Qudit d)) (M : TwoQudit d) :
    M ∈ tensorSubspace U W ↔
      (∀ b : Fin d, (fun a => M (a, b)) ∈ U) ∧ (∀ a : Fin d, (fun b => M (a, b)) ∈ W) := by
  classical
  constructor
  · intro hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨u, hu, w, hw, rfl⟩
      refine ⟨fun b => ?_, fun a => ?_⟩
      · convert U.smul_mem (w b) hu using 1
        ext a; simp [tensorVecQ, mul_comm]
      · convert W.smul_mem (u a) hw using 1
        ext b; simp [tensorVecQ]
    · exact ⟨fun _ => U.zero_mem, fun _ => W.zero_mem⟩
    · intro x y _ _ hx hy
      exact ⟨fun b => U.add_mem (hx.1 b) (hy.1 b), fun a => W.add_mem (hx.2 a) (hy.2 a)⟩
    · intro c x _ hx
      exact ⟨fun b => U.smul_mem c (hx.1 b), fun a => W.smul_mem c (hx.2 a)⟩
  · rintro ⟨hU, hW⟩
    let bU := Module.finBasis ℂ U
    let bW := Module.finBasis ℂ W
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let eU := Submodule.prodEquivOfIsCompl U U' hU'
    let eW := Submodule.prodEquivOfIsCompl W W' hW'
    let projU : Qudit d →ₗ[ℂ] U := LinearMap.fst ℂ U U' ∘ₗ eU.symm.toLinearMap
    let projW : Qudit d →ₗ[ℂ] W := LinearMap.fst ℂ W W' ∘ₗ eW.symm.toLinearMap
    have hprojU_id : ∀ u ∈ U, (projU u : Qudit d) = u := by
      intro u hu
      have h2 : eU.symm u = (⟨u, hu⟩, 0) := eU.injective (by rw [eU.apply_symm_apply]; simp [eU])
      simp [projU, h2]
    have hprojW_id : ∀ w ∈ W, (projW w : Qudit d) = w := by
      intro w hw
      have h2 : eW.symm w = (⟨w, hw⟩, 0) := eW.injective (by rw [eW.apply_symm_apply]; simp [eW])
      simp [projW, h2]
    let cU : Fin (Module.finrank ℂ U) → Qudit d →ₗ[ℂ] ℂ :=
      fun i => (bU.coord i) ∘ₗ projU
    let cW : Fin (Module.finrank ℂ W) → Qudit d →ₗ[ℂ] ℂ :=
      fun j => (bW.coord j) ∘ₗ projW
    have hexpU : ∀ u ∈ U, u = ∑ i, cU i u • (bU i : Qudit d) := by
      intro u hu
      have h1 : projU u = ∑ i, bU.coord i (projU u) • bU i := (bU.sum_repr (projU u)).symm
      have h2 := congr_arg U.subtype h1
      simp only [Submodule.coe_subtype, map_sum, map_smul] at h2
      rw [hprojU_id u hu] at h2
      exact h2
    have hexpW : ∀ w ∈ W, w = ∑ j, cW j w • (bW j : Qudit d) := by
      intro w hw
      have h1 : projW w = ∑ j, bW.coord j (projW w) • bW j := (bW.sum_repr (projW w)).symm
      have h2 := congr_arg W.subtype h1
      simp only [Submodule.coe_subtype, map_sum, map_smul] at h2
      rw [hprojW_id w hw] at h2
      exact h2
    have hM_eq : M = ∑ i, ∑ j,
        (cU i (fun a => cW j (fun b => M (a, b)))) •
          tensorVecQ (bU i : Qudit d) (bW j : Qudit d) := by
      ext ⟨a, b⟩
      have hrow := congr_fun (hexpW (fun b' => M (a, b')) (hW a)) b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
      rw [hrow]
      have hcol_mem : ∀ j, (fun a' => cW j (fun b' => M (a', b'))) ∈ U := by
        intro j
        have hlin : (fun a' => cW j (fun b' => M (a', b'))) =
            ∑ b' : Fin d, cW j (Pi.single b' 1) • (fun a' => M (a', b')) := by
          ext a'
          have hrow_exp : (fun b' => M (a', b')) = ∑ b' : Fin d, M (a', b') • Pi.single b' (1 : ℂ) := by
            ext b''; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hrow_exp, map_sum]
          simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_comm]
        rw [hlin]
        exact Submodule.sum_mem _ fun b' _ => U.smul_mem _ (hU b')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcol := congr_fun (hexpU (fun a' => cW j (fun b' => M (a', b'))) (hcol_mem j)) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcol
      rw [hcol, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hM_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(bU i : Qudit d), (bU i).2, (bW j : Qudit d), (bW j).2, rfl⟩)

/-- Helper: decompose a sum over `t : Fin L → Fin m` into `(t u, t w)` and background off `{u, w}`. -/
private lemma sum_split_two {L m : ℕ} {u w : Fin L} (huw : u ≠ w)
    (F : (Fin L → Fin m) → ℂ) :
    (∑ t : Fin L → Fin m, F t) =
      ∑ bg : { k : Fin L // k ≠ u ∧ k ≠ w } → Fin m,
        ∑ p : Fin m × Fin m,
          F (fun k => if h1 : k = u then p.1 else if h2 : k = w then p.2 else bg ⟨k, h1, h2⟩) := by
  classical
  let e : ({ k : Fin L // k ≠ u ∧ k ≠ w } → Fin m) × (Fin m × Fin m) ≃ (Fin L → Fin m) :=
    { toFun := fun ⟨bg, ⟨a, b⟩⟩ k =>
        if h1 : k = u then a else if h2 : k = w then b else bg ⟨k, h1, h2⟩
      invFun := fun t => (fun k => t k.val, (t u, t w))
      left_inv := fun ⟨bg, ⟨a, b⟩⟩ => by
        ext k
        · simp [k.2.1, k.2.2]
        · simp
        · simp [huw.symm]
      right_inv := fun t => by
        funext k; dsimp only; split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl }
  symm
  exact (Fintype.sum_prod_type _).symm.trans (Fintype.sum_equiv e _ _ (fun _ => rfl))

/-- Restrict a two-qudit operator `h` on `ℂ^d` to an `m`-dimensional subspace `S ≤ Qudit d`
    whenever `opKerQ h ≤ tensorSubspace S S`: preserves `opKerQ` dimension, `GroundSpace1DOpenQ`
    (all `L ≥ 2`), `IsFF1DOpenQ` (all `L ≥ 2`), and `IsFF1DPeriodicQ` (all `L ≥ 2`). -/
lemma restrict_to_subspace {d m : ℕ} (h : TwoQuditOp d) (S : Submodule ℂ (Qudit d))
    (hdim : Module.finrank ℂ S = m) (hsub : opKerQ h ≤ tensorSubspace S S) :
    ∃ hS : TwoQuditOp m,
      Module.finrank ℂ (opKerQ hS) = Module.finrank ℂ (opKerQ h) ∧
      (∀ L : ℕ, 2 ≤ L →
        Module.finrank ℂ (GroundSpace1DOpenQ hS L) = Module.finrank ℂ (GroundSpace1DOpenQ h L)) ∧
      (∀ L : ℕ, IsFF1DOpenQ hS L → IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF1DOpenQ hS L ↔ IsFF1DOpenQ h L)) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ hS L ↔ IsFF1DPeriodicQ h L)) := by
  classical
  let bS : Module.Basis (Fin m) ℂ S := Module.finBasisOfFinrankEq ℂ S hdim
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  let eS := Submodule.prodEquivOfIsCompl S S' hS'
  let projS : Qudit d →ₗ[ℂ] S := LinearMap.fst ℂ S S' ∘ₗ eS.symm.toLinearMap
  have hprojS_id : ∀ u ∈ S, (projS u : Qudit d) = u := by
    intro u hu
    have h2 : eS.symm u = (⟨u, hu⟩, 0) := eS.injective (by rw [eS.apply_symm_apply]; simp [eS])
    simp [projS, h2]
  let E : Matrix (Fin d) (Fin m) ℂ := Matrix.of fun a i => (bS i : Qudit d) a
  let P : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun i a => bS.coord i (projS (Pi.single a 1))
  have hPE : P * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, E, Matrix.of_apply, Matrix.one_apply]
    have hlin : ∑ a : Fin d, bS.coord i (projS (Pi.single a 1)) * (bS j : Qudit d) a =
        bS.coord i (projS (bS j : Qudit d)) := by
      have hexp : (bS j : Qudit d) = ∑ a : Fin d, (bS j : Qudit d) a • Pi.single a (1 : ℂ) := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    have hproj_j : projS (bS j : Qudit d) = bS j := by
      apply Subtype.ext; exact hprojS_id (bS j) (bS j).2
    rw [hproj_j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hEP_on_S : ∀ u ∈ S, E *ᵥ (P *ᵥ u) = u := by
    intro u hu
    have hPu : ∀ i, (P *ᵥ u) i = bS.coord i (projS u) := by
      intro i
      have hexp : u = ∑ a : Fin d, u a • Pi.single a (1 : ℂ) := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum, map_sum]
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
    have hproj : projS u = ∑ i, bS.coord i (projS u) • bS i := (bS.sum_repr (projS u)).symm
    have h2 := congr_arg S.subtype hproj
    simp only [Submodule.coe_subtype, map_sum, map_smul] at h2
    rw [hprojS_id u hu] at h2
    ext a
    rw [Matrix.mulVec, dotProduct]
    simp_rw [hPu, E, Matrix.of_apply]
    have h3 := congr_fun h2 a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
    conv_rhs => rw [h3]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  let E2 : Matrix (Fin d × Fin d) (Fin m × Fin m) ℂ :=
    Matrix.of fun p q => E p.1 q.1 * E p.2 q.2
  let P2 : Matrix (Fin m × Fin m) (Fin d × Fin d) ℂ :=
    Matrix.of fun q p => P q.1 p.1 * P q.2 p.2
  have hP2E2 : P2 * E2 = 1 := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.mul_apply, P2, E2, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hfac : (∑ a : Fin d, ∑ b : Fin d, P i1 a * P i2 b * (E a j1 * E b j2)) =
        (∑ a : Fin d, P i1 a * E a j1) * (∑ b : Fin d, P i2 b * E b j2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac]
    have h1 := congr_fun (congr_fun hPE i1) j1
    have h2 := congr_fun (congr_fun hPE i2) j2
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h2
    rw [h1, h2]
    by_cases e1 : i1 = j1 <;> by_cases e2 : i2 = j2 <;> simp [e1, e2]
  have hE2P2_on_SS : ∀ v ∈ tensorSubspace S S, E2 *ᵥ (P2 *ᵥ v) = v := by
    intro v hv
    rw [mem_tensorSubspace_iff_slices] at hv
    have h1 : ∀ a b, (E2 *ᵥ (P2 *ᵥ v)) (a, b) =
        ∑ a' : Fin d, (∑ i : Fin m, E a i * P i a') *
          (∑ b' : Fin d, (∑ j : Fin m, E b j * P j b') * v (a', b')) := by
      intro a b
      simp only [Matrix.mulVec, dotProduct, E2, P2, Matrix.of_apply, Fintype.sum_prod_type]
      conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]
      have hswap : ∀ f : Fin m → Fin m → Fin d → Fin d → ℂ,
          (∑ i, ∑ j, ∑ a', ∑ b', f i j a' b') = (∑ a', ∑ i, ∑ b', ∑ j, f i j a' b') := by
        intro f
        calc (∑ i, ∑ j, ∑ a', ∑ b', f i j a' b')
            = ∑ i, ∑ a', ∑ j, ∑ b', f i j a' b' := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a', ∑ i, ∑ j, ∑ b', f i j a' b' := Finset.sum_comm
          _ = ∑ a', ∑ i, ∑ b', ∑ j, f i j a' b' :=
              Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    ext ⟨a, b⟩
    rw [h1 a b]
    have hinner : ∀ a', ∑ b' : Fin d, (∑ j : Fin m, E b j * P j b') * v (a', b') = v (a', b) := by
      intro a'
      have h := congr_fun (hEP_on_S (fun b' => v (a', b')) (hv.2 a')) b
      simp only [Matrix.mulVec, dotProduct] at h
      conv_rhs => rw [← h]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring
    simp_rw [hinner]
    have houter := congr_fun (hEP_on_S (fun a' => v (a', b)) (hv.1 b)) a
    simp only [Matrix.mulVec, dotProduct] at houter
    conv_rhs => rw [← houter]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => by ring
  let KS : Submodule ℂ (TwoQudit m) := (opKerQ h).comap E2.mulVecLin
  let hS : TwoQuditOp m := opOfSubspace KS
  have hkerS : opKerQ hS = KS := opKerQ_opOfSubspace KS
  have hker_dim : Module.finrank ℂ (opKerQ hS) = Module.finrank ℂ (opKerQ h) := by
    let eK : opKerQ hS ≃ₗ[ℂ] opKerQ h :=
      { toFun := fun w => ⟨E2 *ᵥ w.val, by have hw : w.val ∈ KS := (by rw [← hkerS]; exact w.2); exact hw⟩
        invFun := fun v => ⟨P2 *ᵥ v.val, by
          rw [hkerS]; change E2 *ᵥ (P2 *ᵥ v.val) ∈ opKerQ h
          rw [hE2P2_on_SS v.val (hsub v.2)]; exact v.2⟩
        left_inv := fun w => Subtype.ext (by
          change P2 *ᵥ (E2 *ᵥ w.val) = w.val
          rw [Matrix.mulVec_mulVec, hP2E2, Matrix.one_mulVec])
        right_inv := fun v => Subtype.ext (hE2P2_on_SS v.val (hsub v.2))
        map_add' := fun w1 w2 => Subtype.ext (Matrix.mulVec_add E2 w1.val w2.val)
        map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul E2 c w.val) }
    exact eK.finrank_eq
  let liftL : ∀ L : ℕ, QState m (Fin L) →ₗ[ℂ] QState d (Fin L) := fun L =>
    { toFun := fun φ s => ∑ t : Fin L → Fin m, (∏ k : Fin L, E (s k) (t k)) * φ t
      map_add' := fun φ₁ φ₂ => by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ => by
        ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  let pullL : ∀ L : ℕ, QState d (Fin L) →ₗ[ℂ] QState m (Fin L) := fun L =>
    { toFun := fun ψ t => ∑ s : Fin L → Fin d, (∏ k : Fin L, P (t k) (s k)) * ψ s
      map_add' := fun ψ₁ ψ₂ => by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }
  have hprod_PE : ∀ (L : ℕ) (t t' : Fin L → Fin m),
      (∑ s : Fin L → Fin d, ∏ k : Fin L, P (t k) (s k) * E (s k) (t' k)) =
        if t = t' then 1 else 0 := by
    intro L t t'
    rw [← Fintype.prod_sum (fun (k : Fin L) (a : Fin d) => P (t k) a * E a (t' k))]
    have hterm : ∀ k : Fin L, (∑ a : Fin d, P (t k) a * E a (t' k)) = if t k = t' k then 1 else 0 := by
      intro k
      have h := congr_fun (congr_fun hPE (t k)) (t' k)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hterm]
    by_cases hteq : t = t'
    · subst hteq; simp
    · simp only [hteq, ↓reduceIte]
      have hex : ∃ k : Fin L, t k ≠ t' k := by
        by_contra hall; push Not at hall; exact hteq (funext hall)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hpull_lift : ∀ (L : ℕ) (φ : QState m (Fin L)), pullL L (liftL L φ) = φ := by
    intro L φ
    ext t
    simp only [pullL, liftL, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrew : ∀ t' : Fin L → Fin m,
        (∑ s : Fin L → Fin d, (∏ k : Fin L, P (t k) (s k)) * ((∏ k : Fin L, E (s k) (t' k)) * φ t')) =
        (∑ s : Fin L → Fin d, ∏ k : Fin L, P (t k) (s k) * E (s k) (t' k)) * φ t' := by
      intro t'
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [hrew, hprod_PE]
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'; simp [Ne.symm ht']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hlift_pull : ∀ (L : ℕ) (ψ : QState d (Fin L)),
      (∀ (k : Fin L) (t : Fin L → Fin d), (fun a => ψ (Function.update t k a)) ∈ S) →
      liftL L (pullL L ψ) = ψ := by
    intro L ψ hS_all
    have hEP_state : ∀ (n : ℕ) (hn : n ≤ L) (s : Fin L → Fin d),
        (∑ s' : Fin L → Fin d,
          (∏ k : Fin L, if k.val < n then (E * P) (s k) (s' k)
                        else if s k = s' k then 1 else 0) * ψ s') = ψ s := by
      intro n
      induction n with
      | zero =>
        intro _ s
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'
          have hex : ∃ k : Fin L, s k ≠ s' k := by
            by_contra hall; push Not at hall; exact hs' (funext hall).symm
          rcases hex with ⟨k, hk⟩
          have h0 : (∏ j : Fin L, if j.val < 0 then (E * P) (s j) (s' j)
              else if s j = s' j then 1 else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [h0, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      | succ n ih =>
        intro hn s
        let kn : Fin L := ⟨n, by omega⟩
        have hstep : ∀ s' : Fin L → Fin d,
            (∏ k : Fin L, if k.val < n + 1 then (E * P) (s k) (s' k)
                          else if s k = s' k then 1 else 0) =
            (E * P) (s kn) (s' kn) *
              (∏ k ∈ Finset.univ.erase kn,
                if k.val < n then (E * P) (s k) (s' k)
                else if s k = s' k then 1 else 0) := by
          intro s'
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kn)]
          congr 1
          · simp [kn]
          · refine Finset.prod_congr rfl fun k hk => ?_
            have hne : k.val ≠ n := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
            have hiff : k.val < n + 1 ↔ k.val < n := by omega
            simp [hiff]
        have hrew : (∑ s' : Fin L → Fin d,
            (∏ k : Fin L, if k.val < n + 1 then (E * P) (s k) (s' k)
                          else if s k = s' k then 1 else 0) * ψ s') =
            ∑ u : Fin L → Fin d,
              (∏ k : Fin L, if k.val < n then (E * P) (s k) (u k)
                            else if s k = u k then 1 else 0) *
              (∑ a : Fin d, (E * P) (s kn) a * ψ (Function.update u kn a)) := by
          let f : (Fin L → Fin d) → ℂ := fun u =>
            ∏ k ∈ Finset.univ.erase kn,
              if k.val < n then (E * P) (s k) (u k) else if s k = u k then 1 else 0
          have hrhs : ∀ u : Fin L → Fin d,
              (∏ k : Fin L, if k.val < n then (E * P) (s k) (u k) else if s k = u k then 1 else 0) =
              (if s kn = u kn then 1 else 0) * f u := by
            intro u
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kn)]
            simp [kn, f]
          simp_rw [hrhs, hstep]
          have hfilt : (∑ u : Fin L → Fin d, (if s kn = u kn then 1 else 0) * f u *
              ∑ a : Fin d, (E * P) (s kn) a * ψ (Function.update u kn a)) =
              ∑ u ∈ Finset.univ.filter (fun u : Fin L → Fin d => u kn = s kn),
                ∑ a : Fin d, (E * P) (s kn) a * f u * ψ (Function.update u kn a) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : u kn = s kn
            · simp only [hu, ↓reduceIte, one_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
            · have hu' : s kn ≠ u kn := fun e => hu e.symm
              simp [hu, hu']
          rw [hfilt, Finset.sum_sigma']
          symm
          refine Finset.sum_bij (fun (p : Σ _ : Fin L → Fin d, Fin d) _ => Function.update p.1 kn p.2)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp₁' : p₁.1 kn = s kn := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
            have hp₂' : p₂.1 kn = s kn := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2
            have h2 : p₁.2 = p₂.2 := by have := congr_fun heq kn; simpa using this
            have h1 : p₁.1 = p₂.1 := by
              funext k
              by_cases hk : k = kn
              · subst hk; rw [hp₁', hp₂']
              · have := congr_fun heq k; simpa [hk] using this
            cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
          · intro s' _
            refine ⟨⟨Function.update s' kn (s kn), s' kn⟩, ?_, ?_⟩
            · rw [Finset.mem_sigma]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩
            · funext k; by_cases hk : k = kn <;> simp [hk]
          · intro ⟨u, a⟩ _
            have hf : f (Function.update u kn a) = f u := by
              refine Finset.prod_congr rfl fun k hk => ?_
              have hne : k ≠ kn := (Finset.mem_erase.mp hk).1
              simp [hne]
            change (E * P) (s kn) a * f u * ψ (Function.update u kn a) =
              (E * P) (s kn) (Function.update u kn a kn) * f (Function.update u kn a) * ψ (Function.update u kn a)
            rw [Function.update_self, hf]
        rw [hrew]
        have hinner : ∀ u : Fin L → Fin d,
            (∑ a : Fin d, (E * P) (s kn) a * ψ (Function.update u kn a)) =
              ψ (Function.update u kn (s kn)) := by
          intro u
          have h := congr_fun (hEP_on_S (fun a => ψ (Function.update u kn a)) (hS_all kn u)) (s kn)
          rw [Matrix.mulVec_mulVec] at h
          simpa [Matrix.mulVec, dotProduct] using h
        simp_rw [hinner]
        have hdrop : (∑ u : Fin L → Fin d,
            (∏ k : Fin L, if k.val < n then (E * P) (s k) (u k) else if s k = u k then 1 else 0) *
              ψ (Function.update u kn (s kn))) =
            ∑ u : Fin L → Fin d,
              (∏ k : Fin L, if k.val < n then (E * P) (s k) (u k) else if s k = u k then 1 else 0) * ψ u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : s kn = u kn
          · have hupd : Function.update u kn (s kn) = u := by
              funext k; by_cases hk : k = kn; subst hk; simp [hu]; simp [hk]
            rw [hupd]
          · have h0 : (∏ k : Fin L, if k.val < n then (E * P) (s k) (u k) else if s k = u k then 1 else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ kn) (by simp [kn, hu])
            rw [h0, zero_mul, zero_mul]
        rw [hdrop]
        exact ih (by omega) s
    ext s
    have hcalc : liftL L (pullL L ψ) s =
        ∑ s' : Fin L → Fin d, (∏ k : Fin L, (E * P) (s k) (s' k)) * ψ s' := by
      simp only [liftL, pullL, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      calc (∑ t : Fin L → Fin m, (∏ k : Fin L, E (s k) (t k)) * ((∏ k : Fin L, P (t k) (s' k)) * ψ s'))
          = (∑ t : Fin L → Fin m, ∏ k : Fin L, E (s k) (t k) * P (t k) (s' k)) * ψ s' := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by rw [← mul_assoc, ← Finset.prod_mul_distrib]
        _ = (∏ k : Fin L, (E * P) (s k) (s' k)) * ψ s' := by
            congr 1; exact (Fintype.prod_sum (fun (k : Fin L) (j : Fin m) => E (s k) j * P j (s' k))).symm
    rw [hcalc]
    simpa [Fin.is_lt] using hEP_state L le_rfl s
  -- Edge preservation for `liftL` and `pullL` using exact background split `sum_split_two`!
  have hlift_edge : ∀ {L : ℕ} {u w : Fin L} (huw : u ≠ w) (φ : QState m (Fin L)),
      SatisfiesEdgeQ (opKerQ hS) u w φ → SatisfiesEdgeQ (opKerQ h) u w (liftL L φ) := by
    intro L u w huw φ hsat s
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : sliceQ (liftL L φ) u w s = 0 := by
        ext ⟨a, b⟩
        simp only [sliceQ, liftL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        exact Fin.elim0 (t u)
      rw [h0]; exact (opKerQ h).zero_mem
    · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      let extendBg (bg : { k : Fin L // k ≠ u ∧ k ≠ w } → Fin m) : Fin L → Fin m :=
        fun k => if h1 : k = u then i0 else if h2 : k = w then i0 else bg ⟨k, h1, h2⟩
      have hslice : sliceQ (liftL L φ) u w s =
          ∑ bg : { k : Fin L // k ≠ u ∧ k ≠ w } → Fin m,
            (∏ k : { k : Fin L // k ≠ u ∧ k ≠ w }, E (s k.val) (bg k)) •
              (E2 *ᵥ sliceQ φ u w (extendBg bg)) := by
        ext ⟨a, b⟩
        simp only [sliceQ, liftL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, E2, Matrix.of_apply]
        rw [sum_split_two huw]
        refine Finset.sum_congr rfl fun bg _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => ?_
        let t' : Fin L → Fin m := fun k =>
          if h1 : k = u then p1 else if h2 : k = w then p2 else bg ⟨k, h1, h2⟩
        have ht'_eq : t' = setTwoQ (extendBg bg) u w p1 p2 := by
          funext k; simp only [t', setTwoQ, extendBg]
          split_ifs <;> rfl
        have hprod_split :
            (∏ k : Fin L, E (setTwoQ s u w a b k) (t' k)) =
              (∏ k : { k : Fin L // k ≠ u ∧ k ≠ w }, E (s k.val) (bg k)) * (E a p1 * E b p2) := by
          have hu_mem : u ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ u
          have hw_mem : w ∈ (Finset.univ : Finset (Fin L)).erase u :=
            Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
          rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hw_mem]
          have htu : E (setTwoQ s u w a b u) (t' u) = E a p1 := by simp [t', setTwoQ]
          have htw : E (setTwoQ s u w a b w) (t' w) = E b p2 := by simp [t', setTwoQ, huw.symm]
          rw [htu, htw]
          have hrest : (∏ k ∈ (Finset.univ.erase u).erase w, E (setTwoQ s u w a b k) (t' k)) =
              ∏ k : { k : Fin L // k ≠ u ∧ k ≠ w }, E (s k.val) (bg k) := by
            symm
            refine Finset.prod_bij (fun (k : { k : Fin L // k ≠ u ∧ k ≠ w }) _ => k.val)
              (fun k _ => Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩)
              (fun k₁ _ k₂ _ he => Subtype.ext he)
              (fun k hk => ⟨⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩,
                Finset.mem_univ _, rfl⟩)
              (fun k _ => by simp [setTwoQ, t', k.2.1, k.2.2])
          rw [hrest]; ring
        dsimp only
        have hfun : (fun k => if h1 : k = u then p1 else if h2 : k = w then p2 else bg ⟨k, h1, h2⟩) =
            setTwoQ (extendBg bg) u w p1 p2 := ht'_eq
        rw [hprod_split, hfun]; ring
      rw [hslice]
      exact Submodule.sum_mem _ fun bg _ =>
        (opKerQ h).smul_mem _ (by have h1 := hsat (extendBg bg); rw [hkerS] at h1; exact h1)
  have hpull_edge : ∀ {L : ℕ} {u w : Fin L} (huw : u ≠ w) (ψ : QState d (Fin L)),
      SatisfiesEdgeQ (opKerQ h) u w ψ → SatisfiesEdgeQ (opKerQ hS) u w (pullL L ψ) := by
    intro L u w huw ψ hsat t
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : sliceQ (pullL L ψ) u w t = 0 := by
        ext ⟨i, j⟩
        simp only [sliceQ, pullL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        exact Fin.elim0 (s u)
      rw [h0]; exact (opKerQ hS).zero_mem
    · let a0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
      let extendBg (bg : { k : Fin L // k ≠ u ∧ k ≠ w } → Fin d) : Fin L → Fin d :=
        fun k => if h1 : k = u then a0 else if h2 : k = w then a0 else bg ⟨k, h1, h2⟩
      have hslice : sliceQ (pullL L ψ) u w t =
          ∑ bg : { k : Fin L // k ≠ u ∧ k ≠ w } → Fin d,
            (∏ k : { k : Fin L // k ≠ u ∧ k ≠ w }, P (t k.val) (bg k)) •
              (P2 *ᵥ sliceQ ψ u w (extendBg bg)) := by
        ext ⟨i, j⟩
        simp only [sliceQ, pullL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, P2, Matrix.of_apply]
        rw [sum_split_two huw]
        refine Finset.sum_congr rfl fun bg _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
        let s' : Fin L → Fin d := fun k =>
          if h1 : k = u then a else if h2 : k = w then b else bg ⟨k, h1, h2⟩
        have hs'_eq : s' = setTwoQ (extendBg bg) u w a b := by
          funext k; simp only [s', setTwoQ, extendBg]; split_ifs <;> rfl
        have hprod_split :
            (∏ k : Fin L, P (setTwoQ t u w i j k) (s' k)) =
              (∏ k : { k : Fin L // k ≠ u ∧ k ≠ w }, P (t k.val) (bg k)) * (P i a * P j b) := by
          have hu_mem : u ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ u
          have hw_mem : w ∈ (Finset.univ : Finset (Fin L)).erase u :=
            Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
          rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hw_mem]
          have hsu : P (setTwoQ t u w i j u) (s' u) = P i a := by simp [s', setTwoQ]
          have hsw : P (setTwoQ t u w i j w) (s' w) = P j b := by simp [s', setTwoQ, huw.symm]
          rw [hsu, hsw]
          have hrest : (∏ k ∈ (Finset.univ.erase u).erase w, P (setTwoQ t u w i j k) (s' k)) =
              ∏ k : { k : Fin L // k ≠ u ∧ k ≠ w }, P (t k.val) (bg k) := by
            symm
            refine Finset.prod_bij (fun (k : { k : Fin L // k ≠ u ∧ k ≠ w }) _ => k.val)
              (fun k _ => Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩)
              (fun k₁ _ k₂ _ he => Subtype.ext he)
              (fun k hk => ⟨⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩,
                Finset.mem_univ _, rfl⟩)
              (fun k _ => by simp [setTwoQ, s', k.2.1, k.2.2])
          rw [hrest]; ring
        dsimp only
        have hfun : (fun k => if h1 : k = u then a else if h2 : k = w then b else bg ⟨k, h1, h2⟩) =
            setTwoQ (extendBg bg) u w a b := hs'_eq
        rw [hprod_split, hfun]; ring
      rw [hslice]
      refine Submodule.sum_mem _ fun bg _ => (opKerQ hS).smul_mem _ ?_
      rw [hkerS]
      change E2 *ᵥ (P2 *ᵥ sliceQ ψ u w (extendBg bg)) ∈ opKerQ h
      have hmem := hsat (extendBg bg)
      rw [hE2P2_on_SS _ (hsub hmem)]
      exact hmem
  -- Any state `ψ ∈ GroundSpace1DOpenQ h L` (or periodic) for `L ≥ 2` has every single-site slice in `S`.
  have hsite_in_S_open : ∀ {L : ℕ} (hL : 2 ≤ L) (ψ : QState d (Fin L)),
      (∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ ψ = 0) →
      ∀ (k : Fin L) (t : Fin L → Fin d), (fun a => ψ (Function.update t k a)) ∈ S := by
    intro L hL ψ hsat k t
    by_cases hk : k.val + 1 < L
    · have hne : k ≠ ⟨k.val + 1, hk⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hmem := hsub (((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat k hk)) t)
      have h1 := ((mem_tensorSubspace_iff_slices S S _).mp hmem).1 (t ⟨k.val + 1, hk⟩)
      have heq : (fun a => sliceQ ψ k ⟨k.val + 1, hk⟩ t (a, t ⟨k.val + 1, hk⟩)) =
          (fun a => ψ (Function.update t k a)) := by
        funext a; simp only [sliceQ]; congr 1; funext j
        simp only [setTwoQ, Function.update]
        split_ifs with h1' h2'
        · subst h1'; simp
        · rw [h2']
        · rfl
      rwa [heq] at h1
    · have hkpos : 0 < k.val := by omega
      let k' : Fin L := ⟨k.val - 1, by omega⟩
      have hk' : k'.val + 1 < L := by dsimp [k']; omega
      have hk_eq : (⟨k'.val + 1, hk'⟩ : Fin L) = k := Fin.ext (by dsimp [k']; omega)
      have hne : k' ≠ k := by intro e; have := congr_arg Fin.val e; dsimp [k'] at this; omega
      have hsat' : applyTwoSiteQ h k' k ψ = 0 := by rw [← hk_eq]; exact hsat k' hk'
      have hmem := hsub (((applyTwoSiteQ_eq_zero_iff h hne ψ).mp hsat') t)
      have h2 := ((mem_tensorSubspace_iff_slices S S _).mp hmem).2 (t k')
      have heq : (fun b => sliceQ ψ k' k t (t k', b)) = (fun b => ψ (Function.update t k b)) := by
        funext b; simp only [sliceQ]; congr 1; funext j
        simp only [setTwoQ, Function.update]
        by_cases hj1 : j = k'
        · subst hj1; simp [hne]
        · by_cases hj2 : j = k
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      rwa [heq] at h2
  -- Assemble all conclusions!
  refine ⟨hS, hker_dim, ?_, ?_, ?_, ?_⟩
  · intro L hL
    let eG : GroundSpace1DOpenQ hS L ≃ₗ[ℂ] GroundSpace1DOpenQ h L :=
      { toFun := fun φ => ⟨liftL L φ.val, fun i hi => by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff h hne]
          exact hlift_edge hne φ.val ((applyTwoSiteQ_eq_zero_iff hS hne φ.val).mp (φ.2 i hi))⟩
        invFun := fun ψ => ⟨pullL L ψ.val, fun i hi => by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff hS hne]
          exact hpull_edge hne ψ.val ((applyTwoSiteQ_eq_zero_iff h hne ψ.val).mp (ψ.2 i hi))⟩
        left_inv := fun φ => Subtype.ext (hpull_lift L φ.val)
        right_inv := fun ψ => Subtype.ext (hlift_pull L ψ.val (hsite_in_S_open hL ψ.val ψ.2))
        map_add' := fun φ₁ φ₂ => Subtype.ext ((liftL L).map_add φ₁.val φ₂.val)
        map_smul' := fun c φ => Subtype.ext ((liftL L).map_smul c φ.val) }
    exact eG.finrank_eq
  · intro L ⟨φ, hφ, hsat⟩
    refine ⟨liftL L φ, fun h0 => hφ (by rw [← hpull_lift L φ, h0, map_zero]), fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    exact hlift_edge hne φ ((applyTwoSiteQ_eq_zero_iff hS hne φ).mp (hsat i hi))
  · intro L hL
    constructor
    · rintro ⟨φ, hφ, hsat⟩
      refine ⟨liftL L φ, fun h0 => hφ (by rw [← hpull_lift L φ, h0, map_zero]), fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff h hne]
      exact hlift_edge hne φ ((applyTwoSiteQ_eq_zero_iff hS hne φ).mp (hsat i hi))
    · rintro ⟨ψ, hψ, hsat⟩
      refine ⟨pullL L ψ, fun h0 => hψ (by
        rw [← hlift_pull L ψ (hsite_in_S_open hL ψ hsat), h0, map_zero]), fun i hi => ?_⟩
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff hS hne]
      exact hpull_edge hne ψ ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hsat i hi))
  · intro L hL
    have hLpos : 0 < L := by omega
    have hne_mod : ∀ i : Fin L, i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ := by
      intro i e; have hv := congr_arg Fin.val e; simp only at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.val + 1 = L := by omega
        rw [heq, Nat.mod_self] at hv; omega
    constructor
    · rintro ⟨φ, hφ, hsat⟩
      refine ⟨liftL L φ, fun h0 => hφ (by rw [← hpull_lift L φ, h0, map_zero]), fun i => ?_⟩
      rw [applyTwoSiteQ_eq_zero_iff h (hne_mod i)]
      exact hlift_edge (hne_mod i) φ ((applyTwoSiteQ_eq_zero_iff hS (hne_mod i) φ).mp (hsat i))
    · rintro ⟨ψ, hψ, hsat⟩
      have hopen : ∀ (i : Fin L) (hi : i.val + 1 < L), applyTwoSiteQ h i ⟨i.val + 1, hi⟩ ψ = 0 := by
        intro i hi
        have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        rw [← hmod]; exact hsat i
      refine ⟨pullL L ψ, fun h0 => hψ (by
        rw [← hlift_pull L ψ (hsite_in_S_open hL ψ hopen), h0, map_zero]), fun i => ?_⟩
      rw [applyTwoSiteQ_eq_zero_iff hS (hne_mod i)]
      exact hpull_edge (hne_mod i) ψ ((applyTwoSiteQ_eq_zero_iff h (hne_mod i) ψ).mp (hsat i))


/-! ### Part 2: Universal Dimension-1 Plateau Theorem & Exact Cutoffs for `dim K = 0, 1` -/

/-- If a nonzero `L`-qudit tensor `Φ` and nonzero `w` satisfy `Φ ⊗ w = x ⊗ Φ`, then
    `Φ = c • x^{⊗ L}` with `c ≠ 0` and `x ≠ 0`. -/
lemma tensor_shift_eq_imp_pow {d : ℕ} :
    ∀ (L : ℕ), 1 ≤ L → ∀ (Φ : QState d (Fin L)) (x w : Qudit d),
      Φ ≠ 0 → w ≠ 0 →
      (∀ s : Fin (L + 1) → Fin d, Φ (Fin.init s) * w (s (Fin.last L)) = x (s 0) * Φ (Fin.tail s)) →
      ∃ c : ℂ, c ≠ 0 ∧ x ≠ 0 ∧ ∀ s : Fin L → Fin d, Φ s = c * ∏ i : Fin L, x (s i)
  | 0, hL, _, _, _, _, _, _ => by omega
  | 1, _, Φ, x, w, hΦ, hw, hshift => by
    have hexw : ∃ b₀ : Fin d, w b₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    rcases hexw with ⟨b₀, hb₀⟩
    let c : ℂ := Φ (fun _ => b₀) / w b₀
    have hΦ_eq : ∀ s : Fin 1 → Fin d, Φ s = c * ∏ i : Fin 1, x (s i) := by
      intro s
      have hs := hshift (Fin.snoc s b₀)
      have hinit : Fin.init (Fin.snoc (α := fun _ => Fin d) s b₀) = s := by simp
      have hlast : (Fin.snoc (α := fun _ => Fin d) s b₀) (Fin.last 1) = b₀ :=
        Fin.snoc_last (α := fun _ => Fin d) b₀ s
      have h0 : (Fin.snoc (α := fun _ => Fin d) s b₀) 0 = s 0 :=
        Fin.snoc_castSucc (α := fun _ => Fin d) b₀ s 0
      have htail : Fin.tail (Fin.snoc (α := fun _ => Fin d) s b₀) = fun _ : Fin 1 => b₀ := by
        funext i; fin_cases i
        exact Fin.snoc_last (α := fun _ => Fin d) b₀ s
      rw [hinit, hlast, h0, htail] at hs
      have hdiv : Φ s = (Φ (fun _ => b₀) / w b₀) * x (s 0) := by
        field_simp [hb₀]; linear_combination hs
      simpa [c, Fin.prod_univ_one] using hdiv
    have hc : c ≠ 0 := by
      intro hc0; apply hΦ; ext s; simp [hΦ_eq s, hc0]
    have hx : x ≠ 0 := by
      intro hx0; apply hΦ; ext s; rw [hΦ_eq s, hx0]; simp
    exact ⟨c, hc, hx, hΦ_eq⟩
  | L + 2, _, Φ, x, w, hΦ, hw, hshift => by
    have hexw : ∃ c₀ : Fin d, w c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    rcases hexw with ⟨c₀, hc₀⟩
    let Φ' : QState d (Fin (L + 1)) := fun t => Φ (Fin.snoc t c₀) / w c₀
    have hΦ_fact : ∀ s : Fin (L + 2) → Fin d, Φ s = x (s 0) * Φ' (Fin.tail s) := by
      intro s
      have hs := hshift (Fin.snoc s c₀)
      have hinit : Fin.init (Fin.snoc (α := fun _ => Fin d) s c₀) = s := by simp
      have hlast : (Fin.snoc (α := fun _ => Fin d) s c₀) (Fin.last (L + 2)) = c₀ :=
        Fin.snoc_last (α := fun _ => Fin d) c₀ s
      have h0 : (Fin.snoc (α := fun _ => Fin d) s c₀) 0 = s 0 :=
        Fin.snoc_castSucc (α := fun _ => Fin d) c₀ s 0
      have htail : Fin.tail (Fin.snoc (α := fun _ => Fin d) s c₀) = Fin.snoc (Fin.tail s) c₀ := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.tail, Fin.snoc_last]
        · intro j
          simp only [Fin.tail, Fin.snoc_castSucc]
          have h1 : j.castSucc.succ = j.succ.castSucc := rfl
          rw [h1, Fin.snoc_castSucc]
      rw [hinit, hlast, h0, htail] at hs
      dsimp only [Φ']
      field_simp [hc₀]
      linear_combination hs
    have hx : x ≠ 0 := by
      intro hx0; apply hΦ; ext s; rw [hΦ_fact s, hx0]; simp
    have hΦ' : Φ' ≠ 0 := by
      intro h0; apply hΦ; ext s; rw [hΦ_fact s, h0]; simp
    have hexx : ∃ a₀ : Fin d, x a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hexx with ⟨a₀, ha₀⟩
    have hshift' : ∀ u : Fin (L + 2) → Fin d,
        Φ' (Fin.init u) * w (u (Fin.last (L + 1))) = x (u 0) * Φ' (Fin.tail u) := by
      intro u
      have hs := hshift (Fin.cons a₀ u)
      have hinit : Fin.init (Fin.cons (α := fun _ => Fin d) a₀ u) = Fin.cons (α := fun _ => Fin d) a₀ (Fin.init u) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      have hlast : (Fin.cons (α := fun _ => Fin d) a₀ u) (Fin.last (L + 2)) = u (Fin.last (L + 1)) := by
        change (Fin.cons (α := fun _ => Fin d) a₀ u) (Fin.last (L + 1)).succ = u (Fin.last (L + 1))
        simp
      have h0 : (Fin.cons (α := fun _ => Fin d) a₀ u) 0 = a₀ := by simp
      have htail : Fin.tail (Fin.cons (α := fun _ => Fin d) a₀ u) = u := by simp
      rw [hinit, hlast, h0, htail] at hs
      rw [hΦ_fact (Fin.cons (α := fun _ => Fin d) a₀ (Fin.init u)), Fin.cons_zero, Fin.tail_cons, hΦ_fact u] at hs
      exact mul_left_cancel₀ ha₀ (by linear_combination hs)
    obtain ⟨c, hc, hx', hΦ'_eq⟩ :=
      tensor_shift_eq_imp_pow (L + 1) (by omega) Φ' x w hΦ' hw hshift'
    refine ⟨c, hc, hx', fun s => ?_⟩
    rw [hΦ_fact s, hΦ'_eq (Fin.tail s)]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

/-- Helper: fixing the last site of a state in `GroundSpace1DOpenQ h (L + 1)` gives a state in
    `GroundSpace1DOpenQ h L`. -/
lemma snoc_mem_groundSpace1DOpenQ {d L : ℕ} {h : TwoQuditOp d}
    {ψ : QState d (Fin (L + 1))} (hψ : ψ ∈ GroundSpace1DOpenQ h (L + 1)) (c : Fin d) :
    (fun t : Fin L → Fin d => ψ (Fin.snoc t c)) ∈ GroundSpace1DOpenQ h L := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hne' : i.castSucc ≠ (⟨i.val + 1, hi⟩ : Fin L).castSucc := fun e => hne (Fin.castSucc_inj.mp e)
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  have hsat := (applyTwoSiteQ_eq_zero_iff h hne' ψ).mp (hψ i.castSucc (by simp))
  intro t
  have hslice : sliceQ (fun u => ψ (Fin.snoc u c)) i ⟨i.val + 1, hi⟩ t =
      sliceQ ψ i.castSucc (⟨i.val + 1, hi⟩ : Fin L).castSucc (Fin.snoc t c) := by
    ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext j
    refine Fin.lastCases ?_ ?_ j
    · have h1 : Fin.last L ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      have h2 : Fin.last L ≠ (⟨i.val + 1, by omega⟩ : Fin (L + 1)) := by
        intro e; have := congr_arg Fin.val e; simp at this; omega
      simp [Fin.snoc_last, setTwoQ, h1, h2]
    · intro k; simp only [Fin.snoc_castSucc, setTwoQ, Fin.castSucc_inj]
  rw [hslice]; exact hsat (Fin.snoc t c)

/-- Helper: fixing the first site of a state in `GroundSpace1DOpenQ h (L + 1)` gives a state in
    `GroundSpace1DOpenQ h L`. -/
lemma cons_mem_groundSpace1DOpenQ {d L : ℕ} {h : TwoQuditOp d}
    {ψ : QState d (Fin (L + 1))} (hψ : ψ ∈ GroundSpace1DOpenQ h (L + 1)) (a : Fin d) :
    (fun t : Fin L → Fin d => ψ (Fin.cons a t)) ∈ GroundSpace1DOpenQ h L := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hne' : i.succ ≠ (⟨i.val + 1, hi⟩ : Fin L).succ := fun e => hne (Fin.succ_inj.mp e)
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  have hi' : i.succ.val + 1 < L + 1 := by simp; omega
  have hsucc_eq : (⟨i.succ.val + 1, hi'⟩ : Fin (L + 1)) = (⟨i.val + 1, hi⟩ : Fin L).succ :=
    Fin.ext (by simp)
  have hsat := (applyTwoSiteQ_eq_zero_iff h hne' ψ).mp (by rw [← hsucc_eq]; exact hψ i.succ hi')
  intro t
  have hslice : sliceQ (fun u => ψ (Fin.cons a u)) i ⟨i.val + 1, hi⟩ t =
      sliceQ ψ i.succ (⟨i.val + 1, hi⟩ : Fin L).succ (Fin.cons a t) := by
    ext ⟨p, q⟩; simp only [sliceQ]; congr 1; funext j
    refine Fin.cases ?_ ?_ j
    · have h1 : (0 : Fin (L + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have h2 : (0 : Fin (L + 1)) ≠ (⟨i.val + 1, hi⟩ : Fin L).succ := (Fin.succ_ne_zero _).symm
      simp [Fin.cons_zero, setTwoQ, h1, h2]
    · intro k; simp only [Fin.cons_succ, setTwoQ, Fin.succ_inj]
  rw [hslice]; exact hsat (Fin.cons a t)

/-- **Universal Dimension-1 Plateau Theorem (all `d ≥ 1`, all `L ≥ 2`)**:
    If `dim_ℂ GroundSpace1DOpenQ h L = 1` and `IsFF1DOpenQ h (L + 1)`, then there exists a nonzero
    single-qudit vector `x : Qudit d` with `x ⊗ x ∈ opKerQ h`. -/
theorem dim_groundSpace_eq_one_plateau {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 1)
    (hff : IsFF1DOpenQ h (L + 1)) :
    ∃ x : Qudit d, x ≠ 0 ∧ tensorVecQ x x ∈ opKerQ h := by
  classical
  let b : Module.Basis (Fin 1) ℂ (GroundSpace1DOpenQ h L) :=
    Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h L) hdim
  let Φ : QState d (Fin L) := (b 0).val
  have hΦ_ne : Φ ≠ 0 := fun h0 => b.ne_zero 0 (Subtype.ext h0)
  have hspan : ∀ φ ∈ GroundSpace1DOpenQ h L, ∃ c : ℂ, φ = c • Φ := by
    intro φ hφ
    refine ⟨b.repr ⟨φ, hφ⟩ 0, ?_⟩
    have h1 := (b.sum_repr ⟨φ, hφ⟩).symm
    rw [Fin.sum_univ_one] at h1
    exact congr_arg Subtype.val h1
  rcases hff with ⟨Ψ, hΨ, hsatΨ⟩
  have hΨ_mem : Ψ ∈ GroundSpace1DOpenQ h (L + 1) := hsatΨ
  have hright : ∀ c : Fin d, ∃ α : ℂ, (fun t => Ψ (Fin.snoc t c)) = α • Φ :=
    fun c => hspan _ (snoc_mem_groundSpace1DOpenQ hΨ_mem c)
  have hleft : ∀ a : Fin d, ∃ β : ℂ, (fun t => Ψ (Fin.cons a t)) = β • Φ :=
    fun a => hspan _ (cons_mem_groundSpace1DOpenQ hΨ_mem a)
  choose w hw_eq using hright
  choose x hx_eq using hleft
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hΨ; ext s
    have h1 := congr_fun (hw_eq (s (Fin.last L))) (Fin.init s)
    rw [Fin.snoc_init_self, hw0] at h1
    simpa using h1
  have hshift : ∀ s : Fin (L + 1) → Fin d,
      Φ (Fin.init s) * w (s (Fin.last L)) = x (s 0) * Φ (Fin.tail s) := by
    intro s
    have h1 := congr_fun (hw_eq (s (Fin.last L))) (Fin.init s)
    have h2 := congr_fun (hx_eq (s 0)) (Fin.tail s)
    rw [Fin.snoc_init_self] at h1
    rw [Fin.cons_self_tail] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [mul_comm (Φ (Fin.init s)), ← h1, h2]
  obtain ⟨c, hc, hx, hΦ_eq⟩ := tensor_shift_eq_imp_pow L (by omega) Φ x w hΦ_ne hw_ne hshift
  have hexx : ∃ a₀ : Fin d, x a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rcases hexx with ⟨a₀, ha₀⟩
  let i0 : Fin L := ⟨0, by omega⟩
  let i1 : Fin L := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
  have hsat0 := ((applyTwoSiteQ_eq_zero_iff h hne Φ).mp ((b 0).2 i0 (by dsimp [i0]; omega))) (fun _ => a₀)
  have hslice : sliceQ Φ i0 i1 (fun _ => a₀) = (c * x a₀ ^ (L - 2)) • tensorVecQ x x := by
    have hΦ_prod : Φ = c • prodStateQ (fun _ : Fin L => x) := by
      ext s; simpa [prodStateQ] using hΦ_eq s
    have h1 : sliceQ Φ i0 i1 (fun _ => a₀) = c • sliceQ (prodStateQ (fun _ : Fin L => x)) i0 i1 (fun _ => a₀) := by
      ext p; simp [sliceQ, hΦ_prod]
    rw [h1, sliceQ_prodStateQ _ hne, smul_smul]
    congr 1
    have hcard : ((Finset.univ.erase i0).erase i1).card = L - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.prod_const, hcard]
  rw [hslice] at hsat0
  have hcoeff : c * x a₀ ^ (L - 2) ≠ 0 := mul_ne_zero hc (pow_ne_zero _ ha₀)
  refine ⟨x, hx, ?_⟩
  have hsmul := (opKerQ h).smul_mem (c * x a₀ ^ (L - 2))⁻¹ hsat0
  rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsmul

/-- Corollary of Dimension-1 Plateau: `dim G_L = 1 ∧ IsFF1DOpenQ h (L + 1)` implies FF for ALL
    open chains `M` and ALL periodic rings `M ≥ 2`. -/
theorem dim_groundSpace_eq_one_plateau_ff {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (GroundSpace1DOpenQ h L) = 1)
    (hff : IsFF1DOpenQ h (L + 1)) :
    (∀ M : ℕ, IsFF1DOpenQ h M) ∧ (∀ M : ℕ, 2 ≤ M → IsFF1DPeriodicQ h M) := by
  obtain ⟨x, hx, hmem⟩ := dim_groundSpace_eq_one_plateau hL h hdim hff
  exact ⟨isFF1DOpenQ_of_tensorSelf_mem hx hmem, isFF1DPeriodicQ_of_tensorSelf_mem hx hmem⟩

/-- **Exact Cutoff for `dim K = 0` (`rank = d^2`, qutrit `r = 9`, all `d ≥ 1`)**: cutoff `= 2`. -/
theorem cutoff_1d_open_dimK_zero {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (opKerQ h) = 0) (h2 : IsFF1DOpenQ h 2) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  exfalso
  rw [isFF1DOpenQ_iff_finrank_pos, finrank_groundSpace1DOpenQ_two_eq_opKerQ] at h2
  omega

/-- Sharpness for `dim K = 0` (`rank = d^2`, all `d ≥ 1`): `h = I` is PSD, rank `d^2`, FF at `L = 1`,
    frustrated at `L = 2`. -/
theorem cutoff_1d_open_dimK_zero_sharp {d : ℕ} (hd : 1 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d ∧
      IsFF1DOpenQ h 1 ∧ ¬ IsFF1DOpenQ h 2 := by
  let h : TwoQuditOp d := diagOpQ (fun _ _ => false)
  have hker0 : opKerQ h = ⊥ := by
    ext v; simp [h, mem_opKerQ_diagOpQ_iff]; constructor
    · intro hv; ext ⟨a, b⟩; exact hv a b
    · intro hv; rw [hv]; intro a b; rfl
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    rw [hker0, finrank_bot] at h1; omega
  refine ⟨h, posSemidef_diagOpQ _, hrk, ?_, ?_⟩
  · rw [isFF1DOpenQ_diag_iff]
    exact ⟨fun _ => ⟨0, hd⟩, fun i hi => by omega⟩
  · rw [isFF1DOpenQ_diag_iff]
    rintro ⟨w, hw⟩
    have := hw 0 (by omega)
    simp at this

/-- **Exact Cutoff for `dim K ≤ 1` (`rank ≥ d^2 - 1`, qutrit `r = 8`, all `d ≥ 1`)**: cutoff `= 3`
    (and even implies 1D periodic FF for all `L ≥ 2`!). -/
theorem cutoff_1d_open_dimK_le_one {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (opKerQ h) ≤ 1) (h3 : IsFF1DOpenQ h 3) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧ (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) := by
  have h2 : IsFF1DOpenQ h 2 := isFF1DOpenQ_mono (by omega) h3
  rw [isFF1DOpenQ_iff_finrank_pos, finrank_groundSpace1DOpenQ_two_eq_opKerQ] at h2
  have hdim1 : Module.finrank ℂ (GroundSpace1DOpenQ h 2) = 1 := by
    rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ]; omega
  exact dim_groundSpace_eq_one_plateau_ff le_rfl h hdim1 h3

/-- Sharpness for `dim K = 1` (`rank = d^2 - 1`, all `d ≥ 2`, including qutrit `r = 8`):
    the single directed edge `0 → 1` is PSD, rank `d^2 - 1`, FF at `L = 2`, frustrated at `L = 3`. -/
theorem cutoff_1d_open_dimK_one_sharp {d : ℕ} (hd : 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d - 1 ∧
      IsFF1DOpenQ h 2 ∧ ¬ IsFF1DOpenQ h 3 := by
  let adj : Fin d → Fin d → Bool := fun a b => decide (a.val = 0 ∧ b.val = 1)
  let h : TwoQuditOp d := diagOpQ adj
  let e01 : TwoQudit d := Pi.single (⟨0, by omega⟩, ⟨1, by omega⟩) 1
  have hker : opKerQ h = Submodule.span ℂ {e01} := by
    ext v
    rw [mem_opKerQ_diagOpQ_iff, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v (⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      ext ⟨a, b⟩
      by_cases hab : a.val = 0 ∧ b.val = 1
      · have ha : a = ⟨0, by omega⟩ := Fin.ext hab.1
        have hb : b = ⟨1, by omega⟩ := Fin.ext hab.2
        rw [ha, hb]; simp [e01]
      · have hne : (a, b) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) := by
          intro e; apply hab
          exact ⟨congr_arg (fun p => p.1.val) e, congr_arg (fun p => p.2.val) e⟩
        have hfalse : adj a b = false := by simp only [adj, decide_eq_false_iff_not]; exact hab
        simp [e01, hne, hv a b hfalse]
    · rintro ⟨c, rfl⟩ a b hab
      simp only [adj, decide_eq_false_iff_not] at hab
      have hne : (a, b) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) := by
        intro e; apply hab
        exact ⟨congr_arg (fun p => p.1.val) e, congr_arg (fun p => p.2.val) e⟩
      simp [e01, hne]
  have he01_ne : e01 ≠ 0 := by
    intro h0; have := congr_fun h0 (⟨0, by omega⟩, ⟨1, by omega⟩); simp [e01] at this
  have hdimK : Module.finrank ℂ (opKerQ h) = 1 := by
    rw [hker, finrank_span_singleton he01_ne]
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d - 1 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have : 1 ≤ d * d := by nlinarith
    omega
  refine ⟨h, posSemidef_diagOpQ adj, hrk, ?_, ?_⟩
  · rw [isFF1DOpenQ_diag_iff]
    refine ⟨fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun i hi => ?_⟩
    have hi0 : i.val = 0 := by omega
    simp [adj, hi0]
  · rw [isFF1DOpenQ_diag_iff]
    rintro ⟨w, hw⟩
    have h01 := hw 0 (by omega)
    have h12 := hw 1 (by omega)
    have h1eq : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 3) = 1 := rfl
    rw [h1eq] at h01
    simp only [adj, decide_eq_true_eq] at h01 h12
    omega


/-! ### Part 3: Universal Twisted-Associative Plateau Theorem (all `d ≥ 1`) -/

section TwistedAssoc

variable {d : ℕ}

/-- Prepend a single-qudit vector `x` to an `L`-site tensor in `QState d (Fin L)`. -/
def mulLQ {L : ℕ} (x : Qudit d) : QState d (Fin L) →ₗ[ℂ] QState d (Fin (L + 1)) where
  toFun φ s := x (s 0) * φ (Fin.tail s)
  map_add' φ₁ φ₂ := by ext s; simp [mul_add]
  map_smul' c φ := by ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Append a single-qudit vector `y` to an `L`-site tensor in `QState d (Fin L)`. -/
def mulRQ {L : ℕ} (y : Qudit d) : QState d (Fin L) →ₗ[ℂ] QState d (Fin (L + 1)) where
  toFun φ s := φ (Fin.init s) * y (s (Fin.last L))
  map_add' φ₁ φ₂ := by ext s; simp [add_mul]
  map_smul' c φ := by ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma mulLQ_mem_quadIdeal {L : ℕ} (R : Submodule ℂ (TwoQudit d)) (x : Qudit d)
    {v : QState d (Fin L)} (hv : v ∈ QuadIdeal R L) :
    mulLQ x v ∈ QuadIdeal R (L + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, t, r, hr, rfl⟩
    have hexp : mulLQ x (embedRelQ i hi t r) =
        ∑ a : Fin d, x a • embedRelQ i.succ (by simp; omega) (Fin.cons a t) r := by
      ext s
      simp only [mulLQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, embedRelQ]
      rw [Finset.sum_eq_single (s 0)]
      · have hiff : (∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → Fin.tail s k = t k) ↔
            (∀ k : Fin (L + 1), k ≠ i.succ → k ≠ ⟨i.succ.val + 1, by simp; omega⟩ →
              s k = Fin.cons (α := fun _ => Fin d) (s 0) t k) := by
          constructor
          · intro hall k hk1 hk2
            revert hk1 hk2
            refine Fin.cases ?_ ?_ k
            · intro _ _; simp
            · intro j hk1 hk2
              have hj1 : j ≠ i := fun e => hk1 (congr_arg Fin.succ e)
              have hj2 : j ≠ ⟨i.val + 1, hi⟩ := fun e =>
                hk2 (Fin.ext (by simp [congr_arg Fin.val e]))
              simpa [Fin.tail] using hall j hj1 hj2
          · intro hall j hj1 hj2
            have h1 := hall j.succ (fun e => hj1 (Fin.succ_inj.mp e))
              (fun e => hj2 (Fin.ext (by have := congr_arg Fin.val e; simp at this; omega)))
            simpa [Fin.tail] using h1
        have hs1 : s i.succ = Fin.tail s i := rfl
        have hs2 : s ⟨i.succ.val + 1, by simp; omega⟩ = Fin.tail s ⟨i.val + 1, hi⟩ := rfl
        by_cases hcond : ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → Fin.tail s k = t k
        · rw [if_pos hcond, if_pos (hiff.mp hcond), hs1, hs2]
        · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h)), mul_zero]
      · intro a _ ha
        have hnot : ¬ (∀ k : Fin (L + 1), k ≠ i.succ → k ≠ ⟨i.succ.val + 1, by simp; omega⟩ →
            s k = Fin.cons (α := fun _ => Fin d) a t k) := by
          intro hall
          have h0 := hall 0 (Fin.succ_ne_zero i).symm
            (by intro e; have := congr_arg Fin.val e; simp at this)
          simp only [Fin.cons_zero] at h0
          exact ha h0.symm
        rw [if_neg hnot, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hexp]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, by simp; omega, Fin.cons a t, r, hr, rfl⟩)
  · simp
  · intro u w _ _ hu hw; rw [map_add]; exact Submodule.add_mem _ hu hw
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

lemma mulRQ_mem_quadIdeal {L : ℕ} (R : Submodule ℂ (TwoQudit d)) (y : Qudit d)
    {v : QState d (Fin L)} (hv : v ∈ QuadIdeal R L) :
    mulRQ y v ∈ QuadIdeal R (L + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, t, r, hr, rfl⟩
    have hexp : mulRQ y (embedRelQ i hi t r) =
        ∑ b : Fin d, y b • embedRelQ i.castSucc (by simp) (Fin.snoc t b) r := by
      ext s
      simp only [mulRQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, embedRelQ]
      rw [Finset.sum_eq_single (s (Fin.last L))]
      · have hiff : (∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → Fin.init s k = t k) ↔
            (∀ k : Fin (L + 1), k ≠ i.castSucc → k ≠ ⟨i.castSucc.val + 1, by simp⟩ →
              s k = Fin.snoc (α := fun _ => Fin d) t (s (Fin.last L)) k) := by
          constructor
          · intro hall k hk1 hk2
            revert hk1 hk2
            refine Fin.lastCases ?_ ?_ k
            · intro _ _; simp
            · intro j hk1 hk2
              have hj1 : j ≠ i := fun e => hk1 (congr_arg Fin.castSucc e)
              have hj2 : j ≠ ⟨i.val + 1, hi⟩ := fun e =>
                hk2 (Fin.ext (by simp [congr_arg Fin.val e]))
              simpa [Fin.init] using hall j hj1 hj2
          · intro hall j hj1 hj2
            have h1 := hall j.castSucc (fun e => hj1 (Fin.castSucc_inj.mp e))
              (fun e => hj2 (Fin.ext (by have := congr_arg Fin.val e; simp at this; omega)))
            simpa [Fin.init] using h1
        have hs1 : s i.castSucc = Fin.init s i := rfl
        have hs2 : s ⟨i.castSucc.val + 1, by simp⟩ = Fin.init s ⟨i.val + 1, hi⟩ := rfl
        by_cases hcond : ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → Fin.init s k = t k
        · rw [if_pos hcond, if_pos (hiff.mp hcond), hs1, hs2, mul_comm]
        · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h)), zero_mul, mul_zero]
      · intro b _ hb
        have hnot : ¬ (∀ k : Fin (L + 1), k ≠ i.castSucc → k ≠ ⟨i.castSucc.val + 1, by simp⟩ →
            s k = Fin.snoc (α := fun _ => Fin d) t b k) := by
          intro hall
          have hlast := hall (Fin.last L) (Fin.castSucc_lt_last i).ne'
            (by intro e; have := congr_arg Fin.val e; simp at this; omega)
          simp only [Fin.snoc_last] at hlast
          exact hb hlast.symm
        rw [if_neg hnot, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hexp]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, by simp, Fin.snoc t b, r, hr, rfl⟩)
  · simp
  · intro u w _ _ hu hw; rw [map_add]; exact Submodule.add_mem _ hu hw
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Degree `1 × 1 → 2` multiplication in `QuadAlg R`. -/
def algMul11 (R : Submodule ℂ (TwoQudit d)) : Qudit d →ₗ[ℂ] Qudit d →ₗ[ℂ] QuadAlg R 2 where
  toFun x :=
    { toFun := fun y => (QuadIdeal R 2).mkQ (fun s => x (s 0) * y (s 1))
      map_add' := fun y₁ y₂ => by
        rw [← map_add]; congr 1; ext s; simp [mul_add]
      map_smul' := fun c y => by
        rw [← map_smul]; congr 1; ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← map_add]; congr 1; ext s; simp [add_mul]
  map_smul' c x := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← map_smul]; congr 1; ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Degree `1 × 2 → 3` left multiplication in `QuadAlg R`. -/
def algMulL2 (R : Submodule ℂ (TwoQudit d)) (x : Qudit d) : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 3 :=
  (QuadIdeal R 2).mapQ (QuadIdeal R 3) (mulLQ x) fun _ hv => mulLQ_mem_quadIdeal R x hv

/-- Degree `2 × 1 → 3` right multiplication in `QuadAlg R`. -/
def algMulR2 (R : Submodule ℂ (TwoQudit d)) (y : Qudit d) : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 3 :=
  (QuadIdeal R 2).mapQ (QuadIdeal R 3) (mulRQ y) fun _ hv => mulRQ_mem_quadIdeal R y hv

lemma algMul_assoc (R : Submodule ℂ (TwoQudit d)) (x y w : Qudit d) :
    algMulL2 R x (algMul11 R y w) = algMulR2 R w (algMul11 R x y) := by
  change (QuadIdeal R 3).mkQ (mulLQ x (fun s => y (s 0) * w (s 1))) =
    (QuadIdeal R 3).mkQ (mulRQ w (fun s => x (s 0) * y (s 1)))
  congr 1; ext s
  simp only [mulLQ, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, Fin.tail, Fin.init]
  have h0 : (0 : Fin 3) = Fin.castSucc 0 := rfl
  have h1 : Fin.succ (0 : Fin 2) = Fin.castSucc 1 := rfl
  have h2 : Fin.succ (1 : Fin 2) = Fin.last 2 := rfl
  rw [h0, h1, h2]; ring

lemma algMul11_rel_eq_zero {hd : 1 ≤ d} (R : Submodule ℂ (TwoQudit d)) {r : TwoQudit d} (hr : r ∈ R) :
    ∑ p : Fin d × Fin d, r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1) = 0 := by
  classical
  have hsum : (∑ p : Fin d × Fin d, r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1)) =
      (QuadIdeal R 2).mkQ (embedRelQ (0 : Fin 2) (by decide) (fun _ => ⟨0, hd⟩) r) := by
    simp only [algMul11, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul, ← map_sum]
    congr 1; ext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedRelQ]
    have hall : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, by decide⟩ → s k = ⟨0, hd⟩ := by
      intro k hk0 hk1; fin_cases k
      · exact absurd rfl hk0
      · exact absurd rfl hk1
    rw [if_pos hall]
    rw [Finset.sum_eq_single (s 0, s 1)]
    · simp
    · intro ⟨a, b⟩ _ hne
      by_cases ha : s 0 = a
      · have hb : s 1 ≠ b := fun e => hne (Prod.ext ha.symm e.symm)
        simp [Pi.single_apply, ha, hb]
      · simp [Pi.single_apply, ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨0, by decide, fun _ => ⟨0, hd⟩, r, hr, rfl⟩

/-- **Universal Twisted-Associative Plateau Theorem (all `d ≥ 1`)**:
    If there exists `z : Qudit d` such that left multiplication `algMul11 (rowSpaceQ h) z` is
    bijective (`A_1 ≃ A_2`) and `d ≤ finrank (QuadAlg (rowSpaceQ h) 3)`, then `h` is 1D open
    frustration-free on chains of EVERY length `L`! -/
theorem twisted_assoc_plateau {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (z : Qudit d) (hbij : Function.Bijective (algMul11 (rowSpaceQ h) z))
    (hdim3 : d ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  let eLz : Qudit d ≃ₗ[ℂ] QuadAlg R 2 := LinearEquiv.ofBijective (algMul11 R z) hbij
  have hdim2 : Module.finrank ℂ (QuadAlg R 2) = d := by
    rw [← eLz.finrank_eq]; simp [Qudit]
  -- Step 1: `algMulL2 R z` is surjective (`A_3 = A_2 A_1 = (z A_1) A_1 = z A_2`), hence injective!
  have hsurj : Function.Surjective (algMulL2 R z) := by
    intro q
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) q
    have hφ_exp : φ = ∑ s : Fin 3 → Fin d,
        φ s • mulRQ (Pi.single (s 2) 1) (fun t => (Pi.single (s 0) (1 : ℂ) : Qudit d) (t 0) * (Pi.single (s 1) (1 : ℂ) : Qudit d) (t 1)) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulRQ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t]
      · simp [Fin.init]
      · intro s _ hs
        have hex : ∃ k : Fin 3, t k ≠ s k := by
          by_contra hall; push Not at hall; exact hs (funext hall).symm
        rcases hex with ⟨k, hk⟩
        have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        fin_cases k <;> simp only [h0, h1, h2] at hk <;> simp [Fin.init, Pi.single_apply, hk, hk.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hmem : (QuadIdeal R 3).mkQ φ ∈ LinearMap.range (algMulL2 R z) := by
      rw [hφ_exp, map_sum]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      change algMulR2 R (Pi.single (s 2) 1) (algMul11 R (Pi.single (s 0) 1) (Pi.single (s 1) 1)) ∈ _
      let u := eLz.symm (algMul11 R (Pi.single (s 0) 1) (Pi.single (s 1) 1))
      have hu : algMul11 R z u = algMul11 R (Pi.single (s 0) 1) (Pi.single (s 1) 1) :=
        eLz.apply_symm_apply _
      rw [← hu, ← algMul_assoc]
      exact ⟨algMul11 R u (Pi.single (s 2) 1), rfl⟩
    exact hmem
  have hinj : Function.Injective (algMulL2 R z) := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL2 R z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim2] at hrn
    change d ≤ Module.finrank ℂ (QuadAlg R 3) at hdim3
    omega
  -- Step 2: Define bilinear `starOp x y := eLz⁻¹(x y)` and endomorphism `σ x := starOp x z`.
  let starOp : Qudit d →ₗ[ℂ] Qudit d →ₗ[ℂ] Qudit d :=
    { toFun := fun x => eLz.symm.toLinearMap ∘ₗ algMul11 R x
      map_add' := fun x₁ x₂ => by ext y; simp [map_add]
      map_smul' := fun c x => by ext y; simp [map_smul] }
  let σ : Qudit d →ₗ[ℂ] Qudit d :=
    { toFun := fun x => starOp x z
      map_add' := fun x₁ x₂ => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul] }
  have hstar_z : ∀ y : Qudit d, starOp z y = y := fun y => eLz.symm_apply_apply y
  have hσ_z : σ z = z := hstar_z z
  have hσ_pow_z : ∀ m : ℕ, (σ^[m]) z = z := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hσ_z]
  have htwisted_assoc : ∀ x y w : Qudit d, starOp (starOp x y) w = starOp (σ x) (starOp y w) := by
    intro x y w
    apply eLz.injective
    apply hinj
    have h1 : algMulL2 R z (eLz (starOp (starOp x y) w)) = algMulR2 R w (algMul11 R x y) := by
      change algMulL2 R z (algMul11 R z (starOp (starOp x y) w)) = _
      have heq1 : algMul11 R z (starOp (starOp x y) w) = algMul11 R (starOp x y) w :=
        eLz.apply_symm_apply _
      have heq2 : algMul11 R z (starOp x y) = algMul11 R x y := eLz.apply_symm_apply _
      rw [heq1, algMul_assoc, heq2]
    have h2 : algMulL2 R z (eLz (starOp (σ x) (starOp y w))) = algMulL2 R x (algMul11 R y w) := by
      change algMulL2 R z (algMul11 R z (starOp (σ x) (starOp y w))) = _
      have heq1 : algMul11 R z (starOp (σ x) (starOp y w)) = algMul11 R (σ x) (starOp y w) :=
        eLz.apply_symm_apply _
      have heq2 : algMul11 R z (σ x) = algMul11 R x z := eLz.apply_symm_apply _
      have heq3 : algMul11 R z (starOp y w) = algMul11 R y w := eLz.apply_symm_apply _
      rw [heq1, algMul_assoc, heq2, ← algMul_assoc, heq3]
    rw [h1, h2, algMul_assoc]
  have hσ_hom : ∀ x y : Qudit d, σ (starOp x y) = starOp (σ x) (σ y) :=
    fun x y => htwisted_assoc x y z
  have hσ_pow_hom : ∀ (m : ℕ) (x y : Qudit d), (σ^[m]) (starOp x y) = starOp ((σ^[m]) x) ((σ^[m]) y) := by
    intro m; induction m with
    | zero => intro x y; rfl
    | succ m ih =>
      intro x y
      simp only [Function.iterate_succ_apply', ih, hσ_hom]
  have hσ_pow_lin_add : ∀ (m : ℕ) (x y : Qudit d), (σ^[m]) (x + y) = (σ^[m]) x + (σ^[m]) y := by
    intro m; induction m with
    | zero => intro x y; rfl
    | succ m ih => intro x y; simp only [Function.iterate_succ_apply', ih, map_add]
  have hσ_pow_lin_smul : ∀ (m : ℕ) (c : ℂ) (x : Qudit d), (σ^[m]) (c • x) = c • (σ^[m]) x := by
    intro m; induction m with
    | zero => intro c x; rfl
    | succ m ih => intro c x; simp only [Function.iterate_succ_apply', ih, map_smul]
  have hσ_pow_zero : ∀ m : ℕ, (σ^[m]) 0 = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  -- Step 3: Twisted operators `T m x v = (σ^[m] x) ⋆ v` satisfy `T (m + 1) x (T m y v) = T m (x ⋆ y) v`.
  let T : ℕ → Qudit d →ₗ[ℂ] Qudit d →ₗ[ℂ] Qudit d := fun m =>
    { toFun := fun x => starOp ((σ^[m]) x)
      map_add' := fun x₁ x₂ => by rw [hσ_pow_lin_add, map_add]
      map_smul' := fun c x => by simp [hσ_pow_lin_smul, map_smul] }
  have hT_comp : ∀ (m : ℕ) (x y v : Qudit d), T (m + 1) x (T m y v) = T m (starOp x y) v := by
    intro m x y v
    change starOp ((σ^[m + 1]) x) (starOp ((σ^[m]) y) v) = starOp ((σ^[m]) (starOp x y)) v
    rw [Function.iterate_succ_apply', ← htwisted_assoc, hσ_pow_hom]
  have hT_z : ∀ (m : ℕ) (v : Qudit d), T m z v = v := by
    intro m v; change starOp ((σ^[m]) z) v = v; rw [hσ_pow_z, hstar_z]
  have hT_rel : ∀ (m : ℕ) {r : TwoQudit d} (_hr : r ∈ R) (v : Qudit d),
      ∑ p : Fin d × Fin d, r p • T (m + 1) (Pi.single p.1 1) (T m (Pi.single p.2 1) v) = 0 := by
    intro m r hr v
    simp_rw [hT_comp]
    have hsum : (∑ p : Fin d × Fin d, r p • T m (starOp (Pi.single p.1 1) (Pi.single p.2 1)) v) =
        T m (∑ p : Fin d × Fin d, r p • starOp (Pi.single p.1 1) (Pi.single p.2 1)) v := by
      rw [map_sum]; simp [LinearMap.sum_apply, map_smul]
    rw [hsum]
    have h0 : ∑ p : Fin d × Fin d, r p • starOp (Pi.single p.1 1) (Pi.single p.2 1) = 0 := by
      change ∑ p : Fin d × Fin d, r p • eLz.symm (algMul11 R (Pi.single p.1 1) (Pi.single p.2 1)) = 0
      have h1 : ∑ p : Fin d × Fin d, r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1) = 0 :=
        algMul11_rel_eq_zero (hd := hd) R hr
      have h2 : ∑ p : Fin d × Fin d, eLz.symm (r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1)) =
          eLz.symm (∑ p : Fin d × Fin d, r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1)) :=
        (map_sum eLz.symm _ _).symm
      calc ∑ p : Fin d × Fin d, r p • eLz.symm (algMul11 R (Pi.single p.1 1) (Pi.single p.2 1))
          = ∑ p : Fin d × Fin d, eLz.symm (r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1)) :=
            Finset.sum_congr rfl fun p _ => (map_smul eLz.symm _ _).symm
        _ = eLz.symm (∑ p : Fin d × Fin d, r p • algMul11 R (Pi.single p.1 1) (Pi.single p.2 1)) := h2
        _ = eLz.symm 0 := by rw [h1]
        _ = 0 := map_zero _
    rw [h0, map_zero]; rfl
  -- Step 4: Construct explicit nonzero `ψ_L ∈ GroundSpace1DOpenQ h L` for EVERY `L`!
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hne : (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℂ) : Qudit d) ≠ 0 := by
      intro h0; have := congr_fun h0 ⟨0, hd⟩; simp at this
    have heq : eLz (Pi.single ⟨0, hd⟩ 1) = eLz 0 := by
      change algMul11 R z (Pi.single ⟨0, hd⟩ 1) = algMul11 R z 0
      rw [hz0]; simp [map_zero]
    exact hne (eLz.injective heq)
  have hexz : ∃ a₀ : Fin d, z a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz_ne (funext hall)
  rcases hexz with ⟨a₀, ha₀⟩
  let η : Qudit d →ₗ[ℂ] ℂ :=
    { toFun := fun v => v a₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let evalChain : ∀ L : ℕ, (Fin L → Fin d) → Qudit d := fun L =>
    Nat.recOn L (fun _ => z) fun n rec s => T n (Pi.single (s 0) 1) (rec (Fin.tail s))
  have heval_sum_z : ∀ L : ℕ,
      ∑ s : Fin L → Fin d, (∏ k : Fin L, z (s k)) • evalChain L s = z := by
    intro L
    induction L with
    | zero =>
      dsimp only [evalChain]
      simp [Finset.univ_unique]
    | succ n ih =>
      let eCons : Fin d × (Fin n → Fin d) ≃ (Fin (n + 1) → Fin d) :=
        { toFun := fun ⟨a, t⟩ => Fin.cons a t
          invFun := fun s => (s 0, Fin.tail s)
          left_inv := fun ⟨a, t⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun s => Fin.cons_self_tail s }
      rw [← Fintype.sum_equiv eCons _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hstep : ∀ a : Fin d,
          (∑ t : Fin n → Fin d, (∏ k : Fin (n + 1), z (Fin.cons (α := fun _ => Fin d) a t k)) • evalChain (n + 1) (Fin.cons a t)) =
          z a • T n (Pi.single a 1) z := by
        intro a
        have hrew : ∀ t : Fin n → Fin d,
            (∏ k : Fin (n + 1), z (Fin.cons (α := fun _ => Fin d) a t k)) • evalChain (n + 1) (Fin.cons a t) =
            z a • T n (Pi.single a 1) ((∏ k : Fin n, z (t k)) • evalChain n t) := by
          intro t
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, evalChain, Fin.tail_cons, map_smul, smul_smul]
        simp_rw [hrew, ← Finset.smul_sum, ← map_sum, ih]
      have htot : (∑ a : Fin d, ∑ t : Fin n → Fin d,
            (∏ k : Fin (n + 1), z (eCons (a, t) k)) • evalChain (n + 1) (eCons (a, t))) =
          ∑ a : Fin d, z a • T n (Pi.single a 1) z :=
        Finset.sum_congr rfl fun a _ => hstep a
      rw [htot]
      have hlin : (∑ a : Fin d, z a • T n (Pi.single a 1) z) =
          T n (∑ a : Fin d, z a • Pi.single a (1 : ℂ)) z := by
        rw [map_sum]; simp [LinearMap.sum_apply, map_smul]
      rw [hlin]
      have hz_exp : (∑ a : Fin d, z a • Pi.single a (1 : ℂ)) = z := by
        ext a'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hz_exp, hT_z]
  have heval_rel : ∀ (L : ℕ) (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin d)
      {r : TwoQudit d} (hr : r ∈ R),
      ∑ p : Fin d × Fin d, r p • evalChain L (setTwoQ t i ⟨i.val + 1, hi⟩ p.1 p.2) = 0 := by
    intro L
    induction L with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i hi t r hr
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi
        cases n with
        | zero => simp at hi
        | succ m =>
          have h1 : (⟨(0 : Fin (m + 2)).val + 1, hi⟩ : Fin (m + 2)) = (1 : Fin (m + 2)) :=
            Fin.ext rfl
          have hterm : ∀ p : Fin d × Fin d,
              evalChain (m + 2) (setTwoQ t 0 ⟨(0 : Fin (m + 2)).val + 1, hi⟩ p.1 p.2) =
              T (m + 1) (Pi.single p.1 1) (T m (Pi.single p.2 1) (evalChain m (Fin.tail (Fin.tail t)))) := by
            intro ⟨a, b⟩
            simp only [evalChain]
            have h0 : setTwoQ t 0 ⟨(0 : Fin (m + 2)).val + 1, hi⟩ a b 0 = a := setTwoQ_first t _ _ a b
            have h1' : Fin.tail (setTwoQ t 0 ⟨(0 : Fin (m + 2)).val + 1, hi⟩ a b) 0 = b := by
              change setTwoQ t 0 ⟨(0 : Fin (m + 2)).val + 1, hi⟩ a b ⟨1, by omega⟩ = b
              exact setTwoQ_second t (by intro e; have := congr_arg Fin.val e; simp at this) a b
            have h2' : Fin.tail (Fin.tail (setTwoQ t 0 ⟨(0 : Fin (m + 2)).val + 1, hi⟩ a b)) =
                Fin.tail (Fin.tail t) := by
              funext k
              simp only [Fin.tail, setTwoQ]
              have hk0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
              have hk1 : k.succ.succ ≠ (1 : Fin (m + 2)) := by
                intro e; have := congr_arg Fin.val e; simp at this
              rw [h1]; simp [hk0, hk1]
            rw [h0, h1', h2']
          simp_rw [hterm]
          exact hT_rel m hr (evalChain m (Fin.tail (Fin.tail t)))
      · intro j hi
        have hj : j.val + 1 < n := by simp at hi; omega
        have hterm : ∀ p : Fin d × Fin d,
            evalChain (n + 1) (setTwoQ t j.succ ⟨j.succ.val + 1, hi⟩ p.1 p.2) =
            T n (Pi.single (t 0) 1) (evalChain n (setTwoQ (Fin.tail t) j ⟨j.val + 1, hj⟩ p.1 p.2)) := by
          intro ⟨a, b⟩
          simp only [evalChain]
          have h0 : setTwoQ t j.succ ⟨j.succ.val + 1, hi⟩ a b 0 = t 0 := by
            have hn1 : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            have hn2 : (0 : Fin (n + 1)) ≠ ⟨j.succ.val + 1, hi⟩ := by
              intro e; have := congr_arg Fin.val e; simp at this
            simp [setTwoQ, hn1, hn2]
          have htl : Fin.tail (setTwoQ t j.succ ⟨j.succ.val + 1, hi⟩ a b) =
              setTwoQ (Fin.tail t) j ⟨j.val + 1, hj⟩ a b := by
            funext k
            simp only [Fin.tail, setTwoQ]
            have e1 : k.succ = j.succ ↔ k = j := Fin.succ_inj
            have e2 : k.succ = ⟨j.succ.val + 1, hi⟩ ↔ k = ⟨j.val + 1, hj⟩ := by
              constructor <;> intro e <;> apply Fin.ext <;> have := congr_arg Fin.val e <;> simp at this ⊢ <;> omega
            have hne_s : j.succ ≠ ⟨j.succ.val + 1, hi⟩ := by
              intro e; have := congr_arg Fin.val e; simp at this
            by_cases h1 : k = j
            · subst h1; simp
            · have h1' : k.succ ≠ j.succ := fun e => h1 (e1.mp e)
              by_cases h2 : k = ⟨j.val + 1, hj⟩
              · have hk_eq : k.succ = ⟨j.succ.val + 1, hi⟩ := e2.mpr h2
                rw [if_pos h2, if_neg h1, if_neg h1', if_pos hk_eq]
              · have h2' : k.succ ≠ ⟨j.succ.val + 1, hi⟩ := fun e => h2 (e2.mp e)
                rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']
          rw [h0, htl]
        simp_rw [hterm, ← map_smul, ← map_sum]
        rw [ih j hj (Fin.tail t) hr, map_zero]
  intro L
  let ψ : QState d (Fin L) := fun s => η (evalChain L s)
  refine ⟨ψ, ?_, ?_⟩
  · intro h0
    have hsum : ∑ s : Fin L → Fin d, (∏ k : Fin L, z (s k)) * ψ s = 0 := by
      refine Finset.sum_eq_zero fun s _ => by rw [h0]; simp
    have h1 : ∑ s : Fin L → Fin d, (∏ k : Fin L, z (s k)) * ψ s = z a₀ := by
      calc ∑ s : Fin L → Fin d, (∏ k : Fin L, z (s k)) * η (evalChain L s)
          = η (∑ s : Fin L → Fin d, (∏ k : Fin L, z (s k)) • evalChain L s) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun s _ => by rw [map_smul]; rfl
        _ = η z := by rw [heval_sum_z L]
        _ = z a₀ := rfl
    rw [h1] at hsum
    exact ha₀ hsum
  · intro i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    calc r ⬝ᵥ sliceQ ψ i ⟨i.val + 1, hi⟩ t
        = ∑ p : Fin d × Fin d, r p * η (evalChain L (setTwoQ t i ⟨i.val + 1, hi⟩ p.1 p.2)) := rfl
      _ = η (∑ p : Fin d × Fin d, r p • evalChain L (setTwoQ t i ⟨i.val + 1, hi⟩ p.1 p.2)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun p _ => by rw [map_smul]; rfl
      _ = η 0 := by rw [heval_rel L i hi t hr]
      _ = 0 := map_zero η

/-- Right-multiplication version of the Twisted-Associative Plateau Theorem (via chain reversal). -/
theorem twisted_assoc_plateau_right {d : ℕ} (hd : 1 ≤ d) (h : TwoQuditOp d)
    (z : Qudit d) (hbij : Function.Bijective (fun x => algMul11 (rowSpaceQ h) x z))
    (hdim3 : d ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  -- Transfer `hbij` and `hdim3` to `revOp h`, apply `twisted_assoc_plateau`, and reverse back!
  have hdim3_rev : d ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ (revOp h)) 3) := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg] at hdim3 ⊢
    let eRev : GroundSpace1DOpenQ h 3 ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) 3 :=
      { toFun := fun ψ => ⟨fun s => ψ.val (fun k => s (Fin.rev k)), fun i hi => by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]
          intro t; rw [mem_opKerQ_revOp_iff]
          let j : Fin 3 := ⟨1 - i.val, by omega⟩
          have hj : j.val + 1 < 3 := by dsimp [j]; omega
          have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ.val).mp (ψ.2 j hj)) (fun k => t (Fin.rev k))
          have hslice : (fun p : Fin d × Fin d =>
              sliceQ (fun s => ψ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
              sliceQ ψ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) := by
            ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg ψ.val; funext k
            fin_cases i <;> fin_cases k <;> simp [j, setTwoQ] at hi ⊢
          rwa [hslice]⟩
        invFun := fun φ => ⟨fun s => φ.val (fun k => s (Fin.rev k)), fun i hi => by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff h hne]
          intro t
          let j : Fin 3 := ⟨1 - i.val, by omega⟩
          have hj : j.val + 1 < 3 := by dsimp [j]; omega
          have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsatj := ((applyTwoSiteQ_eq_zero_iff (revOp h) hnej φ.val).mp (φ.2 j hj)) (fun k => t (Fin.rev k))
          rw [mem_opKerQ_revOp_iff] at hsatj
          have hslice : sliceQ (fun s => φ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t =
              (fun p : Fin d × Fin d => sliceQ φ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) (p.2, p.1)) := by
            ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg φ.val; funext k
            fin_cases i <;> fin_cases k <;> simp [j, setTwoQ] at hi ⊢
          rwa [hslice]⟩
        left_inv := fun ψ => Subtype.ext (by ext s; simp [Fin.rev_rev])
        right_inv := fun φ => Subtype.ext (by ext s; simp [Fin.rev_rev])
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rwa [← eRev.finrank_eq]
  -- Reversal equivalence `QuadAlg (rowSpaceQ h) 2 ≃ₗ QuadAlg (rowSpaceQ (revOp h)) 2`.
  have hrev_row : ∀ r : TwoQudit d,
      r ∈ rowSpaceQ h ↔ (fun p : Fin d × Fin d => r (p.2, p.1)) ∈ rowSpaceQ (revOp h) := by
    intro r
    change r ∈ LinearMap.range hᵀ.mulVecLin ↔ _
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun p => u (p.2, p.1), ?_⟩
      ext ⟨a, b⟩
      simp only [LinearMap.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, revOp, Matrix.of_apply]
      exact (Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun _ => rfl).symm
    · rintro ⟨u, hu⟩
      refine ⟨fun p => u (p.2, p.1), ?_⟩
      ext ⟨a, b⟩
      have h1 := congr_fun hu (b, a)
      simp only [LinearMap.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, revOp, Matrix.of_apply] at h1 ⊢
      rw [← h1]
      exact (Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun _ => rfl).symm
  let swap2 : QState d (Fin 2) →ₗ[ℂ] QState d (Fin 2) :=
    { toFun := fun φ s => φ (fun k => s (Fin.rev k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hswap2_ideal : ∀ v ∈ QuadIdeal (rowSpaceQ h) 2, swap2 v ∈ QuadIdeal (rowSpaceQ (revOp h)) 2 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, t, r, hr, rfl⟩
      have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
      subst hi0
      have heq : swap2 (embedRelQ 0 hi t r) =
          embedRelQ 0 hi (fun k => t (Fin.rev k)) (fun p => r (p.2, p.1)) := by
        ext s
        simp only [swap2, LinearMap.coe_mk, AddHom.coe_mk, embedRelQ]
        have hall : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s (Fin.rev k) = t k := by
          intro k hk0 hk1; fin_cases k; exact absurd rfl hk0; exact absurd rfl hk1
        have hall' : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s k = t (Fin.rev k) := by
          intro k hk0 hk1; fin_cases k; exact absurd rfl hk0; exact absurd rfl hk1
        rw [if_pos hall, if_pos hall']
        rfl
      rw [heq]
      exact Submodule.subset_span ⟨0, hi, _, _, (hrev_row r).mp hr, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hswap2_ideal' : ∀ v ∈ QuadIdeal (rowSpaceQ (revOp h)) 2, swap2 v ∈ QuadIdeal (rowSpaceQ h) 2 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, t, r, hr, rfl⟩
      have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
      subst hi0
      have heq : swap2 (embedRelQ 0 hi t r) =
          embedRelQ 0 hi (fun k => t (Fin.rev k)) (fun p => r (p.2, p.1)) := by
        ext s
        simp only [swap2, LinearMap.coe_mk, AddHom.coe_mk, embedRelQ]
        have hall : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s (Fin.rev k) = t k := by
          intro k hk0 hk1; fin_cases k; exact absurd rfl hk0; exact absurd rfl hk1
        have hall' : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s k = t (Fin.rev k) := by
          intro k hk0 hk1; fin_cases k; exact absurd rfl hk0; exact absurd rfl hk1
        rw [if_pos hall, if_pos hall']; rfl
      rw [heq]
      exact Submodule.subset_span ⟨0, hi, _, _, (hrev_row _).mpr (by simpa using hr), rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  let eSwap : QuadAlg (rowSpaceQ h) 2 ≃ₗ[ℂ] QuadAlg (rowSpaceQ (revOp h)) 2 :=
    LinearEquiv.ofLinear
      ((QuadIdeal (rowSpaceQ h) 2).mapQ (QuadIdeal (rowSpaceQ (revOp h)) 2) swap2 hswap2_ideal)
      ((QuadIdeal (rowSpaceQ (revOp h)) 2).mapQ (QuadIdeal (rowSpaceQ h) 2) swap2 hswap2_ideal')
      (by apply LinearMap.ext; intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
          change (QuadIdeal _ 2).mkQ (swap2 (swap2 φ)) = (QuadIdeal _ 2).mkQ φ
          congr 1; ext s; simp [swap2, Fin.rev_rev])
      (by apply LinearMap.ext; intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
          change (QuadIdeal _ 2).mkQ (swap2 (swap2 φ)) = (QuadIdeal _ 2).mkQ φ
          congr 1; ext s; simp [swap2, Fin.rev_rev])
  have hcomp : ∀ x : Qudit d,
      algMul11 (rowSpaceQ (revOp h)) z x = eSwap (algMul11 (rowSpaceQ h) x z) := by
    intro x
    change (QuadIdeal _ 2).mkQ (fun s => z (s 0) * x (s 1)) =
      (QuadIdeal _ 2).mkQ (swap2 (fun s => x (s 0) * z (s 1)))
    congr 1; ext s
    simp only [swap2, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
    rw [h0, h1, mul_comm]
  have hbij_rev : Function.Bijective (algMul11 (rowSpaceQ (revOp h)) z) := by
    have hfun : (algMul11 (rowSpaceQ (revOp h)) z : Qudit d → QuadAlg (rowSpaceQ (revOp h)) 2) =
        eSwap ∘ (fun x => algMul11 (rowSpaceQ h) x z) := funext hcomp
    rw [hfun]
    exact eSwap.bijective.comp hbij
  intro L
  rw [← isFF1DOpenQ_revOp_iff]
  exact twisted_assoc_plateau hd (revOp h) z hbij_rev hdim3_rev L

end TwistedAssoc


/-! ### Part 4: Exact Cutoffs for `dim K ≤ 2` (`rank ≥ d^2 - 2`) & Universal Dimension-2 Plateau -/

/-- Helper: given `LinearIndependent ℂ ![u₁, u₂]` in `Qudit d`, extract dual functionals
    `f₁, f₂ : Qudit d →ₗ[ℂ] ℂ` with `f_i u_j = δ_{ij}`. -/
private lemma exists_dual_pair {d : ℕ} {u₁ u₂ : Qudit d} (hli : LinearIndependent ℂ ![u₁, u₂]) :
    ∃ f₁ f₂ : Qudit d →ₗ[ℂ] ℂ,
      f₁ u₁ = 1 ∧ f₁ u₂ = 0 ∧ f₂ u₁ = 0 ∧ f₂ u₂ = 1 := by
  classical
  let U := Submodule.span ℂ (Set.range ![u₁, u₂])
  let bU : Module.Basis (Fin 2) ℂ U := Module.Basis.span hli
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let eU := Submodule.prodEquivOfIsCompl U U' hU'
  let projU : Qudit d →ₗ[ℂ] U := LinearMap.fst ℂ U U' ∘ₗ eU.symm.toLinearMap
  have hproj_id : ∀ (u : Qudit d) (hu : u ∈ U), projU u = ⟨u, hu⟩ := by
    intro u hu
    have h2 : eU.symm u = (⟨u, hu⟩, 0) := eU.injective (by rw [eU.apply_symm_apply]; simp [eU])
    simp [projU, h2]
  have hu₁_mem : u₁ ∈ U := Submodule.subset_span ⟨0, rfl⟩
  have hu₂_mem : u₂ ∈ U := Submodule.subset_span ⟨1, rfl⟩
  have hb0 : bU 0 = ⟨u₁, hu₁_mem⟩ := by dsimp [bU]; rw [Module.Basis.span_apply]; rfl
  have hb1 : bU 1 = ⟨u₂, hu₂_mem⟩ := by dsimp [bU]; rw [Module.Basis.span_apply]; rfl
  refine ⟨bU.coord 0 ∘ₗ projU, bU.coord 1 ∘ₗ projU, ?_, ?_, ?_, ?_⟩
  · simp [hproj_id u₁ hu₁_mem, ← hb0]
  · simp [hproj_id u₂ hu₂_mem, ← hb1]
  · simp [hproj_id u₁ hu₁_mem, ← hb0]
  · simp [hproj_id u₂ hu₂_mem, ← hb1]

/-- Helper: given `LinearIndependent ℂ ![u₁, u₂, u₃]` in `Qudit d`, extract dual functionals
    `f₁, f₂, f₃ : Qudit d →ₗ[ℂ] ℂ` with `f_i u_j = δ_{ij}`. -/
private lemma exists_dual_triple {d : ℕ} {u₁ u₂ u₃ : Qudit d}
    (hli : LinearIndependent ℂ ![u₁, u₂, u₃]) :
    ∃ f₁ f₂ f₃ : Qudit d →ₗ[ℂ] ℂ,
      f₁ u₁ = 1 ∧ f₁ u₂ = 0 ∧ f₁ u₃ = 0 ∧
      f₂ u₁ = 0 ∧ f₂ u₂ = 1 ∧ f₂ u₃ = 0 ∧
      f₃ u₁ = 0 ∧ f₃ u₂ = 0 ∧ f₃ u₃ = 1 := by
  classical
  let U := Submodule.span ℂ (Set.range ![u₁, u₂, u₃])
  let bU : Module.Basis (Fin 3) ℂ U := Module.Basis.span hli
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let eU := Submodule.prodEquivOfIsCompl U U' hU'
  let projU : Qudit d →ₗ[ℂ] U := LinearMap.fst ℂ U U' ∘ₗ eU.symm.toLinearMap
  have hproj_id : ∀ (u : Qudit d) (hu : u ∈ U), projU u = ⟨u, hu⟩ := by
    intro u hu
    have h2 : eU.symm u = (⟨u, hu⟩, 0) := eU.injective (by rw [eU.apply_symm_apply]; simp [eU])
    simp [projU, h2]
  have h1m : u₁ ∈ U := Submodule.subset_span ⟨0, rfl⟩
  have h2m : u₂ ∈ U := Submodule.subset_span ⟨1, rfl⟩
  have h3m : u₃ ∈ U := Submodule.subset_span ⟨2, rfl⟩
  have hb0 : bU 0 = ⟨u₁, h1m⟩ := by dsimp [bU]; rw [Module.Basis.span_apply]; rfl
  have hb1 : bU 1 = ⟨u₂, h2m⟩ := by dsimp [bU]; rw [Module.Basis.span_apply]; rfl
  have hb2 : bU 2 = ⟨u₃, h3m⟩ := by dsimp [bU]; rw [Module.Basis.span_apply]; rfl
  refine ⟨bU.coord 0 ∘ₗ projU, bU.coord 1 ∘ₗ projU, bU.coord 2 ∘ₗ projU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hproj_id _ h1m, hproj_id _ h2m, hproj_id _ h3m, ← hb0, ← hb1, ← hb2]

/-- Helper: contracting a linear functional `f : Qudit d →ₗ[ℂ] ℂ` against a `Qudit d` vector
    equals a dot product `∑ a, f (Pi.single a 1) * v a`. -/
private lemma linearMap_apply_eq_sum {d : ℕ} (f : Qudit d →ₗ[ℂ] ℂ) (v : Qudit d) :
    f v = ∑ a : Fin d, f (Pi.single a 1) * v a := by
  have hexp : v = ∑ a : Fin d, v a • Pi.single a (1 : ℂ) := by
    ext a'; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Helper: for a qubit operator (`d = 2`) with `dim K = 2` and `dim G_3 ≥ 2`, `h` is FF for ALL `L`.
    (Clean 45-line proof via `twisted_assoc_plateau`!) -/
lemma qubit_dimK_two_g3_ge_two_ff (h : TwoQuditOp 2)
    (hdimK : Module.finrank ℂ (opKerQ h) = 2)
    (hdim3 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  have hdimA2 : Module.finrank ℂ (QuadAlg R 2) = 2 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
    exact hdimK
  have hdimA3 : 2 ≤ Module.finrank ℂ (QuadAlg R 3) := by
    rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  by_cases hex : ∃ z : Qudit 2, Function.Bijective (algMul11 R z)
  · rcases hex with ⟨z, hz⟩
    exact twisted_assoc_plateau (by decide) h z hz hdimA3
  · push Not at hex
    have hnot_inj : ∀ z : Qudit 2, ¬ Function.Injective (algMul11 R z) := by
      intro z hinj
      apply hex z
      refine ⟨hinj, ?_⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker (algMul11 R z)
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
      have hdom : Module.finrank ℂ (Qudit 2) = 2 := by simp [Qudit]
      rw [hdom] at hrn
      have htop : LinearMap.range (algMul11 R z) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrn, hdimA2])
      exact LinearMap.range_eq_top.mp htop
    have hex_ker : ∀ z : Qudit 2, ∃ v : Qudit 2, v ≠ 0 ∧ algMul11 R z v = 0 := by
      intro z
      have hne : LinearMap.ker (algMul11 R z) ≠ ⊥ := fun hbot =>
        hnot_inj z (LinearMap.ker_eq_bot.mp hbot)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hv_ne, hv_mem⟩
    -- Common right-kernel helper: if `v ≠ 0` satisfies `∀ x, algMul11 R x v = 0`, then `h` has a
    -- rank-1 self-tensor in `opKerQ h` (hence FF for all `L`).
    have hcommon : ∀ v : Qudit 2, v ≠ 0 → (∀ x : Qudit 2, algMul11 R x v = 0) →
        ∀ L : ℕ, IsFF1DOpenQ h L := by
      intro v hv hall
      let u : Qudit 2 := ![v 1, -v 0]
      have hu_ne : u ≠ 0 := by
        intro h0; apply hv; ext i
        fin_cases i
        · have := congr_fun h0 1; simpa [u] using this
        · have := congr_fun h0 0; simpa [u] using this
      -- Every `M ∈ opKerQ h` satisfies `∑ b, v b * M (a, b) = 0` for all `a`, so `opKerQ h ≤ ⊤ ⊗ span{u}`.
      have hsub : opKerQ h ≤ tensorSubspace ⊤ (Submodule.span ℂ {u}) := by
        intro M hM
        rw [mem_tensorSubspace_iff_slices]
        refine ⟨fun _ => trivial, fun a => ?_⟩
        have hzero : algMul11 R (Pi.single a 1) v = 0 := hall (Pi.single a 1)
        have hmem_ideal : (fun s : Fin 2 → Fin 2 => (Pi.single a (1 : ℂ) : Qudit 2) (s 0) * v (s 1)) ∈ QuadIdeal R 2 := by
          change Submodule.Quotient.mk (fun s : Fin 2 → Fin 2 => (Pi.single a (1 : ℂ) : Qudit 2) (s 0) * v (s 1)) = 0 at hzero
          exact (Submodule.Quotient.mk_eq_zero _).mp hzero
        have hdot0 : (fun s : Fin 2 → Fin 2 => (Pi.single a (1 : ℂ) : Qudit 2) (s 0) * v (s 1)) ⬝ᵥ
            (fun s : Fin 2 → Fin 2 => M (s 0, s 1)) = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_ideal
          · rintro _ ⟨i, hi, t, r, hr, rfl⟩
            have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
            subst hi0
            rw [embedRelQ_dotProduct]
            have hslice : sliceQ (fun s : Fin 2 → Fin 2 => M (s 0, s 1)) 0 ⟨(0 : Fin 2).val + 1, hi⟩ t = M := by
              ext ⟨p, q⟩; simp [sliceQ, setTwoQ]
            rw [hslice]
            exact (mem_opKerQ_iff_forall_rowSpaceQ h M).mp hM r hr
          · simp
          · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
          · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]
        have heq_row : v 0 * M (a, 0) + v 1 * M (a, 1) = 0 := by
          let e2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
            { toFun := fun p i => if i.val = 0 then p.1 else p.2
              invFun := fun s => (s 0, s 1)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun s => by funext i; fin_cases i <;> rfl }
          have hsum := (Fintype.sum_equiv e2 _ _ fun _ => rfl).trans hdot0
          simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, e2, Equiv.coe_fn_mk] at hsum
          have hfin0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          have hfin1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
          fin_cases a <;> simp [Pi.single_apply, hfin0, hfin1] at hsum ⊢ <;> linear_combination hsum
        rw [Submodule.mem_span_singleton]
        have hfin0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        have hfin1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
        by_cases hv1 : v 1 ≠ 0
        · refine ⟨M (a, 0) / v 1, ?_⟩
          ext b; fin_cases b
          · simp only [hfin0, Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_zero]
            field_simp [hv1]
          · simp only [hfin1, Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.cons_val_zero]
            field_simp [hv1]; linear_combination -heq_row
        · push Not at hv1
          have hv0 : v 0 ≠ 0 := by
            intro hv0; apply hv; ext i; fin_cases i; exact hv0; exact hv1
          rw [hv1, zero_mul, add_zero] at heq_row
          have hM0 : M (a, 0) = 0 := (mul_eq_zero.mp heq_row).resolve_left hv0
          refine ⟨-M (a, 1) / v 0, ?_⟩
          ext b; fin_cases b
          · simp [hfin0, u, hv1, hM0]
          · simp only [hfin1, Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.cons_val_zero]
            field_simp [hv0]
      -- `tensorSubspace ⊤ (span {u})` has dimension `≤ 2`, hence equals `opKerQ h`, so `u ⊗ u ∈ opKerQ h`!
      have hdim_ts : Module.finrank ℂ (tensorSubspace (⊤ : Submodule ℂ (Qudit 2)) (Submodule.span ℂ {u})) ≤ 2 := by
        let f : Qudit 2 →ₗ[ℂ] TwoQudit 2 :=
          { toFun := fun x => tensorVecQ x u
            map_add' := fun x₁ x₂ => by ext ⟨a, b⟩; simp [tensorVecQ, add_mul]
            map_smul' := fun c x => by ext ⟨a, b⟩; simp [tensorVecQ]; ring }
        have hle : tensorSubspace (⊤ : Submodule ℂ (Qudit 2)) (Submodule.span ℂ {u}) ≤ LinearMap.range f := by
          rw [tensorSubspace, Submodule.span_le]
          rintro _ ⟨x, _, w, hw, rfl⟩
          rw [Submodule.mem_span_singleton] at hw
          rcases hw with ⟨c, rfl⟩
          refine ⟨c • x, ?_⟩
          ext ⟨a, b⟩; simp [f, tensorVecQ]; ring
        calc Module.finrank ℂ (tensorSubspace ⊤ (Submodule.span ℂ {u}))
            ≤ Module.finrank ℂ (LinearMap.range f) := Submodule.finrank_mono hle
          _ ≤ Module.finrank ℂ (Qudit 2) := LinearMap.finrank_range_le f
          _ = 2 := by simp [Qudit]
      have heq_sub : opKerQ h = tensorSubspace ⊤ (Submodule.span ℂ {u}) :=
        Submodule.eq_of_le_of_finrank_le hsub (by omega)
      have huu : tensorVecQ u u ∈ opKerQ h := by
        rw [heq_sub]
        exact Submodule.subset_span ⟨u, trivial, u, Submodule.subset_span rfl, rfl⟩
      exact isFF1DOpenQ_of_tensorSelf_mem hu_ne huu
    -- Now examine kernels of `e0`, `e1`, and `e0 + e1`.
    let e0 : Qudit 2 := Pi.single 0 1
    let e1 : Qudit 2 := Pi.single 1 1
    obtain ⟨v0, hv0_ne, hv0⟩ := hex_ker e0
    obtain ⟨v1, hv1_ne, hv1⟩ := hex_ker e1
    have hspan_e : ∀ x : Qudit 2, x = x 0 • e0 + x 1 • e1 := by
      intro x; ext i; fin_cases i <;> simp [e0, e1]
    by_cases h01 : algMul11 R e0 v1 = 0
    · refine hcommon v1 hv1_ne fun x => ?_
      rw [hspan_e x, map_add, map_smul, map_smul]; simp [h01, hv1]
    · by_cases h10 : algMul11 R e1 v0 = 0
      · refine hcommon v0 hv0_ne fun x => ?_
        rw [hspan_e x, map_add, map_smul, map_smul]; simp [hv0, h10]
      · -- `v0` and `v1` are linearly independent (since `algMul11 R e0 v0 = 0 ≠ algMul11 R e0 v1`).
        have hli : LinearIndependent ℂ ![v0, v1] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_two] at hg
          have hmap := congr_arg (algMul11 R e0) hg
          simp only [map_add, map_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            hv0, smul_zero, zero_add, map_zero] at hmap
          have hg1 : g 1 = 0 := (smul_eq_zero.mp hmap).resolve_right h01
          rw [hg1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv0_ne
          intro i; fin_cases i; exact hg0; exact hg1
        let bv : Module.Basis (Fin 2) ℂ (Qudit 2) :=
          basisOfLinearIndependentOfCardEqFinrank hli (by simp [Qudit])
        obtain ⟨v2, hv2_ne, hv2⟩ := hex_ker (e0 + e1)
        let α := bv.repr v2 0
        let β := bv.repr v2 1
        have hv2_exp : v2 = α • v0 + β • v1 := by
          have h1 := (bv.sum_repr v2).symm
          rw [Fin.sum_univ_two] at h1
          simpa [bv, α, β] using h1
        simp only [hv2_exp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hv0, hv1, smul_zero, zero_add, add_zero] at hv2
        have hα : α ≠ 0 := by
          intro hα0
          rw [hα0, zero_smul, zero_add] at hv2
          have hβ0 : β = 0 := (smul_eq_zero.mp hv2).resolve_right h01
          apply hv2_ne; rw [hv2_exp, hα0, hβ0]; simp
        -- Therefore `algMul11 R e1 v0 = -(β / α) • algMul11 R e0 v1`, so ALL of `QuadAlg R 2` lies in a 1D space!
        have hdep : algMul11 R e1 v0 = (-(β / α)) • algMul11 R e0 v1 := by
          have h1 : α • algMul11 R e1 v0 = (-β) • algMul11 R e0 v1 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv2
          have h2 := congr_arg (fun q => α⁻¹ • q) h1
          simp only [smul_smul, inv_mul_cancel₀ hα, one_smul] at h2
          rw [h2]; congr 1; ring
        have hle1 : (⊤ : Submodule ℂ (QuadAlg R 2)) ≤ Submodule.span ℂ {algMul11 R e0 v1} := by
          intro q _
          obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) q
          have hφ_exp : φ = ∑ p : Fin 2 × Fin 2,
              φ (fun i => if i.val = 0 then p.1 else p.2) •
                (fun s : Fin 2 → Fin 2 => (Pi.single p.1 (1 : ℂ) : Qudit 2) (s 0) * (Pi.single p.2 (1 : ℂ) : Qudit 2) (s 1)) := by
            ext s
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single (s 0, s 1)]
            · have hs : (fun i : Fin 2 => if i = 0 then s 0 else s 1) = s := by
                funext i; fin_cases i <;> rfl
              simp [hs]
            · intro ⟨a, b⟩ _ hne
              by_cases ha : s 0 = a
              · have hb : s 1 ≠ b := fun e => hne (Prod.ext ha.symm e.symm)
                simp [Pi.single_apply, ha, hb]
              · simp [Pi.single_apply, ha]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hφ_exp, map_sum]
          refine Submodule.sum_mem _ fun ⟨a, b⟩ _ => ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ ?_
          change algMul11 R (Pi.single a 1) (Pi.single b 1) ∈ _
          have hb_exp : (Pi.single b (1 : ℂ) : Qudit 2) =
              bv.repr (Pi.single b 1) 0 • v0 + bv.repr (Pi.single b 1) 1 • v1 := by
            have h1 := (bv.sum_repr (Pi.single b 1)).symm
            rw [Fin.sum_univ_two] at h1; simpa [bv] using h1
          rw [hb_exp, map_add, map_smul, map_smul]
          fin_cases a
          · change bv.repr (Pi.single b 1) 0 • algMul11 R e0 v0 +
              bv.repr (Pi.single b 1) 1 • algMul11 R e0 v1 ∈ _
            rw [hv0, smul_zero, zero_add]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · change bv.repr (Pi.single b 1) 0 • algMul11 R e1 v0 +
              bv.repr (Pi.single b 1) 1 • algMul11 R e1 v1 ∈ _
            rw [hv1, smul_zero, add_zero, hdep, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hdim_le : Module.finrank ℂ (QuadAlg R 2) ≤ 1 := by
          calc Module.finrank ℂ (QuadAlg R 2)
              = Module.finrank ℂ (⊤ : Submodule ℂ (QuadAlg R 2)) := (finrank_top _ _).symm
            _ ≤ Module.finrank ℂ (Submodule.span ℂ {algMul11 R e0 v1}) := Submodule.finrank_mono hle1
            _ ≤ 1 := finrank_span_le_card _ |> le_trans <| by simp
        omega

/-- Structural classification of any two-qudit operator `h` with `dim (opKerQ h) = 2` and a nonzero
    state in `GroundSpace1DOpenQ h 3`: either `v ⊗ v ∈ opKerQ h`, or `opKerQ h ≤ S ⊗ S` (`dim S = 2`),
    or `opKerQ h = span {x ⊗ v, v ⊗ w}` with `x, v, w` linearly independent! -/
theorem dimK_eq_two_classify {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) = 2)
    (h3 : IsFF1DOpenQ h 3) :
    (∃ v : Qudit d, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h) ∨
    (∃ S : Submodule ℂ (Qudit d), Module.finrank ℂ S = 2 ∧ opKerQ h ≤ tensorSubspace S S) ∨
    (∃ x v w : Qudit d, LinearIndependent ℂ ![x, v, w] ∧
      opKerQ h = Submodule.span ℂ {tensorVecQ x v, tensorVecQ v w}) := by
  classical
  let bK : Module.Basis (Fin 2) ℂ (opKerQ h) := Module.finBasisOfFinrankEq ℂ (opKerQ h) hdimK
  let A : TwoQudit d := (bK 0).val
  let B : TwoQudit d := (bK 1).val
  have hAB_li : LinearIndependent ℂ ![A, B] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hsub : g 0 • bK 0 + g 1 • bK 1 = 0 := Subtype.ext hg
    have hsum : ∑ i : Fin 2, g i • bK i = 0 := by rwa [Fin.sum_univ_two]
    exact Fintype.linearIndependent_iff.mp bK.linearIndependent g hsum
  have hK_span : ∀ M ∈ opKerQ h, ∃ α β : ℂ, M = α • A + β • B := by
    intro M hM
    refine ⟨bK.repr ⟨M, hM⟩ 0, bK.repr ⟨M, hM⟩ 1, ?_⟩
    have h1 := (bK.sum_repr ⟨M, hM⟩).symm
    rw [Fin.sum_univ_two] at h1
    exact congr_arg Subtype.val h1
  rcases h3 with ⟨ψ, hψ, hsat⟩
  have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp (hsat 0 (by decide))
  have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp (hsat 1 (by decide))
  -- Express `ψ ![a, b, c]` in `{A, B}` on both `(0, 1)` and `(1, 2)`.
  have hex_w : ∀ c : Fin d, ∃ α β : ℂ,
      (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) = α • A + β • B := by
    intro c
    have hmem := h01 (fun _ => c)
    have hslice : sliceQ ψ 0 ⟨1, by decide⟩ (fun _ => c) = fun p => ψ ![p.1, p.2, c] := by
      ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    rw [← hslice]; exact hK_span _ hmem
  have hex_x : ∀ a : Fin d, ∃ α β : ℂ,
      (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) = α • A + β • B := by
    intro a
    have hmem := h12 (fun _ => a)
    have hslice : sliceQ ψ 1 ⟨2, by decide⟩ (fun _ => a) = fun p => ψ ![a, p.1, p.2] := by
      ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    rw [← hslice]; exact hK_span _ hmem
  choose w₁ w₂ hw_eq using hex_w
  choose x₁ x₂ hx_eq using hex_x
  have hψ_eq : ∀ a b c : Fin d,
      A (a, b) * w₁ c + B (a, b) * w₂ c = x₁ a * A (b, c) + x₂ a * B (b, c) := by
    intro a b c
    have h1 := congr_fun (hw_eq c) (a, b)
    have h2 := congr_fun (hx_eq a) (b, c)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [mul_comm (A (a, b)), mul_comm (B (a, b)), ← h1, h2]
  have hψ_val : ∀ a b c : Fin d, ψ ![a, b, c] = A (a, b) * w₁ c + B (a, b) * w₂ c := by
    intro a b c
    have h1 := congr_fun (hw_eq c) (a, b)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [mul_comm (A (a, b)), mul_comm (B (a, b)), ← h1]
  have hψ_nz : ∃ a₀ b₀ c₀ : Fin d, ψ ![a₀, b₀, c₀] ≠ 0 := by
    by_contra hall; push Not at hall; apply hψ; ext s
    have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]; exact hall (s 0) (s 1) (s 2)
  -- Helper for Case 1b: if `M ∈ opKerQ h`, `w ≠ 0`, `M ⊗ w = x₁ ⊗ A + x₂ ⊗ B`, and `x₁, x₂` indep -> `w ⊗ w ∈ opKerQ h`.
  have hcase1b_left : ∀ (M : TwoQudit d) (w : Qudit d), M ∈ opKerQ h → M ≠ 0 → w ≠ 0 →
      (∀ a b c, M (a, b) * w c = x₁ a * A (b, c) + x₂ a * B (b, c)) →
      LinearIndependent ℂ ![x₁, x₂] →
      ∃ v : Qudit d, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h := by
    intro M w hM hM_ne hw_ne hMw hx_li
    obtain ⟨f₁, f₂, hf₁₁, hf₁₂, hf₂₁, hf₂₂⟩ := exists_dual_pair hx_li
    let u₁ : Qudit d := fun b => f₁ (fun a => M (a, b))
    let u₂ : Qudit d := fun b => f₂ (fun a => M (a, b))
    have hA_eq : A = tensorVecQ u₁ w := by
      ext ⟨b, c⟩
      have hsum : ∑ a : Fin d, f₁ (Pi.single a 1) * (M (a, b) * w c) =
          ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) :=
        Finset.sum_congr rfl fun a _ => by rw [hMw a b c]
      have hlhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (M (a, b) * w c) = u₁ b * w c := by
        dsimp only [u₁]; rw [linearMap_apply_eq_sum f₁, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hrhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) = A (b, c) := by
        have hsplit : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
            (∑ a : Fin d, f₁ (Pi.single a 1) * x₁ a) * A (b, c) +
            (∑ a : Fin d, f₁ (Pi.single a 1) * x₂ a) * B (b, c) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsplit, ← linearMap_apply_eq_sum f₁ x₁, ← linearMap_apply_eq_sum f₁ x₂, hf₁₁, hf₁₂]
        ring
      rw [hlhs, hrhs] at hsum; exact hsum.symm
    have hB_eq : B = tensorVecQ u₂ w := by
      ext ⟨b, c⟩
      have hsum : ∑ a : Fin d, f₂ (Pi.single a 1) * (M (a, b) * w c) =
          ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) :=
        Finset.sum_congr rfl fun a _ => by rw [hMw a b c]
      have hlhs : ∑ a : Fin d, f₂ (Pi.single a 1) * (M (a, b) * w c) = u₂ b * w c := by
        dsimp only [u₂]; rw [linearMap_apply_eq_sum f₂, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hrhs : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) = B (b, c) := by
        have hsplit : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
            (∑ a : Fin d, f₂ (Pi.single a 1) * x₁ a) * A (b, c) +
            (∑ a : Fin d, f₂ (Pi.single a 1) * x₂ a) * B (b, c) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsplit, ← linearMap_apply_eq_sum f₂ x₁, ← linearMap_apply_eq_sum f₂ x₂, hf₂₁, hf₂₂]
        ring
      rw [hlhs, hrhs] at hsum; exact hsum.symm
    obtain ⟨α, β, rfl⟩ := hK_span M hM
    let u : Qudit d := α • u₁ + β • u₂
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hM_ne; ext ⟨a, b⟩
      have := congr_fun hu0 a
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA_eq, hB_eq, tensorVecQ,
        Pi.zero_apply] at this ⊢
      linear_combination w b * this
    have hexu : ∃ a₀ : Fin d, u a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (funext hall)
    rcases hexu with ⟨a₀, ha₀⟩
    have hexw : ∃ c₀ : Fin d, w c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    rcases hexw with ⟨c₀, hc₀⟩
    -- From `(u a₀ * w b) * w c₀ = (x₁ a₀ * u₁ b + x₂ a₀ * u₂ b) * w c₀`, deduce `w = c₁ • u₁ + c₂ • u₂`!
    have hw_comb : w = (x₁ a₀ / u a₀) • u₁ + (x₂ a₀ / u a₀) • u₂ := by
      ext b
      have h1 := hMw a₀ b c₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA_eq, hB_eq, tensorVecQ] at h1
      have h2 : u a₀ * w b * w c₀ = (x₁ a₀ * u₁ b + x₂ a₀ * u₂ b) * w c₀ := by
        dsimp only [u]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination h1
      have h3 := mul_right_cancel₀ hc₀ h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ha₀]; linear_combination h3
    refine ⟨w, hw_ne, ?_⟩
    have hww : tensorVecQ w w = (x₁ a₀ / u a₀) • A + (x₂ a₀ / u a₀) • B := by
      ext ⟨a, b⟩
      rw [hA_eq, hB_eq]
      simp only [tensorVecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hwa := congr_fun hw_comb a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwa
      rw [hwa]; ring
    rw [hww]
    exact (opKerQ h).add_mem ((opKerQ h).smul_mem _ (bK 0).2) ((opKerQ h).smul_mem _ (bK 1).2)
  -- Symmetric helper for Case 1b right: `x ⊗ N = A ⊗ w₁ + B ⊗ w₂` with `w₁, w₂` indep -> `x ⊗ x ∈ opKerQ h`.
  have hcase1b_right : ∀ (x : Qudit d) (N : TwoQudit d), N ∈ opKerQ h → N ≠ 0 → x ≠ 0 →
      (∀ a b c, A (a, b) * w₁ c + B (a, b) * w₂ c = x a * N (b, c)) →
      LinearIndependent ℂ ![w₁, w₂] →
      ∃ v : Qudit d, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h := by
    intro x N hN hN_ne hx_ne hxN hw_li
    obtain ⟨g₁, g₂, hg₁₁, hg₁₂, hg₂₁, hg₂₂⟩ := exists_dual_pair hw_li
    let z₁ : Qudit d := fun b => g₁ (fun c => N (b, c))
    let z₂ : Qudit d := fun b => g₂ (fun c => N (b, c))
    have hA_eq : A = tensorVecQ x z₁ := by
      ext ⟨a, b⟩
      have hsum : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
          ∑ c : Fin d, g₁ (Pi.single c 1) * (x a * N (b, c)) :=
        Finset.sum_congr rfl fun c _ => by rw [hxN a b c]
      have hlhs : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) = A (a, b) := by
        have hsplit : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
            (∑ c : Fin d, g₁ (Pi.single c 1) * w₁ c) * A (a, b) +
            (∑ c : Fin d, g₁ (Pi.single c 1) * w₂ c) * B (a, b) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hsplit, ← linearMap_apply_eq_sum g₁ w₁, ← linearMap_apply_eq_sum g₁ w₂, hg₁₁, hg₁₂]; ring
      have hrhs : ∑ c : Fin d, g₁ (Pi.single c 1) * (x a * N (b, c)) = x a * z₁ b := by
        dsimp only [z₁]; rw [linearMap_apply_eq_sum g₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hlhs, hrhs] at hsum; exact hsum
    have hB_eq : B = tensorVecQ x z₂ := by
      ext ⟨a, b⟩
      have hsum : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
          ∑ c : Fin d, g₂ (Pi.single c 1) * (x a * N (b, c)) :=
        Finset.sum_congr rfl fun c _ => by rw [hxN a b c]
      have hlhs : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) = B (a, b) := by
        have hsplit : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
            (∑ c : Fin d, g₂ (Pi.single c 1) * w₁ c) * A (a, b) +
            (∑ c : Fin d, g₂ (Pi.single c 1) * w₂ c) * B (a, b) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hsplit, ← linearMap_apply_eq_sum g₂ w₁, ← linearMap_apply_eq_sum g₂ w₂, hg₂₁, hg₂₂]; ring
      have hrhs : ∑ c : Fin d, g₂ (Pi.single c 1) * (x a * N (b, c)) = x a * z₂ b := by
        dsimp only [z₂]; rw [linearMap_apply_eq_sum g₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hlhs, hrhs] at hsum; exact hsum
    obtain ⟨α, β, rfl⟩ := hK_span N hN
    let z : Qudit d := α • z₁ + β • z₂
    have hz_ne : z ≠ 0 := by
      intro hz0; apply hN_ne; ext ⟨b, c⟩
      have := congr_fun hz0 c
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA_eq, hB_eq, tensorVecQ,
        Pi.zero_apply] at this ⊢
      linear_combination x b * this
    have hexz : ∃ c₀ : Fin d, z c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    rcases hexz with ⟨c₀, hc₀⟩
    have hexx : ∃ a₀ : Fin d, x a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    rcases hexx with ⟨a₀, ha₀⟩
    have hx_comb : x = (w₁ c₀ / z c₀) • z₁ + (w₂ c₀ / z c₀) • z₂ := by
      ext b
      have h1 := hxN a₀ b c₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA_eq, hB_eq, tensorVecQ] at h1
      have h2 : x a₀ * (z₁ b * w₁ c₀ + z₂ b * w₂ c₀) = x a₀ * (x b * z c₀) := by
        dsimp only [z]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination h1
      have h3 := mul_left_cancel₀ ha₀ h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc₀]; linear_combination -h3
    refine ⟨x, hx_ne, ?_⟩
    have hxx : tensorVecQ x x = (w₁ c₀ / z c₀) • A + (w₂ c₀ / z c₀) • B := by
      ext ⟨a, b⟩
      rw [hA_eq, hB_eq]
      simp only [tensorVecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hxb := congr_fun hx_comb b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxb
      rw [hxb]; ring
    rw [hxx]
    exact (opKerQ h).add_mem ((opKerQ h).smul_mem _ (bK 0).2) ((opKerQ h).smul_mem _ (bK 1).2)
  -- Helper extracting a single term `M ⊗ w` from `¬ LinearIndependent ℂ ![w₁, w₂]`.
  have hdep_w : ¬ LinearIndependent ℂ ![w₁, w₂] →
      ∃ (M : TwoQudit d) (w : Qudit d), M ∈ opKerQ h ∧ M ≠ 0 ∧ w ≠ 0 ∧
        ∀ a b c, ψ ![a, b, c] = M (a, b) * w c := by
    intro hnd
    rw [Fintype.linearIndependent_iff] at hnd
    push Not at hnd
    rcases hnd with ⟨g, hg, i₀, hi₀⟩
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
    have hmk : ∀ (M : TwoQudit d) (w : Qudit d), M ∈ opKerQ h →
        (∀ a b c, ψ ![a, b, c] = M (a, b) * w c) →
        ∃ (M' : TwoQudit d) (w' : Qudit d), M' ∈ opKerQ h ∧ M' ≠ 0 ∧ w' ≠ 0 ∧
          ∀ a b c, ψ ![a, b, c] = M' (a, b) * w' c := by
      intro M w hM hMw
      rcases hψ_nz with ⟨a₀, b₀, c₀, hnz⟩
      rw [hMw a₀ b₀ c₀] at hnz
      exact ⟨M, w, hM, fun h0 => hnz (by rw [h0]; simp), fun h0 => hnz (by rw [h0]; simp), hMw⟩
    by_cases hg1 : g 1 ≠ 0
    · have hw2 : w₂ = (-(g 0 / g 1)) • w₁ := by
        ext c; have hc := congr_fun hg c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc ⊢
        field_simp [hg1]; linear_combination hc
      refine hmk (A + (-(g 0 / g 1)) • B) w₁
        ((opKerQ h).add_mem (bK 0).2 ((opKerQ h).smul_mem _ (bK 1).2)) fun a b c => ?_
      rw [hψ_val a b c, hw2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · push Not at hg1
      have hg0 : g 0 ≠ 0 := by fin_cases i₀; exact hi₀; exact absurd hg1 hi₀
      rw [hg1, zero_smul, add_zero] at hg
      have hw1 : w₁ = 0 := (smul_eq_zero.mp hg).resolve_left hg0
      refine hmk B w₂ (bK 1).2 fun a b c => ?_
      rw [hψ_val a b c, hw1]; simp
  have hdep_x : ¬ LinearIndependent ℂ ![x₁, x₂] →
      ∃ (x : Qudit d) (N : TwoQudit d), N ∈ opKerQ h ∧ N ≠ 0 ∧ x ≠ 0 ∧
        ∀ a b c, ψ ![a, b, c] = x a * N (b, c) := by
    intro hnd
    rw [Fintype.linearIndependent_iff] at hnd
    push Not at hnd
    rcases hnd with ⟨g, hg, i₀, hi₀⟩
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
    have hmk : ∀ (x : Qudit d) (N : TwoQudit d), N ∈ opKerQ h →
        (∀ a b c, ψ ![a, b, c] = x a * N (b, c)) →
        ∃ (x' : Qudit d) (N' : TwoQudit d), N' ∈ opKerQ h ∧ N' ≠ 0 ∧ x' ≠ 0 ∧
          ∀ a b c, ψ ![a, b, c] = x' a * N' (b, c) := by
      intro x N hN hxN
      rcases hψ_nz with ⟨a₀, b₀, c₀, hnz⟩
      rw [hxN a₀ b₀ c₀] at hnz
      exact ⟨x, N, hN, fun h0 => hnz (by rw [h0]; simp), fun h0 => hnz (by rw [h0]; simp), hxN⟩
    by_cases hg1 : g 1 ≠ 0
    · have hx2 : x₂ = (-(g 0 / g 1)) • x₁ := by
        ext a; have ha := congr_fun hg a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
        field_simp [hg1]; linear_combination ha
      refine hmk x₁ (A + (-(g 0 / g 1)) • B)
        ((opKerQ h).add_mem (bK 0).2 ((opKerQ h).smul_mem _ (bK 1).2)) fun a b c => ?_
      rw [hψ_val a b c, hψ_eq a b c, hx2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · push Not at hg1
      have hg0 : g 0 ≠ 0 := by fin_cases i₀; exact hi₀; exact absurd hg1 hi₀
      rw [hg1, zero_smul, add_zero] at hg
      have hx1 : x₁ = 0 := (smul_eq_zero.mp hg).resolve_left hg0
      refine hmk x₂ B (bK 1).2 fun a b c => ?_
      rw [hψ_val a b c, hψ_eq a b c, hx1]; simp
  -- Main 4-way case split on independence of `{w₁, w₂}` and `{x₁, x₂}`!
  by_cases hw_li : LinearIndependent ℂ ![w₁, w₂]
  · by_cases hx_li : LinearIndependent ℂ ![x₁, x₂]
    · -- **Case 2**: both `{w₁, w₂}` and `{x₁, x₂}` are linearly independent!
      let X : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![x₁, x₂])
      let W : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![w₁, w₂])
      have hdimX : Module.finrank ℂ X = 2 := by
        rw [finrank_span_eq_card hx_li, Fintype.card_fin]
      have hdimW : Module.finrank ℂ W = 2 := by
        rw [finrank_span_eq_card hw_li, Fintype.card_fin]
      obtain ⟨f₁, f₂, hf₁₁, hf₁₂, hf₂₁, hf₂₂⟩ := exists_dual_pair hx_li
      obtain ⟨g₁, g₂, hg₁₁, hg₁₂, hg₂₁, hg₂₂⟩ := exists_dual_pair hw_li
      -- Every `M ∈ opKerQ h` lies in `tensorSubspace X W`!
      have hA_XW : A ∈ tensorSubspace X W := by
        rw [mem_tensorSubspace_iff_slices]
        constructor
        · intro b
          have hcol : (fun a => A (a, b)) = g₁ (fun c => A (b, c)) • x₁ + g₁ (fun c => B (b, c)) • x₂ := by
            ext a
            have hsum : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                ∑ c : Fin d, g₁ (Pi.single c 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) :=
              Finset.sum_congr rfl fun c _ => by rw [hψ_eq a b c]
            have hlhs : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) = A (a, b) := by
              have hs : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                  (∑ c, g₁ (Pi.single c 1) * w₁ c) * A (a, b) + (∑ c, g₁ (Pi.single c 1) * w₂ c) * B (a, b) := by
                rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
              rw [hs, ← linearMap_apply_eq_sum g₁ w₁, ← linearMap_apply_eq_sum g₁ w₂, hg₁₁, hg₁₂]; ring
            have hrhs : ∑ c : Fin d, g₁ (Pi.single c 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
                g₁ (fun c => A (b, c)) * x₁ a + g₁ (fun c => B (b, c)) * x₂ a := by
              rw [linearMap_apply_eq_sum g₁, linearMap_apply_eq_sum g₁, Finset.sum_mul, Finset.sum_mul,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hlhs, hrhs] at hsum; simpa using hsum
          rw [hcol]
          exact X.add_mem (X.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (X.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
        · intro b
          have hrow : (fun c => A (b, c)) = f₁ (fun a => A (a, b)) • w₁ + f₁ (fun a => B (a, b)) • w₂ := by
            ext c
            have hsum : ∑ a : Fin d, f₁ (Pi.single a 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) :=
              Finset.sum_congr rfl fun a _ => by rw [hψ_eq a b c]
            have hlhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                f₁ (fun a => A (a, b)) * w₁ c + f₁ (fun a => B (a, b)) * w₂ c := by
              rw [linearMap_apply_eq_sum f₁, linearMap_apply_eq_sum f₁, Finset.sum_mul, Finset.sum_mul,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            have hrhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) = A (b, c) := by
              have hs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
                  (∑ a, f₁ (Pi.single a 1) * x₁ a) * A (b, c) + (∑ a, f₁ (Pi.single a 1) * x₂ a) * B (b, c) := by
                rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hs, ← linearMap_apply_eq_sum f₁ x₁, ← linearMap_apply_eq_sum f₁ x₂, hf₁₁, hf₁₂]; ring
            rw [hlhs, hrhs] at hsum; simpa using hsum.symm
          rw [hrow]
          exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      have hB_XW : B ∈ tensorSubspace X W := by
        rw [mem_tensorSubspace_iff_slices]
        constructor
        · intro b
          have hcol : (fun a => B (a, b)) = g₂ (fun c => A (b, c)) • x₁ + g₂ (fun c => B (b, c)) • x₂ := by
            ext a
            have hsum : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                ∑ c : Fin d, g₂ (Pi.single c 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) :=
              Finset.sum_congr rfl fun c _ => by rw [hψ_eq a b c]
            have hlhs : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) = B (a, b) := by
              have hs : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                  (∑ c, g₂ (Pi.single c 1) * w₁ c) * A (a, b) + (∑ c, g₂ (Pi.single c 1) * w₂ c) * B (a, b) := by
                rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
              rw [hs, ← linearMap_apply_eq_sum g₂ w₁, ← linearMap_apply_eq_sum g₂ w₂, hg₂₁, hg₂₂]; ring
            have hrhs : ∑ c : Fin d, g₂ (Pi.single c 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
                g₂ (fun c => A (b, c)) * x₁ a + g₂ (fun c => B (b, c)) * x₂ a := by
              rw [linearMap_apply_eq_sum g₂, linearMap_apply_eq_sum g₂, Finset.sum_mul, Finset.sum_mul,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hlhs, hrhs] at hsum; simpa using hsum
          rw [hcol]
          exact X.add_mem (X.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (X.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
        · intro b
          have hrow : (fun c => B (b, c)) = f₂ (fun a => A (a, b)) • w₁ + f₂ (fun a => B (a, b)) • w₂ := by
            ext c
            have hsum : ∑ a : Fin d, f₂ (Pi.single a 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) :=
              Finset.sum_congr rfl fun a _ => by rw [hψ_eq a b c]
            have hlhs : ∑ a : Fin d, f₂ (Pi.single a 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                f₂ (fun a => A (a, b)) * w₁ c + f₂ (fun a => B (a, b)) * w₂ c := by
              rw [linearMap_apply_eq_sum f₂, linearMap_apply_eq_sum f₂, Finset.sum_mul, Finset.sum_mul,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            have hrhs : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) = B (b, c) := by
              have hs : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
                  (∑ a, f₂ (Pi.single a 1) * x₁ a) * A (b, c) + (∑ a, f₂ (Pi.single a 1) * x₂ a) * B (b, c) := by
                rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hs, ← linearMap_apply_eq_sum f₂ x₁, ← linearMap_apply_eq_sum f₂ x₂, hf₂₁, hf₂₂]; ring
            rw [hlhs, hrhs] at hsum; simpa using hsum.symm
          rw [hrow]
          exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      by_cases hXW : X = W
      · refine Or.inr (Or.inl ⟨X, hdimX, fun M hM => ?_⟩)
        obtain ⟨α, β, rfl⟩ := hK_span M hM
        rw [hXW] at hA_XW hB_XW ⊢
        exact (tensorSubspace W W).add_mem ((tensorSubspace W W).smul_mem _ hA_XW)
          ((tensorSubspace W W).smul_mem _ hB_XW)
      · -- `X ≠ W` is impossible: `dim (X ⊓ W) ≤ 1` forces `A, B ∈ span {u ⊗ u}`!
        exfalso
        have hinf_le : Module.finrank ℂ (X ⊓ W : Submodule ℂ (Qudit d)) ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hleX : Module.finrank ℂ (X ⊓ W : Submodule ℂ (Qudit d)) ≤ 2 := by
            rw [← hdimX]; exact Submodule.finrank_mono inf_le_left
          have hdim_inf : Module.finrank ℂ (X ⊓ W : Submodule ℂ (Qudit d)) = 2 := by omega
          have hXeq : (X ⊓ W : Submodule ℂ (Qudit d)) = X :=
            Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
          have hWeq : (X ⊓ W : Submodule ℂ (Qudit d)) = W :=
            Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
          exact hXW (hXeq.symm.trans hWeq)
        have hmid_mem : ∀ a c : Fin d, (fun b => ψ ![a, b, c]) ∈ (X ⊓ W : Submodule ℂ (Qudit d)) := by
          intro a c
          constructor
          · -- In `X`: `ψ ![a, b, c] = x₁ a * A (b, c) + x₂ a * B (b, c)`, both cols lie in `X`.
            have heq : (fun b => ψ ![a, b, c]) =
                x₁ a • (fun b => A (b, c)) + x₂ a • (fun b => B (b, c)) := by
              ext b; rw [hψ_val a b c, hψ_eq a b c]; simp
            rw [heq]
            exact X.add_mem (X.smul_mem _ (((mem_tensorSubspace_iff_slices X W A).mp hA_XW).1 c))
              (X.smul_mem _ (((mem_tensorSubspace_iff_slices X W B).mp hB_XW).1 c))
          · -- In `W`: `ψ ![a, b, c] = w₁ c * A (a, b) + w₂ c * B (a, b)`, both rows lie in `W`.
            have heq : (fun b => ψ ![a, b, c]) =
                w₁ c • (fun b => A (a, b)) + w₂ c • (fun b => B (a, b)) := by
              ext b; rw [hψ_val a b c]; simp [mul_comm]
            rw [heq]
            exact W.add_mem (W.smul_mem _ (((mem_tensorSubspace_iff_slices X W A).mp hA_XW).2 a))
              (W.smul_mem _ (((mem_tensorSubspace_iff_slices X W B).mp hB_XW).2 a))
        rcases hψ_nz with ⟨a₀, b₀, c₀, hnz⟩
        have hpos : 0 < Module.finrank ℂ (X ⊓ W : Submodule ℂ (Qudit d)) := by
          rw [Module.finrank_pos_iff]
          refine ⟨⟨⟨fun b => ψ ![a₀, b, c₀], hmid_mem a₀ c₀⟩, 0, fun heq => hnz ?_⟩⟩
          exact congr_fun (congr_arg Subtype.val heq) b₀
        have hdim1 : Module.finrank ℂ (X ⊓ W : Submodule ℂ (Qudit d)) = 1 := by omega
        let bI := Module.finBasisOfFinrankEq ℂ (X ⊓ W : Submodule ℂ (Qudit d)) hdim1
        let u : Qudit d := (bI 0).val
        have hu_ne : u ≠ 0 := fun h0 => bI.ne_zero 0 (Subtype.ext h0)
        have hhexu : ∃ b₁ : Fin d, u b₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact hu_ne (funext hall)
        rcases hhexu with ⟨b₁, hb₁⟩
        have hψ_u : ∀ a c : Fin d, ∃ m : ℂ, ∀ b : Fin d, ψ ![a, b, c] = m * u b := by
          intro a c
          refine ⟨bI.repr ⟨fun b => ψ ![a, b, c], hmid_mem a c⟩ 0, fun b => ?_⟩
          have h1 := (bI.sum_repr ⟨fun b => ψ ![a, b, c], hmid_mem a c⟩).symm
          rw [Fin.sum_univ_one] at h1
          simpa [u] using congr_fun (congr_arg Subtype.val h1) b
        choose M' hM' using hψ_u
        -- Contract with `g₁, g₂` to get `A = y₁ ⊗ u`, `B = y₂ ⊗ u`, and with `f₁, f₂` to get `A = u ⊗ z₁`, `B = u ⊗ z₂`!
        have hA_col : ∃ y₁ : Qudit d, A = tensorVecQ y₁ u := by
          refine ⟨fun a => g₁ (fun c => M' a c), ?_⟩
          ext ⟨a, b⟩
          have hsum : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
              ∑ c : Fin d, g₁ (Pi.single c 1) * (M' a c * u b) :=
            Finset.sum_congr rfl fun c _ => by rw [← hψ_val a b c, hM' a c b]
          have hlhs : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) = A (a, b) := by
            have hs : ∑ c : Fin d, g₁ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                (∑ c, g₁ (Pi.single c 1) * w₁ c) * A (a, b) + (∑ c, g₁ (Pi.single c 1) * w₂ c) * B (a, b) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hs, ← linearMap_apply_eq_sum g₁ w₁, ← linearMap_apply_eq_sum g₁ w₂, hg₁₁, hg₁₂]; ring
          have hrhs : ∑ c : Fin d, g₁ (Pi.single c 1) * (M' a c * u b) = g₁ (fun c => M' a c) * u b := by
            rw [linearMap_apply_eq_sum g₁, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
          rw [hlhs, hrhs] at hsum; exact hsum
        have hB_col : ∃ y₂ : Qudit d, B = tensorVecQ y₂ u := by
          refine ⟨fun a => g₂ (fun c => M' a c), ?_⟩
          ext ⟨a, b⟩
          have hsum : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
              ∑ c : Fin d, g₂ (Pi.single c 1) * (M' a c * u b) :=
            Finset.sum_congr rfl fun c _ => by rw [← hψ_val a b c, hM' a c b]
          have hlhs : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) = B (a, b) := by
            have hs : ∑ c : Fin d, g₂ (Pi.single c 1) * (A (a, b) * w₁ c + B (a, b) * w₂ c) =
                (∑ c, g₂ (Pi.single c 1) * w₁ c) * A (a, b) + (∑ c, g₂ (Pi.single c 1) * w₂ c) * B (a, b) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hs, ← linearMap_apply_eq_sum g₂ w₁, ← linearMap_apply_eq_sum g₂ w₂, hg₂₁, hg₂₂]; ring
          have hrhs : ∑ c : Fin d, g₂ (Pi.single c 1) * (M' a c * u b) = g₂ (fun c => M' a c) * u b := by
            rw [linearMap_apply_eq_sum g₂, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
          rw [hlhs, hrhs] at hsum; exact hsum
        have hA_row : ∃ z₁ : Qudit d, A = tensorVecQ u z₁ := by
          refine ⟨fun c => f₁ (fun a => M' a c), ?_⟩
          ext ⟨b, c⟩
          have hsum : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
              ∑ a : Fin d, f₁ (Pi.single a 1) * (M' a c * u b) :=
            Finset.sum_congr rfl fun a _ => by rw [← hψ_eq a b c, ← hψ_val a b c, hM' a c b]
          have hlhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) = A (b, c) := by
            have hs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
                (∑ a, f₁ (Pi.single a 1) * x₁ a) * A (b, c) + (∑ a, f₁ (Pi.single a 1) * x₂ a) * B (b, c) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [hs, ← linearMap_apply_eq_sum f₁ x₁, ← linearMap_apply_eq_sum f₁ x₂, hf₁₁, hf₁₂]; ring
          have hrhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (M' a c * u b) = u b * f₁ (fun a => M' a c) := by
            rw [linearMap_apply_eq_sum f₁, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hlhs, hrhs] at hsum; exact hsum
        have hB_row : ∃ z₂ : Qudit d, B = tensorVecQ u z₂ := by
          refine ⟨fun c => f₂ (fun a => M' a c), ?_⟩
          ext ⟨b, c⟩
          have hsum : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
              ∑ a : Fin d, f₂ (Pi.single a 1) * (M' a c * u b) :=
            Finset.sum_congr rfl fun a _ => by rw [← hψ_eq a b c, ← hψ_val a b c, hM' a c b]
          have hlhs : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) = B (b, c) := by
            have hs : ∑ a : Fin d, f₂ (Pi.single a 1) * (x₁ a * A (b, c) + x₂ a * B (b, c)) =
                (∑ a, f₂ (Pi.single a 1) * x₁ a) * A (b, c) + (∑ a, f₂ (Pi.single a 1) * x₂ a) * B (b, c) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [hs, ← linearMap_apply_eq_sum f₂ x₁, ← linearMap_apply_eq_sum f₂ x₂, hf₂₁, hf₂₂]; ring
          have hrhs : ∑ a : Fin d, f₂ (Pi.single a 1) * (M' a c * u b) = u b * f₂ (fun a => M' a c) := by
            rw [linearMap_apply_eq_sum f₂, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hlhs, hrhs] at hsum; exact hsum
        rcases hA_col with ⟨y₁, hy₁⟩; rcases hA_row with ⟨z₁, hz₁⟩
        rcases hB_col with ⟨y₂, hy₂⟩; rcases hB_row with ⟨z₂, hz₂⟩
        have hA_uu : A = (z₁ b₁ / u b₁) • tensorVecQ u u := by
          ext ⟨a, b⟩
          have h1 := congr_fun (hy₁.symm.trans hz₁) (a, b₁)
          simp only [tensorVecQ] at h1
          have hy1a : y₁ a = (z₁ b₁ / u b₁) * u a := by field_simp [hb₁]; linear_combination h1
          rw [hy₁]; simp only [tensorVecQ, Pi.smul_apply, smul_eq_mul, hy1a]; ring
        have hB_uu : B = (z₂ b₁ / u b₁) • tensorVecQ u u := by
          ext ⟨a, b⟩
          have h1 := congr_fun (hy₂.symm.trans hz₂) (a, b₁)
          simp only [tensorVecQ] at h1
          have hy2a : y₂ a = (z₂ b₁ / u b₁) * u a := by field_simp [hb₁]; linear_combination h1
          rw [hy₂]; simp only [tensorVecQ, Pi.smul_apply, smul_eq_mul, hy2a]; ring
        have hdep_AB : (z₂ b₁ / u b₁) • A + (-(z₁ b₁ / u b₁)) • B = 0 := by
          rw [hA_uu, hB_uu, smul_smul, smul_smul, ← add_smul]
          have : z₂ b₁ / u b₁ * (z₁ b₁ / u b₁) + -(z₁ b₁ / u b₁) * (z₂ b₁ / u b₁) = 0 := by ring
          rw [this, zero_smul]
        have hcoef := Fintype.linearIndependent_iff.mp hAB_li ![z₂ b₁ / u b₁, -(z₁ b₁ / u b₁)] (by
          rw [Fin.sum_univ_two]; exact hdep_AB)
        have hA0 : A = 0 := by
          have hc1 : z₁ b₁ / u b₁ = 0 :=
            neg_eq_zero.mp (by simpa only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using hcoef 1)
          rw [hA_uu, hc1, zero_smul]
        exact bK.ne_zero 0 (Subtype.ext hA0)
    · -- **Case 1b right**: `w₁, w₂` independent, `x₁, x₂` dependent!
      obtain ⟨x, N, hN, hN_ne, hx_ne, hxN⟩ := hdep_x hx_li
      refine Or.inl (hcase1b_right x N hN hN_ne hx_ne (fun a b c => ?_) hw_li)
      rw [← hψ_val a b c, hxN a b c]
  · by_cases hx_li : LinearIndependent ℂ ![x₁, x₂]
    · -- **Case 1b left**: `w₁, w₂` dependent, `x₁, x₂` independent!
      obtain ⟨M, w, hM, hM_ne, hw_ne, hMw⟩ := hdep_w hw_li
      refine Or.inl (hcase1b_left M w hM hM_ne hw_ne (fun a b c => ?_) hx_li)
      rw [← hMw a b c, hψ_val a b c, hψ_eq a b c]
    · -- **Case 1a**: BOTH `{w₁, w₂}` and `{x₁, x₂}` are dependent: `ψ = M ⊗ w = x ⊗ N`!
      obtain ⟨M, w, hM, hM_ne, hw_ne, hMw⟩ := hdep_w hw_li
      obtain ⟨x, N, hN, hN_ne, hx_ne, hxN⟩ := hdep_x hx_li
      have hMx : ∀ a b c, M (a, b) * w c = x a * N (b, c) := fun a b c =>
        (hMw a b c).symm.trans (hxN a b c)
      have hexw : ∃ c₀ : Fin d, w c₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      rcases hexw with ⟨c₀, hc₀⟩
      let v : Qudit d := fun b => N (b, c₀) / w c₀
      have hM_xv : M = tensorVecQ x v := by
        ext ⟨a, b⟩
        have h1 := hMx a b c₀
        simp only [tensorVecQ, v]; field_simp [hc₀]; linear_combination h1
      have hv_ne : v ≠ 0 := by
        intro hv0; apply hM_ne; rw [hM_xv, hv0]; ext ⟨a, b⟩; simp [tensorVecQ]
      have hexx : ∃ a₀ : Fin d, x a₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hx_ne (funext hall)
      rcases hexx with ⟨a₀, ha₀⟩
      have hN_vw : N = tensorVecQ v w := by
        ext ⟨b, c⟩
        have h1 := hMx a₀ b c
        rw [hM_xv] at h1
        simp only [tensorVecQ] at h1 ⊢
        exact mul_left_cancel₀ ha₀ (by linear_combination -h1)
      -- Split on whether `M = x ⊗ v` and `N = v ⊗ w` are linearly independent!
      by_cases hMN_li : LinearIndependent ℂ ![M, N]
      · have hK_eq : opKerQ h = Submodule.span ℂ {tensorVecQ x v, tensorVecQ v w} := by
          have hle : Submodule.span ℂ {tensorVecQ x v, tensorVecQ v w} ≤ opKerQ h := by
            rw [Submodule.span_le]; intro u hu
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl
            · rwa [← hM_xv]
            · rwa [← hN_vw]
          have hrange : ({tensorVecQ x v, tensorVecQ v w} : Set (TwoQudit d)) = Set.range ![M, N] := by
            ext u; simp [hM_xv, hN_vw, Fin.exists_fin_two]; tauto
          have hdim_sp : Module.finrank ℂ (Submodule.span ℂ {tensorVecQ x v, tensorVecQ v w}) = 2 := by
            rw [hrange, finrank_span_eq_card hMN_li, Fintype.card_fin]
          exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
        by_cases hxvw : LinearIndependent ℂ ![x, v, w]
        · exact Or.inr (Or.inr ⟨x, v, w, hxvw, hK_eq⟩)
        · -- `x, v, w` dependent => `S = span {x, v, w}` has `dim S ≤ 2`, and must have `dim S = 2`!
          let S : Submodule ℂ (Qudit d) := Submodule.span ℂ (Set.range ![x, v, w])
          have hK_SS : opKerQ h ≤ tensorSubspace S S := by
            rw [hK_eq, Submodule.span_le]
            intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl
            · exact Submodule.subset_span ⟨x, Submodule.subset_span ⟨0, rfl⟩, v, Submodule.subset_span ⟨1, rfl⟩, rfl⟩
            · exact Submodule.subset_span ⟨v, Submodule.subset_span ⟨1, rfl⟩, w, Submodule.subset_span ⟨2, rfl⟩, rfl⟩
          have hdimS_le2 : Module.finrank ℂ S ≤ 2 := by
            rw [Fintype.linearIndependent_iff] at hxvw
            push Not at hxvw
            rcases hxvw with ⟨g, hg, i₀, hi₀⟩
            rw [Fin.sum_univ_three] at hg
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons] at hg
            have hspan_sub : ∀ (a b : Qudit d), S ≤ Submodule.span ℂ ({a, b} : Set (Qudit d)) →
                Module.finrank ℂ S ≤ 2 := by
              intro a b hle
              calc Module.finrank ℂ S
                  ≤ Module.finrank ℂ (Submodule.span ℂ ({a, b} : Set (Qudit d))) := Submodule.finrank_mono hle
                _ ≤ ({a, b} : Finset (Qudit d)).card := by
                    simpa using finrank_span_le_card ({a, b} : Set (Qudit d))
                _ ≤ 2 := Finset.card_le_two
            fin_cases i₀
            · refine hspan_sub v w ?_
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
              · have hx_eq' : x = (-(g 1 / g 0)) • v + (-(g 2 / g 0)) • w := by
                  ext j; have hj := congr_fun hg j
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
                  have h0 : g 0 ≠ 0 := hi₀
                  apply mul_left_cancel₀ h0
                  rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
                    mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
                  linear_combination hj
                change x ∈ _; rw [hx_eq']
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              · exact Submodule.subset_span (by simp)
              · exact Submodule.subset_span (by simp)
            · refine hspan_sub x w ?_
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
              · exact Submodule.subset_span (by simp)
              · have hv_eq' : v = (-(g 0 / g 1)) • x + (-(g 2 / g 1)) • w := by
                  ext j; have hj := congr_fun hg j
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
                  have h1 : g 1 ≠ 0 := hi₀
                  apply mul_left_cancel₀ h1
                  rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
                    mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1]
                  linear_combination hj
                change v ∈ _; rw [hv_eq']
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              · exact Submodule.subset_span (by simp)
            · refine hspan_sub x v ?_
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
              · exact Submodule.subset_span (by simp)
              · exact Submodule.subset_span (by simp)
              · have hw_eq' : w = (-(g 0 / g 2)) • x + (-(g 1 / g 2)) • v := by
                  ext j; have hj := congr_fun hg j
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
                  have h2 : g 2 ≠ 0 := hi₀
                  apply mul_left_cancel₀ h2
                  rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
                    mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
                  linear_combination hj
                change w ∈ _; rw [hw_eq']
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          by_cases hdimS2 : Module.finrank ℂ S = 2
          · exact Or.inr (Or.inl ⟨S, hdimS2, hK_SS⟩)
          · -- `finrank S ≤ 1` contradicts `finrank (opKerQ h) = 2`!
            exfalso
            obtain ⟨hS, hker_dim, _, _, _, _⟩ := restrict_to_subspace h S rfl hK_SS
            have hle_S2 : Module.finrank ℂ (opKerQ hS) ≤ Module.finrank ℂ S * Module.finrank ℂ S := by
              have h1 := finrank_opKerQ_add_rowSpaceQ hS; omega
            have : Module.finrank ℂ S ≤ 1 := by omega
            nlinarith
      · -- `M = x ⊗ v` and `N = v ⊗ w` are linearly dependent => `x ∝ v`, hence `v ⊗ v ∈ opKerQ h`!
        rw [Fintype.linearIndependent_iff] at hMN_li
        push Not at hMN_li
        rcases hMN_li with ⟨g, hg, i₀, hi₀⟩
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
        have hg0 : g 0 ≠ 0 := by
          intro h0; rw [h0, zero_smul, zero_add] at hg
          have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hN_ne
          fin_cases i₀; exact hi₀ h0; exact hi₀ hg1
        have hg1 : g 1 ≠ 0 := by
          intro h1; rw [h1, zero_smul, add_zero] at hg
          have hg0' : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hM_ne
          exact hg0 hg0'
        have hexv : ∃ b₀ : Fin d, v b₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hv_ne (funext hall)
        rcases hexv with ⟨b₀, hb₀⟩
        have hx_v : x = (-(g 1 * w b₀) / (g 0 * v b₀)) • v := by
          ext a
          have h1 := congr_fun hg (a, b₀)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hM_xv, hN_vw,
            tensorVecQ] at h1 ⊢
          have hden : g 0 * v b₀ ≠ 0 := mul_ne_zero hg0 hb₀
          field_simp [hden]; linear_combination h1
        let c : ℂ := -(g 1 * w b₀) / (g 0 * v b₀)
        have hc : c ≠ 0 := by
          intro hc0; apply hx_ne; rw [hx_v]; change c • v = 0; rw [hc0, zero_smul]
        have hvv : tensorVecQ v v = c⁻¹ • M := by
          rw [hM_xv, hx_v]; ext ⟨a, b⟩
          change v a * v b = c⁻¹ * ((c * v a) * v b)
          field_simp [hc]
        refine Or.inl ⟨v, hv_ne, ?_⟩
        rw [hvv]; exact (opKerQ h).smul_mem _ hM

/-- Helper: when `opKerQ h = span {x ⊗ v, v ⊗ w}` with `x, v, w` linearly independent:
    (a) `dim G_3(h) ≤ 1`, (b) `¬ IsFF1DOpenQ h 4`, and (c) `¬ IsFF1DPeriodicQ h 3`. -/
lemma indep_chain_obstructions {d : ℕ} (h : TwoQuditOp d) {x v w : Qudit d}
    (hli : LinearIndependent ℂ ![x, v, w])
    (hK : opKerQ h = Submodule.span ℂ {tensorVecQ x v, tensorVecQ v w}) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 1 ∧
      ¬ IsFF1DOpenQ h 4 ∧ ¬ IsFF1DPeriodicQ h 3 := by
  classical
  obtain ⟨fx, fv, fw, hfx_x, hfx_v, hfx_w, hfv_x, hfv_v, hfv_w, hfw_x, hfw_v, hfw_w⟩ :=
    exists_dual_triple hli
  have hmem_K : ∀ M ∈ opKerQ h, ∃ α β : ℂ, M = α • tensorVecQ x v + β • tensorVecQ v w := by
    intro M hM
    rw [hK, Submodule.mem_span_pair] at hM
    rcases hM with ⟨α, β, hM⟩
    exact ⟨α, β, hM.symm⟩
  -- Key consequence: for any `M ∈ opKerQ h`, contracting left with `fw` gives `0`, contracting right with `fx` gives `0`!
  have hK_left_fw : ∀ M ∈ opKerQ h, ∀ b : Fin d, fw (fun a => M (a, b)) = 0 := by
    intro M hM b
    obtain ⟨α, β, rfl⟩ := hmem_K M hM
    have hfun : (fun a => (α • tensorVecQ x v + β • tensorVecQ v w) (a, b)) =
        (α * v b) • x + (β * w b) • v := by
      ext a; simp [tensorVecQ]; ring
    rw [hfun, map_add, map_smul, map_smul, hfw_x, hfw_v]; simp
  have hK_right_fx : ∀ M ∈ opKerQ h, ∀ a : Fin d, fx (fun b => M (a, b)) = 0 := by
    intro M hM a
    obtain ⟨α, β, rfl⟩ := hmem_K M hM
    have hfun : (fun b => (α • tensorVecQ x v + β • tensorVecQ v w) (a, b)) =
        (α * x a) • v + (β * v a) • w := by
      ext b; simp [tensorVecQ]; ring
    rw [hfun, map_add, map_smul, map_smul, hfx_v, hfx_w]; simp
  -- Even better: for any `M ∈ opKerQ h`, `α = fx (fun a => fv (fun b => M (a, b)))` and `β = fv (fun a => fw (fun b => M (a, b)))`,
  -- AND `fv (fun a => fv (fun b => M (a, b))) = 0`!
  have hK_vv_zero : ∀ M ∈ opKerQ h, fv (fun a => fv (fun b => M (a, b))) = 0 := by
    intro M hM
    obtain ⟨α, β, rfl⟩ := hmem_K M hM
    have hinner : (fun a => fv (fun b => (α • tensorVecQ x v + β • tensorVecQ v w) (a, b))) =
        α • x := by
      ext a
      have hrow : (fun b => (α • tensorVecQ x v + β • tensorVecQ v w) (a, b)) =
          (α * x a) • v + (β * v a) • w := by ext b; simp [tensorVecQ]; ring
      rw [hrow, map_add, map_smul, map_smul, hfv_v, hfv_w]; simp
    rw [hinner, map_smul, hfv_x, smul_zero]
  -- Every `u ∈ span{x, v} ∩ span{v, w}` is a scalar multiple of `v`!
  have hK_mid_v : ∀ (u : Qudit d),
      (∃ α β : ℂ, u = α • x + β • v) → (∃ γ δ : ℂ, u = γ • v + δ • w) →
      u = fv u • v := by
    rintro u ⟨α, β, hu1⟩ ⟨γ, δ, hu2⟩
    have hfx0 : fx u = 0 := by rw [hu2, map_add, map_smul, map_smul, hfx_v, hfx_w]; simp
    have hα0 : α = 0 := by rw [hu1, map_add, map_smul, map_smul, hfx_x, hfx_v] at hfx0; simpa using hfx0
    have hfv : fv u = β := by rw [hu1, hα0, zero_smul, zero_add, map_smul, hfv_v]; simp
    rw [hfv, hu1, hα0, zero_smul, zero_add]
  -- Any `M ∈ opKerQ h` has every column in `span{x, v}` and every row in `span{v, w}`!
  have hK_col : ∀ M ∈ opKerQ h, ∀ b, ∃ α β : ℂ, (fun a => M (a, b)) = α • x + β • v := by
    intro M hM b; obtain ⟨α, β, rfl⟩ := hmem_K M hM
    refine ⟨α * v b, β * w b, by ext a; simp [tensorVecQ]; ring⟩
  have hK_row : ∀ M ∈ opKerQ h, ∀ a, ∃ γ δ : ℂ, (fun b => M (a, b)) = γ • v + δ • w := by
    intro M hM a; obtain ⟨α, β, rfl⟩ := hmem_K M hM
    refine ⟨α * x a, β * v a, by ext b; simp [tensorVecQ]; ring⟩
  -- For any `ψ` satisfying bonds `(0,1)` and `(1,2)` on `Fin 3`, site 1 is `∝ v`, forcing `ψ ∝ x ⊗ v ⊗ w`!
  have h3_form : ∀ ψ ∈ GroundSpace1DOpenQ h 3,
      ∃ c : ℂ, ∀ s : Fin 3 → Fin d, ψ s = c * (x (s 0) * v (s 1) * w (s 2)) := by
    intro ψ hψ
    have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp (hψ 0 (by decide))
    have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp (hψ 1 (by decide))
    have hs01 : ∀ c, (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) ∈ opKerQ h := by
      intro c; convert h01 (fun _ => c) using 1
      ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    have hs12 : ∀ a, (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) ∈ opKerQ h := by
      intro a; convert h12 (fun _ => a) using 1
      ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    -- For every `(a, c)`, `b ↦ ψ ![a, b, c]` lies in `span{x, v} ∩ span{v, w}`, hence `= m (a, c) * v b`!
    let m : Fin d → Fin d → ℂ := fun a c => fv (fun b => ψ ![a, b, c])
    have hm_eq : ∀ a b c, ψ ![a, b, c] = m a c * v b := fun a b c =>
      congr_fun (hK_mid_v (fun b => ψ ![a, b, c]) (hK_col _ (hs12 a) c) (hK_row _ (hs01 c) a)) b
    -- Apply `fx` on site 0 and `fw` on site 2 to determine `m a c`!
    -- From `(a, b) ↦ ψ ![a, b, c] = α(c) x(a) v(b) + β(c) v(a) w(b)` AND `= m(a, c) v(b)`:
    -- apply `fw` on `b`: `β(c) v(a) = 0`, so `ψ ![a, b, c] = α(c) x(a) v(b)`!
    have hα : ∀ c, ∃ α : ℂ, ∀ a b, ψ ![a, b, c] = α * x a * v b := by
      intro c
      obtain ⟨α, β, hMc⟩ := hmem_K _ (hs01 c)
      have hβ0 : ∀ a, β * v a = 0 := by
        intro a
        have h1 : fw (fun b => ψ ![a, b, c]) = 0 := by
          have hfun : (fun b => ψ ![a, b, c]) = m a c • v := funext (hm_eq a · c)
          rw [hfun, map_smul, hfw_v, smul_zero]
        have h2 : fw (fun b => ψ ![a, b, c]) = β * v a := by
          have hfun : (fun b => ψ ![a, b, c]) = (α * x a) • v + (β * v a) • w := by
            ext b; have := congr_fun hMc (a, b); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              tensorVecQ] at this ⊢; linear_combination this
          rw [hfun, map_add, map_smul, map_smul, hfw_v, hfw_w]; simp
        rw [h2] at h1; exact h1
      refine ⟨α, fun a b => ?_⟩
      have h1 := congr_fun hMc (a, b)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at h1
      have h2 := hβ0 a
      linear_combination h1 + w b * h2
    choose α hα_eq using hα
    -- Similarly from `(b, c) ↦ ψ ![a, b, c] = γ(a) x(b) v(c) + δ(a) v(b) w(c)`, apply `fx` on `b` to kill `γ(a)`!
    have hδ : ∀ a, ∃ δ : ℂ, ∀ b c, ψ ![a, b, c] = δ * v b * w c := by
      intro a
      obtain ⟨γ, δ, hMa⟩ := hmem_K _ (hs12 a)
      have hγ0 : ∀ c, γ * v c = 0 := by
        intro c
        have h1 : fx (fun b => ψ ![a, b, c]) = 0 := by
          have hfun : (fun b => ψ ![a, b, c]) = m a c • v := funext (hm_eq a · c)
          rw [hfun, map_smul, hfx_v, smul_zero]
        have h2 : fx (fun b => ψ ![a, b, c]) = γ * v c := by
          have hfun : (fun b => ψ ![a, b, c]) = (γ * v c) • x + (δ * w c) • v := by
            ext b; have := congr_fun hMa (b, c); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              tensorVecQ] at this ⊢; linear_combination this
          rw [hfun, map_add, map_smul, map_smul, hfx_x, hfx_v]; simp
        rw [h2] at h1; exact h1
      refine ⟨δ, fun b c => ?_⟩
      have h1 := congr_fun hMa (b, c)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorVecQ] at h1
      have h2 := hγ0 c
      linear_combination h1 + x b * h2
    choose δ hδ_eq using hδ
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, map_zero] at hfx_x; exact one_ne_zero hfx_x.symm
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, map_zero] at hfv_v; exact one_ne_zero hfv_v.symm
    have hexx : ∃ a₀, x a₀ ≠ 0 := by by_contra h0; push Not at h0; exact hx_ne (funext h0)
    have hexv : ∃ b₀, v b₀ ≠ 0 := by by_contra h0; push Not at h0; exact hv_ne (funext h0)
    rcases hexx with ⟨a₀, ha₀⟩; rcases hexv with ⟨b₀, hb₀⟩
    refine ⟨δ a₀ / x a₀, fun s => ?_⟩
    have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hs]
    rw [hα_eq (s 2) (s 0) (s 1)]
    have hcmp := (hα_eq (s 2) a₀ b₀).symm.trans (hδ_eq a₀ b₀ (s 2))
    have hαc : α (s 2) = (δ a₀ / x a₀) * w (s 2) := by
      have h1 : (α (s 2) * x a₀) * v b₀ = (δ a₀ * w (s 2)) * v b₀ := by linear_combination hcmp
      have h2 := mul_right_cancel₀ hb₀ h1
      field_simp [ha₀]; linear_combination h2
    rw [hαc]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- (a) `dim G_3(h) ≤ 1`
    let g₀ : QState d (Fin 3) := fun s => x (s 0) * v (s 1) * w (s 2)
    have hle : GroundSpace1DOpenQ h 3 ≤ Submodule.span ℂ {g₀} := by
      intro ψ hψ
      obtain ⟨c, hc⟩ := h3_form ψ hψ
      rw [Submodule.mem_span_singleton]
      exact ⟨c, funext fun s => by simp [g₀, hc s]⟩
    calc Module.finrank ℂ (GroundSpace1DOpenQ h 3)
        ≤ Module.finrank ℂ (Submodule.span ℂ {g₀}) := Submodule.finrank_mono hle
      _ ≤ 1 := (finrank_span_le_card _).trans (by simp)
  · -- (b) `¬ IsFF1DOpenQ h 4`: sites 1 and 2 must BOTH be `∝ v`, forcing `fv(fv(slice(1,2))) = 0`!
    rintro ⟨ψ, hψ, hsat⟩
    have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) ψ).mp (hsat 0 (by decide))
    have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 4) ≠ ⟨2, by decide⟩) ψ).mp (hsat 1 (by decide))
    have h23 := (applyTwoSiteQ_eq_zero_iff h (by decide : (2 : Fin 4) ≠ ⟨3, by decide⟩) ψ).mp (hsat 2 (by decide))
    have hs01 : ∀ c e, (fun p : Fin d × Fin d => ψ ![p.1, p.2, c, e]) ∈ opKerQ h := by
      intro c e; convert h01 ![c, c, c, e] using 1
      ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    have hs12 : ∀ a e, (fun p : Fin d × Fin d => ψ ![a, p.1, p.2, e]) ∈ opKerQ h := by
      intro a e; convert h12 ![a, a, e, e] using 1
      ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    have hs23 : ∀ a b, (fun p : Fin d × Fin d => ψ ![a, b, p.1, p.2]) ∈ opKerQ h := by
      intro a b; convert h23 ![a, b, a, b] using 1
      ext ⟨c, e⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    apply hψ; ext s
    have hs : s = ![s 0, s 1, s 2, s 3] := by funext i; fin_cases i <;> rfl
    rw [hs]
    -- Site 1 (`b`) lies in `span{x, v} ∩ span{v, w}` and site 2 (`c`) lies in `span{x, v} ∩ span{v, w}`!
    have hb_v : ∀ a b c e, ψ ![a, b, c, e] = fv (fun b' => ψ ![a, b', c, e]) * v b := fun a b c e =>
      congr_fun (hK_mid_v (fun b' => ψ ![a, b', c, e]) (hK_col _ (hs12 a e) c) (hK_row _ (hs01 c e) a)) b
    have hc_v : ∀ a b c e, ψ ![a, b, c, e] = fv (fun c' => ψ ![a, b, c', e]) * v c := fun a b c e =>
      congr_fun (hK_mid_v (fun c' => ψ ![a, b, c', e]) (hK_col _ (hs23 a b) e) (hK_row _ (hs12 a e) b)) c
    have hzero_coeff : fv (fun b' => fv (fun c' => ψ ![s 0, b', c', s 3])) = 0 :=
      hK_vv_zero _ (hs12 (s 0) (s 3))
    have hval : ψ ![s 0, s 1, s 2, s 3] =
        fv (fun b' => fv (fun c' => ψ ![s 0, b', c', s 3])) * v (s 1) * v (s 2) := by
      have h1 : (fun b' => ψ ![s 0, b', s 2, s 3]) =
          v (s 2) • (fun b' => fv (fun c' => ψ ![s 0, b', c', s 3])) := by
        ext b'; rw [hc_v (s 0) b' (s 2) (s 3)]; simp [mul_comm]
      rw [hb_v (s 0) (s 1) (s 2) (s 3), h1, map_smul, smul_eq_mul]; ring
    rw [hval, hzero_coeff]; simp
  · -- (c) `¬ IsFF1DPeriodicQ h 3`: EVERY site `(0, 1, 2)` lies in `span{x, v} ∩ span{v, w} = span{v}`,
    --     so `fv(fv(slice(0,1))) = 0` kills `ψ`!
    rintro ⟨ψ, hψ, hsat⟩
    have h01 := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp (hsat 0)
    have h12 := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp (hsat 1)
    have h20 := (applyTwoSiteQ_eq_zero_iff h (by decide : (2 : Fin 3) ≠ ⟨0, by decide⟩) ψ).mp (hsat 2)
    have hs01 : ∀ c, (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) ∈ opKerQ h := by
      intro c; convert h01 (fun _ => c) using 1
      ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    have hs12 : ∀ a, (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) ∈ opKerQ h := by
      intro a; convert h12 (fun _ => a) using 1
      ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    have hs20 : ∀ b, (fun p : Fin d × Fin d => ψ ![p.2, b, p.1]) ∈ opKerQ h := by
      intro b; convert h20 (fun _ => b) using 1
      ext ⟨c, a⟩; simp only [sliceQ]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    apply hψ; ext s
    have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]
    have ha_v : ∀ a b c, ψ ![a, b, c] = fv (fun a' => ψ ![a', b, c]) * v a := fun a b c =>
      congr_fun (hK_mid_v (fun a' => ψ ![a', b, c]) (hK_col _ (hs01 c) b) (hK_row _ (hs20 b) c)) a
    have hb_v : ∀ a b c, ψ ![a, b, c] = fv (fun b' => ψ ![a, b', c]) * v b := fun a b c =>
      congr_fun (hK_mid_v (fun b' => ψ ![a, b', c]) (hK_col _ (hs12 a) c) (hK_row _ (hs01 c) a)) b
    have hzero_coeff : fv (fun a' => fv (fun b' => ψ ![a', b', s 2])) = 0 :=
      hK_vv_zero _ (hs01 (s 2))
    have hval : ψ ![s 0, s 1, s 2] =
        fv (fun a' => fv (fun b' => ψ ![a', b', s 2])) * v (s 0) * v (s 1) := by
      have h1 : (fun a' => ψ ![a', s 1, s 2]) =
          v (s 1) • (fun a' => fv (fun b' => ψ ![a', b', s 2])) := by
        ext a'; rw [hb_v a' (s 1) (s 2)]; simp [mul_comm]
      rw [ha_v (s 0) (s 1) (s 2), h1, map_smul, smul_eq_mul]; ring
    rw [hval, hzero_coeff]; simp

/-- **Exact 1D Open Cutoff for `dim K ≤ 2` (`rank ≥ d^2 - 2`, qutrit `r = 7`, all `d ≥ 1`)**:
    frustration-freeness at `L = 4` implies frustration-freeness for EVERY `L`. -/
theorem cutoff_1d_open_dimK_le_two {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (opKerQ h) ≤ 2) (h4 : IsFF1DOpenQ h 4) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases hle1 : Module.finrank ℂ (opKerQ h) ≤ 1
  · exact (cutoff_1d_open_dimK_le_one h hle1 (isFF1DOpenQ_mono (by omega) h4)).1
  · have hdim2 : Module.finrank ℂ (opKerQ h) = 2 := by omega
    rcases dimK_eq_two_classify h hdim2 (isFF1DOpenQ_mono (by omega) h4) with
      ⟨v, hv, hmem⟩ | ⟨S, hdimS, hsub⟩ | ⟨x, v, w, hli, hK⟩
    · exact isFF1DOpenQ_of_tensorSelf_mem hv hmem
    · obtain ⟨hS, _, _, hlift, hiff, _⟩ := restrict_to_subspace h S hdimS hsub
      have h4S : IsFF1DOpen hS 4 := (isFF1DOpenQ_two_iff hS 4).mp ((hiff 4 (by omega)).mpr h4)
      have hallS := cutoff_1d_open_upper hS h4S
      intro L
      exact hlift L ((isFF1DOpenQ_two_iff hS L).mpr (hallS L))
    · exact absurd h4 (indep_chain_obstructions h hli hK).2.1

/-- **Exact 1D Periodic Cutoff for `dim K ≤ 2` (`rank ≥ d^2 - 2`, qutrit `r = 7`, all `d ≥ 1`)**:
    frustration-freeness on a periodic 3-ring implies frustration-freeness on EVERY ring `L ≥ 2`. -/
theorem cutoff_1d_periodic_dimK_le_two {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (opKerQ h) ≤ 2) (h3 : IsFF1DPeriodicQ h 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L := by
  have h3_open : IsFF1DOpenQ h 3 := by
    rcases h3 with ⟨ψ, hψ, hsat⟩
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hmod : (⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact hsat i
  by_cases hle1 : Module.finrank ℂ (opKerQ h) ≤ 1
  · exact (cutoff_1d_open_dimK_le_one h hle1 h3_open).2
  · have hdim2 : Module.finrank ℂ (opKerQ h) = 2 := by omega
    rcases dimK_eq_two_classify h hdim2 h3_open with
      ⟨v, hv, hmem⟩ | ⟨S, hdimS, hsub⟩ | ⟨x, v, w, hli, hK⟩
    · exact isFF1DPeriodicQ_of_tensorSelf_mem hv hmem
    · obtain ⟨hS, _, _, _, _, hiffP⟩ := restrict_to_subspace h S hdimS hsub
      have h3S : IsFF1DPeriodic hS 3 := (isFF1DPeriodicQ_two_iff hS 3).mp ((hiffP 3 (by omega)).mpr h3)
      have hallS := cutoff_1d_periodic_upper hS h3S
      intro L hL
      exact (hiffP L hL).mp ((isFF1DPeriodicQ_two_iff hS L).mpr (hallS L hL))
    · exact absurd h3 (indep_chain_obstructions h hli hK).2.2

/-- Sharpness of `dim K = 2` 1D open cutoff `= 4` for all `d ≥ 3` (including qutrit `r = 7`):
    the 2-edge directed path `0 → 1 → 2` is PSD, rank `d^2 - 2`, FF at `L = 3`, frustrated at `L = 4`. -/
theorem cutoff_1d_open_dimK_two_sharp {d : ℕ} (hd : 3 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d - 2 ∧
      IsFF1DOpenQ h 3 ∧ ¬ IsFF1DOpenQ h 4 := by
  let adj : Fin d → Fin d → Bool :=
    fun a b => decide ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2))
  let h : TwoQuditOp d := diagOpQ adj
  let p01 : Fin d × Fin d := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p12 : Fin d × Fin d := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let e01 : TwoQudit d := Pi.single p01 1
  let e12 : TwoQudit d := Pi.single p12 1
  have hpne : p01 ≠ p12 := by intro e; have := congr_arg (fun p => p.1.val) e; simp [p01, p12] at this
  have hli : LinearIndependent ℂ ![e01, e12] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg; rw [Fin.sum_univ_two] at hg
    have h0 := congr_fun hg p01
    have h1 := congr_fun hg p12
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, e01, e12, Pi.single_eq_same,
      Pi.single_eq_of_ne hpne, Pi.single_eq_of_ne hpne.symm, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    intro i; fin_cases i; exact h0; exact h1
  have hker : opKerQ h = Submodule.span ℂ (Set.range ![e01, e12]) := by
    ext v
    rw [mem_opKerQ_diagOpQ_iff]
    constructor
    · intro hv
      have hv_eq : v = v p01 • e01 + v p12 • e12 := by
        ext ⟨a, b⟩
        by_cases h1 : (a, b) = p01
        · rw [h1]; simp [e01, e12, hpne]
        · by_cases h2 : (a, b) = p12
          · rw [h2]; simp [e01, e12, hpne.symm]
          · have hfalse : adj a b = false := by
              simp only [adj, decide_eq_false_iff_not]; rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
              · exact h1 (Prod.ext (Fin.ext ha) (Fin.ext hb))
              · exact h2 (Prod.ext (Fin.ext ha) (Fin.ext hb))
            simp [e01, e12, h1, h2, hv a b hfalse]
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · intro hv a b hab
      simp only [adj, decide_eq_false_iff_not] at hab
      have hne1 : (a, b) ≠ p01 := fun e => hab (Or.inl ⟨congr_arg (fun p => p.1.val) e, congr_arg (fun p => p.2.val) e⟩)
      have hne2 : (a, b) ≠ p12 := fun e => hab (Or.inr ⟨congr_arg (fun p => p.1.val) e, congr_arg (fun p => p.2.val) e⟩)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [e01, e12, hne1, hne2]
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
  have hdimK : Module.finrank ℂ (opKerQ h) = 2 := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d - 2 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have : 2 ≤ d * d := by nlinarith
    omega
  refine ⟨h, posSemidef_diagOpQ adj, hrk, ?_, ?_⟩
  · rw [isFF1DOpenQ_diag_iff]
    refine ⟨fun i => ⟨i.val, by omega⟩, fun i hi => ?_⟩
    fin_cases i <;> simp [adj] at hi ⊢
  · rw [isFF1DOpenQ_diag_iff]
    rintro ⟨w, hw⟩
    have h01 := hw 0 (by omega)
    have h12 := hw 1 (by omega)
    have h23 := hw 2 (by omega)
    have e1 : (⟨(0 : Fin 4).val + 1, by omega⟩ : Fin 4) = 1 := rfl
    have e2 : (⟨(1 : Fin 4).val + 1, by omega⟩ : Fin 4) = 2 := rfl
    rw [e1] at h01; rw [e2] at h12
    simp only [adj, decide_eq_true_eq] at h01 h12 h23
    omega

/-- **`dim K = 2` and `dim G_3 ≥ 2` implies FF for ALL `L` (all `d ≥ 1`)**! -/
theorem dimK_eq_two_g3_ge_two_ff {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) = 2)
    (hdim3 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have h3 : IsFF1DOpenQ h 3 := by rw [isFF1DOpenQ_iff_finrank_pos]; omega
  rcases dimK_eq_two_classify h hdimK h3 with
    ⟨v, hv, hmem⟩ | ⟨S, hdimS, hsub⟩ | ⟨x, v, w, hli, hK⟩
  · exact isFF1DOpenQ_of_tensorSelf_mem hv hmem
  · obtain ⟨hS, hker_dim, hG_dim, hlift, _, _⟩ := restrict_to_subspace h S hdimS hsub
    have hdimKS : Module.finrank ℂ (opKerQ hS) = 2 := by rw [hker_dim, hdimK]
    have hdim3S : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ hS 3) := by rw [hG_dim 3 (by omega)]; exact hdim3
    intro L
    exact hlift L (qubit_dimK_two_g3_ge_two_ff hS hdimKS hdim3S L)
  · have hle1 := (indep_chain_obstructions h hli hK).1
    omega

/-- Helper: degree `1 × 3 → 4` left multiplication in `QuadAlg R`. -/
def algMulL3 {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (x : Qudit d) : QuadAlg R 3 →ₗ[ℂ] QuadAlg R 4 :=
  (QuadIdeal R 3).mapQ (QuadIdeal R 4) (mulLQ x) fun _ hv => mulLQ_mem_quadIdeal R x hv

/-- Helper: associativity `x · (u · y) = (x · u) · y` from `A_2` to `A_4`. -/
lemma algMul3_assoc {d : ℕ} (R : Submodule ℂ (TwoQudit d)) (x y : Qudit d) (u : QuadAlg R 2) :
    algMulL3 R x (algMulR2 R y u) =
      (QuadIdeal R 3).mapQ (QuadIdeal R 4) (mulRQ y) (fun _ hv => mulRQ_mem_quadIdeal R y hv)
        (algMulL2 R x u) := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) u
  change (QuadIdeal R 4).mkQ (mulLQ x (mulRQ y φ)) = (QuadIdeal R 4).mkQ (mulRQ y (mulLQ x φ))
  congr 1; ext s
  simp only [mulLQ, mulRQ, LinearMap.coe_mk, AddHom.coe_mk]
  have hmid : Fin.init (Fin.tail s) = Fin.tail (Fin.init s) := by funext i; fin_cases i <;> rfl
  have h0 : s (0 : Fin 4) = s (Fin.castSucc 0) := rfl
  have h3 : s (Fin.last 2).succ = s (Fin.last 3) := rfl
  change x (s 0) * (φ (Fin.init (Fin.tail s)) * y (s (Fin.last 2).succ)) =
    (x (s (Fin.castSucc 0)) * φ (Fin.tail (Fin.init s))) * y (s (Fin.last 3))
  rw [hmid, h0, h3]; ring

/-- Helper: if a family of linear maps `f : Qudit d →ₗ[ℂ] (U →ₗ[ℂ] W)` with `dim U = 2` has every
    `f z` non-injective, and `∑_z range (f z)` has `finrank ≥ 2`, then all `f z` share a nonzero
    common kernel vector `u₀ ∈ U`! -/
private lemma common_ker_of_rank_le_one_dim2 {d : ℕ} {U W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (hU : Module.finrank ℂ U = 2)
    (f : Qudit d →ₗ[ℂ] (U →ₗ[ℂ] W))
    (hnot_inj : ∀ z : Qudit d, ¬ Function.Injective (f z))
    (hrange : 2 ≤ Module.finrank ℂ (↥(⨆ z : Qudit d, LinearMap.range (f z)))) :
    ∃ u₀ : U, u₀ ≠ 0 ∧ ∀ z : Qudit d, f z u₀ = 0 := by
  classical
  have hker_ne : ∀ z : Qudit d, ∃ u : U, u ≠ 0 ∧ f z u = 0 := by
    intro z
    have hne : LinearMap.ker (f z) ≠ ⊥ := fun hbot => hnot_inj z (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨u, hu_ne, hu_mem⟩
  -- Pick `z₀` with `f z₀ ≠ 0` (exists since `2 ≤ finrank (⨆ range)`).
  have hex_z0 : ∃ z₀ : Qudit d, f z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ z : Qudit d, LinearMap.range (f z)) = ⊥ := by
      simp [hall]
    rw [hbot, finrank_bot] at hrange; omega
  rcases hex_z0 with ⟨z₀, hz₀⟩
  obtain ⟨u₀, hu₀_ne, hfz₀_u₀⟩ := hker_ne z₀
  -- Pick `u₁` completing `{u₀, u₁}` to a basis of `U`, so `f z₀ u₁ ≠ 0`!
  have hex_u1 : ∃ u₁ : U, f z₀ u₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz₀ (LinearMap.ext hall)
  rcases hex_u1 with ⟨u₁, hfz₀_u₁⟩
  have hli : LinearIndependent ℂ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_two] at hg
    have hm := congr_arg (f z₀) hg
    simp only [map_add, map_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      hfz₀_u₀, smul_zero, zero_add, map_zero] at hm
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hm).resolve_right hfz₀_u₁
    rw [hg1, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu₀_ne
    intro i; fin_cases i; exact hg0; exact hg1
  let bU : Module.Basis (Fin 2) ℂ U := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hU]; simp)
  have hspan_u : ∀ u : U, u = bU.repr u 0 • u₀ + bU.repr u 1 • u₁ := by
    intro u; have h1 := (bU.sum_repr u).symm; rw [Fin.sum_univ_two] at h1; simpa [bU] using h1
  -- If `∀ z, f z u₀ = 0`, done! Otherwise pick `z₁` with `f z₁ u₀ ≠ 0` and derive `⨆ range ≤ span{f z₀ u₁}`!
  by_cases hall : ∀ z : Qudit d, f z u₀ = 0
  · exact ⟨u₀, hu₀_ne, hall⟩
  · exfalso
    push Not at hall
    rcases hall with ⟨z₁, hz₁_u₀⟩
    -- Check that for EVERY `z`, `f z u₀` and `f z u₁` both lie in `span {f z₀ u₁}`!
    -- Step A: first show `f z₁ u₀ ∈ span {f z₀ u₁}` using `f (t • z₀ + z₁)` non-injective for all `t : ℂ`!
    -- Let `w₀ := f z₀ u₁ ≠ 0`. For any `z` with `f z u₀ ≠ 0`, `f z u₀` must be `∝ w₀`!
    have hprop : ∀ z : Qudit d, f z u₀ ∈ Submodule.span ℂ {f z₀ u₁} ∧ f z u₁ ∈ Submodule.span ℂ {f z₀ u₁} := by
      -- First prove `f z u₀ ∈ span {f z₀ u₁}` for EVERY `z`!
      have hfu0 : ∀ z : Qudit d, f z u₀ ∈ Submodule.span ℂ {f z₀ u₁} := by
        intro z
        by_cases h0 : f z u₀ = 0
        · rw [h0]; exact Submodule.zero_mem _
        · -- `f (z₀ + z)` has a nonzero kernel vector `α • u₀ + β • u₁`!
          -- Wait: for ANY `t : ℂ`, `f (t • z₀ + z)` has a nonzero kernel vector `α(t) • u₀ + β(t) • u₁`:
          -- `α(t) • f z u₀ + β(t) • (t • f z₀ u₁ + f z u₁) = 0`!
          -- If `f z u₀` and `f z₀ u₁` are linearly independent, then `β(t)` can be nonzero ONLY when
          -- `f z u₁ ∈ span {f z u₀, f z₀ u₁}` AND `t` is fixed to at most ONE value!
          -- Wait: pick `t = 0` (`f z`) AND `t = 1` (`f (z₀ + z)`) AND `t = 2` (`f (2 • z₀ + z)`)!
          have hker_t : ∀ t : ℂ, ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
              α • f z u₀ + β • (t • f z₀ u₁ + f z u₁) = 0 := by
            intro t
            obtain ⟨v, hv_ne, hv0⟩ := hker_ne (t • z₀ + z)
            refine ⟨bU.repr v 0, bU.repr v 1, ?_, ?_⟩
            · by_contra hboth; push Not at hboth
              apply hv_ne; rw [hspan_u v, hboth.1, hboth.2]; simp
            · rw [hspan_u v, map_add, map_smul, map_smul] at hv0
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hfz₀_u₀,
                smul_zero, zero_add] at hv0
              exact hv0
          obtain ⟨α₁, β₁, hne1, heq1⟩ := hker_t 1
          obtain ⟨α₂, β₂, hne2, heq2⟩ := hker_t 2
          have hβ1 : β₁ ≠ 0 := by
            intro hβ0; rw [hβ0, zero_smul, add_zero] at heq1
            have hα0 : α₁ = 0 := (smul_eq_zero.mp heq1).resolve_right h0
            exact hne1.elim (fun h => h hα0) (fun h => h hβ0)
          have hβ2 : β₂ ≠ 0 := by
            intro hβ0; rw [hβ0, zero_smul, add_zero] at heq2
            have hα0 : α₂ = 0 := (smul_eq_zero.mp heq2).resolve_right h0
            exact hne2.elim (fun h => h hα0) (fun h => h hβ0)
          -- Eliminate `f z u₁`: `β₁⁻¹ • heq1 - β₂⁻¹ • heq2`:
          -- `(β₁⁻¹ * α₁ - β₂⁻¹ * α₂) • f z u₀ - f z₀ u₁ = 0`!
          have helim : (β₂⁻¹ * α₂ - β₁⁻¹ * α₁) • f z u₀ + f z₀ u₁ = 0 := by
            have h1 : (β₁⁻¹ * α₁) • f z u₀ + ((1 : ℂ) • f z₀ u₁ + f z u₁) = 0 := by
              have h := congr_arg (fun w : W => β₁⁻¹ • w) heq1
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ1, one_smul, smul_zero] at h
              exact h
            have h2 : (β₂⁻¹ * α₂) • f z u₀ + ((2 : ℂ) • f z₀ u₁ + f z u₁) = 0 := by
              have h := congr_arg (fun w : W => β₂⁻¹ • w) heq2
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ2, one_smul, smul_zero] at h
              exact h
            have hsub : (β₂⁻¹ * α₂) • f z u₀ + ((2 : ℂ) • f z₀ u₁ + f z u₁) -
                ((β₁⁻¹ * α₁) • f z u₀ + ((1 : ℂ) • f z₀ u₁ + f z u₁)) = 0 := by
              rw [h2, h1, sub_self]
            have h21 : (2 : ℂ) • f z₀ u₁ - (1 : ℂ) • f z₀ u₁ = f z₀ u₁ := by
              rw [← sub_smul]; norm_num
            rw [sub_smul, ← h21]
            have hsimp : (β₂⁻¹ * α₂) • f z u₀ - (β₁⁻¹ * α₁) • f z u₀ + ((2 : ℂ) • f z₀ u₁ - (1 : ℂ) • f z₀ u₁) =
                (β₂⁻¹ * α₂) • f z u₀ + ((2 : ℂ) • f z₀ u₁ + f z u₁) -
                ((β₁⁻¹ * α₁) • f z u₀ + ((1 : ℂ) • f z₀ u₁ + f z u₁)) := by abel
            rw [hsimp]; exact hsub
          have hcoef_ne : β₂⁻¹ * α₂ - β₁⁻¹ * α₁ ≠ 0 := by
            intro hc0; rw [hc0, zero_smul, zero_add] at helim; exact hfz₀_u₁ helim
          rw [Submodule.mem_span_singleton]
          refine ⟨-(β₂⁻¹ * α₂ - β₁⁻¹ * α₁)⁻¹, ?_⟩
          have h1 : (β₂⁻¹ * α₂ - β₁⁻¹ * α₁) • f z u₀ = -(f z₀ u₁) := eq_neg_of_add_eq_zero_left helim
          have h2 := congr_arg (fun w : W => (β₂⁻¹ * α₂ - β₁⁻¹ * α₁)⁻¹ • w) h1
          simp only [smul_smul, inv_mul_cancel₀ hcoef_ne, one_smul, smul_neg] at h2
          rw [neg_smul]; exact h2.symm
      -- Now for EVERY `z`, `f z u₁ ∈ span {f z₀ u₁}` too!
      intro z
      refine ⟨hfu0 z, ?_⟩
      -- Pick `z'` among `{z, z + z₁}` with `f z' u₀ ≠ 0`!
      have hfu1_of_nz : ∀ z' : Qudit d, f z' u₀ ≠ 0 → f z' u₁ ∈ Submodule.span ℂ {f z₀ u₁} := by
        intro z' hz'0
        obtain ⟨v, hv_ne, hv0⟩ := hker_ne z'
        rw [hspan_u v, map_add, map_smul, map_smul] at hv0
        have hβ : bU.repr v 1 ≠ 0 := by
          intro hβ0; rw [hβ0, zero_smul, add_zero] at hv0
          have hα0 : bU.repr v 0 = 0 := (smul_eq_zero.mp hv0).resolve_right hz'0
          apply hv_ne; rw [hspan_u v, hα0, hβ0]; simp
        have h1 : bU.repr v 1 • f z' u₁ = -(bU.repr v 0 • f z' u₀) := eq_neg_of_add_eq_zero_right hv0
        have h2 := congr_arg (fun w : W => (bU.repr v 1)⁻¹ • w) h1
        simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul, smul_neg] at h2
        rw [h2]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hfu0 z'))
      by_cases hz0 : f z u₀ ≠ 0
      · exact hfu1_of_nz z hz0
      · push Not at hz0
        have hz1' : f (z + z₁) u₀ ≠ 0 := by
          rw [map_add, LinearMap.add_apply, hz0, zero_add]; exact hz₁_u₀
        have hsum_mem := hfu1_of_nz (z + z₁) hz1'
        have hz1_mem := hfu1_of_nz z₁ hz₁_u₀
        have heq : f z u₁ = f (z + z₁) u₁ - f z₁ u₁ := by
          rw [map_add, LinearMap.add_apply, add_sub_cancel_right]
        rw [heq]; exact Submodule.sub_mem _ hsum_mem hz1_mem
    have hle : (⨆ z : Qudit d, LinearMap.range (f z)) ≤ Submodule.span ℂ {f z₀ u₁} := by
      rw [iSup_le_iff]
      rintro z _ ⟨u, rfl⟩
      rw [hspan_u u, map_add, map_smul, map_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hprop z).1)
        (Submodule.smul_mem _ _ (hprop z).2)
    have hdim_le : Module.finrank ℂ (↥(⨆ z : Qudit d, LinearMap.range (f z))) ≤ 1 :=
      (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
    omega

/-- Exact duality separation: if `v ∉ QuadIdeal (rowSpaceQ h) L`, there exists `Φ ∈ GroundSpace1DOpenQ h L`
    with `v ⬝ᵥ Φ ≠ 0`. Conversely, every `w ∈ QuadIdeal (rowSpaceQ h) L` satisfies `w ⬝ᵥ Φ = 0` for all
    `Φ ∈ GroundSpace1DOpenQ h L`. -/
lemma dotProduct_eq_zero_of_mem_quadIdeal {d L : ℕ} (h : TwoQuditOp d)
    {w : QState d (Fin L)} (hw : w ∈ QuadIdeal (rowSpaceQ h) L)
    {Φ : QState d (Fin L)} (hΦ : Φ ∈ GroundSpace1DOpenQ h L) :
    w ⬝ᵥ Φ = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, hi, t, r, hr, rfl⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [embedRelQ_dotProduct]
    have hslice := ((applyTwoSiteQ_eq_zero_iff h hne Φ).mp (hΦ i hi)) t
    exact (mem_opKerQ_iff_forall_rowSpaceQ h _).mp hslice r hr
  · simp
  · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
  · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]

lemma exists_groundState_dot_ne_zero {d L : ℕ} (h : TwoQuditOp d)
    {v : QState d (Fin L)} (hv : v ∉ QuadIdeal (rowSpaceQ h) L) :
    ∃ Φ ∈ GroundSpace1DOpenQ h L, v ⬝ᵥ Φ ≠ 0 := by
  classical
  let R := rowSpaceQ h
  let I := QuadIdeal R L
  let q := I.mkQ v
  have hq : q ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero I).mp h0)
  let b := Module.finBasis ℂ (QuadAlg R L)
  have hexk : ∃ k, b.repr q k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hq; exact b.repr.injective (by ext k; simpa [Submodule.mkQ_apply] using hall k)
  rcases hexk with ⟨k, hk⟩
  let F : QState d (Fin L) →ₗ[ℂ] ℂ := b.coord k ∘ₗ I.mkQ
  let Φ : QState d (Fin L) := fun s => F (Pi.single s 1)
  have hdot : ∀ w : QState d (Fin L), w ⬝ᵥ Φ = F w := by
    intro w
    have hw_exp : w = ∑ s : Fin L → Fin d, w s • Pi.single s (1 : ℂ) := by
      ext s'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw_exp, map_sum]
    simp only [dotProduct, Φ, map_smul, smul_eq_mul]
  refine ⟨Φ, ?_, by rw [hdot]; exact hk⟩
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro r hr
  rw [← embedRelQ_dotProduct, hdot]
  have hmem : embedRelQ i hi t r ∈ I := Submodule.subset_span ⟨i, hi, t, r, hr, rfl⟩
  change b.coord k (Submodule.Quotient.mk (embedRelQ i hi t r)) = 0
  rw [(Submodule.Quotient.mk_eq_zero I).mpr hmem, map_zero]

/-- Helper: if `dim G_3(h) = 2` and `2 ≤ dim G_4(h)` and NO `z` has `algMulL3 (rowSpaceQ h) z`
    injective, then `h` is FF for ALL `L`! -/
private lemma no_inj_algMulL3_imp_ff {d : ℕ} (h : TwoQuditOp d)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2)
    (hdim4 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4))
    (hnot_inj : ∀ z : Qudit d, ¬ Function.Injective (algMulL3 (rowSpaceQ h) z)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  have hdimA3 : Module.finrank ℂ (QuadAlg R 3) = 2 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim3
  have hdimA4 : 2 ≤ Module.finrank ℂ (QuadAlg R 4) := by
    rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  let f : Qudit d →ₗ[ℂ] (QuadAlg R 3 →ₗ[ℂ] QuadAlg R 4) :=
    { toFun := fun z => algMulL3 R z
      map_add' := fun z₁ z₂ => by
        apply LinearMap.ext; intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) q
        change (QuadIdeal R 4).mkQ (mulLQ (z₁ + z₂) φ) =
          (QuadIdeal R 4).mkQ (mulLQ z₁ φ) + (QuadIdeal R 4).mkQ (mulLQ z₂ φ)
        rw [← map_add]; congr 1; ext s; simp [mulLQ, add_mul]
      map_smul' := fun c z => by
        apply LinearMap.ext; intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) q
        change (QuadIdeal R 4).mkQ (mulLQ (c • z) φ) = c • (QuadIdeal R 4).mkQ (mulLQ z φ)
        rw [← map_smul]; congr 1; ext s; simp only [mulLQ, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul]; ring }
  have hrange_top : (⨆ z : Qudit d, LinearMap.range (f z)) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 4) q
    have hφ_exp : φ = ∑ a : Fin d, mulLQ (Pi.single a 1) (fun t => φ (Fin.cons a t)) := by
      ext s
      simp only [Finset.sum_apply, mulLQ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (s 0)]
      · simp [Fin.cons_self_tail]
      · intro a _ ha; simp [Pi.single_apply, Ne.symm ha]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hφ_exp, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine Submodule.mem_iSup_of_mem (Pi.single a 1) ?_
    exact ⟨(QuadIdeal R 3).mkQ (fun t => φ (Fin.cons a t)), rfl⟩
  have hrange_dim : 2 ≤ Module.finrank ℂ (↥(⨆ z : Qudit d, LinearMap.range (f z))) := by
    rw [hrange_top, finrank_top]; exact hdimA4
  obtain ⟨u₀, hu₀_ne, hu₀_ann⟩ := common_ker_of_rank_le_one_dim2 hdimA3 f hnot_inj hrange_dim
  obtain ⟨v₀, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) u₀
  have hv₀_nmem : v₀ ∉ QuadIdeal R 3 := fun hm => hu₀_ne ((Submodule.Quotient.mk_eq_zero _).mpr hm)
  -- `evalV₀ : G_3(h) →ₗ ℂ` is nonzero, so `H := ker evalV₀ ≤ G_3(h)` has `finrank H = 1`!
  let evalV₀ : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => v₀ ⬝ᵥ Φ.val
      map_add' := fun Φ₁ Φ₂ => by simp [dotProduct_add]
      map_smul' := fun c Φ => by simp [dotProduct_smul] }
  have heval_ne : evalV₀ ≠ 0 := by
    obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hv₀_nmem
    intro h0; exact hdot (congr_arg (fun g : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ => g ⟨Φ, hΦ⟩) h0)
  have hdim_ker : Module.finrank ℂ (LinearMap.ker evalV₀) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalV₀
    rw [hdim3] at hrn
    have hpos : 0 < Module.finrank ℂ (LinearMap.range evalV₀) := by
      rw [Module.finrank_pos_iff]
      have hne : LinearMap.range evalV₀ ≠ ⊥ := by
        intro hbot; apply heval_ne; ext Φ
        have : evalV₀ Φ ∈ (⊥ : Submodule ℂ ℂ) := hbot ▸ ⟨Φ, rfl⟩
        exact this
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨⟨⟨y, hy_mem⟩, 0, fun e => hy_ne (congr_arg Subtype.val e)⟩⟩
    have hle1 : Module.finrank ℂ (LinearMap.range evalV₀) ≤ 1 := by
      calc Module.finrank ℂ (LinearMap.range evalV₀)
          ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℂ
    omega
  let H : Submodule ℂ (QState d (Fin 3)) := (LinearMap.ker evalV₀).map (GroundSpace1DOpenQ h 3).subtype
  have hdim_H : Module.finrank ℂ H = 1 :=
    (Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 3).subtype Subtype.val_injective
      (LinearMap.ker evalV₀)).finrank_eq.symm.trans hdim_ker
  let bH := Module.finBasisOfFinrankEq ℂ H hdim_H
  let Φ₀ : QState d (Fin 3) := (bH 0).val
  have hΦ₀_mem : Φ₀ ∈ GroundSpace1DOpenQ h 3 := by
    change (bH 0).val ∈ GroundSpace1DOpenQ h 3
    rcases (bH 0).2 with ⟨φ, _, hφ⟩; rw [← hφ]; exact φ.2
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 => bH.ne_zero 0 (Subtype.ext h0)
  -- For EVERY `Ψ ∈ G_4(h)` and EVERY `a : Fin d`, `t ↦ Ψ (Fin.cons a t)` lies in `H = span {Φ₀}`!
  have hΨ_cons_H : ∀ (Ψ : GroundSpace1DOpenQ h 4) (a : Fin d),
      ∃ α : ℂ, (fun t : Fin 3 → Fin d => Ψ.val (Fin.cons a t)) = α • Φ₀ := by
    intro Ψ a
    have hmem3 : (fun t : Fin 3 → Fin d => Ψ.val (Fin.cons a t)) ∈ GroundSpace1DOpenQ h 3 :=
      cons_mem_groundSpace1DOpenQ Ψ.2 a
    have hmem_ker : (⟨fun t => Ψ.val (Fin.cons a t), hmem3⟩ : GroundSpace1DOpenQ h 3) ∈ LinearMap.ker evalV₀ := by
      change v₀ ⬝ᵥ (fun t => Ψ.val (Fin.cons a t)) = 0
      have hmul_ideal : mulLQ (Pi.single a 1) v₀ ∈ QuadIdeal R 4 :=
        (Submodule.Quotient.mk_eq_zero _).mp (hu₀_ann (Pi.single a 1))
      have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hmul_ideal Ψ.2
      have heq : mulLQ (Pi.single a 1) v₀ ⬝ᵥ Ψ.val = v₀ ⬝ᵥ (fun t => Ψ.val (Fin.cons a t)) := by
        let eCons : Fin d × (Fin 3 → Fin d) ≃ (Fin 4 → Fin d) :=
          { toFun := fun ⟨b, t⟩ => Fin.cons b t
            invFun := fun s => (s 0, Fin.tail s)
            left_inv := fun ⟨b, t⟩ => Prod.ext (by simp) (by simp)
            right_inv := fun s => Fin.cons_self_tail s }
        rw [dotProduct, ← Fintype.sum_equiv eCons _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp [eCons, mulLQ]
        · intro b _ hb
          refine Finset.sum_eq_zero fun t _ => ?_
          simp [eCons, mulLQ, Pi.single_apply, hb]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rwa [← heq]
    have hmem_H : (fun t : Fin 3 → Fin d => Ψ.val (Fin.cons a t)) ∈ H :=
      ⟨⟨fun t => Ψ.val (Fin.cons a t), hmem3⟩, hmem_ker, rfl⟩
    let el : H := ⟨fun t => Ψ.val (Fin.cons a t), hmem_H⟩
    refine ⟨bH.repr el 0, ?_⟩
    have h1 := (bH.sum_repr el).symm
    rw [Fin.sum_univ_one] at h1
    exact congr_arg Subtype.val h1
  -- Since `2 ≤ dim G_4(h)`, pick two linearly independent `Ψ₁, Ψ₂ ∈ G_4(h)` -> `x₁, x₂` linearly independent!
  let b4 := Module.finBasis ℂ (GroundSpace1DOpenQ h 4)
  let Ψ₁ := b4 ⟨0, by omega⟩
  let Ψ₂ := b4 ⟨1, by omega⟩
  choose x₁ hx₁ using fun a => hΨ_cons_H Ψ₁ a
  choose x₂ hx₂ using fun a => hΨ_cons_H Ψ₂ a
  have hΨ₁_eq : ∀ s : Fin 4 → Fin d, Ψ₁.val s = x₁ (s 0) * Φ₀ (Fin.tail s) := fun s => by
    have h1 := congr_fun (hx₁ (s 0)) (Fin.tail s)
    rwa [Fin.cons_self_tail] at h1
  have hΨ₂_eq : ∀ s : Fin 4 → Fin d, Ψ₂.val s = x₂ (s 0) * Φ₀ (Fin.tail s) := fun s => by
    have h1 := congr_fun (hx₂ (s 0)) (Fin.tail s)
    rwa [Fin.cons_self_tail] at h1
  have hx_li : LinearIndependent ℂ ![x₁, x₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_two] at hg
    have hlin : g 0 • Ψ₁ + g 1 • Ψ₂ = 0 := by
      apply Subtype.ext; ext s
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hΨ₁_eq s, hΨ₂_eq s]
      have ha := congr_fun hg (s 0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha
      linear_combination Φ₀ (Fin.tail s) * ha
    have hsum : ∑ i : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h 4)),
        (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • b4 i = 0 := by
      let i0 : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h 4)) := ⟨0, by omega⟩
      let i1 : Fin (Module.finrank ℂ (GroundSpace1DOpenQ h 4)) := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
          (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • b4 i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
        have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
        simp [h1, h2]
      rw [hrest, add_zero]
      simpa [i0, i1, Ψ₁, Ψ₂] using hlin
    have hzero := Fintype.linearIndependent_iff.mp b4.linearIndependent _ hsum
    intro j; fin_cases j
    · simpa using hzero ⟨0, by omega⟩
    · simpa using hzero ⟨1, by omega⟩
  -- Pick `c₀` such that `M₀ := (a, b) ↦ Φ₀ ![a, b, c₀]` is nonzero!
  have hex_Φ₀ : ∃ a₀ b₀ c₀ : Fin d, Φ₀ ![a₀, b₀, c₀] ≠ 0 := by
    by_contra hall; push Not at hall; apply hΦ₀_ne; ext s
    have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]; exact hall (s 0) (s 1) (s 2)
  rcases hex_Φ₀ with ⟨a₀, b₀, c₀, hΦ₀_nz⟩
  let M₀ : TwoQudit d := fun p => Φ₀ ![p.1, p.2, c₀]
  have hM₀_ne : M₀ ≠ 0 := fun h0 => hΦ₀_nz (congr_fun h0 (a₀, b₀))
  -- Fixing site 3 of `Ψ₁, Ψ₂` to `c₀` gives `x₁ ⊗ M₀ ∈ G_3(h)` and `x₂ ⊗ M₀ ∈ G_3(h)`!
  let G₁ : QState d (Fin 3) := fun t => x₁ (t 0) * M₀ (t 1, t 2)
  let G₂ : QState d (Fin 3) := fun t => x₂ (t 0) * M₀ (t 1, t 2)
  have hG₁_mem : G₁ ∈ GroundSpace1DOpenQ h 3 := by
    have heq : G₁ = fun t => Ψ₁.val (Fin.snoc t c₀) := by
      ext t; rw [hΨ₁_eq (Fin.snoc t c₀)]
      have h0 : Fin.snoc (α := fun _ => Fin d) t c₀ 0 = t 0 :=
        Fin.snoc_castSucc (α := fun _ => Fin d) c₀ t 0
      have htl : Fin.tail (Fin.snoc (α := fun _ => Fin d) t c₀) = ![t 1, t 2, c₀] := by
        funext i; fin_cases i
        · exact Fin.snoc_castSucc (α := fun _ => Fin d) c₀ t 1
        · exact Fin.snoc_castSucc (α := fun _ => Fin d) c₀ t 2
        · exact Fin.snoc_last (α := fun _ => Fin d) c₀ t
      rw [h0, htl]
    rw [heq]; exact snoc_mem_groundSpace1DOpenQ Ψ₁.2 c₀
  have hG₂_mem : G₂ ∈ GroundSpace1DOpenQ h 3 := by
    have heq : G₂ = fun t => Ψ₂.val (Fin.snoc t c₀) := by
      ext t; rw [hΨ₂_eq (Fin.snoc t c₀)]
      have h0 : Fin.snoc (α := fun _ => Fin d) t c₀ 0 = t 0 :=
        Fin.snoc_castSucc (α := fun _ => Fin d) c₀ t 0
      have htl : Fin.tail (Fin.snoc (α := fun _ => Fin d) t c₀) = ![t 1, t 2, c₀] := by
        funext i; fin_cases i
        · exact Fin.snoc_castSucc (α := fun _ => Fin d) c₀ t 1
        · exact Fin.snoc_castSucc (α := fun _ => Fin d) c₀ t 2
        · exact Fin.snoc_last (α := fun _ => Fin d) c₀ t
      rw [h0, htl]
    rw [heq]; exact snoc_mem_groundSpace1DOpenQ Ψ₂.2 c₀
  have hG_li : LinearIndependent ℂ ![(⟨G₁, hG₁_mem⟩ : GroundSpace1DOpenQ h 3), ⟨G₂, hG₂_mem⟩] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_two] at hg
    have hval := congr_arg Subtype.val hg
    have hx0 : g 0 • x₁ + g 1 • x₂ = 0 := by
      ext a
      have h1 := congr_fun hval ![a, a₀, b₀]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, G₁, G₂, M₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h1 ⊢
      exact mul_right_cancel₀ hΦ₀_nz (by linear_combination h1)
    exact Fintype.linearIndependent_iff.mp hx_li g (by rw [Fin.sum_univ_two]; exact hx0)
  -- Since `dim G_3(h) = 2`, `{G₁, G₂}` is a BASIS of `G_3(h)`!
  let b3 : Module.Basis (Fin 2) ℂ (GroundSpace1DOpenQ h 3) :=
    basisOfLinearIndependentOfCardEqFinrank hG_li (by rw [hdim3]; simp)
  -- Therefore `Φ₀ ∈ G_3(h)` equals `u ⊗ M₀` for a nonzero `u = α • x₁ + β • x₂`!
  let α := b3.repr ⟨Φ₀, hΦ₀_mem⟩ 0
  let β := b3.repr ⟨Φ₀, hΦ₀_mem⟩ 1
  let u : Qudit d := α • x₁ + β • x₂
  have hΦ₀_uM : ∀ t : Fin 3 → Fin d, Φ₀ t = u (t 0) * M₀ (t 1, t 2) := by
    intro t
    have h1 := (b3.sum_repr ⟨Φ₀, hΦ₀_mem⟩).symm
    rw [Fin.sum_univ_two] at h1
    have h2 := congr_fun (congr_arg Subtype.val h1) t
    simp only [b3, coe_basisOfLinearIndependentOfCardEqFinrank, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, G₁, G₂, u, α, β] at h2 ⊢
    linear_combination h2
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hΦ₀_ne; ext t; rw [hΦ₀_uM t, hu0]; simp
  -- Look at `Ψ₁(a, b, c, b₀) = x₁ a * Φ₀ ![b, c, b₀] = x₁ a * u b * M₀ (c, b₀)` as a state in `G_3(h)`!
  let y : Qudit d := fun c => M₀ (c, b₀)
  have hy_ne : y ≠ 0 := fun h0 => hΦ₀_nz (by simpa [y, M₀] using congr_fun h0 a₀)
  have hxy_mem : (fun t : Fin 3 → Fin d => x₁ (t 0) * u (t 1) * y (t 2)) ∈ GroundSpace1DOpenQ h 3 := by
    have heq : (fun t : Fin 3 → Fin d => x₁ (t 0) * u (t 1) * y (t 2)) =
        fun t => Ψ₁.val (Fin.snoc t b₀) := by
      ext t; rw [hΨ₁_eq (Fin.snoc t b₀)]
      have h0 : Fin.snoc (α := fun _ => Fin d) t b₀ 0 = t 0 :=
        Fin.snoc_castSucc (α := fun _ => Fin d) b₀ t 0
      have htl : Fin.tail (Fin.snoc (α := fun _ => Fin d) t b₀) = ![t 1, t 2, b₀] := by
        funext i; fin_cases i
        · exact Fin.snoc_castSucc (α := fun _ => Fin d) b₀ t 1
        · exact Fin.snoc_castSucc (α := fun _ => Fin d) b₀ t 2
        · exact Fin.snoc_last (α := fun _ => Fin d) b₀ t
      rw [h0, htl, hΦ₀_uM]; simp [y]; ring
    rw [heq]; exact snoc_mem_groundSpace1DOpenQ Ψ₁.2 b₀
  -- Since `{G₁, G₂}` spans `G_3(h)`, `x₁ ⊗ u ⊗ y = (γ₁ • x₁ + γ₂ • x₂) ⊗ M₀`!
  let γ₁ := b3.repr ⟨_, hxy_mem⟩ 0
  let γ₂ := b3.repr ⟨_, hxy_mem⟩ 1
  have hxy_eq : ∀ a b c : Fin d, x₁ a * u b * y c = (γ₁ * x₁ a + γ₂ * x₂ a) * M₀ (b, c) := by
    intro a b c
    have h1 := (b3.sum_repr ⟨_, hxy_mem⟩).symm
    rw [Fin.sum_univ_two] at h1
    have h2 := congr_fun (congr_arg Subtype.val h1) ![a, b, c]
    simp only [b3, coe_basisOfLinearIndependentOfCardEqFinrank, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, G₁, G₂, γ₁, γ₂] at h2 ⊢
    linear_combination h2
  -- Contract on site `0` with dual functional `f₁` of `{x₁, x₂}` to get `u ⊗ y = γ₁ • M₀`!
  obtain ⟨f₁, _, hf₁₁, hf₁₂, _, _⟩ := exists_dual_pair hx_li
  have hu_y_M₀ : ∀ b c : Fin d, u b * y c = γ₁ * M₀ (b, c) := by
    intro b c
    have hsum : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * u b * y c) =
        ∑ a : Fin d, f₁ (Pi.single a 1) * ((γ₁ * x₁ a + γ₂ * x₂ a) * M₀ (b, c)) :=
      Finset.sum_congr rfl fun a _ => by rw [hxy_eq a b c]
    have hlhs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * u b * y c) = u b * y c := by
      have hs : ∑ a : Fin d, f₁ (Pi.single a 1) * (x₁ a * u b * y c) =
          (∑ a, f₁ (Pi.single a 1) * x₁ a) * (u b * y c) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hs, ← linearMap_apply_eq_sum f₁ x₁, hf₁₁, one_mul]
    have hrhs : ∑ a : Fin d, f₁ (Pi.single a 1) * ((γ₁ * x₁ a + γ₂ * x₂ a) * M₀ (b, c)) = γ₁ * M₀ (b, c) := by
      have hs : ∑ a : Fin d, f₁ (Pi.single a 1) * ((γ₁ * x₁ a + γ₂ * x₂ a) * M₀ (b, c)) =
          (γ₁ * (∑ a, f₁ (Pi.single a 1) * x₁ a) + γ₂ * (∑ a, f₁ (Pi.single a 1) * x₂ a)) * M₀ (b, c) := by
        rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hs, ← linearMap_apply_eq_sum f₁ x₁, ← linearMap_apply_eq_sum f₁ x₂, hf₁₁, hf₁₂]; ring
    rw [hlhs, hrhs] at hsum; exact hsum
  have hγ₁ : γ₁ ≠ 0 := by
    intro h0
    have hexy : ∃ c₁, y c₁ ≠ 0 := by by_contra hall; push Not at hall; exact hy_ne (funext hall)
    have hexu : ∃ b₁, u b₁ ≠ 0 := by by_contra hall; push Not at hall; exact hu_ne (funext hall)
    rcases hexy with ⟨c₁, hc₁⟩; rcases hexu with ⟨b₁, hb₁⟩
    have h1 := hu_y_M₀ b₁ c₁
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hb₁ hc₁ h1
  -- Therefore `Φ₀(a, b, c) = γ₁⁻¹ * u a * u b * y c`! Its `(0, 1)`-slice at `c₁` gives `u ⊗ u ∈ opKerQ h`!
  have hexy : ∃ c₁ : Fin d, y c₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hy_ne (funext hall)
  rcases hexy with ⟨c₁, hc₁⟩
  have h01 := ((applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ₀).mp
    (hΦ₀_mem 0 (by decide))) (fun _ => c₁)
  have hslice : sliceQ Φ₀ 0 ⟨1, by decide⟩ (fun _ => c₁) = (γ₁⁻¹ * y c₁) • tensorVecQ u u := by
    ext ⟨a, b⟩
    simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
    have hs : setTwoQ (fun _ : Fin 3 => c₁) 0 ⟨1, by decide⟩ a b = ![a, b, c₁] := by
      funext i; fin_cases i <;> simp [setTwoQ]
    rw [hs, hΦ₀_uM]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hM := hu_y_M₀ b c₁
    field_simp [hγ₁]; linear_combination u a * hM.symm
  rw [hslice] at h01
  have huu : tensorVecQ u u ∈ opKerQ h := by
    have hcoeff : γ₁⁻¹ * y c₁ ≠ 0 := mul_ne_zero (inv_ne_zero hγ₁) hc₁
    have hsm := (opKerQ h).smul_mem (γ₁⁻¹ * y c₁)⁻¹ h01
    rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm
  exact isFF1DOpenQ_of_tensorSelf_mem hu_ne huu

/-- **Universal Theorem (`dim K = 3, dim G_3 = 2, dim G_4 ≥ 2, IsFF1DOpenQ h 5 → ∀ L, IsFF1DOpenQ h L`, ALL `d ≥ 1`)**:
    Completely handles the `dim G_3 = 2, dim G_4 ≥ 2` branch of `dim K = 3` in every local dimension `d`! -/
theorem dimK_eq_three_g3_two_g4_ge_two_ff {d : ℕ} (h : TwoQuditOp d)
    (hdimK : Module.finrank ℂ (opKerQ h) = 3)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2)
    (hdim4 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4))
    (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- Step 1: Helper extracting a codimension-1 subspace `K' ⊊ opKerQ h` containing ALL `(0, 1)`-slices
  --         of EVERY `Φ ∈ GroundSpace1DOpenQ h 3` whenever some `z` makes `algMulL3 (rowSpaceQ h) z` injective!
  have hleft_sub : ∀ (h' : TwoQuditOp d),
      Module.finrank ℂ (opKerQ h') = 3 →
      Module.finrank ℂ (GroundSpace1DOpenQ h' 3) = 2 →
      2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 4) →
      (∃ z : Qudit d, Function.Injective (algMulL3 (rowSpaceQ h') z)) →
      ∃ K' : Submodule ℂ (TwoQudit d), K' ≤ opKerQ h' ∧ Module.finrank ℂ K' = 2 ∧
        ∀ Φ ∈ GroundSpace1DOpenQ h' 3, ∀ t : Fin 3 → Fin d, sliceQ Φ 0 ⟨1, by decide⟩ t ∈ K' := by
    intro h' hK' h3' _ ⟨z, hz_inj⟩
    let R' := rowSpaceQ h'
    have hdimA2 : Module.finrank ℂ (QuadAlg R' 2) = 3 := by
      rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
      exact hK'
    have hdimA3 : Module.finrank ℂ (QuadAlg R' 3) = 2 := by
      rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact h3'
    -- `algMulL2 R' z : A_2 → A_3` goes from dim 3 to dim 2, so its kernel is nontrivial!
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (algMulL2 R' z)) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL2 R' z)
      have hle : Module.finrank ℂ (LinearMap.range (algMulL2 R' z)) ≤ 2 :=
        (Submodule.finrank_le _).trans (by omega)
      omega
    have hker_ne : LinearMap.ker (algMulL2 R' z) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    -- For EVERY `y : Qudit d`, `algMulL3 R' z (algMulR2 R' y u) = (z · u) · y = 0`, so `algMulR2 R' y u = 0`!
    have hu_right : ∀ y : Qudit d, algMulR2 R' y u = 0 := by
      intro y
      apply hz_inj
      rw [map_zero, algMul3_assoc]
      have hzu : algMulL2 R' z u = 0 := hu_mem
      rw [hzu, map_zero]
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R' 2) u
    have hv_nmem : v ∉ QuadIdeal R' 2 := fun hm => hu_ne ((Submodule.Quotient.mk_eq_zero _).mpr hm)
    let v2 : TwoQudit d := fun p => v ![p.1, p.2]
    let evalV : opKerQ h' →ₗ[ℂ] ℂ :=
      { toFun := fun M => v2 ⬝ᵥ M.val
        map_add' := fun M₁ M₂ => by simp [dotProduct_add]
        map_smul' := fun c M => by simp [dotProduct_smul] }
    have heval_ne : evalV ≠ 0 := by
      obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h' hv_nmem
      let M : TwoQudit d := fun p => Φ ![p.1, p.2]
      have hM_mem : M ∈ opKerQ h' := by
        by_cases hd0 : d = 0
        · subst hd0; change h' *ᵥ M = 0; ext ⟨a, _⟩; exact Fin.elim0 a
        · have hsat := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 2) ≠ ⟨1, by decide⟩) Φ).mp
            (hΦ 0 (by decide))) (fun _ => ⟨0, Nat.pos_of_ne_zero hd0⟩)
          convert hsat using 1
          ext ⟨a, b⟩; simp only [sliceQ, M]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
      have hdot_eq : v2 ⬝ᵥ M = v ⬝ᵥ Φ := by
        let e2 : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
          { toFun := fun p => ![p.1, p.2]
            invFun := fun s => (s 0, s 1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun s => by funext i; fin_cases i <;> rfl }
        exact Fintype.sum_equiv e2 _ _ fun _ => rfl
      intro h0
      have h1 := congr_arg (fun g : opKerQ h' →ₗ[ℂ] ℂ => g ⟨M, hM_mem⟩) h0
      exact hdot (by rwa [← hdot_eq])
    have hdim_kerV : Module.finrank ℂ (LinearMap.ker evalV) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalV
      rw [hK'] at hrn
      have hpos : 0 < Module.finrank ℂ (LinearMap.range evalV) := by
        rw [Module.finrank_pos_iff]
        have hne : LinearMap.range evalV ≠ ⊥ := by
          intro hbot; apply heval_ne; ext M
          have : evalV M ∈ (⊥ : Submodule ℂ ℂ) := hbot ▸ ⟨M, rfl⟩
          exact this
        obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact ⟨⟨⟨y, hy_mem⟩, 0, fun e => hy_ne (congr_arg Subtype.val e)⟩⟩
      have hle1 : Module.finrank ℂ (LinearMap.range evalV) ≤ 1 :=
        (Submodule.finrank_le _).trans (by simp)
      omega
    let K' : Submodule ℂ (TwoQudit d) := (LinearMap.ker evalV).map (opKerQ h').subtype
    have hK'_le : K' ≤ opKerQ h' := by rintro _ ⟨M, _, rfl⟩; exact M.2
    have hK'_dim : Module.finrank ℂ K' = 2 :=
      (Submodule.equivMapOfInjective (opKerQ h').subtype Subtype.val_injective
        (LinearMap.ker evalV)).finrank_eq.symm.trans hdim_kerV
    refine ⟨K', hK'_le, hK'_dim, fun Φ hΦ t => ?_⟩
    have hmemK : sliceQ Φ 0 ⟨1, by decide⟩ t ∈ opKerQ h' :=
      ((applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp (hΦ 0 (by decide))) t
    refine ⟨⟨sliceQ Φ 0 ⟨1, by decide⟩ t, hmemK⟩, ?_, rfl⟩
    change v2 ⬝ᵥ sliceQ Φ 0 ⟨1, by decide⟩ t = 0
    have hmul_ideal : mulRQ (Pi.single (t 2) 1) v ∈ QuadIdeal R' 3 :=
      (Submodule.Quotient.mk_eq_zero _).mp (hu_right (Pi.single (t 2) 1))
    have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h' hmul_ideal hΦ
    have heq : mulRQ (Pi.single (t 2) 1) v ⬝ᵥ Φ = v2 ⬝ᵥ sliceQ Φ 0 ⟨1, by decide⟩ t := by
      let e3 : ((Fin d × Fin d) × Fin d) ≃ (Fin 3 → Fin d) :=
        { toFun := fun ⟨⟨a, b⟩, c⟩ => ![a, b, c]
          invFun := fun s => ((s 0, s 1), s 2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun s => by funext i; fin_cases i <;> rfl }
      rw [dotProduct, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single (t 2)]
      · refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
        have hinit : Fin.init ![a, b, t 2] = ![a, b] := by funext i; fin_cases i <;> rfl
        have hset : setTwoQ t 0 ⟨1, by decide⟩ a b = ![a, b, t 2] := by
          funext i; fin_cases i <;> simp [setTwoQ]
        simp only [e3, Equiv.coe_fn_mk, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, v2, sliceQ]
        rw [hinit, hset]; simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
        simp [e3, mulRQ, Pi.single_apply, hc]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rwa [← heq]
  -- Check left side on `h`:
  by_cases hL_inj : ∃ z : Qudit d, Function.Injective (algMulL3 (rowSpaceQ h) z)
  · obtain ⟨K', hK'_le, hK'_dim, hK'_slices⟩ := hleft_sub h hdimK hdim3 hdim4 hL_inj
    -- Check right side by passing to `revOp h`!
    have hrev_dimK : Module.finrank ℂ (opKerQ (revOp h)) = 3 := by
      let eSwapK : opKerQ h ≃ₗ[ℂ] opKerQ (revOp h) :=
        { toFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mpr M.2⟩
          invFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mp M.2⟩
          left_inv := fun M => Subtype.ext rfl
          right_inv := fun M => Subtype.ext rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [← eSwapK.finrank_eq, hdimK]
    have hrev_dimG : ∀ n : ℕ, Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) =
        Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
      intro n
      let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
        { toFun := fun ψ => ⟨fun s => ψ.val (fun k => s (Fin.rev k)), fun i hi => by
            have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
            rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]
            intro t; rw [mem_opKerQ_revOp_iff]
            let j : Fin n := ⟨n - 2 - i.val, by omega⟩
            have hj : j.val + 1 < n := by dsimp [j]; omega
            have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
            have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ.val).mp (ψ.2 j hj)) (fun k => t (Fin.rev k))
            have hslice : (fun p : Fin d × Fin d =>
                sliceQ (fun s => ψ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
                sliceQ ψ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) := by
              ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg ψ.val; funext k; simp only [setTwoQ]
              have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
                constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
                  simp only [Fin.val_rev, j] at this ⊢ <;> omega
              have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
                constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
                  simp only [Fin.val_rev, j] at this ⊢ <;> omega
              by_cases h1 : k = j
              · subst h1
                have hr1 : Fin.rev j = ⟨i.val + 1, hi⟩ := hrev_i1.mpr rfl
                simp [hr1, hne.symm]
              · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
                by_cases h2 : k = ⟨j.val + 1, hj⟩
                · subst h2
                  have hr0 : Fin.rev ⟨j.val + 1, hj⟩ = i := hrev_i.mpr rfl
                  simp [hr0, h1]
                · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e)
                  simp [hr0, hr1, h1, h2]
            rwa [hslice]⟩
          invFun := fun φ => ⟨fun s => φ.val (fun k => s (Fin.rev k)), fun i hi => by
            have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
            rw [applyTwoSiteQ_eq_zero_iff h hne]
            intro t
            let j : Fin n := ⟨n - 2 - i.val, by omega⟩
            have hj : j.val + 1 < n := by dsimp [j]; omega
            have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
            have hsatj := ((applyTwoSiteQ_eq_zero_iff (revOp h) hnej φ.val).mp (φ.2 j hj)) (fun k => t (Fin.rev k))
            rw [mem_opKerQ_revOp_iff] at hsatj
            have hslice : sliceQ (fun s => φ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t =
                (fun p : Fin d × Fin d => sliceQ φ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) (p.2, p.1)) := by
              ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg φ.val; funext k; simp only [setTwoQ]
              have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
                constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
                  simp only [Fin.val_rev, j] at this ⊢ <;> omega
              have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
                constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
                  simp only [Fin.val_rev, j] at this ⊢ <;> omega
              by_cases h1 : k = j
              · subst h1
                have hr1 : Fin.rev j = ⟨i.val + 1, hi⟩ := hrev_i1.mpr rfl
                simp [hr1, hne.symm]
              · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
                by_cases h2 : k = ⟨j.val + 1, hj⟩
                · subst h2
                  have hr0 : Fin.rev ⟨j.val + 1, hj⟩ = i := hrev_i.mpr rfl
                  simp [hr0, h1]
                · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e)
                  simp [hr0, hr1, h1, h2]
            rwa [hslice]⟩
          left_inv := fun ψ => Subtype.ext (by ext s; simp [Fin.rev_rev])
          right_inv := fun φ => Subtype.ext (by ext s; simp [Fin.rev_rev])
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eG.finrank_eq.symm
    have hrev_dim3 : Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) = 2 := by
      rw [hrev_dimG 3, hdim3]
    have hrev_dim4 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 4) := by
      rw [hrev_dimG 4]; exact hdim4
    by_cases hR_inj : ∃ z : Qudit d, Function.Injective (algMulL3 (rowSpaceQ (revOp h)) z)
    · obtain ⟨K''_rev, hK''_rev_le, hK''_rev_dim, hK''_rev_slices⟩ :=
        hleft_sub (revOp h) hrev_dimK hrev_dim3 hrev_dim4 hR_inj
      -- Swap coordinates of `K''_rev` back to get `K'' ≤ opKerQ h` of dim 2 containing all `(1, 2)`-slices of `G_3(h)`!
      let swapMap : TwoQudit d ≃ₗ[ℂ] TwoQudit d :=
        { toFun := fun M p => M (p.2, p.1)
          invFun := fun M p => M (p.2, p.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let K'' : Submodule ℂ (TwoQudit d) := K''_rev.map swapMap.toLinearMap
      have hK''_le : K'' ≤ opKerQ h := by
        rintro _ ⟨M, hM, rfl⟩
        exact (mem_opKerQ_revOp_iff h M).mp (hK''_rev_le hM)
      have hK''_dim : Module.finrank ℂ K'' = 2 := by
        rw [LinearEquiv.finrank_map_eq, hK''_rev_dim]
      have hK''_slices : ∀ Φ ∈ GroundSpace1DOpenQ h 3, ∀ t : Fin 3 → Fin d,
          sliceQ Φ 1 ⟨2, by decide⟩ t ∈ K'' := by
        intro Φ hΦ t
        let Φrev : QState d (Fin 3) := fun s => Φ (fun k => s (Fin.rev k))
        have hΦrev : Φrev ∈ GroundSpace1DOpenQ (revOp h) 3 := by
          intro i hi
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]
          intro t'; rw [mem_opKerQ_revOp_iff]
          let j : Fin 3 := ⟨1 - i.val, by omega⟩
          have hj : j.val + 1 < 3 := by dsimp [j]; omega
          have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej Φ).mp (hΦ j hj)) (fun k => t' (Fin.rev k))
          have hslice : (fun p : Fin d × Fin d => sliceQ Φrev i ⟨i.val + 1, hi⟩ t' (p.2, p.1)) =
              sliceQ Φ j ⟨j.val + 1, hj⟩ (fun k => t' (Fin.rev k)) := by
            ext ⟨a, b⟩; simp only [sliceQ, Φrev]; congr 1; funext k
            fin_cases i <;> fin_cases k <;> simp [j, setTwoQ] at hi ⊢
          rwa [hslice]
        have hmem_rev := hK''_rev_slices Φrev hΦrev (fun k => t (Fin.rev k))
        refine ⟨sliceQ Φrev 0 ⟨1, by decide⟩ (fun k => t (Fin.rev k)), hmem_rev, ?_⟩
        ext ⟨a, b⟩
        simp only [swapMap, LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          sliceQ, Φrev]
        congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      -- Compare `K'` and `K''`!
      by_cases hKK : K' = K''
      · -- `K' = K''`: `G_3(h) ≤ G_3(opOfSubspace K')` with `dim K' = 2` -> `dimK_eq_two_g3_ge_two_ff`!
        let h' := opOfSubspace K'
        have hker' : opKerQ h' = K' := opKerQ_opOfSubspace K'
        have hG3_le : GroundSpace1DOpenQ h 3 ≤ GroundSpace1DOpenQ h' 3 := by
          intro Φ hΦ i hi
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff h' hne]
          intro t; rw [hker']
          fin_cases i
          · exact hK'_slices Φ hΦ t
          · rw [hKK]; exact hK''_slices Φ hΦ t
          · simp at hi
        have hdim3' : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3) := by
          rw [← hdim3]; exact Submodule.finrank_mono hG3_le
        have hff' := dimK_eq_two_g3_ge_two_ff h' (by rw [hker', hK'_dim]) hdim3'
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [hker']; exact hK'_le) (hff' L)
      · -- `K' ≠ K''`: `K_mid := K' ⊓ K''` has `dim K_mid ≤ 1`, and restricting `Υ ∈ G_5(h) \ {0}`
        -- to sites `(1, 2, 3)` gives a nonzero state in `G_3(opOfSubspace K_mid)` -> `cutoff_1d_open_dimK_le_one`!
        let Kmid : Submodule ℂ (TwoQudit d) := K' ⊓ K''
        have hmid_le1 : Module.finrank ℂ Kmid ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hle2 : Module.finrank ℂ Kmid ≤ 2 := (Submodule.finrank_mono inf_le_left).trans (by omega)
          have heq1 : Kmid = K' := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
          have heq2 : Kmid = K'' := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
          exact hKK (heq1.symm.trans heq2)
        let hmid := opOfSubspace Kmid
        have hker_mid : opKerQ hmid = Kmid := opKerQ_opOfSubspace Kmid
        rcases h5 with ⟨Υ, hΥ_ne, hΥ_sat⟩
        have hex5 : ∃ s₀ : Fin 5 → Fin d, Υ s₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hΥ_ne (funext hall)
        rcases hex5 with ⟨s₀, hs₀⟩
        let φ : QState d (Fin 3) := fun t => Υ ![s₀ 0, t 0, t 1, t 2, s₀ 4]
        have hφ_ne : φ ≠ 0 := by
          intro h0; apply hs₀
          have h1 := congr_fun h0 ![s₀ 1, s₀ 2, s₀ 3]
          have hs : ![s₀ 0, s₀ 1, s₀ 2, s₀ 3, s₀ 4] = s₀ := by funext i; fin_cases i <;> rfl
          simpa [φ, hs] using h1
        -- Every 3-site window of `Υ` lies in `G_3(h)`!
        have hwin012 : ∀ e3 e4 : Fin d, (fun u : Fin 3 → Fin d => Υ ![u 0, u 1, u 2, e3, e4]) ∈ GroundSpace1DOpenQ h 3 := by
          intro e3 e4
          have h4 := snoc_mem_groundSpace1DOpenQ hΥ_sat e4
          have h3 := snoc_mem_groundSpace1DOpenQ h4 e3
          convert h3 using 1; ext u; congr 1; funext i; fin_cases i <;> rfl
        have hwin123 : ∀ e0 e4 : Fin d, (fun u : Fin 3 → Fin d => Υ ![e0, u 0, u 1, u 2, e4]) ∈ GroundSpace1DOpenQ h 3 := by
          intro e0 e4
          have h4 := snoc_mem_groundSpace1DOpenQ hΥ_sat e4
          have h3 := cons_mem_groundSpace1DOpenQ h4 e0
          convert h3 using 1; ext u; congr 1; funext i; fin_cases i <;> rfl
        have hwin234 : ∀ e0 e1 : Fin d, (fun u : Fin 3 → Fin d => Υ ![e0, e1, u 0, u 1, u 2]) ∈ GroundSpace1DOpenQ h 3 := by
          intro e0 e1
          have h4 := cons_mem_groundSpace1DOpenQ hΥ_sat e0
          have h3 := cons_mem_groundSpace1DOpenQ h4 e1
          convert h3 using 1; ext u; congr 1; funext i; fin_cases i <;> rfl
        have hmid_ff3 : IsFF1DOpenQ hmid 3 := by
          refine ⟨φ, hφ_ne, fun i hi => ?_⟩
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff hmid hne]
          intro t; rw [hker_mid]
          fin_cases i
          · -- Bond `(0, 1)` of `φ` is `(0, 1)` of `win123` (in `K'`) AND `(1, 2)` of `win012` (in `K''`)!
            constructor
            · exact hK'_slices φ (hwin123 (s₀ 0) (s₀ 4)) t
            · have h2 := hK''_slices _ (hwin012 (t 2) (s₀ 4)) ![s₀ 0, t 0, t 1]
              have heq : sliceQ φ 0 ⟨(0 : Fin 3).val + 1, hi⟩ t =
                  sliceQ (fun u => Υ ![u 0, u 1, u 2, t 2, s₀ 4]) 1 ⟨2, by decide⟩ ![s₀ 0, t 0, t 1] := by
                ext ⟨a, b⟩; simp only [sliceQ, φ]; apply congr_arg Υ; funext k; fin_cases k <;> simp [setTwoQ]
              change sliceQ φ 0 ⟨(0 : Fin 3).val + 1, hi⟩ t ∈ K''
              rw [heq]; exact h2
          · -- Bond `(1, 2)` of `φ` is `(0, 1)` of `win234` (in `K'`) AND `(1, 2)` of `win123` (in `K''`)!
            constructor
            · have h1 := hK'_slices _ (hwin234 (s₀ 0) (t 0)) ![t 1, t 2, s₀ 4]
              have heq : sliceQ φ 1 ⟨(1 : Fin 3).val + 1, hi⟩ t =
                  sliceQ (fun u => Υ ![s₀ 0, t 0, u 0, u 1, u 2]) 0 ⟨1, by decide⟩ ![t 1, t 2, s₀ 4] := by
                ext ⟨a, b⟩; simp only [sliceQ, φ]; apply congr_arg Υ; funext k; fin_cases k <;> simp [setTwoQ]
              change sliceQ φ 1 ⟨(1 : Fin 3).val + 1, hi⟩ t ∈ K'
              rw [heq]; exact h1
            · exact hK''_slices φ (hwin123 (s₀ 0) (s₀ 4)) t
          · simp at hi
        have hff_mid := (cutoff_1d_open_dimK_le_one hmid (by rw [hker_mid]; exact hmid_le1) hmid_ff3).1
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [hker_mid]; exact inf_le_left.trans hK'_le) (hff_mid L)
    · push Not at hR_inj
      have hff_rev := no_inj_algMulL3_imp_ff (revOp h) hrev_dim3 hrev_dim4 hR_inj
      intro L
      exact (isFF1DOpenQ_revOp_iff h L).mp (hff_rev L)
  · push Not at hL_inj
    exact no_inj_algMulL3_imp_ff h hdim3 hdim4 hL_inj


/-! ### Part 5: Exact Qutrit Rank-6 (`dim K = 3`) 1D Open Cutoff `= 5` -/

/-- Sharpness of `dim K = 2` 1D periodic cutoff `= 3` for all `d ≥ 2` (including qutrit `r = 7`):
    the 2-cycle `0 ↔ 1` is PSD, rank `d^2 - 2`, periodic FF at `L = 2`, frustrated at `L = 3`. -/
theorem cutoff_1d_periodic_dimK_two_sharp {d : ℕ} (hd : 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = d * d - 2 ∧
      IsFF1DPeriodicQ h 2 ∧ ¬ IsFF1DPeriodicQ h 3 := by
  let adj : Fin d → Fin d → Bool :=
    fun a b => decide ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0))
  let h : TwoQuditOp d := diagOpQ adj
  let p01 : Fin d × Fin d := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin d × Fin d := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let e01 : TwoQudit d := Pi.single p01 1
  let e10 : TwoQudit d := Pi.single p10 1
  have hpne : p01 ≠ p10 := by intro e; have := congr_arg (fun p => p.1.val) e; simp [p01, p10] at this
  have hli : LinearIndependent ℂ ![e01, e10] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have h0 := congr_fun hg p01
    have h1 := congr_fun hg p10
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, e01, e10, Pi.single_eq_same,
      Pi.single_eq_of_ne hpne, Pi.single_eq_of_ne hpne.symm, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    intro i; fin_cases i; exact h0; exact h1
  have hker : opKerQ h = Submodule.span ℂ (Set.range ![e01, e10]) := by
    ext v; rw [mem_opKerQ_diagOpQ_iff]; constructor
    · intro hv
      have hv_eq : v = v p01 • e01 + v p10 • e10 := by
        ext ⟨a, b⟩
        by_cases h1 : (a, b) = p01
        · rw [h1]; simp [e01, e10, hpne]
        · by_cases h2 : (a, b) = p10
          · rw [h2]; simp [e01, e10, hpne.symm]
          · have hfalse : adj a b = false := by
              simp only [adj, decide_eq_false_iff_not]; rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
              · exact h1 (Prod.ext (Fin.ext ha) (Fin.ext hb))
              · exact h2 (Prod.ext (Fin.ext ha) (Fin.ext hb))
            simp [e01, e10, h1, h2, hv a b hfalse]
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · intro hv a b hab
      simp only [adj, decide_eq_false_iff_not] at hab
      have hne1 : (a, b) ≠ p01 := fun e => hab (Or.inl ⟨congr_arg (fun p => p.1.val) e, congr_arg (fun p => p.2.val) e⟩)
      have hne2 : (a, b) ≠ p10 := fun e => hab (Or.inr ⟨congr_arg (fun p => p.1.val) e, congr_arg (fun p => p.2.val) e⟩)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [e01, e10, hne1, hne2]
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
  have hdimK : Module.finrank ℂ (opKerQ h) = 2 := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hrk : Module.finrank ℂ (rowSpaceQ h) = d * d - 2 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h
    have : 2 ≤ d * d := by nlinarith
    omega
  refine ⟨h, posSemidef_diagOpQ adj, hrk, ?_, ?_⟩
  · change IsFF1DPeriodicQ (diagOpQ adj) 2
    rw [isFF1DPeriodicQ_diag_iff adj (by decide)]
    refine ⟨fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun i => ?_⟩
    fin_cases i <;> simp [adj]
  · change ¬ IsFF1DPeriodicQ (diagOpQ adj) 3
    rw [isFF1DPeriodicQ_diag_iff adj (by decide)]
    rintro ⟨w, hw⟩
    have h01 := hw 0
    have h12 := hw 1
    have h20 := hw 2
    have e1 : (⟨((0 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
    have e2 : (⟨((1 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
    have e0 : (⟨((2 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
    rw [e1] at h01; rw [e2] at h12; rw [e0] at h20
    simp only [adj, decide_eq_true_eq] at h01 h12 h20
    omega

/-- Helper: given a subspace `S ≤ V` and `v ∉ S`, there exists a linear functional `γ : V →ₗ[ℂ] ℂ`
    vanishing on `S` with `γ v ≠ 0`. -/
private lemma exists_functional_vanishing_on {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) {v : V} (hv : v ∉ S) :
    ∃ γ : V →ₗ[ℂ] ℂ, (∀ s ∈ S, γ s = 0) ∧ γ v ≠ 0 := by
  classical
  let b := Module.finBasis ℂ (V ⧸ S)
  have hq : S.mkQ v ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hex : ∃ k, b.repr (S.mkQ v) k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hq; exact b.repr.injective (by ext k; simpa [Submodule.mkQ_apply] using hall k)
  rcases hex with ⟨k, hk⟩
  refine ⟨b.coord k ∘ₗ S.mkQ, fun s hs => ?_, hk⟩
  change b.coord k (Submodule.Quotient.mk s) = 0
  rw [(Submodule.Quotient.mk_eq_zero S).mpr hs, map_zero]

/-- Helper: if three linear functionals `α, β, γ : V →ₗ[ℂ] ℂ` satisfy `∀ z, α z * β z * γ z = 0`
    and `α z₁ ≠ 0`, `β z₂ ≠ 0`, then `γ = 0`. -/
private lemma linear_triple_prod_zero_imp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α β γ : V →ₗ[ℂ] ℂ) (hprod : ∀ z : V, α z * β z * γ z = 0)
    {z₁ z₂ : V} (hα : α z₁ ≠ 0) (hβ : β z₂ ≠ 0) :
    ∀ z : V, γ z = 0 := by
  have hexw : ∃ w : V, α w ≠ 0 ∧ β w ≠ 0 := by
    by_cases h1 : β z₁ ≠ 0
    · exact ⟨z₁, hα, h1⟩
    · push Not at h1
      by_cases h2 : α z₂ ≠ 0
      · exact ⟨z₂, h2, hβ⟩
      · push Not at h2
        refine ⟨z₁ + z₂, ?_, ?_⟩
        · rw [map_add, h2, add_zero]; exact hα
        · rw [map_add, h1, zero_add]; exact hβ
  rcases hexw with ⟨w, hαw, hβw⟩
  intro z
  -- For `t : ℂ`, `α(t • w + z) = 0` holds for at most ONE `t = -α z / α w`, and
  -- `β(t • w + z) = 0` holds for at most ONE `t = -β z / β w`.
  -- Among `{0, 1, 2, 3} ⊂ ℂ`, at least TWO distinct values avoid BOTH roots!
  let r₁ : ℂ := -(α z / α w)
  let r₂ : ℂ := -(β z / β w)
  have hgood : ∀ t : ℂ, t ≠ r₁ → t ≠ r₂ → t * γ w + γ z = 0 := by
    intro t ht1 ht2
    have hαt : α (t • w + z) ≠ 0 := by
      intro h0; rw [map_add, map_smul, smul_eq_mul] at h0
      apply ht1; dsimp only [r₁]; field_simp [hαw]; linear_combination h0
    have hβt : β (t • w + z) ≠ 0 := by
      intro h0; rw [map_add, map_smul, smul_eq_mul] at h0
      apply ht2; dsimp only [r₂]; field_simp [hβw]; linear_combination h0
    have hγt : γ (t • w + z) = 0 :=
      (mul_eq_zero.mp (hprod (t • w + z))).resolve_left (mul_ne_zero hαt hβt)
    rw [map_add, map_smul, smul_eq_mul] at hγt
    exact hγt
  have hpair : ∃ t₁ t₂ : ℂ, t₁ ≠ t₂ ∧ t₁ ≠ r₁ ∧ t₁ ≠ r₂ ∧ t₂ ≠ r₁ ∧ t₂ ≠ r₂ := by
    let S : Finset ℂ := {0, 1, 2, 3}
    let bad : Finset ℂ := {r₁, r₂}
    have hcardS : S.card = 4 := by
      simp only [S, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton]; norm_num
    have hcard_bad : bad.card ≤ 2 := Finset.card_le_two
    have hcard_sdiff : 2 ≤ (S \ bad).card := by
      have h1 := Finset.card_sdiff_add_card_inter S bad
      have h2 : (S ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ bad).card)
    have ht₁' := Finset.mem_sdiff.mp ht₁
    have ht₂' := Finset.mem_sdiff.mp ht₂
    simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁' ht₂'
    exact ⟨t₁, t₂, hne, ht₁'.2.1, ht₁'.2.2, ht₂'.2.1, ht₂'.2.2⟩
  rcases hpair with ⟨t₁, t₂, hne, h11, h12, h21, h22⟩
  have e1 := hgood t₁ h11 h12
  have e2 := hgood t₂ h21 h22
  have hsub : (t₁ - t₂) * γ w = 0 := by linear_combination e1 - e2
  have hγw : γ w = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  linear_combination e1 - t₁ * hγw

set_option maxHeartbeats 400000 in
/-- **Classification of Singular `3 × 3` Matrix Spaces over `ℂ`**:
    Any linear map `M : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ` whose image consists solely of
    singular matrices and has no common left or right kernel is either:
    (1) a **compression space** (`∃ U` of dim 2, `∃ w` such that `∀ z, ∀ u ∈ U, M z *ᵥ u ∈ span {w}`), or
    (2) equivalent to **`so₃(ℂ)`** (`∃ P Q` invertible with `∀ z, (P * M z * Q)ᵀ = -(P * M z * Q)`). -/
theorem singular_mat3_space_classification
    (M : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : ∀ z : Qudit 3, (M z).det = 0)
    (hno_right : ∀ v : Qudit 3, (∀ z : Qudit 3, M z *ᵥ v = 0) → v = 0)
    (hno_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (M z)ᵀ *ᵥ u = 0) → u = 0) :
    (∃ U : Submodule ℂ (Qudit 3), Module.finrank ℂ U = 2 ∧
      ∃ w : Qudit 3, ∀ z : Qudit 3, ∀ u ∈ U, M z *ᵥ u ∈ Submodule.span ℂ {w}) ∨
    (∃ P Q : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P.det ∧ IsUnit Q.det ∧
      ∀ z : Qudit 3, (P * M z * Q)ᵀ = -(P * M z * Q)) := by
  classical
  by_cases hrank1 : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 1
  · -- **Case 0**: every `M z` has rank `≤ 1` → immediate compression space!
    left
    have hexz : ∃ z₀ : Qudit 3, M z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hno_right (Pi.single 0 1) (fun z => by rw [hall z, Matrix.zero_mulVec])
      have := congr_fun h0 0; simp at this
    rcases hexz with ⟨z₀, hz₀⟩
    have hex_v1 : ∃ v₁ : Qudit 3, M z₀ *ᵥ v₁ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hz₀; ext i j
      have := congr_fun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rcases hex_v1 with ⟨v₁, hv₁⟩
    let u₀ : Qudit 3 := M z₀ *ᵥ v₁
    have hdim_z0 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) := by
        rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨u₀, ⟨v₁, rfl⟩⟩, 0, fun e => hv₁ (congr_arg Subtype.val e)⟩⟩
      have hle := hrank1 z₀
      omega
    let U : Submodule ℂ (Qudit 3) := LinearMap.ker (M z₀).mulVecLin
    have hdimU : Module.finrank ℂ U = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
      have htot : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
      rw [htot] at hrn
      change Module.finrank ℂ ↥(LinearMap.ker (M z₀).mulVecLin) = 2
      omega
    refine ⟨U, hdimU, u₀, fun z u hu => ?_⟩
    by_cases hzu : M z *ᵥ u = 0
    · rw [hzu]; exact Submodule.zero_mem _
    · -- Since `rank (M z) ≤ 1` and `M z *ᵥ u ≠ 0`, `M z *ᵥ v₁ ∈ span {M z *ᵥ u}`.
      have hspan_of_rk1 : ∀ (z' : Qudit 3) (x y : Qudit 3), M z' *ᵥ x ≠ 0 →
          M z' *ᵥ y ∈ Submodule.span ℂ {M z' *ᵥ x} := by
        intro z' x y hx'
        have hle1 : Module.finrank ℂ (LinearMap.range (M z').mulVecLin) ≤ 1 := hrank1 z'
        have hsub : Submodule.span ℂ {M z' *ᵥ x} ≤ LinearMap.range (M z').mulVecLin := by
          rw [Submodule.span_le]; rintro _ rfl; exact ⟨x, rfl⟩
        have hdim_sp : Module.finrank ℂ (Submodule.span ℂ {M z' *ᵥ x}) = 1 := finrank_span_singleton hx'
        have heq := Submodule.eq_of_le_of_finrank_le hsub (by omega)
        rw [heq]; exact ⟨y, rfl⟩
      have h1 : M z *ᵥ v₁ ∈ Submodule.span ℂ {M z *ᵥ u} := hspan_of_rk1 z u v₁ hzu
      have hsum_u : M (z₀ + z) *ᵥ u = M z *ᵥ u := by
        rw [map_add, Matrix.add_mulVec]
        have hu0 : M z₀ *ᵥ u = 0 := hu
        rw [hu0, zero_add]
      have h2 : M (z₀ + z) *ᵥ v₁ ∈ Submodule.span ℂ {M z *ᵥ u} := by
        have h2' := hspan_of_rk1 (z₀ + z) u v₁ (by rw [hsum_u]; exact hzu)
        rwa [hsum_u] at h2'
      have hu0_eq : u₀ = M (z₀ + z) *ᵥ v₁ - M z *ᵥ v₁ := by
        rw [map_add, Matrix.add_mulVec]; simp [u₀]
      have hu0_mem : u₀ ∈ Submodule.span ℂ {M z *ᵥ u} := by
        rw [hu0_eq]; exact Submodule.sub_mem _ h2 h1
      rw [Submodule.mem_span_singleton] at hu0_mem ⊢
      rcases hu0_mem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hv₁ hc.symm
      refine ⟨c⁻¹, ?_⟩
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · -- **Case 1**: `∃ z₀` with `rank (M z₀) = 2`!
    push Not at hrank1
    rcases hrank1 with ⟨z₀, hz₀_gt1⟩
    have hdim_z0 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 2 := by
      have hlt3 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) < 3 := by
        by_contra hge; push Not at hge
        have htop : LinearMap.range (M z₀).mulVecLin = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            have hle : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) ≤ 3 :=
              (Submodule.finrank_le _).trans (by simp [Qudit])
            simp [Qudit]; omega)
        have hker0 : LinearMap.ker (M z₀).mulVecLin = ⊥ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
          rw [htop, finrank_top] at hrn
          have hk0 : Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = 0 :=
            Nat.add_left_cancel (hrn.trans (add_zero _).symm)
          exact Submodule.finrank_eq_zero.mp hk0
        have hdet_ne : (M z₀).det ≠ 0 := by
          intro hd0
          obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
          have hv_mem : v ∈ LinearMap.ker (M z₀).mulVecLin := hv0
          rw [hker0, Submodule.mem_bot] at hv_mem
          exact hv_ne hv_mem
        exact hdet_ne (hdet z₀)
      omega
    -- Construct invertible `P₀, Q₀` with `P₀ * M z₀ * Q₀ = diag(1, 1, 0)`.
    let bR := Module.finBasisOfFinrankEq ℂ (LinearMap.range (M z₀).mulVecLin) hdim_z0
    let p₀ : Qudit 3 := (bR 0).val
    let p₁ : Qudit 3 := (bR 1).val
    obtain ⟨q₀, hq₀⟩ := (bR 0).2
    obtain ⟨q₁, hq₁⟩ := (bR 1).2
    have hdim_ker : Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
      have htot : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
      rw [htot] at hrn
      omega
    let bK := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (M z₀).mulVecLin) hdim_ker
    let q₂ : Qudit 3 := (bK 0).val
    have hq₂ : M z₀ *ᵥ q₂ = 0 := (bK 0).2
    have hq₂_ne : q₂ ≠ 0 := fun h0 => bK.ne_zero 0 (Subtype.ext h0)
    -- Pick `p₂ ∉ range (M z₀)`.
    have hex_p2 : ∃ p₂ : Qudit 3, p₂ ∉ LinearMap.range (M z₀).mulVecLin := by
      by_contra hall; push Not at hall
      have htop : LinearMap.range (M z₀).mulVecLin = ⊤ := eq_top_iff.mpr fun v _ => hall v
      rw [htop, finrank_top] at hdim_z0; simp [Qudit] at hdim_z0
    rcases hex_p2 with ⟨p₂, hp₂⟩
    have hp_li : LinearIndependent ℂ ![p₀, p₁, p₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        apply hp₂
        have hp2_eq : p₂ = (-(g 0 / g 2)) • p₀ + (-(g 1 / g 2)) • p₁ := by
          ext i; have hi := congr_fun hg i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
          apply mul_left_cancel₀ h2
          rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
            mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
          linear_combination hi
        rw [hp2_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (bR 0).2) (Submodule.smul_mem _ _ (bR 1).2)
      rw [hg2, zero_smul, add_zero] at hg
      have hsumR : ∑ i : Fin 2, g i.castSucc • bR i = 0 := by
        rw [Fin.sum_univ_two]; apply Subtype.ext; exact hg
      have h01 := Fintype.linearIndependent_iff.mp bR.linearIndependent (fun i => g i.castSucc) hsumR
      intro i; fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hg2
    have hq_li : LinearIndependent ℂ ![q₀, q₁, q₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
      have hmap := congr_arg (M z₀).mulVecLin hg
      simp only [map_add, map_smul, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hmap
      have hq0' : (M z₀).mulVecLin q₀ = p₀ := hq₀
      have hq1' : (M z₀).mulVecLin q₁ = p₁ := hq₁
      have hq2' : (M z₀).mulVecLin q₂ = 0 := hq₂
      rw [hq0', hq1', hq2', smul_zero, add_zero] at hmap
      have hsumR : ∑ i : Fin 2, g i.castSucc • bR i = 0 := by
        rw [Fin.sum_univ_two]; apply Subtype.ext; exact hmap
      have h01 := Fintype.linearIndependent_iff.mp bR.linearIndependent (fun i => g i.castSucc) hsumR
      have hg0 : g 0 = 0 := h01 0
      have hg1 : g 1 = 0 := h01 1
      rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hg
      have hg2 : g 2 = 0 := (smul_eq_zero.mp hg).resolve_right hq₂_ne
      intro i; fin_cases i; exact hg0; exact hg1; exact hg2
    let Q₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => ![q₀, q₁, q₂] j i
    let P₀_inv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => ![p₀, p₁, p₂] j i
    have hQ₀_unit : IsUnit Q₀.det := by
      rw [isUnit_iff_ne_zero]; intro hd0
      obtain ⟨g, hg_ne, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      have hlin : ∑ j : Fin 3, g j • ![q₀, q₁, q₂] j = 0 := by
        ext i; have hi := congr_fun hg0 i
        simpa [Matrix.mulVec, dotProduct, Q₀, mul_comm] using hi
      exact hg_ne (funext (Fintype.linearIndependent_iff.mp hq_li g hlin))
    have hP₀i_unit : IsUnit P₀_inv.det := by
      rw [isUnit_iff_ne_zero]; intro hd0
      obtain ⟨g, hg_ne, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      have hlin : ∑ j : Fin 3, g j • ![p₀, p₁, p₂] j = 0 := by
        ext i; have hi := congr_fun hg0 i
        simpa [Matrix.mulVec, dotProduct, P₀_inv, mul_comm] using hi
      exact hg_ne (funext (Fintype.linearIndependent_iff.mp hp_li g hlin))
    let P₀ : Matrix (Fin 3) (Fin 3) ℂ := P₀_inv⁻¹
    have hP₀_unit : IsUnit P₀.det := by
      rw [isUnit_iff_ne_zero]; intro hd0
      have h1 : (P₀ * P₀_inv).det = 1 := by rw [Matrix.nonsing_inv_mul _ hP₀i_unit, Matrix.det_one]
      rw [Matrix.det_mul, hd0, zero_mul] at h1; exact zero_ne_one h1
    let N : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun z => P₀ * M z * Q₀
        map_add' := fun z₁ z₂ => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c z => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
    have hN_det : ∀ z : Qudit 3, (N z).det = 0 := fun z => by
      change (P₀ * M z * Q₀).det = 0
      rw [Matrix.det_mul, Matrix.det_mul, hdet z]; ring
    have hN_no_right : ∀ v : Qudit 3, (∀ z : Qudit 3, N z *ᵥ v = 0) → v = 0 := by
      intro v hv
      have hQv : Q₀ *ᵥ v = 0 := hno_right (Q₀ *ᵥ v) fun z => by
        have h1 := hv z
        change (P₀ * M z * Q₀) *ᵥ v = 0 at h1
        have h2 := congr_arg (P₀_inv *ᵥ ·) h1
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hP₀i_unit, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
        exact h2
      have h3 := congr_arg (Q₀⁻¹ *ᵥ ·) hQv
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ₀_unit, Matrix.one_mulVec] at h3
    have hN_no_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (N z)ᵀ *ᵥ u = 0) → u = 0 := by
      intro u hu
      have hPu : P₀ᵀ *ᵥ u = 0 := hno_left (P₀ᵀ *ᵥ u) fun z => by
        have h1 := hu z
        change (P₀ * M z * Q₀)ᵀ *ᵥ u = 0 at h1
        rw [Matrix.transpose_mul, Matrix.transpose_mul] at h1
        have h2 := congr_arg ((Q₀⁻¹)ᵀ *ᵥ ·) h1
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ₀_unit, Matrix.transpose_one,
          Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
        exact h2
      have h3 := congr_arg (P₀_invᵀ *ᵥ ·) hPu
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ hP₀i_unit, Matrix.transpose_one, Matrix.one_mulVec] at h3
      exact h3
    let D110 : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
    have hN_z0 : N z₀ = D110 := by
      have hMQ : M z₀ * Q₀ = P₀_inv * D110 := by
        ext i j
        have hcol : (M z₀ * Q₀) i j = (M z₀ *ᵥ ![q₀, q₁, q₂] j) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q₀]
        rw [hcol]
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        rcases hj with rfl | rfl | rfl
        · rw [show M z₀ *ᵥ ![q₀, q₁, q₂] 0 = p₀ from hq₀]
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change p₀ i = p₀ i * 1 + p₁ i * 0 + p₂ i * 0; ring
        · rw [show M z₀ *ᵥ ![q₀, q₁, q₂] 1 = p₁ from hq₁]
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change p₁ i = p₀ i * 0 + p₁ i * 1 + p₂ i * 0; ring
        · rw [show M z₀ *ᵥ ![q₀, q₁, q₂] 2 = 0 from hq₂]
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 0 = p₀ i * 0 + p₁ i * 0 + p₂ i * 0; ring
      change P₀ * M z₀ * Q₀ = D110
      rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP₀i_unit, Matrix.one_mul]
    -- Expand `det(t • D110 + N z) = 0` at `t = 1, -1` to deduce `N z 2 2 = 0` and `b z ⬝ᵥ c z = 0`!
    have hdet_poly : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ),
        (t • D110 + A).det =
          A 2 2 * t ^ 2 + (A 2 2 * (A 0 0 + A 1 1) - A 0 2 * A 2 0 - A 1 2 * A 2 1) * t + A.det := by
      intro A t
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      have e00 : (t • D110 + A) 0 0 = t + A 0 0 := by change t * 1 + A 0 0 = _; ring
      have e01 : (t • D110 + A) 0 1 = A 0 1 := by change t * 0 + A 0 1 = _; ring
      have e02 : (t • D110 + A) 0 2 = A 0 2 := by change t * 0 + A 0 2 = _; ring
      have e10 : (t • D110 + A) 1 0 = A 1 0 := by change t * 0 + A 1 0 = _; ring
      have e11 : (t • D110 + A) 1 1 = t + A 1 1 := by change t * 1 + A 1 1 = _; ring
      have e12 : (t • D110 + A) 1 2 = A 1 2 := by change t * 0 + A 1 2 = _; ring
      have e20 : (t • D110 + A) 2 0 = A 2 0 := by change t * 0 + A 2 0 = _; ring
      have e21 : (t • D110 + A) 2 1 = A 2 1 := by change t * 0 + A 2 1 = _; ring
      have e22 : (t • D110 + A) 2 2 = A 2 2 := by change t * 0 + A 2 2 = _; ring
      rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]; ring
    have hN22 : ∀ z : Qudit 3, N z 2 2 = 0 := by
      intro z
      have hp1 : (N (z₀ + z)).det = 0 := hN_det (z₀ + z)
      have hm1 : (N ((-1 : ℂ) • z₀ + z)).det = 0 := hN_det ((-1 : ℂ) • z₀ + z)
      rw [map_add, hN_z0] at hp1
      rw [map_add, map_smul, hN_z0] at hm1
      have e1 : ((1 : ℂ) • D110 + N z).det = 0 := by simpa using hp1
      rw [hdet_poly, hN_det z] at e1 hm1
      have h2 : 2 * N z 2 2 = 0 := by linear_combination e1 + hm1
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hbc_zero : ∀ z : Qudit 3, N z 0 2 * N z 2 0 + N z 1 2 * N z 2 1 = 0 := by
      intro z
      have hp1 : (N (z₀ + z)).det = 0 := hN_det (z₀ + z)
      rw [map_add, hN_z0] at hp1
      have e1 : ((1 : ℂ) • D110 + N z).det = 0 := by simpa using hp1
      rw [hdet_poly, hN22 z, hN_det z] at e1
      linear_combination -e1
    have hbc_polar : ∀ z₁ z₂ : Qudit 3,
        N z₁ 0 2 * N z₂ 2 0 + N z₁ 1 2 * N z₂ 2 1 +
        N z₂ 0 2 * N z₁ 2 0 + N z₂ 1 2 * N z₁ 2 1 = 0 := by
      intro z₁ z₂
      have hs := hbc_zero (z₁ + z₂)
      have h1 := hbc_zero z₁
      have h2 := hbc_zero z₂
      rw [map_add] at hs
      simp only [Matrix.add_apply] at hs
      linear_combination hs - h1 - h2
    -- `col 2` is not identically zero (by `hN_no_right` on `e₂`).
    have hex_b : ∃ z₁ : Qudit 3, N z₁ 0 2 ≠ 0 ∨ N z₁ 1 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hN_no_right (Pi.single 2 1) fun z => by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
        fin_cases i
        · exact (hall z).1
        · exact (hall z).2
        · exact hN22 z
      have := congr_fun h0 2; simp at this
    rcases hex_b with ⟨z₁, hz₁⟩
    -- Split on whether `{ (N z 0 2, N z 1 2) }` has dimension 1 or 2!
    by_cases hcol_dep : ∀ z : Qudit 3, N z₁ 0 2 * N z 1 2 = N z₁ 1 2 * N z 0 2
    · -- **Subcase 1A**: `dim B = 1` → Compression Space!
      left
      -- Pick invertible `2 × 2` matrix `S` sending `(N z₁ 0 2, N z₁ 1 2)` to `(≠ 0, 0)`.
      have hexS : ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S.det ∧
          S 1 0 * N z₁ 0 2 + S 1 1 * N z₁ 1 2 = 0 ∧
          S 0 0 * N z₁ 0 2 + S 0 1 * N z₁ 1 2 ≠ 0 := by
        by_cases h0 : N z₁ 0 2 ≠ 0
        · let S0 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![-N z₁ 1 2, N z₁ 0 2]]
          refine ⟨S0, ?_, ?_, ?_⟩
          · rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
            change (1 : ℂ) * N z₁ 0 2 - 0 * (-N z₁ 1 2) ≠ 0; simpa using h0
          · change (-N z₁ 1 2) * N z₁ 0 2 + N z₁ 0 2 * N z₁ 1 2 = 0; ring
          · change 1 * N z₁ 0 2 + 0 * N z₁ 1 2 ≠ 0; simpa using h0
        · push Not at h0
          have h1 : N z₁ 1 2 ≠ 0 := hz₁.resolve_left (not_not.mpr h0)
          let S1 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
          refine ⟨S1, ?_, ?_, ?_⟩
          · rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
            change (0 : ℂ) * 0 - 1 * 1 ≠ 0; norm_num
          · change 1 * N z₁ 0 2 + 0 * N z₁ 1 2 = 0; simp [h0]
          · change 0 * N z₁ 0 2 + 1 * N z₁ 1 2 ≠ 0; simpa using h1
      rcases hexS with ⟨S, hS_unit, hS_row1, hS_row0⟩
      let B3 : Matrix (Fin 3) (Fin 3) ℂ :=
        ![![S 0 0, S 0 1, 0], ![S 1 0, S 1 1, 0], ![0, 0, 1]]
      have hB3_det : B3.det = S.det := by
        rw [Matrix.det_fin_three, Matrix.det_fin_two]
        change S 0 0 * S 1 1 * 1 - S 0 0 * 0 * 0 - S 0 1 * S 1 0 * 1 + S 0 1 * 0 * 0 +
          0 * S 1 0 * 0 - 0 * S 1 1 * 0 = S 0 0 * S 1 1 - S 0 1 * S 1 0
        ring
      have hB3_unit : IsUnit B3.det := by rwa [hB3_det]
      let L : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun z => B3 * N z * B3⁻¹
          map_add' := fun a b => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c a => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
      have hB3_e2 : B3 *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
        ext i; have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B3]
      have hB3i_e2 : B3⁻¹ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
        have h := congr_arg (B3⁻¹ *ᵥ ·) hB3_e2
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB3_unit, Matrix.one_mulVec] at h
        exact h.symm
      have hB3_row2 : B3ᵀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
        ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        simp only [Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl <;>
          simp [B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hB3i_row2 : (B3⁻¹)ᵀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
        have h := congr_arg ((B3⁻¹)ᵀ *ᵥ ·) hB3_row2
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hB3_unit,
          Matrix.transpose_one, Matrix.one_mulVec] at h
        exact h.symm
      have hcol2_gen : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ), A *ᵥ Pi.single 2 1 = fun i => A i 2 := fun A => by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hrow2_gen : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ), Aᵀ *ᵥ Pi.single 2 1 = fun j => A 2 j := fun A => by
        ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hL_col2 : ∀ z : Qudit 3, (fun i => L z i 2) = B3 *ᵥ (fun i => N z i 2) := by
        intro z
        rw [← hcol2_gen (L z), ← hcol2_gen (N z)]
        change (B3 * N z * B3⁻¹) *ᵥ Pi.single 2 1 = B3 *ᵥ (N z *ᵥ Pi.single 2 1)
        rw [← Matrix.mulVec_mulVec, hB3i_e2, ← Matrix.mulVec_mulVec]
      have hL_row2 : ∀ z : Qudit 3, (fun j => L z 2 j) = (B3⁻¹)ᵀ *ᵥ (fun j => N z 2 j) := by
        intro z
        rw [← hrow2_gen (L z), ← hrow2_gen (N z)]
        change (B3 * N z * B3⁻¹)ᵀ *ᵥ Pi.single 2 1 = (B3⁻¹)ᵀ *ᵥ ((N z)ᵀ *ᵥ Pi.single 2 1)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB3_row2]
      have hL22 : ∀ z : Qudit 3, L z 2 2 = 0 := by
        intro z
        have h := congr_fun (hL_col2 z) 2
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        change L z 2 2 = 0 * N z 0 2 + 0 * N z 1 2 + 1 * N z 2 2 at h
        rw [h, hN22 z]; ring
      have hL12 : ∀ z : Qudit 3, L z 1 2 = 0 := by
        intro z
        have h := congr_fun (hL_col2 z) 1
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        change L z 1 2 = S 1 0 * N z 0 2 + S 1 1 * N z 1 2 + 0 * N z 2 2 at h
        rw [h]; rcases hz₁ with h0 | h1
        · have hmul : N z₁ 0 2 * (S 1 0 * N z 0 2 + S 1 1 * N z 1 2 + 0 * N z 2 2) = 0 := by
            linear_combination N z 0 2 * hS_row1 + S 1 1 * hcol_dep z
          exact (mul_eq_zero.mp hmul).resolve_left h0
        · have hmul : N z₁ 1 2 * (S 1 0 * N z 0 2 + S 1 1 * N z 1 2 + 0 * N z 2 2) = 0 := by
            linear_combination N z 1 2 * hS_row1 - S 1 0 * hcol_dep z
          exact (mul_eq_zero.mp hmul).resolve_left h1
      have hL02_nz : L z₁ 0 2 ≠ 0 := by
        have h := congr_fun (hL_col2 z₁) 0
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        change L z₁ 0 2 = S 0 0 * N z₁ 0 2 + S 0 1 * N z₁ 1 2 + 0 * N z₁ 2 2 at h
        rw [h, zero_mul, add_zero]; exact hS_row0
      have hL_bc : ∀ z : Qudit 3, L z 0 2 * L z 2 0 = 0 := by
        intro z
        have hdot : (fun i => L z i 2) ⬝ᵥ (fun j => L z 2 j) =
            (fun i => N z i 2) ⬝ᵥ (fun j => N z 2 j) := by
          rw [hL_col2 z, hL_row2 z]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hB3_unit, Matrix.one_mulVec]
        simp only [dotProduct, Fin.sum_univ_three, hL12 z, hL22 z, hN22 z, zero_mul, add_zero] at hdot
        rw [hdot, hbc_zero z]
      have hL20 : ∀ z : Qudit 3, L z 2 0 = 0 := by
        have h20_z1 : L z₁ 2 0 = 0 := (mul_eq_zero.mp (hL_bc z₁)).resolve_left hL02_nz
        intro z
        have hs := hL_bc (z₁ + z)
        rw [map_add] at hs; simp only [Matrix.add_apply] at hs
        have h1 := hL_bc z
        have hpol : L z₁ 0 2 * L z 2 0 = 0 := by linear_combination hs - h1 - (L z₁ 0 2 + L z 0 2) * h20_z1
        exact (mul_eq_zero.mp hpol).resolve_left hL02_nz
      have hex_c : ∃ z₂ : Qudit 3, L z₂ 2 1 ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 := hN_no_left (Pi.single 2 1) fun z => by
          have hLz2 : (fun j => L z 2 j) = 0 := by
            ext j; fin_cases j
            · exact hL20 z
            · exact hall z
            · exact hL22 z
          rw [hL_row2 z] at hLz2
          have h3 := congr_arg (B3ᵀ *ᵥ ·) hLz2
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            Matrix.nonsing_inv_mul _ hB3_unit, Matrix.transpose_one, Matrix.one_mulVec] at h3
          ext j
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun h3 j
        have := congr_fun h0 2; simp at this
      rcases hex_c with ⟨z₂, hz₂⟩
      -- From `det(L z) = -(L z 0 2 * L z 2 1 * L z 1 0) = 0`, deduce `∀ z, L z 1 0 = 0`!
      have hL_det : ∀ z : Qudit 3, (L z).det = 0 := fun z => by
        change (B3 * N z * B3⁻¹).det = 0
        rw [Matrix.det_mul, Matrix.det_mul, hN_det z]; ring
      let α : Qudit 3 →ₗ[ℂ] ℂ := { toFun := fun z => L z 0 2, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
      let β : Qudit 3 →ₗ[ℂ] ℂ := { toFun := fun z => L z 2 1, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
      let γ : Qudit 3 →ₗ[ℂ] ℂ := { toFun := fun z => L z 1 0, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
      have hprod : ∀ z : Qudit 3, α z * β z * γ z = 0 := by
        intro z
        have hd := hL_det z
        rw [Matrix.det_fin_three, hL12 z, hL20 z, hL22 z] at hd
        dsimp only [α, β, γ, LinearMap.coe_mk, AddHom.coe_mk]
        linear_combination hd
      have hL10 : ∀ z : Qudit 3, L z 1 0 = 0 := linear_triple_prod_zero_imp α β γ hprod hL02_nz hz₂
      -- Every `L z` maps `span {e₀, e₂}` into `span {e₀}`! Map back via `Q₀ * B3⁻¹` and `P₀_inv * B3⁻¹`.
      let T_R : Matrix (Fin 3) (Fin 3) ℂ := Q₀ * B3⁻¹
      let T_L : Matrix (Fin 3) (Fin 3) ℂ := P₀_inv * B3⁻¹
      have hTR_unit : IsUnit T_R.det := by
        rw [Matrix.det_mul]; exact hQ₀_unit.mul (isUnit_iff_ne_zero.mpr (by
          intro h0; have h1 : (B3 * B3⁻¹).det = 1 := by rw [Matrix.mul_nonsing_inv _ hB3_unit, Matrix.det_one]
          rw [Matrix.det_mul, h0, mul_zero] at h1; exact zero_ne_one h1))
      let u₁ : Qudit 3 := T_R *ᵥ Pi.single 0 1
      let u₂ : Qudit 3 := T_R *ᵥ Pi.single 2 1
      have hu_li : LinearIndependent ℂ ![u₁, u₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
        have hlin : T_R *ᵥ (g 0 • Pi.single 0 1 + g 1 • Pi.single 2 1) = 0 := by
          simpa [Matrix.mulVec_add, Matrix.mulVec_smul, u₁, u₂] using hg
        have h2 := congr_arg (T_R⁻¹ *ᵥ ·) hlin
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTR_unit, Matrix.one_mulVec] at h2
        have hg0 := congr_fun h2 0
        have hg1 := congr_fun h2 2
        simp at hg0 hg1
        intro i; fin_cases i; exact hg0; exact hg1
      let U : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![u₁, u₂])
      have hdimU : Module.finrank ℂ U = 2 := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      let w : Qudit 3 := T_L *ᵥ Pi.single 0 1
      refine ⟨U, hdimU, w, fun z u hu => ?_⟩
      have hMz_T : M z * T_R = T_L * L z := by
        change M z * (Q₀ * B3⁻¹) = (P₀_inv * B3⁻¹) * (B3 * (P₀ * M z * Q₀) * B3⁻¹)
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B3⁻¹ B3, Matrix.nonsing_inv_mul _ hB3_unit, Matrix.one_mul,
          ← Matrix.mul_assoc P₀_inv P₀, Matrix.mul_nonsing_inv _ hP₀i_unit, Matrix.one_mul]
      have hcol_mem : ∀ k : Fin 3, k = 0 ∨ k = 2 → M z *ᵥ (T_R *ᵥ Pi.single k 1) ∈ Submodule.span ℂ {w} := by
        intro k hk
        rw [Matrix.mulVec_mulVec, hMz_T, ← Matrix.mulVec_mulVec]
        have hLk : L z *ᵥ Pi.single k 1 = L z 0 k • Pi.single 0 1 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          fin_cases i
          · simp
          · rcases hk with rfl | rfl <;> simp [hL10 z, hL12 z]
          · rcases hk with rfl | rfl <;> simp [hL20 z, hL22 z]
        rw [hLk, Matrix.mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩; fin_cases i
        · exact hcol_mem 0 (Or.inl rfl)
        · exact hcol_mem 2 (Or.inr rfl)
      · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
    · -- **Subcase 1B**: `dim B = 2` → Equivalent to `so₃(ℂ)`!
      right
      push Not at hcol_dep
      rcases hcol_dep with ⟨z₂, hz₂⟩
      let Δ : ℂ := N z₁ 0 2 * N z₂ 1 2 - N z₁ 1 2 * N z₂ 0 2
      have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hz₂
      -- Normalize `e₁, e₂` so `b e₁ = (1, 0)` and `b e₂ = (0, 1)`.
      let e₁ : Qudit 3 := (N z₂ 1 2 / Δ) • z₁ + (-(N z₁ 1 2 / Δ)) • z₂
      let e₂ : Qudit 3 := (-(N z₂ 0 2 / Δ)) • z₁ + (N z₁ 0 2 / Δ) • z₂
      have he1_b0 : N e₁ 0 2 = 1 := by
        simp only [e₁, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hΔ]; dsimp only [Δ]; ring
      have he1_b1 : N e₁ 1 2 = 0 := by
        simp only [e₁, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hΔ]; ring
      have he2_b0 : N e₂ 0 2 = 0 := by
        simp only [e₂, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hΔ]; ring
      have he2_b1 : N e₂ 1 2 = 1 := by
        simp only [e₂, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hΔ]; dsimp only [Δ]; ring
      have hc1_0 : N e₁ 2 0 = 0 := by
        have h := hbc_zero e₁; rw [he1_b0, he1_b1] at h; linear_combination h
      have hc2_1 : N e₂ 2 1 = 0 := by
        have h := hbc_zero e₂; rw [he2_b0, he2_b1] at h; linear_combination h
      let κ : ℂ := N e₂ 2 0
      have hc1_1 : N e₁ 2 1 = -κ := by
        have h := hbc_polar e₁ e₂; rw [he1_b0, he1_b1, he2_b0, he2_b1] at h
        dsimp only [κ]; linear_combination h
      have hc_all : ∀ z : Qudit 3, N z 2 0 = κ * N z 1 2 ∧ N z 2 1 = -κ * N z 0 2 := by
        intro z
        have h1 := hbc_polar e₁ z
        have h2 := hbc_polar e₂ z
        rw [he1_b0, he1_b1, hc1_0, hc1_1] at h1
        rw [he2_b0, he2_b1, hc2_1] at h2
        exact ⟨by linear_combination h1, by dsimp only [κ] at h2 ⊢; linear_combination h2⟩
      have hκ : κ ≠ 0 := by
        intro hκ0
        have h0 := hN_no_left (Pi.single 2 1) fun z => by
          ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
          have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
          rcases hj with rfl | rfl | rfl
          · rw [(hc_all z).1, hκ0, zero_mul]
          · rw [(hc_all z).2, hκ0, neg_zero, zero_mul]
          · exact hN22 z
        have := congr_fun h0 2; simp at this
      -- Scale row 2 by `-κ⁻¹` so `c' z = (-b₁, b₀)`.
      let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -κ⁻¹]
      have hD_unit : IsUnit D.det := by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [isUnit_iff_ne_zero, hκ]
      let L : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun z => D * N z
          map_add' := fun a b => by rw [map_add, Matrix.mul_add]
          map_smul' := fun c a => by simp [map_smul, Matrix.mul_smul] }
      have hL_row0 : ∀ z j, L z 0 j = N z 0 j := fun z j => by
        simp [L, D, Matrix.mul_apply, Fin.sum_univ_three]
      have hL_row1 : ∀ z j, L z 1 j = N z 1 j := fun z j => by
        simp [L, D, Matrix.mul_apply, Fin.sum_univ_three]
      have hL_row2 : ∀ z j, L z 2 j = (-κ⁻¹) * N z 2 j := fun z j => by
        simp [L, D, Matrix.mul_apply, Fin.sum_univ_three]
      have hL_z0 : L z₀ = D110 := by
        ext i j
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp [hL_row0, hL_row1, hL_row2, hN_z0, D110]
      have hL_det : ∀ z : Qudit 3, (L z).det = 0 := fun z => by
        change (D * N z).det = 0; rw [Matrix.det_mul, hN_det z, mul_zero]
      -- `{z₀, e₁, e₂}` is a basis of `Qudit 3`!
      have hb_li : LinearIndependent ℂ ![z₀, e₁, e₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
        change g 0 • z₀ + g 1 • e₁ + g 2 • e₂ = 0 at hg
        have h02 := congr_arg (fun z => N z 0 2) hg
        have h12 := congr_arg (fun z => N z 1 2) hg
        simp only [map_add, map_smul, map_zero, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.zero_apply, hN_z0, he1_b0, he1_b1, he2_b0, he2_b1] at h02 h12
        have d02 : D110 0 2 = 0 := rfl
        have d12 : D110 1 2 = 0 := rfl
        rw [d02] at h02; rw [d12] at h12
        have hg1 : g 1 = 0 := by linear_combination h02
        have hg2 : g 2 = 0 := by linear_combination h12
        rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hg
        have h00 := congr_arg (fun z => N z 0 0) hg
        simp only [map_smul, map_zero, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hN_z0] at h00
        have d00 : D110 0 0 = 1 := rfl
        rw [d00] at h00
        have hg0 : g 0 = 0 := by linear_combination h00
        intro i; fin_cases i; exact hg0; exact hg1; exact hg2
      let b3 : Module.Basis (Fin 3) ℂ (Qudit 3) :=
        basisOfLinearIndependentOfCardEqFinrank hb_li (by simp [Qudit])
      let p₁ := L e₁ 0 0; let q₁ := L e₁ 0 1; let r₁ := L e₁ 1 0; let s₁ := L e₁ 1 1
      let p₂ := L e₂ 0 0; let q₂ := L e₂ 0 1; let r₂ := L e₂ 1 0; let s₂ := L e₂ 1 1
      have hL_form : ∀ (t x y : ℂ), L (t • z₀ + x • e₁ + y • e₂) =
          ![![t + p₁ * x + p₂ * y, q₁ * x + q₂ * y, x],
            ![r₁ * x + r₂ * y, t + s₁ * x + s₂ * y, y],
            ![-y, x, 0]] := by
        intro t x y
        ext i j
        have hL20_1 : L e₁ 2 0 = 0 := by rw [hL_row2, hc1_0, mul_zero]
        have hL21_1 : L e₁ 2 1 = 1 := by rw [hL_row2, hc1_1]; field_simp [hκ]
        have hL20_2 : L e₂ 2 0 = -1 := by rw [hL_row2]; change (-κ⁻¹) * κ = -1; field_simp [hκ]
        have hL21_2 : L e₂ 2 1 = 0 := by rw [hL_row2, hc2_1, mul_zero]
        have hL22_1 : L e₁ 2 2 = 0 := by rw [hL_row2, hN22 e₁, mul_zero]
        have hL22_2 : L e₂ 2 2 = 0 := by rw [hL_row2, hN22 e₂, mul_zero]
        have hL02_1 : L e₁ 0 2 = 1 := by rw [hL_row0, he1_b0]
        have hL12_1 : L e₁ 1 2 = 0 := by rw [hL_row1, he1_b1]
        have hL02_2 : L e₂ 0 2 = 0 := by rw [hL_row0, he2_b0]
        have hL12_2 : L e₂ 1 2 = 1 := by rw [hL_row1, he2_b1]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> (
          simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            hL_z0, hL02_1, hL12_1, hL02_2, hL12_2, hL20_1, hL21_1, hL20_2, hL21_2,
            hL22_1, hL22_2, p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂]
          simp only [D110, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring)
      have hdet_xy : ∀ x y : ℂ,
          r₁ * x ^ 3 + (r₂ + s₁ - p₁) * x ^ 2 * y + (s₂ - p₂ - q₁) * x * y ^ 2 - q₂ * y ^ 3 = 0 := by
        intro x y
        have h := hL_det ((0 : ℂ) • z₀ + x • e₁ + y • e₂)
        rw [Matrix.det_fin_three, hL_form 0 x y] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h
        linear_combination h
      have hr1 : r₁ = 0 := by have h := hdet_xy 1 0; linear_combination h
      have hq2 : q₂ = 0 := by have h := hdet_xy 0 1; linear_combination -h
      have hr2 : r₂ = p₁ - s₁ := by
        have h1 := hdet_xy 1 1; have h2 := hdet_xy 1 (-1)
        have hsum : 2 * (r₂ + s₁ - p₁) = 0 := by linear_combination h1 - h2 + 2 * hq2
        have h0 : r₂ + s₁ - p₁ = 0 := (mul_eq_zero.mp hsum).resolve_left two_ne_zero
        linear_combination h0
      have hq1 : q₁ = s₂ - p₂ := by
        have h1 := hdet_xy 1 1; have h2 := hdet_xy 1 (-1)
        have hsum : 2 * (s₂ - p₂ - q₁) = 0 := by linear_combination h1 + h2 - 2 * hr1
        have h0 : s₂ - p₂ - q₁ = 0 := (mul_eq_zero.mp hsum).resolve_left two_ne_zero
        linear_combination -h0
      let P₁ : Matrix (Fin 3) (Fin 3) ℂ := ![![0, -1, s₁], ![1, 0, p₂], ![0, 0, -1]]
      let Q₁ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![-p₁, -s₂, 1]]
      have hP₁_unit : IsUnit P₁.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
        change (0 : ℂ) * 0 * (-1) - 0 * p₂ * 0 - (-1) * 1 * (-1) + (-1) * p₂ * 0 +
          s₁ * 1 * 0 - s₁ * 0 * 0 ≠ 0
        norm_num
      have hQ₁_unit : IsUnit Q₁.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
        change (1 : ℂ) * 1 * 1 - 1 * 0 * (-s₂) - 0 * 0 * 1 + 0 * 0 * (-p₁) +
          0 * 0 * (-s₂) - 0 * 1 * (-p₁) ≠ 0
        norm_num
      refine ⟨P₁ * D * P₀, Q₀ * Q₁, ?_, ?_, fun z => ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]; exact (hP₁_unit.mul hD_unit).mul hP₀_unit
      · rw [Matrix.det_mul]; exact hQ₀_unit.mul hQ₁_unit
      · have hz_exp : z = b3.repr z 0 • z₀ + b3.repr z 1 • e₁ + b3.repr z 2 • e₂ := by
          have h1 := (b3.sum_repr z).symm
          rw [Fin.sum_univ_three] at h1
          simpa [b3, add_assoc] using h1
        have hmul_eq : P₁ * D * P₀ * M z * (Q₀ * Q₁) = P₁ * L z * Q₁ := by
          change P₁ * D * P₀ * M z * (Q₀ * Q₁) = P₁ * (D * (P₀ * M z * Q₀)) * Q₁
          simp only [Matrix.mul_assoc]
        rw [hmul_eq]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three]
        rw [hz_exp, hL_form]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp only [P₁, Q₁, hr1, hq2, hr2, hq1, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Cross product in `ℂ³` (`Qudit 3`). -/
private def cross3 (a b : Qudit 3) : Qudit 3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Skew-symmetric matrix representing `cross3 x`. -/
private def skewMat3 (x : Qudit 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]]

private lemma skewMat3_mulVec (x y : Qudit 3) : skewMat3 x *ᵥ y = cross3 x y := by
  ext i; fin_cases i <;> simp [skewMat3, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma skewMat3_of_skew (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᵀ = -S) :
    S = skewMat3 ![S 2 1, S 0 2, S 1 0] := by
  have hdiag : ∀ i : Fin 3, S i i = 0 := by
    intro i; have h := congr_fun (congr_fun hS i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : ℂ) * S i i = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h01 : S 0 1 = -S 1 0 := by simpa using congr_fun (congr_fun hS 1) 0
  have h12 : S 1 2 = -S 2 1 := by simpa using congr_fun (congr_fun hS 2) 1
  have h20 : S 2 0 = -S 0 2 := by simpa using congr_fun (congr_fun hS 0) 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [skewMat3, hdiag 0, hdiag 1, hdiag 2, h01, h12, h20]

/-- **Skew-Symmetric Obstruction (`so₃(ℂ)` case)**:
    If `dim (QuadAlg R 2) = 3` and the left-multiplication matrices `ML : Qudit 3 →ₗ M₃(ℂ)` are
    injective and equivalent to `so₃(ℂ)`, then `dim (QuadAlg R 3) ≤ 1`! -/
private lemma skew_mat3_quadAlg3_le_one (R : Submodule ℂ (TwoQudit 3))
    (hdim2 : Module.finrank ℂ (QuadAlg R 2) = 3)
    (bA2 : Module.Basis (Fin 3) ℂ (QuadAlg R 2))
    (ML : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hML_spec : ∀ z y : Qudit 3, ML z *ᵥ y = fun i => bA2.repr (algMul11 R z y) i)
    (hML_inj : Function.Injective ML)
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hskew : ∀ z : Qudit 3, (P * ML z * Q)ᵀ = -(P * ML z * Q)) :
    Module.finrank ℂ (QuadAlg R 3) ≤ 1 := by
  classical
  -- Linear isomorphism `φ : Qudit 3 ≃ₗ[ℂ] Qudit 3` with `P * ML z * Q = skewMat3 (φ z)`.
  let φLin : Qudit 3 →ₗ[ℂ] Qudit 3 :=
    { toFun := fun z => ![(P * ML z * Q) 2 1, (P * ML z * Q) 0 2, (P * ML z * Q) 1 0]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext i; fin_cases i <;> simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hφ_eq : ∀ z : Qudit 3, P * ML z * Q = skewMat3 (φLin z) := fun z =>
    skewMat3_of_skew (P * ML z * Q) (hskew z)
  have hφ_inj : Function.Injective φLin := by
    intro z₁ z₂ heq
    have h1 : P * ML z₁ * Q = P * ML z₂ * Q := by rw [hφ_eq, hφ_eq, heq]
    have h2 := congr_arg (fun A => P⁻¹ * A * Q⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one] at h2
    rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul,
      ← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul] at h2
    exact hML_inj h2
  have hφ_bij : Function.Bijective φLin := by
    refine ⟨hφ_inj, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φLin
    rw [LinearMap.ker_eq_bot.mpr hφ_inj, finrank_bot, add_zero] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrn)
  let φ : Qudit 3 ≃ₗ[ℂ] Qudit 3 := LinearEquiv.ofBijective φLin hφ_bij
  -- Basis `w i := bA2.repr.symm (P⁻¹ *ᵥ e_i)` of `QuadAlg R 2` satisfying `φ⁻¹ x · Q y = ∑ i, (x × y)_i • w i`!
  let w : Fin 3 → QuadAlg R 2 := fun i => bA2.repr.symm (Finsupp.equivFunOnFinite.symm (P⁻¹ *ᵥ Pi.single i 1))
  have hmul_cross : ∀ x y : Qudit 3,
      algMul11 R (φ.symm x) (Q *ᵥ y) = ∑ i : Fin 3, cross3 x y i • w i := by
    intro x y
    apply bA2.repr.injective
    ext j
    have h1 : P *ᵥ (fun i => bA2.repr (algMul11 R (φ.symm x) (Q *ᵥ y)) i) = cross3 x y := by
      rw [← hML_spec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hφ_eq (φ.symm x)]
      have hxx : φLin (φ.symm x) = x := φ.apply_symm_apply x
      rw [hxx, skewMat3_mulVec]
    have h2 := congr_arg (P⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec] at h2
    have hj := congr_fun h2 j
    change bA2.coord j (algMul11 R (φ.symm x) (Q *ᵥ y)) = bA2.coord j (∑ i : Fin 3, cross3 x y i • w i)
    rw [map_sum]
    have hlhs : bA2.coord j (algMul11 R (φ.symm x) (Q *ᵥ y)) = (P⁻¹ *ᵥ cross3 x y) j := hj
    rw [hlhs]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwj : bA2.coord j (w i) = P⁻¹ j i := by
      change (bA2.repr (bA2.repr.symm (Finsupp.equivFunOnFinite.symm (P⁻¹ *ᵥ Pi.single i 1)))) j = P⁻¹ j i
      rw [LinearEquiv.apply_symm_apply]
      change (P⁻¹ *ᵥ Pi.single i 1) j = P⁻¹ j i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hwj, mul_comm]
  have hcross_self : ∀ x : Qudit 3, cross3 x x = 0 := fun x => by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  have hself_zero : ∀ x : Qudit 3, algMul11 R (φ.symm x) (Q *ᵥ x) = 0 := fun x => by
    rw [hmul_cross x x, hcross_self x]; simp
  -- Invertible map `T : Qudit 3 ≃ₗ Qudit 3` defined by `T x = Q⁻¹ *ᵥ (φ.symm x)`, so `φ.symm x = Q *ᵥ (T x)`.
  let TMat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (Q⁻¹ *ᵥ φ.symm (Pi.single j 1)) i
  have hTMat_mulVec : ∀ x : Qudit 3, TMat *ᵥ x = Q⁻¹ *ᵥ φ.symm x := by
    intro x
    have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum, Matrix.mulVec_sum]
    ext i; simp only [Matrix.mulVec, dotProduct, TMat, Matrix.of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
  have hTMat_unit : IsUnit TMat.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    rw [hTMat_mulVec] at hv0
    have h2 := congr_arg (Q *ᵥ ·) hv0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec] at h2
    exact hv_ne (φ.symm.injective (by simpa using h2))
  -- Key associativity identity: `∀ z' x, ∑ i, cross3 z' (TMat *ᵥ x) i • algMulR2 R (Q *ᵥ x) (w i) = 0`!
  have hkey : ∀ z' x : Qudit 3,
      ∑ i : Fin 3, cross3 z' (TMat *ᵥ x) i • algMulR2 R (Q *ᵥ x) (w i) = 0 := by
    intro z' x
    have h0 : algMulL2 R (φ.symm z') (algMul11 R (φ.symm x) (Q *ᵥ x)) = 0 := by
      rw [hself_zero x, map_zero]
    rw [algMul_assoc] at h0
    have hφx : φ.symm x = Q *ᵥ (TMat *ᵥ x) := by
      rw [hTMat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
    rw [hφx, hmul_cross z' (TMat *ᵥ x), map_sum] at h0
    simpa [map_smul] using h0
  -- Every linear functional `η : Dual ℂ (QuadAlg R 3)` is uniquely determined by ONE scalar!
  have hdual_le : Module.finrank ℂ (Module.Dual ℂ (QuadAlg R 3)) ≤ 1 := by
    -- Evaluation map `ev0 : Dual ℂ (QuadAlg R 3) →ₗ[ℂ] ℂ` at `algMulR2 R (Q *ᵥ (TMat⁻¹ *ᵥ e₀)) (w 0)` is INJECTIVE!
    let x₀ : Qudit 3 := TMat⁻¹ *ᵥ Pi.single 0 1
    let g₀ : QuadAlg R 3 := algMulR2 R (Q *ᵥ x₀) (w 0)
    let ev0 : Module.Dual ℂ (QuadAlg R 3) →ₗ[ℂ] ℂ :=
      { toFun := fun η => η g₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_inj : Function.Injective ev0 := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro η hη
      change η g₀ = 0 at hη
      -- Form `3 × 3` matrix `X i j := η (algMulR2 R (Q *ᵥ e_j) (w i))`, then `W := X * TMat⁻¹`.
      let X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => η (algMulR2 R (Q *ᵥ Pi.single j 1) (w i))
      have hX_mulVec : ∀ x : Qudit 3, ∀ i : Fin 3, (X *ᵥ x) i = η (algMulR2 R (Q *ᵥ x) (w i)) := by
        intro x i
        have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℂ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx, Matrix.mulVec_sum]
        have hlin : ∀ u₁ u₂ : Qudit 3, algMulR2 R (u₁ + u₂) (w i) = algMulR2 R u₁ (w i) + algMulR2 R u₂ (w i) := by
          intro u₁ u₂; obtain ⟨φw, hφw⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) (w i)
          rw [← hφw]; change (QuadIdeal R 3).mkQ (mulRQ (u₁ + u₂) φw) = (QuadIdeal R 3).mkQ (mulRQ u₁ φw) + (QuadIdeal R 3).mkQ (mulRQ u₂ φw)
          rw [← map_add]; congr 1; ext s; simp [mulRQ, mul_add]
        have hsmul : ∀ (c : ℂ) (u : Qudit 3), algMulR2 R (c • u) (w i) = c • algMulR2 R u (w i) := by
          intro c u; obtain ⟨φw, hφw⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) (w i)
          rw [← hφw]; change (QuadIdeal R 3).mkQ (mulRQ (c • u) φw) = c • (QuadIdeal R 3).mkQ (mulRQ u φw)
          rw [← map_smul]; congr 1; ext s; simp [mulRQ]; ring
        -- Expand `∑ j, x j • Q *ᵥ e_j`:
        let fR : Qudit 3 →ₗ[ℂ] QuadAlg R 3 :=
          { toFun := fun u => algMulR2 R u (w i), map_add' := hlin, map_smul' := hsmul }
        change (X *ᵥ x) i = η (fR (∑ j : Fin 3, Q *ᵥ (x j • Pi.single j 1)))
        rw [map_sum, map_sum]
        simp only [Matrix.mulVec, dotProduct, X, Matrix.of_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
      have hcross_X : ∀ x : Qudit 3, cross3 (TMat *ᵥ x) (X *ᵥ x) = 0 := by
        intro x
        have htriple : ∀ z' : Qudit 3, z' ⬝ᵥ cross3 (TMat *ᵥ x) (X *ᵥ x) = 0 := by
          intro z'
          have h1 := congr_arg η (hkey z' x)
          rw [map_sum, map_zero] at h1
          have h2 : ∑ i : Fin 3, cross3 z' (TMat *ᵥ x) i * (X *ᵥ x) i = 0 := by
            simpa only [map_smul, smul_eq_mul, hX_mulVec x] using h1
          have hid : z' ⬝ᵥ cross3 (TMat *ᵥ x) (X *ᵥ x) =
              ∑ i : Fin 3, cross3 z' (TMat *ᵥ x) i * (X *ᵥ x) i := by
            simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            ring
          rw [hid, h2]
        ext k
        have hk := htriple (Pi.single k 1)
        simpa [dotProduct, Pi.single_apply] using hk
      let W : Matrix (Fin 3) (Fin 3) ℂ := X * TMat⁻¹
      have hW_cross : ∀ y : Qudit 3, cross3 y (W *ᵥ y) = 0 := by
        intro y
        have h := hcross_X (TMat⁻¹ *ᵥ y)
        rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTMat_unit, Matrix.one_mulVec,
          Matrix.mulVec_mulVec] at h
      have hW00 : W 0 0 = 0 := by
        have h := hX_mulVec x₀ 0
        have hW : W 0 0 = (X *ᵥ x₀) 0 := by
          have h1 : W 0 0 = ((X * TMat⁻¹) *ᵥ Pi.single 0 1) 0 := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, W]
          rw [h1, ← Matrix.mulVec_mulVec]
        rw [hW, h]; exact hη
      -- `∀ y, cross3 y (W *ᵥ y) = 0` + `W 0 0 = 0` forces `W = 0`!
      have hW_zero : W = 0 := by
        have he0 := hW_cross ![1, 0, 0]
        have he1 := hW_cross ![0, 1, 0]
        have he2 := hW_cross ![0, 0, 1]
        have he01 := hW_cross ![1, 1, 0]
        have he02 := hW_cross ![1, 0, 1]
        have h10 : W 1 0 = 0 := by simpa [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he0 2
        have h20 : W 2 0 = 0 := by
          have := congr_fun he0 1
          simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
        have h01 : W 0 1 = 0 := by
          have := congr_fun he1 2
          simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
        have h21 : W 2 1 = 0 := by simpa [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he1 0
        have h02 : W 0 2 = 0 := by simpa [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he2 1
        have h12 : W 1 2 = 0 := by
          have := congr_fun he2 0
          simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
        have h11 : W 1 1 = 0 := by
          have := congr_fun he01 2
          simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hW00, h01, h10] at this; exact this
        have h22 : W 2 2 = 0 := by
          have := congr_fun he02 1
          simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hW00, h02, h20] at this; exact this
        ext i j
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp [hW00, h01, h02, h10, h11, h12, h20, h21, h22]
      have hX_zero : X = 0 := by
        have h := congr_arg (· * TMat) hW_zero
        simpa [W, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTMat_unit] using h
      -- Now `η (algMulR2 R (Q *ᵥ x) (w i)) = 0` for ALL `i, x`, and `{algMulR2 R (Q *ᵥ e_j) (w i)}` spans `QuadAlg R 3`!
      rw [Submodule.mem_bot]
      apply LinearMap.ext; intro q
      obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) q
      have hΦ_exp : Φ = ∑ c : Fin 3, mulRQ (Pi.single c 1) (fun t => Φ (Fin.snoc t c)) := by
        ext s; simp only [Finset.sum_apply, mulRQ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (s (Fin.last 2))]
        · simp only [Pi.single_eq_same, mul_one]
          exact congr_arg Φ (Fin.snoc_init_self s).symm
        · intro c _ hc
          have hc' : s 2 ≠ c := fun h => hc h.symm
          simp [Pi.single_apply, hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      change η ((QuadIdeal R 3).mkQ Φ) = 0
      rw [hΦ_exp, map_sum, map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      change η (algMulR2 R (Pi.single c 1) ((QuadIdeal R 2).mkQ (fun t => Φ (Fin.snoc t c)))) = 0
      -- Express `((QuadIdeal R 2).mkQ ...)` in basis `w`, and `Pi.single c 1 = Q *ᵥ (Q⁻¹ *ᵥ Pi.single c 1)`!
      let q2 : QuadAlg R 2 := (QuadIdeal R 2).mkQ (fun t => Φ (Fin.snoc t c))
      have hq2_w : q2 = ∑ i : Fin 3, (P *ᵥ (fun k => bA2.repr q2 k)) i • w i := by
        apply bA2.repr.injective; ext k
        change bA2.coord k q2 = bA2.coord k (∑ i : Fin 3, (P *ᵥ (fun j => bA2.repr q2 j)) i • w i)
        rw [map_sum]
        have hinv := congr_fun (by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec] :
          P⁻¹ *ᵥ (P *ᵥ fun j => bA2.repr q2 j) = fun j => bA2.repr q2 j) k
        change bA2.repr q2 k = _
        rw [← hinv]
        simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hwk : bA2.coord k (w i) = P⁻¹ k i := by
          change (bA2.repr (bA2.repr.symm (Finsupp.equivFunOnFinite.symm (P⁻¹ *ᵥ Pi.single i 1)))) k = P⁻¹ k i
          rw [LinearEquiv.apply_symm_apply]
          change (P⁻¹ *ᵥ Pi.single i 1) k = P⁻¹ k i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hwk, mul_comm]
      change η (algMulR2 R (Pi.single c 1) q2) = 0
      rw [hq2_w, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      have hQ_c : (Pi.single c (1 : ℂ) : Qudit 3) = Q *ᵥ (Q⁻¹ *ᵥ Pi.single c 1) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
      rw [hQ_c, ← hX_mulVec, hX_zero, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
    calc Module.finrank ℂ (Module.Dual ℂ (QuadAlg R 3))
        ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hev_inj
      _ = 1 := Module.finrank_self ℂ
  rwa [Subspace.dual_finrank_eq] at hdual_le

/-- **Compression-Pair Theorem for Qutrits (`dim K = 3`)**:
    If `dim (QuadAlg (rowSpaceQ h) 2) = 3` and BOTH left and right multiplication are compression
    spaces (`A_1 · U ≤ span {w}` and `U' · A_1 ≤ span {w'}` with `dim U = dim U' = 2`), then
    either `∃ v ≠ 0, v ⊗ v ∈ opKerQ h` (hence FF for all `L`), or `dim (QuadAlg (rowSpaceQ h) 3) ≤ 1`! -/
private lemma compression_pair_qutrit_ff_or_small (h : TwoQuditOp 3)
    (hdim2 : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 2) = 3)
    (U U' : Submodule ℂ (Qudit 3)) (hdimU : Module.finrank ℂ U = 2) (hdimU' : Module.finrank ℂ U' = 2)
    (w w' : QuadAlg (rowSpaceQ h) 2)
    (hL_comp : ∀ z : Qudit 3, ∀ u ∈ U, algMul11 (rowSpaceQ h) z u ∈ Submodule.span ℂ {w})
    (hR_comp : ∀ u' ∈ U', ∀ z : Qudit 3, algMul11 (rowSpaceQ h) u' z ∈ Submodule.span ℂ {w'}) :
    (∃ v : Qudit 3, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h) ∨
    Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) ≤ 1 := by
  classical
  let R := rowSpaceQ h
  change Module.finrank ℂ (QuadAlg R 2) = 3 at hdim2
  change ∀ z : Qudit 3, ∀ u ∈ U, algMul11 R z u ∈ Submodule.span ℂ {w} at hL_comp
  change ∀ u' ∈ U', ∀ z : Qudit 3, algMul11 R u' z ∈ Submodule.span ℂ {w'} at hR_comp
  -- Helper: if `∃ f : Qudit 3 →ₗ ℂ` (`f ≠ 0`) and `η : QuadAlg R 2 →ₗ ℂ` with `∀ x y, η (algMul11 R x y) = f x * f y`,
  -- then `v a := f (e_a)` is nonzero and `v ⊗ v ∈ opKerQ h`!
  have hrank1_dual : ∀ (f : Qudit 3 →ₗ[ℂ] ℂ) (η : QuadAlg R 2 →ₗ[ℂ] ℂ),
      f ≠ 0 → (∀ x y : Qudit 3, η (algMul11 R x y) = f x * f y) →
      ∃ v : Qudit 3, v ≠ 0 ∧ tensorVecQ v v ∈ opKerQ h := by
    intro f η hf_ne hη
    let v : Qudit 3 := fun a => f (Pi.single a 1)
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hf_ne; apply LinearMap.ext; intro x
      rw [linearMap_apply_eq_sum f x]
      exact Finset.sum_eq_zero fun a _ => by rw [show f (Pi.single a 1) = 0 from congr_fun hv0 a, zero_mul]
    refine ⟨v, hv_ne, ?_⟩
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    have h0 := congr_arg η (algMul11_rel_eq_zero (hd := by decide) R hr)
    rw [map_sum, map_zero] at h0
    simp only [map_smul, smul_eq_mul, hη] at h0
    exact h0
  -- Helper: every `q ∈ QuadAlg R 2` is a finite sum of `algMul11 R x y`.
  have hA2_span : ∀ (M : Submodule ℂ (QuadAlg R 2)),
      (∀ x y : Qudit 3, algMul11 R x y ∈ M) → M = ⊤ := by
    intro M hM; rw [eq_top_iff]; intro q _
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) q
    have hφ_exp : φ = ∑ p : Fin 3 × Fin 3,
        φ ![p.1, p.2] • (fun s : Fin 2 → Fin 3 =>
          (Pi.single p.1 (1 : ℂ) : Qudit 3) (s 0) * (Pi.single p.2 (1 : ℂ) : Qudit 3) (s 1)) := by
      ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (s 0, s 1)]
      · have hs : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
        simp [hs]
      · intro ⟨a, b⟩ _ hne
        by_cases ha : s 0 = a
        · have hb : s 1 ≠ b := fun e => hne (Prod.ext ha.symm e.symm)
          simp [Pi.single_apply, ha, hb]
        · simp [Pi.single_apply, ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hφ_exp, map_sum]
    exact Submodule.sum_mem _ fun ⟨a, b⟩ _ => by
      rw [map_smul]; exact M.smul_mem _ (hM (Pi.single a 1) (Pi.single b 1))
  -- Split on whether `U' · U ≠ 0` or `U' · U = 0`!
  by_cases hUU : ∃ u' ∈ U', ∃ u ∈ U, algMul11 R u' u ≠ 0
  · -- **Subcase (a)**: `U' · U ≠ 0` forces `span {w} = span {w'}`, hence `dim A_2 ≤ 2`, contradiction!
    exfalso
    rcases hUU with ⟨u'₀, hu'₀, u₀, hu₀, hne⟩
    let q₀ := algMul11 R u'₀ u₀
    have hq₀_w : q₀ ∈ Submodule.span ℂ {w} := hL_comp u'₀ u₀ hu₀
    have hq₀_w' : q₀ ∈ Submodule.span ℂ {w'} := hR_comp u'₀ hu'₀ u₀
    have hsp_w : Submodule.span ℂ {w} ≤ Submodule.span ℂ {q₀} := by
      rw [Submodule.mem_span_singleton] at hq₀_w; rcases hq₀_w with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hne hc.symm
      rw [Submodule.span_le]; rintro _ rfl
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    have hsp_w' : Submodule.span ℂ {w'} ≤ Submodule.span ℂ {q₀} := by
      rw [Submodule.mem_span_singleton] at hq₀_w'; rcases hq₀_w' with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hne hc.symm
      rw [Submodule.span_le]; rintro _ rfl
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    have hex_v : ∃ v : Qudit 3, v ∉ U := by
      by_contra hall; push Not at hall
      have htop : U = ⊤ := eq_top_iff.mpr fun x _ => hall x
      rw [htop, finrank_top] at hdimU; simp [Qudit] at hdimU
    have hex_v' : ∃ v' : Qudit 3, v' ∉ U' := by
      by_contra hall; push Not at hall
      have htop : U' = ⊤ := eq_top_iff.mpr fun x _ => hall x
      rw [htop, finrank_top] at hdimU'; simp [Qudit] at hdimU'
    rcases hex_v with ⟨v, hv⟩; rcases hex_v' with ⟨v', hv'⟩
    have hdecompU : ∀ x : Qudit 3, ∃ u ∈ U, ∃ c : ℂ, x = u + c • v := by
      have htop : U ⊔ Submodule.span ℂ {v} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hlt : Module.finrank ℂ U < Module.finrank ℂ ↥(U ⊔ Submodule.span ℂ {v}) := by
          apply Submodule.finrank_lt_finrank_of_lt
          exact lt_of_le_of_ne le_sup_left (fun heq => hv (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)))
        have hle : Module.finrank ℂ ↥(U ⊔ Submodule.span ℂ {v}) ≤ 3 :=
          (Submodule.finrank_le _).trans (by simp [Qudit])
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        rw [h3]; omega
      intro x
      have hx : x ∈ U ⊔ Submodule.span ℂ {v} := by rw [htop]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
      exact ⟨u, hu, c, rfl⟩
    have hdecompU' : ∀ x : Qudit 3, ∃ u' ∈ U', ∃ c : ℂ, x = u' + c • v' := by
      have htop : U' ⊔ Submodule.span ℂ {v'} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hlt : Module.finrank ℂ U' < Module.finrank ℂ ↥(U' ⊔ Submodule.span ℂ {v'}) := by
          apply Submodule.finrank_lt_finrank_of_lt
          exact lt_of_le_of_ne le_sup_left (fun heq => hv' (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)))
        have hle : Module.finrank ℂ ↥(U' ⊔ Submodule.span ℂ {v'}) ≤ 3 :=
          (Submodule.finrank_le _).trans (by simp [Qudit])
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        rw [h3]; omega
      intro x
      have hx : x ∈ U' ⊔ Submodule.span ℂ {v'} := by rw [htop]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨u', hu', y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
      exact ⟨u', hu', c, rfl⟩
    let M2 : Submodule ℂ (QuadAlg R 2) := Submodule.span ℂ {q₀, algMul11 R v' v}
    have hM2_top : M2 = ⊤ := hA2_span M2 fun x y => by
      obtain ⟨u', hu', a, rfl⟩ := hdecompU' x
      obtain ⟨u, hu, b, rfl⟩ := hdecompU y
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      have h1 : algMul11 R u' u ∈ M2 :=
        Submodule.span_mono (by simp) (hsp_w (hL_comp u' u hu))
      have h2 : algMul11 R u' v ∈ M2 :=
        Submodule.span_mono (by simp) (hsp_w' (hR_comp u' hu' v))
      have h3 : algMul11 R v' u ∈ M2 :=
        Submodule.span_mono (by simp) (hsp_w (hL_comp v' u hu))
      have h4 : algMul11 R v' v ∈ M2 := Submodule.subset_span (by simp)
      exact M2.add_mem (M2.add_mem h1 (M2.smul_mem _ h3))
        (M2.smul_mem _ (M2.add_mem h2 (M2.smul_mem _ h4)))
    have hdim_le2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
      calc Module.finrank ℂ (QuadAlg R 2)
          = Module.finrank ℂ M2 := by rw [hM2_top, finrank_top]
        _ ≤ ({q₀, algMul11 R v' v} : Finset (QuadAlg R 2)).card := by
            simpa using finrank_span_le_card ({q₀, algMul11 R v' v} : Set (QuadAlg R 2))
        _ ≤ 2 := Finset.card_le_two
    omega
  · push Not at hUU
    -- Now `∀ u' ∈ U', ∀ u ∈ U, algMul11 R u' u = 0`!
    by_cases hUeq : U = U'
    · -- **Subcase (b1)**: `U = U'` → `v ⊗ v ∈ opKerQ h`!
      left
      subst hUeq
      have hex_v : ∃ v : Qudit 3, v ∉ U := by
        by_contra hall; push Not at hall
        have htop : U = ⊤ := eq_top_iff.mpr fun x _ => hall x
        rw [htop, finrank_top] at hdimU; simp [Qudit] at hdimU
      rcases hex_v with ⟨v, hv⟩
      obtain ⟨f, hf_U, hf_v⟩ := exists_functional_vanishing_on U hv
      -- Scale `f` so `f v = 1`.
      let f1 : Qudit 3 →ₗ[ℂ] ℂ := (f v)⁻¹ • f
      have hf1_v : f1 v = 1 := by simp [f1, inv_mul_cancel₀ hf_v]
      have hf1_U : ∀ u ∈ U, f1 u = 0 := fun u hu => by simp [f1, hf_U u hu]
      have hf1_ne : f1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hf1_v, h0]; rfl)
      have hdecomp : ∀ x : Qudit 3, x - f1 x • v ∈ U := by
        have htop : U ⊔ Submodule.span ℂ {v} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hlt : Module.finrank ℂ U < Module.finrank ℂ ↥(U ⊔ Submodule.span ℂ {v}) :=
            Submodule.finrank_lt_finrank_of_lt
              (lt_of_le_of_ne le_sup_left (fun heq => hv (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))))
          have hle : Module.finrank ℂ ↥(U ⊔ Submodule.span ℂ {v}) ≤ 3 :=
            (Submodule.finrank_le _).trans (by simp [Qudit])
          have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
          rw [h3]; omega
        intro x
        have hx : x ∈ U ⊔ Submodule.span ℂ {v} := by rw [htop]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
        rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
        have hfx : f1 (u + c • v) = c := by rw [map_add, map_smul, hf1_U u hu, hf1_v]; simp
        rw [hfx]; simpa using hu
      -- Show `algMul11 R v v ∉ span {w, w'}` (else `dim A_2 ≤ 2 < 3`).
      let Sww : Submodule ℂ (QuadAlg R 2) := Submodule.span ℂ {w, w'}
      have hvv_nmem : algMul11 R v v ∉ Sww := by
        intro hmem
        have htop : Sww = ⊤ := hA2_span Sww fun x y => by
          have hx : x = (x - f1 x • v) + f1 x • v := by abel
          have hy : y = (y - f1 y • v) + f1 y • v := by abel
          rw [hx, hy]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
          have h1 : algMul11 R (x - f1 x • v) (y - f1 y • v) = 0 := hUU _ (hdecomp x) _ (hdecomp y)
          have h2 : algMul11 R (x - f1 x • v) v ∈ Sww :=
            Submodule.span_mono (by simp) (hR_comp _ (hdecomp x) v)
          have h3 : algMul11 R v (y - f1 y • v) ∈ Sww :=
            Submodule.span_mono (by simp) (hL_comp v _ (hdecomp y))
          rw [h1, zero_add]
          exact Sww.add_mem (Sww.smul_mem _ h3) (Sww.smul_mem _ (Sww.add_mem h2 (Sww.smul_mem _ hmem)))
        have hle2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
          calc Module.finrank ℂ (QuadAlg R 2)
              = Module.finrank ℂ Sww := by rw [htop, finrank_top]
            _ ≤ ({w, w'} : Finset (QuadAlg R 2)).card := by
                simpa using finrank_span_le_card ({w, w'} : Set (QuadAlg R 2))
            _ ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨η0, hη0_S, hη0_vv⟩ := exists_functional_vanishing_on Sww hvv_nmem
      let η : QuadAlg R 2 →ₗ[ℂ] ℂ := (η0 (algMul11 R v v))⁻¹ • η0
      have hη_S : ∀ q ∈ Sww, η q = 0 := fun q hq => by simp [η, hη0_S q hq]
      have hη_vv : η (algMul11 R v v) = 1 := by simp [η, inv_mul_cancel₀ hη0_vv]
      refine hrank1_dual f1 η hf1_ne fun x y => ?_
      have hx : x = (x - f1 x • v) + f1 x • v := by abel
      have hy : y = (y - f1 y • v) + f1 y • v := by abel
      conv_lhs => rw [hx, hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      have h1 : algMul11 R (x - f1 x • v) (y - f1 y • v) = 0 := hUU _ (hdecomp x) _ (hdecomp y)
      have h2 : η (algMul11 R (x - f1 x • v) v) = 0 :=
        hη_S _ (Submodule.span_mono (by simp) (hR_comp _ (hdecomp x) v))
      have h3 : η (algMul11 R v (y - f1 y • v)) = 0 :=
        hη_S _ (Submodule.span_mono (by simp) (hL_comp v _ (hdecomp y)))
      rw [h1, map_zero, zero_add, h2, h3, hη_vv]; ring
    · -- **Subcase (b2)**: `U ≠ U'`! Pick basis `{e₀, e₁, e₂}` with `U' = span {e₀, e₁}`, `U = span {e₁, e₂}`!
      have hdim_inf : Module.finrank ℂ (U ⊓ U' : Submodule ℂ (Qudit 3)) = 1 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U U'
        have hsup_le : Module.finrank ℂ (U ⊔ U' : Submodule ℂ (Qudit 3)) ≤ 3 :=
          (Submodule.finrank_le _).trans (by simp [Qudit])
        have hinf_lt : Module.finrank ℂ (U ⊓ U' : Submodule ℂ (Qudit 3)) < 2 := by
          by_contra hge; push Not at hge
          have hle2 : Module.finrank ℂ (U ⊓ U' : Submodule ℂ (Qudit 3)) ≤ 2 :=
            (Submodule.finrank_mono inf_le_left).trans (by omega)
          have h1 : (U ⊓ U' : Submodule ℂ (Qudit 3)) = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
          have h2 : (U ⊓ U' : Submodule ℂ (Qudit 3)) = U' := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
          exact hUeq (h1.symm.trans h2)
        omega
      let bInf := Module.finBasisOfFinrankEq ℂ (U ⊓ U' : Submodule ℂ (Qudit 3)) hdim_inf
      let e₁ : Qudit 3 := (bInf 0).val
      have he₁_U : e₁ ∈ U := (bInf 0).2.1
      have he₁_U' : e₁ ∈ U' := (bInf 0).2.2
      have he₁_ne : e₁ ≠ 0 := fun h0 => bInf.ne_zero 0 (Subtype.ext h0)
      have hex_e0 : ∃ e₀ ∈ U', e₀ ∉ U := by
        by_contra hall; push Not at hall
        exact hUeq (Submodule.eq_of_le_of_finrank_le hall (by omega)).symm
      have hex_e2 : ∃ e₂ ∈ U, e₂ ∉ U' := by
        by_contra hall; push Not at hall
        exact hUeq (Submodule.eq_of_le_of_finrank_le hall (by omega))
      rcases hex_e0 with ⟨e₀, he₀_U', he₀_nU⟩
      rcases hex_e2 with ⟨e₂, he₂_U, he₂_nU'⟩
      have he_li : LinearIndependent ℂ ![e₀, e₁, e₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
        have hg0 : g 0 = 0 := by
          by_contra h0; apply he₀_nU
          have heq : e₀ = (-(g 1 / g 0)) • e₁ + (-(g 2 / g 0)) • e₂ := by
            ext i; have hi := congr_fun hg i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
            apply mul_left_cancel₀ h0
            rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
              mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
            linear_combination hi
          rw [heq]; exact U.add_mem (U.smul_mem _ he₁_U) (U.smul_mem _ he₂_U)
        have hg2 : g 2 = 0 := by
          by_contra h2; apply he₂_nU'
          have heq : e₂ = (-(g 0 / g 2)) • e₀ + (-(g 1 / g 2)) • e₁ := by
            ext i; have hi := congr_fun hg i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
            apply mul_left_cancel₀ h2
            rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
              mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
            linear_combination hi
          rw [heq]; exact U'.add_mem (U'.smul_mem _ he₀_U') (U'.smul_mem _ he₁_U')
        rw [hg0, hg2, zero_smul, zero_smul, zero_add, add_zero] at hg
        have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right he₁_ne
        intro i; fin_cases i; exact hg0; exact hg1; exact hg2
      let bE : Module.Basis (Fin 3) ℂ (Qudit 3) := basisOfLinearIndependentOfCardEqFinrank he_li (by simp [Qudit])
      have hbE_eq : ∀ i : Fin 3, bE i = ![e₀, e₁, e₂] i := fun i => by simp [bE]
      -- The 4 vanishing products:
      have h01 : algMul11 R e₀ e₁ = 0 := hUU e₀ he₀_U' e₁ he₁_U
      have h02 : algMul11 R e₀ e₂ = 0 := hUU e₀ he₀_U' e₂ he₂_U
      have h11 : algMul11 R e₁ e₁ = 0 := hUU e₁ he₁_U' e₁ he₁_U
      have h12 : algMul11 R e₁ e₂ = 0 := hUU e₁ he₁_U' e₂ he₂_U
      -- Coordinates of the remaining 4 compression products:
      obtain ⟨α₀, hα₀⟩ := Submodule.mem_span_singleton.mp (hR_comp e₀ he₀_U' e₀)
      obtain ⟨α₁, hα₁⟩ := Submodule.mem_span_singleton.mp (hR_comp e₁ he₁_U' e₀)
      obtain ⟨β₁, hβ₁⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ e₁ he₁_U)
      obtain ⟨β₂, hβ₂⟩ := Submodule.mem_span_singleton.mp (hL_comp e₂ e₂ he₂_U)
      -- `{w', w, e₂·e₀}` spans ALL of `QuadAlg R 2` (dim 3), hence is a BASIS of `QuadAlg R 2`!
      have hspan3 : Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) = ⊤ := by
        refine hA2_span _ fun x y => ?_
        have hx : x = bE.repr x 0 • e₀ + bE.repr x 1 • e₁ + bE.repr x 2 • e₂ := by
          have h1 := (bE.sum_repr x).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
        have hy : y = bE.repr y 0 • e₀ + bE.repr y 1 • e₁ + bE.repr y 2 • e₂ := by
          have h1 := (bE.sum_repr y).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
        rw [hx, hy]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h01, h02, h11, h12,
          smul_zero, add_zero, zero_add, ← hα₀, ← hα₁, ← hβ₁, ← hβ₂]
        have mw' : w' ∈ Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) := Submodule.subset_span ⟨0, rfl⟩
        have mw : w ∈ Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) := Submodule.subset_span ⟨1, rfl⟩
        have m20 : algMul11 R e₂ e₀ ∈ Submodule.span ℂ (Set.range ![w', w, algMul11 R e₂ e₀]) :=
          Submodule.subset_span ⟨2, rfl⟩
        repeat first | apply Submodule.add_mem | apply Submodule.smul_mem | exact mw' | exact mw | exact m20
      have hli3 : LinearIndependent ℂ ![w', w, algMul11 R e₂ e₀] :=
        linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan3]) (by rw [hdim2]; simp)
      let bA : Module.Basis (Fin 3) ℂ (QuadAlg R 2) :=
        basisOfLinearIndependentOfCardEqFinrank hli3 (by rw [hdim2]; simp)
      by_cases hα1_0 : α₁ = 0
      · -- `α₁ = 0` → `e₁ · e₀ = 0`, so ONLY `e₀ · e₀ = α₀ • w'` hits `w'`!
        left
        have hα0_ne : α₀ ≠ 0 := by
          intro h0
          -- If `α₀ = α₁ = 0`, `w'` doesn't appear in any product, so `dim A_2 ≤ 2`!
          have htop2 : Submodule.span ℂ {w, algMul11 R e₂ e₀} = ⊤ := hA2_span _ fun x y => by
            have hx : x = bE.repr x 0 • e₀ + bE.repr x 1 • e₁ + bE.repr x 2 • e₂ := by
              have h1 := (bE.sum_repr x).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
            have hy : y = bE.repr y 0 • e₀ + bE.repr y 1 • e₁ + bE.repr y 2 • e₂ := by
              have h1 := (bE.sum_repr y).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
            rw [hx, hy]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h01, h02, h11, h12,
              ← hα₀, ← hα₁, h0, hα1_0, zero_smul, ← hβ₁, ← hβ₂, smul_zero, add_zero, zero_add]
            have mw : w ∈ Submodule.span ℂ {w, algMul11 R e₂ e₀} := Submodule.subset_span (by simp)
            have m20 : algMul11 R e₂ e₀ ∈ Submodule.span ℂ {w, algMul11 R e₂ e₀} := Submodule.subset_span (by simp)
            repeat first | apply Submodule.add_mem | apply Submodule.smul_mem | exact mw | exact m20
          have hle2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
            calc Module.finrank ℂ (QuadAlg R 2)
                = Module.finrank ℂ (Submodule.span ℂ {w, algMul11 R e₂ e₀}) := by rw [htop2, finrank_top]
              _ ≤ ({w, algMul11 R e₂ e₀} : Finset (QuadAlg R 2)).card := by
                  simpa using finrank_span_le_card ({w, algMul11 R e₂ e₀} : Set (QuadAlg R 2))
              _ ≤ 2 := Finset.card_le_two
          omega
        let η : QuadAlg R 2 →ₗ[ℂ] ℂ := α₀⁻¹ • bA.coord 0
        have hf0_ne : bE.coord 0 ≠ 0 := by
          intro h0; have := LinearMap.congr_fun h0 e₀
          have h1 : bE.coord 0 e₀ = 1 := by change bE.coord 0 (![e₀, e₁, e₂] 0) = 1; rw [← hbE_eq 0]; simp
          rw [h1] at this; exact one_ne_zero this
        refine hrank1_dual (bE.coord 0) η hf0_ne fun x y => ?_
        have hx : x = bE.repr x 0 • e₀ + bE.repr x 1 • e₁ + bE.repr x 2 • e₂ := by
          have h1 := (bE.sum_repr x).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
        have hy : y = bE.repr y 0 • e₀ + bE.repr y 1 • e₁ + bE.repr y 2 • e₂ := by
          have h1 := (bE.sum_repr y).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
        have hη_w' : η w' = α₀⁻¹ := by
          have hw' : w' = bA 0 := by simp [bA]
          rw [hw']; simp [η]
        have hη_w : η w = 0 := by
          have hw : w = bA 1 := by simp [bA]
          rw [hw]; simp [η]
        have hη_20 : η (algMul11 R e₂ e₀) = 0 := by
          have h20 : algMul11 R e₂ e₀ = bA 2 := by simp [bA]
          rw [h20]; simp [η]
        conv_lhs => rw [hx, hy]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h01, h02, h11, h12,
          ← hα₀, ← hα₁, hα1_0, zero_smul, ← hβ₁, ← hβ₂, map_zero, hη_w', hη_w, hη_20, smul_eq_mul,
          mul_zero, zero_mul, add_zero, zero_add]
        have : α₀ * α₀⁻¹ = 1 := mul_inv_cancel₀ hα0_ne
        change _ = bE.repr x 0 * bE.repr y 0
        linear_combination (bE.repr x 0 * bE.repr y 0) * this
      · by_cases hβ1_0 : β₁ = 0
        · -- `β₁ = 0` → `e₂ · e₁ = 0`, so ONLY `e₂ · e₂ = β₂ • w` hits `w`!
          left
          have hβ2_ne : β₂ ≠ 0 := by
            intro h0
            have htop2 : Submodule.span ℂ {w', algMul11 R e₂ e₀} = ⊤ := hA2_span _ fun x y => by
              have hx : x = bE.repr x 0 • e₀ + bE.repr x 1 • e₁ + bE.repr x 2 • e₂ := by
                have h1 := (bE.sum_repr x).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
              have hy : y = bE.repr y 0 • e₀ + bE.repr y 1 • e₁ + bE.repr y 2 • e₂ := by
                have h1 := (bE.sum_repr y).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
              rw [hx, hy]
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h01, h02, h11, h12,
                ← hα₀, ← hα₁, ← hβ₁, ← hβ₂, hβ1_0, h0, zero_smul, smul_zero, add_zero, zero_add]
              have mw' : w' ∈ Submodule.span ℂ {w', algMul11 R e₂ e₀} := Submodule.subset_span (by simp)
              have m20 : algMul11 R e₂ e₀ ∈ Submodule.span ℂ {w', algMul11 R e₂ e₀} := Submodule.subset_span (by simp)
              repeat first | apply Submodule.add_mem | apply Submodule.smul_mem | exact mw' | exact m20
            have hle2 : Module.finrank ℂ (QuadAlg R 2) ≤ 2 := by
              calc Module.finrank ℂ (QuadAlg R 2)
                  = Module.finrank ℂ (Submodule.span ℂ {w', algMul11 R e₂ e₀}) := by rw [htop2, finrank_top]
                _ ≤ ({w', algMul11 R e₂ e₀} : Finset (QuadAlg R 2)).card := by
                    simpa using finrank_span_le_card ({w', algMul11 R e₂ e₀} : Set (QuadAlg R 2))
                _ ≤ 2 := Finset.card_le_two
            omega
          let η : QuadAlg R 2 →ₗ[ℂ] ℂ := β₂⁻¹ • bA.coord 1
          have hf2_ne : bE.coord 2 ≠ 0 := by
            intro h0; have := LinearMap.congr_fun h0 e₂
            have h1 : bE.coord 2 e₂ = 1 := by change bE.coord 2 (![e₀, e₁, e₂] 2) = 1; rw [← hbE_eq 2]; simp
            rw [h1] at this; exact one_ne_zero this
          refine hrank1_dual (bE.coord 2) η hf2_ne fun x y => ?_
          have hx : x = bE.repr x 0 • e₀ + bE.repr x 1 • e₁ + bE.repr x 2 • e₂ := by
            have h1 := (bE.sum_repr x).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
          have hy : y = bE.repr y 0 • e₀ + bE.repr y 1 • e₁ + bE.repr y 2 • e₂ := by
            have h1 := (bE.sum_repr y).symm; rw [Fin.sum_univ_three] at h1; simpa [hbE_eq, add_assoc] using h1
          have hη_w' : η w' = 0 := by
            have hw' : w' = bA 0 := by simp [bA]
            rw [hw']; simp [η]
          have hη_w : η w = β₂⁻¹ := by
            have hw : w = bA 1 := by simp [bA]
            rw [hw]; simp [η]
          have hη_20 : η (algMul11 R e₂ e₀) = 0 := by
            have h20 : algMul11 R e₂ e₀ = bA 2 := by simp [bA]
            rw [h20]; simp [η]
          conv_lhs => rw [hx, hy]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h01, h02, h11, h12,
            ← hα₀, ← hα₁, ← hβ₁, ← hβ₂, hβ1_0, zero_smul, map_zero, hη_w', hη_w, hη_20, smul_eq_mul,
            mul_zero, zero_mul, add_zero, zero_add]
          have : β₂ * β₂⁻¹ = 1 := mul_inv_cancel₀ hβ2_ne
          change _ = bE.repr x 2 * bE.repr y 2
          linear_combination (bE.repr x 2 * bE.repr y 2) * this
        · -- `α₁ ≠ 0` AND `β₁ ≠ 0` → `QuadAlg R 3 ≤ span {e₂ · (e₁ · e₀)}`, so `dim A_3 ≤ 1`!
          right
          let g : QuadAlg R 3 := algMulL2 R e₂ (algMul11 R e₁ e₀)
          have h00_rel : algMul11 R e₀ e₀ = (α₀ / α₁) • algMul11 R e₁ e₀ := by
            rw [← hα₀, ← hα₁, smul_smul, div_mul_cancel₀ _ hα1_0]
          have h22_rel : algMul11 R e₂ e₂ = (β₂ / β₁) • algMul11 R e₂ e₁ := by
            rw [← hβ₂, ← hβ₁, smul_smul, div_mul_cancel₀ _ hβ1_0]
          have htriple : ∀ i j k : Fin 3,
              algMulL2 R (![e₀, e₁, e₂] i) (algMul11 R (![e₀, e₁, e₂] j) (![e₀, e₁, e₂] k)) ∈
                Submodule.span ℂ {g} := by
            intro i j k
            have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
            have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
            have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
            rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
            -- 000: `e₀·(e₀·e₀) = (α₀/α₁)•((e₀·e₁)·e₀) = 0`
            · dsimp only [Matrix.cons_val_zero]
              rw [h00_rel, map_smul, algMul_assoc, h01, map_zero, smul_zero]
              exact Submodule.zero_mem _
            -- 001, 002, 010, 011, 012, 020, 021, 022:
            · simp [h01]
            · simp [h02]
            · rw [algMul_assoc]; simp [h01]
            · simp [h11]
            · simp [h12]
            · rw [algMul_assoc]; simp [h02]
            · rw [algMul_assoc]; simp [h02]
            · rw [algMul_assoc]; simp [h02]
            -- 100: `e₁·(e₀·e₀) = (α₀/α₁)•((e₁·e₁)·e₀) = 0`
            · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              rw [h00_rel, map_smul, algMul_assoc, h11, map_zero, smul_zero]
              exact Submodule.zero_mem _
            -- 101..122:
            · simp [h01]
            · simp [h02]
            · rw [algMul_assoc]; simp [h11]
            · simp [h11]
            · simp [h12]
            · rw [algMul_assoc]; simp [h12]
            · rw [algMul_assoc]; simp [h12]
            · rw [algMul_assoc]; simp [h12]
            -- 200: `e₂·(e₀·e₀) = (α₀/α₁)•g`
            · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              rw [h00_rel, map_smul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            -- 201, 202:
            · simp [h01]
            · simp [h02]
            -- 210: `g`!
            · exact Submodule.subset_span rfl
            -- 211, 212:
            · simp [h11]
            · simp [h12]
            -- 220: `(e₂·e₂)·e₀ = (β₂/β₁)•((e₂·e₁)·e₀) = (β₂/β₁)•g`
            · simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              rw [algMul_assoc, h22_rel, map_smul, ← algMul_assoc]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            -- 221: `(e₂·e₂)·e₁ = (β₂/β₁)•(e₂·(e₁·e₁)) = 0`
            · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              rw [algMul_assoc, h22_rel, map_smul, ← algMul_assoc, h11, map_zero, smul_zero]
              exact Submodule.zero_mem _
            -- 222: `(e₂·e₂)·e₂ = (β₂/β₁)•(e₂·(e₁·e₂)) = 0`
            · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              rw [algMul_assoc, h22_rel, map_smul, ← algMul_assoc, h12, map_zero, smul_zero]
              exact Submodule.zero_mem _
          -- Every `q ∈ QuadAlg R 3` lies in `span {g}`!
          have hA3_le : (⊤ : Submodule ℂ (QuadAlg R 3)) ≤ Submodule.span ℂ {g} := by
            intro q _
            obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) q
            have hΦ_exp : Φ = ∑ s : Fin 3 → Fin 3,
                Φ s • mulLQ (Pi.single (s 0) 1) (fun t =>
                  (Pi.single (s 1) (1 : ℂ) : Qudit 3) (t 0) * (Pi.single (s 2) (1 : ℂ) : Qudit 3) (t 1)) := by
              ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulLQ, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Finset.sum_eq_single t]
              · simp [Fin.tail]
              · intro s _ hs
                have hex : ∃ k : Fin 3, t k ≠ s k := by
                  by_contra hall; push Not at hall; exact hs (funext hall).symm
                rcases hex with ⟨k, hk⟩
                have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
                have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
                have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
                fin_cases k <;> simp only [h0, h1, h2] at hk <;> simp [Fin.tail, Pi.single_apply, hk, hk.symm]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hΦ_exp, map_sum]
            refine Submodule.sum_mem _ fun s _ => ?_
            rw [map_smul]; refine Submodule.smul_mem _ _ ?_
            change algMulL2 R (Pi.single (s 0) 1) (algMul11 R (Pi.single (s 1) 1) (Pi.single (s 2) 1)) ∈ _
            have hexp : ∀ a : Fin 3, (Pi.single a (1 : ℂ) : Qudit 3) =
                ∑ i : Fin 3, bE.repr (Pi.single a 1) i • ![e₀, e₁, e₂] i := fun a => by
              have h1 := (bE.sum_repr (Pi.single a 1)).symm
              simpa [hbE_eq] using h1
            have hL_add : ∀ x₁ x₂ u, algMulL2 R (x₁ + x₂) u = algMulL2 R x₁ u + algMulL2 R x₂ u := by
              intro x₁ x₂ u; obtain ⟨φu, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) u
              change (QuadIdeal R 3).mkQ (mulLQ (x₁ + x₂) φu) = (QuadIdeal R 3).mkQ (mulLQ x₁ φu) + (QuadIdeal R 3).mkQ (mulLQ x₂ φu)
              rw [← map_add]; congr 1; ext t; simp [mulLQ, add_mul]
            have hL_smul : ∀ (c : ℂ) x u, algMulL2 R (c • x) u = c • algMulL2 R x u := by
              intro c x u; obtain ⟨φu, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) u
              change (QuadIdeal R 3).mkQ (mulLQ (c • x) φu) = c • (QuadIdeal R 3).mkQ (mulLQ x φu)
              rw [← map_smul]; congr 1; ext t; simp [mulLQ]; ring
            let fL : Qudit 3 →ₗ[ℂ] QuadAlg R 2 →ₗ[ℂ] QuadAlg R 3 :=
              { toFun := fun x => algMulL2 R x
                map_add' := fun x₁ x₂ => by apply LinearMap.ext; intro u; exact hL_add x₁ x₂ u
                map_smul' := fun c x => by apply LinearMap.ext; intro u; exact hL_smul c x u }
            change fL (Pi.single (s 0) 1) (algMul11 R (Pi.single (s 1) 1) (Pi.single (s 2) 1)) ∈ _
            rw [hexp (s 0), hexp (s 1), hexp (s 2)]
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
            refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
            refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
            refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
            exact htriple k j i
          calc Module.finrank ℂ (QuadAlg R 3)
              = Module.finrank ℂ (⊤ : Submodule ℂ (QuadAlg R 3)) := (finrank_top _ _).symm
            _ ≤ Module.finrank ℂ (Submodule.span ℂ {g}) := Submodule.finrank_mono hA3_le
            _ ≤ 1 := (finrank_span_le_card _).trans (by simp)

/-- Helper: `finrank (GroundSpace1DOpenQ (revOp h) n) = finrank (GroundSpace1DOpenQ h n)`. -/
private lemma finrank_groundSpace1DOpenQ_revOp {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) =
      Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
    { toFun := fun ψ => ⟨fun s => ψ.val (fun k => s (Fin.rev k)), fun i hi => by
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]
        intro t; rw [mem_opKerQ_revOp_iff]
        let j : Fin n := ⟨n - 2 - i.val, by omega⟩
        have hj : j.val + 1 < n := by dsimp [j]; omega
        have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hsatj := ((applyTwoSiteQ_eq_zero_iff h hnej ψ.val).mp (ψ.2 j hj)) (fun k => t (Fin.rev k))
        have hslice : (fun p : Fin d × Fin d =>
            sliceQ (fun s => ψ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
            sliceQ ψ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) := by
          ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg ψ.val; funext k; simp only [setTwoQ]
          have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          by_cases h1 : k = j
          · subst h1
            have hr1 : Fin.rev j = ⟨i.val + 1, hi⟩ := hrev_i1.mpr rfl
            simp [hr1, hne.symm]
          · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
            by_cases h2 : k = ⟨j.val + 1, hj⟩
            · subst h2
              have hr0 : Fin.rev ⟨j.val + 1, hj⟩ = i := hrev_i.mpr rfl
              simp [hr0, h1]
            · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e)
              simp [hr0, hr1, h1, h2]
        rwa [hslice]⟩
      invFun := fun φ => ⟨fun s => φ.val (fun k => s (Fin.rev k)), fun i hi => by
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        rw [applyTwoSiteQ_eq_zero_iff h hne]
        intro t
        let j : Fin n := ⟨n - 2 - i.val, by omega⟩
        have hj : j.val + 1 < n := by dsimp [j]; omega
        have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        have hsatj := ((applyTwoSiteQ_eq_zero_iff (revOp h) hnej φ.val).mp (φ.2 j hj)) (fun k => t (Fin.rev k))
        rw [mem_opKerQ_revOp_iff] at hsatj
        have hslice : sliceQ (fun s => φ.val (fun k => s (Fin.rev k))) i ⟨i.val + 1, hi⟩ t =
            (fun p : Fin d × Fin d => sliceQ φ.val j ⟨j.val + 1, hj⟩ (fun k => t (Fin.rev k)) (p.2, p.1)) := by
          ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg φ.val; funext k; simp only [setTwoQ]
          have hrev_i : Fin.rev k = i ↔ k = ⟨j.val + 1, hj⟩ := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          have hrev_i1 : Fin.rev k = ⟨i.val + 1, hi⟩ ↔ k = j := by
            constructor <;> intro he <;> apply Fin.ext <;> have := congr_arg Fin.val he <;>
              simp only [Fin.val_rev, j] at this ⊢ <;> omega
          by_cases h1 : k = j
          · subst h1
            have hr1 : Fin.rev j = ⟨i.val + 1, hi⟩ := hrev_i1.mpr rfl
            simp [hr1, hne.symm]
          · have hr1 : Fin.rev k ≠ ⟨i.val + 1, hi⟩ := fun e => h1 (hrev_i1.mp e)
            by_cases h2 : k = ⟨j.val + 1, hj⟩
            · subst h2
              have hr0 : Fin.rev ⟨j.val + 1, hj⟩ = i := hrev_i.mpr rfl
              simp [hr0, h1]
            · have hr0 : Fin.rev k ≠ i := fun e => h2 (hrev_i.mp e)
              simp [hr0, hr1, h1, h2]
        rwa [hslice]⟩
      left_inv := fun ψ => Subtype.ext (by ext s; simp [Fin.rev_rev])
      right_inv := fun φ => Subtype.ext (by ext s; simp [Fin.rev_rev])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eG.finrank_eq.symm

set_option maxHeartbeats 400000 in
/-- Support-reduction helper for `qutrit_dimK_three_g3_ge_three_ff`:
    if the right-support intersection `KR = K ∩ (⊤ ⊗ (LK ⊓ RK))` has dimension `≤ 2`,
    then `h'` is 1D open frustration-free for every `L`. -/
private lemma qutrit_dimK_three_support_step (h' : TwoQuditOp 3)
    (hK' : Module.finrank ℂ (opKerQ h') = 3)
    (h3' : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3))
    (hKR_le2 : Module.finrank ℂ ↥(opKerQ h' ⊓ tensorSubspace ⊤
      (Submodule.span ℂ { u : Qudit 3 | ∃ M ∈ opKerQ h', ∃ b : Fin 3, u = fun a => M (a, b) } ⊓
       Submodule.span ℂ { w : Qudit 3 | ∃ M ∈ opKerQ h', ∃ a : Fin 3, w = fun b => M (a, b) })) ≤ 2) :
    ∀ L : ℕ, IsFF1DOpenQ h' L := by
  classical
  let LK := Submodule.span ℂ { u : Qudit 3 | ∃ M ∈ opKerQ h', ∃ b : Fin 3, u = fun a => M (a, b) }
  let RK := Submodule.span ℂ { w : Qudit 3 | ∃ M ∈ opKerQ h', ∃ a : Fin 3, w = fun b => M (a, b) }
  let S := LK ⊓ RK
  let KR := opKerQ h' ⊓ tensorSubspace ⊤ S
  change Module.finrank ℂ KR ≤ 2 at hKR_le2
  -- Every `Φ ∈ G_3(h')` has `(0, 1)`-slices in `KR`!
  have hG3_KR : ∀ (Φ : GroundSpace1DOpenQ h' 3) (c : Fin 3),
      (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) ∈ KR := by
    intro Φ c
    have h01 := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ.val).mp
      (Φ.2 0 (by decide))) (fun _ => c)
    have hM_mem : (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) ∈ opKerQ h' := by
      convert h01 using 1; ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg Φ.val
      funext k; fin_cases k <;> simp [setTwoQ]
    refine ⟨hM_mem, (mem_tensorSubspace_iff_slices ⊤ S _).mpr ⟨fun _ => trivial, fun a => ?_⟩⟩
    have h12 := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ.val).mp
      (Φ.2 1 (by decide))) (fun _ => a)
    have hN_mem : (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) ∈ opKerQ h' := by
      convert h12 using 1; ext ⟨b, c'⟩; simp only [sliceQ]; apply congr_arg Φ.val
      funext k; fin_cases k <;> simp [setTwoQ]
    exact ⟨Submodule.subset_span ⟨_, hN_mem, c, rfl⟩, Submodule.subset_span ⟨_, hM_mem, a, rfl⟩⟩
  have hG3_12 : ∀ (Φ : GroundSpace1DOpenQ h' 3) (a : Fin 3),
      (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) ∈ opKerQ h' := by
    intro Φ a
    have h12 := ((applyTwoSiteQ_eq_zero_iff h' (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ.val).mp
      (Φ.2 1 (by decide))) (fun _ => a)
    convert h12 using 1; ext ⟨b, c⟩; simp only [sliceQ]; apply congr_arg Φ.val
    funext k; fin_cases k <;> simp [setTwoQ]
  by_cases hKR0 : Module.finrank ℂ KR = 0
  · exfalso
    have hbot : KR = ⊥ := Submodule.finrank_eq_zero.mp hKR0
    have hG3_bot : GroundSpace1DOpenQ h' 3 = ⊥ := by
      rw [eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]; ext s
      have hmem := hG3_KR ⟨Φ, hΦ⟩ (s 2)
      rw [hbot, Submodule.mem_bot] at hmem
      have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
      rw [hs]; exact congr_fun hmem (s 0, s 1)
    rw [hG3_bot, finrank_bot] at h3'; omega
  · by_cases hKR1 : Module.finrank ℂ KR = 1
    · -- `dim KR = 1`: `KR = span {M₀}` → `Φ = M₀ ⊗ w_Φ` injects `G_3(h')` (dim ≥ 3) into `Qudit 3` (dim 3),
      -- hence surjective! Taking row `v := M₀(a₀, ·) ≠ 0` gives `v ⊗ w ∈ opKerQ h'` for ALL `w`, hence `v ⊗ v ∈ K`!
      let bKR := Module.finBasisOfFinrankEq ℂ KR hKR1
      let M₀ : TwoQudit 3 := (bKR 0).val
      have hM₀_ne : M₀ ≠ 0 := fun h0 => bKR.ne_zero 0 (Subtype.ext h0)
      have hexM : ∃ a₀ b₀ : Fin 3, M₀ (a₀, b₀) ≠ 0 := by
        by_contra hall; push Not at hall; apply hM₀_ne; ext ⟨a, b⟩; exact hall a b
      rcases hexM with ⟨a₀, b₀, hM₀_nz⟩
      let wMap : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] Qudit 3 :=
        { toFun := fun Φ c => bKR.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_KR Φ c⟩ 0
          map_add' := fun Φ₁ Φ₂ => by
            ext c
            have heq : (⟨fun p => (Φ₁ + Φ₂).val ![p.1, p.2, c], hG3_KR (Φ₁ + Φ₂) c⟩ : KR) =
                ⟨fun p => Φ₁.val ![p.1, p.2, c], hG3_KR Φ₁ c⟩ +
                ⟨fun p => Φ₂.val ![p.1, p.2, c], hG3_KR Φ₂ c⟩ := rfl
            rw [heq, map_add]; rfl
          map_smul' := fun α Φ => by
            ext c
            have heq : (⟨fun p => (α • Φ).val ![p.1, p.2, c], hG3_KR (α • Φ) c⟩ : KR) =
                α • ⟨fun p => Φ.val ![p.1, p.2, c], hG3_KR Φ c⟩ := rfl
            rw [heq, map_smul]; rfl }
      have hΦ_eq : ∀ (Φ : GroundSpace1DOpenQ h' 3) (a b c : Fin 3),
          Φ.val ![a, b, c] = M₀ (a, b) * wMap Φ c := by
        intro Φ c_a c_b c
        have h1 := (bKR.sum_repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_KR Φ c⟩).symm
        rw [Fin.sum_univ_one] at h1
        have h2 := congr_fun (congr_arg Subtype.val h1) (c_a, c_b)
        simpa [M₀, wMap, mul_comm] using h2
      have hw_inj : Function.Injective wMap := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]
        apply Subtype.ext; ext s
        have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
        rw [hs, hΦ_eq Φ (s 0) (s 1) (s 2), show wMap Φ (s 2) = 0 from congr_fun hΦ (s 2), mul_zero]; rfl
      have hw_surj : Function.Surjective wMap := by
        have hrn := LinearMap.finrank_range_add_finrank_ker wMap
        rw [LinearMap.ker_eq_bot.mpr hw_inj, finrank_bot, add_zero] at hrn
        have hge3 : 3 ≤ Module.finrank ℂ (LinearMap.range wMap) := by rw [hrn]; exact h3'
        have hle3 : Module.finrank ℂ (LinearMap.range wMap) ≤ 3 :=
          (Submodule.finrank_le _).trans (by simp [Qudit])
        have htot : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [htot]; omega))
      let v : Qudit 3 := fun b => M₀ (a₀, b)
      have hv_ne : v ≠ 0 := fun h0 => hM₀_nz (congr_fun h0 b₀)
      obtain ⟨Φv, hΦv⟩ := hw_surj v
      have hvv : tensorVecQ v v ∈ opKerQ h' := by
        have hmem := hG3_12 Φv a₀
        convert hmem using 1
        ext ⟨b, c⟩; rw [hΦ_eq Φv a₀ b c, hΦv]; rfl
      exact isFF1DOpenQ_of_tensorSelf_mem hv_ne hvv
    · -- `dim KR = 2`!
      have hKR2 : Module.finrank ℂ KR = 2 := by omega
      let hKR := opOfSubspace KR
      have hkerKR : opKerQ hKR = KR := opKerQ_opOfSubspace KR
      by_cases hG3_KR_ge2 : 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ hKR 3)
      · have hff := dimK_eq_two_g3_ge_two_ff hKR (by rw [hkerKR, hKR2]) hG3_KR_ge2
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [hkerKR]; exact inf_le_left) (hff L)
      · -- `dim G_3(hKR) ≤ 1`: pick `B ∈ opKerQ h' \ KR`, functional `γ` vanishing on `S` with `u := B · γ ≠ 0`,
        -- get `KR = U ⊗ u` (`dim U = 2`); if `u ∈ U` then `u ⊗ u ∈ K`; if `u ∉ U` then `dim K ≥ 4 > 3`, contradiction!
        have hG3_KR_le1 : Module.finrank ℂ (GroundSpace1DOpenQ hKR 3) ≤ 1 := by omega
        have hexB : ∃ B ∈ opKerQ h', B ∉ KR := by
          by_contra hall; push Not at hall
          have hle : opKerQ h' ≤ KR := fun M hM => hall M hM
          have := Submodule.finrank_mono hle; omega
        rcases hexB with ⟨B, hB_K, hB_nKR⟩
        have hB_nTS : B ∉ tensorSubspace ⊤ S := fun hts => hB_nKR ⟨hB_K, hts⟩
        have hex_a0 : ∃ a₀ : Fin 3, (fun b => B (a₀, b)) ∉ S := by
          by_contra hall; push Not at hall
          exact hB_nTS ((mem_tensorSubspace_iff_slices ⊤ S B).mpr ⟨fun _ => trivial, hall⟩)
        rcases hex_a0 with ⟨a₀, ha₀⟩
        obtain ⟨γ, hγ_S, hγ_Ba0⟩ := exists_functional_vanishing_on S ha₀
        let u : Qudit 3 := fun b => γ (fun c => B (b, c))
        have hu_a0 : u a₀ ≠ 0 := hγ_Ba0
        have hu_ne : u ≠ 0 := fun h0 => hu_a0 (congr_fun h0 a₀)
        -- Every `M ∈ opKerQ h'` decomposes uniquely as `M = M₀ + c • B` (`M₀ ∈ KR`) with `c = γ(M(a₀, ·)) / u a₀`!
        have hK_decomp : ∀ M ∈ opKerQ h', M - (γ (fun c => M (a₀, c)) / u a₀) • B ∈ KR := by
          have htop : KR ⊔ Submodule.span ℂ {B} = opKerQ h' := by
            have hle : KR ⊔ Submodule.span ℂ {B} ≤ opKerQ h' :=
              sup_le inf_le_left (Submodule.span_le.mpr (by rintro _ rfl; exact hB_K))
            have hlt : Module.finrank ℂ KR < Module.finrank ℂ (KR ⊔ Submodule.span ℂ {B} : Submodule ℂ (TwoQudit 3)) :=
              Submodule.finrank_lt_finrank_of_lt
                (lt_of_le_of_ne le_sup_left (fun heq => hB_nKR (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))))
            exact Submodule.eq_of_le_of_finrank_le hle (by omega)
          intro M hM
          rw [← htop] at hM
          rcases Submodule.mem_sup.mp hM with ⟨M₀, hM₀, y, hy, rfl⟩
          rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
          have hγM0 : γ (fun b => M₀ (a₀, b)) = 0 :=
            hγ_S _ (((mem_tensorSubspace_iff_slices ⊤ S M₀).mp hM₀.2).2 a₀)
          have hγsum : γ (fun b => (M₀ + c • B) (a₀, b)) = c * u a₀ := by
            have hfun : (fun b => (M₀ + c • B) (a₀, b)) = (fun b => M₀ (a₀, b)) + c • (fun b => B (a₀, b)) := rfl
            rw [hfun, map_add, map_smul, hγM0, zero_add, smul_eq_mul]
          rw [hγsum, mul_div_cancel_right₀ _ hu_a0]
          simpa using hM₀
        -- Linear map `π : G_3(h') →ₗ Qudit 3` sending `Φ ↦ (a ↦ γ(Φ(a, a₀, ·)) / u a₀)`.
        let π : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] Qudit 3 :=
          { toFun := fun Φ a => γ (fun c => Φ.val ![a, a₀, c]) / u a₀
            map_add' := fun Φ₁ Φ₂ => by
              ext a
              have hfun : (fun c => (Φ₁ + Φ₂).val ![a, a₀, c]) =
                  (fun c => Φ₁.val ![a, a₀, c]) + (fun c => Φ₂.val ![a, a₀, c]) := rfl
              rw [hfun, map_add, add_div]; rfl
            map_smul' := fun α Φ => by
              ext a
              have hfun : (fun c => (α • Φ).val ![a, a₀, c]) = α • (fun c => Φ.val ![a, a₀, c]) := rfl
              rw [hfun, map_smul, smul_eq_mul, mul_div_assoc]; rfl }
        -- Key identity: for every `Φ ∈ G_3(h')`, `tensorVecQ (π Φ) u ∈ KR`!
        have hπ_KR : ∀ Φ : GroundSpace1DOpenQ h' 3, tensorVecQ (π Φ) u ∈ KR := by
          intro Φ
          have heq : tensorVecQ (π Φ) u =
              ∑ c : Fin 3, γ (Pi.single c 1) • (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) := by
            ext ⟨a, b⟩
            have hN0 := hK_decomp _ (hG3_12 Φ a)
            have hγN0 : γ (fun c => ((fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) -
                (π Φ a) • B) (b, c)) = 0 :=
              hγ_S _ (((mem_tensorSubspace_iff_slices ⊤ S _).mp hN0.2).2 b)
            have hsub : (fun c => ((fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) - (π Φ a) • B) (b, c)) =
                (fun c => Φ.val ![a, b, c]) - (π Φ a) • (fun c => B (b, c)) := rfl
            rw [hsub, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hγN0
            simp only [tensorVecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← linearMap_apply_eq_sum γ (fun c => Φ.val ![a, b, c]), hγN0]
          rw [heq]
          exact Submodule.sum_mem _ fun c _ => KR.smul_mem _ (hG3_KR Φ c)
        -- `ker π` injects into `GroundSpace1DOpenQ hKR 3` (dim ≤ 1), so `2 ≤ dim (range π)`!
        have hkerπ_le1 : Module.finrank ℂ (LinearMap.ker π) ≤ 1 := by
          let inj : LinearMap.ker π →ₗ[ℂ] GroundSpace1DOpenQ hKR 3 :=
            { toFun := fun Φ => ⟨Φ.val.val, fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff hKR hne]; intro t; rw [hkerKR]
                fin_cases i
                · have h := hG3_KR Φ.val (t 2)
                  convert h using 1; ext ⟨a, b⟩; simp only [sliceQ]; apply congr_arg Φ.val.val
                  funext k; fin_cases k <;> simp [setTwoQ]
                · have hN0 := hK_decomp _ (hG3_12 Φ.val (t 0))
                  have hπ0 : γ (fun c => Φ.val.val ![t 0, a₀, c]) / u a₀ = 0 := congr_fun Φ.2 (t 0)
                  rw [hπ0, zero_smul, sub_zero] at hN0
                  convert hN0 using 1; ext ⟨b, c⟩; simp only [sliceQ]; apply congr_arg Φ.val.val
                  funext k; fin_cases k <;> simp [setTwoQ]
                · simp at hi⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hinj : Function.Injective inj := by
            intro a b e; apply Subtype.ext; apply Subtype.ext
            exact congr_arg (fun x : GroundSpace1DOpenQ hKR 3 => x.val) e
          exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hG3_KR_le1
        have hrangeπ_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range π) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker π
          omega
        let bRπ := Module.finBasis ℂ (LinearMap.range π)
        let x₁ : Qudit 3 := (bRπ ⟨0, by omega⟩).val
        let x₂ : Qudit 3 := (bRπ ⟨1, by omega⟩).val
        obtain ⟨Φ₁, hΦ₁⟩ := (bRπ ⟨0, by omega⟩).2
        obtain ⟨Φ₂, hΦ₂⟩ := (bRπ ⟨1, by omega⟩).2
        have hx₁u : tensorVecQ x₁ u ∈ KR := by rw [show x₁ = π Φ₁ from hΦ₁.symm]; exact hπ_KR Φ₁
        have hx₂u : tensorVecQ x₂ u ∈ KR := by rw [show x₂ = π Φ₂ from hΦ₂.symm]; exact hπ_KR Φ₂
        have hx_li : LinearIndependent ℂ ![x₁, x₂] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
          have hsum : ∑ i : Fin (Module.finrank ℂ (LinearMap.range π)),
              (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bRπ i = 0 := by
            let i0 : Fin (Module.finrank ℂ (LinearMap.range π)) := ⟨0, by omega⟩
            let i1 : Fin (Module.finrank ℂ (LinearMap.range π)) := ⟨1, by omega⟩
            have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
            have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
                (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bRπ i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
              have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              simp [h1, h2]
            rw [hrest, add_zero]; apply Subtype.ext; simpa [i0, i1, x₁, x₂] using hg
          have hz := Fintype.linearIndependent_iff.mp bRπ.linearIndependent _ hsum
          intro j; fin_cases j
          · simpa using hz ⟨0, by omega⟩
          · simpa using hz ⟨1, by omega⟩
        let U : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![x₁, x₂])
        by_cases huU : u ∈ U
        · -- `u ∈ U` → `u ⊗ u ∈ KR ≤ opKerQ h'` → FF for ALL `L`!
          have huu : tensorVecQ u u ∈ opKerQ h' := by
            have hsub : ∀ x ∈ U, tensorVecQ x u ∈ KR := by
              intro x hx
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
              · rintro _ ⟨k, rfl⟩
                have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
                rcases hk with rfl | rfl
                · exact hx₁u
                · exact hx₂u
              · have : tensorVecQ (0 : Qudit 3) u = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
                rw [this]; exact KR.zero_mem
              · intro y₁ y₂ _ _ hy₁ hy₂
                have : tensorVecQ (y₁ + y₂) u = tensorVecQ y₁ u + tensorVecQ y₂ u := by
                  ext ⟨a, b⟩; simp [tensorVecQ, add_mul]
                rw [this]; exact KR.add_mem hy₁ hy₂
              · intro c y _ hy
                have : tensorVecQ (c • y) u = c • tensorVecQ y u := by
                  ext ⟨a, b⟩; simp [tensorVecQ]; ring
                rw [this]; exact KR.smul_mem c hy
            exact (hsub u huU).1
          exact isFF1DOpenQ_of_tensorSelf_mem hu_ne huu
        · -- `u ∉ U` → `{x₁, x₂, u}` is a basis of `Qudit 3` and `dim K ≥ 4 > 3`, contradiction!
          exfalso
          have hxu_li : LinearIndependent ℂ ![tensorVecQ x₁ u, tensorVecQ x₂ u] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hx0 : g 0 • x₁ + g 1 • x₂ = 0 := by
              ext a; have ha := congr_fun hg (a, a₀)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, tensorVecQ,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha ⊢
              exact mul_right_cancel₀ hu_a0 (by linear_combination ha)
            exact Fintype.linearIndependent_iff.mp hx_li g (by rw [Fin.sum_univ_two]; exact hx0)
          have hKR_eq : KR = Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u]) := by
            have hle : Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u]) ≤ KR := by
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
              have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
              rcases hk with rfl | rfl; exact hx₁u; exact hx₂u
            have hdim_sp : Module.finrank ℂ (Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u])) = 2 := by
              rw [finrank_span_eq_card hxu_li, Fintype.card_fin]
            exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
          have h3li : LinearIndependent ℂ ![x₁, x₂, u] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
            have hg2 : g 2 = 0 := by
              by_contra h2; apply huU
              have heq : u = (-(g 0 / g 2)) • x₁ + (-(g 1 / g 2)) • x₂ := by
                ext i; have hi := congr_fun hg i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
                apply mul_left_cancel₀ h2
                rw [mul_add, neg_mul, neg_mul, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
                  mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
                linear_combination hi
              rw [heq]; exact U.add_mem (U.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
                (U.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
            rw [hg2, zero_smul, add_zero] at hg
            have h01 := Fintype.linearIndependent_iff.mp hx_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hg)
            intro i; fin_cases i
            · exact h01 0
            · exact h01 1
            · exact hg2
          obtain ⟨f₁, f₂, fu, hf11, hf12, hf1u, hf21, hf22, hf2u, hfu1, hfu2, hfuu⟩ := exists_dual_triple h3li
          let Wu : Submodule ℂ (Qudit 3) :=
            { carrier := { w | tensorVecQ u w ∈ opKerQ h' }
              add_mem' := fun {w₁ w₂} h₁ h₂ => by
                change tensorVecQ u (w₁ + w₂) ∈ opKerQ h'
                have : tensorVecQ u (w₁ + w₂) = tensorVecQ u w₁ + tensorVecQ u w₂ := by
                  ext ⟨a, b⟩; simp [tensorVecQ, mul_add]
                rw [this]; exact (opKerQ h').add_mem h₁ h₂
              zero_mem' := by
                change tensorVecQ u (0 : Qudit 3) ∈ opKerQ h'
                have : tensorVecQ u (0 : Qudit 3) = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
                rw [this]; exact (opKerQ h').zero_mem
              smul_mem' := fun c {w} hw => by
                change tensorVecQ u (c • w) ∈ opKerQ h'
                have : tensorVecQ u (c • w) = c • tensorVecQ u w := by
                  ext ⟨a, b⟩; simp [tensorVecQ]; ring
                rw [this]; exact (opKerQ h').smul_mem c hw }
          -- Every `Φ ∈ G_3(h')` has `Φ(a,b,c) = x₁ a * u b * w₁ c + x₂ a * u b * w₂ c` with `w₁, w₂ ∈ Wu`!
          have hΦ_Wu : ∀ Φ : GroundSpace1DOpenQ h' 3,
              let w₁ : Qudit 3 := fun c => f₁ (fun a => Φ.val ![a, a₀, c]) / u a₀
              let w₂ : Qudit 3 := fun c => f₂ (fun a => Φ.val ![a, a₀, c]) / u a₀
              w₁ ∈ Wu ∧ w₂ ∈ Wu ∧ ∀ a b c : Fin 3, Φ.val ![a, b, c] = x₁ a * u b * w₁ c + x₂ a * u b * w₂ c := by
            intro Φ
            let bSp := Module.Basis.span hxu_li
            have hG3_sp : ∀ c : Fin 3, (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) ∈
                Submodule.span ℂ (Set.range ![tensorVecQ x₁ u, tensorVecQ x₂ u]) := fun c => by
              rw [← hKR_eq]; exact hG3_KR Φ c
            have hform : ∀ c : Fin 3,
                let α := bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0
                let β := bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1
                ∀ a b : Fin 3, Φ.val ![a, b, c] = x₁ a * u b * α + x₂ a * u b * β := by
              intro c
              have h1 := (bSp.sum_repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩).symm
              rw [Fin.sum_univ_two] at h1
              have hb0 : (bSp 0).val = tensorVecQ x₁ u := by dsimp [bSp]; rw [Module.Basis.span_apply]; rfl
              have hb1 : (bSp 1).val = tensorVecQ x₂ u := by dsimp [bSp]; rw [Module.Basis.span_apply]; rfl
              dsimp only
              intro a b
              have h2 := congr_fun (congr_arg Subtype.val h1) (a, b)
              simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, hb0, hb1, tensorVecQ] at h2
              linear_combination h2
            have hw1_eq : ∀ c : Fin 3, f₁ (fun a => Φ.val ![a, a₀, c]) / u a₀ =
                bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0 := by
              intro c
              have hfun : (fun a => Φ.val ![a, a₀, c]) =
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0) • x₁ +
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1) • x₂ := by
                ext a; rw [hform c a a₀]; simp; ring
              rw [hfun, map_add, map_smul, map_smul, hf11, hf12]; simp [mul_div_cancel_left₀ _ hu_a0]
            have hw2_eq : ∀ c : Fin 3, f₂ (fun a => Φ.val ![a, a₀, c]) / u a₀ =
                bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1 := by
              intro c
              have hfun : (fun a => Φ.val ![a, a₀, c]) =
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 0) • x₁ +
                  (u a₀ * bSp.repr ⟨fun p => Φ.val ![p.1, p.2, c], hG3_sp c⟩ 1) • x₂ := by
                ext a; rw [hform c a a₀]; simp; ring
              rw [hfun, map_add, map_smul, map_smul, hf21, hf22]; simp [mul_div_cancel_left₀ _ hu_a0]
            have hΦ_exp : ∀ a b c : Fin 3,
                Φ.val ![a, b, c] = x₁ a * u b * (f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀) +
                  x₂ a * u b * (f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀) := fun a b c => by
              rw [hw1_eq c, hw2_eq c]; exact hform c a b
            refine ⟨?_, ?_, hΦ_exp⟩
            · change tensorVecQ u (fun c => f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀) ∈ opKerQ h'
              have heq : tensorVecQ u (fun c => f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀) =
                  ∑ a : Fin 3, f₁ (Pi.single a 1) • (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) := by
                ext ⟨b, c⟩
                simp only [tensorVecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← linearMap_apply_eq_sum f₁ (fun a => Φ.val ![a, b, c])]
                have hfun : (fun a => Φ.val ![a, b, c]) =
                    (u b * (f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₁ +
                    (u b * (f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₂ := by
                  ext a; rw [hΦ_exp a b c]; simp; ring
                rw [hfun, map_add, map_smul, map_smul, hf11, hf12]; simp
              rw [heq]; exact Submodule.sum_mem _ fun a _ => (opKerQ h').smul_mem _ (hG3_12 Φ a)
            · change tensorVecQ u (fun c => f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀) ∈ opKerQ h'
              have heq : tensorVecQ u (fun c => f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀) =
                  ∑ a : Fin 3, f₂ (Pi.single a 1) • (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) := by
                ext ⟨b, c⟩
                simp only [tensorVecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← linearMap_apply_eq_sum f₂ (fun a => Φ.val ![a, b, c])]
                have hfun : (fun a => Φ.val ![a, b, c]) =
                    (u b * (f₁ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₁ +
                    (u b * (f₂ (fun a' => Φ.val ![a', a₀, c]) / u a₀)) • x₂ := by
                  ext a; rw [hΦ_exp a b c]; simp; ring
                rw [hfun, map_add, map_smul, map_smul, hf21, hf22]; simp
              rw [heq]; exact Submodule.sum_mem _ fun a _ => (opKerQ h').smul_mem _ (hG3_12 Φ a)
          -- Inject `G_3(h')` into `Wu × Wu` → `2 * dim Wu ≥ 3` → `dim Wu ≥ 2`!
          let pairMap : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] Wu × Wu :=
            { toFun := fun Φ =>
                (⟨fun c => f₁ (fun a => Φ.val ![a, a₀, c]) / u a₀, (hΦ_Wu Φ).1⟩,
                 ⟨fun c => f₂ (fun a => Φ.val ![a, a₀, c]) / u a₀, (hΦ_Wu Φ).2.1⟩)
              map_add' := fun Φ₁ Φ₂ => by
                apply Prod.ext <;> apply Subtype.ext <;> ext c <;>
                  · have hfun : (fun a => (Φ₁ + Φ₂).val ![a, a₀, c]) =
                        (fun a => Φ₁.val ![a, a₀, c]) + (fun a => Φ₂.val ![a, a₀, c]) := rfl
                    change _ / u a₀ = _ / u a₀ + _ / u a₀
                    rw [hfun, map_add, add_div]
              map_smul' := fun α Φ => by
                apply Prod.ext <;> apply Subtype.ext <;> ext c <;>
                  · have hfun : (fun a => (α • Φ).val ![a, a₀, c]) = α • (fun a => Φ.val ![a, a₀, c]) := rfl
                    change _ / u a₀ = α * (_ / u a₀)
                    rw [hfun, map_smul, smul_eq_mul, mul_div_assoc] }
          have hpair_inj : Function.Injective pairMap := by
            rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro Φ hΦ; rw [Submodule.mem_bot]
            apply Subtype.ext; ext s
            have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
            rw [hs, (hΦ_Wu Φ).2.2 (s 0) (s 1) (s 2)]
            have h1 : f₁ (fun a => Φ.val ![a, a₀, s 2]) / u a₀ = 0 :=
              congr_fun (congr_arg (fun p : Wu × Wu => p.1.val) hΦ) (s 2)
            have h2 : f₂ (fun a => Φ.val ![a, a₀, s 2]) / u a₀ = 0 :=
              congr_fun (congr_arg (fun p : Wu × Wu => p.2.val) hΦ) (s 2)
            dsimp only; rw [h1, h2]; simp
          have hWu_ge2 : 2 ≤ Module.finrank ℂ Wu := by
            have hle := LinearMap.finrank_le_finrank_of_injective hpair_inj
            rw [Module.finrank_prod] at hle; omega
          -- Pick 2 linearly independent `y₁, y₂ ∈ Wu`; then `{x₁⊗u, x₂⊗u, u⊗y₁, u⊗y₂}` are 4 indep vectors in `opKerQ h'`!
          let bW := Module.finBasis ℂ Wu
          let y₁ : Qudit 3 := (bW ⟨0, by omega⟩).val
          let y₂ : Qudit 3 := (bW ⟨1, by omega⟩).val
          have hy_li : LinearIndependent ℂ ![y₁, y₂] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hsum : ∑ i : Fin (Module.finrank ℂ Wu),
                (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bW i = 0 := by
              let i0 : Fin (Module.finrank ℂ Wu) := ⟨0, by omega⟩
              let i1 : Fin (Module.finrank ℂ Wu) := ⟨1, by omega⟩
              have hne01 : i0 ≠ i1 := by intro e; have := congr_arg Fin.val e; simp [i0, i1] at this
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
              have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
                  (if i.val = 0 then g 0 else if i.val = 1 then g 1 else 0) • bW i = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have h1 : i.val ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext e)
                have h2 : i.val ≠ 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                simp [h1, h2]
              rw [hrest, add_zero]; apply Subtype.ext; simpa [i0, i1, y₁, y₂] using hg
            have hz := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsum
            intro j; fin_cases j
            · simpa using hz ⟨0, by omega⟩
            · simpa using hz ⟨1, by omega⟩
          have h4li : LinearIndependent ℂ
              ![(⟨tensorVecQ x₁ u, hx₁u.1⟩ : opKerQ h'), ⟨tensorVecQ x₂ u, hx₂u.1⟩,
                ⟨tensorVecQ u y₁, (bW ⟨0, by omega⟩).2⟩, ⟨tensorVecQ u y₂, (bW ⟨1, by omega⟩).2⟩] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
            have hval := congr_arg Subtype.val hg
            -- Contract on site 0 with `fu` to kill `x₁, x₂` and get `g 2 • y₁ + g 3 • y₂ = 0`!
            have hy0 : g 2 • y₁ + g 3 • y₂ = 0 := by
              ext b
              have hfun : (fun a => (g 0 • tensorVecQ x₁ u + g 1 • tensorVecQ x₂ u +
                  g 2 • tensorVecQ u y₁ + g 3 • tensorVecQ u y₂) (a, b)) = 0 := by
                ext a; simpa using congr_fun hval (a, b)
              have hsum : (fun a => (g 0 • tensorVecQ x₁ u + g 1 • tensorVecQ x₂ u +
                  g 2 • tensorVecQ u y₁ + g 3 • tensorVecQ u y₂) (a, b)) =
                  (g 0 * u b) • x₁ + (g 1 * u b) • x₂ + (g 2 * y₁ b + g 3 * y₂ b) • u := by
                ext a; simp [tensorVecQ]; ring
              have hfu0 := congr_arg fu (hsum.symm.trans hfun)
              simp only [map_add, map_smul, map_zero, hfu1, hfu2, hfuu, smul_eq_mul,
                mul_zero, zero_add, mul_one] at hfu0
              exact hfu0
            have h23 := Fintype.linearIndependent_iff.mp hy_li ![g 2, g 3] (by rw [Fin.sum_univ_two]; exact hy0)
            have hg2 : g 2 = 0 := h23 0
            have hg3 : g 3 = 0 := h23 1
            have h01_eq : g 0 • tensorVecQ x₁ u + g 1 • tensorVecQ x₂ u = 0 := by
              simpa [hg2, hg3] using hval
            have h01 := Fintype.linearIndependent_iff.mp hxu_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact h01_eq)
            intro i; fin_cases i
            · exact h01 0
            · exact h01 1
            · exact hg2
            · exact hg3
          have h4le := h4li.fintype_card_le_finrank
          rw [Fintype.card_fin, hK'] at h4le; omega

/-- **Qutrit `dim K = 3, dim G_3 ≥ 3` Plateau Theorem**:
    For any two-qutrit operator `h` with `dim (opKerQ h) = 3` and `3 ≤ dim (GroundSpace1DOpenQ h 3)`,
    `h` is 1D open frustration-free for EVERY chain length `L`! -/
theorem qutrit_dimK_three_g3_ge_three_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 3)
    (hdim3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- Apply support reduction on `h` and on `revOp h`!
  let LK := Submodule.span ℂ { u : Qudit 3 | ∃ M ∈ opKerQ h, ∃ b : Fin 3, u = fun a => M (a, b) }
  let RK := Submodule.span ℂ { w : Qudit 3 | ∃ M ∈ opKerQ h, ∃ a : Fin 3, w = fun b => M (a, b) }
  let S := LK ⊓ RK
  let KR := opKerQ h ⊓ tensorSubspace ⊤ S
  let KL := opKerQ h ⊓ tensorSubspace S ⊤
  by_cases hKR_le2 : Module.finrank ℂ KR ≤ 2
  · exact qutrit_dimK_three_support_step h hdimK hdim3 hKR_le2
  · by_cases hKL_le2 : Module.finrank ℂ KL ≤ 2
    · -- Pass to `revOp h`!
      have hrev_dimK : Module.finrank ℂ (opKerQ (revOp h)) = 3 := by
        rw [← finrank_groundSpace1DOpenQ_two_eq_opKerQ, finrank_groundSpace1DOpenQ_revOp,
          finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]
      have hrev_dim3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) 3) := by
        rw [finrank_groundSpace1DOpenQ_revOp]; exact hdim3
      have hrev_KR_le2 : Module.finrank ℂ ↥(opKerQ (revOp h) ⊓ tensorSubspace ⊤
          (Submodule.span ℂ { u : Qudit 3 | ∃ M ∈ opKerQ (revOp h), ∃ b : Fin 3, u = fun a => M (a, b) } ⊓
           Submodule.span ℂ { w : Qudit 3 | ∃ M ∈ opKerQ (revOp h), ∃ a : Fin 3, w = fun b => M (a, b) })) ≤ 2 := by
        let swapMap : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
          { toFun := fun M p => M (p.2, p.1)
            invFun := fun M p => M (p.2, p.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hSrev :
            (Submodule.span ℂ { u : Qudit 3 | ∃ M ∈ opKerQ (revOp h), ∃ b : Fin 3, u = fun a => M (a, b) } ⊓
             Submodule.span ℂ { w : Qudit 3 | ∃ M ∈ opKerQ (revOp h), ∃ a : Fin 3, w = fun b => M (a, b) }) = S := by
          have hL : Submodule.span ℂ { u : Qudit 3 | ∃ M ∈ opKerQ (revOp h), ∃ b : Fin 3, u = fun a => M (a, b) } = RK := by
            congr 1; ext u; constructor
            · rintro ⟨M, hM, b, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h M).mp hM, b, rfl⟩
            · rintro ⟨M, hM, a, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h _).mpr hM, a, rfl⟩
          have hR : Submodule.span ℂ { w : Qudit 3 | ∃ M ∈ opKerQ (revOp h), ∃ a : Fin 3, w = fun b => M (a, b) } = LK := by
            congr 1; ext w; constructor
            · rintro ⟨M, hM, a, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h M).mp hM, a, rfl⟩
            · rintro ⟨M, hM, b, rfl⟩; exact ⟨swapMap M, (mem_opKerQ_revOp_iff h _).mpr hM, b, rfl⟩
          rw [hL, hR, inf_comm]
        rw [hSrev]
        have hmap : (opKerQ (revOp h) ⊓ tensorSubspace ⊤ S).map swapMap.toLinearMap = KL := by
          ext M; constructor
          · rintro ⟨N, ⟨hN1, hN2⟩, rfl⟩
            refine ⟨(mem_opKerQ_revOp_iff h N).mp hN1, (mem_tensorSubspace_iff_slices S ⊤ _).mpr
              ⟨fun b => ((mem_tensorSubspace_iff_slices ⊤ S N).mp hN2).2 b, fun _ => trivial⟩⟩
          · rintro ⟨hM1, hM2⟩
            refine ⟨swapMap M, ⟨(mem_opKerQ_revOp_iff h _).mpr hM1, (mem_tensorSubspace_iff_slices ⊤ S _).mpr
              ⟨fun _ => trivial, fun a => ((mem_tensorSubspace_iff_slices S ⊤ M).mp hM2).1 a⟩⟩, rfl⟩
        have hfeq : Module.finrank ℂ ↥(opKerQ (revOp h) ⊓ tensorSubspace ⊤ S) = Module.finrank ℂ KL := by
          rw [← hmap]
          exact (Submodule.equivMapOfInjective swapMap.toLinearMap swapMap.injective _).finrank_eq
        rw [hfeq]; exact hKL_le2
      have hff := qutrit_dimK_three_support_step (revOp h) hrev_dimK hrev_dim3 hrev_KR_le2
      intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hff L)
    · -- Both `dim KR = 3` and `dim KL = 3`, so `opKerQ h ≤ tensorSubspace S S`!
      have hKR_eq : KR = opKerQ h := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have hKL_eq : KL = opKerQ h := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have hK_SS : opKerQ h ≤ tensorSubspace S S := by
        intro M hM
        have h1 : M ∈ tensorSubspace ⊤ S := (hKR_eq ▸ hM).2
        have h2 : M ∈ tensorSubspace S ⊤ := (hKL_eq ▸ hM).2
        exact (mem_tensorSubspace_iff_slices S S M).mpr
          ⟨((mem_tensorSubspace_iff_slices S ⊤ M).mp h2).1,
           ((mem_tensorSubspace_iff_slices ⊤ S M).mp h1).2⟩
      by_cases hS3 : Module.finrank ℂ S < 3
      · -- `dim S ≤ 2`: restrict to `S`!
        by_cases hS2 : Module.finrank ℂ S = 2
        · obtain ⟨hS, hker_dim, _, hlift, _, _⟩ := restrict_to_subspace h S hS2 hK_SS
          have hrkS : Module.finrank ℂ (rowSpaceQ hS) = 1 := by
            have h1 := finrank_opKerQ_add_rowSpaceQ hS; omega
          have hffS := golod_shafarevich_1d_open_ff (by decide) hS (by omega)
          intro L; exact hlift L (hffS L)
        · exfalso
          obtain ⟨hS, hker_dim, _, _, _, _⟩ := restrict_to_subspace h S rfl hK_SS
          have h1 := finrank_opKerQ_add_rowSpaceQ hS
          rw [hker_dim, hdimK] at h1
          have : Module.finrank ℂ S ≤ 1 := by omega
          nlinarith
      · -- `dim S = 3`, so `LK = RK = ⊤`!
        have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
          push Not at hS3
          have hle : Module.finrank ℂ S ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
          have htot : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
          rw [htot]; omega)
        have hLK_top : LK = ⊤ := top_unique (hS_top ▸ inf_le_left)
        have hRK_top : RK = ⊤ := top_unique (hS_top ▸ inf_le_right)
        -- Pass to `QuadAlg R 2` (dim 3) and left/right multiplication matrices `ML, MR : Qudit 3 →ₗ M₃(ℂ)`!
        let R := rowSpaceQ h
        have hdimA2 : Module.finrank ℂ (QuadAlg R 2) = 3 := by
          rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
          exact hdimK
        have hdimA3 : 3 ≤ Module.finrank ℂ (QuadAlg R 3) := by
          rwa [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
        let bA2 : Module.Basis (Fin 3) ℂ (QuadAlg R 2) := Module.finBasisOfFinrankEq ℂ (QuadAlg R 2) hdimA2
        let ML : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
          { toFun := fun z => Matrix.of fun i j => bA2.repr (algMul11 R z (Pi.single j 1)) i
            map_add' := fun z₁ z₂ => by ext i j; simp [map_add]
            map_smul' := fun c z => by ext i j; simp [map_smul] }
        let MR : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
          { toFun := fun z => Matrix.of fun i j => bA2.repr (algMul11 R (Pi.single j 1) z) i
            map_add' := fun z₁ z₂ => by ext i j; simp [map_add]
            map_smul' := fun c z => by ext i j; simp [map_smul] }
        have hML_spec : ∀ z y : Qudit 3, ML z *ᵥ y = fun i => bA2.repr (algMul11 R z y) i := by
          intro z y; ext i
          have hy : y = ∑ j : Fin 3, y j • Pi.single j (1 : ℂ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
          change (ML z *ᵥ y) i = bA2.coord i (algMul11 R z y)
          conv_rhs => rw [hy, map_sum, map_sum]
          simp only [Matrix.mulVec, dotProduct, ML, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
            map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
        have hMR_spec : ∀ z x : Qudit 3, MR z *ᵥ x = fun i => bA2.repr (algMul11 R x z) i := by
          intro z x; ext i
          have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℂ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
          change (MR z *ᵥ x) i = bA2.coord i (algMul11 R x z)
          conv_rhs => rw [hx, map_sum, LinearMap.sum_apply, map_sum]
          simp only [Matrix.mulVec, dotProduct, MR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
            map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
        -- Case I: if `∃ z, (ML z).det ≠ 0` or `∃ z, (MR z).det ≠ 0` → `twisted_assoc_plateau`!
        by_cases hML_reg : ∃ z : Qudit 3, (ML z).det ≠ 0
        · rcases hML_reg with ⟨z, hz⟩
          have hbij : Function.Bijective (algMul11 R z) := by
            have hunit : IsUnit (ML z).det := isUnit_iff_ne_zero.mpr hz
            have hinj : Function.Injective (algMul11 R z) := by
              intro y₁ y₂ heq
              have h1 : ML z *ᵥ y₁ = ML z *ᵥ y₂ := by rw [hML_spec, hML_spec, heq]
              have h2 := congr_arg ((ML z)⁻¹ *ᵥ ·) h1
              rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
                Matrix.one_mulVec, Matrix.one_mulVec] at h2
            refine ⟨hinj, ?_⟩
            have hrn := LinearMap.finrank_range_add_finrank_ker (algMul11 R z)
            rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
            have htot : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
            exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrn, htot, hdimA2]))
          exact twisted_assoc_plateau (by decide) h z hbij hdimA3
        · by_cases hMR_reg : ∃ z : Qudit 3, (MR z).det ≠ 0
          · rcases hMR_reg with ⟨z, hz⟩
            have hbij : Function.Bijective (fun x => algMul11 R x z) := by
              have hunit : IsUnit (MR z).det := isUnit_iff_ne_zero.mpr hz
              let rLin : Qudit 3 →ₗ[ℂ] QuadAlg R 2 :=
                { toFun := fun x => algMul11 R x z
                  map_add' := fun x₁ x₂ => by simp [map_add]
                  map_smul' := fun c x => by simp [map_smul] }
              have hinj : Function.Injective rLin := by
                intro x₁ x₂ heq
                have h1 : MR z *ᵥ x₁ = MR z *ᵥ x₂ := by rw [hMR_spec, hMR_spec]; exact congr_arg (fun q i => bA2.repr q i) heq
                have h2 := congr_arg ((MR z)⁻¹ *ᵥ ·) h1
                rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
                  Matrix.one_mulVec, Matrix.one_mulVec] at h2
              refine ⟨hinj, ?_⟩
              have hrn := LinearMap.finrank_range_add_finrank_ker rLin
              rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
              have htot : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
              exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrn, htot, hdimA2]))
            exact twisted_assoc_plateau_right (by decide) h z hbij hdimA3
          · -- Case II: BOTH `ML` and `MR` are singular `3 × 3` matrix spaces!
            push Not at hML_reg hMR_reg
            -- Establish no common left/right kernel for BOTH `ML` and `MR` from `LK = RK = ⊤`!
            have hdot_mul0 : ∀ x y : Qudit 3, algMul11 R x y = 0 →
                ∀ M ∈ opKerQ h, ∑ a : Fin 3, ∑ b : Fin 3, x a * y b * M (a, b) = 0 := by
              intro x y hxy M hM
              have hmem : (fun s : Fin 2 → Fin 3 => x (s 0) * y (s 1)) ∈ QuadIdeal R 2 := by
                change Submodule.Quotient.mk (fun s : Fin 2 → Fin 3 => x (s 0) * y (s 1)) = 0 at hxy
                exact (Submodule.Quotient.mk_eq_zero _).mp hxy
              have hΦ : (fun s : Fin 2 → Fin 3 => M (s 0, s 1)) ∈ GroundSpace1DOpenQ h 2 := by
                intro i hi; have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
                subst hi0; rw [applyTwoSiteQ_eq_zero_iff h (by intro e; have := congr_arg Fin.val e; simp at this)]; intro t
                convert hM using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ]
              have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hmem hΦ
              let e2 : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
                { toFun := fun p => ![p.1, p.2]
                  invFun := fun s => (s 0, s 1)
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun s => by funext i; fin_cases i <;> rfl }
              have hs := (Fintype.sum_equiv e2 _ _ fun _ => rfl).trans h0
              simpa [dotProduct, Fintype.sum_prod_type, e2] using hs
            have hleft_ann : ∀ z : Qudit 3, (∀ y : Qudit 3, algMul11 R z y = 0) → z = 0 := by
              intro z hz
              have hperp : ∀ u ∈ LK, z ⬝ᵥ u = 0 := by
                intro u hu
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
                · rintro _ ⟨M, hM, b, rfl⟩
                  have h0 := hdot_mul0 z (Pi.single b 1) (hz (Pi.single b 1)) M hM
                  simpa [dotProduct, Pi.single_apply] using h0
                · simp
                · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
                · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
              ext a
              have ha := hperp (Pi.single a 1) (by rw [hLK_top]; trivial)
              simpa [dotProduct, Pi.single_apply] using ha
            have hright_ann : ∀ y : Qudit 3, (∀ z : Qudit 3, algMul11 R z y = 0) → y = 0 := by
              intro y hy
              have hperp : ∀ w ∈ RK, y ⬝ᵥ w = 0 := by
                intro w hw
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
                · rintro _ ⟨M, hM, a, rfl⟩
                  have h0 := hdot_mul0 (Pi.single a 1) y (hy (Pi.single a 1)) M hM
                  simpa [dotProduct, Pi.single_apply] using h0
                · simp
                · intro x y' _ _ hx hy'; rw [dotProduct_add, hx, hy', add_zero]
                · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
              ext b
              have hb := hperp (Pi.single b 1) (by rw [hRK_top]; trivial)
              simpa [dotProduct, Pi.single_apply] using hb
            have hML_inj : Function.Injective ML := by
              rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
              refine hleft_ann z fun y => bA2.repr.injective ?_
              ext i
              have h := congr_fun (hML_spec z y) i
              rw [show ML z = 0 from hz, Matrix.zero_mulVec] at h
              simpa using h.symm
            have hML_no_right : ∀ v : Qudit 3, (∀ z : Qudit 3, ML z *ᵥ v = 0) → v = 0 := by
              intro v hv; refine hright_ann v fun z => bA2.repr.injective ?_
              ext i; have h := congr_fun (hML_spec z v) i; rw [hv z] at h; simpa using h.symm
            have hMR_no_right : ∀ v : Qudit 3, (∀ z : Qudit 3, MR z *ᵥ v = 0) → v = 0 := by
              intro v hv; refine hleft_ann v fun z => bA2.repr.injective ?_
              ext i; have h := congr_fun (hMR_spec z v) i; rw [hv z] at h; simpa using h.symm
            have hno_left_gen : ∀ u : Qudit 3,
                (∀ x y : Qudit 3, u ⬝ᵥ (fun i => bA2.repr (algMul11 R x y) i) = 0) → u = 0 := by
              intro u hu
              let η : QuadAlg R 2 →ₗ[ℂ] ℂ :=
                { toFun := fun q => u ⬝ᵥ (fun i => bA2.repr q i)
                  map_add' := fun q₁ q₂ => by simp [dotProduct, mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c q => by simp [dotProduct, Finset.mul_sum, mul_left_comm] }
              have hη0 : ∀ q : QuadAlg R 2, η q = 0 := by
                intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) q
                have hφ_exp : φ = ∑ p : Fin 3 × Fin 3,
                    φ ![p.1, p.2] • (fun s : Fin 2 → Fin 3 =>
                      (Pi.single p.1 (1 : ℂ) : Qudit 3) (s 0) * (Pi.single p.2 (1 : ℂ) : Qudit 3) (s 1)) := by
                  ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  rw [Finset.sum_eq_single (s 0, s 1)]
                  · have hs : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
                    simp [hs]
                  · intro ⟨a, b⟩ _ hne
                    by_cases ha : s 0 = a
                    · have hb : s 1 ≠ b := fun e => hne (Prod.ext ha.symm e.symm)
                      simp [Pi.single_apply, ha, hb]
                    · simp [Pi.single_apply, ha]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hφ_exp, map_sum, map_sum]
                refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
                have h0 : η ((QuadIdeal R 2).mkQ fun s =>
                    (Pi.single a (1 : ℂ) : Qudit 3) (s 0) * (Pi.single b (1 : ℂ) : Qudit 3) (s 1)) = 0 :=
                  hu (Pi.single a 1) (Pi.single b 1)
                rw [map_smul, map_smul, smul_eq_mul, h0, mul_zero]
              ext i
              have hi := hη0 (bA2 i)
              simpa [η, dotProduct, Finsupp.single_apply] using hi
            have hML_no_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (ML z)ᵀ *ᵥ u = 0) → u = 0 := by
              intro u hu; refine hno_left_gen u fun z y => ?_
              rw [← hML_spec z y]
              have hcomm : u ⬝ᵥ (ML z *ᵥ y) = ((ML z)ᵀ *ᵥ u) ⬝ᵥ y := by
                rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
              rw [hcomm, hu z, zero_dotProduct]
            have hMR_no_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (MR z)ᵀ *ᵥ u = 0) → u = 0 := by
              intro u hu; refine hno_left_gen u fun x z => ?_
              rw [← hMR_spec z x]
              have hcomm : u ⬝ᵥ (MR z *ᵥ x) = ((MR z)ᵀ *ᵥ u) ⬝ᵥ x := by
                rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
              rw [hcomm, hu z, zero_dotProduct]
            -- Classify BOTH `ML` and `MR`!
            rcases singular_mat3_space_classification ML hML_reg hML_no_right hML_no_left with
              ⟨U, hdimU, wVec, hL_comp_vec⟩ | ⟨P, Q, hP, hQ, hskew⟩
            · rcases singular_mat3_space_classification MR hMR_reg hMR_no_right hMR_no_left with
                ⟨U', hdimU', w'Vec, hR_comp_vec⟩ | ⟨P', Q', hP', hQ', hskew'⟩
              · -- Both compression spaces!
                let w : QuadAlg R 2 := bA2.repr.symm (Finsupp.equivFunOnFinite.symm wVec)
                let w' : QuadAlg R 2 := bA2.repr.symm (Finsupp.equivFunOnFinite.symm w'Vec)
                have hL_comp : ∀ z : Qudit 3, ∀ u ∈ U, algMul11 R z u ∈ Submodule.span ℂ {w} := by
                  intro z u hu
                  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_comp_vec z u hu)
                  rw [Submodule.mem_span_singleton]; refine ⟨c, ?_⟩
                  apply bA2.repr.injective; ext i
                  have hw : bA2.repr w i = wVec i := by
                    change (bA2.repr (bA2.repr.symm (Finsupp.equivFunOnFinite.symm wVec))) i = wVec i
                    rw [LinearEquiv.apply_symm_apply]; rfl
                  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw]
                  exact congr_fun (hc.trans (hML_spec z u)) i
                have hR_comp : ∀ u' ∈ U', ∀ z : Qudit 3, algMul11 R u' z ∈ Submodule.span ℂ {w'} := by
                  intro u' hu' z
                  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hR_comp_vec z u' hu')
                  rw [Submodule.mem_span_singleton]; refine ⟨c, ?_⟩
                  apply bA2.repr.injective; ext i
                  have hw' : bA2.repr w' i = w'Vec i := by
                    change (bA2.repr (bA2.repr.symm (Finsupp.equivFunOnFinite.symm w'Vec))) i = w'Vec i
                    rw [LinearEquiv.apply_symm_apply]; rfl
                  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw']
                  exact congr_fun (hc.trans (hMR_spec z u')) i
                rcases compression_pair_qutrit_ff_or_small h hdimA2 U U' hdimU hdimU' w w' hL_comp hR_comp with
                  ⟨v, hv_ne, hvv⟩ | hle1
                · exact isFF1DOpenQ_of_tensorSelf_mem hv_ne hvv
                · exfalso; change Module.finrank ℂ (QuadAlg R 3) ≤ 1 at hle1; omega
              · -- `MR` is skew-symmetric → `ML` of `revOp h` is skew-symmetric → `dim A_3(revOp h) ≤ 1 < 3`!
                exfalso
                -- Transfer `MR` to `ML_rev` of `revOp h` via `eSwap : QuadAlg R 2 ≃ₗ QuadAlg R_rev 2`!
                let Rrev := rowSpaceQ (revOp h)
                have hrev_row : ∀ r : TwoQudit 3,
                    r ∈ R ↔ (fun p : Fin 3 × Fin 3 => r (p.2, p.1)) ∈ Rrev := by
                  intro r; change r ∈ LinearMap.range hᵀ.mulVecLin ↔ _
                  constructor
                  · rintro ⟨u, rfl⟩; refine ⟨fun p => u (p.2, p.1), ?_⟩; ext ⟨a, b⟩
                    simp only [LinearMap.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                      Matrix.transpose_apply, revOp, Matrix.of_apply]
                    exact (Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ fun _ => rfl).symm
                  · rintro ⟨u, hu⟩; refine ⟨fun p => u (p.2, p.1), ?_⟩; ext ⟨a, b⟩
                    have h1 := congr_fun hu (b, a)
                    simp only [LinearMap.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                      Matrix.transpose_apply, revOp, Matrix.of_apply] at h1 ⊢
                    rw [← h1]
                    exact (Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ fun _ => rfl).symm
                let swap2 : QState 3 (Fin 2) →ₗ[ℂ] QState 3 (Fin 2) :=
                  { toFun := fun φ s => φ (fun k => s (Fin.rev k)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
                have hsw1 : ∀ v ∈ QuadIdeal R 2, swap2 v ∈ QuadIdeal Rrev 2 := by
                  intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
                  · rintro _ ⟨i, hi, t, r, hr, rfl⟩
                    have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
                    subst hi0
                    have heq : swap2 (embedRelQ 0 hi t r) =
                        embedRelQ 0 hi (fun k => t (Fin.rev k)) (fun p => r (p.2, p.1)) := by
                      ext s; simp only [swap2, LinearMap.coe_mk, AddHom.coe_mk, embedRelQ]
                      have hall : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s (Fin.rev k) = t k := by
                        intro k h0 h1; fin_cases k; exact absurd rfl h0; exact absurd rfl h1
                      have hall' : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s k = t (Fin.rev k) := by
                        intro k h0 h1; fin_cases k; exact absurd rfl h0; exact absurd rfl h1
                      rw [if_pos hall, if_pos hall']; rfl
                    rw [heq]; exact Submodule.subset_span ⟨0, hi, _, _, (hrev_row r).mp hr, rfl⟩
                  · simp
                  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
                  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
                have hsw2 : ∀ v ∈ QuadIdeal Rrev 2, swap2 v ∈ QuadIdeal R 2 := by
                  intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
                  · rintro _ ⟨i, hi, t, r, hr, rfl⟩
                    have hi0 : i = 0 := by fin_cases i; rfl; simp at hi
                    subst hi0
                    have heq : swap2 (embedRelQ 0 hi t r) =
                        embedRelQ 0 hi (fun k => t (Fin.rev k)) (fun p => r (p.2, p.1)) := by
                      ext s; simp only [swap2, LinearMap.coe_mk, AddHom.coe_mk, embedRelQ]
                      have hall : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s (Fin.rev k) = t k := by
                        intro k h0 h1; fin_cases k; exact absurd rfl h0; exact absurd rfl h1
                      have hall' : ∀ k : Fin 2, k ≠ 0 → k ≠ ⟨(0 : Fin 2).val + 1, hi⟩ → s k = t (Fin.rev k) := by
                        intro k h0 h1; fin_cases k; exact absurd rfl h0; exact absurd rfl h1
                      rw [if_pos hall, if_pos hall']; rfl
                    rw [heq]; exact Submodule.subset_span ⟨0, hi, _, _, (hrev_row _).mpr (by simpa using hr), rfl⟩
                  · simp
                  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
                  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
                let eSwap : QuadAlg R 2 ≃ₗ[ℂ] QuadAlg Rrev 2 :=
                  LinearEquiv.ofLinear ((QuadIdeal R 2).mapQ (QuadIdeal Rrev 2) swap2 hsw1)
                    ((QuadIdeal Rrev 2).mapQ (QuadIdeal R 2) swap2 hsw2)
                    (by apply LinearMap.ext; intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
                        change (QuadIdeal _ 2).mkQ (swap2 (swap2 φ)) = (QuadIdeal _ 2).mkQ φ
                        congr 1; ext s; simp [swap2, Fin.rev_rev])
                    (by apply LinearMap.ext; intro q; obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ q
                        change (QuadIdeal _ 2).mkQ (swap2 (swap2 φ)) = (QuadIdeal _ 2).mkQ φ
                        congr 1; ext s; simp [swap2, Fin.rev_rev])
                let bA2rev : Module.Basis (Fin 3) ℂ (QuadAlg Rrev 2) := bA2.map eSwap
                have hMR_inj : Function.Injective MR := by
                  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
                  refine hright_ann z fun x => bA2.repr.injective ?_
                  ext i; have h := congr_fun (hMR_spec z x) i
                  rw [show MR z = 0 from hz, Matrix.zero_mulVec] at h; simpa using h.symm
                have hspec_rev : ∀ z y : Qudit 3, MR z *ᵥ y = fun i => bA2rev.repr (algMul11 Rrev z y) i := by
                  intro z y
                  have hcomp : algMul11 Rrev z y = eSwap (algMul11 R y z) := by
                    change (QuadIdeal Rrev 2).mkQ (fun s => z (s 0) * y (s 1)) =
                      (QuadIdeal Rrev 2).mkQ (swap2 (fun s => y (s 0) * z (s 1)))
                    congr 1; ext s; simp only [swap2, LinearMap.coe_mk, AddHom.coe_mk]
                    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
                    have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
                    rw [h0, h1, mul_comm]
                  rw [hMR_spec z y, hcomp]; ext i; simp [bA2rev]
                have hdimA2rev : Module.finrank ℂ (QuadAlg Rrev 2) = 3 := by
                  rw [← eSwap.finrank_eq, hdimA2]
                have hle1 := skew_mat3_quadAlg3_le_one Rrev hdimA2rev bA2rev MR hspec_rev hMR_inj P' Q' hP' hQ' hskew'
                have hdim3rev : 3 ≤ Module.finrank ℂ (QuadAlg Rrev 3) := by
                  rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_revOp]
                  exact hdim3
                omega
            · -- `ML` is skew-symmetric → `dim A_3 ≤ 1 < 3`, contradiction!
              exfalso
              have hle1 := skew_mat3_quadAlg3_le_one R hdimA2 bA2 ML hML_spec hML_inj P Q hP hQ hskew
              omega

/-- **Main Theorem (Exact Qutrit Rank-6 / `dim K ≤ 3` 1D Open Cutoff Upper Bound `= 5`)**:
    For ANY two-qutrit nearest-neighbour interaction `h` of rank `≥ 6` (`dim (opKerQ h) ≤ 3`),
    frustration-freeness at `L = 5` implies frustration-freeness on EVERY 1D open chain `L`! -/
theorem qutrit_rank_ge_six_cutoff_upper (h : TwoQuditOp 3)
    (hr : 6 ≤ Module.finrank ℂ (rowSpaceQ h)) (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have hdimK_le3 : Module.finrank ℂ (opKerQ h) ≤ 3 := by
    have h1 := finrank_opKerQ_add_rowSpaceQ h; omega
  by_cases hle2 : Module.finrank ℂ (opKerQ h) ≤ 2
  · exact cutoff_1d_open_dimK_le_two h hle2 (isFF1DOpenQ_mono (by omega) h5)
  · have hdimK3 : Module.finrank ℂ (opKerQ h) = 3 := by omega
    have h3 : IsFF1DOpenQ h 3 := isFF1DOpenQ_mono (by omega) h5
    have h4 : IsFF1DOpenQ h 4 := isFF1DOpenQ_mono (by omega) h5
    have hg3_pos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
      (isFF1DOpenQ_iff_finrank_pos h 3).mp h3
    have hg4_pos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
      (isFF1DOpenQ_iff_finrank_pos h 4).mp h4
    by_cases hg3_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (by omega) h hg3_1 h4).1
    · by_cases hg3_2 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 2
      · by_cases hg4_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 1
        · exact (dim_groundSpace_eq_one_plateau_ff (by omega) h hg4_1 h5).1
        · exact dimK_eq_three_g3_two_g4_ge_two_ff h hdimK3 hg3_2 (by omega) h5
      · exact qutrit_dimK_three_g3_ge_three_ff h hdimK3 (by omega)

/-! #### Explicit PSD Sharpness Witness for Qutrit Rank `r = 6` (`dim K = 3`, FF at 4, Frustrated at 5) -/

/-- Six relation vectors defining `hQutritRank6` (`K = span{|01⟩, |10⟩+|11⟩, (|0⟩+|1⟩)⊗|2⟩}`). -/
def rQutritRank6 : Fin 6 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else 0
  | 1 => fun p => if p = (1, 0) then 1 else if p = (1, 1) then -1 else 0
  | 2 => fun p => if p = (0, 2) then 1 else if p = (1, 2) then -1 else 0
  | 3 => fun p => if p = (2, 0) then 1 else 0
  | 4 => fun p => if p = (2, 1) then 1 else 0
  | 5 => fun p => if p = (2, 2) then 1 else 0

/-- Explicit rank-6 PSD two-qutrit interaction achieving `L = 4` FF and `L = 5` frustrated. -/
def hQutritRank6 : TwoQuditOp 3 := sumRankOneOpQ rQutritRank6

lemma hQutritRank6_posSemidef : hQutritRank6.PosSemidef :=
  posSemidef_sumRankOneOpQ rQutritRank6

lemma mem_opKerQ_hQutritRank6_iff (v : TwoQudit 3) :
    v ∈ opKerQ hQutritRank6 ↔
      v (0, 0) = 0 ∧ v (1, 0) = v (1, 1) ∧ v (0, 2) = v (1, 2) ∧
      v (2, 0) = 0 ∧ v (2, 1) = 0 ∧ v (2, 2) = 0 := by
  rw [hQutritRank6, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQutritRank6 0) ⬝ᵥ v = v (0, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank6]
  have h1 : star (rQutritRank6 1) ⬝ᵥ v = v (1, 0) - v (1, 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank6]; ring
  have h2 : star (rQutritRank6 2) ⬝ᵥ v = v (0, 2) - v (1, 2) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank6]; ring
  have h3 : star (rQutritRank6 3) ⬝ᵥ v = v (2, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank6]
  have h4 : star (rQutritRank6 4) ⬝ᵥ v = v (2, 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank6]
  have h5 : star (rQutritRank6 5) ⬝ᵥ v = v (2, 2) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank6]
  constructor
  · intro hall
    refine ⟨by simpa [h0] using hall 0, sub_eq_zero.mp (by simpa [h1] using hall 1),
      sub_eq_zero.mp (by simpa [h2] using hall 2), by simpa [h3] using hall 3,
      by simpa [h4] using hall 4, by simpa [h5] using hall 5⟩
  · rintro ⟨e0, e1, e2, e3, e4, e5⟩ k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0, e0]
    · rw [h1, e1, sub_self]
    · rw [h2, e2, sub_self]
    · rw [h3, e3]
    · rw [h4, e4]
    · rw [h5, e5]

lemma finrank_rowSpaceQ_hQutritRank6 : Module.finrank ℂ (rowSpaceQ hQutritRank6) = 6 := by
  let e : opKerQ hQutritRank6 ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v => ![v.val (0, 1), v.val (1, 0), v.val (0, 2)]
      invFun := fun c =>
        ⟨fun p =>
          if p = (0, 1) then c 0
          else if p = (1, 0) ∨ p = (1, 1) then c 1
          else if p = (0, 2) ∨ p = (1, 2) then c 2
          else 0,
         (mem_opKerQ_hQutritRank6_iff _).mpr (by simp)⟩
      left_inv := fun v => by
        obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (mem_opKerQ_hQutritRank6_iff v.val).mp v.2
        apply Subtype.ext; ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [e0, e1, e2, e3, e4, e5]
      right_inv := fun c => by ext i; fin_cases i <;> simp
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hker : Module.finrank ℂ (opKerQ hQutritRank6) = 3 := by
    rw [e.finrank_eq]; simp
  have h1 := finrank_opKerQ_add_rowSpaceQ hQutritRank6
  omega

/-- **Sharpness of Qutrit Rank-6 (`dim K = 3`) 1D Open Cutoff `= 5`**:
    `hQutritRank6` is PSD, has rank `6`, is 1D open FF at `L = 4`, and is frustrated at `L = 5`! -/
theorem qutrit_rank_six_cutoff_sharp :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 6 ∧
      IsFF1DOpenQ h 4 ∧ ¬ IsFF1DOpenQ h 5 := by
  refine ⟨hQutritRank6, hQutritRank6_posSemidef, finrank_rowSpaceQ_hQutritRank6, ?_, ?_⟩
  · -- FF at `L = 4` via `|0⟩ ⊗ |1⟩ ⊗ (|0⟩ + |1⟩) ⊗ |2⟩`.
    let v : Fin 4 → Qudit 3 := ![ ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1] ]
    refine ⟨prodStateQ v, prodStateQ_ne_zero (fun i => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> intro h0
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h0 (0 : Fin 3))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h0 (1 : Fin 3))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h0 (0 : Fin 3))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h0 (2 : Fin 3))), fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hQutritRank6 hne]; intro t
    rw [sliceQ_prodStateQ v hne t]
    refine (opKerQ hQutritRank6).smul_mem _ ?_
    rw [mem_opKerQ_hQutritRank6_iff]
    fin_cases i
    · simp [v, tensorVecQ]
    · simp [v, tensorVecQ]
    · simp [v, tensorVecQ]
    · simp at hi
  · -- Frustrated at `L = 5`: sites `0..3` cannot take value `2`, reducing to `hOpen` on `Fin 4`!
    rintro ⟨ψ, hψ, hsat⟩
    have hex : ∃ s₀ : Fin 5 → Fin 3, ψ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨s₀, hs₀⟩
    have hno2 : ∀ (i : Fin 5) (hi : i.val + 1 < 5) (s : Fin 5 → Fin 3), s i = 2 → ψ s = 0 := by
      intro i hi s hsi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      have hmem := (mem_opKerQ_hQutritRank6_iff _).mp
        (((applyTwoSiteQ_eq_zero_iff hQutritRank6 hne ψ).mp (hsat i hi)) s)
      have hset : setTwoQ s i ⟨i.val + 1, hi⟩ 2 (s ⟨i.val + 1, hi⟩) = s := by
        ext k; simp only [setTwoQ]; split_ifs with h1 h2
        · rw [h1, hsi]
        · rw [h2]
        · rfl
      have hval : sliceQ ψ i ⟨i.val + 1, hi⟩ s (2, s ⟨i.val + 1, hi⟩) = ψ s := by
        simp [sliceQ, hset]
      rw [← hval]
      generalize s ⟨i.val + 1, hi⟩ = b
      fin_cases b
      · exact hmem.2.2.2.1
      · exact hmem.2.2.2.2.1
      · exact hmem.2.2.2.2.2
    have hs0_lt : ∀ k : Fin 4, (s₀ k.castSucc).val < 2 := by
      intro k
      have hk_ne2 : s₀ k.castSucc ≠ 2 := fun h2 => hs₀ (hno2 k.castSucc (by simp; omega) s₀ h2)
      have hlt3 := (s₀ k.castSucc).isLt
      have hval_ne : (s₀ k.castSucc).val ≠ 2 := fun e => hk_ne2 (Fin.ext e)
      omega
    let lift2 (t : Fin 4 → Fin 2) : Fin 5 → Fin 3 := fun i =>
      if hi : i.val < 4 then ⟨(t ⟨i.val, hi⟩).val, by omega⟩ else s₀ 4
    let φ : State (Fin 4) := fun t => ψ (lift2 t)
    have hφ_ne : φ ≠ 0 := by
      intro h0; apply hs₀
      let t₀ : Fin 4 → Fin 2 := fun k => ⟨(s₀ k.castSucc).val, hs0_lt k⟩
      have h1 := congr_fun h0 t₀
      have hlift : lift2 t₀ = s₀ := by
        ext i; simp only [lift2, t₀]
        split_ifs with hi
        · rfl
        · have hi4 : i = 4 := Fin.ext (by omega)
          rw [hi4]
      simpa [φ, hlift] using h1
    apply not_isFF1DOpen_hOpen_4
    refine ⟨φ, hφ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSite_eq_zero_iff hOpen hne]
    intro t
    rw [mem_opKer_hOpen_iff]
    have hi5 : i.castSucc.val + 1 < 5 := by simp; omega
    have hne5 : i.castSucc ≠ ⟨i.castSucc.val + 1, hi5⟩ := by
      intro e; have := congr_arg Fin.val e; simp at this
    have hmem := (mem_opKerQ_hQutritRank6_iff _).mp
      (((applyTwoSiteQ_eq_zero_iff hQutritRank6 hne5 ψ).mp (hsat i.castSucc hi5)) (lift2 t))
    have hmatch : ∀ a b : Fin 2,
        slice φ i ⟨i.val + 1, hi⟩ t (a, b) =
        sliceQ ψ i.castSucc ⟨i.castSucc.val + 1, hi5⟩ (lift2 t) (⟨a.val, by omega⟩, ⟨b.val, by omega⟩) := by
      intro a b; simp only [slice, sliceQ, φ]; apply congr_arg ψ; ext k
      simp only [lift2, setTwo, setTwoQ]
      by_cases hk : k.val < 4
      · simp only [hk, ↓reduceDIte]
        have e1 : (⟨k.val, hk⟩ : Fin 4) = i ↔ k = i.castSucc := by
          constructor <;> intro e <;> apply Fin.ext <;> simpa using congr_arg Fin.val e
        have e2 : (⟨k.val, hk⟩ : Fin 4) = ⟨i.val + 1, hi⟩ ↔ k = ⟨i.castSucc.val + 1, hi5⟩ := by
          constructor <;> intro e <;> apply Fin.ext <;> simpa using congr_arg Fin.val e
        by_cases h1 : k = i.castSucc
        · rw [if_pos (e1.mpr h1), if_pos h1]
        · have h1' : (⟨k.val, hk⟩ : Fin 4) ≠ i := fun e => h1 (e1.mp e)
          by_cases h2 : k = ⟨i.castSucc.val + 1, hi5⟩
          · rw [if_neg h1', if_pos (e2.mpr h2), if_neg h1, if_pos h2]
          · have h2' : (⟨k.val, hk⟩ : Fin 4) ≠ ⟨i.val + 1, hi⟩ := fun e => h2 (e2.mp e)
            rw [if_neg h1', if_neg h2', if_neg h1, if_neg h2]
      · have h1 : k ≠ i.castSucc := by intro e; have := congr_arg Fin.val e; simp at this; omega
        have h2 : k ≠ ⟨i.castSucc.val + 1, hi5⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
        simp only [hk, ↓reduceDIte, if_neg h1, if_neg h2]
    exact ⟨by rw [hmatch 0 0]; exact hmem.1, by rw [hmatch 1 0, hmatch 1 1]; exact hmem.2.1⟩

end PU2
