module

public import PU2.OneDTower

@[expose] public section


/-!
# PU2.AckermannCore: General `WallLift` Infrastructure, Multi-Slot Stack Oracle, Fast-Growing Hierarchy & 1D No-Go Traps

This module provides the compositional backbone for `PU2.OneDAckermann` (breaking Wave 4's
non-elementary tetration barrier `tower(Ω(log d))` to reach **Pentation `F_4(Ω(log d))`** and
**non-primitive-recursive Ackermann `F_{Ω(log log d)}(2)`** across all 4 lattice geometries and
finite-dimensional graded quadratic algebras), together with two sharp 1D frustration-free No-Go
traps explaining why higher-order lifts require an independent tensor track (`wallMaskLiftOp`).

## Contents
1. **Part 1 — General `WallLift` Interface & Pure Ground-State Semantics**:
   - `WallLift`: arbitrary finite wall/body alphabet (`Wall ⊕ Body`), allowed-bigram predicate
     `allowed`, and multi-valued wall-mask-preserving rewrite predicate `rew` (allowing shared-LHS
     branching rules as required by `SimLift_v3` self-iteration).
   - `WallLift.IsGroundState`, `WallLift.HasPeriodicGS`, `WallLift.FrustOfBoundedRuns`.
2. **Part 2 — Multi-Slot Stack Oracle (`IsStackGroundState`)**:
   - Exact `w`-slot super-site ground-state semantics simulated by `SimLift_v3(M)`: slot `0` is
     outermost, slots `> j` decouple after the first wall-slot `j`, and all-body bonds are killed
     (`h_0` cutoff `= 2`).
   - `exists_stackGroundState_of_hasPeriodicGS` (`K ≥ f^[w] 1`) and
     `not_exists_stackGroundState_of_frustOfBoundedRuns` (`K ≥ U^[w] 2`).
3. **Part 3 — Generic Mask-Decoupling Tensor Lift (`wallMaskLiftOp` & `iterWallMaskLift`)**:
   - Generalizes `PU2.OneDTower.maskLiftOp` to arbitrary `M : WallLift`, yielding
     `wallMaskLiftOp M hInner : TwoQuditOp (M.wallCard + M.bodyCard * d)` with exact PSD,
     periodic-mask lower bound, bounded-run frustration upper bound, single-step cutoff builder
     (`qudit_1d_open_wallMaskLift_single_lower`), and `t`-fold iterated cutoff builder
     (`qudit_1d_open_iterWallMaskLift_lower`).
4. **Part 4 — Packaging Wave 4's 306-State Zipper as `zipWallLift : WallLift`**:
   - `zipWallLift.dim = 306`, `zipWallLift_hasPeriodicGS (fun w => 2 ^ w)`, and
     `zipWallLift_frustOfBoundedRuns (fun wmax => (2 * 2 ^ wmax + 5) * (wmax + 1))`.
5. **Part 5 — Fast-Growing Hierarchy (`fastGrowing`, `towerStep`, `pentation`)**:
   - Wainer fast-growing hierarchy `fastGrowing 0 n = n + 1`, `fastGrowing (k + 1) n = (fastGrowing k)^[n] n`.
   - `SimLift`-aligned iteration hierarchy `towerStep 0 w = 2 ^ w`, `towerStep (k + 1) w = (towerStep k)^[w] 1`
     (`towerStep 1 = tower`, `towerStep 2 = pentation`).
   - Exact comparison theorems `fastGrowing_add_two_le_towerStep_three_mul`
     (`∀ k n, 4 ≤ n → fastGrowing (k + 2) n ≤ towerStep k (3 * n)`) and
     `fastGrowing_add_two_le_towerStep_succ`
     (`∀ k n, 4 ≤ n → fastGrowing (k + 2) n ≤ towerStep (k + 1) n`).
6. **Part 6 — Two Sharp 1D Frustration-Free No-Go Traps**:
   - `static_wall_mask_no_long_body_run`: wall-mask-preserving body restriction frustrated at `M_B`
     forbids every consecutive body run of length `M_B` in every ground-state support configuration.
   - `single_head_directional_field_cutoff_bound`: any 2-local operator on `L ⊕ H ⊕ R` forbidding
     `(R, L), (R, H), (H, L), (H, H)` whose `L`- and `R`-restrictions are frustrated at `M_L` and
     `M_R` is frustrated at `M_L + M_R` (holds without PSD/Hermiticity assumptions).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 0: Private PSD Sum & Dot-Product Helpers -/

private lemma star_pi_single_dot_ac {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (v : α → ℂ) : star (Pi.single a (1 : ℂ)) ⬝ᵥ v = v a := by
  simp only [dotProduct, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma mem_opKerQ_add_iff_ac {d : ℕ} {A B : TwoQuditOp d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : TwoQudit d) :
    v ∈ opKerQ (A + B) ↔ v ∈ opKerQ A ∧ v ∈ opKerQ B := by
  change (A + B) *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ B *ᵥ v = 0
  rw [← (hA.add hB).dotProduct_mulVec_zero_iff, ← hA.dotProduct_mulVec_zero_iff,
    ← hB.dotProduct_mulVec_zero_iff]
  have h1 := hA.dotProduct_mulVec_nonneg v
  have h2 := hB.dotProduct_mulVec_nonneg v
  rw [Complex.le_def] at h1 h2
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  constructor
  · intro hsum
    rw [Matrix.add_mulVec, dotProduct_add] at hsum
    have hre := congr_arg Complex.re hsum
    simp only [Complex.add_re, Complex.zero_re] at hre
    have ha_re : (star v ⬝ᵥ (A *ᵥ v)).re = 0 := by linarith [h1.1, h2.1]
    have hb_re : (star v ⬝ᵥ (B *ᵥ v)).re = 0 := by linarith [h1.1, h2.1]
    exact ⟨Complex.ext ha_re h1.2.symm, Complex.ext hb_re h2.2.symm⟩
  · rintro ⟨ha, hb⟩
    rw [Matrix.add_mulVec, dotProduct_add, ha, hb, add_zero]

private lemma posSemidef_sum_rankOne_ac {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → TwoQudit d) : (∑ k : ι, rankOneOpQ (f k)).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset ι), (∑ k ∈ s, rankOneOpQ (f k)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (f a)).add ih
  exact hgen Finset.univ

private lemma mem_opKerQ_sum_rankOne_iff_ac {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → TwoQudit d) (v : TwoQudit d) :
    v ∈ opKerQ (∑ k : ι, rankOneOpQ (f k)) ↔ ∀ k : ι, star (f k) ⬝ᵥ v = 0 := by
  classical
  have hpsd := posSemidef_sum_rankOne_ac f
  change (∑ k : ι, rankOneOpQ (f k)) *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexp : star v ⬝ᵥ ((∑ k : ι, rankOneOpQ (f k)) *ᵥ v) =
      ∑ k : ι, star (star (f k) ⬝ᵥ v) * (star (f k) ⬝ᵥ v) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => dotProduct_rankOneOpQ (f k) v
  rw [hexp]
  constructor
  · intro hsum k
    have hnn : ∀ j : ι, 0 ≤ (star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re := by
      intro j
      have := Complex.mul_conj (star (f j) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re
      rw [this]; exact Complex.normSq_nonneg _
    have hre0 : ∑ j : ι, (star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ j : ι, star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re =
          ∑ j : ι, (star (star (f j) ⬝ᵥ v) * (star (f j) ⬝ᵥ v)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [h2, Complex.zero_re] at h1; exact h1
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hre0 k (Finset.mem_univ k)
    have hmul : starRingEnd ℂ (star (f k) ⬝ᵥ v) * (star (f k) ⬝ᵥ v) =
        (Complex.normSq (star (f k) ⬝ᵥ v) : ℂ) := by rw [mul_comm]; exact Complex.mul_conj _
    change (starRingEnd ℂ (star (f k) ⬝ᵥ v) * (star (f k) ⬝ᵥ v)).re = 0 at hk0
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_zero] at hk0
    exact hk0
  · intro hall
    refine Finset.sum_eq_zero fun k _ => by simp [hall k]

private lemma sum_posSemidef_quad_eq_zero_iff_ac {α : Type*} [Fintype α] {d : ℕ}
    {hInner : TwoQuditOp d} (hh : hInner.PosSemidef) (f : α → TwoQudit d) :
    (∑ a : α, star (f a) ⬝ᵥ (hInner *ᵥ f a) = 0) ↔ ∀ a : α, f a ∈ opKerQ hInner := by
  have hnn : ∀ a : α, 0 ≤ (star (f a) ⬝ᵥ (hInner *ᵥ f a)).re ∧
      (star (f a) ⬝ᵥ (hInner *ᵥ f a)).im = 0 := by
    intro a
    have h := hh.dotProduct_mulVec_nonneg (f a)
    rw [Complex.le_def] at h
    simp only [Complex.zero_re, Complex.zero_im] at h
    exact ⟨h.1, h.2.symm⟩
  constructor
  · intro hsum a
    have hre0 : ∑ x : α, (star (f x) ⬝ᵥ (hInner *ᵥ f x)).re = 0 := by
      have h1 : Complex.reAddGroupHom (∑ x : α, star (f x) ⬝ᵥ (hInner *ᵥ f x)) = 0 := by
        rw [hsum, map_zero]
      rwa [map_sum] at h1
    have hare := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => (hnn x).1)).mp hre0 a (Finset.mem_univ a)
    have ha0 : star (f a) ⬝ᵥ (hInner *ᵥ f a) = 0 :=
      Complex.ext (by simpa using hare) (by simpa using (hnn a).2)
    exact hh.dotProduct_mulVec_zero_iff.mp ha0
  · intro hall
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : hInner *ᵥ f a = 0 := hall a
    rw [h0, dotProduct_zero]


/-! ### Part 1: General `WallLift` Interface & Pure Ground-State Semantics -/

/-- A wall-mask-preserving 2-local binomial rewrite machine on `Wall ⊕ Body`, supporting
    arbitrary multi-valued (shared-LHS) rewrite rules as required by `SimLift_v3` self-iteration. -/
structure WallLift where
  Wall : Type
  Body : Type
  [fintypeWall : Fintype Wall]
  [fintypeBody : Fintype Body]
  [decEqWall : DecidableEq Wall]
  [decEqBody : DecidableEq Body]
  [nonemptyBody : Nonempty Body]
  allowed : (Wall ⊕ Body) → (Wall ⊕ Body) → Bool
  rew : (Wall ⊕ Body) → (Wall ⊕ Body) → (Wall ⊕ Body) → (Wall ⊕ Body) → Bool
  hWallPres : ∀ a b c d, rew a b c d = true → a.isLeft = c.isLeft ∧ b.isLeft = d.isLeft

attribute [instance] WallLift.fintypeWall WallLift.fintypeBody
attribute [instance] WallLift.decEqWall WallLift.decEqBody WallLift.nonemptyBody

namespace WallLift

/-- Combined alphabet `Wall ⊕ Body` of a `WallLift` machine. -/
abbrev Sym (M : WallLift) : Type := M.Wall ⊕ M.Body

instance nonemptySym (M : WallLift) : Nonempty M.Sym :=
  let ⟨b⟩ := M.nonemptyBody
  ⟨Sum.inr b⟩

/-- Number of wall states. -/
abbrev wallCard (M : WallLift) : ℕ := Fintype.card M.Wall

/-- Number of body states. -/
abbrev bodyCard (M : WallLift) : ℕ := Fintype.card M.Body

lemma bodyCard_pos (M : WallLift) : 1 ≤ M.bodyCard :=
  Fintype.card_pos

/-- Total alphabet size `|Wall| + |Body|`. -/
abbrev dim (M : WallLift) : ℕ := M.wallCard + M.bodyCard

lemma dim_pos (M : WallLift) : 1 ≤ M.dim := by
  have := M.bodyCard_pos; simp only [dim]; omega

lemma card_sym (M : WallLift) : Fintype.card M.Sym = M.dim := by
  simp [Sym, dim, wallCard, bodyCard]

/-- Pure ground state of `M : WallLift` supported on a fixed wall-mask `mask : Fin L → Bool`. -/
def IsGroundState (M : WallLift) (L : ℕ) (mask : Fin L → Bool)
    (φ : (Fin L → M.Sym) → ℂ) : Prop :=
  φ ≠ 0 ∧
  (∀ z : Fin L → M.Sym, φ z ≠ 0 → ∀ i : Fin L, (z i).isLeft = mask i) ∧
  (∀ z : Fin L → M.Sym, ∀ (i : Fin L) (hi : i.val + 1 < L),
    M.allowed (z i) (z ⟨i.val + 1, hi⟩) = false → φ z = 0) ∧
  (∀ z : Fin L → M.Sym, ∀ (i : Fin L) (hi : i.val + 1 < L),
    ∀ c d' : M.Sym, M.rew (z i) (z ⟨i.val + 1, hi⟩) c d' = true →
      φ z = φ (fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d' else z k))

/-- Automatic reverse rewrite invariance of `M.IsGroundState` (no symmetry axiom needed on `M.rew`). -/
lemma IsGroundState.rew_symm {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → M.Sym) → ℂ} (hφ : M.IsGroundState L mask φ)
    (z : Fin L → M.Sym) (i : Fin L) (hi : i.val + 1 < L) (a b : M.Sym)
    (hrew : M.rew a b (z i) (z ⟨i.val + 1, hi⟩) = true) :
    φ z = φ (fun k => if k = i then a else if k = ⟨i.val + 1, hi⟩ then b else z k) := by
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  let z' : Fin L → M.Sym := fun k => if k = i then a else if k = i1 then b else z k
  have hrew' : M.rew (z' i) (z' i1) (z i) (z i1) = true := by
    simpa [z', hne.symm] using hrew
  have heq := hφ.2.2.2 z' i hi (z i) (z i1) hrew'
  have hz_back : (fun k => if k = i then z i else if k = i1 then z i1 else z' k) = z := by
    ext k; simp only [z']; split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl
  rw [hz_back] at heq
  exact heq.symm

/-- Lower-bound growth specification for a `WallLift` machine: for every segment width `w ≥ 1`,
    there exists a periodic width-`w` wall-mask of length `K * (w + 1) - 1 ≥ f w` carrying a
    nonzero ground state of `M`. -/
def HasPeriodicGS (M : WallLift) (f : ℕ → ℕ) : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    ∃ K : ℕ, 1 ≤ K ∧ f w ≤ K * (w + 1) - 1 ∧
      ∃ φ, M.IsGroundState (K * (w + 1) - 1) (periodicMask w K) φ

/-- Upper-bound frustration specification for a `WallLift` machine: for every `wmax ≥ 1`, any
    length `L ≥ U wmax` and any wall-mask avoiding `wmax + 1` consecutive body sites (`false`)
    admits no nonzero ground state of `M`. -/
def FrustOfBoundedRuns (M : WallLift) (U : ℕ → ℕ) : Prop :=
  ∀ wmax : ℕ, 1 ≤ wmax → ∀ L : ℕ, U wmax ≤ L →
    ∀ mask : Fin L → Bool,
      (∀ start : ℕ, (hst : start + (wmax + 1) ≤ L) →
        ∃ off : Fin (wmax + 1), mask ⟨start + off.val, by have := off.isLt; omega⟩ = true) →
      ¬ ∃ φ, M.IsGroundState L mask φ

end WallLift


/-! ### Part 2: Multi-Slot Stack Oracle (`IsStackGroundState`) -/

/-- Decoupling status flag `stAt a b j`: `true` iff some earlier slot `j' < j` in `(a, b)`
    contains a wall (`isLeft = true`). Matches `SimLift_v3`'s `st ∈ {0, 1}` flag verbatim. -/
def stAt {M : WallLift} {w : ℕ} (a b : Fin w → M.Sym) : ℕ → Bool
  | 0 => false
  | j + 1 => stAt a b j || (if hj : j < w then (a ⟨j, hj⟩).isLeft || (b ⟨j, hj⟩).isLeft else false)

lemma stAt_eq_false_iff {M : WallLift} {w : ℕ} (a b : Fin w → M.Sym) :
    ∀ k : ℕ, stAt a b k = false ↔
      ∀ j : Fin w, j.val < k → (a j).isLeft = false ∧ (b j).isLeft = false := by
  intro k
  induction k with
  | zero =>
    simp [stAt]
  | succ k ih =>
    simp only [stAt, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨hprev, hcur⟩ j hj
      by_cases hlt : j.val < k
      · exact hprev j hlt
      · have hjeq : j.val = k := by omega
        have hklt : k < w := by omega
        simp only [hklt, ↓reduceDIte, Bool.or_eq_false_iff] at hcur
        have hjfin : j = ⟨k, hklt⟩ := Fin.ext hjeq
        rw [hjfin]; exact hcur
    · intro hall
      refine ⟨fun j hj => hall j (by omega), ?_⟩
      split_ifs with hklt
      · simp only [Bool.or_eq_false_iff]
        exact hall ⟨k, hklt⟩ (Nat.lt_succ_self k)
      · rfl

lemma stAt_eq_true_iff {M : WallLift} {w : ℕ} (a b : Fin w → M.Sym) (k : ℕ) :
    stAt a b k = true ↔
      ∃ j : Fin w, j.val < k ∧ ((a j).isLeft = true ∨ (b j).isLeft = true) := by
  constructor
  · intro ht
    by_contra hno
    push Not at hno
    have hf : stAt a b k = false := (stAt_eq_false_iff a b k).mpr fun j hj => by
      have ⟨h1, h2⟩ := hno j hj
      exact ⟨Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2⟩
    rw [hf] at ht; exact Bool.false_ne_true ht
  · rintro ⟨j, hj, hlor⟩
    cases hs : stAt a b k
    · have ⟨h1, h2⟩ := (stAt_eq_false_iff a b k).mp hs j hj
      rcases hlor with h | h <;> simp_all
    · rfl

/-- Exact `w`-slot super-site ground-state semantics simulated by `SimLift_v3(M)`:
    slot `0` is outermost, slots `> j` decouple after the first wall-slot `j`, and every
    adjacent pair `(i, i + 1)` must contain at least one wall-slot (`h_0` cutoff `= 2`). -/
def IsStackGroundState (M : WallLift) (w K : ℕ)
    (ψ : (Fin K → Fin w → M.Sym) → ℂ) : Prop :=
  ψ ≠ 0 ∧
  (∀ S : Fin K → Fin w → M.Sym, ∀ (i : Fin K) (hi : i.val + 1 < K),
    (∀ j : Fin w, (S i j).isLeft = false ∧ (S ⟨i.val + 1, hi⟩ j).isLeft = false) →
    ψ S = 0) ∧
  (∀ S : Fin K → Fin w → M.Sym, ∀ (i : Fin K) (hi : i.val + 1 < K) (j : Fin w),
    (∀ j' : Fin w, j'.val < j.val →
      (S i j').isLeft = false ∧ (S ⟨i.val + 1, hi⟩ j').isLeft = false) →
    M.allowed (S i j) (S ⟨i.val + 1, hi⟩ j) = false →
    ψ S = 0) ∧
  (∀ S : Fin K → Fin w → M.Sym, ∀ (i : Fin K) (hi : i.val + 1 < K) (j : Fin w),
    (∀ j' : Fin w, j'.val < j.val →
      (S i j').isLeft = false ∧ (S ⟨i.val + 1, hi⟩ j').isLeft = false) →
    ∀ c d' : M.Sym, M.rew (S i j) (S ⟨i.val + 1, hi⟩ j) c d' = true →
    ψ S = ψ (fun k t =>
      if k = i ∧ t = j then c
      else if k = ⟨i.val + 1, hi⟩ ∧ t = j then d'
      else S k t))

/-- Automatic reverse rewrite invariance of `IsStackGroundState`. -/
lemma IsStackGroundState.rew_symm {M : WallLift} {w K : ℕ}
    {ψ : (Fin K → Fin w → M.Sym) → ℂ} (hψ : IsStackGroundState M w K ψ)
    (S : Fin K → Fin w → M.Sym) (i : Fin K) (hi : i.val + 1 < K) (j : Fin w)
    (hpre : ∀ j' : Fin w, j'.val < j.val →
      (S i j').isLeft = false ∧ (S ⟨i.val + 1, hi⟩ j').isLeft = false)
    (a b : M.Sym) (hrew : M.rew a b (S i j) (S ⟨i.val + 1, hi⟩ j) = true) :
    ψ S = ψ (fun k t =>
      if k = i ∧ t = j then a
      else if k = ⟨i.val + 1, hi⟩ ∧ t = j then b
      else S k t) := by
  let i1 : Fin K := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  let S' : Fin K → Fin w → M.Sym := fun k t =>
    if k = i ∧ t = j then a else if k = i1 ∧ t = j then b else S k t
  have hpre' : ∀ j' : Fin w, j'.val < j.val →
      (S' i j').isLeft = false ∧ (S' i1 j').isLeft = false := by
    intro j' hj'
    have hnej : j' ≠ j := by intro e; subst e; omega
    simpa [S', hnej] using hpre j' hj'
  have hrew' : M.rew (S' i j) (S' i1 j) (S i j) (S i1 j) = true := by
    simpa [S', hne.symm] using hrew
  have heq := hψ.2.2.2 S' i hi j hpre' (S i j) (S i1 j) hrew'
  have hback : (fun k t =>
      if k = i ∧ t = j then S i j else if k = i1 ∧ t = j then S i1 j else S' k t) = S := by
    ext k t; simp only [S']; split_ifs with h1 h2
    · rw [h1.1, h1.2]
    · rw [h2.1, h2.2]
    · rfl
  rw [hback] at heq
  exact heq.symm

/-- Base `w = 0` lower bound: `K = 1` admits a stack ground state. -/
lemma exists_stackGroundState_zero (M : WallLift) :
    ∃ ψ, IsStackGroundState M 0 1 ψ := by
  refine ⟨fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congr_fun h0 (fun _ j => Fin.elim0 j)
    simp at this
  · intro _ i hi; omega
  · intro _ _ _ j; exact Fin.elim0 j
  · intro _ _ _ j; exact Fin.elim0 j

/-- Base `w = 0` upper bound: every `K ≥ 2` is frustrated (`h_0` cutoff `= 2`). -/
lemma not_exists_stackGroundState_zero (M : WallLift) {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ ψ, IsStackGroundState M 0 K ψ := by
  rintro ⟨ψ, hne, hall, _, _⟩
  apply hne
  funext S
  exact hall S ⟨0, by omega⟩ (by dsimp; omega) (fun j => Fin.elim0 j)

/-- **Stack Oracle Lower Bound**: iterating `M.HasPeriodicGS f` across `w` slots yields a
    stack ground state of length `K ≥ f^[w] 1` (with `1 ≤ K`). -/
theorem exists_stackGroundState_of_hasPeriodicGS {M : WallLift} {f : ℕ → ℕ}
    (hL : M.HasPeriodicGS f) (_hf1 : ∀ n, 1 ≤ n → 1 ≤ f n) (hfMono : Monotone f) :
    ∀ w : ℕ, ∃ K : ℕ, 1 ≤ K ∧ f^[w] 1 ≤ K ∧ ∃ ψ, IsStackGroundState M w K ψ := by
  intro w
  induction w with
  | zero =>
    exact ⟨1, le_rfl, le_rfl, exists_stackGroundState_zero M⟩
  | succ w ih =>
    classical
    obtain ⟨K_in, hKin_pos, hKin_ge, ψ_in, hψ_in⟩ := ih
    obtain ⟨K_out, hKout_pos, hLen_ge, φ, hφ⟩ := hL K_in hKin_pos
    let L := K_out * (K_in + 1) - 1
    have hL_pos : 1 ≤ L := by
      have hmul : 1 * (1 + 1) ≤ K_out * (K_in + 1) :=
        Nat.mul_le_mul hKout_pos (by omega)
      dsimp [L]; omega
    have hL_ge : f^[w + 1] 1 ≤ L := by
      rw [Function.iterate_succ_apply']
      exact le_trans (hfMono hKin_ge) hLen_ge
    have hblk_lt : ∀ (b : Fin K_out) (t : Fin K_in), b.val * (K_in + 1) + t.val < L := by
      intro b t
      have hb : b.val + 1 ≤ K_out := b.isLt
      have ht : t.val < K_in := t.isLt
      have hmul : (b.val + 1) * (K_in + 1) ≤ K_out * (K_in + 1) := Nat.mul_le_mul_right _ hb
      have hexp : (b.val + 1) * (K_in + 1) = b.val * (K_in + 1) + K_in + 1 := by ring
      dsimp [L]; omega
    let ψ : (Fin L → Fin (w + 1) → M.Sym) → ℂ := fun S =>
      if ∀ i : Fin L, (S i 0).isLeft = periodicMask K_in K_out i then
        φ (fun i => S i 0) *
          ∏ b : Fin K_out, ψ_in (fun t : Fin K_in => fun j : Fin w =>
            S ⟨b.val * (K_in + 1) + t.val, hblk_lt b t⟩ j.succ)
      else 0
    refine ⟨L, hL_pos, hL_ge, ψ, ?_, ?_, ?_, ?_⟩
    · -- Nonzero
      have hz_ex : ∃ z₀ : Fin L → M.Sym, φ z₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ.1 (funext hall)
      have hS_ex : ∃ S_in : Fin K_in → Fin w → M.Sym, ψ_in S_in ≠ 0 := by
        by_contra hall; push Not at hall; exact hψ_in.1 (funext hall)
      rcases hz_ex with ⟨z₀, hz₀⟩
      rcases hS_ex with ⟨S_in, hSin⟩
      let S₀ : Fin L → Fin (w + 1) → M.Sym := fun i t =>
        Fin.cases (z₀ i) (fun j =>
          if hm : i.val % (K_in + 1) < K_in then S_in ⟨i.val % (K_in + 1), hm⟩ j
          else z₀ i) t
      intro h0
      have hval := congr_fun h0 S₀
      have hmask₀ : ∀ i : Fin L, (S₀ i 0).isLeft = periodicMask K_in K_out i := fun i =>
        hφ.2.1 z₀ hz₀ i
      simp only [ψ, Pi.zero_apply, hmask₀, implies_true, ↓reduceIte] at hval
      have hz_eq : (fun i : Fin L => S₀ i 0) = z₀ := rfl
      have hblk_eq : ∀ b : Fin K_out,
          (fun (t : Fin K_in) (j : Fin w) => S₀ ⟨b.val * (K_in + 1) + t.val, hblk_lt b t⟩ j.succ) =
            S_in := by
        intro b; ext t j
        have hmod : (b.val * (K_in + 1) + t.val) % (K_in + 1) = t.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
        have hm : (b.val * (K_in + 1) + t.val) % (K_in + 1) < K_in := by rw [hmod]; exact t.isLt
        simp only [S₀, Fin.cases_succ, hm, ↓reduceDIte]
        congr 1; exact Fin.ext hmod
      rw [hz_eq] at hval
      simp_rw [hblk_eq] at hval
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hval
      rcases mul_eq_zero.mp hval with h1 | h2
      · exact hz₀ h1
      · exact hSin (eq_zero_of_pow_eq_zero h2)
    · -- Clause 1: all-body kill
      intro S i hi hall
      simp only [ψ]
      split_ifs with hmask
      · let i1 : Fin L := ⟨i.val + 1, hi⟩
        have hmi : periodicMask K_in K_out i = false := by
          rw [← hmask i]; exact (hall 0).1
        have hmi1 : periodicMask K_in K_out i1 = false := by
          rw [← hmask i1]; exact (hall 0).2
        have hi_lt : i.val % (K_in + 1) < K_in := by
          simp only [periodicMask, decide_eq_false_iff_not] at hmi
          have := Nat.mod_lt i.val (show 0 < K_in + 1 by omega); omega
        have hr1_lt : i.val % (K_in + 1) + 1 < K_in := by
          by_contra hge
          have heq : i.val % (K_in + 1) + 1 = K_in := by omega
          have hmod1 : (i.val + 1) % (K_in + 1) = K_in := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < K_in + 1 by omega), heq,
              Nat.mod_eq_of_lt (show K_in < K_in + 1 by omega)]
          simp only [periodicMask, i1, hmod1, decide_true] at hmi1
          cases hmi1
        have hb0_lt : i.val / (K_in + 1) < K_out := by
          have hlt : i.val < (K_in + 1) * K_out := by
            have h1 : i.val < K_out * (K_in + 1) - 1 := i.isLt
            have h2 : K_out * (K_in + 1) = (K_in + 1) * K_out := mul_comm _ _
            omega
          exact Nat.div_lt_of_lt_mul hlt
        let b₀ : Fin K_out := ⟨i.val / (K_in + 1), hb0_lt⟩
        let r₀ : Fin K_in := ⟨i.val % (K_in + 1), hi_lt⟩
        have hi_eq : (⟨b₀.val * (K_in + 1) + r₀.val, hblk_lt b₀ r₀⟩ : Fin L) = i :=
          Fin.ext (by dsimp [b₀, r₀]; have := Nat.div_add_mod i.val (K_in + 1); linarith)
        have hi1_eq : (⟨b₀.val * (K_in + 1) + (r₀.val + 1), hblk_lt b₀ ⟨r₀.val + 1, hr1_lt⟩⟩ : Fin L) = i1 :=
          Fin.ext (by dsimp [b₀, r₀, i1]; have := Nat.div_add_mod i.val (K_in + 1); linarith)
        have hzero : ψ_in (fun t j => S ⟨b₀.val * (K_in + 1) + t.val, hblk_lt b₀ t⟩ j.succ) = 0 := by
          apply hψ_in.2.1 _ r₀ hr1_lt
          intro j
          simpa [hi_eq, hi1_eq] using hall j.succ
        rw [Finset.prod_eq_zero (Finset.mem_univ b₀) hzero, mul_zero]
      · rfl
    · -- Clause 2: allowed
      intro S i hi j hpre hforb
      simp only [ψ]
      split_ifs with hmask
      · refine Fin.cases ?_ ?_ j hpre hforb
        · -- j = 0
          intro _ hforb0
          have hz0 : φ (fun k => S k 0) = 0 := hφ.2.2.1 (fun k => S k 0) i hi hforb0
          rw [hz0, zero_mul]
        · -- j = j'.succ
          intro j' hpre' hforb'
          let i1 : Fin L := ⟨i.val + 1, hi⟩
          have h0_body : (S i 0).isLeft = false ∧ (S i1 0).isLeft = false :=
            hpre' 0 (Nat.zero_lt_succ _)
          have hmi : periodicMask K_in K_out i = false := by rw [← hmask i]; exact h0_body.1
          have hmi1 : periodicMask K_in K_out i1 = false := by rw [← hmask i1]; exact h0_body.2
          have hi_lt : i.val % (K_in + 1) < K_in := by
            simp only [periodicMask, decide_eq_false_iff_not] at hmi
            have := Nat.mod_lt i.val (show 0 < K_in + 1 by omega); omega
          have hr1_lt : i.val % (K_in + 1) + 1 < K_in := by
            by_contra hge
            have heq : i.val % (K_in + 1) + 1 = K_in := by omega
            have hmod1 : (i.val + 1) % (K_in + 1) = K_in := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < K_in + 1 by omega), heq,
                Nat.mod_eq_of_lt (show K_in < K_in + 1 by omega)]
            simp only [periodicMask, i1, hmod1, decide_true] at hmi1
            cases hmi1
          have hb0_lt : i.val / (K_in + 1) < K_out := by
            have hlt : i.val < (K_in + 1) * K_out := by
              have h1 : i.val < K_out * (K_in + 1) - 1 := i.isLt
              have h2 : K_out * (K_in + 1) = (K_in + 1) * K_out := mul_comm _ _
              omega
            exact Nat.div_lt_of_lt_mul hlt
          let b₀ : Fin K_out := ⟨i.val / (K_in + 1), hb0_lt⟩
          let r₀ : Fin K_in := ⟨i.val % (K_in + 1), hi_lt⟩
          have hi_eq : (⟨b₀.val * (K_in + 1) + r₀.val, hblk_lt b₀ r₀⟩ : Fin L) = i :=
            Fin.ext (by dsimp [b₀, r₀]; have := Nat.div_add_mod i.val (K_in + 1); linarith)
          have hi1_eq : (⟨b₀.val * (K_in + 1) + (r₀.val + 1), hblk_lt b₀ ⟨r₀.val + 1, hr1_lt⟩⟩ : Fin L) = i1 :=
            Fin.ext (by dsimp [b₀, r₀, i1]; have := Nat.div_add_mod i.val (K_in + 1); linarith)
          have hzero : ψ_in (fun t u => S ⟨b₀.val * (K_in + 1) + t.val, hblk_lt b₀ t⟩ u.succ) = 0 := by
            apply hψ_in.2.2.1 _ r₀ hr1_lt j'
            · intro u hu
              simpa [hi_eq, hi1_eq] using hpre' u.succ (Nat.succ_lt_succ hu)
            · simpa [hi_eq, hi1_eq] using hforb'
          rw [Finset.prod_eq_zero (Finset.mem_univ b₀) hzero, mul_zero]
      · rfl
    · -- Clause 3: rewrite
      intro S i hi j hpre c d' hrew
      let i1 : Fin L := ⟨i.val + 1, hi⟩
      refine Fin.cases ?_ ?_ j hpre hrew
      · -- j = 0
        intro _ hrew0
        have hpres := M.hWallPres _ _ _ _ hrew0
        let S' : Fin L → Fin (w + 1) → M.Sym := fun k t =>
          if k = i ∧ t = 0 then c else if k = i1 ∧ t = 0 then d' else S k t
        have hmask_iff : (∀ k : Fin L, (S k 0).isLeft = periodicMask K_in K_out k) ↔
            (∀ k : Fin L, (S' k 0).isLeft = periodicMask K_in K_out k) := by
          constructor <;> intro hall k
          · have hk := hall k; simp only [S', and_true]
            split_ifs with h1 h2
            · subst h1; rw [← hpres.1]; exact hk
            · subst h2; rw [← hpres.2]; exact hk
            · exact hk
          · have hk := hall k; simp only [S', and_true] at hk
            split_ifs at hk with h1 h2
            · subst h1; rw [hpres.1]; exact hk
            · subst h2; rw [hpres.2]; exact hk
            · exact hk
        change ψ S = ψ S'
        simp only [ψ]
        by_cases hmask : ∀ k : Fin L, (S k 0).isLeft = periodicMask K_in K_out k
        · have hmask' := hmask_iff.mp hmask
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmask),
            ite_eq_left_of_eq_true _ _ (eq_true hmask')]
          congr 1
          · have hφ_eq := hφ.2.2.2 (fun k => S k 0) i hi c d' hrew0
            convert hφ_eq using 2
            ext k; simp only [S', and_true]; rfl
          · refine Finset.prod_congr rfl fun b _ => ?_
            congr 1; ext t u; simp [S']
        · have hmask' : ¬ ∀ k : Fin L, (S' k 0).isLeft = periodicMask K_in K_out k :=
            fun h => hmask (hmask_iff.mpr h)
          simp [hmask, hmask']
      · -- j = j'.succ
        intro j' hpre' hrew'
        let S' : Fin L → Fin (w + 1) → M.Sym := fun k t =>
          if k = i ∧ t = j'.succ then c else if k = i1 ∧ t = j'.succ then d' else S k t
        have h0_eq : ∀ k : Fin L, S' k 0 = S k 0 := by
          intro k
          have hne0 : (0 : Fin (w + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp [S', hne0]
        change ψ S = ψ S'
        simp only [ψ, h0_eq]
        by_cases hmask : ∀ k : Fin L, (S k 0).isLeft = periodicMask K_in K_out k
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hmask),
            ite_eq_left_of_eq_true _ _ (eq_true hmask)]
          congr 1
          have h0_body : (S i 0).isLeft = false ∧ (S i1 0).isLeft = false :=
            hpre' 0 (Nat.zero_lt_succ _)
          have hmi : periodicMask K_in K_out i = false := by rw [← hmask i]; exact h0_body.1
          have hmi1 : periodicMask K_in K_out i1 = false := by rw [← hmask i1]; exact h0_body.2
          have hi_lt : i.val % (K_in + 1) < K_in := by
            simp only [periodicMask, decide_eq_false_iff_not] at hmi
            have := Nat.mod_lt i.val (show 0 < K_in + 1 by omega); omega
          have hr1_lt : i.val % (K_in + 1) + 1 < K_in := by
            by_contra hge
            have heq : i.val % (K_in + 1) + 1 = K_in := by omega
            have hmod1 : (i.val + 1) % (K_in + 1) = K_in := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < K_in + 1 by omega), heq,
                Nat.mod_eq_of_lt (show K_in < K_in + 1 by omega)]
            simp only [periodicMask, i1, hmod1, decide_true] at hmi1
            cases hmi1
          have hb0_lt : i.val / (K_in + 1) < K_out := by
            have hlt : i.val < (K_in + 1) * K_out := by
              have h1 : i.val < K_out * (K_in + 1) - 1 := i.isLt
              have h2 : K_out * (K_in + 1) = (K_in + 1) * K_out := mul_comm _ _
              omega
            exact Nat.div_lt_of_lt_mul hlt
          let b₀ : Fin K_out := ⟨i.val / (K_in + 1), hb0_lt⟩
          let r₀ : Fin K_in := ⟨i.val % (K_in + 1), hi_lt⟩
          have hi_eq : (⟨b₀.val * (K_in + 1) + r₀.val, hblk_lt b₀ r₀⟩ : Fin L) = i :=
            Fin.ext (by dsimp [b₀, r₀]; have := Nat.div_add_mod i.val (K_in + 1); linarith)
          have hi1_eq : (⟨b₀.val * (K_in + 1) + (r₀.val + 1), hblk_lt b₀ ⟨r₀.val + 1, hr1_lt⟩⟩ : Fin L) = i1 :=
            Fin.ext (by dsimp [b₀, r₀, i1]; have := Nat.div_add_mod i.val (K_in + 1); linarith)
          refine Finset.prod_congr rfl fun b _ => ?_
          by_cases hbb : b = b₀
          · subst hbb
            have hrew_blk := hψ_in.2.2.2
              (fun t u => S ⟨b₀.val * (K_in + 1) + t.val, hblk_lt b₀ t⟩ u.succ) r₀ hr1_lt j'
              (fun u hu => by simpa [hi_eq, hi1_eq] using hpre' u.succ (Nat.succ_lt_succ hu))
              c d' (by simpa [hi_eq, hi1_eq] using hrew')
            convert hrew_blk using 2
            ext t u
            simp only [S']
            have h1_iff : (⟨b₀.val * (K_in + 1) + t.val, hblk_lt b₀ t⟩ : Fin L) = i ↔ t = r₀ := by
              constructor
              · intro e; apply Fin.ext; have hv := congr_arg Fin.val e; dsimp at hv
                have hv' := congr_arg Fin.val hi_eq; dsimp at hv'; omega
              · intro e; subst e; exact hi_eq
            have h2_iff : (⟨b₀.val * (K_in + 1) + t.val, hblk_lt b₀ t⟩ : Fin L) = i1 ↔
                t = ⟨r₀.val + 1, hr1_lt⟩ := by
              constructor
              · intro e; apply Fin.ext; have hv := congr_arg Fin.val e; dsimp at hv
                have hv' := congr_arg Fin.val hi1_eq; dsimp at hv' ⊢; omega
              · intro e; subst e; exact hi1_eq
            have hu_iff : u.succ = j'.succ ↔ u = j' := Fin.succ_inj
            simp only [h1_iff, h2_iff, hu_iff]
          · congr 1; ext t u; simp only [S']
            have hne1 : (⟨b.val * (K_in + 1) + t.val, hblk_lt b t⟩ : Fin L) ≠ i := by
              intro e; apply hbb; apply Fin.ext
              have hv := congr_arg Fin.val e; dsimp at hv
              have hdiv : (b.val * (K_in + 1) + t.val) / (K_in + 1) = b.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt (by have := t.isLt; omega), zero_add]
              dsimp [b₀]; rw [← hv, hdiv]
            have hne2 : (⟨b.val * (K_in + 1) + t.val, hblk_lt b t⟩ : Fin L) ≠ i1 := by
              intro e; apply hbb; apply Fin.ext
              have hv := congr_arg Fin.val e; dsimp at hv
              have hdiv : (b.val * (K_in + 1) + t.val) / (K_in + 1) = b.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt (by have := t.isLt; omega), zero_add]
              have hdiv1 : i1.val / (K_in + 1) = b₀.val := by
                have hv1 := congr_arg Fin.val hi1_eq; dsimp at hv1
                rw [← hv1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt (by omega), zero_add]
              rw [← hdiv1, ← hv, hdiv]
            simp [hne1, hne2]
        · simp [hmask]

/-- **Stack Oracle Upper Bound**: iterating `M.FrustOfBoundedRuns U` across `w` slots yields
    exact frustration of `IsStackGroundState M w K` for every `K ≥ U^[w] 2`. -/
theorem not_exists_stackGroundState_of_frustOfBoundedRuns {M : WallLift} {U : ℕ → ℕ}
    (hU : M.FrustOfBoundedRuns U) (hU2 : ∀ n, 1 ≤ n → 2 ≤ U n) (hUMono : Monotone U) :
    ∀ w K : ℕ, U^[w] 2 ≤ K → ¬ ∃ ψ, IsStackGroundState M w K ψ := by
  intro w
  induction w with
  | zero =>
    intro K hK
    exact not_exists_stackGroundState_zero M hK
  | succ w ih =>
    classical
    intro K hK
    rintro ⟨ψ, hψ_ne, hψ_c1, hψ_c2, hψ_c3⟩
    have hUiter_ge2 : ∀ n : ℕ, 2 ≤ U^[n] 2 := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        exact hU2 _ (by omega)
    let U_in := U^[w] 2
    have hUin_ge2 : 2 ≤ U_in := hUiter_ge2 w
    have hS0_ex : ∃ S₀ : Fin K → Fin (w + 1) → M.Sym, ψ S₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ_ne (funext hall)
    rcases hS0_ex with ⟨S₀, hS₀⟩
    let mask : Fin K → Bool := fun i => (S₀ i 0).isLeft
    -- Step 1: `mask` cannot have `U_in` consecutive `false` (body) sites!
    have hno_run : ∀ start : ℕ, (hst : start + U_in ≤ K) →
        ∃ off : Fin U_in, mask ⟨start + off.val, by have := off.isLt; omega⟩ = true := by
      intro start hst
      by_contra hall
      push Not at hall
      have hbody : ∀ off : Fin U_in, mask ⟨start + off.val, by have := off.isLt; omega⟩ = false := by
        intro off
        cases hm : mask ⟨start + off.val, by have := off.isLt; omega⟩
        · rfl
        · exact absurd hm (hall off)
      let embed (T : Fin U_in → Fin w → M.Sym) : Fin K → Fin (w + 1) → M.Sym := fun k t =>
        if hk : start ≤ k.val ∧ k.val < start + U_in then
          Fin.cases (S₀ k 0) (fun j => T ⟨k.val - start, by omega⟩ j) t
        else S₀ k t
      let ψ_sub : (Fin U_in → Fin w → M.Sym) → ℂ := fun T => ψ (embed T)
      apply ih U_in le_rfl
      refine ⟨ψ_sub, ?_, ?_, ?_, ?_⟩
      · intro h0
        let T₀ : Fin U_in → Fin w → M.Sym := fun off j =>
          S₀ ⟨start + off.val, by have := off.isLt; omega⟩ j.succ
        have heq : embed T₀ = S₀ := by
          ext k t; simp only [embed]
          split_ifs with hk
          · refine Fin.cases rfl (fun j => ?_) t
            simp only [Fin.cases_succ, T₀]
            congr 1; exact Fin.ext (by dsimp; omega)
          · rfl
        exact hS₀ (by simpa [ψ_sub, heq] using congr_fun h0 T₀)
      · intro T off hoff hallT
        let i : Fin K := ⟨start + off.val, by omega⟩
        have hi : i.val + 1 < K := by dsimp [i]; omega
        apply hψ_c1 (embed T) i hi
        intro t
        refine Fin.cases ?_ ?_ t
        · have h1 : embed T i 0 = S₀ i 0 := by
            have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
            simp [embed, hk]
          have h2 : embed T ⟨i.val + 1, hi⟩ 0 = S₀ ⟨i.val + 1, hi⟩ 0 := by
            have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
            simp [embed, hk]
          rw [h1, h2]
          have hidx1 : (⟨start + (off.val + 1), by omega⟩ : Fin K) = ⟨i.val + 1, hi⟩ :=
            Fin.ext (by dsimp [i]; omega)
          exact ⟨hbody off, by have := hbody ⟨off.val + 1, hoff⟩; dsimp [mask] at this; rwa [hidx1] at this⟩
        · intro j
          have h1 : embed T i j.succ = T off j := by
            have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
            simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
            congr 1; exact Fin.ext (by dsimp [i]; omega)
          have h2 : embed T ⟨i.val + 1, hi⟩ j.succ = T ⟨off.val + 1, hoff⟩ j := by
            have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
            simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
            congr 1; exact Fin.ext (by dsimp [i]; omega)
          rw [h1, h2]; exact hallT j
      · intro T off hoff j hpre hforb
        let i : Fin K := ⟨start + off.val, by omega⟩
        have hi : i.val + 1 < K := by dsimp [i]; omega
        have h1 : embed T i j.succ = T off j := by
          have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
          simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
          congr 1; exact Fin.ext (by dsimp [i]; omega)
        have h2 : embed T ⟨i.val + 1, hi⟩ j.succ = T ⟨off.val + 1, hoff⟩ j := by
          have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
          simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
          congr 1; exact Fin.ext (by dsimp [i]; omega)
        apply hψ_c2 (embed T) i hi j.succ
        · intro t ht
          refine Fin.cases ?_ ?_ t ht
          · intro _
            have h01 : embed T i 0 = S₀ i 0 := by
              have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
              simp [embed, hk]
            have h02 : embed T ⟨i.val + 1, hi⟩ 0 = S₀ ⟨i.val + 1, hi⟩ 0 := by
              have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
              simp [embed, hk]
            rw [h01, h02]
            have hidx1 : (⟨start + (off.val + 1), by omega⟩ : Fin K) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (by dsimp [i]; omega)
            exact ⟨hbody off, by have := hbody ⟨off.val + 1, hoff⟩; dsimp [mask] at this; rwa [hidx1] at this⟩
          · intro j' hj'
            have hj1 : embed T i j'.succ = T off j' := by
              have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
              simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
              congr 1; exact Fin.ext (by dsimp [i]; omega)
            have hj2 : embed T ⟨i.val + 1, hi⟩ j'.succ = T ⟨off.val + 1, hoff⟩ j' := by
              have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
              simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
              congr 1; exact Fin.ext (by dsimp [i]; omega)
            rw [hj1, hj2]; exact hpre j' (Nat.lt_of_succ_lt_succ hj')
        · rw [h1, h2]; exact hforb
      · intro T off hoff j hpre c d' hrew
        let i : Fin K := ⟨start + off.val, by omega⟩
        have hi : i.val + 1 < K := by dsimp [i]; omega
        have h1 : embed T i j.succ = T off j := by
          have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
          simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
          congr 1; exact Fin.ext (by dsimp [i]; omega)
        have h2 : embed T ⟨i.val + 1, hi⟩ j.succ = T ⟨off.val + 1, hoff⟩ j := by
          have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
          simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
          congr 1; exact Fin.ext (by dsimp [i]; omega)
        have heq := hψ_c3 (embed T) i hi j.succ (fun t ht => by
          refine Fin.cases ?_ ?_ t ht
          · intro _
            have h01 : embed T i 0 = S₀ i 0 := by
              have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
              simp [embed, hk]
            have h02 : embed T ⟨i.val + 1, hi⟩ 0 = S₀ ⟨i.val + 1, hi⟩ 0 := by
              have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
              simp [embed, hk]
            rw [h01, h02]
            have hidx1 : (⟨start + (off.val + 1), by omega⟩ : Fin K) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (by dsimp [i]; omega)
            exact ⟨hbody off, by have := hbody ⟨off.val + 1, hoff⟩; dsimp [mask] at this; rwa [hidx1] at this⟩
          · intro j' hj'
            have hj1 : embed T i j'.succ = T off j' := by
              have hk : start ≤ i.val ∧ i.val < start + U_in := by dsimp [i]; omega
              simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
              congr 1; exact Fin.ext (by dsimp [i]; omega)
            have hj2 : embed T ⟨i.val + 1, hi⟩ j'.succ = T ⟨off.val + 1, hoff⟩ j' := by
              have hk : start ≤ i.val + 1 ∧ i.val + 1 < start + U_in := by dsimp [i]; omega
              simp only [embed, hk, and_self, ↓reduceDIte, Fin.cases_succ]
              congr 1; exact Fin.ext (by dsimp [i]; omega)
            rw [hj1, hj2]; exact hpre j' (Nat.lt_of_succ_lt_succ hj')) c d' (by rw [h1, h2]; exact hrew)
        dsimp only [ψ_sub]
        rw [heq]; congr 1; ext k t
        simp only [embed]
        by_cases hk : start ≤ k.val ∧ k.val < start + U_in
        · simp only [hk, and_self, ↓reduceDIte]
          refine Fin.cases ?_ ?_ t
          · have hne0 : (0 : Fin (w + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [hne0]
          · intro u
            simp only [Fin.cases_succ]
            have hki : k = i ↔ (⟨k.val - start, by omega⟩ : Fin U_in) = off := by
              constructor
              · intro e; apply Fin.ext; have hv := congr_arg Fin.val e; dsimp [i] at hv ⊢; omega
              · intro e; apply Fin.ext; have hv := congr_arg Fin.val e; dsimp [i] at hv ⊢; omega
            have hki1 : k = ⟨i.val + 1, hi⟩ ↔
                (⟨k.val - start, by omega⟩ : Fin U_in) = ⟨off.val + 1, hoff⟩ := by
              constructor
              · intro e; apply Fin.ext; have hv := congr_arg Fin.val e; dsimp [i] at hv ⊢; omega
              · intro e; apply Fin.ext; have hv := congr_arg Fin.val e; dsimp [i] at hv ⊢; omega
            have huj : u.succ = j.succ ↔ u = j := Fin.succ_inj
            simp only [hki, hki1, huj]
        · have hne1 : k ≠ i := by intro e; subst e; apply hk; dsimp [i]; omega
          have hne2 : k ≠ ⟨i.val + 1, hi⟩ := by intro e; subst e; apply hk; dsimp [i]; omega
          simp [hk, hne1, hne2]
    -- Step 2: Fix slots `1 .. w` to `S₀` to obtain a nonzero `M.IsGroundState K mask φ`!
    let φ : (Fin K → M.Sym) → ℂ := fun z =>
      if ∀ k : Fin K, (z k).isLeft = mask k then
        ψ (fun k t => Fin.cases (z k) (fun j => S₀ k j.succ) t)
      else 0
    have hK_ge : U (U_in - 1) ≤ K := by
      have h1 : U (U_in - 1) ≤ U U_in := hUMono (Nat.sub_le U_in 1)
      rw [Function.iterate_succ_apply'] at hK
      exact le_trans h1 hK
    have hUin_eq : U_in - 1 + 1 = U_in := by omega
    apply hU (U_in - 1) (by omega) K hK_ge mask (fun start hst => by
      rw [hUin_eq] at hst
      obtain ⟨off, hoff⟩ := hno_run start hst
      exact ⟨⟨off.val, by omega⟩, hoff⟩)
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hv := congr_fun h0 (fun k => S₀ k 0)
      have heq : (fun k t => Fin.cases (S₀ k 0) (fun j => S₀ k j.succ) t) = S₀ := by
        ext k t; refine Fin.cases rfl (fun _ => rfl) t
      simp only [φ, mask, implies_true, ↓reduceIte, heq, Pi.zero_apply] at hv
      exact hS₀ hv
    · intro z hz k
      by_contra hne
      have hnot : ¬ ∀ j : Fin K, (z j).isLeft = mask j := fun hall => hne (hall k)
      simp [φ, hnot] at hz
    · intro z i hi hforb
      simp only [φ]
      split_ifs with hmask
      · exact hψ_c2 _ i hi 0 (fun j' hj' => by simp at hj') (by simpa using hforb)
      · rfl
    · intro z i hi c d' hrew
      let i1 : Fin K := ⟨i.val + 1, hi⟩
      let z' : Fin K → M.Sym := fun k => if k = i then c else if k = i1 then d' else z k
      have hpres := M.hWallPres _ _ _ _ hrew
      have hmask_iff : (∀ k : Fin K, (z k).isLeft = mask k) ↔
          (∀ k : Fin K, (z' k).isLeft = mask k) := by
        constructor <;> intro hall k
        · have hk := hall k; simp only [z']; split_ifs with h1 h2
          · subst h1; rw [← hpres.1]; exact hk
          · subst h2; rw [← hpres.2]; exact hk
          · exact hk
        · have hk := hall k; simp only [z'] at hk; split_ifs at hk with h1 h2
          · subst h1; rw [hpres.1]; exact hk
          · subst h2; rw [hpres.2]; exact hk
          · exact hk
      change φ z = φ z'
      simp only [φ]
      by_cases hmask : ∀ k : Fin K, (z k).isLeft = mask k
      · have hmask' := hmask_iff.mp hmask
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmask),
          ite_eq_left_of_eq_true _ _ (eq_true hmask')]
        have heq := hψ_c3 (fun k t => Fin.cases (z k) (fun j => S₀ k j.succ) t) i hi 0
          (fun j' hj' => by simp at hj') c d' (by simpa using hrew)
        convert heq using 2
        ext k t
        refine Fin.cases ?_ ?_ t
        · simp [z', i1]
        · intro j; simp
      · have hmask' : ¬ ∀ k : Fin K, (z' k).isLeft = mask k := fun h => hmask (hmask_iff.mpr h)
        simp [hmask, hmask']


/-! ### Part 3: Generic Mask-Decoupling Tensor Lift (`wallMaskLiftOp` & `iterWallMaskLift`) -/

/-- Lifted symbol type for `wallMaskLiftOp M hInner`: either a wall (`M.Wall`) or a body cell
    carrying an inner state `Fin d` together with a control state `M.Body`. -/
abbrev WallLiftSym (M : WallLift) (d : ℕ) : Type := M.Wall ⊕ (Fin d × M.Body)

/-- Dimension of `wallMaskLiftOp M hInner`: `M.wallCard + M.bodyCard * d`. -/
abbrev wallLiftDim (M : WallLift) (d : ℕ) : ℕ := M.wallCard + M.bodyCard * d

/-- Canonical equivalence `WallLiftSym M d ≃ Fin (wallLiftDim M d)`. -/
noncomputable def wallLiftSymEquiv (M : WallLift) (d : ℕ) :
    WallLiftSym M d ≃ Fin (wallLiftDim M d) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, wallLiftDim,
      WallLift.wallCard, WallLift.bodyCard]
    ring)

/-- Project a lifted symbol onto `M.Sym` (forgetting the inner `Fin d` coordinate). -/
def wallLiftProj {M : WallLift} {d : ℕ} : WallLiftSym M d → M.Sym
  | Sum.inl w => Sum.inl w
  | Sum.inr (_, q) => Sum.inr q

/-- Replace the `M.Sym` coordinate while preserving the inner `Fin d` track. -/
def replaceWallSym {M : WallLift} {d : ℕ} (s : WallLiftSym M d) (z : M.Sym) : WallLiftSym M d :=
  match s, z with
  | Sum.inl _, Sum.inl w => Sum.inl w
  | Sum.inr (a, _), Sum.inr q => Sum.inr (a, q)
  | _, _ => s

lemma wallLiftProj_replaceWallSym {M : WallLift} {d : ℕ} (s : WallLiftSym M d) (z : M.Sym)
    (hmask : (wallLiftProj s).isLeft = z.isLeft) :
    wallLiftProj (replaceWallSym s z) = z := by
  cases s <;> cases z <;> simp [wallLiftProj, replaceWallSym] at hmask ⊢

lemma replaceWallSym_wallLiftProj {M : WallLift} {d : ℕ} (s : WallLiftSym M d) :
    replaceWallSym s (wallLiftProj s) = s := by
  cases s <;> rfl

lemma replaceWallSym_replaceWallSym {M : WallLift} {d : ℕ} (s : WallLiftSym M d)
    (z₁ z₂ : M.Sym) (h1 : (wallLiftProj s).isLeft = z₁.isLeft) (h2 : z₁.isLeft = z₂.isLeft) :
    replaceWallSym (replaceWallSym s z₁) z₂ = replaceWallSym s z₂ := by
  cases s <;> cases z₁ <;> cases z₂ <;> simp [wallLiftProj, replaceWallSym] at h1 h2 ⊢

/-- Partial isometry embedding `Fin d × Fin d` into body-body pairs with fixed controls `(q₁, q₂)`. -/
noncomputable def wallBodyPairIso (M : WallLift) (d : ℕ) (q₁ q₂ : M.Body) :
    Matrix (Fin (wallLiftDim M d) × Fin (wallLiftDim M d)) (Fin d × Fin d) ℂ :=
  Matrix.of fun p a => by
    classical
    exact if p = (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
                  wallLiftSymEquiv M d (Sum.inr (a.2, q₂))) then 1 else 0

/-- Inner-track component of `wallMaskLiftOp M hInner`. -/
noncomputable def wallLiftInnerOp (M : WallLift) {d : ℕ} (hInner : TwoQuditOp d) :
    TwoQuditOp (wallLiftDim M d) :=
  ∑ q : M.Body × M.Body, wallBodyPairIso M d q.1 q.2 * hInner * (wallBodyPairIso M d q.1 q.2)ᴴ

/-- Forbidden-pair relation vector on `Fin (wallLiftDim M d)`. -/
noncomputable def wallLiftForbRel (M : WallLift) (d : ℕ)
    (p : WallLiftSym M d × WallLiftSym M d) : TwoQudit (wallLiftDim M d) :=
  if M.allowed (wallLiftProj p.1) (wallLiftProj p.2) = false then
    Pi.single (wallLiftSymEquiv M d p.1, wallLiftSymEquiv M d p.2) 1
  else 0

/-- Binomial rewrite relation vector on `Fin (wallLiftDim M d)` (supporting multi-valued `M.rew`). -/
noncomputable def wallLiftRewRel (M : WallLift) (d : ℕ)
    (p : (WallLiftSym M d × WallLiftSym M d) × (M.Sym × M.Sym)) : TwoQudit (wallLiftDim M d) :=
  if M.rew (wallLiftProj p.1.1) (wallLiftProj p.1.2) p.2.1 p.2.2 = true then
    Pi.single (wallLiftSymEquiv M d p.1.1, wallLiftSymEquiv M d p.1.2) 1 -
      Pi.single (wallLiftSymEquiv M d (replaceWallSym p.1.1 p.2.1),
                 wallLiftSymEquiv M d (replaceWallSym p.1.2 p.2.2)) 1
  else 0

/-- Control-track component of `wallMaskLiftOp`. -/
noncomputable def wallLiftCtrlOp (M : WallLift) (d : ℕ) : TwoQuditOp (wallLiftDim M d) :=
  (∑ p : WallLiftSym M d × WallLiftSym M d, rankOneOpQ (wallLiftForbRel M d p)) +
  (∑ p : (WallLiftSym M d × WallLiftSym M d) × (M.Sym × M.Sym), rankOneOpQ (wallLiftRewRel M d p))

/-- **Generic Mask-Decoupling Tensor Lift**: combines any PSD `hInner : TwoQuditOp d` with any
    wall-mask-preserving machine `M : WallLift`. -/
noncomputable def wallMaskLiftOp (M : WallLift) {d : ℕ} (hInner : TwoQuditOp d) :
    TwoQuditOp (wallLiftDim M d) :=
  wallLiftInnerOp M hInner + wallLiftCtrlOp M d

lemma posSemidef_wallLiftInnerOp (M : WallLift) {d : ℕ} {hInner : TwoQuditOp d}
    (hh : hInner.PosSemidef) : (wallLiftInnerOp M hInner).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (M.Body × M.Body)),
      (∑ q ∈ s, wallBodyPairIso M d q.1 q.2 * hInner * (wallBodyPairIso M d q.1 q.2)ᴴ).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp (wallLiftDim M d)).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hh.mul_mul_conjTranspose_same (wallBodyPairIso M d a.1 a.2)).add ih
  exact hgen Finset.univ

lemma posSemidef_wallLiftCtrlOp (M : WallLift) (d : ℕ) : (wallLiftCtrlOp M d).PosSemidef :=
  (posSemidef_sum_rankOne_ac _).add (posSemidef_sum_rankOne_ac _)

theorem posSemidef_wallMaskLiftOp (M : WallLift) {d : ℕ} {hInner : TwoQuditOp d}
    (hh : hInner.PosSemidef) : (wallMaskLiftOp M hInner).PosSemidef :=
  (posSemidef_wallLiftInnerOp M hh).add (posSemidef_wallLiftCtrlOp M d)

lemma mem_opKerQ_wallLiftInnerOp_iff (M : WallLift) {d : ℕ} {hInner : TwoQuditOp d}
    (hh : hInner.PosSemidef) (v : TwoQudit (wallLiftDim M d)) :
    v ∈ opKerQ (wallLiftInnerOp M hInner) ↔
      ∀ q₁ q₂ : M.Body,
        (fun a : Fin d × Fin d =>
          v (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))) ∈ opKerQ hInner := by
  classical
  have hpsd := posSemidef_wallLiftInnerOp M hh
  change wallLiftInnerOp M hInner *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hterm : ∀ q : M.Body × M.Body,
      star v ⬝ᵥ ((wallBodyPairIso M d q.1 q.2 * hInner * (wallBodyPairIso M d q.1 q.2)ᴴ) *ᵥ v) =
        star (fun a : Fin d × Fin d =>
          v (wallLiftSymEquiv M d (Sum.inr (a.1, q.1)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q.2)))) ⬝ᵥ
          (hInner *ᵥ (fun a : Fin d × Fin d =>
            v (wallLiftSymEquiv M d (Sum.inr (a.1, q.1)),
               wallLiftSymEquiv M d (Sum.inr (a.2, q.2))))) := by
    intro ⟨q₁, q₂⟩
    have hPv : (wallBodyPairIso M d q₁ q₂)ᴴ *ᵥ v =
        fun a : Fin d × Fin d =>
          v (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q₂))) := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, wallBodyPairIso, Matrix.of_apply]
      rw [Finset.sum_eq_single (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
                                wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))]
      · simp
      · intro p _ hp; simp [hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
    simp only [dotProduct, Matrix.mulVec, wallBodyPairIso, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
                              wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))]
    · simp
    · intro p _ hp; simp [hp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hexp : star v ⬝ᵥ (wallLiftInnerOp M hInner *ᵥ v) =
      ∑ q : M.Body × M.Body,
        star (fun a : Fin d × Fin d =>
          v (wallLiftSymEquiv M d (Sum.inr (a.1, q.1)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q.2)))) ⬝ᵥ
          (hInner *ᵥ (fun a : Fin d × Fin d =>
            v (wallLiftSymEquiv M d (Sum.inr (a.1, q.1)),
               wallLiftSymEquiv M d (Sum.inr (a.2, q.2))))) := by
    simp only [wallLiftInnerOp, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun q _ => hterm q
  rw [hexp, sum_posSemidef_quad_eq_zero_iff_ac hh]
  exact ⟨fun h q₁ q₂ => h (q₁, q₂), fun h q => h q.1 q.2⟩

lemma mem_opKerQ_wallMaskLiftOp_iff (M : WallLift) {d : ℕ} {hInner : TwoQuditOp d}
    (hh : hInner.PosSemidef) (v : TwoQudit (wallLiftDim M d)) :
    v ∈ opKerQ (wallMaskLiftOp M hInner) ↔
      (∀ q₁ q₂ : M.Body,
        (fun a : Fin d × Fin d =>
          v (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))) ∈ opKerQ hInner) ∧
      (∀ s₁ s₂ : WallLiftSym M d, M.allowed (wallLiftProj s₁) (wallLiftProj s₂) = false →
        v (wallLiftSymEquiv M d s₁, wallLiftSymEquiv M d s₂) = 0) ∧
      (∀ s₁ s₂ : WallLiftSym M d, ∀ c d' : M.Sym,
        M.rew (wallLiftProj s₁) (wallLiftProj s₂) c d' = true →
        v (wallLiftSymEquiv M d s₁, wallLiftSymEquiv M d s₂) =
          v (wallLiftSymEquiv M d (replaceWallSym s₁ c),
             wallLiftSymEquiv M d (replaceWallSym s₂ d'))) := by
  rw [wallMaskLiftOp,
    mem_opKerQ_add_iff_ac (posSemidef_wallLiftInnerOp M hh) (posSemidef_wallLiftCtrlOp M d),
    mem_opKerQ_wallLiftInnerOp_iff M hh, wallLiftCtrlOp,
    mem_opKerQ_add_iff_ac (posSemidef_sum_rankOne_ac _) (posSemidef_sum_rankOne_ac _),
    mem_opKerQ_sum_rankOne_iff_ac, mem_opKerQ_sum_rankOne_iff_ac]
  refine ⟨?_, ?_⟩
  · rintro ⟨hIn, hF, hR⟩
    refine ⟨hIn, fun s₁ s₂ hforb => ?_, fun s₁ s₂ c d' hrew => ?_⟩
    · have h0 := hF (s₁, s₂)
      simpa [wallLiftForbRel, hforb, star_pi_single_dot_ac] using h0
    · have h0 := hR ((s₁, s₂), (c, d'))
      simp only [wallLiftRewRel, hrew, ↓reduceIte, star_sub, sub_dotProduct,
        star_pi_single_dot_ac] at h0
      exact sub_eq_zero.mp h0
  · rintro ⟨hIn, hF, hR⟩
    refine ⟨hIn, fun ⟨s₁, s₂⟩ => ?_, fun ⟨⟨s₁, s₂⟩, ⟨c, d'⟩⟩ => ?_⟩
    · simp only [wallLiftForbRel]
      split_ifs with hforb
      · rw [star_pi_single_dot_ac]; exact hF s₁ s₂ hforb
      · simp
    · simp only [wallLiftRewRel]
      split_ifs with hrew
      · simp only [star_sub, sub_dotProduct, star_pi_single_dot_ac]
        exact sub_eq_zero.mpr (hR s₁ s₂ c d' hrew)
      · simp

/-- **Generic Mask-Decoupling Lower Bound**: if `hInner` is FF at width `w` and `M` has a
    nonzero ground state on `periodicMask w K`, then `wallMaskLiftOp M hInner` is FF at length
    `K * (w + 1) - 1`. -/
theorem isFF1DOpenQ_wallMaskLiftOp_of_periodicMask (M : WallLift) {d w K : ℕ}
    (hw : 1 ≤ w) (_hK : 1 ≤ K) {hInner : TwoQuditOp d} (hh : hInner.PosSemidef)
    (hInFF : IsFF1DOpenQ hInner w)
    (hMFF : ∃ φ, M.IsGroundState (K * (w + 1) - 1) (periodicMask w K) φ) :
    IsFF1DOpenQ (wallMaskLiftOp M hInner) (K * (w + 1) - 1) := by
  classical
  let L := K * (w + 1) - 1
  rcases hInFF with ⟨ψIn, hψIn_ne, hψIn_sat⟩
  rcases hMFF with ⟨φ, hφ_ne, hφ_supp, hφ_forb, hφ_rew⟩
  have hIn_ex : ∃ a₀ : Fin w → Fin d, ψIn a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψIn_ne (funext hall)
  rcases hIn_ex with ⟨a₀, ha₀⟩
  have hd_pos : 0 < d := Fin.pos (a₀ ⟨0, by omega⟩)
  have hM_ex : ∃ z₀ : Fin L → M.Sym, φ z₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ_ne (funext hall)
  rcases hM_ex with ⟨z₀, hz₀⟩
  let getA : WallLiftSym M d → Fin d
    | Sum.inl _ => ⟨0, hd_pos⟩
    | Sum.inr (a, _) => a
  have hblk_lt : ∀ (j : Fin K) (t : Fin w), j.val * (w + 1) + t.val < L := by
    intro j t
    have hj : j.val + 1 ≤ K := j.isLt
    have ht : t.val < w := t.isLt
    have hmul : (j.val + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right (w + 1) hj
    have hexp : (j.val + 1) * (w + 1) = j.val * (w + 1) + w + 1 := by ring
    dsimp [L]; omega
  let Ψ : QState (wallLiftDim M d) (Fin L) := fun s =>
    let ls : Fin L → WallLiftSym M d := fun i => (wallLiftSymEquiv M d).symm (s i)
    if ∀ i : Fin L, (wallLiftProj (ls i)).isLeft = periodicMask w K i then
      φ (fun i => wallLiftProj (ls i)) *
        ∏ j : Fin K, ψIn (fun t : Fin w => getA (ls ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩))
    else 0
  have hΨ_ne : Ψ ≠ 0 := by
    let s₀ : Fin L → Fin (wallLiftDim M d) := fun i =>
      wallLiftSymEquiv M d (if hm : i.val % (w + 1) < w then
        match z₀ i with
        | Sum.inl wWall => Sum.inl wWall
        | Sum.inr q => Sum.inr (a₀ ⟨i.val % (w + 1), hm⟩, q)
      else
        match z₀ i with
        | Sum.inl wWall => Sum.inl wWall
        | Sum.inr q => Sum.inr (a₀ ⟨0, by omega⟩, q))
    have hproj_s₀ : ∀ i : Fin L, wallLiftProj ((wallLiftSymEquiv M d).symm (s₀ i)) = z₀ i := by
      intro i
      simp only [s₀, Equiv.symm_apply_apply]
      split_ifs <;> cases z₀ i <;> rfl
    have hmask_s₀ : ∀ i : Fin L,
        (wallLiftProj ((wallLiftSymEquiv M d).symm (s₀ i))).isLeft = periodicMask w K i := by
      intro i; rw [hproj_s₀ i]; exact hφ_supp z₀ hz₀ i
    have hgetA_s₀ : ∀ (j : Fin K) (t : Fin w),
        getA ((wallLiftSymEquiv M d).symm (s₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩)) = a₀ t := by
      intro j t
      have hmod : (j.val * (w + 1) + t.val) % (w + 1) = t.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
      have hm : (j.val * (w + 1) + t.val) % (w + 1) < w := by rw [hmod]; exact t.isLt
      have hnotL : (z₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩).isLeft = false := by
        rw [hφ_supp z₀ hz₀]
        simp only [periodicMask, hmod, decide_eq_false_iff_not]
        have := t.isLt; omega
      simp only [s₀, Equiv.symm_apply_apply, hm, ↓reduceDIte]
      cases hz : z₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩ with
      | inl wWall => rw [hz] at hnotL; simp at hnotL
      | inr q =>
        simp only [getA]
        congr 1; exact Fin.ext hmod
    intro h0
    have hval := congr_fun h0 s₀
    simp only [Ψ, Pi.zero_apply, hmask_s₀, implies_true, ↓reduceIte] at hval
    have hfun_eq : (fun i : Fin L => wallLiftProj ((wallLiftSymEquiv M d).symm (s₀ i))) = z₀ :=
      funext hproj_s₀
    rw [hfun_eq] at hval
    have hprod_eq : (∏ j : Fin K, ψIn fun t : Fin w =>
        getA ((wallLiftSymEquiv M d).symm (s₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩))) =
        (ψIn a₀) ^ K := by
      have h1 : ∀ j : Fin K,
          (fun t : Fin w =>
            getA ((wallLiftSymEquiv M d).symm (s₀ ⟨j.val * (w + 1) + t.val, hblk_lt j t⟩))) = a₀ :=
        fun j => funext (hgetA_s₀ j)
      simp_rw [h1]; simp
    rw [hprod_eq] at hval
    rcases mul_eq_zero.mp hval with h1 | h2
    · exact hz₀ h1
    · exact ha₀ (eq_zero_of_pow_eq_zero h2)
  refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  rw [applyTwoSiteQ_eq_zero_iff (wallMaskLiftOp M hInner) hne]
  intro t
  rw [mem_opKerQ_wallMaskLiftOp_iff M hh]
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: inner bond `(q₁, q₂)`
    intro q₁ q₂
    by_cases hcond : periodicMask w K i = false ∧ periodicMask w K i1 = false ∧
        ∀ k : Fin L, k ≠ i → k ≠ i1 →
          (wallLiftProj ((wallLiftSymEquiv M d).symm (t k))).isLeft = periodicMask w K k
    · rcases hcond with ⟨hmi, hmi1, hrest⟩
      have hi_lt : i.val % (w + 1) < w := by
        simp only [periodicMask, decide_eq_false_iff_not] at hmi
        have := Nat.mod_lt i.val (show 0 < w + 1 by omega); omega
      have hr1_lt : i.val % (w + 1) + 1 < w := by
        by_contra hge
        have heq : i.val % (w + 1) + 1 = w := by omega
        have hmod1 : (i.val + 1) % (w + 1) = w := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w + 1 by omega), heq,
            Nat.mod_eq_of_lt (show w < w + 1 by omega)]
        simp only [periodicMask, i1, hmod1, decide_true] at hmi1
        cases hmi1
      have hj0_lt : i.val / (w + 1) < K := by
        have hltL : i.val < (w + 1) * K := by
          have h1 : i.val < K * (w + 1) - 1 := i.isLt
          have h2 : K * (w + 1) = (w + 1) * K := mul_comm _ _
          omega
        exact Nat.div_lt_of_lt_mul hltL
      let j₀ : Fin K := ⟨i.val / (w + 1), hj0_lt⟩
      let r₀ : Fin w := ⟨i.val % (w + 1), hi_lt⟩
      let r₁ : Fin w := ⟨r₀.val + 1, hr1_lt⟩
      have hne_r : r₀ ≠ r₁ := by intro e; have := congr_arg Fin.val e; dsimp [r₁] at this; omega
      have hi_eq : j₀.val * (w + 1) + r₀.val = i.val := by
        dsimp [j₀, r₀]; have := Nat.div_add_mod i.val (w + 1); linarith
      have hi1_eq : j₀.val * (w + 1) + r₁.val = i1.val := by
        dsimp [j₀, r₁, r₀, i1]; have := Nat.div_add_mod i.val (w + 1); linarith
      let zFixed : Fin L → M.Sym := fun k =>
        if k = i then Sum.inr q₁
        else if k = i1 then Sum.inr q₂
        else wallLiftProj ((wallLiftSymEquiv M d).symm (t k))
      let aBg : Fin w → Fin d := fun u =>
        getA ((wallLiftSymEquiv M d).symm (t ⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩))
      let sc : ℂ := φ zFixed * ∏ j ∈ Finset.univ.erase j₀,
        ψIn (fun u : Fin w =>
          getA ((wallLiftSymEquiv M d).symm (t ⟨j.val * (w + 1) + u.val, hblk_lt j u⟩)))
      have hslice_eq : (fun a : Fin d × Fin d =>
          sliceQ Ψ i i1 t
            (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))) =
          sc • sliceQ ψIn r₀ r₁ aBg := by
        ext ⟨a₁, a₂⟩
        simp only [sliceQ, Ψ, Pi.smul_apply, smul_eq_mul]
        have hmask_all : ∀ k : Fin L,
            (wallLiftProj ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
              (wallLiftSymEquiv M d (Sum.inr (a₁, q₁)))
              (wallLiftSymEquiv M d (Sum.inr (a₂, q₂))) k))).isLeft =
              periodicMask w K k := by
          intro k; simp only [setTwoQ]
          split_ifs with h1 h2
          · subst h1; simp [wallLiftProj, hmi]
          · subst h2; simp [wallLiftProj, hmi1]
          · exact hrest k h1 h2
        simp only [hmask_all, implies_true, ↓reduceIte]
        have hz_eq : (fun k : Fin L =>
            wallLiftProj ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
              (wallLiftSymEquiv M d (Sum.inr (a₁, q₁)))
              (wallLiftSymEquiv M d (Sum.inr (a₂, q₂))) k))) = zFixed := by
          ext k; simp only [setTwoQ, zFixed]
          split_ifs <;> simp [wallLiftProj]
        rw [hz_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hother : ∏ j ∈ Finset.univ.erase j₀,
            ψIn (fun u : Fin w => getA ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
              (wallLiftSymEquiv M d (Sum.inr (a₁, q₁)))
              (wallLiftSymEquiv M d (Sum.inr (a₂, q₂)))
              ⟨j.val * (w + 1) + u.val, hblk_lt j u⟩))) =
            ∏ j ∈ Finset.univ.erase j₀,
            ψIn (fun u : Fin w =>
              getA ((wallLiftSymEquiv M d).symm (t ⟨j.val * (w + 1) + u.val, hblk_lt j u⟩))) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hnej : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          congr 1; ext u
          have hne1 : (⟨j.val * (w + 1) + u.val, hblk_lt j u⟩ : Fin L) ≠ i := by
            intro heq; have hv := congr_arg Fin.val heq; dsimp at hv
            have hdiv : (j.val * (w + 1) + u.val) / (w + 1) = j.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by have := u.isLt; omega), zero_add]
            apply hnej; apply Fin.ext; dsimp [j₀]; rw [← hv, hdiv]
          have hne2 : (⟨j.val * (w + 1) + u.val, hblk_lt j u⟩ : Fin L) ≠ i1 := by
            intro heq; have hv := congr_arg Fin.val heq; dsimp at hv
            have hdiv : (j.val * (w + 1) + u.val) / (w + 1) = j.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by have := u.isLt; omega), zero_add]
            have hdiv1 : i1.val / (w + 1) = j₀.val := by
              rw [← hi1_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by have := r₁.isLt; omega), zero_add]
            apply hnej; apply Fin.ext; rw [← hdiv1, ← hv, hdiv]
          simp [setTwoQ, hne1, hne2]
        have hj0_eq : (fun u : Fin w => getA ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
            (wallLiftSymEquiv M d (Sum.inr (a₁, q₁)))
            (wallLiftSymEquiv M d (Sum.inr (a₂, q₂)))
            ⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩))) = setTwoQ aBg r₀ r₁ a₁ a₂ := by
          ext u; simp only [setTwoQ, aBg]
          by_cases hu0 : u = r₀
          · subst hu0
            have hidx : (⟨j₀.val * (w + 1) + r₀.val, hblk_lt j₀ r₀⟩ : Fin L) = i := Fin.ext hi_eq
            simp [hidx, getA]
          · have hidx_ne1 : (⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩ : Fin L) ≠ i := by
              intro e; apply hu0; apply Fin.ext
              have := congr_arg Fin.val e; dsimp at this; omega
            by_cases hu1 : u = r₁
            · subst hu1
              have hidx : (⟨j₀.val * (w + 1) + r₁.val, hblk_lt j₀ r₁⟩ : Fin L) = i1 := Fin.ext hi1_eq
              simp [hidx, hne.symm, hu0, getA]
            · have hidx_ne2 : (⟨j₀.val * (w + 1) + u.val, hblk_lt j₀ u⟩ : Fin L) ≠ i1 := by
                intro e; apply hu1; apply Fin.ext
                have := congr_arg Fin.val e; dsimp at this; omega
              simp [hidx_ne1, hidx_ne2, hu0, hu1]
        rw [hother, hj0_eq]
        dsimp [sc]; ring
      rw [hslice_eq]
      have hkerIn := ((applyTwoSiteQ_eq_zero_iff hInner hne_r ψIn).mp (hψIn_sat r₀ hr1_lt)) aBg
      exact (opKerQ hInner).smul_mem sc hkerIn
    · have hzero : (fun a : Fin d × Fin d =>
          sliceQ Ψ i i1 t
            (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))) = 0 := by
        ext ⟨a₁, a₂⟩
        simp only [sliceQ, Ψ, Pi.zero_apply]
        have hnot : ¬ ∀ k : Fin L,
            (wallLiftProj ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
              (wallLiftSymEquiv M d (Sum.inr (a₁, q₁)))
              (wallLiftSymEquiv M d (Sum.inr (a₂, q₂))) k))).isLeft =
              periodicMask w K k := by
          intro hall
          apply hcond
          refine ⟨?_, ?_, ?_⟩
          · have h1 := hall i; simp [setTwoQ_first, wallLiftProj] at h1; exact h1
          · have h2 := hall i1; simp [setTwoQ_second _ hne, wallLiftProj] at h2; exact h2
          · intro k hk1 hk2; have hk := hall k; simpa [setTwoQ, hk1, hk2] using hk
        simp [hnot]
      rw [hzero]; exact (opKerQ hInner).zero_mem
  · -- Clause 2: forbidden pair
    intro s₁ s₂ hforb
    simp only [sliceQ, Ψ]
    split_ifs with hmask
    · have hz0 : φ (fun k : Fin L =>
          wallLiftProj ((wallLiftSymEquiv M d).symm
            (setTwoQ t i i1 (wallLiftSymEquiv M d s₁) (wallLiftSymEquiv M d s₂) k))) = 0 := by
        apply hφ_forb _ i hi
        change M.allowed
          (wallLiftProj ((wallLiftSymEquiv M d).symm
            (setTwoQ t i i1 (wallLiftSymEquiv M d s₁) (wallLiftSymEquiv M d s₂) i)))
          (wallLiftProj ((wallLiftSymEquiv M d).symm
            (setTwoQ t i i1 (wallLiftSymEquiv M d s₁) (wallLiftSymEquiv M d s₂) i1))) = false
        simp only [setTwoQ_first, setTwoQ_second _ hne, Equiv.symm_apply_apply]
        exact hforb
      rw [hz0, zero_mul]
    · rfl
  · -- Clause 3: rewrite pair
    intro s₁ s₂ c d' hrew
    have hpres := M.hWallPres _ _ _ _ hrew
    have hmask_iff :
        (∀ k : Fin L, (wallLiftProj ((wallLiftSymEquiv M d).symm
          (setTwoQ t i i1 (wallLiftSymEquiv M d s₁) (wallLiftSymEquiv M d s₂) k))).isLeft =
          periodicMask w K k) ↔
        (∀ k : Fin L, (wallLiftProj ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
          (wallLiftSymEquiv M d (replaceWallSym s₁ c))
          (wallLiftSymEquiv M d (replaceWallSym s₂ d')) k))).isLeft =
          periodicMask w K k) := by
      constructor <;> intro hall k
      · have hk := hall k
        by_cases h1 : k = i
        · subst h1
          simp only [setTwoQ_first, Equiv.symm_apply_apply] at hk ⊢
          rw [wallLiftProj_replaceWallSym s₁ c hpres.1, ← hpres.1]; exact hk
        · by_cases h2 : k = i1
          · subst h2
            simp only [setTwoQ_second _ hne, Equiv.symm_apply_apply] at hk ⊢
            rw [wallLiftProj_replaceWallSym s₂ d' hpres.2, ← hpres.2]; exact hk
          · simpa [setTwoQ, h1, h2] using hk
      · have hk := hall k
        by_cases h1 : k = i
        · subst h1
          simp only [setTwoQ_first, Equiv.symm_apply_apply] at hk ⊢
          rw [wallLiftProj_replaceWallSym s₁ c hpres.1, ← hpres.1] at hk; exact hk
        · by_cases h2 : k = i1
          · subst h2
            simp only [setTwoQ_second _ hne, Equiv.symm_apply_apply] at hk ⊢
            rw [wallLiftProj_replaceWallSym s₂ d' hpres.2, ← hpres.2] at hk; exact hk
          · simpa [setTwoQ, h1, h2] using hk
    have hgetA_replace : ∀ (s : WallLiftSym M d) (z : M.Sym), (wallLiftProj s).isLeft = z.isLeft →
        getA (replaceWallSym s z) = getA s := by
      intro s z hm
      cases s <;> cases z <;> simp [wallLiftProj, replaceWallSym, getA] at hm ⊢
    simp only [sliceQ, Ψ]
    by_cases hmask : ∀ k : Fin L,
        (wallLiftProj ((wallLiftSymEquiv M d).symm
          (setTwoQ t i i1 (wallLiftSymEquiv M d s₁) (wallLiftSymEquiv M d s₂) k))).isLeft =
          periodicMask w K k
    · have hmask' := hmask_iff.mp hmask
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmask),
        ite_eq_left_of_eq_true _ _ (eq_true hmask')]
      apply congrArg₂ ((· * ·) : ℂ → ℂ → ℂ)
      · let zL : Fin L → M.Sym := fun k =>
          wallLiftProj ((wallLiftSymEquiv M d).symm
            (setTwoQ t i i1 (wallLiftSymEquiv M d s₁) (wallLiftSymEquiv M d s₂) k))
        have hrew' : M.rew (zL i) (zL ⟨i.val + 1, hi⟩) c d' = true := by
          change M.rew (zL i) (zL i1) c d' = true
          simpa [zL, setTwoQ_first, setTwoQ_second _ hne] using hrew
        have hEqφ := hφ_rew zL i hi c d' hrew'
        have hzR : (fun k : Fin L => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d' else zL k) =
            (fun k : Fin L => wallLiftProj ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
              (wallLiftSymEquiv M d (replaceWallSym s₁ c))
              (wallLiftSymEquiv M d (replaceWallSym s₂ d')) k))) := by
          ext k; simp only [zL, setTwoQ]
          split_ifs with h1 h2
          · simp [wallLiftProj_replaceWallSym s₁ c hpres.1]
          · simp [wallLiftProj_replaceWallSym s₂ d' hpres.2]
          · rfl
        rw [← hzR]; exact hEqφ
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; funext u
        simp only [setTwoQ]
        split_ifs with h1 h2
        · simp only [Equiv.symm_apply_apply]; exact (hgetA_replace s₁ c hpres.1).symm
        · simp only [Equiv.symm_apply_apply]; exact (hgetA_replace s₂ d' hpres.2).symm
        · rfl
    · have hmask' : ¬ ∀ k : Fin L,
          (wallLiftProj ((wallLiftSymEquiv M d).symm (setTwoQ t i i1
            (wallLiftSymEquiv M d (replaceWallSym s₁ c))
            (wallLiftSymEquiv M d (replaceWallSym s₂ d')) k))).isLeft =
            periodicMask w K k := fun h => hmask (hmask_iff.mpr h)
      simp [hmask, hmask']

/-- **Generic Mask-Decoupling Upper Bound**: if `hInner` is frustrated at `M_in`, and `M` has
    no nonzero ground state on any length-`L` wall-mask avoiding `M_in` consecutive body cells,
    then `wallMaskLiftOp M hInner` is frustrated at length `L`. -/
theorem not_isFF1DOpenQ_wallMaskLiftOp (M : WallLift) {d M_in L : ℕ}
    {hInner : TwoQuditOp d} (hh : hInner.PosSemidef)
    (hInFrust : ¬ IsFF1DOpenQ hInner M_in)
    (hMFrust : ∀ mask : Fin L → Bool,
      (∀ start : ℕ, (hst : start + M_in ≤ L) →
        ∃ off : Fin M_in, mask ⟨start + off.val, by have := off.isLt; omega⟩ = true) →
      ¬ ∃ φ, M.IsGroundState L mask φ) :
    ¬ IsFF1DOpenQ (wallMaskLiftOp M hInner) L := by
  classical
  rintro ⟨Ψ, hΨ_ne, hΨ_sat⟩
  have hex : ∃ s₀ : Fin L → Fin (wallLiftDim M d), Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let ls₀ : Fin L → WallLiftSym M d := fun k => (wallLiftSymEquiv M d).symm (s₀ k)
  let mask : Fin L → Bool := fun k => (wallLiftProj (ls₀ k)).isLeft
  have hno_run : ∀ start : ℕ, (hst : start + M_in ≤ L) →
      ∃ off : Fin M_in, mask ⟨start + off.val, by have := off.isLt; omega⟩ = true := by
    intro start hst
    by_contra hall
    push Not at hall
    have hbody : ∀ off : Fin M_in, mask ⟨start + off.val, by have := off.isLt; omega⟩ = false := by
      intro off
      cases h : mask ⟨start + off.val, by have := off.isLt; omega⟩
      · rfl
      · exact absurd h (hall off)
    let replaceInner (a : Fin M_in → Fin d) : Fin L → Fin (wallLiftDim M d) := fun k =>
      if hk : start ≤ k.val ∧ k.val < start + M_in then
        match ls₀ k with
        | Sum.inl wWall => wallLiftSymEquiv M d (Sum.inl wWall)
        | Sum.inr (_, q) => wallLiftSymEquiv M d (Sum.inr (a ⟨k.val - start, by omega⟩, q))
      else s₀ k
    let ψSub : QState d (Fin M_in) := fun a => Ψ (replaceInner a)
    have hψSub_ne : ψSub ≠ 0 := by
      by_cases hM0 : M_in = 0
      · subst hM0
        intro h0
        have hv : Ψ (replaceInner Fin.elim0) = 0 := congr_fun h0 Fin.elim0
        have heq : replaceInner Fin.elim0 = s₀ := by funext k; simp [replaceInner]
        rw [heq] at hv; exact hs₀ hv
      · have hhd : ∀ off : Fin M_in, ∃ a : Fin d, ∃ q : M.Body,
            ls₀ ⟨start + off.val, by have := off.isLt; omega⟩ = Sum.inr (a, q) := by
          intro off
          have hb := hbody off
          cases hls : ls₀ ⟨start + off.val, by have := off.isLt; omega⟩ with
          | inl wWall => dsimp [mask] at hb; rw [hls] at hb; simp [wallLiftProj] at hb
          | inr aq => exact ⟨aq.1, aq.2, rfl⟩
        let a₀ : Fin M_in → Fin d := fun off => Classical.choose (hhd off)
        have heq : replaceInner a₀ = s₀ := by
          funext k; simp only [replaceInner]
          split_ifs with hk
          · let off : Fin M_in := ⟨k.val - start, by omega⟩
            have hk_eq : (⟨start + off.val, by have := off.isLt; omega⟩ : Fin L) = k :=
              Fin.ext (by dsimp [off]; omega)
            obtain ⟨q, hq⟩ := Classical.choose_spec (hhd off)
            have hq' : ls₀ k = Sum.inr (a₀ off, q) := by
              change ls₀ ⟨start + off.val, by have := off.isLt; omega⟩ = Sum.inr (a₀ off, q) at hq
              rwa [hk_eq] at hq
            rw [hq']
            change wallLiftSymEquiv M d (Sum.inr (a₀ off, q)) = s₀ k
            rw [← hq']; simp [ls₀]
          · rfl
        intro h0; exact hs₀ (by simpa [ψSub, heq] using congr_fun h0 a₀)
    apply hInFrust
    refine ⟨ψSub, hψSub_ne, fun j hj => ?_⟩
    let j1 : Fin M_in := ⟨j.val + 1, hj⟩
    have hne_j : j ≠ j1 := by intro e; have := congr_arg Fin.val e; dsimp [j1] at this; omega
    let i : Fin L := ⟨start + j.val, by omega⟩
    let i1 : Fin L := ⟨i.val + 1, by dsimp [i]; omega⟩
    have hi : i.val + 1 < L := by dsimp [i]; omega
    have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    rw [applyTwoSiteQ_eq_zero_iff hInner hne_j]
    intro aBg
    have hls_i : ∃ a q, ls₀ i = Sum.inr (a, q) := by
      have hb := hbody j
      cases h : ls₀ i with
      | inl wWall =>
        dsimp [mask] at hb; change (wallLiftProj (ls₀ i)).isLeft = false at hb
        rw [h] at hb; simp [wallLiftProj] at hb
      | inr aq => exact ⟨aq.1, aq.2, rfl⟩
    have hls_i1 : ∃ a q, ls₀ i1 = Sum.inr (a, q) := by
      have hb := hbody j1
      have heqi1 : (⟨start + j1.val, by omega⟩ : Fin L) = i1 :=
        Fin.ext (by dsimp [i1, i, j1]; omega)
      rw [heqi1] at hb
      cases h : ls₀ i1 with
      | inl wWall => dsimp [mask] at hb; rw [h] at hb; simp [wallLiftProj] at hb
      | inr aq => exact ⟨aq.1, aq.2, rfl⟩
    rcases hls_i with ⟨_, q₁, hq₁⟩
    rcases hls_i1 with ⟨_, q₂, hq₂⟩
    have hker := ((applyTwoSiteQ_eq_zero_iff (wallMaskLiftOp M hInner) hne_i Ψ).mp (hΨ_sat i hi))
      (replaceInner aBg)
    rw [mem_opKerQ_wallMaskLiftOp_iff M hh] at hker
    have hslice_eq : sliceQ ψSub j j1 aBg =
        (fun a : Fin d × Fin d =>
          sliceQ Ψ i i1 (replaceInner aBg)
            (wallLiftSymEquiv M d (Sum.inr (a.1, q₁)),
             wallLiftSymEquiv M d (Sum.inr (a.2, q₂)))) := by
      ext ⟨a₁, a₂⟩
      simp only [sliceQ, ψSub]
      congr 1; ext k
      simp only [replaceInner, setTwoQ]
      by_cases h1 : k = i
      · subst h1
        have hkin : start ≤ i.val ∧ i.val < start + M_in := by dsimp [i]; omega
        have hj_eq : (⟨i.val - start, by omega⟩ : Fin M_in) = j := Fin.ext (by dsimp [i]; omega)
        simp only [hkin, and_self, ↓reduceDIte, hq₁, hj_eq, ↓reduceIte]
      · by_cases h2 : k = i1
        · subst h2
          have hkin : start ≤ i1.val ∧ i1.val < start + M_in := by dsimp [i1, i]; omega
          have hj1_eq : (⟨i1.val - start, by omega⟩ : Fin M_in) = j1 :=
            Fin.ext (by dsimp [i1, i, j1]; omega)
          have hne_jj : j1 ≠ j := hne_j.symm
          simp only [hkin, and_self, ↓reduceDIte, hq₂, hj1_eq, hne_jj, ↓reduceIte, h1]
        · by_cases hkin : start ≤ k.val ∧ k.val < start + M_in
          · have hkj : (⟨k.val - start, by omega⟩ : Fin M_in) ≠ j := by
              intro e; apply h1; apply Fin.ext
              have := congr_arg Fin.val e; dsimp [i] at this ⊢; omega
            have hkj1 : (⟨k.val - start, by omega⟩ : Fin M_in) ≠ j1 := by
              intro e; apply h2; apply Fin.ext
              have := congr_arg Fin.val e; dsimp [i1, i, j1] at this ⊢; omega
            simp only [hkin, and_self, ↓reduceDIte, h1, h2, hkj, hkj1, ↓reduceIte]
          · simp only [hkin, ↓reduceDIte, h1, h2, ↓reduceIte]
    rw [hslice_eq]
    exact hker.1 q₁ q₂
  let φ : (Fin L → M.Sym) → ℂ := fun z =>
    if ∀ k : Fin L, (z k).isLeft = mask k then
      Ψ (fun k => wallLiftSymEquiv M d (replaceWallSym (ls₀ k) (z k)))
    else 0
  apply hMFrust mask hno_run
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hv := congr_fun h0 (fun k => wallLiftProj (ls₀ k))
    have hEq : (fun k : Fin L =>
        wallLiftSymEquiv M d (replaceWallSym (ls₀ k) (wallLiftProj (ls₀ k)))) = s₀ := by
      ext k; simp [replaceWallSym_wallLiftProj, ls₀]
    simp only [φ, mask, implies_true, ↓reduceIte, hEq, Pi.zero_apply] at hv
    exact hs₀ hv
  · intro z hz k
    by_contra hne
    have hnot : ¬ ∀ j : Fin L, (z j).isLeft = mask j := fun hall => hne (hall k)
    simp [φ, hnot] at hz
  · intro z i hi hforb
    simp only [φ]
    split_ifs with hmask
    · let i1 : Fin L := ⟨i.val + 1, hi⟩
      have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
      let t : Fin L → Fin (wallLiftDim M d) := fun k =>
        wallLiftSymEquiv M d (replaceWallSym (ls₀ k) (z k))
      have hker := ((applyTwoSiteQ_eq_zero_iff (wallMaskLiftOp M hInner) hne Ψ).mp (hΨ_sat i hi)) t
      rw [mem_opKerQ_wallMaskLiftOp_iff M hh] at hker
      have h0 := hker.2.1 (replaceWallSym (ls₀ i) (z i)) (replaceWallSym (ls₀ i1) (z i1)) (by
        rw [wallLiftProj_replaceWallSym (ls₀ i) (z i) (hmask i).symm,
          wallLiftProj_replaceWallSym (ls₀ i1) (z i1) (hmask i1).symm]
        exact hforb)
      simpa [sliceQ, t, setTwoQ_self] using h0
    · rfl
  · intro z i hi c d' hrew
    let i1 : Fin L := ⟨i.val + 1, hi⟩
    have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    have hpres := M.hWallPres _ _ _ _ hrew
    let z' : Fin L → M.Sym := fun k => if k = i then c else if k = i1 then d' else z k
    have hmask_iff : (∀ k : Fin L, (z k).isLeft = mask k) ↔
        (∀ k : Fin L, (z' k).isLeft = mask k) := by
      constructor <;> intro hall k
      · have hk := hall k; simp only [z']; split_ifs with h1 h2
        · subst h1; rw [← hpres.1]; exact hk
        · subst h2; rw [← hpres.2]; exact hk
        · exact hk
      · have hk := hall k; simp only [z'] at hk; split_ifs at hk with h1 h2
        · subst h1; rw [hpres.1]; exact hk
        · subst h2; rw [hpres.2]; exact hk
        · exact hk
    change φ z = φ z'
    simp only [φ]
    by_cases hmask : ∀ k : Fin L, (z k).isLeft = mask k
    · have hmask' := hmask_iff.mp hmask
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmask),
        ite_eq_left_of_eq_true _ _ (eq_true hmask')]
      let t : Fin L → Fin (wallLiftDim M d) := fun k =>
        wallLiftSymEquiv M d (replaceWallSym (ls₀ k) (z k))
      have hker := ((applyTwoSiteQ_eq_zero_iff (wallMaskLiftOp M hInner) hne Ψ).mp (hΨ_sat i hi)) t
      rw [mem_opKerQ_wallMaskLiftOp_iff M hh] at hker
      have hrew_ls : M.rew (wallLiftProj (replaceWallSym (ls₀ i) (z i)))
          (wallLiftProj (replaceWallSym (ls₀ i1) (z i1))) c d' = true := by
        rw [wallLiftProj_replaceWallSym (ls₀ i) (z i) (hmask i).symm,
          wallLiftProj_replaceWallSym (ls₀ i1) (z i1) (hmask i1).symm]
        exact hrew
      have heq := hker.2.2 (replaceWallSym (ls₀ i) (z i)) (replaceWallSym (ls₀ i1) (z i1))
        c d' hrew_ls
      simp only [sliceQ] at heq
      have hL_eq : setTwoQ t i i1 (wallLiftSymEquiv M d (replaceWallSym (ls₀ i) (z i)))
          (wallLiftSymEquiv M d (replaceWallSym (ls₀ i1) (z i1))) = t := setTwoQ_self t i i1
      have hR_eq : setTwoQ t i i1
          (wallLiftSymEquiv M d (replaceWallSym (replaceWallSym (ls₀ i) (z i)) c))
          (wallLiftSymEquiv M d (replaceWallSym (replaceWallSym (ls₀ i1) (z i1)) d')) =
          (fun k => wallLiftSymEquiv M d (replaceWallSym (ls₀ k) (z' k))) := by
        ext k; simp only [setTwoQ, t, z']
        split_ifs with h1 h2
        · rw [h1, replaceWallSym_replaceWallSym (ls₀ i) (z i) c (hmask i).symm hpres.1]
        · rw [h2, replaceWallSym_replaceWallSym (ls₀ i1) (z i1) d' (hmask i1).symm hpres.2]
        · rfl
      rw [hL_eq, hR_eq] at heq
      simpa [t, z'] using heq
    · have hmask' : ¬ ∀ k : Fin L, (z' k).isLeft = mask k := fun h => hmask (hmask_iff.mpr h)
      simp [hmask, hmask']

/-- `t`-fold iterated `wallMaskLiftOp M` starting from the sharp `k`-state diagonal chain (`k ≥ 2`). -/
noncomputable def iterWallMaskLift (M : WallLift) (k : ℕ) (hk : 2 ≤ k) :
    ℕ → Σ d : ℕ, TwoQuditOp d
  | 0 => ⟨k, diagOpQ (Classical.choose (diag_1d_open_cutoff_sharp (by omega : 1 ≤ k)))⟩
  | t + 1 => ⟨wallLiftDim M (iterWallMaskLift M k hk t).1,
              wallMaskLiftOp M (iterWallMaskLift M k hk t).2⟩

lemma iterWallMaskLift_posSemidef (M : WallLift) (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (iterWallMaskLift M k hk t).2.PosSemidef := by
  induction t with
  | zero => exact posSemidef_diagOpQ _
  | succ t ih => exact posSemidef_wallMaskLiftOp M ih

lemma iterWallMaskLift_dim_ge_two (M : WallLift)
    (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    2 ≤ (iterWallMaskLift M k hk t).1 := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    simp only [iterWallMaskLift, wallLiftDim]
    have hmul : 1 * (iterWallMaskLift M k hk t).1 ≤ M.bodyCard * (iterWallMaskLift M k hk t).1 :=
      Nat.mul_le_mul_right _ M.bodyCard_pos
    omega

lemma wallLiftDim_le_dim_mul (M : WallLift) {d : ℕ} (hd : 1 ≤ d) :
    wallLiftDim M d ≤ M.dim * d := by
  simp only [wallLiftDim, WallLift.dim]
  rw [add_mul]
  have h1 : M.wallCard ≤ M.wallCard * d := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma iterWallMaskLift_dim_le (M : WallLift)
    (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (iterWallMaskLift M k hk t).1 ≤ M.dim ^ t * k := by
  induction t with
  | zero => simp [iterWallMaskLift]
  | succ t ih =>
    have hge := iterWallMaskLift_dim_ge_two M k hk t
    simp only [iterWallMaskLift]
    have hstep := wallLiftDim_le_dim_mul M (by omega : 1 ≤ (iterWallMaskLift M k hk t).1)
    have hmul : M.dim * (iterWallMaskLift M k hk t).1 ≤ M.dim * (M.dim ^ t * k) :=
      Nat.mul_le_mul_left M.dim ih
    have hpow : M.dim ^ (t + 1) * k = M.dim * (M.dim ^ t * k) := by rw [pow_succ']; ring
    omega

/-- Inductive lower & upper cutoff bounds for `iterWallMaskLift M k hk t`. -/
theorem iterWallMaskLift_ff_and_frust {M : WallLift} {f U : ℕ → ℕ}
    (hL : M.HasPeriodicGS f) (hU : M.FrustOfBoundedRuns U)
    (hf2 : ∀ w, 1 ≤ w → 2 ≤ f w) (hfMono : Monotone f)
    (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    ∃ N M₀ : ℕ, f^[t] k ≤ N ∧
      IsFF1DOpenQ (iterWallMaskLift M k hk t).2 N ∧
      ¬ IsFF1DOpenQ (iterWallMaskLift M k hk t).2 M₀ := by
  induction t with
  | zero =>
    have hspec := Classical.choose_spec (diag_1d_open_cutoff_sharp (by omega : 1 ≤ k))
    exact ⟨k, k + 1, le_rfl, hspec.1, hspec.2⟩
  | succ t ih =>
    obtain ⟨N, M₀, hNt, hFF, hFrust⟩ := ih
    have hiter_ge2 : ∀ n : ℕ, 2 ≤ f^[n] k := by
      intro n
      induction n with
      | zero => exact hk
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        exact hf2 _ (by omega)
    have hN2 : 2 ≤ N := le_trans (hiter_ge2 t) hNt
    have hNM : N < M₀ := by
      by_contra hle
      exact hFrust (isFF1DOpenQ_mono (by omega) hFF)
    have hM2 : 2 ≤ M₀ := by omega
    obtain ⟨K, hK1, hLen_ge, hMGS⟩ := hL N (by omega)
    let H := (iterWallMaskLift M k hk t).2
    have hHpsd : H.PosSemidef := iterWallMaskLift_posSemidef M k hk t
    refine ⟨K * (N + 1) - 1, U (M₀ - 1), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact le_trans (hfMono hNt) hLen_ge
    · exact isFF1DOpenQ_wallMaskLiftOp_of_periodicMask M (by omega) hK1 hHpsd hFF hMGS
    · refine not_isFF1DOpenQ_wallMaskLiftOp M hHpsd hFrust (fun mask hno => ?_)
      have hMeq : M₀ - 1 + 1 = M₀ := by omega
      exact hU (M₀ - 1) (by omega) (U (M₀ - 1)) le_rfl mask (fun start hst => by
        rw [hMeq] at hst
        obtain ⟨off, hoff⟩ := hno start hst
        exact ⟨⟨off.val, by omega⟩, hoff⟩)

/-- **Iterated `wallMaskLiftOp` 1D Open Cutoff Builder** (powers Pentation `F_4(Ω(log d))`!). -/
theorem qudit_1d_open_iterWallMaskLift_lower {M : WallLift} {f U : ℕ → ℕ}
    (hL : M.HasPeriodicGS f) (hU : M.FrustOfBoundedRuns U)
    (hf2 : ∀ w, 1 ≤ w → 2 ≤ f w) (hfMono : Monotone f)
    {t k d : ℕ} (hk : 2 ≤ k) (hd : M.dim ^ t * k ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ C : ℕ,
      f^[t] k < C ∧ IsFF1DOpenQ h (C - 1) ∧ ¬ IsFF1DOpenQ h C := by
  let S := iterWallMaskLift M k hk t
  have hle : S.1 ≤ d := le_trans (iterWallMaskLift_dim_le M k hk t) hd
  have hpsd : S.2.PosSemidef := iterWallMaskLift_posSemidef M k hk t
  obtain ⟨N, M₀, hNt, hFF, hFrust⟩ := iterWallMaskLift_ff_and_frust hL hU hf2 hfMono k hk t
  have hiter_ge2 : ∀ n : ℕ, 2 ≤ f^[n] k := by
    intro n
    induction n with
    | zero => exact hk
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact hf2 _ (by omega)
  have hN2 : 2 ≤ N := le_trans (hiter_ge2 t) hNt
  have hM2 : 2 ≤ M₀ := by
    by_contra hlt
    exact hFrust (isFF1DOpenQ_mono (by omega) hFF)
  let hPad := padTwoQuditOp hle S.2
  have hPad_psd : hPad.PosSemidef := posSemidef_padTwoQuditOp hle hpsd
  have hPad_FF : IsFF1DOpenQ hPad N := (isFF1DOpenQ_padTwoQuditOp_iff hle hpsd hN2).mpr hFF
  have hPad_Frust : ¬ IsFF1DOpenQ hPad M₀ :=
    fun h => hFrust ((isFF1DOpenQ_padTwoQuditOp_iff hle hpsd hM2).mp h)
  obtain ⟨C, hNC, _, hCp, hCn⟩ :=
    exists_exact_cutoff_of_mono (fun h => isFF1DOpenQ_mono h) hPad_FF hPad_Frust
  exact ⟨hPad, hPad_psd, C, lt_of_le_of_lt hNt hNC, hCp, hCn⟩

/-- **Single-Step `wallMaskLiftOp` 1D Open Cutoff Builder** (powers Ackermann `F_{Ω(log log d)}(2)`!):
    combines `M : WallLift` once with the sharp `w`-state diagonal chain (`w ≥ 2`). -/
theorem qudit_1d_open_wallMaskLift_single_lower {M : WallLift} {f U : ℕ → ℕ}
    (hL : M.HasPeriodicGS f) (hU : M.FrustOfBoundedRuns U)
    (hf2 : ∀ w, 1 ≤ w → 2 ≤ f w) (hfMono : Monotone f)
    {w d : ℕ} (hw : 2 ≤ w) (hd : M.dim * w ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ C : ℕ,
      f w < C ∧ IsFF1DOpenQ h (C - 1) ∧ ¬ IsFF1DOpenQ h C := by
  have hd1 : M.dim ^ 1 * w ≤ d := by simpa using hd
  obtain ⟨h, hpsd, C, hC, hCp, hCn⟩ :=
    qudit_1d_open_iterWallMaskLift_lower hL hU hf2 hfMono (t := 1) hw hd1
  exact ⟨h, hpsd, C, by simpa using hC, hCp, hCn⟩


/-! ### Part 4: Packaging Wave 4's 306-State Zipper as `zipWallLift : WallLift` -/

/-- Wave 4's verified 306-state 1D Boustrophedon Zipper (`PU2.OneDTower`) packaged as a `WallLift`. -/
def zipWallLift : WallLift where
  Wall := ZipWall
  Body := ZipCtrl
  nonemptyBody := ⟨ZipCtrl.uCell false false⟩
  allowed := zipAllowed
  rew := fun a b c d => decide (zipFwd (a, b) = some (c, d))
  hWallPres := fun _ _ _ _ h => zipFwd_preserves_isLeft (of_decide_eq_true h)

lemma zipWallLift_wallCard : zipWallLift.wallCard = 30 := card_zipWall

lemma zipWallLift_bodyCard : zipWallLift.bodyCard = 276 := card_zipCtrl

lemma zipWallLift_dim : zipWallLift.dim = 306 := by
  simp [WallLift.dim, zipWallLift_wallCard, zipWallLift_bodyCard]

lemma isGroundState_zipWallLift_iff (L : ℕ) (mask : Fin L → Bool)
    (φ : (Fin L → ZipSym) → ℂ) :
    zipWallLift.IsGroundState L mask φ ↔ IsZipGroundState L mask φ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun z i hi c d' hrew => h4 z i hi c d' (decide_eq_true hrew)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun z i hi c d' hrew => h4 z i hi c d' (of_decide_eq_true hrew)⟩

theorem zipWallLift_hasPeriodicGS : zipWallLift.HasPeriodicGS (fun w => 2 ^ w) := by
  intro w hw
  refine ⟨cntSegs w, ?_, ?_, ?_⟩
  · have := cntSegs_ge_three hw; omega
  · exact cntLen_ge_pow hw
  · obtain ⟨φ, hφ⟩ := exists_zipGroundState_counterMask hw
    exact ⟨φ, (isGroundState_zipWallLift_iff _ _ _).mpr hφ⟩

theorem zipWallLift_hasPeriodicGS_two_pow_succ :
    zipWallLift.HasPeriodicGS (fun w => 2 ^ (w + 1)) := by
  intro w hw
  refine ⟨cntSegs w, ?_, ?_, ?_⟩
  · have := cntSegs_ge_three hw; omega
  · have hpow : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    have hmul : (2 * 2 ^ w - 1) * 2 ≤ (2 * 2 ^ w - 1) * (w + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ']
    change 2 ^ (w + 1) ≤ (2 * 2 ^ w - 1) * (w + 1) - 1
    omega
  · obtain ⟨φ, hφ⟩ := exists_zipGroundState_counterMask hw
    exact ⟨φ, (isGroundState_zipWallLift_iff _ _ _).mpr hφ⟩

theorem zipWallLift_frustOfBoundedRuns :
    zipWallLift.FrustOfBoundedRuns (fun wmax => (2 * 2 ^ wmax + 5) * (wmax + 1)) := by
  intro wmax hw L hL mask hno
  rintro ⟨φ, hφ⟩
  exact not_exists_zipGroundState_of_boundedRuns hw hL mask hno
    ⟨φ, (isGroundState_zipWallLift_iff _ _ _).mp hφ⟩


/-! ### Part 5: Fast-Growing Hierarchy (`fastGrowing`, `towerStep`, `pentation`) -/

/-- Standard Wainer fast-growing hierarchy:
    `F_0(n) = n + 1`, `F_{k+1}(n) = F_k^{[n]}(n)`. -/
def fastGrowing : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | k + 1, n => (fastGrowing k)^[n] n

/-- `SimLift`-aligned fast-growing iteration hierarchy:
    `towerStep 0 w = 2 ^ w`, `towerStep (k + 1) w = (towerStep k)^[w] 1`.
    In particular: `towerStep 1 = tower` (tetration) and `towerStep 2 = pentation`. -/
def towerStep : ℕ → ℕ → ℕ
  | 0, w => 2 ^ w
  | k + 1, w => (towerStep k)^[w] 1

/-- Base-2 pentation (`tower^[n] 1`). -/
abbrev pentation (n : ℕ) : ℕ := towerStep 2 n

/-- Diagonal Ackermann function (`F_k(k)`). -/
abbrev ackermannDiag (k : ℕ) : ℕ := fastGrowing k k

lemma towerStep_one_eq_tower (w : ℕ) : towerStep 1 w = tower w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [towerStep, Function.iterate_succ_apply', tower] at ih ⊢
    rw [ih]

lemma lt_iterate_of_lt {g : ℕ → ℕ} (hgt : ∀ x, x < g x) (n x : ℕ) :
    x + n ≤ g^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := hgt (g^[n] x)
    omega

lemma iterate_mono_both {g₁ g₂ : ℕ → ℕ} (hmono : Monotone g₂)
    (hle : ∀ x, g₁ x ≤ g₂ x) : ∀ n {a b : ℕ}, a ≤ b → g₁^[n] a ≤ g₂^[n] b := by
  intro n
  induction n with
  | zero => intro a b hab; simpa using hab
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (hle _) (hmono (ih hab))

lemma iterate_mono_ge {g₁ g₂ : ℕ → ℕ} {c : ℕ}
    (hge₁ : ∀ x, c ≤ x → c ≤ g₁ x)
    (hmono₂ : Monotone g₂)
    (hle : ∀ x, c ≤ x → g₁ x ≤ g₂ x) :
    ∀ n {x : ℕ}, c ≤ x → c ≤ g₁^[n] x ∧ g₁^[n] x ≤ g₂^[n] x := by
  intro n
  induction n with
  | zero => intro x hx; exact ⟨hx, le_rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hge₁ _ h1, le_trans (hle _ h1) (hmono₂ h2)⟩

lemma succ_le_towerStep (k w : ℕ) : w + 1 ≤ towerStep k w := by
  induction k generalizing w with
  | zero =>
    simp only [towerStep]
    induction w with
    | zero => norm_num
    | succ w ih =>
      rw [pow_succ]; omega
  | succ k ih =>
    simp only [towerStep]
    have hlt : ∀ x, x < towerStep k x := fun x => Nat.lt_of_succ_le (ih x)
    have h := lt_iterate_of_lt hlt w 1
    omega

lemma two_le_towerStep {k w : ℕ} (hw : 1 ≤ w) : 2 ≤ towerStep k w := by
  have := succ_le_towerStep k w; omega

lemma towerStep_mono_right (k : ℕ) : Monotone (towerStep k) := by
  induction k with
  | zero =>
    intro a b hab
    exact Nat.pow_le_pow_right (by omega) hab
  | succ k ih =>
    intro a b hab
    simp only [towerStep]
    have hstep : ∀ n : ℕ, (towerStep k)^[n] 1 ≤ (towerStep k)^[n + 1] 1 := by
      intro n
      rw [Function.iterate_succ_apply']
      have := succ_le_towerStep k ((towerStep k)^[n] 1)
      omega
    have hmono_nat : Monotone (fun n => (towerStep k)^[n] 1) := monotone_nat_of_le_succ hstep
    exact hmono_nat hab

lemma towerStep_le_succ (k w : ℕ) : towerStep k w ≤ towerStep (k + 1) w := by
  induction k generalizing w with
  | zero =>
    rw [towerStep_one_eq_tower]
    simp only [towerStep]
    induction w with
    | zero => norm_num [tower]
    | succ w ih =>
      simp only [tower]
      have h1 : w + 1 ≤ 2 ^ w := succ_le_towerStep 0 w
      exact Nat.pow_le_pow_right (by omega) (le_trans h1 ih)
  | succ k ih =>
    simp only [towerStep]
    exact iterate_mono_both (towerStep_mono_right (k + 1)) (fun x => ih x) w le_rfl

lemma towerStep_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (w : ℕ) :
    towerStep k₁ w ≤ towerStep k₂ w := by
  have hmono : Monotone (fun k => towerStep k w) := monotone_nat_of_le_succ (fun k => towerStep_le_succ k w)
  exact hmono hk

lemma lt_fastGrowing_of_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : n < fastGrowing k n := by
  induction k generalizing n with
  | zero => simp [fastGrowing]
  | succ k ih =>
    simp only [fastGrowing]
    have hstep : ∀ m : ℕ, 1 ≤ m → n + m ≤ (fastGrowing k)^[m] n := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        by_cases hm0 : m = 0
        · subst hm0
          have h1 := ih hn
          simp only [Function.iterate_zero, id_eq]
          omega
        · have hprev := ihm (by omega)
          have h1 := ih (by omega : 1 ≤ (fastGrowing k)^[m] n)
          omega
    have := hstep n hn
    omega

/-- Exact lower bound `n ≤ fastGrowing k n` for all `k, n`. -/
lemma le_fastGrowing (k n : ℕ) : n ≤ fastGrowing k n := by
  induction k generalizing n with
  | zero => simp [fastGrowing]
  | succ k ih =>
    simp only [fastGrowing]
    have hstep : ∀ m : ℕ, n ≤ (fastGrowing k)^[m] n := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact le_trans ihm (ih _)
    exact hstep n

lemma fastGrowing_one (n : ℕ) : fastGrowing 1 n = 2 * n := by
  simp only [fastGrowing]
  have h : ∀ m a : ℕ, (fun x => x + 1)^[m] a = a + m := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; omega
  rw [h]; omega

lemma fastGrowing_two (n : ℕ) : fastGrowing 2 n = n * 2 ^ n := by
  change (fastGrowing 1)^[n] n = n * 2 ^ n
  have h1 : fastGrowing 1 = fun x => 2 * x := funext fastGrowing_one
  rw [h1]
  have h : ∀ m a : ℕ, (fun x => 2 * x)^[m] a = a * 2 ^ m := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  exact h n n

lemma three_mul_le_two_pow {x : ℕ} (hx : 4 ≤ x) : 3 * x ≤ 2 ^ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
      have : m + 1 + 4 = (m + 4) + 1 := by omega
      rw [this, pow_succ']
    omega

/-- **Exact Alignment Theorem 1**: For every level `k` and `n ≥ 4`,
    `fastGrowing (k + 2) n ≤ towerStep k (3 * n)`.
    In particular: `fastGrowing 4 n ≤ pentation (3 * n)`. -/
theorem fastGrowing_add_two_le_towerStep_three_mul (k : ℕ) :
    ∀ n : ℕ, 4 ≤ n → fastGrowing (k + 2) n ≤ towerStep k (3 * n) := by
  induction k with
  | zero =>
    intro n _
    rw [fastGrowing_two]
    simp only [towerStep]
    have h1 : n ≤ 2 ^ n := le_trans (Nat.le_succ n) (succ_le_towerStep 0 n)
    calc n * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (n + n) := (pow_add 2 n n).symm
      _ ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  | succ k ih =>
    intro n hn
    change (fastGrowing (k + 2))^[n] n ≤ (towerStep k)^[3 * n] 1
    have hstep : ∀ x : ℕ, 4 ≤ x →
        fastGrowing (k + 2) x ≤ (fun y => (towerStep k)^[2] y) x := by
      intro x hx
      have h1 : fastGrowing (k + 2) x ≤ towerStep k (3 * x) := ih x hx
      have h2 : 3 * x ≤ towerStep k x :=
        le_trans (three_mul_le_two_pow hx) (towerStep_mono_left (Nat.zero_le k) x)
      have h3 : towerStep k (3 * x) ≤ towerStep k (towerStep k x) :=
        towerStep_mono_right k h2
      simpa [Function.iterate_succ_apply'] using le_trans h1 h3
    have hmono2 : Monotone (fun y => (towerStep k)^[2] y) := fun a b hab =>
      iterate_mono_both (towerStep_mono_right k) (fun _ => le_rfl) 2 hab
    have hiter := (iterate_mono_ge (c := 4)
      (fun x hx => le_trans hx (le_fastGrowing (k + 2) x)) hmono2 hstep n hn).2
    have hcomp : ((fun y => (towerStep k)^[2] y)^[n]) n = (towerStep k)^[2 * n] n := by
      rw [← Function.iterate_mul]
    rw [hcomp] at hiter
    have hn_le : n ≤ (towerStep k)^[n] 1 := by
      have hlt : ∀ x, x < towerStep k x := fun x => Nat.lt_of_succ_le (succ_le_towerStep k x)
      have h := lt_iterate_of_lt hlt n 1
      omega
    have hfin : (towerStep k)^[2 * n] n ≤ (towerStep k)^[2 * n] ((towerStep k)^[n] 1) :=
      iterate_mono_both (towerStep_mono_right k) (fun _ => le_rfl) (2 * n) hn_le
    rw [← Function.iterate_add_apply] at hfin
    have hadd : 2 * n + n = 3 * n := by omega
    rw [hadd] at hfin
    exact le_trans hiter hfin

/-- Standard Péter–Ackermann function (`Ack(0, n) = n + 1`, `Ack(m+1, 0) = Ack(m, 1)`,
    `Ack(m+1, n+1) = Ack(m, Ack(m+1, n))`). -/
def ack : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

lemma towerStep_one_eval (k : ℕ) : towerStep k 1 = 2 := by
  induction k with
  | zero => norm_num [towerStep]
  | succ k ih => simpa [towerStep] using ih

lemma towerStep_two_eval (k : ℕ) : towerStep k 2 = 4 := by
  induction k with
  | zero => norm_num [towerStep]
  | succ k ih =>
    simp only [towerStep, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [towerStep_one_eval, ih]

lemma ack_one (n : ℕ) : ack 1 n = n + 2 := by
  induction n with
  | zero => simp [ack]
  | succ n ih => simp only [ack, ih]

lemma ack_two (n : ℕ) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero => simp [ack]
  | succ n ih => simp only [ack, ack_one, ih]; omega

/-- **Exact Péter–Ackermann ↔ `towerStep` Identity**:
    For EVERY level `k` and argument `n`, `ack (k + 3) n + 3 = towerStep k (n + 3)`.
    In particular: `ack 3 n + 3 = 2^(n + 3)`, `ack 4 n + 3 = tower (n + 3)`,
    `ack 5 n + 3 = pentation (n + 3)`, and `ack (k + 3) (k + 3) < towerStep k (k + 6)`! -/
theorem ack_add_three_eq_towerStep (k : ℕ) :
    ∀ n : ℕ, ack (k + 3) n + 3 = towerStep k (n + 3) := by
  induction k with
  | zero =>
    intro n
    induction n with
    | zero =>
      show ack 3 0 + 3 = 2 ^ 3
      norm_num [ack, ack_two]
    | succ n ih =>
      have hpow : 2 ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) := by
        have : n + 1 + 3 = (n + 3) + 1 := by omega
        rw [this, pow_succ']
      change ack 3 (n + 1) + 3 = 2 ^ (n + 1 + 3)
      change ack 3 n + 3 = 2 ^ (n + 3) at ih
      rw [show ack 3 (n + 1) = ack 2 (ack 3 n) by rw [ack], ack_two, hpow]
      omega
  | succ k ih =>
    intro n
    have hk4 : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [hk4]
    induction n with
    | zero =>
      rw [ack, ih 1]
      change towerStep k 4 = towerStep k (towerStep k (towerStep k 1))
      rw [towerStep_one_eval, towerStep_two_eval]
    | succ n ihn =>
      rw [ack, ih (ack ((k + 3) + 1) n), ihn]
      have hn4 : n + 1 + 3 = (n + 3) + 1 := by omega
      rw [hn4]
      simp only [towerStep, Function.iterate_succ_apply']

/-- **Exact Alignment Theorem 2**: For every level `k` and `n ≥ 4`,
    `fastGrowing (k + 2) n ≤ towerStep (k + 1) n`.
    In particular: `ackermannDiag (k + 2) ≤ towerStep (k + 1) (k + 2)` for all `k ≥ 2`. -/
theorem fastGrowing_add_two_le_towerStep_succ (k : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    fastGrowing (k + 2) n ≤ towerStep (k + 1) n := by
  have h1 : fastGrowing (k + 2) n ≤ towerStep k (3 * n) :=
    fastGrowing_add_two_le_towerStep_three_mul k n hn
  have h3m_le_tower : ∀ m : ℕ, 3 * (m + 4) ≤ tower (m + 3) := by
    intro m
    induction m with
    | zero =>
      show 12 ≤ tower 3
      norm_num [tower]
    | succ m ih =>
      have hm1 : m + 1 + 3 = (m + 3) + 1 := by omega
      rw [hm1, tower]
      have hge4 : 4 ≤ tower (m + 3) := by omega
      have hpow : 3 * tower (m + 3) ≤ 2 ^ tower (m + 3) := three_mul_le_two_pow hge4
      omega
  have h3n_le_tower : 3 * n ≤ tower (n - 1) := by
    have h := h3m_le_tower (n - 4)
    have h1' : n - 4 + 4 = n := by omega
    have h2' : n - 4 + 3 = n - 1 := by omega
    rwa [h1', h2'] at h
  have h3n_le : 3 * n ≤ towerStep (k + 1) (n - 1) := by
    calc 3 * n ≤ tower (n - 1) := h3n_le_tower
      _ = towerStep 1 (n - 1) := (towerStep_one_eq_tower _).symm
      _ ≤ towerStep (k + 1) (n - 1) := towerStep_mono_left (Nat.succ_le_succ (Nat.zero_le k)) _
  have hn_eq : (n - 1) + 1 = n := by omega
  have h2 : towerStep k (3 * n) ≤ towerStep (k + 1) n := by
    conv_rhs => rw [← hn_eq]
    simp only [towerStep, Function.iterate_succ_apply']
    exact towerStep_mono_right k h3n_le
  exact le_trans h1 h2


/-! ### Part 6: Two Sharp 1D Frustration-Free No-Go Traps -/

/-- **No-Go Trap 1 (Static-Wall-Mask Trap)**:
    If a 2-local interaction `h` on `W ⊕ B` restricts on `B × B` into the kernel of an inner
    interaction `hBody` that is frustrated at length `M_B`, then NO basis configuration `s`
    in the support of ANY length-`L` ground state of `h` can contain `M_B` consecutive body
    sites (`Sum.inr`). Consequently, wall-mask-preserving static walls cannot stretch body
    segment widths beyond `M_B - 1` without a separate inner tensor track. -/
theorem static_wall_mask_no_long_body_run {W B : Type*} [Fintype W] [Fintype B]
    {d dB M_B L : ℕ} (e : W ⊕ B ≃ Fin d) (eB : B ≃ Fin dB)
    {h : TwoQuditOp d} {hBody : TwoQuditOp dB}
    (hRestrict : ∀ v : TwoQudit d, v ∈ opKerQ h →
      (fun p : Fin dB × Fin dB =>
        v (e (Sum.inr (eB.symm p.1)), e (Sum.inr (eB.symm p.2)))) ∈ opKerQ hBody)
    (hBodyFrust : ¬ IsFF1DOpenQ hBody M_B)
    {ψ : QState d (Fin L)} (hψ_sat : ∀ (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ h i ⟨i.val + 1, hi⟩ ψ = 0)
    (s₀ : Fin L → Fin d) (hs₀ : ψ s₀ ≠ 0) :
    ∀ start : ℕ, (hst : start + M_B ≤ L) →
      ∃ off : Fin M_B, (e.symm (s₀ ⟨start + off.val, by have := off.isLt; omega⟩)).isLeft = true := by
  classical
  intro start hst
  by_contra hall
  push Not at hall
  have hbody : ∀ off : Fin M_B,
      (e.symm (s₀ ⟨start + off.val, by have := off.isLt; omega⟩)).isLeft = false := by
    intro off
    cases hm : (e.symm (s₀ ⟨start + off.val, by have := off.isLt; omega⟩)).isLeft
    · rfl
    · exact absurd hm (hall off)
  let embed (a : Fin M_B → Fin dB) : Fin L → Fin d := fun k =>
    if hk : start ≤ k.val ∧ k.val < start + M_B then
      e (Sum.inr (eB.symm (a ⟨k.val - start, by omega⟩)))
    else s₀ k
  let ψSub : QState dB (Fin M_B) := fun a => ψ (embed a)
  apply hBodyFrust
  refine ⟨ψSub, ?_, fun j hj => ?_⟩
  · intro h0
    have ha_ex : ∀ off : Fin M_B, ∃ b : B,
        e.symm (s₀ ⟨start + off.val, by have := off.isLt; omega⟩) = Sum.inr b := by
      intro off
      have hb := hbody off
      cases hs : e.symm (s₀ ⟨start + off.val, by have := off.isLt; omega⟩) with
      | inl _ => rw [hs] at hb; simp at hb
      | inr b => exact ⟨b, rfl⟩
    let a₀ : Fin M_B → Fin dB := fun off => eB (Classical.choose (ha_ex off))
    have heq : embed a₀ = s₀ := by
      funext k; simp only [embed]
      split_ifs with hk
      · let off : Fin M_B := ⟨k.val - start, by omega⟩
        have hk_eq : (⟨start + off.val, by have := off.isLt; omega⟩ : Fin L) = k :=
          Fin.ext (by dsimp [off]; omega)
        have hspec := Classical.choose_spec (ha_ex off)
        change e (Sum.inr (eB.symm (a₀ off))) = s₀ k
        simp only [a₀, Equiv.symm_apply_apply]
        rw [← hspec, Equiv.apply_symm_apply, hk_eq]
      · rfl
    exact hs₀ (by simpa [ψSub, heq] using congr_fun h0 a₀)
  · let j1 : Fin M_B := ⟨j.val + 1, hj⟩
    have hne_j : j ≠ j1 := by intro e; have := congr_arg Fin.val e; dsimp [j1] at this; omega
    let i : Fin L := ⟨start + j.val, by omega⟩
    let i1 : Fin L := ⟨i.val + 1, by dsimp [i]; omega⟩
    have hi : i.val + 1 < L := by dsimp [i]; omega
    have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
    rw [applyTwoSiteQ_eq_zero_iff hBody hne_j]
    intro aBg
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne_i ψ).mp (hψ_sat i hi)) (embed aBg)
    have hres := hRestrict _ hker
    have hslice : sliceQ ψSub j j1 aBg =
        (fun p : Fin dB × Fin dB =>
          sliceQ ψ i i1 (embed aBg) (e (Sum.inr (eB.symm p.1)), e (Sum.inr (eB.symm p.2)))) := by
      ext ⟨p₁, p₂⟩
      simp only [sliceQ, ψSub]
      congr 1; ext k
      simp only [embed, setTwoQ]
      by_cases h1 : k = i
      · subst h1
        have hkin : start ≤ i.val ∧ i.val < start + M_B := by dsimp [i]; omega
        have hj_eq : (⟨i.val - start, by omega⟩ : Fin M_B) = j := Fin.ext (by dsimp [i]; omega)
        simp [hkin, hj_eq]
      · by_cases h2 : k = i1
        · subst h2
          have hkin : start ≤ i1.val ∧ i1.val < start + M_B := by dsimp [i1, i]; omega
          have hj1_eq : (⟨i1.val - start, by omega⟩ : Fin M_B) = j1 :=
            Fin.ext (by dsimp [i1, i, j1]; omega)
          have hne_jj : j1 ≠ j := hne_j.symm
          simp [hkin, hj1_eq, hne_jj, h1]
        · by_cases hkin : start ≤ k.val ∧ k.val < start + M_B
          · have hkj : (⟨k.val - start, by omega⟩ : Fin M_B) ≠ j := by
              intro eq'; apply h1; apply Fin.ext
              have := congr_arg Fin.val eq'; dsimp [i] at this ⊢; omega
            have hkj1 : (⟨k.val - start, by omega⟩ : Fin M_B) ≠ j1 := by
              intro eq'; apply h2; apply Fin.ext
              have := congr_arg Fin.val eq'; dsimp [i1, i, j1] at this ⊢; omega
            simp [hkin, h1, h2, hkj, hkj1]
          · simp [hkin, h1, h2]
    rw [hslice]
    exact hres

/-- Sector tag for a single-head directional partition `L ⊕ H ⊕ R`:
    `0` = left field (`L`), `1` = head (`H`), `2` = right field (`R`). -/
def dirSector {L_ty H_ty R_ty : Type*} : (L_ty ⊕ H_ty) ⊕ R_ty → Fin 3
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr _ => 2

/-- **No-Go Trap 2 (Single-Head Directional-Field Trap)**:
    For ANY 2-local operator `h : TwoQuditOp d` (no PSD or Hermiticity needed!) partitioned as
    `L ⊕ H ⊕ R` whose kernel vanishes on `(R, L)`, `(R, H)`, `(H, L)`, and `(H, H)`, if the
    `L`-sector restriction is frustrated at `M_L` and the `R`-sector restriction is frustrated
    at `M_R`, then `h` is frustrated at `M_L + M_R` (`¬ IsFF1DOpenQ h (M_L + M_R)`). -/
theorem single_head_directional_field_cutoff_bound
    {L_ty H_ty R_ty : Type*} [Fintype L_ty] [Fintype H_ty] [Fintype R_ty]
    {d dL dR M_L M_R : ℕ}
    (e : (L_ty ⊕ H_ty) ⊕ R_ty ≃ Fin d) (eL : L_ty ≃ Fin dL) (eR : R_ty ≃ Fin dR)
    {h : TwoQuditOp d} {hL : TwoQuditOp dL} {hR : TwoQuditOp dR}
    (hRestrictL : ∀ v : TwoQudit d, v ∈ opKerQ h →
      (fun p : Fin dL × Fin dL =>
        v (e (Sum.inl (Sum.inl (eL.symm p.1))), e (Sum.inl (Sum.inl (eL.symm p.2))))) ∈ opKerQ hL)
    (hRestrictR : ∀ v : TwoQudit d, v ∈ opKerQ h →
      (fun p : Fin dR × Fin dR =>
        v (e (Sum.inr (eR.symm p.1)), e (Sum.inr (eR.symm p.2)))) ∈ opKerQ hR)
    (hForbDir : ∀ v : TwoQudit d, v ∈ opKerQ h → ∀ x y : (L_ty ⊕ H_ty) ⊕ R_ty,
      (dirSector x = 2 ∧ dirSector y = 0) ∨
      (dirSector x = 2 ∧ dirSector y = 1) ∨
      (dirSector x = 1 ∧ dirSector y = 0) ∨
      (dirSector x = 1 ∧ dirSector y = 1) →
      v (e x, e y) = 0)
    (hLFrust : ¬ IsFF1DOpenQ hL M_L)
    (hRFrust : ¬ IsFF1DOpenQ hR M_R) :
    ¬ IsFF1DOpenQ h (M_L + M_R) := by
  classical
  let N := M_L + M_R
  rintro ⟨ψ, hψ_ne, hψ_sat⟩
  have hex : ∃ s₀ : Fin N → Fin d, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let sec : Fin N → Fin 3 := fun k => dirSector (e.symm (s₀ k))
  -- Step 1: Adjacent sites satisfy strict directional monotonicity:
  -- if `sec i ≥ 1` then `sec (i + 1) = 2`!
  have hadj : ∀ (i : Fin N) (hi : i.val + 1 < N), 1 ≤ (sec i).val → sec ⟨i.val + 1, hi⟩ = 2 := by
    intro i hi h1
    let i1 : Fin N := ⟨i.val + 1, hi⟩
    have hne : i ≠ i1 := by intro eq'; have := congr_arg Fin.val eq'; dsimp [i1] at this; omega
    have hker := ((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ_sat i hi)) s₀
    by_contra hne2
    have hforb :
        (sec i = 2 ∧ sec i1 = 0) ∨ (sec i = 2 ∧ sec i1 = 1) ∨
        (sec i = 1 ∧ sec i1 = 0) ∨ (sec i = 1 ∧ sec i1 = 1) := by
      have hsi := (sec i).isLt
      have hsi1 := (sec i1).isLt
      have hne2' : (sec i1).val ≠ 2 := fun hv => hne2 (Fin.ext hv)
      have hi_or : (sec i).val = 1 ∨ (sec i).val = 2 := by omega
      have hi1_or : (sec i1).val = 0 ∨ (sec i1).val = 1 := by omega
      rcases hi_or with h1' | h1' <;> rcases hi1_or with h2' | h2'
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h1', Fin.ext h2'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext h1', Fin.ext h2'⟩))
      · exact Or.inl ⟨Fin.ext h1', Fin.ext h2'⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1', Fin.ext h2'⟩)
    have h0 := hForbDir _ hker (e.symm (s₀ i)) (e.symm (s₀ i1)) hforb
    simp only [Equiv.apply_symm_apply, sliceQ, setTwoQ_self] at h0
    exact hs₀ h0
  -- Step 2: By induction, once `sec i ≥ 1`, every strictly later site `j > i` has `sec j = 2`!
  have hafter : ∀ (i j : Fin N), 1 ≤ (sec i).val → i.val < j.val → sec j = 2 := by
    intro i j h1 hlt
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    induction m generalizing j with
    | zero =>
      have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj_eq]; exact hadj i (by omega) h1
    | succ m ih =>
      let jprev : Fin N := ⟨i.val + 1 + m, by omega⟩
      have hprev : sec jprev = 2 := ih jprev (by dsimp [jprev]; omega) rfl
      have hj_eq : j = ⟨jprev.val + 1, by dsimp [jprev]; omega⟩ := Fin.ext (by dsimp [jprev]; omega)
      rw [hj_eq]
      exact hadj jprev (by dsimp [jprev]; omega) (by rw [hprev]; decide)
  -- Step 3: Either the first `M_L` sites are ALL in sector `0` (`L`), OR the last `M_R` sites
  -- are ALL in sector `2` (`R`)!
  by_cases hLeftAll : ∀ off : Fin M_L, sec ⟨off.val, by have := off.isLt; omega⟩ = 0
  · -- Restrict to `L` on `[0, M_L)` using `static_wall_mask_no_long_body_run`!
    let eSwap : (H_ty ⊕ R_ty) ⊕ L_ty ≃ Fin d :=
      { toFun := fun
          | Sum.inl (Sum.inl h_) => e (Sum.inl (Sum.inr h_))
          | Sum.inl (Sum.inr r_) => e (Sum.inr r_)
          | Sum.inr l_ => e (Sum.inl (Sum.inl l_))
        invFun := fun x => match e.symm x with
          | Sum.inl (Sum.inl l_) => Sum.inr l_
          | Sum.inl (Sum.inr h_) => Sum.inl (Sum.inl h_)
          | Sum.inr r_ => Sum.inl (Sum.inr r_)
        left_inv := fun x => by rcases x with (h_ | r_) | l_ <;> simp
        right_inv := fun x => by
          cases hx : e.symm x with
          | inl lh =>
            cases lh with
            | inl l_ => simp only [hx]; exact ((Equiv.symm_apply_eq e).mp hx).symm
            | inr h_ => simp only [hx]; exact ((Equiv.symm_apply_eq e).mp hx).symm
          | inr r_ => simp only [hx]; exact ((Equiv.symm_apply_eq e).mp hx).symm }
    obtain ⟨off, hoff⟩ := static_wall_mask_no_long_body_run eSwap eL
      (fun v hv => by simpa [eSwap] using hRestrictL v hv) hLFrust hψ_sat s₀ hs₀ 0 (by omega)
    have h0 := hLeftAll off
    have hsec0 : dirSector (e.symm (s₀ ⟨off.val, by have := off.isLt; omega⟩)) = 0 := h0
    cases hx : e.symm (s₀ ⟨off.val, by have := off.isLt; omega⟩) with
    | inl lh =>
      cases lh with
      | inl l_ =>
        have : eSwap.symm (s₀ ⟨off.val, by have := off.isLt; omega⟩) = Sum.inr l_ := by
          simp [eSwap, hx]
        simp only [Nat.zero_add] at hoff
        rw [this] at hoff; simp at hoff
      | inr h_ => rw [hx] at hsec0; simp [dirSector] at hsec0
    | inr r_ => rw [hx] at hsec0; simp [dirSector] at hsec0
  · -- Some site `p < M_L` has `sec p ≥ 1`, so ALL sites `M_L .. M_L + M_R - 1` have `sec = 2` (`R`)!
    push Not at hLeftAll
    rcases hLeftAll with ⟨p, hp⟩
    have hp_ge1 : 1 ≤ (sec ⟨p.val, by have := p.isLt; omega⟩).val := by
      have hne0 : (sec ⟨p.val, by have := p.isLt; omega⟩).val ≠ 0 := fun hv => hp (Fin.ext hv)
      omega
    have hRightAll : ∀ off : Fin M_R,
        sec ⟨M_L + off.val, by have := off.isLt; omega⟩ = 2 := by
      intro off
      exact hafter ⟨p.val, by have := p.isLt; omega⟩ ⟨M_L + off.val, by have := off.isLt; omega⟩
        hp_ge1 (by dsimp; have := p.isLt; omega)
    obtain ⟨off, hoff⟩ := static_wall_mask_no_long_body_run e eR hRestrictR hRFrust
      hψ_sat s₀ hs₀ M_L le_rfl
    have h2 := hRightAll off
    have hsec2 : dirSector (e.symm (s₀ ⟨M_L + off.val, by have := off.isLt; omega⟩)) = 2 := h2
    cases hx : e.symm (s₀ ⟨M_L + off.val, by have := off.isLt; omega⟩) with
    | inl lh =>
      cases lh <;> (rw [hx] at hsec2; simp [dirSector] at hsec2)
    | inr r_ =>
      rw [hx] at hoff; simp at hoff

end PU2
