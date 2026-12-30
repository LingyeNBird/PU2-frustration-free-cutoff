module

public import PU2.QuditBasic
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


/-!
# PU2.QuadSuperlinear: Explicit `Ω(d²)` Superlinear Quantum Lower Bounds for All `d ≥ 1`

This module constructs an explicit, purely binomial positive-semidefinite nearest-neighbour
two-qudit interaction `quadSuperlinearOp d` on `ℂ^d` for EVERY local dimension `d ≥ 1`:
  `x_0^2 = 0`,   `x_i x_j = x_{i+1}^2`   (`0 ≤ i < j < d`),
and proves its EXACT frustration-freeness cutoff:
- **Frustration-free at `L = d * (d + 1) / 2`** (`isFF1DOpenQ_quadSuperlinear`):
  Constructed via an explicit deterministic Lehmer-state automaton `varBAct`, giving a
  `{0, 1}`-valued ground state nonzero on `x_{d-1}^d ⋯ x_1^2 x_0`.
- **Frustrated at `L = d * (d + 1) / 2 + 1`** (`not_isFF1DOpenQ_quadSuperlinear`):
  Proved via an elementary associativity cascade (`x_k^{k+2} = 0` for every `k < d`) combined
  with well-founded base-`d` ascent reduction and pigeonhole on weakly decreasing words.

### Consequences
- `qudit_1d_open_quadratic_lower`: For EVERY `d ≥ 1`, there exists a PSD two-qudit operator
  `h : TwoQuditOp d` that is 1D open frustration-free at `L = d * (d + 1) / 2` and frustrated
  at `L = d * (d + 1) / 2 + 1`.
- `qudit_2d_open_quadratic_lower`: Lifting with `hV = 0 ⪰ 0` gives the identical `Ω(d²)`
  lower bound `L_min^{2D,open}(d) ≥ d * (d + 1) / 2 + 1` for EVERY `d ≥ 1`.

In particular, `L_min^{1D,open}(d) / d → ∞` as `d → ∞`, strictly separating quantum 1D open
frustration-freeness cutoffs from the linear `d + 1` cutoffs of classical diagonal,
commutative (bosonic), and antisymmetric (fermionic) interactions!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: The Binomial Interaction `quadSuperlinearOp d` and Its Exact Kernel -/

/-- The binomial relation vector indexed by `p = (i, j) : Fin d × Fin d`:
    - `(0, 0) ↦ |0, 0⟩`
    - `(i, j)` with `i < j` `↦ |i, j⟩ - |i+1, i+1⟩`
    - all other pairs `↦ 0`. -/
def varBRel (d : ℕ) (p : Fin d × Fin d) : TwoQudit d :=
  if p.1.val = 0 ∧ p.2.val = 0 then
    Pi.single p 1
  else if h : p.1.val < p.2.val then
    let s : Fin d := ⟨p.1.val + 1, lt_of_le_of_lt h p.2.isLt⟩
    Pi.single p 1 - Pi.single (s, s) 1
  else
    0

/-- Positive-semidefinite two-qudit Hamiltonian `∑_p |varBRel d p⟩⟨varBRel d p|`. -/
def quadSuperlinearOp (d : ℕ) : TwoQuditOp d :=
  ∑ p : Fin d × Fin d, rankOneOpQ (varBRel d p)

theorem posSemidef_quadSuperlinearOp (d : ℕ) : (quadSuperlinearOp d).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin d × Fin d)), (∑ p ∈ s, rankOneOpQ (varBRel d p)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (varBRel d a)).add ih
  exact hgen Finset.univ

lemma mem_opKerQ_quadSuperlinearOp_iff_dot (d : ℕ) (v : TwoQudit d) :
    v ∈ opKerQ (quadSuperlinearOp d) ↔ ∀ p : Fin d × Fin d, star (varBRel d p) ⬝ᵥ v = 0 := by
  have hpsd := posSemidef_quadSuperlinearOp d
  change quadSuperlinearOp d *ᵥ v = 0 ↔ ∀ p : Fin d × Fin d, star (varBRel d p) ⬝ᵥ v = 0
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexpand : star v ⬝ᵥ (quadSuperlinearOp d *ᵥ v) =
      ∑ p : Fin d × Fin d, star (star (varBRel d p) ⬝ᵥ v) * (star (varBRel d p) ⬝ᵥ v) := by
    simp only [quadSuperlinearOp, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun p _ => dotProduct_rankOneOpQ (varBRel d p) v
  rw [hexpand]
  constructor
  · intro hsum p
    have hre_nonneg : ∀ q : Fin d × Fin d,
        0 ≤ (star (star (varBRel d q) ⬝ᵥ v) * (star (varBRel d q) ⬝ᵥ v)).re := by
      intro q
      have := Complex.mul_conj (star (varBRel d q) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (varBRel d q) ⬝ᵥ v) * (star (varBRel d q) ⬝ᵥ v)).re
      rw [this]
      exact Complex.normSq_nonneg _
    have hre0 : ∑ q : Fin d × Fin d,
        (star (star (varBRel d q) ⬝ᵥ v) * (star (varBRel d q) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ q : Fin d × Fin d,
          star (star (varBRel d q) ⬝ᵥ v) * (star (varBRel d q) ⬝ᵥ v)).re =
          ∑ q : Fin d × Fin d,
            (star (star (varBRel d q) ⬝ᵥ v) * (star (varBRel d q) ⬝ᵥ v)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [h2, Complex.zero_re] at h1
      exact h1
    have hp0 : (star (star (varBRel d p) ⬝ᵥ v) * (star (varBRel d p) ⬝ᵥ v)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hre_nonneg q)).mp hre0 p (Finset.mem_univ p)
    have hmul : starRingEnd ℂ (star (varBRel d p) ⬝ᵥ v) * (star (varBRel d p) ⬝ᵥ v) =
        (Complex.normSq (star (varBRel d p) ⬝ᵥ v) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    change (starRingEnd ℂ (star (varBRel d p) ⬝ᵥ v) * (star (varBRel d p) ⬝ᵥ v)).re = 0 at hp0
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_zero] at hp0
    exact hp0
  · intro hall
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [hall p]

lemma star_pi_single_one_dotProduct {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (v : α → ℂ) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ v = v a := by
  simp only [dotProduct, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Exact kernel characterization of `quadSuperlinearOp d`:
    `v ∈ ker ↔ v (0, 0) = 0 ∧ ∀ i < j, v (i, j) = v (i+1, i+1)`. -/
lemma mem_opKerQ_quadSuperlinearOp_iff (d : ℕ) (v : TwoQudit d) :
    v ∈ opKerQ (quadSuperlinearOp d) ↔
      (∀ z : Fin d, z.val = 0 → v (z, z) = 0) ∧
      (∀ (i j : Fin d) (h : i.val < j.val),
        v (i, j) = v (⟨i.val + 1, lt_of_le_of_lt h j.isLt⟩,
                      ⟨i.val + 1, lt_of_le_of_lt h j.isLt⟩)) := by
  rw [mem_opKerQ_quadSuperlinearOp_iff_dot]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro z hz
      have h0 := hall (z, z)
      simp only [varBRel, hz, and_self, ↓reduceIte, star_pi_single_one_dotProduct] at h0
      exact h0
    · intro i j hij
      have h0 := hall (i, j)
      have hnot0 : ¬ (i.val = 0 ∧ j.val = 0) := by omega
      simp only [varBRel, hnot0, ↓reduceIte, hij, ↓reduceDIte, star_sub, sub_dotProduct,
        star_pi_single_one_dotProduct] at h0
      exact sub_eq_zero.mp h0
  · rintro ⟨hz, hij⟩ ⟨i, j⟩
    by_cases h0 : i.val = 0 ∧ j.val = 0
    · have hi0 : i = j := Fin.ext (by omega)
      subst hi0
      simp only [varBRel, h0.1, and_self, ↓reduceIte, star_pi_single_one_dotProduct]
      exact hz i h0.1
    · by_cases hlt : i.val < j.val
      · simp only [varBRel, h0, ↓reduceIte, hlt, ↓reduceDIte, star_sub, sub_dotProduct,
          star_pi_single_one_dotProduct]
        exact sub_eq_zero.mpr (hij i j hlt)
      · simp [varBRel, h0, hlt]

/-! ### Part 2: Deterministic Lehmer-State Automaton & FF Proof at `L = d * (d + 1) / 2` -/

/-- Auxiliary upward search for the smallest index `k' ∈ [k, limit)` with `c k' > 0`. -/
def firstPosAux {d : ℕ} (c : Fin d → ℕ) (limit : ℕ) (hlim : limit ≤ d) (k : ℕ) : Option (Fin d) :=
  if hk : k < limit then
    if 0 < c ⟨k, lt_of_lt_of_le hk hlim⟩ then
      some ⟨k, lt_of_lt_of_le hk hlim⟩
    else
      firstPosAux c limit hlim (k + 1)
  else
    none
termination_by limit - k

/-- Smallest index `i : Fin d` with `i.val < j.val` and `c i > 0`. -/
def firstPosLt {d : ℕ} (c : Fin d → ℕ) (j : Fin d) : Option (Fin d) :=
  firstPosAux c j.val (Nat.le_of_lt j.isLt) 0

lemma firstPosAux_spec_some {d : ℕ} (c : Fin d → ℕ) (limit : ℕ) (hlim : limit ≤ d) (k : ℕ)
    (i : Fin d) :
    firstPosAux c limit hlim k = some i ↔
      k ≤ i.val ∧ i.val < limit ∧ 0 < c i ∧ ∀ m : Fin d, k ≤ m.val → m.val < i.val → c m = 0 := by
  fun_induction firstPosAux c limit hlim k with
  | case1 k hk hpos =>
    constructor
    · intro heq
      have hi : (⟨k, lt_of_lt_of_le hk hlim⟩ : Fin d) = i := Option.some.inj heq
      subst hi
      refine ⟨le_rfl, hk, hpos, fun m hm1 hm2 => by dsimp at hm2; omega⟩
    · rintro ⟨hk1, _, _, hall⟩
      have heq : i.val = k := by
        by_contra hne
        have hlt : k < i.val := by omega
        have h0 := hall ⟨k, lt_of_lt_of_le hk hlim⟩ le_rfl hlt
        omega
      congr 1
      exact Fin.ext heq.symm
  | case2 k hk hnotpos ih =>
    have hczero : c ⟨k, lt_of_lt_of_le hk hlim⟩ = 0 := by omega
    rw [ih]
    constructor
    · rintro ⟨hk1, hlt, hpos, hall⟩
      refine ⟨by omega, hlt, hpos, fun m hm1 hm2 => ?_⟩
      by_cases hmk : m.val = k
      · have : m = ⟨k, lt_of_lt_of_le hk hlim⟩ := Fin.ext hmk
        rw [this]; exact hczero
      · exact hall m (by omega) hm2
    · rintro ⟨hk1, hlt, hpos, hall⟩
      have hne : i.val ≠ k := by
        intro heq
        have : i = ⟨k, lt_of_lt_of_le hk hlim⟩ := Fin.ext heq
        rw [this] at hpos; omega
      exact ⟨by omega, hlt, hpos, fun m hm1 hm2 => hall m (by omega) hm2⟩
  | case3 k hk =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hk1, hlt, _, _⟩
    omega

lemma firstPosAux_spec_none {d : ℕ} (c : Fin d → ℕ) (limit : ℕ) (hlim : limit ≤ d) (k : ℕ) :
    firstPosAux c limit hlim k = none ↔ ∀ m : Fin d, k ≤ m.val → m.val < limit → c m = 0 := by
  fun_induction firstPosAux c limit hlim k with
  | case1 k hk hpos =>
    simp only [reduceCtorEq, false_iff]
    intro hall
    have := hall ⟨k, lt_of_lt_of_le hk hlim⟩ le_rfl hk
    omega
  | case2 k hk hnotpos ih =>
    have hczero : c ⟨k, lt_of_lt_of_le hk hlim⟩ = 0 := by omega
    rw [ih]
    constructor
    · intro hall m hm1 hm2
      by_cases hmk : m.val = k
      · have : m = ⟨k, lt_of_lt_of_le hk hlim⟩ := Fin.ext hmk
        rw [this]; exact hczero
      · exact hall m (by omega) hm2
    · intro hall m hm1 hm2
      exact hall m (by omega) hm2
  | case3 k hk =>
    simp only [true_iff]
    intro m hm1 hm2
    omega

lemma firstPosLt_eq_some_iff {d : ℕ} (c : Fin d → ℕ) (j i : Fin d) :
    firstPosLt c j = some i ↔
      i.val < j.val ∧ 0 < c i ∧ ∀ m : Fin d, m.val < i.val → c m = 0 := by
  unfold firstPosLt
  rw [firstPosAux_spec_some]
  simp

lemma firstPosLt_eq_none_iff {d : ℕ} (c : Fin d → ℕ) (j : Fin d) :
    firstPosLt c j = none ↔ ∀ m : Fin d, m.val < j.val → c m = 0 := by
  unfold firstPosLt
  rw [firstPosAux_spec_none]
  simp

/-- Deterministic partial right-action of generator `x_j` on Lehmer counter states `Fin d → ℕ`. -/
def varBAct {d : ℕ} (j : Fin d) (c : Fin d → ℕ) : Option (Fin d → ℕ) :=
  match firstPosLt c j with
  | some i =>
    if h : i.val + 1 < d then
      let s : Fin d := ⟨i.val + 1, h⟩
      let nv := c s + c i + 1
      if nv < s.val + 2 then
        some (Function.update (Function.update c i 0) s nv)
      else
        none
    else
      none
  | none =>
    let nv := c j + 1
    if nv < j.val + 2 then
      some (Function.update c j nv)
    else
      none

/-- Relation 1 (`x_0^2 = 0`): applying `varBAct z` twice (`z.val = 0`) always returns `none`. -/
lemma varBAct_zero_zero {d : ℕ} (z : Fin d) (hz : z.val = 0) (c : Fin d → ℕ) :
    (varBAct z c).bind (varBAct z) = none := by
  have hfp : firstPosLt c z = none := (firstPosLt_eq_none_iff c z).mpr fun m hm => by omega
  simp only [varBAct, hfp]
  split_ifs with h1
  · have hcz : c z = 0 := by omega
    have hfp2 : firstPosLt (Function.update c z (c z + 1)) z = none :=
      (firstPosLt_eq_none_iff _ z).mpr fun m hm => by omega
    simp only [Option.bind_some, varBAct, hfp2, Function.update_self]
    have hnot : ¬ (c z + 1 + 1 < z.val + 2) := by omega
    simp [hnot]
  · rfl

/-- Relation 2 (`x_i x_j = x_{i+1}^2` for `i < j`): the two-step automaton transitions coincide
    identically on EVERY state `c : Fin d → ℕ`. -/
lemma varBAct_pair_eq {d : ℕ} (i j : Fin d) (hij : i.val < j.val) (c : Fin d → ℕ) :
    let s : Fin d := ⟨i.val + 1, lt_of_le_of_lt hij j.isLt⟩
    (varBAct i c).bind (varBAct j) = (varBAct s c).bind (varBAct s) := by
  intro s
  have hs_val : s.val = i.val + 1 := rfl
  have hs_le_j : s.val ≤ j.val := hij
  cases hfpi : firstPosLt c i with
  | some m =>
    -- Subcase 1: there is a nonzero coordinate `m < i`.
    obtain ⟨hmi, hcm, hltm⟩ := (firstPosLt_eq_some_iff c i m).mp hfpi
    have hfps : firstPosLt c s = some m :=
      (firstPosLt_eq_some_iff c s m).mpr ⟨by omega, hcm, hltm⟩
    have hm1_lt : m.val + 1 < d := by omega
    let m1 : Fin d := ⟨m.val + 1, hm1_lt⟩
    simp only [varBAct, hfpi, hfps, hm1_lt, ↓reduceDIte]
    split_ifs with hbound
    · -- Both steps produce the exact same intermediate state `c'`.
      let c' : Fin d → ℕ := Function.update (Function.update c m 0) m1 (c m1 + c m + 1)
      have hm_ne_m1 : m ≠ m1 := by intro h; have := congr_arg Fin.val h; dsimp [m1] at this; omega
      have hc'm1 : 0 < c' m1 := by simp [c']
      have hc'_lt : ∀ k : Fin d, k.val < m1.val → c' k = 0 := by
        intro k hk
        have hkne1 : k ≠ m1 := by intro h; rw [h] at hk; exact lt_irrefl _ hk
        by_cases hkm : k = m
        · subst hkm; simp [c', hm_ne_m1]
        · have hlt : k.val < m.val := by
            have : k.val ≠ m.val := fun e => hkm (Fin.ext e)
            dsimp [m1] at hk; omega
          simp [c', hkne1, hkm, hltm k hlt]
      have hfpj' : firstPosLt c' j = some m1 :=
        (firstPosLt_eq_some_iff c' j m1).mpr ⟨by dsimp [m1]; omega, hc'm1, hc'_lt⟩
      have hfps' : firstPosLt c' s = some m1 :=
        (firstPosLt_eq_some_iff c' s m1).mpr ⟨by dsimp [m1]; omega, hc'm1, hc'_lt⟩
      change varBAct j c' = varBAct s c'
      simp only [varBAct, hfpj', hfps']
    · rfl
  | none =>
    -- All coordinates `< i` are zero. Split on whether `c i > 0` or `c i = 0`.
    have hlti := (firstPosLt_eq_none_iff c i).mp hfpi
    by_cases hci : 0 < c i
    · -- Subcase 2: `c i > 0`, so `firstPosLt c s = some i`.
      have hfps : firstPosLt c s = some i :=
        (firstPosLt_eq_some_iff c s i).mpr ⟨by omega, hci, hlti⟩
      have hi1_lt : i.val + 1 < d := lt_of_le_of_lt hij j.isLt
      have hi_ne_s : i ≠ s := by intro h; have := congr_arg Fin.val h; omega
      simp only [varBAct, hfpi, hfps, hi1_lt, ↓reduceDIte]
      split_ifs with hL1 hR1
      · -- Both step 1s succeed.
        let cL : Fin d → ℕ := Function.update c i (c i + 1)
        let cR : Fin d → ℕ := Function.update (Function.update c i 0) s (c s + c i + 1)
        have hfpL : firstPosLt cL j = some i := by
          refine (firstPosLt_eq_some_iff cL j i).mpr ⟨hij, ?_, ?_⟩
          · simp [cL]
          · intro k hk
            have hki : k ≠ i := by intro h; rw [h] at hk; exact lt_irrefl _ hk
            simp [cL, hki, hlti k hk]
        have hfpR : firstPosLt cR s = none := by
          refine (firstPosLt_eq_none_iff cR s).mpr fun k hk => ?_
          have hks : k ≠ s := by intro h; rw [h] at hk; exact lt_irrefl _ hk
          by_cases hki : k = i
          · subst hki; simp [cR, hi_ne_s]
          · have hlt : k.val < i.val := by
              have : k.val ≠ i.val := fun e => hki (Fin.ext e)
              omega
            simp [cR, hks, hki, hlti k hlt]
        change varBAct j cL = varBAct s cR
        simp only [varBAct, hfpL, hfpR, hi1_lt, ↓reduceDIte]
        have hcLs : cL s = c s := by simp [cL, hi_ne_s.symm]
        have hcLi : cL i = c i + 1 := by simp [cL]
        have hcRs : cR s = c s + c i + 1 := by simp [cR]
        have hval_eq : cL s + cL i + 1 = cR s + 1 := by rw [hcLs, hcLi, hcRs]; omega
        change (if cL s + cL i + 1 < s.val + 2 then
          some (Function.update (Function.update cL i 0) s (cL s + cL i + 1)) else none) = _
        simp only [hval_eq]
        split_ifs with h2
        · congr 1
          ext k
          simp only [cL, cR, Function.update_apply]
          by_cases hks : k = s
          · simp [hks]
          · by_cases hki : k = i <;> simp [hks, hki, hi_ne_s]
        · rfl
      · -- LHS step 1 succeeds, RHS step 1 fails (`c s + c i + 1 ≥ s.val + 2`).
        let cL : Fin d → ℕ := Function.update c i (c i + 1)
        have hfpL : firstPosLt cL j = some i := by
          refine (firstPosLt_eq_some_iff cL j i).mpr ⟨hij, ?_, ?_⟩
          · simp [cL]
          · intro k hk
            have hki : k ≠ i := by intro h; rw [h] at hk; exact lt_irrefl _ hk
            simp [cL, hki, hlti k hk]
        change varBAct j cL = none
        simp only [varBAct, hfpL, hi1_lt, ↓reduceDIte]
        have hcLs : cL s = c s := by simp [cL, hi_ne_s.symm]
        have hcLi : cL i = c i + 1 := by simp [cL]
        change (if cL s + cL i + 1 < s.val + 2 then
          some (Function.update (Function.update cL i 0) s (cL s + cL i + 1)) else none) = none
        rw [hcLs, hcLi]
        change ¬ (c s + c i + 1 < s.val + 2) at hR1
        have hfail : ¬ (c s + (c i + 1) + 1 < s.val + 2) := by omega
        simp [hfail]
      · -- LHS step 1 fails (`c i + 1 ≥ i.val + 2`), RHS step 1 succeeds (`c s + c i + 1 < i.val + 3`).
        let cR : Fin d → ℕ := Function.update (Function.update c i 0) s (c s + c i + 1)
        have hfpR : firstPosLt cR s = none := by
          refine (firstPosLt_eq_none_iff cR s).mpr fun k hk => ?_
          have hks : k ≠ s := by intro h; rw [h] at hk; exact lt_irrefl _ hk
          by_cases hki : k = i
          · subst hki; simp [cR, hi_ne_s]
          · have hlt : k.val < i.val := by
              have : k.val ≠ i.val := fun e => hki (Fin.ext e)
              omega
            simp [cR, hks, hki, hlti k hlt]
        change none = varBAct s cR
        simp only [varBAct, hfpR]
        have hcRs : cR s = c s + c i + 1 := by simp [cR]
        rw [hcRs]
        have hfail : ¬ (c s + c i + 1 + 1 < s.val + 2) := by omega
        simp [hfail]
      · rfl
    · -- Subcase 3: `c i = 0`, so all coordinates `< s` are zero.
      have hci0 : c i = 0 := by omega
      have hfps : firstPosLt c s = none := by
        refine (firstPosLt_eq_none_iff c s).mpr fun k hk => ?_
        by_cases hki : k = i
        · subst hki; exact hci0
        · have hlt : k.val < i.val := by
            have : k.val ≠ i.val := fun e => hki (Fin.ext e)
            omega
          exact hlti k hlt
      have hi1_lt : i.val + 1 < d := lt_of_le_of_lt hij j.isLt
      have hi_ne_s : i ≠ s := by intro h; have := congr_arg Fin.val h; omega
      have hL1 : c i + 1 < i.val + 2 := by omega
      simp only [varBAct, hfpi, hfps, hL1, ↓reduceIte]
      let cL : Fin d → ℕ := Function.update c i (c i + 1)
      have hfpL : firstPosLt cL j = some i := by
        refine (firstPosLt_eq_some_iff cL j i).mpr ⟨hij, ?_, ?_⟩
        · simp [cL]
        · intro k hk
          have hki : k ≠ i := by intro h; rw [h] at hk; exact lt_irrefl _ hk
          simp [cL, hki, hlti k hk]
      have hcLs : cL s = c s := by simp [cL, hi_ne_s.symm]
      have hcLi : cL i = 1 := by simp [cL, hci0]
      split_ifs with hR1
      · let cR : Fin d → ℕ := Function.update c s (c s + 1)
        have hfpR : firstPosLt cR s = none := by
          refine (firstPosLt_eq_none_iff cR s).mpr fun k hk => ?_
          have hks : k ≠ s := by intro h; rw [h] at hk; exact lt_irrefl _ hk
          simp [cR, hks, (firstPosLt_eq_none_iff c s).mp hfps k hk]
        change varBAct j cL = varBAct s cR
        simp only [varBAct, hfpL, hfpR, hi1_lt, ↓reduceDIte]
        change (if cL s + cL i + 1 < s.val + 2 then
          some (Function.update (Function.update cL i 0) s (cL s + cL i + 1)) else none) = _
        rw [hcLs, hcLi]
        have hcRs : cR s = c s + 1 := by simp [cR]
        rw [hcRs]
        split_ifs with h2
        · congr 1
          ext k
          simp only [cL, cR, Function.update_apply]
          by_cases hks : k = s
          · simp [hks]
          · by_cases hki : k = i
            · subst hki; simp [hi_ne_s, hci0]
            · simp [hks, hki]
        · rfl
      · change varBAct j cL = none
        simp only [varBAct, hfpL, hi1_lt, ↓reduceDIte]
        change (if cL s + cL i + 1 < s.val + 2 then
          some (Function.update (Function.update cL i 0) s (cL s + cL i + 1)) else none) = none
        rw [hcLs, hcLi]
        have hfail : ¬ (c s + 1 + 1 < s.val + 2) := by omega
        simp [hfail]

/-- Left-to-right evaluation of a word `w : List (Fin d)` in the `varBAct` automaton. -/
def varBEvalFrom {d : ℕ} : Option (Fin d → ℕ) → List (Fin d) → Option (Fin d → ℕ)
  | st, [] => st
  | st, a :: as => varBEvalFrom (st.bind (varBAct a)) as

lemma varBEvalFrom_none {d : ℕ} (w : List (Fin d)) : varBEvalFrom (d := d) none w = none := by
  induction w with
  | nil => rfl
  | cons a as ih => simp [varBEvalFrom, ih]

lemma varBEvalFrom_append {d : ℕ} (st : Option (Fin d → ℕ)) (u v : List (Fin d)) :
    varBEvalFrom st (u ++ v) = varBEvalFrom (varBEvalFrom st u) v := by
  induction u generalizing st with
  | nil => rfl
  | cons a as ih => simp [varBEvalFrom, ih]

/-- Automaton evaluation from the zero counter state `0 : Fin d → ℕ`. -/
def varBEval {d : ℕ} (w : List (Fin d)) : Option (Fin d → ℕ) :=
  varBEvalFrom (some (fun _ => 0)) w

lemma varBEval_zero_zero {d : ℕ} (u v : List (Fin d)) (z : Fin d) (hz : z.val = 0) :
    varBEval (u ++ z :: z :: v) = none := by
  unfold varBEval
  rw [varBEvalFrom_append]
  simp only [varBEvalFrom]
  cases h : varBEvalFrom (some (fun _ => 0)) u with
  | none => simp [varBEvalFrom_none]
  | some c =>
    simp only [Option.bind_some, varBAct_zero_zero z hz c, varBEvalFrom_none]

lemma varBEval_pair_eq {d : ℕ} (u v : List (Fin d)) (i j : Fin d) (hij : i.val < j.val) :
    let s : Fin d := ⟨i.val + 1, lt_of_le_of_lt hij j.isLt⟩
    varBEval (u ++ i :: j :: v) = varBEval (u ++ s :: s :: v) := by
  intro s
  unfold varBEval
  rw [varBEvalFrom_append, varBEvalFrom_append]
  simp only [varBEvalFrom]
  cases h : varBEvalFrom (some (fun _ => 0)) u with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    rw [varBAct_pair_eq i j hij c]

/-- The `{0, 1}`-valued automaton state at chain length `L`: `1` iff `varBEval` survives. -/
def varBState (d L : ℕ) : QState d (Fin L) :=
  fun s => if (varBEval (List.ofFn s)).isSome then 1 else 0

/-- Helper: replacing positions `i` and `i+1` in `List.ofFn t` decomposes as `u ++ [a, b] ++ v`. -/
lemma list_ofFn_setTwoQ_adj {d L : ℕ} (t : Fin L → Fin d) (i : Fin L) (hi : i.val + 1 < L)
    (a b : Fin d) :
    let u : List (Fin d) := List.ofFn fun k : Fin i.val => t ⟨k.val, lt_trans k.isLt i.isLt⟩
    let v : List (Fin d) :=
      List.ofFn fun k : Fin (L - (i.val + 2)) => t ⟨i.val + 2 + k.val, by omega⟩
    List.ofFn (setTwoQ t i ⟨i.val + 1, hi⟩ a b) = u ++ a :: b :: v := by
  intro u v
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  apply List.ext_getElem
  · simp [u, v]; omega
  · intro k hk1 hk2
    have hkL : k < L := by simpa using hk1
    rw [List.getElem_ofFn]
    by_cases h1 : k < i.val
    · rw [List.getElem_append_left (by simp [u]; exact h1)]
      have hne1 : (⟨k, hkL⟩ : Fin L) ≠ i := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hne2 : (⟨k, hkL⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      simp [u, setTwoQ, hne1, hne2]
    · rw [List.getElem_append_right (by simp [u]; omega)]
      simp only [u, List.length_ofFn]
      by_cases h2 : k = i.val
      · have hsub : k - i.val = 0 := by omega
        have heq : (⟨k, hkL⟩ : Fin L) = i := Fin.ext h2
        simp [hsub, heq, setTwoQ_first]
      · by_cases h3 : k = i.val + 1
        · have hsub : k - i.val = 1 := by omega
          have heq : (⟨k, hkL⟩ : Fin L) = ⟨i.val + 1, hi⟩ := Fin.ext h3
          simp [hsub, heq, setTwoQ_second _ hne]
        · have hsub : k - i.val = (k - (i.val + 2)) + 2 := by omega
          have hne1 : (⟨k, hkL⟩ : Fin L) ≠ i := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
          have hne2 : (⟨k, hkL⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          simp only [hsub, List.getElem_cons_succ, v, List.getElem_ofFn, setTwoQ, hne1, hne2,
            ↓reduceIte]
          congr 1
          exact Fin.ext (by dsimp; omega)

/-- For EVERY chain length `L`, `varBState d L` satisfies every local bond constraint of
    `quadSuperlinearOp d`. -/
lemma varBState_satisfies_bonds (d L : ℕ) :
    ∀ (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ (quadSuperlinearOp d) i ⟨i.val + 1, hi⟩ (varBState d L) = 0 := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (quadSuperlinearOp d) hne]
  intro t
  rw [mem_opKerQ_quadSuperlinearOp_iff]
  constructor
  · intro z hz
    simp only [sliceQ, varBState]
    rw [list_ofFn_setTwoQ_adj t i hi z z, varBEval_zero_zero _ _ z hz]
    simp
  · intro a b hab
    simp only [sliceQ, varBState]
    rw [list_ofFn_setTwoQ_adj t i hi a b, list_ofFn_setTwoQ_adj t i hi,
      varBEval_pair_eq _ _ a b hab]

/-- The explicit maximum-length surviving word `x_{k-1}^k ⋯ x_1^2 x_0^1`. -/
def varBMaxWordAux (d : ℕ) : (k : ℕ) → k ≤ d → List (Fin d)
  | 0, _ => []
  | k + 1, hk => List.replicate (k + 1) ⟨k, hk⟩ ++ varBMaxWordAux d k (Nat.le_of_succ_le hk)

lemma length_varBMaxWordAux (d : ℕ) (k : ℕ) (hk : k ≤ d) :
    (varBMaxWordAux d k hk).length = k * (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [varBMaxWordAux, List.length_append, List.length_replicate, ih (Nat.le_of_succ_le hk)]
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    omega

lemma varBEvalFrom_replicate_clean {d : ℕ} (a : Fin d) (r : ℕ) (c : Fin d → ℕ)
    (hlt : ∀ m : Fin d, m.val < a.val → c m = 0)
    (hfit : c a + r < a.val + 2) :
    varBEvalFrom (some c) (List.replicate r a) = some (Function.update c a (c a + r)) := by
  induction r generalizing c with
  | zero =>
    simp only [List.replicate_zero, varBEvalFrom, add_zero]
    congr 1; ext m; simp [Function.update_apply]
    intro h; subst h; rfl
  | succ r ih =>
    simp only [List.replicate_succ, varBEvalFrom, Option.bind_some]
    have hfp : firstPosLt c a = none := (firstPosLt_eq_none_iff c a).mpr hlt
    have h1 : c a + 1 < a.val + 2 := by omega
    simp only [varBAct, hfp, h1, ↓reduceIte]
    let c' := Function.update c a (c a + 1)
    have hlt' : ∀ m : Fin d, m.val < a.val → c' m = 0 := by
      intro m hm
      have hma : m ≠ a := by intro h; rw [h] at hm; exact lt_irrefl _ hm
      simp [c', hma, hlt m hm]
    have hfit' : c' a + r < a.val + 2 := by simp [c']; omega
    rw [ih c' hlt' hfit']
    congr 1
    ext m
    simp only [c', Function.update_apply]
    by_cases hma : m = a
    · simp [hma]; omega
    · simp [hma]

lemma varBEvalFrom_varBMaxWordAux {d : ℕ} (k : ℕ) (hk : k ≤ d) (c : Fin d → ℕ)
    (hzero : ∀ m : Fin d, m.val < k → c m = 0) :
    varBEvalFrom (some c) (varBMaxWordAux d k hk) =
      some (fun m : Fin d => if m.val < k then m.val + 1 else c m) := by
  induction k generalizing c with
  | zero =>
    simp [varBMaxWordAux, varBEvalFrom]
  | succ k ih =>
    simp only [varBMaxWordAux, varBEvalFrom_append]
    let a : Fin d := ⟨k, hk⟩
    have hca : c a = 0 := hzero a (by dsimp [a]; omega)
    have hlt : ∀ m : Fin d, m.val < a.val → c m = 0 := fun m hm => hzero m (by dsimp [a] at hm; omega)
    have hfit : c a + (k + 1) < a.val + 2 := by rw [hca]; dsimp [a]; omega
    rw [varBEvalFrom_replicate_clean a (k + 1) c hlt hfit]
    let c' := Function.update c a (c a + (k + 1))
    have hzero' : ∀ m : Fin d, m.val < k → c' m = 0 := by
      intro m hm
      have hma : m ≠ a := by intro h; have := congr_arg Fin.val h; dsimp [a] at this; omega
      simp [c', hma, hzero m (by omega)]
    rw [ih (Nat.le_of_succ_le hk) c' hzero']
    congr 1
    ext m
    by_cases hmk : m.val < k
    · have hmk1 : m.val < k + 1 := by omega
      simp [hmk, hmk1]
    · by_cases hmeq : m.val = k
      · have hma : m = a := Fin.ext hmeq
        simp only [hma, c', Function.update_self, hca, zero_add]
        dsimp [a]
        split_ifs <;> omega
      · have hma : m ≠ a := fun h => hmeq (by simpa [a] using congr_arg Fin.val h)
        have hmk1 : ¬ m.val < k + 1 := by omega
        simp [hmk, hmk1, c', hma]

/-- **Lower Bound Witness**: `quadSuperlinearOp d` is 1D open frustration-free at
    `L = d * (d + 1) / 2` for EVERY `d : ℕ`. -/
theorem isFF1DOpenQ_quadSuperlinear (d : ℕ) :
    IsFF1DOpenQ (quadSuperlinearOp d) (d * (d + 1) / 2) := by
  let L := d * (d + 1) / 2
  refine ⟨varBState d L, ?_, varBState_satisfies_bonds d L⟩
  let w : List (Fin d) := varBMaxWordAux d d le_rfl
  have hwlen : w.length = L := length_varBMaxWordAux d d le_rfl
  let s₀ : Fin L → Fin d := fun i => w[i.val]'(by omega)
  have hofFn : List.ofFn s₀ = w := by
    apply List.ext_getElem
    · simp [hwlen]
    · intro k hk1 hk2; simp [s₀]
  have heval : varBEval w = some (fun m : Fin d => m.val + 1) := by
    unfold varBEval
    have h := varBEvalFrom_varBMaxWordAux d le_rfl (fun _ => 0) (fun _ _ => rfl)
    simpa [w, Fin.isLt] using h
  intro h0
  have hval := congr_fun h0 s₀
  simp only [varBState, Pi.zero_apply, hofFn, heval, Option.isSome_some, ↓reduceIte] at hval
  exact one_ne_zero hval

/-! ### Part 3: Associativity Cascade, Base-`d` Ascent Induction, and Frustration at `d(d+1)/2 + 1` -/

/-- Auxiliary: if `ψ` is a 1D open ground state of `quadSuperlinearOp d` at length `L`, then
    for any bond `(i, i+1)` where `s i = a`, `s (i+1) = b` with `a < b`, replacing `(a, b)` by
    `(a+1, a+1)` leaves `ψ` unchanged. -/
lemma groundState_quadSuperlinear_rewrite_adj {d L : ℕ} {ψ : QState d (Fin L)}
    (hψ : ∀ (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ (quadSuperlinearOp d) i ⟨i.val + 1, hi⟩ ψ = 0)
    (s : Fin L → Fin d) (i : Fin L) (hi : i.val + 1 < L)
    (a b : Fin d) (hab : a.val < b.val) :
    let c : Fin d := ⟨a.val + 1, lt_of_le_of_lt hab b.isLt⟩
    ψ (setTwoQ s i ⟨i.val + 1, hi⟩ a b) = ψ (setTwoQ s i ⟨i.val + 1, hi⟩ c c) := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  have hker := ((applyTwoSiteQ_eq_zero_iff (quadSuperlinearOp d) hne ψ).mp (hψ i hi)) s
  rw [mem_opKerQ_quadSuperlinearOp_iff] at hker
  exact hker.2 a b hab

/-- Auxiliary: if `s` has `0` at positions `i` and `i+1`, then `ψ s = 0`. -/
lemma groundState_quadSuperlinear_zero_zero {d L : ℕ} {ψ : QState d (Fin L)}
    (hψ : ∀ (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ (quadSuperlinearOp d) i ⟨i.val + 1, hi⟩ ψ = 0)
    (s : Fin L → Fin d) (i : Fin L) (hi : i.val + 1 < L)
    (h1 : (s i).val = 0) (h2 : (s ⟨i.val + 1, hi⟩).val = 0) :
    ψ s = 0 := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  have hker := ((applyTwoSiteQ_eq_zero_iff (quadSuperlinearOp d) hne ψ).mp (hψ i hi)) s
  rw [mem_opKerQ_quadSuperlinearOp_iff] at hker
  have heq : s i = s ⟨i.val + 1, hi⟩ := Fin.ext (by omega)
  have h0 := hker.1 (s i) h1
  simp only [sliceQ] at h0
  have hset : setTwoQ s i ⟨i.val + 1, hi⟩ (s i) (s i) = s := by
    conv_lhs => arg 5; rw [heq]
    exact setTwoQ_self s i ⟨i.val + 1, hi⟩
  rw [hset] at h0
  exact h0

/-- **Power-Annihilation Cascade (`x_k^{k+2} = 0`)**:
    In any 1D open ground state `ψ` of `quadSuperlinearOp d`, any configuration containing
    `k + 2` consecutive copies of `k` has amplitude `0`. -/
lemma groundState_quadSuperlinear_pow_zero {d L : ℕ} {ψ : QState d (Fin L)}
    (hψ : ∀ (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ (quadSuperlinearOp d) i ⟨i.val + 1, hi⟩ ψ = 0) :
    ∀ (k : ℕ) (hk : k < d) (p : ℕ) (hp : p + (k + 2) ≤ L) (s : Fin L → Fin d),
      (∀ t : ℕ, (ht : t < k + 2) → s ⟨p + t, by omega⟩ = ⟨k, hk⟩) →
      ψ s = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk p hp s hs
    have hi : p + 1 < L := by omega
    have h0 := hs 0 (by omega)
    have h1 := hs 1 (by omega)
    exact groundState_quadSuperlinear_zero_zero hψ s ⟨p, by omega⟩ hi
      (by simpa using congr_arg Fin.val h0) (by simpa using congr_arg Fin.val h1)
  | succ m ih =>
    intro hm p hp s hs
    -- Define `s_r` replacing the first `r` copies of `m+1` at `[p, p+r)` by `m`.
    let a : Fin d := ⟨m, by omega⟩
    let b : Fin d := ⟨m + 1, hm⟩
    let sr (r : ℕ) : Fin L → Fin d :=
      fun idx => if p ≤ idx.val ∧ idx.val < p + r then a else s idx
    have hsr_eq : ∀ r : ℕ, r ≤ m + 2 → ψ (sr r) = ψ s := by
      intro r
      induction r with
      | zero =>
        intro _
        congr 1; ext idx; simp only [sr, add_zero]
        split_ifs with h
        · omega
        · rfl
      | succ r ihr =>
        intro hr
        have hprev := ihr (by omega)
        rw [← hprev]
        let i : Fin L := ⟨p + r, by omega⟩
        have hi : i.val + 1 < L := by dsimp [i]; omega
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
        have hab : a.val < b.val := by dsimp [a, b]; omega
        have hrew := groundState_quadSuperlinear_rewrite_adj hψ (sr r) i hi a b hab
        have hleft : setTwoQ (sr r) i ⟨i.val + 1, hi⟩ a b = sr (r + 1) := by
          ext idx
          simp only [setTwoQ, sr]
          by_cases h1 : idx = i
          · subst h1; simp [i]
          · by_cases h2 : idx = ⟨i.val + 1, hi⟩
            · subst h2
              have hnot : ¬ (p ≤ i.val + 1 ∧ i.val + 1 < p + (r + 1)) := by dsimp [i]; omega
              have hval : s ⟨i.val + 1, hi⟩ = b := by
                simpa [i, Nat.add_assoc] using hs (r + 1) (by omega)
              simp [h1, hnot, hval]
            · have hne1 : idx.val ≠ p + r := fun e => h1 (Fin.ext (by simpa [i] using e))
              have hiff : (p ≤ idx.val ∧ idx.val < p + r) ↔ (p ≤ idx.val ∧ idx.val < p + (r + 1)) := by
                omega
              simp [h1, h2, hiff]
        have hright : setTwoQ (sr r) i ⟨i.val + 1, hi⟩ ⟨a.val + 1, lt_of_le_of_lt hab b.isLt⟩
            ⟨a.val + 1, lt_of_le_of_lt hab b.isLt⟩ = sr r := by
          have hc : (⟨a.val + 1, lt_of_le_of_lt hab b.isLt⟩ : Fin d) = b := Fin.ext rfl
          rw [hc]
          ext idx
          simp only [setTwoQ, sr]
          by_cases h1 : idx = i
          · subst h1
            have hnot : ¬ (p ≤ i.val ∧ i.val < p + r) := by dsimp [i]; omega
            have hval : s i = b := by simpa [i] using hs r (by omega)
            simp [hnot, hval]
          · by_cases h2 : idx = ⟨i.val + 1, hi⟩
            · subst h2
              have hnot : ¬ (p ≤ i.val + 1 ∧ i.val + 1 < p + r) := by dsimp [i]; omega
              have hval : s ⟨i.val + 1, hi⟩ = b := by
                simpa [i, Nat.add_assoc] using hs (r + 1) (by omega)
              simp [h1, hnot, hval]
            · simp [h1, h2]
        rw [← hleft, hrew, hright]
    rw [← hsr_eq (m + 2) le_rfl]
    refine ih (by omega) p (by omega) (sr (m + 2)) fun t ht => ?_
    simp [sr, a, ht]

/-- Base-`d` lexicographic weight of a configuration `s : Fin L → Fin d`. -/
def lexWeight {d L : ℕ} (s : Fin L → Fin d) : ℕ :=
  ∑ i : Fin L, (s i).val * d ^ (L - 1 - i.val)

lemma lexWeight_lt {d L : ℕ} (s : Fin L → Fin d) :
    lexWeight s < d ^ L := by
  induction L with
  | zero => simp [lexWeight]
  | succ L ih =>
    unfold lexWeight
    rw [Fin.sum_univ_succ]
    have h0 : (s 0).val < d := (s 0).isLt
    have htail : (∑ i : Fin L, (s i.succ).val * d ^ (L + 1 - 1 - i.succ.val)) =
        lexWeight (fun i : Fin L => s i.succ) := by
      unfold lexWeight
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : L + 1 - 1 - i.succ.val = L - 1 - i.val := by simp; omega
      rw [heq]
    rw [htail]
    have hlt := ih (fun i => s i.succ)
    have hpow : d ^ (L + 1) = d * d ^ L := by rw [pow_succ']
    have hsub : L + 1 - 1 - (0 : Fin (L + 1)).val = L := by simp
    rw [hsub, hpow]
    have hle : (s 0).val + 1 ≤ d := h0
    calc (s 0).val * d ^ L + lexWeight (fun i => s i.succ)
        < (s 0).val * d ^ L + d ^ L := Nat.add_lt_add_left hlt _
      _ = ((s 0).val + 1) * d ^ L := by ring
      _ ≤ d * d ^ L := Nat.mul_le_mul_right _ hle

/-- Rewriting an ascent `(s i, s (i+1)) = (a, b)` (`a < b`) to `(a+1, a+1)` strictly increases
    `lexWeight`. -/
lemma lexWeight_lt_of_ascent_rewrite {d L : ℕ} (s : Fin L → Fin d) (i : Fin L) (hi : i.val + 1 < L)
    (hab : (s i).val < (s ⟨i.val + 1, hi⟩).val) :
    let c : Fin d := ⟨(s i).val + 1, lt_of_le_of_lt hab (s ⟨i.val + 1, hi⟩).isLt⟩
    lexWeight s < lexWeight (setTwoQ s i ⟨i.val + 1, hi⟩ c c) := by
  intro c
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  let s' := setTwoQ s i i1 c c
  have hne : i ≠ i1 := by intro h; have := congr_arg Fin.val h; dsimp [i1] at this; omega
  have hmem1 : i ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ i
  have hmem2 : i1 ∈ (Finset.univ : Finset (Fin L)).erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
  have hsplit : ∀ f : Fin L → ℕ,
      ∑ k : Fin L, f k = f i + f i1 + ∑ k ∈ ((Finset.univ : Finset (Fin L)).erase i).erase i1, f k := by
    intro f
    rw [← Finset.add_sum_erase _ f hmem1, ← Finset.add_sum_erase _ f hmem2, add_assoc]
  unfold lexWeight
  rw [hsplit (fun k => (s k).val * d ^ (L - 1 - k.val)),
      hsplit (fun k => (s' k).val * d ^ (L - 1 - k.val))]
  have hrest :
      (∑ k ∈ ((Finset.univ : Finset (Fin L)).erase i).erase i1, (s k).val * d ^ (L - 1 - k.val)) =
      ∑ k ∈ ((Finset.univ : Finset (Fin L)).erase i).erase i1, (s' k).val * d ^ (L - 1 - k.val) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : k ≠ i1 := (Finset.mem_erase.mp hk).1
    have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [s', setTwoQ, hk1, hk2]
  rw [hrest]
  refine Nat.add_lt_add_right ?_ _
  have hs'i : (s' i).val = (s i).val + 1 := by simp [s', setTwoQ_first, c]
  have hs'i1 : (s' i1).val = (s i).val + 1 := by simp [s', setTwoQ_second _ hne, c]
  rw [hs'i, hs'i1]
  let e := L - 1 - i1.val
  have he : L - 1 - i.val = e + 1 := by dsimp [e, i1]; omega
  rw [he, pow_succ']
  have hb_lt : (s i1).val < d := (s i1).isLt
  have hpow_pos : 0 < d ^ e := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hb_lt)
  have hcoeff : (s i).val * d + (s i1).val < ((s i).val + 1) * d + ((s i).val + 1) := by nlinarith
  calc (s i).val * (d * d ^ e) + (s i1).val * d ^ e
      = ((s i).val * d + (s i1).val) * d ^ e := by ring
    _ < (((s i).val + 1) * d + ((s i).val + 1)) * d ^ e := Nat.mul_lt_mul_of_pos_right hcoeff hpow_pos
    _ = ((s i).val + 1) * (d * d ^ e) + ((s i).val + 1) * d ^ e := by ring

lemma sum_fin_succ_eq (d : ℕ) : ∑ k : Fin d, (k.val + 1) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hmul : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

/-- **Frustration Upper Bound**: `quadSuperlinearOp d` is frustrated at `L = d * (d + 1) / 2 + 1`
    for EVERY `d ≥ 1`. -/
theorem not_isFF1DOpenQ_quadSuperlinear (d : ℕ) :
    ¬ IsFF1DOpenQ (quadSuperlinearOp d) (d * (d + 1) / 2 + 1) := by
  classical
  let L := d * (d + 1) / 2 + 1
  rintro ⟨ψ, hψ_ne, hψ⟩
  -- Prove `∀ s, ψ s = 0` by strong induction on `M = d ^ L - lexWeight s`.
  have hall : ∀ (M : ℕ) (s : Fin L → Fin d), d ^ L - lexWeight s ≤ M → ψ s = 0 := by
    intro M
    induction M with
    | zero =>
      intro s hM
      have hlt := lexWeight_lt s
      omega
    | succ M ih =>
      intro s hM
      by_cases hasc : ∃ (i : Fin L) (hi : i.val + 1 < L), (s i).val < (s ⟨i.val + 1, hi⟩).val
      · -- Case 1: `s` has an ascent `(i, i+1)`. Rewrite `(a, b) ↦ (a+1, a+1)` and apply IH!
        rcases hasc with ⟨i, hi, hab⟩
        let c : Fin d := ⟨(s i).val + 1, lt_of_le_of_lt hab (s ⟨i.val + 1, hi⟩).isLt⟩
        let s' := setTwoQ s i ⟨i.val + 1, hi⟩ c c
        have hrew := groundState_quadSuperlinear_rewrite_adj hψ s i hi (s i) (s ⟨i.val + 1, hi⟩) hab
        rw [setTwoQ_self] at hrew
        rw [hrew]
        have hinc : lexWeight s < lexWeight s' := lexWeight_lt_of_ascent_rewrite s i hi hab
        have hlt' : lexWeight s' < d ^ L := lexWeight_lt s'
        exact ih s' (by omega)
      · -- Case 2: `s` has no ascents, so `s` is weakly decreasing.
        push Not at hasc
        have hanti : ∀ (i j : Fin L), i.val ≤ j.val → (s j).val ≤ (s i).val := by
          intro i j hij
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij
          induction t generalizing j with
          | zero =>
            have heq : j = i := Fin.ext (by omega)
            rw [heq]
          | succ t iht =>
            let j' : Fin L := ⟨i.val + t, by omega⟩
            have hstep := hasc j' (by dsimp [j']; omega)
            have hj_eq : (⟨j'.val + 1, by dsimp [j']; omega⟩ : Fin L) = j := Fin.ext (by dsimp [j']; omega)
            rw [hj_eq] at hstep
            exact le_trans hstep (iht j' (by dsimp [j']; omega) rfl)
        -- Sum of fiber cardinalities equals `L > d * (d + 1) / 2 = ∑_k (k + 1)`.
        let fiber (k : Fin d) : Finset (Fin L) := Finset.univ.filter fun i => s i = k
        have hsum_card : ∑ k : Fin d, (fiber k).card = L := by
          have h := Finset.card_eq_sum_card_fiberwise (f := s) (s := (Finset.univ : Finset (Fin L)))
            (t := (Finset.univ : Finset (Fin d))) (fun _ _ => Finset.mem_univ _)
          simpa [fiber] using h.symm
        have hlt_sum : ∑ k : Fin d, (k.val + 1) < ∑ k : Fin d, (fiber k).card := by
          rw [sum_fin_succ_eq, hsum_card]
          dsimp [L]; omega
        obtain ⟨k, _, hk_gt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
        -- Since `(fiber k).card ≥ k.val + 2 > 0`, let `p` be the minimum index in `fiber k`.
        have hne_fib : (fiber k).Nonempty := Finset.card_pos.mp (by omega)
        let i_min : Fin L := (fiber k).min' hne_fib
        let i_max : Fin L := (fiber k).max' hne_fib
        have hmin_mem : i_min ∈ fiber k := Finset.min'_mem _ hne_fib
        have hmax_mem : i_max ∈ fiber k := Finset.max'_mem _ hne_fib
        have hs_min : s i_min = k := (Finset.mem_filter.mp hmin_mem).2
        have hs_max : s i_max = k := (Finset.mem_filter.mp hmax_mem).2
        -- Every element of `fiber k` lies in `[i_min.val, i_max.val]`, so `i_min.val + (k.val + 2) ≤ i_max.val + 1 ≤ L`.
        have hsub_icc : (fiber k).image Fin.val ⊆ Finset.Icc i_min.val i_max.val := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_Icc]
          exact ⟨Finset.min'_le _ j hj, Finset.le_max' _ j hj⟩
        have hcard_le : (fiber k).card ≤ i_max.val + 1 - i_min.val := by
          have h1 : ((fiber k).image Fin.val).card = (fiber k).card :=
            Finset.card_image_of_injective _ Fin.val_injective
          have h2 : ((fiber k).image Fin.val).card ≤ (Finset.Icc i_min.val i_max.val).card :=
            Finset.card_le_card hsub_icc
          rw [h1, Nat.card_Icc] at h2
          exact h2
        have hp_le : i_min.val + (k.val + 2) ≤ L := by
          have := i_max.isLt
          have hle_minmax : i_min.val ≤ i_max.val := Finset.min'_le _ i_max hmax_mem
          omega
        -- By weak monotonicity, every index in `[i_min.val, i_min.val + k.val + 1]` has `s = k`!
        refine groundState_quadSuperlinear_pow_zero hψ k.val k.isLt i_min.val hp_le s fun t ht => ?_
        let idx : Fin L := ⟨i_min.val + t, by omega⟩
        have hle1 : i_min.val ≤ idx.val := by dsimp [idx]; omega
        have hle2 : idx.val ≤ i_max.val := by
          have hle_minmax : i_min.val ≤ i_max.val := Finset.min'_le _ i_max hmax_mem
          dsimp [idx]; omega
        have hval1 : (s idx).val ≤ (s i_min).val := hanti i_min idx hle1
        have hval2 : (s i_max).val ≤ (s idx).val := hanti idx i_max hle2
        rw [hs_min] at hval1
        rw [hs_max] at hval2
        exact Fin.ext (le_antisymm hval1 hval2)
  exact hψ_ne (funext fun s => hall (d ^ L) s (Nat.sub_le _ _))

/-! ### Part 4: Flagship Superlinear `Ω(d²)` Theorems (1D Open & 2D Open, All `d ≥ 1`) -/

/-- **Explicit `Ω(d²)` 1D Open Quantum Lower Bound (All `d ≥ 1`)**:
    For every local Hilbert space dimension `d ≥ 1`, there exists a positive-semidefinite
    nearest-neighbour two-qudit interaction `h : TwoQuditOp d` that is 1D open frustration-free
    at length `L = d * (d + 1) / 2` and frustrated at `L = d * (d + 1) / 2 + 1`. -/
theorem qudit_1d_open_quadratic_lower {d : ℕ} (_hd : 1 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      IsFF1DOpenQ h (d * (d + 1) / 2) ∧ ¬ IsFF1DOpenQ h (d * (d + 1) / 2 + 1) :=
  ⟨quadSuperlinearOp d, posSemidef_quadSuperlinearOp d,
    isFF1DOpenQ_quadSuperlinear d, not_isFF1DOpenQ_quadSuperlinear d⟩

/-- **Explicit `Ω(d²)` 2D Open Quantum Lower Bound (All `d ≥ 1`)**:
    For every local Hilbert space dimension `d ≥ 1`, there exist positive-semidefinite
    horizontal and vertical two-qudit interactions `(hH, hV)` on the square lattice that are
    2D open frustration-free on the `(d(d+1)/2) × (d(d+1)/2)` grid and frustrated on the
    `(d(d+1)/2 + 1) × (d(d+1)/2 + 1)` grid. -/
theorem qudit_2d_open_quadratic_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      IsFF2DOpenQ hH hV (d * (d + 1) / 2) ∧ ¬ IsFF2DOpenQ hH hV (d * (d + 1) / 2 + 1) := by
  have hLpos : 1 ≤ d * (d + 1) / 2 := by
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
  refine ⟨quadSuperlinearOp d, 0, posSemidef_quadSuperlinearOp d, Matrix.PosSemidef.zero, ?_, ?_⟩
  · rw [isFF2DOpenQ_zeroV_iff _ hLpos]
    exact isFF1DOpenQ_quadSuperlinear d
  · rw [isFF2DOpenQ_zeroV_iff _ (by omega)]
    exact not_isFF1DOpenQ_quadSuperlinear d

end PU2
