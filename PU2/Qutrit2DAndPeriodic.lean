module

public import PU2.QutritRankUpper
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section


/-!
# PU2.Qutrit2DAndPeriodic: Complex Cyclotomic Qutrit Rank-4 Periodic Bounds (`≥ 7`) & Arbitrary-`d` Superlinear `Ω(d log d)` Periodic Lower Bounds

Establishes new formally verified 1D and 2D periodic frustration-freeness cutoff lower bounds and
exact cyclotomic holonomy characterizations over `ℂ` (zero `sorry`, zero `native_decide`, standard
axioms only):

1. **Qutrit (`d = 3`) Rank-4 Cyclotomic Family `hQutritRank4Cyc (q : ℂ)`** (`dim K = 5`):
   Defined by 4 explicit PSD rank-1 projectors (`9` nonzero entries):
   `r0 = 2|00⟩ + q̄|02⟩ + |20⟩`, `r1 = |00⟩ + |11⟩ + |20⟩`, `r2 = |12⟩ - |21⟩`, `r3 = |22⟩`.
   - Exact rank `4` and PSD for all `q : ℂ` (`hQutritRank4Cyc_posSemidef`,
     `finrank_rowSpaceQ_hQutritRank4Cyc`).
   - 1D open FF for EVERY `L ≥ 0` (`isFF1DOpenQ_hQutritRank4Cyc_all`), 1D periodic FF for EVERY
     even `L ≥ 2` (`isFF1DPeriodicQ_hQutritRank4Cyc_even`) and `L = 3`
     (`isFF1DPeriodicQ_hQutritRank4Cyc_3`).
   - **Exact Universal Odd-Ring Cyclotomic Holonomy Theorem**
     (`isFF1DPeriodicQ_hQutritRank4Cyc_odd_iff`): for every `q ≠ 0, 1, -1` and every odd `L ≥ 5`,
     `IsFF1DPeriodicQ (hQutritRank4Cyc q) L ↔ q ^ L = 1`.
     Proved constructively in both directions: a closed-form `3L`-term ring ground state when
     `q ^ L = 1`, and an exact confluent 8-rule deglex reduction plus ring-holonomy argument
     `ψ(w20 j) = q ^ L * ψ(w20 j)` when `q ^ L ≠ 1`.

2. **New Qutrit Rank-4 1D & 2D Periodic Lower Bound `≥ 7` & Quantum Non-Divisibility**:
   Instantiating `q = exp(2πi / 5)` yields the first genuinely complex (`ℂ \ ℚ`) cutoff witness in
   PU2, upgrading the qutrit rank-4 periodic cutoff from `≥ 5` to **`≥ 7`** (strictly separating
   rank 4 from rank 5, with full open-vs-periodic separation):
   - `qutrit_rank_four_1d_periodic_lower_7`, `qutrit_rank_four_2d_periodic_lower_7`.
   - `qutrit_rank_four_periodic_non_divisibility`: `IsFF1DPeriodicQ h 3 ∧ ¬ IsFF1DPeriodicQ h 9`,
     strictly violating the classical diagonal divisibility law (`ClassicalPeriodic.lean`).
   - `qutrit_rank_four_periodic_exact_odd_prime`: realizes every odd prime `p ≥ 5` as an exact
     cyclotomic resonance period at qutrit rank 4.

3. **Arbitrary-`d` Superlinear `Ω(d log d)` 1D & 2D Periodic Lower Bounds (Including Genuinely 2D `hV ≠ 0`)**:
   Block-diagonal direct sums of `k = d / 3` copies of `hQutritRank4Cyc (exp(2πi / p_j))` over the
   first `k` odd primes prove for EVERY `d ≥ 6` that
   `L_min^{1D,per}(d), L_min^{2D,per}(d) ≥ Nat.nth Nat.Prime (d / 3 + 1) = Ω(d log d)`
   (`qudit_1d_periodic_prime_lower`, `qudit_2d_periodic_prime_lower`), strictly surpassing the
   classical diagonal `O(√(d log d))` periodic scaling — with concrete genuinely-2D (`hH ≠ 0, hV ≠ 0`)
   torus witnesses and explicit milestones `d = 12 ≥ 13` and `d = 15 ≥ 17`.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Cyclotomic Roots of Unity `zetaC k = exp(2πi / k)` -/

/-- Primitive `k`-th root of unity `exp(2πi / k)` in `ℂ`. -/
noncomputable def zetaC (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))

lemma zetaC_ne_zero (k : ℕ) : zetaC k ≠ 0 :=
  Complex.exp_ne_zero _

/-- For `k ≥ 1`, `(zetaC k) ^ L = 1 ↔ k ∣ L`. -/
lemma zetaC_pow_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    (zetaC k) ^ L = 1 ↔ k ∣ L := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [zetaC, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hmul : (L : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) =
        ((L : ℂ) / (k : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hmul] at hn
    have hdiv : (L : ℂ) / (k : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hn
    have heqC : (L : ℂ) = (n : ℂ) * (k : ℂ) := (div_eq_iff hkC).mp hdiv
    have heqZ : (L : ℤ) = n * (k : ℤ) := by
      exact_mod_cast heqC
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

lemma zetaC_ne_one {k : ℕ} (hk : 2 ≤ k) : zetaC k ≠ 1 := by
  intro h
  have h1 : (zetaC k) ^ 1 = 1 := by simpa using h
  have hdvd : k ∣ 1 := (zetaC_pow_eq_one_iff (by omega) 1).mp h1
  have := Nat.le_of_dvd (by decide) hdvd
  omega

lemma zetaC_ne_neg_one {k : ℕ} (hk : 3 ≤ k) : zetaC k ≠ -1 := by
  intro h
  have h2 : (zetaC k) ^ 2 = 1 := by rw [h]; norm_num
  have hdvd : k ∣ 2 := (zetaC_pow_eq_one_iff (by omega) 2).mp h2
  have := Nat.le_of_dvd (by decide) hdvd
  omega


/-! ### Part 2: Qutrit Rank-4 Cyclotomic Family `hQutritRank4Cyc q` -/

/-- Four explicit relation vectors defining the rank-4 cyclotomic interaction `hQutritRank4Cyc q`:
    - `r0 = 2|00⟩ + q̄|02⟩ + |20⟩` (`⟨r0, v⟩ = 2v(0,0) + q v(0,2) + v(2,0)`)
    - `r1 = |00⟩ + |11⟩ + |20⟩`
    - `r2 = |12⟩ - |21⟩`
    - `r3 = |22⟩`. -/
def rQutritRank4Cyc (q : ℂ) : Fin 4 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 2 else if p = (0, 2) then star q else if p = (2, 0) then 1 else 0
  | 1 => fun p => if p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 0) then 1 else 0
  | 2 => fun p => if p = (1, 2) then 1 else if p = (2, 1) then -1 else 0
  | 3 => fun p => if p = (2, 2) then 1 else 0

/-- Explicit rank-4 PSD two-qutrit cyclotomic interaction `hQutritRank4Cyc q`. -/
def hQutritRank4Cyc (q : ℂ) : TwoQuditOp 3 := sumRankOneOpQ (rQutritRank4Cyc q)

lemma hQutritRank4Cyc_posSemidef (q : ℂ) : (hQutritRank4Cyc q).PosSemidef :=
  posSemidef_sumRankOneOpQ (rQutritRank4Cyc q)

lemma mem_opKerQ_hQutritRank4Cyc_iff (q : ℂ) (v : TwoQudit 3) :
    v ∈ opKerQ (hQutritRank4Cyc q) ↔
      2 * v (0, 0) + q * v (0, 2) + v (2, 0) = 0 ∧
      v (0, 0) + v (1, 1) + v (2, 0) = 0 ∧
      v (1, 2) - v (2, 1) = 0 ∧
      v (2, 2) = 0 := by
  rw [hQutritRank4Cyc, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQutritRank4Cyc q 0) ⬝ᵥ v = 2 * v (0, 0) + q * v (0, 2) + v (2, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank4Cyc]
  have h1 : star (rQutritRank4Cyc q 1) ⬝ᵥ v = v (0, 0) + v (1, 1) + v (2, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank4Cyc]
  have h2 : star (rQutritRank4Cyc q 2) ⬝ᵥ v = v (1, 2) - v (2, 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank4Cyc]; ring
  have h3 : star (rQutritRank4Cyc q 3) ⬝ᵥ v = v (2, 2) := by
    simp [dotProduct, rQutritRank4Cyc]
  constructor
  · intro hall
    exact ⟨by simpa [h0] using hall 0, by simpa [h1] using hall 1,
      by simpa [h2] using hall 2, by simpa [h3] using hall 3⟩
  · rintro ⟨e0, e1, e2, e3⟩ k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · rw [h0, e0]
    · rw [h1, e1]
    · rw [h2, e2]
    · rw [h3, e3]

/-- Exact rank of `hQutritRank4Cyc q` is `4` (`dim K = 5`) for EVERY `q : ℂ`. -/
lemma finrank_rowSpaceQ_hQutritRank4Cyc (q : ℂ) :
    Module.finrank ℂ (rowSpaceQ (hQutritRank4Cyc q)) = 4 := by
  let e : opKerQ (hQutritRank4Cyc q) ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun v => ![v.val (0, 1), v.val (1, 0), v.val (0, 2), v.val (1, 2), v.val (2, 0)]
      invFun := fun c =>
        ⟨fun p =>
          if p = (0, 1) then c 0
          else if p = (1, 0) then c 1
          else if p = (0, 2) then c 2
          else if p = (1, 2) ∨ p = (2, 1) then c 3
          else if p = (2, 0) then c 4
          else if p = (0, 0) then -(q * c 2 + c 4) / 2
          else if p = (1, 1) then (q * c 2 - c 4) / 2
          else 0,
         (mem_opKerQ_hQutritRank4Cyc_iff q _).mpr (by
           refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring)⟩
      left_inv := fun v => by
        obtain ⟨e0, e1, e2, e3⟩ := (mem_opKerQ_hQutritRank4Cyc_iff q v.val).mp v.2
        apply Subtype.ext; ext ⟨a, b⟩
        have h21 : v.val (2, 1) = v.val (1, 2) := (sub_eq_zero.mp e2).symm
        have h00 : v.val (0, 0) = -(q * v.val (0, 2) + v.val (2, 0)) / 2 := by
          linear_combination e0 / 2
        have h11 : v.val (1, 1) = (q * v.val (0, 2) - v.val (2, 0)) / 2 := by
          linear_combination e1 - e0 / 2
        fin_cases a <;> fin_cases b <;> simp [e3, h21, h00, h11]
      right_inv := fun c => by ext i; fin_cases i <;> simp
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hker : Module.finrank ℂ (opKerQ (hQutritRank4Cyc q)) = 5 := by
    rw [e.finrank_eq]; simp
  have h1 := finrank_opKerQ_add_rowSpaceQ (hQutritRank4Cyc q)
  omega

/-- Alternating product state `|0101…⟩` proves `hQutritRank4Cyc q` is 1D open FF for EVERY `L ≥ 0`. -/
theorem isFF1DOpenQ_hQutritRank4Cyc_all (q : ℂ) (L : ℕ) :
    IsFF1DOpenQ (hQutritRank4Cyc q) L := by
  let w : Fin L → Fin 3 := fun i => if i.val % 2 = 0 then 0 else 1
  let ψ : QState 3 (Fin L) := fun s => if s = w then 1 else 0
  refine ⟨ψ, fun h0 => by simpa [ψ] using congr_fun h0 w, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) hne]
  intro t
  rw [mem_opKerQ_hQutritRank4Cyc_iff]
  have hpair : ∀ a b : Fin 3, (a, b) ≠ (w i, w ⟨i.val + 1, hi⟩) →
      sliceQ ψ i ⟨i.val + 1, hi⟩ t (a, b) = 0 := by
    intro a b hab
    simp only [sliceQ, ψ, ite_eq_right_iff]
    intro heq; exfalso; apply hab
    have ha : a = w i := by have := congr_fun heq i; simpa [setTwoQ_first] using this
    have hb : b = w ⟨i.val + 1, hi⟩ := by
      have := congr_fun heq ⟨i.val + 1, hi⟩; simpa [setTwoQ_second _ hne] using this
    exact Prod.ext ha hb
  have hmod : (w i, w ⟨i.val + 1, hi⟩) = (0, 1) ∨ (w i, w ⟨i.val + 1, hi⟩) = (1, 0) := by
    have hm : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hm with h | h
    · left; exact Prod.ext (by simp [w, h]) (by simp [w]; omega)
    · right; exact Prod.ext (by simp [w, h]) (by simp [w]; omega)
  rcases hmod with h | h <;>
    refine ⟨by rw [hpair 0 0 (by rw [h]; decide), hpair 0 2 (by rw [h]; decide),
                   hpair 2 0 (by rw [h]; decide)]; ring,
            by rw [hpair 0 0 (by rw [h]; decide), hpair 1 1 (by rw [h]; decide),
                   hpair 2 0 (by rw [h]; decide)]; ring,
            by rw [hpair 1 2 (by rw [h]; decide), hpair 2 1 (by rw [h]; decide)]; ring,
            by rw [hpair 2 2 (by rw [h]; decide)]⟩

/-- Alternating product state `|0101…⟩` proves `hQutritRank4Cyc q` is 1D periodic FF for EVERY even `L ≥ 2`. -/
theorem isFF1DPeriodicQ_hQutritRank4Cyc_even (q : ℂ) {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF1DPeriodicQ (hQutritRank4Cyc q) L := by
  let w : Fin L → Fin 3 := fun i => if i.val % 2 = 0 then 0 else 1
  let ψ : QState 3 (Fin L) := fun s => if s = w then 1 else 0
  refine ⟨ψ, fun h0 => by simpa [ψ] using congr_fun h0 w, fun i => ?_⟩
  let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne : i ≠ i' := by
    intro e; have hv := congr_arg Fin.val e; dsimp [i'] at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  rw [applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) hne]
  intro t
  rw [mem_opKerQ_hQutritRank4Cyc_iff]
  have hpair : ∀ a b : Fin 3, (a, b) ≠ (w i, w i') → sliceQ ψ i i' t (a, b) = 0 := by
    intro a b hab
    simp only [sliceQ, ψ, ite_eq_right_iff]
    intro heq; exfalso; apply hab
    have ha : a = w i := by have := congr_fun heq i; simpa [setTwoQ_first] using this
    have hb : b = w i' := by have := congr_fun heq i'; simpa [setTwoQ_second _ hne] using this
    exact Prod.ext ha hb
  have hstep : ((i.val + 1) % L) % 2 = (i.val + 1) % 2 := by
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self, heven]
  have hmod : (w i, w i') = (0, 1) ∨ (w i, w i') = (1, 0) := by
    have hm : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hm with h | h
    · left; exact Prod.ext (by simp [w, h]) (by simp [w, i', hstep]; omega)
    · right; exact Prod.ext (by simp [w, h]) (by simp [w, i', hstep]; omega)
  rcases hmod with h | h <;>
    refine ⟨by rw [hpair 0 0 (by rw [h]; decide), hpair 0 2 (by rw [h]; decide),
                   hpair 2 0 (by rw [h]; decide)]; ring,
            by rw [hpair 0 0 (by rw [h]; decide), hpair 1 1 (by rw [h]; decide),
                   hpair 2 0 (by rw [h]; decide)]; ring,
            by rw [hpair 1 2 (by rw [h]; decide), hpair 2 1 (by rw [h]; decide)]; ring,
            by rw [hpair 2 2 (by rw [h]; decide)]⟩

/-- Explicit 10-term cyclically symmetric ring state certifying 1D periodic FF of
    `hQutritRank4Cyc q` at `L = 3` for EVERY `q : ℂ`. -/
private def r4CycRing3 (q : ℂ) : QState 3 (Fin 3) := fun s =>
  match s 0, s 1, s 2 with
  | 0, 0, 1 => -(q + 1)
  | 0, 1, 0 => -(q + 1)
  | 1, 0, 0 => -(q + 1)
  | 1, 1, 1 => q - 1
  | 0, 1, 2 => 2
  | 1, 2, 0 => 2
  | 2, 0, 1 => 2
  | 0, 2, 1 => 2
  | 2, 1, 0 => 2
  | 1, 0, 2 => 2
  | _, _, _ => 0

theorem isFF1DPeriodicQ_hQutritRank4Cyc_3 (q : ℂ) :
    IsFF1DPeriodicQ (hQutritRank4Cyc q) 3 := by
  refine ⟨r4CycRing3 q, ?_, fun i => ?_⟩
  · intro h0
    have h1 := congr_fun h0 ![0, 1, 2]
    simp [r4CycRing3] at h1
  · have hc : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
    rcases hc i with rfl | rfl | rfl
    · change applyTwoSiteQ (hQutritRank4Cyc q) 0 1 (r4CycRing3 q) = 0
      rw [applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) (by decide : (0 : Fin 3) ≠ 1)]
      intro t; rw [mem_opKerQ_hQutritRank4Cyc_iff]
      rcases hc (t 2) with h | h | h <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sliceQ, r4CycRing3, setTwoQ, h] <;> ring)
    · change applyTwoSiteQ (hQutritRank4Cyc q) 1 2 (r4CycRing3 q) = 0
      rw [applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) (by decide : (1 : Fin 3) ≠ 2)]
      intro t; rw [mem_opKerQ_hQutritRank4Cyc_iff]
      rcases hc (t 0) with h | h | h <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sliceQ, r4CycRing3, setTwoQ, h] <;> ring)
    · change applyTwoSiteQ (hQutritRank4Cyc q) 2 0 (r4CycRing3 q) = 0
      rw [applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) (by decide : (2 : Fin 3) ≠ 0)]
      intro t; rw [mem_opKerQ_hQutritRank4Cyc_iff]
      rcases hc (t 1) with h | h | h <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sliceQ, r4CycRing3, setTwoQ, h] <;> ring)


/-! #### Ring Indexing, Patching & Exact Odd-Ring Cyclotomic Holonomy (`L ≥ 5`, `L` odd) -/

private def rStep {L : ℕ} (hL : 0 < L) (i : Fin L) (k : ℕ) : Fin L :=
  ⟨(i.val + k) % L, Nat.mod_lt _ hL⟩

private lemma rStep_zero {L : ℕ} (hL : 0 < L) (i : Fin L) : rStep hL i 0 = i := by
  ext; simp [rStep, Nat.mod_eq_of_lt i.isLt]

private lemma rStep_add {L : ℕ} (hL : 0 < L) (i : Fin L) (a b : ℕ) :
    rStep hL (rStep hL i a) b = rStep hL i (a + b) := by
  ext; simp only [rStep, Nat.mod_add_mod, add_assoc]

private lemma rStep_L {L : ℕ} (hL : 0 < L) (i : Fin L) : rStep hL i L = i := by
  ext; simp [rStep, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma rStep_ne_of_lt {L : ℕ} (hL : 0 < L) (i : Fin L) {a b : ℕ} (hab : a < b) (hb : b < L) :
    rStep hL i a ≠ rStep hL i b := by
  intro heq
  have hv := congr_arg Fin.val heq
  dsimp [rStep] at hv
  have h1 : (i.val + a) % L = (i.val + b) % L := hv
  have hdiff : ((i.val + b) % L + L - (i.val + a) % L) % L = 0 := by
    rw [h1]; simp
  have ha_lt : a < L := lt_trans hab hb
  -- Direct case split on wrap-around
  by_cases hia : i.val + a < L
  · by_cases hib : i.val + b < L
    · rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_of_lt hib] at h1; omega
    · have hib2 : i.val + b - L < L := by have := i.isLt; omega
      have hmodb : (i.val + b) % L = i.val + b - L := by
        rw [← Nat.mod_eq_of_lt hib2, ← Nat.add_mod_right (i.val + b - L) L]
        congr 1; omega
      rw [Nat.mod_eq_of_lt hia, hmodb] at h1; omega
  · have hia2 : i.val + a - L < L := by have := i.isLt; omega
    have hib2 : i.val + b - L < L := by have := i.isLt; omega
    have hmoda : (i.val + a) % L = i.val + a - L := by
      rw [← Nat.mod_eq_of_lt hia2, ← Nat.add_mod_right (i.val + a - L) L]; congr 1; omega
    have hmodb : (i.val + b) % L = i.val + b - L := by
      rw [← Nat.mod_eq_of_lt hib2, ← Nat.add_mod_right (i.val + b - L) L]; congr 1; omega
    rw [hmoda, hmodb] at h1; omega

private lemma rStep_ne_self_of_lt {L : ℕ} (hL : 0 < L) (i : Fin L) {k : ℕ}
    (hk0 : 0 < k) (hkL : k < L) : i ≠ rStep hL i k :=
  fun h => rStep_ne_of_lt hL i hk0 hkL ((rStep_zero hL i).trans h)

private def rDist {L : ℕ} (j x : Fin L) : ℕ :=
  (x.val + L - j.val) % L

private lemma rDist_lt {L : ℕ} (hL : 0 < L) (j x : Fin L) : rDist j x < L :=
  Nat.mod_lt _ hL

private lemma rDist_self {L : ℕ} (j : Fin L) : rDist j j = 0 := by
  have hj := j.isLt
  simp [rDist, show j.val + L - j.val = L by omega]

private lemma rDist_rStep {L : ℕ} (hL : 0 < L) (j : Fin L) (k : ℕ) :
    rDist j (rStep hL j k) = k % L := by
  dsimp [rDist, rStep]
  have hj := j.isLt
  have h1 : ((j.val + k) % L + L - j.val) % L = ((j.val + k) % L + (L - j.val)) % L := by
    congr 1; omega
  rw [h1, Nat.mod_add_mod]
  have h2 : j.val + k + (L - j.val) = k + L := by omega
  rw [h2, Nat.add_mod_right]

private lemma eq_rStep_rDist {L : ℕ} (hL : 0 < L) (j x : Fin L) :
    rStep hL j (rDist j x) = x := by
  ext
  dsimp [rStep, rDist]
  have hj := j.isLt; have hx := x.isLt
  rw [Nat.add_mod_mod]
  have h1 : j.val + (x.val + L - j.val) = x.val + L := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma rDist_eq_iff {L : ℕ} (hL : 0 < L) (j x : Fin L) {k : ℕ} (hk : k < L) :
    rDist j x = k ↔ x = rStep hL j k := by
  constructor
  · intro h; rw [← eq_rStep_rDist hL j x, h]
  · rintro rfl; rw [rDist_rStep hL j k, Nat.mod_eq_of_lt hk]

/-- Canonical single-`00`-seam configuration `w00 j` on an odd ring `Fin L`:
    `(0, 0)` at `(j, j + 1)` and strictly alternating `1, 0, 1, …` around the rest of the ring. -/
private def w00 {L : ℕ} (j : Fin L) : Fin L → Fin 3 :=
  fun x => if rDist j x = 0 then 0 else if rDist j x % 2 = 1 then 0 else 1

/-- Single-`2` configuration `w20 j`: `w00 j` with site `j` set to `2`. -/
private def w20 {L : ℕ} (j : Fin L) : Fin L → Fin 3 :=
  fun x => if x = j then 2 else w00 j x

/-- Single-`2` configuration `w02 j`: `w00 j` with site `j + 1` set to `2`. -/
private def w02 {L : ℕ} (hL : 0 < L) (j : Fin L) : Fin L → Fin 3 :=
  fun x => if x = rStep hL j 1 then 2 else w00 j x

private lemma w00_rStep {L : ℕ} (hL : 0 < L) (j : Fin L) {k : ℕ} (hk : k < L) :
    w00 j (rStep hL j k) = if k = 0 then 0 else if k % 2 = 1 then 0 else 1 := by
  simp [w00, rDist_rStep hL j k, Nat.mod_eq_of_lt hk]

private lemma w00_ne_two {L : ℕ} (j x : Fin L) : w00 j x ≠ 2 := by
  simp only [w00]; split_ifs <;> decide

private lemma w20_eq_two_iff {L : ℕ} (j x : Fin L) : w20 j x = 2 ↔ x = j := by
  simp only [w20]; split_ifs with h
  · simp [h]
  · simp [h, w00_ne_two]

private lemma w02_eq_two_iff {L : ℕ} (hL : 0 < L) (j x : Fin L) :
    w02 hL j x = 2 ↔ x = rStep hL j 1 := by
  simp only [w02]; split_ifs with h
  · simp [h]
  · simp [h, w00_ne_two]

private lemma w00_adj_pair {L : ℕ} (hL5 : 5 ≤ L) (hodd : L % 2 = 1) (j i : Fin L) :
    let hL : 0 < L := by omega
    (i = j ∧ w00 j i = 0 ∧ w00 j (rStep hL i 1) = 0) ∨
    (i ≠ j ∧ ((w00 j i = 0 ∧ w00 j (rStep hL i 1) = 1) ∨
              (w00 j i = 1 ∧ w00 j (rStep hL i 1) = 0))) := by
  intro hL
  have hd_lt : rDist j i < L := rDist_lt hL j i
  have hi_eq : i = rStep hL j (rDist j i) := (eq_rStep_rDist hL j i).symm
  have hi1_eq : rStep hL i 1 = rStep hL j ((rDist j i + 1) % L) := by
    conv_lhs => rw [hi_eq]
    rw [rStep_add]
    ext; simp [rStep, Nat.add_mod_mod]
  by_cases hij : i = j
  · left
    subst hij
    refine ⟨rfl, ?_, ?_⟩
    · simp [w00, rDist_self]
    · rw [w00_rStep hL i (by omega)]; rfl
  · right
    refine ⟨hij, ?_⟩
    have hd_pos : 0 < rDist j i := by
      by_contra h0
      have hd0 : rDist j i = 0 := by omega
      exact hij (((rDist_eq_iff hL j i hL).mp hd0).trans (rStep_zero hL j))
    have hval_i : w00 j i = if rDist j i % 2 = 1 then 0 else 1 := by
      simp [w00, show rDist j i ≠ 0 by omega]
    by_cases hlast : rDist j i + 1 = L
    · have hmod0 : (rDist j i + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      have heven : rDist j i % 2 = 0 := by omega
      right
      refine ⟨by rw [hval_i]; simp [heven], ?_⟩
      rw [hi1_eq, hmod0, w00_rStep hL j hL]; rfl
    · have hlt : rDist j i + 1 < L := by omega
      have hmod : (rDist j i + 1) % L = rDist j i + 1 := Nat.mod_eq_of_lt hlt
      have hval_i1 : w00 j (rStep hL i 1) = if (rDist j i + 1) % 2 = 1 then 0 else 1 := by
        rw [hi1_eq, hmod, w00_rStep hL j hlt]; simp
      by_cases hp : rDist j i % 2 = 1
      · left; exact ⟨by rw [hval_i]; simp [hp], by rw [hval_i1]; simp [show (rDist j i + 1) % 2 ≠ 1 by omega]⟩
      · right; exact ⟨by rw [hval_i]; simp [hp], by rw [hval_i1]; simp [show (rDist j i + 1) % 2 = 1 by omega]⟩

private lemma w20_adj_pair {L : ℕ} (hL5 : 5 ≤ L) (hodd : L % 2 = 1) (j i : Fin L) :
    let hL : 0 < L := by omega
    (i = j ∧ w20 j i = 2 ∧ w20 j (rStep hL i 1) = 0) ∨
    (rStep hL i 1 = j ∧ w20 j i = 1 ∧ w20 j (rStep hL i 1) = 2) ∨
    (i ≠ j ∧ rStep hL i 1 ≠ j ∧
      ((w20 j i = 0 ∧ w20 j (rStep hL i 1) = 1) ∨
       (w20 j i = 1 ∧ w20 j (rStep hL i 1) = 0))) := by
  intro hL
  by_cases h1 : i = j
  · left; subst h1
    have hne : rStep hL i 1 ≠ i := (rStep_ne_self_of_lt hL i (by omega) (by omega)).symm
    refine ⟨rfl, by simp [w20], ?_⟩
    simp only [w20, hne, ↓reduceIte]; rw [w00_rStep hL i (by omega)]; rfl
  · by_cases h2 : rStep hL i 1 = j
    · right; left
      refine ⟨h2, ?_, by simp [w20, h2]⟩
      have hd : rDist j i = L - 1 := by
        have hstep : rStep hL j (L - 1) = i := by
          have := congr_arg (fun x => rStep hL x (L - 1)) h2.symm
          rw [rStep_add, show 1 + (L - 1) = L by omega, rStep_L] at this
          exact this
        rw [← hstep, rDist_rStep hL j (L - 1), Nat.mod_eq_of_lt (by omega)]
      simp only [w20, h1, ↓reduceIte, w00, hd]
      have hne0 : L - 1 ≠ 0 := by omega
      have hne1 : (L - 1) % 2 ≠ 1 := by omega
      simp [hne0, hne1]
    · right; right
      refine ⟨h1, h2, ?_⟩
      simp only [w20, h1, h2, ↓reduceIte]
      rcases w00_adj_pair hL5 hodd j i with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact (h1 rfl).elim
      · exact h

private lemma w02_adj_pair {L : ℕ} (hL5 : 5 ≤ L) (hodd : L % 2 = 1) (j i : Fin L) :
    let hL : 0 < L := by omega
    (i = j ∧ w02 hL j i = 0 ∧ w02 hL j (rStep hL i 1) = 2) ∨
    (i = rStep hL j 1 ∧ w02 hL j i = 2 ∧ w02 hL j (rStep hL i 1) = 1) ∨
    (i ≠ j ∧ i ≠ rStep hL j 1 ∧
      ((w02 hL j i = 0 ∧ w02 hL j (rStep hL i 1) = 1) ∨
       (w02 hL j i = 1 ∧ w02 hL j (rStep hL i 1) = 0))) := by
  intro hL
  by_cases h1 : i = j
  · left; subst h1
    have hne : i ≠ rStep hL i 1 := rStep_ne_self_of_lt hL i (by omega) (by omega)
    refine ⟨rfl, ?_, by simp [w02]⟩
    simp [w02, hne, w00, rDist_self]
  · by_cases h2 : i = rStep hL j 1
    · right; left
      have hne : rStep hL i 1 ≠ rStep hL j 1 := by
        rw [h2, rStep_add]
        exact (rStep_ne_of_lt hL j (by omega : 1 < 2) (by omega)).symm
      refine ⟨h2, by simp [w02, h2], ?_⟩
      simp only [w02, hne, ↓reduceIte]; rw [h2, rStep_add, w00_rStep hL j (by omega)]; rfl
    · right; right
      have hne2 : rStep hL i 1 ≠ rStep hL j 1 := by
        intro heq
        have := congr_arg (fun x => rStep hL x (L - 1)) heq
        rw [rStep_add, rStep_add, show 1 + (L - 1) = L by omega, rStep_L, rStep_L] at this
        exact h1 this
      refine ⟨h1, h2, ?_⟩
      simp only [w02, h2, hne2, ↓reduceIte]
      rcases w00_adj_pair hL5 hodd j i with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact (h1 rfl).elim
      · exact h

/-- Exponent function `expOf L j = ((L - j) * (L / 2 + 1)) % L` satisfying
    `expOf L (j + 2) + 1 ≡ expOf L j (mod L)` on any odd ring `Fin L`. -/
private def expOf {L : ℕ} (j : Fin L) : ℕ :=
  ((L - j.val) * (L / 2 + 1)) % L

private lemma expOf_step2 {L : ℕ} (hL5 : 5 ≤ L) (hodd : L % 2 = 1) (j : Fin L) :
    let hL : 0 < L := by omega
    expOf (rStep hL j 2) = (expOf j + L - 1) % L := by
  intro hL
  dsimp [expOf, rStep]
  set m := L / 2
  have hLm : L = 2 * m + 1 := by omega
  have hj := j.isLt
  have h1 : (expOf j + L - 1) % L = (((L - j.val) * (m + 1)) % L + (L - 1)) % L := by
    dsimp [expOf, m]; congr 1; omega
  -- Prove congruence modulo L directly via Nat.ModEq!
  have hgoal : ((L - (j.val + 2) % L) * (m + 1)) % L =
      (((L - j.val) * (m + 1)) % L + L - 1) % L := by
    have hstep : (((L - j.val) * (m + 1)) % L + L - 1) % L =
        ((L - j.val) * (m + 1) + (L - 1)) % L := by
      have hpos : 1 ≤ L := by omega
      have hrew : ((L - j.val) * (m + 1)) % L + L - 1 =
          ((L - j.val) * (m + 1)) % L + (L - 1) := by omega
      rw [hrew, Nat.mod_add_mod]
    rw [hstep]
    by_cases hlt : j.val + 2 < L
    · rw [Nat.mod_eq_of_lt hlt]
      have hEq : (L - (j.val + 2)) * (m + 1) + 2 * L = (L - j.val) * (m + 1) + (L - 1) := by
        set a := L - (j.val + 2)
        have hsub : L - j.val = a + 2 := by omega
        have hL1 : L - 1 = 2 * m := by omega
        rw [hsub, hL1]
        zify; rw [show (L : ℤ) = 2 * (m : ℤ) + 1 by exact_mod_cast hLm]; ring
      rw [← hEq, Nat.add_mul_mod_self_right]
    · have hge : L ≤ j.val + 2 := by omega
      have hsub_lt : j.val + 2 - L < L := by omega
      have hmod : (j.val + 2) % L = j.val + 2 - L := by
        rw [← Nat.mod_eq_of_lt hsub_lt, ← Nat.add_mod_right (j.val + 2 - L) L]
        congr 1; omega
      rw [hmod]
      have hEq : (L - (j.val + 2 - L)) * (m + 1) = (L - j.val) * (m + 1) + (L - 1) + (m - 1) * L := by
        have hsub1 : L - (j.val + 2 - L) = (L - j.val) + (L - 2) := by omega
        rw [hsub1]
        have h2 : (L - 2) * (m + 1) = (L - 1) + (m - 1) * L := by
          have hm1 : 1 ≤ m := by omega
          have hLmZ : (L : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hLm
          zify [show 2 ≤ L by omega, show 1 ≤ L by omega, hm1]
          rw [hLmZ]; ring
        linarith
      rw [hEq, Nat.add_mul_mod_self_right]
  exact hgoal

/-- **Backward Direction (Exact Closed-Form `3L`-Term Ground State)**:
    For EVERY odd `L ≥ 5` and EVERY `q : ℂ` with `q ^ L = 1`, `hQutritRank4Cyc q` is
    1D periodic frustration-free on the ring of length `L`. -/
theorem isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_eq_one {q : ℂ} {L : ℕ}
    (hL5 : 5 ≤ L) (hodd : L % 2 = 1) (hqL : q ^ L = 1) :
    IsFF1DPeriodicQ (hQutritRank4Cyc q) L := by
  have hL : 0 < L := by omega
  let ψ : QState 3 (Fin L) := fun s =>
    ∑ j : Fin L,
      ((if s = w00 j then -(q ^ expOf j) else 0) +
       (if s = w20 j then q ^ expOf j else 0) +
       (if s = w02 hL j then q ^ ((expOf j + L - 1) % L) else 0))
  have hq_pow_mod : ∀ a : ℕ, q ^ (a % L) = q ^ a := by
    intro a
    conv_rhs => rw [← Nat.div_add_mod a L]
    rw [pow_add, pow_mul, hqL, one_pow, one_mul]
  have hq_shift : ∀ e : ℕ, q * q ^ ((e + L - 1) % L) = q ^ e := by
    intro e
    rw [hq_pow_mod, ← pow_succ', show (e + L - 1) + 1 = e + L by omega, pow_add, hqL, mul_one]
  -- Nonzero on w00 0 (which has no `2`s and unique `00` bond at `0`)
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hval := congr_fun h0 (w00 (⟨0, hL⟩ : Fin L))
    have hsum : ψ (w00 ⟨0, hL⟩) = -(q ^ expOf (⟨0, hL⟩ : Fin L)) := by
      dsimp [ψ]
      rw [Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
      · have hne20 : w00 (⟨0, hL⟩ : Fin L) ≠ w20 ⟨0, hL⟩ := fun e => by
          have := congr_fun e ⟨0, hL⟩; simp [w20, w00, rDist_self] at this
        have hne02 : w00 (⟨0, hL⟩ : Fin L) ≠ w02 hL ⟨0, hL⟩ := fun e => by
          have := congr_fun e (rStep hL ⟨0, hL⟩ 1)
          rw [w00_rStep hL ⟨0, hL⟩ (by omega)] at this
          simp [w02] at this
        simp [hne20, hne02]
      · intro j _ hj
        have hne00 : w00 (⟨0, hL⟩ : Fin L) ≠ w00 j := fun e => by
          have hpair := w00_adj_pair hL5 hodd j ⟨0, hL⟩
          have h0 : w00 (⟨0, hL⟩ : Fin L) ⟨0, hL⟩ = 0 := by simp [w00, rDist_self]
          have h1 : w00 (⟨0, hL⟩ : Fin L) (rStep hL ⟨0, hL⟩ 1) = 0 := by
            rw [w00_rStep hL ⟨0, hL⟩ (by omega)]; decide
          rw [e] at h0 h1
          rcases hpair with ⟨hEq, _⟩ | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
          · exact hj hEq.symm
          · rw [h1] at hb; exact absurd hb (by decide)
          · rw [h0] at ha; exact absurd ha (by decide)
        have hne20 : w00 (⟨0, hL⟩ : Fin L) ≠ w20 j := fun e => by
          have := congr_fun e j; exact w00_ne_two ⟨0, hL⟩ j (by simpa [w20] using this)
        have hne02 : w00 (⟨0, hL⟩ : Fin L) ≠ w02 hL j := fun e => by
          have := congr_fun e (rStep hL j 1)
          exact w00_ne_two ⟨0, hL⟩ (rStep hL j 1) (by simpa [w02] using this)
        simp [hne00, hne20, hne02]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [hsum] at hval
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, zero_pow (by omega)] at hqL; norm_num at hqL
    exact pow_ne_zero _ hq_ne (neg_eq_zero.mp hval)
  refine ⟨ψ, hψ_ne, fun i => ?_⟩
  have hne : i ≠ rStep hL i 1 := by
    intro e; exact rStep_ne_of_lt hL i (by decide : 0 < 1) (by omega) ((rStep_zero hL i).trans e)
  change applyTwoSiteQ (hQutritRank4Cyc q) i (rStep hL i 1) ψ = 0
  rw [applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) hne]
  intro t
  rw [mem_opKerQ_hQutritRank4Cyc_iff]
  -- Helper: evaluate ψ (setTwoQ t i (rStep hL i 1) a b) for each pair (a, b) appearing in r0..r3!
  have hbg_eq_w00 : ∀ a b : Fin 3,
      setTwoQ t i (rStep hL i 1) a b = w00 i ↔
        (a = 0 ∧ b = 0 ∧ ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 i x) := by
    intro a b; constructor
    · intro heq
      have ha : a = 0 := by
        have := congr_fun heq i; simpa [setTwoQ_first, w00, rDist_self] using this
      have hb : b = 0 := by
        have := congr_fun heq (rStep hL i 1)
        rw [setTwoQ_second t hne, w00_rStep hL i (by omega)] at this
        simpa using this
      refine ⟨ha, hb, fun x hx1 hx2 => ?_⟩
      have := congr_fun heq x; simpa [setTwoQ, hx1, hx2] using this
    · rintro ⟨rfl, rfl, hall⟩
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w00, rDist_self]
      · subst h2; rw [w00_rStep hL i (by omega)]; rfl
      · exact hall x h1 h2
  have hbg_eq_w20_i : ∀ a b : Fin 3,
      setTwoQ t i (rStep hL i 1) a b = w20 i ↔
        (a = 2 ∧ b = 0 ∧ ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 i x) := by
    intro a b; constructor
    · intro heq
      have ha : a = 2 := by
        have := congr_fun heq i; simpa [setTwoQ_first, w20] using this
      have hb : b = 0 := by
        have := congr_fun heq (rStep hL i 1)
        rw [setTwoQ_second t hne] at this
        simp only [w20, hne.symm, ↓reduceIte] at this
        rw [w00_rStep hL i (by omega)] at this
        exact this
      refine ⟨ha, hb, fun x hx1 hx2 => ?_⟩
      have := congr_fun heq x; simpa [setTwoQ, w20, hx1, hx2] using this
    · rintro ⟨rfl, rfl, hall⟩
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w20]
      · subst h2; simp only [w20, hne.symm, ↓reduceIte]; rw [w00_rStep hL i (by omega)]; rfl
      · simp only [w20, h1, ↓reduceIte]; exact hall x h1 h2
  have hbg_eq_w02_i : ∀ a b : Fin 3,
      setTwoQ t i (rStep hL i 1) a b = w02 hL i ↔
        (a = 0 ∧ b = 2 ∧ ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 i x) := by
    intro a b; constructor
    · intro heq
      have ha : a = 0 := by
        have := congr_fun heq i
        rw [setTwoQ_first] at this
        simpa [w02, hne, w00, rDist_self] using this
      have hb : b = 2 := by
        have := congr_fun heq (rStep hL i 1)
        rw [setTwoQ_second t hne] at this; simpa [w02] using this
      refine ⟨ha, hb, fun x hx1 hx2 => ?_⟩
      have := congr_fun heq x; simpa [setTwoQ, w02, hx1, hx2] using this
    · rintro ⟨rfl, rfl, hall⟩
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w02, hne, w00, rDist_self]
      · subst h2; simp [w02]
      · simp only [w02, h2, ↓reduceIte]; exact hall x h1 h2
  -- Also characterize matching w20 (rStep i 1) and w02 (rStep i (L-1)) outside {i, rStep i 1}!
  let iprev : Fin L := rStep hL i (L - 1)
  have hiprev1 : rStep hL iprev 1 = i := by
    dsimp [iprev]; rw [rStep_add, show L - 1 + 1 = L by omega, rStep_L]
  have hiprev2 : rStep hL iprev 2 = rStep hL i 1 := by
    dsimp [iprev]; rw [rStep_add]
    ext; dsimp [rStep]
    rw [show i.val + (L - 1 + 2) = (i.val + 1) + L by omega, Nat.add_mod_right]
  have hw00_shift_eq : ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → w00 (rStep hL i 1) x = w00 iprev x := by
    intro x hx1 hx2
    have hxi : rDist iprev x ≠ 1 := fun h => hx1 ((rDist_eq_iff hL iprev x (by omega)).mp h |>.trans hiprev1)
    have hxi2 : rDist iprev x ≠ 2 := fun h => hx2 ((rDist_eq_iff hL iprev x (by omega)).mp h |>.trans hiprev2)
    have hd_lt : rDist iprev x < L := rDist_lt hL iprev x
    have hstep_x : x = rStep hL iprev (rDist iprev x) := (eq_rStep_rDist hL iprev x).symm
    have hd2 : rDist (rStep hL i 1) x = (rDist iprev x + L - 2) % L := by
      have h1 : x = rStep hL (rStep hL i 1) ((rDist iprev x + L - 2) % L) := by
        rw [← hiprev2, rStep_add]
        ext; dsimp [rStep]
        rw [← Nat.add_assoc, Nat.add_mod_mod]
        have hx' : x.val = (iprev.val + rDist iprev x) % L := congr_arg Fin.val hstep_x
        rw [hx', show iprev.val + 2 + (rDist iprev x + L - 2) = iprev.val + rDist iprev x + L by omega,
            Nat.add_mod_right]
      conv_lhs => rw [h1]
      rw [rDist_rStep hL _ _, Nat.mod_mod]
    dsimp only [w00]
    by_cases hd0 : rDist iprev x = 0
    · have h2v : rDist (rStep hL i 1) x = L - 2 := by
        rw [hd2, hd0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hd0, h2v]
      have hne0 : L - 2 ≠ 0 := by omega
      have hodd2 : (L - 2) % 2 = 1 := by omega
      simp [hne0, hodd2]
    · have hge3 : 3 ≤ rDist iprev x := by omega
      have h2v : rDist (rStep hL i 1) x = rDist iprev x - 2 := by
        rw [hd2, show rDist iprev x + L - 2 = (rDist iprev x - 2) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2v]
      have hne0 : rDist iprev x - 2 ≠ 0 := by omega
      have hpar : (rDist iprev x - 2) % 2 = rDist iprev x % 2 := by omega
      simp [hd0, hne0, hpar]
  have hbg_eq_w20_i1 : ∀ a b : Fin 3,
      setTwoQ t i (rStep hL i 1) a b = w20 (rStep hL i 1) ↔
        (a = 1 ∧ b = 2 ∧ ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 iprev x) := by
    intro a b; constructor
    · intro heq
      have ha : a = 1 := by
        have := congr_fun heq i
        rw [setTwoQ_first] at this
        have hpair := w20_adj_pair hL5 hodd (rStep hL i 1) i
        rcases hpair with ⟨hEq, _⟩ | ⟨_, ha1, _⟩ | ⟨_, hne1, _⟩
        · exact (hne hEq).elim
        · rw [ha1] at this; exact this
        · exact (hne1 rfl).elim
      have hb : b = 2 := by
        have := congr_fun heq (rStep hL i 1)
        rw [setTwoQ_second t hne] at this; simpa [w20] using this
      refine ⟨ha, hb, fun x hx1 hx2 => ?_⟩
      have := congr_fun heq x
      simp only [setTwoQ, hx1, hx2, ↓reduceIte, w20] at this
      rw [this, hw00_shift_eq x hx1 hx2]
    · rintro ⟨rfl, rfl, hall⟩
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1
        have hpair := w20_adj_pair hL5 hodd (rStep hL x 1) x
        rcases hpair with ⟨hEq, _⟩ | ⟨_, ha1, _⟩ | ⟨_, hne1, _⟩
        · exact (hne hEq).elim
        · exact ha1.symm
        · exact (hne1 rfl).elim
      · subst h2; simp [w20]
      · simp only [w20, h2, ↓reduceIte]; rw [hall x h1 h2, hw00_shift_eq x h1 h2]
  have hbg_eq_w02_iprev : ∀ a b : Fin 3,
      setTwoQ t i (rStep hL i 1) a b = w02 hL iprev ↔
        (a = 2 ∧ b = 1 ∧ ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 iprev x) := by
    intro a b; constructor
    · intro heq
      have ha : a = 2 := by
        have := congr_fun heq i; rw [setTwoQ_first] at this
        simpa [w02, hiprev1] using this
      have hb : b = 1 := by
        have := congr_fun heq (rStep hL i 1)
        rw [setTwoQ_second t hne] at this
        have hpair := w02_adj_pair hL5 hodd iprev i
        rcases hpair with ⟨hEq, _⟩ | ⟨_, _, hb1⟩ | ⟨_, hne1, _⟩
        · exact (hne (hiprev1.symm.trans (congr_arg (fun z => rStep hL z 1) hEq.symm))).elim
        · rw [hb1] at this; exact this
        · exact (hne1 hiprev1.symm).elim
      refine ⟨ha, hb, fun x hx1 hx2 => ?_⟩
      have := congr_fun heq x
      simp only [setTwoQ, hx1, hx2, ↓reduceIte, w02, hiprev1] at this
      exact this
    · rintro ⟨rfl, rfl, hall⟩
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w02, hiprev1]
      · subst h2
        simp only [w02, hiprev1, hne.symm, ↓reduceIte]
        rw [← hiprev2, w00_rStep hL iprev (by omega)]; rfl
      · simp only [w02, hiprev1, h1, ↓reduceIte]; exact hall x h1 h2
  -- Generic exclusion: for any bad pair (a, b) ∉ {(0,1), (1,0)}, each term in the sum only fires at its unique index!
  have h_eval_pair : ∀ a b : Fin 3,
      (a, b) ≠ (0, 1) → (a, b) ≠ (1, 0) →
      sliceQ ψ i (rStep hL i 1) t (a, b) =
        (if setTwoQ t i (rStep hL i 1) a b = w00 i then -(q ^ expOf i) else 0) +
        (if setTwoQ t i (rStep hL i 1) a b = w20 i then q ^ expOf i else 0) +
        (if setTwoQ t i (rStep hL i 1) a b = w02 hL i then q ^ ((expOf i + L - 1) % L) else 0) +
        (if setTwoQ t i (rStep hL i 1) a b = w20 (rStep hL i 1) then q ^ expOf (rStep hL i 1) else 0) +
        (if setTwoQ t i (rStep hL i 1) a b = w02 hL iprev then q ^ ((expOf iprev + L - 1) % L) else 0) := by
    intro a b hab01 hab10
    dsimp [sliceQ, ψ]
    have hsplit :
        (∑ j : Fin L,
          ((if setTwoQ t i (rStep hL i 1) a b = w00 j then -(q ^ expOf j) else 0) +
           (if setTwoQ t i (rStep hL i 1) a b = w20 j then q ^ expOf j else 0) +
           (if setTwoQ t i (rStep hL i 1) a b = w02 hL j then q ^ ((expOf j + L - 1) % L) else 0))) =
        (∑ j : Fin L, if setTwoQ t i (rStep hL i 1) a b = w00 j then -(q ^ expOf j) else 0) +
        (∑ j : Fin L, if setTwoQ t i (rStep hL i 1) a b = w20 j then q ^ expOf j else 0) +
        (∑ j : Fin L, if setTwoQ t i (rStep hL i 1) a b = w02 hL j then q ^ ((expOf j + L - 1) % L) else 0) := by
      simp [Finset.sum_add_distrib]
    rw [hsplit]
    have hs1 : (∑ j : Fin L, if setTwoQ t i (rStep hL i 1) a b = w00 j then -(q ^ expOf j) else 0) =
        if setTwoQ t i (rStep hL i 1) a b = w00 i then -(q ^ expOf i) else 0 := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        have hne_eq : setTwoQ t i (rStep hL i 1) a b ≠ w00 j := by
          intro heq
          have ha : a = w00 j i := by have := congr_fun heq i; simpa [setTwoQ_first] using this
          have hb : b = w00 j (rStep hL i 1) := by
            have := congr_fun heq (rStep hL i 1); simpa [setTwoQ_second t hne] using this
          rcases w00_adj_pair hL5 hodd j i with ⟨rfl, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact hj rfl
          · exact hab01 (Prod.ext (ha.trans h1) (hb.trans h2))
          · exact hab10 (Prod.ext (ha.trans h1) (hb.trans h2))
        simp [hne_eq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hs2 : (∑ j : Fin L, if setTwoQ t i (rStep hL i 1) a b = w20 j then q ^ expOf j else 0) =
        (if setTwoQ t i (rStep hL i 1) a b = w20 i then q ^ expOf i else 0) +
        (if setTwoQ t i (rStep hL i 1) a b = w20 (rStep hL i 1) then q ^ expOf (rStep hL i 1) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, rStep hL i 1} : Finset (Fin L)))]
      · rw [Finset.sum_pair hne]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne_eq : setTwoQ t i (rStep hL i 1) a b ≠ w20 j := by
          intro heq
          have ha : a = w20 j i := by have := congr_fun heq i; simpa [setTwoQ_first] using this
          have hb : b = w20 j (rStep hL i 1) := by
            have := congr_fun heq (rStep hL i 1); simpa [setTwoQ_second t hne] using this
          rcases w20_adj_pair hL5 hodd j i with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact hj.1 hEq.symm
          · exact hj.2 hEq.symm
          · exact hab01 (Prod.ext (ha.trans h1) (hb.trans h2))
          · exact hab10 (Prod.ext (ha.trans h1) (hb.trans h2))
        simp [hne_eq]
    have hne_prev : i ≠ iprev := rStep_ne_self_of_lt hL i (by omega) (by omega)
    have hs3 : (∑ j : Fin L, if setTwoQ t i (rStep hL i 1) a b = w02 hL j then q ^ ((expOf j + L - 1) % L) else 0) =
        (if setTwoQ t i (rStep hL i 1) a b = w02 hL i then q ^ ((expOf i + L - 1) % L) else 0) +
        (if setTwoQ t i (rStep hL i 1) a b = w02 hL iprev then q ^ ((expOf iprev + L - 1) % L) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, iprev} : Finset (Fin L)))]
      · rw [Finset.sum_pair hne_prev]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne_eq : setTwoQ t i (rStep hL i 1) a b ≠ w02 hL j := by
          intro heq
          have ha : a = w02 hL j i := by have := congr_fun heq i; simpa [setTwoQ_first] using this
          have hb : b = w02 hL j (rStep hL i 1) := by
            have := congr_fun heq (rStep hL i 1); simpa [setTwoQ_second t hne] using this
          rcases w02_adj_pair hL5 hodd j i with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact hj.1 hEq.symm
          · apply hj.2
            have := congr_arg (fun z => rStep hL z (L - 1)) hEq
            rw [rStep_add, show 1 + (L - 1) = L by omega, rStep_L] at this
            exact this.symm
          · exact hab01 (Prod.ext (ha.trans h1) (hb.trans h2))
          · exact hab10 (Prod.ext (ha.trans h1) (hb.trans h2))
        simp [hne_eq]
    rw [hs1, hs2, hs3]; ring
  -- Evaluate all 7 slice entries cleanly and close all 4 kernel equations!
  have h00 := h_eval_pair 0 0 (by decide) (by decide)
  have h02 := h_eval_pair 0 2 (by decide) (by decide)
  have h20 := h_eval_pair 2 0 (by decide) (by decide)
  have h11 := h_eval_pair 1 1 (by decide) (by decide)
  have h12 := h_eval_pair 1 2 (by decide) (by decide)
  have h21 := h_eval_pair 2 1 (by decide) (by decide)
  have h22 := h_eval_pair 2 2 (by decide) (by decide)
  simp only [hbg_eq_w00, hbg_eq_w20_i, hbg_eq_w02_i, hbg_eq_w20_i1, hbg_eq_w02_iprev] at h00 h02 h20 h11 h12 h21 h22
  have hexp_match : expOf (rStep hL i 1) = (expOf iprev + L - 1) % L := by
    rw [← hiprev2]; exact expOf_step2 hL5 hodd iprev
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00, h02, h20]
    by_cases hcond : ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 i x
    · simp only [eq_true hcond, true_and, and_true, ↓reduceIte, zero_add, add_zero,
        show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
        false_and, and_false]
      have hs := hq_shift (expOf i)
      linear_combination hs
    · simp [eq_false hcond]
  · rw [h00, h11, h20]
    by_cases hcond : ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 i x
    · simp [eq_true hcond]
    · simp [eq_false hcond]
  · rw [h12, h21, hexp_match]
    by_cases hcond : ∀ x : Fin L, x ≠ i → x ≠ rStep hL i 1 → t x = w00 iprev x
    · simp [eq_true hcond]
    · simp [eq_false hcond]
  · rw [h22]; simp


/-! #### Forward Direction (Exact 8-Rule Deglex Reduction + Odd-Ring Holonomy) -/

private def patch3 {L : ℕ} (hL : 0 < L) (s : Fin L → Fin 3) (i : Fin L) (a b c : Fin 3) :
    Fin L → Fin 3 :=
  fun x => if x = i then a else if x = rStep hL i 1 then b else if x = rStep hL i 2 then c else s x

private def patch4 {L : ℕ} (hL : 0 < L) (s : Fin L → Fin 3) (i : Fin L) (a b c d : Fin 3) :
    Fin L → Fin 3 :=
  fun x => if x = i then a else if x = rStep hL i 1 then b
           else if x = rStep hL i 2 then c else if x = rStep hL i 3 then d else s x

private lemma setTwoQ_patch3_left {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c a' b' : Fin 3) :
    let hL : 0 < L := by omega
    setTwoQ (patch3 hL s i a b c) i (rStep hL i 1) a' b' = patch3 hL s i a' b' c := by
  intro hL; ext x; simp only [setTwoQ, patch3]; split_ifs <;> rfl

private lemma setTwoQ_patch3_right {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c b' c' : Fin 3) :
    let hL : 0 < L := by omega
    setTwoQ (patch3 hL s i a b c) (rStep hL i 1) (rStep hL i 2) b' c' = patch3 hL s i a b' c' := by
  intro hL
  have h01 : i ≠ rStep hL i 1 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  have h02 : i ≠ rStep hL i 2 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  funext x; simp only [setTwoQ, patch3]; split_ifs <;> first | rfl | (exfalso; simp_all [Ne.symm])

private lemma setTwoQ_patch4_01 {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c d a' b' : Fin 3) :
    let hL : 0 < L := by omega
    setTwoQ (patch4 hL s i a b c d) i (rStep hL i 1) a' b' = patch4 hL s i a' b' c d := by
  intro hL; funext x; simp only [setTwoQ, patch4]; split_ifs <;> rfl

private lemma setTwoQ_patch4_12 {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c d b' c' : Fin 3) :
    let hL : 0 < L := by omega
    setTwoQ (patch4 hL s i a b c d) (rStep hL i 1) (rStep hL i 2) b' c' = patch4 hL s i a b' c' d := by
  intro hL
  have h01 : i ≠ rStep hL i 1 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  have h02 : i ≠ rStep hL i 2 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  funext x; simp only [setTwoQ, patch4]; split_ifs <;> first | rfl | (exfalso; simp_all [Ne.symm])

private lemma setTwoQ_patch4_23 {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c d c' d' : Fin 3) :
    let hL : 0 < L := by omega
    setTwoQ (patch4 hL s i a b c d) (rStep hL i 2) (rStep hL i 3) c' d' = patch4 hL s i a b c' d' := by
  intro hL
  have h02 : i ≠ rStep hL i 2 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  have h03 : i ≠ rStep hL i 3 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  have h12 : rStep hL i 1 ≠ rStep hL i 2 := rStep_ne_of_lt hL i (by omega : 1 < 2) (by omega)
  have h13 : rStep hL i 1 ≠ rStep hL i 3 := rStep_ne_of_lt hL i (by omega : 1 < 3) (by omega)
  funext x; simp only [setTwoQ, patch4]; split_ifs <;> first | rfl | (exfalso; simp_all [Ne.symm])

private lemma patch3_patch4_left {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c d a' b' c' : Fin 3) :
    let hL : 0 < L := by omega
    patch3 hL (patch4 hL s i a b c d) i a' b' c' = patch4 hL s i a' b' c' d := by
  intro hL; funext x; simp only [patch3, patch4]; split_ifs <;> rfl

private lemma patch3_patch4_right {L : ℕ} (hL5 : 5 ≤ L) (s : Fin L → Fin 3) (i : Fin L)
    (a b c d b' c' d' : Fin 3) :
    let hL : 0 < L := by omega
    patch3 hL (patch4 hL s i a b c d) (rStep hL i 1) b' c' d' = patch4 hL s i a b' c' d' := by
  intro hL
  have h01 : i ≠ rStep hL i 1 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  have h02 : i ≠ rStep hL i 2 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  have h03 : i ≠ rStep hL i 3 := rStep_ne_self_of_lt hL i (by omega) (by omega)
  funext x
  simp only [patch3, patch4, rStep_add]
  split_ifs <;> first | rfl | (exfalso; simp_all [Ne.symm])

private lemma patch3_self {L : ℕ} (hL : 0 < L) (s : Fin L → Fin 3) (i : Fin L) :
    patch3 hL s i (s i) (s (rStep hL i 1)) (s (rStep hL i 2)) = s := by
  ext x; simp only [patch3]; split_ifs with h1 h2 h3
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rfl

private lemma patch4_self {L : ℕ} (hL : 0 < L) (s : Fin L → Fin 3) (i : Fin L) :
    patch4 hL s i (s i) (s (rStep hL i 1)) (s (rStep hL i 2)) (s (rStep hL i 3)) = s := by
  ext x; simp only [patch4]; split_ifs with h1 h2 h3 h4
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [h4]
  · rfl

/-- Letter rank `2 ↦ 0, 0 ↦ 1, 1 ↦ 2` (`2 < 0 < 1`) matching our confluent 8-element GB. -/
private def cycRank : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def wordWeightAux {L : ℕ} (s : Fin L → Fin 3) : (k : ℕ) → k ≤ L → ℕ
  | 0, _ => 0
  | k + 1, hk => 3 * wordWeightAux s k (by omega) + cycRank (s ⟨k, by omega⟩)

private def wordWeight {L : ℕ} (s : Fin L → Fin 3) : ℕ :=
  wordWeightAux s L le_rfl

private lemma wordWeightAux_congr {L : ℕ} (s₁ s₂ : Fin L → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ L), (∀ i : Fin L, i.val < k → s₁ i = s₂ i) →
      wordWeightAux s₁ k hk = wordWeightAux s₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [wordWeightAux]
    rw [wordWeightAux_congr s₁ s₂ k (by omega) (fun i hi => h i (by omega))]
    rw [h ⟨k, by omega⟩ (by dsimp; omega)]

private lemma wordWeightAux_lt_of_first_diff {L : ℕ} (s₁ s₂ : Fin L → Fin 3) (p : ℕ) (hp : p < L)
    (hpre : ∀ i : Fin L, i.val < p → s₁ i = s₂ i)
    (hlt : cycRank (s₁ ⟨p, hp⟩) < cycRank (s₂ ⟨p, hp⟩)) :
    ∀ (k : ℕ) (hk : k ≤ L), p < k → wordWeightAux s₁ k hk < wordWeightAux s₂ k hk
  | 0, _, hpk => by omega
  | k + 1, hk, hpk => by
    simp only [wordWeightAux]
    by_cases he : k = p
    · subst he
      have hEq := wordWeightAux_congr s₁ s₂ k (by omega) hpre
      rw [hEq]; omega
    · have ih := wordWeightAux_lt_of_first_diff s₁ s₂ p hp hpre hlt k (by omega) (by omega)
      have hcyc : ∀ a : Fin 3, cycRank a ≤ 2 := by decide
      have hr : cycRank (s₁ ⟨k, by omega⟩) ≤ 2 := hcyc _
      omega

private lemma wordWeight_lt_of_first_diff {L : ℕ} (s₁ s₂ : Fin L → Fin 3) (p : ℕ) (hp : p < L)
    (hpre : ∀ i : Fin L, i.val < p → s₁ i = s₂ i)
    (hlt : cycRank (s₁ ⟨p, hp⟩) < cycRank (s₂ ⟨p, hp⟩)) :
    wordWeight s₁ < wordWeight s₂ :=
  wordWeightAux_lt_of_first_diff s₁ s₂ p hp hpre hlt L le_rfl hp

/-- **Forward Direction (Exact Odd-Ring Holonomy Obstruction)**:
    For EVERY `q ∉ {0, 1, -1}` and EVERY odd `L ≥ 5`, if `q ^ L ≠ 1`, then
    `hQutritRank4Cyc q` is 1D periodic frustrated at length `L`. -/
theorem not_isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_ne_one {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) {L : ℕ}
    (hL5 : 5 ≤ L) (hodd : L % 2 = 1) (hqL : q ^ L ≠ 1) :
    ¬ IsFF1DPeriodicQ (hQutritRank4Cyc q) L := by
  have hL : 0 < L := by omega
  rintro ⟨ψ, hψ, hsat⟩
  -- Extract the 4 degree-2 periodic relations at every ring site `i : Fin L`
  have hR : ∀ (i : Fin L) (t : Fin L → Fin 3),
      2 * ψ (setTwoQ t i (rStep hL i 1) 0 0) +
        q * ψ (setTwoQ t i (rStep hL i 1) 0 2) +
        ψ (setTwoQ t i (rStep hL i 1) 2 0) = 0 ∧
      ψ (setTwoQ t i (rStep hL i 1) 0 0) +
        ψ (setTwoQ t i (rStep hL i 1) 1 1) +
        ψ (setTwoQ t i (rStep hL i 1) 2 0) = 0 ∧
      ψ (setTwoQ t i (rStep hL i 1) 1 2) - ψ (setTwoQ t i (rStep hL i 1) 2 1) = 0 ∧
      ψ (setTwoQ t i (rStep hL i 1) 2 2) = 0 := by
    intro i t
    have hne : i ≠ rStep hL i 1 := rStep_ne_self_of_lt hL i (by omega) (by omega)
    have hker := ((applyTwoSiteQ_eq_zero_iff (hQutritRank4Cyc q) hne ψ).mp (hsat i)) t
    rw [mem_opKerQ_hQutritRank4Cyc_iff] at hker
    simpa [sliceQ] using hker
  -- Degree-3 derived rules GB[5] (`202 = 0`), GB[6] (`020 = 0`), GB[4] (`q*102 - q*021 + 201 - 210 = 0`)
  have hR_p3L : ∀ (i : Fin L) (t : Fin L → Fin 3) (c : Fin 3),
      2 * ψ (patch3 hL t i 0 0 c) + q * ψ (patch3 hL t i 0 2 c) + ψ (patch3 hL t i 2 0 c) = 0 ∧
      ψ (patch3 hL t i 0 0 c) + ψ (patch3 hL t i 1 1 c) + ψ (patch3 hL t i 2 0 c) = 0 ∧
      ψ (patch3 hL t i 1 2 c) - ψ (patch3 hL t i 2 1 c) = 0 ∧
      ψ (patch3 hL t i 2 2 c) = 0 := by
    intro i t c
    simpa [setTwoQ_patch3_left hL5] using hR i (patch3 hL t i 0 0 c)
  have hR_p3R : ∀ (i : Fin L) (t : Fin L → Fin 3) (a : Fin 3),
      2 * ψ (patch3 hL t i a 0 0) + q * ψ (patch3 hL t i a 0 2) + ψ (patch3 hL t i a 2 0) = 0 ∧
      ψ (patch3 hL t i a 0 0) + ψ (patch3 hL t i a 1 1) + ψ (patch3 hL t i a 2 0) = 0 ∧
      ψ (patch3 hL t i a 1 2) - ψ (patch3 hL t i a 2 1) = 0 ∧
      ψ (patch3 hL t i a 2 2) = 0 := by
    intro i t a
    have h := hR (rStep hL i 1) (patch3 hL t i a 0 0)
    rw [rStep_add] at h
    simpa [setTwoQ_patch3_right hL5] using h
  have hGB5 : ∀ (i : Fin L) (t : Fin L → Fin 3), ψ (patch3 hL t i 2 0 2) = 0 := by
    intro i t
    have h1 := (hR_p3L i t 2).1; have h2 := (hR_p3R i t 2).1
    have h3 := (hR_p3L i t 2).2.1; have h4 := (hR_p3R i t 2).2.1
    have h5 := (hR_p3L i t 1).2.2.1; have h6 := (hR_p3R i t 1).2.2.1
    have h7 := (hR_p3L i t 0).2.2.2; have h8 := (hR_p3R i t 0).2.2.2
    have hcomb : (q + 1) * ψ (patch3 hL t i 2 0 2) = 0 := by
      linear_combination -h1 + h2 + 2 * h3 - 2 * h4 - 2 * h5 - 2 * h6 + h7 + q * h8
    exact (mul_eq_zero.mp hcomb).resolve_left (by intro hc; apply hqm1; linear_combination hc)
  have hGB6 : ∀ (i : Fin L) (t : Fin L → Fin 3), ψ (patch3 hL t i 0 2 0) = 0 := by
    intro i t
    have h1 := (hR_p3L i t 0).1; have h2 := (hR_p3R i t 0).1
    have h3 := (hR_p3L i t 2).1; have h4 := (hR_p3R i t 2).1
    have h5 := (hR_p3L i t 0).2.2.2; have h6 := (hR_p3R i t 0).2.2.2
    have hcomb : 2 * (q - 1) * ψ (patch3 hL t i 0 2 0) = 0 := by
      linear_combination 2 * h1 - 2 * h2 + q * h3 - h4 + h5 - q * q * h6
    have hfac : (2 : ℂ) * (q - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hq1)
    exact (mul_eq_zero.mp hcomb).resolve_left hfac
  have hGB4 : ∀ (i : Fin L) (t : Fin L → Fin 3),
      q * ψ (patch3 hL t i 1 0 2) - q * ψ (patch3 hL t i 0 2 1) +
        ψ (patch3 hL t i 2 0 1) - ψ (patch3 hL t i 2 1 0) = 0 := by
    intro i t
    have h1 := (hR_p3L i t 1).1; have h2 := (hR_p3R i t 1).1
    have h3 := (hR_p3L i t 1).2.1; have h4 := (hR_p3R i t 1).2.1
    have h5 := (hR_p3L i t 0).2.2.1
    linear_combination -h1 + h2 + 2 * h3 - 2 * h4 + h5
  -- Degree-4 derived rule GB[7]: `ψ(2,0,1,0) = q * ψ(0,2,1,0)` (5-line proof!)
  have hGB7 : ∀ (i : Fin L) (t : Fin L → Fin 3),
      ψ (patch4 hL t i 2 0 1 0) = q * ψ (patch4 hL t i 0 2 1 0) := by
    intro i t
    have h2120 : ψ (patch4 hL t i 2 1 2 0) = 0 := by
      have ha := (hR (rStep hL i 1) (patch4 hL t i 2 1 2 0)).2.2.1
      rw [rStep_add, setTwoQ_patch4_12 hL5, setTwoQ_patch4_12 hL5] at ha
      have hb := (hR i (patch4 hL t i 2 2 1 0)).2.2.2
      rw [setTwoQ_patch4_01 hL5] at hb
      linear_combination ha + hb
    have h2102 : ψ (patch4 hL t i 2 1 0 2) = 0 := by
      have ha := hGB4 (rStep hL i 1) (patch4 hL t i 2 1 0 2)
      simp only [patch3_patch4_right hL5] at ha
      have hb := hGB5 i (patch4 hL t i 2 0 2 1)
      rw [patch3_patch4_left hL5] at hb
      have hc := (hR i (patch4 hL t i 2 2 0 1)).2.2.2
      rw [setTwoQ_patch4_01 hL5] at hc
      have hd := (hR i (patch4 hL t i 2 2 1 0)).2.2.2
      rw [setTwoQ_patch4_01 hL5] at hd
      have hmul : q * ψ (patch4 hL t i 2 1 0 2) = 0 := by
        linear_combination ha + q * hb - hc + hd
      exact (mul_eq_zero.mp hmul).resolve_left hq0
    have h2100 : ψ (patch4 hL t i 2 1 0 0) = 0 := by
      have ha := (hR (rStep hL i 2) (patch4 hL t i 2 1 0 0)).1
      rw [rStep_add, setTwoQ_patch4_23 hL5, setTwoQ_patch4_23 hL5, setTwoQ_patch4_23 hL5] at ha
      have hmul : (2 : ℂ) * ψ (patch4 hL t i 2 1 0 0) = 0 := by
        linear_combination ha - q * h2102 - h2120
      exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
    have h1020 : ψ (patch4 hL t i 1 0 2 0) = 0 := by
      have ha := hGB6 (rStep hL i 1) (patch4 hL t i 1 0 2 0)
      rwa [patch3_patch4_right hL5] at ha
    have hmain := hGB4 i (patch4 hL t i 1 0 2 0)
    simp only [patch3_patch4_left hL5] at hmain
    linear_combination hmain - q * h1020 + h2100
  -- Step 1: Ring holonomy `ψ (w20 j) = q * ψ (w20 (j + 2))` ⇒ `ψ (w20 j) = 0` for all `j`!
  have hhol_step : ∀ j : Fin L, ψ (w20 j) = q * ψ (w20 (rStep hL j 2)) := by
    intro j
    have h1 : patch4 hL (w20 j) j 2 0 1 0 = w20 j := by
      have hp := patch4_self hL (w20 j) j
      have hv0 : w20 j j = 2 := by simp [w20]
      have hv1 : w20 j (rStep hL j 1) = 0 := by
        have hne1 : rStep hL j 1 ≠ j := (rStep_ne_self_of_lt hL j (by omega) (by omega)).symm
        simp only [w20, hne1, ↓reduceIte]; rw [w00_rStep hL j (by omega)]; rfl
      have hv2 : w20 j (rStep hL j 2) = 1 := by
        have hne2 : rStep hL j 2 ≠ j := (rStep_ne_self_of_lt hL j (by omega) (by omega)).symm
        simp only [w20, hne2, ↓reduceIte]; rw [w00_rStep hL j (by omega)]; rfl
      have hv3 : w20 j (rStep hL j 3) = 0 := by
        have hne3 : rStep hL j 3 ≠ j := (rStep_ne_self_of_lt hL j (by omega) (by omega)).symm
        simp only [w20, hne3, ↓reduceIte]; rw [w00_rStep hL j (by omega)]; rfl
      rwa [hv0, hv1, hv2, hv3] at hp
    have h2 : patch4 hL (w20 j) j 0 1 2 0 = w20 (rStep hL j 2) := by
      funext x
      have h02 : j ≠ rStep hL j 2 := rStep_ne_self_of_lt hL j (by omega) (by omega)
      have h12 : rStep hL j 1 ≠ rStep hL j 2 := rStep_ne_of_lt hL j (by omega : 1 < 2) (by omega)
      have h23 : rStep hL j 2 ≠ rStep hL j 3 := rStep_ne_of_lt hL j (by omega : 2 < 3) (by omega)
      simp only [patch4]
      split_ifs with hx0 hx1 hx2 hx3
      · subst x; simp only [w20, h02, ↓reduceIte]
        have hd : rDist (rStep hL j 2) j = L - 2 := by
          have hs : rStep hL (rStep hL j 2) (L - 2) = j := by
            rw [rStep_add, show 2 + (L - 2) = L by omega, rStep_L]
          conv_lhs => arg 2; rw [← hs]
          rw [rDist_rStep hL _ _, Nat.mod_eq_of_lt (by omega)]
        simp [w00, hd, show L - 2 ≠ 0 by omega, show (L - 2) % 2 = 1 by omega]
      · subst hx1; simp only [w20, h12, ↓reduceIte]
        have hd : rDist (rStep hL j 2) (rStep hL j 1) = L - 1 := by
          have hs : rStep hL (rStep hL j 2) (L - 1) = rStep hL j 1 := by
            rw [rStep_add]; ext; dsimp [rStep]
            rw [show j.val + (2 + (L - 1)) = (j.val + 1) + L by omega, Nat.add_mod_right]
          rw [← hs, rDist_rStep hL _ _, Nat.mod_eq_of_lt (by omega)]
        simp [w00, hd, show L - 1 ≠ 0 by omega, show (L - 1) % 2 ≠ 1 by omega]
      · subst hx2; simp [w20]
      · subst hx3; simp only [w20, h23.symm, ↓reduceIte]
        have hstep : rStep hL j 3 = rStep hL (rStep hL j 2) 1 := by rw [rStep_add]
        rw [hstep, w00_rStep hL _ (by omega)]; rfl
      · simp only [w20, hx0, hx2, ↓reduceIte]
        have hdj_lt : rDist j x < L := rDist_lt hL j x
        have hdj_ge4 : 4 ≤ rDist j x := by
          by_contra hlt4
          have hcases : rDist j x = 0 ∨ rDist j x = 1 ∨ rDist j x = 2 ∨ rDist j x = 3 := by omega
          rcases hcases with hc | hc | hc | hc
          · exact hx0 ((rDist_eq_iff hL j x hL).mp hc |>.trans (rStep_zero hL j))
          · exact hx1 ((rDist_eq_iff hL j x (by omega)).mp hc)
          · exact hx2 ((rDist_eq_iff hL j x (by omega)).mp hc)
          · exact hx3 ((rDist_eq_iff hL j x (by omega)).mp hc)
        have hdx2 : rDist (rStep hL j 2) x = rDist j x - 2 := by
          have hs : rStep hL (rStep hL j 2) (rDist j x - 2) = x := by
            rw [rStep_add, show 2 + (rDist j x - 2) = rDist j x by omega, eq_rStep_rDist]
          conv_lhs => rw [← hs]
          rw [rDist_rStep hL _ _, Nat.mod_eq_of_lt (by omega)]
        simp only [w00, hdx2, show rDist j x ≠ 0 by omega, show rDist j x - 2 ≠ 0 by omega,
          show (rDist j x - 2) % 2 = rDist j x % 2 by omega]
    have hg7 := hGB7 j (w20 j)
    rw [h1] at hg7
    have hr2 := (hR (rStep hL j 1) (patch4 hL (w20 j) j 0 2 1 0)).2.2.1
    rw [rStep_add, setTwoQ_patch4_12 hL5, setTwoQ_patch4_12 hL5, h2] at hr2
    linear_combination hg7 - q * hr2
  have hhol_iter : ∀ (n : ℕ) (j : Fin L), ψ (w20 j) = q ^ n * ψ (w20 (rStep hL j (2 * n))) := by
    intro n
    induction n with
    | zero => intro j; simp [rStep_zero]
    | succ n ih =>
      intro j
      rw [ih j, hhol_step (rStep hL j (2 * n)), rStep_add,
          show 2 * n + 2 = 2 * (n + 1) by omega, pow_succ]
      ring
  have hw20_zero : ∀ j : Fin L, ψ (w20 j) = 0 := by
    intro j
    have hL_eq : rStep hL j (2 * L) = j := by
      ext; simp [rStep, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have h := hhol_iter L j
    rw [hL_eq] at h
    have hmul : (q ^ L - 1) * ψ (w20 j) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hqL)
  have hw02_zero : ∀ j : Fin L, ψ (w02 hL j) = 0 := by
    intro j
    have h := (hR (rStep hL j 1) (w02 hL j)).2.2.1
    have hr2eq : rStep hL (rStep hL j 1) 1 = rStep hL j 2 := rStep_add hL j 1 1
    have hs21 : setTwoQ (w02 hL j) (rStep hL j 1) (rStep hL (rStep hL j 1) 1) 2 1 = w02 hL j := by
      funext x; rw [hr2eq]; simp only [setTwoQ]
      split_ifs with h1 h2
      · subst h1; simp [w02]
      · subst h2
        have hne : rStep hL j 2 ≠ rStep hL j 1 := (rStep_ne_of_lt hL j (by omega : 1 < 2) (by omega)).symm
        simp only [w02, hne, ↓reduceIte]; rw [w00_rStep hL j (by omega)]; rfl
      · rfl
    have hs12 : setTwoQ (w02 hL j) (rStep hL j 1) (rStep hL (rStep hL j 1) 1) 1 2 = w20 (rStep hL j 2) := by
      funext x; rw [hr2eq]; simp only [setTwoQ]
      have hne01 : rStep hL j 1 ≠ rStep hL j 2 := rStep_ne_of_lt hL j (by omega : 1 < 2) (by omega)
      split_ifs with h1 h2
      · subst h1; simp only [w20, hne01, ↓reduceIte]
        have hd : rDist (rStep hL j 2) (rStep hL j 1) = L - 1 := by
          have hs : rStep hL (rStep hL j 2) (L - 1) = rStep hL j 1 := by
            rw [rStep_add]; ext; dsimp [rStep]
            rw [show j.val + (2 + (L - 1)) = (j.val + 1) + L by omega, Nat.add_mod_right]
          rw [← hs, rDist_rStep hL _ _, Nat.mod_eq_of_lt (by omega)]
        simp [w00, hd, show L - 1 ≠ 0 by omega, show (L - 1) % 2 ≠ 1 by omega]
      · subst h2; simp [w20]
      · simp only [w02, w20, h1, h2, ↓reduceIte]
        by_cases hx0 : x = j
        · subst x
          have hd : rDist (rStep hL j 2) j = L - 2 := by
            have hs : rStep hL (rStep hL j 2) (L - 2) = j := by
              rw [rStep_add, show 2 + (L - 2) = L by omega, rStep_L]
            conv_lhs => arg 2; rw [← hs]
            rw [rDist_rStep hL _ _, Nat.mod_eq_of_lt (by omega)]
          simp [w00, rDist_self, hd, show L - 2 ≠ 0 by omega, show (L - 2) % 2 = 1 by omega]
        · have hdj_lt : rDist j x < L := rDist_lt hL j x
          have hdj_ge3 : 3 ≤ rDist j x := by
            by_contra hlt3
            have hcases : rDist j x = 0 ∨ rDist j x = 1 ∨ rDist j x = 2 := by omega
            rcases hcases with hc | hc | hc
            · exact hx0 ((rDist_eq_iff hL j x hL).mp hc |>.trans (rStep_zero hL j))
            · exact h1 ((rDist_eq_iff hL j x (by omega)).mp hc)
            · exact h2 ((rDist_eq_iff hL j x (by omega)).mp hc)
          have hdx2 : rDist (rStep hL j 2) x = rDist j x - 2 := by
            have hs : rStep hL (rStep hL j 2) (rDist j x - 2) = x := by
              rw [rStep_add, show 2 + (rDist j x - 2) = rDist j x by omega, eq_rStep_rDist]
            conv_lhs => rw [← hs]
            rw [rDist_rStep hL _ _, Nat.mod_eq_of_lt (by omega)]
          simp only [w00, hdx2, show rDist j x ≠ 0 by omega, show rDist j x - 2 ≠ 0 by omega,
            show (rDist j x - 2) % 2 = rDist j x % 2 by omega]
    rw [hs12, hs21, hw20_zero] at h
    linear_combination -h
  have hw00_zero : ∀ j : Fin L, ψ (w00 j) = 0 := by
    intro j
    have h := (hR j (w00 j)).1
    have hne : j ≠ rStep hL j 1 := rStep_ne_self_of_lt hL j (by omega) (by omega)
    have hs00 : setTwoQ (w00 j) j (rStep hL j 1) 0 0 = w00 j := by
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w00, rDist_self]
      · subst h2; rw [w00_rStep hL j (by omega)]; rfl
      · rfl
    have hs02 : setTwoQ (w00 j) j (rStep hL j 1) 0 2 = w02 hL j := by
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w02, hne, w00, rDist_self]
      · subst h2; simp [w02]
      · simp [w02, h2]
    have hs20 : setTwoQ (w00 j) j (rStep hL j 1) 2 0 = w20 j := by
      funext x; simp only [setTwoQ]; split_ifs with h1 h2
      · subst h1; simp [w20]
      · subst h2; simp only [w20, hne.symm, ↓reduceIte]; rw [w00_rStep hL j (by omega)]; rfl
      · simp [w20, h1]
    rw [hs00, hs02, hs20, hw02_zero, hw20_zero] at h
    have hmul : (2 : ℂ) * ψ (w00 j) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
  -- Step 2: Vanishing of all 4 normal words wA, wB, wC, wD!
  let i0 : Fin L := ⟨0, hL⟩
  let iLast : Fin L := ⟨L - 1, by omega⟩
  have hiLast1 : rStep hL iLast 1 = i0 := by
    ext; simp [rStep, iLast, i0, show L - 1 + 1 = L by omega]
  let wA : Fin L → Fin 3 := fun x => if x.val % 2 = 0 then 0 else 1
  let wB : Fin L → Fin 3 := fun x => if x.val % 2 = 0 then 1 else 0
  let wC : Fin L → Fin 3 := fun x => if x.val = 0 then 2 else if x.val % 2 = 1 then 0 else 1
  let wD : Fin L → Fin 3 := fun x => if x.val = 0 then 2 else if x.val % 2 = 1 then 1 else 0
  have hwC_zero : ψ wC = 0 := by
    have heq : wC = w20 i0 := by
      funext x; simp only [wC, w20, w00]
      have hx := x.isLt
      have hd : rDist i0 x = x.val := by
        dsimp [rDist, i0]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [hd]
      by_cases hx0 : x.val = 0
      · have : x = i0 := Fin.ext hx0; subst x; simp [i0]
      · have : x ≠ i0 := fun e => hx0 (congr_arg Fin.val e); simp [hx0, this]
    rw [heq]; exact hw20_zero i0
  have hwD_zero : ψ wD = 0 := by
    have h := (hR i0 wD).2.2.1
    have hi1_val : (rStep hL i0 1).val = 1 := by
      dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega)
    have hs21 : setTwoQ wD i0 (rStep hL i0 1) 2 1 = wD := by
      funext x; simp only [setTwoQ]
      split_ifs with ha hb
      · subst ha; simp [wD, i0]
      · subst hb; simp [wD, hi1_val]
      · rfl
    have hs12 : setTwoQ wD i0 (rStep hL i0 1) 1 2 = w20 (rStep hL i0 1) := by
      funext x; simp only [setTwoQ]
      have hne01 : i0 ≠ rStep hL i0 1 := rStep_ne_self_of_lt hL i0 (by omega) (by omega)
      split_ifs with ha hb
      · subst ha; simp only [w20, hne01, ↓reduceIte, w00]
        have hd : rDist (rStep hL i0 1) i0 = L - 1 := by
          dsimp [rDist]; rw [hi1_val]; simp [i0, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        rw [hd]; simp [show L - 1 ≠ 0 by omega, show (L - 1) % 2 ≠ 1 by omega]
      · subst hb; simp [w20]
      · simp only [wD, w20, w00, hb, ↓reduceIte]
        have hx0 : x.val ≠ 0 := fun e => ha (Fin.ext e)
        have hx1 : x.val ≠ 1 := fun e => hb (Fin.ext (by rw [e, hi1_val]))
        have hxlt := x.isLt
        have hd : rDist (rStep hL i0 1) x = x.val - 1 := by
          dsimp [rDist]; rw [hi1_val, show x.val + L - 1 = (x.val - 1) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hd]
        simp only [hx0, ↓reduceIte, show x.val - 1 ≠ 0 by omega]
        by_cases hp : x.val % 2 = 1
        · simp [hp, show (x.val - 1) % 2 ≠ 1 by omega]
        · simp [hp, show (x.val - 1) % 2 = 1 by omega]
    rw [hs12, hs21, hw20_zero] at h
    linear_combination -h
  have hwA_zero : ψ wA = 0 := by
    have heq : wA = w00 iLast := by
      funext x; simp only [wA, w00]
      have hx := x.isLt
      by_cases hxl : x.val = L - 1
      · have hd : rDist iLast x = 0 := by
          dsimp [rDist, iLast]; rw [hxl, show L - 1 + L - (L - 1) = L by omega, Nat.mod_self]
        rw [hd, hxl]; simp [show (L - 1) % 2 = 0 by omega]
      · have hd : rDist iLast x = x.val + 1 := by
          dsimp [rDist, iLast]
          rw [show x.val + L - (L - 1) = x.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hd]
        by_cases hp : x.val % 2 = 0
        · simp [hp, show (x.val + 1) % 2 = 1 by omega]
        · simp [hp, show (x.val + 1) % 2 ≠ 1 by omega]
    rw [heq]; exact hw00_zero iLast
  have hwB_zero : ψ wB = 0 := by
    let s0 := setTwoQ wB iLast i0 0 0
    let s20 := setTwoQ wB iLast i0 2 0
    have h1 := (hR iLast wB).2.1
    rw [hiLast1] at h1
    have hs11 : setTwoQ wB iLast i0 1 1 = wB := by
      funext x; simp only [setTwoQ]; split_ifs with ha hb
      · subst ha; simp [wB, iLast, show (L - 1) % 2 = 0 by omega]
      · subst hb; simp [wB, i0]
      · rfl
    have hs20_zero : ψ s20 = 0 := by
      let iL2 : Fin L := ⟨L - 2, by omega⟩
      have hst1 : rStep hL iL2 1 = iLast := by ext; simp [rStep, iL2, iLast, Nat.mod_eq_of_lt (by omega : L - 2 + 1 < L)]; omega
      have hst2 : rStep hL iL2 2 = i0 := by ext; simp [rStep, iL2, i0, show L - 2 + 2 = L by omega]
      have hp3 : patch3 hL s20 iL2 0 2 0 = s20 := by
        have hp := patch3_self hL s20 iL2
        rw [hst1, hst2] at hp
        have hv0 : s20 iL2 = 0 := by
          have hne1 : iL2 ≠ iLast := fun e => by have := congr_arg Fin.val e; dsimp [iL2, iLast] at this; omega
          have hne2 : iL2 ≠ i0 := fun e => by have := congr_arg Fin.val e; dsimp [iL2, i0] at this; omega
          simp [s20, setTwoQ, hne1, hne2, wB, iL2, show (L - 2) % 2 ≠ 0 by omega]
        have hv1 : s20 iLast = 2 := by simp [s20, setTwoQ_first]
        have hv2 : s20 i0 = 0 := by
          have hne : iLast ≠ i0 := fun e => by have := congr_arg Fin.val e; dsimp [iLast, i0] at this; omega
          simp [s20, setTwoQ_second _ hne]
        rwa [hv0, hv1, hv2] at hp
      rw [← hp3]; exact hGB6 iL2 s20
    have hs0_zero : ψ s0 = 0 := by
      have h0 := (hR i0 s0).1
      have hi1_val : (rStep hL i0 1).val = 1 := by
        dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega)
      have h00_eq : setTwoQ s0 i0 (rStep hL i0 1) 0 0 = s0 := by
        funext x; simp only [setTwoQ]
        split_ifs with ha hb
        · subst ha
          have hne : i0 ≠ iLast := fun e => by have := congr_arg Fin.val e; dsimp [i0, iLast] at this; omega
          simp [s0, setTwoQ, hne]
        · subst hb
          have hne1 : rStep hL i0 1 ≠ iLast := fun e => by
            have := congr_arg Fin.val e; rw [hi1_val] at this; dsimp [iLast] at this; omega
          have hne2 : rStep hL i0 1 ≠ i0 := fun e => by
            have := congr_arg Fin.val e; rw [hi1_val] at this; dsimp [i0] at this; omega
          simp [s0, setTwoQ, hne1, hne2, wB, hi1_val]
        · rfl
      -- s0 with (0, 1) set to (2, 0) has (L-1, 0, 1) = (0, 2, 0) ⇒ 0 by hGB6 iLast!
      have h20_zero : ψ (setTwoQ s0 i0 (rStep hL i0 1) 2 0) = 0 := by
        let t20 := setTwoQ s0 i0 (rStep hL i0 1) 2 0
        have hp3 : patch3 hL t20 iLast 0 2 0 = t20 := by
          have hp := patch3_self hL t20 iLast
          have hst2 : rStep hL iLast 2 = rStep hL i0 1 := by
            rw [← hiLast1, rStep_add]
          rw [hiLast1, hst2] at hp
          have hne0 : iLast ≠ i0 := fun e => by have := congr_arg Fin.val e; dsimp [iLast, i0] at this; omega
          have hne1 : iLast ≠ rStep hL i0 1 := fun e => by
            have := congr_arg Fin.val e; rw [hi1_val] at this; dsimp [iLast] at this; omega
          have hne01 : i0 ≠ rStep hL i0 1 := rStep_ne_self_of_lt hL i0 (by omega) (by omega)
          have hv0 : t20 iLast = 0 := by simp [t20, setTwoQ, hne0, hne1, s0]
          have hv1 : t20 i0 = 2 := by simp [t20, setTwoQ_first]
          have hv2 : t20 (rStep hL i0 1) = 0 := by simp [t20, setTwoQ_second _ hne01]
          rwa [hv0, hv1, hv2] at hp
        change ψ t20 = 0
        rw [← hp3]; exact hGB6 iLast t20
      -- s0 with (0, 1) set to (0, 2) has (0, 1, 2, 3) = (0, 2, 1, 0), so q*ψ = ψ(2,0,1,0) = h20_zero = 0!
      have h02_zero : ψ (setTwoQ s0 i0 (rStep hL i0 1) 0 2) = 0 := by
        let t02 := setTwoQ s0 i0 (rStep hL i0 1) 0 2
        have hne01 : i0 ≠ rStep hL i0 1 := rStep_ne_self_of_lt hL i0 (by omega) (by omega)
        have hi2_val : (rStep hL i0 2).val = 2 := by dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega)
        have hi3_val : (rStep hL i0 3).val = 3 := by dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega)
        have hne2L : rStep hL i0 2 ≠ iLast := fun e => by
          have := congr_arg Fin.val e; rw [hi2_val] at this; dsimp [iLast] at this; omega
        have hne3L : rStep hL i0 3 ≠ iLast := fun e => by
          have := congr_arg Fin.val e; rw [hi3_val] at this; dsimp [iLast] at this; omega
        have hne20 : rStep hL i0 2 ≠ i0 := (rStep_ne_self_of_lt hL i0 (by omega) (by omega)).symm
        have hne30 : rStep hL i0 3 ≠ i0 := (rStep_ne_self_of_lt hL i0 (by omega) (by omega)).symm
        have hne21 : rStep hL i0 2 ≠ rStep hL i0 1 := (rStep_ne_of_lt hL i0 (by omega : 1 < 2) (by omega)).symm
        have hne31 : rStep hL i0 3 ≠ rStep hL i0 1 := (rStep_ne_of_lt hL i0 (by omega : 1 < 3) (by omega)).symm
        have hp4_02 : patch4 hL t02 i0 0 2 1 0 = t02 := by
          have hp := patch4_self hL t02 i0
          have hv0 : t02 i0 = 0 := by simp [t02, setTwoQ_first]
          have hv1 : t02 (rStep hL i0 1) = 2 := by simp [t02, setTwoQ_second _ hne01]
          have hv2 : t02 (rStep hL i0 2) = 1 := by
            simp only [t02, setTwoQ, hne20, hne21, ↓reduceIte, s0, hne2L, wB, hi2_val]
          have hv3 : t02 (rStep hL i0 3) = 0 := by
            simp only [t02, setTwoQ, hne30, hne31, ↓reduceIte, s0, hne3L, wB, hi3_val]; rfl
          rwa [hv0, hv1, hv2, hv3] at hp
        have hp4_20 : patch4 hL t02 i0 2 0 1 0 = setTwoQ s0 i0 (rStep hL i0 1) 2 0 := by
          rw [← setTwoQ_patch4_01 hL5 t02 i0 0 2 1 0 2 0, hp4_02]
          exact setTwoQ_setTwoQ s0 i0 (rStep hL i0 1) 0 2 2 0
        have hg7 := hGB7 i0 t02
        rw [hp4_02, hp4_20, h20_zero] at hg7
        exact (mul_eq_zero.mp hg7.symm).resolve_left hq0
      rw [h00_eq, h02_zero, h20_zero] at h0
      have hmul : (2 : ℂ) * ψ s0 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
    rw [hs11, hs20_zero, hs0_zero] at h1
    linear_combination h1
  -- Step 3: Strong induction on `wordWeight s` proves `ψ s = 0` for EVERY `s : Fin L → Fin 3`!
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hall : ∀ (N : ℕ) (s : Fin L → Fin 3), wordWeight s = N → ψ s = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro s hW
      -- Helper: if any open bond (p, p+1) has (0,0), (1,1), (1,2), or (2,2), reduce strictly!
      by_cases h22 : ∃ (p : ℕ) (hp : p + 1 < L), s ⟨p, by omega⟩ = 2 ∧ s ⟨p + 1, hp⟩ = 2
      · rcases h22 with ⟨p, hp, h1, h2⟩
        let ip : Fin L := ⟨p, by omega⟩
        have hstep1 : rStep hL ip 1 = ⟨p + 1, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
        have hself : setTwoQ s ip (rStep hL ip 1) 2 2 = s := by
          have hs := setTwoQ_self s ip (rStep hL ip 1)
          have h2' : s (rStep hL ip 1) = 2 := by rw [hstep1]; exact h2
          rwa [show s ip = 2 from h1, h2'] at hs
        rw [← hself]; exact (hR ip s).2.2.2
      · by_cases h12 : ∃ (p : ℕ) (hp : p + 1 < L), s ⟨p, by omega⟩ = 1 ∧ s ⟨p + 1, hp⟩ = 2
        · rcases h12 with ⟨p, hp, h1, h2⟩
          let ip : Fin L := ⟨p, by omega⟩
          have hstep1 : rStep hL ip 1 = ⟨p + 1, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
          have hself : setTwoQ s ip (rStep hL ip 1) 1 2 = s := by
            have hs := setTwoQ_self s ip (rStep hL ip 1)
            have h2' : s (rStep hL ip 1) = 2 := by rw [hstep1]; exact h2
            rwa [show s ip = 1 from h1, h2'] at hs
          have hred := (hR ip s).2.2.1; rw [hself] at hred
          let s' := setTwoQ s ip (rStep hL ip 1) 2 1
          have hlt : wordWeight s' < N := by
            rw [← hW]
            refine wordWeight_lt_of_first_diff s' s p (by omega) ?_ ?_
            · intro i hi
              have hne1 : i ≠ ip := fun e => by rw [e] at hi; dsimp [ip] at hi; omega
              have hne2 : i ≠ rStep hL ip 1 := fun e => by rw [e, hstep1] at hi; dsimp at hi; omega
              simp [s', setTwoQ, hne1, hne2]
            · change cycRank (s' ip) < cycRank (s ip)
              rw [show s' ip = 2 from setTwoQ_first s ip _ 2 1, h1]; decide
          rw [sub_eq_zero.mp hred]
          exact ih _ hlt s' rfl
        · by_cases h00 : ∃ (p : ℕ) (hp : p + 1 < L), s ⟨p, by omega⟩ = 0 ∧ s ⟨p + 1, hp⟩ = 0
          · rcases h00 with ⟨p, hp, h1, h2⟩
            let ip : Fin L := ⟨p, by omega⟩
            have hstep1 : rStep hL ip 1 = ⟨p + 1, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
            have hne01 : ip ≠ rStep hL ip 1 := by
              intro e; have := congr_arg Fin.val e; rw [hstep1] at this; dsimp [ip] at this; omega
            have hself : setTwoQ s ip (rStep hL ip 1) 0 0 = s := by
              have hs := setTwoQ_self s ip (rStep hL ip 1)
              have h2' : s (rStep hL ip 1) = 0 := by rw [hstep1]; exact h2
              rwa [show s ip = 0 from h1, h2'] at hs
            have hred := (hR ip s).1; rw [hself] at hred
            let s02 := setTwoQ s ip (rStep hL ip 1) 0 2
            let s20 := setTwoQ s ip (rStep hL ip 1) 2 0
            have hlt02 : wordWeight s02 < N := by
              rw [← hW]
              refine wordWeight_lt_of_first_diff s02 s (p + 1) hp ?_ ?_
              · intro i hi
                by_cases hip : i = ip
                · subst hip; rw [show s02 ip = 0 from setTwoQ_first s ip _ 0 2, h1]
                · have hne2 : i ≠ rStep hL ip 1 := fun e => by rw [e, hstep1] at hi; dsimp at hi; omega
                  simp [s02, setTwoQ, hip, hne2]
              · have hs02p1 : s02 ⟨p + 1, hp⟩ = 2 := by rw [← hstep1]; exact setTwoQ_second s hne01 0 2
                rw [hs02p1, h2]; decide
            have hlt20 : wordWeight s20 < N := by
              rw [← hW]
              refine wordWeight_lt_of_first_diff s20 s p (by omega) ?_ ?_
              · intro i hi
                have hne1 : i ≠ ip := fun e => by rw [e] at hi; dsimp [ip] at hi; omega
                have hne2 : i ≠ rStep hL ip 1 := fun e => by rw [e, hstep1] at hi; dsimp at hi; omega
                simp [s20, setTwoQ, hne1, hne2]
              · change cycRank (s20 ip) < cycRank (s ip)
                rw [show s20 ip = 2 from setTwoQ_first s ip _ 2 0, h1]; decide
            have hz02 : ψ s02 = 0 := ih _ hlt02 s02 rfl
            have hz20 : ψ s20 = 0 := ih _ hlt20 s20 rfl
            have hmul : (2 : ℂ) * ψ s = 0 := by linear_combination hred - q * hz02 - hz20
            exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
          · by_cases h11 : ∃ (p : ℕ) (hp : p + 1 < L), s ⟨p, by omega⟩ = 1 ∧ s ⟨p + 1, hp⟩ = 1
            · rcases h11 with ⟨p, hp, h1, h2⟩
              let ip : Fin L := ⟨p, by omega⟩
              have hstep1 : rStep hL ip 1 = ⟨p + 1, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
              have hself : setTwoQ s ip (rStep hL ip 1) 1 1 = s := by
                have hs := setTwoQ_self s ip (rStep hL ip 1)
                have h2' : s (rStep hL ip 1) = 1 := by rw [hstep1]; exact h2
                rwa [show s ip = 1 from h1, h2'] at hs
              have hred := (hR ip s).2.1; rw [hself] at hred
              let s00 := setTwoQ s ip (rStep hL ip 1) 0 0
              let s20 := setTwoQ s ip (rStep hL ip 1) 2 0
              have hlt00 : wordWeight s00 < N := by
                rw [← hW]
                refine wordWeight_lt_of_first_diff s00 s p (by omega) ?_ ?_
                · intro i hi
                  have hne1 : i ≠ ip := fun e => by rw [e] at hi; dsimp [ip] at hi; omega
                  have hne2 : i ≠ rStep hL ip 1 := fun e => by rw [e, hstep1] at hi; dsimp at hi; omega
                  simp [s00, setTwoQ, hne1, hne2]
                · change cycRank (s00 ip) < cycRank (s ip)
                  rw [show s00 ip = 0 from setTwoQ_first s ip _ 0 0, h1]; decide
              have hlt20 : wordWeight s20 < N := by
                rw [← hW]
                refine wordWeight_lt_of_first_diff s20 s p (by omega) ?_ ?_
                · intro i hi
                  have hne1 : i ≠ ip := fun e => by rw [e] at hi; dsimp [ip] at hi; omega
                  have hne2 : i ≠ rStep hL ip 1 := fun e => by rw [e, hstep1] at hi; dsimp at hi; omega
                  simp [s20, setTwoQ, hne1, hne2]
                · change cycRank (s20 ip) < cycRank (s ip)
                  rw [show s20 ip = 2 from setTwoQ_first s ip _ 2 0, h1]; decide
              have hz00 : ψ s00 = 0 := ih _ hlt00 s00 rfl
              have hz20 : ψ s20 = 0 := ih _ hlt20 s20 rfl
              linear_combination hred - hz00 - hz20
            · -- Now s avoids ALL 4 degree-2 LMs {22, 12, 00, 11}! Check if any `2` occurs at `p ≥ 1`!
              push Not at h22 h12 h00 h11
              by_cases h2pos : ∃ (p : ℕ) (hp : p < L), 1 ≤ p ∧ s ⟨p, hp⟩ = 2
              · rcases h2pos with ⟨p, hp, hp1, hsp⟩
                -- Necessarily s (p-1) = 0 (cannot be 1 by h12, cannot be 2 by h22)
                have hprev0 : s ⟨p - 1, by omega⟩ = 0 := by
                  have hne1 : s ⟨p - 1, by omega⟩ ≠ 1 := fun e => by
                    have := h12 (p - 1) (by omega) e
                    exact this (by simpa [show p - 1 + 1 = p by omega] using hsp)
                  have hne2 : s ⟨p - 1, by omega⟩ ≠ 2 := fun e => by
                    have := h22 (p - 1) (by omega) e
                    exact this (by simpa [show p - 1 + 1 = p by omega] using hsp)
                  rcases hfin3 (s ⟨p - 1, by omega⟩) with h | h | h
                  · exact h
                  · exact (hne1 h).elim
                  · exact (hne2 h).elim
                by_cases hp2 : 2 ≤ p
                · -- Inspect s (p-2): cannot be 0 (h00); if 2 => GB[5] (`202=0`); if 1 => GB[4] (`102`)!
                  let ip2 : Fin L := ⟨p - 2, by omega⟩
                  have hst1 : rStep hL ip2 1 = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp [rStep, ip2]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  have hst2 : rStep hL ip2 2 = ⟨p, hp⟩ := Fin.ext (by dsimp [rStep, ip2]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  rcases hfin3 (s ip2) with hs2_0 | hs2_1 | hs2_2
                  · exfalso
                    have := h00 (p - 2) (by omega) hs2_0
                    exact this (by simpa [show p - 2 + 1 = p - 1 by omega] using hprev0)
                  · -- GB[4] on (p-2, p-1, p) = (1, 0, 2): all 3 other terms start with 0 or 2 < 1!
                    have hself : patch3 hL s ip2 1 0 2 = s := by
                      have hp3 := patch3_self hL s ip2
                      rw [hst1, hst2, hs2_1, hprev0, hsp] at hp3; exact hp3
                    have hred := hGB4 ip2 s; rw [hself] at hred
                    have hlt_p3 : ∀ a b c : Fin 3, cycRank a < 2 →
                        wordWeight (patch3 hL s ip2 a b c) < N := by
                      intro a b c ha
                      rw [← hW]
                      refine wordWeight_lt_of_first_diff _ s (p - 2) (by omega) ?_ ?_
                      · intro i hi
                        have hne0 : i ≠ ip2 := fun e => by rw [e] at hi; dsimp [ip2] at hi; omega
                        have hne1 : i ≠ rStep hL ip2 1 := fun e => by rw [e, hst1] at hi; dsimp at hi; omega
                        have hne2 : i ≠ rStep hL ip2 2 := fun e => by rw [e, hst2] at hi; dsimp at hi; omega
                        simp [patch3, hne0, hne1, hne2]
                      · change cycRank (patch3 hL s ip2 a b c ip2) < cycRank (s ip2)
                        simp only [patch3, ↓reduceIte, hs2_1]
                        exact ha
                    have hz1 : ψ (patch3 hL s ip2 0 2 1) = 0 := ih _ (hlt_p3 0 2 1 (by decide)) _ rfl
                    have hz2 : ψ (patch3 hL s ip2 2 0 1) = 0 := ih _ (hlt_p3 2 0 1 (by decide)) _ rfl
                    have hz3 : ψ (patch3 hL s ip2 2 1 0) = 0 := ih _ (hlt_p3 2 1 0 (by decide)) _ rfl
                    have hmul : q * ψ s = 0 := by linear_combination hred + q * hz1 - hz2 + hz3
                    exact (mul_eq_zero.mp hmul).resolve_left hq0
                  · -- GB[5] on (p-2, p-1, p) = (2, 0, 2) ⇒ 0!
                    have hself : patch3 hL s ip2 2 0 2 = s := by
                      have hp3 := patch3_self hL s ip2
                      rw [hst1, hst2, hs2_2, hprev0, hsp] at hp3; exact hp3
                    rw [← hself]; exact hGB5 ip2 s
                · -- p = 1: s 0 = 0, s 1 = 2! Inspect s 2 and s 3!
                  have hp_eq : p = 1 := by omega
                  subst hp_eq
                  have hs0 : s i0 = 0 := hprev0
                  have hs1 : s (rStep hL i0 1) = 2 := by
                    have hst1 : rStep hL i0 1 = ⟨1, hp⟩ := Fin.ext (by dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega))
                    rwa [hst1]
                  rcases hfin3 (s (rStep hL i0 2)) with hs2_0 | hs2_1 | hs2_2
                  · -- (0, 2, 0) at (0, 1, 2) ⇒ GB[6] = 0!
                    have hself : patch3 hL s i0 0 2 0 = s := by
                      have hp3 := patch3_self hL s i0
                      rw [hs0, hs1, hs2_0] at hp3; exact hp3
                    rw [← hself]; exact hGB6 i0 s
                  · -- s 2 = 1 ⇒ s 3 must be 0 (not 1 by h11, not 2 by h12) ⇒ (0,2,1,0) ⇒ GB[7]!
                    have hst2 : rStep hL i0 2 = ⟨2, by omega⟩ := Fin.ext (by dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega))
                    have hst3 : rStep hL i0 3 = ⟨3, by omega⟩ := Fin.ext (by dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega))
                    have hs3_0 : s (rStep hL i0 3) = 0 := by
                      have hne1 : s ⟨3, by omega⟩ ≠ 1 := fun e => h11 2 (by omega) (by rwa [← hst2]) e
                      have hne2 : s ⟨3, by omega⟩ ≠ 2 := fun e => h12 2 (by omega) (by rwa [← hst2]) e
                      rw [hst3]
                      rcases hfin3 (s ⟨3, by omega⟩) with h | h | h
                      · exact h
                      · exact (hne1 h).elim
                      · exact (hne2 h).elim
                    have hself : patch4 hL s i0 0 2 1 0 = s := by
                      have hp4 := patch4_self hL s i0
                      rw [hs0, hs1, hs2_1, hs3_0] at hp4; exact hp4
                    have hg7 := hGB7 i0 s; rw [hself] at hg7
                    let s' := patch4 hL s i0 2 0 1 0
                    have hlt : wordWeight s' < N := by
                      rw [← hW]
                      refine wordWeight_lt_of_first_diff s' s 0 hL (fun _ hi => by omega) ?_
                      change cycRank (s' i0) < cycRank (s i0)
                      simp [s', patch4, hs0, cycRank]
                    have hz' : ψ s' = 0 := ih _ hlt s' rfl
                    rw [hz'] at hg7
                    exact (mul_eq_zero.mp hg7.symm).resolve_left hq0
                  · -- (2, 2) at (1, 2) contradicts h22!
                    exfalso
                    have hst2 : rStep hL i0 2 = ⟨2, by omega⟩ := Fin.ext (by dsimp [rStep, i0]; exact Nat.mod_eq_of_lt (by omega))
                    rw [hst2] at hs2_2
                    exact h22 1 (by omega) hsp hs2_2
              · -- NO `2` at any `p ≥ 1`, and NO `00` or `11` anywhere ⇒ s ∈ {wA, wB, wC, wD}!
                push Not at h2pos
                have halt : ∀ (k : ℕ) (hk : k < L), 1 ≤ k →
                    (s ⟨1, by omega⟩ = 0 → s ⟨k, hk⟩ = if k % 2 = 1 then 0 else 1) ∧
                    (s ⟨1, by omega⟩ = 1 → s ⟨k, hk⟩ = if k % 2 = 1 then 1 else 0) := by
                  intro k
                  induction k with
                  | zero => intro _ h1; omega
                  | succ k ihk =>
                    intro hk hk1
                    by_cases hk0 : k = 0
                    · subst hk0; constructor <;> intro h <;> simpa using h
                    · have ih' := ihk (by omega) (by omega)
                      have hne2 : s ⟨k + 1, hk⟩ ≠ 2 := h2pos (k + 1) hk (by omega)
                      have hc : s ⟨k + 1, hk⟩ = 0 ∨ s ⟨k + 1, hk⟩ = 1 := by
                        rcases hfin3 (s ⟨k + 1, hk⟩) with h | h | h
                        · exact Or.inl h
                        · exact Or.inr h
                        · exact (hne2 h).elim
                      constructor
                      · intro hs1
                        have hprev := ih'.1 hs1
                        by_cases hp : k % 2 = 1
                        · simp only [hp, ↓reduceIte] at hprev
                          have hne0 : s ⟨k + 1, hk⟩ ≠ 0 := h00 k hk hprev
                          have h1v : s ⟨k + 1, hk⟩ = 1 := hc.resolve_left hne0
                          rw [h1v]; simp [show (k + 1) % 2 ≠ 1 by omega]
                        · simp only [hp, ↓reduceIte] at hprev
                          have hne1 : s ⟨k + 1, hk⟩ ≠ 1 := h11 k hk hprev
                          have h0v : s ⟨k + 1, hk⟩ = 0 := hc.resolve_right hne1
                          rw [h0v]; simp [show (k + 1) % 2 = 1 by omega]
                      · intro hs1
                        have hprev := ih'.2 hs1
                        by_cases hp : k % 2 = 1
                        · simp only [hp, ↓reduceIte] at hprev
                          have hne1 : s ⟨k + 1, hk⟩ ≠ 1 := h11 k hk hprev
                          have h0v : s ⟨k + 1, hk⟩ = 0 := hc.resolve_right hne1
                          rw [h0v]; simp [show (k + 1) % 2 ≠ 1 by omega]
                        · simp only [hp, ↓reduceIte] at hprev
                          have hne0 : s ⟨k + 1, hk⟩ ≠ 0 := h00 k hk hprev
                          have h1v : s ⟨k + 1, hk⟩ = 1 := hc.resolve_left hne0
                          rw [h1v]; simp [show (k + 1) % 2 = 1 by omega]
                have hs1_ne2 : s ⟨1, by omega⟩ ≠ 2 := h2pos 1 (by omega) (by omega)
                have hs1_c : s ⟨1, by omega⟩ = 0 ∨ s ⟨1, by omega⟩ = 1 := by
                  rcases hfin3 (s ⟨1, by omega⟩) with h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact (hs1_ne2 h).elim
                rcases hfin3 (s ⟨0, hL⟩) with h0v | h0v | h0v <;> rcases hs1_c with h1v | h1v
                · exact (h00 0 (by omega) h0v h1v).elim
                · have heq : s = wA := by
                    funext ⟨k, hk⟩; by_cases hk0 : k = 0
                    · subst hk0; simp [wA, h0v]
                    · have h := (halt k hk (by omega)).2 h1v
                      simp only [wA, h]
                      by_cases hp : k % 2 = 0 <;> simp [hp, show k % 2 = 1 ↔ k % 2 ≠ 0 by omega]
                  rw [heq]; exact hwA_zero
                · have heq : s = wB := by
                    funext ⟨k, hk⟩; by_cases hk0 : k = 0
                    · subst hk0; simp [wB, h0v]
                    · have h := (halt k hk (by omega)).1 h1v
                      simp only [wB, h]
                      by_cases hp : k % 2 = 0 <;> simp [hp, show k % 2 = 1 ↔ k % 2 ≠ 0 by omega]
                  rw [heq]; exact hwB_zero
                · exact (h11 0 (by omega) h0v h1v).elim
                · have heq : s = wC := by
                    funext ⟨k, hk⟩; by_cases hk0 : k = 0
                    · subst hk0; simp [wC, h0v]
                    · simpa [wC, hk0] using (halt k hk (by omega)).1 h1v
                  rw [heq]; exact hwC_zero
                · have heq : s = wD := by
                    funext ⟨k, hk⟩; by_cases hk0 : k = 0
                    · subst hk0; simp [wD, h0v]
                    · simpa [wD, hk0] using (halt k hk (by omega)).2 h1v
                  rw [heq]; exact hwD_zero
  exact hψ (funext fun s => hall (wordWeight s) s rfl)

/-- **Exact Universal Cyclotomic Holonomy Theorem (Qutrit Rank 4)**:
    For every `q ∈ ℂ \ {0, 1, -1}` and every odd `L ≥ 5`, `hQutritRank4Cyc q` is
    1D periodic frustration-free on the ring of length `L` if and only if `q ^ L = 1`. -/
theorem isFF1DPeriodicQ_hQutritRank4Cyc_odd_iff {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) {L : ℕ}
    (hL5 : 5 ≤ L) (hodd : L % 2 = 1) :
    IsFF1DPeriodicQ (hQutritRank4Cyc q) L ↔ q ^ L = 1 := by
  constructor
  · intro hff
    by_contra hne
    exact not_isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_ne_one hq0 hq1 hqm1 hL5 hodd hne hff
  · exact isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_eq_one hL5 hodd


/-! ### Part 3: Flagship Qutrit (`d = 3`) Rank-4 Periodic Lower Bounds (`≥ 7`) & Separations -/

/-- **Theorem (Qutrit Rank-4 1D Periodic Cutoff Lower Bound `≥ 7` & Open-vs-Periodic Separation)**:
    Upgrades the qutrit rank-4 (`dim K = 5`) periodic lower bound from `≥ 5` to **`≥ 7`** via
    the genuinely complex cyclotomic interaction `hQutritRank4Cyc (exp(2πi / 5))`, strictly
    separating rank-4 periodic from rank-5 periodic (`= 5`) while remaining 1D open FF for EVERY `L`. -/
theorem qutrit_rank_four_1d_periodic_lower_7 :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 4 ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 6 → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h 7 := by
  refine ⟨hQutritRank4Cyc (zetaC 5), hQutritRank4Cyc_posSemidef _,
    finrank_rowSpaceQ_hQutritRank4Cyc _, isFF1DOpenQ_hQutritRank4Cyc_all _, ?_, ?_⟩
  · intro L h2 h6
    interval_cases L
    · exact isFF1DPeriodicQ_hQutritRank4Cyc_even _ (by omega) (by decide)
    · exact isFF1DPeriodicQ_hQutritRank4Cyc_3 _
    · exact isFF1DPeriodicQ_hQutritRank4Cyc_even _ (by omega) (by decide)
    · exact isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_eq_one (by omega) (by decide)
        ((zetaC_pow_eq_one_iff (by decide) 5).mpr dvd_rfl)
    · exact isFF1DPeriodicQ_hQutritRank4Cyc_even _ (by omega) (by decide)
  · exact not_isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_ne_one
      (zetaC_ne_zero 5) (zetaC_ne_one (by decide)) (zetaC_ne_neg_one (by decide))
      (by omega) (by decide) (mt (zetaC_pow_eq_one_iff (by decide) 7).mp (by decide))

/-- **Corollary (Qutrit Rank-4 2D Periodic Cutoff Lower Bound `≥ 7`)**. -/
theorem qutrit_rank_four_2d_periodic_lower_7 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧
      Module.finrank ℂ (rowSpaceQ hH) = 4 ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 6 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 7 := by
  obtain ⟨h, hpsd, hrk, _, hff, hfr⟩ := qutrit_rank_four_1d_periodic_lower_7
  exact ⟨h, 0, hpsd, Matrix.PosSemidef.zero, hrk,
    fun L h2 h6 => (isFF2DPeriodicQ_zeroV_iff h h2).mpr (hff L h2 h6),
    fun h2d => hfr ((isFF2DPeriodicQ_zeroV_iff h (by omega)).mp h2d)⟩

/-- **Theorem (Strict Quantum Non-Divisibility at Qutrit Rank 4)**:
    Unlike classical diagonal periodic Hamiltonians (which satisfy `a ∣ b → FF(a) → FF(b)` by
    `PU2.ClassicalPeriodic`), `hQutritRank4Cyc (exp(2πi / 5))` is 1D periodic FF at `L = 3` yet
    1D periodic frustrated at `L = 9`. -/
theorem qutrit_rank_four_periodic_non_divisibility :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 4 ∧
      IsFF1DPeriodicQ h 3 ∧ ¬ IsFF1DPeriodicQ h 9 := by
  refine ⟨hQutritRank4Cyc (zetaC 5), hQutritRank4Cyc_posSemidef _,
    finrank_rowSpaceQ_hQutritRank4Cyc _, isFF1DPeriodicQ_hQutritRank4Cyc_3 _, ?_⟩
  exact not_isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_ne_one
    (zetaC_ne_zero 5) (zetaC_ne_one (by decide)) (zetaC_ne_neg_one (by decide))
    (by omega) (by decide) (mt (zetaC_pow_eq_one_iff (by decide) 9).mp (by decide))

/-- **Theorem (Infinite Cyclotomic Periodic Spectrum Family at Qutrit Rank 4)**:
    For EVERY integer `p ≥ 3` (in particular every odd prime `p ≥ 5`), `hQutritRank4Cyc (zetaC p)`
    is a rank-4 PSD qutrit interaction that is open FF for all `L ≥ 0`, periodic FF for all even
    `L ≥ 2`, `L = 3`, and every multiple of `p`, yet periodic frustrated for EVERY odd `L ≥ 5` not
    divisible by `p`. -/
theorem qutrit_rank_four_periodic_exact_spectrum {p : ℕ} (hp3 : 3 ≤ p) :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 4 ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ L % 2 = 0 ∨ L = 3 ∨ p ∣ L)) := by
  refine ⟨hQutritRank4Cyc (zetaC p), hQutritRank4Cyc_posSemidef _,
    finrank_rowSpaceQ_hQutritRank4Cyc _, isFF1DOpenQ_hQutritRank4Cyc_all _, fun L hL2 => ?_⟩
  by_cases hev : L % 2 = 0
  · simp [hev, isFF1DPeriodicQ_hQutritRank4Cyc_even _ hL2 hev]
  · have hodd : L % 2 = 1 := by omega
    by_cases h3 : L = 3
    · subst h3; simp [isFF1DPeriodicQ_hQutritRank4Cyc_3]
    · have hL5 : 5 ≤ L := by omega
      rw [isFF1DPeriodicQ_hQutritRank4Cyc_odd_iff (zetaC_ne_zero p)
        (zetaC_ne_one (by omega)) (zetaC_ne_neg_one (by omega)) hL5 hodd,
        zetaC_pow_eq_one_iff (by omega) L]
      simp [hev, h3]


/-! ### Part 4: Arbitrary-`d` Superlinear `Ω(d log d)` 1D & 2D Periodic Lower Bounds -/

/-- Block-diagonal direct sum of `k` two-qutrit operators `hs : Fin k → TwoQuditOp 3` embedded
    into `TwoQuditOp d` (`3 * k ≤ d`), penalizing every cross-block pair and every unused padding
    state `≥ 3 * k` by the diagonal identity penalty. -/
def blockDirectSum3Op (d k : ℕ) (hs : Fin k → TwoQuditOp 3) : TwoQuditOp d :=
  Matrix.of fun p q =>
    if hp1 : p.1.val < 3 * k then
      if hp2 : p.2.val < 3 * k then
        if hsame : p.1.val / 3 = p.2.val / 3 then
          if hq1 : q.1.val < 3 * k then
            if hq2 : q.2.val < 3 * k then
              if hqs1 : q.1.val / 3 = p.1.val / 3 then
                if hqs2 : q.2.val / 3 = p.1.val / 3 then
                  hs ⟨p.1.val / 3, by omega⟩
                    (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩)
                    (⟨q.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val % 3, Nat.mod_lt _ (by decide)⟩)
                else 0
              else 0
            else 0
          else 0
        else if p = q then 1 else 0
      else if p = q then 1 else 0
    else if p = q then 1 else 0

/-- Vertical block-locking diagonal interaction penalizing all vertical cross-block pairs and
    padding states (`≥ 3 * k`), nonzero whenever `2 ≤ k` (or `3 * k < d`). -/
def blockLockVertOp (d k : ℕ) : TwoQuditOp d :=
  diagOpQ fun a b => decide (a.val < 3 * k ∧ b.val < 3 * k ∧ a.val / 3 = b.val / 3)

lemma blockLockVertOp_posSemidef (d k : ℕ) : (blockLockVertOp d k).PosSemidef :=
  posSemidef_diagOpQ _

lemma blockLockVertOp_ne_zero {d k : ℕ} (hk : 2 ≤ k) (h3k : 3 * k ≤ d) :
    blockLockVertOp d k ≠ 0 := by
  intro h0
  have hentry := congr_fun (congr_fun h0 (⟨0, by omega⟩, ⟨3, by omega⟩)) (⟨0, by omega⟩, ⟨3, by omega⟩)
  simp [blockLockVertOp, diagOpQ] at hentry

/-- Exact embedding of a single-block qutrit vector into `Fin d`. -/
def embedBlock {d k : ℕ} (h3k : 3 * k ≤ d) (j : Fin k) (a : Fin 3) : Fin d :=
  ⟨3 * j.val + a.val, by have := j.isLt; have := a.isLt; omega⟩

private lemma embedBlock_div {d k : ℕ} (h3k : 3 * k ≤ d) (j : Fin k) (a : Fin 3) :
    (embedBlock h3k j a).val / 3 = j.val := by
  dsimp [embedBlock]; have := a.isLt; omega

private lemma embedBlock_mod {d k : ℕ} (h3k : 3 * k ≤ d) (j : Fin k) (a : Fin 3) :
    (embedBlock h3k j a).val % 3 = a.val := by
  dsimp [embedBlock]; have := a.isLt; omega

private lemma embedBlock_lt {d k : ℕ} (h3k : 3 * k ≤ d) (j : Fin k) (a : Fin 3) :
    (embedBlock h3k j a).val < 3 * k := by
  dsimp [embedBlock]; have := j.isLt; have := a.isLt; omega

private lemma embedBlock_inj {d k : ℕ} (h3k : 3 * k ≤ d) {j₁ j₂ : Fin k} {a₁ a₂ : Fin 3}
    (h : embedBlock h3k j₁ a₁ = embedBlock h3k j₂ a₂) : j₁ = j₂ ∧ a₁ = a₂ := by
  have hv := congr_arg Fin.val h; dsimp [embedBlock] at hv
  have ha1 := a₁.isLt; have ha2 := a₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- `blockDirectSum3Op d k hs` is positive-semidefinite whenever every block `hs j` is PSD. -/
lemma blockDirectSum3Op_posSemidef {d k : ℕ} (h3k : 3 * k ≤ d) (hs : Fin k → TwoQuditOp 3)
    (hpsd : ∀ j : Fin k, (hs j).PosSemidef) :
    (blockDirectSum3Op d k hs).PosSemidef := by
  -- Express blockDirectSum3Op as ∑_j P_j (hs j) P_jᴴ + diagonal penalty!
  let liftOp (j : Fin k) : TwoQuditOp d :=
    let E : Matrix (Fin d × Fin d) (Fin 3 × Fin 3) ℂ :=
      Matrix.of fun p a => if p = (embedBlock h3k j a.1, embedBlock h3k j a.2) then 1 else 0
    E * hs j * Eᴴ
  let penOp : TwoQuditOp d :=
    diagOpQ fun a b => decide (a.val < 3 * k ∧ b.val < 3 * k ∧ a.val / 3 = b.val / 3)
  have hEq : blockDirectSum3Op d k hs = (∑ j : Fin k, liftOp j) + penOp := by
    ext p q
    simp only [Matrix.add_apply, Matrix.sum_apply, blockDirectSum3Op, Matrix.of_apply,
      penOp, diagOpQ, Matrix.diagonal_apply, liftOp, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hlift_eval : ∀ j : Fin k,
        (∑ x : Fin 3 × Fin 3,
          (∑ y : Fin 3 × Fin 3,
            (if p = (embedBlock h3k j y.1, embedBlock h3k j y.2) then (1 : ℂ) else 0) * hs j y x) *
          star (if q = (embedBlock h3k j x.1, embedBlock h3k j x.2) then (1 : ℂ) else 0)) =
        if hp : p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = j.val ∧ p.2.val / 3 = j.val ∧
                q.1.val < 3 * k ∧ q.2.val < 3 * k ∧ q.1.val / 3 = j.val ∧ q.2.val / 3 = j.val then
          hs j (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩)
               (⟨q.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val % 3, Nat.mod_lt _ (by decide)⟩)
        else 0 := by
      intro j
      by_cases hp : p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = j.val ∧ p.2.val / 3 = j.val ∧
                    q.1.val < 3 * k ∧ q.2.val < 3 * k ∧ q.1.val / 3 = j.val ∧ q.2.val / 3 = j.val
      · rw [dite_eq_left_of_eq_true (eq_true hp)]
        let yp : Fin 3 × Fin 3 := (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩)
        let xq : Fin 3 × Fin 3 := (⟨q.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val % 3, Nat.mod_lt _ (by decide)⟩)
        have hpeq : p = (embedBlock h3k j yp.1, embedBlock h3k j yp.2) := by
          ext <;> simp [embedBlock, yp] <;> omega
        have hqeq : q = (embedBlock h3k j xq.1, embedBlock h3k j xq.2) := by
          ext <;> simp [embedBlock, xq] <;> omega
        rw [Finset.sum_eq_single xq]
        · rw [Finset.sum_eq_single yp]
          · simp only [← hpeq, ← hqeq, ↓reduceIte, one_mul, star_one, mul_one]; rfl
          · intro y _ hy
            have hne : p ≠ (embedBlock h3k j y.1, embedBlock h3k j y.2) := fun e => by
              rw [hpeq] at e
              have h1 := (embedBlock_inj h3k (congr_arg Prod.fst e)).2
              have h2 := (embedBlock_inj h3k (congr_arg Prod.snd e)).2
              exact hy (Prod.ext h1.symm h2.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx
          have hne : q ≠ (embedBlock h3k j x.1, embedBlock h3k j x.2) := fun e => by
            rw [hqeq] at e
            have h1 := (embedBlock_inj h3k (congr_arg Prod.fst e)).2
            have h2 := (embedBlock_inj h3k (congr_arg Prod.snd e)).2
            exact hx (Prod.ext h1.symm h2.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hp, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hqx : q = (embedBlock h3k j x.1, embedBlock h3k j x.2)
        · have hterm : (∑ y : Fin 3 × Fin 3,
              (if p = (embedBlock h3k j y.1, embedBlock h3k j y.2) then (1 : ℂ) else 0) * hs j y x) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hpy : p = (embedBlock h3k j y.1, embedBlock h3k j y.2)
            · exfalso; apply hp
              rw [hpy, hqx]
              exact ⟨embedBlock_lt h3k j y.1, embedBlock_lt h3k j y.2,
                embedBlock_div h3k j y.1, embedBlock_div h3k j y.2,
                embedBlock_lt h3k j x.1, embedBlock_lt h3k j x.2,
                embedBlock_div h3k j x.1, embedBlock_div h3k j x.2⟩
            · simp [hpy]
          rw [hterm, zero_mul]
        · simp [hqx]
    simp_rw [hlift_eval]
    by_cases hvalid : p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = p.2.val / 3
    · rcases hvalid with ⟨hp1, hp2, hsame⟩
      have hpen : (if p = q then if decide (p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = p.2.val / 3) = true then (0 : ℂ) else 1 else 0) = 0 := by
        simp [hp1, hp2, hsame]
      rw [hpen, add_zero]
      let jp : Fin k := ⟨p.1.val / 3, by omega⟩
      rw [Finset.sum_eq_single jp]
      · dsimp only [jp]
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first | rfl | (exfalso; omega)
      · intro j _ hj
        have hnot : ¬ (p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = j.val ∧ p.2.val / 3 = j.val ∧
            q.1.val < 3 * k ∧ q.2.val < 3 * k ∧ q.1.val / 3 = j.val ∧ q.2.val / 3 = j.val) :=
          fun h => hj (Fin.ext h.2.2.1.symm)
        simp only [hnot, ↓reduceDIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hsum0 : (∑ j : Fin k,
          if hp : p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = j.val ∧ p.2.val / 3 = j.val ∧
                  q.1.val < 3 * k ∧ q.2.val < 3 * k ∧ q.1.val / 3 = j.val ∧ q.2.val / 3 = j.val then
            hs j (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩)
                 (⟨q.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val % 3, Nat.mod_lt _ (by decide)⟩)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = j.val ∧ p.2.val / 3 = j.val ∧
            q.1.val < 3 * k ∧ q.2.val < 3 * k ∧ q.1.val / 3 = j.val ∧ q.2.val / 3 = j.val) :=
          fun h => hvalid ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.1.symm⟩
        simp only [hnot, ↓reduceDIte]
      rw [hsum0, zero_add]
      have hdec : decide (p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = p.2.val / 3) = false :=
        decide_eq_false hvalid
      rw [hdec]
      by_cases hp1 : p.1.val < 3 * k
      · by_cases hp2 : p.2.val < 3 * k
        · have hne : p.1.val / 3 ≠ p.2.val / 3 := fun e => hvalid ⟨hp1, hp2, e⟩
          simp [hp1, hp2, hne]
        · simp [hp1, hp2]
      · simp [hp1]
  rw [hEq]
  have hsum_psd : ∀ s : Finset (Fin k), (∑ j ∈ s, liftOp j).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Matrix.PosSemidef.mul_mul_conjTranspose_same (hpsd a) _).add ih
  exact (hsum_psd Finset.univ).add (posSemidef_diagOpQ _)

/-- Exact kernel characterization for `blockDirectSum3Op d k hs`. -/
lemma mem_opKerQ_blockDirectSum3Op_iff {d k : ℕ} (h3k : 3 * k ≤ d) (hs : Fin k → TwoQuditOp 3)
    (v : TwoQudit d) :
    v ∈ opKerQ (blockDirectSum3Op d k hs) ↔
      (∀ p : Fin d × Fin d, ¬ (p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = p.2.val / 3) → v p = 0) ∧
      (∀ j : Fin k, (fun a : Fin 3 × Fin 3 => v (embedBlock h3k j a.1, embedBlock h3k j a.2)) ∈ opKerQ (hs j)) := by
  change blockDirectSum3Op d k hs *ᵥ v = 0 ↔ _
  have hmul : ∀ p : Fin d × Fin d,
      (blockDirectSum3Op d k hs *ᵥ v) p =
        if hp : p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = p.2.val / 3 then
          (hs ⟨p.1.val / 3, by omega⟩ *ᵥ
            (fun a : Fin 3 × Fin 3 => v (embedBlock h3k ⟨p.1.val / 3, by omega⟩ a.1,
                                         embedBlock h3k ⟨p.1.val / 3, by omega⟩ a.2)))
            (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩)
        else v p := by
    intro p
    simp only [Matrix.mulVec, dotProduct, blockDirectSum3Op, Matrix.of_apply]
    by_cases hp : p.1.val < 3 * k ∧ p.2.val < 3 * k ∧ p.1.val / 3 = p.2.val / 3
    · rw [dite_eq_left_of_eq_true (eq_true hp)]
      rcases hp with ⟨hp1, hp2, hsame⟩
      let j : Fin k := ⟨p.1.val / 3, by omega⟩
      let f : Fin 3 × Fin 3 → Fin d × Fin d := fun a => (embedBlock h3k j a.1, embedBlock h3k j a.2)
      have hfinj : Function.Injective f := fun a b h => by
        have h1 := (embedBlock_inj h3k (congr_arg Prod.fst h)).2
        have h2 := (embedBlock_inj h3k (congr_arg Prod.snd h)).2
        exact Prod.ext h1 h2
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hfinj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hq1 : (f a).1.val < 3 * k := embedBlock_lt h3k j a.1
        have hq2 : (f a).2.val < 3 * k := embedBlock_lt h3k j a.2
        have hqs1 : (f a).1.val / 3 = p.1.val / 3 := embedBlock_div h3k j a.1
        have hqs2 : (f a).2.val / 3 = p.1.val / 3 := embedBlock_div h3k j a.2
        have hm1 : (⟨(f a).1.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a.1 :=
          Fin.ext (embedBlock_mod h3k j a.1)
        have hm2 : (⟨(f a).2.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a.2 :=
          Fin.ext (embedBlock_mod h3k j a.2)
        rw [dite_eq_left_of_eq_true (eq_true hp1), dite_eq_left_of_eq_true (eq_true hp2),
            dite_eq_left_of_eq_true (eq_true hsame), dite_eq_left_of_eq_true (eq_true hq1),
            dite_eq_left_of_eq_true (eq_true hq2), dite_eq_left_of_eq_true (eq_true hqs1),
            dite_eq_left_of_eq_true (eq_true hqs2), hm1, hm2]
      · intro q _ hq
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hq
        have hnot : ¬ (q.1.val < 3 * k ∧ q.2.val < 3 * k ∧ q.1.val / 3 = p.1.val / 3 ∧ q.2.val / 3 = p.1.val / 3) := by
          rintro ⟨hq1, hq2, hqs1, hqs2⟩
          apply hq (⟨q.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val % 3, Nat.mod_lt _ (by decide)⟩)
          ext <;> simp [f, embedBlock, j] <;> omega
        rw [dite_eq_left_of_eq_true (eq_true hp1), dite_eq_left_of_eq_true (eq_true hp2),
            dite_eq_left_of_eq_true (eq_true hsame)]
        split_ifs with hq1 hq2 hqs1 hqs2
        · exact (hnot ⟨hq1, hq2, hqs1, hqs2⟩).elim
        · simp
        · simp
        · simp
        · simp
    · rw [dite_eq_right_of_eq_false (eq_false hp)]
      rw [Finset.sum_eq_single p]
      · by_cases hp1 : p.1.val < 3 * k
        · by_cases hp2 : p.2.val < 3 * k
          · have hne : p.1.val / 3 ≠ p.2.val / 3 := fun e => hp ⟨hp1, hp2, e⟩
            simp [hp1, hp2, hne]
          · simp [hp1, hp2]
        · simp [hp1]
      · intro q _ hqp
        by_cases hp1 : p.1.val < 3 * k
        · by_cases hp2 : p.2.val < 3 * k
          · have hne : p.1.val / 3 ≠ p.2.val / 3 := fun e => hp ⟨hp1, hp2, e⟩
            simp [hp1, hp2, hne, hqp.symm]
          · simp [hp1, hp2, hqp.symm]
        · simp [hp1, hqp.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro h0
    refine ⟨fun p hnot => ?_, fun j => ?_⟩
    · have hp := congr_fun h0 p; rw [hmul p] at hp; simp only [hnot, ↓reduceDIte] at hp; exact hp
    · rw [opKerQ, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨a, b⟩
      have hp := congr_fun h0 (embedBlock h3k j a, embedBlock h3k j b)
      have hvalid : (embedBlock h3k j a).val < 3 * k ∧ (embedBlock h3k j b).val < 3 * k ∧
          (embedBlock h3k j a).val / 3 = (embedBlock h3k j b).val / 3 :=
        ⟨embedBlock_lt h3k j a, embedBlock_lt h3k j b,
          (embedBlock_div h3k j a).trans (embedBlock_div h3k j b).symm⟩
      rw [hmul, dite_eq_left_of_eq_true (eq_true hvalid)] at hp
      have hj : (⟨(embedBlock h3k j a).val / 3, by omega⟩ : Fin k) = j :=
        Fin.ext (embedBlock_div h3k j a)
      have ha : (⟨(embedBlock h3k j a).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a :=
        Fin.ext (embedBlock_mod h3k j a)
      have hb : (⟨(embedBlock h3k j b).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = b :=
        Fin.ext (embedBlock_mod h3k j b)
      simpa [hj, ha, hb] using hp
  · rintro ⟨hbad, hblocks⟩
    ext p
    rw [hmul p]
    split_ifs with hp
    · have hj := hblocks ⟨p.1.val / 3, by omega⟩
      exact congr_fun hj (⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩)
    · exact hbad p hp

/-- **Exact Block Direct-Sum 1D Periodic Characterization**:
    For any `k` two-qutrit interactions `hs : Fin k → TwoQuditOp 3` embedded block-diagonally into
    `Fin d` (`3 * k ≤ d`), `blockDirectSum3Op d k hs` is 1D periodic FF at `L ≥ 2` if and only if
    at least one block `hs j` is 1D periodic FF at `L`. -/
theorem isFF1DPeriodicQ_blockDirectSum3Op_iff {d k : ℕ} (h3k : 3 * k ≤ d)
    (hs : Fin k → TwoQuditOp 3) {L : ℕ} (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (blockDirectSum3Op d k hs) L ↔ ∃ j : Fin k, IsFF1DPeriodicQ (hs j) L := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    have hex : ∃ s₀ : Fin L → Fin d, ψ s₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨s₀, hs₀⟩
    -- Every adjacent pair in s₀ must lie in the same block `< 3 * k`!
    have hadj : ∀ i : Fin L, (s₀ i).val < 3 * k ∧ (s₀ (rStep hLpos i 1)).val < 3 * k ∧
        (s₀ i).val / 3 = (s₀ (rStep hLpos i 1)).val / 3 := by
      intro i
      have hne : i ≠ rStep hLpos i 1 := rStep_ne_self_of_lt hLpos i (by omega) (by omega)
      have hker := ((applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne ψ).mp (hsat i)) s₀
      have hbad := ((mem_opKerQ_blockDirectSum3Op_iff h3k hs _).mp hker).1 (s₀ i, s₀ (rStep hLpos i 1))
      by_contra hnot
      exact hs₀ (by simpa [sliceQ, setTwoQ_self] using hbad hnot)
    let j0 : Fin k := ⟨(s₀ ⟨0, hLpos⟩).val / 3, by have := (hadj ⟨0, hLpos⟩).1; omega⟩
    have hs0_block : ∀ i : Fin L, (s₀ i).val < 3 * k ∧ (s₀ i).val / 3 = j0.val := by
      intro ⟨iv, hiv⟩
      induction iv with
      | zero => exact ⟨(hadj ⟨0, hLpos⟩).1, rfl⟩
      | succ n ih =>
        have hprev := ih (by omega)
        have hst := hadj ⟨n, by omega⟩
        have hstep : rStep hLpos ⟨n, by omega⟩ 1 = ⟨n + 1, hiv⟩ := Fin.ext (Nat.mod_eq_of_lt hiv)
        rw [hstep] at hst
        exact ⟨hst.2.1, hst.2.2.symm.trans hprev.2⟩
    let φ : QState 3 (Fin L) := fun t => ψ (fun i => embedBlock h3k j0 (t i))
    have hφ : φ ≠ 0 := by
      intro h0; apply hs₀
      let t₀ : Fin L → Fin 3 := fun i => ⟨(s₀ i).val % 3, Nat.mod_lt _ (by decide)⟩
      have h1 := congr_fun h0 t₀
      have heq : (fun i => embedBlock h3k j0 (t₀ i)) = s₀ := by
        ext i; dsimp [embedBlock, t₀]; have := (hs0_block i).2; omega
      simpa [φ, heq] using h1
    refine ⟨j0, φ, hφ, fun i => ?_⟩
    have hne : i ≠ rStep hLpos i 1 := rStep_ne_self_of_lt hLpos i (by omega) (by omega)
    change applyTwoSiteQ (hs j0) i (rStep hLpos i 1) φ = 0
    rw [applyTwoSiteQ_eq_zero_iff (hs j0) hne]
    intro t
    have hker := ((applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne ψ).mp (hsat i))
      (fun x => embedBlock h3k j0 (t x))
    have hblk := ((mem_opKerQ_blockDirectSum3Op_iff h3k hs _).mp hker).2 j0
    have hslice : sliceQ φ i (rStep hLpos i 1) t =
        (fun a : Fin 3 × Fin 3 =>
          sliceQ ψ i (rStep hLpos i 1) (fun x => embedBlock h3k j0 (t x))
            (embedBlock h3k j0 a.1, embedBlock h3k j0 a.2)) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; funext x; simp only [setTwoQ]; split_ifs <;> rfl
    rw [hslice]; exact hblk
  · rintro ⟨j, φ, hφ, hsat⟩
    have hex : ∃ t₀ : Fin L → Fin 3, φ t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (funext hall)
    rcases hex with ⟨t₀, ht₀⟩
    let ψ : QState d (Fin L) := fun s =>
      if ∀ x : Fin L, (s x).val < 3 * k ∧ (s x).val / 3 = j.val then
        φ (fun x => ⟨(s x).val % 3, Nat.mod_lt _ (by decide)⟩)
      else 0
    have hψ : ψ ≠ 0 := by
      intro h0; apply ht₀
      have h1 := congr_fun h0 (fun x => embedBlock h3k j (t₀ x))
      have hcond : ∀ x : Fin L, (embedBlock h3k j (t₀ x)).val < 3 * k ∧
          (embedBlock h3k j (t₀ x)).val / 3 = j.val :=
        fun x => ⟨embedBlock_lt h3k j _, embedBlock_div h3k j _⟩
      have hmod : (fun x : Fin L => (⟨(embedBlock h3k j (t₀ x)).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) = t₀ := by
        ext x; exact embedBlock_mod h3k j (t₀ x)
      simpa [ψ, hcond, hmod] using h1
    refine ⟨ψ, hψ, fun i => ?_⟩
    have hne : i ≠ rStep hLpos i 1 := rStep_ne_self_of_lt hLpos i (by omega) (by omega)
    change applyTwoSiteQ (blockDirectSum3Op d k hs) i (rStep hLpos i 1) ψ = 0
    rw [applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne]
    intro t
    rw [mem_opKerQ_blockDirectSum3Op_iff h3k hs]
    refine ⟨fun ⟨a, b⟩ hnot => ?_, fun j' => ?_⟩
    · simp only [sliceQ, ψ]
      have hno : ¬ ∀ x : Fin L, (setTwoQ t i (rStep hLpos i 1) a b x).val < 3 * k ∧
          (setTwoQ t i (rStep hLpos i 1) a b x).val / 3 = j.val := by
        intro hall
        have ha := hall i; rw [setTwoQ_first] at ha
        have hb := hall (rStep hLpos i 1); rw [setTwoQ_second t hne] at hb
        exact hnot ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩
      simp only [hno, ↓reduceIte]
    · by_cases hjj : j' = j
      · subst j'
        by_cases hrest : ∀ x : Fin L, x ≠ i → x ≠ rStep hLpos i 1 →
            (t x).val < 3 * k ∧ (t x).val / 3 = j.val
        · have hker := ((applyTwoSiteQ_eq_zero_iff (hs j) hne φ).mp (hsat i))
            (fun x => ⟨(t x).val % 3, Nat.mod_lt _ (by decide)⟩)
          have hslice : (fun a : Fin 3 × Fin 3 =>
              sliceQ ψ i (rStep hLpos i 1) t (embedBlock h3k j a.1, embedBlock h3k j a.2)) =
              sliceQ φ i (rStep hLpos i 1) (fun x => ⟨(t x).val % 3, Nat.mod_lt _ (by decide)⟩) := by
            ext ⟨a, b⟩; simp only [sliceQ, ψ]
            have hcond : ∀ x : Fin L, (setTwoQ t i (rStep hLpos i 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val < 3 * k ∧
                (setTwoQ t i (rStep hLpos i 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val / 3 = j.val := by
              intro x; simp only [setTwoQ]; split_ifs with h1 h2
              · exact ⟨embedBlock_lt h3k j a, embedBlock_div h3k j a⟩
              · exact ⟨embedBlock_lt h3k j b, embedBlock_div h3k j b⟩
              · exact hrest x h1 h2
            simp only [eq_true hcond, ↓reduceIte]; congr 1; funext x; simp only [setTwoQ]; split_ifs
            · exact Fin.ext (embedBlock_mod h3k j a)
            · exact Fin.ext (embedBlock_mod h3k j b)
            · rfl
          rw [hslice]; exact hker
        · have hzero : (fun a : Fin 3 × Fin 3 =>
              sliceQ ψ i (rStep hLpos i 1) t (embedBlock h3k j a.1, embedBlock h3k j a.2)) = 0 := by
            ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
            have hno : ¬ ∀ x : Fin L, (setTwoQ t i (rStep hLpos i 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val < 3 * k ∧
                (setTwoQ t i (rStep hLpos i 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val / 3 = j.val := by
              intro hall; apply hrest; intro x hx1 hx2
              have hx := hall x; simpa [setTwoQ, hx1, hx2] using hx
            simp only [hno, ↓reduceIte]
          rw [hzero]; exact (opKerQ (hs j)).zero_mem
      · have hzero : (fun a : Fin 3 × Fin 3 =>
            sliceQ ψ i (rStep hLpos i 1) t (embedBlock h3k j' a.1, embedBlock h3k j' a.2)) = 0 := by
          ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
          have hno : ¬ ∀ x : Fin L, (setTwoQ t i (rStep hLpos i 1) (embedBlock h3k j' a) (embedBlock h3k j' b) x).val < 3 * k ∧
              (setTwoQ t i (rStep hLpos i 1) (embedBlock h3k j' a) (embedBlock h3k j' b) x).val / 3 = j.val := by
            intro hall; have ha := hall i; rw [setTwoQ_first, embedBlock_div] at ha
            exact hjj (Fin.ext ha.2)
          simp only [hno, ↓reduceIte]
        rw [hzero]; exact (opKerQ (hs j')).zero_mem

/-- If at least one block `hs j` is 1D open FF at `L`, then `blockDirectSum3Op d k hs` is 1D open FF at `L`. -/
lemma isFF1DOpenQ_blockDirectSum3Op_of_exists {d k : ℕ} (h3k : 3 * k ≤ d)
    (hs : Fin k → TwoQuditOp 3) {L : ℕ} (hex : ∃ j : Fin k, IsFF1DOpenQ (hs j) L) :
    IsFF1DOpenQ (blockDirectSum3Op d k hs) L := by
  rcases hex with ⟨j, φ, hφ, hsat⟩
  have hex0 : ∃ t₀ : Fin L → Fin 3, φ t₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (funext hall)
  rcases hex0 with ⟨t₀, ht₀⟩
  let ψ : QState d (Fin L) := fun s =>
    if ∀ x : Fin L, (s x).val < 3 * k ∧ (s x).val / 3 = j.val then
      φ (fun x => ⟨(s x).val % 3, Nat.mod_lt _ (by decide)⟩)
    else 0
  have hψ : ψ ≠ 0 := by
    intro h0; apply ht₀
    have h1 := congr_fun h0 (fun x => embedBlock h3k j (t₀ x))
    have hcond : ∀ x : Fin L, (embedBlock h3k j (t₀ x)).val < 3 * k ∧
        (embedBlock h3k j (t₀ x)).val / 3 = j.val :=
      fun x => ⟨embedBlock_lt h3k j _, embedBlock_div h3k j _⟩
    have hmod : (fun x : Fin L => (⟨(embedBlock h3k j (t₀ x)).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) = t₀ := by
      ext x; exact embedBlock_mod h3k j (t₀ x)
    simpa [ψ, hcond, hmod] using h1
  refine ⟨ψ, hψ, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne]
  intro t
  rw [mem_opKerQ_blockDirectSum3Op_iff h3k hs]
  refine ⟨fun ⟨a, b⟩ hnot => ?_, fun j' => ?_⟩
  · simp only [sliceQ, ψ]
    have hno : ¬ ∀ x : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b x).val < 3 * k ∧
        (setTwoQ t i ⟨i.val + 1, hi⟩ a b x).val / 3 = j.val := by
      intro hall
      have ha := hall i; rw [setTwoQ_first] at ha
      have hb := hall ⟨i.val + 1, hi⟩; rw [setTwoQ_second t hne] at hb
      exact hnot ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩
    simp only [hno, ↓reduceIte]
  · by_cases hjj : j' = j
    · subst j'
      by_cases hrest : ∀ x : Fin L, x ≠ i → x ≠ ⟨i.val + 1, hi⟩ →
          (t x).val < 3 * k ∧ (t x).val / 3 = j.val
      · have hker := ((applyTwoSiteQ_eq_zero_iff (hs j) hne φ).mp (hsat i hi))
          (fun x => ⟨(t x).val % 3, Nat.mod_lt _ (by decide)⟩)
        have hslice : (fun a : Fin 3 × Fin 3 =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (embedBlock h3k j a.1, embedBlock h3k j a.2)) =
            sliceQ φ i ⟨i.val + 1, hi⟩ (fun x => ⟨(t x).val % 3, Nat.mod_lt _ (by decide)⟩) := by
          ext ⟨a, b⟩; simp only [sliceQ, ψ]
          have hcond : ∀ x : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ (embedBlock h3k j a) (embedBlock h3k j b) x).val < 3 * k ∧
              (setTwoQ t i ⟨i.val + 1, hi⟩ (embedBlock h3k j a) (embedBlock h3k j b) x).val / 3 = j.val := by
            intro x; simp only [setTwoQ]; split_ifs with h1 h2
            · exact ⟨embedBlock_lt h3k j a, embedBlock_div h3k j a⟩
            · exact ⟨embedBlock_lt h3k j b, embedBlock_div h3k j b⟩
            · exact hrest x h1 h2
          simp only [eq_true hcond, ↓reduceIte]; congr 1; funext x; simp only [setTwoQ]; split_ifs
          · exact Fin.ext (embedBlock_mod h3k j a)
          · exact Fin.ext (embedBlock_mod h3k j b)
          · rfl
        rw [hslice]; exact hker
      · have hzero : (fun a : Fin 3 × Fin 3 =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (embedBlock h3k j a.1, embedBlock h3k j a.2)) = 0 := by
          ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
          have hno : ¬ ∀ x : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ (embedBlock h3k j a) (embedBlock h3k j b) x).val < 3 * k ∧
              (setTwoQ t i ⟨i.val + 1, hi⟩ (embedBlock h3k j a) (embedBlock h3k j b) x).val / 3 = j.val := by
            intro hall; apply hrest; intro x hx1 hx2
            have hx := hall x; simpa [setTwoQ, hx1, hx2] using hx
          simp only [hno, ↓reduceIte]
        rw [hzero]; exact (opKerQ (hs j)).zero_mem
    · have hzero : (fun a : Fin 3 × Fin 3 =>
          sliceQ ψ i ⟨i.val + 1, hi⟩ t (embedBlock h3k j' a.1, embedBlock h3k j' a.2)) = 0 := by
        ext ⟨a, b⟩; simp only [sliceQ, ψ, Pi.zero_apply]
        have hno : ¬ ∀ x : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ (embedBlock h3k j' a) (embedBlock h3k j' b) x).val < 3 * k ∧
            (setTwoQ t i ⟨i.val + 1, hi⟩ (embedBlock h3k j' a) (embedBlock h3k j' b) x).val / 3 = j.val := by
          intro hall; have ha := hall i; rw [setTwoQ_first, embedBlock_div] at ha
          exact hjj (Fin.ext ha.2)
        simp only [hno, ↓reduceIte]
      rw [hzero]; exact (opKerQ (hs j')).zero_mem

/-- **Genuinely 2D Anisotropic Block Direct-Sum Torus Equivalence**:
    Pairing `hH = blockDirectSum3Op d k hs` with the nonzero vertical block-locking interaction
    `hV = blockLockVertOp d k` (`hV ≠ 0` whenever `k ≥ 2`) preserves exact 2D periodic equivalence! -/
theorem isFF2DPeriodicQ_blockDirectSum3Op_iff {d k : ℕ} (h3k : 3 * k ≤ d)
    (hs : Fin k → TwoQuditOp 3) {L : ℕ} (hL : 2 ≤ L) :
    IsFF2DPeriodicQ (blockDirectSum3Op d k hs) (blockLockVertOp d k) L ↔
      ∃ j : Fin k, IsFF1DPeriodicQ (hs j) L := by
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨ψ, hψ, hHsat, _⟩
    have h1d : IsFF1DPeriodicQ (blockDirectSum3Op d k hs) L :=
      (isFF2DPeriodicQ_zeroV_iff (blockDirectSum3Op d k hs) hL).mp
        ⟨ψ, hψ, hHsat, fun r c => applyTwoSiteQ_zero _ _ _⟩
    exact (isFF1DPeriodicQ_blockDirectSum3Op_iff h3k hs hL).mp h1d
  · rintro ⟨j, φ, hφ, hsat⟩
    have hex : ∃ t₀ : Fin L → Fin 3, φ t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (funext hall)
    rcases hex with ⟨t₀, ht₀⟩
    let φd : QState d (Fin L) := fun s =>
      if ∀ x : Fin L, (s x).val < 3 * k ∧ (s x).val / 3 = j.val then
        φ (fun x => ⟨(s x).val % 3, Nat.mod_lt _ (by decide)⟩)
      else 0
    have hφd_sat : ∀ c : Fin L,
        applyTwoSiteQ (blockDirectSum3Op d k hs) c ⟨(c.val + 1) % L, Nat.mod_lt _ hLpos⟩ φd = 0 := by
      intro c
      have hne : c ≠ rStep hLpos c 1 := rStep_ne_self_of_lt hLpos c (by omega) (by omega)
      change applyTwoSiteQ (blockDirectSum3Op d k hs) c (rStep hLpos c 1) φd = 0
      rw [applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne]
      intro t
      rw [mem_opKerQ_blockDirectSum3Op_iff h3k hs]
      refine ⟨fun ⟨a, b⟩ hnot => ?_, fun j' => ?_⟩
      · simp only [sliceQ, φd]
        have hno : ¬ ∀ x : Fin L, (setTwoQ t c (rStep hLpos c 1) a b x).val < 3 * k ∧
            (setTwoQ t c (rStep hLpos c 1) a b x).val / 3 = j.val := by
          intro hall
          have ha := hall c; rw [setTwoQ_first] at ha
          have hb := hall (rStep hLpos c 1); rw [setTwoQ_second t hne] at hb
          exact hnot ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩
        simp only [hno, ↓reduceIte]
      · by_cases hjj : j' = j
        · subst j'
          by_cases hrest : ∀ x : Fin L, x ≠ c → x ≠ rStep hLpos c 1 →
              (t x).val < 3 * k ∧ (t x).val / 3 = j.val
          · have hker := ((applyTwoSiteQ_eq_zero_iff (hs j) hne φ).mp (hsat c))
              (fun x => ⟨(t x).val % 3, Nat.mod_lt _ (by decide)⟩)
            have hslice : (fun a : Fin 3 × Fin 3 =>
                sliceQ φd c (rStep hLpos c 1) t (embedBlock h3k j a.1, embedBlock h3k j a.2)) =
                sliceQ φ c (rStep hLpos c 1) (fun x => ⟨(t x).val % 3, Nat.mod_lt _ (by decide)⟩) := by
              ext ⟨a, b⟩; simp only [sliceQ, φd]
              have hcond : ∀ x : Fin L, (setTwoQ t c (rStep hLpos c 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val < 3 * k ∧
                  (setTwoQ t c (rStep hLpos c 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val / 3 = j.val := by
                intro x; simp only [setTwoQ]; split_ifs with h1 h2
                · exact ⟨embedBlock_lt h3k j a, embedBlock_div h3k j a⟩
                · exact ⟨embedBlock_lt h3k j b, embedBlock_div h3k j b⟩
                · exact hrest x h1 h2
              simp only [eq_true hcond, ↓reduceIte]; congr 1; funext x; simp only [setTwoQ]; split_ifs
              · exact Fin.ext (embedBlock_mod h3k j a)
              · exact Fin.ext (embedBlock_mod h3k j b)
              · rfl
            rw [hslice]; exact hker
          · have hzero : (fun a : Fin 3 × Fin 3 =>
                sliceQ φd c (rStep hLpos c 1) t (embedBlock h3k j a.1, embedBlock h3k j a.2)) = 0 := by
              ext ⟨a, b⟩; simp only [sliceQ, φd, Pi.zero_apply]
              have hno : ¬ ∀ x : Fin L, (setTwoQ t c (rStep hLpos c 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val < 3 * k ∧
                  (setTwoQ t c (rStep hLpos c 1) (embedBlock h3k j a) (embedBlock h3k j b) x).val / 3 = j.val := by
                intro hall; apply hrest; intro x hx1 hx2
                have hx := hall x; simpa [setTwoQ, hx1, hx2] using hx
              simp only [hno, ↓reduceIte]
            rw [hzero]; exact (opKerQ (hs j)).zero_mem
        · have hzero : (fun a : Fin 3 × Fin 3 =>
              sliceQ φd c (rStep hLpos c 1) t (embedBlock h3k j' a.1, embedBlock h3k j' a.2)) = 0 := by
            ext ⟨a, b⟩; simp only [sliceQ, φd, Pi.zero_apply]
            have hno : ¬ ∀ x : Fin L, (setTwoQ t c (rStep hLpos c 1) (embedBlock h3k j' a) (embedBlock h3k j' b) x).val < 3 * k ∧
                (setTwoQ t c (rStep hLpos c 1) (embedBlock h3k j' a) (embedBlock h3k j' b) x).val / 3 = j.val := by
              intro hall; have ha := hall c; rw [setTwoQ_first, embedBlock_div] at ha
              exact hjj (Fin.ext ha.2)
            simp only [hno, ↓reduceIte]
          rw [hzero]; exact (opKerQ (hs j')).zero_mem
    let ψ : QState d (Fin L × Fin L) := fun s => ∏ r : Fin L, φd (fun c => s (r, c))
    have hψ : ψ ≠ 0 := by
      intro h0; apply ht₀
      have h1 := congr_fun h0 (fun p : Fin L × Fin L => embedBlock h3k j (t₀ p.2))
      have hcond : ∀ x : Fin L, (embedBlock h3k j (t₀ x)).val < 3 * k ∧
          (embedBlock h3k j (t₀ x)).val / 3 = j.val :=
        fun x => ⟨embedBlock_lt h3k j _, embedBlock_div h3k j _⟩
      have hmod : (fun x : Fin L => (⟨(embedBlock h3k j (t₀ x)).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) = t₀ := by
        ext x; exact embedBlock_mod h3k j (t₀ x)
      simp only [ψ, φd, eq_true hcond, ↓reduceIte, hmod, Pi.zero_apply, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at h1
      exact eq_zero_of_pow_eq_zero h1
    refine ⟨ψ, hψ, fun r c => ?_, fun r c => ?_⟩
    · -- Horizontal bond: product-of-rows exactness
      let c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ hLpos⟩
      have hne1 : c ≠ c' := rStep_ne_self_of_lt hLpos c (by omega) (by omega)
      have hne2 : (r, c) ≠ (r, c') := fun e => hne1 (congr_arg Prod.snd e)
      rw [applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne2]
      have hsat1 := (applyTwoSiteQ_eq_zero_iff (blockDirectSum3Op d k hs) hne1 φd).mp (hφd_sat c)
      intro t
      have hslice : sliceQ ψ (r, c) (r, c') t =
          (∏ r' ∈ Finset.univ.erase r, φd (fun x => t (r', x))) •
            sliceQ φd c c' (fun x => t (r, x)) := by
        ext ⟨a, b⟩
        simp only [sliceQ, ψ, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun r' hr' => ?_
          have hner : r' ≠ r := (Finset.mem_erase.mp hr').1
          congr 1; funext x; simp [setTwoQ, hner]
        · congr 1; funext x; simp only [setTwoQ]
          by_cases hxc : x = c
          · subst hxc; simp
          · by_cases hxc' : x = c'
            · subst hxc'; simp [hxc]
            · simp [hxc, hxc']
      rw [hslice]
      exact (opKerQ (blockDirectSum3Op d k hs)).smul_mem _ (hsat1 _)
    · -- Vertical bond: every row of `ψ` lives in block `j`, so every vertical pair lies in block `j`!
      let r' : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ hLpos⟩
      have hne1 : r ≠ r' := rStep_ne_self_of_lt hLpos r (by omega) (by omega)
      have hne2 : (r, c) ≠ (r', c) := fun e => hne1 (congr_arg Prod.fst e)
      rw [applyTwoSiteQ_eq_zero_iff (blockLockVertOp d k) hne2]
      intro t
      rw [blockLockVertOp, mem_opKerQ_diagOpQ_iff]
      intro a b hab
      simp only [decide_eq_false_iff_not] at hab
      simp only [sliceQ, ψ]
      have hzero_pair : φd (fun x => setTwoQ t (r, c) (r', c) a b (r, x)) = 0 ∨
          φd (fun x => setTwoQ t (r, c) (r', c) a b (r', x)) = 0 := by
        by_contra hboth
        push Not at hboth
        have h1 : a.val < 3 * k ∧ a.val / 3 = j.val := by
          by_contra hnot
          apply hboth.1; simp only [φd]
          have hno : ¬ ∀ x : Fin L, (setTwoQ t (r, c) (r', c) a b (r, x)).val < 3 * k ∧
              (setTwoQ t (r, c) (r', c) a b (r, x)).val / 3 = j.val := by
            intro hall; have hc := hall c; rw [setTwoQ_first] at hc; exact hnot hc
          simp only [hno, ↓reduceIte]
        have h2 : b.val < 3 * k ∧ b.val / 3 = j.val := by
          by_contra hnot
          apply hboth.2; simp only [φd]
          have hno : ¬ ∀ x : Fin L, (setTwoQ t (r, c) (r', c) a b (r', x)).val < 3 * k ∧
              (setTwoQ t (r, c) (r', c) a b (r', x)).val / 3 = j.val := by
            intro hall; have hc := hall c; rw [setTwoQ_second t hne2] at hc; exact hnot hc
          simp only [hno, ↓reduceIte]
        exact hab ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
      rcases hzero_pair with hz | hz
      · exact Finset.prod_eq_zero (Finset.mem_univ r) hz
      · exact Finset.prod_eq_zero (Finset.mem_univ r') hz

/-- **Theorem (Arbitrary-`d` Superlinear `Ω(d log d)` 1D Periodic Cutoff Lower Bound)**:
    For EVERY local dimension `d ≥ 6`, let `P := Nat.nth Nat.Prime (d / 3 + 1)` (the
    `(d / 3 + 2)`-th prime, growing as `Θ(d log d)`). There exists a PSD interaction
    `h : TwoQuditOp d` that is 1D open FF for EVERY `L ≥ 0`, 1D periodic FF for EVERY `2 ≤ L < P`,
    and 1D periodic frustrated at `L = P` — strictly beating the classical diagonal `O(√(d log d))`
    scaling across all `d`! -/
theorem qudit_1d_periodic_prime_lower (d : ℕ) (hd : 6 ≤ d) :
    let P := Nat.nth Nat.Prime (d / 3 + 1)
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L < P → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h P := by
  intro P
  set k := d / 3
  have hk2 : 2 ≤ k := by omega
  have h3k : 3 * k ≤ d := by omega
  let hs : Fin k → TwoQuditOp 3 := fun j =>
    hQutritRank4Cyc (zetaC (Nat.nth Nat.Prime (j.val + 1)))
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
  have hP_prime : Nat.Prime P := hnth_prime (k + 1)
  have hP_ge5 : 5 ≤ P := by
    have h1 : 3 ≤ Nat.nth Nat.Prime 1 := (hodd_gt 1 le_rfl).1
    have hgt : Nat.nth Nat.Prime 1 < P := hnth_mono (by omega)
    have hPodd : P % 2 = 1 := (hodd_gt (k + 1) (by omega)).2
    omega
  have hP_odd : P % 2 = 1 := (hodd_gt (k + 1) (by omega)).2
  refine ⟨blockDirectSum3Op d k hs,
    blockDirectSum3Op_posSemidef h3k hs (fun j => hQutritRank4Cyc_posSemidef _),
    fun L => isFF1DOpenQ_blockDirectSum3Op_of_exists h3k hs
      ⟨⟨0, by omega⟩, isFF1DOpenQ_hQutritRank4Cyc_all _ L⟩,
    ?_, ?_⟩
  · intro L hL2 hLP
    rw [isFF1DPeriodicQ_blockDirectSum3Op_iff h3k hs hL2]
    by_cases hev : L % 2 = 0
    · exact ⟨⟨0, by omega⟩, isFF1DPeriodicQ_hQutritRank4Cyc_even _ hL2 hev⟩
    · have hodd : L % 2 = 1 := by omega
      by_cases h3 : L = 3
      · subst h3; exact ⟨⟨0, by omega⟩, isFF1DPeriodicQ_hQutritRank4Cyc_3 _⟩
      · have hL5 : 5 ≤ L := by omega
        obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
        have hr_le : r ≤ L := Nat.le_of_dvd (by omega) hr_dvd
        have hr_ltP : r < P := lt_of_le_of_lt hr_le hLP
        have hr_ne2 : r ≠ 2 := by
          intro h2; subst h2; obtain ⟨m, hm⟩ := hr_dvd; omega
        have hr_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r :=
          Nat.nth_count hr_prime
        have hc_lt : Nat.count Nat.Prime r < k + 1 := by
          by_contra hge
          have hle : P ≤ r := by
            rw [← hr_eq]; exact hnth_mono.monotone (by omega)
          omega
        have hc_pos : 1 ≤ Nat.count Nat.Prime r := by
          by_contra h0
          have hc0 : Nat.count Nat.Prime r = 0 := by omega
          rw [hc0, hp0] at hr_eq
          exact hr_ne2 hr_eq.symm
        let j : Fin k := ⟨Nat.count Nat.Prime r - 1, by omega⟩
        have hj_eq : Nat.nth Nat.Prime (j.val + 1) = r := by
          have : j.val + 1 = Nat.count Nat.Prime r := by dsimp [j]; omega
          rw [this, hr_eq]
        refine ⟨j, ?_⟩
        dsimp [hs]
        rw [hj_eq]
        exact isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_eq_one hL5 hodd
          ((zetaC_pow_eq_one_iff (by have := hr_prime.two_le; omega) L).mpr hr_dvd)
  · rw [isFF1DPeriodicQ_blockDirectSum3Op_iff h3k hs (by omega)]
    rintro ⟨j, hff⟩
    dsimp [hs] at hff
    set r := Nat.nth Nat.Prime (j.val + 1)
    have hr3 : 3 ≤ r := (hodd_gt (j.val + 1) (by omega)).1
    have hr_ltP : r < P := hnth_mono (by have := j.isLt; omega)
    have hpow : (zetaC r) ^ P = 1 :=
      (isFF1DPeriodicQ_hQutritRank4Cyc_odd_iff (zetaC_ne_zero r) (zetaC_ne_one (by omega))
        (zetaC_ne_neg_one (by omega)) hP_ge5 hP_odd).mp hff
    have hdvd : r ∣ P := (zetaC_pow_eq_one_iff (by omega) P).mp hpow
    rcases (Nat.dvd_prime hP_prime).mp hdvd with hr1 | hrP
    · omega
    · omega

/-- **Theorem (Genuinely 2D Anisotropic Arbitrary-`d` Superlinear `Ω(d log d)` 2D Periodic Lower Bound)**:
    For EVERY local dimension `d ≥ 6`, let `P := Nat.nth Nat.Prime (d / 3 + 1)`. There exists a
    genuinely 2D anisotropic pair `(hH, hV)` (`hH ≠ 0`, `hV ≠ 0`, both PSD) that is 2D periodic FF
    on EVERY `L × L` torus with `2 ≤ L < P`, yet 2D periodic frustrated on `P × P`! -/
theorem qudit_2d_periodic_prime_lower (d : ℕ) (hd : 6 ≤ d) :
    let P := Nat.nth Nat.Prime (d / 3 + 1)
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ hV ≠ 0 ∧
      (∀ L : ℕ, 2 ≤ L → L < P → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV P := by
  intro P
  set k := d / 3
  have hk2 : 2 ≤ k := by omega
  have h3k : 3 * k ≤ d := by omega
  let hs : Fin k → TwoQuditOp 3 := fun j =>
    hQutritRank4Cyc (zetaC (Nat.nth Nat.Prime (j.val + 1)))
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
  have hP_prime : Nat.Prime P := hnth_prime (k + 1)
  have hP_ge5 : 5 ≤ P := by
    have h1 : 3 ≤ Nat.nth Nat.Prime 1 := (hodd_gt 1 le_rfl).1
    have hgt : Nat.nth Nat.Prime 1 < P := hnth_mono (by omega)
    have hPodd : P % 2 = 1 := (hodd_gt (k + 1) (by omega)).2
    omega
  have hP_odd : P % 2 = 1 := (hodd_gt (k + 1) (by omega)).2
  refine ⟨blockDirectSum3Op d k hs, blockLockVertOp d k,
    blockDirectSum3Op_posSemidef h3k hs (fun j => hQutritRank4Cyc_posSemidef _),
    blockLockVertOp_posSemidef d k,
    blockLockVertOp_ne_zero hk2 h3k,
    ?_, ?_⟩
  · intro L hL2 hLP
    rw [isFF2DPeriodicQ_blockDirectSum3Op_iff h3k hs hL2]
    by_cases hev : L % 2 = 0
    · exact ⟨⟨0, by omega⟩, isFF1DPeriodicQ_hQutritRank4Cyc_even _ hL2 hev⟩
    · have hodd : L % 2 = 1 := by omega
      by_cases h3 : L = 3
      · subst h3; exact ⟨⟨0, by omega⟩, isFF1DPeriodicQ_hQutritRank4Cyc_3 _⟩
      · have hL5 : 5 ≤ L := by omega
        obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
        have hr_le : r ≤ L := Nat.le_of_dvd (by omega) hr_dvd
        have hr_ltP : r < P := lt_of_le_of_lt hr_le hLP
        have hr_ne2 : r ≠ 2 := by
          intro h2; subst h2; obtain ⟨m, hm⟩ := hr_dvd; omega
        have hr_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr_prime
        have hc_lt : Nat.count Nat.Prime r < k + 1 := by
          by_contra hge
          have hle : P ≤ r := by rw [← hr_eq]; exact hnth_mono.monotone (by omega)
          omega
        have hc_pos : 1 ≤ Nat.count Nat.Prime r := by
          by_contra h0
          have hc0 : Nat.count Nat.Prime r = 0 := by omega
          rw [hc0, hp0] at hr_eq; exact hr_ne2 hr_eq.symm
        let j : Fin k := ⟨Nat.count Nat.Prime r - 1, by omega⟩
        have hj_eq : Nat.nth Nat.Prime (j.val + 1) = r := by
          have : j.val + 1 = Nat.count Nat.Prime r := by dsimp [j]; omega
          rw [this, hr_eq]
        refine ⟨j, ?_⟩
        dsimp [hs]; rw [hj_eq]
        exact isFF1DPeriodicQ_hQutritRank4Cyc_odd_of_pow_eq_one hL5 hodd
          ((zetaC_pow_eq_one_iff (by have := hr_prime.two_le; omega) L).mpr hr_dvd)
  · rw [isFF2DPeriodicQ_blockDirectSum3Op_iff h3k hs (by omega)]
    rintro ⟨j, hff⟩
    dsimp [hs] at hff
    set r := Nat.nth Nat.Prime (j.val + 1)
    have hr3 : 3 ≤ r := (hodd_gt (j.val + 1) (by omega)).1
    have hr_ltP : r < P := hnth_mono (by have := j.isLt; omega)
    have hpow : (zetaC r) ^ P = 1 :=
      (isFF1DPeriodicQ_hQutritRank4Cyc_odd_iff (zetaC_ne_zero r) (zetaC_ne_one (by omega))
        (zetaC_ne_neg_one (by omega)) hP_ge5 hP_odd).mp hff
    have hdvd : r ∣ P := (zetaC_pow_eq_one_iff (by omega) P).mp hpow
    rcases (Nat.dvd_prime hP_prime).mp hdvd with hr1 | hrP
    · omega
    · omega

/-- Concrete milestone: at `d = 12`, `Nat.nth Nat.Prime 5 = 13`, proving 1D periodic cutoff `≥ 13`
    (surpassing the qutrit `11` periodic record and matching `d = 13` classical periodic at smaller `d`!). -/
theorem qudit_d12_1d_periodic_lower_13 :
    ∃ h : TwoQuditOp 12, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 12 → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h 13 := by
  have h13 : Nat.nth Nat.Prime (12 / 3 + 1) = 13 := by
    have hcount : Nat.count Nat.Prime 13 = 5 := by decide
    have h13p : Nat.Prime 13 := by decide
    simpa [hcount] using Nat.nth_count h13p
  obtain ⟨h, hpsd, hopen, hff, hfr⟩ := qudit_1d_periodic_prime_lower 12 (by omega)
  rw [h13] at hff hfr
  exact ⟨h, hpsd, hopen, fun L h2 h12 => hff L h2 (by omega), hfr⟩

/-- Concrete milestone: at `d = 15`, `Nat.nth Nat.Prime 6 = 17`, proving genuinely 2D anisotropic
    (`hV ≠ 0`) 2D periodic torus cutoff `≥ 17`! -/
theorem qudit_d15_2d_periodic_lower_17 :
    ∃ hH hV : TwoQuditOp 15, hH.PosSemidef ∧ hV.PosSemidef ∧ hV ≠ 0 ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 16 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 17 := by
  have h17 : Nat.nth Nat.Prime (15 / 3 + 1) = 17 := by
    have hcount : Nat.count Nat.Prime 17 = 6 := by decide
    have h17p : Nat.Prime 17 := by decide
    simpa [hcount] using Nat.nth_count h17p
  obtain ⟨hH, hV, hHpsd, hVpsd, hVne, hff, hfr⟩ := qudit_2d_periodic_prime_lower 15 (by omega)
  rw [h17] at hff hfr
  exact ⟨hH, hV, hHpsd, hVpsd, hVne, fun L h2 h16 => hff L h2 (by omega), hfr⟩

end PU2
