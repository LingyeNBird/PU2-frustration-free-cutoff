module

public import PU2.Wave4Records
public import PU2.OneDTower

@[expose] public section


/-!
# PU2.Wave4RecordsPart2: 1D & 2D Periodic Non-Elementary Tetration `tower(Ω(log d))` & Small-`d` 2D Periodic Records (`d = 4 → 7`, `d = 6 → 11`)

Extends `PU2.Wave4Records` and `PU2.OneDTower` with:

1. **Genuinely-2D `d = 4` Classical Diagonal 2D Periodic Cutoff `= 7` + Infinite 2D Open Separation**
   (`diag_2d_periodic_d4_lower_7_with_open_sep`):
   - `d = 4`, `hH ≠ 0, hV ≠ 0`, 2D open FF on every `L × L`, 2D periodic FF on every `2 ≤ L < 7`
     (all `2 ∣ L`, `3 ∣ L`, and `5 ∣ L`), and 2D periodic **frustrated** on `7 × 7`.
   - Strictly beats exact 1D classical diagonal periodic cutoffs at both `d = 4` (`= 4`) and
     `d = 5` (`= 5`), matching `d = 10` (`2 + 3 + 5`) 1D classical using only `d = 4` states.

2. **Genuinely-2D `d = 6` Classical Diagonal 2D Periodic Cutoff `= 11` + Infinite 2D Open Separation**
   (`diag_2d_periodic_d6_lower_11_with_open_sep`):
   - `d = 6`, `hH ≠ 0, hV ≠ 0`, 2D open FF on every `L × L`, 2D periodic FF on every `2 ≤ L < 11`
     (all `2 ∣ L`, `3 ∣ L`, `5 ∣ L`, and `7 ∣ L`), and 2D periodic **frustrated** on `11 × 11`.
   - Strictly beats exact 1D classical diagonal periodic cutoff at `d = 6` (`= 5`) by more than `2×`,
     matching `d = 17` (`2 + 3 + 5 + 7`) 1D classical using nearly `3×` fewer states (`d = 6`).
   - Proved via an elementary counting and odd-ring parity argument.

3. **Combined Small-`d` (`d = 3, 4, 5, 6`) Genuinely-2D Periodic Record Summary**
   (`diag_2d_periodic_small_d_records`): `3 → 5`, `4 → 7`, `5 → 7`, `6 → 11` with infinite 2D open FF.

4. **1D & 2D Periodic Non-Elementary Tetration Tower `tower(Ω(log d))` & Double-Exponential `2^{2^{Ω(d)}}`**
   (composing `PU2.Wave4Records.seamLiftOp` with `PU2.OneDTower`):
   - `qudit_1d_periodic_iterated_exp_lower`: exact finite 1D periodic cutoff `M > towerFrom t k + 1`
     for all `t`, `k ≥ 2`, and `d ≥ 3 * (306^t * k) + 2`.
   - `qudit_1d_periodic_double_exp_lower`: explicit double-exponential `2^(2^((d-2)/(3·306²))) + 1 < M`.
   - `qudit_1d_periodic_tower_lower`: non-elementary tetration `tower (t + 1) + 1 < M` in 1D periodic
     rings for all `d ≥ 3 * (306^t * 2) + 2` — shattering Wave 3's `Ω(d² log d)` and every fixed-height
     exponential tower!
   - `qudit_1d_periodic_tower_with_open_sep`: non-elementary tetration `tower (t + 1) + 1 < M` in 1D
     periodic rings SIMULTANEOUSLY with infinite 1D open FF (`∀ L, IsFF1DOpenQ h L`), for all
     `d ≥ 3 * (306^t * 2) + 5`.
   - `qudit_2d_periodic_tower_lower_from_1d`: immediate 2D periodic tetration corollary (`tower (t + 1) + 1 < M`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Genuinely-2D `d = 4` Classical Diagonal 2D Periodic Cutoff `= 7` + Infinite Open Sep -/

/-- Horizontal adjacency for the genuinely-2D `d = 4` periodic-cutoff-`7` witness:
    `0 → {2, 3}`, `1 → {0, 3}`, `2 → {0, 1}`, `3 → {1}`. -/
def d4Per7AdjH : Fin 4 → Fin 4 → Bool
  | 0, 2 | 0, 3 => true
  | 1, 0 | 1, 3 => true
  | 2, 0 | 2, 1 => true
  | 3, 1 => true
  | _, _ => false

/-- Vertical adjacency for the genuinely-2D `d = 4` periodic-cutoff-`7` witness:
    `0 → {1, 2}`, `1 → {0, 1, 2}`, `2 → {1, 3}`, `3 → {0, 2}`. -/
def d4Per7AdjV : Fin 4 → Fin 4 → Bool
  | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 1 | 1, 2 => true
  | 2, 1 | 2, 3 => true
  | 3, 0 | 3, 2 => true
  | _, _ => false

lemma diagOpQ_d4Per7AdjH_ne_zero : diagOpQ d4Per7AdjH ≠ 0 := by
  intro h0
  have h1 := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  simp [diagOpQ, d4Per7AdjH] at h1

lemma diagOpQ_d4Per7AdjV_ne_zero : diagOpQ d4Per7AdjV ≠ 0 := by
  intro h0
  have h1 := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  simp [diagOpQ, d4Per7AdjV] at h1

/-- Infinite 2D open FF for `d4Per7` via the `2 × 2` checkerboard `[[1, 3], [0, 2]]`. -/
theorem isFF2DOpenQ_d4Per7_all (L : ℕ) :
    IsFF2DOpenQ (diagOpQ d4Per7AdjH) (diagOpQ d4Per7AdjV) L := by
  rw [isFF2DOpenQ_diag_iff]
  let w : Fin L × Fin L → Fin 4 := fun ⟨r, c⟩ =>
    if r.val % 2 = 0 then (if c.val % 2 = 0 then 1 else 3)
    else (if c.val % 2 = 0 then 0 else 2)
  refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
  · dsimp only [w]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · have hc' : (c.val + 1) % 2 = 1 := by omega
      simp [hr0, hc0, hc', d4Per7AdjH]
    · have hc' : (c.val + 1) % 2 = 0 := by omega
      simp [hr0, hc1, hc', d4Per7AdjH]
    · have hc' : (c.val + 1) % 2 = 1 := by omega
      simp [hr1, hc0, hc', d4Per7AdjH]
    · have hc' : (c.val + 1) % 2 = 0 := by omega
      simp [hr1, hc1, hc', d4Per7AdjH]
  · dsimp only [w]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc0, d4Per7AdjV]
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc1, d4Per7AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc0, d4Per7AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc1, d4Per7AdjV]

/-- 2D periodic FF for `d4Per7` on every even torus (`2 ∣ L`, `L ≥ 2`). -/
theorem isFF2DPeriodicQ_d4Per7_even {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF2DPeriodicQ (diagOpQ d4Per7AdjH) (diagOpQ d4Per7AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let w : Fin L × Fin L → Fin 4 := fun ⟨r, c⟩ =>
    if r.val % 2 = 0 then (if c.val % 2 = 0 then 1 else 3)
    else (if c.val % 2 = 0 then 0 else 2)
  have hmod2 : ∀ x : ℕ, (x + 1) % L % 2 = (x + 1) % 2 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]; rw [hmod2 c.val]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · have hc' : (c.val + 1) % 2 = 1 := by omega
      simp [hr0, hc0, hc', d4Per7AdjH]
    · have hc' : (c.val + 1) % 2 = 0 := by omega
      simp [hr0, hc1, hc', d4Per7AdjH]
    · have hc' : (c.val + 1) % 2 = 1 := by omega
      simp [hr1, hc0, hc', d4Per7AdjH]
    · have hc' : (c.val + 1) % 2 = 0 := by omega
      simp [hr1, hc1, hc', d4Per7AdjH]
  · dsimp only [w]; rw [hmod2 r.val]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc0, d4Per7AdjV]
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc1, d4Per7AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc0, d4Per7AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc1, d4Per7AdjV]

/-- 2D periodic FF for `d4Per7` on every torus with `3 ∣ L` (`L ≥ 2`), via circulant `![0, 2, 1]`. -/
theorem isFF2DPeriodicQ_d4Per7_mod3 {L : ℕ} (hL : 2 ≤ L) (h3 : L % 3 = 0) :
    IsFF2DPeriodicQ (diagOpQ d4Per7AdjH) (diagOpQ d4Per7AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let pat3 : Fin 3 → Fin 4 := ![0, 2, 1]
  let w : Fin L × Fin L → Fin 4 := fun ⟨r, c⟩ => pat3 ⟨(c.val + r.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hmod3 : ∀ x : ℕ, (x + 1) % L % 3 = (x + 1) % 3 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h3)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + r.val) % 3 = ((c.val + r.val) % 3 + 1) % 3 := by
      have h1 : ((c.val + 1) % L + r.val) % 3 = (((c.val + 1) % L) % 3 + r.val) % 3 := by omega
      rw [h1, hmod3 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + r.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨((c.val + r.val) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + r.val) % 3 = 0 ∨ (c.val + r.val) % 3 = 1 ∨ (c.val + r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, pat3, d4Per7AdjH]
  · dsimp only [w]
    have hr' : (c.val + (r.val + 1) % L) % 3 = ((c.val + r.val) % 3 + 1) % 3 := by
      have h1 : (c.val + (r.val + 1) % L) % 3 = (c.val + ((r.val + 1) % L) % 3) % 3 := by omega
      rw [h1, hmod3 r.val]; omega
    have hfin : (⟨(c.val + (r.val + 1) % L) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨((c.val + r.val) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + r.val) % 3 = 0 ∨ (c.val + r.val) % 3 = 1 ∨ (c.val + r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, pat3, d4Per7AdjV]

/-- 2D periodic FF for `d4Per7` on every torus with `5 ∣ L` (`L ≥ 2`), via circulant `![0, 2, 1, 3, 1]`. -/
theorem isFF2DPeriodicQ_d4Per7_mod5 {L : ℕ} (hL : 2 ≤ L) (h5 : L % 5 = 0) :
    IsFF2DPeriodicQ (diagOpQ d4Per7AdjH) (diagOpQ d4Per7AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let pat5 : Fin 5 → Fin 4 := ![0, 2, 1, 3, 1]
  let w : Fin L × Fin L → Fin 4 := fun ⟨r, c⟩ =>
    pat5 ⟨(c.val + 2 * r.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hmod5 : ∀ x : ℕ, (x + 1) % L % 5 = (x + 1) % 5 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + 2 * r.val) % 5 = ((c.val + 2 * r.val) % 5 + 1) % 5 := by
      have h1 : ((c.val + 1) % L + 2 * r.val) % 5 = (((c.val + 1) % L) % 5 + 2 * r.val) % 5 := by omega
      rw [h1, hmod5 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + 2 * r.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((c.val + 2 * r.val) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + 2 * r.val) % 5 = 0 ∨ (c.val + 2 * r.val) % 5 = 1 ∨
        (c.val + 2 * r.val) % 5 = 2 ∨ (c.val + 2 * r.val) % 5 = 3 ∨ (c.val + 2 * r.val) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;> simp [h, pat5, d4Per7AdjH]
  · dsimp only [w]
    have hr' : (c.val + 2 * ((r.val + 1) % L)) % 5 = ((c.val + 2 * r.val) % 5 + 2) % 5 := by
      have h1 : (c.val + 2 * ((r.val + 1) % L)) % 5 = (c.val + 2 * (((r.val + 1) % L) % 5)) % 5 := by omega
      rw [h1, hmod5 r.val]; omega
    have hfin : (⟨(c.val + 2 * ((r.val + 1) % L)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((c.val + 2 * r.val) % 5 + 2) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + 2 * r.val) % 5 = 0 ∨ (c.val + 2 * r.val) % 5 = 1 ∨
        (c.val + 2 * r.val) % 5 = 2 ∨ (c.val + 2 * r.val) % 5 = 3 ∨ (c.val + 2 * r.val) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;> simp [h, pat5, d4Per7AdjV]

/-! ##### Pure Counting & Parity Proof of `7 × 7` Torus Frustration (`d = 4`, Zero Enumeration!) -/

/-- **2D Periodic Frustration at `L = 7` (`d = 4`, Pure Counting & Parity Proof)**:
    1. In every row `r`, `{2, 3} →_H {0, 1}` gives `#2 + #3 ≤ 3`, while `0 →_H {2, 3}` and
       `{0, 1} →_H {0, 2, 3}` give `#0 ≤ #2 + #3` and `#1 ≤ #2 + #3`, forcing `#2(r) + #3(r) = 3`
       and `#0(r) + #1(r) = 4`.
    2. Vertical `3` only appears below `2`, so `#3(r + 1) ≤ #2(r) = 3 - #3(r)`, i.e.,
       `#3(r) + #3(r + 1) ≤ 3`.
    3. A row with `#3(r) = 0` must be a shift of `[1, 0, 2, 0, 2, 0, 2]`, which forces an immediate
       local contradiction in row `r + 1`; hence `#3(r) ∈ {1, 2}` for every row `r`.
    4. Any row with `#3(r) = 1` contains `(3, 1, 0, 2, 0, 2)`, whose two `2`s at distance 2 force
       `#3(r + 1) = 2`.
    5. Alternating `#3(r) ∈ {1, 2}` around an odd 7-ring gives a contradiction! -/
theorem not_isFF2DPeriodicQ_d4Per7_7 :
    ¬ IsFF2DPeriodicQ (diagOpQ d4Per7AdjH) (diagOpQ d4Per7AdjV) 7 := by
  rw [isFF2DPeriodicQ_diag_iff (by decide)]
  rintro ⟨w, hH, hV⟩
  let next7 : Fin 7 → Fin 7 := fun i => ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
  let prev7 : Fin 7 → Fin 7 := fun i => ⟨(i.val + 6) % 7, Nat.mod_lt _ (by decide)⟩
  have hnext_prev : ∀ i : Fin 7, next7 (prev7 i) = i := fun i => Fin.ext (by dsimp [next7, prev7]; omega)
  have hprev_next : ∀ i : Fin 7, prev7 (next7 i) = i := fun i => Fin.ext (by dsimp [next7, prev7]; omega)
  have hnext_inj : Function.Injective next7 := fun a b h => by
    have := congr_arg prev7 h; rwa [hprev_next, hprev_next] at this
  have hH' : ∀ r c : Fin 7, d4Per7AdjH (w (r, c)) (w (r, next7 c)) = true := hH
  have hV' : ∀ r c : Fin 7, d4Per7AdjV (w (r, c)) (w (next7 r, c)) = true := hV
  -- Tiny `Fin 4` adjacency characterizations
  have hH_from0 : ∀ b : Fin 4, d4Per7AdjH 0 b = true → b = 2 ∨ b = 3 := by decide
  have hH_from1 : ∀ b : Fin 4, d4Per7AdjH 1 b = true → b = 0 ∨ b = 3 := by decide
  have hH_from2 : ∀ b : Fin 4, d4Per7AdjH 2 b = true → b = 0 ∨ b = 1 := by decide
  have hH_from3 : ∀ b : Fin 4, d4Per7AdjH 3 b = true → b = 1 := by decide
  have hH_to2 : ∀ a : Fin 4, d4Per7AdjH a 2 = true → a = 0 := by decide
  have hH_to3 : ∀ a : Fin 4, d4Per7AdjH a 3 = true → a = 0 ∨ a = 1 := by decide
  have hH_to1 : ∀ a : Fin 4, d4Per7AdjH a 1 = true → a = 2 ∨ a = 3 := by decide
  have hV_from0 : ∀ b : Fin 4, d4Per7AdjV 0 b = true → b = 1 ∨ b = 2 := by decide
  have hV_from1 : ∀ b : Fin 4, d4Per7AdjV 1 b = true → b = 0 ∨ b = 1 ∨ b = 2 := by decide
  have hV_from2 : ∀ b : Fin 4, d4Per7AdjV 2 b = true → b = 1 ∨ b = 3 := by decide
  have hV_to3 : ∀ a : Fin 4, d4Per7AdjV a 3 = true → a = 2 := by decide
  have hV_to0 : ∀ a : Fin 4, d4Per7AdjV a 0 = true → a = 1 ∨ a = 3 := by decide
  -- Row color counts
  let S (r : Fin 7) (x : Fin 4) : Finset (Fin 7) := Finset.univ.filter fun c => w (r, c) = x
  let cnt (r : Fin 7) (x : Fin 4) : ℕ := (S r x).card
  have hcnt_sum : ∀ r : Fin 7, cnt r 0 + cnt r 1 + cnt r 2 + cnt r 3 = 7 := by
    intro r
    have hsum4 : ∑ x : Fin 4, cnt r x = 7 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin 7 => w (r, c))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [cnt, S] using h.symm
    rw [Fin.sum_univ_four] at hsum4; omega
  have hdisj : ∀ r : Fin 7, ∀ x y : Fin 4, x ≠ y → Disjoint (S r x) (S r y) := by
    intro r x y hxy
    rw [Finset.disjoint_left]
    intro c hcx hcy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcx hcy
    exact hxy (hcx.symm.trans hcy)
  -- `{2, 3} →_H {0, 1}` ⇒ `#2 + #3 ≤ #0 + #1` ⇒ `#2 + #3 ≤ 3`
  have h23_le3 : ∀ r : Fin 7, cnt r 2 + cnt r 3 ≤ 3 := fun r => by
    have hle : (S r 2 ∪ S r 3).card ≤ (S r 0 ∪ S r 1).card := by
      refine Finset.card_le_card_of_injOn next7 ?_ (fun a _ b _ h => hnext_inj h)
      intro c hc
      simp only [Finset.mem_coe, Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hh := hH' r c
      rcases hc with h2 | h3
      · rw [h2] at hh; exact hH_from2 _ hh
      · rw [h3] at hh; exact Or.inr (hH_from3 _ hh)
    rw [Finset.card_union_of_disjoint (hdisj r 2 3 (by decide)),
        Finset.card_union_of_disjoint (hdisj r 0 1 (by decide))] at hle
    have hs := hcnt_sum r; dsimp [cnt] at hs ⊢; omega
  -- `0 →_H {2, 3}` ⇒ `#0 ≤ #2 + #3`
  have h0_le23 : ∀ r : Fin 7, cnt r 0 ≤ cnt r 2 + cnt r 3 := fun r => by
    have hle : (S r 0).card ≤ (S r 2 ∪ S r 3).card := by
      refine Finset.card_le_card_of_injOn next7 ?_ (fun a _ b _ h => hnext_inj h)
      intro c hc
      simp only [Finset.mem_coe, Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hh := hH' r c; rw [hc] at hh; exact hH_from0 _ hh
    rw [Finset.card_union_of_disjoint (hdisj r 2 3 (by decide))] at hle; exact hle
  -- `{0, 1} →_H {0, 2, 3}` ⇒ `#0 + #1 ≤ #0 + #2 + #3` ⇒ `#1 ≤ #2 + #3`
  have h1_le23 : ∀ r : Fin 7, cnt r 1 ≤ cnt r 2 + cnt r 3 := fun r => by
    have hle : (S r 0 ∪ S r 1).card ≤ (S r 0 ∪ (S r 2 ∪ S r 3)).card := by
      refine Finset.card_le_card_of_injOn next7 ?_ (fun a _ b _ h => hnext_inj h)
      intro c hc
      simp only [Finset.mem_coe, Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hh := hH' r c
      rcases hc with h0 | h1
      · rw [h0] at hh; exact Or.inr (hH_from0 _ hh)
      · rw [h1] at hh
        rcases hH_from1 _ hh with hb0 | hb3
        · exact Or.inl hb0
        · exact Or.inr (Or.inr hb3)
    have hd0 : Disjoint (S r 0) (S r 2 ∪ S r 3) :=
      Finset.disjoint_union_right.mpr ⟨hdisj r 0 2 (by decide), hdisj r 0 3 (by decide)⟩
    rw [Finset.card_union_of_disjoint (hdisj r 0 1 (by decide)),
        Finset.card_union_of_disjoint hd0,
        Finset.card_union_of_disjoint (hdisj r 2 3 (by decide))] at hle
    change cnt r 0 + cnt r 1 ≤ cnt r 0 + (cnt r 2 + cnt r 3) at hle; omega
  -- Hence `#2(r) + #3(r) = 3` and `#0(r) ≥ 1`, `#1(r) ≥ 1` for EVERY row `r`!
  have h23_eq3 : ∀ r : Fin 7, cnt r 2 + cnt r 3 = 3 := fun r => by
    have h1 := h23_le3 r; have h2 := h0_le23 r; have h3 := h1_le23 r; have hs := hcnt_sum r; omega
  have h0_pos : ∀ r : Fin 7, 1 ≤ cnt r 0 := fun r => by
    have h1 := h1_le23 r; have h23 := h23_eq3 r; have hs := hcnt_sum r; omega
  have h1_pos : ∀ r : Fin 7, 1 ≤ cnt r 1 := fun r => by
    have h0 := h0_le23 r; have h23 := h23_eq3 r; have hs := hcnt_sum r; omega
  -- Vertical `3` only below `2` ⇒ `#3(r + 1) ≤ #2(r) = 3 - #3(r)`!
  have h3_step : ∀ r : Fin 7, cnt r 3 + cnt (next7 r) 3 ≤ 3 := fun r => by
    have hsub : S (next7 r) 3 ⊆ S r 2 := by
      intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hv := hV' r c; rw [hc] at hv; exact hV_to3 _ hv
    have hle := Finset.card_le_card hsub
    have h23 := h23_eq3 r; dsimp [cnt] at h23 ⊢; omega
  -- Step 3: No row can have `#3(r) = 0`!
  have h3_pos : ∀ r : Fin 7, 1 ≤ cnt r 3 := by
    intro r
    by_contra hlt
    have h3z : cnt r 3 = 0 := by omega
    have hno3 : ∀ c : Fin 7, w (r, c) ≠ 3 := fun c hc => by
      have : 0 < (S r 3).card := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      dsimp [cnt] at h3z; omega
    have h2eq3 : cnt r 2 = 3 := by have := h23_eq3 r; omega
    have h0_ge3 : 3 ≤ cnt r 0 := by
      have hle : (S r 2).card ≤ (S r 0).card := by
        refine Finset.card_le_card_of_injOn prev7 ?_ (fun a _ b _ h => by
          have := congr_arg next7 h; rwa [hnext_prev, hnext_prev] at this)
        intro c hc
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        have hh := hH' r (prev7 c); rw [hnext_prev, hc] at hh; exact hH_to2 _ hh
      dsimp [cnt] at h2eq3 ⊢; omega
    have h1eq1 : cnt r 1 = 1 := by
      have h1p := h1_pos r; have hs := hcnt_sum r; omega
    obtain ⟨c0, hc0_mem⟩ := Finset.card_pos.mp (show 0 < (S r 1).card by dsimp [cnt] at h1eq1; omega)
    have hc0 : w (r, c0) = 1 := (Finset.mem_filter.mp hc0_mem).2
    have huniq1 : ∀ c : Fin 7, w (r, c) = 1 → c = c0 := fun c hc => by
      have hmem : c ∈ S r 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      rcases Finset.card_eq_one.mp h1eq1 with ⟨u, hu⟩
      exact (Finset.mem_singleton.mp (hu ▸ hmem)).trans (Finset.mem_singleton.mp (hu ▸ hc0_mem)).symm
    let c1 := next7 c0; let c2 := next7 c1; let c3 := next7 c2
    have hc1_v : c1.val = (c0.val + 1) % 7 := rfl
    have hc2_v : c2.val = (c0.val + 2) % 7 := by change (c1.val + 1) % 7 = _; rw [hc1_v]; omega
    have hc3_v : c3.val = (c0.val + 3) % 7 := by change (c2.val + 1) % 7 = _; rw [hc2_v]; omega
    have h0_to_2 : ∀ c : Fin 7, w (r, c) = 0 → w (r, next7 c) = 2 := fun c hc => by
      have hh := hH' r c; rw [hc] at hh
      exact (hH_from0 _ hh).resolve_right (hno3 (next7 c))
    have hc1 : w (r, c1) = 0 := by
      have hh := hH' r c0; rw [hc0] at hh
      exact (hH_from1 _ hh).resolve_right (hno3 c1)
    have hc2 : w (r, c2) = 2 := h0_to_2 c1 hc1
    have hc3_ne : c3 ≠ c0 := by intro h; have hv := congr_arg Fin.val h; rw [hc3_v] at hv; omega
    have hc3 : w (r, c3) = 0 := by
      have hh := hH' r c2; rw [hc2] at hh
      exact (hH_from2 _ hh).resolve_right (fun h1 => hc3_ne (huniq1 c3 h1))
    -- In row `r' = next7 r`, `#0(r') ≥ 1`, and `0` can ONLY sit below `{1, 3}` → MUST sit at `c0`!
    let r' := next7 r
    obtain ⟨d0, hd0_mem⟩ := Finset.card_pos.mp (show 0 < (S r' 0).card by have := h0_pos r'; dsimp [cnt] at this; omega)
    have hd0 : w (r', d0) = 0 := (Finset.mem_filter.mp hd0_mem).2
    have hd0_eq : d0 = c0 := by
      have hv := hV' r d0; rw [hd0] at hv
      exact huniq1 d0 ((hV_to0 _ hv).resolve_right (hno3 d0))
    have hb0 : w (r', c0) = 0 := hd0_eq ▸ hd0
    have hb1 : w (r', c1) = 2 := by
      have hh := hH' r' c0; rw [hb0] at hh
      have hv := hV' r c1; rw [hc1] at hv
      rcases hH_from0 _ hh with h2 | h3
      · exact h2
      · rw [h3] at hv; rcases hV_from0 _ hv with h | h <;> exact absurd h (by decide)
    have hb2 : w (r', c2) = 1 := by
      have hh := hH' r' c1; rw [hb1] at hh
      have hv := hV' r c2; rw [hc2] at hv
      rcases hH_from2 _ hh with h0 | h1
      · rw [h0] at hv; rcases hV_from2 _ hv with h | h <;> exact absurd h (by decide)
      · exact h1
    have hh3 := hH' r' c2; rw [hb2] at hh3
    have hv3 := hV' r c3; rw [hc3] at hv3
    rcases hH_from1 _ hh3 with h0 | h0 <;> rw [h0] at hv3 <;>
      rcases hV_from0 _ hv3 with h | h <;> exact absurd h (by decide)
  -- Hence `#3(r) ∈ {1, 2}` for EVERY row `r`, and `#3(r) = 2 → #3(r + 1) = 1`!
  have h3_12 : ∀ r : Fin 7, cnt r 3 = 1 ∨ cnt r 3 = 2 := fun r => by
    have hge := h3_pos r
    have hst := h3_step (prev7 r); rw [hnext_prev] at hst
    have hgep := h3_pos (prev7 r); omega
  have h2_to_1 : ∀ r : Fin 7, cnt r 3 = 2 → cnt (next7 r) 3 = 1 := fun r h2 => by
    have hst := h3_step r; have h12 := h3_12 (next7 r); omega
  -- Step 4: `#3(r) = 1 → #3(r + 1) = 2`!
  have h1_to_2 : ∀ r : Fin 7, cnt r 3 = 1 → cnt (next7 r) 3 = 2 := by
    intro r h1
    rcases h3_12 (next7 r) with h1' | h2'
    · exfalso
      have h2eq2 : cnt r 2 = 2 := by have := h23_eq3 r; omega
      obtain ⟨c0, hc0_mem⟩ := Finset.card_pos.mp (show 0 < (S r 3).card by dsimp [cnt] at h1; omega)
      have hc0 : w (r, c0) = 3 := (Finset.mem_filter.mp hc0_mem).2
      let c1 := next7 c0; let c2 := next7 c1; let c3 := next7 c2
      let c4 := next7 c3; let c5 := next7 c4; let c6 := next7 c5
      have hc1_v : c1.val = (c0.val + 1) % 7 := rfl
      have hc2_v : c2.val = (c0.val + 2) % 7 := by change (c1.val + 1) % 7 = _; rw [hc1_v]; omega
      have hc3_v : c3.val = (c0.val + 3) % 7 := by change (c2.val + 1) % 7 = _; rw [hc2_v]; omega
      have hc4_v : c4.val = (c0.val + 4) % 7 := by change (c3.val + 1) % 7 = _; rw [hc3_v]; omega
      have hc5_v : c5.val = (c0.val + 5) % 7 := by change (c4.val + 1) % 7 = _; rw [hc4_v]; omega
      have hc6_v : c6.val = (c0.val + 6) % 7 := by change (c5.val + 1) % 7 = _; rw [hc5_v]; omega
      have hc1 : w (r, c1) = 1 := by have hh := hH' r c0; rw [hc0] at hh; exact hH_from3 _ hh
      -- The two `2`s of row `r` cannot be at `c0` (`3`), `c1` (`1`), `c2` (follows `1`), or `c6` (precedes `3`)!
      have hnot2_c0 : w (r, c0) ≠ 2 := by rw [hc0]; decide
      have hnot2_c1 : w (r, c1) ≠ 2 := by rw [hc1]; decide
      have hnot2_c2 : w (r, c2) ≠ 2 := fun h2 => by
        have hh := hH' r c1; rw [hc1, h2] at hh; exact Bool.noConfusion hh
      have hnot2_c6 : w (r, c6) ≠ 2 := fun h2 => by
        have h60 : next7 c6 = c0 := Fin.ext (by dsimp only [next7]; rw [hc6_v]; omega)
        have hh := hH' r c6; rw [h60, h2, hc0] at hh; exact Bool.noConfusion hh
      have hS2_sub : S r 2 ⊆ {c3, c4, c5} := by
        intro c hc
        have hc2 : w (r, c) = 2 := (Finset.mem_filter.mp hc).2
        have hall : c = c0 ∨ c = c1 ∨ c = c2 ∨ c = c3 ∨ c = c4 ∨ c = c5 ∨ c = c6 := by
          let d := (c.val + 7 - c0.val) % 7
          have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by dsimp [d]; omega
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl (Fin.ext (by dsimp [d] at h; omega))
          · exact Or.inr (Or.inl (Fin.ext (by rw [hc1_v]; dsimp [d] at h; omega)))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext (by rw [hc2_v]; dsimp [d] at h; omega))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [hc3_v]; dsimp [d] at h; omega)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [hc4_v]; dsimp [d] at h; omega))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [hc5_v]; dsimp [d] at h; omega)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by rw [hc6_v]; dsimp [d] at h; omega)))))))
        rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hc2 hnot2_c0
        · exact absurd hc2 hnot2_c1
        · exact absurd hc2 hnot2_c2
        · simp
        · simp
        · simp
        · exact absurd hc2 hnot2_c6
      have hnot2_c4 : w (r, c4) ≠ 2 := by
        intro h4
        have hnot3 : w (r, c3) ≠ 2 := fun h3 => by
          have hh := hH' r c3; rw [h3, h4] at hh; exact Bool.noConfusion hh
        have hnot5 : w (r, c5) ≠ 2 := fun h5 => by
          have hh := hH' r c4; rw [h4, h5] at hh; exact Bool.noConfusion hh
        have hsub1 : S r 2 ⊆ {c4} := by
          intro c hc
          have hmem := hS2_sub hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · exact absurd (Finset.mem_filter.mp hc).2 hnot3
          · rfl
          · exact absurd (Finset.mem_filter.mp hc).2 hnot5
        have hle := Finset.card_le_card hsub1; simp at hle; dsimp [cnt] at h2eq2; omega
      have hc35 : c3 ≠ c5 := by intro h; have hv := congr_arg Fin.val h; rw [hc3_v, hc5_v] at hv; omega
      have hS2_eq : S r 2 = {c3, c5} := by
        have hsub2 : S r 2 ⊆ {c3, c5} := by
          intro c hc
          have hmem := hS2_sub hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_filter.mp hc).2 hnot2_c4
          · exact Or.inr rfl
        have hcard2 : ({c3, c5} : Finset (Fin 7)).card = 2 := Finset.card_pair hc35
        exact Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard2]; dsimp [cnt] at h2eq2; omega)
      have hc3 : w (r, c3) = 2 := by
        have : c3 ∈ S r 2 := by rw [hS2_eq]; simp
        exact (Finset.mem_filter.mp this).2
      have hc5 : w (r, c5) = 2 := by
        have : c5 ∈ S r 2 := by rw [hS2_eq]; simp
        exact (Finset.mem_filter.mp this).2
      have hc4 : w (r, c4) = 0 := by
        have hh := hH' r c4; rw [hc5] at hh; exact hH_to2 _ hh
      -- In row `r' = next7 r`, `#3(r') = 1`, and the unique `3` must sit below a `2` (`c3` or `c5`),
      -- which forces the OTHER one (`c5` or `c3`) to also be `3`, contradicting `#3(r') = 1`!
      let r' := next7 r
      obtain ⟨d0, hd0_mem⟩ := Finset.card_pos.mp (show 0 < (S r' 3).card by dsimp [cnt, r'] at h1' ⊢; omega)
      have hd0 : w (r', d0) = 3 := (Finset.mem_filter.mp hd0_mem).2
      have huniq3 : ∀ c : Fin 7, w (r', c) = 3 → c = d0 := fun c hc => by
        have hmem : c ∈ S r' 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rcases Finset.card_eq_one.mp h1' with ⟨u, hu⟩
        exact (Finset.mem_singleton.mp (hu ▸ hmem)).trans (Finset.mem_singleton.mp (hu ▸ hd0_mem)).symm
      have hd0_in : d0 ∈ ({c3, c5} : Finset (Fin 7)) := by
        rw [← hS2_eq]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := hV' r d0; rw [hd0] at hv; exact hV_to3 _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd0_in
      rcases hd0_in with rfl | rfl
      · have hb4 : w (r', c4) = 1 := by have hh := hH' r' c3; rw [hd0] at hh; exact hH_from3 _ hh
        have hb5 : w (r', c5) = 3 := by
          have hh := hH' r' c4; rw [hb4] at hh
          have hv := hV' r c5; rw [hc5] at hv
          rcases hH_from1 _ hh with h0 | h3
          · rw [h0] at hv; rcases hV_from2 _ hv with h | h <;> exact absurd h (by decide)
          · exact h3
        exact hc35 (huniq3 c5 hb5).symm
      · have hb4 : w (r', c4) = 1 := by
          have hh := hH' r' c4; rw [hd0] at hh
          have hv := hV' r c4; rw [hc4] at hv
          rcases hH_to3 _ hh with h0 | h1
          · rw [h0] at hv; rcases hV_from0 _ hv with h | h <;> exact absurd h (by decide)
          · exact h1
        have hb3 : w (r', c3) = 3 := by
          have hh := hH' r' c3; rw [hb4] at hh
          have hv := hV' r c3; rw [hc3] at hv
          rcases hH_to1 _ hh with h2 | h3
          · rw [h2] at hv; rcases hV_from2 _ hv with h | h <;> exact absurd h (by decide)
          · exact h3
        exact hc35 (huniq3 c3 hb3)
    · exact h2'
  -- Step 5: Odd 7-ring parity flip contradiction!
  have hn0 : next7 0 = 1 := rfl; have hn1 : next7 1 = 2 := rfl; have hn2 : next7 2 = 3 := rfl
  have hn3 : next7 3 = 4 := rfl; have hn4 : next7 4 = 5 := rfl; have hn5 : next7 5 = 6 := rfl
  have hn6 : next7 6 = 0 := rfl
  rcases h3_12 0 with h0 | h0
  · have h1 : cnt 1 3 = 2 := by rw [← hn0]; exact h1_to_2 0 h0
    have h2 : cnt 2 3 = 1 := by rw [← hn1]; exact h2_to_1 1 h1
    have h3 : cnt 3 3 = 2 := by rw [← hn2]; exact h1_to_2 2 h2
    have h4 : cnt 4 3 = 1 := by rw [← hn3]; exact h2_to_1 3 h3
    have h5 : cnt 5 3 = 2 := by rw [← hn4]; exact h1_to_2 4 h4
    have h6 : cnt 6 3 = 1 := by rw [← hn5]; exact h2_to_1 5 h5
    have h0' : cnt 0 3 = 2 := by rw [← hn6]; exact h1_to_2 6 h6
    omega
  · have h1 : cnt 1 3 = 1 := by rw [← hn0]; exact h2_to_1 0 h0
    have h2 : cnt 2 3 = 2 := by rw [← hn1]; exact h1_to_2 1 h1
    have h3 : cnt 3 3 = 1 := by rw [← hn2]; exact h2_to_1 2 h2
    have h4 : cnt 4 3 = 2 := by rw [← hn3]; exact h1_to_2 3 h3
    have h5 : cnt 5 3 = 1 := by rw [← hn4]; exact h2_to_1 4 h4
    have h6 : cnt 6 3 = 2 := by rw [← hn5]; exact h1_to_2 5 h5
    have h0' : cnt 0 3 = 1 := by rw [← hn6]; exact h2_to_1 6 h6
    omega

/-- **Flagship Breakthrough 5 (Genuinely-2D `d = 4` Classical Diagonal 2D Periodic Cutoff `= 7` + Infinite Open Sep)**:
    Strictly beats exact 1D classical diagonal periodic cutoffs at both `d = 4` (`= 4`) and `d = 5` (`= 5`),
    matching `d = 10` 1D classical (`2 + 3 + 5`) with only `d = 4` states! -/
theorem diag_2d_periodic_d4_lower_7_with_open_sep :
    ∃ hH hV : TwoQuditOp 4,
      hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
      (∀ L : ℕ, 2 ≤ L → L < 7 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 7 := by
  refine ⟨diagOpQ d4Per7AdjH, diagOpQ d4Per7AdjV,
    posSemidef_diagOpQ _, posSemidef_diagOpQ _,
    diagOpQ_d4Per7AdjH_ne_zero, diagOpQ_d4Per7AdjV_ne_zero,
    isFF2DOpenQ_d4Per7_all, ?_, not_isFF2DPeriodicQ_d4Per7_7⟩
  intro L hL2 hL7
  have hcases : L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact isFF2DPeriodicQ_d4Per7_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d4Per7_mod3 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d4Per7_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d4Per7_mod5 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d4Per7_even (by decide) (by decide)


/-! ### Part 2: Genuinely-2D `d = 6` Classical Diagonal 2D Periodic Cutoff `= 11` + Infinite Open Sep -/

/-- Horizontal adjacency for the genuinely-2D `d = 6` periodic-cutoff-`11` witness:
    `0 → {0, 3}`, `1 → {4}`, `2 → {3}`, `3 → {5}`, `4 → {1, 2, 5}`, `5 → {1}`
    (a `0`-loop plus the `{2, 3, 5}` block-sum automaton on `{1, 2, 3, 4, 5}`). -/
def d6Per11AdjH : Fin 6 → Fin 6 → Bool
  | 0, 0 | 0, 3 => true
  | 1, 4 => true
  | 2, 3 => true
  | 3, 5 => true
  | 4, 1 | 4, 2 | 4, 5 => true
  | 5, 1 => true
  | _, _ => false

/-- Vertical adjacency for the genuinely-2D `d = 6` periodic-cutoff-`11` witness:
    `0 → {1, 4}`, `1 → {0, 2, 3, 4}`, `2 → {1, 5}`, `3 → {1, 4}`, `4 → {0, 2, 3, 5}`, `5 → {1, 4}`. -/
def d6Per11AdjV : Fin 6 → Fin 6 → Bool
  | 0, 1 | 0, 4 => true
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 => true
  | 2, 1 | 2, 5 => true
  | 3, 1 | 3, 4 => true
  | 4, 0 | 4, 2 | 4, 3 | 4, 5 => true
  | 5, 1 | 5, 4 => true
  | _, _ => false

lemma diagOpQ_d6Per11AdjH_ne_zero : diagOpQ d6Per11AdjH ≠ 0 := by
  intro h0
  have h1 := congr_fun (congr_fun h0 (0, 1)) (0, 1)
  simp [diagOpQ, d6Per11AdjH] at h1

lemma diagOpQ_d6Per11AdjV_ne_zero : diagOpQ d6Per11AdjV ≠ 0 := by
  intro h0
  have h1 := congr_fun (congr_fun h0 (0, 0)) (0, 0)
  simp [diagOpQ, d6Per11AdjV] at h1

/-- Infinite 2D open FF for `d6Per11` via the `2 × 2` pattern `[[0, 0], [4, 1]]`. -/
theorem isFF2DOpenQ_d6Per11_all (L : ℕ) :
    IsFF2DOpenQ (diagOpQ d6Per11AdjH) (diagOpQ d6Per11AdjV) L := by
  rw [isFF2DOpenQ_diag_iff]
  let w : Fin L × Fin L → Fin 6 := fun ⟨r, c⟩ =>
    if r.val % 2 = 0 then 0 else (if c.val % 2 = 0 then 4 else 1)
  refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
  · dsimp only [w]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · simp [hr0, d6Per11AdjH]
    · simp [hr0, d6Per11AdjH]
    · have hc' : (c.val + 1) % 2 = 1 := by omega
      simp [hr1, hc0, hc', d6Per11AdjH]
    · have hc' : (c.val + 1) % 2 = 0 := by omega
      simp [hr1, hc1, hc', d6Per11AdjH]
  · dsimp only [w]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc0, d6Per11AdjV]
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc1, d6Per11AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc0, d6Per11AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc1, d6Per11AdjV]

/-- 2D periodic FF for `d6Per11` on every even torus (`2 ∣ L`, `L ≥ 2`). -/
theorem isFF2DPeriodicQ_d6Per11_even {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF2DPeriodicQ (diagOpQ d6Per11AdjH) (diagOpQ d6Per11AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let w : Fin L × Fin L → Fin 6 := fun ⟨r, c⟩ =>
    if r.val % 2 = 0 then 0 else (if c.val % 2 = 0 then 4 else 1)
  have hmod2 : ∀ x : ℕ, (x + 1) % L % 2 = (x + 1) % 2 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]; rw [hmod2 c.val]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · simp [hr0, d6Per11AdjH]
    · simp [hr0, d6Per11AdjH]
    · have hc' : (c.val + 1) % 2 = 1 := by omega
      simp [hr1, hc0, hc', d6Per11AdjH]
    · have hc' : (c.val + 1) % 2 = 0 := by omega
      simp [hr1, hc1, hc', d6Per11AdjH]
  · dsimp only [w]; rw [hmod2 r.val]
    have hrm : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
    have hcm : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hrm with hr0 | hr1 <;> rcases hcm with hc0 | hc1
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc0, d6Per11AdjV]
    · have hr' : (r.val + 1) % 2 = 1 := by omega
      simp [hr0, hr', hc1, d6Per11AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc0, d6Per11AdjV]
    · have hr' : (r.val + 1) % 2 = 0 := by omega
      simp [hr1, hr', hc1, d6Per11AdjV]

/-- 2D periodic FF for `d6Per11` on every torus with `3 ∣ L` (`L ≥ 2`), via circulant `![1, 4, 5]`. -/
theorem isFF2DPeriodicQ_d6Per11_mod3 {L : ℕ} (hL : 2 ≤ L) (h3 : L % 3 = 0) :
    IsFF2DPeriodicQ (diagOpQ d6Per11AdjH) (diagOpQ d6Per11AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let pat3 : Fin 3 → Fin 6 := ![1, 4, 5]
  let w : Fin L × Fin L → Fin 6 := fun ⟨r, c⟩ => pat3 ⟨(c.val + r.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hmod3 : ∀ x : ℕ, (x + 1) % L % 3 = (x + 1) % 3 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h3)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + r.val) % 3 = ((c.val + r.val) % 3 + 1) % 3 := by
      have h1 : ((c.val + 1) % L + r.val) % 3 = (((c.val + 1) % L) % 3 + r.val) % 3 := by omega
      rw [h1, hmod3 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + r.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨((c.val + r.val) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + r.val) % 3 = 0 ∨ (c.val + r.val) % 3 = 1 ∨ (c.val + r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, pat3, d6Per11AdjH]
  · dsimp only [w]
    have hr' : (c.val + (r.val + 1) % L) % 3 = ((c.val + r.val) % 3 + 1) % 3 := by
      have h1 : (c.val + (r.val + 1) % L) % 3 = (c.val + ((r.val + 1) % L) % 3) % 3 := by omega
      rw [h1, hmod3 r.val]; omega
    have hfin : (⟨(c.val + (r.val + 1) % L) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨((c.val + r.val) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + r.val) % 3 = 0 ∨ (c.val + r.val) % 3 = 1 ∨ (c.val + r.val) % 3 = 2 := by omega
    rcases hrem with h | h | h <;> simp [h, pat3, d6Per11AdjV]

/-- 2D periodic FF for `d6Per11` on every torus with `5 ∣ L` (`L ≥ 2`), via circulant `![1, 4, 2, 3, 5]`. -/
theorem isFF2DPeriodicQ_d6Per11_mod5 {L : ℕ} (hL : 2 ≤ L) (h5 : L % 5 = 0) :
    IsFF2DPeriodicQ (diagOpQ d6Per11AdjH) (diagOpQ d6Per11AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let pat5 : Fin 5 → Fin 6 := ![1, 4, 2, 3, 5]
  let w : Fin L × Fin L → Fin 6 := fun ⟨r, c⟩ =>
    pat5 ⟨(c.val + 2 * r.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hmod5 : ∀ x : ℕ, (x + 1) % L % 5 = (x + 1) % 5 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + 2 * r.val) % 5 = ((c.val + 2 * r.val) % 5 + 1) % 5 := by
      have h1 : ((c.val + 1) % L + 2 * r.val) % 5 = (((c.val + 1) % L) % 5 + 2 * r.val) % 5 := by omega
      rw [h1, hmod5 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + 2 * r.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((c.val + 2 * r.val) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + 2 * r.val) % 5 = 0 ∨ (c.val + 2 * r.val) % 5 = 1 ∨
        (c.val + 2 * r.val) % 5 = 2 ∨ (c.val + 2 * r.val) % 5 = 3 ∨ (c.val + 2 * r.val) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;> simp [h, pat5, d6Per11AdjH]
  · dsimp only [w]
    have hr' : (c.val + 2 * ((r.val + 1) % L)) % 5 = ((c.val + 2 * r.val) % 5 + 2) % 5 := by
      have h1 : (c.val + 2 * ((r.val + 1) % L)) % 5 = (c.val + 2 * (((r.val + 1) % L) % 5)) % 5 := by omega
      rw [h1, hmod5 r.val]; omega
    have hfin : (⟨(c.val + 2 * ((r.val + 1) % L)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((c.val + 2 * r.val) % 5 + 2) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + 2 * r.val) % 5 = 0 ∨ (c.val + 2 * r.val) % 5 = 1 ∨
        (c.val + 2 * r.val) % 5 = 2 ∨ (c.val + 2 * r.val) % 5 = 3 ∨ (c.val + 2 * r.val) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;> simp [h, pat5, d6Per11AdjV]

/-- 2D periodic FF for `d6Per11` on every torus with `7 ∣ L` (`L ≥ 2`), via circulant `![1, 4, 1, 4, 2, 3, 5]`. -/
theorem isFF2DPeriodicQ_d6Per11_mod7 {L : ℕ} (hL : 2 ≤ L) (h7 : L % 7 = 0) :
    IsFF2DPeriodicQ (diagOpQ d6Per11AdjH) (diagOpQ d6Per11AdjV) L := by
  rw [isFF2DPeriodicQ_diag_iff hL]
  let pat7 : Fin 7 → Fin 6 := ![1, 4, 1, 4, 2, 3, 5]
  let w : Fin L × Fin L → Fin 6 := fun ⟨r, c⟩ =>
    pat7 ⟨(c.val + 3 * r.val) % 7, Nat.mod_lt _ (by decide)⟩
  have hmod7 : ∀ x : ℕ, (x + 1) % L % 7 = (x + 1) % 7 := fun x =>
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h7)
  refine ⟨w, fun r c => ?_, fun r c => ?_⟩
  · dsimp only [w]
    have hc' : ((c.val + 1) % L + 3 * r.val) % 7 = ((c.val + 3 * r.val) % 7 + 1) % 7 := by
      have h1 : ((c.val + 1) % L + 3 * r.val) % 7 = (((c.val + 1) % L) % 7 + 3 * r.val) % 7 := by omega
      rw [h1, hmod7 c.val]; omega
    have hfin : (⟨((c.val + 1) % L + 3 * r.val) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
        ⟨((c.val + 3 * r.val) % 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc'
    rw [hfin]
    have hrem : (c.val + 3 * r.val) % 7 = 0 ∨ (c.val + 3 * r.val) % 7 = 1 ∨
        (c.val + 3 * r.val) % 7 = 2 ∨ (c.val + 3 * r.val) % 7 = 3 ∨
        (c.val + 3 * r.val) % 7 = 4 ∨ (c.val + 3 * r.val) % 7 = 5 ∨ (c.val + 3 * r.val) % 7 = 6 := by omega
    rcases hrem with h | h | h | h | h | h | h <;> simp [h, pat7, d6Per11AdjH]
  · dsimp only [w]
    have hr' : (c.val + 3 * ((r.val + 1) % L)) % 7 = ((c.val + 3 * r.val) % 7 + 3) % 7 := by
      have h1 : (c.val + 3 * ((r.val + 1) % L)) % 7 = (c.val + 3 * (((r.val + 1) % L) % 7)) % 7 := by omega
      rw [h1, hmod7 r.val]; omega
    have hfin : (⟨(c.val + 3 * ((r.val + 1) % L)) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
        ⟨((c.val + 3 * r.val) % 7 + 3) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext hr'
    rw [hfin]
    have hrem : (c.val + 3 * r.val) % 7 = 0 ∨ (c.val + 3 * r.val) % 7 = 1 ∨
        (c.val + 3 * r.val) % 7 = 2 ∨ (c.val + 3 * r.val) % 7 = 3 ∨
        (c.val + 3 * r.val) % 7 = 4 ∨ (c.val + 3 * r.val) % 7 = 5 ∨ (c.val + 3 * r.val) % 7 = 6 := by omega
    rcases hrem with h | h | h | h | h | h | h <;> simp [h, pat7, d6Per11AdjV]

/-! ##### Pure Counting & Parity Proof of `11 × 11` Torus Frustration (`d = 6`, Zero Enumeration!) -/

/-- **2D Periodic Frustration at `L = 11` (`d = 6`, Pure Counting & Parity Proof)**:
    1. No cell can take state `0` (otherwise its row is all `0`s, forcing the row below to lie in
       `{1, 4}`, which alternates `1 ↔ 4` — impossible on an odd 11-ring).
    2. In every non-zero row `r`, horizontal rules enforce `#1 = #4`, `#2 = #3 ≤ #5 ≤ #4`, and
       `2 * #4 + #2 + #3 + #5 = 11`, hence `#4(r) ≥ 3`.
    3. Vertical transitions `4 →_V {2, 3, 5}` yield `#4(r) + 2 * #4(r + 1) ≤ 11`, forcing
       `#4(r) ∈ {3, 4}` for every row and forbidding adjacent `4`s (`#4(r) = 4 → #4(r + 1) = 3`).
    4. Any row with `#4 = 3` has `#2 = #3 = 1, #5 = 3 = #1`, forbidding `(4, 1)` horizontally;
       tracking the unique `2 → 3 → 5 → 1 → 4 → 5` segment proves adjacent `3`s are impossible
       (`#4(r) = 3 → #4(r + 1) = 4`).
    5. Alternating `#4(r) ∈ {3, 4}` around an odd 11-ring gives a contradiction! -/
theorem not_isFF2DPeriodicQ_d6Per11_11 :
    ¬ IsFF2DPeriodicQ (diagOpQ d6Per11AdjH) (diagOpQ d6Per11AdjV) 11 := by
  rw [isFF2DPeriodicQ_diag_iff (by decide)]
  rintro ⟨w, hH, hV⟩
  let next11 : Fin 11 → Fin 11 := fun i => ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
  let prev11 : Fin 11 → Fin 11 := fun i => ⟨(i.val + 10) % 11, Nat.mod_lt _ (by decide)⟩
  have hnext_prev : ∀ i : Fin 11, next11 (prev11 i) = i := fun i => Fin.ext (by dsimp [next11, prev11]; omega)
  have hprev_next : ∀ i : Fin 11, prev11 (next11 i) = i := fun i => Fin.ext (by dsimp [next11, prev11]; omega)
  have hnext_inj : Function.Injective next11 := fun a b h => by
    have := congr_arg prev11 h; rwa [hprev_next, hprev_next] at this
  have hH' : ∀ r c : Fin 11, d6Per11AdjH (w (r, c)) (w (r, next11 c)) = true := hH
  have hV' : ∀ r c : Fin 11, d6Per11AdjV (w (r, c)) (w (next11 r, c)) = true := hV
  -- Local adjacency characterizations (tiny `Fin 6` checks)
  have hH_to0 : ∀ a : Fin 6, d6Per11AdjH a 0 = true → a = 0 := by decide
  have hH_from1 : ∀ b : Fin 6, d6Per11AdjH 1 b = true → b = 4 := by decide
  have hH_to4 : ∀ a : Fin 6, d6Per11AdjH a 4 = true → a = 1 := by decide
  have hH_from2 : ∀ b : Fin 6, d6Per11AdjH 2 b = true → b = 3 := by decide
  have hH_from3 : ∀ b : Fin 6, d6Per11AdjH 3 b = true → b = 5 := by decide
  have hH_to3_nz : ∀ a : Fin 6, a ≠ 0 → d6Per11AdjH a 3 = true → a = 2 := by decide
  have hH_from5 : ∀ b : Fin 6, d6Per11AdjH 5 b = true → b = 1 := by decide
  have hH_from4 : ∀ b : Fin 6, d6Per11AdjH 4 b = true → b = 1 ∨ b = 2 ∨ b = 5 := by decide
  have hV_from0 : ∀ b : Fin 6, d6Per11AdjV 0 b = true → b = 1 ∨ b = 4 := by decide
  have hV_from4_nz : ∀ b : Fin 6, b ≠ 0 → d6Per11AdjV 4 b = true → b = 2 ∨ b = 3 ∨ b = 5 := by decide
  have hV_from3 : ∀ b : Fin 6, d6Per11AdjV 3 b = true → b = 1 ∨ b = 4 := by decide
  have hV_from5 : ∀ b : Fin 6, d6Per11AdjV 5 b = true → b = 1 ∨ b = 4 := by decide
  have hV_from1_nz : ∀ b : Fin 6, b ≠ 0 → d6Per11AdjV 1 b = true → b = 2 ∨ b = 3 ∨ b = 4 := by decide
  -- Step 1: No cell can be `0`!
  have hno0 : ∀ r c : Fin 11, w (r, c) ≠ 0 := by
    intro r c0 hc0
    have hstep0 : ∀ k : Fin 11, w (r, k) = 0 → w (r, prev11 k) = 0 := fun k hk => by
      have h1 := hH' r (prev11 k); rw [hnext_prev, hk] at h1; exact hH_to0 _ h1
    have hiter0 : ∀ n : ℕ, w (r, prev11^[n] c0) = 0 := by
      intro n; induction n with
      | zero => exact hc0
      | succ n ih => rw [Function.iterate_succ_apply']; exact hstep0 _ ih
    have hall0 : ∀ c : Fin 11, w (r, c) = 0 := by
      have hiter_val : ∀ n : ℕ, (prev11^[n] c0).val = (c0.val + 10 * n) % 11 := by
        intro n; induction n with
        | zero => simp [Nat.mod_eq_of_lt c0.isLt]
        | succ n ih =>
          rw [Function.iterate_succ_apply']; dsimp only [prev11]; rw [ih]; omega
      intro c
      have hreach : prev11^[((c0.val + 11 - c.val) % 11)] c0 = c :=
        Fin.ext (by rw [hiter_val]; omega)
      rw [← hreach]; exact hiter0 _
    let r1 := next11 r
    have h14 : ∀ c : Fin 11, w (r1, c) = 1 ∨ w (r1, c) = 4 := fun c => by
      have hv := hV' r c; rw [hall0 c] at hv; exact hV_from0 _ hv
    have hflip0 : ∀ c : Fin 11,
        (w (r1, c) = 1 → w (r1, next11 c) = 4) ∧ (w (r1, c) = 4 → w (r1, next11 c) = 1) := fun c => by
      have hh := hH' r1 c
      constructor
      · intro h1; rw [h1] at hh; exact hH_from1 _ hh
      · intro h4; rw [h4] at hh
        rcases h14 (next11 c) with hn | hn
        · exact hn
        · rw [hn] at hh; exact Bool.noConfusion hh
    have hn0 : next11 0 = 1 := rfl; have hn1 : next11 1 = 2 := rfl; have hn2 : next11 2 = 3 := rfl
    have hn3 : next11 3 = 4 := rfl; have hn4 : next11 4 = 5 := rfl; have hn5 : next11 5 = 6 := rfl
    have hn6 : next11 6 = 7 := rfl; have hn7 : next11 7 = 8 := rfl; have hn8 : next11 8 = 9 := rfl
    have hn9 : next11 9 = 10 := rfl; have hn10 : next11 10 = 0 := rfl
    rcases h14 0 with h0 | h0
    · have h1 : w (r1, 1) = 4 := by rw [← hn0]; exact (hflip0 0).1 h0
      have h2 : w (r1, 2) = 1 := by rw [← hn1]; exact (hflip0 1).2 h1
      have h3 : w (r1, 3) = 4 := by rw [← hn2]; exact (hflip0 2).1 h2
      have h4 : w (r1, 4) = 1 := by rw [← hn3]; exact (hflip0 3).2 h3
      have h5 : w (r1, 5) = 4 := by rw [← hn4]; exact (hflip0 4).1 h4
      have h6 : w (r1, 6) = 1 := by rw [← hn5]; exact (hflip0 5).2 h5
      have h7 : w (r1, 7) = 4 := by rw [← hn6]; exact (hflip0 6).1 h6
      have h8 : w (r1, 8) = 1 := by rw [← hn7]; exact (hflip0 7).2 h7
      have h9 : w (r1, 9) = 4 := by rw [← hn8]; exact (hflip0 8).1 h8
      have h10 : w (r1, 10) = 1 := by rw [← hn9]; exact (hflip0 9).2 h9
      have h0' : w (r1, 0) = 4 := by rw [← hn10]; exact (hflip0 10).1 h10
      rw [h0] at h0'; exact absurd h0' (by decide)
    · have h1 : w (r1, 1) = 1 := by rw [← hn0]; exact (hflip0 0).2 h0
      have h2 : w (r1, 2) = 4 := by rw [← hn1]; exact (hflip0 1).1 h1
      have h3 : w (r1, 3) = 1 := by rw [← hn2]; exact (hflip0 2).2 h2
      have h4 : w (r1, 4) = 4 := by rw [← hn3]; exact (hflip0 3).1 h3
      have h5 : w (r1, 5) = 1 := by rw [← hn4]; exact (hflip0 4).2 h4
      have h6 : w (r1, 6) = 4 := by rw [← hn5]; exact (hflip0 5).1 h5
      have h7 : w (r1, 7) = 1 := by rw [← hn6]; exact (hflip0 6).2 h6
      have h8 : w (r1, 8) = 4 := by rw [← hn7]; exact (hflip0 7).1 h7
      have h9 : w (r1, 9) = 1 := by rw [← hn8]; exact (hflip0 8).2 h8
      have h10 : w (r1, 10) = 4 := by rw [← hn9]; exact (hflip0 9).1 h9
      have h0' : w (r1, 0) = 1 := by rw [← hn10]; exact (hflip0 10).2 h10
      rw [h0] at h0'; exact absurd h0' (by decide)
  -- Step 2: Row color counts
  let S (r : Fin 11) (x : Fin 6) : Finset (Fin 11) := Finset.univ.filter fun c => w (r, c) = x
  let cnt (r : Fin 11) (x : Fin 6) : ℕ := (S r x).card
  have hcnt_sum : ∀ r : Fin 11, cnt r 1 + cnt r 2 + cnt r 3 + cnt r 4 + cnt r 5 = 11 := by
    intro r
    have hsum6 : ∑ x : Fin 6, cnt r x = 11 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin 11 => w (r, c))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [cnt, S] using h.symm
    have h0 : cnt r 0 = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; exact hno0 r c
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0] at hsum6
    change 0 + (cnt r 1 + (cnt r 2 + (cnt r 3 + (cnt r 4 + cnt r 5)))) = 11 at hsum6
    omega
  have hcnt14 : ∀ r : Fin 11, cnt r 1 = cnt r 4 := fun r => by
    refine Finset.card_bij (fun c _ => next11 c) ?_ (fun a _ b _ h => hnext_inj h) ?_
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hh := hH' r c; rw [hc] at hh; exact hH_from1 _ hh
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨prev11 c, ?_, hnext_prev c⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hh := hH' r (prev11 c); rw [hnext_prev, hc] at hh; exact hH_to4 _ hh
  have hcnt23 : ∀ r : Fin 11, cnt r 2 = cnt r 3 := fun r => by
    refine Finset.card_bij (fun c _ => next11 c) ?_ (fun a _ b _ h => hnext_inj h) ?_
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hh := hH' r c; rw [hc] at hh; exact hH_from2 _ hh
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨prev11 c, ?_, hnext_prev c⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hh := hH' r (prev11 c); rw [hnext_prev, hc] at hh
      exact hH_to3_nz _ (hno0 r (prev11 c)) hh
  have hcnt3_le5 : ∀ r : Fin 11, cnt r 3 ≤ cnt r 5 := fun r => by
    refine Finset.card_le_card_of_injOn next11 ?_ (fun a _ b _ h => hnext_inj h)
    intro c hc
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hh := hH' r c; rw [hc] at hh; exact hH_from3 _ hh
  have hcnt5_le1 : ∀ r : Fin 11, cnt r 5 ≤ cnt r 1 := fun r => by
    refine Finset.card_le_card_of_injOn next11 ?_ (fun a _ b _ h => hnext_inj h)
    intro c hc
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hh := hH' r c; rw [hc] at hh; exact hH_from5 _ hh
  have hcnt4_ge3 : ∀ r : Fin 11, 3 ≤ cnt r 4 := fun r => by
    have hs := hcnt_sum r; have h14 := hcnt14 r; have h23 := hcnt23 r
    have h35 := hcnt3_le5 r; have h51 := hcnt5_le1 r; omega
  -- Step 3: Vertical `4 →_V {2, 3, 5}` gives `cnt r 4 + 2 * cnt (next11 r) 4 ≤ 11`!
  have hcnt4_step : ∀ r : Fin 11, cnt r 4 + 2 * cnt (next11 r) 4 ≤ 11 := fun r => by
    have hsub : S r 4 ⊆ S (next11 r) 2 ∪ S (next11 r) 3 ∪ S (next11 r) 5 := by
      intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
      have hv := hV' r c; rw [hc] at hv
      rcases hV_from4_nz _ (hno0 (next11 r) c) hv with h2 | h3 | h5
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h5
    have hle : cnt r 4 ≤ cnt (next11 r) 2 + cnt (next11 r) 3 + cnt (next11 r) 5 := by
      calc cnt r 4 ≤ (S (next11 r) 2 ∪ S (next11 r) 3 ∪ S (next11 r) 5).card := Finset.card_le_card hsub
        _ ≤ (S (next11 r) 2 ∪ S (next11 r) 3).card + (S (next11 r) 5).card := Finset.card_union_le _ _
        _ ≤ (S (next11 r) 2).card + (S (next11 r) 3).card + (S (next11 r) 5).card := by
            have := Finset.card_union_le (S (next11 r) 2) (S (next11 r) 3); omega
    have hs := hcnt_sum (next11 r); have h14 := hcnt14 (next11 r); omega
  have hcnt4_34 : ∀ r : Fin 11, cnt r 4 = 3 ∨ cnt r 4 = 4 := fun r => by
    have hge := hcnt4_ge3 r
    have hst := hcnt4_step (prev11 r); rw [hnext_prev] at hst
    have hgep := hcnt4_ge3 (prev11 r); omega
  have h4_to_3 : ∀ r : Fin 11, cnt r 4 = 4 → cnt (next11 r) 4 = 3 := fun r h4 => by
    have hst := hcnt4_step r; have h34 := hcnt4_34 (next11 r); omega
  -- Step 4: Any row with `#4 = 3` forbids `(4, 1)` horizontally, forcing `#4(next11 r) = 4`!
  have hno41_of_3 : ∀ ρ : Fin 11, cnt ρ 4 = 3 →
      ∀ c : Fin 11, ¬ (w (ρ, c) = 4 ∧ w (ρ, next11 c) = 1) := by
    intro ρ h3 c ⟨hc4, hc1⟩
    have h5eq1 : cnt ρ 5 = cnt ρ 1 := by
      have hs := hcnt_sum ρ; have h14 := hcnt14 ρ; have h23 := hcnt23 ρ
      have h35 := hcnt3_le5 ρ; have h51 := hcnt5_le1 ρ; omega
    have himg_sub : (S ρ 5).image next11 ⊆ S ρ 1 := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hh := hH' ρ a; rw [ha] at hh; exact hH_from5 _ hh
    have himg_card : ((S ρ 5).image next11).card = (S ρ 1).card := by
      rw [Finset.card_image_of_injective _ hnext_inj]; exact h5eq1
    have himg_eq : (S ρ 5).image next11 = S ρ 1 := Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    have hmem : next11 c ∈ (S ρ 5).image next11 := by
      rw [himg_eq]; simp [S, hc1]
    rcases Finset.mem_image.mp hmem with ⟨a, ha, heq⟩
    have hac : a = c := hnext_inj heq
    rw [hac] at ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hc4] at ha; exact absurd ha (by decide)
  have h3_to_4 : ∀ r : Fin 11, cnt r 4 = 3 → cnt (next11 r) 4 = 4 := by
    intro r h3
    rcases hcnt4_34 (next11 r) with h3' | h4'
    · exfalso
      have h2eq1 : cnt r 2 = 1 := by
        have hs := hcnt_sum r; have h14 := hcnt14 r; have h23 := hcnt23 r
        have h35 := hcnt3_le5 r; have h51 := hcnt5_le1 r; omega
      obtain ⟨c0, hc0_mem⟩ := Finset.card_pos.mp (show 0 < (S r 2).card by dsimp [cnt] at h2eq1; omega)
      have hc0 : w (r, c0) = 2 := (Finset.mem_filter.mp hc0_mem).2
      have huniq2 : ∀ c : Fin 11, w (r, c) = 2 → c = c0 := fun c hc => by
        have hmem : c ∈ S r 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rcases Finset.card_eq_one.mp h2eq1 with ⟨u, hu⟩
        have h1 : c = u := Finset.mem_singleton.mp (hu ▸ hmem)
        have h2 : c0 = u := Finset.mem_singleton.mp (hu ▸ hc0_mem)
        exact h1.trans h2.symm
      let c1 := next11 c0
      let c2 := next11 c1
      let c3 := next11 c2
      let c4 := next11 c3
      let c5 := next11 c4
      have hc1_v : c1.val = (c0.val + 1) % 11 := rfl
      have hc2_v : c2.val = (c0.val + 2) % 11 := by change (c1.val + 1) % 11 = _; rw [hc1_v]; omega
      have hc3_v : c3.val = (c0.val + 3) % 11 := by change (c2.val + 1) % 11 = _; rw [hc2_v]; omega
      have hc4_v : c4.val = (c0.val + 4) % 11 := by change (c3.val + 1) % 11 = _; rw [hc3_v]; omega
      have hc5_v : c5.val = (c0.val + 5) % 11 := by change (c4.val + 1) % 11 = _; rw [hc4_v]; omega
      have hc1 : w (r, c1) = 3 := by have hh := hH' r c0; rw [hc0] at hh; exact hH_from2 _ hh
      have hc2 : w (r, c2) = 5 := by have hh := hH' r c1; rw [hc1] at hh; exact hH_from3 _ hh
      have hc3 : w (r, c3) = 1 := by have hh := hH' r c2; rw [hc2] at hh; exact hH_from5 _ hh
      have hc4 : w (r, c4) = 4 := by have hh := hH' r c3; rw [hc3] at hh; exact hH_from1 _ hh
      have hc5_ne : c5 ≠ c0 := by intro h; have hv := congr_arg Fin.val h; rw [hc5_v] at hv; omega
      have hc5 : w (r, c5) = 5 := by
        have hh := hH' r c4; rw [hc4] at hh
        rcases hH_from4 _ hh with h1 | h2 | h5
        · exact absurd ⟨hc4, h1⟩ (hno41_of_3 r h3 c4)
        · exact absurd (huniq2 c5 h2) hc5_ne
        · exact h5
      let r' := next11 r
      have hb1 : w (r', c1) = 1 ∨ w (r', c1) = 4 := by
        have hv := hV' r c1; rw [hc1] at hv; exact hV_from3 _ hv
      have hb2 : w (r', c2) = 1 ∨ w (r', c2) = 4 := by
        have hv := hV' r c2; rw [hc2] at hv; exact hV_from5 _ hv
      rcases hb1 with hb1_1 | hb1_4
      · have hb2_4 : w (r', c2) = 4 := by have hh := hH' r' c1; rw [hb1_1] at hh; exact hH_from1 _ hh
        have hb3_2 : w (r', c3) = 2 := by
          have hh := hH' r' c2; rw [hb2_4] at hh
          have hv := hV' r c3; rw [hc3] at hv
          have hv' := hV_from1_nz _ (hno0 r' c3) hv
          rcases hH_from4 _ hh with h1 | h2 | h5
          · exact absurd ⟨hb2_4, h1⟩ (hno41_of_3 r' h3' c2)
          · exact h2
          · rw [h5] at hv'; rcases hv' with h | h | h <;> exact absurd h (by decide)
        have hb4_3 : w (r', c4) = 3 := by have hh := hH' r' c3; rw [hb3_2] at hh; exact hH_from2 _ hh
        have hb5_5 : w (r', c5) = 5 := by have hh := hH' r' c4; rw [hb4_3] at hh; exact hH_from3 _ hh
        have hv5 := hV' r c5; rw [hc5, hb5_5] at hv5
        exact Bool.noConfusion hv5
      · rcases hb2 with hb2_1 | hb2_4
        · exact hno41_of_3 r' h3' c1 ⟨hb1_4, hb2_1⟩
        · have hh := hH' r' c1; rw [hb1_4, hb2_4] at hh; exact Bool.noConfusion hh
    · exact h4'
  -- Step 5: Odd-ring parity flip contradiction!
  have hn0 : next11 0 = 1 := rfl; have hn1 : next11 1 = 2 := rfl; have hn2 : next11 2 = 3 := rfl
  have hn3 : next11 3 = 4 := rfl; have hn4 : next11 4 = 5 := rfl; have hn5 : next11 5 = 6 := rfl
  have hn6 : next11 6 = 7 := rfl; have hn7 : next11 7 = 8 := rfl; have hn8 : next11 8 = 9 := rfl
  have hn9 : next11 9 = 10 := rfl; have hn10 : next11 10 = 0 := rfl
  rcases hcnt4_34 0 with h0 | h0
  · have h1 : cnt 1 4 = 4 := by rw [← hn0]; exact h3_to_4 0 h0
    have h2 : cnt 2 4 = 3 := by rw [← hn1]; exact h4_to_3 1 h1
    have h3 : cnt 3 4 = 4 := by rw [← hn2]; exact h3_to_4 2 h2
    have h4 : cnt 4 4 = 3 := by rw [← hn3]; exact h4_to_3 3 h3
    have h5 : cnt 5 4 = 4 := by rw [← hn4]; exact h3_to_4 4 h4
    have h6 : cnt 6 4 = 3 := by rw [← hn5]; exact h4_to_3 5 h5
    have h7 : cnt 7 4 = 4 := by rw [← hn6]; exact h3_to_4 6 h6
    have h8 : cnt 8 4 = 3 := by rw [← hn7]; exact h4_to_3 7 h7
    have h9 : cnt 9 4 = 4 := by rw [← hn8]; exact h3_to_4 8 h8
    have h10 : cnt 10 4 = 3 := by rw [← hn9]; exact h4_to_3 9 h9
    have h0' : cnt 0 4 = 4 := by rw [← hn10]; exact h3_to_4 10 h10
    omega
  · have h1 : cnt 1 4 = 3 := by rw [← hn0]; exact h4_to_3 0 h0
    have h2 : cnt 2 4 = 4 := by rw [← hn1]; exact h3_to_4 1 h1
    have h3 : cnt 3 4 = 3 := by rw [← hn2]; exact h4_to_3 2 h2
    have h4 : cnt 4 4 = 4 := by rw [← hn3]; exact h3_to_4 3 h3
    have h5 : cnt 5 4 = 3 := by rw [← hn4]; exact h4_to_3 4 h4
    have h6 : cnt 6 4 = 4 := by rw [← hn5]; exact h3_to_4 5 h5
    have h7 : cnt 7 4 = 3 := by rw [← hn6]; exact h4_to_3 6 h6
    have h8 : cnt 8 4 = 4 := by rw [← hn7]; exact h3_to_4 7 h7
    have h9 : cnt 9 4 = 3 := by rw [← hn8]; exact h4_to_3 8 h8
    have h10 : cnt 10 4 = 4 := by rw [← hn9]; exact h3_to_4 9 h9
    have h0' : cnt 0 4 = 3 := by rw [← hn10]; exact h4_to_3 10 h10
    omega

/-- **Flagship Breakthrough 6 (Genuinely-2D `d = 6` Classical Diagonal 2D Periodic Cutoff `= 11` + Infinite Open Sep)**:
    Strictly beats the exact 1D classical diagonal periodic cutoff at `d = 6` (`= 5`) by more than
    `2×`, matching `d = 17` (`2 + 3 + 5 + 7`) 1D classical with only `d = 6` states! -/
theorem diag_2d_periodic_d6_lower_11_with_open_sep :
    ∃ hH hV : TwoQuditOp 6,
      hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
      (∀ L : ℕ, 2 ≤ L → L < 11 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 11 := by
  refine ⟨diagOpQ d6Per11AdjH, diagOpQ d6Per11AdjV,
    posSemidef_diagOpQ _, posSemidef_diagOpQ _,
    diagOpQ_d6Per11AdjH_ne_zero, diagOpQ_d6Per11AdjV_ne_zero,
    isFF2DOpenQ_d6Per11_all, ?_, not_isFF2DPeriodicQ_d6Per11_11⟩
  intro L hL2 hL11
  have hcases : L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isFF2DPeriodicQ_d6Per11_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_mod3 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_mod5 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_mod7 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_even (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_mod3 (by decide) (by decide)
  · exact isFF2DPeriodicQ_d6Per11_even (by decide) (by decide)


/-! ### Part 3: Combined Small-`d` (`d = 3, 4, 5, 6`) Genuinely-2D Periodic Record Summary -/

/-- **Small-`d` Genuinely-2D Classical Diagonal Periodic Records (`d = 3, 4, 5, 6`)**:
    Every `d ∈ {3, 4, 5, 6}` achieves a genuinely-2D (`hH ≠ 0, hV ≠ 0`) periodic cutoff strictly
    beating the exact 1D classical diagonal periodic cutoff (`3 → 5`, `4 → 7`, `5 → 7`, `6 → 11`),
    simultaneously with infinite 2D open frustration-freeness (`∀ L, IsFF2DOpenQ hH hV L`). -/
theorem diag_2d_periodic_small_d_records :
    (∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧ (∀ L : ℕ, 2 ≤ L → L < 5 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 5) ∧
    (∃ hH hV : TwoQuditOp 4, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧ (∀ L : ℕ, 2 ≤ L → L < 7 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 7) ∧
    (∃ hH hV : TwoQuditOp 5, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧ (∀ L : ℕ, 2 ≤ L → L < 7 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 7) ∧
    (∃ hH hV : TwoQuditOp 6, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧ (∀ L : ℕ, 2 ≤ L → L < 11 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 11) :=
  ⟨diag_2d_periodic_qutrit_lower_5_with_open_sep,
   diag_2d_periodic_d4_lower_7_with_open_sep,
   diag_2d_periodic_d5_lower_7_with_open_sep,
   diag_2d_periodic_d6_lower_11_with_open_sep⟩


/-! ### Part 4: 1D & 2D Periodic Non-Elementary Tetration Tower `tower(Ω(log d))` (`seamLiftOp ∘ OneDTower`) -/

private lemma two_pow_ne_one_C_p2 {L : ℕ} (hL : 1 ≤ L) : (2 : ℂ) ^ L ≠ 1 := by
  intro h
  have hN : (2 : ℕ) ^ L = 1 := by exact_mod_cast h
  have hge : 2 ≤ (2 : ℕ) ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  omega

/-- **Flagship Breakthrough 7A (1D Periodic Iterated-Exponential Cutoff `towerFrom t k`)**:
    Composes `seamLiftOp` (`PU2.Wave4Records`) with `qudit_1d_open_iterated_exp_lower`
    (`PU2.OneDTower`): for every tower height `t`, base `k ≥ 2`, and qudit dimension
    `d ≥ 3 * (306^t * k) + 2`, there exists a PSD `h : TwoQuditOp d` with exact finite
    1D periodic cutoff `M > towerFrom t k + 1` (periodic FF for all `2 ≤ L < M`, frustrated
    for all `L ≥ M`). -/
theorem qudit_1d_periodic_iterated_exp_lower {t k d : ℕ} (hk : 2 ≤ k)
    (hd : 3 * (306 ^ t * k) + 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      towerFrom t k + 1 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  let d₀ := 306 ^ t * k
  have hd0 : 0 < d₀ := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨h₀, hh₀, M₀, hM₀_gt, hM₀_ff, hM₀_fr⟩ :=
    qudit_1d_open_iterated_exp_lower (t := t) (k := k) (d := d₀) hk le_rfl
  have ht2 : 2 ≤ towerFrom t k := two_le_towerFrom t hk
  let hBase := seamLiftOp h₀
  have hBase_psd : hBase.PosSemidef := posSemidef_seamLiftOp hh₀
  let h := padOpQ hd hBase
  have h_psd : h.PosSemidef := posSemidef_padOpQ hd hBase_psd
  have hiff : ∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ IsFF1DOpenQ h₀ (L - 1)) := fun L hL =>
    (isFF1DPeriodicQ_padOpQ_iff hd hBase_psd hL).trans
      (isFF1DPeriodicQ_seamLiftOp_iff hd0 hL hh₀)
  refine ⟨h, h_psd, M₀ + 1, by omega, ?_, ?_⟩
  · intro L hL2 hLM
    rw [hiff L hL2]
    exact isFF1DOpenQ_mono (by omega : L - 1 ≤ M₀ - 1) hM₀_ff
  · intro L hLM hperL
    rw [hiff L (by omega)] at hperL
    exact hM₀_fr (isFF1DOpenQ_mono (by omega : M₀ ≤ L - 1) hperL)

/-- **Flagship Breakthrough 7B (Explicit Double-Exponential `2^{2^{Ω(d)}}` 1D Periodic Cutoff)**:
    For all `d ≥ 6 * 306² + 2 = 561818`, there exists a PSD `h : TwoQuditOp d` with exact finite
    1D periodic cutoff `M > 2 ^ (2 ^ ((d - 2) / (3 * 306²))) + 1`. -/
theorem qudit_1d_periodic_double_exp_lower {d : ℕ} (hd : 6 * 306 ^ 2 + 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      2 ^ (2 ^ ((d - 2) / (3 * 306 ^ 2))) + 1 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  let k := (d - 2) / (3 * 306 ^ 2)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hdim : 3 * (306 ^ 2 * k) + 2 ≤ d := by
    have hmul : 3 * 306 ^ 2 * k ≤ d - 2 := Nat.mul_div_le (d - 2) (3 * 306 ^ 2)
    omega
  obtain ⟨h, hpsd, M, hM, hff, hfr⟩ :=
    qudit_1d_periodic_iterated_exp_lower (t := 2) (k := k) hk hdim
  exact ⟨h, hpsd, M, by simpa [towerFrom, k] using hM, hff, hfr⟩

/-- **Flagship Breakthrough 7C (Non-Elementary Tetration Tower `tower(Ω(log d))` in 1D Periodic Rings)**:
    For every height `t` and every qudit dimension `d ≥ 3 * (306^t * 2) + 2`, there exists a PSD
    two-qudit interaction `h : TwoQuditOp d` with an exact finite 1D periodic cutoff
    `M > tower (t + 1) + 1` — shattering Wave 3's `Ω(d² log d)` and EVERY fixed-height exponential
    tower! -/
theorem qudit_1d_periodic_tower_lower {t d : ℕ} (hd : 3 * (306 ^ t * 2) + 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      tower (t + 1) + 1 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  obtain ⟨h, hpsd, M, hM, hff, hfr⟩ :=
    qudit_1d_periodic_iterated_exp_lower (t := t) (k := 2) le_rfl hd
  rw [← tower_succ_eq_towerFrom_two t] at hM
  exact ⟨h, hpsd, M, hM, hff, hfr⟩

/-- **Flagship Breakthrough 7D (1D Periodic Non-Elementary Tetration WITH Infinite Open-vs-Periodic Separation)**:
    For every height `t` and every qudit dimension `d ≥ 3 * (306^t * 2) + 5`, there exists a PSD
    `h : TwoQuditOp d` such that:
    1. `∀ L : ℕ, IsFF1DOpenQ h L` (1D open FF on **EVERY** chain length);
    2. `∃ M > tower (t + 1) + 1` with `∀ L, 2 ≤ L → L < M → IsFF1DPeriodicQ h L` and
       `¬ IsFF1DPeriodicQ h M`. -/
theorem qudit_1d_periodic_tower_with_open_sep {t d : ℕ} (hd : 3 * (306 ^ t * 2) + 5 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      ∃ M : ℕ, tower (t + 1) + 1 < M ∧
        (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
        ¬ IsFF1DPeriodicQ h M := by
  classical
  let d₀ := 306 ^ t * 2
  have hd0 : 0 < d₀ := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have hdim : (3 * d₀ + 2) + (1 + 2 * 1) ≤ d := by dsimp [d₀]; omega
  obtain ⟨h₀, hh₀, M₀, hM₀_gt, hM₀_ff, hM₀_fr⟩ :=
    qudit_1d_open_tower_lower (t := t) (d := d₀) le_rfl
  have ht2 : 2 ≤ tower (t + 1) := by
    rw [tower_succ_eq_towerFrom_two]; exact two_le_towerFrom t le_rfl
  let hA := seamLiftOp h₀
  have hA_psd : hA.PosSemidef := posSemidef_seamLiftOp hh₀
  let α2 : Fin 1 → Fin 1 → ℂ := fun _ _ => 2
  let hB := perQuadOp 1 1 α2
  have hB_psd : hB.PosSemidef := posSemidef_perQuadOp 1 1 α2
  let hSum := directSumOpQ hA hB
  have hSum_psd : hSum.PosSemidef := posSemidef_directSumOpQ hA_psd hB_psd
  let h := padOpQ hdim hSum
  have h_psd : h.PosSemidef := posSemidef_padOpQ hdim hSum_psd
  have hopen_all : ∀ L : ℕ, IsFF1DOpenQ h L := by
    intro L
    by_cases hL2 : 2 ≤ L
    · exact (isFF1DOpenQ_padOpQ_iff hdim hSum_psd hL2).mpr
        (isFF1DOpenQ_directSumOpQ_of_right hA_psd hB_psd (isFF1DOpenQ_perQuadOp_all le_rfl α2 L))
    · refine ⟨fun _ => 1, fun h0 => by simpa using congr_fun h0 (fun _ => ⟨0, by omega⟩), fun i hi => ?_⟩
      omega
  have hper_le : ∀ L : ℕ, 2 ≤ L → L ≤ M₀ → IsFF1DPeriodicQ h L := by
    intro L hL2 hLle
    rw [isFF1DPeriodicQ_padOpQ_iff hdim hSum_psd hL2, isFF1DPeriodicQ_directSumOpQ_iff hA_psd hB_psd hL2]
    left
    rw [isFF1DPeriodicQ_seamLiftOp_iff hd0 hL2 hh₀]
    exact isFF1DOpenQ_mono (by omega : L - 1 ≤ M₀ - 1) hM₀_ff
  let L_bad : ℕ := if (M₀ + 1) % 2 = 1 then M₀ + 1 else M₀ + 2
  have hLbad_odd : L_bad % 2 = 1 := by dsimp [L_bad]; split_ifs with h1 <;> omega
  have hLbad_ge : M₀ + 1 ≤ L_bad := by dsimp [L_bad]; split_ifs <;> omega
  have hLbad_ge3 : 3 ≤ L_bad := by omega
  have hnot_bad : ¬ IsFF1DPeriodicQ h L_bad := by
    rw [isFF1DPeriodicQ_padOpQ_iff hdim hSum_psd (by omega),
        isFF1DPeriodicQ_directSumOpQ_iff hA_psd hB_psd (by omega)]
    rintro (h1 | h2)
    · rw [isFF1DPeriodicQ_seamLiftOp_iff hd0 (by omega) hh₀] at h1
      exact hM₀_fr (isFF1DOpenQ_mono (by omega : M₀ ≤ L_bad - 1) h1)
    · rw [isFF1DPeriodicQ_perQuadOp_odd_iff α2 hLbad_ge3 hLbad_odd] at h2
      rcases h2 with ⟨_, _, hpow⟩
      exact two_pow_ne_one_C_p2 (by omega : 1 ≤ L_bad) hpow
  have hex_bad : ∃ L : ℕ, 2 ≤ L ∧ ¬ IsFF1DPeriodicQ h L := ⟨L_bad, by omega, hnot_bad⟩
  let M := Nat.find hex_bad
  have hM_spec : 2 ≤ M ∧ ¬ IsFF1DPeriodicQ h M := Nat.find_spec hex_bad
  have hM_gt : tower (t + 1) + 1 < M := by
    by_contra hle; exact hM_spec.2 (hper_le M hM_spec.1 (by omega))
  refine ⟨h, h_psd, hopen_all, M, hM_gt, ?_, hM_spec.2⟩
  intro L hL2 hLM
  by_contra hnot
  exact Nat.find_min hex_bad hLM ⟨hL2, hnot⟩

/-- **Flagship Breakthrough 7E (2D Periodic Non-Elementary Tetration Tower `tower(Ω(log d))`)**:
    Setting `hV = 0` lifts `qudit_1d_periodic_tower_lower` directly to 2D periodic tori! -/
theorem qudit_2d_periodic_tower_lower_from_1d {t d : ℕ} (hd : 3 * (306 ^ t * 2) + 2 ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ ∃ M : ℕ,
      tower (t + 1) + 1 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ hH hV L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF2DPeriodicQ hH hV L) := by
  obtain ⟨h, hpsd, M, hM, hff, hfr⟩ := qudit_1d_periodic_tower_lower hd
  have ht2 : 2 ≤ tower (t + 1) := by
    rw [tower_succ_eq_towerFrom_two]; exact two_le_towerFrom t le_rfl
  refine ⟨h, 0, hpsd, Matrix.PosSemidef.zero, M, hM, ?_, ?_⟩
  · intro L hL2 hLM
    exact (isFF2DPeriodicQ_zeroV_iff h hL2).mpr (hff L hL2 hLM)
  · intro L hLM h2d
    exact hfr L hLM ((isFF2DPeriodicQ_zeroV_iff h (by omega)).mp h2d)

end PU2
