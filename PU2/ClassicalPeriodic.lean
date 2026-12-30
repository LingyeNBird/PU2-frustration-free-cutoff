module

public import PU2.QuditBasic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section


/-!
# PU2.ClassicalPeriodic: Exact Classical Diagonal 1D Periodic Cutoffs (`d = 2..12`), `d = 13` Jump & Universal Primality

Establishes the complete exact hierarchy of classical diagonal 1D periodic frustration-freeness
cutoffs for ALL `2 ≤ d ≤ 12`, the jump at `d = 13`, and a universal primality theorem for ALL `d`:

- **Universal Divisibility & Primality Theorem (ALL `d ≥ 1`)**
  (`diag_1d_periodic_dvd_mono`, `diag_1d_periodic_first_frustrated_prime`):
  For every `d ≥ 1` and every classical diagonal Hamiltonian `h = diagOpQ adj`, periodic
  frustration-freeness is closed under divisibility (`a ∣ b`), and consequently the smallest
  frustrated periodic ring length `M ≥ 2` is **ALWAYS A PRIME NUMBER**!
- **`d = 2, 3, 4`: exact cutoff `= 3`** (`diag_1d_periodic_cutoff_d4_upper`, `diag_1d_periodic_cutoff_d4_sharp`).
- **`d = 5, 6`: exact cutoff `= 5`** (`diag_1d_periodic_cutoff_d5_upper`, `diag_1d_periodic_cutoff_d6_upper`,
  `diag_1d_periodic_cutoff_d5_sharp`, `diag_1d_periodic_cutoff_d6_sharp`).
- **`d = 7, 8, 9`: exact cutoff `= 7`** (`diag_1d_periodic_cutoff_d_le_9_upper`,
  `diag_1d_periodic_cutoff_d7_exact`, `diag_1d_periodic_cutoff_d8_exact`, `diag_1d_periodic_cutoff_d9_exact`):
  Disjoint 2-cycle plus chorded 5-cycle (`C_2 ⊔ (C_3 ∪ C_5)`) achieves `≥ 7`, while for all `d ≤ 9`,
  FF at `2, 3, 5, 7` implies FF at EVERY `L ≥ 2` (since disjoint `C_2, C_3, C_5` require `2 + 3 + 5 = 10` vertices!).
- **`d = 10, 11, 12`: exact cutoff `= 11`** (`diag_1d_periodic_cutoff_d_le_12_upper`,
  `diag_1d_periodic_cutoff_d10_exact`, `diag_1d_periodic_cutoff_d11_exact`, `diag_1d_periodic_cutoff_d12_exact`):
  Our 10-vertex **bridged-cycle digraph** `C_2 ⊔ (C_3 ↔ C_5 via C_7)` achieves `≥ 11` (beating the
  naive unbridged 12-vertex construction!), while for all `d ≤ 12`, FF at `2, 3, 5, 7, 11` implies
  FF at EVERY `L ≥ 2`!
- **`d = 13`: lower bound `≥ 13`** (`diag_1d_periodic_cutoff_d13_lower_13`):
  Our 13-vertex bridged-cycle digraph `C_2 ⊔ (C_3 ↔ (C_5 ∪ C_7) via C_{11})` is periodic FF for ALL
  `2 ≤ L ≤ 12` and frustrated at `L = 13`!
-/

namespace PU2

/-! ### Part 1: Reusable Walk-Gluing Lemmas (Arbitrary `d`) -/

/-- A self-loop `adj x x = true` yields a valid closed walk of every length `L ≥ 2`. -/
lemma diag_periodic_all_of_selfLoop {d : ℕ} (adj : Fin d → Fin d → Bool) {x : Fin d}
    (hx : adj x x = true) : ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  intro L hL
  rw [isFF1DPeriodicQ_diag_iff adj hL]
  exact ⟨fun _ => x, fun _ => hx⟩

/-- A 2-cycle `a ↔ b` yields a valid closed walk of every even length `L ≥ 2`. -/
lemma diag_periodic_even_of_twoCycle {d : ℕ} (adj : Fin d → Fin d → Bool) {a b : Fin d}
    (hab : adj a b = true) (hba : adj b a = true) {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF1DPeriodicQ (diagOpQ adj) L := by
  rw [isFF1DPeriodicQ_diag_iff adj hL]
  refine ⟨fun k => if k.val % 2 = 0 then a else b, fun k => ?_⟩
  dsimp only
  by_cases hk : k.val % 2 = 0
  · have hlt : k.val + 1 < L := by omega
    have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
    have hk1 : (k.val + 1) % L % 2 ≠ 0 := by rw [hmod]; omega
    simp [hk, hk1, hab]
  · by_cases hlt : k.val + 1 < L
    · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
      have hk1 : (k.val + 1) % L % 2 = 0 := by rw [hmod]; omega
      simp [hk, hk1, hba]
    · have heq : k.val + 1 = L := by omega
      have hmod : (k.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
      simp [hk, hmod, hba]

/-- A 2-cycle `a ↔ b` and a 3-cycle `a → u1 → u2 → a` sharing vertex `a` yield closed walks
    of EVERY length `L ≥ 2`. -/
lemma diag_periodic_all_of_bouquet23 {d : ℕ} (adj : Fin d → Fin d → Bool)
    {a b u1 u2 : Fin d} (hab : adj a b = true) (hba : adj b a = true)
    (h01 : adj a u1 = true) (h12 : adj u1 u2 = true) (h20 : adj u2 a = true) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  intro L hL
  by_cases heven : L % 2 = 0
  · exact diag_periodic_even_of_twoCycle adj hab hba hL heven
  · rw [isFF1DPeriodicQ_diag_iff adj hL]
    let w : Fin L → Fin d := fun k =>
      if k.val = 0 then a
      else if k.val = 1 then u1
      else if k.val = 2 then u2
      else if k.val % 2 = 1 then a
      else b
    refine ⟨w, fun k => ?_⟩
    dsimp only [w]
    by_cases h0 : k.val = 0
    · have hmod : (k.val + 1) % L = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]; simp [h0, h01]
    · by_cases h1 : k.val = 1
      · have hmod : (k.val + 1) % L = 2 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]; simp [h1, h12]
      · by_cases h2k : k.val = 2
        · by_cases hL3eq : L = 3
          · have hmod : (k.val + 1) % L = 0 := by rw [h2k, hL3eq]
            simp only [hmod]; simp [h2k, h20]
          · have hmod : (k.val + 1) % L = 3 := by rw [h2k]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod]; simp [h2k, h20]
        · by_cases hodd : k.val % 2 = 1
          · have hlt : k.val + 1 < L := by omega
            have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
            have hne0 : (k.val + 1) % L ≠ 0 := by omega
            have hne1 : (k.val + 1) % L ≠ 1 := by omega
            have hne2 : (k.val + 1) % L ≠ 2 := by omega
            have hneodd : (k.val + 1) % L % 2 ≠ 1 := by rw [hmod]; omega
            simp [h0, h1, h2k, hodd, hne0, hne1, hne2, hneodd, hab]
          · by_cases hlt : k.val + 1 < L
            · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
              have hne0 : (k.val + 1) % L ≠ 0 := by omega
              have hne1 : (k.val + 1) % L ≠ 1 := by omega
              have hne2 : (k.val + 1) % L ≠ 2 := by omega
              have hodd1 : (k.val + 1) % L % 2 = 1 := by rw [hmod]; omega
              simp [h0, h1, h2k, hodd, hne0, hne1, hne2, hodd1, hba]
            · have heq : k.val + 1 = L := by omega
              have hmod : (k.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
              simp [h0, h1, h2k, hodd, hmod, hba]

/-- A 2-cycle `a ↔ b` and a length-5 closed walk `w5` with `w5 0 = a` yield a closed walk of
    every odd length `L ≥ 5`. -/
lemma diag_periodic_odd_ge5_of_bouquet25 {d : ℕ} (adj : Fin d → Fin d → Bool)
    {a b : Fin d} (hab : adj a b = true) (hba : adj b a = true)
    (w5 : Fin 5 → Fin d) (hw5 : ∀ i : Fin 5, adj (w5 i) (w5 ⟨(i.val + 1) % 5, by omega⟩) = true)
    (hstart : w5 0 = a) {L : ℕ} (hL5 : 5 ≤ L) (hodd : L % 2 = 1) :
    IsFF1DPeriodicQ (diagOpQ adj) L := by
  rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
  have e01 : adj (w5 0) (w5 1) = true := by simpa using hw5 0
  have e12 : adj (w5 1) (w5 2) = true := by simpa using hw5 1
  have e23 : adj (w5 2) (w5 3) = true := by simpa using hw5 2
  have e34 : adj (w5 3) (w5 4) = true := by simpa using hw5 3
  have e40 : adj (w5 4) (w5 0) = true := by simpa using hw5 4
  let w : Fin L → Fin d := fun k =>
    if hk : k.val < 5 then w5 ⟨k.val, hk⟩
    else if k.val % 2 = 1 then a
    else b
  refine ⟨w, fun k => ?_⟩
  dsimp only [w]
  by_cases h0 : k.val < 4
  · have hlt : k.val + 1 < L := by omega
    have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
    have hk5 : k.val < 5 := by omega
    have hk15 : (k.val + 1) % L < 5 := by rw [hmod]; omega
    simp only [hk5, hk15, ↓reduceDIte]
    have hstep := hw5 ⟨k.val, hk5⟩
    have heq : (⟨(k.val + 1) % 5, by omega⟩ : Fin 5) = ⟨(k.val + 1) % L, hk15⟩ := by
      apply Fin.ext; dsimp; rw [hmod, Nat.mod_eq_of_lt (by omega)]
    rw [← heq]; exact hstep
  · by_cases h4 : k.val = 4
    · have hk5 : k.val < 5 := by omega
      simp only [hk5, ↓reduceDIte]
      have hk4eq : (⟨k.val, hk5⟩ : Fin 5) = 4 := Fin.ext h4
      rw [hk4eq]
      by_cases hL5eq : L = 5
      · have hmod : (k.val + 1) % L = 0 := by rw [h4, hL5eq]
        have hlt5 : (k.val + 1) % L < 5 := by rw [hmod]; omega
        simp only [hlt5, ↓reduceDIte]
        have h0eq : (⟨(k.val + 1) % L, hlt5⟩ : Fin 5) = 0 := Fin.ext hmod
        rw [h0eq]; exact e40
      · have hmod : (k.val + 1) % L = 5 := by rw [h4]; exact Nat.mod_eq_of_lt (by omega)
        have hnot5 : ¬ ((k.val + 1) % L < 5) := by rw [hmod]; omega
        have hodd5 : (k.val + 1) % L % 2 = 1 := by rw [hmod]
        simp only [hnot5, ↓reduceDIte, hodd5, ↓reduceIte]
        rw [← hstart]; exact e40
    · have hnot5 : ¬ (k.val < 5) := by omega
      simp only [hnot5, ↓reduceDIte]
      by_cases hkodd : k.val % 2 = 1
      · have hlt : k.val + 1 < L := by omega
        have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
        have hnot5' : ¬ ((k.val + 1) % L < 5) := by rw [hmod]; omega
        have hneodd : (k.val + 1) % L % 2 ≠ 1 := by rw [hmod]; omega
        simp [hkodd, hnot5', hneodd, hab]
      · by_cases hlt : k.val + 1 < L
        · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hlt
          have hnot5' : ¬ ((k.val + 1) % L < 5) := by rw [hmod]; omega
          have hodd' : (k.val + 1) % L % 2 = 1 := by rw [hmod]; omega
          simp [hkodd, hnot5', hodd', hba]
        · have heq : k.val + 1 = L := by omega
          have hmod : (k.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
          have hlt5 : (k.val + 1) % L < 5 := by rw [hmod]; omega
          simp only [hkodd, ↓reduceIte, hlt5, ↓reduceDIte]
          have h0eq : (⟨(k.val + 1) % L, hlt5⟩ : Fin 5) = 0 := Fin.ext hmod
          rw [h0eq, hstart]; exact hba

/-! ### Part 2: Exact Classical Diagonal 1D Periodic Cutoff for `d = 4` (`= 3`) -/

/-- **Exact Diagonal 1D Periodic Cutoff Upper Bound for Ququarts (`d = 4`)**:
    Any diagonal interaction on 4 states that is periodic FF at `L = 2` and `L = 3` is periodic
    FF on EVERY ring `L ≥ 2`. -/
theorem diag_1d_periodic_cutoff_d4_upper (adj : Fin 4 → Fin 4 → Bool)
    (h2 : IsFF1DPeriodicQ (diagOpQ adj) 2) (h3 : IsFF1DPeriodicQ (diagOpQ adj) 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  by_cases hloop : ∃ x : Fin 4, adj x x = true
  · rcases hloop with ⟨x, hx⟩
    exact diag_periodic_all_of_selfLoop adj hx
  · push Not at hloop
    rw [isFF1DPeriodicQ_diag_iff adj (by omega)] at h2 h3
    rcases h2 with ⟨w2, hw2⟩
    rcases h3 with ⟨w3, hw3⟩
    have ha2_01 : adj (w2 0) (w2 1) = true := by simpa using hw2 0
    have ha2_10 : adj (w2 1) (w2 0) = true := by simpa using hw2 1
    have ha3_01 : adj (w3 0) (w3 1) = true := by simpa using hw3 0
    have ha3_12 : adj (w3 1) (w3 2) = true := by simpa using hw3 1
    have ha3_20 : adj (w3 2) (w3 0) = true := by simpa using hw3 2
    have h2ne : w2 0 ≠ w2 1 := fun h => by rw [h] at ha2_01; exact hloop (w2 1) ha2_01
    have h3ne01 : w3 0 ≠ w3 1 := fun h => by rw [h] at ha3_01; exact hloop (w3 1) ha3_01
    have h3ne12 : w3 1 ≠ w3 2 := fun h => by rw [h] at ha3_12; exact hloop (w3 2) ha3_12
    have h3ne20 : w3 2 ≠ w3 0 := fun h => by rw [h] at ha3_20; exact hloop (w3 0) ha3_20
    -- Pigeonhole on `Fin 4`: 2 distinct vertices `{w2 0, w2 1}` and 3 distinct vertices `{w3 0, w3 1, w3 2}` must intersect!
    have hhit : (w2 0 = w3 0 ∨ w2 0 = w3 1 ∨ w2 0 = w3 2) ∨
        (w2 1 = w3 0 ∨ w2 1 = w3 1 ∨ w2 1 = w3 2) := by
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩⟩
      have hv0 : (w2 0).val < 4 := (w2 0).isLt
      have hv1 : (w2 1).val < 4 := (w2 1).isLt
      have hu0 : (w3 0).val < 4 := (w3 0).isLt
      have hu1 : (w3 1).val < 4 := (w3 1).isLt
      have hu2 : (w3 2).val < 4 := (w3 2).isLt
      have : (w2 0).val ≠ (w2 1).val := fun e => h2ne (Fin.ext e)
      have : (w3 0).val ≠ (w3 1).val := fun e => h3ne01 (Fin.ext e)
      have : (w3 1).val ≠ (w3 2).val := fun e => h3ne12 (Fin.ext e)
      have : (w3 2).val ≠ (w3 0).val := fun e => h3ne20 (Fin.ext e)
      have : (w2 0).val ≠ (w3 0).val := fun e => h00 (Fin.ext e)
      have : (w2 0).val ≠ (w3 1).val := fun e => h01 (Fin.ext e)
      have : (w2 0).val ≠ (w3 2).val := fun e => h02 (Fin.ext e)
      have : (w2 1).val ≠ (w3 0).val := fun e => h10 (Fin.ext e)
      have : (w2 1).val ≠ (w3 1).val := fun e => h11 (Fin.ext e)
      have : (w2 1).val ≠ (w3 2).val := fun e => h12 (Fin.ext e)
      omega
    have hbouq : ∃ a b u1 u2 : Fin 4, adj a b = true ∧ adj b a = true ∧
        adj a u1 = true ∧ adj u1 u2 = true ∧ adj u2 a = true := by
      rcases hhit with (h | h | h) | (h | h | h)
      · exact ⟨w2 0, w2 1, w3 1, w3 2, ha2_01, ha2_10, by rwa [h], ha3_12, by rwa [h]⟩
      · exact ⟨w2 0, w2 1, w3 2, w3 0, ha2_01, ha2_10, by rwa [h], ha3_20, by rwa [h]⟩
      · exact ⟨w2 0, w2 1, w3 0, w3 1, ha2_01, ha2_10, by rwa [h], ha3_01, by rwa [h]⟩
      · exact ⟨w2 1, w2 0, w3 1, w3 2, ha2_10, ha2_01, by rwa [h], ha3_12, by rwa [h]⟩
      · exact ⟨w2 1, w2 0, w3 2, w3 0, ha2_10, ha2_01, by rwa [h], ha3_20, by rwa [h]⟩
      · exact ⟨w2 1, w2 0, w3 0, w3 1, ha2_10, ha2_01, by rwa [h], ha3_01, by rwa [h]⟩
    rcases hbouq with ⟨a, b, u1, u2, hab, hba, h01, h12, h20⟩
    exact diag_periodic_all_of_bouquet23 adj hab hba h01 h12 h20

/-- **Exact Diagonal 1D Periodic Cutoff Sharpness for Ququarts (`d = 4`)**:
    The bipartite 2-cycle `0 ↔ 1` is periodic FF at `L = 2` and frustrated at `L = 3`. -/
theorem diag_1d_periodic_cutoff_d4_sharp :
    ∃ adj : Fin 4 → Fin 4 → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 ∧ ¬ IsFF1DPeriodicQ (diagOpQ adj) 3 := by
  let adj : Fin 4 → Fin 4 → Bool := fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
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

/-! ### Part 3: Exact Classical Diagonal 1D Periodic Cutoff for `d = 6` and `d = 5` (`= 5`) -/

/-- **Key Pigeonhole Lemma**: Any length-5 closed walk without self-loops on a set of at most
    4 vertices contains a 2-cycle and a 3-cycle sharing a vertex, hence yields closed walks of
    every length `L ≥ 2`. -/
lemma diag_periodic_all_of_walk5_in_four {d : ℕ} (adj : Fin d → Fin d → Bool)
    (hloop : ∀ x : Fin d, adj x x ≠ true)
    (w5 : Fin 5 → Fin d) (hw5 : ∀ i : Fin 5, adj (w5 i) (w5 ⟨(i.val + 1) % 5, by omega⟩) = true)
    (hrep : ∃ i j : Fin 5, i ≠ j ∧ w5 i = w5 j) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  rcases hrep with ⟨i, j, hij, hwij⟩
  -- Rotate `w5` so that the repeated vertex is at position `0` and position `k ∈ {1, 2, 3, 4}`.
  let rot : Fin 5 → Fin d := fun t => w5 ⟨(i.val + t.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hrot : ∀ t : Fin 5, adj (rot t) (rot ⟨(t.val + 1) % 5, by omega⟩) = true := by
    intro t
    have hstep := hw5 ⟨(i.val + t.val) % 5, Nat.mod_lt _ (by omega)⟩
    have hidx : ((i.val + t.val) % 5 + 1) % 5 = (i.val + (t.val + 1) % 5) % 5 := by omega
    simpa [rot, hidx] using hstep
  have e01 : adj (rot 0) (rot 1) = true := by simpa using hrot 0
  have e12 : adj (rot 1) (rot 2) = true := by simpa using hrot 1
  have e23 : adj (rot 2) (rot 3) = true := by simpa using hrot 2
  have e34 : adj (rot 3) (rot 4) = true := by simpa using hrot 3
  have e40 : adj (rot 4) (rot 0) = true := by simpa using hrot 4
  let k : Fin 5 := ⟨(j.val + 5 - i.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hv := congr_arg Fin.val hk0
    dsimp [k] at hv
    have hi := i.isLt; have hj := j.isLt
    exact hij (Fin.ext (by omega))
  have hrot0 : rot 0 = w5 i := by
    dsimp only [rot]; congr 1; apply Fin.ext; dsimp; have := i.isLt; omega
  have hrotk : rot k = w5 j := by
    dsimp only [rot, k]; congr 1; apply Fin.ext; dsimp; have := i.isLt; have := j.isLt; omega
  have hrot_eq : rot 0 = rot k := by rw [hrot0, hrotk, hwij]
  generalize hk_def : k = k' at hk_ne0 hrot_eq
  fin_cases k'
  · exact absurd rfl hk_ne0
  · change rot 0 = rot 1 at hrot_eq; exfalso; rw [← hrot_eq] at e01; exact hloop (rot 0) e01
  · change rot 0 = rot 2 at hrot_eq
    exact diag_periodic_all_of_bouquet23 adj e01 (by rwa [← hrot_eq] at e12)
      (by rwa [← hrot_eq] at e23) e34 e40
  · change rot 0 = rot 3 at hrot_eq
    exact diag_periodic_all_of_bouquet23 adj (by rwa [← hrot_eq] at e34) e40
      e01 e12 (by rwa [← hrot_eq] at e23)
  · change rot 0 = rot 4 at hrot_eq; exfalso; rw [← hrot_eq] at e40; exact hloop (rot 0) e40

/-- **Exact Diagonal 1D Periodic Cutoff Upper Bound for `d = 6` (`≤ 5`)**:
    Any diagonal interaction on 6 states that is periodic FF at `L = 2, 3, 5` is periodic FF on
    EVERY ring `L ≥ 2`. -/
theorem diag_1d_periodic_cutoff_d6_upper (adj : Fin 6 → Fin 6 → Bool)
    (h2 : IsFF1DPeriodicQ (diagOpQ adj) 2)
    (h3 : IsFF1DPeriodicQ (diagOpQ adj) 3)
    (h5 : IsFF1DPeriodicQ (diagOpQ adj) 5) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  by_cases hloop : ∃ x : Fin 6, adj x x = true
  · rcases hloop with ⟨x, hx⟩
    exact diag_periodic_all_of_selfLoop adj hx
  · push Not at hloop
    rw [isFF1DPeriodicQ_diag_iff adj (by omega)] at h2 h5
    rcases h2 with ⟨w2, hw2⟩
    rcases h5 with ⟨w5, hw5⟩
    have ha2_01 : adj (w2 0) (w2 1) = true := by simpa using hw2 0
    have ha2_10 : adj (w2 1) (w2 0) = true := by simpa using hw2 1
    have h2ne : w2 0 ≠ w2 1 := fun h => by rw [h] at ha2_01; exact hloop (w2 1) ha2_01
    by_cases hhit : ∃ i : Fin 5, w5 i = w2 0 ∨ w5 i = w2 1
    · -- `w5` meets the 2-cycle `w2`: covers all even `L ≥ 2`, `L = 3`, and all odd `L ≥ 5`!
      rcases hhit with ⟨i0, hi0⟩
      let w5r : Fin 5 → Fin 6 := fun t => w5 ⟨(i0.val + t.val) % 5, Nat.mod_lt _ (by omega)⟩
      have hw5r : ∀ t : Fin 5, adj (w5r t) (w5r ⟨(t.val + 1) % 5, by omega⟩) = true := by
        intro t
        have hstep := hw5 ⟨(i0.val + t.val) % 5, Nat.mod_lt _ (by omega)⟩
        have hidx : ((i0.val + t.val) % 5 + 1) % 5 = (i0.val + (t.val + 1) % 5) % 5 := by omega
        simpa [w5r, hidx] using hstep
      have hw5r0 : w5r 0 = w5 i0 := by
        dsimp only [w5r]; congr 1; apply Fin.ext; dsimp; have := i0.isLt; omega
      intro L hL
      by_cases heven : L % 2 = 0
      · exact diag_periodic_even_of_twoCycle adj ha2_01 ha2_10 hL heven
      · by_cases hL3 : L = 3
        · subst hL3; exact h3
        · have hL5 : 5 ≤ L := by omega
          rcases hi0 with h0 | h1
          · exact diag_periodic_odd_ge5_of_bouquet25 adj ha2_01 ha2_10 w5r hw5r
              (by rw [hw5r0, h0]) hL5 (by omega)
          · exact diag_periodic_odd_ge5_of_bouquet25 adj ha2_10 ha2_01 w5r hw5r
              (by rw [hw5r0, h1]) hL5 (by omega)
    · -- `w5` avoids `{w2 0, w2 1}`: its 5 values lie in the remaining 4 vertices of `Fin 6`,
      -- so by pigeonhole `w5` repeats a vertex!
      push Not at hhit
      have hrep : ∃ i j : Fin 5, i ≠ j ∧ w5 i = w5 j := by
        by_contra hinj
        push Not at hinj
        let f : Fin 7 → Fin 6 := fun k =>
          if hk : k.val < 5 then w5 ⟨k.val, hk⟩
          else if k.val = 5 then w2 0
          else w2 1
        have hcard : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by decide
        obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        dsimp only [f] at hfab
        by_cases ha5 : a.val < 5
        · simp only [ha5, ↓reduceDIte] at hfab
          by_cases hb5 : b.val < 5
          · simp only [hb5, ↓reduceDIte] at hfab
            exact hinj ⟨a.val, ha5⟩ ⟨b.val, hb5⟩
              (fun e => hab (Fin.ext (by simpa using congr_arg Fin.val e))) hfab
          · simp only [hb5, ↓reduceDIte] at hfab
            by_cases hb6 : b.val = 5
            · simp only [hb6, ↓reduceIte] at hfab; exact (hhit ⟨a.val, ha5⟩).1 hfab
            · simp only [hb6, ↓reduceIte] at hfab; exact (hhit ⟨a.val, ha5⟩).2 hfab
        · simp only [ha5, ↓reduceDIte] at hfab
          by_cases hb5 : b.val < 5
          · simp only [hb5, ↓reduceDIte] at hfab
            by_cases ha6 : a.val = 5
            · simp only [ha6, ↓reduceIte] at hfab; exact (hhit ⟨b.val, hb5⟩).1 hfab.symm
            · simp only [ha6, ↓reduceIte] at hfab; exact (hhit ⟨b.val, hb5⟩).2 hfab.symm
          · simp only [hb5, ↓reduceDIte] at hfab
            by_cases ha6 : a.val = 5
            · simp only [ha6, ↓reduceIte] at hfab
              by_cases hb6 : b.val = 5
              · exact hab (Fin.ext (by omega))
              · simp only [hb6, ↓reduceIte] at hfab; exact h2ne hfab
            · simp only [ha6, ↓reduceIte] at hfab
              by_cases hb6 : b.val = 5
              · simp only [hb6, ↓reduceIte] at hfab; exact h2ne hfab.symm
              · exact hab (Fin.ext (by omega))
      exact diag_periodic_all_of_walk5_in_four adj hloop w5 hw5 hrep

/-- **Exact Diagonal 1D Periodic Cutoff Upper Bound for `d = 5` (`≤ 5`)**:
    Immediate corollary of `d = 6` by embedding `Fin 5 ↪ Fin 6` with an isolated dummy state `5`. -/
theorem diag_1d_periodic_cutoff_d5_upper (adj : Fin 5 → Fin 5 → Bool)
    (h2 : IsFF1DPeriodicQ (diagOpQ adj) 2)
    (h3 : IsFF1DPeriodicQ (diagOpQ adj) 3)
    (h5 : IsFF1DPeriodicQ (diagOpQ adj) 5) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  let adj6 : Fin 6 → Fin 6 → Bool := fun a b =>
    if ha : a.val < 5 then
      if hb : b.val < 5 then adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ else false
    else false
  have hlift : ∀ {L : ℕ}, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L →
      IsFF1DPeriodicQ (diagOpQ adj6) L := by
    intro L hL hff
    rw [isFF1DPeriodicQ_diag_iff adj hL] at hff
    rw [isFF1DPeriodicQ_diag_iff adj6 hL]
    rcases hff with ⟨w, hw⟩
    refine ⟨fun i => ⟨(w i).val, by omega⟩, fun i => ?_⟩
    simpa [adj6, (w i).isLt, (w ⟨(i.val + 1) % L, _⟩).isLt] using hw i
  have hdown : ∀ {L : ℕ}, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj6) L →
      IsFF1DPeriodicQ (diagOpQ adj) L := by
    intro L hL hff
    rw [isFF1DPeriodicQ_diag_iff adj6 hL] at hff
    rw [isFF1DPeriodicQ_diag_iff adj hL]
    rcases hff with ⟨w, hw⟩
    have hlt : ∀ i : Fin L, (w i).val < 5 := by
      intro i
      have h := hw i
      by_cases ha : (w i).val < 5
      · exact ha
      · simp [adj6, ha] at h
    refine ⟨fun i => ⟨(w i).val, hlt i⟩, fun i => ?_⟩
    have h := hw i
    simpa [adj6, hlt i, hlt ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩] using h
  intro L hL
  exact hdown hL (diag_1d_periodic_cutoff_d6_upper adj6
    (hlift (by omega) h2) (hlift (by omega) h3) (hlift (by omega) h5) L hL)

/-- **Exact Diagonal 1D Periodic Cutoff Sharpness for `d = 5` (`= 5`)**:
    Disjoint 2-cycle (`0 ↔ 1`) and 3-cycle (`2 → 3 → 4 → 2`) is periodic FF at `L = 2, 3, 4`
    and frustrated at `L = 5`. -/
theorem diag_1d_periodic_cutoff_d5_sharp :
    ∃ adj : Fin 5 → Fin 5 → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 3 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 4 ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 5 := by
  let adj : Fin 5 → Fin 5 → Bool := fun a b =>
    decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2))
  refine ⟨adj, ?_, ?_, ?_, ?_⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    exact ⟨![0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    exact ⟨![2, 3, 4], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    exact ⟨![0, 1, 0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    rintro ⟨w, hw⟩
    have hstep : ∀ x y : Fin 5, adj x y = true →
        y = match x with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 2 := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [adj]
    have h1 := hstep (w 0) (w 1) (by simpa using hw 0)
    have h2 := hstep (w 1) (w 2) (by simpa using hw 1)
    have h3 := hstep (w 2) (w 3) (by simpa using hw 2)
    have h4 := hstep (w 3) (w 4) (by simpa using hw 3)
    have h0 := hstep (w 4) (w 0) (by simpa using hw 4)
    generalize hw0 : w 0 = x at h1 h0
    fin_cases x <;> simp_all

/-- **Exact Diagonal 1D Periodic Cutoff Sharpness for `d = 6` (`= 5`)**:
    Disjoint 2-cycle (`0 ↔ 1`) and 3-cycle (`2 → 3 → 4 → 2`) plus isolated state `5`. -/
theorem diag_1d_periodic_cutoff_d6_sharp :
    ∃ adj : Fin 6 → Fin 6 → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 3 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 4 ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 5 := by
  let adj : Fin 6 → Fin 6 → Bool := fun a b =>
    decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2))
  refine ⟨adj, ?_, ?_, ?_, ?_⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    exact ⟨![0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    exact ⟨![2, 3, 4], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    exact ⟨![0, 1, 0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adj (by omega)]
    rintro ⟨w, hw⟩
    have hstep : ∀ x y : Fin 6, adj x y = true →
        x ≠ 5 ∧ y = match x with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 5 := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [adj]
    have h0' := hstep (w 0) (w 1) (by simpa using hw 0)
    have h1' := hstep (w 1) (w 2) (by simpa using hw 1)
    have h2' := hstep (w 2) (w 3) (by simpa using hw 2)
    have h3' := hstep (w 3) (w 4) (by simpa using hw 3)
    have h4' := hstep (w 4) (w 0) (by simpa using hw 4)
    have hn0 : w 0 ≠ 5 := h0'.1
    have h1 := h0'.2; have h2 := h1'.2; have h3 := h2'.2; have h4 := h3'.2; have h0 := h4'.2
    generalize hw0 : w 0 = x at hn0 h1 h0
    fin_cases x <;> simp_all

/-! ### Part 4: Second Jump at `d = 7` (`L_min^{diag, 1D, per}(7) ≥ 7`) -/

/-- Explicit 7-state digraph: disjoint 2-cycle (`0 ↔ 1`) plus chorded 5-cycle
    (`2 → 3 → 4 → 5 → 6 → 2` with chord `4 → 2`). -/
private def adjD7 : Fin 7 → Fin 7 → Bool := fun a b =>
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
    (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 2))

private def stepVecD7 (v : List Bool) : List Bool :=
  List.ofFn fun y : Fin 7 => (List.finRange 7).any fun x => v.getD x.val false && adjD7 x y

private def iterStepD7 : ℕ → List Bool → List Bool
  | 0, v => v
  | n + 1, v => iterStepD7 n (stepVecD7 v)

private lemma stepVecD7_getD_true {v : List Bool} {x y : Fin 7}
    (hx : v.getD x.val false = true) (hxy : adjD7 x y = true) :
    (stepVecD7 v).getD y.val false = true := by
  simp only [stepVecD7]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact y.isLt)]
  simp only [Option.getD_some, List.getElem_ofFn, Fin.eta, List.any_eq_true]
  exact ⟨x, List.mem_finRange x, by rw [hx, hxy]; rfl⟩

private lemma iterStepD7_walk_true :
    ∀ (n : ℕ) (v : List Bool) (p : Fin (n + 1) → Fin 7),
      v.getD (p 0).val false = true →
      (∀ i : Fin n, adjD7 (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true) →
      (iterStepD7 n v).getD (p ⟨n, by omega⟩).val false = true
  | 0, v, p, h0, _ => h0
  | n + 1, v, p, h0, hp => by
    simp only [iterStepD7]
    let p' : Fin (n + 1) → Fin 7 := fun i => p ⟨i.val + 1, by omega⟩
    have h1 : (stepVecD7 v).getD (p' 0).val false = true :=
      stepVecD7_getD_true h0 (hp ⟨0, by omega⟩)
    have hp' : ∀ i : Fin n, adjD7 (p' ⟨i.val, by omega⟩) (p' ⟨i.val + 1, by omega⟩) = true :=
      fun i => hp ⟨i.val + 1, by omega⟩
    exact iterStepD7_walk_true n (stepVecD7 v) p' h1 hp'

/-- **Diagonal 1D Periodic Second Jump at `d = 7` (`≥ 7`)**:
    Disjoint 2-cycle (`0 ↔ 1`) plus chorded 5-cycle (`2 → 3 → 4 → 5 → 6 → 2` with chord `4 → 2`)
    admits closed walks of EVERY length `L ∈ {2, 3, 4, 5, 6}` and NO closed walk of length `L = 7`! -/
theorem diag_1d_periodic_cutoff_d7_lower_7 :
    ∃ adj : Fin 7 → Fin 7 → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 3 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 4 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 5 ∧
      IsFF1DPeriodicQ (diagOpQ adj) 6 ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 7 := by
  refine ⟨adjD7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFF1DPeriodicQ_diag_iff adjD7 (by omega)]
    exact ⟨![0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adjD7 (by omega)]
    exact ⟨![2, 3, 4], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adjD7 (by omega)]
    exact ⟨![0, 1, 0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adjD7 (by omega)]
    exact ⟨![2, 3, 4, 5, 6], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adjD7 (by omega)]
    exact ⟨![0, 1, 0, 1, 0, 1], fun i => by fin_cases i <;> decide⟩
  · rw [isFF1DPeriodicQ_diag_iff adjD7 (by omega)]
    rintro ⟨w, hw⟩
    let init (x : Fin 7) : List Bool := List.ofFn fun y : Fin 7 => decide (y = x)
    have hinit : ∀ x : Fin 7, (init x).getD x.val false = true := by
      intro x; fin_cases x <;> decide
    let p : Fin 8 → Fin 7 := fun i => if hi : i.val < 7 then w ⟨i.val, hi⟩ else w 0
    have hp0 : p 0 = w 0 := by simp [p]
    have hp7 : p ⟨7, by omega⟩ = w 0 := by simp [p]
    have hpadj : ∀ i : Fin 7, adjD7 (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true := by
      intro i
      have hi7 : i.val < 7 := i.isLt
      simp only [p, hi7, ↓reduceDIte]
      by_cases hlt : i.val + 1 < 7
      · simp only [hlt, ↓reduceDIte]
        have h := hw i
        have hmod : (i.val + 1) % 7 = i.val + 1 := Nat.mod_eq_of_lt hlt
        simpa [hmod] using h
      · simp only [hlt, ↓reduceDIte]
        have heq : i.val = 6 := by omega
        have hi6 : i = 6 := Fin.ext heq
        subst hi6
        simpa using hw 6
    have htrue : (iterStepD7 7 (init (w 0))).getD (w 0).val false = true := by
      have h := iterStepD7_walk_true 7 (init (w 0)) p (by rw [hp0]; exact hinit (w 0)) hpadj
      rw [hp7] at h; exact h
    have hfalse : ∀ x : Fin 7, (iterStepD7 7 (init x)).getD x.val false = false := by
      decide
    rw [hfalse (w 0)] at htrue
    exact Bool.noConfusion htrue

/-! ### Part 5: General Closed-Walk Algebra & Universal Primality Theorem (ALL `d ≥ 1`) -/

/-- A directed closed walk of length `L` in `adj : Fin d → Fin d → Bool`. -/
def IsClosedWalk {d L : ℕ} (adj : Fin d → Fin d → Bool) (w : Fin L → Fin d) : Prop :=
  ∀ i : Fin L, adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩) = true

/-- A closed walk of length `L > 0` based at vertex `v` (`w 0 = v`). -/
def HasWalkAt {d : ℕ} (adj : Fin d → Fin d → Bool) (L : ℕ) (v : Fin d) : Prop :=
  ∃ (hL : 0 < L) (w : Fin L → Fin d), IsClosedWalk adj w ∧ w ⟨0, hL⟩ = v

lemma isClosedWalk_iff_isFF1DPeriodicQ {d L : ℕ} (adj : Fin d → Fin d → Bool) (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (diagOpQ adj) L ↔ ∃ w : Fin L → Fin d, IsClosedWalk adj w := by
  rw [isFF1DPeriodicQ_diag_iff adj hL]; rfl

lemma hasWalkAt_imp_ff {d L : ℕ} {adj : Fin d → Fin d → Bool} {v : Fin d}
    (hL : 2 ≤ L) (hw : HasWalkAt adj L v) : IsFF1DPeriodicQ (diagOpQ adj) L := by
  rw [isClosedWalk_iff_isFF1DPeriodicQ adj hL]
  rcases hw with ⟨_, w, hwalk, _⟩
  exact ⟨w, hwalk⟩

/-- Rotating a closed walk of length `L > 0` to start at index `i₀` gives a closed walk based at `w i₀`. -/
lemma isClosedWalk_rotate {d L : ℕ} {adj : Fin d → Fin d → Bool} {w : Fin L → Fin d}
    (hL : 0 < L) (hw : IsClosedWalk adj w) (i₀ : Fin L) :
    HasWalkAt adj L (w i₀) := by
  refine ⟨hL, fun t => w ⟨(i₀.val + t.val) % L, Nat.mod_lt _ hL⟩, fun t => ?_, ?_⟩
  · have hstep := hw ⟨(i₀.val + t.val) % L, Nat.mod_lt _ hL⟩
    have hidx : ((i₀.val + t.val) % L + 1) % L = (i₀.val + (t.val + 1) % L) % L := by
      have h1 : (i₀.val + t.val) % L + 1 ≡ i₀.val + t.val + 1 [MOD L] :=
        (Nat.mod_modEq _ _).add_right 1
      have h2 : i₀.val + (t.val + 1) % L ≡ i₀.val + (t.val + 1) [MOD L] :=
        (Nat.mod_modEq _ _).add_left i₀.val
      have h3 : ((i₀.val + t.val) % L + 1) % L = (i₀.val + t.val + 1) % L := h1
      have h4 : (i₀.val + (t.val + 1) % L) % L = (i₀.val + (t.val + 1)) % L := h2
      rw [h3, h4, add_assoc]
    simpa [hidx] using hstep
  · apply congr_arg w; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt i₀.isLt

/-- Concatenating two closed walks of lengths `p > 0` and `q > 0` based at the same vertex `v`
    produces a closed walk of length `p + q` based at `v`. -/
lemma hasWalkAt_add {d p q : ℕ} {adj : Fin d → Fin d → Bool} {v : Fin d}
    (hp : HasWalkAt adj p v) (hq : HasWalkAt adj q v) :
    HasWalkAt adj (p + q) v := by
  rcases hp with ⟨hp0, wp, hwp, hwp0⟩
  rcases hq with ⟨hq0, wq, hwq, hwq0⟩
  have hpq : 0 < p + q := by omega
  let w : Fin (p + q) → Fin d := fun k =>
    if hk : k.val < p then wp ⟨k.val, hk⟩ else wq ⟨k.val - p, by omega⟩
  refine ⟨hpq, w, fun k => ?_, ?_⟩
  · dsimp only [w]
    by_cases hkp : k.val < p
    · simp only [hkp, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < p
      · have hmod : (k.val + 1) % (p + q) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1' : (k.val + 1) % (p + q) < p := by rw [hmod]; exact hk1
        simp only [hk1', ↓reduceDIte]
        have hstep := hwp ⟨k.val, hkp⟩
        have heq : (⟨(k.val + 1) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨(k.val + 1) % (p + q), hk1'⟩ := by
          apply Fin.ext; dsimp; rw [hmod, Nat.mod_eq_of_lt hk1]
        rw [← heq]; exact hstep
      · have hkeq : k.val + 1 = p := by omega
        have hmod : (k.val + 1) % (p + q) = p := by rw [hkeq]; exact Nat.mod_eq_of_lt (by omega)
        have hnot : ¬ ((k.val + 1) % (p + q) < p) := by rw [hmod]; omega
        simp only [hnot, ↓reduceDIte]
        have hstep := hwp ⟨k.val, hkp⟩
        have h0p : (⟨(k.val + 1) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨0, hp0⟩ := by
          apply Fin.ext; dsimp; rw [hkeq, Nat.mod_self]
        have h0q : (⟨(k.val + 1) % (p + q) - p, by omega⟩ : Fin q) = ⟨0, hq0⟩ := by
          apply Fin.ext; dsimp; rw [hmod, Nat.sub_self]
        rw [h0p, hwp0] at hstep
        rw [h0q, hwq0]
        exact hstep
    · simp only [hkp, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < p + q
      · have hmod : (k.val + 1) % (p + q) = k.val + 1 := Nat.mod_eq_of_lt hk1
        have hnot : ¬ ((k.val + 1) % (p + q) < p) := by rw [hmod]; omega
        simp only [hnot, ↓reduceDIte]
        have hstep := hwq ⟨k.val - p, by omega⟩
        have heq : (⟨(k.val - p + 1) % q, Nat.mod_lt _ hq0⟩ : Fin q) = ⟨(k.val + 1) % (p + q) - p, by omega⟩ := by
          apply Fin.ext; dsimp; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← heq]; exact hstep
      · have hkeq : k.val + 1 = p + q := by omega
        have hmod : (k.val + 1) % (p + q) = 0 := by rw [hkeq, Nat.mod_self]
        have hltp : (k.val + 1) % (p + q) < p := by rw [hmod]; exact hp0
        simp only [hltp, ↓reduceDIte]
        have hstep := hwq ⟨k.val - p, by omega⟩
        have h0q : (⟨(k.val - p + 1) % q, Nat.mod_lt _ hq0⟩ : Fin q) = ⟨0, hq0⟩ := by
          apply Fin.ext; dsimp
          have : k.val - p + 1 = q := by omega
          rw [this, Nat.mod_self]
        have h0p : (⟨(k.val + 1) % (p + q), hltp⟩ : Fin p) = ⟨0, hp0⟩ := by
          apply Fin.ext; dsimp; exact hmod
        rw [h0q, hwq0] at hstep
        rw [h0p, hwp0]
        exact hstep
  · dsimp only [w]; simp only [hp0, ↓reduceDIte]; exact hwp0

/-- Repeating a closed walk `k ≥ 1` times yields a closed walk of length `k * p`. -/
lemma hasWalkAt_mul {d p : ℕ} {adj : Fin d → Fin d → Bool} {v : Fin d}
    (hp : HasWalkAt adj p v) : ∀ k : ℕ, 0 < k → HasWalkAt adj (k * p) v
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa using hp
  | k + 2, _ => by
    have ih := hasWalkAt_mul hp (k + 1) (by omega)
    have hadd := hasWalkAt_add ih hp
    have heq : (k + 1) * p + p = (k + 2) * p := by ring
    rwa [heq] at hadd

/-- Nonnegative integer linear combinations `a * p + b * q` (`a + b > 0`) of two closed walks
    sharing vertex `v` are realized as closed walks at `v`. -/
lemma hasWalkAt_linComb {d p q : ℕ} {adj : Fin d → Fin d → Bool} {v : Fin d}
    (hp : HasWalkAt adj p v) (hq : HasWalkAt adj q v) (a b : ℕ) (hab : 0 < a + b) :
    HasWalkAt adj (a * p + b * q) v := by
  by_cases ha : a = 0
  · subst ha; simpa using hasWalkAt_mul hq b (by omega)
  · by_cases hb : b = 0
    · subst hb; simpa using hasWalkAt_mul hp a (by omega)
    · exact hasWalkAt_add (hasWalkAt_mul hp a (by omega)) (hasWalkAt_mul hq b (by omega))

/-- **Walk-Insertion Lemma**: If closed walk `w` of length `L > 0` passes through BOTH `u = w i` and
    `v = w j`, and `u` admits a closed walk of length `m > 0`, then `v` admits a closed walk of
    length `L + m`! (Simply rotate `w` to `u`, splice in the `m`-walk, and rotate back to `v`.) -/
lemma hasWalkAt_insert {d L m : ℕ} {adj : Fin d → Fin d → Bool} {w : Fin L → Fin d}
    (hL : 0 < L) (hw : IsClosedWalk adj w) (i j : Fin L)
    (hm : HasWalkAt adj m (w i)) :
    HasWalkAt adj (L + m) (w j) := by
  -- Rotate `w` to `w i`, concat with `hm` (giving length `L + m` whose first `L` steps are the rotated `w`),
  -- and rotate to the position of `w j`!
  rcases hm with ⟨hm0, wm, hwm, hwm0⟩
  let r : Fin L → Fin d := fun t => w ⟨(i.val + t.val) % L, Nat.mod_lt _ hL⟩
  have hr : IsClosedWalk adj r := by
    intro t
    have hstep := hw ⟨(i.val + t.val) % L, Nat.mod_lt _ hL⟩
    have hidx : ((i.val + t.val) % L + 1) % L = (i.val + (t.val + 1) % L) % L := by
      have h1 : (i.val + t.val) % L + 1 ≡ i.val + t.val + 1 [MOD L] :=
        (Nat.mod_modEq _ _).add_right 1
      have h2 : i.val + (t.val + 1) % L ≡ i.val + (t.val + 1) [MOD L] :=
        (Nat.mod_modEq _ _).add_left i.val
      have h3 : ((i.val + t.val) % L + 1) % L = (i.val + t.val + 1) % L := h1
      have h4 : (i.val + (t.val + 1) % L) % L = (i.val + (t.val + 1)) % L := h2
      rw [h3, h4, add_assoc]
    simpa [r, hidx] using hstep
  have hr0 : r ⟨0, hL⟩ = w i := by
    dsimp [r]; congr 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt i.isLt
  have hLm : 0 < L + m := by omega
  let w' : Fin (L + m) → Fin d := fun k =>
    if hk : k.val < L then r ⟨k.val, hk⟩ else wm ⟨k.val - L, by omega⟩
  have hw' : IsClosedWalk adj w' := by
    intro k; dsimp only [w']
    by_cases hkL : k.val < L
    · simp only [hkL, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < L
      · have hmod : (k.val + 1) % (L + m) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1' : (k.val + 1) % (L + m) < L := by rw [hmod]; exact hk1
        simp only [hk1', ↓reduceDIte]
        have hstep := hr ⟨k.val, hkL⟩
        have heq : (⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨(k.val + 1) % (L + m), hk1'⟩ := by
          apply Fin.ext; dsimp; rw [hmod, Nat.mod_eq_of_lt hk1]
        rw [← heq]; exact hstep
      · have hkeq : k.val + 1 = L := by omega
        have hmod : (k.val + 1) % (L + m) = L := by rw [hkeq]; exact Nat.mod_eq_of_lt (by omega)
        have hnot : ¬ ((k.val + 1) % (L + m) < L) := by rw [hmod]; omega
        simp only [hnot, ↓reduceDIte]
        have hstep := hr ⟨k.val, hkL⟩
        have h0L : (⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0, hL⟩ := by
          apply Fin.ext; dsimp; rw [hkeq, Nat.mod_self]
        have h0m : (⟨(k.val + 1) % (L + m) - L, by omega⟩ : Fin m) = ⟨0, hm0⟩ := by
          apply Fin.ext; dsimp; rw [hmod, Nat.sub_self]
        rw [h0L, hr0] at hstep; rw [h0m, hwm0]; exact hstep
    · simp only [hkL, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < L + m
      · have hmod : (k.val + 1) % (L + m) = k.val + 1 := Nat.mod_eq_of_lt hk1
        have hnot : ¬ ((k.val + 1) % (L + m) < L) := by rw [hmod]; omega
        simp only [hnot, ↓reduceDIte]
        have hstep := hwm ⟨k.val - L, by omega⟩
        have heq : (⟨(k.val - L + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨(k.val + 1) % (L + m) - L, by omega⟩ := by
          apply Fin.ext; dsimp; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← heq]; exact hstep
      · have hkeq : k.val + 1 = L + m := by omega
        have hmod : (k.val + 1) % (L + m) = 0 := by rw [hkeq, Nat.mod_self]
        have hltL : (k.val + 1) % (L + m) < L := by rw [hmod]; exact hL
        simp only [hltL, ↓reduceDIte]
        have hstep := hwm ⟨k.val - L, by omega⟩
        have h0m : (⟨(k.val - L + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨0, hm0⟩ := by
          apply Fin.ext; dsimp
          have hm_eq : k.val - L + 1 = m := by omega
          rw [hm_eq, Nat.mod_self]
        have h0L : (⟨(k.val + 1) % (L + m), hltL⟩ : Fin L) = ⟨0, hL⟩ := by
          apply Fin.ext; dsimp; exact hmod
        rw [h0m, hwm0] at hstep; rw [h0L, hr0]; exact hstep
  let pos : Fin (L + m) := ⟨(j.val + L - i.val) % L, by have := Nat.mod_lt (j.val + L - i.val) hL; omega⟩
  have hpos_val : w' pos = w j := by
    have hlt : pos.val < L := Nat.mod_lt (j.val + L - i.val) hL
    dsimp only [w']; simp only [hlt, ↓reduceDIte]; dsimp only [r, pos]
    congr 1; apply Fin.ext; dsimp
    have hi := i.isLt; have hj := j.isLt
    by_cases hij : i.val ≤ j.val
    · have h1 : (j.val + L - i.val) % L = j.val - i.val := by
        have : j.val + L - i.val = (j.val - i.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]; have : i.val + (j.val - i.val) = j.val := by omega
      rw [this, Nat.mod_eq_of_lt hj]
    · have h1 : (j.val + L - i.val) % L = j.val + L - i.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]; have : i.val + (j.val + L - i.val) = j.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hrot := isClosedWalk_rotate hLm hw' pos
  rwa [hpos_val] at hrot

/-- **Walk-Splitting Lemma**: If a closed walk `w` of length `L > 0` repeats a vertex (`i < j`,
    `w i = w j`), then `u := w i` admits closed walks of lengths `a = j - i > 0` and
    `b = L - (j - i) > 0` with `a + b = L`! -/
lemma isClosedWalk_split {d L : ℕ} {adj : Fin d → Fin d → Bool} {w : Fin L → Fin d}
    (hL : 0 < L) (hw : IsClosedWalk adj w) {i j : Fin L} (hij : i.val < j.val) (heq : w i = w j) :
    ∃ (a b : ℕ), 0 < a ∧ 0 < b ∧ a + b = L ∧
      HasWalkAt adj a (w i) ∧ HasWalkAt adj b (w i) ∧
      (∀ k : Fin L, (HasWalkAt adj a (w k) ∨ HasWalkAt adj b (w k))) := by
  let a := j.val - i.val
  let b := L - a
  have ha : 0 < a := by omega
  have hb : 0 < b := by have := j.isLt; omega
  have hab : a + b = L := by have := j.isLt; omega
  let wa : Fin a → Fin d := fun t => w ⟨i.val + t.val, by omega⟩
  have hwa : IsClosedWalk adj wa := by
    intro t; dsimp only [wa]
    by_cases ht : t.val + 1 < a
    · have hmod : (t.val + 1) % a = t.val + 1 := Nat.mod_eq_of_lt ht
      have hstep := hw ⟨i.val + t.val, by omega⟩
      have hidx : (i.val + t.val + 1) % L = i.val + (t.val + 1) % a := by
        rw [hmod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]; omega
      simpa [hidx] using hstep
    · have hteq : t.val + 1 = a := by omega
      have hmod : (t.val + 1) % a = 0 := by rw [hteq, Nat.mod_self]
      have hstep := hw ⟨i.val + t.val, by omega⟩
      have hidx : (⟨(i.val + t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := by
        apply Fin.ext; dsimp
        have : i.val + t.val + 1 = j.val := by omega
        rw [this, Nat.mod_eq_of_lt j.isLt]
      have hidx0 : (⟨i.val + (t.val + 1) % a, by omega⟩ : Fin L) = i := by
        apply Fin.ext; dsimp; rw [hmod, add_zero]
      rw [hidx, ← heq] at hstep; rw [hidx0]; exact hstep
  have hwa0 : wa ⟨0, ha⟩ = w i := by simp [wa]
  let wb : Fin b → Fin d := fun t => w ⟨(j.val + t.val) % L, Nat.mod_lt _ hL⟩
  have hwb : IsClosedWalk adj wb := by
    intro t; dsimp only [wb]
    by_cases ht : t.val + 1 < b
    · have hmod : (t.val + 1) % b = t.val + 1 := Nat.mod_eq_of_lt ht
      have hstep := hw ⟨(j.val + t.val) % L, Nat.mod_lt _ hL⟩
      have hidx : ((j.val + t.val) % L + 1) % L = (j.val + (t.val + 1) % b) % L := by
        rw [hmod]
        have h1 : (j.val + t.val) % L + 1 ≡ j.val + t.val + 1 [MOD L] :=
          (Nat.mod_modEq _ _).add_right 1
        have h3 : ((j.val + t.val) % L + 1) % L = (j.val + t.val + 1) % L := h1
        rw [h3, add_assoc]
      simpa [hidx] using hstep
    · have hteq : t.val + 1 = b := by omega
      have hmod : (t.val + 1) % b = 0 := by rw [hteq, Nat.mod_self]
      have hstep := hw ⟨(j.val + t.val) % L, Nat.mod_lt _ hL⟩
      have hidx : (⟨((j.val + t.val) % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = i := by
        apply Fin.ext; dsimp
        have h1 : (j.val + t.val) % L + 1 ≡ j.val + t.val + 1 [MOD L] :=
          (Nat.mod_modEq _ _).add_right 1
        have h3 : ((j.val + t.val) % L + 1) % L = (j.val + t.val + 1) % L := h1
        rw [h3]
        have hsum : j.val + t.val + 1 = i.val + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hidx0 : (⟨(j.val + (t.val + 1) % b) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := by
        apply Fin.ext; dsimp; rw [hmod, add_zero, Nat.mod_eq_of_lt j.isLt]
      rw [hidx, heq] at hstep; rw [hidx0]; exact hstep
  have hwb0 : wb ⟨0, hb⟩ = w i := by
    rw [heq]; dsimp [wb]; congr 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt j.isLt
  refine ⟨a, b, ha, hb, hab, ⟨ha, wa, hwa, hwa0⟩, ⟨hb, wb, hwb, hwb0⟩, fun k => ?_⟩
  by_cases hka : i.val ≤ k.val ∧ k.val < j.val
  · left
    have hrot := isClosedWalk_rotate ha hwa ⟨k.val - i.val, by omega⟩
    have heqk : wa ⟨k.val - i.val, by omega⟩ = w k := by
      dsimp [wa]; congr 1; apply Fin.ext; dsimp; omega
    rwa [heqk] at hrot
  · right
    by_cases hkj : j.val ≤ k.val
    · have hrot := isClosedWalk_rotate hb hwb ⟨k.val - j.val, by have := k.isLt; omega⟩
      have heqk : wb ⟨k.val - j.val, by have := k.isLt; omega⟩ = w k := by
        dsimp [wb]; congr 1; apply Fin.ext; dsimp
        have : j.val + (k.val - j.val) = k.val := by omega
        rw [this, Nat.mod_eq_of_lt k.isLt]
      rwa [heqk] at hrot
    · have hrot := isClosedWalk_rotate hb hwb ⟨L - j.val + k.val, by omega⟩
      have heqk : wb ⟨L - j.val + k.val, by omega⟩ = w k := by
        dsimp [wb]; congr 1; apply Fin.ext; dsimp
        have : j.val + (L - j.val + k.val) = k.val + L := by have := j.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rwa [heqk] at hrot

/-- **Universal Divisibility Monotonicity (ALL `d ≥ 1`)**:
    For every classical diagonal Hamiltonian `h = diagOpQ adj`, periodic frustration-freeness at
    length `a ≥ 2` implies periodic frustration-freeness at EVERY positive multiple `b` of `a`! -/
theorem diag_1d_periodic_dvd_mono {d a b : ℕ} (adj : Fin d → Fin d → Bool)
    (ha : 2 ≤ a) (hb : 0 < b) (hdvd : a ∣ b)
    (hff : IsFF1DPeriodicQ (diagOpQ adj) a) :
    IsFF1DPeriodicQ (diagOpQ adj) b := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hb
  rw [isClosedWalk_iff_isFF1DPeriodicQ adj ha] at hff
  rcases hff with ⟨w, hw⟩
  have hwalk := hasWalkAt_mul (isClosedWalk_rotate (by omega) hw ⟨0, by omega⟩) k hk
  have hcomm : k * a = a * k := mul_comm k a
  rw [hcomm] at hwalk
  exact hasWalkAt_imp_ff (by nlinarith) hwalk

/-- **Universal Primality Theorem for Classical Diagonal 1D Periodic Cutoffs (ALL `d ≥ 1`)**:
    For EVERY local dimension `d ≥ 1` and EVERY classical diagonal Hamiltonian `h = diagOpQ adj`,
    if `M ≥ 2` is the SMALLEST periodic ring length at which `h` is frustrated (i.e., `h` is
    periodic FF for all `2 ≤ k < M` and frustrated at `M`), then **`M` IS ALWAYS PRIME**! -/
theorem diag_1d_periodic_first_frustrated_prime {d M : ℕ} (adj : Fin d → Fin d → Bool)
    (hM : 2 ≤ M)
    (hbelow : ∀ k : ℕ, 2 ≤ k → k < M → IsFF1DPeriodicQ (diagOpQ adj) k)
    (hfrust : ¬ IsFF1DPeriodicQ (diagOpQ adj) M) :
    Nat.Prime M := by
  by_contra hnp
  have hp : Nat.Prime M.minFac := Nat.minFac_prime (by omega)
  have hdvd : M.minFac ∣ M := Nat.minFac_dvd M
  have hge2 : 2 ≤ M.minFac := hp.two_le
  have hlt : M.minFac < M := by
    have hle : M.minFac ≤ M := Nat.minFac_le (by omega)
    have hne : M.minFac ≠ M := fun heq => hnp (heq ▸ hp)
    omega
  exact hfrust (diag_1d_periodic_dvd_mono adj hge2 (by omega) hdvd (hbelow M.minFac hge2 hlt))

/-! ### Part 6: Frobenius-Coin Arithmetic Helpers & Exact Cutoffs for `d = 7, 8, 9` (`= 7`) and `d = 10, 11, 12` (`= 11`) -/

private lemma coin_2_3 (L : ℕ) (hL : 2 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 2 + b * 3 = L := by
  have hm : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact ⟨L / 2, 0, by omega, by omega⟩
  · exact ⟨(L - 3) / 2, 1, by omega, by omega⟩

private lemma coin_2_5 (L : ℕ) (hL : 4 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 2 + b * 5 = L := by
  have hm : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact ⟨L / 2, 0, by omega, by omega⟩
  · exact ⟨(L - 5) / 2, 1, by omega, by omega⟩

private lemma coin_2_7 (L : ℕ) (hL : 6 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 2 + b * 7 = L := by
  have hm : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact ⟨L / 2, 0, by omega, by omega⟩
  · exact ⟨(L - 7) / 2, 1, by omega, by omega⟩

private lemma coin_2_9 (L : ℕ) (hL : 8 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 2 + b * 9 = L := by
  have hm : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact ⟨L / 2, 0, by omega, by omega⟩
  · exact ⟨(L - 9) / 2, 1, by omega, by omega⟩

private lemma coin_2_11 (L : ℕ) (hL : 10 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 2 + b * 11 = L := by
  have hm : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact ⟨L / 2, 0, by omega, by omega⟩
  · exact ⟨(L - 11) / 2, 1, by omega, by omega⟩

private lemma coin_3_4 (L : ℕ) (hL : 6 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 3 + b * 4 = L := by
  have hm : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · exact ⟨L / 3, 0, by omega, by omega⟩
  · exact ⟨(L - 4) / 3, 1, by omega, by omega⟩
  · exact ⟨(L - 8) / 3, 2, by omega, by omega⟩

private lemma coin_3_5 (L : ℕ) (hL : 8 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 3 + b * 5 = L := by
  have hm : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · exact ⟨L / 3, 0, by omega, by omega⟩
  · exact ⟨(L - 10) / 3, 2, by omega, by omega⟩
  · exact ⟨(L - 5) / 3, 1, by omega, by omega⟩

private lemma coin_3_7 (L : ℕ) (hL : 12 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 3 + b * 7 = L := by
  have hm : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · exact ⟨L / 3, 0, by omega, by omega⟩
  · exact ⟨(L - 7) / 3, 1, by omega, by omega⟩
  · exact ⟨(L - 14) / 3, 2, by omega, by omega⟩

private lemma coin_3_8 (L : ℕ) (hL : 14 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 3 + b * 8 = L := by
  have hm : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · exact ⟨L / 3, 0, by omega, by omega⟩
  · exact ⟨(L - 16) / 3, 2, by omega, by omega⟩
  · exact ⟨(L - 8) / 3, 1, by omega, by omega⟩

private lemma coin_4_7 (L : ℕ) (hL : 18 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 4 + b * 7 = L := by
  have hm : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · exact ⟨L / 4, 0, by omega, by omega⟩
  · exact ⟨(L - 21) / 4, 3, by omega, by omega⟩
  · exact ⟨(L - 14) / 4, 2, by omega, by omega⟩
  · exact ⟨(L - 7) / 4, 1, by omega, by omega⟩

private lemma coin_5_6 (L : ℕ) (hL : 20 ≤ L) : ∃ a b : ℕ, 0 < a + b ∧ a * 5 + b * 6 = L := by
  have hm : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
  rcases hm with h0 | h1 | h2 | h3 | h4
  · exact ⟨L / 5, 0, by omega, by omega⟩
  · exact ⟨(L - 6) / 5, 1, by omega, by omega⟩
  · exact ⟨(L - 12) / 5, 2, by omega, by omega⟩
  · exact ⟨(L - 18) / 5, 3, by omega, by omega⟩
  · exact ⟨(L - 24) / 5, 4, by omega, by omega⟩

/-- Helper: if a closed walk `w` has NO self-loops (`∀ x, adj x x ≠ true`) and `L ≤ 3`, then `w` is injective. -/
private lemma walk_inj_of_le_three {d L : ℕ} {adj : Fin d → Fin d → Bool}
    (hloop : ∀ x : Fin d, adj x x ≠ true) {w : Fin L → Fin d} (hw : IsClosedWalk adj w)
    (hL : L ≤ 3) : Function.Injective w := by
  intro i j hij
  by_contra hne
  have hne_val : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have hstep : ∀ k : Fin L, w k ≠ w ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro k hk; have := hw k; rw [hk] at this; exact hloop _ this
  by_cases h1 : (i.val + 1) % L = j.val
  · exact hstep i (by convert hij using 2; apply Fin.ext; exact h1)
  · have h2 : (j.val + 1) % L = i.val := by
      have hi := i.isLt; have hj := j.isLt
      have hLpos : 0 < L := by omega
      interval_cases L <;> omega
    exact hstep j (by convert hij.symm using 2; apply Fin.ext; exact h2)

/-- Helper: a closed walk of length `L` with no self-loops that is NOT injective splits at some
    vertex into two closed walks of lengths `a, b ≥ 2` with `a + b = L`! -/
private lemma walk_not_inj_split {d L : ℕ} {adj : Fin d → Fin d → Bool}
    (hloop : ∀ x : Fin d, adj x x ≠ true) (hL : 0 < L) {w : Fin L → Fin d}
    (hw : IsClosedWalk adj w) (hni : ¬ Function.Injective w) :
    ∃ (u : Fin d) (a b : ℕ), 2 ≤ a ∧ 2 ≤ b ∧ a + b = L ∧
      HasWalkAt adj a u ∧ HasWalkAt adj b u ∧
      (∀ k : Fin L, HasWalkAt adj a (w k) ∨ HasWalkAt adj b (w k)) ∧
      (∃ i : Fin L, w i = u) := by
  have hex : ∃ i j : Fin L, i.val < j.val ∧ w i = w j := by
    by_contra hall; push Not at hall
    apply hni; intro i j hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun e => hne (Fin.ext e); omega
    rcases hlt with h | h
    · exact hall i j h hij
    · exact hall j i h hij.symm
  rcases hex with ⟨i, j, hij, heq⟩
  obtain ⟨a, b, ha, hb, hab, hwa, hwb, hcov⟩ := isClosedWalk_split hL hw hij heq
  have ha2 : 2 ≤ a := by
    by_contra h1
    have ha1 : a = 1 := by omega
    rcases hwa with ⟨_, wa, hwa_walk, _⟩
    have := hwa_walk ⟨0, ha⟩
    have h0 : (⟨(0 + 1) % a, Nat.mod_lt _ ha⟩ : Fin a) = ⟨0, ha⟩ := by
      apply Fin.ext; dsimp; rw [ha1]
    rw [h0] at this; exact hloop _ this
  have hb2 : 2 ≤ b := by
    by_contra h1
    have hb1 : b = 1 := by omega
    rcases hwb with ⟨_, wb, hwb_walk, _⟩
    have := hwb_walk ⟨0, hb⟩
    have h0 : (⟨(0 + 1) % b, Nat.mod_lt _ hb⟩ : Fin b) = ⟨0, hb⟩ := by
      apply Fin.ext; dsimp; rw [hb1]
    rw [h0] at this; exact hloop _ this
  exact ⟨w i, a, b, ha2, hb2, hab, hwa, hwb, hcov, ⟨i, rfl⟩⟩

/-- Helper: pigeonhole on two disjoint subsets of `Fin d` given by injective walks `w1, w2`. -/
private lemma exists_common_of_sum_gt {d L1 L2 : ℕ} {w1 : Fin L1 → Fin d} {w2 : Fin L2 → Fin d}
    (h1 : Function.Injective w1) (h2 : Function.Injective w2) (hgt : d < L1 + L2) :
    ∃ (i : Fin L1) (j : Fin L2), w1 i = w2 j := by
  by_contra hdisj; push Not at hdisj
  let S1 : Finset (Fin d) := Finset.univ.image w1
  let S2 : Finset (Fin d) := Finset.univ.image w2
  have hc1 : S1.card = L1 := by
    rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
  have hc2 : S2.card = L2 := by
    rw [Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
  have hd : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
    exact hdisj i j hj.symm
  have hle : (S1 ∪ S2).card ≤ d := by
    have := Finset.card_le_univ (S1 ∪ S2); simpa [Fintype.card_fin] using this
  rw [Finset.card_union_of_disjoint hd, hc1, hc2] at hle
  omega

/-- Helper: pigeonhole on THREE pairwise disjoint injective walks in `Fin d`. -/
private lemma exists_pair_common_of_three_sum_gt {d L1 L2 L3 : ℕ}
    {w1 : Fin L1 → Fin d} {w2 : Fin L2 → Fin d} {w3 : Fin L3 → Fin d}
    (h1 : Function.Injective w1) (h2 : Function.Injective w2) (h3 : Function.Injective w3)
    (hgt : d < L1 + L2 + L3) :
    (∃ i j, w1 i = w2 j) ∨ (∃ i k, w1 i = w3 k) ∨ (∃ j k, w2 j = w3 k) := by
  by_contra hall; push Not at hall
  rcases hall with ⟨h12, h13, h23⟩
  let S1 : Finset (Fin d) := Finset.univ.image w1
  let S2 : Finset (Fin d) := Finset.univ.image w2
  let S3 : Finset (Fin d) := Finset.univ.image w3
  have hc1 : S1.card = L1 := by
    rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
  have hc2 : S2.card = L2 := by
    rw [Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
  have hc3 : S3.card = L3 := by
    rw [Finset.card_image_of_injective _ h3, Finset.card_univ, Fintype.card_fin]
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
    exact h12 i j hj.symm
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro x hx12 hx3
    rcases Finset.mem_image.mp hx3 with ⟨k, _, rfl⟩
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨i, _, hi⟩; exact h13 i k hi
    · rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩; exact h23 j k hj
  have hle : ((S1 ∪ S2) ∪ S3).card ≤ d := by
    have := Finset.card_le_univ ((S1 ∪ S2) ∪ S3); simpa [Fintype.card_fin] using this
  rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3] at hle
  omega

/-- Helper: if a walk `w` of length `L` avoids two disjoint injective walks `w1, w2` of lengths
    `L1, L2` with `d < L + L1 + L2`, then `w` CANNOT be injective! -/
private lemma not_inj_of_avoid_two {d L L1 L2 : ℕ}
    {w : Fin L → Fin d} {w1 : Fin L1 → Fin d} {w2 : Fin L2 → Fin d}
    (h1 : Function.Injective w1) (h2 : Function.Injective w2)
    (h12 : ∀ i j, w1 i ≠ w2 j)
    (ha1 : ∀ k i, w k ≠ w1 i) (ha2 : ∀ k j, w k ≠ w2 j)
    (hgt : d < L1 + L2 + L) : ¬ Function.Injective w := by
  intro hinj
  rcases exists_pair_common_of_three_sum_gt h1 h2 hinj hgt with ⟨i, j, h⟩ | ⟨i, k, h⟩ | ⟨j, k, h⟩
  · exact h12 i j h
  · exact ha1 k i h.symm
  · exact ha2 k j h.symm

/-- **Exact Diagonal 1D Periodic Cutoff Upper Bound for ALL `d ≤ 9` (`≤ 7`)**:
    For every `d ≤ 9`, any classical diagonal interaction that is periodic FF at `L = 2, 3, 5, 7`
    is periodic FF on EVERY periodic ring `L ≥ 2`! -/
theorem diag_1d_periodic_cutoff_d_le_9_upper {d : ℕ} (hd : d ≤ 9) (adj : Fin d → Fin d → Bool)
    (h2 : IsFF1DPeriodicQ (diagOpQ adj) 2)
    (h3 : IsFF1DPeriodicQ (diagOpQ adj) 3)
    (h5 : IsFF1DPeriodicQ (diagOpQ adj) 5)
    (h7 : IsFF1DPeriodicQ (diagOpQ adj) 7) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  by_cases hloop : ∃ x : Fin d, adj x x = true
  · rcases hloop with ⟨x, hx⟩; exact diag_periodic_all_of_selfLoop adj hx
  · push Not at hloop
    have h4 : IsFF1DPeriodicQ (diagOpQ adj) 4 := diag_1d_periodic_dvd_mono adj (by omega) (by omega) ⟨2, rfl⟩ h2
    have h6 : IsFF1DPeriodicQ (diagOpQ adj) 6 := diag_1d_periodic_dvd_mono adj (by omega) (by omega) ⟨3, rfl⟩ h2
    have hsmall : ∀ L : ℕ, 2 ≤ L → L ≤ 7 → IsFF1DPeriodicQ (diagOpQ adj) L := by
      intro L hL1 hL2; interval_cases L <;> assumption
    obtain ⟨w2, hw2⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h2
    obtain ⟨w3, hw3⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h3
    obtain ⟨w5, hw5⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h5
    have hi2 : Function.Injective w2 := walk_inj_of_le_three hloop hw2 (by omega)
    have hi3 : Function.Injective w3 := walk_inj_of_le_three hloop hw3 (by omega)
    by_cases hi5 : Function.Injective w5
    · -- Pigeonhole: `2 + 3 + 5 = 10 > 9 ≥ d`, so two of `w2, w3, w5` share a vertex!
      rcases exists_pair_common_of_three_sum_gt hi2 hi3 hi5 (by omega) with
        ⟨i, j, heq⟩ | ⟨i, k, heq⟩ | ⟨j, k, heq⟩
      · -- `w2` meets `w3`: `⟨2, 3⟩` covers ALL `L ≥ 2`!
        intro L hL
        obtain ⟨a, b, hab, hEq⟩ := coin_2_3 L hL
        have hwalk := hasWalkAt_linComb (isClosedWalk_rotate (by omega) hw2 i)
          (by rw [heq]; exact isClosedWalk_rotate (by omega) hw3 j) a b hab
        rw [hEq] at hwalk; exact hasWalkAt_imp_ff hL hwalk
      · -- `w2` meets `w5`: `⟨2, 5⟩` covers ALL `L ≥ 4` (plus `2, 3`)!
        intro L hL
        by_cases hL7 : L ≤ 7
        · exact hsmall L hL hL7
        · obtain ⟨a, b, hab, hEq⟩ := coin_2_5 L (by omega)
          have hwalk := hasWalkAt_linComb (isClosedWalk_rotate (by omega) hw2 i)
            (by rw [heq]; exact isClosedWalk_rotate (by omega) hw5 k) a b hab
          rw [hEq] at hwalk; exact hasWalkAt_imp_ff hL hwalk
      · -- `w3` meets `w5`: `⟨3, 5⟩` covers ALL `L ≥ 8` (plus `2..7`)!
        intro L hL
        by_cases hL7 : L ≤ 7
        · exact hsmall L hL hL7
        · obtain ⟨a, b, hab, hEq⟩ := coin_3_5 L (by omega)
          have hwalk := hasWalkAt_linComb (isClosedWalk_rotate (by omega) hw3 j)
            (by rw [heq]; exact isClosedWalk_rotate (by omega) hw5 k) a b hab
          rw [hEq] at hwalk; exact hasWalkAt_imp_ff hL hwalk
    · -- `w5` repeats a vertex → splits into `(2, 3)` sharing a vertex → covers ALL `L ≥ 2`!
      obtain ⟨u, a, b, ha2, hb2, hab, hwa, hwb, _, _⟩ := walk_not_inj_split hloop (by omega) hw5 hi5
      have h23 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
      intro L hL
      obtain ⟨x, y, hxy, hEq⟩ := coin_2_3 L hL
      rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hw := hasWalkAt_linComb hwa hwb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
      · have hw := hasWalkAt_linComb hwb hwa x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw

/-- Helper: pad an adjacency matrix `adj : Fin d₁ → Fin d₁ → Bool` by isolated states to `Fin d₂` (`d₁ ≤ d₂`). -/
private def padAdj {d₁ d₂ : ℕ} (_h : d₁ ≤ d₂) (adj : Fin d₁ → Fin d₁ → Bool) :
    Fin d₂ → Fin d₂ → Bool := fun a b =>
  if ha : a.val < d₁ then
    if hb : b.val < d₁ then adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ else false
  else false

private lemma isFF1DPeriodicQ_padAdj_iff {d₁ d₂ L : ℕ} (h : d₁ ≤ d₂)
    (adj : Fin d₁ → Fin d₁ → Bool) (hL : 2 ≤ L) :
    IsFF1DPeriodicQ (diagOpQ (padAdj h adj)) L ↔ IsFF1DPeriodicQ (diagOpQ adj) L := by
  rw [isFF1DPeriodicQ_diag_iff (padAdj h adj) hL, isFF1DPeriodicQ_diag_iff adj hL]
  constructor
  · rintro ⟨w, hw⟩
    have hlt : ∀ i : Fin L, (w i).val < d₁ := by
      intro i; have hi := hw i
      by_cases ha : (w i).val < d₁
      · exact ha
      · simp [padAdj, ha] at hi
    refine ⟨fun i => ⟨(w i).val, hlt i⟩, fun i => ?_⟩
    have hi := hw i
    simpa [padAdj, hlt i, hlt ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩] using hi
  · rintro ⟨w, hw⟩
    refine ⟨fun i => ⟨(w i).val, by omega⟩, fun i => ?_⟩
    simpa [padAdj, (w i).isLt, (w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).isLt] using hw i

/-- **Exact Diagonal 1D Periodic Cutoff `= 7` for `d = 7, 8, 9`**:
    Combines `diag_1d_periodic_cutoff_d_le_9_upper` with the padded `adjD7` witness. -/
theorem diag_1d_periodic_cutoff_d7_8_9_exact {d : ℕ} (hd7 : 7 ≤ d) (hd9 : d ≤ 9) :
    (∀ adj : Fin d → Fin d → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 → IsFF1DPeriodicQ (diagOpQ adj) 3 →
      IsFF1DPeriodicQ (diagOpQ adj) 5 → IsFF1DPeriodicQ (diagOpQ adj) 7 →
      ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L) ∧
    (∃ adj : Fin d → Fin d → Bool,
      (∀ L : ℕ, 2 ≤ L → L ≤ 6 → IsFF1DPeriodicQ (diagOpQ adj) L) ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 7) := by
  refine ⟨diag_1d_periodic_cutoff_d_le_9_upper hd9, ?_⟩
  rcases diag_1d_periodic_cutoff_d7_lower_7 with ⟨adj, h2, h3, h4, h5, h6, h7⟩
  refine ⟨padAdj hd7 adj, fun L hL2 hL6 => ?_, fun h => h7 ((isFF1DPeriodicQ_padAdj_iff hd7 adj (by omega)).mp h)⟩
  rw [isFF1DPeriodicQ_padAdj_iff hd7 adj hL2]
  interval_cases L <;> assumption

/-- **Exact Diagonal 1D Periodic Cutoff Upper Bound for ALL `d ≤ 12` (`≤ 11`)**:
    For every `d ≤ 12`, any classical diagonal interaction that is periodic FF at the 5 primes
    `L = 2, 3, 5, 7, 11` is periodic FF on EVERY periodic ring `L ≥ 2`! -/
theorem diag_1d_periodic_cutoff_d_le_12_upper {d : ℕ} (hd : d ≤ 12) (adj : Fin d → Fin d → Bool)
    (h2 : IsFF1DPeriodicQ (diagOpQ adj) 2)
    (h3 : IsFF1DPeriodicQ (diagOpQ adj) 3)
    (h5 : IsFF1DPeriodicQ (diagOpQ adj) 5)
    (h7 : IsFF1DPeriodicQ (diagOpQ adj) 7)
    (h11 : IsFF1DPeriodicQ (diagOpQ adj) 11) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L := by
  by_cases hloop : ∃ x : Fin d, adj x x = true
  · rcases hloop with ⟨x, hx⟩; exact diag_periodic_all_of_selfLoop adj hx
  · push Not at hloop
    have heven_all : ∀ L : ℕ, 2 ≤ L → L % 2 = 0 → IsFF1DPeriodicQ (diagOpQ adj) L := fun L hL hm =>
      diag_1d_periodic_dvd_mono adj (by omega) (by omega) ⟨L / 2, by omega⟩ h2
    have hmul3_all : ∀ L : ℕ, 3 ≤ L → L % 3 = 0 → IsFF1DPeriodicQ (diagOpQ adj) L := fun L hL hm =>
      diag_1d_periodic_dvd_mono adj (by omega) (by omega) ⟨L / 3, by omega⟩ h3
    have hmul5_all : ∀ L : ℕ, 5 ≤ L → L % 5 = 0 → IsFF1DPeriodicQ (diagOpQ adj) L := fun L hL hm =>
      diag_1d_periodic_dvd_mono adj (by omega) (by omega) ⟨L / 5, by omega⟩ h5
    have hle12 : ∀ L : ℕ, 2 ≤ L → L ≤ 12 → IsFF1DPeriodicQ (diagOpQ adj) L := by
      intro L hL1 hL2
      interval_cases L
      · exact h2
      · exact h3
      · exact heven_all 4 (by omega) (by decide)
      · exact h5
      · exact heven_all 6 (by omega) (by decide)
      · exact h7
      · exact heven_all 8 (by omega) (by decide)
      · exact hmul3_all 9 (by omega) (by decide)
      · exact heven_all 10 (by omega) (by decide)
      · exact h11
      · exact heven_all 12 (by omega) (by decide)
    -- Convenient coin-closure shortcuts using `hle12`:
    have of_2_3 : ∀ v, HasWalkAt adj 2 v → HasWalkAt adj 3 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        obtain ⟨x, y, hxy, hEq⟩ := coin_2_3 L hL
        have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_2_5 : ∀ v, HasWalkAt adj 2 v → HasWalkAt adj 5 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_2_5 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_2_7 : ∀ v, HasWalkAt adj 2 v → HasWalkAt adj 7 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_2_7 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_2_9 : ∀ v, HasWalkAt adj 2 v → HasWalkAt adj 9 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_2_9 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_2_11 : ∀ v, HasWalkAt adj 2 v → HasWalkAt adj 11 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_2_11 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_3_4 : ∀ v, HasWalkAt adj 3 v → HasWalkAt adj 4 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_3_4 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_3_5 : ∀ v, HasWalkAt adj 3 v → HasWalkAt adj 5 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_3_5 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    have of_3_7 : ∀ v, HasWalkAt adj 3 v → HasWalkAt adj 7 v → ∀ L, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L :=
      fun v ha hb L hL => by
        by_cases h : L ≤ 12
        · exact hle12 L hL h
        · obtain ⟨x, y, hxy, hEq⟩ := coin_3_7 L (by omega)
          have hw := hasWalkAt_linComb ha hb x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    obtain ⟨w2, hw2⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h2
    obtain ⟨w3, hw3⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h3
    obtain ⟨w5, hw5⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h5
    obtain ⟨w7, hw7⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h7
    obtain ⟨w11, hw11⟩ := (isClosedWalk_iff_isFF1DPeriodicQ adj (by omega)).mp h11
    have hi2 : Function.Injective w2 := walk_inj_of_le_three hloop hw2 (by omega)
    have hi3 : Function.Injective w3 := walk_inj_of_le_three hloop hw3 (by omega)
    -- Step 1: If `w2` meets `w3`, done via `⟨2, 3⟩`.
    by_cases h23 : ∃ i j, w2 i = w3 j
    · rcases h23 with ⟨i, j, heq⟩
      exact of_2_3 (w2 i) (isClosedWalk_rotate (by omega) hw2 i)
        (by rw [heq]; exact isClosedWalk_rotate (by omega) hw3 j)
    push Not at h23
    -- Step 2: `w5` must be injective (else splits into `(2, 3)`) and disjoint from `w2, w3`!
    by_cases hi5 : ¬ Function.Injective w5
    · obtain ⟨u, a, b, ha2, hb2, hab, hwa, hwb, _, _⟩ := walk_not_inj_split hloop (by omega) hw5 hi5
      have hsplit : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
      rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact of_2_3 u hwa hwb
      · exact of_2_3 u hwb hwa
    push Not at hi5
    by_cases h52 : ∃ k i, w5 k = w2 i
    · rcases h52 with ⟨k, i, heq⟩
      exact of_2_5 (w2 i) (isClosedWalk_rotate (by omega) hw2 i)
        (by rw [← heq]; exact isClosedWalk_rotate (by omega) hw5 k)
    push Not at h52
    by_cases h53 : ∃ k j, w5 k = w3 j
    · rcases h53 with ⟨k, j, heq⟩
      exact of_3_5 (w3 j) (isClosedWalk_rotate (by omega) hw3 j)
        (by rw [← heq]; exact isClosedWalk_rotate (by omega) hw5 k)
    push Not at h53
    -- Step 3: `w7` must be injective (else splits into `(2, 5)` or `(3, 4)`) and disjoint from `w2, w3`!
    by_cases hi7 : ¬ Function.Injective w7
    · obtain ⟨u, a, b, ha2, hb2, hab, hwa, hwb, _, _⟩ := walk_not_inj_split hloop (by omega) hw7 hi7
      have hsplit : (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by omega
      rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact of_2_5 u hwa hwb
      · exact of_2_5 u hwb hwa
      · exact of_3_4 u hwa hwb
      · exact of_3_4 u hwb hwa
    push Not at hi7
    by_cases h72 : ∃ k i, w7 k = w2 i
    · rcases h72 with ⟨k, i, heq⟩
      exact of_2_7 (w2 i) (isClosedWalk_rotate (by omega) hw2 i)
        (by rw [← heq]; exact isClosedWalk_rotate (by omega) hw7 k)
    push Not at h72
    by_cases h73 : ∃ k j, w7 k = w3 j
    · rcases h73 with ⟨k, j, heq⟩
      exact of_3_7 (w3 j) (isClosedWalk_rotate (by omega) hw3 j)
        (by rw [← heq]; exact isClosedWalk_rotate (by omega) hw7 k)
    push Not at h73
    -- Now `w2` (2), `w3` (3), `w7` (7) are pairwise disjoint, so `2 + 3 + 7 = 12 ≤ d ≤ 12` (forces `d = 12`,
    -- and every vertex of `Fin d` not in `w2 ∪ w3` lies in `w7`!).
    have hd12 : d = 12 := by
      by_contra hlt
      rcases exists_pair_common_of_three_sum_gt hi2 hi3 hi7 (by omega) with
        ⟨i, j, h⟩ | ⟨i, k, h⟩ | ⟨j, k, h⟩
      · exact h23 i j h
      · exact h72 k i h.symm
      · exact h73 k j h.symm
    have hmem_part : ∀ x : Fin d, (∃ i, w2 i = x) ∨ (∃ j, w3 j = x) ∨ (∃ k, w7 k = x) := by
      intro x
      by_contra hnone; push Not at hnone
      rcases hnone with ⟨hn2, hn3, hn7⟩
      let S2 : Finset (Fin d) := Finset.univ.image w2
      let S3 : Finset (Fin d) := Finset.univ.image w3
      let S7 : Finset (Fin d) := Finset.univ.image w7
      have hc2 : S2.card = 2 := by rw [Finset.card_image_of_injective _ hi2]; simp
      have hc3 : S3.card = 3 := by rw [Finset.card_image_of_injective _ hi3]; simp
      have hc7 : S7.card = 7 := by rw [Finset.card_image_of_injective _ hi7]; simp
      have hd23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]; intro y hy2 hy3
        rcases Finset.mem_image.mp hy2 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hy3 with ⟨j, _, hj⟩; exact h23 i j hj.symm
      have hd23_7 : Disjoint (S2 ∪ S3) S7 := by
        rw [Finset.disjoint_left]; intro y hy23 hy7
        rcases Finset.mem_image.mp hy7 with ⟨k, _, rfl⟩
        rcases Finset.mem_union.mp hy23 with hy2 | hy3
        · rcases Finset.mem_image.mp hy2 with ⟨i, _, hi⟩; exact h72 k i hi.symm
        · rcases Finset.mem_image.mp hy3 with ⟨j, _, hj⟩; exact h73 k j hj.symm
      have hcard : ((S2 ∪ S3) ∪ S7).card = d := by
        rw [Finset.card_union_of_disjoint hd23_7, Finset.card_union_of_disjoint hd23, hc2, hc3, hc7, hd12]
      have heq_univ : (S2 ∪ S3) ∪ S7 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
      have hx : x ∈ (S2 ∪ S3) ∪ S7 := by rw [heq_univ]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hx23 | hx7
      · rcases Finset.mem_union.mp hx23 with hx2 | hx3
        · rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩; exact hn2 i hi
        · rcases Finset.mem_image.mp hx3 with ⟨j, _, hj⟩; exact hn3 j hj
      · rcases Finset.mem_image.mp hx7 with ⟨k, _, hk⟩; exact hn7 k hk
    -- Step 4: Analyze `w11`! If `w11` hits `w2`, done via `⟨2, 11⟩`.
    by_cases h11_2 : ∃ k i, w11 k = w2 i
    · rcases h11_2 with ⟨k, i, heq⟩
      exact of_2_11 (w2 i) (isClosedWalk_rotate (by omega) hw2 i)
        (by rw [← heq]; exact isClosedWalk_rotate (by omega) hw11 k)
    push Not at h11_2
    -- Since `w11` avoids `w2` (`11 + 2 = 13 > 12 = d`), `w11` CANNOT be injective!
    have hni11 : ¬ Function.Injective w11 := by
      intro hi11
      obtain ⟨k, i, heq⟩ := exists_common_of_sum_gt hi11 hi2 (by omega)
      exact h11_2 k i heq
    obtain ⟨u, a, b, ha2, hb2, hab, hwa, hwb, _, _⟩ := walk_not_inj_split hloop (by omega) hw11 hni11
    -- WLOG reduce the 8 ordered pairs summing to 11 to the 4 unordered pairs `(2,9), (3,8), (4,7), (5,6)`.
    have hcases : (HasWalkAt adj 2 u ∧ HasWalkAt adj 9 u) ∨
        (HasWalkAt adj 3 u ∧ HasWalkAt adj 8 u) ∨
        (HasWalkAt adj 4 u ∧ HasWalkAt adj 7 u) ∨
        (HasWalkAt adj 5 u ∧ HasWalkAt adj 6 u) := by
      have hp : (a = 2 ∧ b = 9) ∨ (a = 9 ∧ b = 2) ∨ (a = 3 ∧ b = 8) ∨ (a = 8 ∧ b = 3) ∨
          (a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) := by omega
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hwa, hwb⟩
      · exact Or.inl ⟨hwb, hwa⟩
      · exact Or.inr (Or.inl ⟨hwa, hwb⟩)
      · exact Or.inr (Or.inl ⟨hwb, hwa⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hwa, hwb⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hwb, hwa⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hwa, hwb⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hwb, hwa⟩))
    rcases hcases with ⟨h2u, h9u⟩ | ⟨h3u, h8u⟩ | ⟨h4u, h7u⟩ | ⟨h5u, h6u⟩
    · -- Subcase (2, 9): `⟨2, 9⟩` covers all `L ≥ 8`!
      exact of_2_9 u h2u h9u
    · -- Subcase (3, 8): `⟨3, 8⟩` covers all `L ≥ 14`, so we ONLY need `L = 13`!
      have h13 : IsFF1DPeriodicQ (diagOpQ adj) 13 := by
        rcases h8u with ⟨_, w8, hw8, hw80⟩
        by_cases h85 : ∃ k i, w8 k = w5 i
        · rcases h85 with ⟨k, i, heq⟩
          have hw8k := isClosedWalk_rotate (by omega) hw8 k
          have hw5i : HasWalkAt adj 5 (w8 k) := by rw [heq]; exact isClosedWalk_rotate (by omega) hw5 i
          exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add hw5i hw8k)
        · push Not at h85
          -- `w8` avoids `w5` (`8 + 5 = 13 > 12 = d`), so `w8` repeats a vertex!
          have hni8 : ¬ Function.Injective w8 := by
            intro hi8
            obtain ⟨k, i, heq⟩ := exists_common_of_sum_gt hi8 hi5 (by omega)
            exact h85 k i heq
          obtain ⟨v, p, q, hp2, hq2, hpq, hwp, hwq, hcov, ⟨iv, hiv⟩⟩ :=
            walk_not_inj_split hloop (by omega) hw8 hni8
          have hsp : (p = 2 ∧ q = 6) ∨ (p = 6 ∧ q = 2) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) ∨ (p = 4 ∧ q = 4) := by omega
          rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- `(2, 6)`: insert `2`-walk at `iv` into `w8` → `10`-walk at `u = w8 0`, plus `3`-walk = `13`!
            have h10 : HasWalkAt adj 10 u := by
              have h2iv : HasWalkAt adj 2 (w8 iv) := by rw [hiv]; exact hwp
              have hi := hasWalkAt_insert (by omega) hw8 iv ⟨0, by omega⟩ h2iv
              rwa [hw80] at hi
            exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add h3u h10)
          · have h10 : HasWalkAt adj 10 u := by
              have h2iv : HasWalkAt adj 2 (w8 iv) := by rw [hiv]; exact hwq
              have hi := hasWalkAt_insert (by omega) hw8 iv ⟨0, by omega⟩ h2iv
              rwa [hw80] at hi
            exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add h3u h10)
          · -- `(3, 5)`: `3 + 5 + 5 = 13` at `v`!
            exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add hwp (hasWalkAt_add hwq hwq))
          · exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add hwq (hasWalkAt_add hwp hwp))
          · -- `(4, 4)`: `u = w8 0` has a `4`-walk AND `3`-walk → `3 + 3 + 3 + 4 = 13`!
            have h4u' : HasWalkAt adj 4 u := by
              rcases hcov ⟨0, by omega⟩ with h | h <;> rwa [hw80] at h
            exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add (hasWalkAt_mul h3u 3 (by omega)) h4u')
      intro L hL
      by_cases hL12 : L ≤ 12
      · exact hle12 L hL hL12
      · by_cases hL13 : L = 13
        · subst hL13; exact h13
        · obtain ⟨x, y, hxy, hEq⟩ := coin_3_8 L (by omega)
          have hw := hasWalkAt_linComb h3u h8u x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    · -- Subcase (4, 7): `⟨4, 7⟩` covers all `L ≥ 18`, and `14, 15, 16` are even/divisible by 3,
      -- so we ONLY need `L = 13` and `L = 17`!
      have h13_17 : IsFF1DPeriodicQ (diagOpQ adj) 13 ∧ IsFF1DPeriodicQ (diagOpQ adj) 17 := by
        rcases h4u with ⟨_, w4, hw4, hw40⟩
        by_cases hni4 : ¬ Function.Injective w4
        · -- `w4` repeats a vertex → splits into `(2, 2)`! Insert `2`-walk 1× or 3× into `w4` → `6` or `10` at `u`, + `7` = `13, 17`!
          obtain ⟨v, p, q, hp2, hq2, hpq, hwp, _, _, ⟨iv, hiv⟩⟩ :=
            walk_not_inj_split hloop (by omega) hw4 hni4
          have hp_eq : p = 2 := by omega
          subst hp_eq
          have h2iv : HasWalkAt adj 2 (w4 iv) := by rwa [hiv]
          have h6u : HasWalkAt adj 6 u := by
            have := hasWalkAt_insert (by omega) hw4 iv ⟨0, by omega⟩ h2iv; rwa [hw40] at this
          have h10u : HasWalkAt adj 10 u := by
            have := hasWalkAt_insert (by omega) hw4 iv ⟨0, by omega⟩ (hasWalkAt_mul h2iv 3 (by omega))
            rwa [hw40] at this
          exact ⟨hasWalkAt_imp_ff (by omega) (hasWalkAt_add h6u h7u),
            hasWalkAt_imp_ff (by omega) (hasWalkAt_add h10u h7u)⟩
        push Not at hni4
        by_cases h42 : ∃ iv i, w4 iv = w2 i
        · rcases h42 with ⟨iv, i, heq⟩
          have h2iv : HasWalkAt adj 2 (w4 iv) := by rw [heq]; exact isClosedWalk_rotate (by omega) hw2 i
          have h6u : HasWalkAt adj 6 u := by
            have := hasWalkAt_insert (by omega) hw4 iv ⟨0, by omega⟩ h2iv; rwa [hw40] at this
          have h10u : HasWalkAt adj 10 u := by
            have := hasWalkAt_insert (by omega) hw4 iv ⟨0, by omega⟩ (hasWalkAt_mul h2iv 3 (by omega))
            rwa [hw40] at this
          exact ⟨hasWalkAt_imp_ff (by omega) (hasWalkAt_add h6u h7u),
            hasWalkAt_imp_ff (by omega) (hasWalkAt_add h10u h7u)⟩
        push Not at h42
        by_cases h43 : ∃ iv j, w4 iv = w3 j
        · rcases h43 with ⟨iv, j, heq⟩
          have h3iv : HasWalkAt adj 3 (w4 iv) := by rw [heq]; exact isClosedWalk_rotate (by omega) hw3 j
          have h4iv := isClosedWalk_rotate (by omega) hw4 iv
          exact ⟨hasWalkAt_imp_ff (by omega) (hasWalkAt_add (hasWalkAt_mul h3iv 3 (by omega)) h4iv),
            hasWalkAt_imp_ff (by omega) (hasWalkAt_add (hasWalkAt_mul h3iv 3 (by omega)) (hasWalkAt_mul h4iv 2 (by omega)))⟩
        push Not at h43
        -- `w4` avoids `w2` and `w3`, AND `w5` avoids `w2` and `w3`! Since `2 + 3 + 4 + 5 = 14 > 12`, `w4` MUST meet `w5`!
        have h45 : ∃ iv k, w4 iv = w5 k := by
          by_contra hdisj; push Not at hdisj
          let S2 : Finset (Fin d) := Finset.univ.image w2
          let S3 : Finset (Fin d) := Finset.univ.image w3
          let S4 : Finset (Fin d) := Finset.univ.image w4
          let S5 : Finset (Fin d) := Finset.univ.image w5
          have hc2 : S2.card = 2 := by rw [Finset.card_image_of_injective _ hi2]; simp
          have hc3 : S3.card = 3 := by rw [Finset.card_image_of_injective _ hi3]; simp
          have hc4 : S4.card = 4 := by rw [Finset.card_image_of_injective _ hni4]; simp
          have hc5 : S5.card = 5 := by rw [Finset.card_image_of_injective _ hi5]; simp
          have hd23 : Disjoint S2 S3 := by
            rw [Finset.disjoint_left]; intro y hy2 hy3
            rcases Finset.mem_image.mp hy2 with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hy3 with ⟨j, _, hj⟩; exact h23 i j hj.symm
          have hd23_4 : Disjoint (S2 ∪ S3) S4 := by
            rw [Finset.disjoint_left]; intro y hy23 hy4
            rcases Finset.mem_image.mp hy4 with ⟨iv, _, rfl⟩
            rcases Finset.mem_union.mp hy23 with hy2 | hy3
            · rcases Finset.mem_image.mp hy2 with ⟨i, _, hi⟩; exact h42 iv i hi.symm
            · rcases Finset.mem_image.mp hy3 with ⟨j, _, hj⟩; exact h43 iv j hj.symm
          have hd234_5 : Disjoint ((S2 ∪ S3) ∪ S4) S5 := by
            rw [Finset.disjoint_left]; intro y hy234 hy5
            rcases Finset.mem_image.mp hy5 with ⟨k, _, rfl⟩
            rcases Finset.mem_union.mp hy234 with hy23 | hy4
            · rcases Finset.mem_union.mp hy23 with hy2 | hy3
              · rcases Finset.mem_image.mp hy2 with ⟨i, _, hi⟩; exact h52 k i hi.symm
              · rcases Finset.mem_image.mp hy3 with ⟨j, _, hj⟩; exact h53 k j hj.symm
            · rcases Finset.mem_image.mp hy4 with ⟨iv, _, hiv⟩; exact hdisj iv k hiv
          have hle : (((S2 ∪ S3) ∪ S4) ∪ S5).card ≤ d := by
            have := Finset.card_le_univ (((S2 ∪ S3) ∪ S4) ∪ S5); simpa [Fintype.card_fin] using this
          rw [Finset.card_union_of_disjoint hd234_5, Finset.card_union_of_disjoint hd23_4,
            Finset.card_union_of_disjoint hd23, hc2, hc3, hc4, hc5] at hle
          omega
        rcases h45 with ⟨iv, k, heq⟩
        have h4iv := isClosedWalk_rotate (by omega) hw4 iv
        have h5iv : HasWalkAt adj 5 (w4 iv) := by rw [heq]; exact isClosedWalk_rotate (by omega) hw5 k
        exact ⟨hasWalkAt_imp_ff (by omega) (hasWalkAt_add (hasWalkAt_mul h4iv 2 (by omega)) h5iv),
          hasWalkAt_imp_ff (by omega) (hasWalkAt_add (hasWalkAt_mul h4iv 3 (by omega)) h5iv)⟩
      intro L hL
      by_cases hL12 : L ≤ 12
      · exact hle12 L hL hL12
      · by_cases hL17 : L ≤ 17
        · interval_cases L
          · exact h13_17.1
          · exact heven_all 14 (by omega) (by decide)
          · exact hmul3_all 15 (by omega) (by decide)
          · exact heven_all 16 (by omega) (by decide)
          · exact h13_17.2
        · obtain ⟨x, y, hxy, hEq⟩ := coin_4_7 L (by omega)
          have hw := hasWalkAt_linComb h4u h7u x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw
    · -- Subcase (5, 6): `⟨5, 6⟩` covers all `L ≥ 20` plus `15, 16, 17, 18`; only `13` and `19` remain!
      -- Look at `u` in our partition `Fin d = w2 ⊔ w3 ⊔ w7`:
      rcases hmem_part u with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
      · exact of_2_5 u (by rw [← hi]; exact isClosedWalk_rotate (by omega) hw2 i) h5u
      · exact of_3_5 u (by rw [← hj]; exact isClosedWalk_rotate (by omega) hw3 j) h5u
      · have h7u' : HasWalkAt adj 7 u := by rw [← hk]; exact isClosedWalk_rotate (by omega) hw7 k
        have h13 : IsFF1DPeriodicQ (diagOpQ adj) 13 :=
          hasWalkAt_imp_ff (by omega) (hasWalkAt_add h6u h7u')
        have h19 : IsFF1DPeriodicQ (diagOpQ adj) 19 :=
          hasWalkAt_imp_ff (by omega) (hasWalkAt_add (hasWalkAt_mul h6u 2 (by omega)) h7u')
        intro L hL
        by_cases hL12 : L ≤ 12
        · exact hle12 L hL hL12
        · by_cases hL19 : L ≤ 19
          · interval_cases L
            · exact h13
            · exact heven_all 14 (by omega) (by decide)
            · exact hmul3_all 15 (by omega) (by decide)
            · exact heven_all 16 (by omega) (by decide)
            · exact hasWalkAt_imp_ff (by omega) (hasWalkAt_add h5u (hasWalkAt_mul h6u 2 (by omega)))
            · exact heven_all 18 (by omega) (by decide)
            · exact h19
          · obtain ⟨x, y, hxy, hEq⟩ := coin_5_6 L (by omega)
            have hw := hasWalkAt_linComb h5u h6u x y hxy; rw [hEq] at hw; exact hasWalkAt_imp_ff hL hw

/-! ### Part 7: Bridged-Cycle Witnesses for `d = 10, 11, 12` (`= 11`) and `d = 13` (`≥ 13`) -/

/-- General materialized boolean reachability step for arbitrary `d` (pure-kernel `decide`). -/
private def stepVecGen {d : ℕ} (adj : Fin d → Fin d → Bool) (v : List Bool) : List Bool :=
  List.ofFn fun y : Fin d => (List.finRange d).any fun x => v.getD x.val false && adj x y

private def iterStepGen {d : ℕ} (adj : Fin d → Fin d → Bool) : ℕ → List Bool → List Bool
  | 0, v => v
  | n + 1, v => iterStepGen adj n (stepVecGen adj v)

private lemma stepVecGen_getD_true {d : ℕ} {adj : Fin d → Fin d → Bool} {v : List Bool} {x y : Fin d}
    (hx : v.getD x.val false = true) (hxy : adj x y = true) :
    (stepVecGen adj v).getD y.val false = true := by
  simp only [stepVecGen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact y.isLt)]
  simp only [Option.getD_some, List.getElem_ofFn, Fin.eta, List.any_eq_true]
  exact ⟨x, List.mem_finRange x, by rw [hx, hxy]; rfl⟩

private lemma iterStepGen_walk_true {d : ℕ} (adj : Fin d → Fin d → Bool) :
    ∀ (n : ℕ) (v : List Bool) (p : Fin (n + 1) → Fin d),
      v.getD (p 0).val false = true →
      (∀ i : Fin n, adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true) →
      (iterStepGen adj n v).getD (p ⟨n, by omega⟩).val false = true
  | 0, v, p, h0, _ => h0
  | n + 1, v, p, h0, hp => by
    simp only [iterStepGen]
    let p' : Fin (n + 1) → Fin d := fun i => p ⟨i.val + 1, by omega⟩
    have h1 : (stepVecGen adj v).getD (p' 0).val false = true :=
      stepVecGen_getD_true h0 (hp ⟨0, by omega⟩)
    have hp' : ∀ i : Fin n, adj (p' ⟨i.val, by omega⟩) (p' ⟨i.val + 1, by omega⟩) = true :=
      fun i => hp ⟨i.val + 1, by omega⟩
    exact iterStepGen_walk_true adj n (stepVecGen adj v) p' h1 hp'

private lemma not_ff_of_iterStepGen_false {d L : ℕ} (adj : Fin d → Fin d → Bool) (hL : 2 ≤ L)
    (hfalse : ∀ x : Fin d, (iterStepGen adj L (List.ofFn fun y : Fin d => decide (y = x))).getD x.val false = false) :
    ¬ IsFF1DPeriodicQ (diagOpQ adj) L := by
  rw [isFF1DPeriodicQ_diag_iff adj hL]
  rintro ⟨w, hw⟩
  let init (x : Fin d) : List Bool := List.ofFn fun y : Fin d => decide (y = x)
  have hinit : ∀ x : Fin d, (init x).getD x.val false = true := by
    intro x
    simp only [init]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact x.isLt)]
    simp
  let p : Fin (L + 1) → Fin d := fun i => if hi : i.val < L then w ⟨i.val, hi⟩ else w ⟨0, by omega⟩
  have hp0 : p 0 = w ⟨0, by omega⟩ := by simp [p, (by omega : 0 < L)]
  have hpL : p ⟨L, by omega⟩ = w ⟨0, by omega⟩ := by simp [p]
  have hpadj : ∀ i : Fin L, adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true := by
    intro i
    have hiL : i.val < L := i.isLt
    simp only [p, hiL, ↓reduceDIte]
    by_cases hlt : i.val + 1 < L
    · simp only [hlt, ↓reduceDIte]
      have h := hw i
      have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using h
    · simp only [hlt, ↓reduceDIte]
      have h := hw i
      have heq : i.val + 1 = L := by omega
      have hmod : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
      simpa [hmod] using h
  have htrue : (iterStepGen adj L (init (w ⟨0, by omega⟩))).getD (w ⟨0, by omega⟩).val false = true := by
    have h := iterStepGen_walk_true adj L (init (w ⟨0, by omega⟩)) p (by rw [hp0]; exact hinit _) hpadj
    rw [hpL] at h; exact h
  rw [hfalse (w ⟨0, by omega⟩)] at htrue
  exact Bool.noConfusion htrue

/-- Explicit 10-state **bridged-cycle digraph** `C_2 ⊔ (C_3 ↔ C_5 via C_7)`:
    - `C_2`: `0 ↔ 1`
    - `C_3`: `2 → 3 → 4 → 2`
    - `C_5`: `5 → 6 → 7 → 8 → 9 → 5`
    - Bridges `4 → 5` and `8 → 2` forming the 7-cycle `2 → 3 → 4 → 5 → 6 → 7 → 8 → 2`. -/
private def adjD10 : Fin 10 → Fin 10 → Bool := fun a b =>
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
    (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
    (a = 4 ∧ b = 5) ∨ (a = 8 ∧ b = 2))

private lemma adjD10_no_walk_11 :
    ∀ x : Fin 10, (iterStepGen adjD10 11 (List.ofFn fun y : Fin 10 => decide (y = x))).getD x.val false = false := by
  decide

/-- **Diagonal 1D Periodic Third Jump at `d = 10` (`≥ 11`)**:
    Our 10-state bridged-cycle digraph `adjD10` admits closed walks of EVERY length `2 ≤ L ≤ 10`
    and NO closed walk of length `L = 11`! -/
theorem diag_1d_periodic_cutoff_d10_lower_11 :
    ∃ adj : Fin 10 → Fin 10 → Bool,
      (∀ L : ℕ, 2 ≤ L → L ≤ 10 → IsFF1DPeriodicQ (diagOpQ adj) L) ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 11 := by
  have h2 : IsFF1DPeriodicQ (diagOpQ adjD10) 2 :=
    (isFF1DPeriodicQ_diag_iff adjD10 (by omega)).mpr ⟨![0, 1], fun i => by fin_cases i <;> decide⟩
  have h3 : IsFF1DPeriodicQ (diagOpQ adjD10) 3 :=
    (isFF1DPeriodicQ_diag_iff adjD10 (by omega)).mpr ⟨![2, 3, 4], fun i => by fin_cases i <;> decide⟩
  have h5 : IsFF1DPeriodicQ (diagOpQ adjD10) 5 :=
    (isFF1DPeriodicQ_diag_iff adjD10 (by omega)).mpr ⟨![5, 6, 7, 8, 9], fun i => by fin_cases i <;> decide⟩
  have h7 : IsFF1DPeriodicQ (diagOpQ adjD10) 7 :=
    (isFF1DPeriodicQ_diag_iff adjD10 (by omega)).mpr ⟨![2, 3, 4, 5, 6, 7, 8], fun i => by fin_cases i <;> decide⟩
  refine ⟨adjD10, fun L hL2 hL10 => ?_, not_ff_of_iterStepGen_false adjD10 (by omega) adjD10_no_walk_11⟩
  interval_cases L
  · exact h2
  · exact h3
  · exact diag_1d_periodic_dvd_mono adjD10 (by omega) (by omega) ⟨2, rfl⟩ h2
  · exact h5
  · exact diag_1d_periodic_dvd_mono adjD10 (by omega) (by omega) ⟨3, rfl⟩ h2
  · exact h7
  · exact diag_1d_periodic_dvd_mono adjD10 (by omega) (by omega) ⟨4, rfl⟩ h2
  · exact diag_1d_periodic_dvd_mono adjD10 (by omega) (by omega) ⟨3, rfl⟩ h3
  · exact diag_1d_periodic_dvd_mono adjD10 (by omega) (by omega) ⟨5, rfl⟩ h2

/-- **Exact Diagonal 1D Periodic Cutoff `= 11` for `d = 10, 11, 12`**:
    Combines `diag_1d_periodic_cutoff_d_le_12_upper` with the padded `adjD10` bridged-cycle witness! -/
theorem diag_1d_periodic_cutoff_d10_11_12_exact {d : ℕ} (hd10 : 10 ≤ d) (hd12 : d ≤ 12) :
    (∀ adj : Fin d → Fin d → Bool,
      IsFF1DPeriodicQ (diagOpQ adj) 2 → IsFF1DPeriodicQ (diagOpQ adj) 3 →
      IsFF1DPeriodicQ (diagOpQ adj) 5 → IsFF1DPeriodicQ (diagOpQ adj) 7 →
      IsFF1DPeriodicQ (diagOpQ adj) 11 →
      ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ (diagOpQ adj) L) ∧
    (∃ adj : Fin d → Fin d → Bool,
      (∀ L : ℕ, 2 ≤ L → L ≤ 10 → IsFF1DPeriodicQ (diagOpQ adj) L) ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 11) := by
  refine ⟨diag_1d_periodic_cutoff_d_le_12_upper hd12, ?_⟩
  rcases diag_1d_periodic_cutoff_d10_lower_11 with ⟨adj, hle10, h11⟩
  refine ⟨padAdj hd10 adj, fun L hL2 hL10 => (isFF1DPeriodicQ_padAdj_iff hd10 adj hL2).mpr (hle10 L hL2 hL10),
    fun h => h11 ((isFF1DPeriodicQ_padAdj_iff hd10 adj (by omega)).mp h)⟩

/-- Explicit 13-state **bridged-cycle digraph** `C_2 ⊔ (C_3 ↔ (C_5 ∪ C_7) via C_{11})`:
    - `C_2`: `0 ↔ 1`
    - `C_3`: `2 → 3 → 4 → 2`
    - Chorded 7-cycle (`C_5 ∪ C_7`): `5 → 6 → 7 → 8 → 9 → 10 → 11 → 5` with chord `9 → 5`
    - Bridges `4 → 12 → 5` and `11 → 2` forming the 11-cycle `2→3→4→12→5→6→7→8→9→10→11→2`. -/
private def adjD13 : Fin 13 → Fin 13 → Bool := fun a b =>
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
    (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 9) ∨
    (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 5) ∨ (a = 9 ∧ b = 5) ∨
    (a = 4 ∧ b = 12) ∨ (a = 12 ∧ b = 5) ∨ (a = 11 ∧ b = 2))

private lemma adjD13_no_walk_13 :
    ∀ x : Fin 13, (iterStepGen adjD13 13 (List.ofFn fun y : Fin 13 => decide (y = x))).getD x.val false = false := by
  decide

/-- **Diagonal 1D Periodic Fourth Jump at `d = 13` (`≥ 13`)**:
    Our 13-state bridged-cycle digraph `adjD13` admits closed walks of EVERY length `2 ≤ L ≤ 12`
    and NO closed walk of length `L = 13`! -/
theorem diag_1d_periodic_cutoff_d13_lower_13 :
    ∃ adj : Fin 13 → Fin 13 → Bool,
      (∀ L : ℕ, 2 ≤ L → L ≤ 12 → IsFF1DPeriodicQ (diagOpQ adj) L) ∧
      ¬ IsFF1DPeriodicQ (diagOpQ adj) 13 := by
  have h2 : IsFF1DPeriodicQ (diagOpQ adjD13) 2 :=
    (isFF1DPeriodicQ_diag_iff adjD13 (by omega)).mpr ⟨![0, 1], fun i => by fin_cases i <;> decide⟩
  have h3 : IsFF1DPeriodicQ (diagOpQ adjD13) 3 :=
    (isFF1DPeriodicQ_diag_iff adjD13 (by omega)).mpr ⟨![2, 3, 4], fun i => by fin_cases i <;> decide⟩
  have h5 : IsFF1DPeriodicQ (diagOpQ adjD13) 5 :=
    (isFF1DPeriodicQ_diag_iff adjD13 (by omega)).mpr ⟨![5, 6, 7, 8, 9], fun i => by fin_cases i <;> decide⟩
  have h7 : IsFF1DPeriodicQ (diagOpQ adjD13) 7 :=
    (isFF1DPeriodicQ_diag_iff adjD13 (by omega)).mpr ⟨![5, 6, 7, 8, 9, 10, 11], fun i => by fin_cases i <;> decide⟩
  have h11 : IsFF1DPeriodicQ (diagOpQ adjD13) 11 :=
    (isFF1DPeriodicQ_diag_iff adjD13 (by omega)).mpr ⟨![2, 3, 4, 12, 5, 6, 7, 8, 9, 10, 11], fun i => by fin_cases i <;> decide⟩
  refine ⟨adjD13, fun L hL2 hL12 => ?_, not_ff_of_iterStepGen_false adjD13 (by omega) adjD13_no_walk_13⟩
  interval_cases L
  · exact h2
  · exact h3
  · exact diag_1d_periodic_dvd_mono adjD13 (by omega) (by omega) ⟨2, rfl⟩ h2
  · exact h5
  · exact diag_1d_periodic_dvd_mono adjD13 (by omega) (by omega) ⟨3, rfl⟩ h2
  · exact h7
  · exact diag_1d_periodic_dvd_mono adjD13 (by omega) (by omega) ⟨4, rfl⟩ h2
  · exact diag_1d_periodic_dvd_mono adjD13 (by omega) (by omega) ⟨3, rfl⟩ h3
  · exact diag_1d_periodic_dvd_mono adjD13 (by omega) (by omega) ⟨5, rfl⟩ h2
  · exact h11
  · exact diag_1d_periodic_dvd_mono adjD13 (by omega) (by omega) ⟨6, rfl⟩ h2

end PU2
