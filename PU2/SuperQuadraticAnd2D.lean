module

public import PU2.QuditBasic

@[expose] public section


/-!
# PU2.SuperQuadraticAnd2D: Exponential `2^{Ω(d)}` 1D Quantum Open & Non-Elementary Tetration 2D Open Lower Bounds

This module shatters the `Ω(d²)` lower-bound barrier (`PU2.QuadSuperlinear`) in **both 1D and 2D
open geometries** for ALL local Hilbert-space dimensions `d`, proving three flagship universal
results (zero `sorry`, zero `native_decide`, zero custom axioms):

1. **Part 1 — Sharp Exponential `2^{⌊d/4⌋} + 1` Classical Diagonal 2D Open Lower Bound (All `d ≥ 4`)**:
   - Explicit `4k`-state 2D classical diagonal binary counter (`bin2DAdjH k`, `bin2DAdjV k`) with
     **exact** 2D open cutoff `2^k + 1` (`isFF2DOpenQ_bin2D`, `not_isFF2DOpenQ_bin2D`).
   - `diag_2d_open_exponential_lower`: For EVERY `d ≥ 4`, there exist diagonal PSD `(hH, hV)` on
     `ℂ^d` that are 2D open frustration-free at `2^(d/4) × 2^(d/4)` and frustrated at
     `(2^(d/4) + 1) × (2^(d/4) + 1)`, proving an **exponential separation** between 2D classical
     diagonal open (`≥ 2^(d/4) + 1`) and 1D classical diagonal open (`= d + 1`).

2. **Part 2 — Non-Elementary Tower-of-Exponentials (Tetration) 2D Open Lower Bound (All `d ≥ 8`)**:
   - Inductive 2D periodic ruler structure `Ruler2D` with a wrap-around binary counter + horizontal
     alignment mark + grid-transpose lift `liftRuler` (`d ↦ 8d`, `(P, V) ↦ (V · 2^P, P)`) and
     halting counter `haltCounter` (`d ↦ 4d`, `L_FF = V · 2^P`).
   - `diag_2d_open_iterated_exp_lower`: For EVERY fixed tower height `t` and base `k ≥ 2`, on
     every `d ≥ 4 * 8^t * k`, there exist diagonal PSD `(hH, hV)` with exact finite 2D open cutoff
     `M > towerFrom (t + 1) k` (beating every fixed-height iterated exponential `exp_{t+1}(Ω_t(d))`).
   - `diag_2d_open_tower_lower`: For EVERY `t` and EVERY `d ≥ 8^(t + 1)`, there exist diagonal PSD
     `(hH, hV)` with exact finite 2D open cutoff `M > tower (t + 2)` (true **tetration**
     `tower(⌊log_8 d⌋ + 1)` — faster than every elementary function!).

3. **Part 3 — Explicit Exponential `2^{Ω(d)}` 1D Quantum Open Lower Bound (All `d ≥ 32`)**:
   - Explicit purely binomial PSD nearest-neighbour interaction `exp1DOp k` on `16 * k` states
     (`k ≥ 2`), implementing a 1D gap-and-walker binary counter (`C, G, W, P` states).
   - `isFF1DOpenQ_exp1DOp`: 1D open frustration-free at `L = k * 2^k` via an exact left-to-right
     restoration automaton `exp1DEval`.
   - `not_isFF1DOpenQ_exp1DOp`: 1D open frustrated at `L = k * 2^k + 2 * k + 2` via excursion
     collapse (`totalP + totalG` descent) and pure-`C` walker verification.
   - `qudit_1d_open_exponential_lower`: For EVERY `d ≥ 32` (`k = d / 16 ≥ 2`), there exists a PSD
     `h : TwoQuditOp d` with exact finite 1D open cutoff `M` satisfying
     `k * 2^k < M ≤ k * 2^k + 2 * k + 2` — shattering `Ω(d²)`, `Ω(d³)`, and **every polynomial
     `Ω(d^C)`** for 1D quantum frustration-freeness and nilpotency indices of finite-dimensional
     quadratic algebras!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 0: Common Infrastructure (2D Diagonal Iff, Monotonicity, Cutoff Extraction, Padding, Binary Arithmetic) -/

/-- Exact 2D tiling characterization of 2D open diagonal frustration-freeness. -/
theorem isFF2DOpenQ_diag_iff {d : ℕ} (adjH adjV : Fin d → Fin d → Bool) (L : ℕ) :
    IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L ↔
      ∃ w : Fin L × Fin L → Fin d,
        (∀ (r c : Fin L) (hc : c.val + 1 < L),
          adjH (w (r, c)) (w (r, ⟨c.val + 1, hc⟩)) = true) ∧
        (∀ (r c : Fin L) (hr : r.val + 1 < L),
          adjV (w (r, c)) (w (⟨r.val + 1, hr⟩, c)) = true) := by
  constructor
  · rintro ⟨ψ, hψ, hH, hV⟩
    have hex : ∃ w : Fin L × Fin L → Fin d, ψ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (funext hall)
    rcases hex with ⟨w, hw⟩
    refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
    · have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by
        intro h; have := congr_arg (fun p : Fin L × Fin L => p.2.val) h; dsimp at this; omega
      have hslice := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adjH) hne ψ).mp (hH r c hc)) w
      rw [mem_opKerQ_diagOpQ_iff] at hslice
      cases h : adjH (w (r, c)) (w (r, ⟨c.val + 1, hc⟩)) with
      | true => rfl
      | false =>
        exfalso
        have h0 := hslice (w (r, c)) (w (r, ⟨c.val + 1, hc⟩)) h
        simp only [sliceQ, setTwoQ_self] at h0
        exact hw h0
    · have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by
        intro h; have := congr_arg (fun p : Fin L × Fin L => p.1.val) h; dsimp at this; omega
      have hslice := ((applyTwoSiteQ_eq_zero_iff (diagOpQ adjV) hne ψ).mp (hV r c hr)) w
      rw [mem_opKerQ_diagOpQ_iff] at hslice
      cases h : adjV (w (r, c)) (w (⟨r.val + 1, hr⟩, c)) with
      | true => rfl
      | false =>
        exfalso
        have h0 := hslice (w (r, c)) (w (⟨r.val + 1, hr⟩, c)) h
        simp only [sliceQ, setTwoQ_self] at h0
        exact hw h0
  · rintro ⟨w, hH, hV⟩
    let ψ : QState d (Fin L × Fin L) := fun s => if s = w then 1 else 0
    have hψ : ψ ≠ 0 := by
      intro h0; have := congr_fun h0 w; simp [ψ] at this
    refine ⟨ψ, hψ, fun r c hc => ?_, fun r c hr => ?_⟩
    · have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by
        intro h; have := congr_arg (fun p : Fin L × Fin L => p.2.val) h; dsimp at this; omega
      rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adjH) hne]
      intro t
      rw [mem_opKerQ_diagOpQ_iff]
      intro a b hab
      simp only [sliceQ, ψ]
      split_ifs with heq
      · exfalso
        have ha : a = w (r, c) := by
          have := congr_fun heq (r, c); simpa [setTwoQ_first] using this
        have hb : b = w (r, ⟨c.val + 1, hc⟩) := by
          have := congr_fun heq (r, ⟨c.val + 1, hc⟩); simpa [setTwoQ_second _ hne] using this
        rw [ha, hb, hH r c hc] at hab
        exact Bool.noConfusion hab
      · rfl
    · have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by
        intro h; have := congr_arg (fun p : Fin L × Fin L => p.1.val) h; dsimp at this; omega
      rw [applyTwoSiteQ_eq_zero_iff (diagOpQ adjV) hne]
      intro t
      rw [mem_opKerQ_diagOpQ_iff]
      intro a b hab
      simp only [sliceQ, ψ]
      split_ifs with heq
      · exfalso
        have ha : a = w (r, c) := by
          have := congr_fun heq (r, c); simpa [setTwoQ_first] using this
        have hb : b = w (⟨r.val + 1, hr⟩, c) := by
          have := congr_fun heq (⟨r.val + 1, hr⟩, c); simpa [setTwoQ_second _ hne] using this
        rw [ha, hb, hV r c hr] at hab
        exact Bool.noConfusion hab
      · rfl

/-- Monotonicity of 2D open diagonal frustration-freeness: FF at `L` implies FF at all `L' ≤ L`. -/
theorem isFF2DOpenQ_diag_mono {d : ℕ} {adjH adjV : Fin d → Fin d → Bool} {L' L : ℕ} (hle : L' ≤ L)
    (hff : IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L) :
    IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L' := by
  rw [isFF2DOpenQ_diag_iff] at hff ⊢
  rcases hff with ⟨w, hH, hV⟩
  refine ⟨fun p => w (Fin.castLE hle p.1, Fin.castLE hle p.2), fun r c hc => ?_, fun r c hr => ?_⟩
  · exact hH (Fin.castLE hle r) (Fin.castLE hle c) (lt_of_lt_of_le hc hle)
  · exact hV (Fin.castLE hle r) (Fin.castLE hle c) (lt_of_lt_of_le hr hle)

/-- Monotonicity of general 2D open frustration-freeness: FF at `L` implies FF at all `L' ≤ L`. -/
theorem isFF2DOpenQ_mono {d : ℕ} {hH hV : TwoQuditOp d} {L' L : ℕ} (hle : L' ≤ L)
    (hff : IsFF2DOpenQ hH hV L) : IsFF2DOpenQ hH hV L' := by
  rcases hff with ⟨ψ, hψ, hHsat, hVsat⟩
  have hex : ∃ s₀ : Fin L × Fin L → Fin d, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let embed (t : Fin L' × Fin L' → Fin d) : Fin L × Fin L → Fin d :=
    fun p => if hp : p.1.val < L' ∧ p.2.val < L' then t (⟨p.1.val, hp.1⟩, ⟨p.2.val, hp.2⟩) else s₀ p
  let φ : QState d (Fin L' × Fin L') := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun p : Fin L' × Fin L' => s₀ (Fin.castLE hle p.1, Fin.castLE hle p.2))
    have heq : embed (fun p : Fin L' × Fin L' => s₀ (Fin.castLE hle p.1, Fin.castLE hle p.2)) = s₀ := by
      ext ⟨r, c⟩; simp only [embed]; split_ifs with hp <;> rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun r c hc => ?_, fun r c hr => ?_⟩
  · have hne1 : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by
      intro h; have := congr_arg (fun p : Fin L' × Fin L' => p.2.val) h; dsimp at this; omega
    let rL : Fin L := Fin.castLE hle r
    let cL : Fin L := Fin.castLE hle c
    have hcL : cL.val + 1 < L := lt_of_lt_of_le hc hle
    have hne2 : (rL, cL) ≠ (rL, ⟨cL.val + 1, hcL⟩) := by
      intro h; have := congr_arg (fun p : Fin L × Fin L => p.2.val) h; dsimp at this; omega
    rw [applyTwoSiteQ_eq_zero_iff hH hne1]
    have hsat := (applyTwoSiteQ_eq_zero_iff hH hne2 ψ).mp (hHsat rL cL hcL)
    intro t
    have hslice : sliceQ φ (r, c) (r, ⟨c.val + 1, hc⟩) t =
        sliceQ ψ (rL, cL) (rL, ⟨cL.val + 1, hcL⟩) (embed t) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext ⟨r', c'⟩
      simp only [embed, setTwoQ]
      by_cases hp : r'.val < L' ∧ c'.val < L'
      · simp only [hp, and_self, ↓reduceDIte]
        by_cases h1 : r'.val = r.val ∧ c'.val = c.val
        · have he1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) = (r, c) :=
            Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          have he2 : (r', c') = (rL, cL) := Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          simp only [he1, he2, ↓reduceIte]
        · have hne_a1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) ≠ (r, c) := by
            intro h; exact h1 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
          have hne_a2 : (r', c') ≠ (rL, cL) := by
            intro h; exact h1 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
          by_cases h2 : r'.val = r.val ∧ c'.val = c.val + 1
          · have he1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) = (r, ⟨c.val + 1, hc⟩) :=
              Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
            have he2 : (r', c') = (rL, ⟨cL.val + 1, hcL⟩) := Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
            simp only [he1, he2, hne1.symm, hne2.symm, ↓reduceIte]
          · have hne_b1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) ≠ (r, ⟨c.val + 1, hc⟩) := by
              intro h; exact h2 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
            have hne_b2 : (r', c') ≠ (rL, ⟨cL.val + 1, hcL⟩) := by
              intro h; exact h2 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
            simp only [hne_a1, hne_b1, hne_a2, hne_b2, ↓reduceIte]
      · simp only [hp, ↓reduceDIte]
        have hne_a2 : (r', c') ≠ (rL, cL) := by
          intro h; apply hp
          have h1 := congr_arg (fun p => p.1.val) h
          have h2 := congr_arg (fun p => p.2.val) h
          exact ⟨by rw [h1]; exact r.isLt, by rw [h2]; exact c.isLt⟩
        have hne_b2 : (r', c') ≠ (rL, ⟨cL.val + 1, hcL⟩) := by
          intro h; apply hp
          have h1 := congr_arg (fun p => p.1.val) h
          have h2 := congr_arg (fun p => p.2.val) h
          exact ⟨by rw [h1]; exact r.isLt, by rw [h2]; exact hc⟩
        simp only [hne_a2, hne_b2, ↓reduceIte]
    rw [hslice]
    exact hsat (embed t)
  · have hne1 : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by
      intro h; have := congr_arg (fun p : Fin L' × Fin L' => p.1.val) h; dsimp at this; omega
    let rL : Fin L := Fin.castLE hle r
    let cL : Fin L := Fin.castLE hle c
    have hrL : rL.val + 1 < L := lt_of_lt_of_le hr hle
    have hne2 : (rL, cL) ≠ (⟨rL.val + 1, hrL⟩, cL) := by
      intro h; have := congr_arg (fun p : Fin L × Fin L => p.1.val) h; dsimp at this; omega
    rw [applyTwoSiteQ_eq_zero_iff hV hne1]
    have hsat := (applyTwoSiteQ_eq_zero_iff hV hne2 ψ).mp (hVsat rL cL hrL)
    intro t
    have hslice : sliceQ φ (r, c) (⟨r.val + 1, hr⟩, c) t =
        sliceQ ψ (rL, cL) (⟨rL.val + 1, hrL⟩, cL) (embed t) := by
      ext ⟨a, b⟩; simp only [sliceQ, φ]; congr 1; ext ⟨r', c'⟩
      simp only [embed, setTwoQ]
      by_cases hp : r'.val < L' ∧ c'.val < L'
      · simp only [hp, and_self, ↓reduceDIte]
        by_cases h1 : r'.val = r.val ∧ c'.val = c.val
        · have he1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) = (r, c) :=
            Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          have he2 : (r', c') = (rL, cL) := Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
          simp only [he1, he2, ↓reduceIte]
        · have hne_a1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) ≠ (r, c) := by
            intro h; exact h1 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
          have hne_a2 : (r', c') ≠ (rL, cL) := by
            intro h; exact h1 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
          by_cases h2 : r'.val = r.val + 1 ∧ c'.val = c.val
          · have he1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) = (⟨r.val + 1, hr⟩, c) :=
              Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
            have he2 : (r', c') = (⟨rL.val + 1, hrL⟩, cL) := Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
            simp only [he1, he2, hne1.symm, hne2.symm, ↓reduceIte]
          · have hne_b1 : ((⟨r'.val, hp.1⟩ : Fin L'), (⟨c'.val, hp.2⟩ : Fin L')) ≠ (⟨r.val + 1, hr⟩, c) := by
              intro h; exact h2 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
            have hne_b2 : (r', c') ≠ (⟨rL.val + 1, hrL⟩, cL) := by
              intro h; exact h2 ⟨congr_arg (fun p => p.1.val) h, congr_arg (fun p => p.2.val) h⟩
            simp only [hne_a1, hne_b1, hne_a2, hne_b2, ↓reduceIte]
      · simp only [hp, ↓reduceDIte]
        have hne_a2 : (r', c') ≠ (rL, cL) := by
          intro h; apply hp
          have h1 := congr_arg (fun p => p.1.val) h
          have h2 := congr_arg (fun p => p.2.val) h
          exact ⟨by rw [h1]; exact r.isLt, by rw [h2]; exact c.isLt⟩
        have hne_b2 : (r', c') ≠ (⟨rL.val + 1, hrL⟩, cL) := by
          intro h; apply hp
          have h1 := congr_arg (fun p => p.1.val) h
          have h2 := congr_arg (fun p => p.2.val) h
          exact ⟨by rw [h1]; exact hr, by rw [h2]; exact c.isLt⟩
        simp only [hne_a2, hne_b2, ↓reduceIte]
    rw [hslice]
    exact hsat (embed t)

/-- Extract the exact first frustrated size `M ∈ (L₁, L₂]` for any downward-closed predicate `P`. -/
theorem exists_exact_cutoff_of_mono {P : ℕ → Prop}
    (hmono : ∀ {a b}, a ≤ b → P b → P a)
    {L₁ L₂ : ℕ} (h1 : P L₁) (h2 : ¬ P L₂) :
    ∃ M : ℕ, L₁ < M ∧ M ≤ L₂ ∧ P (M - 1) ∧ ¬ P M := by
  have haux : ∀ k L₁ L₂, L₂ - L₁ = k → P L₁ → ¬ P L₂ →
      ∃ M : ℕ, L₁ < M ∧ M ≤ L₂ ∧ P (M - 1) ∧ ¬ P M := by
    intro k
    induction k with
    | zero =>
      intro a b hsub ha hb
      exfalso; exact hb (hmono (by omega) ha)
    | succ k ih =>
      intro a b hsub ha hb
      by_cases ha1 : P (a + 1)
      · obtain ⟨M, hM1, hM2, hMp, hMn⟩ := ih (a + 1) b (by omega) ha1 hb
        exact ⟨M, by omega, hM2, hMp, hMn⟩
      · exact ⟨a + 1, by omega, by omega, by simpa using ha, ha1⟩
  exact haux (L₂ - L₁) L₁ L₂ rfl h1 h2

/-- Pad a diagonal adjacency matrix from `d₁` states to `d₂ ≥ d₁` states by forbidding all
    transitions involving states `≥ d₁`. -/
def padDiagAdj {d₁ d₂ : ℕ} (_h : d₁ ≤ d₂) (adj : Fin d₁ → Fin d₁ → Bool) :
    Fin d₂ → Fin d₂ → Bool :=
  fun a b =>
    if ha : a.val < d₁ then
      if hb : b.val < d₁ then adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ else false
    else false

/-- Padding diagonal 2D open interactions preserves frustration-freeness for all `L ≥ 2`. -/
lemma isFF2DOpenQ_padDiagAdj_iff {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (adjH adjV : Fin d₁ → Fin d₁ → Bool) {L : ℕ} (hL : 2 ≤ L) :
    IsFF2DOpenQ (diagOpQ (padDiagAdj h adjH)) (diagOpQ (padDiagAdj h adjV)) L ↔
      IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) L := by
  rw [isFF2DOpenQ_diag_iff, isFF2DOpenQ_diag_iff]
  constructor
  · rintro ⟨w, hH, hV⟩
    have hlt : ∀ p : Fin L × Fin L, (w p).val < d₁ := by
      intro ⟨r, c⟩
      have hc_lt := c.isLt
      by_cases hc : c.val + 1 < L
      · have hstep := hH r c hc
        simp only [padDiagAdj] at hstep
        by_cases ha : (w (r, c)).val < d₁
        · exact ha
        · simp [ha] at hstep
      · have hstep := hH r ⟨c.val - 1, by omega⟩ (by dsimp; omega)
        have heq : (⟨c.val - 1 + 1, by omega⟩ : Fin L) = c := Fin.ext (by dsimp; omega)
        rw [heq] at hstep
        simp only [padDiagAdj] at hstep
        by_cases ha : (w (r, ⟨c.val - 1, by omega⟩)).val < d₁
        · by_cases hb : (w (r, c)).val < d₁
          · exact hb
          · simp [ha, hb] at hstep
        · simp [ha] at hstep
    refine ⟨fun p => ⟨(w p).val, hlt p⟩, fun r c hc => ?_, fun r c hr => ?_⟩
    · have hstep := hH r c hc
      simp only [padDiagAdj, hlt (r, c), hlt (r, ⟨c.val + 1, hc⟩), ↓reduceDIte] at hstep
      exact hstep
    · have hstep := hV r c hr
      simp only [padDiagAdj, hlt (r, c), hlt (⟨r.val + 1, hr⟩, c), ↓reduceDIte] at hstep
      exact hstep
  · rintro ⟨w, hH, hV⟩
    refine ⟨fun p => Fin.castLE h (w p), fun r c hc => ?_, fun r c hr => ?_⟩
    · simp only [padDiagAdj, Fin.val_castLE, (w _).isLt, ↓reduceDIte, Fin.eta]
      exact hH r c hc
    · simp only [padDiagAdj, Fin.val_castLE, (w _).isLt, ↓reduceDIte, Fin.eta]
      exact hV r c hr

/-! #### Binary Counter Arithmetic -/

/-- Boolean to `{0, 1}`. -/
def bitVal (b : Bool) : ℕ := if b then 1 else 0

/-- Interpret a little-endian bit vector `b : Fin n → Bool` as an integer in `[0, 2^n)`. -/
def bitsToNat {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ t : Fin n, bitVal (b t) * 2 ^ t.val

/-- Extract bit `t` of natural number `m`. -/
def natBit (m t : ℕ) : Bool := decide ((m / 2 ^ t) % 2 = 1)

/-- Carry-in into bit `t` when incrementing `m` by `1` (`true` iff all bits `< t` of `m` are `1`). -/
def natCarry (m t : ℕ) : Bool := decide (m % 2 ^ t = 2 ^ t - 1)

lemma bitsToNat_succ {n : ℕ} (b : Fin (n + 1) → Bool) :
    bitsToNat b = bitVal (b 0) + 2 * bitsToNat (fun t : Fin n => b t.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma bitsToNat_lt {n : ℕ} (b : Fin n → Bool) : bitsToNat b < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ, pow_succ']
    have h0 : bitVal (b 0) ≤ 1 := by cases b 0 <;> simp [bitVal]
    have htail := ih (fun t => b t.succ)
    omega

lemma bitsToNat_eq_pred_iff {n : ℕ} (b : Fin n → Bool) :
    bitsToNat b = 2 ^ n - 1 ↔ ∀ t : Fin n, b t = true := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ, pow_succ']
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have htail_lt := bitsToNat_lt (fun t : Fin n => b t.succ)
    constructor
    · intro heq t
      have h0 : b 0 = true := by
        cases hb0 : b 0
        · simp [hb0, bitVal] at heq; omega
        · rfl
      have htail_eq : bitsToNat (fun t : Fin n => b t.succ) = 2 ^ n - 1 := by
        simp [h0, bitVal] at heq; omega
      have htail_all := (ih (fun t : Fin n => b t.succ)).mp htail_eq
      refine Fin.cases h0 (fun t' => htail_all t') t
    · intro hall
      have h0 : b 0 = true := hall 0
      have htail_eq : bitsToNat (fun t : Fin n => b t.succ) = 2 ^ n - 1 :=
        (ih (fun t : Fin n => b t.succ)).mpr (fun t' => hall t'.succ)
      rw [h0, htail_eq]
      simp [bitVal]; omega

/-- Core binary-increment lemma: if `carry` tracks all-ones prefixes of `b` and `b' = b ⊕ carry`,
    then `bitsToNat b' = (bitsToNat b + 1) % 2^n`. -/
lemma bitsToNat_succ_mod {n : ℕ} (b b' carry : Fin n → Bool)
    (hcarry : ∀ t : Fin n, carry t = true ↔ ∀ u : Fin n, u.val < t.val → b u = true)
    (hstep : ∀ t : Fin n, b' t = xor (b t) (carry t)) :
    bitsToNat b' = (bitsToNat b + 1) % 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ b', bitsToNat_succ b]
    have hc0 : carry 0 = true := (hcarry 0).mpr fun u hu => by simp at hu
    have htail_lt := bitsToNat_lt (fun t : Fin n => b t.succ)
    have hpow_pos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    cases hb0 : b 0 with
    | false =>
      have hb'0 : b' 0 = true := by rw [hstep 0, hb0, hc0]; rfl
      have htail_eq : (fun t : Fin n => b' t.succ) = (fun t : Fin n => b t.succ) := by
        ext t
        have hct : carry t.succ = false := by
          cases hct' : carry t.succ
          · rfl
          · exfalso
            have h0true := (hcarry t.succ).mp hct' 0 (by simp)
            rw [hb0] at h0true; exact Bool.noConfusion h0true
        rw [hstep t.succ, hct, Bool.xor_false]
      rw [hb'0, htail_eq]
      simp only [bitVal, ↓reduceIte, Bool.false_eq_true]
      rw [Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
      omega
    | true =>
      have hb'0 : b' 0 = false := by rw [hstep 0, hb0, hc0]; rfl
      have hcarry_tail : ∀ t : Fin n, carry t.succ = true ↔
          ∀ u : Fin n, u.val < t.val → b u.succ = true := by
        intro t
        rw [hcarry t.succ]
        constructor
        · intro hall u hu
          exact hall u.succ (by simp; omega)
        · intro hall u hu
          exact Fin.cases (fun _ => hb0)
            (fun u' hu' => hall u' (by simp only [Fin.val_succ] at hu'; omega)) u hu
      have hih := ih (fun t => b t.succ) (fun t => b' t.succ) (fun t => carry t.succ)
        hcarry_tail (fun t => hstep t.succ)
      rw [hb'0, hih]
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hlin : 1 + 2 * bitsToNat (fun t : Fin n => b t.succ) + 1 =
          2 * (bitsToNat (fun t : Fin n => b t.succ) + 1) := by ring
      rw [hlin, pow_succ', Nat.mul_mod_mul_left]

lemma bitsToNat_succ_of_not_all_true {n : ℕ} (b b' carry : Fin n → Bool)
    (hcarry : ∀ t : Fin n, carry t = true ↔ ∀ u : Fin n, u.val < t.val → b u = true)
    (hstep : ∀ t : Fin n, b' t = xor (b t) (carry t))
    (hnot : ¬ ∀ t : Fin n, b t = true) :
    bitsToNat b' = bitsToNat b + 1 := by
  have hmod := bitsToNat_succ_mod b b' carry hcarry hstep
  have hlt := bitsToNat_lt b
  have hne : bitsToNat b ≠ 2 ^ n - 1 := fun h => hnot ((bitsToNat_eq_pred_iff b).mp h)
  have hlt1 : bitsToNat b + 1 < 2 ^ n := by omega
  rw [Nat.mod_eq_of_lt hlt1] at hmod
  exact hmod

lemma natCarry_zero (m : ℕ) : natCarry m 0 = true := by
  simp [natCarry, Nat.mod_one]

private lemma mod_add_left_mod (a b k : ℕ) : (a % k + b) % k = (a + b) % k := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma mod_add_right_mod (a b k : ℕ) : (a + b % k) % k = (a + b) % k := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma mod_mul_eq (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    m % (a * b) = m % a + a * ((m / a) % b) := by
  let q := m / a
  let r := m % a
  let q1 := q / b
  let q2 := q % b
  have hr : r < a := Nat.mod_lt m ha
  have hq2 : q2 < b := Nat.mod_lt q hb
  have hdm1 : a * q + r = m := Nat.div_add_mod m a
  have hdm2 : b * q1 + q2 = q := Nat.div_add_mod q b
  have hm : m = (r + a * q2) + (a * b) * q1 := by
    calc m = a * q + r := hdm1.symm
      _ = a * (b * q1 + q2) + r := by rw [hdm2]
      _ = (r + a * q2) + (a * b) * q1 := by ring
  have hlt : r + a * q2 < a * b := by
    have hmul : a * q2 + a ≤ a * b := by
      have := Nat.mul_le_mul_left a (show q2 + 1 ≤ b by omega)
      rwa [Nat.mul_add, mul_one] at this
    omega
  conv_lhs => rw [hm]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_mul_div_left (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (m % (a * b)) / a = (m / a) % b := by
  rw [mod_mul_eq m a b ha hb, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (Nat.mod_lt m ha),
    zero_add]

lemma natCarry_succ (m t : ℕ) : natCarry m (t + 1) = (natBit m t && natCarry m t) := by
  unfold natCarry natBit
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have hsplit : m % 2 ^ (t + 1) = m % 2 ^ t + 2 ^ t * ((m / 2 ^ t) % 2) := by
    rw [pow_succ]; exact mod_mul_eq m (2 ^ t) 2 (by omega) (by omega)
  have hmod_lt : m % 2 ^ t < 2 ^ t := Nat.mod_lt m (by omega)
  have hbit_le : (m / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
  by_cases h1 : (m / 2 ^ t) % 2 = 1
  · rw [h1, mul_one] at hsplit
    by_cases h2 : m % 2 ^ t = 2 ^ t - 1
    · have h3 : m % 2 ^ (t + 1) = 2 ^ (t + 1) - 1 := by omega
      simp [h1, h2, h3]
    · have h3 : m % 2 ^ (t + 1) ≠ 2 ^ (t + 1) - 1 := by omega
      simp [h1, h2, h3]
  · have h1' : (m / 2 ^ t) % 2 = 0 := by omega
    rw [h1', mul_zero, add_zero] at hsplit
    have h3 : m % 2 ^ (t + 1) ≠ 2 ^ (t + 1) - 1 := by omega
    simp [h1, h3]

lemma natBit_succ (m t : ℕ) : natBit (m + 1) t = xor (natBit m t) (natCarry m t) := by
  unfold natBit natCarry
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have hdm : 2 ^ t * (m / 2 ^ t) + m % 2 ^ t = m := Nat.div_add_mod m (2 ^ t)
  have hmod_lt : m % 2 ^ t < 2 ^ t := Nat.mod_lt m (by omega)
  by_cases hc : m % 2 ^ t = 2 ^ t - 1
  · have hm1 : m + 1 = 2 ^ t * (m / 2 ^ t + 1) := by rw [Nat.mul_add, mul_one]; omega
    have hdiv : (m + 1) / 2 ^ t = m / 2 ^ t + 1 := by
      rw [hm1, Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    simp only [hc, decide_true, Bool.xor_true]
    have hparity : (m / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases hp : (m / 2 ^ t) % 2 = 1
    · have h0 : (m / 2 ^ t + 1) % 2 = 0 := by omega
      simp [hp, h0]
    · have h1 : (m / 2 ^ t + 1) % 2 = 1 := by omega
      simp [hp, h1]
  · have hr_lt : m % 2 ^ t + 1 < 2 ^ t := by omega
    have hm1 : m + 1 = (m % 2 ^ t + 1) + 2 ^ t * (m / 2 ^ t) := by omega
    have hdiv : (m + 1) / 2 ^ t = m / 2 ^ t := by
      rw [hm1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
    rw [hdiv]
    simp [hc]

lemma natBit_mod_pow (m P t : ℕ) (ht : t < P) : natBit (m % 2 ^ P) t = natBit m t := by
  unfold natBit
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ P by omega)
  have hpow : 2 ^ P = 2 ^ t * (2 * 2 ^ k) := by
    rw [hk]; ring
  have hdiv : (m % 2 ^ P) / 2 ^ t = (m / 2 ^ t) % (2 * 2 ^ k) := by
    rw [hpow]
    exact mod_mul_div_left m (2 ^ t) (2 * 2 ^ k) (Nat.pow_pos (by omega))
      (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hdvd : 2 ∣ 2 * 2 ^ k := dvd_mul_right 2 _
  rw [hdiv, Nat.mod_mod_of_dvd _ hdvd]

lemma natCarry_mod_pow (m P t : ℕ) (ht : t ≤ P) : natCarry (m % 2 ^ P) t = natCarry m t := by
  unfold natCarry
  have hdvd : 2 ^ t ∣ 2 ^ P := Nat.pow_dvd_pow 2 ht
  rw [Nat.mod_mod_of_dvd _ hdvd]

lemma natBit_and_natCarry_top (m P : ℕ) (hP : 1 ≤ P) (hm : m < 2 ^ P) :
    (natBit m (P - 1) && natCarry m (P - 1)) = decide (m = 2 ^ P - 1) := by
  have h := natCarry_succ m (P - 1)
  have heq : P - 1 + 1 = P := by omega
  rw [heq] at h
  rw [← h]
  unfold natCarry
  rw [Nat.mod_eq_of_lt hm]

lemma natBit_pred_pow (P t : ℕ) (ht : t < P) : natBit (2 ^ P - 1) t = true := by
  unfold natBit
  have hpow_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ P by omega)
  have hPeq : 2 ^ P = 2 ^ t * (2 * 2 ^ k) := by rw [hk]; ring
  have h2k : 1 ≤ 2 * 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have hsub : 2 ^ P - 1 = (2 ^ t - 1) + 2 ^ t * (2 * 2 ^ k - 1) := by
    have hle : 2 ^ t ≤ 2 ^ t * (2 * 2 ^ k) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hPeq, Nat.mul_sub_left_distrib, mul_one]; omega
  rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : 2 ^ t - 1 < 2 ^ t),
    zero_add]
  have hodd : (2 * 2 ^ k - 1) % 2 = 1 := by omega
  simp [hodd]

/-! ### Part 1: Direct Sharp Exponential `2^{⌊d/4⌋} + 1` Classical Diagonal 2D Open Lower Bound -/

/-- State projections for the `4 * k`-state 2D binary counter (`(j, b, c) ↔ (j * 2 + b) * 2 + c`). -/
def bin2DEnc (k : ℕ) (j : Fin k) (b c : Bool) : Fin (4 * k) :=
  ⟨(j.val * 2 + bitVal b) * 2 + bitVal c, by
    have := j.isLt; cases b <;> cases c <;> simp [bitVal] <;> omega⟩

def bin2DPos {k : ℕ} (x : Fin (4 * k)) : Fin k :=
  ⟨x.val / 4, by have := x.isLt; omega⟩

def bin2DBit {k : ℕ} (x : Fin (4 * k)) : Bool :=
  decide ((x.val / 2) % 2 = 1)

def bin2DCar {k : ℕ} (x : Fin (4 * k)) : Bool :=
  decide (x.val % 2 = 1)

lemma bin2DPos_enc {k : ℕ} (j : Fin k) (b c : Bool) :
    bin2DPos (bin2DEnc k j b c) = j := by
  ext; simp only [bin2DPos, bin2DEnc]; cases b <;> cases c <;> simp [bitVal] <;> omega

lemma bin2DBit_enc {k : ℕ} (j : Fin k) (b c : Bool) :
    bin2DBit (bin2DEnc k j b c) = b := by
  simp only [bin2DBit, bin2DEnc]; cases b <;> cases c <;> simp [bitVal] <;> omega

lemma bin2DCar_enc {k : ℕ} (j : Fin k) (b c : Bool) :
    bin2DCar (bin2DEnc k j b c) = c := by
  simp only [bin2DCar, bin2DEnc]; cases b <;> cases c <;> simp [bitVal]

/-- Valid cell constraint: at LSB (`j = 0`), carry-in is forced to `true`. -/
def bin2DValid {k : ℕ} (x : Fin (4 * k)) : Bool :=
  decide ((bin2DPos x).val ≠ 0) || bin2DCar x

/-- Horizontal adjacency of the `4 * k`-state 2D binary counter. -/
def bin2DAdjH (k : ℕ) (x₁ x₂ : Fin (4 * k)) : Bool :=
  bin2DValid x₁ && bin2DValid x₂ &&
  decide ((bin2DPos x₂).val = ((bin2DPos x₁).val + 1) % k) &&
  (if (bin2DPos x₁).val + 1 < k then decide (bin2DCar x₂ = (bin2DBit x₁ && bin2DCar x₁)) else true)

/-- Vertical adjacency of the `4 * k`-state 2D binary counter (forbids MSB overflow). -/
def bin2DAdjV (k : ℕ) (x₁ x₂ : Fin (4 * k)) : Bool :=
  bin2DValid x₁ && bin2DValid x₂ &&
  decide (bin2DPos x₂ = bin2DPos x₁) &&
  !(decide ((bin2DPos x₁).val + 1 = k) && bin2DBit x₁ && bin2DCar x₁) &&
  decide (bin2DBit x₂ = xor (bin2DBit x₁) (bin2DCar x₁))

/-- **2D Binary Counter Lower Bound Witness**: FF on `2^k × 2^k` for every `k ≥ 1`. -/
theorem isFF2DOpenQ_bin2D {k : ℕ} (hk : 1 ≤ k) :
    IsFF2DOpenQ (diagOpQ (bin2DAdjH k)) (diagOpQ (bin2DAdjV k)) (2 ^ k) := by
  rw [isFF2DOpenQ_diag_iff]
  let w : Fin (2 ^ k) × Fin (2 ^ k) → Fin (4 * k) := fun ⟨r, c⟩ =>
    let j : Fin k := ⟨c.val % k, Nat.mod_lt _ (by omega)⟩
    bin2DEnc k j (natBit r.val j.val) (natCarry r.val j.val)
  have hval : ∀ p : Fin (2 ^ k) × Fin (2 ^ k), bin2DValid (w p) = true := by
    intro ⟨r, c⟩
    simp only [w, bin2DValid, bin2DPos_enc, bin2DCar_enc, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h0 : c.val % k = 0
    · right; rw [h0]; exact natCarry_zero r.val
    · left; exact h0
  refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
  · simp only [bin2DAdjH, hval (r, c), hval (r, ⟨c.val + 1, hc⟩), Bool.true_and,
      w, bin2DPos_enc, bin2DBit_enc, bin2DCar_enc]
    have hmod : (c.val + 1) % k = (c.val % k + 1) % k := (mod_add_left_mod c.val 1 k).symm
    simp only [hmod, decide_true, Bool.true_and]
    split_ifs with hlt
    · have hmod' : (c.val % k + 1) % k = c.val % k + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod', natCarry_succ]
      simp
    · rfl
  · simp only [bin2DAdjV, hval (r, c), hval (⟨r.val + 1, hr⟩, c), Bool.true_and,
      w, bin2DPos_enc, bin2DBit_enc, bin2DCar_enc, decide_true, Bool.true_and]
    have hbit : natBit (r.val + 1) (c.val % k) =
        xor (natBit r.val (c.val % k)) (natCarry r.val (c.val % k)) := natBit_succ r.val (c.val % k)
    have hnoovf : (decide (c.val % k + 1 = k) && natBit r.val (c.val % k) &&
        natCarry r.val (c.val % k)) = false := by
      by_cases htop : c.val % k + 1 = k
      · have heq : c.val % k = k - 1 := by omega
        rw [heq]
        simp only [Bool.and_assoc]
        rw [natBit_and_natCarry_top r.val k hk r.isLt]
        have hne : r.val ≠ 2 ^ k - 1 := by omega
        simp [hne]
      · simp [htop]
    rw [hnoovf, hbit]; simp

private lemma two_mul_sub_one_le_pow_succ (k : ℕ) (hk : 1 ≤ k) : 2 * k - 1 ≤ 2 ^ k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hih := ih (by omega)
      have hpow2 : 2 ≤ 2 ^ (m' + 1) := by
        rw [pow_succ']
        have := Nat.one_le_pow m' 2 (by omega)
        omega
      rw [pow_succ']
      omega

/-- **2D Binary Counter Frustration Upper Bound**: Frustrated on `(2^k + 1) × (2^k + 1)` for every `k ≥ 1`. -/
theorem not_isFF2DOpenQ_bin2D {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsFF2DOpenQ (diagOpQ (bin2DAdjH k)) (diagOpQ (bin2DAdjV k)) (2 ^ k + 1) := by
  rw [isFF2DOpenQ_diag_iff]
  rintro ⟨w, hH, hV⟩
  let L := 2 ^ k + 1
  have h2k : 2 * k - 1 ≤ L := two_mul_sub_one_le_pow_succ k hk
  have hL3 : 3 ≤ L := by
    have hpow : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    dsimp [L]; omega
  -- Valid cells everywhere (since L ≥ 3 ≥ 2).
  have hvalid : ∀ p : Fin L × Fin L, bin2DValid (w p) = true := by
    intro ⟨r, c⟩
    have := c.isLt
    by_cases hc : c.val + 1 < L
    · have h := hH r c hc; simp only [bin2DAdjH, Bool.and_eq_true] at h; exact h.1.1.1
    · have h := hH r ⟨c.val - 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨c.val - 1 + 1, by omega⟩ : Fin L) = c := Fin.ext (by dsimp; omega)
      rw [heq] at h; simp only [bin2DAdjH, Bool.and_eq_true] at h; exact h.1.1.2
  -- Horizontal position progression in row 0, and vertical position invariance across all rows.
  have hpos_row0 : ∀ (c : ℕ) (hc : c < L),
      (bin2DPos (w (⟨0, by omega⟩, ⟨c, hc⟩))).val =
        ((bin2DPos (w (⟨0, by omega⟩, ⟨0, by omega⟩))).val + c) % k := by
    intro c
    induction c with
    | zero =>
      intro hc
      simpa using (Nat.mod_eq_of_lt (bin2DPos (w (⟨0, by omega⟩, ⟨0, hc⟩))).isLt).symm
    | succ c ih =>
      intro hc
      have hstep := hH ⟨0, by omega⟩ ⟨c, by omega⟩ hc
      simp only [bin2DAdjH, Bool.and_eq_true, decide_eq_true_eq] at hstep
      rw [hstep.1.2, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hpos_vert : ∀ (r c : ℕ) (hr : r < L) (hc : c < L),
      bin2DPos (w (⟨r, hr⟩, ⟨c, hc⟩)) = bin2DPos (w (⟨0, by omega⟩, ⟨c, hc⟩)) := by
    intro r
    induction r with
    | zero => intro c hr hc; rfl
    | succ r ih =>
      intro c hr hc
      have hstep := hV ⟨r, by omega⟩ ⟨c, hc⟩ hr
      simp only [bin2DAdjV, Bool.and_eq_true, decide_eq_true_eq] at hstep
      rw [hstep.1.1.2, ih c (by omega) hc]
  -- Pick starting column `c₀ < k` of a complete unbroken `k`-bit block `[c₀, c₀ + k - 1]`.
  let j0 := (bin2DPos (w (⟨0, by omega⟩, ⟨0, by omega⟩))).val
  have hj0 : j0 < k := (bin2DPos _).isLt
  let c₀ : ℕ := (k - j0) % k
  have hc₀_lt : c₀ < k := Nat.mod_lt _ (by omega)
  have hblock_pos : ∀ (r : Fin L) (t : Fin k),
      (bin2DPos (w (r, ⟨c₀ + t.val, by omega⟩))).val = t.val := by
    intro r t
    have hv := congr_arg Fin.val (hpos_vert r.val (c₀ + t.val) r.isLt (by omega))
    rw [hv, hpos_row0 (c₀ + t.val) (by omega)]
    have hsum : (j0 + c₀) % k = 0 := by
      dsimp [c₀]
      by_cases h0 : j0 = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : k - j0 < k)]
        have : j0 + (k - j0) = k := by omega
        rw [this, Nat.mod_self]
    rw [← Nat.add_assoc, Nat.add_mod, hsum, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt t.isLt]
  -- Carry characterization inside the block in every row `r`.
  have hcarry : ∀ (r : Fin L) (t : Fin k),
      bin2DCar (w (r, ⟨c₀ + t.val, by omega⟩)) = true ↔
        ∀ u : Fin k, u.val < t.val → bin2DBit (w (r, ⟨c₀ + u.val, by omega⟩)) = true := by
    intro r
    have haux : ∀ (t : ℕ) (ht : t < k),
        bin2DCar (w (r, ⟨c₀ + t, by omega⟩)) = true ↔
          ∀ u : Fin k, u.val < t → bin2DBit (w (r, ⟨c₀ + u.val, by omega⟩)) = true := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hv := hvalid (r, ⟨c₀ + 0, by omega⟩)
        have hp := hblock_pos r ⟨0, ht⟩
        simp only [bin2DValid, Bool.or_eq_true, decide_eq_true_eq] at hv
        have hct : bin2DCar (w (r, ⟨c₀ + 0, by omega⟩)) = true := by
          rcases hv with hne | hcar
          · exact absurd hp hne
          · exact hcar
        simp only [hct, true_iff]; intro u hu; omega
      | succ t ih =>
        intro ht
        have hstep := hH r ⟨c₀ + t, by omega⟩ (by dsimp; omega)
        simp only [bin2DAdjH, Bool.and_eq_true] at hstep
        have hp := hblock_pos r ⟨t, by omega⟩
        have hlt : (bin2DPos (w (r, ⟨c₀ + t, by omega⟩))).val + 1 < k := by rw [hp]; omega
        have hcar_eq := hstep.2
        simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hcar_eq
        have heq_idx : (⟨c₀ + t + 1, by omega⟩ : Fin L) = ⟨c₀ + (t + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx] at hcar_eq
        rw [hcar_eq, Bool.and_eq_true, ih (by omega)]
        constructor
        · rintro ⟨hbt, hall⟩ u hu
          have := u.isLt
          by_cases hut : u.val = t
          · have heu : (⟨c₀ + u.val, by omega⟩ : Fin L) = ⟨c₀ + t, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heu]; exact hbt
          · exact hall u (by omega)
        · intro hall
          refine ⟨hall ⟨t, by omega⟩ (by simp), fun u hu => ?_⟩
          have := u.isLt; exact hall u (by omega)
    intro t; exact haux t.val t.isLt
  -- Row integer value `N r = bitsToNat` of the block in row `r`.
  let N (r : Fin L) : ℕ := bitsToNat fun t : Fin k => bin2DBit (w (r, ⟨c₀ + t.val, by omega⟩))
  have hN_succ : ∀ (r : ℕ) (hr : r + 1 < L),
      N ⟨r + 1, hr⟩ = N ⟨r, by omega⟩ + 1 := by
    intro r hr
    refine bitsToNat_succ_of_not_all_true
      (fun t => bin2DBit (w (⟨r, by omega⟩, ⟨c₀ + t.val, by omega⟩)))
      (fun t => bin2DBit (w (⟨r + 1, hr⟩, ⟨c₀ + t.val, by omega⟩)))
      (fun t => bin2DCar (w (⟨r, by omega⟩, ⟨c₀ + t.val, by omega⟩)))
      (hcarry ⟨r, by omega⟩) ?_ ?_
    · intro t
      have hv := hV ⟨r, by omega⟩ ⟨c₀ + t.val, by omega⟩ hr
      simp only [bin2DAdjV, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.2
    · intro hall
      let top : Fin k := ⟨k - 1, by omega⟩
      have hv := hV ⟨r, by omega⟩ ⟨c₀ + top.val, by omega⟩ hr
      simp only [bin2DAdjV, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq] at hv
      have hnoovf := hv.1.2
      have hptop : (bin2DPos (w (⟨r, by omega⟩, ⟨c₀ + top.val, by omega⟩))).val + 1 = k := by
        rw [hblock_pos ⟨r, by omega⟩ top]; dsimp [top]; omega
      have hbtop : bin2DBit (w (⟨r, by omega⟩, ⟨c₀ + top.val, by omega⟩)) = true := hall top
      have hctop : bin2DCar (w (⟨r, by omega⟩, ⟨c₀ + top.val, by omega⟩)) = true :=
        (hcarry ⟨r, by omega⟩ top).mpr fun u _ => hall u
      simp [hptop, hbtop, hctop] at hnoovf
  have hN_add : ∀ (r : ℕ) (hr : r < L), N ⟨r, hr⟩ = N ⟨0, by omega⟩ + r := by
    intro r
    induction r with
    | zero => intro hr; simp
    | succ r ih =>
      intro hr
      rw [hN_succ r hr, ih (by omega)]
      omega
  have hlast := hN_add (2 ^ k) (by omega)
  have hlt := bitsToNat_lt (fun t : Fin k => bin2DBit (w (⟨2 ^ k, by omega⟩, ⟨c₀ + t.val, by omega⟩)))
  change N ⟨2 ^ k, by omega⟩ < 2 ^ k at hlt
  omega

/-- **Flagship Theorem (Sharp Exponential `2^{⌊d/4⌋} + 1` Classical Diagonal 2D Open Lower Bound, All `d ≥ 4`)**:
    For EVERY local dimension `d ≥ 4`, there exist classical diagonal PSD interactions `(hH, hV)`
    on `ℂ^d` that are 2D open frustration-free on the `2^(d/4) × 2^(d/4)` square and frustrated on
    the `(2^(d/4) + 1) × (2^(d/4) + 1)` square. -/
theorem diag_2d_open_exponential_lower {d : ℕ} (hd : 4 ≤ d) :
    ∃ adjH adjV : Fin d → Fin d → Bool,
      IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) (2 ^ (d / 4)) ∧
      ¬ IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) (2 ^ (d / 4) + 1) := by
  let k := d / 4
  have hk : 1 ≤ k := by omega
  have hle : 4 * k ≤ d := by omega
  have hpow2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  refine ⟨padDiagAdj hle (bin2DAdjH k), padDiagAdj hle (bin2DAdjV k), ?_, ?_⟩
  · rw [isFF2DOpenQ_padDiagAdj_iff hle _ _ hpow2]
    exact isFF2DOpenQ_bin2D hk
  · rw [isFF2DOpenQ_padDiagAdj_iff hle _ _ (by dsimp [k] at hpow2; omega)]
    exact not_isFF2DOpenQ_bin2D hk

/-- Quantum PSD corollary of `diag_2d_open_exponential_lower`. -/
theorem qudit_2d_open_exponential_lower {d : ℕ} (hd : 4 ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      IsFF2DOpenQ hH hV (2 ^ (d / 4)) ∧ ¬ IsFF2DOpenQ hH hV (2 ^ (d / 4) + 1) := by
  obtain ⟨adjH, adjV, hff, hfr⟩ := diag_2d_open_exponential_lower hd
  exact ⟨diagOpQ adjH, diagOpQ adjV, posSemidef_diagOpQ adjH, posSemidef_diagOpQ adjV, hff, hfr⟩


/-! ### Part 2: Non-Elementary Tower-of-Exponentials (Tetration) 2D Open Lower Bound -/

/-- Standard exponential tower (tetration) starting from `1`: `tower 0 = 1`, `tower (n+1) = 2^(tower n)`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ tower n

/-- Iterated base-2 exponential starting from `k`: `towerFrom 0 k = k`, `towerFrom (n+1) k = 2^(towerFrom n k)`. -/
def towerFrom : ℕ → ℕ → ℕ
  | 0, k => k
  | n + 1, k => 2 ^ towerFrom n k

lemma towerFrom_mono_right (n : ℕ) {a b : ℕ} (h : a ≤ b) : towerFrom n a ≤ towerFrom n b := by
  induction n with
  | zero => exact h
  | succ n ih => exact Nat.pow_le_pow_right (by omega) ih

lemma tower_eq_towerFrom_one (n : ℕ) : tower n = towerFrom n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, towerFrom, ih]

lemma tower_succ_eq_towerFrom_two (n : ℕ) : tower (n + 1) = towerFrom n 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower, towerFrom, ih]

private lemma mod_mul_eq_pred_iff (c V M : ℕ) (hV : 1 ≤ V) (hM : 1 ≤ M) :
    c % (V * M) = V * M - 1 ↔ c % V = V - 1 ∧ (c / V) % M = M - 1 := by
  have hsplit : c % (V * M) = c % V + V * ((c / V) % M) := mod_mul_eq c V M (by omega) (by omega)
  have hlt1 : c % V < V := Nat.mod_lt c (by omega)
  have hlt2 : (c / V) % M < M := Nat.mod_lt (c / V) (by omega)
  have hVM : V * M = (V - 1) + V * (M - 1) + 1 := by
    have h1 : V * (M - 1) + V = V * M := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [hsplit]
  constructor
  · intro heq
    have hq_eq : (c / V) % M = M - 1 := by
      by_contra hne
      have hlt : (c / V) % M + 1 ≤ M - 1 := by omega
      have hmul : V * ((c / V) % M) + V ≤ V * (M - 1) := by
        have := Nat.mul_le_mul_left V hlt
        rwa [Nat.mul_add, mul_one] at this
      omega
    rw [hq_eq] at heq
    exact ⟨by omega, hq_eq⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; omega

private lemma eq_of_add_mod_eq {a b m M : ℕ} (ha : a < M) (hb : b < M)
    (heq : (a + m) % M = (b + m) % M) : a = b := by
  have hM : 0 < M := by omega
  have h1 : (a + m) % M = (a + m % M) % M := (mod_add_right_mod a m M).symm
  have h2 : (b + m) % M = (b + m % M) % M := (mod_add_right_mod b m M).symm
  rw [h1, h2] at heq
  let r := m % M
  have hr : r < M := Nat.mod_lt m hM
  by_cases ha' : a + r < M <;> by_cases hb' : b + r < M
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq; omega
  · have hlt : b + r - M < M := by omega
    have hadd : b + r = (b + r - M) + M := by omega
    rw [Nat.mod_eq_of_lt ha', hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at heq; omega
  · have hlt : a + r - M < M := by omega
    have hadd : a + r = (a + r - M) + M := by omega
    rw [Nat.mod_eq_of_lt hb', hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at heq; omega
  · have hlta : a + r - M < M := by omega
    have hltb : b + r - M < M := by omega
    have hadda : a + r = (a + r - M) + M := by omega
    have haddb : b + r = (b + r - M) + M := by omega
    rw [hadda, Nat.add_mod_right, Nat.mod_eq_of_lt hlta,
      haddb, Nat.add_mod_right, Nat.mod_eq_of_lt hltb] at heq; omega

/-- An abstract 2D periodic ruler on `d` classical states with horizontal period `P ≥ 2` and
    vertical period `V ≥ 1`, supporting both an infinite doubly periodic tiling and finite-square
    rigidity beyond a burn-in `(rb, cb)`. -/
structure Ruler2D where
  d : ℕ
  P : ℕ
  V : ℕ
  hP : 2 ≤ P
  hV : 1 ≤ V
  adjH : Fin d → Fin d → Bool
  adjV : Fin d → Fin d → Bool
  isActiveRow : Fin d → Bool
  isEndCol : Fin d → Bool
  tile : ℕ → ℕ → Fin d
  tile_adjH : ∀ r c, adjH (tile r c) (tile r (c + 1)) = true
  tile_adjV : ∀ r c, adjV (tile r c) (tile (r + 1) c) = true
  tile_active : ∀ r c, isActiveRow (tile r c) = decide (r % V = V - 1)
  tile_end : ∀ r c, isEndCol (tile r c) = decide (c % P = P - 1)
  rb : ℕ
  cb : ℕ
  Lmin : ℕ
  hLmin : 2 ≤ Lmin
  rigid : ∀ (L : ℕ), Lmin ≤ L →
    ∀ w : Fin L × Fin L → Fin d,
      (∀ (r c : Fin L) (hc : c.val + 1 < L), adjH (w (r, c)) (w (r, ⟨c.val + 1, hc⟩)) = true) →
      (∀ (r c : Fin L) (hr : r.val + 1 < L), adjV (w (r, c)) (w (⟨r.val + 1, hr⟩, c)) = true) →
      ∃ r₀ c₀ : ℕ, r₀ ≤ rb ∧ c₀ ≤ cb ∧
        ∀ (r c : Fin L), r₀ ≤ r.val → c₀ ≤ c.val →
          isActiveRow (w (r, c)) = decide ((r.val - r₀) % V = V - 1) ∧
          isEndCol (w (r, c)) = decide ((c.val - c₀) % P = P - 1)

/-- Level-0 base ruler: horizontal `k`-cycle, vertically constant (`d = k`, `P = k`, `V = 1`). -/
def baseRuler (k : ℕ) (hk : 2 ≤ k) : Ruler2D where
  d := k
  P := k
  V := 1
  hP := hk
  hV := le_rfl
  adjH := fun a b => decide (b.val = (a.val + 1) % k)
  adjV := fun a b => decide (b = a)
  isActiveRow := fun _ => true
  isEndCol := fun a => decide (a.val = k - 1)
  tile := fun _ c => ⟨c % k, Nat.mod_lt _ (by omega)⟩
  tile_adjH := by
    intro r c; simp only [decide_eq_true_eq]
    exact (mod_add_left_mod c 1 k).symm
  tile_adjV := by intro r c; simp
  tile_active := by intro r c; simp [Nat.mod_one]
  tile_end := by intro r c; simp
  rb := 0
  cb := k
  Lmin := 2
  hLmin := le_rfl
  rigid := by
    intro L hL w hH hV
    have hrow0 : ∀ (c : ℕ) (hc : c < L),
        (w (⟨0, by omega⟩, ⟨c, hc⟩)).val = ((w (⟨0, by omega⟩, ⟨0, by omega⟩)).val + c) % k := by
      intro c
      induction c with
      | zero => intro hc; simpa using (Nat.mod_eq_of_lt (w _).isLt).symm
      | succ c ih =>
        intro hc
        have hstep := hH ⟨0, by omega⟩ ⟨c, by omega⟩ hc
        simp only [decide_eq_true_eq] at hstep
        rw [hstep, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hvert : ∀ (r c : ℕ) (hr : r < L) (hc : c < L),
        w (⟨r, hr⟩, ⟨c, hc⟩) = w (⟨0, by omega⟩, ⟨c, hc⟩) := by
      intro r
      induction r with
      | zero => intro c hr hc; rfl
      | succ r ih =>
        intro c hr hc
        have hstep := hV ⟨r, by omega⟩ ⟨c, hc⟩ hr
        simp only [decide_eq_true_eq] at hstep
        rw [hstep, ih c (by omega) hc]
    let j0 := (w (⟨0, by omega⟩, ⟨0, by omega⟩)).val
    have hj0 : j0 < k := (w _).isLt
    let c₀ := (k - j0) % k
    have hc₀ : c₀ ≤ k := le_of_lt (Nat.mod_lt _ (by omega))
    have hsum0 : (j0 + c₀) % k = 0 := by
      dsimp [c₀]
      by_cases h0 : j0 = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : k - j0 < k)]
        have : j0 + (k - j0) = k := by omega
        rw [this, Nat.mod_self]
    refine ⟨0, c₀, le_rfl, hc₀, fun r c _ hcc => ?_⟩
    refine ⟨by simp [Nat.mod_one], ?_⟩
    have hv := congr_arg Fin.val (hvert r.val c.val r.isLt c.isLt)
    have hval : (w (r, c)).val = (c.val - c₀) % k := by
      rw [hv, hrow0 c.val c.isLt]
      have hdecomp : j0 + c.val = (j0 + c₀) + (c.val - c₀) := by omega
      rw [hdecomp, Nat.add_mod, hsum0, zero_add, Nat.mod_mod]
    simp [hval]

/-! #### Inductive Ruler Lift (`Fin d × Bool × Bool × Bool ≃ Fin (8 * d)`) -/

def liftEnc (d : ℕ) (s : Fin d) (b δ m : Bool) : Fin (8 * d) :=
  ⟨((s.val * 2 + bitVal b) * 2 + bitVal δ) * 2 + bitVal m, by
    have := s.isLt; cases b <;> cases δ <;> cases m <;> simp [bitVal] <;> omega⟩

def liftState {d : ℕ} (x : Fin (8 * d)) : Fin d :=
  ⟨x.val / 8, by have := x.isLt; omega⟩

def liftBit {d : ℕ} (x : Fin (8 * d)) : Bool :=
  decide ((x.val / 4) % 2 = 1)

def liftCar {d : ℕ} (x : Fin (8 * d)) : Bool :=
  decide ((x.val / 2) % 2 = 1)

def liftMark {d : ℕ} (x : Fin (8 * d)) : Bool :=
  decide (x.val % 2 = 1)

lemma liftState_enc {d : ℕ} (s : Fin d) (b δ m : Bool) :
    liftState (liftEnc d s b δ m) = s := by
  ext; simp only [liftState, liftEnc]; cases b <;> cases δ <;> cases m <;> simp [bitVal] <;> omega

lemma liftBit_enc {d : ℕ} (s : Fin d) (b δ m : Bool) :
    liftBit (liftEnc d s b δ m) = b := by
  simp only [liftBit, liftEnc]; cases b <;> cases δ <;> cases m <;> simp [bitVal] <;> omega

lemma liftCar_enc {d : ℕ} (s : Fin d) (b δ m : Bool) :
    liftCar (liftEnc d s b δ m) = δ := by
  simp only [liftCar, liftEnc]; cases b <;> cases δ <;> cases m <;> simp [bitVal] <;> omega

lemma liftMark_enc {d : ℕ} (s : Fin d) (b δ m : Bool) :
    liftMark (liftEnc d s b δ m) = m := by
  simp only [liftMark, liftEnc]; cases b <;> cases δ <;> cases m <;> simp [bitVal]

def liftValid (R : Ruler2D) (x : Fin (8 * R.d)) : Bool :=
  !(R.isActiveRow (liftState x) && liftMark x && !(liftBit x))

def liftRawAdjH (R : Ruler2D) (x₁ x₂ : Fin (8 * R.d)) : Bool :=
  liftValid R x₁ && liftValid R x₂ &&
  R.adjH (liftState x₁) (liftState x₂) &&
  (if R.isActiveRow (liftState x₁) && R.isActiveRow (liftState x₂) then
    if R.isEndCol (liftState x₁) then
      decide (liftCar x₂ = true) && decide (liftMark x₂ = (liftBit x₁ && liftCar x₁))
    else
      decide (liftCar x₂ = (liftBit x₁ && liftCar x₁)) && decide (liftMark x₂ = liftMark x₁)
  else true)

def liftRawAdjV (R : Ruler2D) (x₁ x₂ : Fin (8 * R.d)) : Bool :=
  liftValid R x₁ && liftValid R x₂ &&
  R.adjV (liftState x₁) (liftState x₂) &&
  (if R.isActiveRow (liftState x₁) then
    decide (liftBit x₂ = xor (liftBit x₁) (liftCar x₁))
  else
    decide (liftBit x₂ = liftBit x₁))

def liftTile (R : Ruler2D) (r c : ℕ) : Fin (8 * R.d) :=
  let m := (c / R.V) % 2 ^ R.P
  let bp := r % R.P
  liftEnc R.d (R.tile c r) (natBit m bp) (natCarry m bp) (decide (m = 2 ^ R.P - 1))

lemma liftValid_liftTile (R : Ruler2D) (r c : ℕ) :
    liftValid R (liftTile R r c) = true := by
  simp only [liftValid, liftTile, liftState_enc, liftMark_enc, liftBit_enc]
  by_cases hm : (c / R.V) % 2 ^ R.P = 2 ^ R.P - 1
  · have hbp : r % R.P < R.P := Nat.mod_lt r (by have := R.hP; omega)
    have hb : natBit ((c / R.V) % 2 ^ R.P) (r % R.P) = true := by
      rw [hm]; exact natBit_pred_pow R.P (r % R.P) hbp
    rw [hb]; simp [hm]
  · simp [hm]

lemma liftTile_adjH (R : Ruler2D) (r c : ℕ) :
    liftRawAdjV R (liftTile R r c) (liftTile R r (c + 1)) = true := by
  have hP := R.hP
  have hV := R.hV
  have hbp : r % R.P < R.P := Nat.mod_lt r (by omega)
  simp only [liftRawAdjV, liftValid_liftTile, Bool.true_and]
  simp only [liftTile, liftState_enc, liftBit_enc, liftCar_enc, R.tile_adjV, R.tile_active,
    Bool.true_and]
  split_ifs with hact
  · have hmod : c % R.V = R.V - 1 := of_decide_eq_true hact
    have hdiv : (c + 1) / R.V = c / R.V + 1 := by
      have hdm : R.V * (c / R.V) + c % R.V = c := Nat.div_add_mod c R.V
      have heq : c + 1 = R.V * (c / R.V + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [heq, Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    simp only [decide_eq_true_eq]
    rw [natBit_mod_pow _ R.P _ hbp, natBit_mod_pow _ R.P _ hbp,
      natCarry_mod_pow _ R.P _ (le_of_lt hbp), natBit_succ]
  · have hne : c % R.V ≠ R.V - 1 := fun h => hact (decide_eq_true h)
    have hlt : c % R.V + 1 < R.V := by have := Nat.mod_lt c (by omega : 0 < R.V); omega
    have hdiv : (c + 1) / R.V = c / R.V := by
      have hdm : R.V * (c / R.V) + c % R.V = c := Nat.div_add_mod c R.V
      have heq : c + 1 = (c % R.V + 1) + R.V * (c / R.V) := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
    rw [hdiv]; simp

lemma liftTile_adjV (R : Ruler2D) (r c : ℕ) :
    liftRawAdjH R (liftTile R r c) (liftTile R (r + 1) c) = true := by
  have hP := R.hP
  have hbp : r % R.P < R.P := Nat.mod_lt r (by omega)
  have hm_lt : (c / R.V) % 2 ^ R.P < 2 ^ R.P := Nat.mod_lt _ (Nat.pow_pos (by omega))
  simp only [liftRawAdjH, liftValid_liftTile, Bool.true_and]
  simp only [liftTile, liftState_enc, liftBit_enc, liftCar_enc, liftMark_enc, R.tile_adjH,
    R.tile_active, R.tile_end, Bool.true_and]
  split_ifs with hact hend
  · have htop : r % R.P = R.P - 1 := of_decide_eq_true hend
    have hnext : (r + 1) % R.P = 0 := by
      rw [Nat.add_mod, htop]
      have : R.P - 1 + 1 % R.P = R.P := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [this, Nat.mod_self]
    rw [hnext, htop, natCarry_zero, natBit_and_natCarry_top _ R.P (by omega) hm_lt]
    simp
  · have hne : r % R.P ≠ R.P - 1 := fun h => hend (decide_eq_true h)
    have hnext : (r + 1) % R.P = r % R.P + 1 := by
      have hdm : R.P * (r / R.P) + r % R.P = r := Nat.div_add_mod r R.P
      have hlt : r % R.P + 1 < R.P := by omega
      have heq : r + 1 = (r % R.P + 1) + R.P * (r / R.P) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hnext, natCarry_succ]
    simp
  · rfl

/-- **Inductive Ruler Amplification (`liftRuler`)**:
    Runs a wrap-around `P`-bit vertical binary counter + horizontal alignment mark on top of `R`
    and transposes the grid, transforming `(d, P, V) ↦ (8d, V · 2^P, P)`. -/
def liftRuler (R : Ruler2D) : Ruler2D where
  d := 8 * R.d
  P := R.V * 2 ^ R.P
  V := R.P
  hP := by
    have hV := R.hV
    have h2 : 4 ≤ 2 ^ R.P := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ R.P := Nat.pow_le_pow_right (by omega) R.hP
    nlinarith
  hV := by have := R.hP; omega
  adjH := liftRawAdjV R
  adjV := liftRawAdjH R
  isActiveRow := fun x => R.isEndCol (liftState x)
  isEndCol := fun x => R.isActiveRow (liftState x) && liftMark x
  tile := liftTile R
  tile_adjH := liftTile_adjH R
  tile_adjV := liftTile_adjV R
  tile_active := by
    intro r c; simp only [liftTile, liftState_enc, R.tile_end]
  tile_end := by
    intro r c
    have hV := R.hV
    have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
    simp only [liftTile, liftState_enc, liftMark_enc, R.tile_active]
    cases h : decide (c % (R.V * 2 ^ R.P) = R.V * 2 ^ R.P - 1) with
    | true =>
      have ⟨h1, h2⟩ := (mod_mul_eq_pred_iff c R.V (2 ^ R.P) hV hpow).mp (of_decide_eq_true h)
      simp [h1, h2]
    | false =>
      have hnot : ¬ (c % R.V = R.V - 1 ∧ (c / R.V) % 2 ^ R.P = 2 ^ R.P - 1) := by
        intro hp
        have ht := (mod_mul_eq_pred_iff c R.V (2 ^ R.P) hV hpow).mpr hp
        rw [decide_eq_true ht] at h; exact Bool.noConfusion h
      by_cases h1 : c % R.V = R.V - 1
      · have h2 : (c / R.V) % 2 ^ R.P ≠ 2 ^ R.P - 1 := fun h2 => hnot ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  rb := R.cb + 2 * R.P
  cb := R.rb + R.V * 2 ^ R.P
  Lmin := max R.Lmin (max (R.rb + R.V * 2 ^ R.P) (R.cb + 2 * R.P))
  hLmin := le_trans R.hLmin (le_max_left _ _)
  rigid := by
    intro L hL w hH hV
    have hL_R : R.Lmin ≤ L := le_trans (le_max_left _ _) hL
    have hL2 : 2 ≤ L := le_trans R.hLmin hL_R
    have hL_rb : R.rb + R.V * 2 ^ R.P ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL_cb : R.cb + 2 * R.P ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have hP := R.hP
    have hV_ge := R.hV
    have hpow_pos : 0 < 2 ^ R.P := Nat.pow_pos (by omega)
    -- Work in transposed coordinates `wT (r, c) = w (c, r)` so `wT` satisfies `liftRawAdjH` and `liftRawAdjV`.
    let wT : Fin L × Fin L → Fin (8 * R.d) := fun ⟨r, c⟩ => w (c, r)
    have hwTH : ∀ (r c : Fin L) (hc : c.val + 1 < L),
        liftRawAdjH R (wT (r, c)) (wT (r, ⟨c.val + 1, hc⟩)) = true :=
      fun r c hc => hV c r hc
    have hwTV : ∀ (r c : Fin L) (hr : r.val + 1 < L),
        liftRawAdjV R (wT (r, c)) (wT (⟨r.val + 1, hr⟩, c)) = true :=
      fun r c hr => hH c r hr
    -- Every cell of `wT` satisfies `liftValid R`.
    have hval : ∀ p : Fin L × Fin L, liftValid R (wT p) = true := by
      intro ⟨r, c⟩
      have := c.isLt
      by_cases hc : c.val + 1 < L
      · have h := hwTH r c hc; simp only [liftRawAdjH, Bool.and_eq_true] at h; exact h.1.1.1
      · have h := hwTH r ⟨c.val - 1, by omega⟩ (by dsimp; omega)
        have heq : (⟨c.val - 1 + 1, by omega⟩ : Fin L) = c := Fin.ext (by dsimp; omega)
        rw [heq] at h; simp only [liftRawAdjH, Bool.and_eq_true] at h; exact h.1.1.2
    -- Project `wT` to `R` and apply `R.rigid`.
    have hprojH : ∀ (r c : Fin L) (hc : c.val + 1 < L),
        R.adjH (liftState (wT (r, c))) (liftState (wT (r, ⟨c.val + 1, hc⟩))) = true := by
      intro r c hc; have h := hwTH r c hc; simp only [liftRawAdjH, Bool.and_eq_true] at h; exact h.1.2
    have hprojV : ∀ (r c : Fin L) (hr : r.val + 1 < L),
        R.adjV (liftState (wT (r, c))) (liftState (wT (⟨r.val + 1, hr⟩, c))) = true := by
      intro r c hr; have h := hwTV r c hr; simp only [liftRawAdjV, Bool.and_eq_true] at h; exact h.1.2
    obtain ⟨r₀, c₀, hr₀, hc₀, hrig⟩ := R.rigid L hL_R (fun p => liftState (wT p)) hprojH hprojV
    -- Helper: active row `rBand m = r₀ + m * R.V + (R.V - 1)` has `isActiveRow = true`.
    let rBand (m : ℕ) : ℕ := r₀ + m * R.V + (R.V - 1)
    have hrBand_succ_eq : ∀ m, rBand m + 1 = r₀ + (m + 1) * R.V := by
      intro m; dsimp [rBand]
      have : (m + 1) * R.V = m * R.V + R.V := by ring
      omega
    have hrBand_mono : ∀ m, rBand m + 1 ≤ rBand (m + 1) := by
      intro m; rw [hrBand_succ_eq]; dsimp [rBand]; omega
    have hband0 : rBand 0 < L := by
      dsimp [rBand]
      have : R.V ≤ R.V * 2 ^ R.P := Nat.le_mul_of_pos_right R.V hpow_pos
      omega
    have hP_step1 : ∀ n : ℕ, (n + 1) * R.P = R.P * n + R.P := fun n => by ring
    have hP_step2 : ∀ n : ℕ, (n + 2) * R.P = (n + 1) * R.P + R.P := fun n => by ring
    have hP_step3 : ∀ n : ℕ, (n + 3) * R.P = (n + 2) * R.P + R.P := fun n => by ring
    have hblk_lt : ∀ {j t : ℕ}, c₀ + (j + 2) * R.P ≤ L → t < R.P →
        c₀ + (j + 1) * R.P + t < L := fun {j _} hj ht => by have := hP_step2 j; omega
    have hblk_succ_lt : ∀ {j t : ℕ}, c₀ + (j + 2) * R.P ≤ L → t + 1 < R.P →
        c₀ + (j + 1) * R.P + t + 1 < L := fun {j _} hj ht => by have := hP_step2 j; omega
    have hblk_ge : ∀ (j : ℕ), c₀ + R.P ≤ c₀ + (j + 1) * R.P := fun j => by
      have := hP_step1 j; omega
    have hblk_mono : ∀ {j : ℕ}, c₀ + (j + 3) * R.P ≤ L → c₀ + (j + 2) * R.P ≤ L :=
      fun {j} hj => by have := hP_step3 j; omega
    have hblk_zero : ∀ {j : ℕ}, c₀ + (j + 2) * R.P ≤ L → c₀ + (0 + 2) * R.P ≤ L := by
      intro j hj
      have : 2 * R.P ≤ (j + 2) * R.P := Nat.mul_le_mul_right R.P (by omega)
      omega
    have hact_band : ∀ (m : ℕ) (hm : rBand m < L) (c : Fin L), c₀ ≤ c.val →
        R.isActiveRow (liftState (wT (⟨rBand m, hm⟩, c))) = true := by
      intro m hm c hc
      have h := (hrig ⟨rBand m, hm⟩ c (by dsimp [rBand]; omega) hc).1
      rw [h]
      have hsub : rBand m - r₀ = (R.V - 1) + R.V * m := by dsimp [rBand]; ring_nf; omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : R.V - 1 < R.V)]
      simp
    -- Helper: vertical bit update from `rBand m` to `rBand (m + 1)`.
    have hbit_band_step : ∀ (m : ℕ) (hm : rBand (m + 1) < L) (c : Fin L), c₀ ≤ c.val →
        liftBit (wT (⟨rBand (m + 1), hm⟩, c)) =
          xor (liftBit (wT (⟨rBand m, by have := hrBand_mono m; omega⟩, c)))
              (liftCar (wT (⟨rBand m, by have := hrBand_mono m; omega⟩, c))) := by
      intro m hm c hc
      have hm0 : rBand m < L := by have := hrBand_mono m; omega
      have hstep0 := hwTV ⟨rBand m, hm0⟩ c (by have := hrBand_mono m; dsimp; omega)
      simp only [liftRawAdjV, Bool.and_eq_true] at hstep0
      have hact0 := hact_band m hm0 c hc
      have hbit0 := hstep0.2
      simp only [hact0, ↓reduceIte, decide_eq_true_eq] at hbit0
      have hbase_eq : rBand m + 1 = r₀ + (m + 1) * R.V := hrBand_succ_eq m
      -- Copy unchanged across `R.V - 1` inactive rows from `r₀ + (m + 1) * R.V` to `rBand (m + 1)`.
      have hcopy : ∀ (s : ℕ) (hs : s ≤ R.V - 1),
          liftBit (wT (⟨r₀ + (m + 1) * R.V + s, by dsimp [rBand] at hm; omega⟩, c)) =
            liftBit (wT (⟨r₀ + (m + 1) * R.V, by dsimp [rBand] at hm; omega⟩, c)) := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s ih =>
          intro hs
          have hst := hwTV ⟨r₀ + (m + 1) * R.V + s, by dsimp [rBand] at hm; omega⟩ c
            (by dsimp [rBand] at hm ⊢; omega)
          simp only [liftRawAdjV, Bool.and_eq_true] at hst
          have hact_s := (hrig ⟨r₀ + (m + 1) * R.V + s, by dsimp [rBand] at hm; omega⟩ c
            (by dsimp; omega) hc).1
          have hsub : r₀ + (m + 1) * R.V + s - r₀ = s + R.V * (m + 1) := by ring_nf; omega
          have hfalse : R.isActiveRow (liftState (wT (⟨r₀ + (m + 1) * R.V + s,
              by dsimp [rBand] at hm; omega⟩, c))) = false := by
            rw [hact_s, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : s < R.V)]
            exact decide_eq_false (by omega)
          have hb := hst.2
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb
          have heq_idx : (⟨r₀ + (m + 1) * R.V + s + 1, by dsimp [rBand] at hm; omega⟩ : Fin L) =
              ⟨r₀ + (m + 1) * R.V + (s + 1), by dsimp [rBand] at hm; omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx] at hb
          rw [hb, ih (by omega)]
      have hlast := hcopy (R.V - 1) le_rfl
      have heq1 : (⟨r₀ + (m + 1) * R.V + (R.V - 1), by dsimp [rBand] at hm; omega⟩ : Fin L) =
          ⟨rBand (m + 1), hm⟩ := Fin.ext rfl
      have heq2 : (⟨r₀ + (m + 1) * R.V, by dsimp [rBand] at hm; omega⟩ : Fin L) =
          ⟨rBand m + 1, by have := hrBand_mono m; omega⟩ := Fin.ext hbase_eq.symm
      rw [heq1, heq2] at hlast
      rw [hlast, hbit0]
    -- Carry characterization inside any complete block `j` (`[c₀ + (j+1)*P, c₀ + (j+2)*P)`).
    have hcarry_blk : ∀ (j m : ℕ) (hj : c₀ + (j + 2) * R.P ≤ L) (hm : rBand m < L) (t : Fin R.P),
        liftCar (wT (⟨rBand m, hm⟩, ⟨c₀ + (j + 1) * R.P + t.val, hblk_lt hj t.isLt⟩)) = true ↔
          ∀ u : Fin R.P, u.val < t.val →
            liftBit (wT (⟨rBand m, hm⟩, ⟨c₀ + (j + 1) * R.P + u.val, hblk_lt hj u.isLt⟩)) = true := by
      intro j m hj hm
      have haux : ∀ (t : ℕ) (ht : t < R.P),
          liftCar (wT (⟨rBand m, hm⟩, ⟨c₀ + (j + 1) * R.P + t, hblk_lt hj ht⟩)) = true ↔
            ∀ u : Fin R.P, u.val < t →
              liftBit (wT (⟨rBand m, hm⟩, ⟨c₀ + (j + 1) * R.P + u.val, hblk_lt hj u.isLt⟩)) = true := by
        intro t
        induction t with
        | zero =>
          intro ht
          -- Column `c_prev = c₀ + (j + 1) * R.P - 1` has `isEndCol = true`, forcing `liftCar = true` at `t = 0`.
          have hge := hblk_ge j
          have hlt0 := hblk_lt hj ht
          let cPrev : Fin L := ⟨c₀ + (j + 1) * R.P - 1, by omega⟩
          have hcPrev_ge : c₀ ≤ cPrev.val := by dsimp [cPrev]; omega
          have hcPrev_succ : cPrev.val + 1 < L := by dsimp [cPrev]; omega
          have hstep := hwTH ⟨rBand m, hm⟩ cPrev hcPrev_succ
          simp only [liftRawAdjH, Bool.and_eq_true] at hstep
          have ha1 := hact_band m hm cPrev hcPrev_ge
          have ha2 := hact_band m hm ⟨cPrev.val + 1, hcPrev_succ⟩ (by dsimp [cPrev]; omega)
          have hend1 : R.isEndCol (liftState (wT (⟨rBand m, hm⟩, cPrev))) = true := by
            have h := (hrig ⟨rBand m, hm⟩ cPrev (by dsimp [rBand]; omega) hcPrev_ge).2
            rw [h]
            have hsub : cPrev.val - c₀ = (R.P - 1) + R.P * j := by
              dsimp [cPrev]
              have := hP_step1 j
              omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : R.P - 1 < R.P)]
            simp
          have hcar := hstep.2
          simp only [ha1, ha2, and_self, ↓reduceIte, hend1, Bool.and_eq_true,
            decide_eq_true_eq] at hcar
          have heq_idx : (⟨cPrev.val + 1, hcPrev_succ⟩ : Fin L) =
              ⟨c₀ + (j + 1) * R.P + 0, hblk_lt hj ht⟩ := Fin.ext (by dsimp [cPrev]; omega)
          rw [heq_idx] at hcar
          rw [hcar.1]; simp
        | succ t ih =>
          intro ht
          let cCur : Fin L := ⟨c₀ + (j + 1) * R.P + t, hblk_lt hj (by omega)⟩
          have hcCur_succ : cCur.val + 1 < L := by dsimp [cCur]; exact hblk_succ_lt hj ht
          have hstep := hwTH ⟨rBand m, hm⟩ cCur hcCur_succ
          simp only [liftRawAdjH, Bool.and_eq_true] at hstep
          have ha1 := hact_band m hm cCur (by dsimp [cCur]; omega)
          have ha2 := hact_band m hm ⟨cCur.val + 1, hcCur_succ⟩ (by dsimp [cCur]; omega)
          have hnotend : R.isEndCol (liftState (wT (⟨rBand m, hm⟩, cCur))) = false := by
            have h := (hrig ⟨rBand m, hm⟩ cCur (by dsimp [rBand]; omega) (by dsimp [cCur]; omega)).2
            rw [h]
            have hsub : cCur.val - c₀ = t + R.P * (j + 1) := by dsimp [cCur]; ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t < R.P)]
            exact decide_eq_false (by omega)
          have hcar := hstep.2
          simp only [ha1, ha2, and_self, ↓reduceIte, hnotend, Bool.false_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at hcar
          have heq_idx : (⟨cCur.val + 1, hcCur_succ⟩ : Fin L) =
              ⟨c₀ + (j + 1) * R.P + (t + 1), hblk_lt hj ht⟩ := Fin.ext (by dsimp [cCur]; omega)
          rw [heq_idx] at hcar
          rw [hcar.1, Bool.and_eq_true, ih (by omega)]
          constructor
          · rintro ⟨hbt, hall⟩ u hu
            by_cases hut : u.val = t
            · have heu : (⟨c₀ + (j + 1) * R.P + u.val, hblk_lt hj u.isLt⟩ : Fin L) = cCur :=
                Fin.ext (by dsimp [cCur]; omega)
              rw [heu]; exact hbt
            · exact hall u (by omega)
          · intro hall
            refine ⟨hall ⟨t, by omega⟩ (by simp), fun u hu => hall u (by omega)⟩
      intro t; exact haux t.val t.isLt
    -- Block counter value `Y j m` (well-defined when block `j` and band `m` lie inside `[0, L)`).
    let Y (j m : ℕ) (hj : c₀ + (j + 2) * R.P ≤ L) (hm : rBand m < L) : ℕ :=
      bitsToNat fun t : Fin R.P => liftBit (wT (⟨rBand m, hm⟩, ⟨c₀ + (j + 1) * R.P + t.val, hblk_lt hj t.isLt⟩))
    have hY_step : ∀ (j m : ℕ) (hj : c₀ + (j + 2) * R.P ≤ L) (hm : rBand (m + 1) < L),
        Y j (m + 1) hj hm = (Y j m hj (by have := hrBand_mono m; omega) + 1) % 2 ^ R.P := by
      intro j m hj hm
      have hm0 : rBand m < L := by have := hrBand_mono m; omega
      exact bitsToNat_succ_mod _ _ _ (hcarry_blk j m hj hm0)
        (fun t => hbit_band_step m hm ⟨c₀ + (j + 1) * R.P + t.val, hblk_lt hj t.isLt⟩ (by dsimp; omega))
    have hY_add : ∀ (j m : ℕ) (hj : c₀ + (j + 2) * R.P ≤ L) (hm : rBand m < L),
        Y j m hj hm = (Y j 0 hj hband0 + m) % 2 ^ R.P := by
      intro j m
      induction m with
      | zero =>
        intro hj hm
        simpa using (Nat.mod_eq_of_lt (bitsToNat_lt _)).symm
      | succ m ih =>
        intro hj hm
        rw [hY_step j m hj hm, ih hj (by have := hrBand_mono m; omega),
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    -- Horizontal alignment: `Y (j + 1) 0 = Y j 0` whenever block `j + 1` fits in `[0, L)`.
    have hY_align : ∀ (j : ℕ) (hj1 : c₀ + (j + 3) * R.P ≤ L),
        Y (j + 1) 0 hj1 hband0 = Y j 0 (hblk_mono hj1) hband0 := by
      intro j hj1
      have hj0 : c₀ + (j + 2) * R.P ≤ L := hblk_mono hj1
      let y0 := Y j 0 hj0 hband0
      have hy0_lt : y0 < 2 ^ R.P := bitsToNat_lt _
      let mStar := (2 ^ R.P - 1 + 2 ^ R.P - y0) % 2 ^ R.P
      have hmStar_lt : mStar < 2 ^ R.P := Nat.mod_lt _ hpow_pos
      have hmStar_band : rBand mStar < L := by
        dsimp [rBand]
        have hmul : (mStar + 1) * R.V ≤ 2 ^ R.P * R.V := Nat.mul_le_mul_right R.V hmStar_lt
        have hmul' : mStar * R.V + (R.V - 1) < 2 ^ R.P * R.V := by
          have : (mStar + 1) * R.V = mStar * R.V + R.V := by ring
          omega
        have hcomm : 2 ^ R.P * R.V = R.V * 2 ^ R.P := Nat.mul_comm _ _
        omega
      have hY_top : Y j mStar hj0 hmStar_band = 2 ^ R.P - 1 := by
        rw [hY_add j mStar hj0 hmStar_band]
        change (y0 + (2 ^ R.P - 1 + 2 ^ R.P - y0) % 2 ^ R.P) % 2 ^ R.P = 2 ^ R.P - 1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : y0 + (2 ^ R.P - 1 + 2 ^ R.P - y0) = (2 ^ R.P - 1) + 2 ^ R.P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 ^ R.P - 1 < 2 ^ R.P)]
      have hall_j : ∀ t : Fin R.P,
          liftBit (wT (⟨rBand mStar, hmStar_band⟩, ⟨c₀ + (j + 1) * R.P + t.val, hblk_lt hj0 t.isLt⟩)) = true :=
        (bitsToNat_eq_pred_iff _).mp hY_top
      -- At the last column of block `j`, `liftBit && liftCar = true` and `isEndCol = true`,
      -- forcing `liftMark = true` across ALL of block `j + 1` in row `rBand mStar`!
      have hmark_blk : ∀ (t : ℕ) (ht : t < R.P),
          liftMark (wT (⟨rBand mStar, hmStar_band⟩, ⟨c₀ + (j + 2) * R.P + t, hblk_lt hj1 ht⟩)) = true := by
        intro t
        induction t with
        | zero =>
          intro ht
          let top : Fin R.P := ⟨R.P - 1, by omega⟩
          let cEnd : Fin L := ⟨c₀ + (j + 1) * R.P + top.val, hblk_lt hj0 top.isLt⟩
          have hcEnd_succ : cEnd.val + 1 < L := by
            dsimp [cEnd, top]
            have := hP_step2 j; have := hP_step3 j; omega
          have hstep := hwTH ⟨rBand mStar, hmStar_band⟩ cEnd hcEnd_succ
          simp only [liftRawAdjH, Bool.and_eq_true] at hstep
          have ha1 := hact_band mStar hmStar_band cEnd (by dsimp [cEnd]; omega)
          have ha2 := hact_band mStar hmStar_band ⟨cEnd.val + 1, hcEnd_succ⟩ (by dsimp [cEnd]; omega)
          have hend1 : R.isEndCol (liftState (wT (⟨rBand mStar, hmStar_band⟩, cEnd))) = true := by
            have h := (hrig ⟨rBand mStar, hmStar_band⟩ cEnd (by dsimp [rBand]; omega)
              (by dsimp [cEnd]; omega)).2
            rw [h]
            have hsub : cEnd.val - c₀ = (R.P - 1) + R.P * (j + 1) := by
              dsimp [cEnd, top]; ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : R.P - 1 < R.P)]
            simp
          have hbt : liftBit (wT (⟨rBand mStar, hmStar_band⟩, cEnd)) = true := hall_j top
          have hct : liftCar (wT (⟨rBand mStar, hmStar_band⟩, cEnd)) = true :=
            (hcarry_blk j mStar hj0 hmStar_band top).mpr fun u _ => hall_j u
          have hm_eq := hstep.2
          simp only [ha1, ha2, and_self, ↓reduceIte, hend1, hbt, hct, Bool.and_eq_true,
            decide_eq_true_eq] at hm_eq
          have heq_idx : (⟨cEnd.val + 1, hcEnd_succ⟩ : Fin L) =
              ⟨c₀ + (j + 2) * R.P + 0, hblk_lt hj1 ht⟩ := by
            apply Fin.ext; dsimp [cEnd, top]
            have := hP_step2 j
            omega
          rw [heq_idx] at hm_eq
          exact hm_eq.2
        | succ t ih =>
          intro ht
          let cCur : Fin L := ⟨c₀ + (j + 2) * R.P + t, hblk_lt hj1 (by omega)⟩
          have hcCur_succ : cCur.val + 1 < L := by dsimp [cCur]; exact hblk_succ_lt hj1 ht
          have hstep := hwTH ⟨rBand mStar, hmStar_band⟩ cCur hcCur_succ
          simp only [liftRawAdjH, Bool.and_eq_true] at hstep
          have ha1 := hact_band mStar hmStar_band cCur (by dsimp [cCur]; omega)
          have ha2 := hact_band mStar hmStar_band ⟨cCur.val + 1, hcCur_succ⟩
            (by dsimp [cCur]; omega)
          have hnotend : R.isEndCol (liftState (wT (⟨rBand mStar, hmStar_band⟩, cCur))) = false := by
            have h := (hrig ⟨rBand mStar, hmStar_band⟩ cCur (by dsimp [rBand]; omega)
              (by dsimp [cCur]; omega)).2
            rw [h]
            have hsub : cCur.val - c₀ = t + R.P * (j + 2) := by dsimp [cCur]; ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t < R.P)]
            exact decide_eq_false (by omega)
          have hm_eq := hstep.2
          simp only [ha1, ha2, and_self, ↓reduceIte, hnotend, Bool.false_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at hm_eq
          have heq_idx : (⟨cCur.val + 1, hcCur_succ⟩ : Fin L) =
              ⟨c₀ + (j + 2) * R.P + (t + 1), hblk_lt hj1 ht⟩ := Fin.ext (by dsimp [cCur]; omega)
          rw [heq_idx] at hm_eq
          rw [hm_eq.2, ih (by omega)]
      -- `liftValid` + `isActiveRow = true` + `liftMark = true` forces `liftBit = true` on block `j + 1`!
      have hY_next_top : Y (j + 1) mStar hj1 hmStar_band = 2 ^ R.P - 1 := by
        refine (bitsToNat_eq_pred_iff _).mpr fun t => ?_
        have hv := hval (⟨rBand mStar, hmStar_band⟩, ⟨c₀ + (j + 2) * R.P + t.val, hblk_lt hj1 t.isLt⟩)
        have ha := hact_band mStar hmStar_band ⟨c₀ + (j + 2) * R.P + t.val, hblk_lt hj1 t.isLt⟩ (by dsimp; omega)
        have hmk := hmark_blk t.val t.isLt
        simp only [liftValid, ha, hmk, Bool.true_and] at hv
        cases hb : liftBit (wT (⟨rBand mStar, hmStar_band⟩, ⟨c₀ + (j + 2) * R.P + t.val, hblk_lt hj1 t.isLt⟩))
        · simp [hb] at hv
        · rfl
      have heq_mod : (Y (j + 1) 0 hj1 hband0 + mStar) % 2 ^ R.P = (Y j 0 hj0 hband0 + mStar) % 2 ^ R.P := by
        rw [← hY_add (j + 1) mStar hj1 hmStar_band, ← hY_add j mStar hj0 hmStar_band,
          hY_next_top, hY_top]
      exact eq_of_add_mod_eq (bitsToNat_lt _) (bitsToNat_lt _) heq_mod
    -- By induction on `j`, every complete block `j` has the exact same `Y j 0 = Y 0 0`!
    have hY_eq_zero : ∀ (j : ℕ) (hj : c₀ + (j + 2) * R.P ≤ L),
        Y j 0 hj hband0 = Y 0 0 (hblk_zero hj) hband0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [hY_align j hj, ih (hblk_mono hj)]
    -- Now characterize `liftMark` on EVERY active row `rBand m` and EVERY column `c ≥ c₀ + 2 * R.P`!
    have hj0_le : c₀ + (0 + 2) * R.P ≤ L := by omega
    let yBase := Y 0 0 hj0_le hband0
    have hyBase_lt : yBase < 2 ^ R.P := bitsToNat_lt _
    have hmark_char : ∀ (m : ℕ) (hm : rBand m < L) (c : Fin L), c₀ + 2 * R.P ≤ c.val →
        liftMark (wT (⟨rBand m, hm⟩, c)) = decide ((yBase + m) % 2 ^ R.P = 2 ^ R.P - 1) := by
      intro m hm c hc
      have hc_lt := c.isLt
      let j := (c.val - c₀) / R.P - 2
      have hdiv_ge : 2 ≤ (c.val - c₀) / R.P := by
        have h1 : 2 * R.P ≤ c.val - c₀ := by omega
        calc 2 = 2 * R.P / R.P := (Nat.mul_div_left 2 (by omega)).symm
          _ ≤ (c.val - c₀) / R.P := Nat.div_le_div_right h1
      have hrem_lt : (c.val - c₀) % R.P < R.P := Nat.mod_lt _ (by omega)
      have hc_eq : c.val = c₀ + (j + 2) * R.P + (c.val - c₀) % R.P := by
        have hdm : R.P * ((c.val - c₀) / R.P) + (c.val - c₀) % R.P = c.val - c₀ :=
          Nat.div_add_mod (c.val - c₀) R.P
        have hj_eq : j + 2 = (c.val - c₀) / R.P := by dsimp [j]; omega
        rw [hj_eq, Nat.mul_comm]; omega
      have hj_le : c₀ + (j + 2) * R.P ≤ L := by omega
      -- Propagate `liftMark` from `c₀ + (j + 2) * R.P` across `(c.val - c₀) % R.P` steps.
      have hprop : ∀ (s : ℕ) (hs : s ≤ (c.val - c₀) % R.P),
          liftMark (wT (⟨rBand m, hm⟩, ⟨c₀ + (j + 2) * R.P + s, by omega⟩)) =
            decide ((yBase + m) % 2 ^ R.P = 2 ^ R.P - 1) := by
        intro s
        induction s with
        | zero =>
          intro _
          let top : Fin R.P := ⟨R.P - 1, by omega⟩
          let cEnd : Fin L := ⟨c₀ + (j + 1) * R.P + top.val, hblk_lt hj_le top.isLt⟩
          have hcEnd_succ : cEnd.val + 1 < L := by
            dsimp [cEnd, top]; have := hP_step2 j; omega
          have hstep := hwTH ⟨rBand m, hm⟩ cEnd hcEnd_succ
          simp only [liftRawAdjH, Bool.and_eq_true] at hstep
          have ha1 := hact_band m hm cEnd (by dsimp [cEnd]; omega)
          have ha2 := hact_band m hm ⟨cEnd.val + 1, hcEnd_succ⟩ (by dsimp [cEnd]; omega)
          have hend1 : R.isEndCol (liftState (wT (⟨rBand m, hm⟩, cEnd))) = true := by
            have h := (hrig ⟨rBand m, hm⟩ cEnd (by dsimp [rBand]; omega) (by dsimp [cEnd]; omega)).2
            rw [h]
            have hsub : cEnd.val - c₀ = (R.P - 1) + R.P * (j + 1) := by
              dsimp [cEnd, top]; ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : R.P - 1 < R.P)]
            simp
          have hm_eq := hstep.2
          simp only [ha1, ha2, and_self, ↓reduceIte, hend1, Bool.and_eq_true,
            decide_eq_true_eq] at hm_eq
          have heq_idx : (⟨cEnd.val + 1, hcEnd_succ⟩ : Fin L) =
              ⟨c₀ + (j + 2) * R.P + 0, by omega⟩ := by
            apply Fin.ext; dsimp [cEnd, top]
            have := hP_step2 j
            omega
          rw [heq_idx] at hm_eq
          rw [hm_eq.2]
          have hY_val : Y j m hj_le hm = (yBase + m) % 2 ^ R.P := by
            rw [hY_add j m hj_le hm, hY_eq_zero j hj_le]
          have hiff : (liftBit (wT (⟨rBand m, hm⟩, cEnd)) &&
              liftCar (wT (⟨rBand m, hm⟩, cEnd))) = true ↔ (yBase + m) % 2 ^ R.P = 2 ^ R.P - 1 := by
            rw [← hY_val, bitsToNat_eq_pred_iff, Bool.and_eq_true, hcarry_blk j m hj_le hm top]
            constructor
            · rintro ⟨hbt, hall⟩ u
              by_cases hu : u.val = R.P - 1
              · have heu : u = top := Fin.ext hu
                rw [heu]; exact hbt
              · exact hall u (by have := u.isLt; dsimp [top]; omega)
            · intro hall
              exact ⟨hall top, fun u _ => hall u⟩
          cases hbc : liftBit (wT (⟨rBand m, hm⟩, cEnd)) && liftCar (wT (⟨rBand m, hm⟩, cEnd)) with
          | true => simp [hiff.mp hbc]
          | false =>
            have hne : (yBase + m) % 2 ^ R.P ≠ 2 ^ R.P - 1 := fun h => by
              have ht := hiff.mpr h; rw [hbc] at ht; exact Bool.noConfusion ht
            simp [hne]
        | succ s ih =>
          intro hs
          let cCur : Fin L := ⟨c₀ + (j + 2) * R.P + s, by omega⟩
          have hcCur_succ : cCur.val + 1 < L := by dsimp [cCur]; omega
          have hstep := hwTH ⟨rBand m, hm⟩ cCur hcCur_succ
          simp only [liftRawAdjH, Bool.and_eq_true] at hstep
          have ha1 := hact_band m hm cCur (by dsimp [cCur]; omega)
          have ha2 := hact_band m hm ⟨cCur.val + 1, hcCur_succ⟩ (by dsimp [cCur]; omega)
          have hnotend : R.isEndCol (liftState (wT (⟨rBand m, hm⟩, cCur))) = false := by
            have h := (hrig ⟨rBand m, hm⟩ cCur (by dsimp [rBand]; omega) (by dsimp [cCur]; omega)).2
            rw [h]
            have hsub : cCur.val - c₀ = s + R.P * (j + 2) := by dsimp [cCur]; ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : s < R.P)]
            exact decide_eq_false (by omega)
          have hm_eq := hstep.2
          simp only [ha1, ha2, and_self, ↓reduceIte, hnotend, Bool.false_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at hm_eq
          have heq_idx : (⟨cCur.val + 1, hcCur_succ⟩ : Fin L) =
              ⟨c₀ + (j + 2) * R.P + (s + 1), by omega⟩ := Fin.ext (by dsimp [cCur]; omega)
          rw [heq_idx] at hm_eq
          rw [hm_eq.2, ih (by omega)]
      have hfinal := hprop ((c.val - c₀) % R.P) le_rfl
      have heq_c : (⟨c₀ + (j + 2) * R.P + (c.val - c₀) % R.P, by omega⟩ : Fin L) = c :=
        Fin.ext hc_eq.symm
      rw [heq_c] at hfinal
      exact hfinal
    -- Finally, shift `r₀` to `r₀' = r₀ + m₀ * R.V` where `(yBase + m₀) % 2^R.P = 0`, and transpose back!
    let m₀ := (2 ^ R.P - yBase) % 2 ^ R.P
    have hm₀_lt : m₀ < 2 ^ R.P := Nat.mod_lt _ hpow_pos
    have hm₀_zero : (yBase + m₀) % 2 ^ R.P = 0 := by
      dsimp [m₀]
      by_cases h0 : yBase = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ R.P - yBase < 2 ^ R.P)]
        have : yBase + (2 ^ R.P - yBase) = 2 ^ R.P := by omega
        rw [this, Nat.mod_self]
    let r₀' := r₀ + m₀ * R.V
    have hr₀'_le : r₀' ≤ R.rb + R.V * 2 ^ R.P := by
      have : m₀ * R.V ≤ R.V * 2 ^ R.P := by
        rw [Nat.mul_comm R.V]; exact Nat.mul_le_mul_right R.V (le_of_lt hm₀_lt)
      omega
    refine ⟨c₀ + 2 * R.P, r₀', by omega, hr₀'_le, fun r c hr hc => ?_⟩
    -- Remember `w (r, c) = wT (c, r)`!
    have hrig_cr := hrig c r (by dsimp [r₀'] at hc; omega) (by omega)
    constructor
    · -- `isActiveRow (w (r, c)) = R.isEndCol (liftState (wT (c, r)))`
      change R.isEndCol (liftState (wT (c, r))) = decide ((r.val - (c₀ + 2 * R.P)) % R.P = R.P - 1)
      rw [hrig_cr.2]
      have hsub : r.val - c₀ = (r.val - (c₀ + 2 * R.P)) + R.P * 2 := by omega
      rw [hsub, Nat.add_mul_mod_self_left]
    · -- `isEndCol (w (r, c)) = R.isActiveRow (liftState (wT (c, r))) && liftMark (wT (c, r))`
      change (R.isActiveRow (liftState (wT (c, r))) && liftMark (wT (c, r))) =
        decide ((c.val - r₀') % (R.V * 2 ^ R.P) = R.V * 2 ^ R.P - 1)
      have hsub_c : c.val - r₀ = (c.val - r₀') + R.V * m₀ := by dsimp [r₀']; ring_nf; omega
      have hact_c : R.isActiveRow (liftState (wT (c, r))) = decide ((c.val - r₀') % R.V = R.V - 1) := by
        rw [hrig_cr.1, hsub_c, Nat.add_mul_mod_self_left]
      rw [hact_c]
      by_cases hmodV : (c.val - r₀') % R.V = R.V - 1
      · simp only [hmodV, decide_true, Bool.true_and]
        let q := (c.val - r₀') / R.V
        have hc_band : c.val = rBand (m₀ + q) := by
          have hdm : R.V * q + (c.val - r₀') % R.V = c.val - r₀' := Nat.div_add_mod (c.val - r₀') R.V
          dsimp [rBand, r₀'] at hc ⊢
          have : (m₀ + q) * R.V = m₀ * R.V + R.V * q := by ring
          omega
        have hband_lt : rBand (m₀ + q) < L := by rw [← hc_band]; exact c.isLt
        have heq_c : c = ⟨rBand (m₀ + q), hband_lt⟩ := Fin.ext hc_band
        have hmk := hmark_char (m₀ + q) hband_lt r hr
        rw [← heq_c] at hmk
        rw [hmk]
        have hsum_q : (yBase + (m₀ + q)) % 2 ^ R.P = q % 2 ^ R.P := by
          rw [← Nat.add_assoc, Nat.add_mod, hm₀_zero, zero_add, Nat.mod_mod]
        rw [hsum_q]
        have hiff := mod_mul_eq_pred_iff (c.val - r₀') R.V (2 ^ R.P) hV_ge (by omega)
        cases hq : decide (q % 2 ^ R.P = 2 ^ R.P - 1) with
        | true =>
          have ht := hiff.mpr ⟨hmodV, of_decide_eq_true hq⟩
          simp [ht]
        | false =>
          have hf : (c.val - r₀') % (R.V * 2 ^ R.P) ≠ R.V * 2 ^ R.P - 1 := by
            intro h
            have h2 := (hiff.mp h).2
            rw [decide_eq_true h2] at hq; exact Bool.noConfusion hq
          simp [hf]
      · simp only [hmodV, decide_false, Bool.false_and]
        have hiff := mod_mul_eq_pred_iff (c.val - r₀') R.V (2 ^ R.P) hV_ge (by omega)
        have hf : (c.val - r₀') % (R.V * 2 ^ R.P) ≠ R.V * 2 ^ R.P - 1 :=
          fun h => hmodV (hiff.mp h).1
        simp [hf]

/-! #### Halting Binary Counter on Any `Ruler2D` (`d' = 4 * R.d`, `L_FF = R.V * 2^R.P`) -/

def haltEnc (d : ℕ) (s : Fin d) (b δ : Bool) : Fin (4 * d) :=
  ⟨(s.val * 2 + bitVal b) * 2 + bitVal δ, by
    have := s.isLt; cases b <;> cases δ <;> simp [bitVal] <;> omega⟩

def haltState {d : ℕ} (x : Fin (4 * d)) : Fin d :=
  ⟨x.val / 4, by have := x.isLt; omega⟩

def haltBit {d : ℕ} (x : Fin (4 * d)) : Bool :=
  decide ((x.val / 2) % 2 = 1)

def haltCar {d : ℕ} (x : Fin (4 * d)) : Bool :=
  decide (x.val % 2 = 1)

lemma haltState_enc {d : ℕ} (s : Fin d) (b δ : Bool) :
    haltState (haltEnc d s b δ) = s := by
  ext; simp only [haltState, haltEnc]; cases b <;> cases δ <;> simp [bitVal] <;> omega

lemma haltBit_enc {d : ℕ} (s : Fin d) (b δ : Bool) :
    haltBit (haltEnc d s b δ) = b := by
  simp only [haltBit, haltEnc]; cases b <;> cases δ <;> simp [bitVal] <;> omega

lemma haltCar_enc {d : ℕ} (s : Fin d) (b δ : Bool) :
    haltCar (haltEnc d s b δ) = δ := by
  simp only [haltCar, haltEnc]; cases b <;> cases δ <;> simp [bitVal]

def haltAdjH (R : Ruler2D) (x₁ x₂ : Fin (4 * R.d)) : Bool :=
  R.adjH (haltState x₁) (haltState x₂) &&
  (if R.isActiveRow (haltState x₁) && R.isActiveRow (haltState x₂) then
    if R.isEndCol (haltState x₁) then
      decide (haltCar x₂ = true)
    else
      decide (haltCar x₂ = (haltBit x₁ && haltCar x₁))
  else true)

def haltAdjV (R : Ruler2D) (x₁ x₂ : Fin (4 * R.d)) : Bool :=
  R.adjV (haltState x₁) (haltState x₂) &&
  (if R.isActiveRow (haltState x₁) then
    !(R.isEndCol (haltState x₁) && haltBit x₁ && haltCar x₁) &&
    decide (haltBit x₂ = xor (haltBit x₁) (haltCar x₁))
  else
    decide (haltBit x₂ = haltBit x₁))

/-- **Halting Counter Lower Bound**: FF on `(R.V * 2^R.P) × (R.V * 2^R.P)`. -/
theorem isFF2DOpenQ_haltCounter (R : Ruler2D) :
    IsFF2DOpenQ (diagOpQ (haltAdjH R)) (diagOpQ (haltAdjV R)) (R.V * 2 ^ R.P) := by
  rw [isFF2DOpenQ_diag_iff]
  have hP := R.hP
  have hV := R.hV
  let L := R.V * 2 ^ R.P
  let w : Fin L × Fin L → Fin (4 * R.d) := fun ⟨r, c⟩ =>
    let m := r.val / R.V
    let bp := c.val % R.P
    haltEnc R.d (R.tile r.val c.val) (natBit m bp) (natCarry m bp)
  refine ⟨w, fun r c hc => ?_, fun r c hr => ?_⟩
  · simp only [haltAdjH, w, haltState_enc, haltBit_enc, haltCar_enc, R.tile_adjH,
      R.tile_active, R.tile_end, Bool.true_and]
    split_ifs with hact hend
    · have htop : c.val % R.P = R.P - 1 := of_decide_eq_true hend
      have hnext : (c.val + 1) % R.P = 0 := by
        rw [Nat.add_mod, htop]
        have : R.P - 1 + 1 % R.P = R.P := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [this, Nat.mod_self]
      rw [hnext, natCarry_zero]; rfl
    · have hne : c.val % R.P ≠ R.P - 1 := fun h => hend (decide_eq_true h)
      have hnext : (c.val + 1) % R.P = c.val % R.P + 1 := by
        have hdm : R.P * (c.val / R.P) + c.val % R.P = c.val := Nat.div_add_mod c.val R.P
        have hlt : c.val % R.P + 1 < R.P := by
          have := Nat.mod_lt c.val (by omega : 0 < R.P); omega
        have heq : c.val + 1 = (c.val % R.P + 1) + R.P * (c.val / R.P) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hnext, natCarry_succ]; simp
    · rfl
  · simp only [haltAdjV, w, haltState_enc, haltBit_enc, haltCar_enc, R.tile_adjV,
      R.tile_active, R.tile_end, Bool.true_and]
    split_ifs with hact
    · have hmod : r.val % R.V = R.V - 1 := of_decide_eq_true hact
      have hdiv : (r.val + 1) / R.V = r.val / R.V + 1 := by
        have hdm : R.V * (r.val / R.V) + r.val % R.V = r.val := Nat.div_add_mod r.val R.V
        have heq : r.val + 1 = R.V * (r.val / R.V + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [heq, Nat.mul_div_right _ (by omega)]
      rw [hdiv, natBit_succ]
      simp only [decide_true, Bool.and_true]
      by_cases htop : c.val % R.P = R.P - 1
      · rw [htop]
        simp only [decide_true, Bool.true_and]
        have hm_lt : r.val / R.V < 2 ^ R.P := by
          have h1 : r.val < R.V * 2 ^ R.P := r.isLt
          exact Nat.div_lt_of_lt_mul h1
        rw [natBit_and_natCarry_top (r.val / R.V) R.P (by omega) hm_lt]
        have hne : r.val / R.V ≠ 2 ^ R.P - 1 := by
          intro heq
          have hdm : R.V * (r.val / R.V) + r.val % R.V = r.val := Nat.div_add_mod r.val R.V
          rw [heq, hmod] at hdm
          have htop_r : R.V * (2 ^ R.P - 1) + (R.V - 1) + 1 = R.V * 2 ^ R.P := by
            have hpow : 1 ≤ 2 ^ R.P := Nat.one_le_pow R.P 2 (by omega)
            have h1 : R.V * (2 ^ R.P - 1) + R.V = R.V * 2 ^ R.P := by
              rw [← Nat.mul_succ]; congr 1; omega
            omega
          omega
        simp [hne]
      · simp [htop]
    · have hne : r.val % R.V ≠ R.V - 1 := fun h => hact (decide_eq_true h)
      have hlt : r.val % R.V + 1 < R.V := by have := Nat.mod_lt r.val (by omega : 0 < R.V); omega
      have hdiv : (r.val + 1) / R.V = r.val / R.V := by
        have hdm : R.V * (r.val / R.V) + r.val % R.V = r.val := Nat.div_add_mod r.val R.V
        have heq : r.val + 1 = (r.val % R.V + 1) + R.V * (r.val / R.V) := by omega
        rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
      simp [hdiv]

/-- Explicit finite frustration bound for `haltCounter R`. -/
def haltFrustSize (R : Ruler2D) : ℕ :=
  max R.Lmin (max (R.rb + R.V * 2 ^ R.P + 1) (R.cb + 2 * R.P))

/-- **Halting Counter Frustration Upper Bound**: Frustrated at `haltFrustSize R`. -/
theorem not_isFF2DOpenQ_haltCounter (R : Ruler2D) :
    ¬ IsFF2DOpenQ (diagOpQ (haltAdjH R)) (diagOpQ (haltAdjV R)) (haltFrustSize R) := by
  rw [isFF2DOpenQ_diag_iff]
  rintro ⟨w, hH, hV⟩
  let L := haltFrustSize R
  have hL_R : R.Lmin ≤ L := le_max_left _ _
  have hL_rb : R.rb + R.V * 2 ^ R.P + 1 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_cb : R.cb + 2 * R.P ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hP := R.hP
  have hV_ge := R.hV
  have hpow_pos : 0 < 2 ^ R.P := Nat.pow_pos (by omega)
  have hprojH : ∀ (r c : Fin L) (hc : c.val + 1 < L),
      R.adjH (haltState (w (r, c))) (haltState (w (r, ⟨c.val + 1, hc⟩))) = true := by
    intro r c hc; have h := hH r c hc; simp only [haltAdjH, Bool.and_eq_true] at h; exact h.1
  have hprojV : ∀ (r c : Fin L) (hr : r.val + 1 < L),
      R.adjV (haltState (w (r, c))) (haltState (w (⟨r.val + 1, hr⟩, c))) = true := by
    intro r c hr; have h := hV r c hr; simp only [haltAdjV, Bool.and_eq_true] at h; exact h.1
  obtain ⟨r₀, c₀, hr₀, hc₀, hrig⟩ := R.rigid L hL_R (fun p => haltState (w p)) hprojH hprojV
  let rBand (m : ℕ) : ℕ := r₀ + m * R.V + (R.V - 1)
  have hrBand_succ_lt : ∀ m : ℕ, m < 2 ^ R.P → rBand m + 1 < L := by
    intro m hm
    dsimp [rBand]
    have hmul : (m + 1) * R.V ≤ 2 ^ R.P * R.V := Nat.mul_le_mul_right R.V hm
    have hcomm : 2 ^ R.P * R.V = R.V * 2 ^ R.P := Nat.mul_comm _ _
    have hexp : (m + 1) * R.V = m * R.V + R.V := by ring
    omega
  have hact_band : ∀ (m : ℕ) (hm : m < 2 ^ R.P) (c : Fin L), c₀ ≤ c.val →
      R.isActiveRow (haltState (w (⟨rBand m, by have := hrBand_succ_lt m hm; omega⟩, c))) = true := by
    intro m hm c hc
    have hm_lt : rBand m < L := by have := hrBand_succ_lt m hm; omega
    have h := (hrig ⟨rBand m, hm_lt⟩ c (by dsimp [rBand]; omega) hc).1
    rw [h]
    have hsub : rBand m - r₀ = (R.V - 1) + R.V * m := by dsimp [rBand]; ring_nf; omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : R.V - 1 < R.V)]
    simp
  -- Carry characterization in Block 0 (`[c₀ + R.P, c₀ + 2 * R.P)`).
  have hcarry : ∀ (m : ℕ) (hm : m < 2 ^ R.P) (t : Fin R.P),
      haltCar (w (⟨rBand m, by have := hrBand_succ_lt m hm; omega⟩,
        ⟨c₀ + R.P + t.val, by omega⟩)) = true ↔
        ∀ u : Fin R.P, u.val < t.val →
          haltBit (w (⟨rBand m, by have := hrBand_succ_lt m hm; omega⟩,
            ⟨c₀ + R.P + u.val, by omega⟩)) = true := by
    intro m hm
    have hm_lt : rBand m < L := by have := hrBand_succ_lt m hm; omega
    have haux : ∀ (t : ℕ) (ht : t < R.P),
        haltCar (w (⟨rBand m, hm_lt⟩, ⟨c₀ + R.P + t, by omega⟩)) = true ↔
          ∀ u : Fin R.P, u.val < t →
            haltBit (w (⟨rBand m, hm_lt⟩, ⟨c₀ + R.P + u.val, by omega⟩)) = true := by
      intro t
      induction t with
      | zero =>
        intro ht
        let cPrev : Fin L := ⟨c₀ + R.P - 1, by omega⟩
        have hstep := hH ⟨rBand m, hm_lt⟩ cPrev (by dsimp [cPrev]; omega)
        simp only [haltAdjH, Bool.and_eq_true] at hstep
        have ha1 := hact_band m hm cPrev (by dsimp [cPrev]; omega)
        have ha2 := hact_band m hm ⟨cPrev.val + 1, by dsimp [cPrev]; omega⟩ (by dsimp [cPrev]; omega)
        have hend1 : R.isEndCol (haltState (w (⟨rBand m, hm_lt⟩, cPrev))) = true := by
          have h := (hrig ⟨rBand m, hm_lt⟩ cPrev (by dsimp [rBand]; omega) (by dsimp [cPrev]; omega)).2
          rw [h]
          have hsub : cPrev.val - c₀ = R.P - 1 := by dsimp [cPrev]; omega
          rw [hsub, Nat.mod_eq_of_lt (by omega : R.P - 1 < R.P)]
          simp
        have hcar := hstep.2
        simp only [ha1, ha2, and_self, ↓reduceIte, hend1, decide_eq_true_eq] at hcar
        have heq_idx : (⟨cPrev.val + 1, by dsimp [cPrev]; omega⟩ : Fin L) =
            ⟨c₀ + R.P + 0, by omega⟩ := Fin.ext (by dsimp [cPrev]; omega)
        rw [heq_idx] at hcar
        rw [hcar]; simp
      | succ t ih =>
        intro ht
        let cCur : Fin L := ⟨c₀ + R.P + t, by omega⟩
        have hstep := hH ⟨rBand m, hm_lt⟩ cCur (by dsimp [cCur]; omega)
        simp only [haltAdjH, Bool.and_eq_true] at hstep
        have ha1 := hact_band m hm cCur (by dsimp [cCur]; omega)
        have ha2 := hact_band m hm ⟨cCur.val + 1, by dsimp [cCur]; omega⟩ (by dsimp [cCur]; omega)
        have hnotend : R.isEndCol (haltState (w (⟨rBand m, hm_lt⟩, cCur))) = false := by
          have h := (hrig ⟨rBand m, hm_lt⟩ cCur (by dsimp [rBand]; omega) (by dsimp [cCur]; omega)).2
          rw [h]
          have hsub : cCur.val - c₀ = t + R.P * 1 := by dsimp [cCur]; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t < R.P)]
          exact decide_eq_false (by omega)
        have hcar := hstep.2
        simp only [ha1, ha2, and_self, ↓reduceIte, hnotend, Bool.false_eq_true,
          decide_eq_true_eq] at hcar
        have heq_idx : (⟨cCur.val + 1, by dsimp [cCur]; omega⟩ : Fin L) =
            ⟨c₀ + R.P + (t + 1), by omega⟩ := Fin.ext (by dsimp [cCur]; omega)
        rw [heq_idx] at hcar
        rw [hcar, Bool.and_eq_true, ih (by omega)]
        constructor
        · rintro ⟨hbt, hall⟩ u hu
          by_cases hut : u.val = t
          · have heu : (⟨c₀ + R.P + u.val, by omega⟩ : Fin L) = cCur := Fin.ext (by dsimp [cCur]; omega)
            rw [heu]; exact hbt
          · exact hall u (by omega)
        · intro hall
          exact ⟨hall ⟨t, by omega⟩ (by simp), fun u hu => hall u (by omega)⟩
    intro t; exact haux t.val t.isLt
  -- Block 0 integer value `Y m` for `m < 2^R.P`.
  let Y (m : ℕ) (hm : m < 2 ^ R.P) : ℕ :=
    bitsToNat fun t : Fin R.P =>
      haltBit (w (⟨rBand m, by have := hrBand_succ_lt m hm; omega⟩, ⟨c₀ + R.P + t.val, by omega⟩))
  -- For EVERY `m < 2^R.P`, `rBand m + 1 < L`, so overflow is forbidden and `Y m < 2^R.P - 1`!
  have hnot_all : ∀ (m : ℕ) (hm : m < 2 ^ R.P),
      ¬ ∀ t : Fin R.P,
        haltBit (w (⟨rBand m, by have := hrBand_succ_lt m hm; omega⟩,
          ⟨c₀ + R.P + t.val, by omega⟩)) = true := by
    intro m hm hall
    have hm_succ := hrBand_succ_lt m hm
    have hm_lt : rBand m < L := by omega
    let top : Fin R.P := ⟨R.P - 1, by omega⟩
    let cTop : Fin L := ⟨c₀ + R.P + top.val, by omega⟩
    have hv := hV ⟨rBand m, hm_lt⟩ cTop hm_succ
    simp only [haltAdjV, Bool.and_eq_true] at hv
    have ha := hact_band m hm cTop (by dsimp [cTop]; omega)
    have hend : R.isEndCol (haltState (w (⟨rBand m, hm_lt⟩, cTop))) = true := by
      have h := (hrig ⟨rBand m, hm_lt⟩ cTop (by dsimp [rBand]; omega) (by dsimp [cTop]; omega)).2
      rw [h]
      have hsub : cTop.val - c₀ = (R.P - 1) + R.P * 1 := by dsimp [cTop, top]; omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : R.P - 1 < R.P)]
      simp
    have hbt : haltBit (w (⟨rBand m, hm_lt⟩, cTop)) = true := hall top
    have hct : haltCar (w (⟨rBand m, hm_lt⟩, cTop)) = true :=
      (hcarry m hm top).mpr fun u _ => hall u
    have hnoovf := hv.2
    simp [ha, hend, hbt, hct] at hnoovf
  -- For every `m + 1 < 2^R.P`, `Y (m + 1) = Y m + 1`!
  have hY_succ : ∀ (m : ℕ) (hm : m + 1 < 2 ^ R.P),
      Y (m + 1) hm = Y m (by omega) + 1 := by
    intro m hm
    have hm0 : m < 2 ^ R.P := by omega
    have hm1_lt : rBand (m + 1) < L := by have := hrBand_succ_lt (m + 1) hm; omega
    have hm0_succ : rBand m + 1 < L := hrBand_succ_lt m hm0
    refine bitsToNat_succ_of_not_all_true _ _ _ (hcarry m hm0) ?_ (hnot_all m hm0)
    intro t
    let c : Fin L := ⟨c₀ + R.P + t.val, by omega⟩
    have hstep0 := hV ⟨rBand m, by omega⟩ c hm0_succ
    simp only [haltAdjV, Bool.and_eq_true] at hstep0
    have ha0 := hact_band m hm0 c (by dsimp [c]; omega)
    have hb0 := hstep0.2
    simp only [ha0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb0
    have hbase_eq : rBand m + 1 = r₀ + (m + 1) * R.V := by
      dsimp [rBand]
      have : (m + 1) * R.V = m * R.V + R.V := by ring
      omega
    have hcopy : ∀ (s : ℕ) (hs : s ≤ R.V - 1),
        haltBit (w (⟨r₀ + (m + 1) * R.V + s, by dsimp [rBand] at hm1_lt; omega⟩, c)) =
          haltBit (w (⟨r₀ + (m + 1) * R.V, by dsimp [rBand] at hm1_lt; omega⟩, c)) := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs
        have hst := hV ⟨r₀ + (m + 1) * R.V + s, by dsimp [rBand] at hm1_lt; omega⟩ c
          (by dsimp [rBand] at hm1_lt ⊢; omega)
        simp only [haltAdjV, Bool.and_eq_true] at hst
        have hact_s := (hrig ⟨r₀ + (m + 1) * R.V + s, by dsimp [rBand] at hm1_lt; omega⟩ c
          (by dsimp; omega) (by dsimp [c]; omega)).1
        have hsub : r₀ + (m + 1) * R.V + s - r₀ = s + R.V * (m + 1) := by ring_nf; omega
        have hfalse : R.isActiveRow (haltState (w (⟨r₀ + (m + 1) * R.V + s,
            by dsimp [rBand] at hm1_lt; omega⟩, c))) = false := by
          rw [hact_s, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : s < R.V)]
          exact decide_eq_false (by omega)
        have hb := hst.2
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb
        have heq_idx : (⟨r₀ + (m + 1) * R.V + s + 1, by dsimp [rBand] at hm1_lt; omega⟩ : Fin L) =
            ⟨r₀ + (m + 1) * R.V + (s + 1), by dsimp [rBand] at hm1_lt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx] at hb
        rw [hb, ih (by omega)]
    have hlast := hcopy (R.V - 1) le_rfl
    have heq1 : (⟨r₀ + (m + 1) * R.V + (R.V - 1), by dsimp [rBand] at hm1_lt; omega⟩ : Fin L) =
        ⟨rBand (m + 1), hm1_lt⟩ := Fin.ext rfl
    have heq2 : (⟨r₀ + (m + 1) * R.V, by dsimp [rBand] at hm1_lt; omega⟩ : Fin L) =
        ⟨rBand m + 1, hm0_succ⟩ := Fin.ext hbase_eq.symm
    rw [heq1, heq2] at hlast
    rw [hlast, hb0.2]
  have hY_lin : ∀ (m : ℕ) (hm : m < 2 ^ R.P), Y m hm = Y 0 hpow_pos + m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [hY_succ m hm, ih (by omega)]
      omega
  have hlast_m : 2 ^ R.P - 1 < 2 ^ R.P := by omega
  have hlin := hY_lin (2 ^ R.P - 1) hlast_m
  have hne_pred : Y (2 ^ R.P - 1) hlast_m ≠ 2 ^ R.P - 1 := fun h =>
    hnot_all (2 ^ R.P - 1) hlast_m ((bitsToNat_eq_pred_iff _).mp h)
  have hlt_pow : Y (2 ^ R.P - 1) hlast_m < 2 ^ R.P := bitsToNat_lt _
  omega

/-- Iterate `liftRuler` `t` times starting from `baseRuler k`. -/
def iterLiftRuler (k : ℕ) (hk : 2 ≤ k) : ℕ → Ruler2D
  | 0 => baseRuler k hk
  | t + 1 => liftRuler (iterLiftRuler k hk t)

lemma iterLiftRuler_d (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (iterLiftRuler k hk t).d = 8 ^ t * k := by
  induction t with
  | zero => simp [iterLiftRuler, baseRuler]
  | succ t ih =>
    simp only [iterLiftRuler, liftRuler, ih]
    rw [pow_succ']; ring

lemma iterLiftRuler_P_ge (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    towerFrom t k ≤ (iterLiftRuler k hk t).P := by
  induction t with
  | zero => simp [iterLiftRuler, baseRuler, towerFrom]
  | succ t ih =>
    simp only [iterLiftRuler, liftRuler, towerFrom]
    have hV : 1 ≤ (iterLiftRuler k hk t).V := (iterLiftRuler k hk t).hV
    calc 2 ^ towerFrom t k
        ≤ 2 ^ (iterLiftRuler k hk t).P := Nat.pow_le_pow_right (by omega) ih
      _ = 1 * 2 ^ (iterLiftRuler k hk t).P := (one_mul _).symm
      _ ≤ (iterLiftRuler k hk t).V * 2 ^ (iterLiftRuler k hk t).P :=
          Nat.mul_le_mul_right _ hV

/-- **Flagship Theorem (Arbitrary-Height Iterated Exponential 2D Open Lower Bound)**:
    For EVERY fixed tower height `t`, EVERY base `k ≥ 2`, and EVERY local dimension
    `d ≥ 4 * 8^t * k`, there exist classical diagonal PSD interactions `(hH, hV)` on `ℂ^d`
    with an exact finite 2D open cutoff `M > towerFrom (t + 1) k` (beating every fixed-height
    iterated exponential `exp_{t+1}(Ω_t(d))`!). -/
theorem diag_2d_open_iterated_exp_lower {t k d : ℕ} (hk : 2 ≤ k) (hd : 4 * 8 ^ t * k ≤ d) :
    ∃ adjH adjV : Fin d → Fin d → Bool, ∃ M : ℕ,
      towerFrom (t + 1) k < M ∧
      IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) (M - 1) ∧
      ¬ IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) M := by
  let R := iterLiftRuler k hk t
  have hdR : 4 * R.d ≤ d := by dsimp [R]; rw [iterLiftRuler_d, ← Nat.mul_assoc]; exact hd
  let adjH := padDiagAdj hdR (haltAdjH R)
  let adjV := padDiagAdj hdR (haltAdjV R)
  have hLff_ge_two : 2 ≤ R.V * 2 ^ R.P := by
    have hV := R.hV
    have h2 : 4 ≤ 2 ^ R.P := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ R.P := Nat.pow_le_pow_right (by omega) R.hP
    nlinarith
  have hLfr_ge_two : 2 ≤ haltFrustSize R := le_trans R.hLmin (le_max_left _ _)
  have hff : IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) (R.V * 2 ^ R.P) :=
    (isFF2DOpenQ_padDiagAdj_iff hdR _ _ hLff_ge_two).mpr (isFF2DOpenQ_haltCounter R)
  have hfr : ¬ IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) (haltFrustSize R) := fun h =>
    not_isFF2DOpenQ_haltCounter R ((isFF2DOpenQ_padDiagAdj_iff hdR _ _ hLfr_ge_two).mp h)
  obtain ⟨M, hM1, _, hMp, hMn⟩ := exists_exact_cutoff_of_mono
    (fun hle h => isFF2DOpenQ_diag_mono hle h) hff hfr
  have hbound : towerFrom (t + 1) k ≤ R.V * 2 ^ R.P := by
    simp only [towerFrom]
    have hP := iterLiftRuler_P_ge k hk t
    have hV := R.hV
    calc 2 ^ towerFrom t k
        ≤ 2 ^ R.P := Nat.pow_le_pow_right (by omega) hP
      _ = 1 * 2 ^ R.P := (one_mul _).symm
      _ ≤ R.V * 2 ^ R.P := Nat.mul_le_mul_right _ hV
  exact ⟨adjH, adjV, M, lt_of_le_of_lt hbound hM1, hMp, hMn⟩

/-- **Flagship Theorem (Non-Elementary Tetration / Tower-of-Exponentials 2D Open Lower Bound)**:
    For EVERY tower height `t : ℕ` and EVERY local dimension `d ≥ 8^(t + 1)`, there exist
    classical diagonal PSD interactions `(hH, hV)` on `ℂ^d` with an exact finite 2D open cutoff
    `M > tower (t + 2)`. In particular, `L_min^{diag,2D,open}(d)` grows at least as fast as
    `tower(⌊log_8 d⌋ + 1)` — strictly faster than every fixed-height exponential tower! -/
theorem diag_2d_open_tower_lower {t d : ℕ} (hd : 8 ^ (t + 1) ≤ d) :
    ∃ adjH adjV : Fin d → Fin d → Bool, ∃ M : ℕ,
      tower (t + 2) < M ∧
      IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) (M - 1) ∧
      ¬ IsFF2DOpenQ (diagOpQ adjH) (diagOpQ adjV) M := by
  have hd' : 4 * 8 ^ t * 2 ≤ d := by
    have heq : 4 * 8 ^ t * 2 = 8 ^ (t + 1) := by rw [pow_succ']; ring
    omega
  obtain ⟨adjH, adjV, M, hM, hMp, hMn⟩ := diag_2d_open_iterated_exp_lower (t := t) (k := 2) le_rfl hd'
  rw [← tower_succ_eq_towerFrom_two (t + 1)] at hM
  exact ⟨adjH, adjV, M, hM, hMp, hMn⟩

/-- Quantum PSD corollary of `diag_2d_open_tower_lower`. -/
theorem qudit_2d_open_tower_lower {t d : ℕ} (hd : 8 ^ (t + 1) ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ ∃ M : ℕ,
      tower (t + 2) < M ∧ IsFF2DOpenQ hH hV (M - 1) ∧ ¬ IsFF2DOpenQ hH hV M := by
  obtain ⟨adjH, adjV, M, hM, hMp, hMn⟩ := diag_2d_open_tower_lower hd
  exact ⟨diagOpQ adjH, diagOpQ adjV, posSemidef_diagOpQ adjH, posSemidef_diagOpQ adjV,
    M, hM, hMp, hMn⟩


/-! ### Part 3: Explicit Exponential `2^{Ω(d)}` 1D Quantum Open Lower Bound (`d = 16 * k`, All `d ≥ 32`) -/

/-- State encoding of `(tag, idx, bit, car) : Fin 4 × Fin k × Bool × Bool` into `Fin (16 * k)`:
    - `tag = 0`: normal cell `C(r, b, c)`
    - `tag = 1`: gap-marked cell `G(r, b, c)`
    - `tag = 2`: walking cell `W(j, b, c)`
    - `tag = 3`: excursion-marked cell `P(t, b, c)` (`1 ≤ t < k`). -/
def exp1DEnc (k : ℕ) (t : Fin 4) (r : Fin k) (b c : Bool) : Fin (16 * k) :=
  ⟨((t.val * k + r.val) * 2 + bitVal b) * 2 + bitVal c, by
    have ht := t.isLt; have hr := r.isLt
    cases b <;> cases c <;> simp [bitVal] <;> nlinarith⟩

def exp1DTag {k : ℕ} (x : Fin (16 * k)) : Fin 4 :=
  ⟨x.val / (4 * k), by
    have hx := x.isLt
    have hk : 0 < k := by omega
    exact Nat.div_lt_of_lt_mul (by linarith)⟩

def exp1DIdx {k : ℕ} (x : Fin (16 * k)) : Fin k :=
  ⟨(x.val / 4) % k, Nat.mod_lt _ (by have := x.isLt; omega)⟩

def exp1DBit {k : ℕ} (x : Fin (16 * k)) : Bool :=
  decide ((x.val / 2) % 2 = 1)

def exp1DCar {k : ℕ} (x : Fin (16 * k)) : Bool :=
  decide (x.val % 2 = 1)

lemma exp1DTag_enc {k : ℕ} (t : Fin 4) (r : Fin k) (b c : Bool) :
    exp1DTag (exp1DEnc k t r b c) = t := by
  ext
  simp only [exp1DTag, exp1DEnc]
  have hr := r.isLt
  have hk : 0 < k := by omega
  have hlt : 4 * r.val + 2 * bitVal b + bitVal c < 4 * k := by
    cases b <;> cases c <;> simp [bitVal] <;> omega
  have hdecomp : ((t.val * k + r.val) * 2 + bitVal b) * 2 + bitVal c =
      (4 * r.val + 2 * bitVal b + bitVal c) + (4 * k) * t.val := by ring
  rw [hdecomp, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

lemma exp1DIdx_enc {k : ℕ} (t : Fin 4) (r : Fin k) (b c : Bool) :
    exp1DIdx (exp1DEnc k t r b c) = r := by
  ext
  simp only [exp1DIdx, exp1DEnc]
  have hr := r.isLt
  have hdiv : (((t.val * k + r.val) * 2 + bitVal b) * 2 + bitVal c) / 4 = t.val * k + r.val := by
    cases b <;> cases c <;> simp [bitVal] <;> omega
  rw [hdiv, Nat.mul_comm t.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma exp1DBit_enc {k : ℕ} (t : Fin 4) (r : Fin k) (b c : Bool) :
    exp1DBit (exp1DEnc k t r b c) = b := by
  simp only [exp1DBit, exp1DEnc]; cases b <;> cases c <;> simp [bitVal] <;> omega

lemma exp1DCar_enc {k : ℕ} (t : Fin 4) (r : Fin k) (b c : Bool) :
    exp1DCar (exp1DEnc k t r b c) = c := by
  simp only [exp1DCar, exp1DEnc]; cases b <;> cases c <;> simp [bitVal]

lemma exp1DEnc_eta {k : ℕ} (x : Fin (16 * k)) :
    exp1DEnc k (exp1DTag x) (exp1DIdx x) (exp1DBit x) (exp1DCar x) = x := by
  ext
  simp only [exp1DEnc, exp1DTag, exp1DIdx, exp1DBit, exp1DCar]
  have hk : 0 < k := by have := x.isLt; omega
  have hdiv4k : x.val / (4 * k) = (x.val / 4) / k := by
    rw [Nat.div_div_eq_div_mul]
  have hdm1 : k * ((x.val / 4) / k) + (x.val / 4) % k = x.val / 4 := Nat.div_add_mod (x.val / 4) k
  have hdm2 : 4 * (x.val / 4) + x.val % 4 = x.val := Nat.div_add_mod x.val 4
  rw [hdiv4k]
  have hb : bitVal (decide ((x.val / 2) % 2 = 1)) = (x.val / 2) % 2 := by
    have : (x.val / 2) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : (x.val / 2) % 2 = 1 <;> simp [bitVal, h]; omega
  have hc : bitVal (decide (x.val % 2 = 1)) = x.val % 2 := by
    have : x.val % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : x.val % 2 = 1 <;> simp [bitVal, h]; omega
  rw [hb, hc]
  have hmod4 : x.val % 4 = 2 * ((x.val / 2) % 2) + x.val % 2 := by omega
  nlinarith

/-- Valid 1D cell predicate: `P` requires `t ≠ 0`; `C, G, W` require `c = true` at `r = 0`. -/
def exp1DValid {k : ℕ} (x : Fin (16 * k)) : Bool :=
  if (exp1DTag x).val = 3 then
    decide ((exp1DIdx x).val ≠ 0)
  else
    decide ((exp1DIdx x).val ≠ 0) || exp1DCar x

/-- Normal adjacent-cell binary-counter constraint (forbids overflow past `(k - 1, true, true)`). -/
def exp1DAdjNorm (k : ℕ) (r₁ : Fin k) (b₁ c₁ : Bool) (r₂ : Fin k) (c₂ : Bool) : Bool :=
  decide (r₂.val = (r₁.val + 1) % k) &&
  (if r₁.val + 1 < k then decide (c₂ = (b₁ && c₁)) else !(b₁ && c₁))

/-- Allowed bigrams of the `16 * k`-state 1D exponential binomial algebra. -/
def exp1DAllowed {k : ℕ} (x₁ x₂ : Fin (16 * k)) : Bool :=
  if !(exp1DValid x₁ && exp1DValid x₂) then false
  else
    match (exp1DTag x₁).val, (exp1DTag x₂).val with
    | 0, 0 | 0, 1 | 1, 2 =>
      exp1DAdjNorm k (exp1DIdx x₁) (exp1DBit x₁) (exp1DCar x₁) (exp1DIdx x₂) (exp1DCar x₂)
    | 1, 3 => decide ((exp1DIdx x₂).val = 1)
    | 3, 3 => decide ((exp1DIdx x₂).val = (exp1DIdx x₁).val + 1)
    | 3, 2 => decide (((exp1DIdx x₂).val + (exp1DIdx x₁).val) % k ≠ 0) || exp1DCar x₁
    | 2, 0 | 2, 1 =>
      if exp1DIdx x₂ = exp1DIdx x₁ then
        decide (exp1DBit x₂ = xor (exp1DBit x₁) (exp1DCar x₁))
      else true
    | _, _ => false

lemma exp1DAllowed_valid_left {k : ℕ} {a b : Fin (16 * k)} (h : exp1DAllowed a b = true) :
    exp1DValid a = true := by
  unfold exp1DAllowed at h
  cases ha : exp1DValid a
  · simp [ha] at h
  · rfl

lemma exp1DAllowed_valid_right {k : ℕ} {a b : Fin (16 * k)} (h : exp1DAllowed a b = true) :
    exp1DValid b = true := by
  unfold exp1DAllowed at h
  cases ha : exp1DValid a <;> cases hb : exp1DValid b <;> simp [ha, hb] at h ⊢

lemma exp1DAllowed_body {k : ℕ} {a b : Fin (16 * k)} (h : exp1DAllowed a b = true) :
    (match (exp1DTag a).val, (exp1DTag b).val with
    | 0, 0 | 0, 1 | 1, 2 =>
      exp1DAdjNorm k (exp1DIdx a) (exp1DBit a) (exp1DCar a) (exp1DIdx b) (exp1DCar b)
    | 1, 3 => decide ((exp1DIdx b).val = 1)
    | 3, 3 => decide ((exp1DIdx b).val = (exp1DIdx a).val + 1)
    | 3, 2 => decide (((exp1DIdx b).val + (exp1DIdx a).val) % k ≠ 0) || exp1DCar a
    | 2, 0 | 2, 1 =>
      if exp1DIdx b = exp1DIdx a then
        decide (exp1DBit b = xor (exp1DBit a) (exp1DCar a))
      else true
    | _, _ => false) = true := by
  have ha := exp1DAllowed_valid_left h
  have hb := exp1DAllowed_valid_right h
  unfold exp1DAllowed at h
  simpa [ha, hb] using h

/-- Purely monomial/binomial relation vectors defining `exp1DOp k`:
    - Forbidden bigrams: `|x₁, x₂⟩` whenever `exp1DAllowed x₁ x₂ = false`
    - Rule R1 (`C C = G W`): `|C₁, C₂⟩ - |G₁, W₂⟩` whenever `exp1DAllowed C₁ C₂ = true`
    - Rule R2 (`W C = P W`): `|W(j), C(r)⟩ - |P((r + k - j) % k), W(j)⟩` whenever allowed and `r ≠ j`. -/
def exp1DRel (k : ℕ) (p : Fin (16 * k) × Fin (16 * k)) : TwoQudit (16 * k) :=
  if exp1DAllowed p.1 p.2 = false then
    Pi.single p 1
  else if (exp1DTag p.1).val = 0 ∧ (exp1DTag p.2).val = 0 then
    let g1 := exp1DEnc k ⟨1, by omega⟩ (exp1DIdx p.1) (exp1DBit p.1) (exp1DCar p.1)
    let w2 := exp1DEnc k ⟨2, by omega⟩ (exp1DIdx p.2) (exp1DBit p.2) (exp1DCar p.2)
    Pi.single p 1 - Pi.single (g1, w2) 1
  else if (exp1DTag p.1).val = 2 ∧ (exp1DTag p.2).val = 0 ∧ exp1DIdx p.1 ≠ exp1DIdx p.2 then
    let t : Fin k := ⟨((exp1DIdx p.2).val + k - (exp1DIdx p.1).val) % k,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (exp1DIdx p.1).isLt)⟩
    let p1 := exp1DEnc k ⟨3, by omega⟩ t (exp1DBit p.2) (exp1DCar p.2)
    Pi.single p 1 - Pi.single (p1, p.1) 1
  else
    0

/-- Positive-semidefinite two-qudit Hamiltonian `∑_p |exp1DRel k p⟩⟨exp1DRel k p|` on `ℂ^{16k}`. -/
def exp1DOp (k : ℕ) : TwoQuditOp (16 * k) :=
  ∑ p : Fin (16 * k) × Fin (16 * k), rankOneOpQ (exp1DRel k p)

theorem posSemidef_exp1DOp (k : ℕ) : (exp1DOp k).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin (16 * k) × Fin (16 * k))),
      (∑ p ∈ s, rankOneOpQ (exp1DRel k p)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp (16 * k)).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (exp1DRel k a)).add ih
  exact hgen Finset.univ

private lemma star_pi_single_dot {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (v : α → ℂ) : star (Pi.single a (1 : ℂ)) ⬝ᵥ v = v a := by
  simp only [dotProduct, Pi.star_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma mem_opKerQ_sum_iff_dot {d : ℕ} (f : Fin d × Fin d → TwoQudit d) (v : TwoQudit d) :
    v ∈ opKerQ (∑ p : Fin d × Fin d, rankOneOpQ (f p)) ↔
      ∀ p : Fin d × Fin d, star (f p) ⬝ᵥ v = 0 := by
  classical
  have hpsd : (∑ p : Fin d × Fin d, rankOneOpQ (f p)).PosSemidef := by
    have hgen : ∀ (s : Finset (Fin d × Fin d)), (∑ p ∈ s, rankOneOpQ (f p)).PosSemidef := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]; exact (posSemidef_rankOneOpQ (f a)).add ih
    exact hgen Finset.univ
  change (∑ p : Fin d × Fin d, rankOneOpQ (f p)) *ᵥ v = 0 ↔ _
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  have hexp : star v ⬝ᵥ ((∑ p : Fin d × Fin d, rankOneOpQ (f p)) *ᵥ v) =
      ∑ p : Fin d × Fin d, star (star (f p) ⬝ᵥ v) * (star (f p) ⬝ᵥ v) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun p _ => dotProduct_rankOneOpQ (f p) v
  rw [hexp]
  constructor
  · intro hsum p
    have hnn : ∀ q : Fin d × Fin d, 0 ≤ (star (star (f q) ⬝ᵥ v) * (star (f q) ⬝ᵥ v)).re := by
      intro q
      have := Complex.mul_conj (star (f q) ⬝ᵥ v)
      rw [mul_comm] at this
      change 0 ≤ (starRingEnd ℂ (star (f q) ⬝ᵥ v) * (star (f q) ⬝ᵥ v)).re
      rw [this]; exact Complex.normSq_nonneg _
    have hre0 : ∑ q : Fin d × Fin d, (star (star (f q) ⬝ᵥ v) * (star (f q) ⬝ᵥ v)).re = 0 := by
      have h1 := congr_arg Complex.re hsum
      have h2 : (∑ q : Fin d × Fin d, star (star (f q) ⬝ᵥ v) * (star (f q) ⬝ᵥ v)).re =
          ∑ q : Fin d × Fin d, (star (star (f q) ⬝ᵥ v) * (star (f q) ⬝ᵥ v)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [h2, Complex.zero_re] at h1; exact h1
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hnn q)).mp hre0 p (Finset.mem_univ p)
    have hmul : starRingEnd ℂ (star (f p) ⬝ᵥ v) * (star (f p) ⬝ᵥ v) =
        (Complex.normSq (star (f p) ⬝ᵥ v) : ℂ) := by rw [mul_comm]; exact Complex.mul_conj _
    change (starRingEnd ℂ (star (f p) ⬝ᵥ v) * (star (f p) ⬝ᵥ v)).re = 0 at hp0
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_zero] at hp0
    exact hp0
  · intro hall
    refine Finset.sum_eq_zero fun p _ => by simp [hall p]

/-- Exact kernel characterization of `exp1DOp k`. -/
lemma mem_opKerQ_exp1DOp_iff (k : ℕ) (v : TwoQudit (16 * k)) :
    v ∈ opKerQ (exp1DOp k) ↔
      (∀ a b : Fin (16 * k), exp1DAllowed a b = false → v (a, b) = 0) ∧
      (∀ a b : Fin (16 * k), exp1DAllowed a b = true →
        (exp1DTag a).val = 0 → (exp1DTag b).val = 0 →
        v (a, b) = v (exp1DEnc k ⟨1, by omega⟩ (exp1DIdx a) (exp1DBit a) (exp1DCar a),
                      exp1DEnc k ⟨2, by omega⟩ (exp1DIdx b) (exp1DBit b) (exp1DCar b))) ∧
      (∀ a b : Fin (16 * k), exp1DAllowed a b = true →
        (exp1DTag a).val = 2 → (exp1DTag b).val = 0 → exp1DIdx a ≠ exp1DIdx b →
        v (a, b) = v (exp1DEnc k ⟨3, by omega⟩
          ⟨((exp1DIdx b).val + k - (exp1DIdx a).val) % k,
            Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (exp1DIdx a).isLt)⟩
          (exp1DBit b) (exp1DCar b), a)) := by
  unfold exp1DOp
  rw [mem_opKerQ_sum_iff_dot]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro a b hforb
      have h0 := hall (a, b)
      simp only [exp1DRel, hforb, ↓reduceIte, star_pi_single_dot] at h0
      exact h0
    · intro a b hok hta htb
      have h0 := hall (a, b)
      simp only [exp1DRel, hok, Bool.true_eq_false, ↓reduceIte, hta, htb, and_self,
        star_sub, sub_dotProduct, star_pi_single_dot] at h0
      exact sub_eq_zero.mp h0
    · intro a b hok hta htb hne
      have h0 := hall (a, b)
      simp [exp1DRel, hok, hta, htb, hne, star_sub, sub_dotProduct] at h0
      exact sub_eq_zero.mp h0
  · rintro ⟨hF, hR1, hR2⟩ ⟨a, b⟩
    by_cases hforb : exp1DAllowed a b = false
    · simp [exp1DRel, hforb]
      exact hF a b hforb
    · have hok : exp1DAllowed a b = true := by cases h : exp1DAllowed a b <;> simp_all
      by_cases hr1 : (exp1DTag a).val = 0 ∧ (exp1DTag b).val = 0
      · simp [exp1DRel, hok, hr1.1, hr1.2, star_sub, sub_dotProduct]
        exact sub_eq_zero.mpr (hR1 a b hok hr1.1 hr1.2)
      · by_cases hr2 : (exp1DTag a).val = 2 ∧ (exp1DTag b).val = 0 ∧ exp1DIdx a ≠ exp1DIdx b
        · simp [exp1DRel, hok, hr2.1, hr2.2.1, hr2.2.2, star_sub, sub_dotProduct]
          exact sub_eq_zero.mpr (hR2 a b hok hr2.1 hr2.2.1 hr2.2.2)
        · have hzero : exp1DRel k (a, b) = 0 := by
            unfold exp1DRel; dsimp only
            rw [ite_eq_right_of_eq_false _ _ (by simp [hok]),
              ite_eq_right_of_eq_false _ _ (eq_false hr1),
              ite_eq_right_of_eq_false _ _ (eq_false hr2)]
          simp [hzero]

/-! #### Part 3A: Left-to-Right Restoration Automaton & FF Proof at `L = k * 2^k` -/

/-- Automaton state for parsing a `Good` word of the `16 * k`-state 1D exponential algebra. -/
inductive Exp1DState (k : ℕ) where
  | normal (buf : List (Fin k × Bool × Bool))
  | inExc (buf : List (Fin k × Bool × Bool)) (g : Fin k × Bool × Bool) (ps : List (Bool × Bool))
  deriving DecidableEq

/-- Check that `r` is the cyclic successor mod `k` of the last element of `buf` (if nonempty). -/
def exp1DNextIdxOk {k : ℕ} (buf : List (Fin k × Bool × Bool)) (r : Fin k) : Bool :=
  match buf.getLast? with
  | none => true
  | some (rLast, _, _) => decide (r.val = (rLast.val + 1) % k)

/-- Restore the pending `P`-list `ps` given walker origin `j : Fin k`. -/
def restorePs {k : ℕ} (j : Fin k) (ps : List (Bool × Bool)) : List (Fin k × Bool × Bool) :=
  ps.mapIdx fun idx bc =>
    (⟨(j.val + idx + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩, bc.1, bc.2)

lemma restorePs_append_singleton {k : ℕ} (j : Fin k) (ps : List (Bool × Bool)) (bc : Bool × Bool) :
    restorePs j (ps ++ [bc]) =
      restorePs j ps ++ [(⟨(j.val + ps.length + 1) % k,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩, bc.1, bc.2)] := by
  unfold restorePs
  rw [List.mapIdx_append]
  simp [List.mapIdx_cons, List.mapIdx_nil]

lemma length_restorePs {k : ℕ} (j : Fin k) (ps : List (Bool × Bool)) :
    (restorePs j ps).length = ps.length := by
  simp [restorePs]

lemma getLast_flush {k : ℕ} (buf : List (Fin k × Bool × Bool)) (g : Fin k × Bool × Bool)
    (j : Fin k) (bj cj : Bool) (ps : List (Bool × Bool)) :
    ∃ bLast cLast : Bool,
      (buf ++ [g, (j, bj, cj)] ++ restorePs j ps).getLast? =
        some (⟨(j.val + ps.length) % k,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩, bLast, cLast) := by
  induction ps using List.reverseRecOn with
  | nil =>
    refine ⟨bj, cj, ?_⟩
    simp [restorePs, List.getLast?_append, Nat.mod_eq_of_lt j.isLt]
  | append_singleton ps bc _ =>
    refine ⟨bc.1, bc.2, ?_⟩
    rw [restorePs_append_singleton, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, and_true,
      List.length_append, List.length_singleton]
    rw [Nat.add_assoc]

/-- Single-letter deterministic transition of the restoration automaton. -/
def exp1DStep {k : ℕ} (st : Exp1DState k) (x : Fin (16 * k)) : Option (Exp1DState k) :=
  let t := (exp1DTag x).val
  let r := exp1DIdx x
  let b := exp1DBit x
  let c := exp1DCar x
  match st with
  | .normal buf =>
    if t = 0 then
      if exp1DNextIdxOk buf r then some (.normal (buf ++ [(r, b, c)])) else none
    else if t = 1 then
      if exp1DNextIdxOk buf r then some (.inExc buf (r, b, c) []) else none
    else
      none
  | .inExc buf g ps =>
    if t = 3 then
      if ps.length + 1 < k ∧ r.val = ps.length + 1 then
        some (.inExc buf g (ps ++ [(b, c)]))
      else none
    else if t = 2 then
      if ps.length < k ∧ r.val = (g.1.val + 1) % k then
        some (.normal (buf ++ [g, (r, b, c)] ++ restorePs r ps))
      else none
    else
      none

def exp1DEvalFrom {k : ℕ} : Option (Exp1DState k) → List (Fin (16 * k)) → Option (Exp1DState k)
  | st, [] => st
  | st, a :: as => exp1DEvalFrom (st.bind (fun s => exp1DStep s a)) as

lemma exp1DEvalFrom_none {k : ℕ} (w : List (Fin (16 * k))) :
    exp1DEvalFrom (k := k) none w = none := by
  induction w with
  | nil => rfl
  | cons a as ih => simp [exp1DEvalFrom, ih]

lemma exp1DEvalFrom_append {k : ℕ} (st : Option (Exp1DState k)) (u v : List (Fin (16 * k))) :
    exp1DEvalFrom st (u ++ v) = exp1DEvalFrom (exp1DEvalFrom st u) v := by
  induction u generalizing st with
  | nil => rfl
  | cons a as ih => simp [exp1DEvalFrom, ih]

def exp1DEval {k : ℕ} (w : List (Fin (16 * k))) : Option (Exp1DState k) :=
  exp1DEvalFrom (some (.normal [])) w

/-- Monotonicity of buffer prefix: any list appended to `buf` stays a prefix of the final `normal` buffer. -/
private def stateBuf {k : ℕ} : Exp1DState k → List (Fin k × Bool × Bool)
  | .normal buf => buf
  | .inExc buf _ _ => buf

private lemma exp1DStep_prefix {k : ℕ} {st st' : Exp1DState k} {x : Fin (16 * k)}
    (h : exp1DStep st x = some st') : stateBuf st <+: stateBuf st' := by
  cases st with
  | normal buf =>
    simp only [exp1DStep] at h
    split_ifs at h
    · cases h; exact List.prefix_append _ _
    · cases h; exact List.prefix_refl _
  | inExc buf g ps =>
    simp only [exp1DStep] at h
    split_ifs at h
    · cases h; exact List.prefix_refl _
    · cases h; simp only [stateBuf, List.append_assoc]; exact List.prefix_append _ _

private lemma exp1DEvalFrom_prefix {k : ℕ} {st st' : Exp1DState k} {w : List (Fin (16 * k))}
    (h : exp1DEvalFrom (some st) w = some st') : stateBuf st <+: stateBuf st' := by
  induction w generalizing st with
  | nil => simp [exp1DEvalFrom] at h; subst h; exact List.prefix_refl _
  | cons a as ih =>
    simp only [exp1DEvalFrom, Option.bind_some] at h
    cases hstep : exp1DStep st a with
    | none => rw [hstep, exp1DEvalFrom_none] at h; cases h
    | some st1 =>
      rw [hstep] at h
      exact List.IsPrefix.trans (exp1DStep_prefix hstep) (ih h)

private lemma exp1DEvalFrom_inExc_flush {k : ℕ} (w' : List (Fin (16 * k)))
    (buf1 buf : List (Fin k × Bool × Bool)) (g : Fin k × Bool × Bool) (ps : List (Bool × Bool))
    (h : exp1DEvalFrom (some (.inExc buf1 g ps)) w' = some (.normal buf)) :
    ∃ hp : buf1.length < buf.length, buf[buf1.length]'hp = g := by
  induction w' generalizing ps with
  | nil => simp [exp1DEvalFrom] at h
  | cons c cs ih =>
    simp only [exp1DEvalFrom, Option.bind_some, exp1DStep] at h
    split_ifs at h
    · exact ih (ps ++ [(exp1DBit c, exp1DCar c)]) h
    · rw [exp1DEvalFrom_none] at h; cases h
    · have hp' := exp1DEvalFrom_prefix h
      change buf1 ++ [g, (exp1DIdx c, exp1DBit c, exp1DCar c)] ++
        restorePs (exp1DIdx c) ps <+: buf at hp'
      have hlen' := hp'.length_le
      have hlt : buf1.length < buf.length := by simp at hlen'; omega
      refine ⟨hlt, ?_⟩
      have hget := List.IsPrefix.getElem hp' (i := buf1.length) (by simp)
      simp at hget; exact hget.symm
    · rw [exp1DEvalFrom_none] at h; cases h
    · rw [exp1DEvalFrom_none] at h; cases h

/-- Validity of a restored normal-cell buffer `buf`:
    1. Every cell has `r ≠ 0 ∨ c = true`.
    2. Every adjacent pair satisfies `exp1DAdjNorm`.
    3. Every pair at distance `k` satisfies `b(p + k) = xor b(p) c(p)`. -/
def isValidCountingBuf (k : ℕ) (buf : List (Fin k × Bool × Bool)) : Prop :=
  (∀ (p : ℕ) (hp : p < buf.length), (buf[p]'hp).1.val ≠ 0 ∨ (buf[p]'hp).2.2 = true) ∧
  (∀ (p : ℕ) (hp : p + 1 < buf.length),
    exp1DAdjNorm k (buf[p]'(by omega)).1 (buf[p]'(by omega)).2.1 (buf[p]'(by omega)).2.2
      (buf[p + 1]'hp).1 (buf[p + 1]'hp).2.2 = true) ∧
  (∀ (p : ℕ) (hp : p + k < buf.length),
    (buf[p + k]'hp).2.1 = xor (buf[p]'(by omega)).2.1 (buf[p]'(by omega)).2.2)

/-- Two-step automaton invariance under Rule R1 (`C C = G W`). -/
lemma exp1DStep_R1 {k : ℕ} (hk : 2 ≤ k) (a b : Fin (16 * k))
    (hok : exp1DAllowed a b = true) (hta : (exp1DTag a).val = 0) (htb : (exp1DTag b).val = 0)
    (st : Exp1DState k) :
    let g1 := exp1DEnc k ⟨1, by omega⟩ (exp1DIdx a) (exp1DBit a) (exp1DCar a)
    let w2 := exp1DEnc k ⟨2, by omega⟩ (exp1DIdx b) (exp1DBit b) (exp1DCar b)
    (exp1DStep st a).bind (fun s => exp1DStep s b) =
      (exp1DStep st g1).bind (fun s => exp1DStep s w2) := by
  intro g1 w2
  -- Extract `idx b = (idx a + 1) % k` from `exp1DAllowed a b = true`.
  have hidx : (exp1DIdx b).val = ((exp1DIdx a).val + 1) % k := by
    have hbody := exp1DAllowed_body hok
    simp only [hta, htb, exp1DAdjNorm, Bool.and_eq_true, decide_eq_true_eq] at hbody
    exact hbody.1
  cases st with
  | normal buf =>
    simp only [exp1DStep, hta, htb, ↓reduceIte, g1, w2, exp1DTag_enc, exp1DIdx_enc,
      exp1DBit_enc, exp1DCar_enc, show (1 : ℕ) ≠ 0 by omega]
    by_cases hnext : exp1DNextIdxOk buf (exp1DIdx a) = true
    · have hnext2 : exp1DNextIdxOk (buf ++ [(exp1DIdx a, exp1DBit a, exp1DCar a)]) (exp1DIdx b) = true := by
        simp [exp1DNextIdxOk, List.getLast?_append, hidx]
      simp [hnext, hnext2, show 0 < k by omega, hidx, restorePs, List.append_assoc]
    · simp [hnext]
  | inExc buf g ps =>
    simp [exp1DStep, hta, g1, exp1DTag_enc]

/-- Two-step automaton invariance under Rule R2 (`W C = P W`). -/
lemma exp1DStep_R2 {k : ℕ} (a b : Fin (16 * k))
    (hta : (exp1DTag a).val = 2) (htb : (exp1DTag b).val = 0) (hne : exp1DIdx a ≠ exp1DIdx b)
    (st : Exp1DState k) :
    let t : Fin k := ⟨((exp1DIdx b).val + k - (exp1DIdx a).val) % k,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (exp1DIdx a).isLt)⟩
    let p1 := exp1DEnc k ⟨3, by omega⟩ t (exp1DBit b) (exp1DCar b)
    (exp1DStep st a).bind (fun s => exp1DStep s b) =
      (exp1DStep st p1).bind (fun s => exp1DStep s a) := by
  intro t p1
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (exp1DIdx a).isLt
  have ha_lt : (exp1DIdx a).val < k := (exp1DIdx a).isLt
  have hb_lt : (exp1DIdx b).val < k := (exp1DIdx b).isLt
  have hne_val : (exp1DIdx a).val ≠ (exp1DIdx b).val := fun h => hne (Fin.ext h)
  cases st with
  | normal buf =>
    simp [exp1DStep, hta, p1, exp1DTag_enc]
  | inExc buf g ps =>
    -- Key equivalence when `ps.length + 1 < k`:
    -- `t.val = ps.length + 1 ↔ (exp1DIdx b).val = ((exp1DIdx a).val + ps.length + 1) % k`.
    have hkey : ps.length + 1 < k →
        (t.val = ps.length + 1 ↔ (exp1DIdx b).val = ((exp1DIdx a).val + ps.length + 1) % k) := by
      intro hps1
      dsimp [t]
      constructor
      · intro ht
        have hsum : ((exp1DIdx a).val + (((exp1DIdx b).val + k - (exp1DIdx a).val) % k)) % k =
            (exp1DIdx b).val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : (exp1DIdx a).val + ((exp1DIdx b).val + k - (exp1DIdx a).val) =
              (exp1DIdx b).val + k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
        rw [← hsum, ht, Nat.add_assoc]
      · intro hbeq
        have h1 : (exp1DIdx b).val + k - (exp1DIdx a).val =
            (ps.length + 1) + (if (exp1DIdx a).val + ps.length + 1 < k then k else 0) := by
          by_cases hlt : (exp1DIdx a).val + ps.length + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at hbeq; simp [hlt]; omega
          · have hlt2 : (exp1DIdx a).val + ps.length + 1 - k < k := by omega
            have hadd : (exp1DIdx a).val + ps.length + 1 =
                ((exp1DIdx a).val + ps.length + 1 - k) + k := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hbeq
            simp [hlt]; omega
        rw [h1]
        split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hps1]
        · rw [add_zero, Nat.mod_eq_of_lt hps1]
    have hstepL : exp1DStep (.inExc buf g ps) a =
        if ps.length < k ∧ (exp1DIdx a).val = (g.1.val + 1) % k then
          some (.normal (buf ++ [g, (exp1DIdx a, exp1DBit a, exp1DCar a)] ++ restorePs (exp1DIdx a) ps))
        else none := by
      simp only [exp1DStep, hta, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte]
    have hstepR : exp1DStep (.inExc buf g ps) p1 =
        if ps.length + 1 < k ∧ t.val = ps.length + 1 then
          some (.inExc buf g (ps ++ [(exp1DBit b, exp1DCar b)]))
        else none := by
      simp only [exp1DStep, p1, exp1DTag_enc, exp1DIdx_enc, exp1DBit_enc, exp1DCar_enc, ↓reduceIte]
    rw [hstepL, hstepR]
    by_cases hps_lt : ps.length < k
    · by_cases hps1 : ps.length + 1 < k
      · by_cases hj : (exp1DIdx a).val = (g.1.val + 1) % k
        · obtain ⟨bLast, cLast, hlast⟩ := getLast_flush buf g (exp1DIdx a) (exp1DBit a) (exp1DCar a) ps
          have hnext_eq : exp1DNextIdxOk (buf ++ [g, (exp1DIdx a, exp1DBit a, exp1DCar a)] ++
              restorePs (exp1DIdx a) ps) (exp1DIdx b) =
              decide ((exp1DIdx b).val = ((exp1DIdx a).val + ps.length + 1) % k) := by
            simp only [exp1DNextIdxOk, hlast]
            have hmod : (((exp1DIdx a).val + ps.length) % k + 1) % k =
                ((exp1DIdx a).val + ps.length + 1) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod]
          by_cases ht : t.val = ps.length + 1
          · have hbeq : (exp1DIdx b).val = ((exp1DIdx a).val + ps.length + 1) % k :=
              (hkey hps1).mp ht
            have hbfin : exp1DIdx b =
                ⟨((exp1DIdx a).val + ps.length + 1) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hbeq
            simp only [hps_lt, hps1, hj, ht, and_self, ↓reduceIte, Option.bind_some,
              exp1DStep, hta, htb, show (2 : ℕ) ≠ 3 by omega, hnext_eq, hbeq, decide_true,
              List.length_append, List.length_singleton]
            simp [restorePs_append_singleton, List.append_assoc, hbfin]
          · have hbne : (exp1DIdx b).val ≠ ((exp1DIdx a).val + ps.length + 1) % k :=
              fun h => ht ((hkey hps1).mpr h)
            simp only [hps_lt, hps1, hj, ht, and_self, and_false, ↓reduceIte, Option.bind_some,
              Option.bind_none]
            simp only [exp1DStep, htb, ↓reduceIte, hnext_eq, decide_eq_true_eq, hbne]
        · by_cases ht : t.val = ps.length + 1
          · simp only [hps_lt, hps1, hj, ht, and_self, and_false, ↓reduceIte, Option.bind_some,
              Option.bind_none, exp1DStep, hta, show (2 : ℕ) ≠ 3 by omega]
          · simp [hps_lt, hj, hps1, ht]
      · -- `ps.length = k - 1`: both sides return `none`!
        have hps_eq : ps.length = k - 1 := by omega
        by_cases hj : (exp1DIdx a).val = (g.1.val + 1) % k
        · obtain ⟨bLast, cLast, hlast⟩ := getLast_flush buf g (exp1DIdx a) (exp1DBit a) (exp1DCar a) ps
          have hnext_false : exp1DNextIdxOk (buf ++ [g, (exp1DIdx a, exp1DBit a, exp1DCar a)] ++
              restorePs (exp1DIdx a) ps) (exp1DIdx b) = false := by
            simp only [exp1DNextIdxOk, hlast]
            have hmod : (((exp1DIdx a).val + ps.length) % k + 1) % k = (exp1DIdx a).val := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have heq : (exp1DIdx a).val + ps.length + 1 = (exp1DIdx a).val + k := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
            rw [hmod]
            exact decide_eq_false hne_val.symm
          simp only [hps_lt, hps1, hj, and_self, false_and, ↓reduceIte, Option.bind_some,
            Option.bind_none, exp1DStep, htb, hnext_false, Bool.false_eq_true]
        · simp [hps_lt, hps1, hj]
    · have hps1 : ¬ (ps.length + 1 < k) := by omega
      simp [hps_lt, hps1]

private lemma exp1DEval_R1 {k : ℕ} (hk : 2 ≤ k) (u v : List (Fin (16 * k)))
    (a b : Fin (16 * k)) (hok : exp1DAllowed a b = true)
    (hta : (exp1DTag a).val = 0) (htb : (exp1DTag b).val = 0) :
    exp1DEval (u ++ a :: b :: v) =
      exp1DEval (u ++ exp1DEnc k ⟨1, by omega⟩ (exp1DIdx a) (exp1DBit a) (exp1DCar a) ::
        exp1DEnc k ⟨2, by omega⟩ (exp1DIdx b) (exp1DBit b) (exp1DCar b) :: v) := by
  unfold exp1DEval
  rw [exp1DEvalFrom_append, exp1DEvalFrom_append]
  simp only [exp1DEvalFrom]
  cases exp1DEvalFrom (some (.normal [])) u with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    rw [exp1DStep_R1 hk a b hok hta htb st]

private lemma exp1DEval_R2 {k : ℕ} (u v : List (Fin (16 * k)))
    (a b : Fin (16 * k)) (hta : (exp1DTag a).val = 2) (htb : (exp1DTag b).val = 0)
    (hne : exp1DIdx a ≠ exp1DIdx b) :
    exp1DEval (u ++ a :: b :: v) =
      exp1DEval (u ++ exp1DEnc k ⟨3, by omega⟩
        ⟨((exp1DIdx b).val + k - (exp1DIdx a).val) % k,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (exp1DIdx a).isLt)⟩
        (exp1DBit b) (exp1DCar b) :: a :: v) := by
  unfold exp1DEval
  rw [exp1DEvalFrom_append, exp1DEvalFrom_append]
  simp only [exp1DEvalFrom]
  cases exp1DEvalFrom (some (.normal [])) u with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    rw [exp1DStep_R2 a b hta htb hne st]

/-- Any word containing a forbidden bigram `(a, b)` (`exp1DAllowed a b = false`) CANNOT evaluate
    to a valid counting buffer! -/
lemma exp1DEval_forb_not_valid {k : ℕ} (_hk : 2 ≤ k) (u v : List (Fin (16 * k)))
    (a b : Fin (16 * k)) (hforb : exp1DAllowed a b = false)
    (buf : List (Fin k × Bool × Bool))
    (heval : exp1DEval (u ++ a :: b :: v) = some (.normal buf)) :
    ¬ isValidCountingBuf k buf := by
  intro hval
  unfold exp1DEval at heval
  rw [exp1DEvalFrom_append] at heval
  simp only [exp1DEvalFrom] at heval
  cases hu : exp1DEvalFrom (some (.normal [])) u with
  | none => rw [hu, Option.bind_none, Option.bind_none, exp1DEvalFrom_none] at heval; cases heval
  | some st0 =>
    rw [hu, Option.bind_some] at heval
    cases hst1 : exp1DStep st0 a with
    | none => rw [hst1, Option.bind_none, exp1DEvalFrom_none] at heval; cases heval
    | some st1 =>
      rw [hst1, Option.bind_some] at heval
      cases hst2 : exp1DStep st1 b with
      | none => rw [hst2, exp1DEvalFrom_none] at heval; cases heval
      | some st2 =>
        rw [hst2] at heval
        have hpref := exp1DEvalFrom_prefix heval
        change stateBuf st2 <+: buf at hpref
        -- Case split on `st0` and the tags of `a, b`!
        cases st0 with
        | normal buf0 =>
          simp only [exp1DStep] at hst1
          split_ifs at hst1 with hta0 hna hta1 hna1
          · -- `a` is `C` (tag 0), `st1 = .normal (buf0 ++ [a])`
            cases hst1
            simp only [exp1DStep] at hst2
            split_ifs at hst2 with htb0 hnb htb1 hnb1
            · -- `a` is `C`, `b` is `C`: both appear adjacently in `stateBuf st2`!
              cases hst2
              have hlen2 : (buf0 ++ [(exp1DIdx a, exp1DBit a, exp1DCar a)] ++
                  [(exp1DIdx b, exp1DBit b, exp1DCar b)]).length ≤ buf.length := hpref.length_le
              have hp1 : buf0.length < buf.length := by simp at hlen2; omega
              have hp2 : buf0.length + 1 < buf.length := by simp at hlen2; omega
              have hga : buf[buf0.length]'hp1 = (exp1DIdx a, exp1DBit a, exp1DCar a) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length) (by simp [stateBuf])
                simp [stateBuf] at h; exact h.symm
              have hgb : buf[buf0.length + 1]'hp2 = (exp1DIdx b, exp1DBit b, exp1DCar b) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length + 1) (by simp [stateBuf])
                simp [stateBuf] at h; exact h.symm
              have hva : exp1DValid a = true := by
                have h := hval.1 buf0.length hp1; rw [hga] at h
                simp only [exp1DValid, hta0, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hvb : exp1DValid b = true := by
                have h := hval.1 (buf0.length + 1) hp2; rw [hgb] at h
                simp only [exp1DValid, htb0, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hadj := hval.2.1 buf0.length hp2
              rw [hga, hgb] at hadj
              simp [exp1DAllowed, hva, hvb, hta0, htb0, hadj] at hforb
            · -- `a` is `C`, `b` is `G`: `a` is at `buf0.length`; `b` is `g` of `st2 = inExc`.
              cases hst2
              obtain ⟨hp2, hgb⟩ := exp1DEvalFrom_inExc_flush v
                (buf0 ++ [(exp1DIdx a, exp1DBit a, exp1DCar a)]) buf
                (exp1DIdx b, exp1DBit b, exp1DCar b) [] heval
              simp only [List.length_append, List.length_singleton] at hp2 hgb
              have hp1 : buf0.length < buf.length := by omega
              have hga : buf[buf0.length]'hp1 = (exp1DIdx a, exp1DBit a, exp1DCar a) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length) (by simp [stateBuf])
                simp [stateBuf] at h; exact h.symm
              have hva : exp1DValid a = true := by
                have h := hval.1 buf0.length hp1; rw [hga] at h
                simp only [exp1DValid, hta0, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hvb : exp1DValid b = true := by
                have h := hval.1 (buf0.length + 1) hp2; rw [hgb] at h
                simp only [exp1DValid, htb1, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hadj := hval.2.1 buf0.length hp2
              rw [hga, hgb] at hadj
              simp [exp1DAllowed, hva, hvb, hta0, htb1, hadj] at hforb
          · -- `a` is `G` (tag 1), `st1 = .inExc buf0 (a) []`
            cases hst1
            simp only [exp1DStep] at hst2
            split_ifs at hst2 with htb3 hpb htb2 hwb
            · -- `a` is `G`, `b` is `P` with `idx b = 1`!
              cases hst2
              have hvb : exp1DValid b = true := by
                simp only [exp1DValid, htb3, ↓reduceIte, decide_eq_true_eq]
                simp at hpb; omega
              obtain ⟨hp1, hga⟩ := exp1DEvalFrom_inExc_flush v buf0 buf
                (exp1DIdx a, exp1DBit a, exp1DCar a) [(exp1DBit b, exp1DCar b)] heval
              have hva : exp1DValid a = true := by
                have h := hval.1 buf0.length hp1; rw [hga] at h
                simp only [exp1DValid, hta1, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              simp only [List.length_nil, zero_add] at hpb
              simp [exp1DAllowed, hva, hvb, hta1, htb3, hpb.2] at hforb
            · -- `a` is `G`, `b` is `W`: both flushed adjacently at `buf0.length` and `buf0.length + 1`!
              cases hst2
              have hlen2 := hpref.length_le
              simp only [stateBuf, restorePs, List.mapIdx_nil, List.append_nil, List.length_append,
                List.length_cons, List.length_nil] at hlen2
              have hp1 : buf0.length < buf.length := by omega
              have hp2 : buf0.length + 1 < buf.length := by omega
              have hga : buf[buf0.length]'hp1 = (exp1DIdx a, exp1DBit a, exp1DCar a) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length) (by simp [stateBuf])
                simp [stateBuf, restorePs] at h; exact h.symm
              have hgb : buf[buf0.length + 1]'hp2 = (exp1DIdx b, exp1DBit b, exp1DCar b) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length + 1) (by simp [stateBuf])
                simp [stateBuf, restorePs] at h; exact h.symm
              have hva : exp1DValid a = true := by
                have h := hval.1 buf0.length hp1; rw [hga] at h
                simp only [exp1DValid, hta1, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hvb : exp1DValid b = true := by
                have h := hval.1 (buf0.length + 1) hp2; rw [hgb] at h
                simp only [exp1DValid, htb2, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hadj := hval.2.1 buf0.length hp2
              rw [hga, hgb] at hadj
              simp [exp1DAllowed, hva, hvb, hta1, htb2, hadj] at hforb
        | inExc buf0 g ps =>
          simp only [exp1DStep] at hst1
          split_ifs at hst1 with hta3 hpa hta2 hwa
          · -- `a` is `P` (tag 3), `st1 = .inExc buf0 g (ps ++ [(bit a, car a)])`
            cases hst1
            have hva : exp1DValid a = true := by
              simp only [exp1DValid, hta3, ↓reduceIte, decide_eq_true_eq]; omega
            simp only [exp1DStep] at hst2
            split_ifs at hst2 with htb3 hpb htb2 hwb
            · -- `a` is `P`, `b` is `P` with `idx b = idx a + 1`!
              cases hst2
              simp only [List.length_append, List.length_singleton] at hpb
              have hvb : exp1DValid b = true := by
                simp only [exp1DValid, htb3, ↓reduceIte, decide_eq_true_eq]; omega
              have hidx_eq : (exp1DIdx b).val = (exp1DIdx a).val + 1 := by omega
              simp [exp1DAllowed, hva, hvb, hta3, htb3, hidx_eq] at hforb
            · -- `a` is `P`, `b` is `W`! Flushes `b` and `restorePs b (ps ++ [a])` into `buf`!
              cases hst2
              have hlen2 := hpref.length_le
              simp only [stateBuf, restorePs_append_singleton, List.length_append, List.length_cons,
                List.length_nil, length_restorePs] at hlen2
              have hpb_lt : buf0.length + 1 < buf.length := by omega
              have hgb : buf[buf0.length + 1]'hpb_lt = (exp1DIdx b, exp1DBit b, exp1DCar b) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length + 1) (by
                  simp [stateBuf, restorePs_append_singleton, length_restorePs])
                simp [stateBuf, restorePs_append_singleton] at h
                exact h.symm
              have hvb : exp1DValid b = true := by
                have h := hval.1 (buf0.length + 1) hpb_lt; rw [hgb] at h
                simp only [exp1DValid, htb2, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              have hpa_pos : buf0.length + 2 + ps.length < buf.length := by omega
              have hga : buf[buf0.length + 2 + ps.length]'hpa_pos =
                  (⟨((exp1DIdx b).val + ps.length + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (exp1DIdx b).isLt)⟩,
                    exp1DBit a, exp1DCar a) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length + 2 + ps.length) (by
                  simp [stateBuf, restorePs_append_singleton, length_restorePs]; omega)
                simp only [stateBuf, restorePs_append_singleton, ← List.append_assoc] at h
                rw [List.getElem_append_right (by simp [length_restorePs]; omega)] at h
                simp only [List.length_append, List.length_cons, List.length_nil,
                  length_restorePs] at h
                have hsub' : buf0.length + 2 + ps.length - (buf0.length + 2 + ps.length) = 0 := by omega
                simpa [hsub'] using h.symm
              have hcheck := hval.1 (buf0.length + 2 + ps.length) hpa_pos
              rw [hga] at hcheck
              have hrec : ((exp1DIdx b).val + (exp1DIdx a).val) % k ≠ 0 ∨ exp1DCar a = true := by
                have heq : (exp1DIdx b).val + ps.length + 1 = (exp1DIdx b).val + (exp1DIdx a).val := by
                  omega
                rw [heq] at hcheck; exact hcheck
              simp only [exp1DAllowed, hva, hvb, Bool.and_self, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hta3, htb2, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hforb
              rcases hrec with h1 | h2
              · exact hforb.1 h1
              · rw [h2] at hforb; exact Bool.noConfusion hforb.2
          · -- `a` is `W` (tag 2), `st1 = .normal (buf0 ++ [g, a] ++ restorePs a ps)`!
            cases hst1
            have hflush_pref : buf0 ++ [g, (exp1DIdx a, exp1DBit a, exp1DCar a)] ++
                restorePs (exp1DIdx a) ps <+: buf :=
              List.IsPrefix.trans (exp1DStep_prefix hst2) hpref
            have hlen_f := hflush_pref.length_le
            simp only [List.length_append, List.length_cons, List.length_nil, length_restorePs] at hlen_f
            have hpa_lt : buf0.length + 1 < buf.length := by omega
            have hga : buf[buf0.length + 1]'hpa_lt = (exp1DIdx a, exp1DBit a, exp1DCar a) := by
              have h := List.IsPrefix.getElem hflush_pref (i := buf0.length + 1) (by
                simp [length_restorePs])
              simp at h; exact h.symm
            have hva : exp1DValid a = true := by
              have h := hval.1 (buf0.length + 1) hpa_lt; rw [hga] at h
              simp only [exp1DValid, hta2, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte,
                Bool.or_eq_true, decide_eq_true_eq]
              exact h
            obtain ⟨bLast, cLast, hlast⟩ := getLast_flush buf0 g (exp1DIdx a) (exp1DBit a) (exp1DCar a) ps
            simp only [exp1DStep] at hst2
            split_ifs at hst2 with htb0 hnb htb1 hnb1
            · -- `a` is `W`, `b` is `C`!
              cases hst2
              have hpb_pos : buf0.length + 2 + ps.length < buf.length := by
                have h := hpref.length_le
                simp only [stateBuf, List.length_append, List.length_cons, List.length_nil,
                  length_restorePs] at h
                omega
              have hgb : buf[buf0.length + 2 + ps.length]'hpb_pos =
                  (exp1DIdx b, exp1DBit b, exp1DCar b) := by
                have h := List.IsPrefix.getElem hpref (i := buf0.length + 2 + ps.length) (by
                  simp [stateBuf, length_restorePs]; omega)
                simp only [stateBuf] at h
                rw [List.getElem_append_right (by simp [length_restorePs]; omega)] at h
                simp only [List.length_append, List.length_cons, List.length_nil,
                  length_restorePs] at h
                have hsub : buf0.length + 2 + ps.length - (buf0.length + 2 + ps.length) = 0 := by omega
                simpa [hsub] using h.symm
              have hvb : exp1DValid b = true := by
                have h := hval.1 (buf0.length + 2 + ps.length) hpb_pos; rw [hgb] at h
                simp only [exp1DValid, htb0, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              simp only [exp1DAllowed, hva, hvb, Bool.and_self, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hta2, htb0] at hforb
              split_ifs at hforb with heq_idx
              -- `exp1DIdx b = exp1DIdx a` forces `ps.length = k - 1`, so distance is `k`!
              simp only [exp1DNextIdxOk, hlast, decide_eq_true_eq] at hnb
              rw [heq_idx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hnb
              have hps_eq : ps.length = k - 1 := by
                by_cases hlt : (exp1DIdx a).val + ps.length + 1 < k
                · rw [Nat.mod_eq_of_lt hlt] at hnb; omega
                · have hlt2 : (exp1DIdx a).val + ps.length + 1 - k < k := by
                    have := (exp1DIdx a).isLt; omega
                  have hadd : (exp1DIdx a).val + ps.length + 1 =
                      ((exp1DIdx a).val + ps.length + 1 - k) + k := by omega
                  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hnb
                  omega
              have hdist : buf0.length + 1 + k < buf.length := by omega
              have hstep := hval.2.2 (buf0.length + 1) hdist
              have heq_pos : buf0.length + 1 + k = buf0.length + 2 + ps.length := by omega
              simp only [heq_pos] at hstep
              rw [hga, hgb] at hstep
              dsimp only at hstep
              simp [hstep] at hforb
            · -- `a` is `W`, `b` is `G`!
              cases hst2
              let buf1 := buf0 ++ [g, (exp1DIdx a, exp1DBit a, exp1DCar a)] ++
                restorePs (exp1DIdx a) ps
              obtain ⟨hpb_pos, hgb⟩ := exp1DEvalFrom_inExc_flush v buf1 buf
                (exp1DIdx b, exp1DBit b, exp1DCar b) [] heval
              have hlen_buf1 : buf1.length = buf0.length + 2 + ps.length := by
                simp [buf1, length_restorePs]; omega
              have hvb : exp1DValid b = true := by
                have h := hval.1 buf1.length hpb_pos; rw [hgb] at h
                simp only [exp1DValid, htb1, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  Bool.or_eq_true, decide_eq_true_eq]
                exact h
              simp only [exp1DAllowed, hva, hvb, Bool.and_self, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hta2, htb1] at hforb
              split_ifs at hforb with heq_idx
              simp only [exp1DNextIdxOk, hlast, decide_eq_true_eq] at hnb1
              rw [heq_idx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hnb1
              have hps_eq : ps.length = k - 1 := by
                by_cases hlt : (exp1DIdx a).val + ps.length + 1 < k
                · rw [Nat.mod_eq_of_lt hlt] at hnb1; omega
                · have hlt2 : (exp1DIdx a).val + ps.length + 1 - k < k := by
                    have := (exp1DIdx a).isLt; omega
                  have hadd : (exp1DIdx a).val + ps.length + 1 =
                      ((exp1DIdx a).val + ps.length + 1 - k) + k := by omega
                  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hnb1
                  omega
              have hdist : buf0.length + 1 + k < buf.length := by omega
              have hstep := hval.2.2 (buf0.length + 1) hdist
              have heq_pos : buf0.length + 1 + k = buf1.length := by omega
              simp only [heq_pos] at hstep
              rw [hga, hgb] at hstep
              dsimp only at hstep
              simp [hstep] at hforb

/-- The `{0, 1}`-valued automaton state of `exp1DOp k` at chain length `L`. -/
noncomputable def exp1DStateVec (k L : ℕ) : QState (16 * k) (Fin L) := by
  classical
  exact fun s =>
    match exp1DEval (List.ofFn s) with
    | some (.normal buf) => if isValidCountingBuf k buf then 1 else 0
    | _ => 0

private lemma list_ofFn_setTwoQ_adj1D {d L : ℕ} (t : Fin L → Fin d) (i : Fin L) (hi : i.val + 1 < L)
    (a b : Fin d) :
    let u : List (Fin d) := List.ofFn fun m : Fin i.val => t ⟨m.val, lt_trans m.isLt i.isLt⟩
    let v : List (Fin d) :=
      List.ofFn fun m : Fin (L - (i.val + 2)) => t ⟨i.val + 2 + m.val, by omega⟩
    List.ofFn (setTwoQ t i ⟨i.val + 1, hi⟩ a b) = u ++ a :: b :: v := by
  intro u v
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  apply List.ext_getElem
  · simp [u, v]; omega
  · intro m hm1 hm2
    have hmL : m < L := by simpa using hm1
    rw [List.getElem_ofFn]
    by_cases h1 : m < i.val
    · rw [List.getElem_append_left (by simp [u]; exact h1)]
      have hne1 : (⟨m, hmL⟩ : Fin L) ≠ i := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hne2 : (⟨m, hmL⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      simp [u, setTwoQ, hne1, hne2]
    · rw [List.getElem_append_right (by simp [u]; omega)]
      simp only [u, List.length_ofFn]
      by_cases h2 : m = i.val
      · have hsub : m - i.val = 0 := by omega
        have heq : (⟨m, hmL⟩ : Fin L) = i := Fin.ext h2
        simp [hsub, heq, setTwoQ_first]
      · by_cases h3 : m = i.val + 1
        · have hsub : m - i.val = 1 := by omega
          have heq : (⟨m, hmL⟩ : Fin L) = ⟨i.val + 1, hi⟩ := Fin.ext h3
          simp [hsub, heq, setTwoQ_second _ hne]
        · have hsub : m - i.val = (m - (i.val + 2)) + 2 := by omega
          have hne1 : (⟨m, hmL⟩ : Fin L) ≠ i := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
          have hne2 : (⟨m, hmL⟩ : Fin L) ≠ ⟨i.val + 1, hi⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          simp only [hsub, List.getElem_cons_succ, v, List.getElem_ofFn, setTwoQ, hne1, hne2,
            ↓reduceIte]
          congr 1; exact Fin.ext (by dsimp; omega)

/-- For EVERY chain length `L`, `exp1DStateVec k L` satisfies every local bond constraint of `exp1DOp k`. -/
lemma exp1DStateVec_satisfies_bonds {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    ∀ (i : Fin L) (hi : i.val + 1 < L),
      applyTwoSiteQ (exp1DOp k) i ⟨i.val + 1, hi⟩ (exp1DStateVec k L) = 0 := by
  classical
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (exp1DOp k) hne]
  intro t
  rw [mem_opKerQ_exp1DOp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hforb
    simp only [sliceQ, exp1DStateVec]
    rw [list_ofFn_setTwoQ_adj1D t i hi a b]
    cases he : exp1DEval (_ ++ a :: b :: _) with
    | none => rfl
    | some st =>
      cases st with
      | inExc _ _ _ => rfl
      | normal buf =>
        have hnot := exp1DEval_forb_not_valid hk _ _ a b hforb buf he
        simp [hnot]
  · intro a b hok hta htb
    simp only [sliceQ, exp1DStateVec]
    rw [list_ofFn_setTwoQ_adj1D t i hi a b, list_ofFn_setTwoQ_adj1D t i hi]
    rw [exp1DEval_R1 hk _ _ a b hok hta htb]
  · intro a b _ hta htb hne_idx
    simp only [sliceQ, exp1DStateVec]
    rw [list_ofFn_setTwoQ_adj1D t i hi a b, list_ofFn_setTwoQ_adj1D t i hi]
    rw [exp1DEval_R2 _ _ a b hta htb hne_idx]

/-- **1D Exponential Lower Bound Witness**: `exp1DOp k` is 1D open frustration-free at
    `L = k * 2^k` for EVERY `k ≥ 2`! -/
theorem isFF1DOpenQ_exp1DOp {k : ℕ} (hk : 2 ≤ k) :
    IsFF1DOpenQ (exp1DOp k) (k * 2 ^ k) := by
  classical
  let L := k * 2 ^ k
  refine ⟨exp1DStateVec k L, ?_, exp1DStateVec_satisfies_bonds hk L⟩
  -- Explicit pure-`C` binary counting configuration `s₀` of length `L = k * 2^k`!
  let s₀ : Fin L → Fin (16 * k) := fun p =>
    let m := p.val / k
    let r : Fin k := ⟨p.val % k, Nat.mod_lt _ (by omega)⟩
    exp1DEnc k ⟨0, by omega⟩ r (natBit m r.val) (natCarry m r.val)
  let buf₀ : List (Fin k × Bool × Bool) := List.ofFn fun p : Fin L =>
    let m := p.val / k
    let r : Fin k := ⟨p.val % k, Nat.mod_lt _ (by omega)⟩
    (r, natBit m r.val, natCarry m r.val)
  -- Show `exp1DEval (List.ofFn s₀) = some (.normal buf₀)`.
  have heval_prefix : ∀ (n : ℕ) (hn : n ≤ L),
      exp1DEval (List.ofFn fun p : Fin n => s₀ ⟨p.val, lt_of_lt_of_le p.isLt hn⟩) =
        some (.normal (List.ofFn fun p : Fin n =>
          (⟨p.val % k, Nat.mod_lt _ (by omega)⟩, natBit (p.val / k) (p.val % k),
            natCarry (p.val / k) (p.val % k)))) := by
    intro n
    induction n with
    | zero => intro _; simp [exp1DEval, exp1DEvalFrom]
    | succ n ih =>
      intro hn
      have hsplit_s : (List.ofFn fun p : Fin (n + 1) => s₀ ⟨p.val, lt_of_lt_of_le p.isLt hn⟩) =
          (List.ofFn fun p : Fin n => s₀ ⟨p.val, by omega⟩) ++ [s₀ ⟨n, hn⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_ofFn] at hi1
          by_cases hin : i < n
          · rw [List.getElem_append_left (by simp; exact hin)]
            simp only [List.getElem_ofFn]
          · have hieq : i = n := by omega
            subst hieq
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      have hsplit_b :
          (List.ofFn fun p : Fin (n + 1) =>
            ((⟨p.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k), natBit (p.val / k) (p.val % k),
              natCarry (p.val / k) (p.val % k))) =
          (List.ofFn fun p : Fin n =>
            ((⟨p.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k), natBit (p.val / k) (p.val % k),
              natCarry (p.val / k) (p.val % k))) ++
          [((⟨n % k, Nat.mod_lt _ (by omega)⟩ : Fin k), natBit (n / k) (n % k),
            natCarry (n / k) (n % k))] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_ofFn] at hi1
          by_cases hin : i < n
          · rw [List.getElem_append_left (by simp; exact hin)]
            simp only [List.getElem_ofFn]
          · have hieq : i = n := by omega
            subst hieq
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      rw [hsplit_s, hsplit_b]
      unfold exp1DEval
      rw [exp1DEvalFrom_append]
      change exp1DEvalFrom (exp1DEval _) [s₀ ⟨n, hn⟩] = _
      rw [ih (by omega)]
      simp only [exp1DEvalFrom, Option.bind_some, exp1DStep, s₀, exp1DTag_enc, exp1DIdx_enc,
        exp1DBit_enc, exp1DCar_enc, ↓reduceIte]
      have hnext : exp1DNextIdxOk (List.ofFn fun p : Fin n =>
          ((⟨p.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k), natBit (p.val / k) (p.val % k),
            natCarry (p.val / k) (p.val % k))) ⟨n % k, Nat.mod_lt _ (by omega)⟩ = true := by
        cases n with
        | zero => simp [exp1DNextIdxOk]
        | succ n' =>
          have hlast : (List.ofFn fun p : Fin (n' + 1) =>
              ((⟨p.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k), natBit (p.val / k) (p.val % k),
                natCarry (p.val / k) (p.val % k))).getLast? =
              some (⟨n' % k, Nat.mod_lt _ (by omega)⟩, natBit (n' / k) (n' % k),
                natCarry (n' / k) (n' % k)) := by
            rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel,
              List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
          simp only [exp1DNextIdxOk, hlast, decide_eq_true_eq]
          exact (mod_add_left_mod n' 1 k).symm
      simp [hnext]
  have heval : exp1DEval (List.ofFn s₀) = some (.normal buf₀) := by
    simpa [buf₀] using heval_prefix L le_rfl
  -- Show `isValidCountingBuf k buf₀` holds!
  have hvalid_buf : isValidCountingBuf k buf₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [buf₀, List.length_ofFn] at hp
      simp only [buf₀, List.getElem_ofFn]
      by_cases h0 : p % k = 0
      · right; rw [h0]; exact natCarry_zero _
      · left; exact h0
    · intro p hp
      simp only [buf₀, List.length_ofFn] at hp
      simp only [buf₀, List.getElem_ofFn, exp1DAdjNorm, Bool.and_eq_true]
      have hmod : (p + 1) % k = (p % k + 1) % k := (mod_add_left_mod p 1 k).symm
      refine ⟨decide_eq_true hmod, ?_⟩
      split_ifs with hlt
      · have hmod' : (p + 1) % k = p % k + 1 := by rw [hmod, Nat.mod_eq_of_lt hlt]
        have hdiv : (p + 1) / k = p / k := by
          have hdm : k * (p / k) + p % k = p := Nat.div_add_mod p k
          have heq : p + 1 = (p % k + 1) + k * (p / k) := by omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
        rw [hmod', hdiv, natCarry_succ]; simp
      · have htop : p % k = k - 1 := by have := Nat.mod_lt p (by omega : 0 < k); omega
        have hm_lt : p / k < 2 ^ k := Nat.div_lt_of_lt_mul (by dsimp [L] at hp; omega)
        rw [htop, natBit_and_natCarry_top (p / k) k (by omega) hm_lt]
        have hne : p / k ≠ 2 ^ k - 1 := by
          intro heq
          have hdm : k * (p / k) + p % k = p := Nat.div_add_mod p k
          rw [heq, htop] at hdm
          have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          have htop_L : k * (2 ^ k - 1) + (k - 1) + 1 = k * 2 ^ k := by
            have h1 : k * (2 ^ k - 1) + k = k * 2 ^ k := by rw [← Nat.mul_succ]; congr 1; omega
            omega
          dsimp [L] at hp; omega
        simp [hne]
    · intro p hp
      simp only [buf₀, List.length_ofFn] at hp
      simp only [buf₀, List.getElem_ofFn]
      have hmod : (p + k) % k = p % k := Nat.add_mod_right p k
      have hdiv : (p + k) / k = p / k + 1 := Nat.add_div_right p (by omega)
      rw [hmod, hdiv, natBit_succ]
  intro h0
  have hval := congr_fun h0 s₀
  simp only [exp1DStateVec, Pi.zero_apply, heval, hvalid_buf, ↓reduceIte] at hval
  exact one_ne_zero hval

/-! #### Part 3B: Excursion Collapse, Walker Verification & Frustration at `L = k * 2^k + 2 * k + 2` -/

/-- Number of `G` and `P` cells in a configuration `s`: strictly decreases under backward
    collapses `P W → W C` and `G W → C C`! -/
def countGP {k L : ℕ} (s : Fin L → Fin (16 * k)) : ℕ :=
  (Finset.univ.filter fun i : Fin L => (exp1DTag (s i)).val = 1 ∨ (exp1DTag (s i)).val = 3).card

/-- **1D Exponential Frustration Upper Bound**: `exp1DOp k` is 1D open frustrated at
    `L = k * 2^k + 2 * k + 2` for EVERY `k ≥ 2`! -/
theorem not_isFF1DOpenQ_exp1DOp {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsFF1DOpenQ (exp1DOp k) (k * 2 ^ k + 2 * k + 2) := by
  classical
  let L := k * 2 ^ k + 2 * k + 2
  rintro ⟨ψ, hψ_ne, hψ⟩
  -- Helper 1: any forbidden adjacent pair kills `ψ s`.
  have hkill_forb : ∀ (s : Fin L → Fin (16 * k)) (i : Fin L) (hi : i.val + 1 < L),
      exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) = false → ψ s = 0 := by
    intro s i hi hforb
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOp k) hne ψ).mp (hψ i hi)) s
    rw [mem_opKerQ_exp1DOp_iff] at hker
    have h0 := hker.1 (s i) (s ⟨i.val + 1, hi⟩) hforb
    simpa [sliceQ, setTwoQ_self] using h0
  -- Helper 2: R1 rewrite on adjacent pair `(i, i+1)`.
  have hrew_R1 : ∀ (s : Fin L → Fin (16 * k)) (i : Fin L) (hi : i.val + 1 < L)
      (a b : Fin (16 * k)), exp1DAllowed a b = true →
      (exp1DTag a).val = 0 → (exp1DTag b).val = 0 →
      ψ (setTwoQ s i ⟨i.val + 1, hi⟩ a b) =
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩
          (exp1DEnc k ⟨1, by omega⟩ (exp1DIdx a) (exp1DBit a) (exp1DCar a))
          (exp1DEnc k ⟨2, by omega⟩ (exp1DIdx b) (exp1DBit b) (exp1DCar b))) := by
    intro s i hi a b hok hta htb
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOp k) hne ψ).mp (hψ i hi)) s
    rw [mem_opKerQ_exp1DOp_iff] at hker
    exact hker.2.1 a b hok hta htb
  -- Helper 3: R2 rewrite on adjacent pair `(i, i+1)`.
  have hrew_R2 : ∀ (s : Fin L → Fin (16 * k)) (i : Fin L) (hi : i.val + 1 < L)
      (a b : Fin (16 * k)), exp1DAllowed a b = true →
      (exp1DTag a).val = 2 → (exp1DTag b).val = 0 → exp1DIdx a ≠ exp1DIdx b →
      ψ (setTwoQ s i ⟨i.val + 1, hi⟩ a b) =
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩
          (exp1DEnc k ⟨3, by omega⟩
            ⟨((exp1DIdx b).val + k - (exp1DIdx a).val) % k,
              Nat.mod_lt _ (by omega)⟩
            (exp1DBit b) (exp1DCar b)) a) := by
    intro s i hi a b hok hta htb hne_idx
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOp k) hne ψ).mp (hψ i hi)) s
    rw [mem_opKerQ_exp1DOp_iff] at hker
    exact hker.2.2 a b hok hta htb hne_idx
  -- Helper 4: any config `s` with pure `C`'s on `[1, L - k)` has `ψ s = 0`!
  have hpure_zero : ∀ s : Fin L → Fin (16 * k),
      (∀ (i : Fin L), 1 ≤ i.val → i.val < L - k → (exp1DTag (s i)).val = 0) →
      ψ s = 0 := by
    intro s hpure
    by_contra hne0
    have hall_ok : ∀ (i : Fin L) (hi : i.val + 1 < L),
        exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) = true := by
      intro i hi
      cases h : exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) with
      | true => rfl
      | false => exact absurd (hkill_forb s i hi h) hne0
    have hadj_pure : ∀ (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p + 1 < L - k),
        exp1DAdjNorm k (exp1DIdx (s ⟨p, by omega⟩)) (exp1DBit (s ⟨p, by omega⟩))
          (exp1DCar (s ⟨p, by omega⟩)) (exp1DIdx (s ⟨p + 1, by omega⟩))
          (exp1DCar (s ⟨p + 1, by omega⟩)) = true := by
      intro p hp1 hp2
      have hok := exp1DAllowed_body (hall_ok ⟨p, by omega⟩ (by dsimp; omega))
      have ht1 := hpure ⟨p, by omega⟩ hp1 (by dsimp; omega)
      have ht2 := hpure ⟨p + 1, by omega⟩ (by dsimp; omega) hp2
      simp only [ht1, ht2] at hok
      exact hok
    have hvalid_pure : ∀ (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p < L - k),
        exp1DValid (s ⟨p, by omega⟩) = true := by
      intro p hp1 hp2
      exact exp1DAllowed_valid_left (hall_ok ⟨p, by omega⟩ (by dsimp; omega))
    -- Core walker check: for every `2 ≤ p` with `p + k < L - k`, `bit(p + k) = xor (bit p) (car p)`!
    have hwalk_check : ∀ (p : ℕ) (hp2 : 2 ≤ p) (hpk : p + k < L - k),
        exp1DBit (s ⟨p + k, by omega⟩) =
          xor (exp1DBit (s ⟨p, by omega⟩)) (exp1DCar (s ⟨p, by omega⟩)) := by
      intro p hp2 hpk
      let a0 := s ⟨p - 1, by omega⟩
      let b0 := s ⟨p, by omega⟩
      let g0 := exp1DEnc k ⟨1, by omega⟩ (exp1DIdx a0) (exp1DBit a0) (exp1DCar a0)
      let w0 := exp1DEnc k ⟨2, by omega⟩ (exp1DIdx b0) (exp1DBit b0) (exp1DCar b0)
      -- Index progression along `[p, p + k]`.
      have hidx_step : ∀ (t : ℕ) (ht : t ≤ k),
          (exp1DIdx (s ⟨p + t, by omega⟩)).val = ((exp1DIdx b0).val + t) % k := by
        intro t
        induction t with
        | zero => intro _; simpa [b0] using (Nat.mod_eq_of_lt (exp1DIdx b0).isLt).symm
        | succ t ih =>
          intro ht
          have ha := hadj_pure (p + t) (by omega) (by omega)
          simp only [exp1DAdjNorm, Bool.and_eq_true, decide_eq_true_eq] at ha
          have heq_idx : (⟨p + t + 1, by omega⟩ : Fin L) = ⟨p + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx] at ha
          rw [ha.1, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      -- Define configuration `sw t` (for `0 ≤ t ≤ k - 1`) where `w0` has walked to `p + t`!
      let sw (t : ℕ) (ht : t ≤ k - 1) : Fin L → Fin (16 * k) := fun idx =>
        if idx.val = p - 1 then g0
        else if hmid : p ≤ idx.val ∧ idx.val < p + t then
          let u := idx.val - p + 1
          let orig := s ⟨idx.val + 1, by omega⟩
          exp1DEnc k ⟨3, by omega⟩ ⟨u % k, Nat.mod_lt _ (by omega)⟩ (exp1DBit orig) (exp1DCar orig)
        else if idx.val = p + t then w0
        else s idx
      -- Show `ψ (sw t ht) = ψ s` by induction on `t ≤ k - 1`!
      have hsw_eq : ∀ (t : ℕ) (ht : t ≤ k - 1), ψ (sw t ht) = ψ s := by
        intro t
        induction t with
        | zero =>
          intro ht0
          have hok0 := hall_ok ⟨p - 1, by omega⟩ (by dsimp; omega)
          have heq_p : (⟨p - 1 + 1, by omega⟩ : Fin L) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_p] at hok0
          have ht1 := hpure ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have ht2 := hpure ⟨p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hrew := hrew_R1 s ⟨p - 1, by omega⟩ (by dsimp; omega) a0 b0 hok0 ht1 ht2
          have hL : setTwoQ s ⟨p - 1, by omega⟩ ⟨p - 1 + 1, by omega⟩ a0 b0 = s := by
            dsimp only [a0, b0]
            rw [← heq_p]
            exact setTwoQ_self s _ _
          have hR : setTwoQ s ⟨p - 1, by omega⟩ ⟨p - 1 + 1, by omega⟩ g0 w0 = sw 0 ht0 := by
            ext idx
            simp only [setTwoQ, sw, add_zero]
            by_cases h1 : idx = ⟨p - 1, by omega⟩
            · rw [h1]; simp
            · have h1v : idx.val ≠ p - 1 := fun e => h1 (Fin.ext e)
              by_cases h2 : idx = ⟨p - 1 + 1, by omega⟩
              · rw [h2]
                have hpeq : p - 1 + 1 = p := by omega
                simp [hpeq]
              · have h2v : idx.val ≠ p := fun e => h2 (Fin.ext (by dsimp; omega))
                have hnot : ¬ (p ≤ idx.val ∧ idx.val < p) := by omega
                simp [h1, h2, h1v, h2v, hnot]
          rw [hL, hR] at hrew
          exact hrew.symm
        | succ t ih =>
          intro ht
          have ht_prev : t ≤ k - 1 := by omega
          have hprev := ih ht_prev
          rw [← hprev]
          let i : Fin L := ⟨p + t, by omega⟩
          have hi : i.val + 1 < L := by dsimp [i]; omega
          let orig := s ⟨p + t + 1, by omega⟩
          have hidx_orig : (exp1DIdx orig).val = ((exp1DIdx b0).val + (t + 1)) % k := by
            simpa [orig, Nat.add_assoc] using hidx_step (t + 1) (by omega)
          have hne_idx : exp1DIdx w0 ≠ exp1DIdx orig := by
            intro heq
            have hv := congr_arg Fin.val heq
            simp only [w0, exp1DIdx_enc] at hv
            rw [hidx_orig] at hv
            have hb_lt := (exp1DIdx b0).isLt
            by_cases hlt : (exp1DIdx b0).val + (t + 1) < k
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hlt2 : (exp1DIdx b0).val + (t + 1) - k < k := by omega
              have hadd : (exp1DIdx b0).val + (t + 1) = ((exp1DIdx b0).val + (t + 1) - k) + k := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv; omega
          have hvw0 : exp1DValid w0 = true := by
            have hv := hvalid_pure p (by omega) (by omega)
            have ht0 := hpure ⟨p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            simp only [exp1DValid, ht0, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte] at hv
            simp only [exp1DValid, w0, exp1DTag_enc, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte,
              exp1DIdx_enc, exp1DCar_enc]
            exact hv
          have hvorig : exp1DValid orig = true := hvalid_pure (p + t + 1) (by omega) (by omega)
          have htorig : (exp1DTag orig).val = 0 := hpure ⟨p + t + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hok_wc : exp1DAllowed w0 orig = true := by
            simp only [exp1DAllowed, hvw0, hvorig, Bool.and_self, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, w0, exp1DTag_enc, htorig]
            split_ifs with heq
            · exact absurd heq.symm hne_idx
            · rfl
          have hrew := hrew_R2 (sw t ht_prev) i hi w0 orig hok_wc (by simp [w0, exp1DTag_enc]) htorig hne_idx
          have hdiff_mod : ((exp1DIdx orig).val + k - (exp1DIdx w0).val) % k = (t + 1) % k := by
            simp only [w0, exp1DIdx_enc]
            rw [hidx_orig]
            have hb_lt := (exp1DIdx b0).isLt
            by_cases hlt : (exp1DIdx b0).val + (t + 1) < k
            · rw [Nat.mod_eq_of_lt hlt]
              have heq : (exp1DIdx b0).val + (t + 1) + k - (exp1DIdx b0).val = (t + 1) + k := by omega
              rw [heq, Nat.add_mod_right]
            · have hlt2 : (exp1DIdx b0).val + (t + 1) - k < k := by omega
              have hadd : (exp1DIdx b0).val + (t + 1) = ((exp1DIdx b0).val + (t + 1) - k) + k := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              have heq : (exp1DIdx b0).val + (t + 1) - k + k - (exp1DIdx b0).val = t + 1 := by omega
              rw [heq]
          have hL : setTwoQ (sw t ht_prev) i ⟨i.val + 1, hi⟩ w0 orig = sw t ht_prev := by
            ext idx
            simp only [setTwoQ, sw]
            by_cases h1 : idx = i
            · rw [h1]
              have hn1 : i.val ≠ p - 1 := by dsimp [i]; omega
              simp [hn1, i]
            · by_cases h2 : idx = ⟨i.val + 1, hi⟩
              · rw [h2]
                have hn1 : i.val + 1 ≠ p - 1 := by dsimp [i]; omega
                simp [hn1, orig, i]
              · simp [h1, h2]
          have hR : setTwoQ (sw t ht_prev) i ⟨i.val + 1, hi⟩
              (exp1DEnc k ⟨3, by omega⟩ ⟨((exp1DIdx orig).val + k - (exp1DIdx w0).val) % k,
                Nat.mod_lt _ (by omega)⟩ (exp1DBit orig) (exp1DCar orig)) w0 = sw (t + 1) ht := by
            ext idx
            simp only [setTwoQ, sw]
            by_cases h1 : idx = i
            · rw [h1]
              have hn1 : i.val ≠ p - 1 := by dsimp [i]; omega
              have hin : p ≤ i.val ∧ i.val < p + (t + 1) := by dsimp [i]; omega
              simp only [↓reduceIte, hn1, hin, and_self, ↓reduceDIte]
              have hu : i.val - p + 1 = t + 1 := by dsimp [i]; omega
              have hcell : s ⟨i.val + 1, by omega⟩ = orig := rfl
              simp only [hu, hcell, hdiff_mod]
            · by_cases h2 : idx = ⟨i.val + 1, hi⟩
              · rw [h2]
                have h1' : (⟨i.val + 1, hi⟩ : Fin L) ≠ i := fun e => h1 (h2.trans e)
                have hn1 : i.val + 1 ≠ p - 1 := by dsimp [i]; omega
                have hn2 : ¬ (p ≤ i.val + 1 ∧ i.val + 1 < p + (t + 1)) := by dsimp [i]; omega
                have heq3 : i.val + 1 = p + (t + 1) := by dsimp [i]; omega
                simp only [h1', ↓reduceIte, hn1, hn2, ↓reduceDIte]
                simp only [heq3, ↓reduceIte]
              · have hne1 : idx.val ≠ p + t := fun e => h1 (Fin.ext (by simpa [i] using e))
                have hne2 : idx.val ≠ p + (t + 1) := fun e => h2 (Fin.ext (by dsimp [i]; omega))
                have hiff : (p ≤ idx.val ∧ idx.val < p + t) ↔ (p ≤ idx.val ∧ idx.val < p + (t + 1)) := by
                  omega
                by_cases hmid : p ≤ idx.val ∧ idx.val < p + t
                · have hmid' : p ≤ idx.val ∧ idx.val < p + (t + 1) := hiff.mp hmid
                  simp [h1, h2, hmid, hmid']
                · have hmid' : ¬ (p ≤ idx.val ∧ idx.val < p + (t + 1)) := fun h => hmid (hiff.mpr h)
                  simp [h1, h2, hne1, hne2, hmid, hmid']
          rw [hL, hR] at hrew
          exact hrew.symm
      -- Now inspect bond `(p + k - 1, p + k)` in `sw (k - 1)`: `w0` meets `s (p + k)`!
      have hne_sw : ψ (sw (k - 1) le_rfl) ≠ 0 := by rw [hsw_eq (k - 1) le_rfl]; exact hne0
      let iEnd : Fin L := ⟨p + (k - 1), by omega⟩
      have hiEnd : iEnd.val + 1 < L := by dsimp [iEnd]; omega
      have hok_end : exp1DAllowed (sw (k - 1) le_rfl iEnd) (sw (k - 1) le_rfl ⟨iEnd.val + 1, hiEnd⟩) = true := by
        cases h : exp1DAllowed (sw (k - 1) le_rfl iEnd) (sw (k - 1) le_rfl ⟨iEnd.val + 1, hiEnd⟩) with
        | true => rfl
        | false => exact absurd (hkill_forb (sw (k - 1) le_rfl) iEnd hiEnd h) hne_sw
      have hsw_left : sw (k - 1) le_rfl iEnd = w0 := by
        have hn1 : iEnd.val ≠ p - 1 := by dsimp [iEnd]; omega
        simp [sw, hn1, iEnd]
      have hsw_right : sw (k - 1) le_rfl ⟨iEnd.val + 1, hiEnd⟩ = s ⟨p + k, by omega⟩ := by
        have hn1 : iEnd.val + 1 ≠ p - 1 := by dsimp [iEnd]; omega
        have hn2 : ¬ (p ≤ iEnd.val + 1 ∧ iEnd.val + 1 < p + (k - 1)) := by dsimp [iEnd]; omega
        have hn3 : iEnd.val + 1 ≠ p + (k - 1) := by dsimp [iEnd]; omega
        simp only [sw, hn1, hn2, hn3, ↓reduceIte, ↓reduceDIte]
        congr 1; ext; dsimp [iEnd]; omega
      rw [hsw_left, hsw_right] at hok_end
      have hidx_eq : exp1DIdx (s ⟨p + k, by omega⟩) = exp1DIdx w0 := by
        ext
        rw [hidx_step k le_rfl]
        simp only [w0, exp1DIdx_enc, Nat.add_mod_right, Nat.mod_eq_of_lt (exp1DIdx b0).isLt]
      have ht_end := hpure ⟨p + k, by omega⟩ (by dsimp; omega) hpk
      have hbody_end := exp1DAllowed_body hok_end
      simp only [w0, exp1DTag_enc, ht_end, hidx_eq, ↓reduceIte, exp1DBit_enc, exp1DCar_enc,
        decide_eq_true_eq] at hbody_end
      exact hbody_end
    -- Now extract the `2^k` complete `k`-bit blocks inside `[2, L - k)` and derive a contradiction!
    have hidx_prog : ∀ (t : ℕ) (ht : 2 + t < L - k),
        (exp1DIdx (s ⟨2 + t, by omega⟩)).val = ((exp1DIdx (s ⟨2, by omega⟩)).val + t) % k := by
      intro t
      induction t with
      | zero => intro _; simpa using (Nat.mod_eq_of_lt (exp1DIdx (s ⟨2, by omega⟩)).isLt).symm
      | succ t ih =>
        intro ht
        have ha := hadj_pure (2 + t) (by omega) (by omega)
        simp only [exp1DAdjNorm, Bool.and_eq_true, decide_eq_true_eq] at ha
        have heq_idx : (⟨2 + t + 1, by omega⟩ : Fin L) = ⟨2 + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx] at ha
        rw [ha.1, ih (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let j2 := (exp1DIdx (s ⟨2, by omega⟩)).val
    have hj2 : j2 < k := (exp1DIdx _).isLt
    let p₀ := 2 + (k - j2) % k
    have hp₀_ge : 2 ≤ p₀ := by omega
    have hp₀_le : p₀ ≤ k + 1 := by
      have : (k - j2) % k < k := Nat.mod_lt _ (by omega)
      omega
    have hblk_idx : ∀ (m : ℕ) (hm : m < 2 ^ k) (t : Fin k),
        (exp1DIdx (s ⟨p₀ + m * k + t.val, by dsimp [L]; nlinarith [t.isLt]⟩)).val = t.val := by
      intro m hm t
      have hpos_lt : p₀ + m * k + t.val < L - k := by
        have hmul : (m + 1) * k ≤ 2 ^ k * k := Nat.mul_le_mul_right k hm
        have hcomm : 2 ^ k * k = k * 2 ^ k := Nat.mul_comm _ _
        have hexp : (m + 1) * k = m * k + k := by ring
        have := t.isLt; dsimp [L]; omega
      have hdecomp : p₀ + m * k + t.val = 2 + ((k - j2) % k + m * k + t.val) := by dsimp [p₀]; omega
      have hprog := hidx_prog ((k - j2) % k + m * k + t.val) (by omega)
      have heq_fin : (⟨2 + ((k - j2) % k + m * k + t.val), by omega⟩ : Fin L) =
          ⟨p₀ + m * k + t.val, by omega⟩ := Fin.ext hdecomp.symm
      rw [heq_fin] at hprog
      rw [hprog]
      have hsum0 : (j2 + (k - j2) % k) % k = 0 := by
        by_cases h0 : j2 = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : k - j2 < k)]
          have : j2 + (k - j2) = k := by omega
          rw [this, Nat.mod_self]
      have hre : j2 + ((k - j2) % k + m * k + t.val) = (j2 + (k - j2) % k) + t.val + k * m := by ring
      rw [hre, Nat.add_mul_mod_self_left, Nat.add_mod, hsum0, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt t.isLt]
    -- Carry characterization inside block `m < 2^k`.
    have hcarry : ∀ (m : ℕ) (hm : m < 2 ^ k) (t : Fin k),
        exp1DCar (s ⟨p₀ + m * k + t.val, by
          have hmul : (m + 1) * k ≤ 2 ^ k * k := Nat.mul_le_mul_right k hm
          have := Nat.mul_comm (2 ^ k) k; have := t.isLt; dsimp [L]; nlinarith⟩) = true ↔
          ∀ u : Fin k, u.val < t.val →
            exp1DBit (s ⟨p₀ + m * k + u.val, by
              have hmul : (m + 1) * k ≤ 2 ^ k * k := Nat.mul_le_mul_right k hm
              have := Nat.mul_comm (2 ^ k) k; have := u.isLt; dsimp [L]; nlinarith⟩) = true := by
      intro m hm
      have hblk_bound : p₀ + m * k + k < L - k := by
        have hmul : (m + 1) * k ≤ 2 ^ k * k := Nat.mul_le_mul_right k hm
        have hcomm : 2 ^ k * k = k * 2 ^ k := Nat.mul_comm _ _
        have hexp : (m + 1) * k = m * k + k := by ring
        dsimp [L]; omega
      have haux : ∀ (t : ℕ) (ht : t < k),
          exp1DCar (s ⟨p₀ + m * k + t, by omega⟩) = true ↔
            ∀ u : Fin k, u.val < t → exp1DBit (s ⟨p₀ + m * k + u.val, by omega⟩) = true := by
        intro t
        induction t with
        | zero =>
          intro ht
          have hv := hvalid_pure (p₀ + m * k + 0) (by omega) (by omega)
          have ht0 := hpure ⟨p₀ + m * k + 0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hi0 := hblk_idx m hm ⟨0, ht⟩
          simp only [exp1DValid, ht0, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
            Bool.or_eq_true, decide_eq_true_eq] at hv
          have hct : exp1DCar (s ⟨p₀ + m * k + 0, by omega⟩) = true := by
            rcases hv with hne | hcar
            · exact absurd hi0 hne
            · exact hcar
          rw [hct]; simp
        | succ t ih =>
          intro ht
          have ha := hadj_pure (p₀ + m * k + t) (by omega) (by omega)
          simp only [exp1DAdjNorm, Bool.and_eq_true] at ha
          have hit := hblk_idx m hm ⟨t, by omega⟩
          have hlt : (exp1DIdx (s ⟨p₀ + m * k + t, by omega⟩)).val + 1 < k := by rw [hit]; omega
          have hcar := ha.2
          simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hcar
          have heq_idx : (⟨p₀ + m * k + t + 1, by omega⟩ : Fin L) = ⟨p₀ + m * k + (t + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_idx] at hcar
          rw [hcar, Bool.and_eq_true, ih (by omega)]
          constructor
          · rintro ⟨hbt, hall⟩ u hu
            by_cases hut : u.val = t
            · have heu : (⟨p₀ + m * k + u.val, by omega⟩ : Fin L) = ⟨p₀ + m * k + t, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heu]; exact hbt
            · exact hall u (by omega)
          · intro hall
            exact ⟨hall ⟨t, by omega⟩ (by simp), fun u hu => hall u (by omega)⟩
      intro t; exact haux t.val t.isLt
    -- Block value `B m` for `m < 2^k`.
    have hblk_lt : ∀ (m : ℕ) (hm : m < 2 ^ k), p₀ + m * k + k < L - k := by
      intro m hm
      have hmul : (m + 1) * k ≤ 2 ^ k * k := Nat.mul_le_mul_right k hm
      have hcomm : 2 ^ k * k = k * 2 ^ k := Nat.mul_comm _ _
      have hexp : (m + 1) * k = m * k + k := by ring
      dsimp [L]; omega
    let B (m : ℕ) (hm : m < 2 ^ k) : ℕ :=
      bitsToNat fun t : Fin k => exp1DBit (s ⟨p₀ + m * k + t.val, by have := hblk_lt m hm; have := t.isLt; omega⟩)
    -- Every block `m < 2^k` has an adjacent cell right after its MSB inside `[1, L - k)`,
    -- so `adjNorm` forbids `(k - 1, true, true)`!
    have hnot_all : ∀ (m : ℕ) (hm : m < 2 ^ k),
        ¬ ∀ t : Fin k, exp1DBit (s ⟨p₀ + m * k + t.val, by have := hblk_lt m hm; have := t.isLt; omega⟩) = true := by
      intro m hm hall
      have hbound := hblk_lt m hm
      let top : Fin k := ⟨k - 1, by omega⟩
      have ha := hadj_pure (p₀ + m * k + top.val) (by omega) (by dsimp [top]; omega)
      simp only [exp1DAdjNorm, Bool.and_eq_true] at ha
      have htop_idx := hblk_idx m hm top
      have hnotlt : ¬ ((exp1DIdx (s ⟨p₀ + m * k + top.val, by omega⟩)).val + 1 < k) := by
        rw [htop_idx]; dsimp [top]; omega
      have hnoovf := ha.2
      simp only [hnotlt, ↓reduceIte] at hnoovf
      have hbt : exp1DBit (s ⟨p₀ + m * k + top.val, by omega⟩) = true := hall top
      have hct : exp1DCar (s ⟨p₀ + m * k + top.val, by omega⟩) = true :=
        (hcarry m hm top).mpr fun u _ => hall u
      simp [hbt, hct] at hnoovf
    -- Every `m + 1 < 2^k` satisfies `B (m + 1) = B m + 1` via `hwalk_check`!
    have hB_succ : ∀ (m : ℕ) (hm : m + 1 < 2 ^ k), B (m + 1) hm = B m (by omega) + 1 := by
      intro m hm
      have hm0 : m < 2 ^ k := by omega
      have hbound1 := hblk_lt (m + 1) hm
      refine bitsToNat_succ_of_not_all_true _ _ _ (hcarry m hm0) ?_ (hnot_all m hm0)
      intro t
      have hwalk := hwalk_check (p₀ + m * k + t.val) (by omega) (by
        have := t.isLt; have : (m + 1) * k = m * k + k := (by ring); omega)
      have heq_fin : (⟨p₀ + m * k + t.val + k, by have := t.isLt; have : (m + 1) * k = m * k + k := (by ring); omega⟩ : Fin L) =
          ⟨p₀ + (m + 1) * k + t.val, by have := t.isLt; omega⟩ := by
        ext; dsimp; ring
      rw [heq_fin] at hwalk
      exact hwalk
    have hB_lin : ∀ (m : ℕ) (hm : m < 2 ^ k), B m hm = B 0 (Nat.pow_pos (by omega)) + m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih => intro hm; rw [hB_succ m hm, ih (by omega)]; omega
    have hlast_m : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
    have hlin := hB_lin (2 ^ k - 1) hlast_m
    have hne_pred : B (2 ^ k - 1) hlast_m ≠ 2 ^ k - 1 := fun h =>
      hnot_all (2 ^ k - 1) hlast_m ((bitsToNat_eq_pred_iff _).mp h)
    have hlt_pow : B (2 ^ k - 1) hlast_m < 2 ^ k := bitsToNat_lt _
    omega
  -- Now prove `∀ s, ψ s = 0` by strong induction on `countGP s`!
  have hall : ∀ (M : ℕ) (s : Fin L → Fin (16 * k)), countGP s ≤ M → ψ s = 0 := by
    intro M
    induction M with
    | zero =>
      intro s hM
      -- No `G` and no `P` anywhere in `s`!
      by_contra hne0
      have hall_ok : ∀ (i : Fin L) (hi : i.val + 1 < L),
          exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) = true := by
        intro i hi
        cases h : exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) with
        | true => rfl
        | false => exact absurd (hkill_forb s i hi h) hne0
      have hpure : ∀ i : Fin L, 1 ≤ i.val → i.val < L - k → (exp1DTag (s i)).val = 0 := by
        intro i hi1 _
        have hok := hall_ok ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
        rw [heq] at hok
        have h0 : countGP s = 0 := by omega
        have hnot13 : ∀ j : Fin L, ¬ ((exp1DTag (s j)).val = 1 ∨ (exp1DTag (s j)).val = 3) := by
          intro j hbad
          have hin : j ∈ Finset.univ.filter (fun x : Fin L =>
              (exp1DTag (s x)).val = 1 ∨ (exp1DTag (s x)).val = 3) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩
          have hempty := Finset.card_eq_zero.mp h0
          rw [hempty] at hin; exact Finset.notMem_empty j hin
        have hp1 := hnot13 ⟨i.val - 1, by omega⟩
        have hp2 := hnot13 i
        have ht1 : (exp1DTag (s ⟨i.val - 1, by omega⟩)).val < 4 := (exp1DTag _).isLt
        have ht2 : (exp1DTag (s i)).val < 4 := (exp1DTag _).isLt
        have hbody := exp1DAllowed_body hok
        have hcase1 : (exp1DTag (s ⟨i.val - 1, by omega⟩)).val = 0 ∨
            (exp1DTag (s ⟨i.val - 1, by omega⟩)).val = 2 := by omega
        have hcase2 : (exp1DTag (s i)).val = 0 ∨ (exp1DTag (s i)).val = 2 := by omega
        rcases hcase1 with c1 | c1 <;> rcases hcase2 with c2 | c2
        · exact c2
        · simp [c1, c2] at hbody
        · exact c2
        · simp [c1, c2] at hbody
      exact hne0 (hpure_zero s hpure)
    | succ M ih =>
      intro s hM
      by_contra hne0
      have hall_ok : ∀ (i : Fin L) (hi : i.val + 1 < L),
          exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) = true := by
        intro i hi
        cases h : exp1DAllowed (s i) (s ⟨i.val + 1, hi⟩) with
        | true => rfl
        | false => exact absurd (hkill_forb s i hi h) hne0
      -- Case 1: Is there a `P W` bigram? Collapse via R2 backward (`P W → W C`)!
      by_cases hPW : ∃ (i : Fin L) (hi : i.val + 1 < L),
          (exp1DTag (s i)).val = 3 ∧ (exp1DTag (s ⟨i.val + 1, hi⟩)).val = 2
      · rcases hPW with ⟨i, hi, htP, htW⟩
        let pCell := s i
        let wCell := s ⟨i.val + 1, hi⟩
        have htP' : (exp1DTag pCell).val = 3 := htP
        have htW' : (exp1DTag wCell).val = 2 := htW
        have hok := hall_ok i hi
        have hvp : exp1DValid pCell = true := exp1DAllowed_valid_left hok
        have hvw : exp1DValid wCell = true := exp1DAllowed_valid_right hok
        have hpw_car : ((exp1DIdx wCell).val + (exp1DIdx pCell).val) % k ≠ 0 ∨ exp1DCar pCell = true := by
          have hbody := exp1DAllowed_body hok
          change (match (exp1DTag pCell).val, (exp1DTag wCell).val with
            | 0, 0 | 0, 1 | 1, 2 =>
              exp1DAdjNorm k (exp1DIdx pCell) (exp1DBit pCell) (exp1DCar pCell) (exp1DIdx wCell) (exp1DCar wCell)
            | 1, 3 => decide ((exp1DIdx wCell).val = 1)
            | 3, 3 => decide ((exp1DIdx wCell).val = (exp1DIdx pCell).val + 1)
            | 3, 2 => decide (((exp1DIdx wCell).val + (exp1DIdx pCell).val) % k ≠ 0) || exp1DCar pCell
            | 2, 0 | 2, 1 =>
              if exp1DIdx wCell = exp1DIdx pCell then
                decide (exp1DBit wCell = xor (exp1DBit pCell) (exp1DCar pCell))
              else true
            | _, _ => false) = true at hbody
          simp only [htP', htW', Bool.or_eq_true, decide_eq_true_eq] at hbody
          exact hbody
        have hp_pos : (exp1DIdx pCell).val ≠ 0 := by
          simp only [exp1DValid, htP', ↓reduceIte, decide_eq_true_eq] at hvp; exact hvp
        let rRec : Fin k := ⟨((exp1DIdx wCell).val + (exp1DIdx pCell).val) % k, Nat.mod_lt _ (by omega)⟩
        let cCell := exp1DEnc k ⟨0, by omega⟩ rRec (exp1DBit pCell) (exp1DCar pCell)
        have hne_idx : exp1DIdx wCell ≠ exp1DIdx cCell := by
          intro heq
          have hv := congr_arg Fin.val heq
          simp only [cCell, exp1DIdx_enc, rRec] at hv
          have hw_lt := (exp1DIdx wCell).isLt
          have hp_lt := (exp1DIdx pCell).isLt
          by_cases hlt : (exp1DIdx wCell).val + (exp1DIdx pCell).val < k
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hlt2 : (exp1DIdx wCell).val + (exp1DIdx pCell).val - k < k := by omega
            have hadd : (exp1DIdx wCell).val + (exp1DIdx pCell).val =
                ((exp1DIdx wCell).val + (exp1DIdx pCell).val - k) + k := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv; omega
        have hvc : exp1DValid cCell = true := by
          simp only [exp1DValid, cCell, exp1DTag_enc, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
            exp1DIdx_enc, exp1DCar_enc, Bool.or_eq_true, decide_eq_true_eq]
          exact hpw_car
        have hok_wc : exp1DAllowed wCell cCell = true := by
          simp only [exp1DAllowed, hvw, hvc, Bool.and_self, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, htW', cCell, exp1DTag_enc]
          split_ifs with heq
          · exact absurd heq.symm hne_idx
          · rfl
        have hrew := hrew_R2 s i hi wCell cCell hok_wc htW (by simp [cCell, exp1DTag_enc]) hne_idx
        have hdiff_eq : ((exp1DIdx cCell).val + k - (exp1DIdx wCell).val) % k = (exp1DIdx pCell).val := by
          simp only [cCell, exp1DIdx_enc, rRec]
          have hw_lt := (exp1DIdx wCell).isLt
          have hp_lt := (exp1DIdx pCell).isLt
          by_cases hlt : (exp1DIdx wCell).val + (exp1DIdx pCell).val < k
          · rw [Nat.mod_eq_of_lt hlt]
            have heq : (exp1DIdx wCell).val + (exp1DIdx pCell).val + k - (exp1DIdx wCell).val =
                (exp1DIdx pCell).val + k := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
          · have hlt2 : (exp1DIdx wCell).val + (exp1DIdx pCell).val - k < k := by omega
            have hadd : (exp1DIdx wCell).val + (exp1DIdx pCell).val =
                ((exp1DIdx wCell).val + (exp1DIdx pCell).val - k) + k := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            have heq : (exp1DIdx wCell).val + (exp1DIdx pCell).val - k + k - (exp1DIdx wCell).val =
                (exp1DIdx pCell).val := by omega
            rw [heq, Nat.mod_eq_of_lt hp_lt]
        have hp_rebuilt : exp1DEnc k ⟨3, by omega⟩
            ⟨((exp1DIdx cCell).val + k - (exp1DIdx wCell).val) % k, Nat.mod_lt _ (by omega)⟩
            (exp1DBit cCell) (exp1DCar cCell) = pCell := by
          have h1 : (⟨((exp1DIdx cCell).val + k - (exp1DIdx wCell).val) % k,
              Nat.mod_lt _ (by omega)⟩ : Fin k) = exp1DIdx pCell := Fin.ext hdiff_eq
          have h2 : (⟨3, by omega⟩ : Fin 4) = exp1DTag pCell := Fin.ext htP.symm
          rw [h1, h2]
          simp only [cCell, exp1DBit_enc, exp1DCar_enc]
          exact exp1DEnc_eta pCell
        rw [hp_rebuilt, setTwoQ_self] at hrew
        let s' := setTwoQ s i ⟨i.val + 1, hi⟩ wCell cCell
        have hdrop : countGP s' < countGP s := by
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hj1 : j = i
            · subst hj1; simp [s', setTwoQ_first, htW'] at hj
            · by_cases hj2 : j = ⟨i.val + 1, hi⟩
              · subst hj2; simp [s', setTwoQ_second _ hne, cCell, exp1DTag_enc] at hj
              · simpa [s', setTwoQ, hj1, hj2] using hj
          · intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L =>
                (exp1DTag (s j)).val = 1 ∨ (exp1DTag (s j)).val = 3) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr htP⟩
            have hi_in := hsub hi_mem
            simp [s', setTwoQ_first, htW'] at hi_in
        exact hne0 (by rw [← hrew]; exact ih s' (by omega))
      · -- Case 2: No `P W`. Is there a `G W` bigram? Collapse via R1 backward (`G W → C C`)!
        by_cases hGW : ∃ (i : Fin L) (hi : i.val + 1 < L),
            (exp1DTag (s i)).val = 1 ∧ (exp1DTag (s ⟨i.val + 1, hi⟩)).val = 2
        · rcases hGW with ⟨i, hi, htG, htW⟩
          let gCell := s i
          let wCell := s ⟨i.val + 1, hi⟩
          have htG' : (exp1DTag gCell).val = 1 := htG
          have htW' : (exp1DTag wCell).val = 2 := htW
          have hok := hall_ok i hi
          have hvg : exp1DValid gCell = true := exp1DAllowed_valid_left hok
          have hvw : exp1DValid wCell = true := exp1DAllowed_valid_right hok
          have hadj : exp1DAdjNorm k (exp1DIdx gCell) (exp1DBit gCell) (exp1DCar gCell)
              (exp1DIdx wCell) (exp1DCar wCell) = true := by
            have hbody := exp1DAllowed_body hok
            change (match (exp1DTag gCell).val, (exp1DTag wCell).val with
              | 0, 0 | 0, 1 | 1, 2 =>
                exp1DAdjNorm k (exp1DIdx gCell) (exp1DBit gCell) (exp1DCar gCell) (exp1DIdx wCell) (exp1DCar wCell)
              | 1, 3 => decide ((exp1DIdx wCell).val = 1)
              | 3, 3 => decide ((exp1DIdx wCell).val = (exp1DIdx gCell).val + 1)
              | 3, 2 => decide (((exp1DIdx wCell).val + (exp1DIdx gCell).val) % k ≠ 0) || exp1DCar gCell
              | 2, 0 | 2, 1 =>
                if exp1DIdx wCell = exp1DIdx gCell then
                  decide (exp1DBit wCell = xor (exp1DBit gCell) (exp1DCar gCell))
                else true
              | _, _ => false) = true at hbody
            simp only [htG', htW'] at hbody
            exact hbody
          let c1 := exp1DEnc k ⟨0, by omega⟩ (exp1DIdx gCell) (exp1DBit gCell) (exp1DCar gCell)
          let c2 := exp1DEnc k ⟨0, by omega⟩ (exp1DIdx wCell) (exp1DBit wCell) (exp1DCar wCell)
          have hvc1 : exp1DValid c1 = true := by
            simp only [exp1DValid, htG', show (1 : ℕ) ≠ 3 by omega, ↓reduceIte] at hvg
            simp only [exp1DValid, c1, exp1DTag_enc, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
              exp1DIdx_enc, exp1DCar_enc]
            exact hvg
          have hvc2 : exp1DValid c2 = true := by
            simp only [exp1DValid, htW', show (2 : ℕ) ≠ 3 by omega, ↓reduceIte] at hvw
            simp only [exp1DValid, c2, exp1DTag_enc, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte,
              exp1DIdx_enc, exp1DCar_enc]
            exact hvw
          have hok_cc : exp1DAllowed c1 c2 = true := by
            simp only [exp1DAllowed, hvc1, hvc2, Bool.and_self, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, c1, c2, exp1DTag_enc, exp1DIdx_enc, exp1DBit_enc, exp1DCar_enc]
            exact hadj
          have hrew := hrew_R1 s i hi c1 c2 hok_cc (by simp [c1, exp1DTag_enc]) (by simp [c2, exp1DTag_enc])
          have hg_eq : exp1DEnc k ⟨1, by omega⟩ (exp1DIdx c1) (exp1DBit c1) (exp1DCar c1) = gCell := by
            have h1 : (⟨1, by omega⟩ : Fin 4) = exp1DTag gCell := Fin.ext htG.symm
            rw [h1]; simp only [c1, exp1DIdx_enc, exp1DBit_enc, exp1DCar_enc]; exact exp1DEnc_eta gCell
          have hw_eq : exp1DEnc k ⟨2, by omega⟩ (exp1DIdx c2) (exp1DBit c2) (exp1DCar c2) = wCell := by
            have h2 : (⟨2, by omega⟩ : Fin 4) = exp1DTag wCell := Fin.ext htW.symm
            rw [h2]; simp only [c2, exp1DIdx_enc, exp1DBit_enc, exp1DCar_enc]; exact exp1DEnc_eta wCell
          rw [hg_eq, hw_eq, setTwoQ_self] at hrew
          let s' := setTwoQ s i ⟨i.val + 1, hi⟩ c1 c2
          have hdrop : countGP s' < countGP s := by
            have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_cases hj1 : j = i
              · subst hj1; simp [s', setTwoQ_first, c1, exp1DTag_enc] at hj
              · by_cases hj2 : j = ⟨i.val + 1, hi⟩
                · subst hj2; simp [s', setTwoQ_second _ hne, c2, exp1DTag_enc] at hj
                · simpa [s', setTwoQ, hj1, hj2] using hj
            · intro hsub
              have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L =>
                  (exp1DTag (s j)).val = 1 ∨ (exp1DTag (s j)).val = 3) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl htG⟩
              have hi_in := hsub hi_mem
              simp [s', setTwoQ_first, c1, exp1DTag_enc] at hi_in
          exact hne0 (by rw [← hrew]; exact ih s' (by omega))
        · -- Case 3: Neither `P W` nor `G W` exists! Prove every position in `[1, L - k)` is pure `C`!
          push Not at hPW hGW
          -- First: no `W` at any `i ≥ 1`!
          have hnoW : ∀ i : Fin L, 1 ≤ i.val → (exp1DTag (s i)).val ≠ 2 := by
            intro i hi1 htW
            have hok := hall_ok ⟨i.val - 1, by omega⟩ (by dsimp; omega)
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
            rw [heq] at hok
            have ht1 : (exp1DTag (s ⟨i.val - 1, by omega⟩)).val < 4 := (exp1DTag _).isLt
            have hbody := exp1DAllowed_body hok
            simp only [htW] at hbody
            interval_cases hprev : (exp1DTag (s ⟨i.val - 1, by omega⟩)).val
            · simp at hbody
            · exact hGW ⟨i.val - 1, by omega⟩ (by dsimp; omega) hprev (by simpa [heq] using htW)
            · simp at hbody
            · exact hPW ⟨i.val - 1, by omega⟩ (by dsimp; omega) hprev (by simpa [heq] using htW)
          -- Second: any `P` at `i` satisfies `L - i.val ≤ k - (exp1DIdx (s i)).val` (induction on `L - 1 - i`)!
          have hP_tail : ∀ (d : ℕ) (i : Fin L), L - 1 - i.val = d →
              (exp1DTag (s i)).val = 3 → L - i.val ≤ k - (exp1DIdx (s i)).val := by
            intro d
            induction d with
            | zero =>
              intro i hdi _
              have := (exp1DIdx (s i)).isLt
              omega
            | succ d ihd =>
              intro i hdi htP
              have hi : i.val + 1 < L := by omega
              have hok := hall_ok i hi
              have hnext_notW := hnoW ⟨i.val + 1, hi⟩ (by dsimp; omega)
              have ht2 : (exp1DTag (s ⟨i.val + 1, hi⟩)).val < 4 := (exp1DTag _).isLt
              have hbody := exp1DAllowed_body hok
              simp only [htP] at hbody
              interval_cases hnxt : (exp1DTag (s ⟨i.val + 1, hi⟩)).val
              · simp at hbody
              · simp at hbody
              · exact absurd rfl hnext_notW
              · simp only [decide_eq_true_eq] at hbody
                have hrec := ihd ⟨i.val + 1, hi⟩ (by dsimp; omega) hnxt
                dsimp at hrec
                omega
          have hnoP : ∀ i : Fin L, i.val < L - k + 1 → (exp1DTag (s i)).val ≠ 3 := by
            intro i hi lt3
            have hbound := hP_tail (L - 1 - i.val) i rfl lt3
            have hvP : exp1DValid (s i) = true := exp1DAllowed_valid_left (hall_ok i (by omega))
            have hpos : (exp1DIdx (s i)).val ≠ 0 := by
              simp only [exp1DValid, lt3, ↓reduceIte, decide_eq_true_eq] at hvP; exact hvP
            omega
          -- Third: no `G` at any `i < L - k`!
          have hnoG : ∀ i : Fin L, i.val < L - k → (exp1DTag (s i)).val ≠ 1 := by
            intro i hi htG
            have hi1 : i.val + 1 < L := by omega
            let i1 : Fin L := ⟨i.val + 1, hi1⟩
            have hok := hall_ok i hi1
            have hnext_notW : (exp1DTag (s i1)).val ≠ 2 := hnoW i1 (by dsimp [i1]; omega)
            have hnext_notP : (exp1DTag (s i1)).val ≠ 3 := hnoP i1 (by dsimp [i1]; omega)
            have ht2 : (exp1DTag (s i1)).val < 4 := (exp1DTag _).isLt
            have hbody := exp1DAllowed_body hok
            change (match (exp1DTag (s i)).val, (exp1DTag (s i1)).val with
              | 0, 0 | 0, 1 | 1, 2 =>
                exp1DAdjNorm k (exp1DIdx (s i)) (exp1DBit (s i)) (exp1DCar (s i)) (exp1DIdx (s i1)) (exp1DCar (s i1))
              | 1, 3 => decide ((exp1DIdx (s i1)).val = 1)
              | 3, 3 => decide ((exp1DIdx (s i1)).val = (exp1DIdx (s i)).val + 1)
              | 3, 2 => decide (((exp1DIdx (s i1)).val + (exp1DIdx (s i)).val) % k ≠ 0) || exp1DCar (s i)
              | 2, 0 | 2, 1 =>
                if exp1DIdx (s i1) = exp1DIdx (s i) then
                  decide (exp1DBit (s i1) = xor (exp1DBit (s i)) (exp1DCar (s i)))
                else true
              | _, _ => false) = true at hbody
            simp only [htG] at hbody
            interval_cases hnxt : (exp1DTag (s i1)).val
            · simp at hbody
            · simp at hbody
            · exact absurd rfl hnext_notW
            · exact absurd rfl hnext_notP
          have hpure : ∀ i : Fin L, 1 ≤ i.val → i.val < L - k → (exp1DTag (s i)).val = 0 := by
            intro i hi1 hi2
            have ht := (exp1DTag (s i)).isLt
            have hn1 := hnoG i hi2
            have hn2 := hnoW i hi1
            have hn3 := hnoP i (by omega)
            omega
          exact hne0 (hpure_zero s hpure)
  exact hψ_ne (funext fun s => hall (countGP s) s le_rfl)

/-! #### Part 3C: Padding `exp1DOp k` to Arbitrary `d ≥ 32` & Flagship `2^{Ω(d)}` 1D Theorem -/

/-- Pad `exp1DRel k` to arbitrary `d ≥ 16 * k` by penalizing every pair with an index `≥ 16 * k`. -/
def exp1DRelPad (d k : ℕ) (_hk : 16 * k ≤ d) (p : Fin d × Fin d) : TwoQudit d :=
  if h1 : p.1.val < 16 * k then
    if h2 : p.2.val < 16 * k then
      fun q =>
        if hq1 : q.1.val < 16 * k then
          if hq2 : q.2.val < 16 * k then
            exp1DRel k (⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩) (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩)
          else 0
        else 0
    else Pi.single p 1
  else Pi.single p 1

/-- Padded PSD two-qudit Hamiltonian on `ℂ^d` (`d ≥ 16 * k`). -/
def exp1DOpPad (d k : ℕ) (hk : 16 * k ≤ d) : TwoQuditOp d :=
  ∑ p : Fin d × Fin d, rankOneOpQ (exp1DRelPad d k hk p)

theorem posSemidef_exp1DOpPad (d k : ℕ) (hk : 16 * k ≤ d) : (exp1DOpPad d k hk).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset (Fin d × Fin d)),
      (∑ p ∈ s, rankOneOpQ (exp1DRelPad d k hk p)).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_rankOneOpQ (exp1DRelPad d k hk a)).add ih
  exact hgen Finset.univ

private lemma dot_exp1DRelPad_in {d k : ℕ} (hk : 16 * k ≤ d) (a b : Fin (16 * k))
    (v : TwoQudit d) :
    star (exp1DRelPad d k hk (Fin.castLE hk a, Fin.castLE hk b)) ⬝ᵥ v =
      star (exp1DRel k (a, b)) ⬝ᵥ (fun q : Fin (16 * k) × Fin (16 * k) =>
        v (Fin.castLE hk q.1, Fin.castLE hk q.2)) := by
  classical
  simp only [dotProduct, Pi.star_apply, exp1DRelPad, Fin.val_castLE, a.isLt, b.isLt, ↓reduceDIte,
    Fin.eta]
  let f : Fin d × Fin d → ℂ := fun q =>
    star (if hq1 : q.1.val < 16 * k then
      if hq2 : q.2.val < 16 * k then exp1DRel k (a, b) (⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩) else 0
      else 0) * v q
  have hzero : ∀ q : Fin d × Fin d,
      q ∉ (Finset.univ : Finset (Fin (16 * k) × Fin (16 * k))).image
        (fun p => (Fin.castLE hk p.1, Fin.castLE hk p.2)) → f q = 0 := by
    intro ⟨q1, q2⟩ hnot
    by_cases hq : q1.val < 16 * k ∧ q2.val < 16 * k
    · exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨(⟨q1.val, hq.1⟩, ⟨q2.val, hq.2⟩), Finset.mem_univ _, rfl⟩
    · simp only [f]
      by_cases h1 : q1.val < 16 * k
      · have h2 : ¬ q2.val < 16 * k := fun h2 => hq ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  have hsum : ∑ q : Fin d × Fin d, f q =
      ∑ q ∈ (Finset.univ : Finset (Fin (16 * k) × Fin (16 * k))).image
        (fun p => (Fin.castLE hk p.1, Fin.castLE hk p.2)), f q :=
    (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hzero q hq).symm
  change ∑ q : Fin d × Fin d, f q = _
  rw [hsum, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ⟨q1, q2⟩ _ => ?_
    simp [f, q1.isLt, q2.isLt]
  · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
    exact Prod.ext (Fin.ext (congr_arg (fun p => p.1.val) heq))
      (Fin.ext (congr_arg (fun p => p.2.val) heq))

lemma isFF1DOpenQ_exp1DOpPad_iff {d k L : ℕ} (hk : 16 * k ≤ d) (hL : 2 ≤ L) :
    IsFF1DOpenQ (exp1DOpPad d k hk) L ↔ IsFF1DOpenQ (exp1DOp k) L := by
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    -- First show `ψ s = 0` whenever some coordinate has `(s i).val ≥ 16 * k`.
    have hkill_out : ∀ (s : Fin L → Fin d), (∃ i : Fin L, ¬ (s i).val < 16 * k) → ψ s = 0 := by
      intro s ⟨i, hi_out⟩
      by_cases hi : i.val + 1 < L
      · have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
        have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOpPad d k hk) hne ψ).mp (hsat i hi)) s
        unfold exp1DOpPad at hker
        rw [mem_opKerQ_sum_iff_dot] at hker
        have h0 := hker (s i, s ⟨i.val + 1, hi⟩)
        simp only [exp1DRelPad, hi_out, ↓reduceDIte, star_pi_single_dot, sliceQ, setTwoQ_self] at h0
        exact h0
      · have hipos : 0 < i.val := by omega
        let i0 : Fin L := ⟨i.val - 1, by omega⟩
        have hi0 : i0.val + 1 < L := by dsimp [i0]; omega
        have heq_i : (⟨i0.val + 1, hi0⟩ : Fin L) = i := Fin.ext (by dsimp [i0]; omega)
        have hne : i0 ≠ ⟨i0.val + 1, hi0⟩ := by intro h; have := congr_arg Fin.val h; simp at this
        have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOpPad d k hk) hne ψ).mp (hsat i0 hi0)) s
        unfold exp1DOpPad at hker
        rw [mem_opKerQ_sum_iff_dot] at hker
        have h0 := hker (s i0, s ⟨i0.val + 1, hi0⟩)
        rw [heq_i] at h0
        simp only [exp1DRelPad, hi_out, ↓reduceDIte] at h0
        split_ifs at h0
        · simp only [star_pi_single_dot, sliceQ] at h0
          rw [← heq_i, setTwoQ_self] at h0; exact h0
        · simp only [star_pi_single_dot, sliceQ] at h0
          rw [← heq_i, setTwoQ_self] at h0; exact h0
    let φ : QState (16 * k) (Fin L) := fun s => ψ (fun j => Fin.castLE hk (s j))
    have hφ : φ ≠ 0 := by
      intro h0
      apply hψ
      ext s
      by_cases hall : ∀ j : Fin L, (s j).val < 16 * k
      · have h1 := congr_fun h0 (fun j => ⟨(s j).val, hall j⟩)
        simpa [φ] using h1
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        exact hkill_out s ⟨j, by omega⟩
    refine ⟨φ, hφ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (exp1DOp k) hne]
    intro t
    unfold exp1DOp
    rw [mem_opKerQ_sum_iff_dot]
    intro ⟨a, b⟩
    have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOpPad d k hk) hne ψ).mp (hsat i hi))
      (fun j => Fin.castLE hk (t j))
    unfold exp1DOpPad at hker
    rw [mem_opKerQ_sum_iff_dot] at hker
    have h0 := hker (Fin.castLE hk a, Fin.castLE hk b)
    rw [dot_exp1DRelPad_in] at h0
    have hslice_eq : (fun q : Fin (16 * k) × Fin (16 * k) =>
        sliceQ ψ i ⟨i.val + 1, hi⟩ (fun j => Fin.castLE hk (t j))
          (Fin.castLE hk q.1, Fin.castLE hk q.2)) =
        sliceQ φ i ⟨i.val + 1, hi⟩ t := by
      ext ⟨q1, q2⟩
      simp only [sliceQ, φ]
      congr 1; ext j; simp only [setTwoQ]; split_ifs <;> rfl
    rw [hslice_eq] at h0
    exact h0
  · rintro ⟨φ, hφ, hsat⟩
    let ψ : QState d (Fin L) := fun s =>
      if hall : ∀ j : Fin L, (s j).val < 16 * k then φ (fun j => ⟨(s j).val, hall j⟩) else 0
    have hψ : ψ ≠ 0 := by
      intro h0; apply hφ; ext s
      have h1 := congr_fun h0 (fun j => Fin.castLE hk (s j))
      have hall : ∀ j : Fin L, (Fin.castLE hk (s j)).val < 16 * k := fun j => (s j).isLt
      simpa [ψ, hall] using h1
    refine ⟨ψ, hψ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
    rw [applyTwoSiteQ_eq_zero_iff (exp1DOpPad d k hk) hne]
    intro t
    unfold exp1DOpPad
    rw [mem_opKerQ_sum_iff_dot]
    intro ⟨a, b⟩
    by_cases hab : a.val < 16 * k ∧ b.val < 16 * k
    · have heq_cast : (a, b) = (Fin.castLE hk ⟨a.val, hab.1⟩, Fin.castLE hk ⟨b.val, hab.2⟩) := rfl
      rw [heq_cast, dot_exp1DRelPad_in]
      by_cases hrest : ∀ j : Fin L, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → (t j).val < 16 * k
      · have htk_pos : 0 < 16 * k := by omega
        let t' : Fin L → Fin (16 * k) := fun j =>
          if hj : (t j).val < 16 * k then ⟨(t j).val, hj⟩ else ⟨0, htk_pos⟩
        have hker := ((applyTwoSiteQ_eq_zero_iff (exp1DOp k) hne φ).mp (hsat i hi)) t'
        unfold exp1DOp at hker
        rw [mem_opKerQ_sum_iff_dot] at hker
        have h0 := hker (⟨a.val, hab.1⟩, ⟨b.val, hab.2⟩)
        have hslice_eq : (fun q : Fin (16 * k) × Fin (16 * k) =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (Fin.castLE hk q.1, Fin.castLE hk q.2)) =
            sliceQ φ i ⟨i.val + 1, hi⟩ t' := by
          ext ⟨q1, q2⟩
          have hall : ∀ j : Fin L,
              (setTwoQ t i ⟨i.val + 1, hi⟩ (Fin.castLE hk q1) (Fin.castLE hk q2) j).val < 16 * k := by
            intro j; simp only [setTwoQ]
            split_ifs with h1 h2
            · exact q1.isLt
            · exact q2.isLt
            · exact hrest j h1 h2
          simp only [sliceQ, ψ, hall, implies_true, ↓reduceDIte]
          apply congr_arg φ
          ext j
          simp only [setTwoQ, t']
          split_ifs with h1 h2 h3
          · rfl
          · rfl
          · rfl
          · exact absurd (hrest j h1 h2) h3
        rw [hslice_eq]
        exact h0
      · push Not at hrest
        rcases hrest with ⟨j0, hj1, hj2, hj_out⟩
        have hslice0 : (fun q : Fin (16 * k) × Fin (16 * k) =>
            sliceQ ψ i ⟨i.val + 1, hi⟩ t (Fin.castLE hk q.1, Fin.castLE hk q.2)) = 0 := by
          ext ⟨q1, q2⟩
          have hnot : ¬ ∀ j : Fin L,
              (setTwoQ t i ⟨i.val + 1, hi⟩ (Fin.castLE hk q1) (Fin.castLE hk q2) j).val < 16 * k := by
            intro hall
            have hj := hall j0
            simp [setTwoQ, hj1, hj2] at hj
            omega
          simp [sliceQ, ψ, hnot]
        rw [hslice0, dotProduct_zero]
    · -- Outside `16 * k`: `exp1DRelPad` is `Pi.single (a, b) 1`, and `sliceQ ψ` vanishes at `(a, b)`!
      have hsingle : exp1DRelPad d k hk (a, b) = Pi.single (a, b) 1 := by
        simp only [exp1DRelPad]
        by_cases h1 : a.val < 16 * k
        · have h2 : ¬ b.val < 16 * k := fun h2 => hab ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hsingle, star_pi_single_dot]
      have hnot : ¬ ∀ j : Fin L, (setTwoQ t i ⟨i.val + 1, hi⟩ a b j).val < 16 * k := by
        intro hall
        have h1 := hall i; rw [setTwoQ_first] at h1
        have h2 := hall ⟨i.val + 1, hi⟩; rw [setTwoQ_second _ hne] at h2
        exact hab ⟨h1, h2⟩
      simp [sliceQ, ψ, hnot]

/-- **Flagship Theorem (Explicit Exponential `2^{Ω(d)}` 1D Quantum Open Lower Bound, All `d ≥ 32`)**:
    For EVERY local Hilbert space dimension `d ≥ 32` (with `k = d / 16 ≥ 2`), there exists a
    positive-semidefinite nearest-neighbour two-qudit interaction `h : TwoQuditOp d` and an exact
    finite 1D open cutoff `M` with
      `k * 2^k < M ≤ k * 2^k + 2 * k + 2`
    such that `h` is 1D open frustration-free at `L = M - 1` and frustrated at `L = M`!
    This shatters `Ω(d²)`, `Ω(d³)`, and every polynomial `Ω(d^C)` for 1D quantum open cutoffs
    and nilpotency indices of finitely presented graded quadratic associative algebras! -/
theorem qudit_1d_open_exponential_lower {d : ℕ} (hd : 32 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      (d / 16) * 2 ^ (d / 16) < M ∧ M ≤ (d / 16) * 2 ^ (d / 16) + 2 * (d / 16) + 2 ∧
      IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  let k := d / 16
  have hk : 2 ≤ k := by omega
  have hle : 16 * k ≤ d := by omega
  have hLff_ge2 : 2 ≤ k * 2 ^ k := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    nlinarith
  have hff : IsFF1DOpenQ (exp1DOpPad d k hle) (k * 2 ^ k) :=
    (isFF1DOpenQ_exp1DOpPad_iff hle hLff_ge2).mpr (isFF1DOpenQ_exp1DOp hk)
  have hfr : ¬ IsFF1DOpenQ (exp1DOpPad d k hle) (k * 2 ^ k + 2 * k + 2) := fun h =>
    not_isFF1DOpenQ_exp1DOp hk ((isFF1DOpenQ_exp1DOpPad_iff hle (by omega)).mp h)
  obtain ⟨M, hM1, hM2, hMp, hMn⟩ := exists_exact_cutoff_of_mono
    (fun hle' h => isFF1DOpenQ_mono hle' h) hff hfr
  exact ⟨exp1DOpPad d k hle, posSemidef_exp1DOpPad d k hle, M, hM1, hM2, hMp, hMn⟩

end PU2
