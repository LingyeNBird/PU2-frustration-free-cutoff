module

public import PU2.SixTypes
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section


/-!
# PU2.ProductCutoffs: Complete Cutoff Analysis for Product Ground States (1D & 2D, Open & Periodic)

Given ANY proper subspaces `K_H, K_V < ⊤` of `TwoQubit` (whose product relations `R_H, R_V` on `P1`
satisfy `RelShape`), we prove completely elementary, zero-sorry cutoff theorems:
- 1D open chain: a valid product coloring of length 4 implies a valid product coloring of EVERY length `L`.
- 1D periodic ring: a valid product coloring of length 3 implies a valid product coloring of EVERY length `L ≥ 2`.
- 2D open square: a valid product coloring of size `4 × 4` implies a valid product coloring of EVERY size `L × L`.
- 2D periodic torus: a valid product coloring of size `3 × 3` implies a valid product coloring of EVERY size `L × L` (`L ≥ 2`).
-/

namespace PU2

open scoped Matrix

/-! ### Helper: converting a `P1`-valued coloring into a nonzero `State` -/

lemma exists_prodState_1D_open {K : Submodule ℂ TwoQubit} {L : ℕ}
    (z : Fin L → P1)
    (hz : ∀ (i : Fin L) (hi : i.val + 1 < L), ProdRel K (z i) (z ⟨i.val + 1, hi⟩)) :
    ∃ ψ : State (Fin L), ψ ≠ 0 ∧
      ∀ (i : Fin L) (hi : i.val + 1 < L), SatisfiesEdge K i ⟨i.val + 1, hi⟩ ψ := by
  have hrep : ∀ i : Fin L, ∃ u : NzQubit, (Quotient.mk p1Setoid u : P1) = z i :=
    fun i => Quotient.exists_rep (z i)
  choose u hu using hrep
  refine ⟨prodState (fun i => (u i).1), prodState_ne_zero (fun i => (u i).2), ?_⟩
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  apply satisfiesEdge_prodState K _ hne
  have hrel := hz i hi
  rw [← hu i, ← hu ⟨i.val + 1, hi⟩, prodRel_mk] at hrel
  exact hrel

lemma exists_prodState_2D_open {KH KV : Submodule ℂ TwoQubit} {L : ℕ}
    (z : Fin L → Fin L → P1)
    (hH : ∀ (r c : Fin L) (hc : c.val + 1 < L), ProdRel KH (z r c) (z r ⟨c.val + 1, hc⟩))
    (hV : ∀ (r c : Fin L) (hr : r.val + 1 < L), ProdRel KV (z r c) (z ⟨r.val + 1, hr⟩ c)) :
    ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
      (∀ (r c : Fin L) (hc : c.val + 1 < L), SatisfiesEdge KH (r, c) (r, ⟨c.val + 1, hc⟩) ψ) ∧
      (∀ (r c : Fin L) (hr : r.val + 1 < L), SatisfiesEdge KV (r, c) (⟨r.val + 1, hr⟩, c) ψ) := by
  have hrep : ∀ p : Fin L × Fin L, ∃ u : NzQubit, (Quotient.mk p1Setoid u : P1) = z p.1 p.2 :=
    fun p => Quotient.exists_rep (z p.1 p.2)
  choose u hu using hrep
  refine ⟨prodState (fun p => (u p).1), prodState_ne_zero (fun p => (u p).2), ?_, ?_⟩
  · intro r c hc
    have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro h; have := congr_arg (fun x => x.2.val) h; simp at this
    apply satisfiesEdge_prodState KH _ hne
    have hrel := hH r c hc
    rw [← hu (r, c), ← hu (r, ⟨c.val + 1, hc⟩), prodRel_mk] at hrel
    exact hrel
  · intro r c hr
    have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro h; have := congr_arg (fun x => x.1.val) h; simp at this
    apply satisfiesEdge_prodState KV _ hne
    have hrel := hV r c hr
    rw [← hu (r, c), ← hu (⟨r.val + 1, hr⟩, c), prodRel_mk] at hrel
    exact hrel

lemma exists_prodState_1D_periodic {K : Submodule ℂ TwoQubit} {L : ℕ} (hL : 2 ≤ L)
    (z : Fin L → P1)
    (hz : ∀ i : Fin L, ProdRel K (z i) (z ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∃ ψ : State (Fin L), ψ ≠ 0 ∧
      ∀ i : Fin L, SatisfiesEdge K i ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ψ := by
  have hrep : ∀ i : Fin L, ∃ u : NzQubit, (Quotient.mk p1Setoid u : P1) = z i :=
    fun i => Quotient.exists_rep (z i)
  choose u hu using hrep
  refine ⟨prodState (fun i => (u i).1), prodState_ne_zero (fun i => (u i).2), ?_⟩
  intro i
  have hne : i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro h
    have hv := congr_arg Fin.val h
    simp only at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.val + 1 = L := by omega
      rw [heq, Nat.mod_self] at hv; omega
  apply satisfiesEdge_prodState K _ hne
  have hrel := hz i
  rw [← hu i, ← hu ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, prodRel_mk] at hrel
  exact hrel

lemma exists_prodState_2D_periodic {KH KV : Submodule ℂ TwoQubit} {L : ℕ} (hL : 2 ≤ L)
    (z : Fin L → Fin L → P1)
    (hH : ∀ r c : Fin L, ProdRel KH (z r c) (z r ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hV : ∀ r c : Fin L, ProdRel KV (z r c) (z ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ c)) :
    ∃ ψ : State (Fin L × Fin L), ψ ≠ 0 ∧
      (∀ r c : Fin L, SatisfiesEdge KH (r, c) (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ψ) ∧
      (∀ r c : Fin L, SatisfiesEdge KV (r, c) (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) ψ) := by
  have hrep : ∀ p : Fin L × Fin L, ∃ u : NzQubit, (Quotient.mk p1Setoid u : P1) = z p.1 p.2 :=
    fun p => Quotient.exists_rep (z p.1 p.2)
  choose u hu using hrep
  refine ⟨prodState (fun p => (u p).1), prodState_ne_zero (fun p => (u p).2), ?_, ?_⟩
  · intro r c
    have hne : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro h
      have hv := congr_arg (fun x => x.2.val) h
      simp only at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : c.val + 1 = L := by omega
        rw [heq, Nat.mod_self] at hv; omega
    apply satisfiesEdge_prodState KH _ hne
    have hrel := hH r c
    rw [← hu (r, c), ← hu (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩), prodRel_mk] at hrel
    exact hrel
  · intro r c
    have hne : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := by
      intro h
      have hv := congr_arg (fun x => x.1.val) h
      simp only at hv
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : r.val + 1 = L := by omega
        rw [heq, Nat.mod_self] at hv; omega
    apply satisfiesEdge_prodState KV _ hne
    have hrel := hV r c
    rw [← hu (r, c), ← hu (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c), prodRel_mk] at hrel
    exact hrel

/-! ### 1D Product Cutoff Theorems (Open: L = 4; Periodic: L = 3) -/

/-- Any relation `R` with `RelShape R` admitting a 4-vertex path admits an infinite path (period 1 or 2). -/
theorem prod_1D_open_cutoff {R : P1 → P1 → Prop} (hS : RelShape R)
    (z : Fin 4 → P1) (h01 : R (z 0) (z 1)) (h12 : R (z 1) (z 2)) (h23 : R (z 2) (z 3)) :
    ∀ L : ℕ, ∃ w : Fin L → P1, ∀ (i : Fin L) (hi : i.val + 1 < L), R (w i) (w ⟨i.val + 1, hi⟩) := by
  -- Even simpler: find either a fixed point `R a a` or a 2-cycle `R a b ∧ R b a` or Möbius orbit!
  cases hS with
  | mobius M hM hR =>
    intro L
    refine ⟨fun i => (mobiusEquiv M hM)^[i.val] (z 0), fun i hi => ?_⟩
    rw [hR]
    simp [Function.iterate_succ_apply']
  | cross a b hR =>
    intro L
    refine ⟨fun _ => a, fun i hi => by rw [hR]; exact Or.inl rfl⟩
  | leftLine a hR =>
    intro L
    refine ⟨fun _ => a, fun i hi => by rw [hR]⟩
  | rightLine b hR =>
    intro L
    refine ⟨fun _ => b, fun i hi => by rw [hR]⟩
  | partialBij2 a₁ a₂ hdom hfun _ =>
    -- Pigeonhole on `z 0, z 1, z 2 ∈ {a₁, a₂}`!
    have hz0 := hdom _ _ h01
    have hz1 := hdom _ _ h12
    have hz2 := hdom _ _ h23
    have hcyc : (∃ a, R a a) ∨ (∃ a b, R a b ∧ R b a) := by
      rcases hz0 with e0 | e0 <;> rcases hz1 with e1 | e1 <;> rcases hz2 with e2 | e2
      · exact Or.inl ⟨a₁, by rwa [e0, e1] at h01⟩
      · exact Or.inl ⟨a₁, by rwa [e0, e1] at h01⟩
      · exact Or.inr ⟨a₁, a₂, by rwa [e0, e1] at h01, by rwa [e1, e2] at h12⟩
      · exact Or.inl ⟨a₂, by rwa [e1, e2] at h12⟩
      · exact Or.inl ⟨a₁, by rwa [e1, e2] at h12⟩
      · exact Or.inr ⟨a₂, a₁, by rwa [e0, e1] at h01, by rwa [e1, e2] at h12⟩
      · exact Or.inl ⟨a₂, by rwa [e0, e1] at h01⟩
      · exact Or.inl ⟨a₂, by rwa [e0, e1] at h01⟩
    rcases hcyc with ⟨a, haa⟩ | ⟨a, b, hab, hba⟩
    · intro L; exact ⟨fun _ => a, fun _ _ => haa⟩
    · intro L
      refine ⟨fun i => if i.val % 2 = 0 then a else b, fun i hi => ?_⟩
      by_cases hp : i.val % 2 = 0
      · have hnext : (i.val + 1) % 2 ≠ 0 := by omega
        simp [hp, hnext, hab]
      · have hnext : (i.val + 1) % 2 = 0 := by omega
        simp [hp, hnext, hba]

/-- Every `2 × 2` invertible complex matrix has an eigenvector, so every Möbius bijection has a fixed point! -/
lemma exists_fixed_point_mobius {M : Mat2} (hM : M.det ≠ 0) :
    ∃ p : P1, mobiusEquiv M hM p = p := by
  -- Solve characteristic polynomial λ² - (M 0 0 + M 1 1) λ + det M = 0 over ℂ via Complex.exists_root / quadratic formula!
  -- Actually `disc = (M 0 0 - M 1 1)^2 + 4 * M 0 1 * M 1 0` has a square root `s` in ℂ (`IsAlgClosed` or `Complex.sqrt`? Use `∃ s : ℂ, s * s = disc`!)
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have hsq : ∃ s : ℂ, s * s = (a - d) ^ 2 + 4 * b * c := by
    let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C ((a - d) ^ 2 + 4 * b * c)
    have hdeg : p.degree ≠ 0 := by
      have hnat : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
      rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hnat; simp at hnat), hnat]
      decide
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hdeg
    refine ⟨s, ?_⟩
    simp only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hs
    linear_combination hs
  rcases hsq with ⟨s, hs⟩
  set lam := (a + d + s) / 2
  have hchar : (a - lam) * (d - lam) - b * c = 0 := by
    have h2 : (2 * lam - (a + d)) ^ 2 = (a - d) ^ 2 + 4 * b * c := by
      have : 2 * lam - (a + d) = s := by simp [lam]; ring
      rw [this, sq, hs]
    linear_combination (h2 - (by ring : (2 * lam - (a + d)) ^ 2 - ((a - d) ^ 2 + 4 * b * c) = 4 * ((a - lam) * (d - lam) - b * c))) / 4
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, sub_zero, sub_zero] at hchar
    exact hM (by rw [det2_formula]; exact hchar)
  -- Build a nonzero eigenvector v of M with eigenvalue lam!
  have heig : ∃ v : NzQubit, M *ᵥ v.1 = lam • v.1 := by
    by_cases hb : b ≠ 0
    · refine ⟨⟨![b, lam - a], fun h => hb (by simpa using congr_fun h 0)⟩, ?_⟩
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, c, d]; linear_combination -hchar
    · push_neg at hb
      rw [hb, zero_mul, sub_zero, mul_eq_zero] at hchar
      rcases hchar with hal | hdl
      · have ha : a = lam := sub_eq_zero.mp hal
        by_cases hc : c ≠ 0
        · by_cases had : a = d
          · refine ⟨⟨![0, 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 1)⟩, ?_⟩
            ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, hb]
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d, ← had, ha]
          · refine ⟨⟨![a - d, c], fun h => hc (by simpa using congr_fun h 1)⟩, ?_⟩
            ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, hb, ha]
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, c, d, ha]; ring
        · push Not at hc
          refine ⟨⟨![1, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)⟩, ?_⟩
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, ha]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, hc]
      · have hd : d = lam := sub_eq_zero.mp hdl
        refine ⟨⟨![0, 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 1)⟩, ?_⟩
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, hb]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d, hd]
  rcases heig with ⟨v, hv⟩
  refine ⟨Quotient.mk p1Setoid v, ?_⟩
  change Quotient.mk p1Setoid ⟨M *ᵥ v.1, _⟩ = Quotient.mk p1Setoid v
  rw [mkP1_eq_iff, collinear_iff_exists_smul]
  exact ⟨lam, hlam_ne, hv⟩

/-- 1D periodic ring cutoff `L = 3`: a 3-cycle in `R` implies a fixed point `R a a` (hence ALL periodic `L ≥ 2`)! -/
theorem prod_1D_periodic_cutoff {R : P1 → P1 → Prop} (hS : RelShape R)
    (z : Fin 3 → P1) (h01 : R (z 0) (z 1)) (h12 : R (z 1) (z 2)) (h20 : R (z 2) (z 0)) :
    ∃ a : P1, R a a := by
  cases hS with
  | mobius M hM hR =>
    rcases exists_fixed_point_mobius hM with ⟨a, ha⟩
    exact ⟨a, (hR a a).mpr ha.symm⟩
  | cross a b hR => exact ⟨a, (hR a a).mpr (Or.inl rfl)⟩
  | leftLine a hR => exact ⟨a, (hR a a).mpr rfl⟩
  | rightLine b hR => exact ⟨b, (hR b b).mpr rfl⟩
  | partialBij2 a₁ a₂ hdom _ _ =>
    have hz0 := hdom _ _ h01
    have hz1 := hdom _ _ h12
    have hz2 := hdom _ _ h20
    rcases hz0 with e0 | e0 <;> rcases hz1 with e1 | e1 <;> rcases hz2 with e2 | e2
    · exact ⟨a₁, by rwa [e0, e1] at h01⟩
    · exact ⟨a₁, by rwa [e0, e1] at h01⟩
    · exact ⟨a₁, by rwa [e2, e0] at h20⟩
    · exact ⟨a₂, by rwa [e1, e2] at h12⟩
    · exact ⟨a₁, by rwa [e1, e2] at h12⟩
    · exact ⟨a₂, by rwa [e2, e0] at h20⟩
    · exact ⟨a₂, by rwa [e0, e1] at h01⟩
    · exact ⟨a₂, by rwa [e0, e1] at h01⟩

/-! ### 2D Open Square Cutoff (`L = 4`) for EVERY pair of `RelShape`s! -/

/-- Helper: symmetric swap of `(RH, RV)` for 2D grids. -/
def Valid2DOpen (RH RV : P1 → P1 → Prop) (L : ℕ) : Prop :=
  ∃ z : Fin L → Fin L → P1,
    (∀ (r c : Fin L) (hc : c.val + 1 < L), RH (z r c) (z r ⟨c.val + 1, hc⟩)) ∧
    (∀ (r c : Fin L) (hr : r.val + 1 < L), RV (z r c) (z ⟨r.val + 1, hr⟩ c))

lemma valid2DOpen_swap {RH RV : P1 → P1 → Prop} {L : ℕ} (h : Valid2DOpen RH RV L) :
    Valid2DOpen RV RH L := by
  rcases h with ⟨z, hH, hV⟩
  exact ⟨fun r c => z c r, fun r c hc => hV c r hc, fun r c hr => hH c r hr⟩

lemma valid2DOpen_of_const {RH RV : P1 → P1 → Prop} {a : P1} (hH : RH a a) (hV : RV a a) :
    ∀ L, Valid2DOpen RH RV L :=
  fun L => ⟨fun _ _ => a, fun _ _ _ => hH, fun _ _ _ => hV⟩

lemma valid2DOpen_of_checker {RH RV : P1 → P1 → Prop} {a b : P1}
    (hH1 : RH a b) (hH2 : RH b a) (hV1 : RV a b) (hV2 : RV b a) :
    ∀ L, Valid2DOpen RH RV L := by
  intro L
  refine ⟨fun r c => if (r.val + c.val) % 2 = 0 then a else b, ?_, ?_⟩
  · intro r c hc
    by_cases hp : (r.val + c.val) % 2 = 0
    · have h2 : (r.val + (c.val + 1)) % 2 ≠ 0 := by omega
      simp [hp, h2, hH1]
    · have h2 : (r.val + (c.val + 1)) % 2 = 0 := by omega
      simp [hp, h2, hH2]
  · intro r c hr
    by_cases hp : (r.val + c.val) % 2 = 0
    · have h2 : (r.val + 1 + c.val) % 2 ≠ 0 := by omega
      simp [hp, h2, hV1]
    · have h2 : (r.val + 1 + c.val) % 2 = 0 := by omega
      simp [hp, h2, hV2]

lemma valid2DOpen_of_col_alt {RH RV : P1 → P1 → Prop} {a b : P1}
    (hHa : RH a a) (hHb : RH b b) (hV1 : RV a b) (hV2 : RV b a) :
    ∀ L, Valid2DOpen RH RV L := by
  intro L
  refine ⟨fun r _ => if r.val % 2 = 0 then a else b, ?_, ?_⟩
  · intro r c hc
    by_cases hp : r.val % 2 = 0 <;> simp [hp, hHa, hHb]
  · intro r c hr
    by_cases hp : r.val % 2 = 0
    · have h2 : (r.val + 1) % 2 ≠ 0 := by omega
      simp [hp, h2, hV1]
    · have h2 : (r.val + 1) % 2 = 0 := by omega
      simp [hp, h2, hV2]

lemma valid2DOpen_of_row_alt {RH RV : P1 → P1 → Prop} {a b : P1}
    (hH1 : RH a b) (hH2 : RH b a) (hVa : RV a a) (hVb : RV b b) :
    ∀ L, Valid2DOpen RH RV L :=
  fun L => valid2DOpen_swap (valid2DOpen_of_col_alt hVa hVb hH1 hH2 L)

/-- Subcase `(Mobius, Mobius)`: already decided at `3 × 3`! -/
lemma cutoff_2D_mobius_mobius {RH RV : P1 → P1 → Prop}
    {MH MV : Mat2} (hMH : MH.det ≠ 0) (hMV : MV.det ≠ 0)
    (hRH : ∀ p q, RH p q ↔ q = mobiusEquiv MH hMH p)
    (hRV : ∀ p q, RV p q ↔ q = mobiusEquiv MV hMV p)
    (h3 : Valid2DOpen RH RV 3) :
    ∀ L, Valid2DOpen RH RV L := by
  set fH := mobiusEquiv MH hMH
  set fV := mobiusEquiv MV hMV
  by_cases hcomm : ∀ p : P1, fH (fV p) = fV (fH p)
  · rcases h3 with ⟨z, _, _⟩
    -- Commuting Möbius maps generate a valid grid for all L from any seed `z 0 0`!
    have hiter : ∀ (r c : ℕ) (p : P1), fH^[c] (fV^[r] p) = fV^[r] (fH^[c] p) := by
      have hcomm1 : ∀ (r : ℕ) (p : P1), fH (fV^[r] p) = fV^[r] (fH p) := by
        intro r; induction r with
        | zero => intro p; rfl
        | succ r ih => intro p; simp only [Function.iterate_succ_apply']; rw [hcomm, ih]
      intro r c; induction c with
      | zero => intro p; rfl
      | succ c ih => intro p; simp only [Function.iterate_succ_apply']; rw [ih, hcomm1]
    intro L
    refine ⟨fun r c => fH^[c.val] (fV^[r.val] (z 0 0)), ?_, ?_⟩
    · intro r c hc; rw [hRH]; simp [Function.iterate_succ_apply']
    · intro r c hr
      rw [hRV]
      have h1 := hiter r.val c.val (z 0 0)
      have h2 := hiter (r.val + 1) c.val (z 0 0)
      change fH^[c.val] (fV^[r.val + 1] (z 0 0)) = fV (fH^[c.val] (fV^[r.val] (z 0 0)))
      rw [h1, h2, Function.iterate_succ_apply']
  · push_neg at hcomm
    rcases mobius_commutator_at_most_two hMH hMV hcomm with ⟨f₁, f₂, hfix⟩
    rcases h3 with ⟨z, hzH, hzV⟩
    -- All 4 plaquette top-left corners `(0,0), (0,1), (1,0), (1,1)` satisfy `fH (fV p) = fV (fH p)`!
    have hplaq : ∀ (r c : Fin 3) (hr : r.val + 1 < 3) (hc : c.val + 1 < 3),
        fH (fV (z r c)) = fV (fH (z r c)) := by
      intro r c hr hc
      have e1 : z r ⟨c.val + 1, hc⟩ = fH (z r c) := (hRH _ _).mp (hzH r c hc)
      have e2 : z ⟨r.val + 1, hr⟩ c = fV (z r c) := (hRV _ _).mp (hzV r c hr)
      have e3 : z ⟨r.val + 1, hr⟩ ⟨c.val + 1, hc⟩ = fH (z ⟨r.val + 1, hr⟩ c) :=
        (hRH _ _).mp (hzH ⟨r.val + 1, hr⟩ c hc)
      have e4 : z ⟨r.val + 1, hr⟩ ⟨c.val + 1, hc⟩ = fV (z r ⟨c.val + 1, hc⟩) :=
        (hRV _ _).mp (hzV r ⟨c.val + 1, hc⟩ hr)
      rw [← e2, ← e3, e4, e1]
    have c00 := hplaq 0 0 (by decide) (by decide)
    have c01 := hplaq 0 1 (by decide) (by decide)
    have c10 := hplaq 1 0 (by decide) (by decide)
    have c11 := hplaq 1 1 (by decide) (by decide)
    have z01 : z 0 1 = fH (z 0 0) := (hRH _ _).mp (hzH 0 0 (by decide))
    have z10 : z 1 0 = fV (z 0 0) := (hRV _ _).mp (hzV 0 0 (by decide))
    have z11_H : z 1 1 = fH (z 1 0) := (hRH _ _).mp (hzH 1 0 (by decide))
    have z11_V : z 1 1 = fV (z 0 1) := (hRV _ _).mp (hzV 0 1 (by decide))
    set a := z 0 0
    have haF : a = f₁ ∨ a = f₂ := hfix a c00
    have hHaF : fH a = f₁ ∨ fH a = f₂ := hfix (fH a) (by rwa [← z01])
    have hVaF : fV a = f₁ ∨ fV a = f₂ := hfix (fV a) (by rwa [← z10])
    have hHVaF : fH (fV a) = f₁ ∨ fH (fV a) = f₂ := hfix (fH (fV a)) (by rw [← z10, ← z11_H]; exact c11)
    by_cases hHa : fH a = a
    · by_cases hVa : fV a = a
      · exact valid2DOpen_of_const ((hRH _ _).mpr hHa.symm) ((hRV _ _).mpr hVa.symm)
      · -- `fH a = a`, `b := fV a ≠ a`, so `{f₁, f₂} = {a, b}`!
        set b := fV a
        have hab : b ≠ a := hVa
        have hF_eq : ∀ p, (p = f₁ ∨ p = f₂) → p = a ∨ p = b := by
          intro p hp
          rcases haF with rfl | rfl <;> rcases hVaF with hb | hb
          · exact absurd hb hab
          · rcases hp with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr hb.symm]
          · rcases hp with rfl | rfl <;> [exact Or.inr hb.symm; exact Or.inl rfl]
          · exact absurd hb hab
        have hHb : fH b = b := by rw [c00, hHa]
        have hH_ne : fH ≠ Equiv.refl P1 := by
          intro heq; apply hcomm.choose_spec
          have : ∀ p, fH p = p := fun p => by rw [heq]; rfl
          simp [this]
        have hVb_fixH : fH (fV b) = fV b := by
          have cb : fH (fV b) = fV (fH b) := by rw [← z10]; exact c10
          rw [cb, hHb]
        rcases mobius_at_most_two_fixed hMH hH_ne with ⟨g₁, g₂, hg⟩
        have hVb_in : fV b = a ∨ fV b = b := by
          have ha_g := hg a hHa; have hb_g := hg b hHb; have hvb_g := hg (fV b) hVb_fixH
          rcases ha_g with rfl | rfl <;> rcases hb_g with e | e
          · exact absurd e hab
          · rcases hvb_g with h | h <;> [exact Or.inl h; exact Or.inr (h.trans e.symm)]
          · rcases hvb_g with h | h <;> [exact Or.inr (h.trans e.symm); exact Or.inl h]
          · exact absurd e hab
        have hVb_eq_a : fV b = a := hVb_in.resolve_right (fun h => hab (fV.injective h))
        exact valid2DOpen_of_col_alt ((hRH _ _).mpr hHa.symm) ((hRH _ _).mpr hHb.symm)
          ((hRV _ _).mpr rfl) ((hRV _ _).mpr hVb_eq_a.symm)
    · by_cases hVa : fV a = a
      · -- Symmetric to above: `fV a = a`, `b := fH a ≠ a`
        set b := fH a
        have hab : b ≠ a := hHa
        have hVb : fV b = b := by rw [← c00, hVa]
        have hV_ne : fV ≠ Equiv.refl P1 := by
          intro heq; apply hcomm.choose_spec
          have : ∀ p, fV p = p := fun p => by rw [heq]; rfl
          simp [this]
        have hHb_fixV : fV (fH b) = fH b := by
          have cb : fH (fV b) = fV (fH b) := by rw [← z01]; exact c01
          rw [← cb, hVb]
        rcases mobius_at_most_two_fixed hMV hV_ne with ⟨g₁, g₂, hg⟩
        have hHb_in : fH b = a ∨ fH b = b := by
          have ha_g := hg a hVa; have hb_g := hg b hVb; have hhb_g := hg (fH b) hHb_fixV
          rcases ha_g with rfl | rfl <;> rcases hb_g with e | e
          · exact absurd e hab
          · rcases hhb_g with h | h <;> [exact Or.inl h; exact Or.inr (h.trans e.symm)]
          · rcases hhb_g with h | h <;> [exact Or.inr (h.trans e.symm); exact Or.inl h]
          · exact absurd e hab
        have hHb_eq_a : fH b = a := hHb_in.resolve_right (fun h => hab (fH.injective h))
        exact valid2DOpen_of_row_alt ((hRH _ _).mpr rfl) ((hRH _ _).mpr hHb_eq_a.symm)
          ((hRV _ _).mpr hVa.symm) ((hRV _ _).mpr hVb.symm)
      · -- Both `fH a ≠ a` and `fV a ≠ a`, and all of `a, fH a, fV a, fH (fV a)` lie in `{f₁, f₂}`!
        -- Therefore `fH a = fV a =: b ≠ a`, and `fH b = fV b = a`!
        have hb_eq : fH a = fV a := by
          rcases haF with e0 | e0 <;> rcases hHaF with eH | eH <;> rcases hVaF with eV | eV
          · exact absurd (eH.trans e0.symm) hHa
          · exact absurd (eH.trans e0.symm) hHa
          · exact absurd (eV.trans e0.symm) hVa
          · exact eH.trans eV.symm
          · exact eH.trans eV.symm
          · exact absurd (eV.trans e0.symm) hVa
          · exact absurd (eH.trans e0.symm) hHa
          · exact absurd (eH.trans e0.symm) hHa
        set b := fH a
        have hab : b ≠ a := hHa
        have hHb_in : fH b = a ∨ fH b = b := by
          have hHb_F : fH b = f₁ ∨ fH b = f₂ := by rw [hb_eq]; exact hHVaF
          rcases haF with e0 | e0 <;> rcases hHaF with eH | eH
          · exact absurd (eH.trans e0.symm) hHa
          · rcases hHb_F with h | h <;> [exact Or.inl (h.trans e0.symm); exact Or.inr (h.trans eH.symm)]
          · rcases hHb_F with h | h <;> [exact Or.inr (h.trans eH.symm); exact Or.inl (h.trans e0.symm)]
          · exact absurd (eH.trans e0.symm) hHa
        have hHb : fH b = a := hHb_in.resolve_right (fun h => hab (fH.injective h))
        have hVb : fV b = a := by rw [← c00, ← hb_eq, hHb]
        exact valid2DOpen_of_checker ((hRH _ _).mpr rfl) ((hRH _ _).mpr hHb.symm)
          ((hRV _ _).mpr hb_eq) ((hRV _ _).mpr hVb.symm)

/-- Subcase `(Cross, Cross)`: already decided at `3 × 3`! -/
lemma cutoff_2D_cross_cross {RH RV : P1 → P1 → Prop} {aH bH aV bV : P1}
    (hRH : ∀ p q, RH p q ↔ p = aH ∨ q = bH)
    (hRV : ∀ p q, RV p q ↔ p = aV ∨ q = bV)
    (h3 : Valid2DOpen RH RV 3) :
    ∀ L, Valid2DOpen RH RV L := by
  by_cases hshare : (aH = aV ∨ aH = bV) ∨ (bH = aV ∨ bH = bV)
  · rcases hshare with (rfl | rfl) | (rfl | rfl)
    · exact valid2DOpen_of_const ((hRH _ _).mpr (Or.inl rfl)) ((hRV _ _).mpr (Or.inl rfl))
    · exact valid2DOpen_of_const ((hRH _ _).mpr (Or.inl rfl)) ((hRV _ _).mpr (Or.inr rfl))
    · exact valid2DOpen_of_const ((hRH _ _).mpr (Or.inr rfl)) ((hRV _ _).mpr (Or.inl rfl))
    · exact valid2DOpen_of_const ((hRH _ _).mpr (Or.inr rfl)) ((hRV _ _).mpr (Or.inr rfl))
  · push_neg at hshare
    rcases hshare with ⟨⟨haHaV, haHbV⟩, ⟨hbHaV, hbHbV⟩⟩
    rcases h3 with ⟨z, hzH, hzV⟩
    have hboth_eq : aH = bH ∧ aV = bV := by
      have H00 : RH (z 0 0) (z 0 1) := hzH 0 0 (by decide)
      have H01 : RH (z 0 1) (z 0 2) := hzH 0 1 (by decide)
      have H10 : RH (z 1 0) (z 1 1) := hzH 1 0 (by decide)
      have H11 : RH (z 1 1) (z 1 2) := hzH 1 1 (by decide)
      have H20 : RH (z 2 0) (z 2 1) := hzH 2 0 (by decide)
      have H21 : RH (z 2 1) (z 2 2) := hzH 2 1 (by decide)
      have V00 : RV (z 0 0) (z 1 0) := hzV 0 0 (by decide)
      have V10 : RV (z 1 0) (z 2 0) := hzV 1 0 (by decide)
      have V01 : RV (z 0 1) (z 1 1) := hzV 0 1 (by decide)
      have V11 : RV (z 1 1) (z 2 1) := hzV 1 1 (by decide)
      have V02 : RV (z 0 2) (z 1 2) := hzV 0 2 (by decide)
      have V12 : RV (z 1 2) (z 2 2) := hzV 1 2 (by decide)
      by_cases hc : z 1 1 = aH ∨ z 1 1 = bH
      · have hcV1 : z 1 1 ≠ aV := by rcases hc with h | h <;> rw [h] <;> assumption
        have hcV2 : z 1 1 ≠ bV := by rcases hc with h | h <;> rw [h] <;> assumption
        have z01 : z 0 1 = aV := ((hRV _ _).mp V01).resolve_right hcV2
        have z21 : z 2 1 = bV := ((hRV _ _).mp V11).resolve_left hcV1
        have z00 : z 0 0 = aH := ((hRH _ _).mp H00).resolve_right (by rw [z01]; exact hbHaV.symm)
        have z02 : z 0 2 = bH := ((hRH _ _).mp H01).resolve_left (by rw [z01]; exact haHaV.symm)
        have z20 : z 2 0 = aH := ((hRH _ _).mp H20).resolve_right (by rw [z21]; exact hbHbV.symm)
        have z22 : z 2 2 = bH := ((hRH _ _).mp H21).resolve_left (by rw [z21]; exact haHbV.symm)
        have z10_b : z 1 0 = bV := ((hRV _ _).mp V00).resolve_left (by rw [z00]; exact haHaV)
        have z10_a : z 1 0 = aV := ((hRV _ _).mp V10).resolve_right (by rw [z20]; exact haHbV)
        have z12_b : z 1 2 = bV := ((hRV _ _).mp V02).resolve_left (by rw [z02]; exact hbHaV)
        have z11_b : z 1 1 = bH := ((hRH _ _).mp H10).resolve_left (by rw [z10_a]; exact haHaV.symm)
        have z11_a : z 1 1 = aH := ((hRH _ _).mp H11).resolve_right (by rw [z12_b]; exact hbHbV.symm)
        exact ⟨z11_a.symm.trans z11_b, z10_a.symm.trans z10_b⟩
      · push Not at hc
        have z10 : z 1 0 = aH := ((hRH _ _).mp H10).resolve_right hc.2
        have z12 : z 1 2 = bH := ((hRH _ _).mp H11).resolve_left hc.1
        have z00 : z 0 0 = aV := ((hRV _ _).mp V00).resolve_right (by rw [z10]; exact haHbV)
        have z20 : z 2 0 = bV := ((hRV _ _).mp V10).resolve_left (by rw [z10]; exact haHaV)
        have z02 : z 0 2 = aV := ((hRV _ _).mp V02).resolve_right (by rw [z12]; exact hbHbV)
        have z22 : z 2 2 = bV := ((hRV _ _).mp V12).resolve_left (by rw [z12]; exact hbHaV)
        have z01_b : z 0 1 = bH := ((hRH _ _).mp H00).resolve_left (by rw [z00]; exact haHaV.symm)
        have z01_a : z 0 1 = aH := ((hRH _ _).mp H01).resolve_right (by rw [z02]; exact hbHaV.symm)
        have z21_b : z 2 1 = bH := ((hRH _ _).mp H20).resolve_left (by rw [z20]; exact haHbV.symm)
        have z11_b : z 1 1 = bV := ((hRV _ _).mp V01).resolve_left (by rw [z01_a]; exact haHaV)
        have z11_a : z 1 1 = aV := ((hRV _ _).mp V11).resolve_right (by rw [z21_b]; exact hbHbV)
        exact ⟨z01_a.symm.trans z01_b, z11_a.symm.trans z11_b⟩
    rcases hboth_eq with ⟨hH_eq, hV_eq⟩
    exact valid2DOpen_of_checker
      ((hRH _ _).mpr (Or.inl rfl)) ((hRH _ _).mpr (Or.inr hH_eq))
      ((hRV _ _).mpr (Or.inr hV_eq)) ((hRV _ _).mpr (Or.inl rfl))

/-- Core dichotomy for `(Cross a b, bijection f)` on a `3 × 3` open grid. -/
lemma cross_bij_3x3_dichotomy {RH RV : P1 → P1 → Prop} {a b : P1} {f : P1 ≃ P1}
    (hRH : ∀ p q, RH p q ↔ p = a ∨ q = b)
    (hRV : ∀ p q, RV p q ↔ q = f p)
    (h3 : Valid2DOpen RH RV 3) :
    f a = a ∨ f b = b ∨ (a = b ∧ f (f a) = a) ∨ (f a = b ∧ f b = a) := by
  by_cases hfa : f a = a
  · exact Or.inl hfa
  by_cases hfb : f b = b
  · exact Or.inr (Or.inl hfb)
  rcases h3 with ⟨z, hzH, hzV⟩
  have hcol : ∀ (c : Fin 3), z 1 c = f (z 0 c) ∧ z 2 c = f (f (z 0 c)) := by
    intro c
    have h1 : z 1 c = f (z 0 c) := (hRV _ _).mp (hzV 0 c (by decide))
    have h2 : z 2 c = f (z 1 c) := (hRV _ _).mp (hzV 1 c (by decide))
    exact ⟨h1, by rw [h2, h1]⟩
  -- Helper: any transition from column x to column y (both f-orbits of length 3)
  have hstep : ∀ x y : P1,
      (x = a ∨ y = b) → (f x = a ∨ f y = b) → (f (f x) = a ∨ f (f y) = b) →
      (f y = b ∧ f (f a) = a) ∨ (y = b ∧ f (f b) = b) := by
    intro x y h0 h1 h2
    by_cases hfx : f x = a
    · have hx_ne : x ≠ a := fun hx => hfa (by rwa [hx] at hfx)
      have hffx_ne : f (f x) ≠ a := by rw [hfx]; exact hfa
      have hy : y = b := h0.resolve_left hx_ne
      have hffy : f (f y) = b := h2.resolve_left hffx_ne
      exact Or.inr ⟨hy, by rwa [hy] at hffy⟩
    · have hfy : f y = b := h1.resolve_left hfx
      have hy_ne : y ≠ b := fun hy => hfb (by rwa [hy] at hfy)
      have hffy_ne : f (f y) ≠ b := by rw [hfy]; exact hfb
      have hx : x = a := h0.resolve_right hy_ne
      have hffx : f (f x) = a := h2.resolve_right hffy_ne
      exact Or.inl ⟨hfy, by rwa [hx] at hffx⟩
  have hstep_rev : ∀ x y : P1,
      (x = a ∨ y = b) → (f x = a ∨ f y = b) → (f (f x) = a ∨ f (f y) = b) →
      (f x = a ∧ f (f b) = b) ∨ (x = a ∧ f (f a) = a) := by
    intro x y h0 h1 h2
    by_cases hfy : f y = b
    · have hy_ne : y ≠ b := fun hy => hfb (by rwa [hy] at hfy)
      have hffy_ne : f (f y) ≠ b := by rw [hfy]; exact hfb
      have hx : x = a := h0.resolve_right hy_ne
      have hffx : f (f x) = a := h2.resolve_right hffy_ne
      exact Or.inr ⟨hx, by rwa [hx] at hffx⟩
    · have hfx : f x = a := h1.resolve_right hfy
      have hx_ne : x ≠ a := fun hx => hfa (by rwa [hx] at hfx)
      have hffx_ne : f (f x) ≠ a := by rw [hfx]; exact hfa
      have hy : y = b := h0.resolve_left hx_ne
      have hffy : f (f y) = b := h2.resolve_left hffx_ne
      exact Or.inl ⟨hfx, by rwa [hy] at hffy⟩
  have h01 := hstep (z 0 0) (z 0 1)
    ((hRH _ _).mp (hzH 0 0 (by decide)))
    (by simpa [(hcol 0).1, (hcol 1).1] using (hRH _ _).mp (hzH 1 0 (by decide)))
    (by simpa [(hcol 0).2, (hcol 1).2] using (hRH _ _).mp (hzH 2 0 (by decide)))
  have h12 := hstep_rev (z 0 1) (z 0 2)
    ((hRH _ _).mp (hzH 0 1 (by decide)))
    (by simpa [(hcol 1).1, (hcol 2).1] using (hRH _ _).mp (hzH 1 1 (by decide)))
    (by simpa [(hcol 1).2, (hcol 2).2] using (hRH _ _).mp (hzH 2 1 (by decide)))
  rcases h01 with ⟨hfy_b, hffa⟩ | ⟨hy_b, hffb⟩ <;> rcases h12 with ⟨hfy_a, hffb'⟩ | ⟨hy_a, hffa'⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hfy_a.symm.trans hfy_b, hffa⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rwa [hy_a] at hfy_b, by rw [← hfy_b, hy_a]; exact hffa'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hfy_a, hy_b]; exact hffb, by rwa [hy_b] at hfy_a⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hy_a.symm.trans hy_b, hffa'⟩))

/-- Subcase `(Cross, Mobius)`: already decided at `3 × 3`! -/
lemma cutoff_2D_cross_mobius {RH RV : P1 → P1 → Prop} {a b : P1}
    {MV : Mat2} (hMV : MV.det ≠ 0)
    (hRH : ∀ p q, RH p q ↔ p = a ∨ q = b)
    (hRV : ∀ p q, RV p q ↔ q = mobiusEquiv MV hMV p)
    (h3 : Valid2DOpen RH RV 3) :
    ∀ L, Valid2DOpen RH RV L := by
  set f := mobiusEquiv MV hMV
  rcases cross_bij_3x3_dichotomy hRH hRV h3 with hfa | hfb | ⟨hab, hffa⟩ | ⟨hfab, hfba⟩
  · exact valid2DOpen_of_const ((hRH _ _).mpr (Or.inl rfl)) ((hRV _ _).mpr hfa.symm)
  · exact valid2DOpen_of_const ((hRH _ _).mpr (Or.inr rfl)) ((hRV _ _).mpr hfb.symm)
  · exact valid2DOpen_of_checker
      ((hRH _ _).mpr (Or.inl rfl)) ((hRH _ _).mpr (Or.inr hab))
      ((hRV _ _).mpr rfl) ((hRV _ _).mpr hffa.symm)
  · exact valid2DOpen_of_col_alt
      ((hRH _ _).mpr (Or.inl rfl)) ((hRH _ _).mpr (Or.inr rfl))
      ((hRV _ _).mpr hfab.symm) ((hRV _ _).mpr hfba.symm)

/-- Subcase `(LeftLine, anything)`: already decided at `2 × 2`! -/
lemma cutoff_2D_leftLine_any {RH RV : P1 → P1 → Prop} {a : P1}
    (hRH : ∀ p q, RH p q ↔ p = a)
    (h2 : Valid2DOpen RH RV 2) :
    ∀ L, Valid2DOpen RH RV L := by
  rcases h2 with ⟨z, hzH, hzV⟩
  have h00 : z 0 0 = a := (hRH _ _).mp (hzH 0 0 (by decide))
  have h10 : z 1 0 = a := (hRH _ _).mp (hzH 1 0 (by decide))
  have hV : RV a a := by simpa [h00, h10] using hzV 0 0 (by decide)
  exact valid2DOpen_of_const ((hRH _ _).mpr rfl) hV

/-- Subcase `(RightLine, anything)`: already decided at `2 × 2`! -/
lemma cutoff_2D_rightLine_any {RH RV : P1 → P1 → Prop} {b : P1}
    (hRH : ∀ p q, RH p q ↔ q = b)
    (h2 : Valid2DOpen RH RV 2) :
    ∀ L, Valid2DOpen RH RV L := by
  rcases h2 with ⟨z, hzH, hzV⟩
  have h01 : z 0 1 = b := (hRH _ _).mp (hzH 0 0 (by decide))
  have h11 : z 1 1 = b := (hRH _ _).mp (hzH 1 0 (by decide))
  have hV : RV b b := by simpa [h01, h11] using hzV 0 1 (by decide)
  exact valid2DOpen_of_const ((hRH _ _).mpr rfl) hV

/-- Subcase `(PartialBij2, anything)`: decided at `4 × 4` (for ANY vertical relation `RV`)! -/
lemma cutoff_2D_partialBij2_any {RH RV : P1 → P1 → Prop} {a₁ a₂ : P1}
    (hdom : ∀ p q, RH p q → p = a₁ ∨ p = a₂)
    (hfun : ∀ p q₁ q₂, RH p q₁ → RH p q₂ → q₁ = q₂)
    (hinj : ∀ p₁ p₂ q, RH p₁ q → RH p₂ q → p₁ = p₂)
    (h4 : Valid2DOpen RH RV 4) :
    ∀ L, Valid2DOpen RH RV L := by
  rcases h4 with ⟨z, hzH, hzV⟩
  have hH0 : ∀ r : Fin 4, RH (z r 0) (z r 1) := fun r => hzH r 0 (by decide)
  have hH1 : ∀ r : Fin 4, RH (z r 1) (z r 2) := fun r => hzH r 1 (by decide)
  have hH2 : ∀ r : Fin 4, RH (z r 2) (z r 3) := fun r => hzH r 2 (by decide)
  have hV00 : RV (z 0 0) (z 1 0) := hzV 0 0 (by decide)
  have hV10 : RV (z 1 0) (z 2 0) := hzV 1 0 (by decide)
  have hV01 : RV (z 0 1) (z 1 1) := hzV 0 1 (by decide)
  have hV11 : RV (z 1 1) (z 2 1) := hzV 1 1 (by decide)
  have hrow_dom : ∀ r : Fin 4,
      (z r 0 = a₁ ∨ z r 0 = a₂) ∧ (z r 1 = a₁ ∨ z r 1 = a₂) ∧ (z r 2 = a₁ ∨ z r 2 = a₂) :=
    fun r => ⟨hdom _ _ (hH0 r), hdom _ _ (hH1 r), hdom _ _ (hH2 r)⟩
  by_cases hcyc : a₁ ≠ a₂ ∧ RH a₁ a₂ ∧ RH a₂ a₁
  · rcases hcyc with ⟨_, h12, h21⟩
    have hrow_opp : ∀ r : Fin 4,
        (z r 0 = a₁ ∧ z r 1 = a₂) ∨ (z r 0 = a₂ ∧ z r 1 = a₁) := by
      intro r
      rcases (hrow_dom r).1 with h0 | h0
      · exact Or.inl ⟨h0, hfun a₁ _ _ (by simpa [h0] using hH0 r) h12⟩
      · exact Or.inr ⟨h0, hfun a₂ _ _ (by simpa [h0] using hH0 r) h21⟩
    rcases hrow_opp 0 with ⟨r00, r01⟩ | ⟨r00, r01⟩ <;>
    rcases hrow_opp 1 with ⟨r10, r11⟩ | ⟨r10, r11⟩ <;>
    rcases hrow_opp 2 with ⟨r20, r21⟩ | ⟨r20, r21⟩
    · exact valid2DOpen_of_row_alt h12 h21 (by simpa [r00, r10] using hV00) (by simpa [r01, r11] using hV01)
    · exact valid2DOpen_of_row_alt h12 h21 (by simpa [r00, r10] using hV00) (by simpa [r01, r11] using hV01)
    · exact valid2DOpen_of_checker h12 h21 (by simpa [r00, r10] using hV00) (by simpa [r10, r20] using hV10)
    · exact valid2DOpen_of_row_alt h12 h21 (by simpa [r11, r21] using hV11) (by simpa [r10, r20] using hV10)
    · exact valid2DOpen_of_row_alt h12 h21 (by simpa [r10, r20] using hV10) (by simpa [r11, r21] using hV11)
    · exact valid2DOpen_of_checker h12 h21 (by simpa [r10, r20] using hV10) (by simpa [r00, r10] using hV00)
    · exact valid2DOpen_of_row_alt h12 h21 (by simpa [r01, r11] using hV01) (by simpa [r00, r10] using hV00)
    · exact valid2DOpen_of_row_alt h12 h21 (by simpa [r01, r11] using hV01) (by simpa [r00, r10] using hV00)
  · have hrow_fix : ∀ r : Fin 4, RH (z r 0) (z r 0) := by
      intro r
      have e01 := hH0 r; have e12 := hH1 r
      rcases (hrow_dom r).1 with h0 | h0 <;>
      rcases (hrow_dom r).2.1 with h1 | h1 <;>
      rcases (hrow_dom r).2.2 with h2 | h2
      · simpa [h0, h1] using e01
      · simpa [h0, h1] using e01
      · by_cases heq : a₁ = a₂
        · simpa [h0, h1, heq] using e01
        · exact absurd ⟨heq, by simpa [h0, h1] using e01, by simpa [h1, h2] using e12⟩ hcyc
      · have heq : a₁ = a₂ := hinj _ _ _ (by simpa [h0, h1] using e01) (by simpa [h1, h2] using e12)
        simpa [h0, h1, heq] using e01
      · have heq : a₂ = a₁ := hinj _ _ _ (by simpa [h0, h1] using e01) (by simpa [h1, h2] using e12)
        simpa [h0, h1, heq] using e01
      · by_cases heq : a₁ = a₂
        · simpa [h0, h1, heq] using e01
        · exact absurd ⟨heq, by simpa [h1, h2] using e12, by simpa [h0, h1] using e01⟩ hcyc
      · simpa [h0, h1] using e01
      · simpa [h0, h1] using e01
    rcases (hrow_dom 0).1 with r0 | r0 <;>
    rcases (hrow_dom 1).1 with r1 | r1 <;>
    rcases (hrow_dom 2).1 with r2 | r2
    · exact valid2DOpen_of_const (by simpa [r0] using hrow_fix 0) (by simpa [r0, r1] using hV00)
    · exact valid2DOpen_of_const (by simpa [r0] using hrow_fix 0) (by simpa [r0, r1] using hV00)
    · exact valid2DOpen_of_col_alt (by simpa [r0] using hrow_fix 0) (by simpa [r1] using hrow_fix 1)
        (by simpa [r0, r1] using hV00) (by simpa [r1, r2] using hV10)
    · exact valid2DOpen_of_const (by simpa [r1] using hrow_fix 1) (by simpa [r1, r2] using hV10)
    · exact valid2DOpen_of_const (by simpa [r1] using hrow_fix 1) (by simpa [r1, r2] using hV10)
    · exact valid2DOpen_of_col_alt (by simpa [r1] using hrow_fix 1) (by simpa [r0] using hrow_fix 0)
        (by simpa [r1, r2] using hV10) (by simpa [r0, r1] using hV00)
    · exact valid2DOpen_of_const (by simpa [r0] using hrow_fix 0) (by simpa [r0, r1] using hV00)
    · exact valid2DOpen_of_const (by simpa [r0] using hrow_fix 0) (by simpa [r0, r1] using hV00)

/-- Restriction of a valid `L`-grid to any smaller `m ≤ L`. -/
lemma valid2DOpen_mono {RH RV : P1 → P1 → Prop} {m L : ℕ} (hm : m ≤ L)
    (hL : Valid2DOpen RH RV L) : Valid2DOpen RH RV m := by
  rcases hL with ⟨z, hzH, hzV⟩
  refine ⟨fun r c => z ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ ⟨c.val, lt_of_lt_of_le c.isLt hm⟩, ?_, ?_⟩
  · intro r c hc
    exact hzH ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ ⟨c.val, lt_of_lt_of_le c.isLt hm⟩ (lt_of_lt_of_le hc hm)
  · intro r c hr
    exact hzV ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ ⟨c.val, lt_of_lt_of_le c.isLt hm⟩ (lt_of_lt_of_le hr hm)

/-- **Complete 2D Open Square Product Cutoff (`L = 4`)**: for ANY pair of `RelShape`s! -/
theorem prod_2D_open_cutoff {RH RV : P1 → P1 → Prop}
    (hSH : RelShape RH) (hSV : RelShape RV)
    (h4 : Valid2DOpen RH RV 4) :
    ∀ L, Valid2DOpen RH RV L := by
  have h3 : Valid2DOpen RH RV 3 := valid2DOpen_mono (by decide) h4
  have h2 : Valid2DOpen RH RV 2 := valid2DOpen_mono (by decide) h4
  cases hSH with
  | leftLine a hRH => exact cutoff_2D_leftLine_any hRH h2
  | rightLine b hRH => exact cutoff_2D_rightLine_any hRH h2
  | partialBij2 a₁ a₂ hdom hfun hinj => exact cutoff_2D_partialBij2_any hdom hfun hinj h4
  | mobius MH hMH hRH =>
    cases hSV with
    | mobius MV hMV hRV => exact cutoff_2D_mobius_mobius hMH hMV hRH hRV h3
    | cross a b hRV =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_cross_mobius hMH hRV hRH (valid2DOpen_swap h3) L)
    | leftLine a hRV =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_leftLine_any hRV (valid2DOpen_swap h2) L)
    | rightLine b hRV =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_rightLine_any hRV (valid2DOpen_swap h2) L)
    | partialBij2 a₁ a₂ hdom hfun hinj =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_partialBij2_any hdom hfun hinj (valid2DOpen_swap h4) L)
  | cross aH bH hRH =>
    cases hSV with
    | mobius MV hMV hRV => exact cutoff_2D_cross_mobius hMV hRH hRV h3
    | cross aV bV hRV => exact cutoff_2D_cross_cross hRH hRV h3
    | leftLine a hRV =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_leftLine_any hRV (valid2DOpen_swap h2) L)
    | rightLine b hRV =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_rightLine_any hRV (valid2DOpen_swap h2) L)
    | partialBij2 a₁ a₂ hdom hfun hinj =>
      intro L
      exact valid2DOpen_swap (cutoff_2D_partialBij2_any hdom hfun hinj (valid2DOpen_swap h4) L)

/-! ### 2D Periodic Torus Product Cutoff (`L = 3`): ALWAYS forces a constant fixed point! -/

def Valid2DPeriodic (RH RV : P1 → P1 → Prop) (L : ℕ) : Prop :=
  ∃ z : Fin L → Fin L → P1,
    (∀ r c : Fin L, RH (z r c) (z r ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)⟩)) ∧
    (∀ r c : Fin L, RV (z r c) (z ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩ c))

lemma valid2DPeriodic_swap {RH RV : P1 → P1 → Prop} {L : ℕ} (h : Valid2DPeriodic RH RV L) :
    Valid2DPeriodic RV RH L := by
  rcases h with ⟨z, hH, hV⟩
  exact ⟨fun r c => z c r, fun r c => hV c r, fun r c => hH c r⟩

lemma valid2DPeriodic_to_open {RH RV : P1 → P1 → Prop} {L : ℕ} (h : Valid2DPeriodic RH RV L) :
    Valid2DOpen RH RV L := by
  rcases h with ⟨z, hH, hV⟩
  refine ⟨z, ?_, ?_⟩
  · intro r c hc
    have := hH r c
    have hmod : (c.val + 1) % L = c.val + 1 := Nat.mod_eq_of_lt hc
    simpa [hmod] using this
  · intro r c hr
    have := hV r c
    have hmod : (r.val + 1) % L = r.val + 1 := Nat.mod_eq_of_lt hr
    simpa [hmod] using this

/-- If a Möbius bijection swaps two distinct points `a ≠ b`, then its square is the identity! -/
lemma mobius_sq_eq_refl_of_swap {M : Mat2} (hM : M.det ≠ 0) {a b : P1} (hab : a ≠ b)
    (h1 : mobiusEquiv M hM a = b) (h2 : mobiusEquiv M hM b = a) :
    ∀ p : P1, mobiusEquiv M hM (mobiusEquiv M hM p) = p := by
  induction a using Quotient.inductionOn with | h u =>
  induction b using Quotient.inductionOn with | h v =>
  have hMu : ∃ α : ℂ, α ≠ 0 ∧ M *ᵥ u.1 = α • v.1 := by
    change Quotient.mk p1Setoid ⟨M *ᵥ u.1, _⟩ = Quotient.mk p1Setoid v at h1
    rw [mkP1_eq_iff, collinear_iff_exists_smul] at h1
    exact h1
  have hMv : ∃ β : ℂ, β ≠ 0 ∧ M *ᵥ v.1 = β • u.1 := by
    change Quotient.mk p1Setoid ⟨M *ᵥ v.1, _⟩ = Quotient.mk p1Setoid u at h2
    rw [mkP1_eq_iff, collinear_iff_exists_smul] at h2
    exact h2
  rcases hMu with ⟨α, hα, hMu⟩
  rcases hMv with ⟨β, hβ, hMv⟩
  have hd : u.1 0 * v.1 1 - u.1 1 * v.1 0 ≠ 0 := by
    intro h0; apply hab; rw [mkP1_eq_iff]; exact sub_eq_zero.mp h0
  set D := u.1 0 * v.1 1 - u.1 1 * v.1 0
  have hD : D ≠ 0 := hd
  intro p
  induction p using Quotient.inductionOn with | h w =>
  have hw : w.1 = ((w.1 0 * v.1 1 - w.1 1 * v.1 0) / D) • u.1 +
                  ((u.1 0 * w.1 1 - u.1 1 * w.1 0) / D) • v.1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hD
      rw [add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD, mul_right_comm _ _ D, div_mul_cancel₀ _ hD]
      simp only [D]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hD
      rw [add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD, mul_right_comm _ _ D, div_mul_cancel₀ _ hD]
      simp only [D]; ring
  have hM2w : M *ᵥ (M *ᵥ w.1) = (α * β) • w.1 := by
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMu, hMv,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hMv, hMu]
    ext i
    have hi := congr_fun hw i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination (α * β) * hi.symm
  change Quotient.mk p1Setoid ⟨M *ᵥ (M *ᵥ w.1), _⟩ = Quotient.mk p1Setoid w
  rw [mkP1_eq_iff, collinear_iff_exists_smul]
  exact ⟨α * β, mul_ne_zero hα hβ, hM2w⟩

/-- Subcase `(Mobius, Mobius)` on a `3 × 3` torus: ALWAYS has a common fixed point! -/
lemma cutoff_2D_per_mobius_mobius {RH RV : P1 → P1 → Prop}
    {MH MV : Mat2} (hMH : MH.det ≠ 0) (hMV : MV.det ≠ 0)
    (hRH : ∀ p q, RH p q ↔ q = mobiusEquiv MH hMH p)
    (hRV : ∀ p q, RV p q ↔ q = mobiusEquiv MV hMV p)
    (h3 : Valid2DPeriodic RH RV 3) :
    ∃ a : P1, RH a a ∧ RV a a := by
  set fH := mobiusEquiv MH hMH
  set fV := mobiusEquiv MV hMV
  rcases h3 with ⟨z, hzH, hzV⟩
  have hfH3 : ∀ r : Fin 3, fH (fH (fH (z r 0))) = z r 0 := by
    intro r
    have e1 : z r 1 = fH (z r 0) := (hRH _ _).mp (hzH r 0)
    have e2 : z r 2 = fH (z r 1) := (hRH _ _).mp (hzH r 1)
    have e3 : z r 0 = fH (z r 2) := (hRH _ _).mp (hzH r 2)
    rw [← e1, ← e2, ← e3]
  have hfV3 : ∀ c : Fin 3, fV (fV (fV (z 0 c))) = z 0 c := by
    intro c
    have e1 : z 1 c = fV (z 0 c) := (hRV _ _).mp (hzV 0 c)
    have e2 : z 2 c = fV (z 1 c) := (hRV _ _).mp (hzV 1 c)
    have e3 : z 0 c = fV (z 2 c) := (hRV _ _).mp (hzV 2 c)
    rw [← e1, ← e2, ← e3]
  by_cases hcomm : ∀ p : P1, fH (fV p) = fV (fH p)
  · by_cases hHid : fH = Equiv.refl P1
    · rcases exists_fixed_point_mobius hMV with ⟨a, ha⟩
      refine ⟨a, (hRH _ _).mpr ?_, (hRV _ _).mpr ha.symm⟩
      rw [hHid]; rfl
    · rcases exists_fixed_point_mobius hMH with ⟨a, ha⟩
      by_cases hVa : fV a = a
      · exact ⟨a, (hRH _ _).mpr ha.symm, (hRV _ _).mpr hVa.symm⟩
      · -- `fV a ≠ a` is ALSO a fixed point of `fH`!
        have hH_Va : fH (fV a) = fV a := by rw [hcomm, ha]
        rcases mobius_at_most_two_fixed hMH hHid with ⟨g₁, g₂, hg⟩
        have hH_VVa : fH (fV (fV a)) = fV (fV a) := by rw [hcomm, hH_Va]
        have hVVa_in : fV (fV a) = a ∨ fV (fV a) = fV a := by
          have ha_g := hg a ha; have hva_g := hg (fV a) hH_Va; have hvva_g := hg (fV (fV a)) hH_VVa
          rcases ha_g with rfl | rfl <;> rcases hva_g with e | e
          · exact absurd e hVa
          · rcases hvva_g with h | h <;> [exact Or.inl h; exact Or.inr (h.trans e.symm)]
          · rcases hvva_g with h | h <;> [exact Or.inr (h.trans e.symm); exact Or.inl h]
          · exact absurd e hVa
        have hVVa : fV (fV a) = a := hVVa_in.resolve_right (fun h => hVa (fV.injective h))
        -- So `fV` swaps `a` and `fV a`, hence `fV^2 = id`!
        have hfV2 : ∀ p, fV (fV p) = p := mobius_sq_eq_refl_of_swap hMV (Ne.symm hVa) rfl hVVa
        -- Therefore `p := z 0 0` is fixed by `fV` (since `fV^3 p = p` and `fV^2 = id`)!
        set p := z 0 0
        have hVp : fV p = p := by
          have := hfV3 0
          rwa [hfV2 (fV p)] at this
        by_cases hHp : fH p = p
        · exact ⟨p, (hRH _ _).mpr hHp.symm, (hRV _ _).mpr hVp.symm⟩
        · -- Then `fH` swaps `p` and `fH p` inside `Fix(fV)`, forcing `fH^2 = id` and `fH p = p`!
          have hVid : fV ≠ Equiv.refl P1 := fun h => hVa (by rw [h]; rfl)
          have hV_Hp : fV (fH p) = fH p := by rw [← hcomm, hVp]
          have hV_HHp : fV (fH (fH p)) = fH (fH p) := by rw [← hcomm, hV_Hp]
          rcases mobius_at_most_two_fixed hMV hVid with ⟨k₁, k₂, hk⟩
          have hHHp_in : fH (fH p) = p ∨ fH (fH p) = fH p := by
            have hp_k := hk p hVp; have hhp_k := hk (fH p) hV_Hp; have hhhp_k := hk (fH (fH p)) hV_HHp
            rcases hp_k with rfl | rfl <;> rcases hhp_k with e | e
            · exact absurd e hHp
            · rcases hhhp_k with h | h <;> [exact Or.inl h; exact Or.inr (h.trans e.symm)]
            · rcases hhhp_k with h | h <;> [exact Or.inr (h.trans e.symm); exact Or.inl h]
            · exact absurd e hHp
          have hHHp : fH (fH p) = p := hHHp_in.resolve_right (fun h => hHp (fH.injective h))
          have hfH2 : ∀ q, fH (fH q) = q := mobius_sq_eq_refl_of_swap hMH (Ne.symm hHp) rfl hHHp
          have hHp' : fH p = p := by
            have := hfH3 0
            rwa [hfH2 (fH p)] at this
          exact absurd hHp' hHp
  · -- Non-commuting Möbius maps: all 9 torus vertices satisfy `fH (fV p) = fV (fH p)`, so lie in `{f₁, f₂}`!
    push_neg at hcomm
    rcases mobius_commutator_at_most_two hMH hMV hcomm with ⟨f₁, f₂, hfix⟩
    have hplaq : ∀ r c : Fin 3, fH (fV (z r c)) = fV (fH (z r c)) := by
      intro r c
      let c' : Fin 3 := ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      let r' : Fin 3 := ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      have e1 : z r c' = fH (z r c) := (hRH _ _).mp (hzH r c)
      have e2 : z r' c = fV (z r c) := (hRV _ _).mp (hzV r c)
      have e3 : z r' c' = fH (z r' c) := (hRH _ _).mp (hzH r' c)
      have e4 : z r' c' = fV (z r c') := (hRV _ _).mp (hzV r c')
      rw [← e2, ← e3, e4, e1]
    have hmem : ∀ r c : Fin 3, z r c = f₁ ∨ z r c = f₂ := fun r c => hfix (z r c) (hplaq r c)
    -- A 3-cycle of a bijection inside `{f₁, f₂}` must be constant!
    have h3cyc_const : ∀ (g : P1 ≃ P1) (x₀ x₁ x₂ : P1),
        x₁ = g x₀ → x₂ = g x₁ → x₀ = g x₂ →
        (x₀ = f₁ ∨ x₀ = f₂) → (x₁ = f₁ ∨ x₁ = f₂) → (x₂ = f₁ ∨ x₂ = f₂) →
        g x₀ = x₀ := by
      intro g x₀ x₁ x₂ e1 e2 e3 h0 h1 h2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact e1.symm.trans (h1.trans h0.symm)
      · exact e1.symm.trans (h1.trans h0.symm)
      · have h02 : x₀ = x₂ := h0.trans h2.symm
        calc g x₀ = g x₂ := by rw [h02]
          _ = x₀ := e3.symm
      · have h12 : x₁ = x₂ := h1.trans h2.symm
        have h01 : x₀ = x₁ := g.injective (by rw [← e1, ← e2, h12])
        exact e1.symm.trans h01.symm
      · have h12 : x₁ = x₂ := h1.trans h2.symm
        have h01 : x₀ = x₁ := g.injective (by rw [← e1, ← e2, h12])
        exact e1.symm.trans h01.symm
      · have h02 : x₀ = x₂ := h0.trans h2.symm
        calc g x₀ = g x₂ := by rw [h02]
          _ = x₀ := e3.symm
      · exact e1.symm.trans (h1.trans h0.symm)
      · exact e1.symm.trans (h1.trans h0.symm)
    have hH0 : fH (z 0 0) = z 0 0 := h3cyc_const fH (z 0 0) (z 0 1) (z 0 2)
      ((hRH _ _).mp (hzH 0 0)) ((hRH _ _).mp (hzH 0 1)) ((hRH _ _).mp (hzH 0 2))
      (hmem 0 0) (hmem 0 1) (hmem 0 2)
    have hV0 : fV (z 0 0) = z 0 0 := h3cyc_const fV (z 0 0) (z 1 0) (z 2 0)
      ((hRV _ _).mp (hzV 0 0)) ((hRV _ _).mp (hzV 1 0)) ((hRV _ _).mp (hzV 2 0))
      (hmem 0 0) (hmem 1 0) (hmem 2 0)
    exact ⟨z 0 0, (hRH _ _).mpr hH0.symm, (hRV _ _).mpr hV0.symm⟩

/-- Subcase `(Cross, Cross)` on a `3 × 3` torus: ALWAYS has a common fixed point! -/
lemma cutoff_2D_per_cross_cross {RH RV : P1 → P1 → Prop} {aH bH aV bV : P1}
    (hRH : ∀ p q, RH p q ↔ p = aH ∨ q = bH)
    (hRV : ∀ p q, RV p q ↔ p = aV ∨ q = bV)
    (h3 : Valid2DPeriodic RH RV 3) :
    ∃ a : P1, RH a a ∧ RV a a := by
  by_cases hshare : (aH = aV ∨ aH = bV) ∨ (bH = aV ∨ bH = bV)
  · rcases hshare with (rfl | rfl) | (rfl | rfl)
    · exact ⟨aH, (hRH _ _).mpr (Or.inl rfl), (hRV _ _).mpr (Or.inl rfl)⟩
    · exact ⟨aH, (hRH _ _).mpr (Or.inl rfl), (hRV _ _).mpr (Or.inr rfl)⟩
    · exact ⟨bH, (hRH _ _).mpr (Or.inr rfl), (hRV _ _).mpr (Or.inl rfl)⟩
    · exact ⟨bH, (hRH _ _).mpr (Or.inr rfl), (hRV _ _).mpr (Or.inr rfl)⟩
  · exfalso
    push_neg at hshare
    rcases hshare with ⟨⟨haHaV, haHbV⟩, ⟨hbHaV, hbHbV⟩⟩
    rcases h3 with ⟨z, hzH, hzV⟩
    -- Define indicator `isH r c ↔ z r c = aH ∨ z r c = bH`.
    let isH (r c : Fin 3) : Prop := z r c = aH ∨ z r c = bH
    -- In every row, no two distinct columns can BOTH fail `isH` (since Fin 3 is a 3-cycle!).
    have hrow_bad : ∀ r : Fin 3, ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ¬ isH r c₁ → ¬ isH r c₂ → False := by
      intro r c₁ c₂ hne h1 h2
      have hnot : ∀ c : Fin 3, ¬ isH r c → z r c ≠ aH ∧ z r c ≠ bH :=
        fun c hc => ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
      have e01 := (hRH _ _).mp (hzH r 0)
      have e12 := (hRH _ _).mp (hzH r 1)
      have e20 := (hRH _ _).mp (hzH r 2)
      fin_cases c₁ <;> fin_cases c₂
      all_goals first
        | exact hne rfl
        | (rcases e01 with h | h; exact (hnot 0 h1).1 h; exact (hnot 1 h2).2 h)
        | (rcases e01 with h | h; exact (hnot 0 h2).1 h; exact (hnot 1 h1).2 h)
        | (rcases e12 with h | h; exact (hnot 1 h1).1 h; exact (hnot 2 h2).2 h)
        | (rcases e12 with h | h; exact (hnot 1 h2).1 h; exact (hnot 2 h1).2 h)
        | (rcases e20 with h | h; exact (hnot 2 h1).1 h; exact (hnot 0 h2).2 h)
        | (rcases e20 with h | h; exact (hnot 2 h2).1 h; exact (hnot 0 h1).2 h)
    -- In every column, no two distinct rows can BOTH satisfy `isH` (else both fail `{aV, bV}`)!
    have hcol_bad : ∀ c : Fin 3, ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → isH r₁ c → isH r₂ c → False := by
      intro c r₁ r₂ hne h1 h2
      have hnotV : ∀ r : Fin 3, isH r c → z r c ≠ aV ∧ z r c ≠ bV := by
        intro r hr; rcases hr with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩
      have e01 := (hRV _ _).mp (hzV 0 c)
      have e12 := (hRV _ _).mp (hzV 1 c)
      have e20 := (hRV _ _).mp (hzV 2 c)
      fin_cases r₁ <;> fin_cases r₂
      all_goals first
        | exact hne rfl
        | (rcases e01 with h | h; exact (hnotV 0 h1).1 h; exact (hnotV 1 h2).2 h)
        | (rcases e01 with h | h; exact (hnotV 0 h2).1 h; exact (hnotV 1 h1).2 h)
        | (rcases e12 with h | h; exact (hnotV 1 h1).1 h; exact (hnotV 2 h2).2 h)
        | (rcases e12 with h | h; exact (hnotV 1 h2).1 h; exact (hnotV 2 h1).2 h)
        | (rcases e20 with h | h; exact (hnotV 2 h1).1 h; exact (hnotV 0 h2).2 h)
        | (rcases e20 with h | h; exact (hnotV 2 h2).1 h; exact (hnotV 0 h1).2 h)
    -- Pigeonhole on the 3 × 3 Boolean matrix `isH`: each row has ≥ 2 trues, each col has ≤ 1 true!
    have hrow2 : ∀ r : Fin 3, (isH r 0 ∧ isH r 1) ∨ (isH r 0 ∧ isH r 2) ∨ (isH r 1 ∧ isH r 2) := by
      intro r
      by_cases h0 : isH r 0
      · by_cases h1 : isH r 1
        · exact Or.inl ⟨h0, h1⟩
        · by_cases h2 : isH r 2
          · exact Or.inr (Or.inl ⟨h0, h2⟩)
          · exact False.elim (hrow_bad r 1 2 (by decide) h1 h2)
      · by_cases h1 : isH r 1
        · by_cases h2 : isH r 2
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · exact False.elim (hrow_bad r 0 2 (by decide) h0 h2)
        · exact False.elim (hrow_bad r 0 1 (by decide) h0 h1)
    rcases hrow2 0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
    rcases hrow2 1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
    rcases hrow2 2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩
    all_goals first
      | exact hcol_bad 0 0 1 (by decide) a0 a1
      | exact hcol_bad 0 0 2 (by decide) a0 a2
      | exact hcol_bad 0 1 2 (by decide) a1 a2
      | exact hcol_bad 1 0 1 (by decide) a0 a1
      | exact hcol_bad 1 0 1 (by decide) a0 b1
      | exact hcol_bad 1 0 1 (by decide) b0 a1
      | exact hcol_bad 1 0 1 (by decide) b0 b1
      | exact hcol_bad 1 0 2 (by decide) a0 a2
      | exact hcol_bad 1 0 2 (by decide) a0 b2
      | exact hcol_bad 1 0 2 (by decide) b0 a2
      | exact hcol_bad 1 0 2 (by decide) b0 b2
      | exact hcol_bad 1 1 2 (by decide) a1 a2
      | exact hcol_bad 1 1 2 (by decide) a1 b2
      | exact hcol_bad 1 1 2 (by decide) b1 a2
      | exact hcol_bad 1 1 2 (by decide) b1 b2
      | exact hcol_bad 2 0 1 (by decide) b0 b1
      | exact hcol_bad 2 0 2 (by decide) b0 b2
      | exact hcol_bad 2 1 2 (by decide) b1 b2

/-- Subcase `(Cross, Mobius)` on a `3 × 3` torus: ALWAYS has a common fixed point! -/
lemma cutoff_2D_per_cross_mobius {RH RV : P1 → P1 → Prop} {a b : P1}
    {MV : Mat2} (hMV : MV.det ≠ 0)
    (hRH : ∀ p q, RH p q ↔ p = a ∨ q = b)
    (hRV : ∀ p q, RV p q ↔ q = mobiusEquiv MV hMV p)
    (h3 : Valid2DPeriodic RH RV 3) :
    ∃ x : P1, RH x x ∧ RV x x := by
  set f := mobiusEquiv MV hMV
  rcases cross_bij_3x3_dichotomy hRH hRV (valid2DPeriodic_to_open h3) with hfa | hfb | ⟨hab, hffa⟩ | ⟨hfab, hfba⟩
  · exact ⟨a, (hRH _ _).mpr (Or.inl rfl), (hRV _ _).mpr hfa.symm⟩
  · exact ⟨b, (hRH _ _).mpr (Or.inr rfl), (hRV _ _).mpr hfb.symm⟩
  · -- `a = b` and `f (f a) = a`. Every vertex on the 3×3 torus satisfies `f^3 (z r c) = z r c`!
    rcases h3 with ⟨z, hzH, hzV⟩
    have hf3 : ∀ c : Fin 3, f (f (f (z 0 c))) = z 0 c := by
      intro c
      have e1 : z 1 c = f (z 0 c) := (hRV _ _).mp (hzV 0 c)
      have e2 : z 2 c = f (z 1 c) := (hRV _ _).mp (hzV 1 c)
      have e3 : z 0 c = f (z 2 c) := (hRV _ _).mp (hzV 2 c)
      rw [← e1, ← e2, ← e3]
    have hH00 : RH (z 0 0) (z 0 1) := hzH 0 0
    have h01 := (hRH _ _).mp hH00
    have hfa : f a = a := by
      rcases h01 with h | h
      · have := hf3 0; rw [h, hffa] at this; exact this
      · have := hf3 1; rw [h, ← hab, hffa] at this; exact this
    exact ⟨a, (hRH _ _).mpr (Or.inl rfl), (hRV _ _).mpr hfa.symm⟩
  · -- `f a = b ∧ f b = a`!
    rcases h3 with ⟨z, hzH, hzV⟩
    have hf3 : ∀ c : Fin 3, f (f (f (z 0 c))) = z 0 c := by
      intro c
      have e1 : z 1 c = f (z 0 c) := (hRV _ _).mp (hzV 0 c)
      have e2 : z 2 c = f (z 1 c) := (hRV _ _).mp (hzV 1 c)
      have e3 : z 0 c = f (z 2 c) := (hRV _ _).mp (hzV 2 c)
      rw [← e1, ← e2, ← e3]
    have hH00 : RH (z 0 0) (z 0 1) := hzH 0 0
    have h01 := (hRH _ _).mp hH00
    rcases h01 with h | h
    · have hfa : f a = a := by have := hf3 0; rw [h, hfab, hfba] at this; exact this
      exact ⟨a, (hRH _ _).mpr (Or.inl rfl), (hRV _ _).mpr hfa.symm⟩
    · have hfb : f b = b := by have := hf3 1; rw [h, hfba, hfab] at this; exact this
      exact ⟨b, (hRH _ _).mpr (Or.inr rfl), (hRV _ _).mpr hfb.symm⟩

/-- Subcase `(PartialBij2, anything)` on a `3 × 3` torus: ALWAYS has a common fixed point! -/
lemma cutoff_2D_per_partialBij2_any {RH RV : P1 → P1 → Prop} {a₁ a₂ : P1}
    (hdom : ∀ p q, RH p q → p = a₁ ∨ p = a₂)
    (hfun : ∀ p q₁ q₂, RH p q₁ → RH p q₂ → q₁ = q₂)
    (hinj : ∀ p₁ p₂ q, RH p₁ q → RH p₂ q → p₁ = p₂)
    (h3 : Valid2DPeriodic RH RV 3) :
    ∃ x : P1, RH x x ∧ RV x x := by
  rcases h3 with ⟨z, hzH, hzV⟩
  -- Every row r is a 3-cycle of a partial bijection on `{a₁, a₂}`, hence `RH (z r 0) (z r 0)`!
  have hrow_fix : ∀ r : Fin 3, RH (z r 0) (z r 0) := by
    intro r
    have e01 : RH (z r 0) (z r 1) := hzH r 0
    have e12 : RH (z r 1) (z r 2) := hzH r 1
    have e20 : RH (z r 2) (z r 0) := hzH r 2
    have d0 := hdom _ _ e01; have d1 := hdom _ _ e12; have d2 := hdom _ _ e20
    have h01_eq : z r 0 = z r 1 := by
      rcases d0 with h0 | h0 <;> rcases d1 with h1 | h1 <;> rcases d2 with h2 | h2
      · exact h0.trans h1.symm
      · exact h0.trans h1.symm
      · have h02 : z r 0 = z r 2 := h0.trans h2.symm
        exact hfun (z r 0) (z r 0) (z r 1) (by simpa [← h02] using e20) e01
      · have h12 : z r 1 = z r 2 := h1.trans h2.symm
        exact hinj _ _ _ e01 (by simpa [← h12] using e12)
      · have h12 : z r 1 = z r 2 := h1.trans h2.symm
        exact hinj _ _ _ e01 (by simpa [← h12] using e12)
      · have h02 : z r 0 = z r 2 := h0.trans h2.symm
        exact hfun (z r 0) (z r 0) (z r 1) (by simpa [← h02] using e20) e01
      · exact h0.trans h1.symm
      · exact h0.trans h1.symm
    rwa [← h01_eq] at e01
  have d0 := hdom _ _ (hzH 0 0)
  have d1 := hdom _ _ (hzH 1 0)
  have d2 := hdom _ _ (hzH 2 0)
  have V0 : RV (z 0 0) (z 1 0) := hzV 0 0
  have V1 : RV (z 1 0) (z 2 0) := hzV 1 0
  have V2 : RV (z 2 0) (z 0 0) := hzV 2 0
  rcases d0 with r0 | r0 <;> rcases d1 with r1 | r1 <;> rcases d2 with r2 | r2
  · exact ⟨z 0 0, hrow_fix 0, by simpa [r0, r1] using V0⟩
  · exact ⟨z 0 0, hrow_fix 0, by simpa [r0, r1] using V0⟩
  · exact ⟨z 2 0, hrow_fix 2, by simpa [r2, r0] using V2⟩
  · exact ⟨z 1 0, hrow_fix 1, by simpa [r1, r2] using V1⟩
  · exact ⟨z 1 0, hrow_fix 1, by simpa [r1, r2] using V1⟩
  · exact ⟨z 2 0, hrow_fix 2, by simpa [r2, r0] using V2⟩
  · exact ⟨z 0 0, hrow_fix 0, by simpa [r0, r1] using V0⟩
  · exact ⟨z 0 0, hrow_fix 0, by simpa [r0, r1] using V0⟩

/-- **Complete 2D Periodic Torus Product Cutoff (`L = 3`)**: ALWAYS forces a constant fixed point! -/
theorem prod_2D_periodic_cutoff {RH RV : P1 → P1 → Prop}
    (hSH : RelShape RH) (hSV : RelShape RV)
    (h3 : Valid2DPeriodic RH RV 3) :
    ∃ a : P1, RH a a ∧ RV a a := by
  have h2 : Valid2DOpen RH RV 2 := valid2DOpen_mono (by decide) (valid2DPeriodic_to_open h3)
  cases hSH with
  | leftLine a hRH =>
    rcases h2 with ⟨z, hzH, hzV⟩
    have h00 : z 0 0 = a := (hRH _ _).mp (hzH 0 0 (by decide))
    have h10 : z 1 0 = a := (hRH _ _).mp (hzH 1 0 (by decide))
    exact ⟨a, (hRH _ _).mpr rfl, by simpa [h00, h10] using hzV 0 0 (by decide)⟩
  | rightLine b hRH =>
    rcases h2 with ⟨z, hzH, hzV⟩
    have h01 : z 0 1 = b := (hRH _ _).mp (hzH 0 0 (by decide))
    have h11 : z 1 1 = b := (hRH _ _).mp (hzH 1 0 (by decide))
    exact ⟨b, (hRH _ _).mpr rfl, by simpa [h01, h11] using hzV 0 1 (by decide)⟩
  | partialBij2 a₁ a₂ hdom hfun hinj =>
    exact cutoff_2D_per_partialBij2_any hdom hfun hinj h3
  | mobius MH hMH hRH =>
    cases hSV with
    | mobius MV hMV hRV => exact cutoff_2D_per_mobius_mobius hMH hMV hRH hRV h3
    | cross a b hRV =>
      rcases cutoff_2D_per_cross_mobius hMH hRV hRH (valid2DPeriodic_swap h3) with ⟨x, hV, hH⟩
      exact ⟨x, hH, hV⟩
    | leftLine a hRV =>
      rcases valid2DPeriodic_swap h3 with ⟨z, hzV, hzH⟩
      have h00 : z 0 0 = a := (hRV _ _).mp (hzV 0 0)
      have h10 : z 1 0 = a := (hRV _ _).mp (hzV 1 0)
      exact ⟨a, by simpa [h00, h10] using hzH 0 0, (hRV _ _).mpr rfl⟩
    | rightLine b hRV =>
      rcases valid2DPeriodic_swap h3 with ⟨z, hzV, hzH⟩
      have h01 : z 0 1 = b := (hRV _ _).mp (hzV 0 0)
      have h11 : z 1 1 = b := (hRV _ _).mp (hzV 1 0)
      exact ⟨b, by simpa [h01, h11] using hzH 0 1, (hRV _ _).mpr rfl⟩
    | partialBij2 a₁ a₂ hdom hfun hinj =>
      rcases cutoff_2D_per_partialBij2_any hdom hfun hinj (valid2DPeriodic_swap h3) with ⟨x, hV, hH⟩
      exact ⟨x, hH, hV⟩
  | cross aH bH hRH =>
    cases hSV with
    | mobius MV hMV hRV => exact cutoff_2D_per_cross_mobius hMV hRH hRV h3
    | cross aV bV hRV => exact cutoff_2D_per_cross_cross hRH hRV h3
    | leftLine a hRV =>
      rcases valid2DPeriodic_swap h3 with ⟨z, hzV, hzH⟩
      have h00 : z 0 0 = a := (hRV _ _).mp (hzV 0 0)
      have h10 : z 1 0 = a := (hRV _ _).mp (hzV 1 0)
      exact ⟨a, by simpa [h00, h10] using hzH 0 0, (hRV _ _).mpr rfl⟩
    | rightLine b hRV =>
      rcases valid2DPeriodic_swap h3 with ⟨z, hzV, hzH⟩
      have h01 : z 0 1 = b := (hRV _ _).mp (hzV 0 0)
      have h11 : z 1 1 = b := (hRV _ _).mp (hzV 1 0)
      exact ⟨b, by simpa [h01, h11] using hzH 0 1, (hRV _ _).mpr rfl⟩
    | partialBij2 a₁ a₂ hdom hfun hinj =>
      rcases cutoff_2D_per_partialBij2_any hdom hfun hinj (valid2DPeriodic_swap h3) with ⟨x, hV, hH⟩
      exact ⟨x, hH, hV⟩

end PU2
