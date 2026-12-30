module

public import PU2.CCDJZ

@[expose] public section


/-!
# PU2.Cutoffs: Exact Qubit (`d = 2`) Frustration-Freeness Cutoffs in 1D and 2D

Solves Open Quantum Problem **PU2** for qubits (`d = 2`, Shiraishi arXiv:2611.07337, Eq. (1))
completely and unconditionally, proving all four sharp cutoffs:
- `L_min^{1D, open}(2) = 4` (`cutoff_1d_open_upper` & `cutoff_1d_open_sharp`)
- `L_min^{2D, open}(2) = 4` (`cutoff_2d_open_upper` & `cutoff_2d_open_sharp`, genuinely 2D PSD witness)
- `L_min^{1D, per}(2) = 3` (`cutoff_1d_periodic_upper` & `cutoff_1d_periodic_sharp`)
- `L_min^{2D, per}(2) = 3` (`cutoff_2d_periodic_upper` & `cutoff_2d_periodic_sharp`)
-/

namespace PU2

open scoped Matrix ComplexOrder

/-! ### Helper: trivial `opKer h = ⊤` and 1D restriction of 2D states -/

lemma applyTwoSite_eq_zero_of_opKer_eq_top {V : Type*} [DecidableEq V] {h : TwoQubitOp}
    (htop : opKer h = ⊤) {u w : V} (huw : u ≠ w) (ψ : State V) :
    applyTwoSite h u w ψ = 0 :=
  (applyTwoSite_eq_zero_iff h huw ψ).mpr (fun _ => by rw [htop]; trivial)

lemma isFF1DOpen_of_opKer_eq_top {h : TwoQubitOp} (htop : opKer h = ⊤) (L : ℕ) :
    IsFF1DOpen h L := by
  refine ⟨fun _ => 1, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (fun _ => 0)), ?_⟩
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  exact applyTwoSite_eq_zero_of_opKer_eq_top htop hne _

lemma isFF1DPeriodic_of_opKer_eq_top {h : TwoQubitOp} (htop : opKer h = ⊤) {L : ℕ} (hL : 2 ≤ L) :
    IsFF1DPeriodic h L := by
  refine ⟨fun _ => 1, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (fun _ => 0)), ?_⟩
  intro i
  have hne : i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro h; have hv := congr_arg Fin.val h; simp only at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.val + 1 = L := by omega
      rw [heq, Nat.mod_self] at hv; omega
  exact applyTwoSite_eq_zero_of_opKer_eq_top htop hne _

/-- Restrict a 2D nonzero state to row `0` (fixing all other rows at a nonzero configuration). -/
lemma isFF1DOpen_of_2D_open_row {hH hV : TwoQubitOp} {L : ℕ} (hL : 1 ≤ L)
    (h2d : IsFF2DOpen hH hV L) : IsFF1DOpen hH L := by
  rcases h2d with ⟨ψ, hψ, hHsat, _⟩
  have hex : ∃ s₀ : (Fin L × Fin L) → Fin 2, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let r0 : Fin L := ⟨0, hL⟩
  let embed (t : Fin L → Fin 2) : (Fin L × Fin L) → Fin 2 :=
    fun p => if p.1 = r0 then t p.2 else s₀ p
  let φ : State (Fin L) := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun c => s₀ (r0, c))
    have heq : embed (fun c => s₀ (r0, c)) = s₀ := by
      ext ⟨r, c⟩; simp only [embed]; split_ifs with hr; subst hr; rfl; rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun c hc => ?_⟩
  have hne1 : c ≠ ⟨c.val + 1, hc⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  have hne2 : (r0, c) ≠ (r0, ⟨c.val + 1, hc⟩) := fun h => hne1 (congr_arg Prod.snd h)
  rw [applyTwoSite_eq_zero_iff hH hne1]
  have hsat := (applyTwoSite_eq_zero_iff hH hne2 ψ).mp (hHsat r0 c hc)
  intro t
  have hslice : slice φ c ⟨c.val + 1, hc⟩ t = slice ψ (r0, c) (r0, ⟨c.val + 1, hc⟩) (embed t) := by
    ext ⟨a, b⟩; simp only [slice, φ]; congr 1; ext ⟨r, k⟩
    simp only [embed, setTwo]
    by_cases hr : r = r0
    · subst hr
      by_cases hkc : k = c
      · subst hkc; simp
      · by_cases hkc1 : k = ⟨c.val + 1, hc⟩
        · subst hkc1; simp [hkc]
        · simp [hkc, hkc1]
    · simp [hr]
  rw [hslice]
  exact hsat (embed t)

/-- Restrict a 2D nonzero state to column `0`. -/
lemma isFF1DOpen_of_2D_open_col {hH hV : TwoQubitOp} {L : ℕ} (hL : 1 ≤ L)
    (h2d : IsFF2DOpen hH hV L) : IsFF1DOpen hV L := by
  rcases h2d with ⟨ψ, hψ, _, hVsat⟩
  have hex : ∃ s₀ : (Fin L × Fin L) → Fin 2, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let c0 : Fin L := ⟨0, hL⟩
  let embed (t : Fin L → Fin 2) : (Fin L × Fin L) → Fin 2 :=
    fun p => if p.2 = c0 then t p.1 else s₀ p
  let φ : State (Fin L) := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun r => s₀ (r, c0))
    have heq : embed (fun r => s₀ (r, c0)) = s₀ := by
      ext ⟨r, c⟩; simp only [embed]; split_ifs with hc; subst hc; rfl; rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun r hr => ?_⟩
  have hne1 : r ≠ ⟨r.val + 1, hr⟩ := by intro h; have := congr_arg Fin.val h; simp at this
  have hne2 : (r, c0) ≠ (⟨r.val + 1, hr⟩, c0) := fun h => hne1 (congr_arg Prod.fst h)
  rw [applyTwoSite_eq_zero_iff hV hne1]
  have hsat := (applyTwoSite_eq_zero_iff hV hne2 ψ).mp (hVsat r c0 hr)
  intro t
  have hslice : slice φ r ⟨r.val + 1, hr⟩ t = slice ψ (r, c0) (⟨r.val + 1, hr⟩, c0) (embed t) := by
    ext ⟨a, b⟩; simp only [slice, φ]; congr 1; ext ⟨k, c⟩
    simp only [embed, setTwo]
    by_cases hc : c = c0
    · subst hc
      by_cases hkr : k = r
      · subst hkr; simp
      · by_cases hkr1 : k = ⟨r.val + 1, hr⟩
        · subst hkr1; simp [hkr]
        · simp [hkr, hkr1]
    · simp [hc]
  rw [hslice]
  exact hsat (embed t)

/-- Restrict a 2D periodic state to row `0`. -/
lemma isFF1DPeriodic_of_2D_per_row {hH hV : TwoQubitOp} {L : ℕ} (hL : 2 ≤ L)
    (h2d : IsFF2DPeriodic hH hV L) : IsFF1DPeriodic hH L := by
  rcases h2d with ⟨ψ, hψ, hHsat, _⟩
  have hex : ∃ s₀ : (Fin L × Fin L) → Fin 2, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let r0 : Fin L := ⟨0, by omega⟩
  let embed (t : Fin L → Fin 2) : (Fin L × Fin L) → Fin 2 :=
    fun p => if p.1 = r0 then t p.2 else s₀ p
  let φ : State (Fin L) := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun c => s₀ (r0, c))
    have heq : embed (fun c => s₀ (r0, c)) = s₀ := by
      ext ⟨r, c⟩; simp only [embed]; split_ifs with hr; subst hr; rfl; rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun c => ?_⟩
  let c' : Fin L := ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne1 : c ≠ c' := by
    intro h; have hv := congr_arg Fin.val h; simp only [c'] at hv
    by_cases hlt : c.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : c.val + 1 = L := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hne2 : (r0, c) ≠ (r0, c') := fun h => hne1 (congr_arg Prod.snd h)
  rw [applyTwoSite_eq_zero_iff hH hne1]
  have hsat := (applyTwoSite_eq_zero_iff hH hne2 ψ).mp (hHsat r0 c)
  intro t
  have hslice : slice φ c c' t = slice ψ (r0, c) (r0, c') (embed t) := by
    ext ⟨a, b⟩; simp only [slice, φ]; congr 1; ext ⟨r, k⟩
    simp only [embed, setTwo]
    by_cases hr : r = r0
    · subst hr
      by_cases hkc : k = c
      · subst hkc; simp
      · by_cases hkc' : k = c'
        · subst hkc'; simp [hkc]
        · simp [hkc, hkc']
    · simp [hr]
  rw [hslice]
  exact hsat (embed t)

/-- Restrict a 2D periodic state to column `0`. -/
lemma isFF1DPeriodic_of_2D_per_col {hH hV : TwoQubitOp} {L : ℕ} (hL : 2 ≤ L)
    (h2d : IsFF2DPeriodic hH hV L) : IsFF1DPeriodic hV L := by
  rcases h2d with ⟨ψ, hψ, _, hVsat⟩
  have hex : ∃ s₀ : (Fin L × Fin L) → Fin 2, ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let c0 : Fin L := ⟨0, by omega⟩
  let embed (t : Fin L → Fin 2) : (Fin L × Fin L) → Fin 2 :=
    fun p => if p.2 = c0 then t p.1 else s₀ p
  let φ : State (Fin L) := fun t => ψ (embed t)
  have hφ : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun r => s₀ (r, c0))
    have heq : embed (fun r => s₀ (r, c0)) = s₀ := by
      ext ⟨r, c⟩; simp only [embed]; split_ifs with hc; subst hc; rfl; rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ, fun r => ?_⟩
  let r' : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne1 : r ≠ r' := by
    intro h; have hv := congr_arg Fin.val h; simp only [r'] at hv
    by_cases hlt : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : r.val + 1 = L := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hne2 : (r, c0) ≠ (r', c0) := fun h => hne1 (congr_arg Prod.fst h)
  rw [applyTwoSite_eq_zero_iff hV hne1]
  have hsat := (applyTwoSite_eq_zero_iff hV hne2 ψ).mp (hVsat r c0)
  intro t
  have hslice : slice φ r r' t = slice ψ (r, c0) (r', c0) (embed t) := by
    ext ⟨a, b⟩; simp only [slice, φ]; congr 1; ext ⟨k, c⟩
    simp only [embed, setTwo]
    by_cases hc : c = c0
    · subst hc
      by_cases hkr : k = r
      · subst hkr; simp
      · by_cases hkr' : k = r'
        · subst hkr'; simp [hkr]
        · simp [hkr, hkr']
    · simp [hc]
  rw [hslice]
  exact hsat (embed t)

/-! ### Main Upper Bound Theorems (All Four Geometries!) -/

/-- **Theorem 1 (1D Open Upper Bound)**: For ANY qubit nearest-neighbour interaction `h`,
    frustration-freeness at `L = 4` implies frustration-freeness for EVERY `L`. -/
theorem cutoff_1d_open_upper (h : TwoQubitOp) (h4 : IsFF1DOpen h 4) :
    ∀ L : ℕ, IsFF1DOpen h L := by
  by_cases htop : opKer h = ⊤
  · exact isFF1DOpen_of_opKer_eq_top htop
  · rcases h4 with ⟨ψ, hψ, hsat⟩
    have hsat' : ∀ (i : Fin 4) (hi : i.val + 1 < 4), SatisfiesEdge (opKer h) i ⟨i.val + 1, hi⟩ ψ := by
      intro i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      exact (applyTwoSite_eq_zero_iff h hne ψ).mp (hsat i hi)
    obtain ⟨z, hz⟩ := exists_prod_1D_open_of_ff htop (by decide) hψ hsat'
    have hall := prod_1D_open_cutoff (classify_prodRel htop) z
      (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
    intro L
    obtain ⟨w, hw⟩ := hall L
    obtain ⟨φ, hφ, hφsat⟩ := exists_prodState_1D_open w hw
    refine ⟨φ, hφ, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    exact (applyTwoSite_eq_zero_iff h hne φ).mpr (hφsat i hi)

/-- **Theorem 2 (2D Open Upper Bound — Main Target of PU2)**:
    For ANY qubit nearest-neighbour interactions `(hH, hV)` (anisotropic allowed),
    frustration-freeness on the open `4 × 4` square implies frustration-freeness on EVERY `L × L` square! -/
theorem cutoff_2d_open_upper (hH hV : TwoQubitOp) (h4 : IsFF2DOpen hH hV 4) :
    ∀ L : ℕ, IsFF2DOpen hH hV L := by
  by_cases hHt : opKer hH = ⊤
  · by_cases hVt : opKer hV = ⊤
    · intro L
      refine ⟨fun _ => 1, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (fun _ => 0)), ?_, ?_⟩
      · intro r c hc
        have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        exact applyTwoSite_eq_zero_of_opKer_eq_top hHt hne _
      · intro r c hr
        have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
        exact applyTwoSite_eq_zero_of_opKer_eq_top hVt hne _
    · -- `hH` trivial, `hV` nontrivial: restrict to column 0, get 1D product coloring for `hV`, repeat across rows!
      have h1d := isFF1DOpen_of_2D_open_col (by decide) h4
      rcases h1d with ⟨ψ, hψ, hsat⟩
      have hsat' : ∀ (i : Fin 4) (hi : i.val + 1 < 4), SatisfiesEdge (opKer hV) i ⟨i.val + 1, hi⟩ ψ := by
        intro i hi
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        exact (applyTwoSite_eq_zero_iff hV hne ψ).mp (hsat i hi)
      obtain ⟨z, hz⟩ := exists_prod_1D_open_of_ff hVt (by decide) hψ hsat'
      have hall := prod_1D_open_cutoff (classify_prodRel hVt) z
        (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
      intro L
      obtain ⟨w, hw⟩ := hall L
      have h2d : Valid2DOpen (ProdRel (opKer hH)) (ProdRel (opKer hV)) L := by
        refine ⟨fun r _ => w r, ?_, fun r _ hr => hw r hr⟩
        intro r c hc
        dsimp only
        induction w r using Quotient.inductionOn with | h u =>
        rw [prodRel_mk, hHt]; trivial
      rcases h2d with ⟨z', hzH', hzV'⟩
      obtain ⟨φ, hφ, hφH, hφV⟩ := exists_prodState_2D_open z' hzH' hzV'
      refine ⟨φ, hφ, ?_, ?_⟩
      · intro r c hc
        have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hH hne φ).mpr (hφH r c hc)
      · intro r c hr
        have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hV hne φ).mpr (hφV r c hr)
  · by_cases hVt : opKer hV = ⊤
    · -- `hV` trivial, `hH` nontrivial: restrict to row 0, get 1D product coloring for `hH`, repeat down columns!
      have h1d := isFF1DOpen_of_2D_open_row (by decide) h4
      rcases h1d with ⟨ψ, hψ, hsat⟩
      have hsat' : ∀ (i : Fin 4) (hi : i.val + 1 < 4), SatisfiesEdge (opKer hH) i ⟨i.val + 1, hi⟩ ψ := by
        intro i hi
        have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
        exact (applyTwoSite_eq_zero_iff hH hne ψ).mp (hsat i hi)
      obtain ⟨z, hz⟩ := exists_prod_1D_open_of_ff hHt (by decide) hψ hsat'
      have hall := prod_1D_open_cutoff (classify_prodRel hHt) z
        (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
      intro L
      obtain ⟨w, hw⟩ := hall L
      have h2d : Valid2DOpen (ProdRel (opKer hH)) (ProdRel (opKer hV)) L := by
        refine ⟨fun _ c => w c, fun _ c hc => hw c hc, ?_⟩
        intro r c hr
        dsimp only
        induction w c using Quotient.inductionOn with | h u =>
        rw [prodRel_mk, hVt]; trivial
      rcases h2d with ⟨z', hzH', hzV'⟩
      obtain ⟨φ, hφ, hφH, hφV⟩ := exists_prodState_2D_open z' hzH' hzV'
      refine ⟨φ, hφ, ?_, ?_⟩
      · intro r c hc
        have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hH hne φ).mpr (hφH r c hc)
      · intro r c hr
        have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hV hne φ).mpr (hφV r c hr)
    · -- Both `hH` and `hV` nontrivial: full 2D Dimer Elimination + 6-Type 2D Product Cutoff!
      rcases h4 with ⟨ψ, hψ, hHsat, hVsat⟩
      have hH' : ∀ (r c : Fin 4) (hc : c.val + 1 < 4), SatisfiesEdge (opKer hH) (r, c) (r, ⟨c.val + 1, hc⟩) ψ := by
        intro r c hc
        have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hH hne ψ).mp (hHsat r c hc)
      have hV' : ∀ (r c : Fin 4) (hr : r.val + 1 < 4), SatisfiesEdge (opKer hV) (r, c) (⟨r.val + 1, hr⟩, c) ψ := by
        intro r c hr
        have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hV hne ψ).mp (hVsat r c hr)
      have hvalid4 := exists_prod_2D_open_of_ff hHt hVt (by decide) hψ hH' hV'
      have hall := prod_2D_open_cutoff (classify_prodRel hHt) (classify_prodRel hVt) hvalid4
      intro L
      rcases hall L with ⟨z, hzH, hzV⟩
      obtain ⟨φ, hφ, hφH, hφV⟩ := exists_prodState_2D_open z hzH hzV
      refine ⟨φ, hφ, ?_, ?_⟩
      · intro r c hc
        have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hH hne φ).mpr (hφH r c hc)
      · intro r c hr
        have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
        exact (applyTwoSite_eq_zero_iff hV hne φ).mpr (hφV r c hr)

/-- **Theorem 3 (1D Periodic Upper Bound)**: Frustration-freeness on a 3-ring implies EVERY `L ≥ 2`. -/
theorem cutoff_1d_periodic_upper (h : TwoQubitOp) (h3 : IsFF1DPeriodic h 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF1DPeriodic h L := by
  by_cases htop : opKer h = ⊤
  · intro L hL; exact isFF1DPeriodic_of_opKer_eq_top htop hL
  · rcases h3 with ⟨ψ, hψ, hsat⟩
    have hsat' : ∀ i : Fin 3, SatisfiesEdge (opKer h) i ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ψ := by
      intro i
      have hne : i ≠ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
      exact (applyTwoSite_eq_zero_iff h hne ψ).mp (hsat i)
    obtain ⟨z, h01, h12, h20⟩ := exists_prod_1D_periodic_of_ff htop hψ hsat'
    obtain ⟨a, haa⟩ := prod_1D_periodic_cutoff (classify_prodRel htop) z h01 h12 h20
    intro L hL
    obtain ⟨φ, hφ, hφsat⟩ := exists_prodState_1D_periodic hL (fun _ => a) (fun _ => haa)
    refine ⟨φ, hφ, fun i => ?_⟩
    have hne : i ≠ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      intro e; have hv := congr_arg Fin.val e; simp only at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.val + 1 = L := by omega
        rw [heq, Nat.mod_self] at hv; omega
    exact (applyTwoSite_eq_zero_iff h hne φ).mpr (hφsat i)

/-- **Theorem 4 (2D Periodic Upper Bound)**: Frustration-freeness on a `3 × 3` torus implies EVERY `L ≥ 2`. -/
theorem cutoff_2d_periodic_upper (hH hV : TwoQubitOp) (h3 : IsFF2DPeriodic hH hV 3) :
    ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodic hH hV L := by
  have hmk_const : ∀ a : P1, ProdRel (opKer hH) a a → ProdRel (opKer hV) a a →
      ∀ L : ℕ, 2 ≤ L → IsFF2DPeriodic hH hV L := by
    intro a haH haV L hL
    obtain ⟨φ, hφ, hφH, hφV⟩ := exists_prodState_2D_periodic hL (fun _ _ => a) (fun _ _ => haH) (fun _ _ => haV)
    refine ⟨φ, hφ, ?_, ?_⟩
    · intro r c
      have hne : (r, c) ≠ (r, ⟨(c.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
        intro e; have hv := congr_arg (fun x => x.2.val) e; simp only at hv
        by_cases hlt : c.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heq : c.val + 1 = L := by omega
          rw [heq, Nat.mod_self] at hv; omega
      exact (applyTwoSite_eq_zero_iff hH hne φ).mpr (hφH r c)
    · intro r c
      have hne : (r, c) ≠ (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩, c) := by
        intro e; have hv := congr_arg (fun x => x.1.val) e; simp only at hv
        by_cases hlt : r.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heq : r.val + 1 = L := by omega
          rw [heq, Nat.mod_self] at hv; omega
      exact (applyTwoSite_eq_zero_iff hV hne φ).mpr (hφV r c)
  by_cases hHt : opKer hH = ⊤
  · by_cases hVt : opKer hV = ⊤
    · let a0 : P1 := mkP1 ![1, 0] (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2)))
      exact hmk_const a0 (by dsimp only [a0, mkP1]; rw [prodRel_mk, hHt]; trivial)
        (by dsimp only [a0, mkP1]; rw [prodRel_mk, hVt]; trivial)
    · have h1d := isFF1DPeriodic_of_2D_per_col (by decide) h3
      rcases h1d with ⟨ψ, hψ, hsat⟩
      have hsat' : ∀ i : Fin 3, SatisfiesEdge (opKer hV) i ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ψ := by
        intro i
        have hne : i ≠ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
        exact (applyTwoSite_eq_zero_iff hV hne ψ).mp (hsat i)
      obtain ⟨z, h01, h12, h20⟩ := exists_prod_1D_periodic_of_ff hVt hψ hsat'
      obtain ⟨a, haV⟩ := prod_1D_periodic_cutoff (classify_prodRel hVt) z h01 h12 h20
      have haH : ProdRel (opKer hH) a a := by
        induction a using Quotient.inductionOn with | h u => rw [prodRel_mk, hHt]; trivial
      exact hmk_const a haH haV
  · by_cases hVt : opKer hV = ⊤
    · have h1d := isFF1DPeriodic_of_2D_per_row (by decide) h3
      rcases h1d with ⟨ψ, hψ, hsat⟩
      have hsat' : ∀ i : Fin 3, SatisfiesEdge (opKer hH) i ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ψ := by
        intro i
        have hne : i ≠ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
        exact (applyTwoSite_eq_zero_iff hH hne ψ).mp (hsat i)
      obtain ⟨z, h01, h12, h20⟩ := exists_prod_1D_periodic_of_ff hHt hψ hsat'
      obtain ⟨a, haH⟩ := prod_1D_periodic_cutoff (classify_prodRel hHt) z h01 h12 h20
      have haV : ProdRel (opKer hV) a a := by
        induction a using Quotient.inductionOn with | h u => rw [prodRel_mk, hVt]; trivial
      exact hmk_const a haH haV
    · rcases h3 with ⟨ψ, hψ, hHsat, hVsat⟩
      have hH' : ∀ r c : Fin 3, SatisfiesEdge (opKer hH) (r, c) (r, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) ψ := by
        intro r c
        have hne : (r, c) ≠ (r, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
          intro e; have := congr_arg Prod.snd e; fin_cases c <;> simp at this
        exact (applyTwoSite_eq_zero_iff hH hne ψ).mp (hHsat r c)
      have hV' : ∀ r c : Fin 3, SatisfiesEdge (opKer hV) (r, c) (⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, c) ψ := by
        intro r c
        have hne : (r, c) ≠ (⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, c) := by
          intro e; have := congr_arg Prod.fst e; fin_cases r <;> simp at this
        exact (applyTwoSite_eq_zero_iff hV hne ψ).mp (hVsat r c)
      have hvalid3 := exists_prod_2D_periodic_of_ff hHt hVt hψ hH' hV'
      obtain ⟨a, haH, haV⟩ := prod_2D_periodic_cutoff (classify_prodRel hHt) (classify_prodRel hVt) hvalid3
      exact hmk_const a haH haV

/-! ### Explicit Positive-Semidefinite Sharpness Counterexamples! -/

/-- Factor matrix for `hOpen`: projects onto `span{|00⟩, |10⟩ - |11⟩}`,
    so `opKer hOpen = span{|01⟩, |10⟩ + |11⟩}`. -/
def mOpen : TwoQubitOp :=
  Matrix.of fun p q =>
    if p = (0, 0) then (if q = (0, 0) then 1 else 0)
    else if p = (0, 1) then (if q = (1, 0) then 1 else if q = (1, 1) then -1 else 0)
    else 0

def hOpen : TwoQubitOp := mOpenᴴ * mOpen

lemma hOpen_posSemidef : hOpen.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self mOpen

lemma mem_opKer_hOpen_iff (x : TwoQubit) :
    x ∈ opKer hOpen ↔ x (0, 0) = 0 ∧ x (1, 0) = x (1, 1) := by
  constructor
  · intro hx
    have h0 : hOpen *ᵥ x = 0 := hx
    have h00 := congr_fun h0 (0, 0)
    have h10 := congr_fun h0 (1, 0)
    simp only [hOpen, mOpen, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply] at h00 h10
    norm_num at h00 h10
    exact ⟨h00, by linear_combination h10⟩
  · rintro ⟨h00, h10⟩
    change hOpen *ᵥ x = 0
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [hOpen, mOpen, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h10]

lemma hOpen_ne_zero : hOpen ≠ 0 := by
  intro h0
  have hmem : tensorVec ![1, 0] ![1, 0] ∈ opKer hOpen := by
    change hOpen *ᵥ _ = 0; simp [h0]
  have := ((mem_opKer_hOpen_iff _).mp hmem).1
  simp [tensorVec] at this

/-- Singlet projector `hSinglet = |ψ⁻⟩⟨ψ⁻|` (explicitly PSD, `opKer hSinglet = Sym²(ℂ²)`). -/
def mSinglet : TwoQubitOp :=
  Matrix.of fun p q =>
    if p = (0, 0) then (if q = (0, 1) then 1 else if q = (1, 0) then -1 else 0) else 0

def hSinglet : TwoQubitOp := mSingletᴴ * mSinglet

lemma hSinglet_posSemidef : hSinglet.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self mSinglet

lemma mem_opKer_hSinglet_iff (x : TwoQubit) :
    x ∈ opKer hSinglet ↔ x (0, 1) = x (1, 0) := by
  constructor
  · intro hx
    have h0 : hSinglet *ᵥ x = 0 := hx
    have h01 := congr_fun h0 (0, 1)
    simp only [hSinglet, mSinglet, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply] at h01
    norm_num at h01
    linear_combination h01
  · intro h01
    change hSinglet *ᵥ x = 0
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [hSinglet, mSinglet, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h01]

lemma hSinglet_ne_zero : hSinglet ≠ 0 := by
  intro h0
  have hmem : tensorVec ![1, 0] ![0, 1] ∈ opKer hSinglet := by
    change hSinglet *ᵥ _ = 0; simp [h0]
  have := (mem_opKer_hSinglet_iff _).mp hmem
  simp [tensorVec] at this

/-- Antiferromagnetic projector `hPer = |00⟩⟨00| + |11⟩⟨11|` for periodic sharpness (`L = 2` FF, `L = 3` frustrated). -/
def mPer : TwoQubitOp :=
  Matrix.of fun p q =>
    if p = (0, 0) then (if q = (0, 0) then 1 else 0)
    else if p = (1, 1) then (if q = (1, 1) then 1 else 0)
    else 0

def hPer : TwoQubitOp := mPerᴴ * mPer

lemma hPer_posSemidef : hPer.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self mPer

lemma mem_opKer_hPer_iff (x : TwoQubit) :
    x ∈ opKer hPer ↔ x (0, 0) = 0 ∧ x (1, 1) = 0 := by
  constructor
  · intro hx
    have h0 : hPer *ᵥ x = 0 := hx
    have h00 := congr_fun h0 (0, 0)
    have h11 := congr_fun h0 (1, 1)
    simp only [hPer, mPer, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply] at h00 h11
    norm_num at h00 h11
    exact ⟨h00, h11⟩
  · rintro ⟨h00, h11⟩
    change hPer *ᵥ x = 0
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [hPer, mPer, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h11]

lemma hPer_ne_zero : hPer ≠ 0 := by
  intro h0
  have hmem : tensorVec ![1, 0] ![1, 0] ∈ opKer hPer := by
    change hPer *ᵥ _ = 0; simp [h0]
  have := ((mem_opKer_hPer_iff _).mp hmem).1
  simp [tensorVec] at this

/-- Direct proof that `hOpen` is frustrated at `L = 4` (1D open). -/
lemma not_isFF1DOpen_hOpen_4 : ¬ IsFF1DOpen hOpen 4 := by
  rintro ⟨ψ, hψ, hsat⟩
  have h01 : ∀ s : Fin 4 → Fin 2, ψ (setTwo s 0 1 0 0) = 0 ∧ ψ (setTwo s 0 1 1 0) = ψ (setTwo s 0 1 1 1) := by
    intro s
    have := (applyTwoSite_eq_zero_iff hOpen (by decide : (0 : Fin 4) ≠ 1) ψ).mp (hsat 0 (by decide)) s
    exact (mem_opKer_hOpen_iff _).mp this
  have h12 : ∀ s : Fin 4 → Fin 2, ψ (setTwo s 1 2 0 0) = 0 ∧ ψ (setTwo s 1 2 1 0) = ψ (setTwo s 1 2 1 1) := by
    intro s
    have := (applyTwoSite_eq_zero_iff hOpen (by decide : (1 : Fin 4) ≠ 2) ψ).mp (hsat 1 (by decide)) s
    exact (mem_opKer_hOpen_iff _).mp this
  have h23 : ∀ s : Fin 4 → Fin 2, ψ (setTwo s 2 3 0 0) = 0 ∧ ψ (setTwo s 2 3 1 0) = ψ (setTwo s 2 3 1 1) := by
    intro s
    have := (applyTwoSite_eq_zero_iff hOpen (by decide : (2 : Fin 4) ≠ 3) ψ).mp (hsat 2 (by decide)) s
    exact (mem_opKer_hOpen_iff _).mp this
  have e01_z : ∀ c d : Fin 2, ψ ![0, 0, c, d] = 0 := fun c d => by
    have := (h01 ![0, 0, c, d]).1
    have heq : setTwo ![0, 0, c, d] 0 1 0 0 = ![0, 0, c, d] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  have e01_eq : ∀ c d : Fin 2, ψ ![1, 0, c, d] = ψ ![1, 1, c, d] := fun c d => by
    have := (h01 ![0, 0, c, d]).2
    have h1 : setTwo ![0, 0, c, d] 0 1 1 0 = ![1, 0, c, d] := by ext i; fin_cases i <;> simp [setTwo]
    have h2 : setTwo ![0, 0, c, d] 0 1 1 1 = ![1, 1, c, d] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [h1, h2] at this
  have e12_z : ∀ a d : Fin 2, ψ ![a, 0, 0, d] = 0 := fun a d => by
    have := (h12 ![a, 0, 0, d]).1
    have heq : setTwo ![a, 0, 0, d] 1 2 0 0 = ![a, 0, 0, d] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  have e12_eq : ∀ a d : Fin 2, ψ ![a, 1, 0, d] = ψ ![a, 1, 1, d] := fun a d => by
    have := (h12 ![a, 0, 0, d]).2
    have h1 : setTwo ![a, 0, 0, d] 1 2 1 0 = ![a, 1, 0, d] := by ext i; fin_cases i <;> simp [setTwo]
    have h2 : setTwo ![a, 0, 0, d] 1 2 1 1 = ![a, 1, 1, d] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [h1, h2] at this
  have e23_z : ∀ a b : Fin 2, ψ ![a, b, 0, 0] = 0 := fun a b => by
    have := (h23 ![a, b, 0, 0]).1
    have heq : setTwo ![a, b, 0, 0] 2 3 0 0 = ![a, b, 0, 0] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  have e23_eq : ∀ a b : Fin 2, ψ ![a, b, 1, 0] = ψ ![a, b, 1, 1] := fun a b => by
    have := (h23 ![a, b, 0, 0]).2
    have h1 : setTwo ![a, b, 0, 0] 2 3 1 0 = ![a, b, 1, 0] := by ext i; fin_cases i <;> simp [setTwo]
    have h2 : setTwo ![a, b, 0, 0] 2 3 1 1 = ![a, b, 1, 1] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [h1, h2] at this
  have z0100 : ψ ![0, 1, 0, 0] = 0 := e23_z 0 1
  have z0110 : ψ ![0, 1, 1, 0] = 0 := by rw [← e12_eq 0 0, z0100]
  have z0111 : ψ ![0, 1, 1, 1] = 0 := by rw [← e23_eq 0 1, z0110]
  have z0101 : ψ ![0, 1, 0, 1] = 0 := by rw [e12_eq 0 1, z0111]
  have z1101 : ψ ![1, 1, 0, 1] = 0 := by rw [← e01_eq 0 1, e12_z 1 1]
  have z1111 : ψ ![1, 1, 1, 1] = 0 := by rw [← e12_eq 1 1, z1101]
  have z1110 : ψ ![1, 1, 1, 0] = 0 := by rw [e23_eq 1 1, z1111]
  have z1010 : ψ ![1, 0, 1, 0] = 0 := by rw [e01_eq 1 0, z1110]
  have z1011 : ψ ![1, 0, 1, 1] = 0 := by rw [e01_eq 1 1, z1111]
  apply hψ; ext s
  have hs : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  rw [hs]
  generalize s 0 = a; generalize s 1 = b; generalize s 2 = c; generalize s 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact e01_z 0 0
  · exact e01_z 0 1
  · exact e01_z 1 0
  · exact e01_z 1 1
  · exact z0100
  · exact z0101
  · exact z0110
  · exact z0111
  · exact e12_z 1 0
  · exact e12_z 1 1
  · exact z1010
  · exact z1011
  · exact e23_z 1 1
  · exact z1101
  · exact z1110
  · exact z1111

/-- **Theorem 5 (1D Open Sharpness: `L_min^{1D,open}(2) = 4`)**:
    There exists a PSD qubit interaction `h` that is frustration-free at `L = 3` but NOT at `L = 4`! -/
theorem cutoff_1d_open_sharp :
    ∃ h : TwoQubitOp, h.PosSemidef ∧ IsFF1DOpen h 3 ∧ ¬ IsFF1DOpen h 4 := by
  refine ⟨hOpen, hOpen_posSemidef, ?_, not_isFF1DOpen_hOpen_4⟩
  let v : Fin 3 → Qubit := ![ ![1, 0], ![0, 1], ![1, 1] ]
  refine ⟨prodState v, prodState_ne_zero (fun i => by
    fin_cases i <;> intro h
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h (0 : Fin 2))
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h (1 : Fin 2))
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h (0 : Fin 2))), ?_⟩
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  apply applyTwoSite_prodState_eq_zero hOpen v hne
  rw [mem_opKer_hOpen_iff]
  fin_cases i
  · simp [v, tensorVec]
  · simp [v, tensorVec]
  · simp at hi

/-- **Theorem 6 (2D Open Sharpness: `L_min^{2D,open}(2) = 4`, Main PU2 Lower Bound)**:
    There exists a genuinely 2D (`hH ≠ 0, hV ≠ 0`) PSD qubit Hamiltonian pair `(hH, hV)`
    that is frustration-free on the `3 × 3` open square but NOT on `4 × 4`! -/
theorem cutoff_2d_open_sharp :
    ∃ hH hV : TwoQubitOp, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DOpen hH hV 3 ∧ ¬ IsFF2DOpen hH hV 4 := by
  refine ⟨hOpen, hSinglet, hOpen_posSemidef, hSinglet_posSemidef, hOpen_ne_zero, hSinglet_ne_zero, ?_, ?_⟩
  · let rowV : Fin 3 → Qubit := ![ ![1, 0], ![0, 1], ![1, 1] ]
    let v : Fin 3 × Fin 3 → Qubit := fun p => rowV p.2
    refine ⟨prodState v, prodState_ne_zero (fun p => by
      rcases p with ⟨r, c⟩
      fin_cases c <;> intro h
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v, rowV] using congr_fun h (0 : Fin 2))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v, rowV] using congr_fun h (1 : Fin 2))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v, rowV] using congr_fun h (0 : Fin 2))), ?_, ?_⟩
    · intro r c hc
      have hne : (r, c) ≠ (r, ⟨c.val + 1, hc⟩) := by intro e; have := congr_arg (fun x => x.2.val) e; simp at this
      apply applyTwoSite_prodState_eq_zero hOpen v hne
      rw [mem_opKer_hOpen_iff]
      fin_cases c
      · simp [v, rowV, tensorVec]
      · simp [v, rowV, tensorVec]
      · simp at hc
    · intro r c hr
      have hne : (r, c) ≠ (⟨r.val + 1, hr⟩, c) := by intro e; have := congr_arg (fun x => x.1.val) e; simp at this
      apply applyTwoSite_prodState_eq_zero hSinglet v hne
      rw [mem_opKer_hSinglet_iff]
      simp [v, tensorVec]; ring
  · intro h4
    exact not_isFF1DOpen_hOpen_4 (isFF1DOpen_of_2D_open_row (by decide) h4)

/-- Direct proof that `hPer` is frustrated on the 3-ring. -/
lemma not_isFF1DPeriodic_hPer_3 : ¬ IsFF1DPeriodic hPer 3 := by
  rintro ⟨ψ, hψ, hsat⟩
  have h01 : ∀ s : Fin 3 → Fin 2, ψ (setTwo s 0 1 0 0) = 0 ∧ ψ (setTwo s 0 1 1 1) = 0 := fun s =>
    (mem_opKer_hPer_iff _).mp ((applyTwoSite_eq_zero_iff hPer (by decide) ψ).mp (hsat 0) s)
  have h12 : ∀ s : Fin 3 → Fin 2, ψ (setTwo s 1 2 0 0) = 0 ∧ ψ (setTwo s 1 2 1 1) = 0 := fun s =>
    (mem_opKer_hPer_iff _).mp ((applyTwoSite_eq_zero_iff hPer (by decide) ψ).mp (hsat 1) s)
  have h20 : ∀ s : Fin 3 → Fin 2, ψ (setTwo s 2 0 0 0) = 0 ∧ ψ (setTwo s 2 0 1 1) = 0 := fun s =>
    (mem_opKer_hPer_iff _).mp ((applyTwoSite_eq_zero_iff hPer (by decide) ψ).mp (hsat 2) s)
  apply hψ; ext s
  have hs : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  rw [hs]
  generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · have := (h01 ![0, 0, 0]).1; have heq : setTwo ![0, 0, 0] 0 1 0 0 = ![0, 0, 0] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h01 ![0, 0, 1]).1; have heq : setTwo ![0, 0, 1] 0 1 0 0 = ![0, 0, 1] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h20 ![0, 1, 0]).1; have heq : setTwo ![0, 1, 0] 2 0 0 0 = ![0, 1, 0] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h12 ![0, 1, 1]).2; have heq : setTwo ![0, 1, 1] 1 2 1 1 = ![0, 1, 1] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h12 ![1, 0, 0]).1; have heq : setTwo ![1, 0, 0] 1 2 0 0 = ![1, 0, 0] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h20 ![1, 0, 1]).2; have heq : setTwo ![1, 0, 1] 2 0 1 1 = ![1, 0, 1] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h01 ![1, 1, 0]).2; have heq : setTwo ![1, 1, 0] 0 1 1 1 = ![1, 1, 0] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this
  · have := (h01 ![1, 1, 1]).2; have heq : setTwo ![1, 1, 1] 0 1 1 1 = ![1, 1, 1] := by ext i; fin_cases i <;> simp [setTwo]
    rwa [heq] at this

/-- **Theorem 7 (1D Periodic Sharpness: `L_min^{1D,per}(2) = 3`)**. -/
theorem cutoff_1d_periodic_sharp :
    ∃ h : TwoQubitOp, h.PosSemidef ∧ IsFF1DPeriodic h 2 ∧ ¬ IsFF1DPeriodic h 3 := by
  refine ⟨hPer, hPer_posSemidef, ?_, not_isFF1DPeriodic_hPer_3⟩
  let v : Fin 2 → Qubit := ![ ![1, 0], ![0, 1] ]
  refine ⟨prodState v, prodState_ne_zero (fun i => by
    fin_cases i <;> intro h
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h (0 : Fin 2))
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congr_fun h (1 : Fin 2))), ?_⟩
  intro i
  have hne : i ≠ ⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
  apply applyTwoSite_prodState_eq_zero hPer v hne
  rw [mem_opKer_hPer_iff]
  fin_cases i <;> simp [v, tensorVec]

/-- **Theorem 8 (2D Periodic Sharpness: `L_min^{2D,per}(2) = 3`)**. -/
theorem cutoff_2d_periodic_sharp :
    ∃ hH hV : TwoQubitOp, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      IsFF2DPeriodic hH hV 2 ∧ ¬ IsFF2DPeriodic hH hV 3 := by
  refine ⟨hPer, hSinglet, hPer_posSemidef, hSinglet_posSemidef, hPer_ne_zero, hSinglet_ne_zero, ?_, ?_⟩
  · let colV : Fin 2 → Qubit := ![ ![1, 0], ![0, 1] ]
    let v : Fin 2 × Fin 2 → Qubit := fun p => colV p.2
    refine ⟨prodState v, prodState_ne_zero (fun p => by
      rcases p with ⟨r, c⟩
      fin_cases c <;> intro h
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v, colV] using congr_fun h (0 : Fin 2))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v, colV] using congr_fun h (1 : Fin 2))), ?_, ?_⟩
    · intro r c
      have hne : (r, c) ≠ (r, ⟨(c.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
        intro e; have := congr_arg Prod.snd e; fin_cases c <;> simp at this
      apply applyTwoSite_prodState_eq_zero hPer v hne
      rw [mem_opKer_hPer_iff]
      fin_cases c <;> simp [v, colV, tensorVec]
    · intro r c
      have hne : (r, c) ≠ (⟨(r.val + 1) % 2, Nat.mod_lt _ (by decide)⟩, c) := by
        intro e; have := congr_arg Prod.fst e; fin_cases r <;> simp at this
      apply applyTwoSite_prodState_eq_zero hSinglet v hne
      rw [mem_opKer_hSinglet_iff]
      simp [v, tensorVec]; ring
  · intro h3
    exact not_isFF1DPeriodic_hPer_3 (isFF1DPeriodic_of_2D_per_row (by decide) h3)

end PU2
